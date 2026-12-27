import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226767) (lf 127558852591782) (lf 109964048269376)) (node (lf 43432789811215) (lf 69823350956063) (lf 1040439) (lf 43432789811215)) (node (lf 84122774184073) (lf 14832771277) (lf 3391829) (lf 84122774184073)) (node (lf 123708011454621) (lf 8265118743802991411352) (lf 125354795368476) (lf 123708011454621))) (node (node (lf 7231862348606289805445) (lf 12953460905) (lf 15638241449) (lf 16643981379)) (node (lf 10403111059) (lf 106115557105825) (lf 8523620417) (lf 10403111059)) (node (lf 981871590655615122) (lf 16040714383) (lf 3482023) (lf 981871590655615122)) (node (lf 1026919682631073957) (lf 123709890928845) (lf 12080021539) (lf 1026919682631073957))) (node (node (lf 40134926082057) (lf 12752183446) (lf 16980484269) (lf 15772319828)) (node (lf 7822230220957885309074) (lf 8412670172895966150788) (lf 3408153) (lf 7822230220957885309074)) (node (lf 17044242358287) (lf 8265082710607389065360) (lf 116557896908816) (lf 17044242358287)) (node (lf 10920940892388331929636) (lf 123710025162911) (lf 123156577386536) (lf 10920940892388331929636))) (node (node (lf 7379454317793767399558) (lf 106115557187765) (lf 2072825) (lf 15033417824)) (node (lf 118209782161559) (lf 128106595147913) (lf 3244331) (lf 118209782161559)) (node (lf 18143888220177) (lf 123709622509781) (lf 117657945423896) (lf 18143888220177)) (node (lf 12685025453) (lf 1013431976446263456) (lf 15772057652) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 26941189333009) (lf 57731273269289) (lf 125357211287616)) (node (lf 927837191354310790) (lf 106115691405471) (lf 2039929) (lf 927837191354310790)) (node (lf 972861642219094152) (lf 15906480325) (lf 3539285) (lf 972861642219094152)) (node (lf 123708011454609) (lf 14967070875) (lf 10470015004) (lf 123708011454609))) (node (node (lf 13355786375) (lf 1387141674136010772) (lf 136904835670185) (lf 116561655005256)) (node (lf 29139004497941) (lf 106115624206496) (lf 8120967233) (lf 29139004497941)) (node (lf 85835946946058649289785356) (lf 14027448521) (lf 3219847) (lf 85835946946058649289785356)) (node (lf 56628540153895) (lf 123709890863261) (lf 14362001443) (lf 56628540153895))) (node (node (lf 110511187370119) (lf 12685107355) (lf 16040911055) (lf 123159664394326)) (node (lf 17044108140563) (lf 118210990497927) (lf 3391773) (lf 17044108140563)) (node (lf 88521357615255) (lf 186922681532436) (lf 136349106503696) (lf 88521357615255)) (node (lf 792726454291169416) (lf 12986944728738600452128) (lf 11275321384) (lf 792726454291169416))) (node (node (lf 24740957921293) (lf 139100906021021) (lf 2072805) (lf 138553766936676)) (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3424565) (lf 118209782210711)) (node (lf 53328528744465) (lf 136904298930391) (lf 15771828248) (lf 53328528744465)) (node (lf 15906218149) (lf 59930162274341) (lf 105565330604086) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 11879702697) (lf 16712016103) (lf 12885934144)) (node (lf 114909770817673) (lf 105015911309471) (lf 68726792364093) (lf 114909770817673)) (node (lf 17044376608787) (lf 1695823) (lf 3539297) (lf 17044376608787)) (node (lf 319523) (lf 68725987057749) (lf 109961766567966) (lf 319523))) (node (node (lf 13355901063) (lf 1387141674136010772) (lf 1958123) (lf 126457259802696)) (node (lf 46732801187861) (lf 55530505183301) (lf 3252619) (lf 46732801187861)) (node (lf 121506840682651) (lf 14027432137) (lf 3383707) (lf 121506840682651)) (node (lf 100616656707719) (lf 1826911) (lf 16643981347) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 35738222026805) (lf 16040960177) (lf 136353804124246)) (node (lf 47832447000599) (lf 8486430125394151096454) (lf 3359007) (lf 47832447000599)) (node (lf 1318945) (lf 122610110881943) (lf 10200834072) (lf 1318945)) (node (lf 1044931881915941000) (lf 123710025179297) (lf 13087703092) (lf 1044931881915941000))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 1876149) (lf 138553901154406)) (node (lf 7896026202252887867526) (lf 1679555) (lf 3506487) (lf 7896026202252887867526)) (node (lf 123705863954585) (lf 136903762043033) (lf 86871887822876) (lf 123705863954585)) (node (lf 1433647) (lf 1603340847750348836) (lf 117659958689846) (lf 1433647)))) (node (node (node (lf 11074084997) (lf 11879686313) (lf 136904835915945) (lf 14362894422)) (node (lf 7674638256168252850316) (lf 1581121) (lf 8523849825) (lf 7674638256168252850316)) (node (lf 120409073885339) (lf 14027448463) (lf 3539301) (lf 120409073885339)) (node (lf 55528894308389) (lf 68725718556701) (lf 136350046027806) (lf 55528894308389))) (node (node (lf 40133852209157) (lf 1396149973036613654) (lf 13429788191944845393964) (lf 117661971955796)) (node (lf 86321931657349) (lf 125907840344261) (lf 3514795) (lf 86321931657349)) (node (lf 8117288054694580748428) (lf 14027432081) (lf 86871082516496) (lf 8117288054694580748428)) (node (lf 819750800968704134) (lf 69825364353055) (lf 100066832859176) (lf 819750800968704134))) (node (node (lf 110512261177481) (lf 68723839311925) (lf 130857723297968) (lf 126458870415456)) (node (lf 118207768879251) (lf 12101532526851584983048) (lf 3408169) (lf 118207768879251)) (node (lf 18144022437905) (lf 999917878962077846) (lf 105563317338136) (lf 18144022437905)) (node (lf 1532079) (lf 123709622460577) (lf 123157382692916) (lf 1532079))) (node (node (lf 918828892453707908) (lf 7084401006900703232156) (lf 991319) (lf 1925246)) (node (lf 1261025489527685140) (lf 1925327) (lf 3408201) (lf 1261025489527685140)) (node (lf 106113677893785) (lf 136904298930377) (lf 109961632350236) (lf 106113677893785)) (node (lf 12819243183) (lf 131407143297191) (lf 136351656640566) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 1908841) (lf 116561118134336)) (node (lf 96217938927759) (lf 69823216672799) (lf 843863) (lf 96217938927759)) (node (lf 88520954929289) (lf 15906513101) (lf 3424597) (lf 88520954929289)) (node (lf 106113677861009) (lf 9150593986187708924056) (lf 126454307012636) (lf 106113677861009))) (node (node (lf 9597689991) (lf 11879653521) (lf 16712016073) (lf 16644595832)) (node (lf 84672462880915) (lf 106115624304816) (lf 8389599329) (lf 84672462880915)) (node (lf 981886983952629915) (lf 1712209) (lf 3252619) (lf 981886983952629915)) (node (lf 1026915284316102788) (lf 139103322218709) (lf 12214255651) (lf 1026915284316102788))) (node (node (lf 84122371432583) (lf 12282282134) (lf 15906480301) (lf 136353669906516)) (node (lf 7822230220957683957892) (lf 1630279) (lf 3473689) (lf 7822230220957683957892)) (node (lf 86441664369572614550798358) (lf 1744981) (lf 117657408552976) (lf 86441664369572614550798358)) (node (lf 10920940888539839889416) (lf 123710025097375) (lf 126455112319016) (lf 10920940888539839889416))) (node (node (lf 7379454317793767399556) (lf 106115557187741) (lf 2040037) (lf 126459138850916)) (node (lf 100615985488019) (lf 119311039013001) (lf 3309867) (lf 100615985488019)) (node (lf 35736342732825) (lf 136903762043093) (lf 123155503644696) (lf 35736342732825)) (node (lf 15906250925) (lf 1013430876934635680) (lf 136351522422836) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 26941055115281) (lf 66527500738633) (lf 126456722931776)) (node (lf 44533509398541) (lf 106115691372719) (lf 16712007896) (lf 44533509398541)) (node (lf 972865490711134344) (lf 15906611405) (lf 3318163) (lf 972865490711134344)) (node (lf 7084274890716363292816) (lf 122060556427418) (lf 92369580261406) (lf 7084274890716363292816))) (node (node (lf 11208351879) (lf 169328817643556) (lf 9150634525732254580904) (lf 117661166649416)) (node (lf 46731190542357) (lf 106115489988768) (lf 1729451534465302624) (lf 46731190542357)) (node (lf 85837127663781805736280084) (lf 15101206735) (lf 3391869) (lf 85837127663781805736280084)) (node (lf 88859811120685952352403462) (lf 139103322218653) (lf 15033172003) (lf 88859811120685952352403462))) (node (node (lf 84122371432581) (lf 12819325083) (lf 16040911023) (lf 125358687682646)) (node (lf 17044108140551) (lf 127007083520135) (lf 3440925) (lf 17044108140551)) (node (lf 105014031999119) (lf 1531274456545656852) (lf 138548129792016) (lf 105014031999119)) (node (lf 1044931881915957412) (lf 123710025212113) (lf 100067638165556) (lf 1044931881915957412))) (node (node (lf 42333143965709) (lf 106115557138605) (lf 2072789) (lf 15301853284)) (node (lf 118209782145159) (lf 8560262142083443753096) (lf 3473717) (lf 118209782145159)) (node (lf 106113677910173) (lf 123709622509721) (lf 136349643374616) (lf 106113677910173)) (node (lf 12684992653) (lf 1603340847951945796) (lf 13087719478) (lf 12684992653)))) (node (node (node (lf 78582687194285503361908741) (lf 106114751783057) (lf 15638257865) (lf 13423370312)) (node (lf 6493974569610265067656) (lf 105015642808479) (lf 1711436585126035516) (lf 6493974569610265067656)) (node (lf 32437673631771) (lf 14027448519) (lf 3391845) (lf 32437673631771)) (node (lf 1351717) (lf 53332555767837) (lf 116558836432926) (lf 1351717))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 1941613) (lf 136352864600136)) (node (lf 86321931657363) (lf 55531042054213) (lf 3293443) (lf 86321931657363)) (node (lf 121506840682645) (lf 114912724066449) (lf 3244417) (lf 121506840682645)) (node (lf 127005875314855) (lf 69825498701911) (lf 16912449571) (lf 127005875314855))) (node (node (lf 110511187370117) (lf 68723570860085) (lf 15906709713) (lf 138552827412566)) (node (lf 30238650327059) (lf 1646665) (lf 3408159) (lf 30238650327059)) (node (lf 18144022470681) (lf 119311441649815) (lf 92369177608216) (lf 18144022470681)) (node (lf 10994736881380318609442) (lf 123710025113761) (lf 109963242962996) (lf 10994736881380318609442))) (node (node (lf 112711552868493) (lf 139101174472877) (lf 1745077) (lf 15436071014)) (node (lf 1253401) (lf 1794253) (lf 3408193) (lf 1253401)) (node (lf 106113677910161) (lf 123709622493385) (lf 98966515908636) (lf 106113677910161)) (node (lf 3288719399) (lf 1062977070777794724) (lf 123157516910646) (lf 3288719399)))) (node (node (node (lf 13221568645) (lf 106114751766673) (lf 128108608430249) (lf 15033983072)) (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 8523849793) (lf 7674638256168252850312)) (node (lf 120409073901723) (lf 14966972615) (lf 3178861) (lf 120409073901723)) (node (lf 99517413531813) (lf 123709890978005) (lf 138549069316126) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 105015642742935) (lf 16980484325) (lf 123159530176596)) (node (lf 99516071190661) (lf 112713432342661) (lf 3547567) (lf 99516071190661)) (node (lf 8117414155484147122316) (lf 15101206729) (lf 98965710602256) (lf 8117414155484147122316)) (node (lf 1035923583082487942) (lf 123710025195735) (lf 109962437656616) (lf 1035923583082487942))) (node (node (lf 110512261243017) (lf 68723570810925) (lf 130857723101360) (lf 15772418144)) (node (lf 118208171548823) (lf 12101532530700077006856) (lf 3457321) (lf 118208171548823)) (node (lf 35736342749209) (lf 122060287959190) (lf 13087473688) (lf 35736342749209)) (node (lf 128655344124076) (lf 1013431976714764496) (lf 125356405981236) (lf 128655344124076))) (node (node (lf 1171471) (lf 9298010295745849426076) (lf 991287) (lf 138555109113976)) (node (lf 1261021641035644936) (lf 1794243) (lf 3457353) (lf 1261021641035644936)) (node (lf 123705863938201) (lf 123709622395033) (lf 116558702215196) (lf 123705863938201)) (node (lf 12819226791) (lf 130857454854342) (lf 138550679928886) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 57731273498697) (lf 117660629778496)) (node (lf 113810124972175) (lf 69823216607263) (lf 843831) (lf 113810124972175)) (node (lf 720660063086346376) (lf 14027432077) (lf 3473749) (lf 720660063086346376)) (node (lf 123705863905425) (lf 14967087323) (lf 136349911810076) (lf 123705863905425))) (node (node (lf 10134560903) (lf 12953460881) (lf 16712016041) (lf 16913031292)) (node (lf 1220629) (lf 106115624304800) (lf 8389599297) (lf 1220629)) (node (lf 981886983952621714) (lf 53331750363153) (lf 3449251) (lf 981886983952621714)) (node (lf 1026919682631049348) (lf 123709890928797) (lf 13422362659) (lf 1026919682631049348))) (node (node (lf 92918464454791) (lf 104465886920854) (lf 139104127393965) (lf 138552693194836)) (node (lf 7822230220957885309060) (lf 118211393167559) (lf 3490073) (lf 7822230220957885309060)) (node (lf 86441664369572614550798350) (lf 186923151433796) (lf 123154966773776) (lf 86441664369572614550798350)) (node (lf 10920940892388331913224) (lf 1008928926708908190) (lf 136350717116456) (lf 10920940892388331913224))) (node (node (lf 1155085) (lf 139101174472891) (lf 2040021) (lf 15772450916)) (node (lf 118209782145171) (lf 8560262142083443769540) (lf 3375413) (lf 118209782145171)) (node (lf 53328528777233) (lf 119311441764505) (lf 125354526933016) (lf 53328528777233)) (node (lf 12684992677) (lf 1876069) (lf 138550545711156) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 57731139051561) (lf 136352327729216)) (node (lf 82209907429036952849072136) (lf 106115691372703) (lf 2072701) (lf 82209907429036952849072136)) (node (lf 972865490711117960) (lf 14832738445) (lf 3408225) (lf 972865490711117960)) (node (lf 8264866511433774596240) (lf 1810525) (lf 98966650126366) (lf 8264866511433774596240))) (node (node (lf 13355835527) (lf 169328817643540) (lf 893035) (lf 123158724870216)) (node (lf 29138736029701) (lf 1614019) (lf 3195139) (lf 29138736029701)) (node (lf 85837127663781805736230924) (lf 123709085573265) (lf 3416479) (lf 85837127663781805736230924)) (node (lf 100617059377319) (lf 139103053652125) (lf 15301640227) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 104466222637210) (lf 1076488969238724782) (lf 126458199326806)) (node (lf 30238650343447) (lf 127008023109831) (lf 3490077) (lf 30238650343447)) (node (lf 8191210140627843104918) (lf 990910679573102740) (lf 9664708624) (lf 8191210140627843104918)) (node (lf 1044928033423917192) (lf 123710025212065) (lf 105565196386356) (lf 1044928033423917192))) (node (node (lf 95117487743109) (lf 106115557138589) (lf 2072757) (lf 15772467302)) (node (lf 6715326495144419672198) (lf 12175328519692063703106) (lf 3506485) (lf 6715326495144419672198)) (node (lf 123705863954589) (lf 136903762043081) (lf 138548666662936) (lf 123705863954589)) (node (lf 15906349229) (lf 1603340847951945764) (lf 109963377180726) (lf 15906349229)))) (node (node (node (lf 9463472261) (lf 12953460911) (lf 15638257833) (lf 14227767363)) (node (lf 7674566190327676371080) (lf 864796144299262110) (lf 139104060407996) (lf 7674566190327676371080)) (node (lf 50029859676187) (lf 14966989007) (lf 3424613) (lf 50029859676187)) (node (lf 29140078370853) (lf 68725987057693) (lf 117658348077086) (lf 29140078370853))) (node (node (lf 1122313) (lf 103366241058964) (lf 68726792429613) (lf 138551887888456)) (node (lf 99516071190675) (lf 55530236715013) (lf 3416479) (lf 99516071190675)) (node (lf 121506840682637) (lf 15101206733) (lf 83572547584016) (lf 121506840682637)) (node (lf 127005875364007) (lf 53332690001951) (lf 1032227) (lf 127005875364007))) (node (node (lf 110512261111941) (lf 35738221977645) (lf 15906513073) (lf 14362329174)) (node (lf 30238650327047) (lf 12101532530700077023300) (lf 3490079) (lf 30238650327047)) (node (lf 18144022470673) (lf 122609976533143) (lf 98966247473176) (lf 18144022470673)) (node (lf 1433773) (lf 123709890961617) (lf 116560312827956) (lf 1433773))) (node (node (lf 112710479093893) (lf 139101174472861) (lf 1040505) (lf 16643981419)) (node (lf 10330320810210796666888) (lf 1695939) (lf 3440961) (lf 10330320810210796666888)) (node (lf 123705863954577) (lf 136903762026697) (lf 100066027552796) (lf 123705863954577)) (node (lf 3288719375) (lf 1892455) (lf 125356540198966) (lf 3288719375)))) (node (node (node (lf 11074117765) (lf 12953460909) (lf 16712016101) (lf 15302418532)) (node (lf 7674638256168252833928) (lf 106115691421857) (lf 8523817057) (lf 7674638256168252833928)) (node (lf 120409073868947) (lf 16040714439) (lf 3244397) (lf 120409073868947)) (node (lf 95119098552453) (lf 139103322218715) (lf 10604232734) (lf 95119098552453))) (node (node (lf 40133852274697) (lf 104465886920854) (lf 15906676941) (lf 125358553464916)) (node (lf 117108257235077) (lf 117111478853765) (lf 3457297) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 14027399313) (lf 100065222246416) (lf 8117414157133615890572)) (node (lf 1035927981531652230) (lf 123710025195679) (lf 116559507521576) (lf 1035927981531652230))) (node (node (lf 7379382255801213173892) (lf 68723570810909) (lf 130857454665904) (lf 136354475212896)) (node (lf 100615582834823) (lf 119311039013063) (lf 3522857) (lf 100615582834823)) (node (lf 53328528793625) (lf 118761685827734) (lf 109961363914776) (lf 53328528793625)) (node (lf 7315267629) (lf 1013431976714764448) (lf 126455917625396) (lf 7315267629))) (node (node (lf 17043571204103) (lf 1564735) (lf 1040487) (lf 16644030584)) (node (lf 1261025489527685128) (lf 1053962173398220994) (lf 3244363) (lf 1261025489527685128)) (node (lf 106113677893777) (lf 136904298930329) (lf 117658213859356) (lf 106113677893777)) (node (lf 11745419407) (lf 130857454854310) (lf 12214845494) (lf 11745419407))))) (node (node (node (node (lf 1597573) (lf 1450033) (lf 57731273498665) (lf 123158187999296)) (node (lf 927837190414786694) (lf 106115691405495) (lf 712759) (lf 927837190414786694)) (node (lf 972865490711134356) (lf 14832738501) (lf 3490133) (lf 972865490711134356)) (node (lf 123708011454617) (lf 14832853147) (lf 138548935098396) (lf 123708011454617))) (node (node (lf 11208302727) (lf 1482805) (lf 15638012073) (lf 1597566)) (node (lf 46730922074131) (lf 869299194305052832) (lf 8389402689) (lf 46730922074131)) (node (lf 1286173) (lf 123709085573321) (lf 3187075) (lf 1286173)) (node (lf 1368103) (lf 139103322218701) (lf 14227767331) (lf 1368103))) (node (node (lf 92919001325703) (lf 12819341499) (lf 9298226494919463764140) (lf 14228111444)) (node (lf 1237015) (lf 127008023060679) (lf 3522841) (lf 1237015)) (node (lf 86441664369572614550765582) (lf 186923151433748) (lf 125353990062096) (lf 86441664369572614550765582)) (node (lf 128104447402149) (lf 1843297) (lf 138549740404776) (lf 128104447402149))) (node (node (lf 15944059559941) (lf 139100906021045) (lf 2039989) (lf 136354743648356)) (node (lf 100615985488007) (lf 7969930299079227113608) (lf 3391797) (lf 100615985488007)) (node (lf 35736342700049) (lf 123709622509769) (lf 126454038577176) (lf 35736342700049)) (node (lf 11611185293) (lf 59930430971941) (lf 12080627764) (lf 11611185293)))) (node (node (node (lf 106662426886276) (lf 106114751783081) (lf 15638257893) (lf 138551351017536)) (node (lf 97317584773257) (lf 106115691307167) (lf 8389500989) (lf 97317584773257)) (node (lf 1269787) (lf 15906480269) (lf 3514795) (lf 1269787)) (node (lf 303139) (lf 51133398294557) (lf 100066161770526) (lf 303139))) (node (node (lf 11208417415) (lf 169328347742228) (lf 1941739) (lf 125357748158536)) (node (lf 46732801155093) (lf 1630403) (lf 3227907) (lf 46732801155093)) (node (lf 103914654638235) (lf 123709085556937) (lf 3441021) (lf 103914654638235)) (node (lf 127005338443943) (lf 8265136760400524181660) (lf 15435874339) (lf 127005338443943))) (node (node (lf 110510650499205) (lf 1548349) (lf 16040960209) (lf 15772336214)) (node (lf 47830836387863) (lf 7896134315035445444742) (lf 3522845) (lf 47830836387863)) (node (lf 8191210140627843072142) (lf 1761367) (lf 85772107743256) (lf 8191210140627843072142)) (node (lf 1044931881915957384) (lf 123710025179345) (lf 12080144436) (lf 1044931881915957384))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 1876181) (lf 136354877866086)) (node (lf 7895918115861830975622) (lf 1695949) (lf 3522869) (lf 7895918115861830975622)) (node (lf 106113677910169) (lf 119311441666201) (lf 10201579544) (lf 106113677910169)) (node (lf 8707709976289488437388) (lf 1603338648727093284) (lf 116560447045686) (lf 8707709976289488437388)))) (node (node (node (lf 10000343173) (lf 106114751766697) (lf 136904835915977) (lf 14228676692)) (node (lf 7674638247921714299016) (lf 860289795624386718) (lf 8523849849) (lf 7674638247921714299016)) (node (lf 120407060603027) (lf 16040730831) (lf 3457381) (lf 120407060603027)) (node (lf 55528357437477) (lf 51132995575837) (lf 123155906297886) (lf 55528357437477))) (node (node (lf 40133852209159) (lf 1499191) (lf 13429720636300764741676) (lf 13422805064)) (node (lf 117108257235091) (lf 117111747322053) (lf 3457285) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 123709085556881) (lf 85771570872336) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 69825498701855) (lf 98967321215016) (lf 127005875298439))) (node (node (lf 92919001391241) (lf 35738221977629) (lf 130857723298000) (lf 125359358771296)) (node (lf 100615582834835) (lf 99135754491495030974873608) (lf 3211559) (lf 100615582834835)) (node (lf 53328528793629) (lf 122060287959238) (lf 100065759117336) (lf 53328528793629)) (node (lf 1532077) (lf 123709890961569) (lf 117659824472116) (lf 1532077))) (node (node (lf 918828892453732493) (lf 139100905906333) (lf 991335) (lf 16644923512)) (node (lf 10330320810210796666888) (lf 1794255) (lf 3547567) (lf 10330320810210796666888)) (node (lf 123708011454623) (lf 119311307448473) (lf 105563585773596) (lf 123708011454623)) (node (lf 11879702695) (lf 128108608413863) (lf 126456051843126) (lf 11879702695)))) (node (node (node (lf 11074183301) (lf 11879686289) (lf 15638241481) (lf 15436636262)) (node (lf 10134659219) (lf 106115691323553) (lf 8523817025) (lf 10134659219)) (node (lf 837756402579759250) (lf 13893165199) (lf 3309933) (lf 837756402579759250)) (node (lf 125905424130181) (lf 123709890977949) (lf 11274616867) (lf 125905424130181))) (node (node (lf 40134926016521) (lf 12752183462) (lf 16980484301) (lf 126458065109076)) (node (lf 117108525670533) (lf 8412670172896167502018) (lf 3375385) (lf 117108525670533)) (node (lf 1302559) (lf 15101206673) (lf 109960827043856) (lf 1302559)) (node (lf 1384489) (lf 123710025162959) (lf 117659019165736) (lf 1384489))) (node (node (lf 7379454313395251101828) (lf 68723570745373) (lf 129757943038128) (lf 138553498501216)) (node (lf 118207768879239) (lf 119310502125705) (lf 3162411) (lf 118207768879239)) (node (lf 53328528793617) (lf 122060220711062) (lf 116558433779736) (lf 53328528793617)) (node (lf 11879686309) (lf 1013431976714698912) (lf 12080472116) (lf 11879686309))) (node (node (lf 25840603766799) (lf 35738356211743) (lf 1040471) (lf 16912466044)) (node (lf 1261025489527668744) (lf 14027432133) (lf 3293515) (lf 1261025489527668744)) (node (lf 123705863938193) (lf 136903761928345) (lf 123155772080156) (lf 123705863938193)) (node (lf 16040452263) (lf 1071984270166769830) (lf 13087801408) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa289c52d0a25 0x34407c452b8a5a 0x4f412481248d03 0xef417e41398272) (w 0xb141ac46838786 0x2a41164685877e 0x119c236867a8d0f 0xa2414781da8d13)) (q (w 0x1a2e0b7810a851f 0x1a361bf837d0c59 0x1a3432e837b0c65 0x15741bc85628d1b) (w 0x1322347c68d0ad6 0x149426544c98a5a 0x8a6114812d09d2 0xf6a265c52d09e5))) (q (q (w 0x149427446918676 0x10a6214848a89d3 0x1002349c52d0a01 0x132c2734695858e) (w 0xb1c1ae44cb8536 0x140e29285028d2f 0xa6c27a84e90465 0x13d6211848a89d3)) (q (w 0xd3234cc21703b5 0x884155469b856e 0x1a7e23085e48d3b 0x10ec24a46a188ce) (w 0x133625c84cc8d47 0x1a96230846b0c85 0xbb4271850b09fd 0x11842f146a783a6)))) (q (q (q (w 0x6c412146a988da 0x1ab611082a28d57 0x76a357c47f0cf9 0x14b427346b183be) (w 0x188e311800e8d67 0xeb435ac43f0929 0x141c28784ec875b 0x1ae61a4822f0d6f)) (q (w 0x1aee1b7837f0ca1 0x1aec31983710c55 0x1af60d6823c8d77 0x173235fc50f0a0d) (w 0x742360c5d9030e 0x133409446c38442 0xe9c1ed412989da 0x138e27181d28d8b))) (q (q (w 0xe2a363c1b30485 0x7a422c4117822e 0x3a364c42703a2 0x73a06bc0dd01ae) (w 0x17f2365c4270442 0xaaa06bc62701ae 0x14ba366c17904ea 0x14b426c45258a4a)) (q (w 0xfc29a46cf89ce 0x138429184ae8da3 0x14b427c45238002 0x9dc0ed46d38a02) (w 0x6641f7427784d2 0x12d428083448dab 0xe4c0588346896b 0x118424c856c8a03))))) (q (q (q (q (w 0x66420683ee8daf 0x1b6e14382a48db3 0x180236bc6d70add 0x115a36ec6090566) (w 0x115c223845d03c6 0x1b7e24c865483c7 0x1264370c4a70c21 0x131e25d84c68dc7)) (q (w 0x1194372c4990c8d 0xaa4138828e8dcf 0x15ca374c16b0556 0x12642f346eb8156) (w 0x140c29746ed88ce 0x12c425780008a07 0xaac04881d0895f 0x111c1a081ed03d2))) (q (q (w 0x116416e83130606 0x19e424683c708ba 0x12641fc848b0442 0x1264370846307ee) (w 0x12e428383468123 0xb760cc822f09da 0x172405784630cd6 0x1b9c36b80910722)) (q (w 0x7ec0fb82a28123 0x24624c80908683 0x116422e8303088d 0x24604886ec8607) (w 0x12c62e982b30bb5 0x76a25cc4bb09b9 0x2bc11744dd835e 0x12ee25d84ee8a0f)))) (q (q (q (w 0x74a277c52303a5 0x54407f44e189c2 0x13f627e82ec8a47 0x3fa297c26103b5) (w 0x118433f46e1806a 0x14b629684c08dcf 0x139c11746ed89ce 0x1bbe055857889cf)) (q (w 0x13ea378c51309b1 0x1bce26184fb8a42 0x3fa375c0af0dd5 0x1a4c26046f38de6) (w 0x1bde25086e68deb 0x66407f852d09cd 0x1a8433480af09cf 0x166a296c04108c6))) (q (q (w 0xd4c120815d051a 0x6cc2e3848b0a5a 0x183c163863507ee 0x12042fd452d8dee) (w 0x19a2296c6e70a5a 0x1bde23186a10332 0x1b5c04884610a59 0x136e29084da8a5b)) (q (w 0x11fc33f46d78986 0x14b437dc6530df3 0xd1c37a80f88a5b 0x1bfe0c785068dfb) (w 0x163a296c0910a59 0x11842964701819e 0x3f602080fc8a5b 0x70a048c0910c89)))))) (q (q (q (q (q (w 0x242381c199081a 0x24623284610a5a 0x252296c4610df5 0xdc429640958096) (w 0x1c1604883f70916 0x122a383c4870bf5 0x294083470986e2 0x21e0fe80868e17)) (q (w 0x78a0fec26b0a5d 0xb3c17c82ef0626 0x122c231837106fe 0xfe41fb8033055e) (w 0x246382848d0122 0xd1a17cc37d0915 0x45435343f98732 0x75c14a452f8226))) (q (q (w 0xc077429583aa 0x1b4c16d46a7800a 0x145629285148da7 0xd5a292c3bf06ad) (w 0x3941ae47058776 0x1c3e15983488e1b 0xd72388c0e50c45 0x14fa389c35f07a2)) (q (w 0x76a38ac0410076 0x76a131c26304e2 0x8741554717843a 0x1c6e0c082aa8e33) (w 0x1c7601880330485 0x13d238fc33b05d5 0x1044245472186f2 0x1c960fd81ba8e47)))) (q (q (q (w 0x1c92393c0270215 0xd7412182410e3a 0x974118472581c2 0x98a395c0b10e53) (w 0x1cb615482ab0516 0x8540ed82630db5 0x7f236dc72d043a 0x9ac38c472f842a)) (q (w 0xe9c19783e28e33 0x140e28184928e63 0x65c249851507d9 0x10742fa4197886a) (w 0x1784341858c886b 0x87414745e18ba2 0xf82341c2a50556 0x97c0cb47338782))) (q (q (w 0xcac1df83e0832f 0xeec1cf83dc84bf 0x14be03f852e8e6b 0x44403e807f09dd) (w 0x5540a181470226 0x1fe275872a80fb 0x4461ae83f70485 0x31c12144ef81c2)) (q (w 0x148428b472b834e 0x42c00b81068e6f 0x1cee1be87228e73 0xa3a39ec1f70551) (w 0x1cfe15282ab0436 0xaac143828b0e2d 0x145c36c4717854a 0xacc03fc07f0a42))))) (q (q (q (q (w 0xa1c0ed45178332 0x1d0e1b0835a8e83 0x1d1600b80190469 0x1002358c1f90d61) (w 0xeec1ac47478052 0xaa4101845a8e93 0xfc16d474b842a 0xa2c39e823e8e9b)) (q (w 0x1d460db82428e9f 0xaac154828b03f9 0x1d560ff823e8ea7 0x1d5e19d841305d1) (w 0x1d660bb828f0551 0x9cc132874f03b5 0x9cc13281da8e9f 0xfe605883f88eb7))) (q (q (w 0x9ee0ea81d904f5 0x1d5a3aec4790d5d 0x1cbc38b42cb8596 0xacc334472f8ea6) (w 0x79c0d147538c6a 0xac04341a3803a 0x21e218844c8057 0xb3a0f3c2af05a1)) (q (w 0xab415f42cf855e 0xb0615682c0857f 0x111a168c3670d09 0x118437b442f885e) (w 0x10e62168438888f 0x6aa21bc42d086d 0x86436441ab8322 0x1a160b9873e889b)))) (q (q (q (w 0x2259c4b30001 0x12dc0094001895a 0x74e26f81d28027 0x1342176c4ff05d9) (w 0x148425e44ad8a62 0x4e2908012896f 0x135225ec50f0989 0x13dc26744c58a1e)) (q (w 0x74e29381d2899f 0x12ca000c5290001 0x142c17644b38a16 0xbd617a800e85db) (w 0x3a156c2ad001d 0xbc400742af855e 0xbee17d800e85e3 0x3a268c61d001d))) (q (q (w 0x185c00744d58c26 0x13de2ff800e89bf 0x3a27fc625001d 0x1864007450b8c4e) (w 0x14862f5800e8a1f 0x3a293c61f001d 0x186c00745298ab6 0x3e2e8800e8a63)) (q (w 0xbf2006c00d05f9 0x2c17e4007800e 0x8be0cc822e8017 0xb2a115c1990455) (w 0x9642c340498092 0x1acc11542cb84ae 0x2c00686228457 0x100217ec677000e))))))) (q (q (q (q (q (q (w 0x77c0d2455b8366 0xacc31b45d1839a 0x9fc2fe45eb8cd6 0x102c335427f8502) (w 0x127c33f45ff8c6e 0xcac1ed44a5894a 0x50c29781468c27 0x1d02040c1470102)) (q (w 0xaac15282130436 0x51e14582a88287 0x14be0a1875b0426 0x185e0fc82010125) (w 0xd2a30cc4990cf9 0x1bcc16d461b8156 0x3fc37a834a8c3b 0x1896359822c8c3f))) (q (q (w 0x76a0e0c1a70381 0x90210dc21b0426 0x1b260748627851a 0x1672379c5f90b32) (w 0x3e237ac5fd051a 0xd1a053c0a70192 0x1cfe26086f78d26 0x19e4003800b0a15)) (q (w 0x1d5e075850a8e83 0x10e2388c0eb0e21 0x63c0e141dd83ba 0x11b433f41918322) (w 0x19fa21cc4a3093a 0x1a523afc49d0946 0x1a5631b86730826 0xfea0eec51d03b9)))) (q (q (q (w 0x10407f451d858e 0x1d8e19282da8ec3 0x19aa3b2c1b50489 0x2c2684767893a) (w 0x3e23b4c007001a 0x1274308476b897a 0x3fc36b81c48edb 0x1dbe10a81da8daf)) (q (w 0xd7a3b8c0e90489 0x1db23b9c2450066 0x8942a6476d8952 0x31c0d382448eeb) (w 0x1de600682ae8eef 0xbb6176851f086d 0x147e22581b507f9 0x70a3bdc28b0545))) (q (q (w 0x3ac1ae47778eee 0x69c0e1477d8592 0x128433e477f848a 0x19f23c1c60d0f03) (w 0x1bc40e147858872 0x1e123c3c1a907de 0x10e621c86890932 0x104c3c2c2c705d1)) (q (w 0xca419882fc8f13 0x1e3624c867a8f17 0x1e3e2cd83b70cfd 0xfba3c8c4990c21) (w 0x6460c781910de2 0x1bc633c800d0e81 0x1dba3a0c4bd01e9 0x1264322476f843a))))) (q (q (q (q (w 0x10e623384388f27 0x1e5606382c306bd 0x1de616282c90ef1 0x6e2175c2bb05d5) (w 0x6e620083fb03fe 0x6e174801b05c9 0xb9a174c2c105c9 0x13e02782bb0666)) (q (w 0xaee16480eb06b1 0x13d2164c03d0ec5 0xc9c1f0433386ea 0x30c004805e86b3) (w 0x1d8e39c81070216 0x41a3a7c74f0e2d 0xa40f3479781c2 0xd6c1ae83bf0f33))) (q (q (w 0x1d1e01387468f37 0x4223cec43d08bd 0xd6a013c243004e 0x110424a479f81c2) (w 0x1e8e070835c8f43 0xd6c3d2c31b03cd 0x107424547a786ba 0x41c012810c8f53)) (q (w 0x1be037809c804b 0x2461fd809107f9 0x186a3aac2030ea9 0xbc0dd461b8566) (w 0x122c23283808f57 0x1ebe19d845e8f5b 0xd2a297c1890a5d 0xc9c1ed47b18566)))) (q (q (q (w 0xcec1f04327877e 0x92c35847b386ce 0x13b2358c2ab054a 0xf723b5c22d0ed6) (w 0x1ede1be87b5830e 0xf6a3dcc6b70459 0xd323ddc33b06ce 0xf7a05fc0bf057a)) (q (w 0x1d409c47bd867e 0x4e6358823480eb 0x1252358c0b10459 0x6c17447bf84ea) (w 0xcec1b3843f05d3 0xcb41f047c18f5e 0xd6c18d835c8f87 0xd5c018835a8637))) (q (q (w 0x42c014835c8f8b 0xbc1b6835c8f8f 0x1f2e017835c8f93 0xf723e6c33507c5) (w 0x9bc34e416d82da 0x1f3e1dd838a84df 0x10023e8c4250915 0x105c16381b90f92)) (q (w 0x1f261b684f4882f 0x1c619c80710139 0xd5a19cc1bf0855 0x6cc0e6442b83ce) (w 0x9e06e80268fa7 0x42a3eac0290f45 0xc2416047d780b6 0x1a02160c2e50036)))))) (q (q (q (q (q (w 0x3426f4309815e 0x1906320800b000e 0x73a340c20f0d31 0x14a234cc1af0422) (w 0x15a4003800b001a 0x1f3e1ce87ce8ad3 0x1f6600e80150391 0x1f6e00f80170391)) (q (w 0x1aaa277c4ef0e49 0x125c2d846ab81d6 0xacc1f747dd88ce 0x1f742da47df831e) (w 0x1f7423685b28fbb 0x1f8623a85b48fbb 0x42a3f1c03b01fd 0xe441a347e58faa))) (q (q (w 0x1f9e0b080fe868f 0x1fa61fe831d059d 0x169a3f5c19d03a1 0xc541f147ed88ca) (w 0x16d623f85b48fdf 0x1f7a3f8c3690915 0x123c1f847df881a 0x141425d87370462)) (q (w 0xacc05787b10a12 0x16ac2a885a50722 0xdc41b685b30b5a 0x11842d3846306d2) (w 0x63c21284650916 0x16d42d487dd0b42 0x10340208190831f 0x16b42a885a50566)))) (q (q (q (w 0x122c231837106da 0x63c2cf85b50b52 0x1f7437f85a08323 0x15441b8872487e3) (w 0x12ec24285a307e2 0x16942d787df0a32 0x107421184110b5a 0x167c2da85a90322)) (q (w 0x4320c7c7ed031e 0x1f842d8419180a2 0x36434b418f831e 0x117c18b808687e3) (w 0xcd422f431788b2 0xd4291448f887e 0x15461b786968a47 0xfc22cfc24f0555))) (q (q (w 0xdec02443f186de 0xdee20a86988093 0xc9a2d0c0090f4d 0x101c3c3432786ce) (w 0x18400180628b47 0x30400280c480c3 0x30604f835c80c7 0x31638a86d10ab9)) (q (w 0xd1615986d30689 0x87e220821f08bd 0x1da22d2c7670cad 0xdcc1ed45a78cca) (w 0x36428545a98676 0xc06145ab81be 0x2d408345ad8012 0x126431b40b581b2))))) (q (q (q (q (w 0x19ca2d8c6350b5f 0x125c37845b38932 0xedc1da86548b6b 0x16541d9859c876b) (w 0x11ec2fe43b3876a 0x19ea332c475076b 0x11ec2f846998c32 0x121c328447988f2)) (q (w 0x198223cc4790bf2 0x5942b846d1892e 0x57c29b41658a72 0xf720afc16502ae) (w 0xea41ef41658fde 0xb1c3824537866a 0xcdc19680068a73 0x1f60c7807c8dff))) (q (q (w 0x12ba000c18f0001 0x63c25944af831e 0x138e0c784e28967 0x1382040c18f0101) (w 0x63c0e944e1831e 0x74e191845e831f 0x15b21e2c3850789 0x98c38d471588c2)) (q (w 0x1d9e0be82a68e37 0x72a3b4c43b08bd 0x19ca3c3c1cf0032 0x15ea3eec47508ee) (w 0xf8a3efc0af0152 0xffa3f0c18706d6 0x1b404947ed89ba 0x9e2036c04b0436)))) (q (q (q (w 0x1ac2049c1d503b2 0xddc1a646b184ae 0xb9a3f7c2bd017a 0xb9e15e834d002e) (w 0x2423f9c47f0cf1 0x193a048c4310822 0x24432d83690fe6 0x11d433c40918e46)) (q (w 0xa416744318cee 0x193e0cc81c48053 0x43232dc0e10485 0x3ea04fc10b013e) (w 0x1eac1204677815e 0x11f433c47ab847e 0x1fce0c483e28cf3 0x10c433c80910cd9))) (q (q (w 0xbe01787268123 0x2de06c80b70211 0x10c61b48379059d 0x1b52336c7c50855) (w 0x1040e246798566 0x1c9e01987ca8dab 0xfaa019c03303cd 0x2bc31247cb8e6e)) (q (w 0xb601681e68c4b 0x146a3fac2b30c3d 0xa34154418f831e 0x1efe1d587be8a37) (w 0x4223fbc33f08b5 0x10840d240bd817a 0x1fee24b86108ff3 0x70c0e281f30355)))))))) (q (q (q (q (q (q (q (w 0x33c313858a8357 0x4e409b41f3818e 0x9b411a81a30302 0x1da209bc09107ca) (w 0x125c3074139883e 0x5ac0c085968347 0x9b624b85e6846b 0x162e0cc82570465)) (q (w 0x17923b4c49f0bcd 0x12742f3426d84da 0x104c19d82e48ffb 0xa1c14581da8fff) (w 0x6aa400c0910482 0x127c0d141ab89ae 0x82610484e08347 0x82226bc4690cd5))) (q (q (w 0x5e436d42098416 0x2442b785890bfa 0x76e04881da8417 0x1ba2147c091051d) (w 0x24418144e18122 0x9de04882768607 0x98a0fec09103f9 0x2440f142638122)) (q (w 0x1ba6048872c83c7 0x1cba341c0910d05 0x24438b472d8122 0x1a1604886848e2f) (w 0x1d6a397c0910eb1 0x24400347598122 0x50e0488142800f 0x2a10dc0910435)))) (q (q (q (w 0x244006400b8122 0x1d6e048876e801b 0x1b6a3a7c0910e9d 0x2443bc46db8122) (w 0x14be048852e8edf 0x1bfa340c0910d01 0x24438d46ff8122 0x1de604887ec8e37)) (q (w 0x1372036c09100d9 0x61c2bf40918122 0x1c00744dd82f2 0x1c00685208fdb) (w 0x20160ba87bc9007 0x149a403c00d09fd 0x2026003800d0016 0x15c2405c20f04c5))) (q (q (w 0x8d611a857f02ee 0x342b8c00b0fd9 0x203613286808fdb 0xaac15282870d01) (w 0x1d643408146901f 0x155a0a3c80f04ca 0x201a408c5cb015e 0x138a403c0070016)) (q (w 0x1762128c25104aa 0x155212ac563015e 0x204e375854f0162 0x163a40ac32307b5) (w 0x5ec2bb458f82ee 0xa440ed4817830e 0x203428d42918526 0x146e3ac82a28527))))) (q (q (q (q (w 0x76a401c00b1005 0xa8c3bd880d850e 0x20660d9823e8ef7 0x8fa2c7c58f0be5) (w 0xa4c407481b835a 0xa2c406429382ee 0x7243fc81ce901b 0xef41e187ec8ff3)) (q (w 0x207e19583de903b 0x72a410c1870e9d 0x21a411c787034a 0x60436d43298652) (w 0x203c40586e8904b 0xe6412e85029017 0x1c842e9450387f2 0x10643f48400901f))) (q (q (w 0x1614055856a8fd3 0xde61bc8428904f 0x20a62c480ab0add 0x1f5a405c1811015) (w 0x112c1fe47d786fe 0x20b61cf82fc9057 0x20be196833705f9 0x1f42418c33f07c5)) (q (w 0xe4437e483386fa 0x1cbc0f282aa906b 0xc0d2483782ee 0x7340e781df0fd2) (w 0xe7c1d4800c839b 0x17462e881ce9073 0x5b241dc17f0f79 0x126c306416d8756)))) (q (q (q (w 0x20b61d4882c907b 0x19fa41fc385075d 0x11fc2f34841894e 0xe7c41c85709087) (w 0x15c619782fc873f 0xaba41cc1b30fd1 0x1adc35848458e3a 0x63e0c784368d6f)) (q (w 0xbf221bc49b0cf5 0x186432e4847866a 0x13b435f83f89093 0x212e198845e8d7f) (w 0x1622426c15b01f1 0x1acc358484f8936 0x214620c848a8d63 0x6cc41c87470399))) (q (q (w 0x19ca0e6c4630832 0x128442047478906 0x214e17c85569083 0x74a42ac3990a9d) (w 0x12642b741d38866 0x2166195808690af 0x6cc2ad82df039d 0x2176241865890b7)) (q (w 0x17b242fc4630cd5 0xbf2430c5f306f2 0x199a431c39d074e 0x11043bd486588d2) (w 0x21a624a88678442 0x2132435c37d07c1 0x2c42c4484d819e 0x21be231865690db)))))) (q (q (q (q (q (w 0x1ae2438c37f09e9 0x1d3235cc1990566 0x1074331474d864a 0x1c842f648738822) (w 0x1f8e0b487e290eb 0xd0611f83410f55 0x1d723d5c80f0bb1 0x1034432480f88c2)) (q (w 0x21e63ac82a690ef 0x203243dc80d047d 0x131c3f1406f80de 0xcec09c487d8a12) (w 0x344067858e8273 0x208e0d688228b1f 0x219243fc6ed0465 0x220e05788818d72))) (q (q (w 0x18ca442c4490de1 0x1162443c4110826 0x1c8433041f783ee 0x101c1f648898c6e) (w 0x7da445c73707db 0x59c36b41f783fe 0x5ec1f141ff8076 0x91c13c46d786fa)) (q (w 0x4961c4812484f3 0x1e7a1c4c3670a71 0xd9405b453986ca 0x19e62068678816f) (w 0x1f0220dc41b10b5 0x55404041398272 0x1b60c1806c8103 0x3fa3cfc7210be5)))) (q (q (q (w 0x13aa0b3c167007a 0x1e0432e47c19116 0x222e0b180f890b7 0x1a377c6ef0ab9) (w 0x39c2854445888a 0xdec0148778911b 0x16b2014c1d90896 0x10342ed437b82f6)) (q (w 0x10427347798b6e 0x2246359822e911f 0x53a449c21b0131 0x1902042c3c3010a) (w 0x156a1e1c39d074e 0x20e620c88390062 0x72c3c381e90349 0x7e60fc81da8f0f))) (q (q (w 0x1f4a2adc2af0ab5 0x38c2ad8291033a 0x7940ed40e781ce 0x946128822c8523) (w 0x7122adc2650eb5 0x40d541c5841a 0x34606887008003 0x8ca0d5c3351005)) (q (w 0x7ec3ac46cf8d9e 0x1daa380c2a90556 0x5bc3a748958152 0x22560678894912f) (w 0x24422c843b0f0d 0x1db43c14091882a 0xa3c3ad82a88877 0x18ca3b6c27304ca))))) (q (q (q (q (w 0xa5a3c1c549007a 0x3fa14bc1d503ae 0xdd4214478790fe 0x1dae067876a86eb) (w 0x116a13bc2770315 0x1db43414899810e 0x190244dc16f0edb 0xfc0e24641866a)) (q (w 0x6de0db823e838b 0x932071c0e31119 0x3842a8488d850e 0x14e02980bc8aa3) (w 0x116a05ec36106ad 0x12543ac82a10eaa 0x11241fd4755887e 0x227e05780f8913b))) (q (q (w 0x18ea450c6e50c75 0x1c7416748a38f26 0x1004121844906a6 0x9843ad42cf87fa) (w 0x98638c86830e5e 0xfe21a9c34f08f1 0x1cf21fec0b10f72 0x4bc08f447983f6)) (q (w 0x1c660a480a10492 0xd6a348c39d0d21 0x203c32887cf0292 0x1c76230839d07ba) (w 0xd6c397c4750ca9 0x1c74407838b0292 0x199238ec39d07ba 0x195239ec35b01c2)))) (q (q (q (w 0x1ed439e8605093e 0x76a39ec80f073a 0x1f1407681e70a3e 0x1104229835b06ae) (w 0x1f3c08c812f092a 0x1c741ed83dd05ee 0x1cba08bc39d022e 0x62c08b812f901e)) (q (w 0x1cf4348871d07ba 0x114e1ce83db067e 0xb542a9889109f1 0x3b4161849510ce) (w 0xd5c3e280a10e32 0x1f3c20582b306b6 0x15742b085650aaa 0x203c38e83db0646))) (q (q (w 0x11b440984690d22 0xe741ee84530302 0x115415142d58e7a 0x3b408f8495050e) (w 0xd6c3e280a10e32 0x60438e83db0f9e 0x187222ac39d07ba 0x18ac01e840b0566)) (q (w 0xb5422a85430c96 0x114c23681811026 0xf740a88469067e 0x203c1ce83db0646) (w 0x62a16ac6910e7a 0xf6c1ee833f08aa 0x45e08b871d073a 0x45c205c4610ca1))))))) (q (q (q (q (q (q (w 0xf6c19d82d5101e 0x12042fc4453873a 0x1c8c28fc67d08ab 0x102c336835b01c2) (w 0x203c16a84530d22 0x127c35242d585ee 0x1ed423586030c8e 0x45e16a839d022e)) (q (w 0xb54235880f0c71 0xe741ed833b022e 0x1d6438c86bc822f 0x1dca16ac869053a) (w 0x68401082fb01d6 0x92c03b8469057e 0x86179811f03ae 0x1de406876503b5))) (q (q (w 0x1dc0d0c2730f41 0x28408e835f03ce 0x8603080210012 0x6240c0806305aa) (w 0xe7423682f702ee 0xd9c1b0836b0f9e 0x82030c3bb022e 0x1ef4236806305ee)) (q (w 0xd9c1b0836b0f9e 0x51c1dd839d022e 0x20c10d88788043 0x1dc015824480ef) (w 0x46c14680e9029e 0x2034153402b85ee 0x1efc08c875b0882 0x1f3c015802104ea)))) (q (q (q (w 0x1942010c0610776 0x11d4205402b901e 0x8640780210caa 0xae230812f0055) (w 0x191a030c2c506ad 0x11ac352807788ea 0x4661df881e8107 0x46e14e881b0eb1)) (q (w 0x90405182870245 0x111424a411d81ca 0xd6c1ae83cd055e 0xd22091c36705a2) (w 0xf5c434412f8bd6 0x1c4c01983bf06b6 0xa740a380210246 0x1b1c12088010486))) (q (q (w 0xa4c08e81470d56 0x1a02019c0211016 0x7ba091c2a3049a 0xd5c157819d0fb2) (w 0x219c24a83cd07ae 0x48c406829f0476 0x202c08e8121028e 0xcc07580210526)) (q (w 0x47615983ea8067 0x11b4031811b0065 0x20c1a1880b028e 0x18e18e845a8067) (w 0x182019c0330055 0x1302030c3bf06ce 0x564273411b9122 0x1aa42cc8667015e))))) (q (q (q (q (w 0x20c01d846108d2 0x1ddc07d4121851a 0x66444884c109b2 0x11a43548667015e) (w 0x152401d80830242 0xcc2e2852f08c2 0xa8424a412188c2 0xd9c1f182c10272)) (q (w 0x19bc319878b058e 0x100c3338407081a 0x18ca091c5c508d2 0x48c431806110ee) (w 0x842e2856b0242 0x118401980830686 0x11d433541218056 0x11d411785e68247))) (q (q (w 0x1bac1a585090976 0x4e423a85ea8273 0x11d42e441398246 0x15ba09cc139028f) (w 0x11b409c815988ea 0xe3409080330106 0x1ae431b41398756 0x48410dc4750bce)) (q (w 0x48c23680831026 0x1a4c1a441238242 0x4840918146845f 0xeb42d341238066) (w 0x9d40c080210232 0x86c01581390246 0x11b40908083028e 0x2bc3f6421b8066)))) (q (q (q (w 0x4f418781190ad2 0x1efc0c0821b014a 0x4e4236812304ea 0x11a401580830042) (w 0x48e23a86f08233 0x153209cc46d0dd5 0x2244335413d88ea 0x3fc23a84c10bce)) (q (w 0x11b40a3813d0076 0x6240c084690272 0x484041803302a2 0xd9c1df83588067) (w 0xcc39881230107 0xac08c83670042 0x1dbc3ff40338242 0x340038809055a))) (q (q (w 0x1d52090c3670016 0xd9c1d38731065e 0x15a2091c02b0232 0x464019812300c2) (w 0x8641080210056 0xae061805f0219 0x364015825f000d 0xdac0c3876301be)) (q (w 0xae1ce83ab074e 0x1484019c4850a4d 0x1f8208cc0d901be 0xf741dd81650c82) (w 0x211a091c18706d6 0x5943f0846108f6 0x61c1b583dd0776 0x1f840b280210356)))))) (q (q (q (q (q (w 0x61c1b583dd0776 0x4f619a87ec8273 0xd5a015c02b0271 0x1bfc005800d055e) (w 0xe9c1b5832d0796 0x199443141ab873a 0x61c01083e1077e 0xaa10dc46106d6)) (q (w 0x86c09c83430356 0x1f0c01541398272 0x61c1d183c3077e 0x48a015c13906d6) (w 0xae09c802b08d6 0xaa091c3bf0f85 0x1d24006402b88da 0x16b4061810103ce))) (q (q (w 0xdac23587f90122 0x11e40ec81d504de 0x83c15482030d9a 0x1f82048c1870056) (w 0x2441d38101866a 0x16ac24085208123 0x244083802501b2 0x2460c3836b0042)) (q (w 0x11e404887db0321 0xac1b58187041e 0x41e1dd81168123 0x61c04887590d39) (w 0xdac0c3825f0056 0xbf423d88028057 0x41c01587310106 0x840c3836b08c2)))) (q (q (q (w 0xf040bb87b28057 0x45e332867c8123 0x4e608b847508a9 0x64607580e50559) (w 0x28a0d5c25d0d0d 0x127c28540a381ca 0x1264230864483b3 0x91631d821b8c8e)) (q (w 0x1912125c72306fa 0x120c31f424d8936 0x38431c824b04df 0xa760bc86da8527) (w 0x6ec013837b005d 0x20cc120824303f6 0xa4c122802786fa 0xa92017c4670496))) (q (q (w 0x732122c18104c6 0x203c12641cd88ce 0x97436787028497 0xb3c2bd81a70152) (w 0x180c20888250e46 0x19142ea81990496 0x191c169846108ce 0x18ec017855f0082)) (q (w 0x69e137863d0436 0x9ba10dc4190fa5 0x16f41a782d3039a 0xda43e841a7834e) (w 0x9361cc86fc8497 0xd72137c4250d85 0xd9407085390f4a 0x436052810c8527))))) (q (q (q (q (w 0x1cca14fc0af0d71 0xc041ee42a182ee 0xafe1cd83dc854f 0x10433b42d58776) (w 0xcb60ae889e861f 0x1fca197c3bb0f89 0x2bc3b54349867e 0xd9612e83fc86b3)) (q (w 0x191a1bdc3910cfd 0xb3444e43c388ca 0x77c0f483168797 0x84c13141df83aa) (w 0xf5e0ef880083d3 0x14921fec0e50ead 0xeec1ad440b859a 0x114e23985e6888b))) (q (q (w 0x184223cc3a10f99 0x2a439444e7894a 0x114e22986468a4b 0x2192297c2c70ffd) (w 0x1cec338453988c2 0x15a6221884a8aa7 0xb163b782c5000d 0xe1418a83010fd9)) (q (w 0xcac1cd87ec8603 0x11e440e886b07ba 0x178218ac17106fa 0x169e1ee83e3066a) (w 0x1ea42ed87790689 0x169c1c683150baa 0xc8c1be813f02e2 0x174c19f853b007e)))) (q (q (q (w 0xc5641985b70676 0xd1639d84830bb9 0xc5439985a78bae 0xbe20b8c17106fa) (w 0xea403a4315883a 0x814044407585e6 0xbce24d85cc840b 0x1405c8075073d)) (q (w 0x179c24d86a080eb 0x25403e853a8173 0x1d2c2788089098a 0xc341858239032e) (w 0x1fb40d482830ae6 0x1c941df85cb00ea 0x4400185df0b9e 0x1ce406382f90806))) (q (q (w 0x16341be83c70d82 0x20cc2db85cd02e2 0xc542ed873b0bba 0x1a841c680b90bce) (w 0x461c283010762 0x175a03ac4650ba9 0x4421540958906 0x1cec2ee809504be)) (q (w 0xf1c05c86c10006 0x4617c842306fa 0x1b020b8c3bb0129 0xcd41f181978936) (w 0x120c2eb83bf0fda 0x10442ee8171078e 0xdf417c86a10022 0x5c43db82f282e3))))))))) (q (q (q (q (q (q (q (q (w 0x462f380110d42 0x4640b8c79b0215 0x8dc1be84110846 0xdf424583cd0022) (w 0x5c208cc3450bae 0x38427781110fae 0x175c24581190b96 0x4461be83cd068a)) (q (w 0x169a08cc1851061 0x59419a87ed0776 0x65c1be811107c6 0x44635085e7078e) (w 0xd6c3e280d9001d 0x254088801106fa 0x76a007c73b0bba 0xb141ae40118406))) (q (q (w 0x446195813c812b 0xf7209ec3a90fd9 0x59612f8537073e 0xf741f183bb0221) (w 0x1a7c1cc80748223 0xeec09e40758ae6 0x60412f81650222 0x14ec19f82a08223)) (q (w 0x187c0a981610b1a 0x15cc03a88130082 0x4443d585b70962 0x15541e3824b0846) (w 0x17542318369001e 0x3e1b4848b08ca 0x117c22e81ed0021 0x8540434011848e)))) (q (q (q (w 0xdb4214407588ae 0x178c24c869e8223 0x1d422f413d8bce 0x596074835a80eb) (w 0x98c138844b0605 0x1a0c10a826282e3 0x50a0cbc4e102d6 0x17620d4c6e903d2)) (q (w 0x3e2f1813d001e 0x3e00788430bad 0x81209ec0e906bd 0x1ff42ec41e98642) (w 0x8163b485e28407 0xf2a10ac2250ecd 0x3941214239881e 0xa8611287f684c7))) (q (q (w 0xbce0c182250139 0x22216cc79505b1 0x1a4c28043018402 0x36c34543038a1a) (w 0x91c0f081f881b7 0xd74170879883c3 0x1d7439741f98636 0xc02385d085c3)) (q (w 0xdfc1b884670fd2 0x32c25743158832 0x12642ce43218192 0xd6e24b850a868b) (w 0x1d421bfc4990cb9 0x203c2b0439f81d6 0x14e1bb80528763 0x1f9a091c1890245))))) (q (q (q (q (w 0x79c1ae43778152 0xbf21e5c6ab0d8e 0xb821e6c39b0742 0x75c03642e18912) (w 0x2160ba808480db 0x14ba0bac3ab1075 0x784008442b86ce 0x37606e87e48023)) (q (w 0x12d20f0c1d51045 0x8340ff44af8566 0xa60ea802883ff 0x8ba126c0ab0499) (w 0x2bc2f244b1815e 0x68c27344b58ada 0xd961b285888347 0x482262c4970ce5))) (q (q (w 0x10ac11c83890572 0x1e8c290423987ea 0x1cec01342b9855e 0xe6437786fc804f) (w 0x16421c4c55d024e 0x54c1c444e182ee 0x3cc4078635019e 0xf0415387328713)) (q (w 0x139e1df8612854f 0x13b215fc3bd057d 0x119432243bd8e82 0x120c125865289e3) (w 0x39c40c45018b8e 0x39e00286a701e2 0x1c1a297c36910a1 0xde429786531072)))) (q (q (q (w 0x14de2e385010ce2 0x194a29dc24b0b8d 0x19c436385fb090e 0x171c29b853b0a02) (w 0x14de206864e8a03 0x8fa29dc4810cfd 0x17ec13e84db0382 0x162c24384e909d6)) (q (w 0x183c058820d0596 0x6140c385870a96 0x19c20e0c15102f6 0x1ae4334423f8822) (w 0x1194322850108c6 0x7e213ec7210c6a 0xb2e1be848b0822 0x9f433481c10e15))) (q (q (w 0x194c3508463088e 0x119432285010596 0xb2e1be848b0806 0x154e32984830aa5) (w 0x19a43a985a3047d 0x38423184470bf6 0x140401a82cb0aa6 0xdf424584650c8a)) (q (w 0x121411f42cb8e42 0x14040df84ef0bf6 0x43211fc37d0916 0x111c13e86690382) (w 0x8fc32986a108c6 0x122c32284030596 0x4361be850108ca 0x706172830705d1)))))) (q (q (q (q (q (w 0x1a8211fc6930e1d 0x15b42808635053e 0x118c2788669021a 0xe9405f410d8e42) (w 0x9f602a87ea817f 0xb2e0d9841b059d 0x3e20cfc19f03a1 0x119c33d40f98236)) (q (w 0xdf623a867e860f 0x11b43294307860e 0x9861308594874b 0x6fc21c81370c91) (w 0x15f405785d7014a 0x1952052c6050156 0xa7c2eb83a50936 0x17c406682608157))) (q (q (w 0x3fc07d81510e5a 0x18143878509098e 0x10e432480410156 0x29207dc29f0bae) (w 0x1732052c0fb0156 0x3e244800f0172 0x812055c05505d5 0x1540cf40b9801e)) (q (w 0x178c010826c80ab 0x80c05c85cd001e 0x178a05cc00f0bc6 0x2e42e5800f08f6) (w 0xb618f802c801f 0x185c04d830500f1 0x3a03cc1d50426 0x11b4007409b83fa)))) (q (q (q (w 0x3ee24086548173 0x2c412b84cb0459 0x67e0528638826f 0x19120fec36105a9) (w 0x126433542038726 0x84e4388636840b 0x1aec40786f90932 0x18c2130c4890d1a)) (q (w 0x84c136c72308fa 0x1bea109c87104c2 0x119c00742618932 0x9bc0fd829085ab) (w 0x91c00882e30d96 0x88421482a90556 0x3ec2f842918846 0x191c0ae835885d7))) (q (q (w 0x203c37d43058b3a 0xa3c17583050932 0x1952147c24f101a 0xc1609f86f5090e) (w 0xe44181c3030791 0x1bd218fc6390afa 0x15ea1acc359090e 0xc7c1ac8593112a)) (q (w 0x984182815f0766 0xa3c13882730df6 0x93c0088323067a 0xccc21182a90556) (w 0x1be2130c4f506da 0x5a4057880f106a 0x34423f87750c8e 0x5a6143828905d6))))) (q (q (q (q (w 0x1dd42e4887d068d 0x1bec24c8647015e 0x1d6c0b482a504ca 0xdb4199829104c2) (w 0x1264338416989ea 0x5a60b482d484c3 0xdda132c4610b61 0x9920d5c1ab0dda)) (q (w 0x215c37d416982d2 0xa261b682658762 0x157414484f50ab9 0x13d20b4c21302d2) (w 0xa26244855d0d1e 0x1492147c1691111 0x66436d857f0d7e 0x197c32b863b0b82))) (q (q (w 0x118423183330e42 0x84c144879f0522 0xa3c24082d502d2 0xc16240828e8523) (w 0xc7e2dd81990a49 0x73422f885908b1 0x12ec18f8221084a 0xfe428185090866)) (q (w 0x9ec314826d06d2 0x119431a862f0af2 0x8423186db0e2e 0xa4431683050bda) (w 0x89c0b48289051e 0x18da0b4c21305aa 0x9b6125862b08fe 0x9b4144c5af0c59)))) (q (q (q (w 0xa3e0fd81bc84db 0x9b4148c4610c69 0xe041c484e084db 0xa22182c6290c56) (w 0xc16232830506d2 0x118c26088910c5d 0x5f4316853f0fc6 0x2bc18285790302)) (q (w 0x9b42dd84650c52 0x70c39580f4860b 0x13ac27684db097a 0x6242bc80c5063e) (w 0x16ec0cc81510302 0x2bc24285ed0512 0x107431784650c52 0x1c8c24586310806))) (q (q (w 0x84c0b4826d060a 0x121c2dc41c38522 0x5cc29e426d8b7e 0x1bf426380d10fc6) (w 0x121c1c883470a12 0x1922068c151015e 0x121c17541738932 0x6041cc85748513)) (q (w 0x3442c785f30dfa 0xbac14485ef015e 0x5a423081510df6 0x10cc3e0852481a3) (w 0x70c3e480d08513 0x3443e4826c81a3 0x7cc41a40d18386 0x16f42e085bf015e))))))) (q (q (q (q (q (q (w 0x33c313834483e7 0x932136c835018e 0x165c11a8627018e 0x33c07c423582a2) (w 0x5441368657046a 0x1b7c32440f9815e 0x1bec0f988a101f2 0x344245872106da)) (q (w 0x70c230842302a2 0x70c199846302d2 0x120424c886081a3 0xde424c885c81f3) (w 0x5ce088837902e6 0x7ce22f832908b1 0xb8c227844d085d 0x106c0b942358662))) (q (q (w 0x14b4214822101f2 0x3e60e180d10222 0x1bd401a80cf01ed 0x7b40ef82a304de) (w 0x117404382ef085e 0x78416581f3046a 0x131c18485fd08c6 0x198405783470a12)) (q (w 0xde411386550c8e 0x118437d84290442 0x3e408883750846 0x5a40a881c301a2) (w 0xdb4132868e819f 0x33c2ae848909ea 0x1a6a067c2d50426 0x9f421740d18742)))) (q (q (q (w 0x109c3d780550156 0x15619d80210442 0x6e20982c70035 0x2ae1b3833b0fba) (w 0xb8207cc21d0ad1 0xe141f140ab8156 0x16d4403416987c2 0x70e396800e82e7)) (q (w 0x3940c882af05c9 0xd6c27f419181d6 0x1c3422282c483c3 0x2a0f9c36701ca) (w 0xd9c075832f05a2 0x840f981e0846b 0xeec3dd41e1846a 0x2ac0f082e0846b))) (q (q (w 0x9361b3877c83c3 0xa2c3ad84431131 0x9961778287101a 0x93417880e50482) (w 0x19c2126c33b07ea 0xd9c34b8021098a 0x3ac07282f084db 0x342075c24d04da)) (q (w 0x3ac17040d186e6 0x18da055c0ab03c2 0x84075c635092e 0x127431641e18156) (w 0x15ea126c1e10c6e 0x992136c391072a 0x9be19885690826 0x8ec442838506bd))))) (q (q (q (q (w 0x1a54209851d058e 0x11d423b87dd05c2 0x934143875b04de 0x1d644068441092a) (w 0x1ab41a0423b8516 0x384170426f8476 0x11441fd427d8482 0x3bc09882c7092a)) (q (w 0x2840db8149031a 0x8943ad8241111a 0x9f4209874f0546 0x93411d81e104de) (w 0xffc16382e081df 0x1f74209844b036a 0x3be077824d0eb2 0x183a0a4c49b0bd1))) (q (q (w 0x43432f41b58932 0x8ee18e8430836f 0x18a2126c49b0c8d 0x1c6c2ba41a7834e) (w 0xcdc1f1426f8a06 0x3fc11784c084fb 0x5b61e0816c845f 0x1824301829f0c01)) (q (w 0xa460b1861e8517 0xabe2bc829f0b01 0x3a162c29f0cd1 0x145c2bf42d18872) (w 0x18ec14f8563053a 0x33c23081b708ca 0x126c230865e85c7 0xb8c30382e58cc2)))) (q (q (q (w 0xb8e23186570be6 0xb2a175c49b036d 0xb9430387230442 0x17cc20882e30b82) (w 0xcac0f142e385aa 0x15620f1c43105de 0x69c31c428b8516 0x192c0528560834f)) (q (w 0x126c14580cf08fe 0xda40d38721001e 0x118c39d87230e42 0x1582052c46708ca) (w 0xc16325862b053e 0x1fa0f1c23b03c5 0x78c245407f8332 0x104423180a50372))) (q (q (w 0x29624681bf0006 0x29605284610219 0x7340dcc47f0b7d 0x294391872106d2) (w 0x20cc12580f0839b 0x1405281cd0b72 0x3c62fe80a58006 0x6cc3918721059d)) (q (w 0x2940e6c4110b92 0xa7c2b740f181e2 0x8ee33581e38c6e 0x191c39d872103c5) (w 0x119c00780f10cd6 0x2962328463014a 0x184412c887f1099 0x1674057829f019e)))))) (q (q (q (q (q (w 0x38c0cc86550ade 0x19ac32383fd01ae 0x118c23081cd021a 0x119c00780a508ca) (w 0x35e11d85c8814b 0x17c2052c0a50bf9 0x1fc417180a508fe 0x16fa071c2e30822)) (q (w 0x20e40d3847f060a 0x1cec391872106d2 0x2940718467001e 0x296171846508c6) (w 0x1b1c06b847f0609 0x9c3918369034e 0x3c3908465014a 0x6e423182e308ce))) (q (q (w 0xda40d386c701ae 0x9c23187230e42 0x119c0078465014a 0xb4c43a402785c6) (w 0x14f2052c2e3004e 0x442ba833f02c2 0x54415482ab02e2 0x43c1cc812a8023)) (q (w 0x200c38d838b0aea 0xcd41ea83cf0052 0x9ba014c2210656 0x117422f844b0866) (w 0xf642cf802881c7 0x524110801101c6 0x4343878509099e 0x118439185fd0496)))) (q (q (q (w 0x3c408829f0b72 0x17b407984630bea 0x119401385ef014a 0x214c23382e30822) (w 0x4620882e3004e 0x17ea013c5fd0932 0x692013c02708c2 0xb7c10c821b01ce)) (q (w 0xb3c3638031058e 0x122c18a84010596 0x9c23384630366 0x33c37140298822) (w 0x441e387ad05a6 0xc620884610df6 0x19ac10585170b91 0xbc37180cf0932))) (q (q (w 0x3c231803101e6 0x44014802708ce 0x9e23084650df6 0xdc4372849901ad) (w 0x44231848b06da 0xa42088467001e 0x122a008c02708ca 0xc6013841106da)) (q (w 0x18d414f87090ad9 0x19a42e386450062 0x119423080270022 0x1044233800f08c6) (w 0xb341ff40118052 0x64434b40278892 0x195424380108053 0x35c1b887228063))))) (q (q (q (q (w 0x217c0df803107ca 0x74429182aa814b 0x141c1168193049e 0x1ec428484c70976) (w 0x19ac1b8856f015e 0x19fc23187230722 0x106401884610442 0x184425386e681af)) (q (w 0x18dc05285c901ae 0x35c297866081af 0xb5401880a50b92 0x105c0188111014b) (w 0xc40528011046e 0x120400840318786 0x11840db40118062 0x296239800e8063))) (q (q (w 0x35e3a684af09f1 0x9f2071c19f0c95 0xda430240e782fe 0x13040b340f18c0e) (w 0x11843074111815e 0x39e1d480e68293 0x442e1847d0b91 0x5840a385c482c3)) (q (w 0xaa42ad82a4828f 0x5c619a86c482c3 0x3a0c8c40f08bd 0x9ac007419b8336) (w 0x30e11380c2833f 0x3a05dc0bb001d 0x99c00741a788e2 0x69611381a48373)))) (q (q (q (w 0x3a0e6c689001d 0x89c13d41e38e8a 0x2d605a800e8437 0x24a11dc2270b59) (w 0x89c12a4093844e 0x95611388128497 0x12d212cc22704f1 0xc1c0074227844e)) (q (w 0x52e0a58300801f 0x8ca012c23b0049 0xf41bb4195832a 0x117c17f83f284cf) (w 0xd9c3c2426b887a 0x9e60c0858484df 0x20b439a857107c5 0x18ca13dc08306ce))) (q (q (w 0x1454249427d8ec2 0xeec2d442a587d6 0x11943fd860c8597 0x19ba167c46b0c1e) (w 0x119405582df88fa 0x3441b380c1058e 0x3460f0867a8183 0xb4c06081e10cf9)) (q (w 0x2fc2c240c188ca 0x1df416981e10c46 0x34205fc46506ce 0x346010846505a6) (w 0x1c26c82650efd 0xd5401d81990456 0x15242e284030776 0xd2402a871f07b6)))))))) (q (q (q (q (q (q (q (w 0x199c03082c70676 0x9743f7856b08de 0x5c06880bf014a 0x2ac31182bd069a) (w 0x15623283670efa 0x188c02a833b05cd 0x11941b3877d0156 0x15406081f280ab)) (q (w 0x2ae21b867c80ab 0x11ac1678465094a 0x125c338405580aa 0x48205fc67308d6) (w 0x19ba060c3270596 0xadc2158465017e 0x15428f84770182 0x111404a405588ca))) (q (q (w 0x2fe24d8670812b 0x119403081730799 0x1541d1839b0742 0x44242863e80ab) (w 0x34640786f88183 0x104c1b3801b0051 0x48623a86108053 0x17c19b80731125)) (q (w 0xc6c04483cb05fa 0x61c1b584450216 0x38440081d703aa 0x1264380867a80bf) (w 0x4fc02f865d0cfa 0x200410e862304c6 0x14e2039c0e105a6 0x19ec28686930f62)))) (q (q (q (w 0x2c424c83930792 0x5e42a48585064a 0xedc03981510306 0xb4c33e805f0cba) (w 0xedc181405f827e 0x1ce33e8393064a 0x16140c1854902a2 0x2260c3865d02f2)) (q (w 0x41402180730a91 0xd0c09381570186 0x1d3c33d40098012 0x2436d85848087) (w 0x22406e836b0cba 0x10a004c0e100be 0xdac32e867d0932 0x22400480e10e72))) (q (q (w 0x263ae85f90ca2 0x10e12f886307c5 0x1944008847d0c99 0x1cdc1f7405f8caa) (w 0x226230865280e7 0x19ea061c6930f61 0x1b4432f41739092 0x2bc0b341f38ebe)) (q (w 0x1c1419781e684cb 0xade00882f706d2 0x1ad215ec4910695 0x1cc437842cb874e) (w 0xb3e1b381070106 0x45e2308237022d 0x17a171c46b0c8d 0x120408b42e785c2))))) (q (q (q (q (w 0xbfe240867c822f 0xc0617e80111011 0x1412181c3bb05f9 0x1ec4159840500e6) (w 0x476202811c80e7 0x80e13682030b0d 0x9b617782f7075d 0x3a071c46301c5)) (q (w 0x125c32e42ef8da2 0xb5432e42f785aa 0xc1e05c800e860b 0x51a17bc66105ee) (w 0xb5409c41d183a2 0xbdc0c3836b0f2e 0x188a05dc2e70176 0xdac05a800f06b6))) (q (q (w 0x2d616a81870056 0x2ec05a80b905dd 0x2ec05a830505ce 0x8840a340b585ce) (w 0xdac06f87c68177 0xb9c05a82f7030e 0x4e618384a3016b 0x732110c49d0a15)) (q (w 0x2d416a867d0932 0x37c31140b58272 0xacc06b413981b2 0xd4c05a40d7881a) (w 0x7cc42440b585aa 0x3e16a80b9001e 0x3c0c381c30169 0x15fc0aa8544801f)))) (q (q (q (w 0x51a05ac15f0b2e 0x10940a34047808e 0x44241858282ab 0x4424185f682bf) (w 0x1d1a0afc15f053a 0x145c0a3429d8022 0x196417c883310e6 0x3c00882130906)) (q (w 0x12643a3415f82be 0x57e243815f0022 0x27e06c81f9013d 0x3cc33984850415) (w 0xc640a542ef8022 0x1ce4025806d05e6 0xcc15c404b8306 0x27c0ed81eb0096))) (q (q (w 0x49c10d8247004a 0xbbc24582ab0552 0xd0c008800f044a 0x57c02f8371091a) (w 0x168a019c1830912 0x15342fe8199007e 0x1c94339866b0bd6 0x118c3e88033028e)) (q (w 0x17c1b8800f0022 0x84c169848902be 0x12e1d481008067 0x160c15b825f0602) (w 0x1fc26e84850cb2 0x51c169800f0022 0x57c02f83710fa2 0x1b610982b30912)))))) (q (q (q (q (q (w 0x1fc401804b0ae9 0x17cc0c382b704be 0xb4c00782b300da 0x1f4439281470426) (w 0x57c02f83710022 0x121421a406d8912 0x1c94245806d10e6 0x17c1b880110fa2)) (q (w 0xcc24c848902be 0x4406c85a08067 0x12142fd406d86e2 0x118433887d10e4a) (w 0xcc068805f06e2 0x17ba019c4890022 0xbe019802f0182 0xce0cc86cf0a6d))) (q (q (w 0x17ca017c465005d 0x21142fd85f90946 0x42c0c3846b06ba 0x2dc01782b901be) (w 0x11ac23d8172813f 0x42c0c3809f005e 0x8740f7409f81be 0x16640ad856a816f)) (q (w 0x16140b1856a8183 0x69c349812e81a3 0x18dc02080ff0982 0x37e0ec84f681b3) (w 0x37c01081170a41 0x406213814681bf 0x14c2097c2b30961 0x37e27f822101be)))) (q (q (q (w 0xbec06f846105f9 0x37e17a82f109fe 0x63a0a5c17d0351 0x10b4176415b885a) (w 0x1e6100807882bf 0x51a0b1c49701bd 0x8640a3418f842e 0x6760ce81468353)) (q (w 0x51a0cdc19b028d 0x10840a341d9841e 0x83e20a81468403 0x51a109c223028d) (w 0x15c0a342118422 0x16602c814680af 0x51a02dc05b028d 0x1340a3405180a2))) (q (q (w 0x1160228146809b 0x51a0d6c1ad028d 0x6cc0a341af835e 0x71e0e381468367) (w 0x51a0d8c1b1028d 0x7240a341cb8396 0x51e0e781468393 0x37a0ddc1bf0375)) (q (w 0x118c31141bf86b6 0x2ec0a341cf837e 0x13dc24d80de842f 0x142c0df8623005e) (w 0x8763f885308433 0x33c21184f7094e 0x188a110c4d501be 0x14a414f822108ee))))) (q (q (q (q (w 0x73c26842218432 0x7ca110c2210447 0xab414f84d50856 0x4431180df091a) (w 0x86429482210a4e 0xaf431242218446 0x1a4c05782b3023a 0x74c16d42238a26)) (q (w 0x74439b8035023a 0x13e40c98505048f 0xacc11180730f62 0x13dc05d80cf080a) (w 0x2bc06f84a70722 0x149c0aa82190a52 0x73c268821d0022 0x6fc311822102aa))) (q (q (w 0x37c23284de81bf 0x37c0b1862281bf 0x120c28741638a16 0x188c008852702c6) (w 0x122a0b1c2d5037e 0x58c31141cf82aa 0x6fe1318163837e 0x1440df40198032)) (q (w 0x6fe19d826e80a3 0x86600884610ce1 0x182a10ec0cf0291 0x8860088567005e) (w 0x6a60d4821103b5 0xa92108c2990875 0xc0a111c3990566 0x1f3c17e426f877e)))) (q (q (q (w 0x126c22f867b087e 0xab61b484e6854b 0x8e04e80230131 0x1ce406e80b302c5) (w 0x1c9c3d3409d8f2e 0x3760d9865a8167 0x27e00187d5013d 0x6ea028c1b300a1)) (q (w 0x394131824103f6 0x6cc107814681cb 0x94e129822c83f7 0x1982031c31300c5) (w 0x71c0ef426388ea 0x20fc0f3835e838f 0x6c40d9829304da 0x110405b830d0486))) (q (q (w 0x2ec151880d0342 0x2ec36640b781c2 0xa4e070880083cf 0x67c04d81ad10f5) (w 0x2c41c982dc833f 0x66e0cd81ca8573 0xaac151816f052d 0x11c028416f84e6)) (q (w 0x11e05d866503f6 0x1d6440081c7016d 0x90c07081e7035a 0xed407780e105a6) (w 0xae426b4047808e 0x199411b820b05c6 0xb84079800f008e 0x98c24e84a90c22))))))) (q (q (q (q (q (q (w 0x11ac0f9404783e6 0x146131849d0c8e 0x2de10781af1055 0x21a0d7c1011095) (w 0xed20e3c45b041e 0x1694168829f01de 0x15bc0f984a90c22 0x144131849d008e)) (q (w 0x8ba0f3c1f308d2 0x7ec3a7803502a2 0x184415986650176 0x3bc332420b815e) (w 0x11a42d280b90416 0x15bc02881e70fba 0x127430881f3008e 0x58a023c2630952))) (q (q (w 0x1e003800b001a 0x9fa005c3a7073a 0x1ac4279829b01ba 0x5ec2ce81b90b12) (w 0xf0410381a902a2 0x5c4247824f07c6 0x41c37882cb066a 0x127c170804706d6)) (q (w 0x10cc3e5400d841e 0x84c387845f0a0a 0x13040b3854d067e 0x127c02380af0962) (w 0xdac273800c80a3 0x83c05c80510ade 0x36170849f008e 0x5ec05c886d0065)))) (q (q (q (w 0xb2c19a824f07c6 0x1534378803f041a 0xb841b58119020e 0x2e201fc047093e) (w 0xfc028c56f053e 0x14201fc49f0c6e 0xefc19583db06d6 0xb84023800d007e)) (q (w 0xed2006c49f0c6e 0x9e10780270366 0xefc166836b06ad 0x20a40208290807f) (w 0x1624013803f0ade 0x341c683ab0016 0x18dc2f585ff0fba 0x127c33582e1008e))) (q (q (w 0xf0408182768017 0x115c0b8835d0896 0xba40e0808f092a 0xb1c0df82c108be) (w 0xcec16787dd0826 0x191c234800b06ce 0xb840238299093e 0x84332400b8242)) (q (w 0x2e23580470016 0xb142b6400d8346 0x78c02e40278c8a 0x11c1b582e080a3) (w 0x37600580ea811f 0x1a075c479000d 0x5dc15382bf04be 0xb409e40ef86c2))))) (q (q (q (q (w 0x97c0fe80ea805b 0x2cc12140eb86c2 0x40e005837c8167 0x97c39a804b000d) (w 0x23c1b2804b830e 0x340ac82e100ee 0x23e0818497008e 0x23c08cc0eb05c1)) (q (w 0x340238159030e 0x16740a98786811f 0x64c41b825d0152 0x20940e580350b12) (w 0x2ec33281b3042e 0x1f740068047041e 0x4860818497011e 0x3403b86db06c9))) (q (q (w 0x4643328103092e 0x6ac2a64077808e 0x1dc0c081890b12 0x40c24b81210082) (w 0x3740068047011e 0xaac05b809a80ef 0xe7c028408f8176 0x12042fd819f03f6)) (q (w 0x19fc37d808f0312 0x1f74007800b008e 0x2e03b800d0176 0x17f40d9819b10f5) (w 0x2ec005849708f6 0x3403b87dd041e 0x1dc0e186648017 0x20a406c4051801a)))) (q (q (q (w 0x1440a8818108a6 0x5640058103092e 0x340238077001e 0xf8c18580068017) (w 0x1461b3808302d2 0x3402381e10cc9 0x15b2005c00b05a6 0x912006c59b02ba)) (q (w 0x11e0c082a903b2 0x1a03bc0cd0659 0x8043ce4083866a 0x26e13a8214811f) (w 0x19aa05bc1ad0eb1 0x151a06cc6370cf2 0x10ea06ec535053e 0x40e420829908c2))) (q (q (w 0x103408cc46f0ccd 0x2761b8809c8243 0x9320acc235056d 0x564041416788ca) (w 0x6da041c2ad0dae 0x40c0b3c46102ce 0x5de14f865682d3 0x73a0cdc10305c9)) (q (w 0x2bc0ff419f86e2 0x15342b784070332 0x39c24d86730cd6 0x118c1568159000e) (w 0x6dc1b48011071a 0x66c0b4810308c2 0x5a60cd838d0106 0x66c0b48369039d)))))) (q (q (q (q (q (w 0xc41cc884e82d3 0xc60b4810302ce 0x10da0b3c46105d5 0x19f4018864308d6) (w 0x189427941698062 0x93c2a4820d0536 0xbf414083ad01ce 0x41c27385990182)) (q (w 0x18ca0b6c56b02da 0x15ac0b683671106 0x18cc097811082db 0x6a404781af0cce) (w 0xcd407382690a92 0x139c17e83ad087e 0x304370408f820e 0x84c1e0826f00e2))) (q (q (w 0x9942a4817502fe 0x1302038c56b015e 0x199c15980710962 0x23c1b3863308d2) (w 0xe34038c56b02da 0xc40b481030cba 0x199a047c031086e 0x19f2060c633053e)) (q (w 0x9ba047c031011e 0x10e02183dd066a 0x39e1b5817b0156 0xe34081865d011e) (w 0xa5412c408f8062 0x12042fc82410223 0x9bc02182cb06a2 0x190a097c3c10cfa)))) (q (q (q (w 0x11ac02784690182 0x9bc12083550e22 0x4bc1e8818b08aa 0x9bc33e82cb0222) (w 0xa641e0856b0156 0x84c0e3848e809f 0x24c027812f0316 0x2ac19a843f0596)) (q (w 0xa641df83c104de 0xa7c432867a809f 0xd9c32186330732 0x15ac081865d06c2) (w 0x306018808f0b0a 0x5c408384e7000d 0x304088c0ab020f 0x40c32e808f009e))) (q (q (w 0x442060c38d0062 0x40c32e808f009e 0x4a2088c38d0062 0x7d404b825100ca) (w 0x19612b814500f6 0x43c152820f05bd 0xa041dc829b00ca 0xcfc01a84d309e6)) (q (w 0x12cc13285490426 0x13f41888037014e 0x222c07f80390642 0x2a412b86250982) (w 0x14cc25586750c42 0xe440285990642 0x222c13280ff0a92 0xe5c1cc86250982))))) (q (q (q (q (w 0xd9c3218633071e 0x1884060811106c2 0x15ac05480d104ae 0x1974047804f0b0a) (w 0xde1c680310206 0x834274819910c9 0x81c09b40398a92 0x1ee043845b00cb)) (q (w 0x1ec107806508bd 0x2c401c4065887e 0xa0404986a500ca 0x6141e985990596) (w 0xefc1e0826f02a2 0x95c14c81070086 0xe3401cc36b0b0a 0xc432e8037011e))) (q (q (w 0x19f401884370206 0x119445140318062 0xe44307403788c2 0x5dc2b140438c0e) (w 0x33c0e780270722 0xdc1a1804308c6 0x180a01bc03108c2 0xd8c3c940438086)) (q (w 0xe44231802680cb 0x196067836300ca 0x158c31d829f10dd 0x118402180cf00ca) (w 0x196018803706c6 0x5400281250275 0x6c40e8805d002e 0x90c0eb827103be)))) (q (q (q (w 0x17ec002c14b1002 0x65c3c983910a76 0x2ec008838d0406 0x2ec002401582aa) (w 0x5e24085f2800b 0xe642bf8197000a 0x55400a863b036e 0xd44230804300ca)) (q (w 0xe3401b836306da 0x13e2002c0110062 0x52c2a582c9047e 0x1d4c202853b0bf6) (w 0x89c2b686710cd2 0x33c00882030722 0x13e416c80f6802b 0x151401e823f0982))) (q (q (w 0x101436d814b02a2 0x195c15980110cb2 0x15fc00b80cf08c6 0x158c0db824b0732) (w 0x10c23188a3002a 0x119401b836d08c2 0x652002c031000a 0xdec323401584b6)) (q (w 0x1984002846108ca 0x1dec2fc4005800a 0x68413a80bb0902 0x152408d87e2802f) (w 0x12042fc880d0136 0x6843518667002e 0x9d42b580af071a 0x11ac32183930b0a)))))))))) (q (q (q (w 0xc4002860d0cba 0x19ea00bc0050cfa 0x1400b803786fe 0x17e2002c0050cfa) (w 0xa8a00bc1170042 0x47c38c80ed050e 0x1d0c3e2838b0142 0xf6c273833505fa)) (q (w 0x190c1b080ef01d6 0x19ec1c685850732 0x183405d8005002e 0x209422a40218062) (w 0x1834002802100bb 0x19f2010c67d0062 0x21ea032c66f08fa 0x117c22184550366))) (q (w 0x183405d8065041e 0x9bc19a867d0062 0x9e2010c0050042 0xcec32183e30732) (w 0x19ec1c6805506ce 0x7b802e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(2,8265109702512701317173),(3,14631420108),(4,5030515472806618623608389731000351),(5,121),(6,9297870665461944557601),(7,12953264180),(8,2040039),(9,128450877253388956818538501),(10,11363757328498583478292),(11,1139547060267655288),(12,7932924201697455186054),(13,8523368657784785150085),(16,74961333600671824238518312),(17,7674638256168252833927),(18,65289816399338940839026741),(19,623990696393653794982947364905),(20,8523409190181431484599),(21,1139534415212847257),(22,69521425950593787916181647),(23,16711688345),(24,968339896823980085),(25,250085953045702788528489005064),(27,1135043460572635256),(28,344406965955945976841425411006790824894517),(31,1040455223410811033),(33,9298167936027263213632),(34,79723788034088),(35,1013416031782412328),(36,1040455222470844551),(37,8302007728899263537305),(38,79723788017704),(39,41210631963680970060024411017762578485),(40,8744770119065946103968),(41,959377231817392261),(42,123709488275657),(43,84122371432488),(44,110510650499112),(45,110511187370024),(46,9150598476589505175672),(47,14362280022),(48,123709488226505),(49,129756265242800),(50,16644882552),(54,1121514518138265747),(55,4219219100147671792618166002262152),(56,2821381865111109442285259161529045948752732213),(57,31133566511757490439618580),(58,8707908164362255843521),(59,84628386424210550335725593),(60,477902587829124472164515381380),(61,74961702819324611886252125),(62,389300641935207681905832873525591345864708),(63,309515538334565630801816657949),(64,389300641935232441916208542080267184160785),(65,9187491979584223813785),(66,8301967182756440096913),(68,136903559970902),(72,1013428127148810399),(74,8302007728900002095254),(77,1139516821348786321),(78,75263565195209064509022358),(79,65289927318514506325500039),(81,968374535534575763),(82,1744948),(85,138555109081153),(89,8486475169636829028502),(90,1008893188419747873),(91,9334921799941246738472),(92,2072628),(93,12953460776),(94,1013431976379195590),(95,1135033558458220609),(97,15385039471619370197012),(98,900803498021822473),(103,16711688264),(107,30528956027997586175893521),(108,107602810561788808515723305),(109,7969961819875954598024),(110,564546602408323900595048357904),(111,9187446902900583858229),(113,75263528432284618715373593),(114,8486470648441458442281),(115,614086269680437691915061624897),(117,123709488275616),(119,1013428127954116767),(120,9187455935386055524416),(124,1044947826982265005),(125,14362001463),(126,10330505466592283009046),(128,15638011944),(134,138555177050236),(140,136353737015396),(142,13134568225872584286281),(144,9150544393258312212521),(145,8302007728900203356305),(156,9150553418602596302968),(158,999917328065290399),(161,869298094457749649),(163,1044931881714384936),(164,136902083575872),(165,106115154288785),(170,16712015912),(172,1121520017039122647),(173,4021840609816753848364),(175,32946918338680239438708780),(176,139101174481056),(177,9798992004),(178,999917878961954975),(179,136897721270337),(183,9334921796092486328473),(185,138555109933176),(199,106114751766568),(200,1062976521022079152),(203,12953313437),(206,95118829854760),(207,136903627317288),(208,139102986444973),(210,1026915284114505781),(211,1876020),(213,4611924725152235003912),(214,100617059360808),(216,100616522227752),(217,127005875298344),(218,1135012667737251904),(219,138555176222816),(221,1035923583015108649),(225,106115154313268),(226,89464347903048400192700433),(228,792724804889280552),(229,1044931881714614312),(230,8322482228),(231,16711876648),(232,1044931881580167208),(233,127555160875089),(237,12483674284),(238,1783493629475127345),(244,131402243891334),(251,129757942767783),(252,8597218685024631701641),(253,1040432131048800296),(254,1013430327111753888),(256,15638241320),(258,125352714993761),(260,14610298719827592028177),(263,15638257704),(264,16643792961),(267,1044941227563221032),(268,16711123046),(269,1135011021691519029),(270,136897519747136),(271,1139538263033618577),(272,136896043286552),(273,309517654655852341340592898077),(276,227799103071321209012989624332),(277,1878056573977665577),(284,1040457423105220809),(285,954848892909838389),(291,4739354843704339676768975846026646770401443880),(293,8264825944947502260245),(297,1387177408666705940),(298,702645110458195989),(304,1135033558458220641),(307,10330505473189151449105),(309,1044961021390094500),(310,1008927826794635420),(311,9150598493086072537208),(317,74961702819324609671962744),(318,693321382779867144933582512148),(324,4807240592208833571637136569114649),(325,564564738362135384879714967593),(327,1035932929870848134),(329,968380035039068313),(334,16711139415),(335,3726625148993387438105),(336,1071986468787331217),(342,1121520017039089871),(343,564561109960881122918252380185),(349,8191327264457543311495),(362,2039860),(366,3726656680787848798228),(367,136354877923448),(371,1753174),(372,574473094970082798742581878982),(383,16643981367),(391,84627943648308485461057558),(395,1062977070844739758),(397,118761685901462),(400,14647012049144898576388),(412,9150634525732254580777),(420,1013430876934512785),(478,11400231966485950660616),(482,1008928926910234782),(486,9150598491986426708088),(491,8560325184230681518230),(502,13134568225872583925796),(504,1040449724912705683),(517,1040455223477985487),(539,1135043454063018049),(541,16644571233),(554,136351656697976),(598,3383583),(601,1823994134176776196),(603,3481873),(604,3547433),(606,3514649),(611,3547417),(612,3416349),(614,3514653),(625,1819512527466643500),(627,1013430876934693071),(637,3481929),(641,563009332753899549),(649,3416421),(651,37782658488106155097006109),(653,1139516821348941998),(655,16644489336),(658,11363757328497979400217),(661,3416445),(680,1040449724912951449),(729,126452226637921),(779,7047444454062500708488),(780,136347831435361),(781,102762421323924269040902169),(785,1116972980930379896),(813,118209782268057),(822,8486502191785355886792),(834,106115489849489),(841,3416405),(844,138555109081185),(850,16979525716),(855,16643981399),(857,3416373),(859,1535774206540029981),(868,118210453495967),(873,12581147876616525348872),(874,89464347903039054343864345),(876,13134536684180303421481),(877,106115154313373),(878,8412616123095850721344),(884,869295345208918173),(889,9150553440590747844638),(891,229254349103124),(896,1139516820409344160),(900,136904768675993),(904,9150553435095270719608),(906,136899399221272),(923,3481957),(924,972865490711134341),(927,154487558414356),(929,1013431976379195542),(935,139101174423712),(940,139101174472878),(950,139101174235295),(952,968378385771577503),(960,136347495702593),(961,9150485859658302169097),(963,18135842811238431282331656),(964,8523368657784785150088),(966,1135043454063018081),(967,1134993975838253151),(968,105561505669184),(983,1062977070509400240),(984,12544240884268099248148),(989,1013431976714756297),(996,16711868617),(1007,954848886466486293),(1009,10330613552982870097937),(1016,136904768757975),(1018,250091696365773224897927086088),(1024,106115154411670),(1030,106115691372716),(1031,2072663),(1034,1013431976714764369),(1035,1013398437112578076),(1042,123708011634845),(1043,9150287705672744869909),(1046,9150598491985956544632),(1047,9150598490336890331256),(1054,1116998269227999352),(1056,16912228417),(1066,5756068766866458976280),(1069,136354475212865),(1073,9335169517714511872120),(1088,626472617706819949902139039764),(1091,128108607766600),(1095,30528070408617470642561044),(1096,1878056573507805204),(1099,1139516820879040665),(1101,139101174227097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xce40cc828900e9 0x19b423783d30cce 0x5c33d856b0cde 0xd8427380eb0b0a) (w 0x19c15a8012810f 0x3d406480cb0002 0x149426084d909d6 0x48433381990456)) (q (w 0x21c1fa846f0902 0x16640a8867d0a92 0xd8407780eb0692 0xe64054825d0c86) (w 0x19ec310838d0b0a 0x18cc0108041002e 0x14018860d00f6 0x17433e40018ad6))) (q (q (w 0x14018860d0002 0x1ba40c7880c8003 0x8642a855e8027 0x18f412e81990f0d) (w 0x3140a884630af6 0xd240e780cf05a6 0x118408680210fbe 0xcd41f1818108ca)) (q (w 0xda41568159000e 0x1761c68001000a 0x8402e8399055d 0xb4c2328461021a) (w 0x118c0e780cf0302 0x564003833507c6 0x41b4838d055a 0x11f43054005800a)))) (q (q (q (w 0x400880050c22 0x1b6c28f40018062 0x1a941c9858502f2 0xc430680010cf6) (w 0x1632e86190cba 0x61c1cc80eb0c85 0x1834000802b0cf6 0x12a010c0050062)) (q (w 0x842c2802b86d6 0x4018860d000a 0x11942308042800b 0xc40008005005e) (w 0xe6423286028043 0xbc2bb8461021a 0x400280210106 0xa8a000c38d0062))) (q (q (w 0xa34002c23d016e 0xf14336402181d2 0xc640681a104da 0x8040c980730ccd) (w 0x6b402681470392 0xa8c00287590e22 0x19bc31983830062 0x840c6846b0c86)) (q (w 0x146a002c74f0176 0x85c10f81ad101a 0x2ec080833d00b2 0x1d3c010818d000a) (w 0x12142fc86990176 0x1614054865d0cde 0x1152002c0010ad6 0x8633e80bb0042))))) (q (q (q (q (w 0x72c0c680450031 0x2ec0d981fb0e9e 0x19f40108455041e 0x197433e878d000a) (w 0x660b5876c800b 0x1c440b181b10485 0x4c40f780a3033a 0x6842208133026a)) (q (w 0x17e43a782a3101a 0x1405d827505fe 0x1632e843b02e6 0x190c23482dd0ccd) (w 0x1614054800108d6 0x197434c856b000a 0x504104808c8043 0xec03380f50642))) (q (q (w 0x11ac34c40318226 0x1a62022c65d0087 0x190c14f866708d2 0x14319865d008a) (w 0x1bc04d40458ad6 0x17e419e822502fa 0x3fc03b8549006a 0x57444884c10fc6)) (q (w 0x6423485990cce 0x10c32180af0c1a 0x19740028021008a 0x84432e86990ad6) (w 0x20bc1f140058cba 0xd8409181fd079a 0xef411640198312 0x1dc2010c25d0152)))) (q (q (q (w 0xc3a021c13d07ee 0x2bc2fc80cd0e7e 0xf040b240458ad6 0x1361b380948097) (w 0x117a02cc0cd0041 0x1760598443041e 0x18c16b83cd1029 0x124c21983e907ce)) (q (w 0x1acc29584fb0466 0x3d433384c10986 0x2f406382c308de 0x18cc05d80010e86) (w 0x20942c2825d0152 0x5c33d82ff0bf2 0x1e0c075815106c2 0x15ac002860d0032))) (q (q (w 0x31c02e880080c7 0x18c13783d30042 0x3ac00c81510f06 0x161405d856b06c2) (w 0x19ec17f85f9104a 0x86002860d002e 0x8c04c81e90541 0xa3440681eb03da)) (q (w 0xcfc0c481430552 0x1bdc26082668047 0x18cc00080210c86 0x20942c2856b0152) (w 0xbfc2fc80230a92 0x86002860d0176 0x190c00b85030cf5 0x6042c2843300aa)))))) (q (q (q (q (q (w 0x2ec08087af00a2 0x1430680210676 0x17607c88008043 0x5440c080590b09) (w 0x15ac07780eb0b32 0x1430680170cf6 0x8940c8866e80c7 0x152423e8433067e)) (q (w 0x19f42c281ab0a06 0x1143338599032e 0x17e40318643053e 0x183400b867b0002) (w 0x15ac0108041000a 0xa141dc807c808b 0x19c035815b02be 0x541298493022a))) (q (q (w 0x14ac256812b025a 0x130425f84c90d66 0x5612e80a901ea 0x4ac096808b0061) (w 0x13b425b84bd099a 0x664019852509d6 0x46412e80a90082 0x5440c085490b0a)) (q (w 0x3bc07580190b32 0x15ac31086750002 0x1430680170cf6 0x9aa00cc6330042) (w 0x76c003804303ca 0x86c1248387005a 0xf7c042814d029e 0x8941e0828d0d0a)))) (q (q (q (w 0x54c2a48599067e 0x9f413380c702a2 0x49c37b84c1061e 0x1430680170002) (w 0xa7c33380af008a 0x15ac31980190c86 0x209402240078042 0x183400385850c66)) (q (w 0xec00a4007800a 0x6240268549018e 0x403a8051087a 0x54c19d86210cea) (w 0x166411c806107ca 0x5c33d80210122 0x107c002856b0c1a 0x19ba00ac67d000e))) (q (q (w 0x16424280350f12 0x1c4402e401982a6 0xb1c443801b05d2 0x154169847d0cde) (w 0x17e433e833b06ce 0x19ec2c280150032 0x166419d8367002e 0x14003860d0122)) (q (w 0x60413d40158ad6 0x143068007002a 0x19f400ac49b000f 0x1c23480aa802f) (w 0x18cc35b861a8033 0x5c33d40218ad6 0x6433380210d4a 0x5e00380010b0a))))) (q (q (q (q (w 0x11ac32180710cf9 0x5c00380050756 0x1eea00bc0070156 0x5c0308863009e) (w 0x19ea00cc007000a 0x5633e8019002a 0x190c00383ab00e1 0x5c00a867d00aa)) (q (w 0x1c33e8437000a 0x1d6400f8078800b 0x58415581050392 0x2ec0c180570e02) (w 0x1d6400e8616800f 0x58415581390392 0x60c02b80070e02 0x30c28640078176))) (q (q (w 0x2c423483c90cce 0x2d41db83250d4a 0x226c00385990a92 0x1432e85850002) (w 0x19f43c6860d0cfa 0x2c444040158cba 0x1a6431985850d4a 0x5632e8633002a)) (q (w 0x5e33784850bf1 0x8dc02580090b31 0x190c28f800506d6 0x183400a818701d6) (w 0x1e04004c633000a 0x66242866e802b 0x218a00ac0150cb9 0x2433e80390636)))) (q (q (q (w 0x17e400a836b01c2 0x2405580050032 0xe401f88628033 0x1400a80090cfa) (w 0x126c00440158032 0x2633e80150cf6 0x8ec27181f10379 0x34c08981090966)) (q (w 0x20409580c701aa 0x1ac03384ad099a 0x8a427284ed00d2 0xc14740158462) (w 0x93c23482a3034a 0xd0c0588549002a 0x19ec352800702de 0x42fc82830932))) (q (q (w 0x64c0a386750c42 0x55c08080bb03a2 0x166433e83b70b0a 0x241b7805b01b6) (w 0x3841eb4003800a 0x40405d81d10006 0x1834002800900b6 0x14c07286228007)) (q (w 0x1e070836f013e 0xf1200ac1d50525 0x6ec0d082bb04da 0x3841b780151002) (w 0x5c003865b112e 0x24306865d0006 0x197433e878d000a 0x147a001c65d0422))))))) (q (q (q (q (q (q (w 0x1400480030aa2 0x12400d86228007 0xc19d806507e2 0xe002800906de) (w 0xc0bc874f0a3d 0x19743068699000a 0x102c416400790b6 0xdac015860d01ce)) (q (w 0x1940018005000e 0x16369834a8007 0x1e31d824b0f61 0x260c08013008d) (w 0x982009c0bf0ce5 0x1214008867308c2 0x74c1e440158006 0x1a4c39b850d023a))) (q (q (w 0x1ec4006878f0a0a 0x19a432280af0d92 0x118438a84650bf6 0x8640a481550176) (w 0x442d9400d843a 0x64c27d8246802f 0xacc3d880730a0a 0x12642b78647015e)) (q (w 0x33c2328205080a 0x5c3c881550176 0xc2318015001a 0x7dc18b400d8002) (w 0x4740c984330396 0xacc282873707de 0x196431d8007080a 0x33c23283690cae)))) (q (q (q (w 0x55400880bb039e 0x1c078848a800f 0x41a78463001a 0xa003c00302aa) (w 0xa7c31f400d88ca 0x5600882210cc6 0x5e14f847d0c8d 0x77200cc47d0cd5)) (q (w 0x1b641f683210562 0x12e428980fd0daa 0xf24288850d098e 0x164c2a083b7064a) (w 0x2b43ef81970296 0x9c3a78151111e 0x126414f86150332 0x6414f85ef0c8e))) (q (q (w 0x52c12a401b819e 0x155c06b807301ba 0x640cc801b0abe 0x118c24280148037) (w 0x6a00ec465019e 0x7423180150812 0x33c003800108ca 0x5c00c40018006)) (q (w 0x18ea00bc0cf002a 0x5a00cc657053e 0x153a00bc41d08ca 0x121428b8557104a) (w 0x15942af8461021a 0x119400a80170ac6 0x6200ac0cf083a 0x119406784630fe2))))) (q (q (q (q (w 0x5c3f88562802f 0x1c0018001002a 0x184423081b48003 0x118c232828a802b) (w 0x600380030002 0x1982003c4611081 0x11840db849b0fe2 0x200bc155000e)) (q (w 0xa7c33540198942 0x6400dc6370c8e 0x400b8463001a 0x59c00d40198006) (w 0x5c2318019001a 0x15b2006c0010006 0x342b784610936 0xc3e480030002))) (q (q (w 0x1c01780148003 0x1fc40b810a800f 0x1184245860f03f2 0x182424285e901c2) (w 0x181c30184630dba 0xdc400886010c16 0x11940b3800d805e 0x37a00ac19f000e)) (q (w 0x38404e80250e72 0x12142a685fd030a 0x14640cc84b9038a 0x102423180d90cd6) (w 0x19cc31b86470cc2 0x67c232800d002a 0x1b41b88011000e 0x1c2118708800f)))) (q (q (q (w 0x1942000c0030002 0x18e2001c0010d5e 0x1e001800108ca 0x42f8800101f5) (w 0xf40e98004801b 0x101412e82230732 0x192c2be85430566 0x3423180090046)) (q (w 0x73c05d82d30702 0x19340798605019e 0xd0c00080890022 0xc0aa8007015e) (w 0xc00080890936 0x33a002c0010caa 0x4001860501c6 0x126c00280070686))) (q (q (w 0x195400180010112 0x1e23f80058002 0x14003829d0005 0xc0088012800b) (w 0xc2418220800f 0xe000800500be 0xc4078483000d 0x6005800100be)) (q (w 0x405c400385aa 0x1e00081a6800b 0x292004c00b0cf9 0x40e6400d8002) (w 0x4e00081c28023 0x15aa000c001001d 0x2c01b400f8006 0x199a002c003000a)))))) (q (q (q (w 0x1e003800b0006 0x56005849b0021 0x3c00080030c19 0xa2000c0150016) (w 0x2c008400f8676 0x14412883c8023 0x2c24085f90022 0x1400782de802b)) (q (w 0x209c1cc87f4801f 0x342c280f30c86 0x183400981890f06 0x54c00786330936) (w 0x17e42cc80150b0a 0x2c0008007000a 0x600184810022 0xc09f86f31079))) (w 0x4400584810002 0xc004847f05ce 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1169 85),(R (R Z2644 u113 113) u123 123),Z4067⟩,⟨Z309,Z1563,(R u59 (R u57 Z3012 57) 59),Z309⟩,⟨Z593,(R u101 Z1933 101),Z3708,Z593⟩,⟨Z819,Z2271,Z3953,Z819⟩⟩,⟨⟨Z87,(R u120 Z1226 120),(R u120 Z2686 120),Z4097⟩,⟨(R u65 Z443 65),Z1646,(R u64 Z3274 64),(R u65 Z443 65)⟩,⟨(R Z666 u69 69),(R u101 Z2000 101),Z3830,(R Z666 u69 69)⟩,⟨(R Z931 u81 81),Z2366,Z3983,(R Z931 u81 81)⟩⟩,⟨⟨Z161,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u120 Z2794 120),Z4119⟩,⟨Z508,Z1763,Z3433,Z508⟩,⟨Z735,Z2059,Z3907,Z735⟩,⟨(R Z1011 u28 28),Z2415,Z4025,(R Z1011 u28 28)⟩⟩,⟨⟨Z192,Z1527,(R u122 (R u121 Z2973 121) 122),(R Z4140 u127 127)⟩,⟨Z548,Z1854,Z3521,Z548⟩,⟨Z788,Z2250,Z3930,Z788⟩,⟨(R u85 Z1104 85),(R Z2486 u128 128),Z4045,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1188,Z2657,Z4071⟩,⟨(R Z352 u69 69),Z1582,Z3052,(R Z352 u69 69)⟩,⟨(R Z615 u92 92),(R u101 Z1937 101),Z3715,(R Z615 u92 92)⟩,⟨Z823,(R u101 Z2317 101),(R Z3960 u127 127),Z823⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1309 u25 25) u28 28),Z2693,Z4103⟩,⟨Z471,(R (R Z1657 u92 92) u128 128),(R u64 Z3283 64),Z471⟩,⟨Z692,(R u120 Z2043 120),Z3868,Z692⟩,⟨Z945,Z2370,Z3997,Z945⟩⟩,⟨⟨Z176,(R u85 Z1481 85),(R u120 Z2838 120),Z4124⟩,⟨Z513,Z1800,Z3452,Z513⟩,⟨Z751,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3915,Z751⟩,⟨(R Z1036 u92 92),(R Z2457 u44 44),(R Z4033 u127 127),(R Z1036 u92 92)⟩⟩,⟨⟨Z261,Z1536,(R u122 (R u121 Z2977 121) 122),Z4146⟩,⟨Z557,Z1869,Z3566,Z557⟩,⟨Z795,Z2255,Z3935,Z795⟩,⟨(R u85 Z1109 85),Z2560,Z4050,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1215 120),(R u120 Z2678 120),(R Z4078 u127 127)⟩,⟨Z397,Z1591,Z3178,Z397⟩,⟨Z619,Z1958,Z3764,Z619⟩,⟨(R u21 (R u1 Z842 1) 21),Z2341,Z3969,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1313 u25 25) u58 58),(R u101 (R u85 Z2742 85) 101),Z4107⟩,⟨Z478,Z1724,Z3322,Z478⟩,⟨Z701,(R u120 Z2049 120),Z3881,Z701⟩,⟨Z970,Z2382,Z4011,Z970⟩⟩,⟨⟨Z181,Z1501,(R u120 Z2889 120),Z4130⟩,⟨Z522,Z1814,Z3460,Z522⟩,⟨Z777,Z2203,Z3920,Z777⟩,⟨(R Z1041 u92 92),Z2468,Z4037,(R Z1041 u92 92)⟩⟩,⟨⟨Z288,Z1540,(R u122 (R u121 Z2981 121) 122),Z4152⟩,⟨Z562,(R u101 Z1890 101),Z3578,Z562⟩,⟨Z810,Z2259,Z3940,Z810⟩,⟨Z1129,(R (R Z2566 u49 49) u58 58),Z4055,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1221 120),Z2682,Z4084⟩,⟨Z403,Z1606,(R u64 Z3267 64),Z403⟩,⟨Z654,(R u101 Z1988 101),Z3783,Z654⟩,⟨Z898,Z2348,Z3978,Z898⟩⟩,⟨⟨Z156,(R (R Z1362 u25 25) u28 28),(R Z2777 u56 56),Z4114⟩,⟨Z496,Z1750,Z3337,Z496⟩,⟨Z719,(R u120 Z2053 120),Z3897,Z719⟩,⟨(R Z983 u81 81),Z2402,Z4018,(R Z983 u81 81)⟩⟩,⟨⟨Z186,Z1513,(R (R u120 Z2907 120) u128 128),Z4134⟩,⟨Z542,(R Z1842 u44 44),Z3509,Z542⟩,⟨Z782,(R Z2218 u105 105),Z3925,Z782⟩,⟨(R u85 Z1066 85),Z2479,Z4041,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1547,(R u59 (R u57 Z3002 57) 59),(R Z4161 u127 127)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1896 101),Z3653,(R (R Z588 u28 28) u44 44)⟩,⟨Z815,Z2266,Z3949,Z815⟩,⟨(R u85 Z1157 85),Z2639,Z4062,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2647,Z4068⟩,⟨Z334,Z1572,(R u59 (R u57 Z3013 57) 59),Z334⟩,⟨Z596,(R u101 Z1934 101),Z3710,Z596⟩,⟨Z820,Z2275,Z3954,Z820⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1227 120),(R u120 Z2690 120),Z4098⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1654 u92 92) u128 128),(R u64 Z3276 64),(R (R Z455 u89 89) u105 105)⟩,⟨(R Z668 u69 69),Z2011,Z3854,(R Z668 u69 69)⟩,⟨(R Z932 u81 81),Z2367,Z3985,(R Z932 u81 81)⟩⟩,⟨⟨Z172,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u120 Z2795 120),Z4121⟩,⟨Z510,Z1765,Z3436,Z510⟩,⟨Z747,Z2117,Z3908,Z747⟩,⟨(R Z1013 u28 28),Z2417,Z4027,(R Z1013 u28 28)⟩⟩,⟨⟨Z193,Z1529,(R u122 (R u121 Z2974 121) 122),Z4141⟩,⟨Z550,Z1862,Z3524,Z550⟩,⟨Z789,Z2252,Z3931,Z789⟩,⟨(R u85 Z1106 85),(R Z2487 u128 128),Z4047,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1194,Z2661,Z4072⟩,⟨Z369,Z1584,(R (R (R Z3103 u92 92) u123 123) u128 128),Z369⟩,⟨(R Z616 u92 92),(R u101 Z1939 101),Z3756,(R Z616 u92 92)⟩,⟨Z824,(R (R Z2325 u105 105) u125 125),Z3963,Z824⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2697,Z4104⟩,⟨Z472,(R (R Z1658 u92 92) u128 128),(R u64 (R Z3285 u56 56) 64),Z472⟩,⟨Z694,(R u120 Z2045 120),Z3874,Z694⟩,⟨Z962,Z2371,Z3999,Z962⟩⟩,⟨⟨Z178,(R u85 Z1487 85),(R u120 Z2839 120),Z4125⟩,⟨Z517,Z1801,Z3454,Z517⟩,⟨Z767,(R (R Z2143 u44 44) u58 58),Z3916,Z767⟩,⟨(R Z1037 u92 92),Z2463,Z4034,(R Z1037 u92 92)⟩⟩,⟨⟨Z262,Z1537,(R u122 (R u121 Z2978 121) 122),(R Z4147 u127 127)⟩,⟨Z558,Z1870,Z3568,Z558⟩,⟨Z806,Z2256,Z3937,Z806⟩,⟨(R u85 Z1110 85),(R (R Z2562 u49 49) u58 58),Z4052,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z61,Z1216,(R u120 Z2679 120),Z4080⟩,⟨Z400,Z1596,(R (R Z3183 u58 58) u61 61),Z400⟩,⟨Z621,(R u101 Z1985 101),Z3776,Z621⟩,⟨Z883,Z2342,Z3970,Z883⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1314 u28 28) u58 58),Z2753,Z4111⟩,⟨Z486,Z1726,Z3325,Z486⟩,⟨Z710,Z2050,Z3889,Z710⟩,⟨Z971,Z2388,Z4013,Z971⟩⟩,⟨⟨Z182,Z1507,(R u120 Z2897 120),Z4131⟩,⟨Z524,Z1818,Z3462,Z524⟩,⟨Z778,Z2205,Z3922,Z778⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2470,Z4038,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z289,Z1541,(R u122 (R u121 Z2982 121) 122),(R Z4153 u127 127)⟩,⟨Z565,(R u101 Z1891 101),Z3615,Z565⟩,⟨Z811,Z2260,Z3944,Z811⟩,⟨(R u21 Z1130 21),(R Z2590 u113 113),Z4056,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1222,Z2683,Z4086⟩,⟨Z404,(R Z1627 u28 28),(R u64 Z3268 64),Z404⟩,⟨Z660,(R u101 Z1995 101),Z3810,Z660⟩,⟨Z920,Z2356,Z3979,Z920⟩⟩,⟨⟨Z158,Z1384,(R u120 Z2790 120),Z4115⟩,⟨Z499,Z1751,Z3339,Z499⟩,⟨Z722,(R u120 Z2054 120),Z3901,Z722⟩,⟨(R Z985 u81 81),Z2409,Z4022,(R Z985 u81 81)⟩⟩,⟨⟨Z187,Z1518,(R (R u120 Z2909 120) u128 128),Z4136⟩,⟨Z545,(R Z1844 u44 44),Z3512,Z545⟩,⟨Z783,(R (R Z2219 u105 105) u123 123),Z3927,Z783⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2482 u128 128),Z4042,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z300,Z1551,(R u59 (R u57 Z3003 57) 59),Z4165⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1898 101),Z3656,(R (R Z589 u28 28) u44 44)⟩,⟨Z816,Z2267,Z3950,Z816⟩,⟨(R u85 Z1166 85),(R (R Z2641 u113 113) u123 123),Z4063,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2650,Z4069⟩,⟨Z335,Z1573,(R u59 (R u57 Z3014 57) 59),Z335⟩,⟨(R Z612 u92 92),(R u101 Z1935 101),Z3712,(R Z612 u92 92)⟩,⟨Z821,(R u101 Z2304 101),Z3958,Z821⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1228 120),(R u120 Z2691 120),Z4100⟩,⟨Z459,(R (R Z1655 u92 92) u128 128),(R u64 Z3277 64),Z459⟩,⟨(R Z670 u69 69),Z2029,Z3861,(R Z670 u69 69)⟩,⟨(R Z934 u81 81),Z2368,Z3993,(R Z934 u81 81)⟩⟩,⟨⟨Z173,(R (R Z1393 u89 89) u123 123),Z2799,Z4122⟩,⟨Z511,Z1796,Z3437,Z511⟩,⟨Z748,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3909,Z748⟩,⟨(R Z1015 u28 28),(R Z2432 u127 127),Z4031,(R Z1015 u28 28)⟩⟩,⟨⟨Z247,Z1530,(R u122 (R u121 Z2975 121) 122),Z4143⟩,⟨Z554,Z1865,Z3563,Z554⟩,⟨Z792,Z2253,Z3932,Z792⟩,⟨(R u85 Z1107 85),Z2541,Z4048,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,Z2663,Z4076⟩,⟨Z378,Z1585,Z3158,Z378⟩,⟨(R Z617 u92 92),(R u101 Z1940 101),Z3759,(R Z617 u92 92)⟩,⟨Z825,Z2329,Z3964,Z825⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),Z4105⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),Z3319,Z473⟩,⟨Z697,Z2046,Z3875,Z697⟩,⟨Z967,Z2375,Z4001,Z967⟩⟩,⟨⟨Z179,(R (R Z1496 u89 89) u125 125),(R Z2858 u127 127),Z4126⟩,⟨Z518,Z1808,Z3456,Z518⟩,⟨Z773,(R Z2165 u105 105),(R Z3917 u127 127),Z773⟩,⟨(R Z1039 u92 92),Z2465,Z4035,(R Z1039 u92 92)⟩⟩,⟨⟨Z285,Z1538,(R u122 (R u121 Z2979 121) 122),Z4149⟩,⟨Z559,(R u37 (R Z1888 u5 5) 37),Z3569,Z559⟩,⟨Z807,Z2257,Z3938,Z807⟩,⟨(R u85 Z1111 85),(R (R Z2563 u49 49) u58 58),Z4053,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1217 120),(R u120 Z2680 120),Z4081⟩,⟨Z401,(R Z1603 u127 127),(R (R Z3208 u125 125) u128 128),Z401⟩,⟨Z622,(R u101 Z1986 101),Z3778,Z622⟩,⟨Z894,Z2345,Z3971,Z894⟩⟩,⟨⟨Z141,(R (R Z1335 u89 89) u92 92),Z2771,Z4112⟩,⟨Z488,Z1728,Z3331,Z488⟩,⟨Z712,(R u120 Z2051 120),Z3895,Z712⟩,⟨Z980,Z2389,(R Z4015 u127 127),Z980⟩⟩,⟨⟨Z183,Z1511,(R u120 Z2901 120),(R Z4132 u127 127)⟩,⟨Z529,(R Z1839 u44 44),Z3465,Z529⟩,⟨Z779,Z2214,Z3923,Z779⟩,⟨(R u85 Z1060 85),Z2472,Z4039,(R u85 Z1060 85)⟩⟩,⟨⟨Z291,Z1542,(R u59 (R u57 Z3000 57) 59),Z4156⟩,⟨(R Z586 u28 28),(R u101 Z1894 101),Z3616,(R Z586 u28 28)⟩,⟨Z812,Z2263,Z3945,Z812⟩,⟨(R u21 Z1132 21),Z2594,Z4057,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1223 120),(R u120 Z2684 120),Z4088⟩,⟨Z405,Z1635,(R u64 Z3270 64),Z405⟩,⟨Z663,(R u101 Z1996 101),Z3813,Z663⟩,⟨Z921,Z2358,(R Z3980 u127 127),Z921⟩⟩,⟨⟨Z159,(R (R Z1388 u89 89) u92 92),(R u120 Z2791 120),Z4116⟩,⟨Z500,Z1753,Z3395,Z500⟩,⟨Z723,(R u120 Z2056 120),Z3902,Z723⟩,⟨(R Z988 u81 81),Z2412,Z4023,(R Z988 u81 81)⟩⟩,⟨⟨Z189,Z1519,(R (R u120 Z2910 120) u128 128),Z4138⟩,⟨Z546,Z1849,Z3515,Z546⟩,⟨Z784,(R (R Z2220 u105 105) u123 123),Z3928,Z784⟩,⟨(R u21 Z1080 21),(R Z2484 u128 128),Z4043,(R u21 Z1080 21)⟩⟩,⟨⟨Z305,Z1553,(R u59 (R u57 Z3010 57) 59),(R Z4166 u127 127)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3665,(R (R Z590 u28 28) u44 44)⟩,⟨Z817,Z2268,Z3951,Z817⟩,⟨(R u85 Z1167 85),(R (R Z2642 u113 113) u123 123),(R Z4064 u127 127),(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1182,Z2651,Z4070⟩,⟨(R Z349 u69 69),Z1580,(R u59 (R u57 Z3015 57) 59),(R Z349 u69 69)⟩,⟨(R Z614 u92 92),(R u101 Z1936 101),Z3713,(R Z614 u92 92)⟩,⟨Z822,(R u101 Z2311 101),Z3959,Z822⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u120 Z2692 120),(R Z4102 u127 127)⟩,⟨Z463,(R Z1656 u128 128),(R u64 Z3280 64),Z463⟩,⟨Z671,Z2042,Z3866,Z671⟩,⟨Z936,Z2369,Z3995,Z936⟩⟩,⟨⟨Z175,(R u85 Z1475 85),Z2804,(R Z4123 u127 127)⟩,⟨Z512,Z1799,Z3439,Z512⟩,⟨Z749,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3910,Z749⟩,⟨Z1019,Z2435,Z4032,Z1019⟩⟩,⟨⟨Z258,Z1533,(R u122 (R u121 Z2976 121) 122),Z4145⟩,⟨Z555,Z1866,Z3564,Z555⟩,⟨Z794,Z2254,Z3933,Z794⟩,⟨(R u85 Z1108 85),Z2554,(R Z4049 u127 127),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1213,(R u120 Z2674 120),Z4077⟩,⟨Z396,Z1587,(R u64 Z3173 64),Z396⟩,⟨Z618,(R u101 Z1941 101),Z3763,Z618⟩,⟨(R u21 (R u1 Z836 1) 21),Z2336,Z3965,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z4106⟩,⟨Z475,(R u101 (R u65 Z1698 65) 101),Z3321,Z475⟩,⟨Z700,Z2048,Z3876,Z700⟩,⟨Z969,Z2377,Z4003,Z969⟩⟩,⟨⟨Z180,Z1500,(R u120 Z2888 120),Z4128⟩,⟨Z519,Z1813,Z3458,Z519⟩,⟨Z775,Z2170,Z3918,Z775⟩,⟨(R Z1040 u92 92),Z2466,Z4036,(R Z1040 u92 92)⟩⟩,⟨⟨Z287,Z1539,(R u122 (R u121 Z2980 121) 122),Z4151⟩,⟨Z560,(R u101 Z1889 101),Z3570,Z560⟩,⟨Z809,Z2258,(R Z3939 u127 127),Z809⟩,⟨Z1128,(R (R Z2565 u49 49) u58 58),Z4054,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1219,Z2681,Z4082⟩,⟨Z402,(R Z1605 u127 127),(R u64 Z3265 64),Z402⟩,⟨Z651,(R u101 Z1987 101),Z3780,Z651⟩,⟨Z896,Z2347,Z3972,Z896⟩⟩,⟨⟨Z150,Z1341,(R Z2776 u56 56),(R Z4113 u127 127)⟩,⟨Z489,Z1749,Z3334,Z489⟩,⟨Z718,Z2052,Z3896,Z718⟩,⟨Z982,Z2392,Z4017,Z982⟩⟩,⟨⟨Z184,Z1512,(R (R u120 Z2906 120) u128 128),Z4133⟩,⟨Z541,Z1841,Z3500,Z541⟩,⟨Z781,(R (R Z2217 u105 105) u123 123),Z3924,Z781⟩,⟨(R u85 Z1062 85),Z2474,Z4040,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1546,(R u59 (R u57 Z3001 57) 59),Z4157⟩,⟨(R Z587 u44 44),(R u101 Z1895 101),Z3620,(R Z587 u44 44)⟩,⟨Z813,Z2264,Z3946,Z813⟩,⟨(R u85 Z1156 85),Z2630,Z4058,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1224 120),(R u120 Z2685 120),Z4090⟩,⟨(R u65 Z434 65),Z1640,(R u64 Z3271 64),(R u65 Z434 65)⟩,⟨(R Z665 u69 69),(R u101 Z1997 101),Z3816,(R Z665 u69 69)⟩,⟨Z925,Z2359,Z3981,Z925⟩⟩,⟨⟨Z160,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u120 Z2793 120),Z4117⟩,⟨Z503,Z1759,Z3432,Z503⟩,⟨Z724,(R u120 Z2057 120),Z3906,Z724⟩,⟨Z989,Z2413,Z4024,Z989⟩⟩,⟨⟨Z190,Z1520,(R (R u120 Z2911 120) u128 128),Z4139⟩,⟨Z547,Z1853,Z3517,Z547⟩,⟨Z786,(R (R Z2222 u105 105) u123 123),Z3929,Z786⟩,⟨(R u85 Z1103 85),(R Z2485 u128 128),Z4044,(R u85 Z1103 85)⟩⟩,⟨⟨Z308,Z1559,(R u59 (R u57 Z3011 57) 59),(R Z4167 u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1932 101),Z3668,(R (R Z591 u28 28) u44 44)⟩,⟨Z818,Z2269,Z3952,Z818⟩,⟨(R u85 Z1168 85),(R Z2643 u113 113),Z4066,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
