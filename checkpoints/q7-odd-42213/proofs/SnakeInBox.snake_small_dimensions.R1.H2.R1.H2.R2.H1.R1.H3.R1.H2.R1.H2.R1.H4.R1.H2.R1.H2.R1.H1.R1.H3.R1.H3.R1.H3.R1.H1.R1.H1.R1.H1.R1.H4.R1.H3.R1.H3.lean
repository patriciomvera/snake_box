import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766673) (lf 68725718556749) (lf 3440993)) (node (lf 9961593105863934074886) (lf 139100906021021) (lf 132506789404873) (lf 15771828248)) (node (lf 1261025489527685128) (lf 98531217821735768159698950) (lf 2040021) (lf 1925283)) (node (lf 125905424130181) (lf 53331750412305) (lf 3473689) (lf 138551351017536))) (node (node (lf 4630814725) (lf 104465886920854) (lf 1843407) (lf 3482023)) (node (lf 1220629) (lf 34638307647519) (lf 68727060930661) (lf 126454307012636)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 2105593) (lf 15302197348)) (node (lf 483373) (lf 123709085556881) (lf 3244331) (lf 16107044931))) (node (node (lf 13355901063) (lf 12953395353) (lf 1876069) (lf 3539325)) (node (lf 86321931657349) (lf 1441187619047702576) (lf 9298240007368015970476) (lf 125354929586206)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 17249018097) (lf 126455917625396)) (node (lf 15906250925) (lf 188022327394326) (lf 3350935) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 35738222026781) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 118207768879251) (lf 97926090784102505085681668) (lf 62129722695729) (lf 1335363)) (node (lf 123705863938193) (lf 5436465223) (lf 3416479) (lf 15772074038)) (node (lf 12819226767) (lf 136903762026697) (lf 3162443) (lf 138552827412566)))) (node (node (node (node (lf 1597573) (lf 16108052592) (lf 1597573) (lf 1597573)) (lf 132503030800529) (lf 121510733455517) (lf 3539297)) (node (lf 1187857) (lf 103915996946589) (lf 128108608430249) (lf 86871887822876)) (node (lf 10404369013426366930962) (lf 118210990497927) (lf 2072757) (lf 16644333688)) (node (lf 127005338443943) (lf 53331750363153) (lf 3293467) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 16711606453) (lf 14698602655) (lf 3408249)) (node (lf 46732801122323) (lf 12953575599) (lf 68727060930605) (lf 10603487262)) (node (lf 10551816850933027127318) (lf 8560226109437932765320) (lf 208915598770236) (lf 16107503728)) (node (lf 1925295) (lf 8855446076609906966728) (lf 3178801) (lf 16912449603))) (node (node (lf 13745036271623) (lf 1116998272919437480) (lf 59930162274341) (lf 10939924496)) (node (lf 7822230218758660702340) (lf 12953460897) (lf 62129856897071) (lf 136350046027806)) (node (lf 35736342732825) (lf 6241755205) (lf 17248952513) (lf 136351522422836)) (node (lf 3288719399) (lf 118761685827734) (lf 3473729) (lf 14227955796))) (node (node (lf 110512261111941) (lf 35738221977629) (lf 57731273498697) (lf 11275534360)) (node (lf 118209782161559) (lf 125907840344261) (lf 13577312605488510992432) (lf 14227767331)) (node (lf 303139) (lf 14027448519) (lf 3547567) (lf 12885450816)) (node (lf 35737416622097) (lf 136903761928345) (lf 3342667) (lf 15772418144)))) (node (node (node (node (lf 1335443) (lf 16913358972) (lf 1335443) (lf 1335443)) (lf 169328817643540) (lf 139103053717709) (lf 3539301)) (node (lf 7674566190327676371080) (lf 9298023808194401697964) (lf 132506789159081) (lf 98966515908636)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 991335) (lf 12215189558)) (node (lf 127005875298439) (lf 132505178595529) (lf 3178789) (lf 15033983072))) (node (node (lf 2617434119) (lf 12282306713) (lf 1761439) (lf 3506553)) (node (lf 29138736029701) (lf 12819325087) (lf 110016824868412175078228012) (lf 100066161770526)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 1153060608667254972) (lf 105565196386356)) (node (lf 3288703013) (lf 186923151433796) (lf 3506485) (lf 123158724870216))) (node (node (lf 40133852274697) (lf 4228358203) (lf 13134568226422339960868) (lf 13087408144)) (node (lf 47830433718291) (lf 581699) (lf 132507192058063) (lf 12080021539)) (node (lf 53328528744465) (lf 15906513101) (lf 3187075) (lf 13087719478)) (node (lf 3154436111) (lf 119311441764505) (lf 3178821) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 68723839311901) (lf 62129454227529) (lf 10201096216)) (node (lf 118209782210711) (lf 117111747289221) (lf 9445818464107210014928) (lf 15033172003)) (node (lf 1351717) (lf 1695943) (lf 3326217) (lf 117660629778496)) (node (lf 62126769446929) (lf 53332555817045) (lf 3473749) (lf 126459138850916)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 1843419) (lf 3285391)) (node (lf 7674638256168252833928) (lf 35738356211759) (lf 909419) (lf 109961632350236)) (node (lf 8117288054694580748428) (lf 57729796874249) (lf 843831) (lf 13423149128)) (node (lf 15637749925) (lf 123709085556937) (lf 3326245) (lf 15436636262))) (node (node (lf 11208302727) (lf 16711688373) (lf 193520556802080) (lf 3391869)) (node (lf 46732801122309) (lf 12819226783) (lf 132507057627309) (lf 109961766567966)) (node (lf 35736342749213) (lf 1925325) (lf 17249050873) (lf 116560312827956)) (node (lf 7315234853) (lf 14564368581) (lf 3277117) (lf 15772221512))) (node (node (lf 110510650499207) (lf 12819325083) (lf 131407143297191) (lf 9664552976)) (node (lf 30238247673863) (lf 55531042054213) (lf 16040911055) (lf 12885426211)) (node (lf 88521357631633) (lf 13758931085) (lf 3260675) (lf 123157516910646)) (node (lf 11879702671) (lf 119311441666201) (lf 3408201) (lf 14362173526))) (node (node (lf 112710479126669) (lf 95509714816837451367415836) (lf 136904835916005) (lf 117657945423896)) (node (lf 1253401) (lf 47834058006599) (lf 9445818464106941382832) (lf 15435874339)) (node (lf 10773132750418740527108) (lf 1712209) (lf 3277079) (lf 12885778496)) (node (lf 132503030849705) (lf 68725987057749) (lf 3277149) (lf 136354743648356))))) (node (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 132504104607917) (lf 68725718556701) (lf 3473761)) (node (lf 87420906365063) (lf 106115557073053) (lf 132506789404841) (lf 131951596797976)) (node (lf 1261025489527668744) (lf 118211393167559) (lf 2039989) (lf 16107044899)) (node (lf 1368103) (lf 53331750395977) (lf 3490073) (lf 13422362691))) (node (node (lf 11074084997) (lf 12953510069) (lf 15101190303) (lf 3539313)) (node (lf 15944596496403) (lf 11732412989545260630046) (lf 62129722662989) (lf 15771861020)) (node (lf 34636696838159) (lf 114912455598217) (lf 2072701) (lf 15436415078)) (node (lf 10994736881380318609442) (lf 132505178579089) (lf 3260715) (lf 16107724912))) (node (node (lf 13356032135) (lf 16711688361) (lf 59930430971973) (lf 3383707)) (node (lf 117108525703317) (lf 1441187619047702560) (lf 9298226494919463764140) (lf 126454441230366)) (node (lf 35736342749201) (lf 1679437) (lf 17249018081) (lf 12080472116)) (node (lf 15906349229) (lf 14564384967) (lf 3375425) (lf 123159530176596))) (node (node (lf 110510650499205) (lf 68723839311931) (lf 1908841) (lf 86871619387416)) (node (lf 100615985504407) (lf 97926681079912863791333380) (lf 62129722499121) (lf 1597603)) (node (lf 123708011454621) (lf 7449747535) (lf 3449251) (lf 131953610063926)) (node (lf 16040452239) (lf 136903762026649) (lf 3244363) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 16643981419) (lf 1204359) (lf 1204359)) (lf 132504104607889) (lf 139103053766813) (lf 3391845)) (node (lf 82209907429036952849072136) (lf 139100905971869) (lf 132506789388457) (lf 10469269532)) (node (lf 87421711769747) (lf 127007083520135) (lf 1876181) (lf 16912449571)) (node (lf 100616656707719) (lf 62127843385361) (lf 3440925) (lf 14362001475))) (node (node (lf 1543577607) (lf 12953510057) (lf 1794207) (lf 3424633)) (node (lf 15944596496389) (lf 12953575583) (lf 68726792429645) (lf 10940039198)) (node (lf 10551816850933027127310) (lf 8560262138234951729288) (lf 208915598639164) (lf 16644374648)) (node (lf 1925307) (lf 8855446076609906966672) (lf 3326257) (lf 16913031292))) (node (node (lf 40133852209159) (lf 1116998272919437464) (lf 1603340847951945796) (lf 11275468816)) (node (lf 1237015) (lf 9445602264933595480224) (lf 62129856700463) (lf 138549069316126)) (node (lf 53328528777241) (lf 7315628109) (lf 141303956250817) (lf 138550545711156)) (node (lf 4228259887) (lf 123709622509781) (lf 3506497) (lf 15772319828))) (node (node (lf 92919001391241) (lf 68723839311925) (lf 66528037642343) (lf 98966247473176)) (node (lf 100615985488019) (lf 112713432342661) (lf 13577312605488510795824) (lf 14228414548)) (node (lf 319523) (lf 1712335) (lf 3383707) (lf 13087801408)) (node (lf 62126769446959) (lf 9150593986187843240088) (lf 3375445) (lf 131956428636256)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 169328347742228) (lf 121510330736797) (lf 3178861)) (node (lf 7674638247921714299016) (lf 1564735) (lf 136904835670185) (lf 100066027552796)) (node (lf 981886983952621714) (lf 8486430125394151096454) (lf 991319) (lf 12886278208)) (node (lf 6715398561535624495238) (lf 114912858284177) (lf 3195173) (lf 15301640259))) (node (node (lf 4764917767) (lf 16711606441) (lf 1695903) (lf 3539321)) (node (lf 46730922074117) (lf 105015642808479) (lf 132507057823949) (lf 105563719991326)) (node (lf 7010483411371519295630) (lf 1695949) (lf 2105583) (lf 12080144436)) (node (lf 4094042157) (lf 186923151433748) (lf 3522869) (lf 125357748158536))) (node (node (lf 9739988966106397196292) (lf 4094124059) (lf 1062977070777794724) (lf 109960827043856)) (node (lf 17044108140551) (lf 1614019) (lf 132507192058031) (lf 12080930868)) (node (lf 53330676293657) (lf 14027432077) (lf 3195139) (lf 109963377180726)) (node (lf 7449600047) (lf 123709622509769) (lf 3227973) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 66527500738633) (lf 13087473688)) (node (lf 118209782145159) (lf 8412634141899923931268) (lf 9445818464107210014896) (lf 15033720928)) (node (lf 29140078338053) (lf 16040714439) (lf 3326223) (lf 123158187999296)) (node (lf 11215908654132681342992) (lf 68725987057755) (lf 3490133) (lf 15301697636)))) (node (node (node (lf 4630585349) (lf 4228309015) (lf 15101288607) (lf 3408241)) (node (lf 1812127763) (lf 35738356211743) (lf 1941739) (lf 117658213859356)) (node (lf 8117414157133615939732) (lf 12101532530700077023300) (lf 712759) (lf 14228455508)) (node (lf 11879653513) (lf 132505178579145) (lf 3211559) (lf 876611))) (node (node (lf 13355786375) (lf 12148088985) (lf 193520556703776) (lf 3416479)) (node (lf 86321931657363) (lf 7084410014100092207262) (lf 139104127590605) (lf 116558836432926)) (node (lf 53328528793629) (lf 1695939) (lf 17249050865) (lf 117659824472116)) (node (lf 4094009357) (lf 14564368533) (lf 3211583) (lf 131954818023496))) (node (node (lf 92919001325703) (lf 104466222637210) (lf 130857454854342) (lf 15771762704)) (node (lf 47830433718279) (lf 55530236715013) (lf 16040911023) (lf 12886237248)) (node (lf 106113677910173) (lf 15906480269) (lf 3293443) (lf 125356540198966)) (node (lf 12819226791) (lf 136903762043033) (lf 3424585) (lf 15772336214))) (node (node (lf 112710479093893) (lf 106115557187741) (lf 128108608659657) (lf 123155503644696)) (node (lf 18143619768341) (lf 56630151028807) (lf 9445818463007429755056) (lf 15436374118)) (node (lf 10773348923200854310916) (lf 53331750412361) (lf 3375385) (lf 15772155968)) (node (lf 106114751783057) (lf 53332555767837) (lf 3318163) (lf 138553766936676))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 106114751733905) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 96217938927759) (lf 139101174472877) (lf 136904835915977) (lf 136349643374616)) (node (lf 10268876937) (lf 127007486189767) (lf 2072805) (lf 16107462768)) (node (lf 10847144907794593103878) (lf 62128917192781) (lf 3522841) (lf 13423370312))) (node (node (lf 13221568645) (lf 12282405033) (lf 1843359) (lf 3252619)) (node (lf 29138736029715) (lf 12953575611) (lf 62129722662957) (lf 136349911810076)) (node (lf 86440483642843358226989070) (lf 8560262142083443769540) (lf 68726792364093) (lf 1376363)) (node (lf 1433773) (lf 132506252353737) (lf 3309867) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 16711688345) (lf 59930430971941) (lf 83572547584016)) (node (lf 117108525670533) (lf 1441187619047604256) (lf 1957999) (lf 15771877406)) (node (lf 53328528793617) (lf 5436448837) (lf 17249018049) (lf 15772057652)) (node (lf 15906218125) (lf 14564384919) (lf 3408193) (lf 125358553464916))) (node (node (lf 92919001325701) (lf 68723570860085) (lf 62129454243941) (lf 10200834072)) (node (lf 118208171548823) (lf 97926681115943859833552900) (lf 62129454063665) (lf 13422362659)) (node (lf 8265006124671624741008) (lf 5436465167) (lf 3482023) (lf 136351656640566)) (node (lf 8781505959783715618958) (lf 136904298930377) (lf 3260747) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 16644923512) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 123709890928845) (lf 3424613)) (node (lf 82209907429036952849055752) (lf 139100905906333) (lf 128108474212521) (lf 10940022812)) (node (lf 102815008792731) (lf 127008023109831) (lf 1876149) (lf 16912769148)) (node (lf 127005875314855) (lf 62128917192721) (lf 3359007) (lf 14362894422))) (node (node (lf 4764803079) (lf 12953510041) (lf 1761487) (lf 3449251)) (node (lf 29139004497941) (lf 105015911309471) (lf 68726792429613) (lf 11275583518)) (node (lf 10551816850933027094542) (lf 8560262142083443769480) (lf 1711436585126035516) (lf 16912810108)) (node (lf 1053944579064430754) (lf 1744981) (lf 3391797) (lf 116561655005256))) (node (node (lf 13745036271621) (lf 1116998272785121432) (lf 1603340847951945764) (lf 98965710602256)) (node (lf 17044108140563) (lf 1597507) (lf 13503516619794991923246) (lf 1376291)) (node (lf 53330676293661) (lf 14027432133) (lf 9482761497348356702400) (lf 105565330604086)) (node (lf 3288719375) (lf 119311441764553) (lf 3522881) (lf 131955623329876))) (node (node (lf 110511187435657) (lf 35738221912093) (lf 66527500755017) (lf 100065759117336)) (node (lf 118209782145171) (lf 117111478853765) (lf 13577312605488242360368) (lf 14362001443)) (node (lf 1351843) (lf 16040730831) (lf 3178761) (lf 109964048269376)) (node (lf 35737416605713) (lf 1810651) (lf 3391829) (lf 136354475212896)))) (node (node (node (node (lf 873787397950718084) (lf 138554572243056) (lf 873787397950718084) (lf 873787397950718084)) (lf 1387141674136010772) (lf 139103053652125) (lf 3309933)) (node (lf 7674638256168252850316) (lf 35738356244535) (lf 1925227) (lf 105563585773596)) (node (lf 1286173) (lf 8486466157489704943750) (lf 991287) (lf 1376323)) (node (lf 11879653543) (lf 132506252353743) (lf 3227941) (lf 15302418532))) (node (node (lf 9597689991) (lf 16711606425) (lf 1843297) (lf 3187075)) (node (lf 46732801155093) (lf 12819292335) (lf 132507057823917) (lf 10603749406)) (node (lf 1318945) (lf 1679555) (lf 1958079) (lf 13087703092)) (node (lf 7315267629) (lf 186922681532436) (lf 3359031) (lf 126457259802696))) (node (node (lf 9740205138888510980100) (lf 12819341499) (lf 1892455) (lf 117657408552976)) (node (lf 30238650343447) (lf 1630403) (lf 16175194319) (lf 12214255651)) (node (lf 53330676293649) (lf 14832738501) (lf 3227907) (lf 116560447045686)) (node (lf 11879702695) (lf 136904298930391) (lf 3293509) (lf 125358687682646))) (node (node (lf 112709673787525) (lf 68723570810909) (lf 66528037642313) (lf 109961363914776)) (node (lf 6715326495144419672198) (lf 8412670172895966150788) (lf 8892402629997261095088) (lf 15301640227)) (node (lf 55528894341157) (lf 1958095) (lf 3522833) (lf 125357211287616)) (node (lf 11216124826914795126800) (lf 68725718605909) (lf 3539285) (lf 15772450916)))) (node (node (node (lf 2483200005) (lf 1396149973036613654) (lf 15101255887) (lf 3441009)) (node (lf 10134659219) (lf 35738356146207) (lf 1958123) (lf 123155772080156)) (node (lf 8117414157133615939724) (lf 12101532526851584983048) (lf 2039929) (lf 14362673238)) (node (lf 15637815465) (lf 114912724066449) (lf 3162411) (lf 1925187))) (node (node (lf 11208351879) (lf 16711590057) (lf 1585320401323032608) (lf 3441021)) (node (lf 117108257235091) (lf 1581121) (lf 130307497500845) (lf 117658348077086)) (node (lf 18144022437905) (lf 1925327) (lf 17249050849) (lf 123157382692916)) (node (lf 12685025453) (lf 990910679573102740) (lf 3277119) (lf 136352864600136))) (node (node (lf 110512261111943) (lf 1548349) (lf 130857454854310) (lf 131951059927056)) (node (lf 47832447000599) (lf 55531042086981) (lf 1974385) (lf 548899)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 3326211) (lf 126456051843126)) (node (lf 11745419407) (lf 123709622493385) (lf 3457353) (lf 131955757547606))) (node (node (lf 112711552966797) (lf 139101174472891) (lf 128108608659625) (lf 125354526933016)) (node (lf 13745439023113) (lf 56630687899719) (lf 2072825) (lf 1925155)) (node (lf 95119098552453) (lf 62127843434569) (lf 3408153) (lf 131954281152576)) (node (lf 97318390276241) (lf 68725987057741) (lf 3375457) (lf 15435915366))))) (node (node (node (node (node (lf 1335429) (lf 16107044971) (lf 1335429) (lf 1335429)) (lf 132504104607913) (lf 139103053766869) (lf 3514795)) (node (lf 927837191354310790) (lf 139101174472861) (lf 136904835915945) (lf 138548666662936)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 2072789) (lf 16643981347)) (node (lf 100617059377319) (lf 62128917192777) (lf 3277083) (lf 14227767363))) (node (node (lf 11074117765) (lf 12282405017) (lf 1794263) (lf 3375481)) (node (lf 46730922074131) (lf 12953575607) (lf 68727060930637) (lf 138548935098396)) (node (lf 10551681742394114621454) (lf 7969930299079227113608) (lf 208915598770268) (lf 1925288)) (node (lf 1532077) (lf 123709085524113) (lf 3326251) (lf 16644595832))) (node (node (lf 1122313) (lf 16711491737) (lf 57731139018789) (lf 86871082516496)) (node (lf 6641530511650192507012) (lf 1441187618913386528) (lf 62129856897103) (lf 131951999451166)) (node (lf 53330676293663) (lf 6241787981) (lf 17248952545) (lf 131953475846196)) (node (lf 8707709976289488437388) (lf 14430036119) (lf 3440961) (lf 126458065109076))) (node (node (lf 110511187370117) (lf 35738221977645) (lf 66527500755045) (lf 10939990040)) (node (lf 118207768879239) (lf 117111747322053) (lf 13577312605488510992464) (lf 13423108168)) (node (lf 1335331) (lf 7449731143) (lf 3514795) (lf 138550679928886)) (node (lf 1450033) (lf 136904298930329) (lf 3293515) (lf 15033262176)))) (node (node (node (node (lf 1597575) (lf 16912449643) (lf 1597575) (lf 1597575)) (lf 169328817643556) (lf 123709890863261) (lf 3457381)) (node (lf 6493974569610265067656) (lf 7084401006900703232156) (lf 136905372803273) (lf 11275567132)) (node (lf 102814874558611) (lf 127008023044231) (lf 1745077) (lf 12080971828)) (node (lf 127005875364007) (lf 123709085573321) (lf 3522847) (lf 15033172035))) (node (node (lf 2617368583) (lf 16711688375) (lf 14430101663) (lf 3473785)) (node (lf 46731190542357) (lf 12819325111) (lf 110016382146554406048989228) (lf 98966650126366)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 1711436585126035516) (lf 100067638165556)) (node (lf 1417261) (lf 51132995510293) (lf 3424565) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 1531963) (lf 1603338648727093284) (lf 100065222246416)) (node (lf 30238247673875) (lf 565315) (lf 16175194343) (lf 1376419)) (node (lf 35736342700049) (lf 14832771277) (lf 3162371) (lf 12214362166)) (node (lf 7449485359) (lf 136903762043093) (lf 3547567) (lf 136353669906516))) (node (node (lf 110512261177481) (lf 68723839311917) (lf 66528037642341) (lf 105563317338136)) (node (lf 100615985488007) (lf 125907571875973) (lf 13577312604388730732592) (lf 14362632278)) (node (lf 1368227) (lf 14027448463) (lf 3211529) (lf 116561118134336)) (node (lf 62126769446957) (lf 1810525) (lf 3424597) (lf 138553498501216)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 1387141674136010772) (lf 15101288663) (lf 3244399)) (node (lf 7674638256168252850312) (lf 35738356244511) (lf 893035) (lf 13087506460)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 843863) (lf 1597608)) (node (lf 11342766217) (lf 132505178595473) (lf 3309861) (lf 15435874371))) (node (node (lf 10134560903) (lf 12953493673) (lf 193520556802128) (lf 3219847)) (node (lf 46732801187861) (lf 12819292319) (lf 139104396091597) (lf 13087522846)) (node (lf 18144022470681) (lf 1794253) (lf 17181819070) (lf 109963242962996)) (node (lf 4094009381) (lf 1531274456545656852) (lf 3522871) (lf 13422649416))) (node (node (lf 84122371432583) (lf 12685107355) (lf 128108608413863) (lf 123154966773776)) (node (lf 47830836387863) (lf 1613893) (lf 16175194287) (lf 12215148598)) (node (lf 88521357631641) (lf 15906480325) (lf 3252619) (lf 117659958689846)) (node (lf 12819243183) (lf 136903762043081) (lf 3342663) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 95509714830349899919622172) (lf 132506789404901) (lf 116558433779736)) (node (lf 7896026205551489900678) (lf 1630279) (lf 9445818464107209818288) (lf 15302156388)) (node (lf 55528894275589) (lf 16040714383) (lf 3211543) (lf 126456722931776)) (node (lf 97318524493969) (lf 53332555767885) (lf 3359063) (lf 131956697071716)))) (node (node (node (lf 4630683653) (lf 12819292327) (lf 1843415) (lf 3457393)) (node (lf 84672462880915) (lf 34638576148511) (lf 1941613) (lf 125354795368476)) (node (lf 8117414155484147122316) (lf 12101532530700077023240) (lf 25233924200) (lf 15033761888)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 3195179) (lf 1597547))) (node (node (lf 11208417415) (lf 16711590041) (lf 9445746396616225063072) (lf 3506557)) (node (lf 117108525670547) (lf 11806208975238779502624) (lf 8855504637150434525356) (lf 123155906297886)) (node (lf 35736342749209) (lf 1794243) (lf 17249050817) (lf 125356405981236)) (node (lf 11879686285) (lf 1761367) (lf 3326271) (lf 138551887888456))) (node (node (lf 84122371432581) (lf 35738222026805) (lf 127558852591782) (lf 136349106503696)) (node (lf 84023517546408279781031942) (lf 55531042021381) (lf 62129722695761) (lf 1597475)) (node (lf 106113677893777) (lf 1695823) (lf 3350935) (lf 12214689846)) (node (lf 16040452263) (lf 136904298930389) (lf 3490121) (lf 136353804124246))) (node (node (lf 1171471) (lf 103916399665309) (lf 136905372803303) (lf 126454038577176)) (node (lf 1261025489527685140) (lf 47833655336967) (lf 2040037) (lf 1335403)) (node (lf 125905692598437) (lf 62128917192783) (lf 3424537) (lf 136352327729216)) (node (lf 132503030833321) (lf 68725987057693) (lf 3408225) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4e609c829b0585 0x20662bf862d0c01 0x206e2b1863d0a4d 0xa9615282a90359) (w 0x182a154c4890651 0x17dc1e043298c76 0x2076080857b0ad6 0x17da40fc0b50421)) (q (w 0x190c2da48218c86 0x18e2412c57b1047 0x20a62ff88278c76 0x47a415c4390a4e) (w 0x882416c35906aa 0x6b415a853703be 0x20be2988281051a 0x153c2a8859102f5))) (q (q (w 0x95c08948318002 0xd02419c1190242 0x84241ac4210832 0xf0241bc269015a) (w 0x91c389483981ae 0x13f43a5483b8efe 0x140c2848816907b 0x16bc316858a907f)) (q (w 0x210631d85c48b17 0x1e02421c2451075 0x1caa422c5450a72 0x20ee41d88430482) (w 0x1caa423c6430bf9 0x16ba424c23b047e 0x10c4357484b8c5a 0x10ea427c73b109b)))) (q (q (q (w 0x21462e585670c0a 0x211440b853f0efd 0x215631d85ec90a7 0x8c43a648578bfe) (w 0x90438848598e26 0x19ba42cc859045a 0x216433686690456 0x211e42385f690b7)) (q (w 0x21762b085ff0879 0x63422f485f8bda 0x117a431c30710c3 0x218c3344865860e) (w 0x19b433f86790cea 0x21a6303860490cf 0x21042d6486b8b96 0x219a15fc2bf10db))) (q (q (w 0x19fc33a86690912 0x21be18383c890cf 0x19a433782430d09 0x18b42f748719076) (w 0x1c3c123874890e7 0x119c3f148499092 0x21de41185c290eb 0xb1243cc2e70779)) (q (w 0x14e43df487b8526 0x21fe28387ce90fb 0x17ec2f3488189fa 0x220e0d183310b4a) (w 0x169a442c3090029 0x1ab22d3c1a30abe 0x8c4397415782ae 0x89c38848878e1e))))) (q (q (q (q (w 0xcb2113c8870476 0x16b2443c32b069a 0x1e9c00a48898c76 0x91c3b247a78e12) (w 0x12dc298488b8462 0x181c2d8488d882a 0x17c2448c5f3111f 0xef2307c60f0c42)) (q (w 0x224e1738413017e 0x6b244ac18d08c1 0x17b41da4897855e 0x217c1db48998ac2) (w 0x226e30385f290bf 0x18aa442c2d51109 0x22762e3862b8c5a 0xd022d2c5a50345))) (q (q (w 0xcbc1968355060a 0xd541a043058912 0x227e21f837107da 0x1ade35586b70029) (w 0x844425c84b0c79 0x9d4451c52b1143 0x14aa452c0ad07fe 0xffc29548a79096)) (q (w 0x22ae20988789153 0x872456c2470e39 0x1dba43bc2c310ee 0x217431c48af8a8a) (w 0x210431c485d8a5e 0x83a459c2c31163 0x63438d484b9096 0x22de123871a916b)))) (q (q (q (w 0x22e633682330cd1 0x198a45dc51b0cd9 0x63445d48bd828e 0x176a45fc6790cd2) (w 0x230e30088c18c5a 0x231e21d88c5863e 0x23262b086390a55 0x10f4465c8290a55)) (q (w 0x158431c8528919b 0x1584305844a919f 0x234618d85d90c17 0xc6c2f6863b0bb1) (w 0x215c1d848d38762 0xa0414681ac91ab 0x15762af855c8503 0x11c42afc5410d05))) (q (q (w 0x17b41d848d78cfa 0x13fc46b48d98ac2 0x19f416c88d291af 0xfe417b88d709fe) (w 0x157a469c6770d0e 0x14e428088d3070e 0x19d418388be8abf 0x2dc1d9455f8abe)) (q (w 0x13c434148bf87f6 0x158c2f783b091a7 0x234a46bc52b0c7a 0x149c1bc8387093e) (w 0x158c2ff863d087a 0xec42f685ef0ac2 0x198c16c8871028e 0x19e418384310cea)))))) (q (q (q (q (q (w 0xfe40c6866d0a36 0x13fc33e85010cee 0x147422b84590abe 0x157e27e86870cd2) (w 0x1cbc469c51b0e75 0x15ac2da821c91b7 0x50406a84390bfa 0x1cbc46984310d5e)) (q (w 0xa4c1fc81830a06 0x1dd416c876c8bfb 0x237642b843891a7 0x1ac416c8141076e) (w 0x237e1fc875b0ea6 0x207c06a826b0d65 0x159c2da85b1043a 0xecc2f585f30ad6))) (q (q (w 0xc1c218824311be 0x64c14983f90306 0x2d4021816f03b6 0xaac35e48df8bfa) (w 0x146c13580d50ee2 0x16d4149881f043a 0x159c2d885eb0ad6 0x54c21c45678be6)) (q (w 0x1ac4155874d0b6b 0x17fc2b387571072 0x17b42b585610bee 0xbdc1d983f90bd6) (w 0x237a155c0b507f2 0x60c2fe82ab09fe 0x15ae28d87708557 0x1d322f5c2430e39)))) (q (q (q (w 0x17f63b885f78a36 0x20e63ad84a10ec5 0x157c22c82ab0a6d 0x22ce459852a8557) (w 0x21b6108886d0585 0x17bc46fc0b50765 0x10f2470c63d0ac6 0x12e41a048e3870e)) (q (w 0xb5427c84f306d2 0x239628d872e86d3 0x14da473c8cb0871 0x70427848e9843e) (w 0x23a415548eb89f2 0xdc418842ab88b2 0x23be28087c091db 0x1dbc06a826b10ed))) (q (q (w 0x90c28087550e72 0x76c10f8193047a 0x5bc0a085370526 0x1aea43bc0430306) (w 0x21dc47785010862 0x21de16a88ec8d77 0x22d645a851b0ea9 0x1aee22c86bb0a02)) (q (w 0x23ae27888eb0985 0x7560ea81950325 0xaae2af82ab0d75 0xb1c35dc8b10a51) (w 0x181c2ef48ed84d6 0x16162b485848bbf 0x25a477c38d0875 0xb641d848f1810e))))) (q (q (q (q (w 0x23d6057869091e7 0x207a47bc8730c79 0xeca453c26b114e 0x14ac47cc63f1136) (w 0x23ee05a83f904d6 0x15562ab85550001 0x130a2abc8e10a4d 0x130e27984f906a2)) (q (w 0x238639b82d90e7d 0x1c3a47ec26b1145 0xb643a948ff914e 0x79c16249018eb6) (w 0x16de2b485b69207 0x84a482c10d0239 0x15a42d94907816a 0x155e25085568ad3))) (q (q (w 0x1c3a484c22f0e25 0x23fc389490b8486 0x24361fc854511ff 0x17fc2b085ed0765) (w 0x11c41c3831a921f 0x17c42b285dd0eda 0x1dd4469877d076e 0x2d445385410a8a)) (q (w 0xfe4183855f05ee 0x68a2b2c4ff0556 0x206c2f745a18b42 0x17c647c85268bdf) (w 0x178c198481b87f2 0xa2413f81ac8bc7 0xa26458852e84ff 0x180c30fc6210c3d)))) (q (q (q (w 0x23e621886b291a7 0xc6a488c1530282 0x230e238843d1186 0x1c84489c38705b2) (w 0x150438c89110e52 0xbdc11e83f90a8a 0xe1c4614911860e 0x1504398874702a6)) (q (w 0x1cdc39f88e10a8a 0xfe427f85651222 0xc1c2af82f70556 0xb64238831a8acb) (w 0x244629c87fa9187 0x245629c85411029 0x176248bc4fd0f7d 0x10ac15d49199132))) (q (q (w 0xda626181a706d2 0xda440a83871185 0x6543a580b51232 0x64c16c823d0486) (w 0x76c10f88110ff6 0xbdc48b853709fa 0x116422b804302de 0xb641da421f860e)) (q (w 0x158c300843a86d3 0xe1c0a988c30bb6 0x21f417b8845122a 0x13fc183821f1222) (w 0x16b431d857c843f 0x177631085dc8ac7 0x194a310c0b511e9 0x48231dc387071a))))))) (q (q (q (q (q (q (w 0x171c162465380e6 0x40c40c843c908b 0x54c0a5869490fb 0x157c2b2821e9187) (w 0x159642a857c843f 0x153c00048f5876a 0x634396454f8aa2 0x244628d87668aa3)) (q (w 0x154610f87e10aa2 0x14da48ac3fb0871 0x140c4864917854e 0x155c3ee490d831a) (w 0x1f5445387710a96 0x13fc28183f90e76 0x146c2a2874c8aaf 0x155c47283f9114e))) (q (q (w 0x10e22abc503121a 0x243631c85610bfe 0x15961d9856501fd 0x1dc248cc169120d) (w 0xfe4453891b8bd6 0x87c2ab82aa923b 0x1c4a10fc5510abe 0x18b42bf4551831a)) (q (w 0x15fe07f85c70aaf 0x146c388491f858a 0x248e0ed85369243 0x5bc0ea49258326) (w 0x17b642085ec83ab 0x1ac210fc4fd043d 0x11c080484181ae 0x15842d68210924f)))) (q (q (q (w 0x2486490871c8b5b 0x2332494c51b0e39 0x2c408148cd870e 0x22d610f88b49257) (w 0x10ea496c26b0a51 0x14a431c85610bfe 0x1284457815304d6 0x1f341c384ff0f8a)) (q (w 0x1f0418387ad0a82 0x1f4439c82ab116a 0x140c27e821f0abe 0x223c108421f8a02) (w 0x157e07f85830557 0x15861e088470875 0x1cb231cc0a501fd 0x42c04f488f89fa))) (q (q (w 0x15443a648af817e 0x22d648887e08aa3 0x1c3a497c2330e1d 0x10e2498c2330a06) (w 0xea2302c6070c0a 0x574047809700f2 0x24d6435843c9267 0x87c49bc51d1091)) (q (w 0x24ee11a821e9273 0x25c04783530751 0x87c123872c86a7 0x2dc451493d89fa) (w 0x2841d948a384ea 0x25061238192927f 0x250e25482730a51 0x250212bc2570521))))) (q (q (q (q (w 0xaac2f94291846a 0x7c432742ab8766 0x8d412387108be7 0x87c456821f0a36) (w 0x1ae41c386c6915b 0x232c21b8439028e 0x9ac2a083f90862 0xc1c28088b71086)) (q (w 0x24f410f851d115a 0x5bc4a048439272 0x24ec491821f0086 0xa4210fc4591086) (w 0x10c0b7853703b6 0xa461f2871e83b7 0x210e021816f1249 0x1d64456c51b0fa5))) (q (q (w 0x22d627e88b4916f 0x7c41da85ed0589 0x146c3aa87630c9e 0x159c1da45ed8526) (w 0x17b433c87c10eae 0x2842fe88b511b6 0x4d400a8093013e 0x10fc16b82eb06b2)) (q (w 0x20d41cc8305065e 0x69c0d582590986 0xaec04384fd09fe 0xf9420c842501ee) (w 0x140429b816f0306 0x90c0cb83710622 0x754421823d0312 0x10c16a845908ae)))) (q (q (q (w 0x3fa07bc21f116e 0x4fc05a821d104a 0x1cf43b987c301aa 0x10c420f86bf0eb2) (w 0x75645085288357 0x96625080b504d6 0xa4c28081830355 0x107c33d41838a6e)) (q (w 0x90c07b81830357 0x87c22c8843047a 0x1d6207bc45911d2 0x76c07b41838a36) (w 0x18f429440f788b2 0x76e13585af0c5a 0xb1a182c2d70779 0x100c45143598afe))) (q (q (w 0xb642f783b088af 0x128429444598942 0x18b4306844a8987 0xb642b3c5290c7a) (w 0x128418387b108e2 0x6343ac88ad04d6 0x1f8c28087c30e3e 0x1cf42a087eb09fe)) (q (w 0x1fbc2a287730a06 0x87c07b85390a86 0x173c2d9821281ef 0x13e41a884f28a73) (w 0x16be0ee80868a8b 0xf222d9c4030765 0x3b43d345ed81da 0x9ec14181ac8bdf)))))) (q (q (q (q (q (w 0xa0e316861c84f7 0x112a2fec8f70a59 0xa0c2ed460d8c1e 0x96e086825a8507) (w 0x22edc03b08bd 0x144c3ed455d8aba 0x25e04180968c1f 0xcb215ac2b5112d)) (q (w 0x173c2e6461d8616 0x18b61c584ee8b9b 0x9f6142827d0359 0x163a2d9c0b70b65) (w 0xf42d7458f8b9e 0xc5616a8314807b 0xc42189c2d50625 0xb4c17a431185aa))) (q (q (w 0xbce16982f285eb 0x12fa0c9c16f0325 0x126c26044bf8936 0x12c624b84b08937) (w 0x612257c497095d 0xb3c172416b82d6 0xb8e16782e2830b 0x5e2172c2d10601)) (q (w 0xb3c170417982d2 0xc0624c84cc85c3 0x227a0bdc16902f5 0x5a441844c185a6) (w 0x156e2ad8000899b 0x22a9c5530001 0x16740d140018ab2 0x16762cf81a28ab3)))) (q (q (q (w 0xcc20d1c5a30345 0x1794198459f8bc2 0x16be2f383308b47 0x1632198c5e90661) (w 0x181c2c1458d8c86 0x15d62e785748b07 0x167a2acc6350ab1 0x18dc2c9459f8c6a)) (q (w 0x154e31b85528b27 0x16522cec6370b39 0x18942e945958c4a 0x630c80008b9f) (w 0x168a0d1c6190345 0x17ec2c445a38c32 0x174e2fd85d48b13 0x16ba2adc5fb0ab5))) (q (q (w 0x17042df45af8bf6 0x15ce2e085728b7f 0x15c22ccc5c10b31 0x17042d545718b82) (w 0xcee19d80148b57 0x52169c2d30029 0x1e7c00a45c18dbe 0xb3616680148bab)) (q (w 0x5216ac2d50029 0xcfc00a4335866a 0x178638b8014867f 0x522f2c7950029) (w 0x1e2400a45e78f0a 0x17ee3b580148bd3 0x52303c7ab0029 0x1e3400a46198f46))))) (q (q (q (q (w 0x18d63a880148c4b 0x5231bc7990029 0x1e4400a46438ce6 0x1b7e39a80148ce7) (w 0x52328c6510029 0x4c1a040158d2e 0x1a5e37183408027 0xd02004c0090681)) (q (w 0x1c0434b400f801e 0x17060b385c08683 0xb322eac6ff0ba9 0x1b3c2f042cd8dc2) (w 0x179637b85e48bc3 0x17a22f3c6e70bcd 0x1b6c2fd45e98dd6 0x181e38686068bf7))) (q (q (w 0x189230cc7050c31 0x1b5c31a46258dde 0x18de37d86368c6b 0x19ca321c6670c85) (w 0x1b4c36f46738de6 0x192632486508d2f 0x1e9a00ac68d0029 0x2034004800f0026)) (q (w 0x12cc1cf84f08ca3 0x12ce44e82c2873f 0x18b60f884a10c59 0x1a3624184cf09e5) (w 0x1b7e3a3846f0e7d 0x1b8e3ad846f0ec5 0x1b0636084730d71 0x1c0623784750f65)))) (q (q (q (w 0x1c5e3ad84730ea5 0x1cd63fd846f1029 0x1d46233846f1001 0x1dae13582710d21) (w 0x1e1639b84730e7d 0x1e263fd84730f7d 0x14da3c6c8270985 0x63422e4791899e)) (q (w 0x122c3ccc4cf0f2b 0x1e7e0a988e28917 0x1e8e0eb81e1011d 0x11323d5c5d105c1) (w 0xe1c19048318652 0x8040fd81ac906b 0x210e06785548403 0x225e1bf83850661))) (q (q (w 0x15e606f80010af1 0x12c62d786150961 0x3fa30ac3f10871 0x10e244fc0a7019a) (w 0x109c32848a1921e 0x159606a85649147 0x9e613c81a30b71 0x156a141c2830641)) (q (w 0x4c2fd48b58146 0x26245bc009001e 0x25a031c07300c6 0xe1421e409780b2) (w 0x5a422686f491b7 0x210e06c884291d3 0x23de34c83070d41 0x10f2487c58f0251)))))))) (q (q (q (q (q (q (q (w 0x1284418492387f2 0x18c04b87a69063 0x25e07985ee80c7 0xcc22f7c5590b51) (w 0x72410e45ab8b56 0x125c29341c98396 0x24e60d9852e924b 0x14aa49dc2dd11b1)) (q (w 0x2cc081493d84c6 0x25162c286329283 0xb824a3c4310d95 0x28c20242e1868a) (w 0x168c2aa85f9014e 0x14fc3be40a38bc6 0x15243c044058a76 0x4b2202c405102a))) (q (q (w 0x147a0e6c1cb039a 0xc1c22d45a3928a 0x252626784810bf3 0x14a24a5c4310d61) (w 0xb0a256c4ad0366 0x17924a6c263052e 0x253e0048013001e 0x21ba49cc1b51271)) (q (w 0x160c07f4951879a 0x25562ef863092a7 0x147a4abc4cf08c1 0x2566163889d913a) (w 0x22da4adc0f10441 0xa7416248b78ef6 0x257e24b844a92bb 0x11724b0c01305a9)))) (q (q (q (w 0x25962408963899e 0x4c004800f0c49 0x56403149678fb6 0x16f62de82a280c7) (w 0x25a618480f30791 0x19441cd82e7064d 0x10b41e48427006e 0x231421e496b8612)) (q (w 0x155c2e382c2918b 0x16042ee832092db 0x80c15285368bbb 0x133c2a242038a92) (w 0x152426782030902 0x25c62b286c892df 0x209c1d884430a4d 0x9c4459444390aa))) (q (q (w 0x1aec161497387fe 0x2096412821c8d77 0x1ad235cc4310d71 0x128427746b58862) (w 0x2be057856492eb 0x2ba4bbc3f90871 0x206421d40af87f6 0xfe43b349798206)) (q (w 0x25f618783c892f7 0x25824bfc3f911b1 0x18624b0c3030612 0x26064048013001e) (w 0x14ce183853308c1 0xb1a175c2eb065d 0xa2613784a90512 0x260e44382f50655))))) (q (q (q (q (w 0x117c22d81df0325 0x77e2ab88448327 0x9619680250649 0xc9a422c2f50649) (w 0x13544754985806e 0x23ae2eb82e489ab 0x10ea2d5c5ab03e9 0x7a44ae498786f6)) (q (w 0x17be2f781f492bb 0xb1a026c04d1281 0x6344ab41ed83da 0x3fa4a0c491060e) (w 0x6e40bc49898afa 0x1e6624187989317 0x180431584430a3d 0x2cc1db44438bfe))) (q (q (w 0x3dc22e498d85be 0xf1c18840f788b6 0x18c24c7c04106e2 0xe2421d499190d2) (w 0x1464388499382a2 0x265e1b88314932b 0x1caa4ccc5130e39 0xa0c316499b8a26)) (q (w 0x145c39142838716 0x12d625a82a4933b 0x1c72101c4cf0405 0x12ac296499f8a2e) (w 0x14b64cc872a8957 0x239a01cc0390bb5 0x10ea2edc3ff04ea 0x11bc39449a19322)))) (q (q (q (w 0x14fc29b49a38e42 0x269e1c684ee934b 0xc4e1e483710625 0x1c8a138c27111cd) (w 0x166444b49a98a22 0xb7c0bc843d0c2a 0x26ae41385268b33 0x26b638c846d0e45)) (q (w 0xb8a4d7c5150e55 0x1a3a2e8c54f0ba2 0x11d439449b1850e 0x26d616c88d89367) (w 0x87e22d821f08b9 0x1ab24dbc15f0c95 0x11e410f49b98862 0x26ee1d284fa88f3))) (q (q (w 0x14ba4dec4650899 0xff425388e31052 0x9bc49c82c69053 0x26fe12387149273) (w 0x27063b482430e29 0x3fa4e1c23d0e29 0xa6c16249c582a6 0x272628d878a938f)) (q (w 0xef2477c14511dd 0x1e924e5c0c505da 0x236431449cd8a2a 0x273e05b821091b3) (w 0x21124aac9550a3d 0xdc41e44845804a 0x8442c5811686e3 0x162e0a38438822f)))))) (q (q (q (q (q (w 0x221a4e8c1410871 0x27224e9c307090a 0xb124e4c74f083e 0x207a4eac29b028e) (w 0xf5c1e449d784d6 0xe44c149d9807e 0x1214185850109fe 0x2d41da49db8006)) (q (w 0x14408049dd859e 0x2786134821093bf 0x278e14d813f0585 0x23d616788f501fd) (w 0x126a4f2c1d709ed 0xc1c230449b838a 0x7c41c584ec93cf 0x27ae135820e93d3))) (q (q (w 0xc1c0c989d908bd 0x229c33849d9890a 0x27243c783f9137e 0x270c39984fd0f52) (w 0x14043c347a99382 0x1e404c47878f52 0x1b742f747a98746 0x5c422945ef8f36)) (q (w 0x1e6e0a682c28dbb 0x1d3e3a787871399 0xcba3c3c2310e29 0x18a428f49bf874a) (w 0x1e1e3c3874e9383 0xb0a4e1c2b70441 0xd5c17a49c984d6 0x13524e6c325004a)))) (q (q (q (w 0xcce2a38333072a 0x237212dc2b104b5 0xac61fd88bf0276 0x191a1cac3f91055) (w 0x22f226ac155028e 0x11d428f48bd82a6 0xe3c1cc800e93db 0x27c615a853693df)) (q (w 0x260640480091301 0x27ce1c481450875 0x1840be81fd033d 0x27de23e886093eb) (w 0x9cc10781b90a5d 0x1b320dcc8271112 0x5a44f549f9847a 0xfe430285b093d7))) (q (q (w 0xffc13849fb93d6 0x27f617b83c084e3 0x23124b6c96d01fd 0x144437c48c5870e) (w 0x5a416c844e93ff 0x280e28f87069403 0x27fa502c2250d99 0x145436a4a07860e)) (q (w 0x3c00985c09413 0x145438345c18012 0x281436a89f91417 0x28161fc83b293f3) (w 0x10f2506c4890d99 0x12844744a0f8712 0xdcc1884a118dea 0x1284381437388ba))))) (q (q (q (q (w 0x1b42474c6f511d2 0x17024f5c9f913d6 0x170637e84130812 0x284e37a846f1421) (w 0x23a6241847d11d1 0x284438184d108b9 0x285611586cc9423 0x12d63c884b50d19)) (q (w 0x12d2182c5c10609 0x1bd436c82030a92 0x27ac37c86cd0e06 0x59c236847508e6) (w 0x8cc36641678dfa 0x1c0c23786f48407 0x170626780f6896b 0x12fa346c569041d))) (q (q (w 0x484282835b038a 0xfdc46d44bf8a62 0x9f626b827c8dfb 0x10ea1b5c36b087d) (w 0x80c38348db86f2 0x80e28d85130daa 0x1bc223fc47f0b81 0x80c376841f13f6)) (q (w 0x27e436885010dd2 0x1bb22e0c4fd0e16 0x1aa24fdc203083e 0x1bc42e081470862) (w 0x170610186ed13f6 0x1b342e082430db1 0x1aa636a8a0b0b83 0x119c372886f0df1)))) (q (q (q (w 0x281c37249fb88e6 0x147c31483291402 0x170438382030dda 0x1aa407483c913f6) (w 0x141437a82030dda 0x141c37485c10e0e 0x1c1c2398a008d53 0x38443749fb8b82)) (q (w 0x17044f687069403 0x18cc2e08a02940f 0x280e2e0870708ea 0x1bb426783c308b5) (w 0x1c1c28886f90406 0x18a450343c38b82 0x141437a4a0b8652 0xf0c3818a0b13f6))) (q (q (w 0xf6437283d10dd2 0xf0e10186ed0d52 0x2464354c5070dd1 0x12d24fdc9f90da2) (w 0x147c36685050f32 0x1be44fd88890c52 0x199428a85110daa 0xf0e2e087070786)) (q (w 0x1c0c37289410d99 0x80c376846f08e6 0x1bd225ac5c10e0e 0x283437249fb8916) (w 0x84c2b483c31406 0x280e4fc86d102d2 0x1c1c50482310d99 0x2d43544a0b8b82))))))) (q (q (q (q (q (q (w 0x1b445018a0b0cca 0x1c1c4ff870313f2 0x120c36646a98b82 0x170438385110df2) (w 0xf0e38586a90786 0x12d437a848b0d99 0x145428886d50df2 0x18a42e087070a3e)) (q (w 0x12d61e189eb1112 0x2822354c4cf13fd 0x1aa429b4a03854e 0x1c1a354c5c10e0e) (w 0x1b6435485c11406 0x218c36644b5896a 0x281c23186e50d53 0x1bb444486290a3e))) (q (q (w 0x1b5425a87030406 0x1c1c28886f90a2a 0x285436c44b58b82 0x145436a84b513d6) (w 0xf0e2e087070786 0x1b5437c89fb0e05 0x1454288847508e6 0x12d62e087070a3e)) (q (w 0xf0c0b3853b0e15 0x170438384750e06 0x1b644f5870a82cf 0x18cc2b485490a76) (w 0x27ae1e186cd096a 0xca4385850b1425 0x15a448c86e90c52 0x1c1c36684b50c66)))) (q (q (q (w 0x1c0c4fc86d10b82 0x1b640a9843a93f7 0x18c443489fb0a7e 0xe1c1e186cd096a) (w 0xf2c4f586f10e06 0x18cc2b489190dd2 0x80c37686cd096a 0x19921e5c9f90da2)) (q (w 0x1aa21e5c3cb1416 0x18a437c851f08c6 0x145444486d50a22 0xf3433286e91232) (w 0x1bb41e586e507b2 0x1b442e087070406 0xc1422743cb93f2 0x5a422084731422))) (q (q (w 0xc161e585c10e0e 0x634182850b0de9 0x118c43186e4860b 0x1be4314851f096a) (w 0x1bb448c85111112 0x1b442e087070406 0x14cc37243cb93f2 0x147c25a84630d53)) (q (w 0x1bb41e185c10e0e 0x59c35444b58406 0x80c37683c308c6 0x14cc18286e482cf) (w 0x59c283870b11d2 0x84c05080ad0d16 0x18cc31485690652 0xf0c0b4818d096a))))) (q (q (q (q (w 0x27e436882030dda 0x1c1c4ff83cb0dd2 0x8c433241678b82 0x17043838a0902ce) (w 0x1e1c33841678d9a 0x80e1ad849a82d3 0x1e42182c9dd02d1 0xf64500435b8a76)) (q (w 0xf2e1eb89d28787 0x18b224dc47d10c5 0x50c4ae44b588e2 0xcce19e83328a67) (w 0x25ca258c4970961 0xf344b545c1829a 0x199647a81688c5b 0xa0a144c1ef0511))) (q (q (w 0xce44b7428388e2 0x1cac037865e8673 0x1cac02e87a68ce3 0xfc41fb833080bb) (w 0x59c05588b48d17 0x1aa60bb82128157 0x21722e8c1670ba1 0x200a366c3870942)) (q (w 0x1b5628986d18a2e 0x112a36cc7f5129d 0x14543b044a38946 0x1ba628a87668dcb) (w 0x1c043fb84730f75 0x1bc626d84608ddb 0x1bd628985150ead 0x1bd43b2851b0fbd)))) (q (q (q (w 0x1c0642383c08df3 0x1f4a381c5130fd9 0xe243dd47078a26 0x53c0f6470b871a) (w 0x35c09f810083db 0x10ec1a384388f0f 0x153e0b3854e868f 0x154a000c1670001)) (q (w 0x59c2ae455382ce 0x15560b385548abb 0x16922adc1670ab5 0x59c2d345a582ce) (w 0x16860b385a08b4f 0x16722acc1670ab1 0x59c0d1459d82ce 0x15e60b385788347))) (q (q (w 0x9e23fac1671105 0x59c051427982ce 0x59e0b388428147 0x1f7a421c37b0fe9) (w 0x19e2423c68507a2 0xf8e42383cf07c6 0x211e05d80c10f4d 0x1c6a441c47b0bf1)) (q (w 0x8cc38e48b58466 0x2d443648e98eae 0x8cc123866c91eb 0x253e445872a9233) (w 0x11f422e495d8d0a 0x153c2b6496b831a 0xe1c276456d80aa 0x24007867292df)))))) (q (q (q (q (q (w 0xb2a339c7e90026 0x1454336497382be 0x4824eec68513a7 0x269208fc11f025e) (w 0x70c090412f84fa 0x7426641c3838a 0x273a0e2c20f0422 0xfe42c5427d84d2)) (q (w 0x14e629c8632899b 0x1d822fcc5f90c1d 0x273e24e85150f2a 0x20324f5c47708b9) (w 0x14443ff49f98a2a 0x27fe28c876093f7 0x17e2500c5111019 0x2ec16a45f9893a))) (q (q (w 0x280e0ae81070182 0x3da3cac49d0f29 0x127428a880d090e 0x6743ca4a078e4e) (w 0x281e3938a070ec2 0x27ea504c5131019 0x8cc4ff49fb940e 0x281c505c7ff13ff)) (q (w 0x169a4fdc9fb101a 0x1fd2503c25f04ce 0x27ec3934a0d84de 0x28460a982c493f7) (w 0xb8617083f50a4d 0x1c9a264c4c90fe9 0x127407b87ff13fe 0x3dc2438a0a81ef)))) (q (q (q (w 0x2d41b440f78e4e 0x245e24e89168a4f 0x262e227898b0895 0x273a4ffc0f71401) (w 0x1c9c07b880d0906 0x202640489ff0ffe 0x22ba4e7c5590c25 0x10c43ed48af81d6)) (q (w 0x25dc0a086c50a26 0x225a500c0f7101a 0x282e21c843b07e6 0x284e06880db0ab9) (w 0x1ffa50ac2650a51 0x1e56231846b0f2a 0x2032504c0f71411 0x1c9c40480f70f2a))) (q (q (w 0x282420f87da8f2b 0x12242fc47db8fd2 0x1d8407b89f88bf3 0x1fa60f782c08ec3) (w 0x1ffa4fcc5090e89 0xe1c3dc85f913fe 0x26943bd81530876 0x127428f863110d2)) (q (w 0x20343ed88090e4e 0x1e54149868101ee 0x245a2fcc7611022 0x97c4fc47ff8a7e) (w 0x7ac1f8837f0fea 0x10ec1a382c303de 0x12540a98a110872 0x1a043ed88090f3a))))) (q (q (q (q (w 0x18cc2e685f91022 0x1f2a24ac63110d2 0x125640884950a0e 0x12543bd87ff1021) (w 0x1b9407b880d0a3e 0x1d8224ac0f7101a 0x125624a85f98f2a 0x183e07b860f1019)) (q (w 0x1bc0af896911e1 0x1a8c3dc865b079a 0x176c1bc8387071a 0x1d1432dc1410876) (w 0x183c218850f0d8a 0x280429b87cb0a9a 0xcf40d4849d0526 0x10d439384dd13f6))) (q (q (w 0x18c443484950a46 0x20343ed86810a3e 0x272224ec80901ee 0x196c362454d82a6) (w 0x1d142a6877b0862 0x183c50087cb0a1e 0x27ec19e81a9093a 0x18cc2e684950e4e)) (q (w 0x1a0428f863110d2 0x202407b880d0fb6 0x17e407b880d0dca 0xcf61fb843c8353) (w 0x5ae0b5859d0b35 0x1b940d482310e4d 0x147a07bc0f7101a 0xe043fa41a98966)))) (q (q (q (w 0x15c402a43818a66 0x1276509868a892b 0x1d9a259c4e7100d 0x68c2dc45718a12) (w 0x5d410b427784ee 0xe94192459b84ce 0x1204192459d8902 0x17e613185288b73)) (q (w 0x139a307c19108bd 0x11232dc36106ce 0x133c22d40458106 0xa742d0468188ee) (w 0x133c4f546a3852e 0x15c62b8872e8d8b 0xb8e17185d30b2d 0x1cfc3a086c50e8d))) (q (q (w 0xa9607b82a48dcb 0x20ba0d6c0f70359 0x3dc260472781ee 0xa0607b82808983) (w 0x9ea13fc0f704fd 0x3dc15a427b81ee 0x2607b8008856b 0x3a100c0f70401)) (q (w 0x3dc009400f81ee 0x1d1607b89608027 0x27ba3b0c0f713e1 0x3dc097477b81ee) (w 0x4be004869681ef 0x18d23cac2990b49 0x181a3cec0090026 0x3c31b47b98026))))))))) (q (q (q (q (q (q (q (q (w 0xc923e5c0090026 0x120c4ab47db8912 0x4c007812e8fff 0x2400985e0825f) (w 0x203605a866c9013 0x1cc01448118e5e 0x23c6135852e905f 0x1ee6004800f0f71)) (q (w 0x245e12f82670b49 0x258634180b50e8d 0x188433080b70cd5 0x55e0ab868e8c43) (w 0x4024f5c1f7011d 0x7fc0d640498092 0x27be248819f03f2 0x46c03b810d0359))) (q (q (w 0x1fd208dc2810242 0xab40d649f1853a 0x3c00a42ad8566 0x21ea00ac0090026) (w 0x3c40442b383ce 0x1e76007879c9013 0x18dc43dc48910c1 0x29c059855c93f3)) (q (w 0x27e64fc85e693f7 0x17f24ffc5110cfd 0x100e2d9840304ea 0x121c1b9c37308bd) (w 0x17f628b86368b67 0xa0e16c80510505 0x144c11982250e91 0x96e12d81ac9403)))) (q (q (q (w 0x1942504c155141d 0xefc37c44238846 0x188a50bca01141f 0x215c4794a198b9a) (w 0x145c28d875c90af 0x285e11e8a1691e7 0xed23c3c5850f0d 0x7ac1624a1b8036)) (q (w 0x10ac2198650943b 0x17762ee8100943f 0x28065008a1711c9 0x285e20c84210ca1) (w 0x58408080510c99 0x146c3b24a21826a 0x60417784529447 0x4fc2af448d891a))) (q (q (w 0x289621286c901ae 0x19b2513c5170fc9 0x1d9a514c51b0466 0x1fd2515c51b0466) (w 0x1be21fac40107ea 0x28b61df84018456 0x10f24e7c9cf095d 0x2372517c151071a)) (q (w 0x237645f83fb0296 0x146c12182330e99 0x144c11886849463 0x15543514a33941e) (w 0x28de21286c8946b 0x205c1358a250fd9 0x144c3bf8a33016a 0x1dfc51988fb1402))))) (q (q (q (q (w 0x28b428988171402 0x28a2516c233144b 0x28e65128a29848e 0x254a51dc13f01fd) (w 0x1ac42d880d7027e 0x2d4135851b0422 0x109451c8a2d0bee 0x35c2af49539402)) (q (w 0x28944a98a2a9473 0x22ec1238a2492a7 0x28f612386869177 0x280445d88fb0305) (w 0x28b42fb8a2d12a6 0x60c51689108307 0x1fb20c1ca250486 0x14f628981830a7a))) (q (q (w 0xb12276c38d09d9 0x5ea2fbc15503e2 0x22ee108821304ce 0x24460fe81f70359) (w 0xe340aa88510bed 0x214e291885292a7 0xed41d982df0939 0x28960f584ee85bf)) (q (w 0x10e2516c1ef058d 0x15a42ff86a9093a 0x2d416f85f510aa 0x14ec40942df82a6) (w 0x1ef224ec5130306 0xb6417b83790fb6 0xed41e0843b05ae 0x161442a88210c12)))) (q (q (q (w 0x3fc36a857d0af6 0x3e41df843507d6 0x28942d243ad875a 0xed42ad825f0892) (w 0x166c3548211120e 0x180c2b488550c3e 0xdfc21d86090bfe 0x3440a980b505be)) (q (w 0x12741d682df81b6 0x2d428987a502a6 0x214c519853d1402 0x27f21f5c5130306) (w 0x1b542bd89f71042 0x54c28d80ff0eca 0x14143fc4449816a 0x14f6115877e893b))) (q (q (w 0x144c0c183eb0939 0x214e0f889a687d7 0x1fb23cac2950f29 0x27f628989a7884a) (w 0xf0436a82f710f5 0x20841da82d90f7a 0x3fc2be857b10aa 0x27f436480d7027e)) (q (w 0x144c5008a33016a 0x27f60a983ac90f7 0x1c9c25b82df1025 0x287c20a89fd0196) (w 0xfac38487a50306 0x21ec5008a33016a 0x1a9216fc5130eca 0x21ec50082df11ba)))))) (q (q (q (q (q (w 0xb7e51985130eca 0xb7c36480d70759 0x28cc05a887b02a6 0x127428987651402) (w 0x112216fc5130306 0x146c16f43eb81ae 0x1be4289853d05bf 0x35c51d4449877e)) (q (w 0x60c27e84488a7b 0x139c469843a8307 0xdd61ba85368893 0x28c428d822f0e21) (w 0x1d4a43dca310e26 0x204a469c75907ca 0x1f8a46ec7f908e2 0x1caa4fec7eb08de))) (q (q (w 0x100643d83bf0802 0x4c004800f0bcd 0x10062898400943f 0x28963fb846b0fe1) (w 0x1004518c5130efd 0x273427d440190f6 0xa3426b876089f7 0x13f4395428d8502)) (q (w 0x127c17b88d08ec3 0x954147487b86f2 0x23460f58916851f 0xb1a264c4c70991) (w 0x194a428c15510a2 0xb3c2e846538182 0x96e13f825a8ba3 0x132213fc53b0519)))) (q (q (q (w 0x111c483428d8932 0x15f442a83b51112 0x53c0288102888f 0x35c1d687f88993) (w 0x1b421f5c15307d6 0x13f428d87650f32 0x270c06583ac8da3 0x204c2328803031a)) (q (w 0x1d940a982df0da2 0x1fe4200880b0a36 0x1b221d6c4fd0a0a 0x10043f683ad07d6) (w 0x108a1d6c4fd0d0a 0x13f44d343eb8836 0x1b24223853c8837 0x10d428287f90836))) (q (q (w 0x1d8416f8749075a 0x13f440586850802 0x13f450787610462 0xeb628d888a85bf) (w 0x10061cc838f0011 0x1be220dc14901fd 0x13f41df82df044a 0x24d42fb42df8ec2)) (q (w 0x41a211c155071a 0x28043b0444780be 0x1d82368c2df016a 0x1d82368c6d11452) (w 0x1d2405a8685075a 0x200a16fc6d105be 0x89451143ad8a32 0xb7e3b082df0da2))))) (q (q (q (q (w 0x1b460f781eb0b4d 0x1d8638c84730e41 0xb7a445c9b30e31 0x119c3a042df8a26) (w 0x21d43f249358e7e 0x26ce4a280fe90eb 0x1bea34fc4670d3d 0x1ed24e6c6f708ce)) (q (w 0x1fc2511c47308ce 0x1ece51187b308da 0x2892511c16f12c5 0x97c0e24a258ea2) (w 0xb7c44041a18342 0x28a6283871a838b 0xc2c07780590089 0xa9c1ba40458322))) (q (q (w 0x3be40c80fe80b3 0x40a1bac0d70876 0x234416245a38b46 0x68c2de48d18586) (w 0x75e0eb81ac8347 0x21822dec4fd0ec9 0x9b42d2486185aa 0x6c227426184c2)) (q (w 0x7a60f48a1084db 0xcba227c5130389 0x2fc34b43a7874e 0x28ee05f87a69467) (w 0x99c10b81b1058d 0x85e0a981a88363 0xbfe02582ff1039 0x26864f683871341)))) (q (q (q (w 0x277a17fc0db05fd 0xb5c4af4a3f829e 0x29060f786a292bf 0x2102521c27f1119) (w 0x26443cf40dd81ba 0x1044097484193da 0x56408d4407880e 0xd341b6800e8237)) (q (w 0x264628289cc8823 0x273632f80510f79 0x3de14282a501ed 0xaea142c51b0c69) (w 0x31a0d2c1a5034e 0x7bc3ca409d813a 0x1bc2063c2c70586 0xe4c404418f831e))) (q (q (w 0x126425942a5873a 0x6c0c242bb892e 0x15720c2c31f0636 0x9b218fc0b1014a) (w 0x11420bbc92b02ee 0x236a136c0190036 0x11d43a9445190d2 0x11ac34144998ec6)) (q (w 0x11b43b644b38cfe 0xec19246f18eee 0xe6c0044a45865e 0x10c18843918722) (w 0x16a2188c45b08ba 0x25fa523c1f50ab2 0x25043ec4a4985b2 0x1d7c3fe88070f6e))))))) (q (q (q (q (q (q (w 0x144c288846f0e4a 0x15243c84a4b8a2a 0x126c3f94791854e 0x1c9423a846f0f6e) (w 0x1e643924a4d900e 0x257c1544a4f8ffa 0xc1c24d806f0fe6 0xe1c1c687b70cb2)) (q (w 0x201c15d872506f2 0x18bc194861f149e 0x1ff43ec851f0c52 0x293424587248553) (w 0x1fcc2398a4a8577 0x107c3f342bb8576 0xaec3af87d90552 0xc1c244845e8553))) (q (q (w 0x196629a84608577 0x1ff43ec82a90ebd 0x1f9e11987248553 0xaa6154880b0ebe) (w 0x202a306c60d06d1 0xaa43af87e70a22 0x1d0c49687788553 0x1346268845a8ef3)) (q (w 0x116a3f3c0b501fd 0xa6c2e047f3890a 0x1ff60aa843a8b83 0x9cc4a181751095) (w 0x212e50c84ea900f 0x1f024afc5110fad 0x144c3b84a198a26 0x334069855c9497)))) (q (q (q (w 0x8ac38e4a4d8662 0x1d52528c6f5149f 0x22441b44a538a2a 0x295602182209123) (w 0x295e39c82df0e75 0x1bba0e2c1c50fbd 0x107c5274a598a26 0x296e115872a949f)) (q (w 0x293e5278513045e 0x167252ec2df0e39 0x26043e582d30e8a 0xf4c00780130012) (w 0x297652e871a8f97 0xeda52fc3ad0ec9 0x161405981030036 0x6e2ff88550c12))) (q (q (w 0x298626c830d08b5 0x298e07980ed05a5 0x24e649c893d0b41 0x1d02532c5110eed) (w 0x14443f24a678a22 0x3c40ca822094d3 0x10c3624195855a 0x90c2f040438d02)) (q (w 0x1a0612385e0855b 0x29ae44582e91345 0x29b63ab82df0ea9 0x139a537c389118d) (w 0x5bc22f428d851a 0x4ba538c6ef060e 0x1cea539c42d084e 0x443404a758a26))))) (q (q (q (q (w 0xb02340c00d000e 0x1a0433342c184d6 0x442f046818e12 0x18d253bc00d000e) (w 0x138c0c24a798a2a 0x51c0d441858942 0x29ee0a389a089c7 0x44367823114f1)) (q (w 0x178253ec00d000e 0x3a41894a7f8912 0xa6c4364a8187a2 0x199c53e86809507) (w 0x1a0628c86368ccf 0x199c53ec1531341 0x4400387a7150b 0x8cc2f04a87801a))) (q (q (w 0x2a2e28c86351513 0x3400380111511 0x2a1427e8708951b 0x4411e85e0951f) (w 0x2a46369800d000e 0x199c30485cd0a9a 0x2a3c3868a850e12 0x2a141c3843a950b)) (q (w 0x2a1a542c66702a6 0x10c43554a8f951a 0x2a3c355c6350536 0x2a1400680070022) (w 0x2a3c2d985e0951f 0x3400380110df6 0x145c543831702de 0x189454686aa8b67)))) (q (q (q (w 0x3400880070b66 0x17822d9ca85150e 0x3400380110456 0x4431a85b30db6) (w 0x1aae28a800d000e 0x16cc36d82430d9d 0x1e9a2d9c6ab0e12 0x142436946ab8a26)) (q (w 0x29fc53846db816a 0x1b9c28985110df6 0x4400387a70b66 0x127c29446fb801a) (w 0x26ce4d9851e94ff 0x442f082430df5 0x1bda542c00d000e 0x1aa2543c6fb09fe))) (q (q (w 0x2c413686110ad2 0x2a3e44486a884db 0x2a3c2be826d0205 0x442fd8153150e) (w 0x2a14058800d000e 0x1792136c6fb1522 0x4438684ff0942 0x2a1e37d800d000e)) (q (w 0x9b637d826d09fa 0x2a4e242844f14e1 0x67a546ca8d0df5 0x79c2c28167124e) (w 0xa6414a86410b42 0x1aec294880711da 0x1bfc370816f02da 0x1b3c249823d0d2e)))))) (q (q (q (q (q (w 0x1794543870d04da 0x16cc37386fb09fe 0x17ec0a98a8d0c6a 0x440068007150a) (w 0x5b41358a9082db 0x2a142fd86fb0e1a 0x5b600680070022 0x1bec2d98a930dcd)) (q (w 0x1c008816d0d02 0x2a2437d416d801a 0x34003816d0c6a 0x1a020b6c6670022) (w 0x8cc31a851b14e2 0x118c00680070022 0x16cc37386fb02da 0x3400380110bc2))) (q (q (w 0x5b420f86f282db 0x29dc119828482df 0x1c008816f0dde 0x146431a416f801a) (w 0x1c0b786aa84db 0xb1a0b7c00d0022 0x18d2294c1f1029e 0x144431b45b3844a)) (q (w 0x5bc20f86248bcb 0x1bcc0068011000e 0x10c435b416d82da 0xcfc20f8673028e) (w 0x5be0b683350676 0x31e063826f0f29 0x26842fdc4fd0ca1 0xcec20f867302de)))) (q (q (q (w 0x18960b6833f066a 0x1a5a340c8db064d 0x16143f385150b66 0x1a5a2d9c51f0c66) (w 0x1fd431a825f044a 0x1adc1bf83f101aa 0x16cc218843b0872 0x1bf434083d90c86)) (q (w 0x1e9c28f863110d2 0x189450f806f09fa 0xb5416982cd0baa 0x7bc2fb86490586) (w 0x5bc16285e103d6 0xcd419d841f0ce6 0x179a166c16d067e 0x17561e685b39342))) (q (q (w 0xb3616685070bd1 0x11d423589f914f1 0xb342fd816d05aa 0xcfc19a833b0bc2) (w 0x27e431a42cd82da 0x147c23585150bc2 0xb5427e87a713da 0xb342e3862b02da)) (q (w 0xb542ea83c8859b 0x142c36c45d582da 0xcec19f851f08de 0x16ca2f3c16d066a) (w 0xb5407483c907b2 0x8942f045b382da 0x171c31585e68bef 0x181c47d854d0bd2))))) (q (q (q (q (w 0xcec20f8673059a 0x17ee0b6833f066a 0x190c2fd85f70d2d 0x107c339816f0b66) (w 0x5b419f83350676 0x140c32845b394f2 0xcd419f833b0b66 0x14042f445f782da)) (q (w 0x172c434843907f2 0x17dc34b826b0586 0x181c20f867302de 0xcec2d98651059a) (w 0xb360b68335067e 0x17822d9c0b51365 0x5bc4d0851113f2 0xcd419d841f0ce6))) (q (q (w 0x1adc14d8635067e 0xb340b682d50862 0x5bc544865082df 0x10c435b829b0c6a) (w 0x5b419f83350676 0x121c430416f859a 0x29c059855a859b 0x17ee0a087e68bef)) (q (w 0x22da21bc3f9086d 0xcfc19d816f055a 0x1782156c16d066a 0xcec0b788b70482) (w 0x18960b6833f066a 0x21a408080470d01 0x18cc31880cb0b0a 0xb4c2f385d5079a)))) (q (q (q (w 0x5044d08a1f05aa 0x189432184310d6e 0x107c33982ad0f4e 0x5b419a833b067e) (w 0x1b644fb863485a7 0x11bc28a85e10c6e 0xcec16a851f08d6 0x1e9c0b6833f066a)) (q (w 0x57c25f42ad855a 0x142432482870192 0xe341f780150a7e 0x10ec21c89150c0e) (w 0xab4318886912ee 0x190c0a082d30bd2 0x10c433986b70c4a 0x5bc45b84dd083e))) (q (q (w 0x5b419a833f0676 0x259c1668284802b 0xcfc19a833b002a 0x544b385fd02da) (w 0x5b419f83350676 0x259c35582858bc2 0xcfc19d8335002a 0x2d42af401582da)) (q (w 0x14343a4826b055b 0x142c3e782df102e 0xb363bf813f01ae 0x1f7a169c50b0f9d) (w 0x2414242cd859a 0xe643bd80131302 0x150c1b5843f0832 0x2d451c428587ca)))))))) (q (q (q (q (q (q (q (w 0xcfe0e582a28677 0x23a1b5c30d09a1 0x15821b7c09906de 0x1a3430844bf86f6) (w 0x18a2268c4a1137a 0xc408045d59356 0x102400440318096 0x95c09045e78826)) (q (w 0xc1c2ce41218232 0x167627e849c84af 0xc0e3a283030011 0x21a2f4c0c1020d) (w 0x280438741e383c6 0x39c07086968bfb 0x1896038870e8c23 0x1cf2321c5070e95))) (q (q (w 0x107c52b4649883e 0x1d02321c74b0c86 0x8cc39746818a32 0x3cc07686968d1b) (w 0x1ade340872e8d57 0x1b661c5813d0bb9 0x10e2370c0250d2d 0x242c3a446ef90ae)) (q (w 0x29242ff88e28df7 0x1c3628a872e8dff 0xc1c3ed82e714e5 0x1d141cd8a728e8b) (w 0x1e1436f89350e1e 0x142c3c247458a16 0x78a3a2c745079a 0x12c2aa41e386ee)))) (q (q (q (w 0x11d43a34377809e 0x142c179477b8e6e 0xbce1de834d0646 0xc8e1c78417025d) (w 0x1c3c3edc23311c9 0x21861838680900f 0x29d20cac1950d5d 0x148c41e874910c6)) (q (w 0x1d24386870f0912 0x1d245338523107a 0x25ca431c523107a 0x11dc1b548db8416) (w 0x190e291864286d7 0x1a441fd88d51229 0x51c36980e90e4e 0x1d2453a84310d5e))) (q (q (w 0x138a393c523107a 0x1c9c39788d58536 0x238439884310d5e 0x14c439c825d01ee) (w 0x29d436984b70a0e 0x11cc321873d0a76 0x1d2439f88630e6e 0x29d45398523107a)) (q (w 0x1c9e291883d0e92 0x1054348813b0ddd 0x1cdc2188a730d5e 0x1d241f78a7510c6) (w 0x101c39c8523107a 0x1cfc321873d0e4e 0x1454115872e8c87 0x14543a446ef8df6))))) (q (q (q (q (w 0x25a4393c72f0a02 0x1c3a472c737079a 0x1cda308c61100ca 0x1dac47346258c4a) (w 0x8b42098731028e 0xfb4203812f0e96 0x1c3454085ed061a 0x189418b83d107de)) (q (w 0xbdc4aa831c825f 0x4bc1de82d70792 0x11c1e88697017a 0xf2205ec6250e8a) (w 0x231a097c3d10076 0xe240a283c905ee 0x4bc05e805f0c9a 0x1d1402383d10c4a))) (q (q (w 0x2f61df884f0c92 0x184405e85010e91 0x1284305861a817b 0x2122097c469096a) (w 0xc36074872f0a2a 0xe1c3a586430e8d 0x4ec21c843b07fe 0x27cc3268a030d22)) (q (w 0x1d04183830f0e6e 0x2f436984410a22 0xdc41e483bf109e 0xc341e8841f0e7a) (w 0x1cfa05ec63110d2 0x147a05ec0bd0a16 0x2f642480bd0e8a 0x277a186c0c51465)))) (q (q (q (w 0x9ec482437182a2 0x1c3a0fdc1fb0402 0xc341de42018dde 0x1cdc47283cd05ce) (w 0xd961b287f4861b 0x218c34883ff0e95 0x29cc1f78737061a 0x1c9a186c41f0e7a)) (q (w 0xa7450643ed925e 0x54c4a68a11058e 0x1d1c3cc8726880f 0x54c186870f1342) (w 0x1d24398841f0e7a 0x2f4335820107da 0x2f61f6874914ce 0x8061768a6312a1))) (q (q (w 0xda2186c47113d1 0x28f439643ed90aa 0x9540de81d6896b 0x9564c7822083af) (w 0xd72138c14d04e1 0x28d203ac2f100ea 0x1552305c0cd01a6 0x1562308c0cd01a6)) (q (w 0x1742312c29d052e 0xd261da83b30692 0x18622e8c30b0c1d 0x5b43824015802a) (w 0x1a1416686c88c1f 0x18665188770859b 0x50e32b81430d7d 0x1a6a321c2a70441)))))) (q (q (q (q (q (w 0x1f0439d87e108ae 0x1cb422b868e8d37 0x222c39546ef8e36 0x8d4187852c8e4f) (w 0x1d1653a87488e83 0x1d0600a82310e81 0x1d0428684ff0499 0x5402081910c86)) (q (w 0x20b4289869a8c87 0x67c1668453037a 0xabc08984bd02fe 0x141411089c3056a) (w 0x8cc115850b0192 0x1043a0864308fa 0x183c286830f0076 0x32600a800f0322))) (q (q (w 0x5fe16c88d90a3d 0x646173839b065d 0x1b9c28283690ded 0x288c4c841bd8db6) (w 0x2154314851f08c6 0x1c1428386eb037a 0xfcc421416d82da 0x6f61a384390876)) (q (w 0x12c2cb85f706d1 0xb36511860e855f 0x280202cc53f00b1 0x57432944bd841a) (w 0x95e1e982568b2f 0x1f2a191c3990645 0xbe425f43418682 0x7ee0af81fa85f3)))) (q (q (q (w 0x1b621bac14106e9 0x249449c44bf80a2 0x61627081848c87 0x21e2329c0b51131) (w 0x764043469b817e 0x2012048c0990122 0x1fea0ecc7bf08da 0x1d72233c80508ce)) (q (w 0x1b1a236c75308da 0x232236cc6c308d6 0x48236dc26b075e 0x1de2090c2030386) (w 0x9bc0f641c3892e 0x1efc23a881483db 0x1b9e00480148407 0xdac20b82e90681))) (q (q (w 0x95e26e845504ae 0x40c08080d913f5 0xcf61c1833c81b3 0x1f603e84b906b9) (w 0x16821a0c47b10c9 0x38404f435d86ee 0x146440241118222 0x2d4448881e8707)) (q (w 0x107c51587e08973 0x19c2f446eb8e5a 0xc941aa884480cf 0x17a6289881686ab) (w 0x1cb210fc4cf043d 0x1e022f4c5e91456 0x144440246f78486 0x1d064fd88ea8e0b))))) (q (q (q (q (w 0xb823b5c59f0f55 0xd142d287f50ba6 0xfe405e873885c3 0xfd61fa83b0868b) (w 0xeca178c2f10779 0x107c39d45d38bee 0xd4422947798bfa 0xe560a3839486a3)) (q (w 0x193403783cb0d01 0x140439c83f90846 0xa6c3bc873d107a 0x1a0628e86fb0e62) (w 0x2132175c06905d5 0x13ea340ca730d02 0x260c539819b0736 0x124c2a0850109fe))) (q (q (w 0x66e340874710c2 0x109c004839105d5 0x1a043a3819b085a 0x31c50e419b8926) (w 0x12c1bb855b0c86 0x209c4e28101014e 0x18242ff85cd0b0a 0xd1441e40a791c6)) (q (w 0x1a32063c7790e7a 0x215c266419b8336 0x1bec39884310d5e 0x13fc39f80c70a3a) (w 0x66c39b85010e72 0x66e41e87790e7a 0x1b6184806d1405 0x1cea0cdc19b0e1d)))) (q (q (q (w 0x66e387819b0fb6 0x162a175c8070e75 0xa6450843098e02 0x29c0b385a103d6) (w 0x18242e682890036 0x238c2ff8827127a 0x1c3c119872f02a6 0x31c39c847f0e8e)) (q (w 0x1ccc3a182eb079e 0x19ac39b819b107a 0x1bec39887790e7a 0x157200dc9370a3a) (w 0x6c35b40a785fe 0xbaa00dc70f0466 0x6e0cd801b07ae 0xf4c19185ed0dc1))) (q (q (w 0x66e00d8744818f 0xbae4f68945147d 0x6c3a480ed14e9 0x66c18386588647) (w 0x12240c683230442 0xd1624485d08647 0x74c1b183f50e71 0x13a427782d705da)) (q (w 0x187c01482c50bf2 0x2842e68855104e 0x26cc31986290c5e 0x1d2c39987430a3e) (w 0x53c00d874910c6 0xb1414982208053 0xa431980cb0b9a 0x1cfc36f84a10a3e))))))) (q (q (q (q (q (q (w 0x7043a3814f091a 0x27bc32681e7037e 0x5f403489f5033e 0x6bc19183450d2e) (w 0x12240c686d3034e 0x8ac39888630e96 0x89c335801b0e92 0xf0439d40298432)) (q (w 0x63c17b830702fb 0xf1c17b817c831f 0x122411080cb112a 0x1b4c01482b5031a) (w 0x7bc0f582e082fb 0x13a4273844b06fe 0x1cfc06384a10e7a 0x1d1c0cd849b060e))) (q (q (w 0x93c0be84c5099e 0x208430f818f035a 0x189c3178329104e 0x1ccc3a1851f0c52) (w 0x1cc4431874b062e 0x32c00d87490456 0xad40c684890442 0x5c00186d30052)) (q (w 0x1d244a08a74818f 0x1b7c063417d8036 0x3cc076849b02de 0x5f43a385fd0e76) (w 0x1b4c01482b50442 0x1cc40c6801b0e92 0x1e7c39e40298456 0x1a4451080bd018f)))) (q (q (q (w 0x17dc055808f0e72 0x7ac0cf85a5004e 0x1ccc3a181e703de 0x18c443486330b0a) (w 0x9e00d874913da 0x9c055c96f0c91 0x136c0f181ad049e 0x18bc30f86d3098a)) (q (w 0x12c02389b30006 0x1614357813f0202 0x6c3a489ed0c66 0x9c4c78894804f) (w 0x88406582eb0c9a 0x1d2436982b512b6 0x89c335818d0036 0x1cdc11587310432))) (q (q (w 0x48c0d140278052 0xb140e9825101db 0x53c18685290116 0xe2c175805103e2) (w 0x9c0d789f50c9a 0x15d42e6818d0e86 0x27b4317861f0c66 0x1cc410c82270cd6)) (q (w 0x1cdc00d87490456 0x6ec07640278052 0x22c16281d304a2 0x53c1868529011a) (w 0xe2c175805103e2 0x187c31985750b9a 0x13ba028c9ed0c5e 0xa7418084a506fa))))) (q (q (q (q (w 0x184416286170d46 0x1d0c21886af027e 0x18cc2e684550e66 0x19ac4f6862f0c3e) (w 0x8ac3988219044e 0xa439b801b0e92 0x27b4317861f0156 0xa439b801b0e92)) (q (w 0x71c15a82208117 0x6640ce818d0da6 0x23424f844c811b 0x974130869100e6) (w 0x1a8c2c881a902f2 0x334308854f0ab6 0xca4399813f01a6 0x14432689ed0c52))) (q (q (w 0x89c33580290e6e 0x1d0c00d87490432 0x7ac0f780cb004e 0x1cc439f80170116) (w 0x10c435787470456 0x2f420f80c6804f 0x22e157898a80a3 0x404028873911c2)) (q (w 0x1ccc21886af027e 0xca442a86330b0a 0x27b431888690c52 0x8ac39880290e6e) (w 0x1d2410c82270cd6 0x1cfc3a380170036 0xd841724017804e 0x27ec18e83210bae)))) (q (q (q (w 0x402013c0d301fa 0xefc2ef80270116 0x23841b480b308aa 0x161431488550652) (w 0x14439c87330c66 0x1cfc4f6863110d2 0x1d243a380290e6e 0x8ac398813f0036)) (q (w 0x9e10c82270cd6 0x1aac01389c30d5d 0x5e3cc818d002e 0x1a8a013c6ab0441) (w 0x40444f82c506ee 0x32c2548195027e 0x67c0f3822109d2 0x9c0c089f500c2))) (q (q (w 0x11f439987430da6 0x16142e6850b0e72 0x187c4f4864d0c66 0x89c33589ed0c5e) (w 0x1cc400d87490432 0x1b944b584c50456 0x11540c680170882 0x25ac29a80290e6e)) (q (w 0x14143a54027802e 0x1e1200bc017004e 0x6c3a4877b0d8a 0x9c00b8a74804f) (w 0x6c3a4818d0052 0x34c4fd40178e1e 0x178c1bb81030202 0xcf44c3889f0662)))))) (q (q (q (q (q (w 0x30422340278c2a 0x1d2400b8a668053 0xbdc18440178036 0x9e0a0802680a3) (w 0x6c3a480170e19 0x6e23787d4802f 0x842045c237002d 0x23605b8269057e)) (q (w 0x2ae20c842112cd 0x24a00fc01f0ed5 0x10b445140bd80e6 0x3b6100832a818f) (w 0x1ca2079c0e712f9 0x17a43f040fd8486 0x5be11c80168247 0x276c183822f0325))) (q (q (w 0x5e61f28243090a 0x5f606280bf0029 0x8bc0c7c2431241 0x6660a08564832b) (w 0x26e40cdc3f9016a 0x1404388871b0e5a 0x90c117819509fa 0x90c38c419582de)) (q (w 0x69e1218668833b 0x26fa0cac245032a 0xe9426089970076 0x10fc27f835508fe) (w 0x1c7c20f848f074a 0x90c14882430a96 0x3f40ca8501033a 0x656280871a8077)))) (q (q (q (w 0x66c356815b0ddd 0x100a0adc72d0e36 0x58c4dd868f093e 0x152c164815b0e3e) (w 0x1c44396871b091e 0x8bc01d819d09fa 0x9140d382430a02 0x204a01dc0fd02de)) (q (w 0x1f7201dc03b0a2a 0x103443c40fd8a26 0x58e288880082b7 0x1ca20b7c223002d) (w 0xee01d87630456 0x18a442a80b51409 0x69e289895e8337 0x14e20ddc5130cf1))) (q (q (w 0xb5c36e41bf816a 0x105c18141c1893e 0x29c20e3c3d30bda 0xf740ad41d38902) (w 0x80628887b482b7 0x1d32113c44f0ead 0x90c48c801711f6 0x212c1634237847a)) (q (w 0x93e12f881e8473 0x1a0c40a88fb0f99 0x98637587ee84a3 0x2312148c57f1421) (w 0x20442f842af88e2 0x128422c875307d2 0x9ac0a986cc857f 0xb24121874c8593))))) (q (q (q (q (w 0x91c1f0866d0ea6 0x13fc3ad82bf0eaa 0x7ac15142bf802e 0x54c1ba835912da) (w 0x2c405280a68547 0x15f441385f8814f 0x16fc05380ff0546 0x9ac0a982f90662)) (q (w 0x1d4c1c382430e9a 0xf3c1f0866d0eae 0xfcc1fe8755048e 0x8f400b82bf07f2) (w 0x1d6c250875f0e9e 0x1d8c3ac876709fe 0x176441a40a78466 0x13c16d80b1151e))) (q (q (w 0x17e419f42a388e2 0x1734413854d058e 0x16ec50586090bfe 0x35c15185531426) (w 0xf3c3ab80d101b6 0x1d3c47d81530eaa 0x5c13584a10ebe 0x91c336823d0e9a)) (q (w 0x1d643b184ff0eb6 0x29e11980a70ece 0x19b447d823d002d 0x1d4c1f083e90eaa) (w 0x1d343ac8767014e 0x29e27e82430466 0x17a440884a10c19 0x29b423882d9097a)))) (q (q (q (w 0xf5446987550eae 0x29c21a83df07ce 0x8cc3b184ff0eb6 0x1d9c11b8758814f) (w 0x1d5206dc4fd0466 0x36e11980db0a02 0x8de40889010769 0x4d40b085f306b1)) (q (w 0xfbc212828501ba 0x204422b88a70d26 0x107c28087570eaa 0x1d9c11e801704d6) (w 0x1d343b180db09fa 0x246407c82330486 0x105c1d0879c81bb 0x1d5c0b0841d087e))) (q (q (w 0x115c0c183ef0d26 0x1d54141864f114e 0x140427e85210dd6 0x13fc3ad84710ebe) (w 0x1d4c11e80171232 0x90c3a680db01ba 0x29e1198763014e 0x1c4206dc3a1087d)) (q (w 0x8d433440dd814e 0x65209ac0a701ba 0x374484872104b2 0x24c409a84ff014e) (w 0x107c38e418381ba 0x1bac141c44f04b3 0x29c39480a70306 0x1cb447d81948307)))))))))) (q (q (q (w 0xa162168808832b 0x5c05381950e25 0x8bc27e81350452 0xfe437f40dd81ba) (w 0x60c06e871e826b 0x8cc38f40a7814e 0x11fc05340dd8eb2 0x1efc22787ae814f)) (q (w 0x65628d80a68307 0x40c14c80cf06b9 0x17342c282c5138a 0x8e4311825f04ce) (w 0xe1c10c874f09d6 0x179c178422982a6 0x7c442842398012 0x1184208832c8547))) (q (q (w 0x140433b42bf8656 0xb6e21886628593 0x19e2164c2470591 0xb86053851b048e) (w 0xfe4172c4fd0d0d 0xb2617081ab0592 0x22f2175c41f05c1 0x19042e682c30862)) (q (w 0x5c13582eb0cf6 0x9ac29582e1047a 0x8f611e80170592 0xa6c331843105c1) (w 0x91c17280a7047a 0x1c7c11ec51d10e2 0x593 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,131951194325124),(11,1474612),(13,8412679134459850465366),(15,2150158272584468679683760567369749),(18,8560262142083443769477),(19,7140101458947501073167453675315225),(20,65287897924442826694860933),(24,10330505465492771381255),(28,127558852092039),(29,131954348261448),(30,113260906135695),(33,132506655170695),(34,8523301086194899755143),(36,10330320810210796642311),(38,10330559504839539302405),(40,60147638608557099930869782),(44,139102114029751),(46,9150490364358582894712),(49,5030552625516973389041000359534712),(51,65289410570969868984828037),(54,4381532849361518494536726897410193),(58,71334740884036637108084869),(62,72845898136035275568423069),(69,12953395252),(70,25692072022792769380810781),(72,515045321926098099812703469702),(75,9150553435095270719608),(78,6641530511650326749316),(81,168797668150216573936684183442075429158916),(83,16711999542),(85,123709421092950),(87,29319587319862861882433561),(94,62870636581019528467644549),(99,136353871921272),(100,4868350302393597628638938247872644),(108,1012719580079057849254460727304),(109,77379554481080115515359377),(110,136904230830134),(118,38552297649236088443385209427043041416),(119,1589788262325731348),(121,1040450275608043655),(123,1139543209829441698),(126,131955757621360),(136,8080642264526599913619),(139,27807507699133690547486740),(141,626464157218677831915835392145),(143,8117414156583860076684),(144,5111761502976050173715964948095124),(145,16913186940),(151,309519165776233364882236907537),(154,37783101282034714451451936),(156,11806208974138932191261),(161,8264852992934283845665),(171,756693258352181276),(173,1013427027905683604),(177,131956831363184),(179,14647012062339038109700),(180,548888),(181,32040297616812779986280454),(182,1139520667827249177),(183,12953509940),(187,881497936615941439803562860549),(188,9187519003930767466689),(189,1315106069726666756),(190,1080981019094589574),(191,4464580495730469937225),(193,117661166960712),(194,54504919637412299927791182603600052273),(199,136903560536246),(200,72846340893926240267346056),(201,8560329690579020873862),(202,16711999575),(204,29319845709400527020957716),(205,13909408034862441865241),(206,136902621012040),(208,762601289780547599211818008582),(209,32038858770779428822024222),(210,864796144030818462),(211,15436791929),(212,4464580475937247166496),(213,118207701319704),(214,102266259734690),(216,96725429056282854917668884),(220,1878069770264682541),(221,117657945710616),(222,58488567378209362339718681320772436000),(223,1697903792319922201),(224,1044961014946766885),(225,1711473423597674603),(226,139104865665144),(227,68010010372119423368839315),(228,1396146124343336982),(230,10551758312384275669014),(233,1085494517279514710),(234,563009331076177940),(235,105016045478050),(236,9298194951023394496617),(237,1391681011582509109),(239,1265547233580154912),(241,131402243891334),(244,96717644530288697423372305),(246,11806479192864682352657),(253,544751954487240799467821211788),(256,126457259958344),(257,9298239987019668201577),(267,36573843402994766265679897),(271,1121528813937549409),(275,139102583701558),(276,1260141845905153539117476244394433140417044500),(283,841868142865294004376612544566),(284,65894427121817113412665477),(286,136904701190168),(295,11363577191111498047513),(296,623994323171112632275012427829),(298,900829339633246374),(299,8892371100951109099721),(300,15100870742),(301,6678505075586893078685),(304,138555176222816),(310,819735405523927143),(312,68725986828317),(315,307041168638452088749129302044),(316,307041168527758110209454997532),(317,869298643609600157),(318,1387155418836803613),(319,9335137972723360481437),(320,1139514621251829917),(321,16980385960),(322,119861197504680),(324,4612194975767178092576),(326,500914421643819640010504582637496452988972),(327,7084410015749225414812),(328,240180014953544966570481205268),(337,4169401053807041282065),(338,981899631222128785),(340,7181353014),(341,414377898989232148),(342,3136216737647471829014),(343,279804977834523933116106801160),(344,436895896656142365),(345,1441256895997812768),(346,105015642783906),(349,1040449724912836774),(351,4706091022239764451812286135337095),(352,11806479192865823432752),(356,1121523315841433624),(358,15571148963),(361,136354810757204),(362,896305396087570564),(365,118207700779032),(367,16979255381),(369,10810242428942808555524),(377,66498890031626076663390340),(378,1026937276964839556),(380,3579060206902842753046),(383,391853301903335431),(385,8043748802220925706402),(386,186922681524277),(392,8781695141207252517064),(393,8486475169636828758150),(394,1035945575865442438),(399,15089733919008555704326),(404,3416421),(408,15053020595190753755202),(409,9298244508218461790415),(410,923326993851793540),(412,8892371087755358773410),(413,26297272793355832021737497),(414,12986944723789791436832),(416,1040457422434017446),(419,193520556679200),(420,841829452995819715360890863620),(424,8560320689428623818916),(425,4868332964281059952614886513688712),(428,19647258394216945212899348),(429,139104396042430),(434,2150158271677700482952799449350159),(436,1531279404348022804),(437,1085494519158989007),(439,7637744768020833730696),(440,10330613570575056158737),(441,8560329699376321839238),(443,14647043593583743614985),(448,3568263527607189246879915393821370851401130001),(449,138553901154359),(456,1085487370991116421),(458,4612172460519162650655),(463,77380144857964065217847501),(467,70125999545369695016329352),(470,136354877866039),(481,1040449724912705683),(485,9187518998432538239112),(497,977398225181523992),(501,1117016416337518712),(502,1878056575655550996),(512,1013429776953188485),(514,141295566585920),(515,3568289390562598732611920067987327424508715033),(520,1076480171736342663),(525,10330469431197724491796),(529,4169401060404111065105),(539,1585335794821406800),(545,13023964332519596982357),(548,34156213174255431157678112),(551,2072663),(552,235859270705184),(555,68725181423645),(563,9298194966416557285481),(566,8486403093895547002934),(572,1121527164602982497),(575,16712081639),(581,1085494519158726825),(586,15089760920264280948740),(588,8855337975369738035254),(590,139104864895076),(593,13134590744420476887108),(597,14020088501504192389180),(598,1711436584655921197),(599,13429734148748914294828),(600,307042076661112988414421516332),(601,8855473066865884733464),(602,138555176222744),(604,3726625148993857298457),(607,279805883643336819066108297233),(609,1711436585461653564),(612,10330505479785952739345),(614,12987070831176964382751),(616,37783101291044111051563044),(618,711647912471830561),(625,36573843402994766265679903),(630,111225344864159682556985361),(659,12544240880419003080729),(662,16644751528),(665,1441187618040832017),(670,10330568530181138620436),(674,9445818464106941358256),(678,96718677692073663508422681),(680,1040437078246555702),(681,1769950938648330244),(682,1787965337157812228),(683,3449113),(684,1751958533056086060),(685,1823994134176776196),(686,1842008532686258180),(687,2213847997219260776468),(688,3579060207452397240342),(689,2531609),(691,4612172464368527114300),(692,3547445),(693,117660629598263),(694,21763099804354644795244548),(696,100063880069172),(697,3350799),(700,212945636025492529259076435972),(705,3514649),(706,3547417),(708,3318043),(709,1585320401322909727),(710,3383583),(711,3547423),(713,3219749),(714,3252517),(715,8117414155484079988869),(716,32154296157680088226234794372867031032733720944672),(717,11363649248705133256724),(718,16979525732),(719,14352044320389790793794),(720,1783483730447679532),(721,4464580457792821952520),(722,1819512527466643500),(723,1842030525603495980),(725,18611342099259593226771535723690819600),(726,229252201357332),(727,14942340130748496445506),(729,36573843348944971653914646),(730,1585320401322909721),(731,3547447),(732,72846304000435343800713412),(734,139100435710006),(736,4612122903329061986333),(742,3547457),(743,3252549),(744,1044962120633344135),(745,122416283436329225825755142),(746,207266331328604),(749,563003283292291101),(750,257515709381282286892631638024),(751,3514697),(752,92368775725188),(753,14610298737421724516418),(754,1035908187637710969),(755,995412629462950021),(756,16912449623),(757,136903560536150),(758,972895730301067411),(759,33852395074151213481426960),(760,563009333223923732),(763,14942245541958624911366),(765,84628386424209449347653654),(770,235851754471456),(771,1134987379439861884),(773,2150098845719631791801134525636612),(775,1966243),(776,14647012049144898576388),(778,1585320401255964704),(780,136353804714048),(782,70126220906302428157116551),(783,3481969),(784,810733705034899477),(786,14352044306644888551455),(789,3449209),(790,74962293115141568198664312),(794,819735405523927094),(795,1035908187637710950),(796,10330415389651463487507),(797,900799097895395409),(808,1117012568181407864),(809,1878047778421514265),(813,13577312604388730724423),(818,382842804113686548),(819,1335320),(824,1117003217701371920),(825,1008926177124515936),(837,123314344747336099095494722),(845,66498890031623881197068435),(847,8412417925680926089244),(849,14610298723676822274079),(852,1387164214124249093),(858,14428954654),(860,118210922348574),(861,4612172442925433061408),(864,8412616104406569263134),(866,132506655170726),(872,15089945617330784911409),(874,16644882519),(876,8855473070164419616798),(877,126035128763687424691183637),(878,1062977070777794597),(881,8855464076159304409142),(883,8855419053362740609158),(884,138550679928953),(885,138555177050236),(886,1080989268317249641),(888,8486403099393105141824),(890,14362787961),(891,1135044006637436992),(892,16644751542),(894,12987016787981436035104),(897,136354475016279),(898,138553901154425),(899,123159664599136),(901,1080973868241920017),(907,8412616117600708796470),(915,1117024662406365289),(922,9298240002412830990441),(928,2069018730951779147328130038013958),(935,1491011),(936,1080990362527146085),(944,1026930677478531177),(963,15975272216736261414920),(964,9298185943824139755625),(966,1878069771674361916),(968,132506654875831),(970,14905446628856175190060),(973,11806353092076257116189),(974,981897982156128310),(975,106389641527147772022104089),(977,7047444454062500708488),(979,1116972980930379896),(980,72845344589573134576918664),(985,1035953272043544681),(988,1135026966690889852),(1011,10330559516384881221654),(1012,11806425149670295044141),(1017,1121527164602753222),(1018,262470492037476332793191841836),(1022,1585320400517603345),(1023,1085494517078237350),(1028,119860593524904),(1030,6715299436706505596949),(1036,2892057),(1037,563009333559468052),(1038,3210048738393241862152),(1039,1387155418501259289),(1041,3383607),(1042,1265545583842869270),(1043,3416445),(1044,37783101264009320020279328),(1045,563009333559525408),(1047,59243416400319521383055493),(1048,15385147569556574478372),(1049,544759509646406076895413289100),(1050,99136086640987943144554504),(1051,1387144422915022873),(1052,8855464076159572877366),(1053,10268639296),(1055,12147720312),(1056,36574175444402937182822425),(1058,574473094970082798742581878982),(1059,9150292209824074612856),(1065,111225344855152483302383633),(1066,3416405),(1068,10268180534),(1069,4295409688),(1070,37782916796576829731733536),(1071,29319845709414273399390228),(1075,5608269612853527756824),(1076,3514721),(1077,2892097),(1078,2398355985748044546068),(1079,1040450275608436886),(1081,3449173),(1082,8486529217774857560160),(1083,117661167575174),(1085,71636566447463096423882820),(1086,29319845686869884097691656),(1087,139104864895060),(1088,16979525716),(1089,1071983720276877513),(1090,7933005284632488460420),(1091,8560262140434176327816),(1092,3416373),(1094,9445872508949925167261),(1095,16711483516),(1097,7969952819276588228755),(1099,123314603042287727034376258),(1101,3514709),(1102,21542936680),(1103,10330559504839942021139),(1104,436899747094331412),(1106,563003283292266521),(1107,4612100396326712680473),(1108,1711436584387575837),(1109,7969952819276588228756),(1110,123159664394295),(1111,959367336615452819),(1112,3121473),(1113,4612100385331395133472),(1114,136903426236500),(1115,981897982156210240),(1116,136899398647832),(1117,93098061459261193252405252),(1118,711652310518341665),(1119,1531277205324603421),(1120,3449161),(1121,864776896871931929),(1123,31435650338658765257310216),(1125,194072191664188),(1126,37783101264017566357487648),(1127,229256563884092),(1128,1000352269977598010409617891360),(1130,36573843402994766131421215),(1131,563000536661000252),(1133,77380144655278989489971345),(1134,9150666049822886010953),(1135,1531274456545533977),(1137,12987016787981905764384),(1139,563003285909766176),(1140,136903559659574),(1142,4612172442924828983328),(1143,1585329197751197713),(1144,14020088505352482988085),(1145,15436529751),(1146,25692072022796618007052313),(1147,7932996253789706584092),(1148,118210385412126),(1149,4612122914324849532953),(1150,563000535318700052),(1151,58035080926042198874169369),(1152,8412616117598292582454),(1153,1441249191900200992),(1155,1387155418031357977),(1158,209463475404832),(1159,15975159608603635302422),(1160,837766848812695697),(1161,279804977834523939713378205728),(1163,14905446628856040955950),(1165,136903559659584),(1166,616558821707591674436558168089),(1167,19647332181193240051105812),(1169,12987070831176964505632),(1172,14362673207),(1173,10330415389651463372805),(1174,1711436585125814325),(1177,39881383643390443131807643919503704200),(1181,1878056576125411405),(1183,186926976696405),(1185,1711436585461260333),(1187,138552894521374),(1188,132506655056073),(1189,118209714241566),(1190,11806479192865621934111),(1191,136349710483510),(1192,1040449725718405270),(1193,508960088569397265),(1195,1085495069048881318),(1196,4464580475937112850464),(1198,136347495350296),(1200,8855247886883912065045),(1201,132506722295974),(1202,132506654941350),(1204,972895730502393991),(1205,1071983720276615337),(1206,19647332235236435579551764),(1207,111225344864159682557190192),(1208,5030428807029197617490431284813844),(1210,111225787599528250737033264),(1211,1585335794821406752),(1212,3579028655863706583048),(1213,9297978721614351212598),(1215,1878069770600489028),(1217,574473094970082794893887996036),(1218,65289669010057028514799751),(1219,1585320400450560032),(1220,1873515038850072596),(1222,12544240884268098854917),(1225,1585320400047513617),(1226,12215189607),(1228,14362673273),(1229,16644374615),(1230,15436415063),(1231,14362673255),(1232,544997683828957216),(1233,1080989266169765993),(1234,139104194404542),(1235,136350113136736),(1236,15436415097),(1238,1035937876733272169),(1239,16644374583),(1240,1139516821281767452),(1241,4464580457792821968916),(1242,1878056576125411401),(1243,869287097865052176),(1244,14429782046),(1248,27918278760),(1249,100616455315606),(1250,10330613566177009647636),(1251,11806208971389683367967),(1252,11806479192865823432736),(1253,8117540287063193264261),(1254,9150485859658302169097),(1255,277331515939669825596911108140),(1256,1585320401322631193),(1257,100065759666200),(1258,11806353092075787255839),(1259,11363757346092111798297),(1260,9187518998432269648040),(1261,1121523315305422983),(1262,136351656902680),(1264,1387144422915022868),(1265,11806208974138932191257),(1266,77380144857966262831538351),(1267,8781695141207319584934),(1269,52896740328292604724740232),(1270,206716307120201),(1272,17614096554156082120668585983861948447),(1273,1585320400047562769),(1278,8855464099249048592480),(1279,126454038732824),(1282,1531292599292960788),(1283,15089914069593136472110),(1284,12986944727637813633041),(1287,16644489303),(1288,11806353092076257017881),(1290,1711436585125765173),(1291,136354543009912),(1292,117661972242516),(1293,1531270603892400133),(1298,1080990369707925609),(1299,126458870366295),(1300,16979918932),(1302,11806425149670160703520),(1303,12987016787981905371153),(1307,136354542321694),(1309,74961259836229473207877752),(1311,10330505479785952755729),(1312,119687825583426245512011807),(1313,77380587593317786634698909),(1314,8560262142083443753095),(1315,33853833920188962826453008),(1316,15385147562959034818633),(1317,117660630065216),(1318,2150158270771006118226982751887364),(1319,15101075639),(1320,117660697174102),(1321,116560447348820),(1322,896320791733518471),(1324,14362632313),(1325,136352395354232),(1326,139102583947432),(1327,136354878374008),(1328,127558852731087),(1330,126456723087424),(1332,126458870571104),(1333,8855360501617366343785),(1335,31435650307131916048015368),(1341,4464621025926817783839),(1342,4464621025926817783833),(1343,208923115102268),(1345,19647258425753687946420244),(1349,1121476580557750375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x962170c929014d 0xb2411e80a70a36 0x91411e87128593 0x29c10c89d8848b) (w 0x8f4122866885cb 0xbae01c861c848b 0x1ab2176c23d05c1 0x10c417642f1847a)) (q (w 0x14043e242ed85e2 0x13fc29584c307f2 0x9ac16185c5104e 0x51c053829b002e) (w 0x8fc164824505da 0x8f4394823d0cd2 0x13f425a423d88fe 0x1054419423d847a))) (q (q (w 0x1c6416c871a847f 0xb262008024848b 0xe618580390655 0xde01b803f057d) (w 0xfe009800f0dcd 0x5a06dc16101b5 0xfb44c442bf8a06 0xbc6385865c85db)) (q (w 0xc0609183d70f7d 0x1aa2184c2430e35 0x2c4027892b0ac6 0xc3612f886c8617) (w 0x1dc418ec8fb0f81 0xafc11e8123032a 0xc8605388ad09fa 0x86412189db0325)))) (q (q (q (w 0xe2191c485014e 0x117a17ac00305ea 0xbd40c9832d832e 0x29c10c84ff0a02) (w 0x10a407a433f890a 0x14004832110de 0xdb4191833f1306 0x29c10c87f3108a)) (q (w 0x140417a823d01f2 0x1dc207ac48509fe 0x6543e088fb031e 0x3d41838123115a) (w 0x29c15f82190a02 0x1ee207ac4fd047a 0x65c1e5418f884e 0x3d428083210576))) (q (q (w 0x65e121888e81eb 0xb8407ac24301e9 0x29a07ac0f505ca 0x109435e42bb8ad6) (w 0x207c44485c513c6 0x9ac0ca87c105c3 0x8f405382bf0576 0x140427e80f50dd6)) (q (w 0x260c19689d88577 0x13fc20b82c90a02 0x29c10c82bb060e 0xfa15dc0f5090a) (w 0x5e449442e58732 0x3d415d8243014e 0x5e61fe84aa81eb 0x8f43e9891d0f81))))) (q (q (q (q (w 0xc041eb83e107ca 0xafc18b84fd01ea 0x251a07ac0a70a36 0x35417642bb81aa) (w 0x29c0a984310d96 0x2d427e80f50f7e 0x1cb437b82bf047a 0x13f43e884fd0ff6)) (q (w 0x7ac11442ed8a02 0x8643a787f50962 0x29a114c26704be 0xaee27e823d0576) (w 0x1bf41f889870451 0x2224304881f0f3e 0xaec07f857d0b0a 0x1e040a9847f102a))) (q (q (w 0x110423c84c5032e 0x14043e880b505da 0x29c15f87bf101e 0x65e07a84fd047a) (w 0xafc11e88fb11f1 0xaee07789228453 0x2d415d81410451 0x8f447d876d070e)) (q (w 0x23e2114c0f5057e 0x23ec053822901aa 0x1df2114c2bf047a 0x8f447d822908fe) (w 0x1dba114c197057e 0x83a176c2290a02 0xdda0edc26b03b6 0x271417ac101014a)))) (q (q (q (w 0x59c26186410b0a 0x12840ed81750b42 0xa5414c821f0f9a 0xc2c13582190e9e) (w 0x3d43e487ad02a6 0x87e053823d057e 0x15740b380310439 0xfcc4c383310bc6)) (q (w 0x8643a781790a56 0x3d43d6830b0f92 0x54c135886d014a 0x209c2e18823014e) (w 0x21a42e385570b8a 0xafc11e854d0b96 0xc4243821e8063 0x13fc28087c50e36))) (q (q (w 0xc60cb822905da 0x1ab406a81410575 0x90c3948431070e 0x8f405a8197014e) (w 0x11fc2808309057e 0xc607a8031033a 0x5e620f82430e3d 0x3d43d884b90479)) (q (w 0x98415f826b0fc6 0x14043e1419789fa 0x5e420f8773032e 0x17ac018c03109fe) (w 0x1f8413582e082f3 0x8f415f80a709fa 0xc40bc87710f82 0x54c48d41798a02)))))) (q (q (q (q (q (w 0xc411e81790fa6 0x16841bb810082f3 0xa5410d80a50b0a 0x7540ba86410532) (w 0x9ac0ed892d0d76 0x5e438e82430ee2 0x1f5423f87dd0942 0x1ebc3f087d909fe)) (q (w 0xafc10c874f0062 0x3d427e823d014e 0x14643eb4031832a 0x3d628c87c6814f) (w 0x36a0bcc0311339 0x107420b8809081e 0x293c38940db87aa 0x6560a0813f0e3e))) (q (q (w 0x19a40cbc2351329 0x7562138808833b 0xc4391822f1329 0xfec4d8853083b7) (w 0x3bc21e421b87de 0xe344db82ca81df 0x87e27484e703ce 0x1a6a114c0c31155)) (q (w 0x26ba117c413079a 0x76c4cd423583b6 0x9863088638847b 0xaee39387911359) (w 0xb2e15e814110b5 0x9ec26b8a7f09ed 0xffc34788db04ba 0x82e10585490d9e)))) (q (q (q (w 0x82c13dc5070e59 0x8b433480270e36 0x268421d872906f2 0x1c544f9864b0596) (w 0x18cc2c282a70e4a 0x18c44348629104e 0x1c6438882bb0a3e 0x2662105c1db0e56)) (q (w 0xb2e0ed872b0862 0x1ab2170c4310e39 0x2972105c20b0596 0x14c428384b703aa) (w 0x3de29f86cf01ee 0x147c317861f043d 0x127c25d82871346 0x1c6c1fd821b0d1e))) (q (q (w 0x1cac21388090a0e 0x2664394853f03b6 0x1644d284c501ee 0xfbc15381db0e56) (w 0x8bc213830281ef 0x25a44e585e10bda 0x8f438e821b879a 0xffc1fc868f0e36)) (q (w 0xfbc10580f70e5a 0x86a07bc7110d9e 0x504450420b8d9e 0x1b74483421b816a) (w 0x1e442b489a314d6 0x118c50287230bea 0x76c395851f0a22 0x109c142421f816a))))) (q (q (q (q (w 0x17c424f819b043e 0x5c1168669016a 0x66e105871b0446 0x1c4210fc2bd10b5) (w 0x5ba0cdc0f70336 0x1024142421b8436 0x87c10d871b0826 0x1c440cd84310d5a)) (q (w 0x21a44e8419b81ee 0x76c395851f0c62 0xaec07b82bd10b6 0x76c395819b0e22) (w 0x65421c419b9372 0x147c3188869043e 0x202444685051346 0xb2c14384270d5a))) (q (q (w 0x66c396853f00b2 0x3dc38881db0e56 0x5c1588a2880b3 0x3de16586ad0a12) (w 0x8b433488a502dd 0x16434780f70e5a 0x1cac11a89990e22 0x107c4cc405983b6)) (q (w 0x1c7c0ed872b01ef 0x107c38f405980b2 0x65624089e682df 0x66e44b838d0929) (w 0x86e39180310e55 0x962111c50f002d 0x279429b423582f2 0x23fc0ce423d89ae)))) (q (q (q (w 0x76c01887230a06 0x1cb4280871b07f2 0xa161bb892a833b 0xac61c284a710b9) (w 0x65e01881970e45 0x1f1a15dc3f311cd 0x230c4d942cb8a22 0xc06284801685db)) (q (w 0x5a184c50d002d 0x89400b423b8476 0x936106824c844b 0x922125c20d0495) (w 0xa2c00b4249841a 0xc8641f80168517 0x5a191c20d0c41 0x8344b0401784b6))) (q (q (w 0xa3e106828e84b7 0x70a04ec20d0139 0x83409041c3841a 0x83610682368243) (w 0x8de3e780310f8d 0xfa053c031014d 0xcb60ad84190842 0x23b2172c38f05c9)) (q (w 0x1dfa0a7c14f03e2 0x5d4268433f8a7a 0xff4158427384e6 0xd164e58a3a8563) (w 0xd564e580bf0669 0x178a1aec9850791 0x2c407d8555068e 0xb7e16f85e881f7))))))) (q (q (q (q (q (q (w 0x1dd21b0c51510b5 0xc43bf84730a16 0xdd652d876486c7 0x30606080bb0669) (w 0x14ac496834b095d 0x75c279433584d6 0x1b6c4bf434b8a6e 0x1e9a1c2c3f911fa)) (q (w 0x10452a438b8bca 0xe3e28987568083 0x1621ccc90d11e1 0x142c3b0408b8116) (w 0xf061c487fc8743 0x9ac07b88a90e3d 0x1c621e5c0590e26 0xfcc3fa820b130e))) (q (q (w 0x14ac0da83ef07fa 0x72c14d8711125a 0x51c4a682c70586 0x3dc38f87150e4a) (w 0x1c4c13585130e3a 0x17141e5868f00b2 0x144c38e89b90bfe 0x11142858720879f)) (q (w 0x9ac28f820f125a 0xf3c44480590e26 0x1c8425681bc879f 0x2024455850b0e32) (w 0xb0c0e5842d084e 0x1ab40a3894d058e 0x1c941e884310186 0x1c7407b871f0e2a)))) (q (q (q (w 0x6d449643d58a26 0x9320dac26b058e 0x18c42e6886907aa 0xf2c34783cf0c66) (w 0x147402c871304d6 0x9c4389424d8446 0x3de07b871f00b2 0xc1c2f385ed0bc1)) (q (w 0xe841e6820b12d2 0x1c44391851f085a 0x3dc34785150a22 0x1c74126863d0c56) (w 0x1c4a07bc27b0a26 0x1404395420b80b2 0x13f40ce40f781ee 0x1444126c72b033b))) (q (q (w 0x5e4395427182de 0x9c44cf41798a26 0x18cc2b489d684e3 0xc221d0c9ed04f7) (w 0x3dc38d83f9114e 0x151c1cf88088797 0xdac23b84cf0832 0xc439585130e3a)) (q (w 0x144c17086ac873f 0xc241c285ff099a 0xe7c389872d0e3e 0xc439580590a0a) (w 0x3dc38d82710e46 0x5bc1c3843685c3 0x1ca44f6863110d2 0xb844cc871b0e32))))) (q (q (q (q (w 0x9c439180310e56 0xa0c396439f81ee 0x51c4dc4283873e 0x1c4c141871f1342) (w 0xb844cc87190e52 0x9c439180310e56 0xc4296428380b2 0x64c17481c685c3)) (q (w 0xb2417583250bc2 0x105c1e9825705ca 0x71e183847b0d9e 0x64e00585ed0325) (w 0xe4401183510755 0x9419582a506da 0x1044175402385de 0x64c01185e10072))) (q (q (w 0x71c183888308f6 0xf2c282872c8047 0x1c4c01183d90cd2 0x16417081c70e3e) (w 0x109c13887230506 0x8e138872305c2 0x1662012c37d09cd 0x25fc418828911e2)) (q (w 0x51c41384a107f2 0xc0407482488073 0x1782033c3d900ce 0xe4396806701e6) (w 0x16421887130d5a 0x147c314863110d2 0x1c5439287291346 0x1cac1ec80230e42)))) (q (q (q (w 0x3dc38d841f0e3e 0x1cac4d489490786 0x19e11e82808073 0x64e1cd84b7111a) (w 0x65c01c41c79012 0x18c443488ee8073 0x8c39489a30a3e 0x8f64a489a8832f)) (q (w 0x192c0ce872b032e 0x45401c815d02ae 0x93201cc41f0e3e 0x18143184157847a) (w 0x14ec0e341978a3e 0x25da0e3c6cf085a 0x8c39083f90886 0x1c4c0ce872b02a6))) (q (q (w 0x8f607b871b00b2 0x8f43968427038d 0x71e0b780390cd2 0x107c11ec19d0e3d) (w 0xfc40cd843a849b 0x5dc2d183b30056 0x1c5439280b50fce 0x161418b80230e42)) (q (w 0x18a419488550c66 0x1c6c28f863110d2 0x25da0bbc15301ee 0x54c28f863110d2) (w 0x66c180872c8337 0x93439589a302ee 0x164389841f0e3e 0x19a407b871b0046)))))) (q (q (q (q (q (w 0xe60e387290072 0x1c844d184650435 0x14a0bbc7290046 0x2a42a9856f0782) (w 0xb41f680b500a7 0x2a623883870636 0x2a40cdc0b90d51 0x107c38f80a9906a)) (q (w 0x1c54250872d0602 0x18a43198569048a 0x147c31888690bbe 0x1c6423880f70e36) (w 0x1c4c01187210072 0xb402941c780b2 0x14e1c388350636 0x18a419481c70895))) (q (q (w 0x11c407b82450a3e 0x8c39080390e32 0x192c2a180da838f 0x1c6427e872d025e) (w 0x1c8c39080f7048a 0x1c4c01c80230062 0x8f40e3872b03b6 0x1ab206dc1c70e56)) (q (w 0x9fc388843111aa 0x16438986cf04ba 0xe40ce872b0ec2 0x16606d87290046) (w 0x10b402c888d03a9 0x16606d87290a76 0x18a402c897f0e59 0x67439587610a3e)))) (q (q (q (w 0xe40118721048a 0x86a01cc0f70e36 0x8c390876108d2 0xe40b740598e32) (w 0xe40bc871c8073 0x36e0bc82588073 0x4be0ce82350e3d 0x1c8438c805902fd)) (q (w 0x4bc39583fb0046 0xe434780f70e36 0x5e40ab871c8047 0x8e06d871f0046) (w 0x1c6c1fd814d032d 0x1cac01c868f01ee 0x5bc0118177025e 0x8e10581790e3a))) (q (q (w 0x144c52840398482 0x36e121802280b3 0x86428d80a70df1 0x38e0718a0e814f) (w 0x47404780830225 0x39407187de81ef 0x19f4239867481c7 0x4be135878c8227)) (q (w 0x4bc0abc2250045 0xa9c337867d0c52 0x14d44b5412f8a3e 0x4be4ff812f0046) (w 0x11ac23a851310cd 0x8a097c219025e 0xc1c0dd416f8916 0x11cc0c687ff0cea))))) (q (q (q (q (w 0x27fc0b7867d0cd2 0x8a097c12f0d06 0x138c0d5416f831a 0x55c13585130cf2) (w 0xa4c15b8663025e 0x1d52097c2a70cde 0xfe411b417792f6 0x5e622a8031102e)) (q (w 0x8a035c06b0045 0x29c474417f8466 0x65e4b58022831b 0x8a0cec08513d5) (w 0x124401141ab8906 0x1ebc239851e838f 0x76e28a875883ab 0xbc202dc05b0045))) (q (q (w 0xecc3aa420b8c76 0x89642a821b8a2a 0x8d607080e70f4d 0x1fe20c4c1890045) (w 0x142c3fc423d936a 0x8ae11580228483 0x1d52121c2470045 0x1d72122c8b50a32)) (q (w 0xd3c27842478a22 0x14dc1598544849b 0x966443867284af 0x54c35e84250fa5) (w 0x4fc33d425d827e 0x1a22138c8bd0d7e 0x50a13fc14d028e 0x4fc342414389aa)))) (q (q (q (w 0x62c01142838d92 0x1a940a486848317 0x281c44b843a8293 0x8943144289828e) (w 0x11d404580b50a3e 0x896420874d0eaa 0x18a442a85050419 0x11d418b85710a3e)) (q (w 0xfe40bb80f90eca 0x8363aa8765044a 0xa0406080570f45 0x574098811d0232) (w 0x2444011413180f2 0x20c0478133021a 0x1e4072815d00ae 0x10a4217879d0262))) (q (q (w 0x67412440578dae 0x165c02f83db0516 0xa6072815d0052 0x464014810b0c69) (w 0x1b5c02b80c10236 0x10bc3ce807902ba 0x41407b40298852 0x47405d80c1021a)) (q (w 0xa414381fb023e 0x1b5c217879d00f2 0xa6113842902ba 0x1e7202bc337047d) (w 0x8a02fc4150816 0x11c2d14083833e 0x74c27e838a811f 0x181c0b683bf002a)))))))) (q (q (q (q (q (q (q (w 0x9b431b40bb8cce 0x2ec38480310466 0x29c31a40bb8046 0x2ec52c87090466) (w 0x2aa053c0110046 0x31411c40ab883e 0x30624b89ce8177 0x1d02062c13f138d)) (q (w 0xf6403640f785a2 0x7e167801e80db 0x20aa082c26b0b59 0xe34151410b87e6) (w 0x46629d834a821b 0xa4208dc4a70309 0x2cc50d411d82a6 0x47e0fe80228167))) (q (q (w 0x8a098c1ff0045 0x81c0114133840a 0x61623e802282db 0x8a0cec4890045) (w 0x7e4011419f8412 0x7de0fb802283a7 0x8a037c06f0045 0x194011407180e2)) (q (w 0x186030802280cb 0x8a0fcc2310045 0x6040114187830e 0x1a603480228303) (w 0x10e2011c23b0045 0x3341bb41fb87e6 0x7fe0b7845e83fb 0x8160b781ab12c5)))) (q (q (q (w 0x145428886350c6e 0xb5422d4207802a 0x82600a84cf059a 0x1e9c0188a8b0c6d) (w 0x6ac1044207840e 0x1b140ec4209802a 0x1c12112c2030f12 0x89e11281230682)) (q (w 0x119c09184cf0329 0x65611282270e6a 0x652112c5931175 0x2224314851f02de) (w 0x2b428889e1100a 0xa640ef80d8832b 0x4c40e981ac81b3 0x10ec0e683648263))) (q (q (w 0x7360968615123e 0x27c20efc53b1485 0x163421d81cd06fe 0x161430486150af6) (w 0x2020e6c14101fe 0x131c0124081805e 0x26401a8094804b 0x7600e817a806b)) (q (w 0x1fa204ac0bf040d 0x2541de40bf84ce 0x84a04ac3cd12d2 0x179c4e5417b814a) (w 0x10b421382588427 0x11ac03887e5060e 0x43c04f422788c6 0x27c09884f4813f))))) (q (q (q (q (w 0x133c07982090356 0x43e28c875881e7 0x3b2041c1e70105 0x1d64534819d060e) (w 0x36c3f686f30a2a 0x50a076c7730f62 0xc45134131833e 0x9ac19d41438e06)) (q (w 0x8ce28588748463 0x29e003800d014d 0x22dc25b81190a61 0x10b426781ab084e) (w 0x6ac2a8845c8473 0x93211dc4cf0432 0x12dc14785310356 0x8fc20a8238847f))) (q (q (w 0x10c41ad823b034a 0x63a0d2c301099e 0x119a053c0a70672 0x4c103418f8a16) (w 0x13e2004c009001e 0x74c23084f310f6 0x3e0d5818909a6 0x44003800d040d)) (q (w 0x16c0328206800f 0x1ed453d86c2801b 0x14443f287771002 0x149c3f840118862) (w 0x14443da87c70cfe 0x182c2ad88d08027 0x1acc0a085b280b7 0x91a032c76f0cde)))) (q (q (q (w 0x144436141d383f2 0x50e0a187d28473 0x101c11dc6d10661 0x14e1d78052847f) (w 0x92614f82a104ed 0x93613583f911cd 0x17c01442598e0a 0x7e4349864f0d62)) (q (w 0x51c0a68155085a 0xa40fc838e8053 0x17e28a81d28053 0x18a442a85050025) (w 0x4e180805f0a3e 0x69c12c843104e1 0x91a009c01300be 0x96628a81d382ae))) (q (q (w 0x9b628a8157071d 0x1eca009c01304b1 0x23ec4ff42598a0a 0x9dc12c81d884ef) (w 0x55c28a846c83b3 0xb2c02f801303b2 0x206c0e083b68027 0x4c53241bf837e)) (q (w 0x654353401394d2 0x107c00941958d0e 0x14541234013834e 0x18cc2c280268383) (w 0x1d720ecc63110d2 0x96628a85110456 0x4a13bc5150ea5 0x1494146401384b2)))))) (q (q (q (q (q (w 0x2212cc3f307fa 0x14ec21684270326 0xa1e1bf843a8327 0xa5c144823b058d) (w 0xa1c2d788d1053a 0xc1431985cd0dfa 0x21a430a862910aa 0x14cc2d2428b8c62)) (q (w 0x34c059855b0ada 0x1f9c44f85a30362 0xa2c341825b049e 0x18cc2b485850b9a) (w 0x147c3148855060a 0x8e615482710472 0x8e212dc1f109d9 0x8e61df83170862))) (q (q (w 0x168c2f180b30c21 0x50430a82870dfa 0x18c443480650d66 0x147c3148855060a) (w 0x1df4218866f016a 0xefc15480130472 0x22032ca6900be 0x77c11cc42d084e)) (q (w 0xa36336868703bf 0x18442b685330b41 0x1b2a147c89f01a6 0x2cc14786b103be) (w 0x93c3f385a30362 0xaa4003828d016a 0x15a42c285cd077e 0x2154182824d0c66)))) (q (q (q (w 0xa3a126c51f0c52 0x6c4127828d8166 0x198417686890b46 0xaa4138824d0646) (w 0xc142c285cd077e 0x2154319856904fa 0x22ea126c51f0c52 0x10c4126429185c6)) (q (w 0x1945348a65062e 0xa42032c05f0026 0xecc1da83f70042 0x40c00c828e8043) (w 0x17d42e685850fce 0x241c10881b70042 0x2d40a9846b0f2e 0x663a88163049e))) (q (q (w 0x227c0698a1b0691 0x160c44d87e70206 0x54c3a880190b62 0x10c436c4019816a) (w 0xa3200cc4b30032 0x2d40d8824f060a 0x20140ef86a08043 0x1c288827d02c7)) (q (w 0x144445f8162836f 0x6dc00385b11136 0xaa400c89ff11f6 0x29a45328247077e) (w 0x17c009831700ca 0x4e165841f0a2a 0x69a00cc1470515 0x128a009c1d30026))))) (q (q (q (q (w 0x1454009406585ba 0x1d9c0bb81be8027 0x19b4282862910aa 0x5043434163901a) (w 0x185452641b78d96 0x16140a087e7050e 0x252c31888690c66 0x1d6c336819b00ca)) (q (w 0x15a43a7875f0eb2 0x147c31483290c66 0x704115801280cb 0x6fe06a85fa8027) (w 0x15a42ef88690151 0x27b431986290c62 0x1d8c3ac875b1202 0x2a63a787530e9a))) (q (q (w 0x18a41c285050ecd 0x1d6424c80a913da 0x2a63a9874d0ec6 0x117422f830f03c5) (w 0x1454054403d807a 0xe1428286868153 0x19d434189ed0c52 0x6416d41d383f2)) (q (w 0x1bb428f81f90d06 0x8641df82a903a6 0x78e0fc867a83a7 0x216433741d383a6) (w 0x74e054821903a6 0x5ec4b781710105 0x6412d80df00aa 0x187c01580470552)))) (q (q (q (w 0x18a442a80b30c5e 0x94202ac6330ad2 0x15bc2bb80550a0a 0x15a442a80b3044a) (w 0x168c4d986330c52 0x3e41df82190a3e 0x11742628441016a 0x54c009816f030a)) (q (w 0x15628288fb0406 0x1ec43f583a10fdd 0x1ae202ac50500aa 0xefc154801914fa) (w 0x154376851f0432 0x1eec29387f68107 0x147c31488550106 0x1f8a041c0550dda))) (q (q (w 0x215404187b106d2 0x154376851f0c52 0x76447c4055816a 0x1db43be877313da) (w 0xaa40e980550ed2 0x1560548219077e 0x144c041c1f90cf1 0x60c4d087dc81bf)) (q (w 0x1c1c0a988fb05be 0x2a402a8a4b01be 0x1be4054c41f00ab 0xa3c4d9417b8a3a) (w 0x106406441838b46 0xdcc26c800b0006 0x5bc0c2845f08ba 0x194c041400b8026))))))) (q (q (q (q (q (q (w 0x18a400587d505b2 0x2a43d787dd13da 0x2e02a851302f6 0x15637488fb03b5) (w 0x10b4041c887007d 0x67403883d9084e 0x147412540a9860e 0xc1c0ce81ff0152)) (q (w 0x1bd4064c0130016 0x7e406481ba82f7 0x141409141d382f6 0x32428987d311f6) (w 0x32c110420383a6 0x54c35e89b3056e 0x1f4c3ec87dd0032 0x4c0b785130a3e))) (q (q (w 0x6c3ee4019816a 0x644fe88fb05be 0x3240bd81d30406 0x1be200cc0c91496) (w 0x107c00dc51d03f2 0x3ac11040c98032 0x6740b785d10412 0x4fc14986bd0df2)) (q (w 0x114c16382c10302 0x24b416b849f09c2 0x226c2e28641076a 0x8442d888890ad2) (w 0x48c135827b0a3e 0x107c289851d0a0a 0x3ae05a8013033a 0x109412e81830d79)))) (q (q (q (w 0x16142e687d90f16 0x66c289851f0c66 0x18cc2b4824f0b36 0x3ac3ea846f0a3e) (w 0xc5c0648679016a 0x144c005841f0fba 0x6420f86190032 0x444103400b8a3a)) (q (w 0x5c416b8009105e 0x57410783b10f52 0x15a4439806b033e 0x2824320863d0c9e) (w 0x23f42ff852b0142 0x1d643498177070a 0x145413584570ea6 0x5bc1b580430dd2))) (q (q (w 0x4c00585050d8a 0x4c362816f13a6 0x95c00440198016 0x14ec31984270b9a) (w 0x1d9c28f8029085a 0x6ac26787170eb2 0x4c412b40298026 0x109c21880090a8a)) (q (w 0xa2021c42d0a76 0x10a014c1f90a2a 0x19f43438473113a 0x6ac26780290cea) (w 0x5dc46b40298026 0x10e29187591202 0x4bc4ab83c70441 0x1454021816f03f2))))) (q (q (q (q (w 0x6ac00c802904d6 0x15200cc0130016 0x4c362850502de 0x147c0ec894a8053) (w 0x1d3c38b87530eb2 0x117202ac3bf0552 0x133c02a80c982de 0x6401485150356)) (q (w 0x154200cc0130016 0x4c00586c50a2a 0x69421388b68053 0x13743c08405085a) (w 0x15452489c080ab 0x1dcc014877508e6 0x2c00380190eda 0x4c00589490026))) (q (q (w 0x13e41cb83108033 0x21a41e08655033e 0x14143ea81d50c62 0x48c3e987af0a76) (w 0x4c0d584cf05be 0x1b140b786f88053 0x37c02140558a3a 0x9ac00988fb00aa)) (q (w 0x2c0a185150052 0x5bc4b240298032 0x147402ac6f90087 0x6400580290026) (w 0x32200cc0191496 0x81437a4029899e 0x4c0058019083e 0x2c01c866c8017)))) (q (q (q (w 0x14743b18753041a 0x1d6200cc00b0456 0x145400580190456 0x14140ff87668033) (w 0x32437180648193 0x8ac18b803b0152 0x2c00c819d060e 0x252a032c5150026)) (q (w 0x21542ff843d0282 0x58c28f821b09be 0x2034336881b1072 0x67411583170076) (w 0xfe400980a90016 0x76c00c80650a2a 0xe3a00cc00b0456 0x145400c800b0456))) (q (q (w 0x151411c80588033 0x5b40d584cf0a92 0x6600580130032 0x2c00c841f00b1) (w 0x1d9a00cc3010017 0x2c00c805982ae 0x20e42ea851e8033 0x1d640bb83090dc6)) (q (w 0x2c00c81570a46 0x147c4bf86288033 0x1d6418487171202 0xc0402c81571292) (w 0x6600580130032 0x56403b811f0131 0x6628a801880b3 0x64005c00b04d9)))))) (q (q (q (q (q (w 0x6ac2a282388033 0x1960b68549099e 0x6203bc22b0df1 0x19da005c00b083e) (w 0x1f343d681f914fa 0x1dbc529800b0f86 0x6740ff40198016 0x294c0098019060e)) (q (w 0x660058a190016 0x64005822b14a5 0x2c5298013040a 0x144c20f87c08027) (w 0x72005c00b0026 0x165410782110986 0x4fc0da81a90d46 0x15a42e6847504d6))) (q (q (w 0x27b431488270c66 0x2140fb81e48027 0x6626d81890572 0x19ba00ec03d1265) (w 0x16ba01ec8f90282 0x169430a833d130e 0x9942954085852e 0x17dc06789c48193)) (q (w 0x33e10c874f0ab6 0x37e4a681fb047d 0x8fa075c61f04b1 0x37c3df4111929a) (w 0x26841bf87830d72 0x37e0a9843b068e 0x25202dc0cd00b5 0x198408fc3ef1396)))) (q (q (q (w 0x9c413585db11ce 0xf34337867b0d0e 0x4be28888f68247 0x65406588a50792) (w 0xef4050835501fe 0x1614434843907de 0xc5c28f86330c62 0x7e417383cd12d2)) (q (w 0x50e2858a248263 0x4c60fc82710261 0x229421c811f0d29 0x21a40988781007a) (w 0xf340a1851f0c62 0xb9c30781f90246 0x10b42138223007e 0x70400885070862))) (q (q (w 0xd4a008ca690016 0x130c0d0403d82be 0x1a0c53d82da807f 0x6f208fc67b0cde) (w 0x224c1814123836a 0xf341098427110a 0x48a098c007085a 0xa742e6882710d2)) (q (w 0x18cc3148631052e 0x51c091c51f09c6 0x1d4c3a686b104d6 0x1a820b1c74f0552) (w 0x5b609888a50d3e 0x1d8a08fc11f0ce9 0x141c3b341719342 0x5c20bdc5150016))))) (q (q (q (q (w 0x141c00541718282 0x205410287048303 0x1fbc4a381471342 0x60e20f817b0302) (w 0x268440a80650e09 0x60c3c081f9036e 0x107c0bd81810fde 0x12640b1417b8862)) (q (w 0x1c5a0c0c5150eb2 0x14543ac81630a16 0x107c00583bf02c7 0x60e0bd83170862) (w 0x252a0c4c515043e 0x145420f875902e2 0x1940e041718312 0x47a0b8c18302e2))) (q (q (w 0x8ac08fc41f03f2 0x48a0c1c31702e2 0x142c376412384d6 0x48c3be41898016) (w 0x6560a089a10f42 0x65447c80df0d8d 0x18cc31885cd10d2 0xc5c21881890a3e)) (q (w 0x864154817b0a46 0x8ac0c183bf02e2 0x8ac3b940df82e2 0x37c35f87eb0026) (w 0x5ec218841f0306 0xefc0b882190552 0x60e138812281bf 0x19bc0c1850b0225)))) (q (q (q (w 0x10c420f800b03f2 0x864154817b062e 0x44e0b483bf02e2 0x10c408981f90cc5) (w 0xa742f7411382e2 0x138c4ac894d036a 0x18cc2e6826b0246 0x48e28f8629104e)) (q (w 0x16aa0c1c50b0f65 0x10ec15d81cb06f6 0x9c410b8959036a 0x107c35a88f904d6) (w 0x109c00483430862 0x864154817b085a 0x37c26e83bf02e2 0x209c31985cd01f2))) (q (q (w 0x18c443489930c52 0x3ea0cac1130a3e 0x40c08080a501a6 0x9841bb40d38282) (w 0x1da42f180d3009e 0x264c4c381fb0246 0x18cc318858510d2 0xcd207dc1410a3e)) (q (w 0x160c41385cb036a 0x167c06986130afa 0x11cc21d89870632 0x48e0a0826b0576) (w 0x6d4496829d0181 0x1734413854d129a 0x3060a086090bfe 0x48a0cdc50b0f25))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2060c4730182 0x11cc0cd80c106c6 0xc5c004834301f6 0x142c36040c189ba) (w 0x2c08980c1032a 0xc5c21684270862 0x5c410c82a902f6 0x78a060c0df077e)) (q (w 0x2c430840fb883e 0x16a40fa84c9147e 0xb1c0da86a30c4a 0xa742e68585104e) (w 0x147c0d486330c52 0x1f8a089c13f04d6 0x3ec08984730a16 0x3043c786bf0ee6))) (q (q (w 0x5ec218841f0016 0xefc0b882190552 0x5c411580df09ba 0x19ba060c00b0446) (w 0x141c34340df84e2 0x48e28387be81f7 0x7d20b8c0fb0152 0x18942d385a9112e)) (q (w 0xe044ac81a9053a 0x1734135894d036a 0x7ec31488270c66 0x5ee28f863110d2) (w 0x1db433783cd0451 0x176c0e1817b0d2a 0x209c434843b02e2 0x4428f86290c62)))) (q (q (q (w 0x241a1841f0016 0x5a4060842d084e 0x14540fc875282d3 0x2c07d80a90182) (w 0xefc08f818082e3 0x107c00881710862 0xc1c0ff89d2823f 0x107c008811f0152)) (q (w 0x17a08fc16908c6 0x1ae4331805f8152 0x47e0608431023e 0x1c60e380710321) (w 0x3ee07d87bf07a2 0xd5c07983c708b5 0x2ec06183bd069a 0x10b421380090826))) (q (q (w 0x1c26781ab07a2 0xefc0fc816281e7 0xf440388431083e 0x2c21684270012) (w 0xc9418389fe80e3 0x71c1e682e70736 0x141c07d80710cea 0x109c004800b023e)) (q (w 0xd82038c0c1085a 0x16e2038c071057a 0x29c0c740fb860e 0x304216800b0f7e) (w 0x1a5409d86b2814f 0x51c3b6411f84fe 0x8a406f41638d72 0x37e08f8163079a))))) (q (q (q (q (w 0x1bc1ce8131064d 0xb9c3228661023f 0x19d40a2813b079a 0x37c00480390cc6) (w 0x10c420f800b00e2 0x30421684270012 0x48a01cc00b0446 0x18c4434843b02f6)) (q (w 0x109c00483430a3e 0x1e0c35c800b085a 0x255a038c0c10f6e 0xa410040df82de) (w 0x1c4231818904ee 0x42014c0c10eda 0x11c4a8832f038e 0x2844d985a30196))) (q (q (w 0x10ec1f78379077a 0x147c31888690872 0xb9c1e6841f0072 0x2c21684270012) (w 0xbcc1aa809c80e3 0xc9401b8069069e 0xf3418389510656 0xc9201bc00705ce)) (q (w 0xe6c285818f02da 0x1c423180370286 0xa41e6850705ce 0x10b421380090016) (w 0x242014c03901f2 0x57c03c8047006a 0x22940fd869901a6 0xa1c09985070f7e)))) (q (q (q (w 0x24218803b0416 0x1ae4014842d084e 0x161406087b70f06 0x21a421d83790c66) (w 0xd600580390c62 0x147c01a80650401 0x62401ac0c10052 0xec03281828077)) (q (w 0xd6014800b006a 0x4c438288a5025d 0x26cc06589510792 0x10e41f783bd0142) (w 0x30428f863110d2 0xb9c28383cd0072 0x10b42138009006a 0x1a7c47b403b8016))) (q (q (w 0x142c45283250262 0xdc0a180a70736 0x141c173803b08c6 0x240058035079a) (w 0x3e4060842d084e 0xd72014c0290072 0x4c44558355073a 0x191c1e682e70826)) (q (w 0x5440a086b90d12 0x109c00484310296 0x88a01ac007085a 0x2c01c80350052) (w 0x17c3d840298182 0xd6014841f0182 0x76a01cc19d006d 0xf3420980bb012a)))))) (q (q (q (q (q (w 0x2c06087b105ce 0xa421684270012 0x2b4047403b883e 0xaf401d869d01da) (w 0xd433d80390022 0xf3421684270012 0x107c06080290f62 0x3ec53440118016)) (q (w 0x1ec417383cd0736 0x2420f80c10052 0xee005842d084e 0x118c1198227006d) (w 0x2401d87eb0022 0x1ec41e6842d084e 0x2c20f80c10052 0x1a7408f86568023))) (q (q (w 0xb9c1e68137027a 0x17c01a867a80bf 0x24005803b0022 0x10c435f842d084e) (w 0x107c06080290f62 0x422008c00b0446 0x1fc096812b0136 0x5fc0fc86848053)) (q (w 0x25e40fe81cc806b 0xe1c1fb81eb0b42 0x21a4013403b82a6 0x9e2e385cb0aae) (w 0x9c16280bf0075 0x54c186817f0f4a 0x10c4364403b816a 0x212034c17f00bf)))) (q (q (q (w 0x54c05a80270362 0x18242be8889053a 0x2d43f386650b0a 0x6c4305407182a6) (w 0x13c3d285cd0ad2 0x10ec4bc817f0c12 0x54c034803b00e2 0xee1c38035016a)) (q (w 0xec038c17f1025 0xee1df82a90b7a 0x205c042c17f0ecd 0x86401dc3f90076) (w 0x215401087e6811f 0x17fc2e685850ad2 0x2d421d89790c12 0x2cc081409182a6))) (q (q (w 0x171c30888550aae 0x8ec468811d0b8a 0x54c18685af0bc6 0xdfc0484095816a) (w 0x8641548069012a 0x2760bf87a5077e 0x184444481730429 0x281c16383590b8a)) (q (w 0x225c2f1823b0fea 0x29e0a980b506fe 0xa5c14e80bf8122 0xfdc1f8809d00d2) (w 0x1e941df82190552 0x7e4342808f02fe 0x1e52034c07102fe 0x16142b480cf0362))))) (q (q (q (q (w 0x1824025804f0b9a 0x54c05a843b12f2 0x161406788d080e3 0x1824025804f0b9a) (w 0x2d41c3843b12f2 0xec27e880b02a6 0xe1c27e880b00e2 0x21a402940718076)) (q (w 0x2e42e385cb1182 0x23e27e805e80a7 0x1624499858f0051 0x16941af806b0c12) (w 0x7ac11d865f0512 0x45421a81e703e2 0xa613381471016 0x13bc14383690961))) (q (q (w 0x172c42a861f10d2 0xa44ea85c50b92 0xc5c186886d04ce 0xa204ec147070e) (w 0x14c16282c304be 0x148c0478147013a 0x13f434283f707e2 0x1a43a783170076)) (q (w 0xa6c02f402980e2 0xec27e802900a7 0xc428c88008053 0xa401dc7631026) (w 0x240c04c402980d2 0x5641ce80790b9a 0x10ec338865f0c12 0xd7c1bf865112a6)))) (q (q (q (w 0x59c42a80b280e3 0x234408e80d90b8a 0x16bc2f1823b0fea 0xc341fb83f10d16) (w 0x54c47a8267016a 0x1c6214807080f3 0xdfc03880910d91 0x1ef4405815300f2)) (q (w 0x16f43a784fd00a6 0x1a1405483ac80e3 0x16f403884fd0f7a 0x1a401d802900d2) (w 0x17342b481b08053 0xa0400783ac8077 0x1ef432882d9111a 0x10b40c984270ff2))) (q (q (w 0x13f43b285050a76 0x21b2007c0070052 0x3a034c68b140e 0x3e003802903be) (w 0xa0408c84d31005 0x194425b888d08d2 0x14ec21684270ff2 0x3c00384630a0a)) (q (w 0xa40c987bc8053 0x141446e4029800e 0x1c600780290f7a 0x17a047c8251389) (w 0x1e4048c37f0122 0x146440180a90d0a 0xa440987a51016 0x1a204ec071062e))))))) (q (q (q (q (q (q (w 0x1d9401a80b50122 0x204c3d2880b013a 0x1a603883170052 0xfdc1f88297017d) (w 0x14c3b2803500be 0x204c3d2880b00d2 0xd603883170052 0x11141bf84cb09d5)) (q (w 0x1a143fc890700f2 0x2a428288890c3e 0xb1440185c50b92 0x202c00782990a32) (w 0xd40f580710f4a 0x7fa01ac0291026 0x12742328803060e 0x3c01a876508c6))) (q (q (w 0xd603880291026 0xf64214842f0105 0x1a1436480e300da 0x54c0a386710cbe) (w 0xa4038803502aa 0x13f4003800f08c6 0xa628c867e801f 0x592007c00f10fd)) (q (w 0xe0018087017a 0x3a01ac5190ec9 0x9a4541400f89fa 0x15a441b4053815a) (w 0x200c232824080d3 0x1a941fd888080db 0x2572007c4fd001e 0x1a12038c8030a32)))) (q (q (q (w 0x1f3c352807101e6 0x7740f0822080e3 0xe8c03080930006 0x1ec4198165033e) (w 0x11442e54003800a 0xa4c15a854d00fa 0x1fd2002c00702a6 0x173417d894d0a66)) (q (w 0x197c4e68609118e 0x1f41bc83a30876 0x81c04f81ad035e 0x1411081870316) (w 0xee43fc84690006 0x10d415e850b0776 0x54c07c87a51016 0x109c06386c90f7a))) (q (q (w 0x205c00383c5085a 0xbd44b640039006 0x3341428610800b 0x21a44c385e3000a) (w 0x15342e385cb0aae 0xa002c15304d6 0x1a943e783f307fa 0x205c1fc83ff00e2)) (q (w 0xe52f83ef001e 0x25c1e480410625 0xa4c213842d0176 0x10c43648003000a) (w 0x1e9440587bd14be 0x1f3c35283f307fa 0x205c1fc83ff00e2 0x22ac3284003801e))))) (q (q (q (q (w 0x18b42168427068a 0x9544ab4061879a 0xa4c14d876502de 0x1ef43d2880b000a) (w 0xaf412540798356 0x3c44e1407b81f2 0x1e4364807b02de 0xfbc03880610006)) (q (w 0xfe43e783f307fa 0x3c40b83ff0d4a 0xa6c0a389c88007 0x7e407287650d92) (w 0x197c035815d020e 0x1e342e2861b10a6 0x142c3fc88dd0942 0xefc34283e30186))) (q (q (w 0x46a038c81304d6 0x1a8c17d80250b9e 0x187c16381ef0476 0x180430185cd1182) (w 0x200c03682970c12 0x963e787a51016 0x88404b83c50175 0xd7c012816f084e)) (q (w 0x18242e682c70476 0xa6c14b87650876 0x1e9440580050526 0x54c409838704d6) (w 0x17c3e787bd00e2 0x2845418764800b 0x19441e488ab012e 0x51c2168131084e)))) (q (q (q (w 0xf344e5805f079a 0x1f3c3528003000a 0xffc13583fd07e6 0x3c1f7881707f2) (w 0x5fc28c81768007 0xc28083f9046e 0x14640424005801e 0x3c0028031100a)) (q (w 0x1c0c940038006 0xa7414b80a6800b 0x43a007c37f012a 0xc01887e502fe) (w 0x107c3f64025883e 0x232001c0250006 0xfe43c0402583ce 0x1e6280876f0ee6))) (q (q (w 0x3fc13280eb0b01 0x36c03c407b8abe 0x5aa03cc00309fa 0x874017825303a2) (w 0x1464124812d0252 0x1634411890702ea 0xab42be857b1112 0x1d940a080d5037e)) (q (w 0x1674291880b0456 0x10c4364877f07f6 0xc3f685070f9e 0x29ba017c0790d0a) (w 0x1f63de865f139a 0x1f2041c3cd1395 0x16a432d81f30112 0x73c25685590fea)))))) (q (q (q (q (q (w 0x209c30f8a1512ea 0x112421d85ff0c06 0xc21886c90282 0xff434287a51016) (w 0xe1c3fc84a107e6 0x20c3de88dd1026 0x1f3c1ff86a50a16 0x1fb4017881707f2)) (q (w 0x6f203ec3ef00f2 0x28544ba84e7039e 0x209c30f86091286 0xe1c2be85810b0a) (w 0x285408440838942 0x1fc2c78827024e 0xa1c01e86090bfe 0x4198858706be))) (q (q (w 0x12c0528133063e 0x40407f865f008e 0x1284185808306e2 0xc5c16987f911ba) (w 0x204c35287a51016 0x3543f68141102e 0xde403d40018d92 0x1740508273064e)) (q (w 0x22ac173880300da 0x1fe43288039045e 0xf34098842d084e 0x1e9400087bd0a16) (w 0x50440983f307fa 0x1a14115876501aa 0x1a9403e84310d92 0x205c1fc87cf07fe)))) (q (q (q (w 0xc3bf87ed005e 0x8ac01a400180f2 0x4017c0651006 0x107c03c80030efe) (w 0x25c2000c0031076 0x66436440038862 0x2d43f680010862 0xdd434285070f9e)) (q (w 0xf60a0805e8073 0xa8410e81d10259 0x40406483770b42 0x16142c788270372) (w 0x18242ff80a50b6e 0x3541c388e301de 0x109c01b80c680bb 0x1b2402e87bd033a))) (q (q (w 0x1e9440580010862 0xa01bc6851026 0x401b87cf016a 0x1a141d6803d0d0a) (w 0xdd43f68039102e 0xe2443e4003805e 0xbe3de865f139a 0x10b421384130011)) (q (w 0x16c364403780c2 0x40c015804f0862 0x16140a980ef0076 0xe1c3cf86090b9a) (w 0x1fb43bf87bd1026 0xe6000880b0f4a 0x40401982af0481 0x245c51640338096))))) (q (q (q (q (w 0x10c4364829d0d46 0xcc2ad855511a2 0x54c01c80b1014a 0x1e7c30485cd0b0a) (w 0x1fb43bf87bd1026 0xce000880b0f4a 0x215401988df0f9d 0x43de879f0bfe)) (q (w 0xce3f6877f1026 0x205c3fc84a10731 0x54c00085070a16 0xe63f6877f1026) (w 0x1bf421e8615001d 0x84081400f82a6 0x16142b488550fce 0x3c30485ff0b9a))) (q (q (w 0x1f3c05a84310d92 0x204c01983170072 0x54c3d2880b0002 0x1fb434280030efe) (w 0x54c029805e801f 0x8634286a50efe 0xce2bc809b022d 0xe62c286090871)) (q (w 0xefc019403d8002 0x1e6a019c7a50002 0x18242e6803b0c16 0xac02780330872) (w 0x401e841b0206 0x9a40a987a51016 0x10e2015c77f015a 0xaa019c1530002)))) (q (q (q (w 0x1a1400186a50042 0xca010c7bd0fda 0x141c40b826b1196 0xae3f6877f0002) (w 0x12dc44683a300cd 0x14ec21684270ca2 0x2d447d802f102e 0x54c000802b0f9e)) (q (w 0x8400387ed0efe 0x863428003001e 0x40c0238191018d 0x1dfc0a983cd007a) (w 0xaac3e7402b815a 0x1dfc13480010056 0x1a92015c1c7015a 0x205a017c02b006e))) (q (q (w 0xbc3e788fb000a 0x8401586a50efe 0xc3f68685001e 0x1c00b4003883e) (w 0x1e00381d6800b 0x253a007c83b0005 0x23c200bc003075a 0x1b2425081391162)) (q (w 0x1fe42838431102e 0x9a440980010a16 0x2dc541805e8043 0x9a40a680210f9e) (w 0x1a943f6800f129e 0x2a400140218006 0x8620f80208057 0x8b452f877f00ca)))))))) (q (q (q (q (q (q (w 0x1512017c77f0006 0x1f3c0638293004a 0x14ec28384cf06b6 0x1fb40a680170042) (w 0x1b22012c02f0d4a 0x205c019c4310b82 0xbc01286a50fda 0x8400181ab129e)) (q (w 0x72010c41f002e 0x197c11e818514c2 0xa6c4ea842303ce 0x18242e681f90eca) (w 0x1b240a3843d0bfe 0x5c1e887cf0862 0xe1c00780030042 0x43de87ed1026))) (q (q (w 0x1d940f889d4803b 0x7403581f90cbe 0x51c21e86090b9a 0xe1c00084310d92) (w 0x1fb4409800f0006 0x27543b2401d8f7a 0x10f430485cd03f2 0x960a380030002)) (q (w 0x1f3c4408071102d 0x1fb4010800301f2 0x57449f8106805f 0x17fc32f885500d6) (w 0xbc012843d03e2 0x7421886c9028e 0xe1c01080030002 0x1fb400787bd1026)))) (q (q (q (w 0xdbc02b83a8803b 0x27240f388170132 0x17340ae807313aa 0x10f421186090cbe) (w 0x1d9442381470536 0x39c11a86c9001a 0x7407280e101d2 0x44098387001e)) (q (w 0x1fb43de80210006 0x5c032877e801b 0x22340038544801f 0x133c1ad853b018e) (w 0x51c14d88b2800f 0x10c440b86c904d6 0x6ac0108001000e 0x7e43b287ed001e))) (q (q (w 0x107c00b8003001a 0x252400b802b0007 0x1f0a001c003002e 0x36c3bb4007914e) (w 0x1d32006c5190062 0xe9a007c0db02fe 0x7616b801780de 0x3d2006c00d0005)) (q (w 0x13f4018838311f6 0x1c3f740218a02 0x140427e841f0042 0x400680310052) (w 0x13f404240018006 0x140412287c6800f 0x374003803111f6 0x400788b9083e))))) (q (q (q (q (w 0x600182430006 0x8ac3bf40038df2 0x145c3ef40078006 0xc7c2af400d8002) (w 0x3e17f82f90662 0x72c0f7803f0345 0x15a4413854d058e 0x17fc06b80d10b9a)) (q (w 0xbfc21d800f0c12 0x1f7c40587a507e6 0x20a41c382190002 0x23340a9826b1026) (w 0xc0a988130f7a 0x1f7c227881704d6 0x8634280070002 0x54090839d00e9))) (q (q (w 0x10cc02281590ca2 0x44200ac42b115e 0x12840a988cf0b8a 0x15841b38448804b) (w 0x12840a9802506fe 0x18240168786804b 0xa60a9843b0ac2 0xc7c01484e511d9)) (q (w 0x54c2af810b0662 0x15b43c3402b84d6 0xdfc14380290c12 0x5436480250056) (w 0x157c05080b1014a 0xc5c401880b0f4a 0x142c3fc84a10216 0x197c0a988fb0f9e)))) (q (q (q (w 0xaf440b826b021a 0x9640980010fbe 0x1b24022817d0029 0x43432f802501ae) (w 0xfbc1fe83ff0d4a 0x1f3c13582bd0006 0x113c40b868511f6 0x204c00380010fbe)) (q (w 0x18a00ac8030042 0x162c0f386c9115e 0x1a443482c70d4a 0x190431f865f0b9a) (w 0x21742978379071a 0x142c3fc84a1002a 0x9ac47d87cf0042 0x1f7c409844f102e))) (q (q (w 0x1a1400381530002 0x200a00ac00d0006 0x40e24021801a 0xa600a89a6804b) (w 0x12844768a410d75 0x2942aa850b0ff2 0xa0c2af82ff0162 0x202c3d280290d92)) (q (w 0x434288130fbe 0x1c012881704d6 0xa4364402b8f7a 0x1a143ef802b01ae) (w 0xfac364402b8002 0x15f400b833f05ce 0x53c082819d0cbe 0xf743fc80a10942)))))) (q (w 0x200c015850b065a 0xaf434288130fbe 0x543f68001000e 0x360068025102e) (w 0xa436482830461 0x1c00687cf05be 0x1e34280010fbe 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429388853),(1,136351656640565),(2,783720903834050612),(3,1117024659184746549),(4,14631420108),(5,1736825),(7,1182071540036068061029989426118991138512904214),(8,1761401),(9,2535600816102031307675343092178969),(12,127005338362001),(13,14362550393),(14,8560302678878136180805),(15,262470492258846274375459053589),(16,136354877866037),(17,1253428),(19,794789545334485120562950823961),(24,2040039),(25,614083243860579406381454909469),(26,136351656640615),(28,154487894016032),(32,109414159147143),(33,132506654941367),(36,10330320810210796642311),(38,10330559504839539302405),(40,60147638608557099930869782),(42,1117025214242930889),(44,7674624744820420255880),(47,136353871233054),(55,13490069641),(59,16644751553),(64,9961593105865477586959),(69,1581108),(71,240180014953576495066407682068),(81,168797668150216573936684183442075429158916),(85,15101165654),(87,29319587319862861882433561),(98,11806208971389683359769),(103,8215069165220513699564082417418244),(111,1085495069048881335),(123,252565763055637102942576877574),(126,131955757621360),(130,1878069768452743188),(137,170161290305797828916345393786474832584729),(154,37783101282034714451451936),(164,9150287705672744706081),(167,37783101313542317509124113),(171,1499188),(173,1013427027905683604),(179,14647012062339038109700),(183,15503646887),(188,9298199461219823001693),(191,2039991),(198,16711860310),(203,130857387729079),(206,15638257865),(207,16174686353),(211,15436791929),(213,16175145191),(221,117657945710616),(224,15436529785),(227,16175145161),(228,1396146124343336982),(244,96717644530288697423372305),(246,11806479192864682352657),(252,1499289),(258,16175128759),(273,1744948),(277,1581239),(283,116556286443604),(316,307041168527758110209454997532),(321,9150296712871999447073),(323,1585329197751590944),(340,7181353014),(344,4612194978516762591264),(349,563003285842657312),(351,2039860),(384,2072628),(388,1876020),(394,1035945575865442438),(398,529902414494705247877689942041),(400,8322482228),(409,9298244508218461790415),(440,10330613570575056158737),(458,4612172460519162650655),(551,2072663),(607,279805883643336819066108297233),(687,2213847997219260776468),(691,4612172464368527114300),(697,3350799),(706,3547417),(710,3383583),(720,1783483730447679532),(722,1819512527466643500),(730,1585320401322909721),(731,3547447),(745,122416283436329225825755142),(750,257515709381282286892631638024),(837,123314344747336099095494722),(874,16644882519),(890,14362787961),(892,16644751542),(894,12987016787981436035104),(899,123159664599136),(935,1491011),(968,132506654875831),(980,72845344589573134576918664),(1036,2892057),(1038,3210048738393241862152),(1066,3416405),(1071,29319845709414273399390228),(1076,3514721),(1077,2892097),(1083,117661167575174),(1134,9150666049822886010953),(1145,15436529751),(1149,4612122914324849532953),(1159,15975159608603635302422),(1161,279804977834523939713378205728),(1181,1878056576125411405),(1188,132506655056073),(1195,1085495069048881318),(1222,12544240884268098854917),(1225,1585320400047513617),(1254,9150485859658302169097),(1262,136351656902680),(1265,11806208974138932191257),(1288,11806353092076257017881),(1291,136354543009912),(1303,12987016787981905371153),(1307,136354542321694),(1314,8560262142083443753095),(1315,33853833920188962826453008),(1342,4464621025926817783833),(1345,19647258425753687946420244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x361b888191325 0x1c28b87911005 0x1dfc00180010fbe 0x5e0a88048802b) (w 0x2b409b82750abd 0x10443b402581ae 0x5bc014c2b712ae 0x400381ab0006)) (q (w 0xff402889568057 0xaec001800f02de 0x9ac01586c901ae 0x8422781ab102e) (w 0x1c3ef880b0f4a 0x1fb40a980010f7a 0x205a007c685002a 0x8600087df089e))) (q (q (w 0x1d92015c425001d 0x200c28d81ab01be 0x35c40e82f705fa 0x1f7c01586c90506) (w 0x1a1400087bd000e 0x9451b4015802a 0x8400087df0d4a 0x285a010c00f0d0a)) (q (w 0x67c01081610f52 0x3c00a8047139a 0x1b52007c0070d0a 0x3c00087df00aa) (w 0xe00181f9000e 0xc400088f30319 0x5fc00140018006 0xe4c00440018002)))) (q (q (q (w 0x1e18e87d28007 0x261928a450629 0x1bd2007c5150001 0x1dc200ac0010022) (w 0x44289822b14fa 0x200ac001002a 0x4437c40218a26 0x4400a80fc804b)) (q (w 0x4438340158002 0x440dd80150002 0x141c3f040158002 0x52015c0010022) (w 0x1dc3b84015884a 0x443ec851d0026 0x400886bd0002 0x4005802b002a))) (q (q (w 0x2009c0010a26 0x400980fd0022 0x400881ba8027 0x19e2009c013002b) (w 0x2c000402d8022 0xc60088756805f 0x1f5a015c02b005d 0x1454154402f8022)) (q (w 0x4289802a806f 0xee00886bc8057 0xc201ec0110ee1 0x401e822b0a2a) (w 0x5bc0088028807b 0x6ac18b800f0062 0x1f4a014c001005e 0x65c3ea403f8022))))) (q (q (q (q (w 0x44c267803108e6 0x13743ec878b0a2a 0xa401d80110002 0x4c01e8001005e) (w 0x144400085130056 0x144c000802d0002 0x443ea40138002 0xe1ce80028053)) (q (w 0x7a016c0110f5d 0x41443482bb050e 0x147c2b386290c62 0xa415884a108de) (w 0x1c021850b0fba 0x23ec00780310022 0xb401e826b02a6 0x10d4009802f006e))) (q (q (w 0x428980010056 0xf2003c0010a22 0x2aa007c0010a26 0x4016800b02b6) (w 0xfc05080210026 0x7e01080070002 0x53c2b3801d0ca9 0x9ac00084a108de)) (q (w 0xa200ec3dd083e 0x760ce801d0a16 0x81400482e70155 0x71c1d2850b0666) (w 0x1f72004c3dd083e 0x2a0c0188009003a 0x9ac21286bd027e 0x69c20f85230002)))) (q (q (q (w 0xfc0058001083e 0x3c010801f005a 0xac0008013000e 0x6c0004007802a) (w 0x60008011000e 0x404540078612 0x2e00081568013 0x1dfa007c001057d)) (q (w 0x411140098012 0x401189dc8023 0x2042b9868a8027 0x16343048125050e) (w 0x3fc047857b0b0a 0x5614d80d502a6 0xc8200dc02713c5 0x413c401d8002))) (q (q (w 0x160008004803f 0x1fb2000c0010601 0x11540e04021807e 0xa541614023806a) (w 0xa640f4402984c6 0x59c01c80168057 0xfe442a898d0ba6 0xa401585a10b4a)) (q (w 0x5a016c1ed02a6 0x15f402680cf02ce 0xac2d285a1005a 0x5e0a981ed0052) (w 0x12011c00b0045 0x1bc001801900b2 0x1606a800c8007 0x291a006c0330d49)))))) (q (q (q (q (w 0x182406285b70392 0x9c002826304de 0x17c06a801b0b6a 0x202c3a789490f7a) (w 0x8dc40b84dd0eca 0x8400881790026 0x8c4018001083e 0x72000c0250fbe)) (q (w 0x12841ca4005804a 0xe21580028033 0x197c517886b002d 0xfe400c86c90006) (w 0x1fe4405874f000a 0x8c11b88030eca 0x4401280011026 0x17fa001c0070026))) (q (q (w 0x161fb86fd1276 0x5e143890f0c11 0x5c1f880a30029 0x560a980d50536) (w 0x5448980f710bd 0x7ac00f8253002e 0x28440d9804f0096 0x6c01384bf0bba)) (q (w 0xb6409a80d50536 0x17c0a98005070e 0x1d3c00187bd11ba 0x1f7c3b287f91016) (w 0x45400088130026 0x8c0128011046e 0x107c0104001800e 0x943ef80010007)))) (q (q (w 0x84057805e8003 0x1d94283841f046e 0x52435287df0046 0x4c07c80250002) (w 0xa002c025102e 0x1f7c0008005001a 0x1d9428d80250eca 0x6007800b004a)) (w 0x2c00080250011 0x1e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h92 h111 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1222,Z2346,Z3760⟩,⟨(R Z323 u5 5),Z1536,Z2679,Z3935⟩,⟨(R (R Z590 u28 28) u44 44),Z1791,(R u122 (R u121 Z2975 121) 122),Z4008⟩,⟨Z925,Z2020,Z3436,Z4077⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1393 u89 89) u123 123),(R u127 (R u111 Z2416 111) 127),Z3830⟩,⟨Z459,Z1570,Z2764,Z3954⟩,⟨Z723,(R Z1844 u44 44),(R u122 (R u92 Z3091 92) 122),(R Z4026 u20 20)⟩,⟨(R u21 Z1046 21),Z2052,Z3521,Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1437 92),Z2541,Z3879⟩,⟨Z496,(R (R Z1628 u28 28) u64 64),Z2803,Z3973⟩,⟨Z784,(R u101 (R Z1904 u69 69) 101),(R u127 Z3295 127),Z4043⟩,⟨(R u85 Z1106 85),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3613,Z4114⟩⟩,⟨⟨Z179,Z1503,(R Z2645 u123 123),Z3918⟩,⟨Z542,Z1734,Z2872,Z3991⟩,⟨Z818,(R u37 Z1959 37),Z3331,Z4060⟩,⟨(R u85 Z1169 85),Z2263,Z3661,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1227,Z2362,Z3764⟩,⟨Z353,Z1543,Z2683,Z3940⟩,⟨(R Z643 u5 5),Z1800,(R u122 (R u121 Z2979 121) 122),Z4012⟩,⟨Z969,Z2029,Z3447,Z4082⟩⟩,⟨⟨Z87,(R u92 Z1424 92),(R u111 Z2421 111),Z3859⟩,⟨Z469,(R u127 Z1588 127),Z2768,Z3961⟩,⟨(R Z747 u47 47),Z1867,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4030 u20 20)⟩,⟨(R u85 Z1068 85),Z2058,Z3545,Z4099⟩⟩,⟨⟨Z146,(R u92 Z1442 92),Z2560,Z3899⟩,⟨Z509,(R u92 Z1649 92),Z2813,Z3978⟩,⟨Z789,(R u37 Z1910 37),(R u127 Z3299 127),Z4047⟩,⟨(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),Z3617,Z4118⟩⟩,⟨⟨Z183,Z1512,Z2650,(R Z3922 u20 20)⟩,⟨Z548,Z1750,(R Z2881 u64 64),Z3995⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3339,Z4065⟩,⟨Z1190,Z2269,Z3670,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2372,Z3783⟩,⟨Z401,Z1548,Z2692,Z3944⟩,⟨Z651,Z1813,(R u59 (R u57 Z3001 57) 59),(R Z4018 u20 20)⟩,⟨Z982,Z2043,Z3488,Z4086⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1428 92),(R u127 (R u111 Z2427 111) 127),Z3863⟩,⟨Z473,(R u127 Z1595 127),Z2778,Z3965⟩,⟨(R u111 Z766 111),(R u37 (R Z1888 u5 5) 37),(R Z3208 u125 125),Z4035⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3569,Z4105⟩⟩,⟨⟨Z159,(R u21 Z1449 21),(R Z2567 u58 58),Z3905⟩,⟨Z516,(R u37 (R u1 Z1672 1) 37),Z2838,Z3983⟩,⟨Z795,(R u101 Z1934 101),Z3318,Z4052⟩,⟨(R u21 Z1141 21),Z2253,Z3632,Z4122⟩⟩,⟨⟨Z187,Z1516,Z2659,Z3926⟩,⟨Z557,Z1756,Z2906,Z3999⟩,⟨Z883,(R u111 (R u101 Z1995 101) 111),Z3359,Z4069⟩,⟨Z1202,Z2330,Z3712,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,(R u127 (R u111 Z2411 111) 127),Z3823⟩,⟨Z405,Z1558,(R u37 (R u21 Z2716 21) 37),Z3949⟩,⟨Z719,Z1837,(R u59 (R u57 Z3014 57) 59),(R Z4022 u20 20)⟩,⟨(R u92 Z1030 92),Z2048,Z3496,Z4090⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1433 92),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3874⟩,⟨Z479,(R u127 Z1599 127),Z2795,Z3969⟩,⟨Z780,(R u101 Z1892 101),(R u127 Z3291 127),Z4039⟩,⟨(R u21 Z1083 21),(R u122 Z2157 122),Z3602,Z4109⟩⟩,⟨⟨Z174,(R u85 Z1487 85),Z2639,Z3912⟩,⟨Z520,Z1726,(R u127 Z2849 127),Z3987⟩,⟨Z805,(R u101 Z1938 101),Z3323,Z4056⟩,⟨(R u85 Z1158 85),Z2258,Z3653,Z4127⟩⟩,⟨⟨Z288,Z1525,Z2675,Z3930⟩,⟨Z565,Z1770,Z2910,Z4003⟩,⟨(R Z904 u20 20),Z2011,Z3427,Z4073⟩,⟨Z1215,Z2341,Z3746,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1223,Z2348,Z3761⟩,⟨Z331,Z1540,Z2680,Z3936⟩,⟨(R (R Z591 u28 28) u44 44),Z1796,(R u122 (R u121 Z2976 121) 122),Z4009⟩,⟨Z936,Z2022,Z3437,Z4079⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1421 92),(R u111 Z2417 111),Z3832⟩,⟨Z460,(R Z1579 u63 63),Z2765,Z3956⟩,⟨Z741,Z1857,Z3158,(R Z4027 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2053,Z3522,Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1438 92),Z2553,Z3881⟩,⟨Z498,(R (R Z1629 u28 28) u64 64),Z2804,Z3974⟩,⟨Z785,Z1905,(R u127 Z3296 127),Z4044⟩,⟨(R u85 Z1111 85),(R u111 Z2201 111),Z3614,Z4115⟩⟩,⟨⟨Z180,Z1504,Z2647,Z3919⟩,⟨Z544,Z1735,Z2875,Z3992⟩,⟨Z819,(R u37 Z1961 37),Z3333,Z4061⟩,⟨(R u85 Z1171 85),Z2265,Z3665,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1228,Z2365,Z3776⟩,⟨Z378,Z1545,Z2686,Z3941⟩,⟨Z645,Z1801,(R u122 (R u121 Z2980 121) 122),Z4013⟩,⟨Z970,Z2030,Z3454,Z4083⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1425 92),(R u127 (R u111 Z2424 111) 127),Z3860⟩,⟨Z470,(R u127 Z1589 127),Z2770,Z3962⟩,⟨(R Z748 u47 47),Z1868,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4031 u20 20)⟩,⟨(R u85 Z1073 85),Z2061,Z3551,Z4100⟩⟩,⟨⟨Z150,(R u92 Z1443 92),(R (R Z2562 u49 49) u58 58),(R Z3900 u20 20)⟩,⟨Z512,Z1656,Z2816,Z3979⟩,⟨Z790,(R u37 Z1913 37),Z3308,Z4048⟩,⟨(R u21 Z1131 21),Z2250,Z3618,Z4119⟩⟩,⟨⟨Z184,Z1513,Z2652,Z3923⟩,⟨Z550,Z1751,(R Z2883 u64 64),Z3996⟩,⟨(R u21 (R u1 Z842 1) 21),(R u111 (R u101 Z1986 101) 111),Z3341,Z4066⟩,⟨Z1191,Z2272,Z3707,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2373,Z3810⟩,⟨Z402,Z1553,Z2693,Z3945⟩,⟨(R Z670 u69 69),Z1814,(R u59 (R u57 Z3002 57) 59),(R Z4019 u20 20)⟩,⟨Z983,Z2044,Z3489,Z4087⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1429 92),(R u127 (R u111 Z2428 111) 127),Z3864⟩,⟨Z474,Z1596,Z2791,Z3966⟩,⟨Z771,(R u101 Z1889 101),(R u127 (R u111 Z3245 111) 127),Z4036⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3570,Z4106⟩⟩,⟨⟨(R Z162 u20 20),(R u21 Z1455 21),(R Z2590 u113 113),Z3906⟩,⟨Z517,(R u101 (R u65 Z1692 65) 101),Z2839,Z3984⟩,⟨Z796,(R u101 Z1935 101),Z3319,Z4053⟩,⟨(R u21 Z1144 21),Z2254,Z3635,Z4124⟩⟩,⟨⟨Z284,Z1518,Z2661,Z3927⟩,⟨Z558,Z1761,Z2907,Z4000⟩,⟨Z900,(R u101 Z1996 101),Z3390,Z4070⟩,⟨(R Z1203 u20 20),Z2332,Z3713,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u59 Z1360 59),(R u111 Z2412 111),Z3827⟩,⟨(R u1 Z417 1),Z1559,(R u101 (R u85 Z2736 85) 101),Z3951⟩,⟨Z720,(R Z1839 u44 44),(R u59 (R u57 Z3015 57) 59),(R Z4023 u20 20)⟩,⟨(R u92 Z1032 92),Z2049,Z3500,Z4091⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1434 92),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3875⟩,⟨Z486,Z1600,Z2796,Z3970⟩,⟨Z781,(R u101 Z1894 101),(R u127 Z3292 127),Z4040⟩,⟨(R u21 Z1084 21),(R u122 Z2159 122),Z3608,Z4110⟩⟩,⟨⟨Z175,(R (R Z1496 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3913⟩,⟨Z521,Z1728,(R u127 Z2850 127),Z3988⟩,⟨Z806,(R u101 Z1941 101),Z3325,Z4057⟩,⟨(R u85 Z1166 85),Z2259,Z3654,Z4128⟩⟩,⟨⟨Z291,Z1529,Z2676,Z3931⟩,⟨Z566,Z1771,Z2911,Z4004⟩,⟨(R Z906 u20 20),Z2016,Z3432,Z4074⟩,⟨Z1216,Z2342,Z3756,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1225,Z2354,Z3762⟩,⟨Z334,Z1541,Z2681,Z3937⟩,⟨(R u92 Z605 92),Z1797,(R u122 (R u121 Z2977 121) 122),Z4010⟩,⟨(R Z959 u20 20),Z2025,Z3439,Z4080⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1422 92),(R u127 (R u111 Z2418 111) 127),Z3854⟩,⟨Z462,(R u127 Z1583 127),Z2766,Z3958⟩,⟨Z745,Z1865,Z3178,(R Z4028 u20 20)⟩,⟨(R u85 Z1060 85),Z2054,Z3524,Z4097⟩⟩,⟨⟨Z139,(R u92 Z1439 92),Z2554,Z3895⟩,⟨Z503,(R (R Z1631 u28 28) u64 64),Z2806,Z3976⟩,⟨Z786,(R u37 Z1906 37),(R u127 Z3297 127),Z4045⟩,⟨(R u85 Z1112 85),(R u111 Z2203 111),Z3615,Z4116⟩⟩,⟨⟨Z181,Z1507,Z2648,Z3920⟩,⟨Z545,Z1737,Z2878,Z3993⟩,⟨Z828,(R u37 Z1962 37),Z3335,Z4062⟩,⟨Z1180,Z2266,Z3666,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1288,Z2366,Z3778⟩,⟨Z379,Z1546,Z2689,Z3942⟩,⟨Z647,Z1808,(R u122 (R u121 Z2981 121) 122),Z4014⟩,⟨Z971,Z2031,Z3460,Z4084⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1426 92),(R u127 (R u111 Z2425 111) 127),Z3861⟩,⟨Z471,Z1591,Z2771,(R Z3963 u20 20)⟩,⟨(R Z749 u47 47),Z1869,(R (R Z3183 u58 58) u61 61),(R Z4032 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,Z3564,Z4103⟩⟩,⟨⟨Z152,(R u92 Z1446 92),(R (R Z2563 u49 49) u58 58),Z3901⟩,⟨Z513,Z1659,(R Z2832 u63 63),(R Z3981 u20 20)⟩,⟨Z793,(R u101 Z1932 101),Z3316,Z4050⟩,⟨(R u21 Z1132 21),Z2251,Z3619,Z4120⟩⟩,⟨⟨Z185,Z1514,Z2655,Z3924⟩,⟨Z554,Z1753,(R Z2884 u64 64),Z3997⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3351,Z4067⟩,⟨Z1196,(R u111 (R u101 Z2304 101) 111),Z3708,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4163,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1313 u25 25) u58 58),Z2375,Z3816⟩,⟨Z403,Z1554,Z2700,Z3946⟩,⟨Z671,Z1817,(R u59 (R u57 Z3003 57) 59),(R Z4020 u20 20)⟩,⟨(R u92 Z1020 92),Z2045,Z3491,Z4088⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1430 92),Z2435,Z3866⟩,⟨Z475,(R u127 Z1597 127),Z2792,Z3967⟩,⟨Z777,(R u101 Z1890 101),(R u127 (R u111 Z3257 111) 127),Z4037⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3572,Z4107⟩⟩,⟨⟨(R Z164 u20 20),(R u85 Z1475 85),Z2594,Z3908⟩,⟨Z518,(R u101 (R u65 Z1698 65) 101),(R u127 Z2840 127),Z3985⟩,⟨Z797,(R u101 Z1936 101),Z3321,Z4054⟩,⟨(R u85 Z1156 85),Z2255,Z3639,Z4125⟩⟩,⟨⟨Z286,Z1519,Z2664,Z3928⟩,⟨Z559,Z1763,Z2908,Z4001⟩,⟨Z901,(R u111 (R u101 Z1998 101) 111),Z3399,Z4071⟩,⟨(R Z1205 u20 20),Z2335,Z3715,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1362 u25 25) u28 28),(R u111 Z2413 111),Z3828⟩,⟨(R u65 Z434 65),Z1561,(R u101 (R u85 Z2742 85) 101),Z3952⟩,⟨Z721,(R Z1842 u44 44),Z3052,(R Z4024 u20 20)⟩,⟨(R u92 Z1033 92),Z2050,Z3517,Z4092⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1435 92),(R (R Z2461 u44 44) u64 64),Z3876⟩,⟨Z489,Z1606,Z2798,Z3971⟩,⟨Z782,(R u101 Z1896 101),(R u127 Z3293 127),Z4041⟩,⟨(R u85 Z1104 85),(R Z2165 u105 105),Z3610,Z4111⟩⟩,⟨⟨Z177,Z1500,(R (R Z2642 u113 113) u123 123),Z3914⟩,⟨Z522,Z1729,Z2859,Z3989⟩,⟨Z814,Z1957,Z3327,Z4058⟩,⟨(R u85 Z1167 85),Z2260,Z3656,Z4129⟩⟩,⟨⟨Z293,Z1530,Z2677,Z3932⟩,⟨Z567,Z1773,(R u122 (R u121 Z2973 121) 122),Z4006⟩,⟨Z921,Z2017,Z3433,Z4075⟩,⟨Z1220,Z2343,Z3758,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1226,Z2361,Z3763⟩,⟨(R Z352 u69 69),Z1542,Z2682,Z3938⟩,⟨Z613,Z1799,(R u122 (R u121 Z2978 121) 122),Z4011⟩,⟨Z967,Z2028,Z3446,Z4081⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1423 92),(R u127 (R u111 Z2420 111) 127),Z3858⟩,⟨Z463,(R u127 Z1586 127),Z2767,Z3959⟩,⟨(R Z746 u47 47),Z1866,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4029 u20 20)⟩,⟨(R u85 Z1062 85),Z2055,Z3525,Z4098⟩⟩,⟨⟨Z141,(R u92 Z1440 92),Z2557,Z3897⟩,⟨Z506,(R (R Z1632 u28 28) u64 64),Z2812,Z3977⟩,⟨Z787,(R u37 Z1907 37),(R u127 Z3298 127),Z4046⟩,⟨Z1128,(R u111 Z2214 111),Z3616,Z4117⟩⟩,⟨⟨Z182,Z1511,Z2649,Z3921⟩,⟨Z547,Z1749,(R Z2880 u64 64),Z3994⟩,⟨Z830,(R u37 Z1970 37),Z3337,Z4063⟩,⟨Z1182,Z2268,Z3668,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2370,Z3780⟩,⟨Z400,Z1547,Z2690,(R Z3943 u20 20)⟩,⟨Z650,Z1811,(R u122 (R u121 Z2982 121) 122),(R Z4017 u20 20)⟩,⟨Z980,Z2042,Z3467,Z4085⟩⟩,⟨⟨(R u1 Z100 1),(R u92 Z1427 92),(R u111 Z2426 111),Z3862⟩,⟨Z472,(R u127 Z1592 127),Z2776,Z3964⟩,⟨(R u111 Z754 111),Z1870,(R (R Z3184 u58 58) u64 64),Z4034⟩,⟨Z1076,Z2135,Z3566,Z4104⟩⟩,⟨⟨Z156,Z1447,(R (R Z2565 u49 49) u58 58),Z3902⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),(R u127 Z2837 127),(R Z3982 u20 20)⟩,⟨Z794,(R u101 Z1933 101),Z3317,Z4051⟩,⟨(R u21 Z1133 21),Z2252,Z3620,Z4121⟩⟩,⟨⟨Z186,Z1515,Z2658,Z3925⟩,⟨Z555,Z1754,(R Z2885 u64 64),Z3998⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3352,Z4068⟩,⟨Z1197,Z2329,Z3710,Z4139⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R (R Z1314 u28 28) u58 58),(R u111 Z2409 111),Z3821⟩,⟨Z404,Z1556,(R u37 (R u21 Z2710 21) 37),Z3948⟩,⟨Z694,Z1818,(R u59 (R u57 Z3013 57) 59),(R Z4021 u20 20)⟩,⟨(R u92 Z1023 92),Z2047,Z3495,Z4089⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1431 92),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3868⟩,⟨Z478,(R u127 Z1598 127),Z2793,Z3968⟩,⟨Z778,(R u101 Z1891 101),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4038⟩,⟨(R u21 Z1081 21),(R (R Z2143 u44 44) u58 58),Z3579,Z4108⟩⟩,⟨⟨Z172,(R u85 Z1481 85),Z2630,Z3909⟩,⟨Z519,Z1712,(R u127 Z2841 127),Z3986⟩,⟨Z804,(R u101 Z1937 101),Z3322,Z4055⟩,⟨(R u85 Z1157 85),Z2257,Z3651,Z4126⟩⟩,⟨⟨Z287,Z1524,Z2674,Z3929⟩,⟨Z563,Z1765,Z2909,Z4002⟩,⟨Z903,(R u101 Z2000 101),Z3424,Z4072⟩,⟨Z1214,Z2340,Z3716,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1372 92),(R u127 (R u111 Z2414 111) 127),Z3829⟩,⟨(R (R Z455 u89 89) u105 105),Z1565,Z2753,Z3953⟩,⟨Z722,(R Z1843 u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4025 u20 20)⟩,⟨Z1038,Z2051,Z3519,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1436 92),Z2487,Z3878⟩,⟨Z492,(R Z1627 u28 28),Z2802,Z3972⟩,⟨Z783,(R u101 Z1898 101),(R u127 Z3294 127),Z4042⟩,⟨(R u85 Z1105 85),Z2170,Z3612,Z4112⟩⟩,⟨⟨Z178,Z1501,(R (R Z2644 u113 113) u123 123),Z3915⟩,⟨Z538,Z1732,Z2871,Z3990⟩,⟨Z817,Z1958,Z3328,Z4059⟩,⟨(R u85 Z1168 85),Z2261,Z3658,Z4130⟩⟩,⟨⟨Z300,Z1532,Z2678,Z3933⟩,⟨(R (R Z588 u28 28) u44 44),Z1774,(R u122 (R u121 Z2974 121) 122),Z4007⟩,⟨Z922,Z2019,Z3434,Z4076⟩,⟨Z1221,Z2345,Z3759,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
