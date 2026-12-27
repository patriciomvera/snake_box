import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1849447 : Store4 := (node (node (node (node (node (lf 1335443) (lf 13423386818) (lf 3416479) (lf 1335443)) (node (lf 12819095703) (lf 122060287918278) (lf 138554572243056) (lf 12819095703)) (node (lf 16040583343) (lf 16712016041) (lf 16040583343) (lf 16040583343)) (node (lf 855787295844155546) (lf 140754200363192) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 10403094675) (lf 8560262142083443769540) (lf 105564391079976) (lf 10403094675)) (node (lf 98967590576290) (lf 122610245066907) (lf 98967590576290) (lf 98967590576290)) (node (lf 1387141674337476644) (lf 8389501035) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 139101174472885) (lf 141304358887647) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10671562903) (lf 15906513101) (lf 105565330604086) (lf 10671562903)) (node (lf 6789194545579406164104) (lf 14967070927) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 828762948696850582) (lf 17114734831) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106115691372703) (lf 1157564759124410560) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 10805813403) (lf 131955422773448) (lf 1638472) (lf 10805813403)) (node (lf 11879686309) (lf 15638225063) (lf 11879686309) (lf 11879686309)) (node (lf 136901614297257) (lf 9445818464107210014896) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445602264933595545776) (lf 3547567) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 11275534473) (lf 13490512067) (lf 3441023) (lf 11275534473)) (node (lf 105563922088092) (lf 122059885166742) (lf 139654889193596) (lf 105563922088092)) (node (lf 864788446912544936) (lf 136904835670185) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 35738222026805) (lf 2072701) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 12013756563) (lf 120410416455883) (lf 131952670539816) (lf 12013756563)) (node (lf 11342766243) (lf 999920078253801626) (lf 11342766243) (lf 11342766243)) (node (lf 103916265447573) (lf 132507057873069) (lf 103916265447573) (lf 103916265447573)) (node (lf 139100905971869) (lf 140754603065534) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 819742003801809042) (lf 8707854109071898132676) (lf 131953610063926) (lf 819742003801809042)) (node (lf 102816082665643) (lf 140202699612319) (lf 102816082665643) (lf 102816082665643)) (node (lf 35737953558569) (lf 17114718443) (lf 35737953558569) (lf 35737953558569)) (node (lf 105015911309471) (lf 3514795) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10805813397) (lf 1728659) (lf 1785946) (lf 10805813397)) (node (lf 15906218149) (lf 130857454813350) (lf 15906218149) (lf 15906218149)) (node (lf 136901614280857) (lf 9445818463007429755056) (lf 136901614280857) (lf 136901614280857)) (node (lf 13356277955) (lf 3514795) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1679517) (lf 1695943) (lf 105563317338136) (lf 1679517)) (node (lf 11476983971) (lf 14564270233) (lf 11476983971) (lf 11476983971)) (node (lf 12550840499) (lf 131407546245291) (lf 12550840499) (lf 12550840499)) (node (lf 106115557187757) (lf 1711436585126035516) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 99516071190675) (lf 129207314768067) (lf 102266661453876) (lf 99516071190675)) (node (lf 11745419427) (lf 8389369947) (lf 11745419427) (lf 11745419427)) (node (lf 828761849185206420) (lf 139104396091565) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1564735) (lf 141304359002353) (lf 1564735) (lf 1564735))) (node (node (lf 7969822186296669536392) (lf 14966972619) (lf 105565599039546) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 1859779) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953542169) (lf 140203773485231) (lf 35737953542169) (lf 35737953542169)) (node (lf 140200551833759) (lf 3473717) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 14832345237) (lf 186923151458324) (lf 2031736) (lf 14832345237)) (node (lf 11879702695) (lf 1908841) (lf 11879702695) (lf 11879702695)) (node (lf 7084382990303170461848) (lf 15168323762) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14161600707) (lf 3539301) (lf 14161600707) (lf 14161600707)))) (node (node (node (lf 1695903) (lf 114912455614601) (lf 131951596797976) (lf 1695903)) (node (lf 3557105701) (lf 122610379350219) (lf 3557105701) (lf 3557105701)) (node (lf 12282388643) (lf 1062978719843958954) (lf 12282388643) (lf 12282388643)) (node (lf 103916399665309) (lf 140754468700348) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 98966516703378) (lf 14832738507) (lf 131953475846196) (lf 98966516703378)) (node (lf 101716168335497) (lf 121510666272924) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015777091751) (lf 1135039063399170220) (lf 105015777091751) (lf 105015777091751)) (node (lf 106115691405487) (lf 141304224751857) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 120409073901723) (lf 16040845519) (lf 1572928) (lf 120409073901723)) (node (lf 11879686315) (lf 195720318353476) (lf 11879686315) (lf 11879686315)) (node (lf 101717107974313) (lf 62129856946225) (lf 101717107974313) (lf 101717107974313)) (node (lf 11806208975238779568176) (lf 3522875) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 12819112095) (lf 14967054535) (lf 136355146301546) (lf 12819112095)) (node (lf 12819226795) (lf 16712081641) (lf 12819226795) (lf 12819226795)) (node (lf 105015911211163) (lf 141303956185305) (lf 105015911211163) (lf 105015911211163)) (node (lf 8338874188302428700867) (lf 3457393) (lf 8338874188302428700867) (lf 8338874188302428700867))))) (node (node (node (node (lf 1597587) (lf 13691822274) (lf 3441021) (lf 1597587)) (node (lf 14966579351) (lf 122060287918230) (lf 139654083887216) (lf 14966579351)) (node (lf 62126769446953) (lf 15638012073) (lf 62126769446953) (lf 62126769446953)) (node (lf 846779546229620890) (lf 140754200232120) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 12013707411) (lf 8560262138234951729288) (lf 119858042454056) (lf 12013707411)) (node (lf 98967590600869) (lf 122610245001371) (lf 98967590600869) (lf 98967590600869)) (node (lf 1387141674337476628) (lf 8389533805) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 139101174472877) (lf 141304358887615) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 12282175639) (lf 14832738501) (lf 109963377180726) (lf 12282175639)) (node (lf 8560118005452542083208) (lf 17114587355) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 855784546461073558) (lf 16175194319) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140200686117039) (lf 1157564759124345024) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10537361557) (lf 131955422757064) (lf 128656283091016) (lf 10537361557)) (node (lf 12685025453) (lf 16040927431) (lf 12685025453) (lf 12685025453)) (node (lf 136901614297241) (lf 8892402629997261095088) (lf 136901614297241) (lf 136901614297241)) (node (lf 9445602264933595545760) (lf 3424597) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 13423018121) (lf 1646791) (lf 92369177608216) (lf 13423018121)) (node (lf 11208532131) (lf 1777753) (lf 11208532131) (lf 11208532131)) (node (lf 1080961229026328744) (lf 1117024664621220008) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68723839311931) (lf 208915598770268) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7748434236364146507923) (lf 120410282221763) (lf 136350717116456) (lf 7748434236364146507923)) (node (lf 100617059377319) (lf 990912328639266970) (lf 100617059377319) (lf 100617059377319)) (node (lf 101716973625493) (lf 139104127639757) (lf 101716973625493) (lf 101716973625493)) (node (lf 7084401006900703232156) (lf 140754602934462) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 1253401) (lf 14966989007) (lf 136351656640566) (lf 1253401)) (node (lf 102815948431523) (lf 17114587343) (lf 102815948431523) (lf 102815948431523)) (node (lf 35737953558553) (lf 16040943823) (lf 35737953558553) (lf 35737953558553)) (node (lf 140200551866543) (lf 3547567) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 12684894365) (lf 14698569923) (lf 128657491050586) (lf 12684894365)) (node (lf 15906349229) (lf 127558517047462) (lf 15906349229) (lf 15906349229)) (node (lf 136902151184553) (lf 1859795) (lf 136902151184553) (lf 136902151184553)) (node (lf 13624713411) (lf 3391845) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1679533) (lf 1646665) (lf 109961363914776) (lf 1679533)) (node (lf 15235113123) (lf 16711884953) (lf 15235113123) (lf 15235113123)) (node (lf 12148170915) (lf 130307900334251) (lf 12148170915) (lf 12148170915)) (node (lf 106115557187741) (lf 139104127525053) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 99516339626131) (lf 981897982156300482) (lf 105565196386356) (lf 99516339626131)) (node (lf 12282290339) (lf 139103053766861) (lf 12282290339) (lf 12282290339)) (node (lf 846776247694688404) (lf 1135039063399416012) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 35738356244535) (lf 141304359002305) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 7969822190145161576584) (lf 16040714443) (lf 1523770) (lf 7969822190145161576584)) (node (lf 129205167022243) (lf 1859747) (lf 129205167022243) (lf 129205167022243)) (node (lf 31339638497305) (lf 17114718415) (lf 31339638497305) (lf 31339638497305)) (node (lf 7084410014100092207262) (lf 3506485) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 14832607389) (lf 186922882859028) (lf 2064508) (lf 14832607389)) (node (lf 12819243183) (lf 7584161865) (lf 12819243183) (lf 12819243183)) (node (lf 1414164371881811994) (lf 1040505) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15235342531) (lf 3391851) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 1695919) (lf 128106595147913) (lf 138548666662936) (lf 1695919)) (node (lf 99517413531813) (lf 122610379350171) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282388627) (lf 1071985919098699946) (lf 12282388627) (lf 12282388627)) (node (lf 139100906021045) (lf 139104060407996) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 98966516727957) (lf 15906480331) (lf 136351522422836) (lf 98966516727957)) (node (lf 128104447402121) (lf 138553297944732) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015642742935) (lf 1957999) (lf 105015642742935) (lf 105015642742935)) (node (lf 106115691405471) (lf 141304224751809) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 120409073868947) (lf 8781650092566125297862) (lf 128655746220096) (lf 120409073868947)) (node (lf 11611234469) (lf 195720318353444) (lf 11611234469) (lf 11611234469)) (node (lf 101717107974297) (lf 13577312605488510992432) (lf 101717107974297) (lf 101717107974297)) (node (lf 141300197744801) (lf 3408193) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 10671579287) (lf 14967054487) (lf 138554169589866) (lf 10671579287)) (node (lf 16040452267) (lf 16175145161) (lf 16040452267) (lf 16040452267)) (node (lf 102816351084699) (lf 141303956185273) (lf 102816351084699) (lf 102816351084699)) (node (lf 1613893) (lf 3482023) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1597603) (lf 13691846853) (lf 3473789) (lf 1597603)) (node (lf 14966841503) (lf 118761350283414) (lf 138555109113976) (lf 14966841503)) (node (lf 106114751783085) (lf 136905372803273) (lf 106114751783085) (lf 106114751783085)) (node (lf 855786745484361882) (lf 136904768684216) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 14161191059) (lf 8560262142083443769480) (lf 1376296) (lf 14161191059)) (node (lf 1368103) (lf 999920078253867210) (lf 1368103) (lf 1368103)) (node (lf 11363464596172608667668) (lf 139104396091627) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 139101174472861) (lf 141304358756543) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12282159251) (lf 15906480325) (lf 1490998) (lf 12282159251)) (node (lf 8560118009301034123400) (lf 14967070879) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1515577) (lf 16175194287) (lf 1515577) (lf 1515577)) (node (lf 140200686117023) (lf 3449251) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 12684861595) (lf 1794259) (lf 131954818023496) (lf 12684861595)) (node (lf 15906250925) (lf 16040648871) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184565) (lf 9445818464107209818288) (lf 136902151184565) (lf 136902151184565)) (node (lf 9445602264933595480224) (lf 3473749) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 13423149193) (lf 13893165251) (lf 98966247473176) (lf 13423149193)) (node (lf 11476967587) (lf 5973286937) (lf 11476967587) (lf 11476967587)) (node (lf 1080969475564880044) (lf 1630363545496281162) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68723570860085) (lf 208915598770236) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1220629) (lf 120410416439491) (lf 139649252048936) (lf 1220629)) (node (lf 11745435815) (lf 999919527894007962) (lf 11745435815) (lf 11745435815)) (node (lf 846777897163571364) (lf 139104127639725) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298023808194401632412) (lf 140203706269886) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 101715094462601) (lf 16040730831) (lf 138550679928886) (lf 101715094462601)) (node (lf 129205167038635) (lf 17114587295) (lf 129205167038635) (lf 129205167038635)) (node (lf 31339772715033) (lf 16040943791) (lf 31339772715033) (lf 31339772715033)) (node (lf 140200551866527) (lf 3391797) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 14832378013) (lf 14698569875) (lf 1917034) (lf 14832378013)) (node (lf 8707709976289488486564) (lf 130857454583974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136902151184537) (lf 1859763) (lf 136902151184537) (lf 136902151184537)) (node (lf 15235326147) (lf 3424613) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 13691617436) (lf 128106595147973) (lf 1245208) (lf 13691617436)) (node (lf 8338730055520019054755) (lf 136903761928345) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12148170899) (lf 1071986469458690250) (lf 12148170899) (lf 12148170899)) (node (lf 139101174472891) (lf 140754468831452) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 99516339658901) (lf 1053955576194228418) (lf 1474612) (lf 99516339658901)) (node (lf 12282355879) (lf 139103053766813) (lf 12282355879) (lf 12282355879)) (node (lf 846777897163456660) (lf 1135039063399415980) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69823350956091) (lf 141304358969585) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1269787) (lf 14966972615) (lf 128655343566906) (lf 1269787)) (node (lf 837765199746654370) (lf 15772442819) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 35737953443865) (lf 17114718383) (lf 35737953443865) (lf 35737953443865)) (node (lf 9371810785588751483038) (lf 3522869) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 10805829787) (lf 14967054547) (lf 2080894) (lf 10805829787)) (node (lf 16040468655) (lf 7584161833) (lf 16040468655) (lf 16040468655)) (node (lf 103916399648923) (lf 991287) (lf 103916399648923) (lf 103916399648923)) (node (lf 14161633475) (lf 3457387) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 13825851550) (lf 128107132035269) (lf 98967321215016) (lf 13825851550)) (node (lf 94569275629730) (lf 121510733439131) (lf 94569275629730) (lf 94569275629730)) (node (lf 12550824099) (lf 1941613) (lf 12550824099) (lf 12550824099)) (node (lf 139100906021037) (lf 2089087) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1237015) (lf 14027432133) (lf 139650057355316) (lf 1237015)) (node (lf 128104984289445) (lf 138553297830044) (lf 128104984289445) (lf 128104984289445)) (node (lf 855785096552530086) (lf 69826572574827) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 140200686117051) (lf 141303956250817) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 837756402579759250) (lf 114912791199944) (lf 136352327729216) (lf 837756402579759250)) (node (lf 12684992683) (lf 195720049623076) (lf 12684992683) (lf 12684992683)) (node (lf 136901614297269) (lf 141303419314353) (lf 136901614297269) (lf 136901614297269)) (node (lf 106115557171377) (lf 3440961) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 12819095707) (lf 14967005383) (lf 139653681234026) (lf 12819095707)) (node (lf 12819226791) (lf 16175145129) (lf 12819226791) (lf 12819226791)) (node (lf 855787295844221098) (lf 136904835801273) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 598085) (lf 3449251) (lf 598085) (lf 598085))))) (node (node (node (node (lf 13020446866) (lf 13490512067) (lf 3539325) (lf 13020446866)) (node (lf 88521290514584) (lf 122060287819926) (lf 139654620758136) (lf 88521290514584)) (node (lf 132504104607919) (lf 136905372803241) (lf 132504104607919) (lf 132504104607919)) (node (lf 1548349) (lf 1153058409375531192) (lf 1548349) (lf 1548349))) (node (node (lf 10403111059) (lf 1663051) (lf 128654135607336) (lf 10403111059)) (node (lf 100616656707747) (lf 999920078253867162) (lf 100616656707747) (lf 100616656707747)) (node (lf 101716973740181) (lf 132507057873101) (lf 101716973740181) (lf 101716973740181)) (node (lf 139100905971885) (lf 140754603065566) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 12282224791) (lf 15906611405) (lf 128655075131446) (lf 12282224791)) (node (lf 1400875) (lf 140202699612367) (lf 1400875) (lf 1400875)) (node (lf 31339772813353) (lf 140203907735759) (lf 31339772813353) (lf 31339772813353)) (node (lf 105015911309487) (lf 3482023) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 14832345243) (lf 1728707) (lf 139651399532616) (lf 14832345243)) (node (lf 12684992677) (lf 130857454813382) (lf 12684992677) (lf 12684992677)) (node (lf 136901614280873) (lf 9445818464106941382832) (lf 136901614280873) (lf 136901614280873)) (node (lf 9445602263833815416992) (lf 3490133) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 1417373) (lf 1630403) (lf 100065759117336) (lf 1417373)) (node (lf 15235063971) (lf 16711885001) (lf 15235063971) (lf 15235063971)) (node (lf 12282405043) (lf 1630363545496281130) (lf 12282405043) (lf 12282405043)) (node (lf 68723839311925) (lf 208915598639164) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 3556974613) (lf 129207314800843) (lf 100067638165556) (lf 3556974613)) (node (lf 12282306727) (lf 1810525) (lf 12282306727) (lf 12282306727)) (node (lf 846777897163571348) (lf 139104396091597) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9298023808193998979228) (lf 141304359002361) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 119309428007061) (lf 13893198023) (lf 139650191573046) (lf 119309428007061)) (node (lf 102816082649251) (lf 1925347) (lf 102816082649251) (lf 102816082649251)) (node (lf 35737953542185) (lf 140203773485263) (lf 35737953542185) (lf 35737953542185)) (node (lf 140200551833775) (lf 3424565) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 12684861589) (lf 186923151458372) (lf 1966192) (lf 12684861589)) (node (lf 11879702699) (lf 130857051930790) (lf 11879702699) (lf 11879702699)) (node (lf 136901614182553) (lf 1728691) (lf 136901614182553) (lf 136901614182553)) (node (lf 13624729795) (lf 3457381) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1433759) (lf 110514274869385) (lf 128653061865496) (lf 1433759)) (node (lf 1351717) (lf 122610379350227) (lf 1351717) (lf 1351717)) (node (lf 12550856883) (lf 1071986469458690218) (lf 12550856883) (lf 12550856883)) (node (lf 103916399665325) (lf 140754468831420) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 85772108734610) (lf 13758980293) (lf 128654940913716) (lf 85772108734610)) (node (lf 819750800968704162) (lf 138553297944780) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 11437260579666835849238) (lf 1080994218401956012) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 106115691405495) (lf 141304358969537) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 120409073885339) (lf 16040714439) (lf 136351925076026) (lf 120409073885339)) (node (lf 1053937981860438178) (lf 15772442787) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115288719541) (lf 9372026984762365821102) (lf 106115288719541) (lf 106115288719541)) (node (lf 9371810785588483047582) (lf 3408183) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 10805829783) (lf 14564352199) (lf 131957099724906) (lf 10805829783)) (node (lf 11745452199) (lf 7047028777) (lf 11745452199) (lf 11745452199)) (node (lf 105015911276699) (lf 1040439) (lf 105015911276699) (lf 105015911276699)) (node (lf 15235375299) (lf 3408241) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 10134659219) (lf 128107668906181) (lf 100066832859176) (lf 10134659219)) (node (lf 98967322140834) (lf 121510733373595) (lf 98967322140834) (lf 98967322140834)) (node (lf 12550824083) (lf 7584194667) (lf 12550824083) (lf 12550824083)) (node (lf 139100906021021) (lf 1720444884026638398) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10268893331) (lf 14832771277) (lf 102266795671606) (lf 10268893331)) (node (lf 128105521225897) (lf 1826911) (lf 128105521225897) (lf 128105521225897)) (node (lf 855785096552530070) (lf 16175194347) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 106115691372719) (lf 1157564759124410608) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 981871590655615122) (lf 131955422773452) (lf 139650862661696) (lf 981871590655615122)) (node (lf 15906218155) (lf 15638225095) (lf 15906218155) (lf 15906218155)) (node (lf 136902151184567) (lf 9445818464107210014928) (lf 136902151184567) (lf 136902151184567)) (node (lf 7121298999747529801888) (lf 3522881) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 14966579355) (lf 14966907031) (lf 136355548954736) (lf 14966579355)) (node (lf 16040452263) (lf 16712016073) (lf 16040452263) (lf 16040452263)) (node (lf 855787295844221082) (lf 140754200363224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 112163609419970) (lf 3391869) (lf 112163609419970) (lf 112163609419970))))))
set_option maxRecDepth 65536 in
private def p1849447 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa245c0430509 0xf14201448d8152 0x7e2247c38b078b 0x7f42304491845a) (w 0x125610582808927 0xc8c24bc18f0719 0xcb419580148933 0xb5411883188657)) (q (w 0x126e1598014865b 0xfba24ec2cf06e1 0x16c15343c7878e 0x10540178434893f) (w 0xd1c1d883a68943 0x32606481808947 0xaaa252c23b0729 0xed41d344a78476))) (q (q (w 0x12ae080801c8953 0xbaa256c3210619 0xc6a054c0a90602 0x95c25544af81a6) (w 0x129611c84a48957 0x482258c1fd05b9 0xdac14244b3831a 0x82c17f828f05d6)) (q (w 0x43c0ae8140896b 0x5941de8380896f 0x12ee0af83808973 0xf4225ec2c30511) (w 0x59c1c243d1878e 0xfa61f483d2897f 0x9cc1f783fb07c9 0xf261e483e687df)))) (q (q (q (w 0x130608781590281 0xf52261c1a30029 0x8c415643d58796 0x131e1628288898b) (w 0xe02264c28f06fd 0x10041ff44cb82ca 0x13361a083a887ff 0x133e180816b0701)) (q (w 0x1346160822f0559 0x4fa269c18b071d 0xe9a26ac10f02ba 0x45c09f44d786a6) (w 0x6840ab81e289b3 0x1376088817e89b7 0xdfa26fc309097d 0xcc400a44e1860a))) (q (q (w 0xfae20083ea89c7 0xf361ed84010799 0x721edc2f906fd 0x2bc26044e581fa) (w 0x139e10582e68983 0x1362274c2cb09ad 0xf141f144d9836e 0x13b61e283ce89d7)) (q (w 0x752271c32f09c5 0x13be04281d581fa 0x612278c1a10731 0x82c14244f380b6) (w 0x13de0ae838489eb 0xdfa27cc10f0939 0xd041d344fb85fe 0x13fe0b4838289fb))))) (q (q (q (q (w 0xe12280c2ff0709 0x2bc0a045038526 0x141e1a182e68a0b 0x126a284c0a70281) (w 0xe5c0d1849b856a 0x6941cc41a3872a 0x143612182028a17 0x141a287c28f08c1)) (q (w 0x2c417445078422 0x6942614511868a 0x144e05780c48987 0x8de0f582370405) (w 0xb6a1cfc1b5073d 0x994268451587a2 0xb6424783ec89a3 0x145e0178122891f))) (q (q (w 0xe2a28cc18f071d 0xfbc16c451b8642 0x147e0fe82d88a3b 0x148617c83b90701) (w 0xf7a1e2c3c507d9 0x8d415643cb8796 0x148e11a82a487bf 0xbba292c0b305d5)) (q (w 0x59c1c045278166 0x14ae0b081408a53 0xd6a296c26d00b9 0xf44258435b8206) (w 0xe12297c0990242 0xa3c1124531851e 0x13fa299c20b05fe 0x58c02944ff8526)))) (q (q (q (w 0xe140af83c28a6b 0xcb40bd82ac8a6f 0xb6a0bdc36f0462 0xf3c0914539863e) (w 0xc02d83de8a77 0xec61d884fc87bf 0x48e1f383e90245 0x5fa1f3c3fb07f1)) (q (w 0xa402e43e9804e 0x100c1fe853a87f3 0xfb61fe83ec89fb 0xf8a29dc11706e1) (w 0x13ac13743e387fa 0xc8c0fe838b0a7b 0x15061d783a68a7f 0xa9c15481f50469))) (q (q (w 0x150e040828883eb 0x128a270c28f09c1 0x139417644a38596 0xb342a3c2790a8b) (w 0xec41ed82f90752 0xec625183b50682 0x972251c3070a51 0x62c22d45498482)) (q (w 0x1bc01b445588aa 0xdfa22dc131025a 0x4c0d5454b876a 0xb4c292454d8022) (w 0x4400783368a4b 0x154605981428a9f 0x4f21adc2f506b5 0x4c19a4553815e)))))) (q (q (q (q (q (w 0x18404343338666 0x9941b8407580ea 0x155616183ac866b 0xa121f4c11f07d1) (w 0x2340504557840e 0x156e0ca83968ab3 0x522aec0df01ad 0x5fa193c3270652)) (q (w 0x1840f1432980fe 0xfce20083f28abf 0xfd21e7c3fd079d 0xd2c18a43f587f6) (w 0xda21fdc22f059e 0xbba126c361049a 0x4c0d743fd8422 0x158603982bd0803))) (q (q (w 0x156a06cc0d90219 0x36c2ac455b8776 0x2a616980a88ab3 0x1542288c2d30a21) (w 0x9b41ef45518232 0x14be17b852e87bf 0xf62257c2d7095d 0x3bc06c43d987c2)) (q (w 0xc5406f831a81b3 0x158e11881f887c3 0x159608c811b000d 0x159e0d9814903b1) (w 0x15a60a780990241 0x4c409780e70139 0x12ce04c84b28ad7 0xf8618a83e10671)))) (q (q (q (w 0xe322b6c01100b9 0x63419184b309da 0x15be022813e89db 0x5260aa8149081d) (w 0x52420f814b0815 0x15c616882e68293 0x11de191832108ed 0x11f22b9c07f00b9)) (q (w 0xbba23ec2d90642 0xdd422745758162 0x1c0f98284889f 0x92c12a82248aef) (w 0x15ee166801c8af3 0x6242b4457d8596 0x15fe0b183808ad3 0x7622c0c2f90701))) (q (q (w 0xae22c1c103029e 0x10c09f458580e6 0x162608181d88b0f 0x12c22c5c0430505) (w 0xa4c1c144b185ee 0xcfe19f82e68b1b 0x16322c7c32b072d 0xad4285458d82da)) (q (w 0x164614784fa8a17 0x13d22c9c2110039 0xb0400e44f58522 0x9942c982890b2b) (w 0x13d602184f48b2f 0x68a091c12304e1 0x352285c50b0656 0xcf423640d58122))))) (q (q (q (q (w 0x1fc155459988de 0x9b408d837080ff 0x1fe03f82a48b37 0x7fe0f4821503fd) (w 0x160e0da81890b05 0x14d224ac28f0929 0x140229ac0430526 0xbfc2734501852a)) (q (w 0x167e1e785688b3b 0x16222d0c2f90709 0xfb416d45898312 0xbd404c853885b7) (w 0x168e07581aa8a73 0x101a28bc1510a2d 0x58406143d987b2 0xb4c0034407815e))) (q (q (w 0x1222d3c2d10b4b 0xedc2c645a980f6 0xb2c1a983ac8b57 0x63415881228b5b) (w 0x16be0ae813c8247 0xfda19fc2cf067d 0xb641f5c35b07d6 0x15721fbc2f5067a)) (q (w 0x16c626e818301f2 0x3760bf80dd0309 0x16ce0d381a90029 0xe122dac07d03a5) (w 0xedc1d545b78612 0x7f428e45b9837a 0x159e08185668b77 0x16f6149816f0705)))) (q (q (q (w 0xd1e1a382cb074d 0x42a2dfc0d1062d 0xbc09145c181ea 0x170e05b82ee8247) (w 0xe12258c0990961 0x35c0c145c58602 0x172608081d68b8f 0xc52138c2b104e1)) (q (w 0x101a2e5c2a504b2 0xd741df44078602 0x50a0efc1e303be 0xfbc258435d808e) (w 0xd241d443ef83fa 0xb3c1a685be8963 0xfbe01783ee8b7f 0x2721c8c18f0721))) (q (q (w 0x1736097813302ce 0x21a2e7c06700bd 0x1b41cc45d180da 0x19402e45d38342) (w 0x1cc03381808bab 0x4c4012845a8baf 0xd540e183a8804b 0xeaa2edc3b30bb3)) (q (w 0x7416681c5838a 0xe540cf84e28bbb 0x1cc00a45df8732 0xc7c28f45e1848e) (w 0x65c0cc80148a3f 0x6660698318832f 0xc322f1c3cb03b1 0x4440be430d863e))))))) (q (q (q (q (q (q (w 0x5841c045e58336 0x14542b445e7860e 0xaaa17bc2f70132 0xbcc28f451580b6) (w 0x17a60f682028a3f 0xea247c323091d 0x16c0c1404f809e 0x17b611882a48bd7)) (q (w 0xdbc13480370265 0x17c60c5838c8bdf 0x49224fc26d093d 0x43c2d74125805e) (w 0x4045845a8b5f 0x17ce18083808117 0x12f20dec1bd0751 0x66c1cd44bd84ca))) (q (q (w 0x17de046809c8beb 0x5022fcc18d0719 0x56e087804302b6 0xe622fdc27706fd) (w 0x9c2d445fd832a 0x35607b80d48b53 0x15d20ccc2d70331 0xdac2bb42d785a6)) (q (w 0xadc00882ba8aeb 0xaee0318014856f 0xfda2b7c11b0add 0x3fc00e43f7863e) (w 0x17fe04084aa8aef 0x88c112823d0405 0xd461a883a88c03 0xd3e165834f074d)))) (q (q (q (w 0x16262b483cd0b11 0x4f20d7c06f035d 0x90c15e40ab8156 0x8dc15682a500ce) (w 0x85c10c82488c07 0x8661588468842f 0xaf2302c02700b9 0x19c02e4607801e)) (q (w 0x74a02ec2ad054a 0x8e411a46098102 0x18361a084a88c17 0xaa307c2f3091d) (w 0x73c00e46118102 0x1a30ac1d10c27 0x1ec30246178166 0x18661aa83ac8c0b))) (q (q (w 0x8ca30dc0450285 0x2da30ec24f03de 0x214194461f81fe 0x188600f80488653) (w 0x50417585ff05d1 0x13a404286128bff 0x4d2309c3a9074e 0x122311c0eb01d2)) (q (w 0x3a4099462584d2 0x18a62d983970c4f 0x60c0be807d0b9d 0x67c0ce80148b9f) (w 0x64c0c88014833f 0x60c03e805e8323 0x18ae1aa83a88327 0xe641ca832f0b65))))) (q (q (q (q (w 0x12ce1e884b2865f 0x584004462d8a72 0xef4270462f82c6 0x7641e6812089c3) (w 0x42c19280d68243 0x175c0bf80ef023a 0x91c072801500ce 0x37c03a818081df)) (q (w 0x784036816d002a 0x91c1dd80ef03ca 0x1d6078810a80db 0xa22077c37308e9) (w 0xdc21e6c57d04ce 0x8341e6463185a2 0xd4c1aa801c8c67 0x42e070810a8c6b))) (q (q (w 0x116c01b800f0139 0x30c070810c88b7 0x1c401b40c3818a 0xe9c1a9801c821b) (w 0x741a983fc8c6f 0x154a059c0b305a6 0x1a0acc10f02b2 0xb941e6828904d2)) (q (w 0x11c0e880170aa2 0xd1400e4639859a 0x99c003463b8686 0x99c30b463d84d2) (w 0xa2230bc14104d2 0x169a31fc04504d2 0x1140034641808a 0x190e0db817e808b)))) (q (q (q (w 0x46c05a81bf0c35 0x191610782ee837f 0x1a1aec1d106b9 0x18d42d386458c8a) (w 0x18d2323c35d0c36 0xf340034047808e 0x18d61078006879b 0x1572319c6330039)) (q (w 0x83c2b246498126 0x192e16983708acb 0x5ca326c1d10039 0x6342fc817387b2) (w 0x13a430a83aa87b3 0x18cc09d82ee8bf3 0x2cc2c9800705a2 0x2ce0e781d10746))) (q (q (w 0x11c2a886350799 0x2ce05983ad0c32 0x46c1d682e50c35 0x7442c942e58c7e) (w 0xb9631f82e5039e 0x2ce17280b30bf1 0x2cc16583550af5 0x2d430d42e58c26)) (q (w 0xb5a1e6c11b003a 0x2d40a1864704fe 0xdb408c86448287 0xb2c1e680b50286) (w 0xe941d0857b059a 0x2cc0a1c2cb05ca 0xb9615885188167 0xfaa059c0b301dd)))))) (q (q (q (q (q (w 0xfae29c80ef863e 0x111229ec1fd0a79 0x139a059c0b306ea 0xeb21bac2cf0692) (w 0x9ac2f645938692 0x125e24b84588bdb 0x12122fcc2ff0401 0xa921b9c48906e6)) (q (w 0x8dc13284898582 0x18ce0b3812c8c27 0x4b2323c0b3090d 0x994140464f82ae) (w 0x14c03480388ca3 0x1f4154403980a2 0x141004051810a 0x7408082d680a7))) (q (q (w 0x14c10a823700a2 0x3e418b40538c26 0xfdc22e46138202 0x11fc21584790ca7) (w 0x11ec18f84808cab 0x72c0e6801c8caf 0x196e06780948cb3 0x2cc225c3770895)) (q (w 0x113c243465d8c8e 0x197e1bb8444889f 0x126232bc4770cad 0x120c22f847d078a) (w 0x474325445f887a 0x8540f4820088fb 0x4400981ac8907 0x814001856c835b)))) (q (q (q (w 0x11dc1c6456d8402 0x9ac13680068cc3 0x1c0f682ee8cc7 0xaac2418285004e) (w 0xaac2b6821f046e 0x5c07e8101046e 0x15aa332c0530cc6 0x994155466782ae)) (q (w 0x7433184888cd3 0x14c332823700a2 0x7b424182ee8913 0x198c155805b000e) (w 0x8dc029810101fa 0x99415240538912 0x14611b80510b2a 0x142244c3010b85))) (q (q (w 0x8f412e405180a6 0x11dc1ec4053843a 0x7ac003421d8876 0x11de00d81d287b3) (w 0x16a210ec21d08ad 0x16a614482810526 0xa9a28ac26d0a29 0x170e03e800704da)) (q (w 0xa02332c1970265 0x814335c21f04d6 0x14412184830a1a 0x3f408082ee8cdb) (w 0x165604285950cdf 0x90c2f484830cda 0xeec2c6405180a2 0x1214247847e8b1b))))) (q (q (q (q (w 0x62c21945e98166 0x43c333418d831a 0x1c403981328ccf 0x19c608a80068cdb) (w 0x1992339c0810039 0xb0c32846658222 0x19d608e80068ca3 0x19e61b88677823e)) (q (w 0xc6233dc2fb0409 0x14ec32e467d819a 0x71c08b85c68cff 0x1a0617f82048b8f) (w 0x165a341c0fd05dd 0xbec1004597816a 0x194e329842a8d0b 0x4415586050509))) (q (q (w 0x87c2868203046e 0x856342830b042a 0x99410a83030401 0xc5407d8318842b) (w 0x7416b80068633 0x1942af43a18742 0x172e11785ca8abf 0x2fe0ef80bf03c9)) (q (w 0x1a263c265098d 0x14642284685804e 0x6361c7818d0862 0xe3e32882e30aa9) (w 0xdbc155807f07f1 0x4b40b4803687f3 0xf1416c44318266 0x8562fc8214878b)))) (q (q (q (w 0x11b205ac0b50279 0x4f6212845907ee 0x1122228c65b0039 0xa840c24555867a) (w 0x61415083708bf3 0x444169801d019e 0xa86028838e819f 0xd5c0c2809105dd)) (q (w 0xb4c00c801700b2 0xa0416080ce8123 0x1c0cc809104ca 0x145408882fb0542) (w 0x80410a8051046e 0x87c10040918906 0x612048c50d0122 0x2c400e40cf81a6))) (q (q (w 0x66608e82d308a2 0xa9405180070582 0x4c181851500fe 0x2441018201046e) (w 0xbba048c265042a 0xdc210ac25504b2 0x474067421f823e 0x172c18c801c819f)) (q (w 0x111a11bc26b00fe 0x9641b242a186ee 0x3c4177424b8496 0x42412542fb86ca) (w 0x9ac33f424b803a 0x117a1b2c09103da 0xb0c1b2438f82b2 0x3dc07d82ee86cb)))))))) (q (q (q (q (q (q (q (w 0x87222fc0d708a3 0x12cc21d421d836a 0x112c190815705b2 0x115c24284790856) (w 0xbc417e86470166 0xbea0abc1df028a 0x92c00d834500a6 0x3c0f482fd0782)) (q (w 0x17542b9806102ae 0x7b411b82ab0006 0xd9413581eb00fe 0x14e0fd80510122) (w 0xbba05fc3bf017d 0xefc0f285c100ea 0x17540f681e9017e 0xc2b98061001e))) (q (q (w 0x1d61c7844e80c3 0x115c22e81590439 0xc2c03a80b30cba 0x1d60fd837305e2) (w 0xc0c32380b30ca9 0x7ec029806100ea 0x8dc02a807f00a2 0x9ac155836503da)) (q (w 0x14e161809103d6 0xaac03f85d50735 0x9ac001836500a6 0x9ac152809103d6) (w 0xbe4029c09103d6 0x1d632f847480c3 0x24413581ed0a76 0xedc315801c817f)))) (q (q (q (w 0x14c02880bf058e 0x2440f5826b00fe 0x1134202849680a3 0xb641bb83c7085e) (w 0x195c29d83710222 0x9ac0fd82f108ea 0x1840f6823703da 0xb0c028809103d6)) (q (w 0x18612c835680a3 0xb0405fc2c50039 0x5c2b682aa82af 0x14c135815705fe) (w 0x146028809103d6 0x1fc1b881750ba9 0xa92029c39b0556 0x7ac0f6805300a2))) (q (q (w 0x146048800304d6 0x24608e80cb0309 0x55a0acc50d00a1 0x14414c81ed0632) (w 0x90c33d417582b2 0xbc42f481df80a2 0x79602882af03f6 0x199a064c19d0191)) (q (w 0x3b427a809f006e 0x194c26181050cba 0x2cc23c847f090e 0x7ec102830308a2) (w 0x1400182970486 0x77c15a81ed03d2 0x79424d815902ae 0x27e0ba82c300a2))))) (q (q (q (q (w 0x602076c3bb0345 0x90c10241058322 0x27e04f82ff00a2 0x24406e811f07b1) (w 0xa7406e4091855a 0x19ac101415786de 0x90c0ff809f040a 0x164156405180a2)) (q (w 0x35a04fc26b003a 0x56626e818301f2 0x720bac0130c0d 0x71c00e41a3845a) (w 0x1cc11c82bc83bf 0x16c24f817f055a 0x7a608f85ea83cb 0xab20cec19d0935))) (q (q (w 0x14520f5c177045a 0x45c32141fb846a 0x80e06d85f683ff 0xe6a10ec2d50ac5) (w 0x47c0f2422d8b66 0xb14068801c846f 0x47c0f284d1030a 0x72121c26500b6)) (q (w 0x79608f81e50c22 0x92e152852d0551 0x4ba14bc0f902fd 0x1a034c06900d6) (w 0x134c229406b80b6 0x9ac10e429988b2 0xa7616183a6843b 0xab2154c1cf0751)))) (q (q (q (w 0x9b411b42c78472 0xbee0e68007046f 0x92e00882470495 0x1a17ec22f07c1) (w 0x95e12b825303f2 0xc2e07380650029 0x8d218cc01908ed 0x6cc0b9436584a6)) (q (w 0xce20b9c18b0be2 0x8c01b418b848e 0x8e0748623025a 0x10da1b9c3bb0a15) (w 0x8fc1b4438f863e 0x5bc1c243bf848e 0x8403180368783 0x4c40d6830a80c7))) (q (q (w 0xeb2098c063025e 0xedc1c041ad8632 0x118c29784268617 0xda4126825c87b3) (w 0x97607585e0849b 0x149a0edc1db0ba5 0xa341f743e185a6 0x10ae04285c287df)) (q (w 0x16c221dc2d10b29 0x4c314444b8222 0x1b61c9806c889b 0x7920acc11102b1) (w 0x8ec30e41e580b6 0x7407c831b0c26 0xe9c16684e505de 0xa7416784b109d2)))))) (q (q (q (q (q (w 0x46c30d429d8692 0x10ee107843a8727 0xd42036c06d0ab5 0x15241b043518386) (w 0xb42b5436186ce 0x8c4069800686cf 0x8d400280d6889f 0x60c03881e5089e)) (q (w 0x8e42b08175057a 0x5c02c82a7055a 0x3740d7802a889f 0x62a0d7c11f0652) (w 0x8c404f432982ea 0xa5418483c088af 0xe540ce8396852b 0xb240e683aa833b))) (q (q (w 0x37606e80d68783 0xbea22ec29f0301 0x62c25342fb8592 0x117433e418b8672) (w 0x118e272814088bb 0x62a23bc0430a11 0x3a4051418b81d6 0x39e07380a288f3)) (q (w 0x14c1cd822b033d 0xe3e1c7843880a7 0x110422483eb083d 0x2aa21cc42f088e) (w 0x1802055c117038e 0x98a0f6c22303da 0x96e152825b0566 0x98e156860b054d)))) (q (q (q (w 0x11b2223c0d70301 0x11fe23784610a3e 0x105421a81890a2d 0x140a241c45308b2) (w 0x8f412f448582d2 0x140a111c2250446 0xee42f3422582de 0x9942d482ac847b)) (q (w 0xe34190846c890f 0x1c0248556892f 0x177c15a84e2894f 0x121a0cec3b9033a) (w 0x4220f9c1f703e6 0x4261b4835f01ea 0x161a0fbc2970305 0xa5e021816308c6))) (q (q (w 0x1b61dd806d0bf9 0x4121afc28f0b6d 0x1c04f80d70472 0xda600c801700b2) (w 0x5ac1de83070701 0x7dc037804e88c7 0x47c02d801d0056 0x121e00c844e809f)) (q (w 0x115e00b801908ad 0x16411b80cf000d 0x47c27940cf88ae 0x7dc0f486748963) (w 0x2ae0b080aa8967 0x1346129824f05cd 0x134e175857705cd 0x11720bdc32b02f5))))) (q (q (q (q (w 0x126c15a832b019a 0x11d2066c2b3033e 0xd5c244432b8b32 0x7e414f80c908bb) (w 0xa7e24d8157019a 0xd5a26ec49f0b4d 0x3fe17582e701fe 0x33e06785bf0039)) (q (w 0x95c10681a304b5 0xdc408e811f0cee 0xacc24d820502ae 0x16a20abc01b0032) (w 0xdc429d811d0c6a 0x127c15385a7040b 0xa7c07f425784ca 0x19dc10286350122))) (q (q (w 0x14ec19a83df023a 0x126c1598265019a 0x3361ef85a68123 0x2461598091059e) (w 0xa3c1f485a702ad 0x24410882810512 0x95c13282b3033e 0xaf422f85d68123)) (q (w 0x1c31a81f90472 0x4741b8415782ea 0xca4067815782ae 0x8dc2d3860304ae) (w 0x55a102c2650122 0x180c2d3820507f6 0x95c04882370652 0xeec2fe409184ca)))) (q (q (q (w 0x8161dd84ce82af 0x4441b8406d80da 0x96e106849084af 0x16412b85610301) (w 0xd142bb826b01ae 0xbe417582e7000e 0x131214fc19d02ea 0xc9c00380570cc6)) (q (w 0x1a067c237019e 0xa9c02c84d303de 0x8fc1b14327854a 0xba415e80f1048e) (w 0x27c156834500ae 0x9ac193829f03de 0x8dc17c80cf000e 0xd141b04057833a))) (q (q (w 0x134c00e8209020e 0x9ac193817506d2 0x8dc17c80cf000e 0x11f402b83bd033a) (w 0x8dc13285a70a0e 0x15e04882f9033a 0xab40bd81ef01fd 0xdc41938177056a)) (q (w 0x87a048c00704d6 0x5ec003409f84da 0x7bc337845c819f 0xab415a80cf000e) (w 0xdc429d8177054e 0x1a048c09f0122 0x24604f809104d6 0xd5a067c5550871))))))) (q (q (q (q (q (q (w 0x47419a41078202 0x24602b809102ef 0xb3c26e82b30199 0x7dc0f240918122) (w 0xaf40038071023e 0xab42b082390462 0xba2066c257054e 0x5ee26984e50956)) (q (w 0x115c003826d0199 0x7bc33b40cd80b2 0x16412b8487055a 0x5ec06680ff0cc6) (w 0x1a066c09100ae 0xaf4309807103ca 0xa9c11c82310652 0x7960488057055a))) (q (q (w 0x1c2f683290659 0x15c0f2805b02f2 0x11720bcc2650122 0x8d42e381ef0d06) (w 0xa9c11c81750ac2 0x5e40838091055a 0x33612b8057019a 0x16402d84e50c89)) (q (w 0x5e402b8107019a 0x6e400e40cd8cc6 0x15c06681798376 0x79612b844e819b) (w 0x8260bd81bb04ca 0x15c066811d0122 0x66423c85be843f 0x47412b81e5003a)))) (q (q (q (w 0xc04066809104ca 0x5d42914237843e 0x7940cc80a30026 0x99408e800504ae) (w 0x87c18080cd046e 0x24602b81790122 0x16c051c2c707bd 0xdac16785a709ba)) (q (w 0x7ac00340918122 0x244331809f06e2 0x32c0c140cd80ae 0x474159849b033e) (w 0x94c12783e08197 0x3360bb80cc82f3 0x7ae117834b095d 0x75a10fc16d0a01))) (q (q (w 0x7a42ae855b0c7e 0x6c00c8057033e 0x93c24f8239059e 0xb44003805b055a) (w 0x244066836b05a6 0x35c03981e8846f 0x7a60ba80d7857a 0x127c1568239046e)) (q (w 0xb4c167800700b6 0x6c066836b05a2 0x7bc26340918122 0x794156811f000e) (w 0x5ec0dd808100b2 0x2440ce805705f2 0xab4106806a819b 0x3341a184d105ce))))) (q (q (q (q (w 0x1ae04882f90cc6 0x7d4066c0110801 0xbe410441bb8ac2 0x15c048819d023a) (w 0x24417c850700d6 0x16c051849e80af 0x6c11480d680d7 0x127c03582ad02ea)) (q (w 0xb4c16785a700b6 0x2440ce805706d6 0x1ae132847c80af 0x1192048c53b016d) (w 0x28e20c842907de 0xba206bc2c100ad 0xba20f2c0f701f6 0x612078c0f501e2))) (q (q (w 0x2fc02b40dd81ba 0x12c431a40f581ae 0x3d400b81e502f6 0x6ba07ac0d701fe) (w 0x15a0d7c083010a 0x90c31a41f5858a 0x3d40fa84d302f6 0x18d426940f581ae)) (q (w 0x826083868283eb 0xa8c118818b0965 0x16fc1a680d10636 0xddc06782a081a3) (w 0xa8c0c28117019f 0x824258800703f2 0x95c06b805708a2 0x62c10786788317)))) (q (q (q (w 0xb1418080d7003a 0x15c199847500a2 0xb8c10e418b81ea 0x1fc194831500a2) (w 0x1640d780070462 0x3d40c580d1003a 0x11f412b80d700ae 0x8ac15540f584ca)) (q (w 0x6be12286808317 0xa6c151805303f2 0x62c0cf4053813e 0x14c06481810936) (w 0x7431a843b08a2 0x15c04f81f5000e 0x3d406b8057058a 0xb9a029c17704ca))) (q (q (w 0x7d204fc25504b2 0x32617c809f0006 0x1c00e81e50961 0xbe404f817b0192) (w 0x32602b8053058a 0x27c0648511017d 0x14e02b805305f2 0x740f284b103e9)) (q (w 0x2fe02b809f02f6 0x85c10082610491 0xccc073816b018a 0x5f414d82a30322) (w 0x4740cc80b1030a 0x14c12b80bf000a 0x740f280f109a6 0x2c602b809f02f6)))))) (q (q (q (q (q (w 0x794058836f0bf1 0x15c04f801d02f6 0xa8c11581048163 0x18d40dc845103f2) (w 0x316001825b003a 0x11b41bb8555061d 0x31c24b840507ea 0x7dc0df84b1030e)) (q (w 0x16c160801d0372 0x11cc0628677000e 0x195c029805708ea 0x11f4058833300a2) (w 0x122404f40b184ca 0x7403080cb04aa 0x55c0db81b90536 0x14c02b80b100da))) (q (q (w 0x27c068801c80db 0xc0404882148163 0x34400e837301a2 0x14c03683730162) (w 0x7ac00e409180ae 0xdcc02b80d10122 0xb14132805300da 0xbe405f405380ae)) (q (w 0x144400e406d80a6 0x14c17c809f00da 0x47c06e405380ae 0x14a036c017000e) (w 0x1a029c057058a 0x18603080fb0962 0x1c048c0f70961 0x186030801d05da)))) (q (q (q (w 0x184272810705d9 0xb4c16880570582 0x10b2030c053059e 0x33c21e84670a5e) (w 0x51401d829702de 0xe140c3812900de 0x9fc13c81f70056 0x1c00e805b0416)) (q (w 0xdac02b806104aa 0xb3c16982d106da 0x75c06e403b80a6 0xb040ef839280c3) (w 0xec17085a700ea 0x37201dc05300ae 0x57c05a800700b6 0xdb401d8075036e))) (q (q (w 0x14c16782d305a2 0xe1402680088077 0x82c14781ed050a 0x15840fd404d86d6) (w 0x4a41c2406f819a 0xae13f82790056 0xac17684e50121 0x6c1a281f700de)) (q (w 0x15c2d3805b00c2 0xb4c168836d06d6 0x67417c8053059e 0x9ec027402b8076) (w 0xe041bf85a70582 0x15c01583bd0972 0xec17c805306d6 0x740e383cc8057))))) (q (q (q (q (w 0x14c02b82c10b4e 0x214036402b8056 0xb4c167802b00b2 0xae02b805305a2) (w 0x7a201dc1cb0c31 0xd4c11782290a82 0x16c24f801d055a 0xac01d800104da)) (q (w 0x96c2a08602809f 0xac1a98663000e 0x13c015803b003a 0x22201dc04f0b4e) (w 0x1ac01d404f80d2 0x14e0b485008077 0xee01582c30075 0xa9c0dd8175088d))) (q (q (w 0xbec06e826b0222 0x73416480170032 0x994325405780b2 0xebc035805680b3) (w 0x7341e085b90b26 0xee015803b0592 0x14202bc45b0ad5 0x7bc2694051835e)) (q (w 0x17fc2a9405b89a2 0xbf2030c0af02c2 0xb240e2406b8696 0x97c110406d876e) (w 0x22617a848e80df 0x102a048c4fd0721 0x5e400340b1829e 0xb840a040b58346)))) (q (q (q (w 0x2be05780c2817f 0x192a05ac0b500b9 0x63c04840c38232 0x3161a981ac8123) (w 0x1416881ef0911 0xeb403e8263055a 0x7bc2b840c7802e 0x1f413182ad0193)) (q (w 0x24421a40cb875a 0x2b605682ec8123 0x3362b483d10a71 0x33e240830d08f5) (w 0x33c33084ad08a9 0x2d2067c3ff07e6 0x6c10880c50c7e 0x153c2d140b58586))) (q (q (w 0x8b42d98626818b 0x93c0f7826281a3 0xb3c0bd40d7855a 0x37600b801b0b26) (w 0x3161cc80c50729 0x11b421a85390849 0x2b618180ac81cf 0xbbc13581ef00b9)) (q (w 0x116202ec00305a2 0x3c622984450366 0x11b422c832102e5 0x11c207ac473088a) (w 0x3d422940f78166 0x98c07dc05501eb 0x15040e781c30036 0xec30c80fd00ba))))))))) (q (q (q (q (q (q (q (q (w 0xb0c132801706aa 0x3c302405d81ee 0x8ec19c8283054e 0x184c18d83790652) (w 0x99402e82cf01ba 0x3e42548541074e 0x3dc01d861906aa 0xb4c2b5405d8586)) (q (w 0x3e6326859281bb 0x12f42a883930c69 0x12f207ec0470c72 0x994040807d01ae) (w 0x6413280b48103 0x135c02e801c816b 0x20407b82c3075e 0xebc2a083ab0692))) (q (q (w 0x18da082c0f70586 0x72083c05d0586 0x17408383b7016a 0x32a05ac0f70076) (w 0xeb40e88019018e 0xabc07d82a6818f 0x3ee33684308197 0x1062083c3010a51)) (q (w 0x52c20d84130a7e 0xbac1eb80a5026e 0x1041458379019e 0x12f41408227007a) (w 0x98c06b82ad03e6 0x116407a81b300aa 0x1b400c803b08a6 0xcec22280810756)))) (q (q (q (w 0x31c1a08105092a 0x3dc16180b504ca 0x994036803b0196 0x41407b82c3016a) (w 0x99404080c701fa 0xf607b82c3016a 0x8bc1fd824b00d5 0xb3c2c980f903a2)) (q (w 0xca406a831680ab 0xde4174406b82ea 0x994153828300d6 0x17402a85b50c12) (w 0x164c30681050076 0xd241d383b7059e 0xf607b82c3007a 0xf4160820b01fd))) (q (q (w 0x17612382b880ab 0x1ae1b6836f03f1 0x182036c4d10469 0x86c00640818602) (w 0x11841468414814b 0x31e10c8472816b 0x26417a832305b5 0x33e02180388197)) (q (w 0x110421f833d073d 0x35615083770892 0x60c0be807d0b91 0x124c05a826e81af) (w 0x3de1bb847481eb 0x1d401e83b1018d 0x141413d82a681f3 0x15ac00f805681fb))))) (q (q (q (q (w 0x4c413282a6803f 0x1484063803b0972 0xabc07c815d021e 0x165c0a0405785f2) (w 0x13dc02b827b058a 0x1484063810f05f2 0x13dc14980f902ba 0x95a02bc0f905f2)) (q (w 0xbe419f82cf04ee 0x3fe27580f481f3 0x15c07c846d0a36 0x3e617c84850b42) (w 0xa3c07c853d0531 0x15c25c84730a1e 0x148417c85a10516 0x3e60ae865e80af))) (q (q (w 0x60c0fb83130c91 0xdb40cb86650576 0x47630f82ea820b 0x43c260864100c1) (w 0x1e402740618602 0x5a408785350b0e 0x15c0ae8074809f 0x4c62a7805c823f)) (q (w 0x4de13f808309a5 0x3062ac80d90181 0x3661c283070785 0xe0a0a0c2ff0a61) (w 0x29414340d981b2 0x13c0ad80430176 0x1772052c4850526 0x2ee1db8351069e)))) (q (q (q (w 0x17920a5c5790445 0x55e088819b0326 0xb54020805f02b1 0x44413383710aea) (w 0xd401d8293000e 0x4440b4812f0062 0x5d62e2820282e7 0x55c04680db02e5)) (q (w 0xc4096803b006a 0x4440cd8169025e 0x1c404685cc8063 0x173c06f801501f6) (w 0xe5c1cc82470222 0x1c42e640358336 0x842264071801e 0x1c42c780150896))) (q (q (w 0xe6412381110002 0xd2010c19b072e 0x1732010c0210076 0x23406d8071006e) (w 0x66c01585cf01f6 0x841d780310222 0xc6c00d8232806b 0x1f4008854f03ae)) (q (w 0x35c0ab8005011e 0x80c04e85e50306 0x6e088819b01d2 0xc4406980b705d1) (w 0x153c0c181f7020a 0x10c40318011001e 0x5741bd801b0266 0xc4088819b02ce)))))) (q (q (q (q (q (w 0x17d41dc83af0776 0x46010803b006a 0xde41b881f10ae1 0xc44069800702ea) (w 0x18c2a781830626 0x44096812f006e 0x4440cd80350bea 0x4601083b90062)) (q (w 0x6e01083af0055 0x342010c15d025d 0x1734009800f0572 0x4400081110336) (w 0xae42fa400f8036 0x56201ac01301be 0xcc0c18035059e 0xc40cd800f00c6))) (q (q (w 0x9a41b8801b0002 0x72007c1110022 0xb2c166820b015a 0x6e0a3852e8023) (w 0xc60b68293070d 0x19c2019c3bb0995 0x2142a140358226 0x18e31a82ef09ca)) (q (w 0x92038c3010449 0x27c269402586de 0xa1409b828080fb 0x1a60348086811b) (w 0xada047c4eb04e1 0x132204ec03b040a 0x5842f9409f8612 0xeac315857a815b)))) (q (q (q (w 0x13a432c80b789d2 0xe5a069c0f701a3 0x2b422240d78a9e 0x8f403a40ad81a6) (w 0xc0405740d38762 0x584055835f0016 0x11d40388377088a 0x2b41d783b9013a)) (q (w 0x49204ec03b056e 0x8ec11940ab831e 0xff2056c3170636 0x13bc05240af8696) (w 0x43c0b1858702b6 0xe542c28396814b 0xa1c00c862481b7 0x660a582230502))) (q (q (w 0xe5a06bc1a901ad 0xb9a02ec39900ba 0x1dc03440df823a 0x1de087813f09b6) (w 0x3a62ec84e90bb9 0x23207bc3b70379 0xbfc105849504b2 0x128c0d5408d851e)) (q (w 0x8fc0ee8109013a 0xe040398013077e 0xa3c12640138772 0xdfc009801501c6) (w 0xee41ca839700e6 0x561d8811e8027 0x114a039c3b100e9 0x1094230845905ee))))) (q (q (q (q (w 0xba204ec28f086a 0x171c09c863b0126 0x45c0bf81c90306 0x38e18e809c8127) (w 0x24c25d801506fe 0x19c1dc838100e6 0xc94198825d09c6 0x2141d340158026)) (q (w 0x34c00a40678752 0xcbc2ef80e2802b 0x138c00a8399034a 0xee41bf80d30026) (w 0x10541f784348027 0x110a00ac42508c2 0x10bc20f840f07de 0x4e17c801280e7))) (q (q (w 0x24e1cb854d01b5 0x43c08a863501bd 0x36e1d780d081a7 0x27e04f83af08e9) (w 0xa041428083094d 0xd7c147820702c2 0x1613380050006 0x2a2041c3b701d1)) (q (w 0x37e31e83010bf6 0x24e06281310125 0x274236831f08dd 0xe0c14e80d10c1a) (w 0x9d404180df02e2 0x185406f81710706 0xb9a04ec08309d2 0x3161b5837904ee)))) (q (q (q (w 0xa1a068c0ff0319 0x19640e682110092 0x20c134847301a2 0x9941d780c7074a) (w 0x12604e83a3018a 0x20e30a821107c1 0x18f404e83a30092 0x2761f6847e8093)) (q (w 0x164c32b838b0806 0xe82062c473018e 0x9a4133827d059a 0xebc13280c481a3) (w 0x2dc2d680d1076a 0x55420e40498092 0x54421040c58866 0x1032062c0c502a6))) (q (q (w 0x2c606284110162 0x2061b7836b0101 0x1184062c3ef0849 0x52068c463082a) (w 0x2d404740df88c6 0x11a42398519005e 0x37c21a8459082a 0x37e1328013018e)) (q (w 0x23e10c808f0a31 0x29c04b80c10129 0xf1c22282dd02c2 0xbcc13983e506ee) (w 0x18f41b7836b0926 0x2d423784610016 0x12423a8415005e 0x105423080c501be))))))) (q (q (q (q (q (q (w 0x9dc2e2402f886a 0x1260b5863d0152 0x10542308435018a 0x32c201402f805e) (w 0xebc14e40958932 0x9a40b180ce812f 0x11dc00640a78526 0x18f41b78163014e)) (q (w 0x169c02d402f805e 0x94c1ab8365002e 0x3242d2806c802f 0xf542414017802e) (w 0x7f416c805b87e2 0x1b601e802b08c2 0xe641bd80230776 0xbfc19b854f01d6))) (q (q (w 0xc7411d801705e2 0xcd2011c013007a 0x8ac01b803501ba 0x1b401bc22d0352) (w 0xbfc178839b01da 0x8c1ca837b0602 0xc0401b839a80db 0xde011839506f6)) (q (w 0xe3c1ec831f0145 0xc0403680370162 0x61c00980ed05fe 0xcd201bc0230736) (w 0xac076854d006a 0x1c16980230736 0xf401b80170456 0xfe402c40178026)))) (q (q (q (w 0x8e00b803d0056 0x8c003826b0c61 0x5c01e802b07f2 0xe6c0328668800f) (w 0x4c00b80070a9e 0x57c05f84ba800f 0x8e1bb8072802f 0x10d4230801b0889)) (q (w 0x8e01184748037 0x18141b880170a66 0x129412082ab07f2 0xe6427880090986) (w 0x3b41dd84cf0a9e 0x9b4009803d0056 0x15341cd4017800e 0x9c14440378476))) (q (q (w 0x8d4128824f054e 0x1c1368003006e 0xde00b803d0056 0x16606a809d0811) (w 0x12d414780b90445 0xbfc0a0820b009a 0xac160847500b2 0x16615f8013007a)) (q (w 0x4f2032c5970969 0x11bc23a846103fa 0x1942cb852b00db 0xa4013837100b2) (w 0xdc155807f054a 0x1c1368013007a 0x10ac0ea4029802e 0xde01e84d5096e))))) (q (q (q (q (w 0x9c18080fd097d 0xac0ae8037003e 0x9b40018001007a 0x9e01e8074803f) (w 0xa40018035003e 0x152003c007002e 0xbfc1328495009a 0x7e14a80178026)) (q (w 0x3401c82df0b35 0x10c24580a50a06 0x9942c6829300e2 0xa60b1803d0056) (w 0x1e0138007003e 0x7e00f8029004d 0x79c0f080790ba1 0x5942c88022804f))) (q (q (w 0x394267802702be 0xf407683bb0986 0x7c00382b30936 0x4c00b806c8047) (w 0x1ba00bc023007a 0x82c147850d0582 0xc041328005092a 0x118402d851e800b)) (q (w 0x11bc159800508da 0x7c01e80130056 0x1600b8023000e 0x34a011c03d08e9) (w 0x45408640278226 0x26c0b38633026a 0x7c00281a7002e 0x282002c0070936)))) (q (q (q (w 0x2c203851301c2 0xc040b0835f0186 0x2e04684e6800f 0x82c02685250c7a) (w 0x18d413f8550802f 0x46408d8062803f 0x162c04282970956 0xa6149848b0422)) (q (w 0xa5a00fc56f003d 0x7c042802906da 0xa4c2c5848b0422 0xdbc30b401f82c6) (w 0x7e0b18043003e 0xdfa014c03f0b4d 0x3cc085402b875e 0x110201bc1e703c6))) (q (q (w 0x5242088421029a 0x18402480068073 0x402f403f803e 0xe001805e8003) (w 0xea2021c1510155 0x13dc00c4049875e 0x137c00482ff0416 0x58406c404d851e)) (q (w 0x16601a837080ab 0x2e17f82650015 0x171202dc16d0a05 0x82c00c800902d6) (w 0x184003405f851e 0xbfc29b84fa800f 0x1a1403d800280c3 0xc03d80008007)))))) (q (q (q (q (q (w 0xe1de85808003 0x18e1b5848d0c79 0xa04020802900f9 0x1512014c063050a) (w 0xb4417740418c76 0x1161f080450276 0x10dc21381530245 0x102a031c46b082e)) (q (w 0x19620e84230246 0x74c272835505dd 0x404339406d8632 0xea40e5857c80df) (w 0x43c0104073874e 0x68401b812c8043 0x860c38020806f 0x8c4107805100d5))) (q (q (w 0xb3c19a8035004e 0x994003865e804f 0x22201ac21908ea 0x11cc21280c70926) (w 0x14623782ff0602 0x1ae21a81530c59 0x14602885990045 0x1dc01b81c100d1)) (q (w 0xd9c21a4037821e 0x124c18f80cd0a3a 0x1a6212846d08b2 0xebc2a082a90af9) (w 0x1de19d832b00a2 0x1cc1d780050125 0x15042be85db075e 0x16028833b0656)))) (q (q (q (w 0x17bc1b882df0509 0x4ac09481270c42 0xb7c02c407b86fa 0xf7202cc20f04fa) (w 0x16ea03ec1d9013a 0x61c03e846f06b2 0x1ec22680b50b9a 0x35c17f81b105e2)) (q (w 0xb5c18084ff0072 0x1402c806d06da 0xebc039807700ce 0x1242a0857d0bb6) (w 0xe6028833b0656 0xebc27f80b500d1 0xbfc178803908de 0xdb416b830108a6))) (q (q (w 0x19c002805900da 0x176c1d7807300ee 0xcac02485410afa 0x159a01cc0510676) (w 0x111423f83f10796 0x17340c3846f084a 0xbfc01c802d089a 0xdb416b830108a6)) (q (w 0x19c002805900da 0x176c1d7807300ee 0xcac02485410afa 0x176c22c80510676) (w 0xcec19585410afa 0x1617f846100a2 0x11bc21a80950849 0x1164239816902de))))) (q (q (q (q (w 0xe4015832a8073 0x151a01cc0050526 0x1504024806709d2 0x11d4015c02b075e) (w 0x1262cc80050676 0x14601c804d08fd 0x101402cc38b08e5 0x195c0288067878e)) (q (w 0xcac024803d018e 0x1a6063806680a3 0x195c03480e708dd 0x124195803d00a2) (w 0x46008849480a3 0x1661f1840300b1 0x1a4028801108fd 0x12401e833b0cae))) (q (q (w 0x16407a40118656 0x441b5859d0cae 0x124195803d018e 0x11fa008c33b0072) (w 0x140088385051e 0xebc063865700ce 0x441c0832b007a 0xc2c23a4011800a)) (q (w 0xe600280110b32 0x18c03584ed0819 0x3dc239845300ca 0x8c05a84750056) (w 0x51423785990676 0x57c02f816b02ca 0x4401c816d000a 0x1e40ed8086800b)))) (q (q (q (w 0x5940d081e103ce 0x59400140118776 0x8e06b805c8007 0xae08f83c3020d) (w 0x193a000c55f0001 0x17a01cc10f0342 0x12617f821f00c2 0xc0c10582910051)) (q (w 0x6841d980228053 0x2f401b4023807a 0x57401c83bb0022 0x40ff40118026) (w 0x60af84d9036e 0xde1cb854f00b9 0x10201cc3b50999 0x12a41a382cd04f2))) (q (q (w 0xbe41a083db0072 0xf0c2c84039876a 0x65400040418092 0x14fc23040018076) (w 0x12601e80b50432 0xac423084930c1d 0x126419183c480a3 0x118421a849305e6)) (q (w 0x9c236405988b2 0x109402883f708d2 0x11d408f802b08de 0xae24984590712) (w 0x11a4028803908dd 0x1112015c02b007a 0xe623a8377003e 0x15fc2de801b0849)))))))) (q (q (q (q (q (w 0xed422c818f05f2 0x10d402c846f0072 0x23c234401b8056 0x176249827280b3) (w 0xec24183d30792 0x6c05a84a100b2 0x6e22c802b086a 0xddc222803f0189)) (q (w 0x105400d846108ea 0x6c068846f0092 0xac00184348057 0x14423740038036) (w 0x841c6403b8006 0x16ec202802d00ea 0x10d405a847f078e 0xec234803d0056))) (q (q (w 0x11bc191846105e6 0xd401340218006 0x118429f8021007a 0x11bc0158435016a) (w 0xe01d84690006 0x86001803d0071 0x11bc010805108d1 0xef417c80308043)) (q (w 0xe00d80030042 0xc14147854b00e9 0x264021401b8006 0x11a41728403079e) (w 0x10d40b1841508b2 0x154212853102ba 0x152c1c484e10036 0x86001828f060a)))) (q (q (q (w 0x84005820b03d9 0xa3c298801b0c5e 0x102005c003060a 0xc1c4803d051e) (w 0x1284048401b8016 0xd6c212802902ce 0x140a2840507ce 0xdd4298838b08b2)) (q (w 0xe242c88041076e 0x2c23783230006 0xc147801b0432 0x1a001c00305fe) (w 0xa22003c081003e 0x20c108863d008a 0x1594144400b8c2a 0x154431c863d06ba))) (q (q (w 0xd540238615003a 0xed400c401b86a6 0xbfc2c8828f0416 0x61dd80008033) (w 0x7623683eb0849 0x4c051800508b2 0x7c21a800308e6 0x11cc000800f000e)) (q (w 0x1c00b40018006 0x7421a401785fe 0x200ec46f08b2 0x45c017849d002e) (w 0x11ca000c017001e 0x197c000800f8006 0x16c02f400188ea 0x862c882ff077a))))) (q (q (q (q (w 0xc23980db0001 0x42c484528003 0x11bc22c8435029e 0x3c4212800f0026) (w 0x7e0008415003e 0x3c20a83af09fd 0x11d4027865e804f 0x1054029800d004e)) (q (w 0x1c420a400d803e 0x58403a400d801a 0x27c05a805c803f 0xf4c1e4801f073a) (w 0xc23984830942 0x34025800102ce 0x3c1d785f2803f 0x1c32f401f803e))) (q (q (w 0x178a003c01f08ea 0xdc0d883f1030e 0xf414e80b708fe 0xebc1c1828f0026) (w 0x340aa800308e6 0x11cc009846f0206 0x1c21284590006 0x12dc03780ac803f)) (q (w 0x22c10180af0b5e 0x13e431e8267004a 0xfdc23682cf066a 0x109422c810f0926) (w 0x13400f8475000e 0x15c237800d0096 0x9600f84750cbe 0x11bc013c013001d)))) (q (q (q (w 0x62404c81210206 0x10940aa8025086a 0x11d40da800d000e 0x42298459003e) (w 0x11fa012c0f9003f 0xebc14e846d01de 0x109422c800308e6 0x57400c802708de)) (q (w 0x240128475003e 0x26006804b000e 0xc002809708e5 0x9423a80270012) (w 0x164c002801c8013 0x9c0a1801b0016 0x34025800902e2 0xf72002c01f000e))) (q (q (w 0x1423a85830b3e 0x9c237800108a6 0x2421a842508b2 0x5c0104001800e) (w 0x52002c4610002 0x400782050b1a 0x1d2002c0050426 0xc23980330022)) (q (w 0x8a003c0050002 0x11cc00980070176 0xe00080050006 0xc00085ab0071) (w 0xb308e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1849447 : (runProg 5 (evenMask 217) (s1849447,get4 s1849447 0) p1849447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h59 h64 h106 h107 h112 h114 h115 h122 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u70 := Z248
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u69 := Z3894
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u42 := (R (R (R Z4115 u48 48) u106 106) u112 112)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have good : Claims4 f s1849447 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1743 u66 66) u106 106) u114 114),Z3875,(R u65 Z31 65)⟩,⟨(R u71 Z729 71),(R (R u107 Z2217 107) u123 123),Z4163,(R u71 Z729 71)⟩,⟨(R u71 Z1156 71),(R u115 Z2682 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R Z1478 u125 125),(R (R Z3100 u122 122) u123 123),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u65 Z399 65),Z1846,Z4035,(R u65 Z399 65)⟩,⟨(R (R Z896 u66 66) u114 114),Z2315,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,⟨(R (R Z1291 u25 25) u58 58),(R u50 Z2758 50),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1520,Z3245,Z1520,Z1520⟩⟩,⟨⟨(R u107 Z507 107),(R u70 Z1947 70),Z4064,(R u107 Z507 107)⟩,⟨Z998,(R u107 Z2419 107),Z998,Z998⟩,⟨(R Z1372 u123 123),(R u115 Z2837 115),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨Z1566,(R Z3313 u112 112),Z1566,Z1566⟩⟩,⟨⟨(R u70 Z661 70),(R (R Z2062 u72 72) u112 112),(R (R Z4105 u48 48) u112 112),(R u70 Z661 70)⟩,⟨(R u70 Z1095 70),(R u115 Z2624 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1410,Z2907,Z1410,Z1410⟩,⟨Z1635,Z3620,Z1635,Z1635⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u115 Z1775 115),Z3883,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z789 u72 72) u112 112),(R (R u107 Z2222 107) u123 123),Z4167,(R (R Z789 u72 72) u112 112)⟩,⟨(R Z1210 u72 72),Z2693,(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1482,Z3158,Z1482,Z1482⟩⟩,⟨⟨(R u65 Z411 65),Z1880,Z4044,(R u65 Z411 65)⟩,⟨(R u115 Z928 115),(R Z2326 u125 125),(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1307,Z2783,Z1307,Z1307⟩,⟨Z1526,(R (R Z3259 u123 123) u125 125),Z1526,Z1526⟩⟩,⟨⟨(R Z521 u67 67),Z1952,Z4073,(R Z521 u67 67)⟩,⟨Z1032,Z2424,Z1032,Z1032⟩,⟨Z1380,(R u115 Z2843 115),Z1380,Z1380⟩,⟨Z1572,Z3337,Z1572,Z1572⟩⟩,⟨⟨(R u70 Z670 70),(R u121 (R u107 Z2106 107) 121),(R (R Z4132 u48 48) u112 112),(R u70 Z670 70)⟩,⟨(R u70 Z1102 70),(R (R u115 Z2642 115) u123 123),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1417,Z2911,Z1417,Z1417⟩,⟨(R u65 Z1670 65),Z3763,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u115 (R u107 Z1789 107) 115),Z4019,(R u70 Z278 70)⟩,⟨(R u65 Z830 65),(R u107 Z2258 107),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u121 Z1249 121),Z2730,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1509,(R (R Z3184 u58 58) u64 64),Z1509,Z1509⟩⟩,⟨⟨Z450,Z1895,Z4049,Z450⟩,⟨(R u115 Z937 115),(R u42 Z2335 42),(R u115 Z937 115),(R u115 Z937 115)⟩,⟨(R Z1319 u122 122),Z2794,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1534,Z3292,Z1534,Z1534⟩⟩,⟨⟨Z577,(R u71 Z1999 71),Z4077,Z577⟩,⟨Z1045,(R u121 (R u115 Z2528 115) 121),Z1045,Z1045⟩,⟨Z1387,Z2847,Z1387,Z1387⟩,⟨Z1579,Z3568,Z1579,Z1579⟩⟩,⟨⟨(R u70 Z677 70),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R (R Z4144 u48 48) u112 112),(R u70 Z677 70)⟩,⟨(R u71 Z1142 71),Z2647,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1422,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1422,Z1422⟩,⟨(R u65 Z1681 65),Z3783,(R u65 Z1681 65),(R u65 Z1681 65)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1832,Z4028,(R u71 Z312 71)⟩,⟨(R u50 Z860 50),Z2304,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R u121 Z1257 121),(R Z2751 u125 125),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1513,(R (R Z3207 u122 122) u125 125),Z1513,Z1513⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),(R u70 Z1940 70),Z4059,(R (R Z472 u66 66) u106 106)⟩,⟨Z985,(R (R Z2377 u106 106) u112 112),Z985,Z985⟩,⟨Z1353,(R Z2805 u114 114),Z1353,Z1353⟩,⟨Z1562,Z3301,Z1562,Z1562⟩⟩,⟨⟨Z622,(R u71 Z2004 71),(R (R Z4094 u48 48) u112 112),Z622⟩,⟨(R u70 Z1086 70),(R (R u50 (R Z2562 u49 49) 50) u58 58),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1403,Z2863,Z1403,Z1403⟩,⟨(R Z1609 u64 64),Z3596,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩,⟨⟨(R u71 Z720 71),(R u107 Z2201 107),Z4159,(R u71 Z720 71)⟩,⟨(R u71 Z1150 71),(R u115 Z2678 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1468,Z3095,Z1468,Z1468⟩,⟨Z1687,Z3829,Z1687,Z1687⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z1744 u66 66) u106 106) u114 114),Z3876,(R u65 Z32 65)⟩,⟨(R u71 Z730 71),(R (R u107 Z2219 107) u123 123),Z4164,(R u71 Z730 71)⟩,⟨Z1181,(R u115 Z2683 115),Z1181,Z1181⟩,⟨(R Z1479 u125 125),(R (R Z3101 u122 122) u123 123),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u65 Z402 65),Z1849,Z4039,(R u65 Z402 65)⟩,⟨(R (R Z897 u66 66) u114 114),Z2317,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u50 Z2764 50),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1522,Z3246,Z1522,Z1522⟩⟩,⟨⟨(R u107 Z510 107),(R u70 Z1949 70),Z4065,(R u107 Z510 107)⟩,⟨Z1001,(R u107 Z2420 107),Z1001,Z1001⟩,⟨(R Z1374 u123 123),(R u115 Z2838 115),(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨Z1569,(R Z3314 u112 112),Z1569,Z1569⟩⟩,⟨⟨(R u70 Z664 70),(R (R Z2063 u72 72) u112 112),Z4108,(R u70 Z664 70)⟩,⟨(R u70 Z1097 70),(R u115 Z2626 115),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1411,Z2908,Z1411,Z1411⟩,⟨Z1636,Z3710,Z1636,Z1636⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u115 (R u107 Z1780 107) 115),Z4015,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u65 Z821 65),Z2223,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1212 u72 72),(R Z2699 u114 114),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1485,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1485,Z1485⟩⟩,⟨⟨Z417,Z1883,Z4045,Z417⟩,⟨Z929,(R Z2327 u125 125),Z929,Z929⟩,⟨Z1309,Z2787,Z1309,Z1309⟩,⟨Z1528,(R (R Z3260 u123 123) u125 125),Z1528,Z1528⟩⟩,⟨⟨Z527,(R u71 Z1993 71),Z4074,Z527⟩,⟨Z1035,(R u107 Z2425 107),Z1035,Z1035⟩,⟨Z1381,(R u115 Z2844 115),Z1381,Z1381⟩,⟨Z1575,Z3339,Z1575,Z1575⟩⟩,⟨⟨(R u70 Z673 70),(R u121 Z2107 121),Z4135,(R u70 Z673 70)⟩,⟨(R u70 Z1103 70),(R (R u115 Z2644 115) u123 123),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1419,(R u121 Z2942 121),Z1419,Z1419⟩,⟨(R u65 Z1673 65),Z3776,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1799,Z4020,(R u70 Z279 70)⟩,⟨(R u65 Z837 65),(R u107 Z2259 107),(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u121 Z1251 121),Z2733,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1510,Z3204,Z1510,Z1510⟩⟩,⟨⟨Z453,(R Z1900 u69 69),Z4050,Z453⟩,⟨(R u115 Z939 115),Z2363,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨(R Z1320 u122 122),(R Z2800 u114 114),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1535,Z3294,Z1535,Z1535⟩⟩,⟨⟨Z578,(R u71 Z2000 71),(R (R Z4082 u48 48) u112 112),Z578⟩,⟨Z1048,(R u121 (R u115 Z2529 115) 121),Z1048,Z1048⟩,⟨Z1389,(R u115 Z2849 115),Z1389,Z1389⟩,⟨Z1581,Z3569,Z1581,Z1581⟩⟩,⟨⟨(R u70 Z679 70),(R (R u42 (R Z2141 u41 41) 42) u58 58),(R (R Z4145 u48 48) u112 112),(R u70 Z679 70)⟩,⟨(R u71 Z1144 71),(R u50 Z2659 50),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u59 (R u57 Z3000 57) 59),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,⟨(R u65 Z1682 65),Z3803,(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1835,Z4030,(R u71 Z313 71)⟩,⟨Z882,Z2306,Z882,Z882⟩,⟨(R u121 Z1258 121),(R Z2752 u125 125),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1514,(R (R Z3209 u122 122) u125 125),Z1514,Z1514⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R u70 Z1941 70),Z4060,(R (R Z473 u66 66) u106 106)⟩,⟨Z987,(R (R Z2378 u106 106) u112 112),Z987,Z987⟩,⟨Z1365,Z2806,Z1365,Z1365⟩,⟨Z1563,Z3303,Z1563,Z1563⟩⟩,⟨⟨Z625,Z2005,Z4097,Z625⟩,⟨(R u70 Z1089 70),(R (R u50 (R Z2563 u49 49) 50) u58 58),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1404,(R Z2881 u64 64),Z1404,Z1404⟩,⟨Z1623,Z3615,Z1623,Z1623⟩⟩,⟨⟨(R u71 Z723 71),(R u107 Z2203 107),Z4160,(R u71 Z723 71)⟩,⟨(R u71 Z1152 71),(R u115 Z2679 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1471,Z3096,Z1471,Z1471⟩,⟨Z1693,Z3830,Z1693,Z1693⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z1745 u66 66) u106 106) u114 114),Z3877,(R u65 Z33 65)⟩,⟨(R u71 Z732 71),(R (R u107 Z2220 107) u123 123),Z4165,(R u71 Z732 71)⟩,⟨Z1191,Z2690,Z1191,Z1191⟩,⟨(R Z1480 u125 125),(R (R Z3102 u122 122) u123 123),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u65 Z403 65),Z1850,(R (R Z4040 u48 48) u112 112),(R u65 Z403 65)⟩,⟨Z898,(R Z2323 u125 125),Z898,Z898⟩,⟨(R Z1295 u58 58),Z2781,(R Z1295 u58 58),(R Z1295 u58 58)⟩,⟨Z1523,Z3247,Z1523,Z1523⟩⟩,⟨⟨(R u107 Z516 107),(R u70 Z1950 70),(R (R Z4069 u48 48) u112 112),(R u107 Z516 107)⟩,⟨Z1002,(R u107 Z2421 107),Z1002,Z1002⟩,⟨Z1375,(R u115 Z2839 115),Z1375,Z1375⟩,⟨Z1570,Z3333,Z1570,Z1570⟩⟩,⟨⟨(R u70 Z667 70),(R u121 (R u107 Z2102 107) 121),Z4109,(R u70 Z667 70)⟩,⟨(R u70 Z1099 70),(R u115 Z2639 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1414,Z2909,Z1414,Z1414⟩,⟨Z1637,Z3712,Z1637,Z1637⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u115 Z1784 115),Z4016,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u65 Z824 65),(R u42 Z2238 42),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1213 u72 72),(R (R Z2721 u49 49) u61 61),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1488,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1488,Z1488⟩⟩,⟨⟨Z421,Z1889,Z4047,Z421⟩,⟨(R u115 Z931 115),(R Z2328 u125 125),(R u115 Z931 115),(R u115 Z931 115)⟩,⟨(R Z1317 u122 122),Z2788,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1531,(R (R Z3263 u123 123) u125 125),Z1531,Z1531⟩⟩,⟨⟨Z561,(R u71 Z1994 71),Z4075,Z561⟩,⟨Z1039,(R u107 Z2427 107),Z1039,Z1039⟩,⟨Z1383,(R u115 Z2845 115),Z1383,Z1383⟩,⟨Z1576,Z3564,Z1576,Z1576⟩⟩,⟨⟨(R u70 Z674 70),(R u121 Z2109 121),(R (R Z4142 u48 48) u112 112),(R u70 Z674 70)⟩,⟨Z1105,(R (R u115 Z2645 115) u123 123),Z1105,Z1105⟩,⟨Z1420,(R u121 Z2943 121),Z1420,Z1420⟩,⟨(R u65 Z1676 65),Z3778,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1828,(R (R Z4024 u48 48) u112 112),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z840,Z2269,Z840,Z840⟩,⟨(R u121 Z1252 121),(R Z2747 u125 125),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1511,(R (R Z3205 u122 122) u125 125),Z1511,Z1511⟩⟩,⟨⟨Z459,(R Z1901 u69 69),(R (R Z4055 u48 48) u112 112),Z459⟩,⟨(R u115 Z942 115),Z2365,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨(R Z1321 u122 122),(R Z2801 u114 114),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1538,Z3295,Z1538,Z1538⟩⟩,⟨⟨Z580,(R u71 Z2002 71),Z4085,Z580⟩,⟨(R Z1051 u69 69),(R u121 Z2531 121),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1392,(R u115 Z2850 115),Z1392,Z1392⟩,⟨Z1584,Z3570,Z1584,Z1584⟩⟩,⟨⟨(R u71 Z714 71),(R u107 Z2197 107),(R (R Z4146 u48 48) u112 112),(R u71 Z714 71)⟩,⟨(R u71 Z1146 71),(R u50 Z2660 50),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1460,(R u59 (R u57 Z3003 57) 59),Z1460,Z1460⟩,⟨(R u65 Z1684 65),Z3806,(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1837,Z4032,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z894 u66 66) u114 114),Z2309,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨(R u121 Z1260 121),Z2753,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1516,Z3211,Z1516,Z1516⟩⟩,⟨⟨Z474,(R u70 Z1944 70),Z4062,Z474⟩,⟨Z990,(R (R Z2381 u106 106) u112 112),Z990,Z990⟩,⟨(R Z1370 u123 123),Z2808,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨Z1564,Z3308,Z1564,Z1564⟩⟩,⟨⟨(R Z627 u69 69),(R (R Z2059 u72 72) u112 112),Z4099,(R Z627 u69 69)⟩,⟨(R u70 Z1091 70),(R (R u50 (R Z2565 u49 49) 50) u58 58),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1405,Z2903,Z1405,Z1405⟩,⟨Z1624,Z3616,Z1624,Z1624⟩⟩,⟨⟨(R u71 Z726 71),(R u107 Z2207 107),Z4161,(R u71 Z726 71)⟩,⟨(R u71 Z1153 71),(R u115 Z2680 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1476 u125 125),Z3098,(R Z1476 u125 125),(R Z1476 u125 125)⟩,⟨(R u50 (R u42 Z1707 42) 50),Z3861,(R u50 (R u42 Z1707 42) 50),(R u50 (R u42 Z1707 42) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u107 Z1774 107),Z3879,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z787 u72 72) u112 112),(R (R u107 Z2221 107) u123 123),Z4166,(R (R Z787 u72 72) u112 112)⟩,⟨Z1198,Z2691,Z1198,Z1198⟩,⟨Z1481,(R Z3103 u123 123),Z1481,Z1481⟩⟩,⟨⟨(R u65 Z405 65),Z1852,Z4043,(R u65 Z405 65)⟩,⟨Z926,(R Z2325 u125 125),Z926,Z926⟩,⟨Z1298,Z2782,Z1298,Z1298⟩,⟨Z1525,(R (R Z3258 u123 123) u125 125),Z1525,Z1525⟩⟩,⟨⟨(R u107 Z519 107),(R u70 Z1951 70),Z4072,(R u107 Z519 107)⟩,⟨Z1004,Z2422,Z1004,Z1004⟩,⟨Z1377,Z2840,Z1377,Z1377⟩,⟨Z1571,Z3335,Z1571,Z1571⟩⟩,⟨⟨(R u70 Z668 70),(R u121 (R u107 Z2104 107) 121),Z4112,(R u70 Z668 70)⟩,⟨(R u70 Z1100 70),(R (R u115 Z2641 115) u123 123),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1416,Z2910,Z1416,Z1416⟩,⟨Z1639,Z3713,Z1639,Z1639⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u115 (R u107 Z1786 107) 115),Z4017,(R u70 Z277 70)⟩,⟨(R u65 Z828 65),(R u107 Z2257 107),(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u121 Z1246 121),(R (R Z2722 u49 49) u61 61),(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1494,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1494,Z1494⟩⟩,⟨⟨(R u42 Z437 42),Z1892,Z4048,(R u42 Z437 42)⟩,⟨(R u115 Z933 115),Z2329,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨(R Z1318 u122 122),Z2793,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1533,Z3291,Z1533,Z1533⟩⟩,⟨⟨Z569,(R u71 Z1997 71),Z4076,Z569⟩,⟨Z1041,(R u121 (R u115 Z2525 115) 121),Z1041,Z1041⟩,⟨Z1386,Z2846,Z1386,Z1386⟩,⟨Z1578,Z3566,Z1578,Z1578⟩⟩,⟨⟨(R u70 Z676 70),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R (R Z4143 u48 48) u112 112),(R u70 Z676 70)⟩,⟨(R u71 Z1139 71),(R (R u115 Z2646 115) u123 123),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1421,(R u121 Z2944 121),Z1421,Z1421⟩,⟨(R u65 Z1679 65),Z3780,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1829,Z4027,(R u71 Z311 71)⟩,⟨Z845,Z2303,Z845,Z845⟩,⟨(R u121 Z1255 121),(R Z2748 u125 125),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1512,(R (R Z3206 u122 122) u125 125),Z1512,Z1512⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u70 Z1938 70),Z4058,(R (R Z469 u66 66) u106 106)⟩,⟨(R Z945 u67 67),(R (R Z2376 u106 106) u112 112),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R Z1343 u25 25),(R Z2802 u114 114),(R Z1343 u25 25),(R Z1343 u25 25)⟩,⟨Z1561,Z3297,Z1561,Z1561⟩⟩,⟨⟨Z616,(R u71 Z2003 71),Z4087,Z616⟩,⟨(R Z1053 u69 69),(R u121 Z2532 121),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1402,Z2856,Z1402,Z1402⟩,⟨Z1585,Z3574,Z1585,Z1585⟩⟩,⟨⟨(R u71 Z717 71),(R u107 Z2198 107),Z4158,(R u71 Z717 71)⟩,⟨(R u71 Z1148 71),(R u50 Z2663 50),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1466,(R u59 (R u57 Z3012 57) 59),Z1466,Z1466⟩,⟨(R u65 Z1685 65),Z3827,(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩,⟨⟨⟨(R u65 Z396 65),Z1839,Z4033,(R u65 Z396 65)⟩,⟨(R (R Z895 u66 66) u114 114),Z2311,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,⟨(R u121 Z1261 121),(R u50 Z2754 50),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1517,(R (R Z3235 u61 61) u64 64),Z1517,Z1517⟩⟩,⟨⟨(R u107 Z504 107),(R u70 Z1946 70),Z4063,(R u107 Z504 107)⟩,⟨Z995,Z2382,Z995,Z995⟩,⟨(R Z1371 u123 123),(R u115 Z2833 115),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨Z1565,(R Z3311 u112 112),Z1565,Z1565⟩⟩,⟨⟨(R Z628 u69 69),(R (R Z2061 u72 72) u112 112),Z4101,(R Z628 u69 69)⟩,⟨(R u70 Z1093 70),(R u115 Z2623 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1408,Z2906,Z1408,Z1408⟩,⟨Z1634,Z3619,Z1634,Z1634⟩⟩,⟨⟨(R u71 Z727 71),(R u107 Z2214 107),Z4162,(R u71 Z727 71)⟩,⟨(R u71 Z1155 71),(R u115 Z2681 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R Z1477 u125 125),(R (R Z3099 u122 122) u123 123),(R Z1477 u125 125),(R Z1477 u125 125)⟩,⟨(R (R Z1742 u66 66) u114 114),Z3874,(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1849447 ok1849447)
