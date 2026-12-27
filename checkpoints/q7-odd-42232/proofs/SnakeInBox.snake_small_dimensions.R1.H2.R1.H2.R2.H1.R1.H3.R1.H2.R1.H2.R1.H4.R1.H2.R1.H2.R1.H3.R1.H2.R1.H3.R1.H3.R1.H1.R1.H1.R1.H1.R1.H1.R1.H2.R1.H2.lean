import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 131956697071716) (lf 17314136068) (lf 17314136068)) (lf 136901614297257) (lf 15772459235) (lf 3457325)) (node (lf 5838921751) (lf 118210990497987) (lf 68727060930667) (lf 3539297)) (node (lf 1324114368224616454) (lf 16040714439) (lf 111225344864161882050265136) (lf 13422862408)) (node (lf 16040583343) (lf 136904298930377) (lf 140203773386943) (lf 126455112319016))) (node (node (node (lf 1613957) (lf 17047683198) (lf 1613957) (lf 1613957)) (lf 139100905971885) (lf 130307497681061) (lf 3350935)) (node (lf 10330573028833030750216) (lf 57729796874309) (lf 139104396091627) (lf 3441003)) (node (lf 1384489) (lf 5839167571) (lf 811091) (lf 139271)) (node (lf 12148170899) (lf 53332555767885) (lf 3162371) (lf 138550545711156))) (node (node (lf 1207006484530069508) (lf 139650795946142) (lf 131407143526599) (lf 3408201)) (node (lf 794657) (lf 972891882211819656) (lf 1957999) (lf 3506547)) (node (lf 1400875) (lf 103367511432038939215151126) (lf 7986667575) (lf 15301640199)) (node (lf 846777897163571348) (lf 140202833862871) (lf 3195149) (lf 126457259802696))) (node (node (lf 401425) (lf 14161633475) (lf 62129453998121) (lf 3359063)) (node (lf 55528894341157) (lf 14832738507) (lf 140203773485231) (lf 3441023)) (node (lf 15906218155) (lf 999917878962077846) (lf 14020102025498287898684) (lf 14362001425)) (node (lf 855785096552530086) (lf 106390194929469984315408416) (lf 3178789) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 128658296356966) (lf 1335443) (lf 1335443)) (lf 499763) (lf 15504007363) (lf 3473717)) (node (lf 118209782145171) (lf 127008023060679) (lf 59930565189677) (lf 3424613)) (node (lf 100617059377319) (lf 62128917192781) (lf 132507192107217) (lf 15033171973)) (node (lf 7583703085) (lf 778333) (lf 140203706269886) (lf 138549740404776))) (node (node (lf 319495) (lf 138551150149788) (lf 125909249589412) (lf 3473729)) (node (lf 14832378013) (lf 99135754491495030974873608) (lf 139104127639757) (lf 3342703)) (node (lf 89464347826474012186542088) (lf 14430134419) (lf 2056419) (lf 11275395112)) (node (lf 1482805) (lf 139103322218701) (lf 3227907) (lf 117659958689846))) (node (node (lf 918828892453732484) (lf 11806492702015303909424) (lf 127008761233574) (lf 3539273)) (node (lf 123156108116112) (lf 181426532745291) (lf 69826438324327) (lf 3187075)) (node (lf 128654538801323) (lf 122610110882003) (lf 16711876792) (lf 15704342535)) (node (lf 1499191) (lf 140202699579599) (lf 3162383) (lf 138551887888456))) (node (node (lf 1712273) (lf 55531042054213) (lf 13355938164705535475786) (lf 3490135)) (node (lf 99517145063587) (lf 15906513101) (lf 9372026984762366017710) (lf 57349)) (node (lf 12684992677) (lf 48934106603593) (lf 139105000063164) (lf 15704342545)) (node (lf 1515577) (lf 123709890961617) (lf 3211559) (lf 16644751446)))) (node (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (lf 499757) (lf 1876069) (lf 3408183)) (node (lf 963870385950048390) (lf 7896134315035445444742) (lf 62129722662989) (lf 3359079)) (node (lf 127005338427555) (lf 132505178595529) (lf 132507124990128) (lf 15435874309)) (node (lf 1080961229026328720) (lf 778315) (lf 8658083965) (lf 12080283700))) (node (node (lf 1368199) (lf 1040447) (lf 61029942616163) (lf 3178821)) (node (lf 990895282853224596) (lf 114912455614661) (lf 132507057823917) (lf 3457393)) (node (lf 101716705222823) (lf 12544200349672429731860) (lf 1859763) (lf 12214919222)) (node (lf 11363464594523139899412) (lf 138553499295900) (lf 3416479) (lf 128655075131446))) (node (node (lf 1695879) (lf 11806492700915523780640) (lf 57731273498697) (lf 3342667)) (node (lf 15235063971) (lf 5167996997) (lf 140203907735783) (lf 3416479)) (node (lf 3288703013) (lf 122610110881943) (lf 17114816747) (lf 16912449543)) (node (lf 93696104703966975552176150) (lf 1144037465621446814) (lf 3326223) (lf 15301640276))) (node (node (lf 14161207443) (lf 125907571876035) (lf 9224444023324234498250) (lf 3440987)) (node (lf 125906229502117) (lf 14027448523) (lf 9372022478413690945710) (lf 1187845)) (node (lf 11879702695) (lf 5973401673) (lf 69826438225983) (lf 17046683665)) (node (lf 466999) (lf 1013431976714698912) (lf 3408169) (lf 126458870415456)))) (node (node (node (node (lf 565253) (lf 16644964464) (lf 565253) (lf 565253)) (lf 8389107757) (lf 13134568226422340206628) (lf 3522871)) (node (lf 5972959255) (lf 44535120453701) (lf 68726792429645) (lf 3506535)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 132506990543024) (lf 2031621)) (node (lf 434227) (lf 6510321741) (lf 70926889525345) (lf 126455917625396))) (node (node (lf 756683911430455428) (lf 140200551833759) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 14966579351) (lf 119310502109321) (lf 139104127590573) (lf 3359091)) (node (lf 792726454291169416) (lf 1761367) (lf 8523800663) (lf 1106004)) (node (lf 103916265447589) (lf 8523620447) (lf 3547567) (lf 13422461000))) (node (node (lf 927837191354318982) (lf 15235326147) (lf 57731273269289) (lf 3424597)) (node (lf 1351717) (lf 6241755205) (lf 140203907735727) (lf 3539325)) (node (lf 7315365933) (lf 122609976533143) (lf 1711438235534458940) (lf 12080021521)) (node (lf 105015777091751) (lf 106389051217826615441096736) (lf 3424537) (lf 2031700))) (node (node (lf 99516339626131) (lf 1630279) (lf 9224435015574619766954) (lf 3440993)) (node (lf 8412526040113556504708) (lf 13893198023) (lf 70926084202577) (lf 12080685108)) (node (lf 12819226795) (lf 6510288969) (lf 14093889002892771967038) (lf 11274977320)) (node (lf 3825639465) (lf 7181475939) (lf 3522857) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 16644866148) (lf 1204359) (lf 1204359)) (lf 136901614280873) (lf 15369789635) (lf 3375413)) (node (lf 1252047979033059334) (lf 127007083520195) (lf 62129722712141) (lf 3342691)) (node (lf 1324114369164140550) (lf 16040845519) (lf 111225898279995991998988336) (lf 688133)) (node (lf 8781505959783715651750) (lf 123159866687688) (lf 140204511707358) (lf 128654135607336))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 139100905971869) (lf 130307497435301) (lf 3375425)) (node (lf 10330573028833030733832) (lf 44535120437257) (lf 139104127639781) (lf 3457387)) (node (lf 89462576903014139050622984) (lf 696403) (lf 811059) (lf 1187847)) (node (lf 12282388643) (lf 68725987057749) (lf 3187075) (lf 139650057355316))) (node (node (lf 1417373) (lf 4228358177) (lf 131407143297191) (lf 3424585)) (node (lf 123705863954589) (lf 972891882211803272) (lf 62129856929895) (lf 3539315)) (node (lf 7181017131) (lf 103367511405016791359471638) (lf 2040024) (lf 15301927012)) (node (lf 828761849185206420) (lf 123710025162911) (lf 3244301) (lf 128656283091016))) (node (node (lf 663569) (lf 8338874188302428700867) (lf 1925227) (lf 3408215)) (node (lf 10773132750418941878276) (lf 15906480331) (lf 140203773452495) (lf 3473791)) (node (lf 11879686309) (lf 999917328870719638) (lf 139105067180221) (lf 15033171985)) (node (lf 855785096552530070) (lf 123710025212121) (lf 3195173) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 1414164371881738282) (lf 15504007331) (lf 3506485)) (node (lf 118209782210711) (lf 127007486173379) (lf 68726792478797) (lf 3457381)) (node (lf 127005338443943) (lf 62128917192777) (lf 132507192107185) (lf 15033475168)) (node (lf 7583703081) (lf 761939) (lf 1148555359906676926) (lf 139649252048936))) (node (node (lf 581639) (lf 138551150084252) (lf 1062975421309026468) (lf 3506497)) (node (lf 12684861589) (lf 99135754527523827993837576) (lf 139104127639725) (lf 3375473)) (node (lf 89464347826477860678582280) (lf 117661905731730) (lf 2056403) (lf 12080021511)) (node (lf 11363464596172608782372) (lf 139103322218653) (lf 3252619) (lf 123157516910646))) (node (node (lf 18119524358) (lf 11806492702015303909408) (lf 130857387475110) (lf 3162443)) (node (lf 11208532131) (lf 113263389532354) (lf 1648386740300103782) (lf 3219847)) (node (lf 128654404575394) (lf 119311441748167) (lf 16711876792) (lf 15704580202)) (node (lf 93694038668630720082395158) (lf 140202699579551) (lf 3211535) (lf 139651399532616))) (node (node (lf 10134659219) (lf 55531042086981) (lf 13355938164705535475754) (lf 3539287)) (node (lf 125905424130211) (lf 14832738501) (lf 8855513644349823500462) (lf 1105925)) (node (lf 15906218149) (lf 5973401685) (lf 139104999932092) (lf 16107044881)) (node (lf 3825655861) (lf 123709622460577) (lf 3227943) (lf 138552827412566)))) (node (node (node (node (lf 73733) (lf 131957099724906) (lf 73733) (lf 73733)) (lf 1024061) (lf 55531981545509) (lf 3424567)) (node (lf 2214780949) (lf 8486430125394151096454) (lf 62129722662957) (lf 3408231)) (node (lf 127005875298467) (lf 132506252353743) (lf 1085498367919390896) (lf 15436128358)) (node (lf 1080961228892078224) (lf 1558297154291384394) (lf 70927023743073) (lf 117659824472116))) (node (node (lf 1630343) (lf 8523341879) (lf 61029942616103) (lf 3227973)) (node (lf 12819112095) (lf 119310502125765) (lf 139104396091597) (lf 3482023)) (node (lf 101716705222821) (lf 12544182333624451366932) (lf 1728691) (lf 13422362631)) (node (lf 11363464596172608667668) (lf 138553297830044) (lf 3449251) (lf 131953610063926))) (node (node (lf 1433759) (lf 13356277955) (lf 57731273498665) (lf 3342673)) (node (lf 11476983971) (lf 7315497035) (lf 132507192058063) (lf 3441021)) (node (lf 4094042157) (lf 119311441649815) (lf 139654890217706) (lf 17046683655)) (node (lf 93696104730989123407757334) (lf 1843297) (lf 3227927) (lf 15435874388))) (node (node (lf 945853788350218387) (lf 125907840344261) (lf 9224444023324234498218) (lf 3318163)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 1974385) (lf 1089553)) (node (lf 12819243183) (lf 53332287332425) (lf 14093889002893308969054) (lf 98967321215016)) (node (lf 3825655849) (lf 1013431976446263456) (lf 3424553) (lf 128657893703776)))) (node (node (node (node (lf 1122437) (lf 138554572243056) (lf 1122437) (lf 1122437)) (lf 4094074925) (lf 13134550210374361710628) (lf 3359035)) (node (lf 10330428900450144256008) (lf 48933166964805) (lf 68726792429613) (lf 3539303)) (node (lf 8486322021408760414342) (lf 8855378520966094717072) (lf 974947) (lf 16912449541)) (node (lf 450611) (lf 8389402717) (lf 8658067569) (lf 128654940913716))) (node (node (lf 900799099506311300) (lf 105015575691422) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 3391859)) (node (lf 828755251310133384) (lf 52232641372183) (lf 8523800631) (lf 14362001415)) (node (lf 103916265447573) (lf 69825498701911) (lf 3383707) (lf 117661166649416))) (node (node (lf 1187857) (lf 13624729795) (lf 62129454227529) (lf 3473749)) (node (lf 29140078370853) (lf 7315628109) (lf 140203773485287) (lf 3359103)) (node (lf 90673421238059478307651620) (lf 999917878962176198) (lf 1711438235534327868) (lf 12214255633)) (node (lf 105015777091735) (lf 106390194929471084095537184) (lf 3473689) (lf 16912449620))) (node (node (lf 85771907383428) (lf 56630687899719) (lf 9224444022773874507946) (lf 3473761)) (node (lf 8412526040113757855876) (lf 14966972619) (lf 62129856716849) (lf 12214255621)) (node (lf 16040452267) (lf 123709622509769) (lf 14093884494345342271550) (lf 117659019165736)) (node (lf 466985) (lf 7181492323) (lf 3162411) (lf 139653010145376))))) (node (node (node (node (node (lf 1335431) (lf 138553766936676) (lf 1335431) (lf 1335431)) (lf 101717040857256) (lf 15369789603) (lf 3391797)) (node (lf 100615985488019) (lf 118211393167559) (lf 62129722712109) (lf 3375461)) (node (lf 100616656707747) (lf 1712209) (lf 111225898279995991730552880) (lf 1089620)) (node (lf 1450033) (lf 136354476007624) (lf 140204511707326) (lf 131952670539816))) (node (node (lf 73735) (lf 103915929829532) (lf 129757741859012) (lf 3408193)) (node (lf 10805813397) (lf 57729796874249) (lf 130307900350669) (lf 3309933)) (node (lf 89464347826477860678582308) (lf 712787) (lf 679987) (lf 1105937)) (node (lf 12282388627) (lf 68725987057741) (lf 3195139) (lf 109963377180726))) (node (node (lf 1679517) (lf 4228259873) (lf 130857387704518) (lf 3457353)) (node (lf 88521290514576) (lf 1663051) (lf 69826572574827) (lf 3252619)) (node (lf 163834346438699) (lf 103367511432038939215052822) (lf 2039992) (lf 15435874311)) (node (lf 846776247694688404) (lf 140202833862863) (lf 3293453) (lf 131954818023496))) (node (node (lf 1319057) (lf 1613893) (lf 59930565173323) (lf 3424599)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 140203773452463) (lf 3506559)) (node (lf 12685025453) (lf 1777753) (lf 139104127525053) (lf 15301640209)) (node (lf 828762948696850582) (lf 123710025179345) (lf 3227941) (lf 128657222615126)))) (node (node (node (node (lf 1597603) (lf 16644882534) (lf 1597603) (lf 1597603)) (lf 1548349) (lf 15772442787) (lf 3522869)) (node (lf 819742003734659206) (lf 127008023044291) (lf 68726792478765) (lf 3506533)) (node (lf 127005875314855) (lf 12396716473473078755344) (lf 132507057660081) (lf 15301640197)) (node (lf 132503030849705) (lf 761931) (lf 70927023841393) (lf 100067638165556))) (node (node (lf 1122439) (lf 1564735) (lf 129757741613220) (lf 3522881)) (node (lf 14832345237) (lf 99135754527527676485877768) (lf 139104396091621) (lf 3408241)) (node (lf 89464347826477860678565896) (lf 51132995624981) (lf 2056371) (lf 12080701492)) (node (lf 11363464596172608782356) (lf 138553499295948) (lf 3326211) (lf 125356540198966))) (node (node (lf 1302663) (lf 11806492702015303843872) (lf 1071983720075411622) (lf 3195211)) (node (lf 11476967587) (lf 128656686547147) (lf 132507192090855) (lf 3375485)) (node (lf 3020251173) (lf 119311441748119) (lf 17114833147) (lf 16107044871)) (node (lf 93696104730989123407855654) (lf 1144037465621446862) (lf 3244303) (lf 14362001492))) (node (node (lf 12013707411) (lf 11953940561512800755716) (lf 131407546245323) (lf 3359067)) (node (lf 125906229436579) (lf 15906480325) (lf 9372026984762365821102) (lf 1089543)) (node (lf 15906349229) (lf 53332287348809) (lf 139104060407996) (lf 2031633)) (node (lf 3825655861) (lf 1013431976714764496) (lf 3309863) (lf 139652339056726)))) (node (node (node (node (lf 172037) (lf 138554169589866) (lf 172037) (lf 172037)) (lf 4094074925) (lf 59930162274341) (lf 3473719)) (node (lf 1543675913) (lf 8486466157489704943750) (lf 68727060930637) (lf 3424615)) (node (lf 127005875364007) (lf 132506252353741) (lf 1085498367919390896) (lf 15704342533)) (node (lf 1466419) (lf 1810525) (lf 8658083953) (lf 123157382692916))) (node (node (lf 4899282953) (lf 8523341879) (lf 61029808136231) (lf 3342661)) (node (lf 14966595743) (lf 119311039013063) (lf 139104396091565) (lf 3506545)) (node (lf 101716705222793) (lf 12544200348022960848916) (lf 137454121795762) (lf 13422878792)) (node (lf 103916265447603) (lf 1826911) (lf 3482023) (lf 138550679928886))) (node (node (lf 1695903) (lf 13624713411) (lf 62129454243913) (lf 3375445)) (node (lf 12013854883) (lf 5436448837) (lf 132507192058031) (lf 3473789)) (node (lf 7315267629) (lf 122609976631447) (lf 2072701) (lf 17046757502)) (node (lf 93696104730988573316399126) (lf 53332555735073) (lf 3375385) (lf 15704342612))) (node (node (lf 1220629) (lf 918844288368394372) (lf 8781713157805590528170) (lf 3375457)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 62129856946257) (lf 11274616837)) (node (lf 16040468655) (lf 6510288981) (lf 14093889002893308969022) (lf 100066832859176)) (node (lf 3825639465) (lf 1859683) (lf 3457321) (lf 131956428636256)))) (node (node (node (node (lf 1220741) (lf 139654083887216) (lf 1220741) (lf 1220741)) (lf 8389107765) (lf 13134568224772871192612) (lf 3391803)) (node (lf 10330573028833030750228) (lf 57729259987013) (lf 110016382146554406048989228) (lf 3359083)) (node (lf 8486322024707362447494) (lf 8855446076609906966672) (lf 974931) (lf 17046683653)) (node (lf 12282405043) (lf 6241820749) (lf 8658067553) (lf 131953475846196))) (node (node (lf 368657) (lf 139650796011694) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 999903581619609750) (lf 936859236700815496) (lf 9298240007368015970476) (lf 3424627)) (node (lf 828759099802173576) (lf 103367511432038939215151174) (lf 7986798679) (lf 15033171975)) (node (lf 101716973625493) (lf 8523604055) (lf 3211529) (lf 123158724870216))) (node (node (lf 139273) (lf 14161600707) (lf 62129454227497) (lf 3490133)) (node (lf 55528357437477) (lf 14027432139) (lf 131407411994831) (lf 3383707)) (node (lf 11879686315) (lf 999917878962176150) (lf 14020102025498287898684) (lf 13422362641)) (node (lf 101717107859607) (lf 106390194929471084095471648) (lf 3490073) (lf 17046683732))) (node (node (lf 98966046916740) (lf 1468229558448218118) (lf 1941613) (lf 3490145)) (node (lf 1368103) (lf 16040714443) (lf 111225898279995991999184976) (lf 12214902838)) (node (lf 12819226791) (lf 136904298930391) (lf 140204578824415) (lf 123156577386536)) (node (lf 101717107974313) (lf 1594332549051351139) (lf 3195179) (lf 126459138850916))))) (node (node (node (node (node (lf 1597575) (lf 139653278580836) (lf 1597575) (lf 1597575)) (lf 516157) (lf 15772475619) (lf 3424565)) (node (lf 118208171532435) (lf 127007486189767) (lf 68726792478821) (lf 3391845)) (node (lf 127004935774371) (lf 53331750395977) (lf 111225898279994892218925104) (lf 14362001413)) (node (lf 3288703017) (lf 6376104019) (lf 140204511576254) (lf 16644374568))) (node (node (lf 188423) (lf 138551150149804) (lf 129757741858980) (lf 3440961)) (node (lf 12684894365) (lf 99135754527527676485877828) (lf 130307900350637) (lf 3342701)) (node (lf 89464347790445215167578120) (lf 14430134467) (lf 1666396739890462770) (lf 11274616839)) (node (lf 819754100241744018) (lf 68725718556749) (lf 3219847) (lf 12214501430))) (node (node (lf 1679533) (lf 11806195463340117327904) (lf 130857387704486) (lf 3490121)) (node (lf 123156108132496) (lf 7181279307) (lf 69826572574823) (lf 3449251)) (node (lf 95669055742114) (lf 103367511432038389123694614) (lf 16711876792) (lf 15436144742)) (node (lf 846777897163456660) (lf 140202833862815) (lf 3326221) (lf 16644636744))) (node (node (lf 1450129) (lf 46734412161093) (lf 59930565173291) (lf 3473751)) (node (lf 10773348927599370608644) (lf 14832771277) (lf 9372026984762366017742) (lf 3539327)) (node (lf 15906250925) (lf 53332287348821) (lf 139105000063196) (lf 15435874321)) (node (lf 855784546461073558) (lf 123710025179297) (lf 3309861) (lf 131955757547606)))) (node (node (node (node (lf 873787397950718084) (lf 138553901154406) (lf 873787397950718084) (lf 873787397950718084)) (lf 499765) (lf 8634112179769926238370) (lf 3359031)) (node (lf 963857191810515078) (lf 127008023109831) (lf 68727060930661) (lf 3539301)) (node (lf 100617059360931) (lf 123709085573321) (lf 132507124990160) (lf 15301910628)) (node (lf 797232803100295312) (lf 778323) (lf 70927023841377) (lf 109963242962996))) (node (node (lf 1237127) (lf 516151) (lf 1892455) (lf 3547567)) (node (lf 14832607389) (lf 99135754527527676485861384) (lf 132507057823949) (lf 3441009)) (node (lf 101716168335525) (lf 12544200349672429731908) (lf 1859795) (lf 12214255623)) (node (lf 11363446580124630417428) (lf 123160135041180) (lf 3350935) (lf 126456051843126))) (node (node (lf 1433735) (lf 11806492702015035408416) (lf 62129454243941) (lf 3244363)) (node (lf 12013838499) (lf 5436448843) (lf 140203907735787) (lf 3391869)) (node (lf 7315234859) (lf 122610110881991) (lf 16980599019) (lf 2031623)) (node (lf 93696104730989123407855638) (lf 1008928926440472734) (lf 3293455) (lf 15033172052))) (node (node (lf 14161191059) (lf 11953940565911115702276) (lf 131407546245291) (lf 3391835)) (node (lf 125906229469349) (lf 15906611405) (lf 9372026984762097385646) (lf 139269)) (node (lf 11879702699) (lf 6510288983) (lf 2089087) (lf 16912449553)) (node (lf 3825655849) (lf 1013431976714764448) (lf 3375401) (lf 125359358771296)))) (node (node (node (node (lf 303109) (lf 139653681234026) (lf 303109) (lf 303109)) (lf 8389107765) (lf 13134568226422340206660) (lf 3506487)) (node (lf 3825475607) (lf 1646665) (lf 68727060930605) (lf 3457383)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 132507124760752) (lf 16107044869)) (node (lf 3691421747) (lf 6510321749) (lf 8658083937) (lf 125356405981236))) (node (node (lf 79791760605864921497911300) (lf 140200551833775) (lf 108203214782563847118798918) (lf 3162439)) (node (lf 12819095703) (lf 119311039013061) (lf 139104127590605) (lf 3539313)) (node (lf 6789194545579406164104) (lf 12544200349672429617172) (lf 8523800679) (lf 688135)) (node (lf 101716973740197) (lf 6510338135) (lf 3514795) (lf 139650191573046))) (node (node (lf 1695919) (lf 14161584323) (lf 62129454243881) (lf 3391829)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 140203907735759) (lf 3506557)) (node (lf 4094009381) (lf 118211661586583) (lf 1711438235534458972) (lf 11274616849)) (node (lf 101717107957927) (lf 106390194929471084095537232) (lf 3408153) (lf 16107044948))) (node (node (lf 5704687637) (lf 1026932878448541828) (lf 9224444023324234301610) (lf 3408225)) (node (lf 8412526037914533249156) (lf 16040730831) (lf 62129856913489) (lf 12080021509)) (node (lf 11745452199) (lf 5973385289) (lf 14093889002893308837950) (lf 109962437656616)) (node (lf 466997) (lf 6913040483) (lf 3506473) (lf 16644833376)))) (node (node (node (node (lf 1351813) (lf 16913465468) (lf 1351813) (lf 1351813)) (lf 8389107757) (lf 13134568226422339960868) (lf 3440955)) (node (lf 10330573028832359645192) (lf 40136939708425) (lf 132507057873125) (lf 3391851)) (node (lf 8486322024707295297670) (lf 1728595) (lf 974899) (lf 17046741118)) (node (lf 12148170915) (lf 8389369941) (lf 8657969249) (lf 16644472884))) (node (node (lf 630801) (lf 139650796011678) (lf 108203214782563297027211302) (lf 3375433)) (node (lf 1318945) (lf 972888033719779464) (lf 9298226494919463764140) (lf 3473779)) (node (lf 828759099802157192) (lf 103366625961301253300994070) (lf 7986798647) (lf 15033491552)) (node (lf 846777897163571364) (lf 123710025162959) (lf 3178765) (lf 125357748158536))) (node (node (lf 270353) (lf 15235342531) (lf 57731139051561) (lf 3539285)) (node (lf 55528894308389) (lf 13758980293) (lf 140203773485263) (lf 3408255)) (node (lf 11611234469) (lf 972895731106496662) (lf 1711436585126035516) (lf 688145)) (node (lf 105015642742935) (lf 106390194929471083827036192) (lf 3522841) (lf 123159664394326))) (node (node (lf 1237015) (lf 1468229559387742214) (lf 62129722712165) (lf 3514795)) (node (lf 56628540153895) (lf 14966972615) (lf 111225898279995991999184944) (lf 13422362629)) (node (lf 16040452263) (lf 136903762043081) (lf 140204578824383) (lf 125355600674856)) (node (lf 136901614297269) (lf 15504023779) (lf 3309867) (lf 128658162139236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f643f483670fed 0x209e0868448904b 0x3a414c1070891 0x1b4a415c3270652) (w 0x172c02545b38b66 0x169436585ca905b 0x14f421b45cb8096 0x20c613487bc905f)) (q (w 0x1562419c28906b5 0x20de2478835843a 0x14ec41cc2350ae9 0x20f629888269077) (w 0x12ae25584a90091 0x16fa41fc6dd0c1d 0x402085a10d92 0x168c2d080009083))) (q (q (w 0x210e26184388b47 0x170602085a70b81 0x2422c5bb0ca9 0x19822d3c5a70b4a) (w 0x3fc0e64847908a 0x212e04081ce9093 0x2426c5b50d15 0x1acc34b45cb8b96)) (q (w 0x10e4427c6150d2f 0x1dc3ca4851839a 0x215626b858290a7 0x159a42bc4050a69) (w 0x1b742f7485985c6 0x217626187f090b7 0x217e10e85910ab1 0x1a72430c18100b1)))) (q (q (q (w 0x11fc235469d8dba 0xc0402c486387f2 0xc04430486589ca 0x109c176827490c3) (w 0x12c402448678852 0x21a6214842705da 0x149a42cc2e110b1 0xfdc20c486b8646)) (q (w 0x21be134841a90db 0x1a42438c2eb0091 0x85c0d548738dba 0xdf42a148758332) (w 0x21e6060870910ef 0x21ee0ce81ff03c9 0xcca43cc8790e0d 0x21e438c487d8646))) (q (q (w 0x8e411b805890f3 0x22062e6804a90ff 0x18ee2e686c50c75 0x1b82441c04b04fe) (w 0x221e33288858d8e 0x150a444c33d0af6 0x153c2b4488b86fe 0x16dc323488d8946)) (q (w 0x12a447c5f70c8f 0x16ac2e686ef0dd2 0x186a2d5c0830ba6 0x6640d745cd8b76) (w 0x17ae36285ea8c37 0x1c0c377c3250665 0x16dc32e8019002a 0xe6c2ad48918c16))))) (q (q (q (q (w 0x225636386ae9127 0x182244bc6dd0db5 0x80c2a44899909a 0x227636886569137) (w 0x197444fc67f0c15 0x196a451c1af1143 0xccc452c68b0d66 0x16de2db865c914f)) (q (w 0x136402c48a98666 0x16e430648ab8796 0x22be2608446915b 0x15da458c3c106b9) (w 0x16c434948b38772 0x22de1cb8336916b 0x180a45cc2030a89 0x66c0e648bb907e))) (q (q (w 0x6400a887c917b 0x216e42d86da90fb 0x111245fc8970c05 0x1b4436748c187fe) (w 0x230e26885848d9f 0x1ae2462c4b90091 0x149c463c6030dba 0x16d62da85f49193)) (q (w 0x156a2fac6090252 0x7fc0f148cb8426 0xef42bb48cd833a 0x23460ff8544919f) (w 0x2244468861b0ded 0x1bba448c017002a 0x1c62469c019002a 0x1bec04c80971122)))) (q (q (q (w 0x151a04bc8790102 0xe34234409983fe 0x1c2445b870290f3 0x5438c854306fa) (w 0x175c2d886570032 0x25c00a80130146 0x92a448c6fb03e2 0xd942a148b7841e)) (q (w 0x224446bc71911ab 0x1b7431148918e0e 0x132421f48d98c1e 0x177633f85dc91b7) (w 0x1a1a46ec4b50091 0x237e32086878da2 0x1894470c6d10c09 0x22440e485aa91c7))) (q (q (w 0x211436d45ab8dd2 0x23960be80589123 0x22ae2c288ab0b0d 0x6cc473c8e10bad) (w 0x5c00a80130146 0x23ae44b867491d3 0xa2422248ed8ae6 0x23c6271858291df)) (q (w 0x14e446748f38792 0xeec29c857691eb 0x23e6086844691ef 0x181400b8209035d) (w 0x1bdc47485d70b62 0x4c00a80a311a2 0x18160f485448b63 0x16c247dc3f70875)))))) (q (q (q (q (q (w 0x20437d88d70c0a 0x196204bc0970b56 0xedc19e45ab8b66 0x235e2d986068b63) (w 0x1c6246ec4b311b9 0x235c2ad4097812e 0x17ce36385f291fb 0x1222fcc5b90bf1)) (q (w 0xe6c1eb44af895e 0x195c368867691ff 0x24062f781288caf 0x1742481c30b07bd) (w 0x1222d7c04b0b5e 0x9ec21b45d18966 0x88c11085d0920b 0x241e43986848ba3))) (q (q (w 0x24262dd86db1165 0x15ca485c18b0259 0x1b7433048919122 0x199636386648cc3) (w 0x15da486c8870679 0xeec487c53b0466 0x244e26785829223 0x155c48ac8970d99)) (q (w 0x246607e81e4922f 0x111248dc1e90a8d 0x3f4223491d880e 0x5a4024491f87ea) (w 0x248e26884469243 0x1092492c3b707b5 0x134c222492788fa 0x191635986449253)))) (q (q (q (w 0x1112495c4d10889 0x15342c3492d850e 0x135c1888516925f 0x114422987768623) (w 0x1f0422f87809263 0x117c3c249319262 0xd405149338f8a 0xffc214493583f2)) (q (w 0x24ce4998800926f 0x24e63e5845f100d 0x24ee3f0844f0fc5 0x1dfa49ec4d50a2d) (w 0x1efa49fc46108b6 0x24cc49f877708ba 0xdfc1c087de9267 0x1ef41be87ba9283))) (q (q (w 0xdf43f049439282 0x135408b49458fde 0x3414684450892 0x25261758274928f) (w 0xbbc02483ab097d 0x24a614789289297 0x253617482e50849 0x89a4a7c10d0279)) (q (w 0x192a113c2290086 0x7e40d742298d92 0x192e28f807701be 0x192c4a8c8990831) (w 0x21024a9c51b01be 0x50c1c98955858e 0x105c452832e92af 0x6b24adc26912b3))))) (q (q (q (q (w 0x16dc198495d80ee 0x9ec19e495f8dae 0x258e13282bc92c3 0x105a4b2c8a7082d) (w 0x1dc198496784d2 0xfc24b5c32112d3 0x16fc020496d876a 0x1bc402d85ca8b7f)) (q (w 0x1dc377405b8e46 0x1bc60cb81ce8ddf 0x1692391c08103a1 0x169600085e90d96) (w 0x25be1a1829f013d 0x149a44ac8950bb1 0xedc1a049718336 0x25d6135884092e7))) (q (q (w 0x25de30786dd0ba9 0x141a4bcc4870ab1 0x13f24bdc59f0616 0x6740df497d8616) (w 0x16cc344497f83fe 0x26060cd81ce8b67 0x260e18585990a0d 0x732422c8450d71)) (q (w 0xeec2b94985845e 0x132421b49878a72 0x16e62dc862c9313 0x15a2316c54d0acd) (w 0x8c4459498b8a9a 0x240e06089029167 0x11324c6c1130891 0xe6c2ab498f8226)))) (q (q (q (w 0x264e19083309323 0x15ca488c5971221 0x19843014995898a 0x2666190832e932f) (w 0xcba4cdc5991321 0x62c27f499d84d2 0x265e4cb81ac933f 0x4aa4d0c0810681)) (q (w 0x15044d049a38316 0x198c36886ba934b 0x1aec3688610934f 0x19fc30b49a9839a) (w 0x51c23d49ab8cd2 0x6ac44c886e935b 0x1b1c34a49af81be 0x184e36386129363))) (q (q (w 0x26d60e689b38dc2 0x149c21c88b50d75 0xc2c1eb48b581fe 0x10e24dcc373136f) (w 0x1dc0d749bb81fe 0x26fe06083da937b 0xdfc2a449c186ea 0xa241bf82c09387)) (q (w 0x18ee31d804a938b 0x21b24e3c47d082d 0x17cc33c49c981be 0x273626085849397) (w 0x1a440e68439045a 0x6640d5460f8c1e 0x27460cb81aa939f 0x274e26183fb086d))))))) (q (q (q (q (q (q (w 0x156c4eac6cf0ced 0x8c42bb49d787b6 0x1b342dd86db13b3 0x276e36e86aa8b77) (w 0x198433a46db8db6 0x277e10b855a93bb 0x26944eec9dd07b5 0x23f40d549e18182)) (q (w 0x278e240855691fb 0xf6a33ec67f0cf9 0x130428a49e591d6 0x27a61fc841893cf) (w 0x27ae004800d0655 0x269411989ab039d 0x15ca4f6c08103e2 0x2436263827b121a))) (q (q (w 0x15d24f4c47f13d1 0x227c0d649ef8462 0x10a24f8c65d113f 0x1ac24f9c3ff01de) (w 0x15342c149f58d66 0x26de1b689b693ef 0x149c2b988850d79 0x27e64fa8628910b)) (q (w 0x3412f81a70a69 0x199a4fdc2930016 0xcf421b89fd8d2e 0x280626889f693ff) (w 0x280e1fb848f12cd 0xd8a502c19d0a69 0x281e005828d011a 0x73a30cc62f0c31)))) (q (q (q (w 0x190a504c6d30c26 0x1b1c2ec46438d8e 0x1a2636386888bb3 0x1962505c4db0b05) (w 0x16ac19746598d8e 0x62c2834a0d8aae 0x28462438556941f 0x732509c1971095)) (q (w 0x14f44ff4a15909e 0xcbc452841a93ff 0x1e4438285d0942f 0x17462a6862d0ad6) (w 0x286629389a70679 0x241e21b8907082d 0x149a50dc8990355 0x1b242e44a1d8332))) (q (q (w 0x25c44d389a48b93 0x202250fc541134f 0xd8a510c3f707f2 0x1c0c2e549fb93f6) (w 0x2722511c75f0e6e 0xcc250dc0df1436 0x18bc19183970cbe 0x183603b81ad0c1a)) (q (w 0x28961b2820d1286 0x1a2c359860912b9 0x28942288269082e 0x13442678a21041a) (w 0x15140f4854308fa 0xf2c2c3468b8c5a 0x28a602c8a278472 0x28ae18c82e70acd))))) (q (q (q (q (w 0x21ac20b884d0d7d 0x28be29f8a2d84d2 0x28843c087770ef2 0x1f4c4d787c09463) (w 0x28c43ba4a339436 0x28c40fa8a329463 0x7ac4d44a339442 0x14fc07f83fb10d6)) (q (w 0x1ffc3e887ad0efe 0x26a60cc8a330ffa 0x1dc05188e70359 0x1ca439c80350182) (w 0x1640cc87350e7e 0x7a40d48205046e 0x145c25983188e7f 0x8ec0b988e78a22))) (q (q (w 0xd941bf873f0402 0xf241e585450a86 0x15342c185850782 0x28aa39fc20d00b6) (w 0x1a2c3d74a2b8a12 0x28d651184d10f5a 0xe5c03b89f1065d 0x9a434587f10646)) (q (w 0x6b2345c4d1041a 0xfec43588c7918e 0x1ff43ff853f00ee 0x8345128a350d16) (w 0x288c1b284cf09a2 0x1a2c3a18a28946b 0xd941be8a25146a 0x288c2a2854303d2)))) (q (q (q (w 0x66419c862d095a 0x16c39f84d709b2 0x6a4112468b8a9a 0xeba512c68b015e) (w 0x2bc512804710ee 0x83c4d4468b8d16 0xdcc191899c9353 0x28a61078a32944b)) (q (w 0x26a611682371351 0x1ca439c89531459 0x6644a9c0590e6a 0xf2c1e489311442) (w 0x13644d485849467 0x24c411c8a289353 0x161c42a819912a6 0x288449889a91466))) (q (q (w 0x76408b49538a9a 0x112c205803102fa 0x16141a78545088a 0x16c4a984d11402) (w 0x12b4250847d0a9a 0x150c445868b1316 0x63426c851692a7 0x1cc42288a2e831b)) (q (w 0x28843a387350e72 0x28a6191832e9353 0x1dc463c8c71439 0x1e94191820f0a7e) (w 0x83c44f4a1d8f82 0x9a4197865d00ee 0x27ec18f8a23143a 0x1641e58587016e)))))) (q (q (q (q (q (w 0x26a451081a90a9a 0xf2442a465d8332 0x19724d4c54d113f 0xc640f48201031a) (w 0x262c1ca82ef0a8a 0x254c1b2837d0ad6 0x16c2a685430d16 0x262a32ec9a91116)) (q (w 0x197423e89538d16 0x133c39f898a8cbb 0xc4472473f8942 0xf2c1a7844b11cb) (w 0x134450085430b0a 0x28764d4805b0a9a 0x21ac29f887f0f59 0xcc432a86dd0d72))) (q (q (w 0xc8c1fd819900ee 0x12b43fe87ff0fa2 0xd942b5898b072a 0x16c2a685430d16) (w 0x287439f865d1352 0x26a402d854d1156 0x1d0c25689528d17 0x287439f865d0d16)) (q (w 0x3fc50a84368cbb 0x14fc1fd84590d17 0x1ff43df87ff0efe 0x24c4518473f8f5a) (w 0x1a2e29f868a8e87 0xd420b88df0555 0x1e9c3d2887f84d2 0x1f4c43f87c092a7)))) (q (q (q (w 0x24c43a189530d16 0x7a4101873f1442 0x130423e84ad0a8a 0x262c0da85448d17) (w 0x97c29a81950d16 0xd8c1b282790526 0x287444589fb06ba 0x244c11c89a9045a)) (q (w 0xf2c4fb80b70a9a 0x23741cb870a836b 0x17442a282050446 0x15341ca862d0ad6) (w 0x1bf40cd8a2e8d17 0x88c46e87130e02 0x174423e8545040a 0x28842a6862d0ad6))) (q (q (w 0x1ae44b845d19262 0x1f043d286dd0a7e 0x285c20c82690d0a 0xebc05681c501b2) (w 0x288423e85650966 0x1464110818e8acb 0x8142b286fd9316 0xc7c51589310a8a)) (q (w 0x244c2e8868b0a66 0x1641e589f70a9a 0x222c50e865d1352 0x3fc428456580b6) (w 0x1de40fd819b0a7e 0x24c42b287d30f4e 0x130443b8239045a 0xa4c1b0836513ee))))) (q (q (q (q (w 0x2dc44581b5064e 0xf2c4898a1d1442 0x15344d4805b00b2 0xcbc42289708acb) (w 0x1e44134853f072e 0x1e643c7878d0f2a 0x28842b285450406 0x153448982390cba)) (q (w 0xd841b2831f10ee 0x28740da83270526 0x16405b83cb1116 0x109a2b2c9a900b6) (w 0x1e5c41584ad01d6 0x14bc2a282030df2 0x36436e89008ba3 0xfec22c80d70c1e))) (q (q (w 0x66c29f80ff006a 0x1ffc3bf81491056 0x1c3c3d687fd0f7e 0x81437e84ad096a) (w 0x244c445854503d2 0x26a402d80590796 0x474299852f0a9a 0x47650e865d0ba2)) (q (w 0x4722e8c3fb10a1 0x21dc51581b50aca 0x1641e5823913ee 0x16c4d4888b0a9a) (w 0x6d635d8526823b 0x1596191837312b1 0x5cc2c183c111cd 0x16c2a6811d09b2)))) (q (q (q (w 0x153445589a91116 0x14d208ec9a900b6 0x12b4207886b032a 0x150c1a486fd0e72) (w 0x28ac0278007000a 0x16c4d485870782 0x10e434986d10d76 0x133c3a583fb01fe)) (q (w 0x1cd445c872908b2 0x21ec398853f1116 0xbc018865d0e5a 0x130450e811d0e8e) (w 0x2612207c54d0b0a 0x1a2e0f7860f8336 0x1cb443d823b081d 0xbc018804d009e))) (q (q (w 0x256a08ec65d023a 0x16744ef440f87ee 0x1aee17483188cbb 0x1be643380210851) (w 0x70c0df80ab00f5 0x1c061b389988dfb 0x130c22a848109f9 0x11c112470b8616)) (q (w 0xeac024470f808a 0x8c412447138752 0x1df43fa87fb0316 0x1b1c37085748e53) (w 0xdc41a146958d2a 0x102c4c6472d8102 0x8fc029823c8e63 0x11402184ba847b)))))))) (q (q (q (q (q (q (q (w 0x1cd608981e6847f 0x1cfe40885390fc5 0x1d0e3d485390f6d 0x1d0c29d85410fd9) (w 0x1d1e22e899e8e87 0x10e23a5c10d03c1 0x20ae1fb8537098e 0x12ba31bc6c90c6d)) (q (w 0x9cc21244af8962 0x211636786ac8963 0x1a42428c4ff0ab2 0xc1415d469193b6) (w 0x12043ea42bb84ca 0x21ae140835e90cf 0x74243fc4c90ae5 0x3e2455c44901fa))) (q (q (w 0x14944d248e7819a 0x18ce36286329203 0x13f24a9c3f70fa1 0x1acc33d4959924e) (w 0xba428b46b18d62 0x12042ac42e98a22 0x25c6290841692b7 0x171602086730b89)) (q (w 0x12a4c2c3c10b0d 0xb7c21245c98b92 0x1a7a4c5c4a508e2 0x1b1c303469f8da2) (w 0x3f413c84488c0f 0x1a8e35986a2931b 0x14624d4c2530891 0x145a4edc51105ee)))) (q (q (q (w 0x92a4fdc30305ea 0x64250ac0c103ee 0x1b242f0415d82ba 0xfdc00080e50b42) (w 0x3ce00f80f28b43 0x3d207bc01f01ed 0x7c07c40f5803e 0x9de010827681f3)) (q (w 0x47a08cc0310231 0xc408d411f8062 0x3ee00f80fa8237 0x9d20c8c0670321) (w 0xc408b42758042 0x2460178090822f 0x232047c02f011d 0xcc430408d805e))) (q (q (w 0xee016803a8bc3 0xe2064c0650191 0x194063402d805a 0x19603280c48073) (w 0x63a062c0670325 0x7403d40c780ce 0x7600e807c80f7 0xc7203ec0690635)) (q (w 0x1a418c418f80d2 0xa4e01982928327 0xa52148c0330521 0x844a442958066) (w 0xc662a889128043 0x572034c0690d75 0x57c473406780ce 0xde009803682bb))))) (q (q (q (q (w 0x20a2186c0630619 0x153442a431b8816 0x9be00c826e863b 0x9f2136c01904d9) (w 0xac13f427d8056 0x40e014810284ff 0x20a080c0290201 0x5c0724083804e)) (q (w 0x38e00b80e281cb 0x2192073c01701cd 0x114c4e446bb8066 0x1cd60d1873490ab) (w 0x236a415c44f1055 0x1504396486187f6 0x2196200898a8e5b 0x1682385c5990e15))) (q (q (w 0x1c50345a1802e 0x239e22a8a0291b7 0x251a489c0290b95 0x11442074947800e) (w 0x241e1fb8906881f 0x27b24a4c45f135d 0xfe4516498b8a82 0x16a62d48000935f)) (q (w 0x102000c5ad0001 0x171c02045ad8b86 0x12e2e7804a8083 0xff20adc60102b5) (w 0x1afc29343fd8d06 0x171e35c85268b87 0x149a2e7c6bd0a4d 0x1b0c29346018d82)))) (q (q (q (w 0x56e359815a8a4f 0x177a334c67f0cd1 0x1b7433645df8c5e 0x171e36e85c68c5f) (w 0x19ba30ec6d10c39 0x1b440da466d8da2 0x173e36385ce836b 0x178a2fdc6c90bf5)) (q (w 0x1b2c2fe45e38d96 0x1936365864c8bfb 0x17922e9c6c50ba5 0x1b142d445e58d8a) (w 0x12e339804a8b53 0x102000c6210001 0xbc00740418c42 0x146028800e805f))) (q (q (w 0x3a310c6eb001d 0xc400740238046 0xce019800e8063 0x3a026c04d001d) (w 0x1c94007404f809e 0x19ce3aa800e8cdf 0x162007c739001d 0x1402c40038006)) (q (w 0x1e0038058800b 0xde02e8025006d 0xb201dc01b0075 0x5bc033401b8036) (w 0x7e00f815c805b 0x8a02cc0110c41 0x1bcc33740238dda 0x57638f867280cf)))))) (q (q (q (q (q (w 0x2182007c705001d 0x163c4c346218a6e 0x19ce2cd88368cdf 0x251a33fc32711b5) (w 0x165c45946838812 0x1ae62298a1a8d67 0x1af61ee86b10a0d 0x92235fc0dd10d9)) (q (w 0x7bc07f81cd11b2 0x3ca360c19b045e 0x7ec12846c382be 0x14fc36046c58182) (w 0x11c40b0847a8d83 0x8bc0f7824882c3 0x7d406f81aa8d8f 0x5a407a46c98332))) (q (q (w 0x1e02365c1c30382 0x37c43a46d1889e 0x1b0e06686c28dbb 0x1bae01980310899) (w 0x123c36e88d70ab1 0x2240f14705842e 0x120424787fe8e3f 0x7ec0f887748e4b)) (q (w 0x1d5622e88028e73 0x111241bc85d0fe5 0x2e4047485d8812 0xf4402a83cc90c3) (w 0xf460cf8534879b 0x236e18580350559 0x1c9440984871001 0x251e1fc84168e4b)))) (q (q (q (w 0x201a4c3c487082d 0x11a24e4c817128e 0x121c40349ed8986 0x7ec1254a03902e) (w 0x281e3c187f30182 0x276448785370f5d 0x28761cd87f29437 0x28ae019802f06bd)) (q (w 0xbec23d8161028d 0x5fc06b42fb80ae 0xe6c3fd4a2f82f6 0x1ec424387ac9463) (w 0x28d618488409467 0x28de11782130491 0x28e617a82ff0581 0x28ee1e483cb000d))) (q (q (w 0x28f63fd83b70fd9 0x28f41dc83bd0fbd 0x1b2610786c8947b 0x8c436488bf0aed) (w 0x28fe10a8840917f 0x1c663a787190b95 0x136c3f14a418eda 0x136c3f94a438fca)) (q (w 0x290c1db8a458fe2 0x1f32523c3f707f2 0x1e4a524c7cf076e 0x29363ca8a4b876e) (w 0x193a527c3f70369 0xcba528c2c90b52 0x16fc1d08a5384d6 0x23844e782150b46))))) (q (q (q (q (w 0x1c1c52ac605113a 0x1fb252bc73b0ec2 0x431e4a59917e 0x296e015863d84fa) (w 0xe5c52ec89d12d5 0x18042db896a94bf 0x18f2530c3230332 0xfdc015832f04d2)) (q (w 0x273c1678a3e8c7b 0x197c31788ad0726 0xc8c530863d0caa 0x7e4031802b01be) (w 0xcf41a083d7012e 0xe5c52f86630cee 0xe545294a3f8646 0x8542d4856b0b5a))) (q (q (w 0x153c30289cf041a 0x23840da83f90fe6 0x1c2439e8199113a 0x22fc3fd4a538ec6) (w 0x296651e8a59147e 0x243c52fc1b50dbd 0xdac1ba87de94c3 0x1b7c4ec4a5994b2)) (q (w 0xcbc2098a5494c7 0xd9c531889d036a 0x1bd4393877b072e 0x29643be878b0eae) (w 0x104e0cc8a3d0646 0x295613685a30c61 0xe5c1b38a5d14c5 0x104c3f788070fc2)))) (q (q (q (w 0x296a209ca23147a 0x122435f4a5987ee 0x193c2d684530592 0x193e34385a914b6) (w 0x1bdc39587590b95 0x56a209c4130d7f 0x22b4325415b8912 0x1e2c1cb896b0cbe)) (q (w 0x1b22325c5390ff6 0x25a432f8a5d915a 0x192c3bd87df072e 0x14e43f0464b8a3a) (w 0x23543254a63900e 0x1f7429c87cc8c97 0x1e8c29c879294cb 0x104c5318a650c96))) (q (q (w 0x1a744ab846a8827 0x1064342864b8c5e 0x134440d845d08fe 0xfe451f853d101e) (w 0xe5c1db836701be 0x1e2440288150646 0x1d443b7871b0fd6 0x15443ed87f90f42)) (q (w 0x16242c384c10a9a 0x294a209ca410826 0x294e3fc877d01be 0xcf452983970c79) (w 0x196433285cf10fa 0x66419086e10dbe 0x1fec51f878a8c7b 0x193a31ec63d0aee))))))) (q (q (q (q (q (q (w 0xcf41c9826904d6 0x1964332866d065e 0x15dc1cb86e10dbe 0x1e5437b872b0eb2) (w 0xc8431e87a30ee6 0xa6452a426b86d6 0xcf41c983d705a2 0x1994336867d065e)) (q (w 0x1b8436f86e50cb2 0xe5c1b385770c7b 0x1c343a087ef100e 0x295a135c32104d6) (w 0x37c19186df06ea 0x1dec3c987df0aee 0x28f413587e10fda 0x1de445f879084d7))) (q (q (w 0x28f413587dd0fa2 0x1dcc0cc81b484d7 0x18c015864f14b2 0xcbc1eb82d104d2) (w 0x19b443e83970726 0x1fa4192833d0fb2 0x199433e87f71006 0x1b8436f86e50cb2)) (q (w 0x9ac41288210aee 0xfe4522426b947a 0x2974293464f87ee 0x664327c64f117f) (w 0x1fe43be879513ee 0x1d5c2e54a458642 0x1afc51f87270dea 0xfe45214a45948a)))) (q (q (q (w 0x25a432a85c707ee 0x27dc1918199072e 0x29143f587930fbe 0x1f4c26d87d49487) (w 0x1b22522c3f707f2 0x291445f4a538c06 0x1f6c192819913ee 0x290c3bc87cd0f22)) (q (w 0xa6416a8a54917f 0x26e452d4a43865e 0x1c343fe8a011002 0x29461fd8a50948b) (w 0x18bc1c982cf148a 0x1d043868a430caa 0x18c2522c39707ae 0xa6416a826d0b92))) (q (q (w 0x29142e38655065e 0x198c33b833d07ae 0x6641cb87650e82 0xa7427e4a578642) (w 0x20043ff846514b6 0x1c343fe8a0109b6 0x19ec4fa8a510982 0x1d043868a451486)) (q (w 0xa761cb832f05a2 0x280440089b914a9 0x1ff2522c7410e1a 0x198433a8a4514a2) (w 0xe4c168829d067a 0x227433681b5065e 0xe5c0cc832114ae 0x1fbc3cb87e113ee))))) (q (q (q (q (w 0x1f44402870d0e82 0x62c360429d917e 0xa7646a829c85a3 0x1fdc3cf8a3f0f0d) (w 0x22fe41287d90fd2 0x200a51fca4307ad 0x27da14ec29d117e 0x6643fc877d0c9e)) (q (w 0x25a2327c321076e 0xe5c52385c70caa 0x1fac3ef89f70646 0x29340cc88d50c9e) (w 0x1fbc1db87e08c9f 0x1fdc1db87e8917f 0x292445f864f1487 0x104c116826b053a))) (q (q (w 0x18c02f83de84d7 0x9f631d827c853b 0x2102209c30b0559 0x50c0ad463b859e) (w 0x56e06e8211030e 0x1092135c3cd04d5 0x12142e0464f87fe 0x29162568424917f)) (q (w 0x2212523c3010521 0x73a442c3fb0992 0x7d41244a51846a 0x9ec4ff4a578316) (w 0x1d4c38e85ca94b3 0x16e43734a5d8ee2 0x29a647b8a1514cf 0x15ca535c3970661)))) (q (q (q (w 0x32c37c4a6d910e 0x150a537c117001a 0x25c52d4a718706 0x29ce192833d0682) (w 0x29cc33486e513b1 0x29ce51e8a71052e 0xbac53ac0af075d 0x128c2b38569084a)) (q (w 0x281a53bc4010a9e 0x8c410788f714ce 0x28f41928a73110a 0x24da442c19914ee) (w 0x16fa503c26501b2 0x6b42d1839d042a 0x196430380771326 0x15140f489d90dc2))) (q (q (w 0x1f3c39e87090ec6 0x23540cc8a3d110a 0xd0404983da842b 0x199433e85a38662) (w 0x276437086e50cb2 0x1e541908367072e 0x85651e82150f22 0x221626388ed1371)) (q (w 0x2764370865912d1 0xc8c1cb854306ca 0x8543e687930fbe 0x296c19e4215947a) (w 0x264c32a866111db 0x150c1c18077052e 0x1fec1cb83670e3a 0x296e3f687dd0642)))))) (q (q (q (q (q (w 0x198c33b86550b45 0x296c1fd81b50b8e 0xc840cc8a77102e 0x1f743d18367072e) (w 0x28f410a87fb0fda 0x1f641cb8a3e842b 0xcf41a0802b012e 0x1b9432c86650cfa)) (q (w 0xf5a2d1c3250dc2 0x168c4ec4a3f8cfa 0x85441287f70822 0x208410a87e9147a) (w 0xc8431e4215842a 0xe5c4ec85a386ce 0x1d4438d87eb1046 0x104410a87db0ff2))) (q (q (w 0x6ba10aca3d04d6 0x16fa135c015002e 0x1f0a114c2c90452 0x1b1231ec8130616) (w 0x40c09547e98316 0x20960c582488207 0x3ca52dc94d0325 0x29ce214842502d6)) (q (w 0xc1c1eb4a7984ca 0xa6c14c83d694f7 0x1d9c3a288408533 0xc2c26284fc8537) (w 0x29fe1ba896894fb 0x2a06185837907ad 0x2a0e2a1837f0f71 0x2852542c3971339)))) (q (q (q (w 0x2a261188a87841e 0xd9414e87370b95 0x9ac372867d0a86 0x2a2e37086070332) (w 0xc8c546c39714fd 0x1b8432c8a8b151f 0x2a2e52083b90c0a 0x228e03b88a314fd)) (q (w 0x2102548c0df03f2 0x2a2c4594a9381b6 0x2a460cc8a909517 0x19dc1c9863b07ad) (w 0x36c32a889d0c5e 0x6641ba88a314fe 0xd8a31dc3970646 0x10a437c832704a6))) (q (q (w 0x1f2c01a809f00fe 0x177c1fa854306fe 0x195432f83b50b8e 0x228c53f863b01b2) (w 0x201c1ba81f900ee 0x1d4c38e81991522 0xe5c191878b0ee2 0x85454588210fba)) (q (w 0x7e40cc89bc8c77 0x1284394482181be 0x153c2b58567041a 0x1dc46a83308e53) (w 0xfe43f98729072a 0x23842e385b70c4a 0x66441086030c16 0x6b2410c77d03f2))))) (q (q (q (q (w 0x1eaa545c199041e 0x15d441d822d03ce 0x131406580cf00fe 0xd43fa80f3013e) (w 0x10944a184ad02d6 0x1ca43f985430852 0xccc1988265072a 0x16dc2ee862507ea)) (q (w 0x182c47088970b8e 0x1dc46a8a8b0c06 0xce40fc88210fde 0x1fe43fd8199042a) (w 0x18ec3e783230efa 0x8562668444819f 0x33e31d80cf0fed 0x1afa31dc2690f1d))) (q (q (w 0x12ac2b440cf819e 0x208606f841e8e53 0x2a2e248830909f9 0xaba548c3ff084d) (w 0xc0184a95806a 0xc841a04a97800e 0x2a6e47181ac9533 0xb0a54ec077142a)) (q (w 0x9a419b4a9f86fe 0x2a8e1fc87e49543 0x2a9640084c50ffd 0x21ba553c2650855) (w 0x9a422f832f0a42 0x174030812c9553 0x44c1478a969557 0x2abe4f88992955b)))) (q (q (q (w 0x1fb2558c22f0f6d 0x83c54e4ab38642 0x2ad60698146953b 0xffc460828d0df1) (w 0x2ae62008426956f 0x2aa449a83d5055d 0x1dc1ba803504d2 0x16dc3048645109a)) (q (w 0x1fca1eac60b0bba 0x2a62554c7f5098a 0x8342b54abb8776 0x13143ce4abd872a) (w 0x131c3cc4abf8f36 0xfe43cd4ac18f3a 0x1c2439e85ca9587 0x1a5c2e14ac58ec6))) (q (q (w 0x66410b895c958f 0xe8c4ef86d30c0e 0x182c2ee809e9593 0x4c04b809e9597) (w 0xe9453d4acd802a 0x1b5c33e83da874b 0x104390800094f7 0x194616486510e43)) (q (w 0xe6c4ef89090d99 0xe6c4ef49098462 0x242648480ce959f 0x2b12568c2db1081) (w 0xc8c53f49099212 0x1fec0fc8ac895a7 0x33c484878b0fba 0x2426060824a819f))))))))) (q (q (q (q (q (q (q (q (w 0xb740c94ac98426 0x2b5e1188ac895ab 0x82a528c19b14a1 0x53e10c8559029e) (w 0x2a72067c0cf0d7d 0x17f40a24ad98332 0x9420987328bfb 0x9fc15644138056)) (q (w 0x18743124adb806a 0x43e08781e095bb 0x2b7e1ef82d707b5 0x2b8618584611529) (w 0x2b8e21586c308f1 0x295a572c49f0849 0x2b9e1188a57841e 0xcf2574c37f1065))) (q (q (w 0x7dc56c4aeb8642 0x2bb6330863e95b3 0x172a51ac0631469 0x2bbe3a687170ed6) (w 0x2572578c8d70359 0x235c4ef4af383f2 0x2bd6185877691af 0x277a57bc6cf0c21)) (q (w 0x181c0d64af9873e 0x2be63678af895f7 0x1a02553c0d9154d 0x124c4204afd8b72) (w 0x210257fc5070922 0x27541f04b01860e 0x242611889089607 0x93a582c0ff1179)))) (q (q (q (w 0x155a583c1fb0182 0x24c4c94b0993aa 0x24e33286591532 0x2c2e10c84970ab1) (w 0x18ce13786330b59 0x43a1d2c3a51081 0xde456d410f8346 0x20ce1bd883295b7)) (q (w 0x2092586c0770665 0x299c2bb4b0f841e 0x23ba588c231161e 0x11fc20b4b1387fe) (w 0x2c5e1ce8840962b 0xfec0da4b198726 0xac01383429637 0x1ca62a78728963b))) (q (q (w 0x1f5a58fc3f90b8d 0x37c3b24b2180ee 0x12dc4624b239556 0x18c0308504896f) (w 0x2c9603b8934918b 0x2a5a593c84d0b85 0x150a594c3c3077e 0x1d142e54b2b8702)) (q (w 0x1d6c2e54b2d8ece 0xcca597c72f0df6 0x37c4f44b319142 0x181c59081ac93d3) (w 0x83c0fa85770dc2 0x2c42590c1990462 0x27a2588cb2103ea 0x1d442e549e988ba))))) (q (q (q (q (w 0x892590c71b0ede 0x8c45874b3382da 0x2c3c4718af2961f 0xef43e6820f03ea) (w 0x664577854306fa 0x2bce52080cf1622 0x1de4587c1f712b9 0x83c2bb86e10c0e)) (q (w 0x1dea588c1990462 0x6644ae4b35877a 0x6242fe495d841e 0x15d4124882d098a) (w 0x173444b86250416 0x1de44ae860311c2 0x664118820f1236 0x18022fec7270eae))) (q (q (w 0xdf459a495d8b6e 0x2bcc3c28b110bfa 0x21022fec0cf1482 0x19aa579c7410eca) (w 0x9aa588c0a10bbe 0x5400980971596 0x2b2e1de87cc8027 0x1f8259ac14d0289)) (q (w 0xabc3ae4b37877a 0x26ba59cc06300ba 0x1b4c4ef4b3b88be 0x2cfe2668446967b) (w 0x2d060028007005d 0x4ea421c3fb1085 0xcc25a1c10d0402 0x2d1e0d68b459142)))) (q (q (q (w 0x7825a4c217073e 0x101c10a4b4b83fe 0x2c9e5938416842b 0x181c20c85230355) (w 0x84c2ac4b4d8d12 0x2d462cd848f169f 0x2d425a9c6870d59 0x282442f4b518d9e)) (q (w 0x2d32504c233032e 0x2d5610e81f501be 0xb425abc0ef084d 0x6d43084b598426) (w 0x2d76129829496b7 0xdac03b89f10665 0xdac58649f18642 0x6d43314b5f8642))) (q (q (w 0x24825b1c34316c3 0x15a42b38427015e 0x88411188709243 0x122438c5690ace) (w 0x74a5b2c2210446 0x186409580a1048a 0x199c33585b50bbe 0x9ec22c80350e5a)) (q (w 0x91607f80810a7a 0x14f41a189fd0875 0x11402184be96cf 0x129c252804896d3) (w 0x20be261882e96d7 0x26da4b0c53d12c1 0xeec4ec4b6d8b3e 0x2cc2c34b6f8b2e)))))) (q (q (q (q (q (w 0x2dc6064806507ce 0x29fa5b9cafd0495 0xd9c19089a5108e 0x2dd62e386cc908f) (w 0x11225bbc303079d 0xf6a0ebc53103ae 0x3044b58b798cae 0x15044254b7b86ce)) (q (w 0x1bb400885ca96fb 0xdac4c540118de6 0x1dc4cb89a48ddb 0x20ba379c32106d6) (w 0x1cb2417c27b07f6 0x62c36349978cd2 0xe5405f83f096ff 0x4925c0c305076a))) (q (q (w 0x148459841258316 0x2cc6134886f035e 0x4ec09f81710321 0x37c1ea81ae9707) (w 0x61418289e687ab 0x4ac157843908fa 0x16d43228697082e 0x22f430886150d0e)) (q (w 0x279e1fb80ff0a7e 0x2e1622484d5022d 0xf1418e4b87888a 0x2db61db8b6c9713) (w 0xb5e16a82d71331 0x22d24dbc3b7136d 0x2d2245ac4c307f6 0x9ec3964b4980ee)))) (q (q (q (w 0x2d261918b489717 0x265e13c89970c2d 0x6b25c6c61903a1 0xe9c2ab4b8f9176) (w 0x37c22f8b309723 0x27c4bb81d09663 0xf5603b83d49727 0x2aba550c3771541)) (q (w 0x25ba5cac07706d6 0x180c30586610bba 0xdac03b89f1035a 0x1b4c32e496f8642) (w 0xe8c0d68607172f 0x18025ccc21d00ee 0x13142ba4b9b87f6 0x7ac11788b6973b))) (q (q (w 0x8742c88248916f 0x189436789de973f 0x2e8e0a882489743 0x4025d2c21b0356) (w 0x36c0d545a58b4a 0xc2c2824ba78436 0x24425d5c18b1753 0xe7c1984bad8dc2)) (q (w 0xe7c2ad4baf8646 0xc8c1b589a49763 0x25b605f896c9767 0x2a540508b811531) (w 0x19142ee86691332 0x184430a8617113a 0x26ac1a14b81806a 0x2ede3678624976b))))) (q (q (q (q (w 0x8744284bb98ab2 0x225c4f74bbb8316 0x2efe0be8118977b 0x6425e0c537019d) (w 0x110c1b14bc382e6 0x2f1e1908342978b 0x21ba55dc5391575 0xc944b94bc987f2)) (q (w 0x2f2e4ea89de92e7 0x149453f4bcd87b6 0x86c51a4bcf9732 0x2f3e1d18bce8437) (w 0x27259ec6591679 0xef41a04bd18182 0x246603f891897a7 0x37c598852310dd))) (q (q (w 0x2cc61928bd290df 0x1ae610781990d71 0x21ba5e9c3250b61 0x21be22f8269114e) (w 0x1612453c50907e1 0x235c43a4bd589b6 0x186e456861a91af 0x21ba5ebc2010a95)) (q (w 0x20404e486f80ee 0x2f6e06e884097b3 0x25b61a0896d0139 0x172a2b0c21d0ac1) (w 0x8e011806700b2 0x16631489f512f5 0x7040e2820301e9 0x57e0af814680cf)))) (q (q (q (w 0x642436c48f10d9 0xb7c1654bdd82ca 0x2f861de857297bf 0x28c2d385bd006d) (w 0x12aa01bc0770182 0x4402444ab8022 0x16f600888688093 0x252a434c01111b9)) (q (w 0x4437e48dd8022 0x1c4e00887128dfb 0x1baa257c011095d 0x4401946eb8022) (w 0x252e0088a2a8067 0x142018c0110061 0x4401740518022 0x136008804c805f))) (q (q (w 0x2a5a027c011009d 0x445564a2b8022 0x24860088920952f 0x2daa394c0110e51) (w 0x4425b4aad8022 0x2d060088b40896f 0x2d92594c0111651 0x444384b658022)) (q (w 0x21c60c488408023 0x2dae0e1806f0df9 0x2c163f1853f1609 0x1b060c5859f0d81) (w 0x27fc5f1c4c30f35 0x1e743c9845504f6 0x1bc00e4be58f1e 0x65c0f581cc803b))))))) (q (q (q (q (q (q (w 0x2186038886080df 0x1a9e02086a70939 0x111414181130065 0x5c20f4be7888e) (w 0x42c223441f8032 0x12ac111856a97d3 0x2bc02444ab8a9e 0x11fc4b34beb85de)) (q (w 0x2fb61b88a5892cf 0x25aa428c59b10a1 0x80c00d496b86d6 0x155c24a85be97df) (w 0x1aa62d786a897e3 0x6fc055816d0091 0x2b7410540ab8386 0x1b1e117819b0d8e))) (q (q (w 0x78a56ec59b146d 0x9225dfc1e5177e 0x11a25f9c6e70b72 0x15445ea4bf588fe) (w 0x2fde100854497ab 0x117c06f89510d91 0xb045ae82c292a3 0x106c29181ae97f3)) (q (w 0x106e13c8214835f 0x233e1928a5f119d 0x297e0da86111095 0x105c42686d50aad) (w 0x1ab436789e297f7 0x155a385c70b0746 0x116c4b34bfd873e 0x2ffe12c827692cf)))) (q (q (q (w 0x2792600c3a313c5 0x30164878c038182 0x2962603cbb70495 0x12045064a598642) (w 0x2fee2478bfa9813 0xa4a605c4870831 0x1ac37e425f84be 0xfec5f64c0d8386)) (q (w 0x8cc4254bed88aa 0x249e13289269097 0x1b3c1978c0f8aae 0x304637086df0cb2) (w 0x242e01a81fb1215 0x1dc0d94c1388c2 0x305e03f88cc982b 0x30661d38267065d))) (q (q (w 0x159a5d6c6651759 0xee44874c1b8942 0x1a5421c4c1d8b2e 0x8cc1fb845301fe) (w 0x32c07a46958a76 0x2aee1b38aba983f 0x2f3a5a5c19d1695 0x10544bd4bcf83ee)) (q (w 0x190c4fa812d152a 0xf7c33c867b0be6 0x7ec060818b0616 0x155a20ac45f006a) (w 0x6643004c218746 0x30961b789729847 0x2fea265c6a90995 0x742354c2690746))))) (q (q (q (q (w 0x25c41974bfb832e 0x2406586fc92e3 0xa5612e8294984f 0x7824c0c22f1301) (w 0x1a1c4b84c29820a 0x2e3434d4971913a 0x30ae07e88ae971b 0x2dfa616c0d5022d)) (q (w 0x7b40d64c2f8426 0x27ac29a4c3180ee 0x30d62c785569867 0x19ba53ec46114f9) (w 0x66c0e8466f9822 0x30340048bbe986f 0x26f261cc19d0dfa 0xb2a2fac0350bea))) (q (q (w 0x32c2244c3b84c2 0xd40fd812c987b 0x31061a58542987f 0x9d247fc3b911fd) (w 0x7ac4e849a99352 0x28448c812893a3 0x1bf248cc5d90be6 0x1c02621c00901da)) (q (w 0x8b42ba47018746 0x311e2ef865e988b 0x2392515c0051455 0x1437548e580b6) (w 0x1bae02d8003000e 0xdac5a4492d925a 0x3340af4c4983ee 0x57e0bb8ab4819b)))) (q (q (q (w 0x20b255ac59113bd 0x14e45984c4b8056 0x2fa626a8be89663 0x20ba4b3c3f912cd) (w 0xfec4c4482f88aa 0xbee18182fa9313 0x2e9a544c5971511 0x7dc5cc4ba783ea)) (q (w 0x1ae60fa86b89733 0x2fd2509c5411425 0x166c6174bf587f2 0xa6e388829a985f) (w 0x2b2255bcb13156d 0x167456b4ac98b3a 0x24262cb890895af 0x2822379c1ed0de5))) (q (q (w 0x6645a44a0983d6 0x212e29c884a9693 0x33a5f6c4c317d9 0x6a42fe4c4d8ade) (w 0x24e1b58092989f 0x172a5b7c53916dd 0x7bc1224c518056 0x2eee2cd8bba848b)) (q (w 0xf525edc01717b5 0x116c35443d588be 0x17f62b785fc8d53 0x2c6245ac53f1169) (w 0x1141d84b198646 0x15c27443ad875a 0x69438f43b189ce 0x13a629b898889cf)))))) (q (q (q (q (q (w 0x284a38fc44f10d9 0x65c379486d83da 0x262629d8a088de7 0x3132425c1f11095) (w 0x15bc6274a098352 0x9161b882449427 0x1aa21eac1f907a9 0x4842fe46a98b32)) (q (w 0x22d622b88b48bfb 0x5fc515c05b1455 0x313e06f88a2989b 0x9da629c0b70bc1) (w 0x9de15f82c105ca 0x25b25c7cb8f16f9 0x17743348331072a 0x2df43088617113a))) (q (q (w 0x20403b836b03da 0x13aa4b6c1970642 0x13842c24c558302 0x316626f858298af) (w 0x8dc62b4c5b8792 0x1dc0fb8bd098af 0x3045bc8a7e97a3 0x2b1c4e94c5d86ea)) (q (w 0xbc416e818e98bf 0xe6c1cf87ce98c3 0x1e745f1879898c7 0x16c0018b4097c7) (w 0x114422787c49683 0x7c41178ac8889f 0x160a633c78d18cb 0x31a602d858718a6)))) (q (q (q (w 0x155a635c0b70475 0xc8c3c84b7596ea 0xd9c1db83d698db 0x31c60cd878c98df) (w 0x31ce1908369081d 0x9a413d8451120d 0x261e1fc8986920f 0x2d3a34ac4c90d29)) (q (w 0x53451a4c758b76 0x121c1fc841909fa 0x218c4fa86d30d12 0xe8c50886d50d46) (w 0x1b7c2bd48638b32 0x4542234a11836a 0x2ef65de86cc98ef 0x4ea63cc37d06b5))) (q (q (w 0x25c433b4c7b820e 0x155c48a890e98fb 0x16c09a801a922b 0x96e12d82ca826b) (w 0x16fa63fc0870099 0x62412445fb8bf6 0x13243cd4c81843e 0x29605280649907)) (q (w 0x79a517c0eb145d 0xbe412d4c858112 0x20bc4fe834484b7 0xd1613d83710a7a) (w 0x27f607f84590875 0x12ae02d84ab0acd 0x1034643c179028d 0x51a206c47108ee))))) (q (q (q (q (w 0x322623c847102f6 0x16c00180070045 0x22c61be88b09917 0x111a646c17f022d) (w 0x16c0f2844918a6 0x30862c78c2098a7 0x323e02d801b0579 0x2b5c648cbb7169d)) (q (w 0x5b40b581c69927 0x3256194808c838f 0x325e3d580ff0fe1 0x2aa64cc2331039) (w 0x3bc5ab842905da 0x31340f340ab80b6 0xed42c342ed8b0a 0x302e1fc8c0a9937))) (q (q (w 0x327619283b712c1 0x1c00280330895 0x327e02d8a2b0006 0x122650c2870895) (w 0x16c2f0404980b6 0xee02d803a8bc3 0x16f200dc05b0035 0x16c35d45bd80b6)) (q (w 0x21a602d88688d77 0x1c4a46ec05b11b9 0x16c257471380b6 0x28ee02d8a3a895f) (w 0xa003c05b000d 0x16c002400380b6 0x2a5e02d8a96800b 0x1ca2490c05b1241)))) (q (q (q (w 0x16c556472980b6 0x12de02d84b6955b 0x2d92594c05b1651 0x16c0084b6580b6) (w 0x2fbe02d8bee8023 0x2e8a02dc05b17d5 0x13942c2415782ae 0x2fae1e7858a9747)) (q (w 0x291e2238a470891 0x328e4848a671839 0x159c652c4b316c9 0x62c5834ca78ad6) (w 0x96c069847a9953 0x32ae25288c1088e 0x1b72654c59f1951 0x2b3a36ec9e91132))) (q (q (w 0x55456848998b3a 0x1b4c5cf885f13be 0x7920aac5910c4e 0x10cc0804acf821a) (w 0x2b4614283608867 0x28ee51d832706c5 0x2e7e27184e51681 0x32b608a823703c1)) (q (w 0x3d2657c2f30521 0x32c637e807b0086 0x32ce2058409005d 0x32d62a884df0b15) (w 0x4f409d81630321 0x32e618682ae996f 0x2b2431286cf1125 0x2a5c1b148938426)))))))) (q (q (q (q (q (q (q (w 0x7f45674a97822a 0xc0194acf833a 0x214265dc28d051e 0x7f43a548518316) (w 0x12bc2894cbd833a 0xd8c194804c997f 0x14c39a84431476 0x28ee1e5808b0472)) (q (w 0xab40c283050a2d 0x33062da86450256 0x145c2878167018d 0xca4193815c9987) (w 0x224194836282bb 0x55c0c3812c998b 0x61e1628392825b 0x209a659c0891965))) (q (q (w 0x874125482787fe 0x2e7e0458b9e998f 0x3282664c28d0065 0x2140f34ca189c6) (w 0xa0c41e4ccb8472 0x8dc11c8006907b 0x333e26c8584999b 0x68c0264cd18a9a)) (q (w 0xc08a8c8499a7 0x28ec54b4115834a 0x28ee2c48b9f03ce 0x8a5cfc0df0831) (w 0x2e7a66ac1a50346 0xffc4964b9f8a36 0x33661e48a2a99af 0x33624cec51d1339)))) (q (q (q (w 0x5f408b4cd98796 0x33761ff844699b7 0x1be266fc5510b15 0x21c1b14ce181d6) (w 0xe7c6044ce38652 0x337e26d8cde99cb 0x15a2074c0e918f5 0x317a63dc221096a)) (q (w 0xbfc12f4c5f87f6 0x14bc1ff835f06ba 0x11dc294847484bf 0x11de294892a88eb) (w 0x2c9a495c39f101d 0x33a623f8ce787f2 0xadc675c2e504e9 0x1ea429e87ae99db))) (q (q (w 0x150429f87e299df 0xdd43e64cef99de 0xdbc3e74cf18fbe 0x1cfa678ccf106d6) (w 0x164440e4cf38a7a 0x1f741b387ec99eb 0xfec3fe4cf78ff6 0x1cfa510ca210ffe)) (q (w 0x9ec3e2473f8a6e 0x102c29a4cf99016 0x1fac1dd87f899f7 0x13243fe4cfd9046) (w 0x1cfc3f64cff8ffe 0x325c3be473f99e6 0x1f541fd87d2992f 0x1f5c19087e699e7))))) (q (q (q (q (w 0x1e7456c87f49a03 0x1fc454387989a07 0x10e61fd84389a0b 0x1e4c3cd882f0f1d) (w 0x8dc0024d078f32 0x14ec3d74d098472 0x5e42394d0b8a6e 0x11fc40d4d0d8302)) (q (w 0x1c963928805102a 0xd12687c34f0521 0x14fc40843458102 0x1e5a688cd0b0f6e) (w 0x165440d4d13843a 0x11c1154d159046 0xf543f84d17808a 0x1e043fe87c10f32))) (q (q (w 0x346628f85370fa6 0x201440a8b151035 0x206c2cf87f8962b 0x210e07f88429a37) (w 0x1fd268ec32113fd 0xa4268fc59b0b3a 0x320c3cc4d2184a6 0x237e46f8a949907)) (q (w 0x8ea691c19d0385 0x14dc4074d2580ae 0xd143eb4d279046 0x1f343d387b90fa6) (w 0x120440e43458faa 0x1e40394d29902e 0x34b650987929a57 0x1dea67ac59b19e9)))) (q (q (q (w 0x9d2582c7a9160a 0x1e8a697c2df04aa 0x284c3d04abf957e 0x1f5a699c8231a63) (w 0x156c1d187d512b6 0x34de0cd8b269a6b 0x203c40d86c10f11 0x1fe2360c7f90f6a)) (q (w 0x1f6a69cc5910b2e 0x166c40c4d3b8426 0x167c3e74d3d903e 0x6042c14d3f8fae) (w 0x203c417881a9a83 0x350e40a87c90fd6 0x7120fec1fd1a45 0x1e6a691c0ad015e))) (q (q (w 0x35164ef879d13c6 0x351e3ee8a130f21 0x252a67accf51a29 0x1faa68ac19f0342) (w 0x1e8a6a4c7db0642 0x352e3fd87dd18ba 0x35363fd859f1039 0x35342cb85950fe9)) (q (w 0x353e46c8ca89a9b 0x1eca5ddc4c31775 0x1fda6a8c7b10902 0x21b43da4d538b3a) (w 0x207a6aac7eb0f42 0x2a8c3f04d539aa6 0x202c26488129547 0x131c26288089aaf)))))) (q (q (q (q (q (w 0x319c3ca4d579aae 0x1fdc1ba87d898cf 0x8d611a87a69ab3 0x1f943f9823111ed) (w 0x14cc43081e69ab7 0x31c60cc8c709abb 0x334a6afc22f0f69 0x14c2774cd3834a)) (q (w 0x1f6c37787a09ac3 0x5ec23c46ef8fd6 0xe8c3f84d6388e2 0x359e035802e9acb) (w 0x1e9a6b4c18b0efd 0x8bc3d94d6b845e 0x1f7c1d187cc9adb 0x35c614e87629adf))) (q (q (w 0x35ce3d289610f5d 0x35d63d4822f1609 0x1de26bbc26b0ded 0x33e43964d798fd2) (w 0x1f9267cc7c50f66 0x2acc3ee4d7b934a 0x35f6509879a9567 0x1a2a6bfca130f39)) (q (w 0x131c4f7468b81fe 0xa4e14983609b03 0x34525decbbd1195 0x16ec4654d158a66) (w 0x360e03d81c48b77 0x1fd26b2cd65101d 0x1faa6c2c81b0746 0x347c68d4d6f9ade)))) (q (q (q (w 0x361e11787ae9a37 0x1e622d9c5b3082d 0x36263fe87810d92 0x20743c58b590f6d) (w 0xb443c14d8b9022 0x20ea6c6c7b11012 0x362c41149b5936a 0x363e01a82a89b17)) (q (w 0x1de43ea86950f4d 0x1a543d44d918fa6 0x1a563f1877b0fca 0x1f5a6c9c21d12b5) (w 0x8cc3d74d859b0a 0x326664c87b29b2b 0x1f2c3f682450f6d 0x1ec26cbc8110f16))) (q (q (w 0x1bcc3f24d998466 0x211c3d94d9b8f62 0x1fd43f387d71b0a 0x243c3d84d858f3a) (w 0x367e19089609b3b 0x32626d0c90f0f59 0x26562bb8d9d132a 0x36763c880df0ef1)) (q (w 0x347613d83691a39 0x25e2391c7230f4d 0x1f422d9c3f90b66 0x1eea4bcc7bf06ee) (w 0x1fea6d1c36b06ee 0x34e669c88230b3a 0x1f54190836b10dd 0x1f0c3c187e50f36))))) (q (q (q (q (w 0x251c41087829b4b 0x20844a3879a9043 0x369e18184ec9043 0x1e925aacb550da5) (w 0x36a63bb87c10d16 0x24126d5c59f0fe5 0x2ad43cd4dad87ee 0x3fc3d34daf902e)) (q (w 0x2acc6cb4db18ef2 0x1f3c18587b89b2f 0x1ea407f84389b67 0x10e63bd87e30fca) (w 0xba558c2311561 0xd8c6dac403080a 0x245c2ba4db7998a 0x32642638d94922f))) (q (q (w 0x27a6cac5770ae6 0xb541864db983f2 0x82a186c2ab055a 0xc326ddc2170332) (w 0x1eba186c5af0ca6 0x84c42845af898e 0xe9e1d385be90a3 0x36f601580290875)) (q (w 0x36fe02f8061049d 0x1743b0827b0559 0x68c6144dc180c6 0x18c02f83e09853) (w 0x37160cc87949b87 0x74a6e3c1990f25 0x229442a4dc98c32 0x37360cc85c69b97)))) (q (q (q (w 0x145628a8ad508e9 0x161256acd811035 0x37043ae4d81846e 0x66c0da4dc18ece) (w 0x1f4c6d887229b9f 0x36c445e87a68e47 0x1f4c6b288ca9ba3 0x374e1fb85c69acb)) (q (w 0x13aa4f6c3fb13d9 0x142275c05500a6 0x375618082fd04c6 0x1e626ebc20f0f39) (w 0x1e326ecc79707ee 0x376e3d587a714fe 0x34926eec22f16f9 0x130c3f34d2580aa))) (q (q (w 0x3bc0fe4ddf8fc6 0x378606087f283fb 0x1e0a6f1cb7d0fc9 0x379640487b10d16) (w 0x379e3d9868b0f09 0x8bc56c4de99016 0x37b62dc85269bd7 0x201a6f7c19918bd)) (q (w 0x32c0184cff99fe 0x7d40cc89489be3 0x19aa4a4c77b0f26 0x1cb404081f31b92) (w 0x37ce4d981d29b93 0x1e926fac1f913e1 0x21443bc4df78336 0x34de1348d369bf3))))))) (q (q (q (q (q (q (w 0x8e46268b4110f5 0x37f62cd8b4e9bf7 0x37fe0b181650389 0x310a700c2690f95) (w 0x130c40b4c43833e 0x10141e84e039aae 0x1f9c5ca87d687a3 0x1f745ca87ec9c0b)) (q (w 0x358602a8d609c0f 0x382640d84c71045 0x1e5a705c17d023d 0x31cc3e24e0d9426) (w 0x31ce3f387d71002 0x2412483c53d120d 0x2f043d14e0f958e 0x219e4338df89783))) (q (q (w 0x33bc21c884f1609 0x1b6036807a909f 0x283a652cca50ad5 0x1b40df4df9946a) (w 0x1f3a036c16b038e 0x28220e3c7dd0b2e 0x201c3f78e118b2e 0x25741974e138f2e)) (q (w 0x385e5338a889c2b 0x1fc470cc23115b1 0x38643f74e1b8f32 0x38763cb88070fa2) (w 0x1e8c3e583d50f15 0x387e2dc8d7887ab 0x2b62710c1ff1871 0x340c3eb4e238b3e)))) (q (q (q (w 0x7d40cc8e049a07 0x38163c2879d1bae 0x1fc2712c59f0f29 0x31cc4054e278b3e) (w 0x38a62cf87ee98e7 0x388e3e68e230fbd 0x1462715c4590efd 0x3852716c2ef05ce)) (q (w 0x38c61fb8e2f84d2 0xcf2719c5ab179d 0x18444254e3598a2 0x55271bc19b036a) (w 0x7dc03b815595f6 0x1f5c382877895f7 0x27c2382c7d10f22 0x7e44374e3984d2))) (q (q (w 0x1e043e0832110df 0x1f8c1b587e30f32 0x66c0f88ddc9c77 0x84c0cc8afa9bbb) (w 0x38fe46c8ddc9c7b 0x1f3c3e687a71592 0x2b266b587a703e2 0x8c45448a6711ed)) (q (w 0x358c066847891ef 0x1be2697cd2f1ac7 0x17e435b4e4181da 0x38f61188e3c9c87) (w 0x213a722c3fb0b8d 0x1f8c3f3877b08ae 0x2c6c36f8574909f 0x7b45c744c98992))))) (q (q (q (q (w 0x115c3bb4b8f80ee 0x11543c24e478f8a 0x2b5a723ce4708b2 0x34c256bc8cb176e) (w 0x1f32693c8231a4e 0x2a743d54d318102 0x2c3a54ec7a70f1a 0x39261078dcd0c06)) (q (w 0x1e72711ce230f25 0x165c3d14e259c4a 0x165c3ef4e4b8f2a 0x14644ed81929c9b) (w 0x39462cb8c5c9c9f 0x1e8a1eac3d5100d 0x2b643d14e079c0e 0x39561188d029ca7))) (q (q (w 0x395e3e68ddd0f4d 0x388a72ccca90ee5 0x34bc2134e238462 0x34be20084a3084a) (w 0x8c43de8ad90f1d 0x39762518ab89cb7 0x397e02f806104a1 0x2f7a02dc16d00b5)) (q (w 0xd544304bdf84aa 0x218617f8d0e86ab 0x316a528c53b14a1 0xdb464e4c5b8aa2) (w 0x28be2028a2e86db 0x306a4c7c40b131d 0x14fc3454c1b8a9e 0x32762978db68d17)))) (q (q (q (w 0x367a687c42f1c05 0x14dc43f4d9f86d2 0x1c2e2cc870a90ff 0x23fa637c39718dd) (w 0x1464548ff8b1e 0x2f461ba8bd09917 0x32024fec53f13f9 0x14f44824c818b36)) (q (w 0x21be1bb886e920b 0x26ea421c53f1085 0x14f46d649bb8a7e 0x36de0c08dfa9b5b) (w 0x24522fec1a90bf9 0x164463a49158b22 0x29f62c98a7c98eb 0x16ea376c3210dd9))) (q (q (w 0x16445de4dfb8b22 0x10562cf8414977b 0x324a467c539119d 0x7e42fa4c938b1e) (w 0x10e667784388beb 0x372256ac53715a9 0x14dc2644dc98a82 0x243629c890c8993)) (q (w 0x32aa4b6c54112d9 0x16744494cab8816 0x26562b789949127 0x38da701c53d1c1d) (w 0x11444f34e0f8a82 0x2e061b58b8093cf 0x172a1d2c29d0749 0x7dc01b4e37802a)))))) (q (q (q (q (q (w 0x3434171825a806f 0x1134375817908f6 0x161405d86eb91ca 0x15442c18407078a) (w 0x1c4c6534e6189b6 0xf2c3754c7b98f6 0x15445ea88f30b06 0x3212375c4db080e)) (q (w 0x153c2554c85834a 0x315e2a88c568957 0x343a665c1a51995 0x115c4214d0f89e6) (w 0x36b62288dac9087 0x364a573c59515cd 0x65c5c74d938b36 0x10561bc8414971f))) (q (q (w 0x2bea5f8cb0b17e1 0x16743e74afb843a 0x2c00681a69cc7 0x39960cc8b0e834f) (w 0x83c4a44e67841e 0x39343f649498f76 0x39a626187d49c9b 0x211a002c005001d)) (q (w 0x12007c6f3157a 0x1442002c003000e 0x2af628b884780d2 0x333a735c17f0b09) (w 0x30453d4ccf846e 0xd9c1d188cb14f7 0x39be4d58ddc9cdb 0x39ce3d68e71934a)))) (q (q (q (w 0x2b9273ac59f0fcd 0x32943164ae58802 0x4ec0b8811e994b 0x3bc6218e77827e) (w 0x1b3c60787009cf3 0x2982380c3a3113a 0x130c3c14a618336 0x942607ca0f09fa)) (q (w 0x158273dc4ff13f2 0x86c1284b039606 0x236e13d88da8437 0x156a73ec21d0fd1) (w 0x39fe411821d0746 0x2aa5d4c4551751 0x3c42de4e818406 0x19644b545bd8086))) (q (q (w 0x3a16627878a9d07 0x156a743c95d14fd 0x27d44cf4e8995e2 0xbc01881e49d17) (w 0x3a3e0ba813c9d1b 0x21fa748c0771725 0x1eca43fc3df11d6 0x3a4e3d687b108fe)) (q (w 0x1d1a378c1eb0de1 0x202c3c08e9588fe 0x1f0c20a87829d2f 0x9da74cc7f31026) (w 0x388212cc2bf04b2 0xdd401b4e9b81b2 0x378431e83de806f 0x11843e04e9d8fe6))))) (q (q (q (q (w 0x3a7e723880b0f02 0x1fec3d1819907a9 0x28ac65b4ea18fba 0x1ef44b387f29457) (w 0x39e2751c7ef0fea 0x7c43d34ea58406 0x1e541078b0e9d4f 0x1a2c3bf4ea98f9e)) (q (w 0xb940c74eab8f5a 0x1a2a172c2c1057e 0x65c5cc4ead9a9e 0xde41ba87b89d5f) (w 0x1eb475787969d63 0x3ace7198ab49d5f 0x2364a5808d10d5 0x3aca435c08b1681))) (q (q (w 0x5d4063494b8746 0x1f425a0c5190a1e 0x1a2c3da4d919b22 0x1a2c3be4eb38f12) (w 0x35944074eb58f56 0x3ade0f689bc9acb 0x3ae6019802f06c5 0x2bca25ec2ef0979)) (q (w 0x1da44204af38e1a 0x11ea75dc7150e92 0x9143da4ebd82fe 0x1fac40787c90f12) (w 0x10a40b584249d7f 0x30c60cb8c309d83 0x2622761c00d14e5 0x38ac3fe49899a62)))) (q (q (q (w 0x36966d287fe9c57 0x24c64988e2b0f7d 0x267a4dac4c71369 0xfec2354e2b88ae) (w 0x111c18084489d8b 0xbf417c84449d8f 0x112462684449d93 0x2aa655487fa9d97)) (q (w 0x1122766c4c50fa9 0x5fc2764ecf8216 0x201a768c449088a 0x1f2c3d1878b10de) (w 0x65c3d64ed38fba 0x102c75c4ed58f2e 0xcc2244eb98812 0x2eb419e40318062))) (q (q (w 0x33f43fc87eb0f6a 0x60427640338e86 0x23942f0844689db 0xd9c3f54ed79d96) (w 0x201a76cc7db0ff2 0x13143e14edb954a 0x3b545874edd8f8a 0x25ac3f64ed58fa2)) (q (w 0xdac4cc4edf8fba 0x3b3676687d69dc3 0x20043c2886f0f89 0x1e8c43687b69dc7) (w 0x21b43d64ee58fda 0x5ec2234ee78fc2 0xf942a1417b82ee 0x5d40b884469dd3)))))))))) (q (q (q (q (q (q (q (w 0x201c22d87ca9dd7 0xc0c2224eed903a 0x8cc3da4eef85fe 0xce76c80329de3) (w 0x1eb2378c6130de1 0x6c12c4ed98d52 0x3bce1ff828906fe 0x3bd63e78d790fad)) (q (w 0x1f4276aced50f2d 0x3bde3bc87b9082a 0x3be623e84250e49 0x1d2a658ccb10d95) (w 0x3bee086820118a6 0x29cc079804704e9 0xa447654efd8df2 0x3c060d085349dff))) (q (q (w 0x7cc0408b8d13f9 0x27f613d853d01fe 0x236e1b7845711b5 0x2e360c580c11cf5) (w 0x912781c59d0fe1 0x2eaa4fec9fd0a4a 0x38fc63246918d22 0x38fe3d987f50fce)) (q (w 0x3a3a782caf71bb9 0x1582515ca2b189a 0x68c42b4af195e2 0x3a3e11b858a90af) (w 0x25425aecb5d05c9 0x43465b4f0787f2 0x3c2e0d18cfa9e13 0x2bc2786c2371745)))) (q (q (q (w 0x160a578c197043a 0x38fc40d4f0f89a2 0x1eac57887949c7f 0x3c46085844a95e3) (w 0x62c6ee88d9160d 0x1fe43da87eb0f12 0x183e30787aa91b3 0x136204840b0099)) (q (w 0x2cca401c45b1005 0xec09c4b33847e 0x2c2c5db8c809e27 0x3c5e52d85129e2b) (w 0x1e820b7c16f0199 0x3c663cd879d12b6 0x13e204840b009d 0x3b9e3d6822f1dcd))) (q (q (w 0x201278dc28304c5 0x1e7278ec81507f2 0x2f6278fc81b042e 0x27b25ecc0c103e2) (w 0x3c8624086d50d46 0x1d5a773cee70f2d 0x3282591c7591646 0x58c2894f23821a)) (q (w 0x337c2038ed68a27 0x1f3a792c05300ae 0x2ccc2b34ea39d46 0x36cc3eb4b338ad6) (w 0x1e544f4877c9e4f 0x32b2794c7f30fde 0x25ea795c1ff033a 0x15043d94f2d96a6))))) (q (q (q (q (w 0x3cc673887749e5f 0x1f6a4a4c9490f25 0xffc7654f339592 0x28661fc8a189e6b) (w 0x1eaa79bc2110b81 0x20c43f74f39845e 0x200c3e348318f9e 0x1d563aa87869007)) (q (w 0x1cea79dc22f0f61 0x2f1e0158027178e 0x21c279ec10d19b9 0x234c27f84fd05ae) (w 0x8e400242d7918a 0x3a32002c8f10b0e 0x333611c8ccd0006 0x12f62128ec10979))) (q (q (w 0x1e42746c3f50369 0x45a760c7cf150e 0xe9c5f84f3f81a6 0x3ad43f843a79616) (w 0x34166c38d0497e3 0x26ea75acd6b1d81 0x3c8460046918d22 0x395c2a08bb49e43)) (q (w 0x2ed63e687a71a62 0x66c6ee83f916b5 0x1eac3f987ef0a82 0x27e46544f418fbe) (w 0x8bc0f581ca9e87 0x219e43387da9e8b 0x334c41e8283191d 0x23666af88d89e8f)))) (q (q (q (w 0x84c6178bb70ab9 0x3ccc6788a0c9abf 0x3cbe79787e6941b 0x160a7a4c2b50895) (w 0x35044c24f4b89ca 0x6d448f81cc930b 0x2e4624a8b90923f 0x16b27a6c4670415)) (q (w 0x3a3a7a7c48b091a 0x3c42134e8f89c2 0x219e43387d69ea3 0x1dfc3bb868912cd) (w 0x2d3c42886d30f06 0x3d562cd87d69ea7 0x38063ee8e01100d 0x1227abc3ff0a69))) (q (q (w 0x3c40768c8905c2 0xb862008aad0856 0x2fae02b805317d5 0x62c2cd8ba10491) (w 0x31a463c4ba1843a 0x14b429983c11162 0x28f41cd89e09163 0x2d92634c3d30672)) (q (w 0x15a42b38c798752 0x3d661cb87dc9913 0x14647adc2b714b5 0x143a7aec42513b6) (w 0x109402b81751eb6 0x43462941759eba 0x314e29685290e96 0x3d6e3fa89730fcd)))))) (q (q (q (q (q (w 0x2492177c2ef075d 0xebe3ed87eb072e 0x2496298853304c5 0x12c602484b70961) (w 0x3d7e14182710579 0xcca50cca19102d 0x3af27b0c7dd1566 0x1b6c4f74ebd82be)) (q (w 0x3bea7b2c99f1ec7 0x25dc5ec4f67880e 0x552436c86d06de 0xefc5684155843a) (w 0xc8c1cb8c5c877f 0x1ef24bbc7970fde 0x1f6a568ceb106ee 0x2f6663187f9072e))) (q (q (w 0x3da63e883970fdd 0x3dae3038e650fb9 0x37c22e848f1699 0x3db673887b6969b) (w 0x15140b18133018d 0x393e29481751c9e 0x3dbe31f866106d9 0x30927b8c3230fb9)) (q (w 0x1e32612c0810a82 0x22da7b9c7ab1512 0xee43d54a9b9536 0x8cc37886e09eeb) (w 0x83c54d46f1921e 0x21c0394a9b832e 0x3bac78b4f778652 0x3b2c001828909aa)))) (q (q (q (w 0x3b40de80311eee 0x34541ff8a911252 0x2046f985749a2b 0x3b454884ad1a72) (w 0x72411981ef022e 0x112407e84d50982 0x14e41ff88b90efa 0x37ce46084d10ff6)) (q (w 0x1f7c6f988d10f55 0x338c05d88cc9be7 0x338e0438443022e 0x9d402280c90179) (w 0x1522064c087069e 0x109414480c91a2a 0xdf41ae40c987fe 0x68469543c38786))) (q (q (w 0x12bc11e80c89a2b 0x21c43d83c31a2a 0x112426884d51976 0xffc0188329088e) (w 0x2c4c52d8cbe8193 0x31c67183c31a2a 0x3a042de8053010e 0xca41ff89290342)) (q (w 0x1edc56b87b4810f 0x84c2ae4a5b8f56 0x3bac43b8abc8abb 0x3b2c0018c4d0512) (w 0xc449480c9010e 0x134c79a400387fe 0x30444ec40879182 0xce3a180330193))))) (q (q (q (q (w 0x208c3fd8c690fd9 0xce52d8f330066 0x296e1ff8b851181 0xca5c2ceeb1279) (w 0x34e418f8a3d17b2 0xcc2a98f008067 0x2b945c281171246 0xc1c182b3056a)) (q (w 0x15140f4854306ca 0x3a044688a5b04f2 0xce1ff80310342 0xa445c281171d8d) (w 0x29140194c69995e 0x296c63483810566 0x3a0400188d10a86 0xe1ff80310342))) (q (q (w 0x184c019cab11179 0xc846e44a458e86 0x1f243c487db0462 0x16443f54c698b22) (w 0x31a42c887b49977 0xfa41f580b098d3 0x6e40de8117170a 0x94c49b8425095e)) (q (w 0x1a0c1c183ff0a8a 0x234452d82830a86 0x154a257c0031172 0x2b94257844709a2) (w 0x6dc29a8425095a 0x9742a28253126e 0xc45c88d114b6 0x26fc3ef400387fe)))) (q (q (q (w 0x1a0e52286d2895f 0x1f7455983a31419 0x283613288230ff6 0x1b846108cfd13b1) (w 0x1d0c30886130d9e 0x22f464987b494b7 0x1d0c7998ab114b6 0x30862698cc294b7)) (q (w 0x342a182b30df1 0xffc00180ed0852 0x37cc52d8a0c9927 0x10a462181ff03d2) (w 0xffc22480fd08fa 0x3b454884ad1a72 0x324c46084d10006 0x283444586f8941b))) (q (q (w 0xc1ff800d01da 0x28341c086f8941b 0xc00680ed0a86 0x5b4115400387fe) (w 0x67c0048b691b06 0x9a422f89648457 0x1ec43ba87a507f2 0x1b8430980330f5a)) (q (w 0x1d0c1918ab10af6 0x66c192898a8067 0xce01987a70f9a 0x1edc3f68ab31ce1) (w 0xfc403a83b50066 0x2d941d580c3038a 0x142411588690966 0x234443b800308fa))))))) (q (q (q (q (w 0x150c1c083651172 0x13040cf854503d2 0x2b42b6403389a2 0x2d0203dc1bb00f6) (w 0x7141108b65062a 0x9a44b2407b80f6 0x1f2413488048377 0x28365d783330457)) (q (w 0x15d42bd83bd1975 0x280e501882294b7 0x21dc195855319f5 0x1514004819f00f6) (w 0x28cc3da432b9172 0x3f4019832a8aa7 0x112426884d3189a 0xce10a840b088a))) (q (q (w 0x117c13485910b65 0x1dd43d287b50aa6 0x1e9c3d687b70f62 0x117c0cd8ce68657) (w 0x2acc40b88071406 0x154e3e58e010f16 0x13044f78ddd1975 0x1b8445e80fd0896)) (q (w 0x66c29385cf0c32 0x1f322d9cab10e86 0x16cc501c3250646 0x15140f48b8707ea) (w 0x23443a1832b0aa6 0x22e42a18381042a 0x16ca519c00310ee 0x1ed441187eb0642)))) (q (q (w 0x28cc69d85b38426 0xfd42a281e910ee 0x234445c8033170e 0xf1c0be823a9927) (w 0x13442c185850896 0x2e1c2948c7b1926 0xce46888b90066 0x2cc452dc88714b5)) (q (w 0x1e9c3e687dd1a62 0x15c6104c938e86 0x1442610c291195e 0x45c60f817102d6) (w 0x307e222844b0816 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,1121528813870424245),(2,77078245412923036658942036),(3,113262785314974),(7,626473221321220069921462345781),(8,1139548160517513397),(9,396347557091360773),(13,1376393),(14,14161445013),(15,125356406562981),(16,121509458256066),(17,13020446866),(22,16107577515),(23,106663500767378),(24,1040455771756970130),(25,616566985868160339142182871204),(27,693275741587209389544533180420),(28,15033704606),(29,1638537),(32,1842014031989309444),(36,13691617436),(37,27179220998),(38,127008828022930),(39,127008828154002),(40,113812473921682),(44,97020466474680590499651632),(45,15906611389),(50,10805821596),(51,616563055272628431878146506900),(52,1067476271016558792),(54,8744603468835490996380),(55,11437512784544503603238),(61,42041724011788151979318438885288345746),(62,1080978823360118984),(65,152837888065559),(67,1085494519158849694),(70,534855084482626399624106328210),(71,117658348609682),(72,117659959222418),(73,127243796369430064438878241),(75,188421),(76,136903694672053),(82,10805821589),(85,8449626700441978290345),(98,131953275011240),(99,97318457409704),(100,311736201386923460226538691759530721321042),(102,11678343333),(103,9371954894728305049718),(113,1315079681447624741),(114,1315106069726691365),(115,1315106070263595045),(116,8523224523902394065032),(121,810742502202319010),(122,1026915284316102818),(123,1026919682362613922),(124,1026919682631049378),(125,1026919682631073957),(128,161635054714919),(129,6004321182859828947092691524853768),(135,855785096552505507),(138,69823399110542519071654035),(139,819750800968704162),(140,1035923583082487970),(141,1035927981128999074),(142,1148557009912471767),(143,1035927981531652258),(146,89464680084048367610806308),(150,6491103972361254910475292113182728),(154,12416589961),(167,114859537995197537136820269),(170,21104029887807487729592752175069577220),(171,11806492702015035383845),(173,1914088672282910761),(174,1144032517013389438),(175,11544125607),(176,9224444022773874507949),(183,11879669925),(186,72846488526432773200355503),(189,127008761045163),(195,1558357077809397842),(198,1148550410090700969),(199,1080987069898670284),(200,131953275027628),(201,1008921229322191048),(211,107214598996147),(215,7221300421399992323733371733966868),(218,1878065922376876082),(221,2190757759251544668354817846485012),(227,139653010169940),(235,1040440377990373555),(254,1031424932129874068),(266,132506923622598),(269,435582699598886261950160201354664556412932),(275,16912982196),(276,3911052058432744062980),(277,9298185943824139460677),(282,100064081641535),(286,17047216310),(287,1080994218402152605),(290,3800421137436625002537),(300,8412737733487714943112),(301,13691871431),(303,8449631221636073586838),(309,1387139475112869893),(310,1459221259950293061),(311,1459221260487196741),(314,112163609419970),(315,8412688185645275299976),(318,459406749175250950),(319,179227241136199),(328,963883583378350274),(329,569519521424225365398325313686),(330,1035945576201044167),(332,871548476862227120909634297925),(333,126450682921004),(334,12987084341976450662417),(349,7969898772228406386757),(360,4722875446256413892649),(363,500952138893870514108423148691969253482502),(368,75566534727074790765928604),(370,72543814291113555061686408),(372,132507124736176),(374,631424985500184197436768764054),(375,130307162087580),(381,9224430507026988785826),(390,54500619714577705414129178072508858374),(392,1148550410023805104),(396,140203907703006),(397,127006881947811),(398,1148557009375445199),(405,5152356031837897182914561568112694),(418,594281949503896141948328329300),(426,14967005335),(438,1540287703919812681),(466,58488628272479895562436742142499012612),(467,960756323161247978044495364100),(470,16913268957),(471,871585957879326427643212660768),(472,1144046262788374758),(479,8302007728900203421846),(481,9187491976835109216406),(486,139653010940118),(488,1126025815018348707),(490,5152296600438370986359963142234162),(510,1837526928929357923),(518,75566645439072127398961324),(519,267426182052153898518723575881),(521,99139296414993015154343943),(522,4169419077553345863721),(525,132506923622471),(527,1603340847951945733),(537,1324119320389025831),(540,7261682063566814223793992525217878),(551,1080973868778971237),(570,1071986469458493610),(571,1148555909863891142),(597,139103993299125),(599,871577495398589108745979756630),(600,9335083949870005190812),(603,139104127590556),(606,76171182126845240645755076),(612,38690312182604646297616434),(613,4649079464414406639622),(627,968378385838825619),(628,13208440772759567261766),(629,1080995317913796767),(630,9372026984762365821119),(649,8892402629995650195621),(650,4888650045274046749079483991851178),(659,1945619916787433522),(681,42208100612816054239025987227569012791),(686,1711438235534458972),(688,14020102025498287898677),(690,2190757759251544708891062984843332),(720,3800475159739217780742),(721,521333856164382235238530073498803922583556),(722,459389154841640964),(723,26373832708),(724,26642268164),(725,3121493),(726,1783467236833492996),(727,8486321998865147748406),(728,103367511445549738097262662),(729,42208100605384182172568140738405572664),(730,3481897),(731,3514709),(732,3547457),(733,4722938508749717618780),(734,1085493419445756077),(735,1747438439814529028),(736,1769956437951381508),(737,1909591119768469554),(738,1823999633479827460),(739,1860051523867394098),(740,26105479174),(741,1073790980),(742,3383611),(743,1896080320886358066),(744,19608344267834515087767680674813067302),(745,3252503),(748,3449113),(750,3514649),(751,3547417),(752,131404995747998),(753,3219749),(754,3252517),(757,3252519),(761,3449129),(762,257517220538489261081367986212),(764,3547433),(765,1346618072978554884),(766,8855013685959795843113),(768,1927605518277951538),(770,2039865),(771,3449141),(774,29319698135450687801565234),(775,93700015981198792729231398),(777,3449143),(780,3547447),(781,1950089428534067220),(782,3416379),(784,13208440772759499882534),(790,140204713017564),(791,3383643),(793,30226244885681620356562948),(795,3187015),(797,7379508332947789357108),(798,8855491107651666583633),(801,3449161),(802,3481929),(803,3514697),(805,562164749229097570219685738810010436157444),(806,3219787),(807,129757876101316),(808,477423346976653316),(811,2892117),(812,3449173),(814,1711436584387838005),(816,3383639),(818,3449175),(820,3514711),(822,3416411),(823,2553742961761676986173387221935310853104115794),(825,1711436585461653557),(830,3514721),(831,8523395679381676802206),(833,115159556228153252916944934),(835,3416421),(836,3449189),(837,170431214968873),(840,21269940117222111119783145119093809193),(842,4746653364356808875030716187713622),(843,3481959),(846,3383659),(847,3416427),(849,3481963),(851,277331515939669825595971338244),(852,37783101282035265012670537),(856,3023201),(857,210015244697697),(860,486445391383273513),(861,1148549312122773662),(862,21269940112270350741262677988163846176),(863,1474612),(864,623994323835519716589399146556),(865,98967523492005),(866,11806492721256757329961),(867,4722636729087078776873),(868,169331569106985),(869,68915560935102388437794964),(871,3416445),(872,8486258940773246214184),(877,3137905),(878,37783101309058509292609577),(885,140203505017047),(886,4685896380921659449394),(887,102767992790125914090045508),(888,38690312232139292584353814),(889,3468379745758248099893),(892,1031448572905144484),(894,828761849185206418),(896,1032511212105684937581129293909),(898,594280134270285107464508178488),(901,37783101309059611555962953),(903,13758865588),(905,139103322218668),(908,2031632),(911,13134644792563942072356),(912,224855228514308),(913,6288116484562412536297085777412146),(914,1135039063198040173),(916,139103993036956),(918,12617964804669790797879),(920,127006882062499),(922,1040435979809480854),(924,12215189561),(927,139653413519479),(929,139652339515511),(931,111225898279995991999160361),(933,8523251547150365376681),(938,1117018063188664425),(1012,11806492730055333478441),(1025,1117018065336148073),(1040,881484036773222742188341633092),(1042,96718788444594050402025513),(1043,1040457421293019305),(1044,1040455772025462947),(1045,13208440776058035019814),(1046,26306805766),(1047,13208377722364716834889),(1048,1026943873765343301),(1049,8523409194030192017609),(1050,1711438235534458933),(1051,8634112177563251892320),(1052,14093889002893308969015),(1053,1720445434923434039),(1054,8523301092793580413097),(1055,3383607),(1056,342297762009759748),(1057,13208377722364716572713),(1058,3121521),(1059,72846562290881722844774576),(1060,767558491468922935149192429609),(1061,1396185709312139314),(1062,3481957),(1063,39881586526911832995989232626241617976),(1064,4612194985665668907049),(1065,1008905279020638229),(1066,13134568225872584024105),(1067,1126025815018365091),(1068,139104999809227),(1069,3137833),(1070,130857387475139),(1071,1711437685778645045),(1072,1004422027338637506),(1073,20771479618803674398715927390475829252),(1074,1126030764498788557),(1075,76171182126811697755521108),(1076,139104396091548),(1077,968387181864665239),(1078,3579060197555786129428),(1079,3726625153942532038697),(1080,4169306461169147494404),(1081,3383655),(1082,1387177408465379364),(1083,16711950551),(1084,13355938164705535475805),(1085,1121496924677259414),(1086,186922882998277),(1087,2596462898379958441726433940865056),(1088,26575241222),(1089,459414445756645382),(1090,21270224090766322954824792447021391945),(1091,3137879),(1092,2576158206761961917238938274676798),(1093,16711868617),(1094,139103993372860),(1095,2695465),(1096,12581255988849125736542),(1097,68725986803768),(1098,3023129),(1099,3383679),(1100,208915598680117),(1101,136903694655657),(1102,3416405),(1103,1148555360107946191),(1104,2793781),(1105,240188176051530728291399254052),(1106,2924885),(1107,72846599242925462586622112),(1108,15827702778744751554580),(1109,6288118973741781927445934694088726),(1110,3547445),(1111,127008760971375),(1112,1148554809278390451),(1113,1720445434923499617),(1114,34156102471260893316792361),(1115,1441222253194158112),(1116,16711590057),(1117,2548021),(1118,11437512784544570728486),(1119,118781131232249163129421828),(1120,130857387729094),(1121,1148555360108077246),(1122,13577380161132323209233),(1123,292183470979466578146865070100),(1124,1391677162620862514),(1125,208915800236124),(1126,1121500773102297238),(1127,4722938493904230006834),(1128,16711606453),(1129,1531272257656758277),(1130,2039897),(1131,4722929483404359933988),(1132,623989487541756288830379360369),(1133,99136086636484344456749097),(1134,8744810658610559033516),(1135,107900466719733738002481193),(1136,3416373),(1137,2629941),(1138,113262516822174),(1139,107599010140683813457141833),(1140,3246897203740405923845),(1141,3137889),(1142,6936876269129219419158338951774212),(1143,1071983720075550921),(1144,1148555359436914895),(1145,1148555359436857551),(1146,1720445434923245630),(1147,576530577802059829),(1148,1071983720075288745),(1149,108203214755541699464314918),(1150,316950432383391463865967853604),(1151,12987079853770187407440),(1152,12617996333166656675891),(1153,106390195001530327535124553),(1154,108202919607636519910301769),(1155,33249445000048516363100233),(1156,1441221706256973880),(1157,10920981455573451350052),(1158,2596462900193347157634280218837065),(1159,1720445434923302967),(1160,1720444883154165815),(1161,2617376772),(1162,4686036004055584309303),(1163,316951038064047618514278383678),(1164,573066081850885121094959098599148150325256),(1165,16711876665),(1166,130857656180934),(1167,69292297416595150412667053005351608370),(1168,9335178530961617600716),(1169,1148550411634622630),(1170,909835989534924979),(1171,125909248876613),(1172,1085494518957662415),(1173,1135033556780425301),(1174,8781690634857973399710),(1175,140204712902846),(1176,1035953272043929705),(1177,1080989268317634665),(1178,84628054328772927718424596),(1179,127008962543780),(1180,9371972920119112048681),(1181,8486529212276762550358),(1182,1085494517749383343),(1183,1026913081601368137),(1184,1121515617716535382),(1185,1121515610670022728),(1186,9187505488726120464470),(1187,13134568228071808999492),(1188,529898789746708015920311877717),(1189,572025878663045173),(1190,125909249695949),(1191,8523224525002375504008),(1192,3984951637364596711465),(1193,125351238590548),(1194,3947941025936226435076),(1195,7017978670445036369236735538806788),(1196,7464493778993347928604816880500816),(1197,14020102025498623565884),(1198,1535792350696718386),(1199,14056833363716612964372),(1200,103366958029716727928602697),(1201,936859236700323909),(1202,2190757759251544668354817846444052),(1203,13134590746069744394313),(1204,12544200349672429731893),(1205,1531274456680013877),(1206,68009751590717455237308469),(1207,2393539760490099927886007181393942),(1208,1032474637598514425730978979908),(1209,12618104424505583263766),(1210,30528513202534481903271940),(1211,68917036670097193219899477),(1212,125357748158553),(1213,111225344855152483302449200),(1214,911162558709727166457323462729),(1215,1121499673590669476),(1216,1396180759429439510),(1217,911161652015353446086694477872),(1218,9408965501208672002223),(1219,13134644789265474297924),(1220,64682217385386715759697973),(1221,38386863157014935160414258),(1222,127008760193063),(1223,1071983718196240547),(1224,1711438235534458977),(1225,12544200349672563974164),(1226,945858734197103359778932834398),(1227,11474771078007447167031),(1228,12544200349672563974212),(1229,1711436585461710945),(1230,102763085447247168528883785),(1231,111225898279995991999184937),(1232,103367511432038939215151159),(1233,89464680084048367610806280),(1234,12617996333166656897079),(1235,35666927663856757049540663),(1236,8523413687733207998630),(1237,2810167),(1238,619041959399944847107084877986),(1239,292186494216551001530043015218),(1240,3449191),(1241,3137847),(1242,21270224090766322954667145566859182118),(1243,106390195001530327400898633),(1244,871548477452536443168008872009),(1245,108202919607636519910039593),(1246,11363577186163293044772),(1247,12987084341976450695256),(1248,12987084341976450695253),(1249,136903627710648),(1250,9187518998432739565704),(1251,13135149190774271000644),(1252,881490083394839401168362078276),(1253,2892073),(1254,140204511314031),(1255,1387141674337476644),(1256,1387141674270367780),(1257,108203214796076295335501894),(1258,3121505),(1259,316950432568012046783952158752),(1260,1720445434923499614),(1261,132506990534832),(1262,103670111835338168452448288),(1263,1711438235534327861),(1264,316941969976585270539126980663),(1265,14020102025498623565916),(1266,115759370031484460199510048),(1267,328049317570971679051694942242154142310408),(1268,13134590746069744132137),(1269,14363025571),(1270,13355951675504417628234),(1271,1720445434923499630),(1272,26297272829388478942191666),(1273,1040457421158785193),(1274,3481969),(1275,140204713033950),(1276,3023169),(1277,132506118119600),(1278,3800470679781305147433),(1279,2231322579063310946033274303692870),(1280,1148557009375518942),(1281,1753171),(1282,1126024165750923445),(1283,127008961503269),(1284,8264898020136545337397),(1285,1148555359705424094),(1286,841875397453310374490657144852),(1287,111225898279994892218925097),(1288,314472437348890322047164989490),(1289,8855193830495250989109),(1290,11806492721256891646005),(1291,2109620692289786548737523050905636),(1292,345765767266425982106298190189265083220018),(1293,14094348400292541751390),(1294,1053965466496483421),(1295,3615985225196395708471),(1296,128658297356387),(1297,84),(1298,12544240887017348177993),(1299,1148555358362853535),(1300,1531274456747122756),(1301,72544367648387673298813064),(1302,292186494105857024639636152370),(1303,8818575089416113823907),(1304,1144037459111157853),(1305,42208100649958185053803048012535316540),(1306,4169401054355387367428),(1307,11806492736649651740720),(1308,1004421478052601992),(1309,631419243692949443141791310002),(1310,139653010866271),(1311,129662016957052695708631120),(1312,248),(1313,136354475982943),(1314,127248814424299544664006694),(1315,8523413693230766112934),(1316,123159664386132),(1317,963869282814124084),(1318,1008923976355536948),(1319,15385116038861423263794),(1320,1396185707231764502),(1321,226506173751337),(1322,3689691127900639641604),(1323,11806492730052984610857),(1324,2231322579063310946033274303717449),(1325,103674687154807748510466110),(1326,2080894),(1327,292183471164033101374498988082),(1328,38690312232141494225092663),(1329,1144039664039944292),(1330,139652338999380),(1331,3137857),(1332,38690312137559852588695605),(1333,12544222867670566584340),(1334,12655042965143963943006),(1335,69219342002078829679804583),(1336,136904231796936),(1337,8449626707038980866210),(1338,123160135041213),(1339,139103993372896),(1340,8449626698242082488389),(1341,14056995498251604688984),(1342,911162256478263255050549272617),(1343,12544222869869589839925),(1344,106390195001530327535157321),(1345,136903626752072),(1346,102762421346443917250936905),(1347,1441222256012804149),(1348,175930384064565),(1349,911162558709727164258098880589),(1350,1531277205324841013),(1351,186923486978101),(1352,129757876101284),(1353,22971546112217694292983812),(1354,99135754527527676485861417),(1355,571995401465880107155968999574),(1356,103367511432038939215175702),(1357,4722618714688904757268),(1358,554652150366047190158617788466),(1359,9187446936989941137544),(1360,12544240884268099248148),(1361,1053967671492370518),(1362,8855491123046238773348),(1363,1062975421307985957),(1364,9372026982012914884704),(1365,10920940896786378424337),(1366,130307900350620),(1367,1866199587280140699289012062797844),(1368,17047142463),(1369,139652339056723),(1370,1711437685778513973),(1371,1071983720276877476),(1372,129758144536740),(1373,12618144956902162472982),(1374,8892402623398446432432),(1375,9372026982009962094644),(1376,8855473082259450224692),(1377,1053941275630002228),(1378,1835104),(1379,1616857143989387314),(1380,1008923976490000468),(1381,117656267776084),(1382,153937533927429),(1383,1040432131384615062),(1384,123158724812885),(1385,1531277205794627637),(1386,115461714013144523635392615),(1387,4722938508748308316216),(1388,576514084322132021),(1389,6653437518339196849661776165937193),(1390,11806479219253699862576),(1391,106390194929471083827011616),(1392,99136086609457797950636073),(1393,5071186779644301834546367811715240),(1394,132506923606212),(1395,1441221707330658345),(1396,9187519002281500098761),(1397,103367511432038939215175750),(1398,2810185),(1399,1966192),(1400,37222075726222613426460783154735546388),(1401,125351037075500),(1402,7379454296350136082472),(1403,3121463),(1404,1878071421746978869),(1405,2576175530365544790704304756408324),(1406,2892097),(1407,61147084234341282243797929755676819460),(1408,29319439826981661561634820),(1409,2596457946921811371658809914597408),(1410,767592345487589822659620749368),(1411,11806492721256891547689),(1412,1589841045595455580),(1413,1711438235534499885),(1414,12544182333624451366965),(1415,1387155418501259314),(1416,12654862782120434253832),(1417,1071983720276877513),(1418,7221161813223977782576908910477380),(1419,3431477227868632694788),(1420,856682920078523877109178351620),(1421,15385116041060580737074),(1422,12618104419557713788935),(1423,15237542088470770106418),(1424,2064508),(1425,89468923177520469366997009),(1426,84628054382827119168528416),(1427,292186494105857024639434784818),(1428,8302039254095380144290),(1429,16711950537),(1430,15435874308),(1431,1490998),(1432,1540300897455366166),(1433,76473782543654718807965876),(1434,163834346430501),(1435,1026938371308290143),(1436,12101964889459450740753),(1437,292186494216537481934262386729),(1438,1535797850066878517),(1439,1085496718316552358),(1440,1085497266528420008),(1441,9187518980837935972488),(1442,11400502217102437531668),(1443,1866199586675567109017255218135060),(1444,562998337637646389),(1445,1121500773102297254),(1446,1042383296179572205836602613801),(1447,208915800236140),(1448,229256563925093),(1449,3023205),(1450,115154796490757797417754665),(1451,1062975421308903593),(1452,4722929494952386158633),(1453,1400684361875603506),(1454,4868347825002288032416453661073544),(1455,1531271707766587445),(1456,1544799549951459378),(1457,292183471200949118516110704662),(1458,139101912670389),(1459,2109625644049796111800783270625302),(1460,1135037413930598557),(1461,950360688593092772),(1462,12987016787981905879113),(1463,210015244525655),(1464,1148555358496891036),(1465,13023977810880134316064),(1466,316950433342838351573340012594),(1467,1076483471210889374),(1468,103065648925530853865095200),(1469,38689205319407381590482997),(1470,11437373172956122243122),(1471,11806492730052850409513),(1472,423348651380610750363704752252519834787862),(1473,8855265912281363677320),(1474,1085494518957605039),(1475,72846304045465841240965282),(1476,1148557009375469775),(1477,12618036865013211799607),(1478,2596428236965737314757290521722921),(1479,3210116308882675916853),(1480,14020102025498623385677),(1481,2393542227604802178607947960188936),(1482,27808503967444253914079282),(1483,1891580569482657845),(1484,563003285439946802),(1485,15790944410682190872626),(1486,115457138711701987275923518),(1487,107598788757237480561221673),(1488,37783101241483074405310505),(1489,1148555359436652719),(1490,792374717153399439218316820525),(1491,1387137825644060713),(1492,911162558709727163708074434608),(1493,911162558709727164257830248489),(1494,1544804497686716471),(1495,1531292598688981012),(1496,1711438235534270524),(1497,1540282755446382647),(1498,7896026167064018960454),(1499,3121473),(1500,1445725857519599676),(1501,309519165960727844261875589161),(1502,572025880072536156),(1503,69520023853916902279889046),(1504,76775054497614274967167028),(1505,131954214576300),(1506,72241841117653475872006294),(1507,12618536781614682906631),(1508,107598346017363662681481252),(1509,1589841045595324469),(1510,316950432568012046783952101408),(1511,1531292599292960821),(1512,1261061227682373654),(1513,12618104424505583263814),(1514,140203505017022),(1515,136903694672041),(1516,16913268829),(1517,3726584599003481112582),(1518,131954080358574),(1519,13826089157),(1520,14093889002893308969047),(1521,8855491124149307170868),(1522,326709956503908519316756035667625572450356),(1523,8781690634857973473426),(1524,1085494518957334697),(1525,77078245444449335642669231),(1526,34156102471267492534304841),(1527,136901614280841),(1528,11438017276771734716512),(1529,14130782455302707413040),(1530,13355951676603929239626),(1531,16711606441),(1532,69521204585165703364550792),(1533,93696104703966975753502742),(1534,1711438235534458965),(1535,125359560949957),(1536,114852675792884724252024917),(1537,14130782474546442895448),(1538,38690312137563702892888119),(1539,14056995479007869206560),(1540,2596457948433337581058570909794372),(1541,13134644789265474297892),(1542,828761849185206423),(1543,7464506140861807573244674747195472),(1544,7768729923045614214247655920017490),(1545,1333127617007919140),(1546,11363577188362517651492),(1547,1121500773102297111),(1548,102763306749625409194270793),(1549,139104396075228),(1550,210015244525623),(1551,596759038545243054569992552613),(1552,72846303991423746365210792),(1553,1927605518277951541),(1554,188022998622263),(1555,828761849185231011),(1556,855785096552456355),(1557,127008760520743),(1558,819753550150434983),(1559,1441220607819046953),(1560,1387155418501275701),(1561,1126024166019317923),(1562,14020097521898660569180),(1563,11437512781245968597014),(1564,8486331036855291936932),(1565,116012302827723),(1566,1040455772025430179),(1567,10920940906132697063460),(1568,136903627792583),(1569,125906430894243),(1570,14094172730220193169518),(1571,2793753),(1572,562997787881807922),(1573,26307256336),(1574,131405465313438),(1575,2048763558144870243546963779141673),(1576,4764860420),(1577,1130530512412532905),(1578,8855513644349823500479),(1579,140203504623791),(1580,1148555359705350351),(1581,140203504885967),(1582,38689205319407381456240693),(1583,292188005373825520915821674546),(1584,131956429430987),(1585,15033409629),(1586,175930249846839),(1587,11806925113558282772532),(1588,5111662451148258578453237590442022),(1589,105015575691415),(1590,12080275508),(1591,12987084341975980875856),(1592,12215287859),(1593,594280740504289551019617910876),(1594,572025880072519774),(1595,1071983720075288751),(1596,1139534415615467701),(1597,1139548160853287093),(1598,874018312569985750543891079236),(1599,968380583385489559),(1600,11806479219254102523949),(1601,8634112153374935605300),(1602,968378385771577491),(1603,105014904578210),(1604,1139548160517742773),(1605,13825851550),(1606,1076460377775333538),(1607,936859236700815528),(1608,176480207216748),(1609,628949710179635080445676912702),(1610,968389930576494743),(1611,8486511180289757937703),(1612,1144046258962169919),(1613,140204511314015),(1614,8449631224934608453815),(1615,1071983718733037726),(1616,1148544912465666214),(1617,572010483016990775),(1618,9408979025752724570293),(1619,1139548160853246133),(1620,1441214009675595817),(1621,75566645443575728972800163),(1622,9408879910273146044591),(1624,68915560935102388437794962),(1625,1040456322922242199),(1626,1148547112495603902),(1627,8855265913380875321480),(1628,55834228730646468823265333871926345736),(1629,1135024762499620950),(1630,1040435979809628329),(1632,578520071586439412274738551257688160124936),(1633,1085498366040064168),(1634,999917328065290387),(1635,96718788498637245662011424),(1636,1040449724778561682),(1637,1148518521434792083),(1638,631411686762739092706796355746),(1639,1148555360107684015),(1640,1148557009375183023),(1641,106664910282911),(1642,13020618931),(1643,8781690636507240841374),(1644,1148540514955804839),(1645,860287595661549730),(1646,130857387729062),(1647,1148547113099706558),(1648,8449626709238943654051),(1650,316950433158366401738589225028),(1652,292188005373825519816310030386),(1653,114912388489410),(1654,119311038980290),(1655,126458199982199),(1656,15034138713),(1657,128658296299604),(1658,139654890127489),(1659,1144037465016746073),(1660,846823530906780079676426215506),(1661,1126026914529951907),(1662,9372081019710214209631),(1663,9371999958216395841636),(1664,131955757547603),(1665,8855446060661753118782),(1666,96722552080350624540000358),(1667,886435798775245886824387584052),(1668,1148531167496429731),(1669,126456052047991),(1670,9224435015574619676847),(1671,1144042955796766823),(1672,139653413257335),(1673,1026919679476400189),(1675,16913113277),(1676,569521335108035124231230447735),(1677,138554573062273),(1678,272378244514564324466885304393),(1679,131956428775549),(1680,963883583378350277),(1681,995395035397914781),(1682,13893099702),(1683,628949711139081983548963422332),(1684,9372026982006338330733),(1686,594275903029916456262531203158),(1687,1139548160450666696),(1688,117653381767191),(1689,628949711138856796967840743542),(1690,114856808354457842120138812),(1691,2393591759715180745847899964383287),(1692,139654889996417),(1694,138555110064257),(1695,131956428775508),(1696,1148555358832681135),(1697,886441239310459122617369034876),(1698,114856808354486429624016988),(1699,76775644793424633672941652),(1700,138552827412563),(1701,628941246444275995445822193746),(1702,139654084690049),(1703,1400681613029261353),(1704,8855491097757337100342),(1705,138555109933185),(1706,93701049143017298549768254),(1707,1080992568865448047),(1708,16644833369),(1709,115461049858347555120734314),(1710,8228211743205946220710),(1711,38690238422652698673733673),(1712,1144046262788341919),(1713,9224435015574619766949),(1714,14020660529584227221606),(1715,106663500767381),(1716,1026913081601327153),(1717,12214501439),(1718,131953610063935),(1719,1135030265761734742),(1720,12987516704583108460561),(1721,6937153597319948578877451872649270),(1722,93700237486278054523879480),(1723,1387207645035118597),(1724,96720264251701981606477884),(1725,846821716927331460628863402039),(1726,594281947659014529408404734058),(1727,72542190761419400587165808),(1728,1148555359906357423),(1729,6936791021114887471250),(1730,623994323614113751709416030302),(1731,126456051843135),(1732,11364230302675785547878),(1733,628949711139081984648475050110),(1734,579425458335557327774339121212),(1735,99135754491495030974873641),(1736,579425460032720854941640417364),(1737,1711436585461702709),(1738,7748509414678930574004665071878238),(1739,76775276011683142622838910),(1740,1053942376886517823),(1741,579420622631999627387166228533),(1742,810740298682105893),(1743,12618036868861838139465),(1744,115460828308220207189229662),(1745,117661166674005),(1746,579424855053383284956232237112),(1747,9372026984762365960366),(1748,93700237423227659740954696),(1749,1053965466764976234),(1750,13208364209366677250121),(1751,114857324863320493289979996),(1752,819747498071064615),(1753,1008916275277758545),(1754,125909316329618),(1755,77078208555454890702725301),(1756,84628054238694336826081288),(1757,1414199006632255530),(1758,13208400238713586335751),(1759,1441222253663944721),(1760,99140403674553777119756305),(1761,12987084341976316444689),(1762,123157382692915),(1763,117659824472115),(1764,215426352508498188554591346726),(1765,12581165903661297475625),(1766,1860051523867394101),(1767,1878065922376876087),(1768,767577836680365726217831694392),(1769,15237542086271746850866),(1770,72241656596165144261968018),(1771,131953475846205),(1772,1035953270701187124),(1773,102766959628342596131766326),(1774,20804460599),(1775,8855473100950074122326),(1776,128657893703713),(1777,767593554413067105440985702450),(1778,93700385132288238238482538),(1779,93700606277036640702431335),(1780,93700606493217122753101936),(1781,576514084322074677),(1782,1445720358149308466),(1783,292188005373825520915821674549),(1784,106663836426386),(1786,26297272829388478740840489),(1787,109963377180723),(1788,61147084234342491280374567823428599812),(1789,572025880072405084),(1790,208915598811244),(1791,815249400968618132),(1792,1144039663100477509),(1793,272378244514564320618258964530),(1794,8855401024668163768412),(1795,628938224129717932979651018802),(1796,9372081028500267327591),(1797,1035932929870848162),(1798,594280134270285107464642674788),(1799,572011034584956983),(1800,8264898019586185371701),(1801,76775202269731848002125924),(1802,292183471348527576355487383602),(1803,210565000339509),(1804,576530577802043445),(1805,69521499579904509619257429),(1806,9371972933316875649124),(1807,130872418655815255791927356),(1808,9187514477239113941156),(1809,8265105214306706661462),(1810,1080987067951882292),(1811,1035951068255494246),(1812,1026943869000753252),(1813,111225898279995991999176745),(1814,132505983885488),(1815,2393574426740909934672784568950834),(1816,2393579379407761440904856046477362),(1817,1715940184015151157),(1818,846786653651262990050517975044),(1819,1409417222),(1820,250090185208498722006702137394),(1821,569517102982132678897013923925),(1822,38388006841618010143244292),(1823,9298240000219848032368),(1824,8449626709238943752355),(1825,3023145),(1826,15237542088470904324146),(1827,1080973873006846055),(1828,4353873000893684031538),(1829,1144037462735069236),(1830,1144037465016770646),(1831,41709579284501478786820776390760661157),(1832,38386973864503724162564149),(1833,76773430949925516078653502),(1834,8855446060661753241712),(1835,170438665093204),(1836,96720707153703735730356276),(1837,67707225406767027798581320),(1838,139103993372836),(1839,1441222253529726993),(1840,140203505017057),(1841,123153960378452),(1842,169330495422517),(1843,20670226485),(1844,1053904442661593172),(1845,1148555356685066407),(1846,4722929486155689418837),(1847,23019053111),(1848,423386749323591735),(1849,68915486783288338924888146),(1850,1080981566970929238),(1851,69520023849408354581758088),(1852,69521684065389335662633096),(1853,2596428236965737314736949288108064),(1854,96718788498665285959983145),(1855,940911205944170081053588496437),(1856,9187509997278986649769),(1857,1896066026497024053),(1858,345754801135418665380011410747197781090354),(1859,292183471533013031491092258866),(1860,316950432383391463865967853588),(1861,128453091209504457738747945),(1862,1878125847102767154),(1863,9408965506706229878959),(1864,19607898000339364141698279417187581960),(1865,8855491123049929744438),(1866,111225898279995991932051497),(1867,7464521014882105008915716632264805),(1868,594281949282472145071744262238),(1869,9187514477239113941029),(1870,7140002462434670461352513964327000),(1871,1080990367829262441),(1872,76775202269742843924119678),(1873,107603253436825049297911904),(1874,75264118804708954893262984),(1875,12214501433),(1876,1387231842612805682),(1877,11438008246481795735652),(1878,4169428084750452973609),(1879,68915487143593352350146645),(1880,13422567513),(1881,11438116332872852799591),(1882,11806925113558282797140),(1883,11363577185613537230884),(1884,8523418201229446758546),(1885,128649974612012),(1886,75566534713553545113993383),(1887,623991300930566783266699837522),(1888,11806925112455281147966),(1889,8449626707039987597480),(1890,13355938164705535516714),(1891,127008761307302),(1892,127008761307339),(1893,1040455772562571422),(1894,1080992561953103956),(1895,1040455772025512105),(1896,76775645036653654744613062),(1897,76775202161645456945299538),(1898,11364221270187762810940),(1899,1040455772562514078),(1900,4624840037589982003603952143769654),(1901,9372026982013183320164),(1902,8855491107653075984456),(1903,12544930002084047847477),(1904,1531274456680013892),(1905,594280135008154861614112849973),(1906,93701122929993593387991102),(1907,11438008264074921934948),(1908,136904298979537),(1909,127008761061551),(1910,9372026978712769511529),(1911,127008761438415),(1912,1135007170179334207),(1913,9187519005030279094440),(1914,96722921015224398659616828),(1915,68916151172330213094441044),(1916,9298240005718211592301),(1917,9187519004478375608489),(1918,69219342002085427152224418),(1919,69823804974949734934921374),(1921,1035951068255592550),(1922,25569189943),(1923,3984978660611628376105),(1924,72544072401402752723656840),(1925,1126026914529992867),(1926,1148555359436595375),(1927,1148555360108077278),(1928,1071983718196175017),(1929,900816693840101540),(1930,4722929494949634703405),(1932,940910601039015827219367297076),(1933,69823804956933137469309123),(1934,1135035764259651683),(1935,1135039059573211197),(1936,316950433158366409985731764298),(1937,9408879922918737764521),(1938,1148547113099706543),(1939,1080987069293690961),(1940,881484038544362414430305001568),(1941,9408961000904961990831),(1942,107900798851212253072007216),(1943,1080981570527879280),(1944,55012323321861143182065704),(1945,1135030265762463828),(1946,1040457421830013086),(1947,1769956439092232196),(1948,123157516910655),(1949,128655075131455),(1950,1071983720276615337),(1951,819750801170038951),(1952,70730573171677394765611090),(1953,1661890391416750121),(1954,11437229052819841269782),(1955,69823140833610787536134303),(1956,8781690629910708166822),(1957,1148555359436914863),(1958,94904698711896049012146226),(1959,14610384316261950685188),(1960,1062975421308903597),(1961,318542182492776179177868786272968658190421),(1962,131950053400660),(1963,1126026915805282482),(1964,139646433239133),(1965,846823530685482166002322702358),(1966,72846488526432773200355504),(1967,8523427200731180458120),(1968,102768066577072519698219028),(1969,1661898639767683182),(1970,316951037805770683484207906857),(1971,9187537021625664159913),(1972,125359358771293),(1973,1896155089555914805),(1974,76773504727877018872111186),(1975,1481740908763996233),(1976,17046683731),(1977,11806925113558282788918),(1978,1008906380612722742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac451985b31925 0x2e1c1fa852918f6 0x13042a281e906ca 0x30840198c1f09a2) (w 0x22e443b85430702 0x30f22d9c00311a2 0x308401985b30816 0x150c1c088b910ee)) (q (w 0x16ce10987b48067 0x212a519c23d0179 0x15d43708c1f8c26 0x2a8c29182330b22) (w 0x30f61fc87b09843 0x324a610cc210f5a 0x28cc0034c938466 0x134426a8ee907d6))) (q (q (w 0x37fc0b585110a32 0xc0db81bd01ea 0x2c04885450a86 0x10245c3828b10ee) (w 0xcc46888b9001a 0x117c57682aa800f 0x201411580350e5a 0x1e243da87db0fd6)) (q (w 0xe7c51440918f92 0x6de134889d01eb 0x20e2145c3bd15d5 0x198c36f828b1976) (w 0x121c48b41b7836e 0x1f0c1198591073e 0x8cc52d41b7836e 0x324c0db89450516)))) (q (q (q (w 0x280c048856f0e86 0x84c19541b786ca 0x20e65ad88bc87d7 0x5b46c18ab1032a) (w 0xba428884bf16d2 0x111c07e81171dd6 0xf4c1f581b70982 0x1c005854503d2)) (q (w 0x280c048856f0e86 0x342048b8704f2 0x150c1b283810066 0xc43b88d11172) (w 0xcac3418558836f 0x144423e8c690426 0x111c07e81171dd6 0x6dc5518c210982))) (q (q (w 0xe041b28a030122 0x2e1c13c854503d2 0x22e4019800d0812 0x15bc3a180030a86) (w 0x16220dbc87711a2 0x45c0be8b851dd2 0x1eda174c4d1088e 0xe0400181b70aa6)) (q (w 0x102417487430a86 0x234445c8033001a 0x37243c541b790ee 0xcae3e587b70fda) (w 0x2d3a1f5cc6917f9 0x291436983eb1976 0x2ac41958091176a 0xef463a43eb9406))))) (q (q (q (q (w 0x24419583eb0f52 0x144423e8a031562 0x111c07e81171dd6 0xd9400181b7099a) (w 0x15140f485430702 0xba43a18b8704f2 0x22e4019800d0812 0x363a0dbc87711a2)) (q (w 0x1dd43d2845f04d2 0x191430c88bd0f5a 0x34da195c6670cd6 0x1ea43dd8aa308be) (w 0x2e121f5c7e10ef6 0x3f408b832b060a 0x1b842bd84c1088e 0x9e41de828b0cca))) (q (q (w 0xfe44ae428b970e 0x205c4038f610336 0xfac1458e010f6e 0x12d42b1806700ea) (w 0x280c03d8bb508fa 0x31ec2a7852d1562 0x1c1748743036e 0x342048b8704f2)) (q (w 0xe040f480330016 0x22e42a1854506ca 0x1e001887711a2 0x165c5b7839713c9) (w 0xce0608e710f6e 0x1b7c2668613123d 0x29844878aa30dc2 0x1fb43d48e4d0336)))) (q (q (q (w 0xcc3d3407b8e86 0x28f403d81b79ce2 0x1eaa03dcab119e2 0x1ec145c7df1ce2) (w 0x33c42a28a3d03d2 0xba600380031406 0x1f3c4188ad1065d 0xcac77988ee8657)) (q (w 0x196444b85750982 0xc8c46586d30d9a 0x1fe400187cf17b2 0x1c3d582330a76) (w 0x1c69c82e90ff6 0xee44f28c1c87d7 0x208c0608375097f 0x2b5a2a9c7b50fb6))) (q (q (w 0x158e39c800717b2 0x2712341c3b91bf5 0xcbc1f08e01060a 0x1b4c36b86590cfa) (w 0x30419188cb0fba 0x154c2b187dd06ea 0xc69c83eb17b2 0xfae174801b000e)) (q (w 0x16e454a812d1601 0x196c32f85b50c8a 0x1f2c7008035065e 0x1d4c3b8878b1272) (w 0x9a43d2412d8e3a 0x225c1978c1d1b42 0xf6c33c86750cb2 0x304558812d0772)))))) (q (q (q (q (q (w 0x2f6c5e4412d8646 0xc1c13c8215102e 0x21343228a950556 0xc8c01a832f0cb6) (w 0x201c49c87cb1c02 0x165c3a987710f16 0x12fc3ee4307825a 0x30418381c70f4e)) (q (w 0x1fcc20d82aa860f 0x385432d83f90c8a 0xd422f819b0656 0x250c418853b0646) (w 0x1df43d587cf0fde 0xce400383070ff6 0xd942a281e90006 0xc1e174854306fe))) (q (q (w 0x191c02086531971 0xfe44d786010912 0x20c401a845f0336 0x250c3f98323073a) (w 0x306c29d836506fe 0xfac3fd83390a86 0x1c241ca84f305d2 0x1f3c3d5877d0ec6)) (q (w 0x10600380030fde 0x47460d83231e81 0xc3e7804117b2 0x3292020c395000e) (w 0x106e1ca8bd90a9a 0xe64371815b1081 0x1de43ee87d51076 0x1d7c39b81c70f4e)))) (q (q (q (w 0x330c26083970e06 0x1f72034c069170a 0x2a520adc7a71946 0xe5c0ad44898c86) (w 0x1a42b6820d0ac7 0xdfc65385291252 0x150c60d8f6903d2 0x106c17483eb0a8a)) (q (w 0xe5400380030082 0x1a61298b868083 0x3772174c9011095 0x1024034441b907e) (w 0x184c33282e880d3 0x20458842e98dc2 0x1fac0608c25006a 0x1e243fc87b50f92))) (q (q (w 0x24444d98ddc8ca7 0x33f4174890e8dc7 0x22e402042e99046 0x1b2c0358cb08083) (w 0x106468804080d7 0x327a425ca311045 0x102c026804f00a2 0x14617487b4809b)) (q (w 0x3772174cddd0f55 0x3041ed86790c26 0x24461dc88229203 0x1eb40608379097d) (w 0x15bc1f544bf8f7e 0x151410181ff0aaa 0x150c1b28a7a923f 0xfaa49cc0411196))))) (q (q (q (q (w 0x15542a2820303fe 0x64c02380c687d7 0x330c15a8abd0327 0x11dc6928ed700a6) (w 0x134478785890a52 0x80c0ff80070a86 0xed41f5895d8a8a 0x20c44c343eb9272)) (q (w 0x250c375845f0fe6 0x19f420d84af1282 0x1b5c1b283b50d12 0x150c4ae86d30d9a) (w 0x1fec3d5877d1196 0xc48f83eb0fde 0x80c0ff8041000e 0x38f43d343eb8a8a))) (q (q (w 0x1d6c37d872f0f1a 0x32c0978efc8837 0xa3458983ff156e 0xc94486491f9182) (w 0x10d45d4490d877a 0x190c4fa89a3055a 0xf8433c867b0be6 0x115418580350182)) (q (w 0x3dbc46d49398316 0x25061cb87a691b7 0xde43ba87391272 0x1b924aec7a50f56) (w 0x2a40324987947e 0x15451c83ed07e6 0xdac738406597f2 0x1edc3f687dd07db)))) (q (q (q (w 0x1cd4517886a87e7 0x3cf464280310346 0xa3408683ff1d8e 0x6c1614031904e) (w 0x1122435c0ef0846 0xffc46089e5991a 0x28ce6488a36945f 0x84424980590499)) (q (w 0x116c43885c90b7e 0x32cc77d40598462 0x259a126c19d159e 0x117c1ba830b11be) (w 0x7fc183449384d2 0x26e2183c5450082 0x2a543c585930772 0x196c44e86450cee))) (q (q (w 0x24fc134830b065e 0x16fe1ba83970646 0x19e432c8e370661 0x1ccc3ae83970646) (w 0x24fe089806a91bf 0x164c1dc88df137d 0x222c1cb8eb10f96 0x22fc53e45bf8b7e)) (q (w 0x9fc31c864d0592 0x2a54156839304ce 0x19ec321866d13ea 0xd454086790cee) (w 0x1dfc18585930772 0x1c343b287bf100e 0x24cc21783390b7e 0x222c75888b909e6))))))) (q (q (q (q (q (q (w 0xbba13fc3970646 0x30454d45bf847e 0x7a410087a500ee 0xee462e46398a8a) (w 0x396a46fc397117f 0x3b2a51bc7cb07a6 0x211a51fc3590172 0x211e5c28eeb09aa)) (q (w 0x1ddc522c22d1951 0x153431c87c51936 0x1b4c4ef87c9023a 0x317432f86590b72) (w 0x28dc1918397151e 0x64c66146398f1e 0x6740554193957a 0xb9417b82c08157))) (q (q (w 0x20cc0bf8b2894b7 0x3412b885d0892 0x95e144827704b2 0x7e00f802d026d) (w 0x142016c0af0765 0xf4c3f5836f1a72 0x1fe45ec855280a3 0x65c0aa41379a72)) (q (w 0x3d3a0aac23303d6 0xef473842598b52 0x27f4290824484ef 0x2045d68aba848b) (w 0x19e432c8a8e8767 0x2cc41de8a6c8aa7 0x15442c148338a72 0x29b6334834093fb)))) (q (q (q (w 0x228e1cb83231145 0x2b8a53ec3ff0891 0x170255dc4a30802 0x11fc3e14acf9722) (w 0xf044c24ad78f7e 0x3041bc83e0930b 0x30fc5538a9495c7 0x16642478990952b)) (q (w 0x1ee41f687a4954f 0x259c3d643ed8f76 0x195c5124aeb8f62 0x2c061cb8aed9502) (w 0x15e251cca3905c9 0x2b40334b11845a 0x240c3e040438086 0x1fc2033c80b0fe2))) (q (q (w 0x1f8c3e987af0766 0x131c41943b39022 0x240e3eb87a71a62 0x24063d8836f1201) (w 0x15da594c1ff0381 0xc0c2c34b5b8a6e 0x1f825b4cd250b0a 0x39a43eb4b6f9ce6)) (q (w 0x173c1fb8eaa970f 0xfa42a14bad8c26 0x2fe658787d09793 0x6ac5fc8e671b39) (w 0x180c5fcc1a9041e 0x1ca2610ca030b8e 0xeae2a7856b0756 0x271a394c2391915))))) (q (q (q (q (w 0xe5419985670a42 0x271e1348aa106ee 0x116c60d88771a01 0xddc4e383950666) (w 0x271e2a782691542 0x1e946ee89430a85 0x213403b83d3138e 0x16dc301883f0c12)) (q (w 0x8340cc8b0f0c16 0x1ec24e3cb2b0756 0x2482550c7830402 0x153c2b3842505d6) (w 0x26a260dc4010946 0x109c212812f05d6 0x2ac45f989ee9353 0xaaa5f9c7b70b66))) (q (q (w 0x16d432289a3131a 0xf1462c498d88c2 0xc947014c599916 0xa45fd872e98d3) (w 0x14f45e94bfb804e 0xf2c1e48c8a97a7 0x96c643847a98eb 0x31ee2a884a5094e)) (q (w 0x11c4643804704b5 0x31ee2a88c7b08e6 0x19b461a84650725 0x11961cd85210d9e) (w 0x2dc0f2828d19a5 0xc408688270bc2 0x3c8c64540319e7a 0x2cc22f0c2370472)))) (q (q (q (w 0x45a443c8f5110e 0x12b45ab4b318196 0x32467778a3e991b 0x2dba649c19b0f51) (w 0x3c446454c9f83fe 0x328e1e483cb0512 0x8dc63b85290b09 0x3c8c6658c8a994b)) (q (w 0x20644018755021a 0x322c11c85848eab 0x1512401cca50a52 0x32842c28caf83b2) (w 0xec7844cb19266 0x200c6588f230402 0x102402683ff0eaa 0x2f32401cca50a52))) (q (q (w 0xdbc1db80c10736 0x1f9c3ce87f51036 0x2a9c689855a979b 0x201422e87889963) (w 0xedc53d8cb09967 0x1fbc22e877c9963 0xe6c1b78cb09973 0x32ee62e87929963)) (q (w 0x280c5ec87051962 0x346c5e68cb31972 0x161459583b50a9a 0x78c46681e90b12) (w 0x6943aa8239010a 0x24cc5f388ef125a 0x1c1640188f9194a 0x1d5632e8bb71cf9)))))) (q (q (q (q (q (w 0x1fac6b787930ef6 0x1f3443787e09007 0x1eba5f3c77b0f76 0x7c403d4ca59bba) (w 0x3aa41fb8f730766 0x1b9c30385cf0b72 0x6640d489d90dc2 0x15bc51e8cf116de)) (q (w 0x165c3d5407b9406 0x1ec72681c70dda 0x1ee2b78199147a 0x271c3018b1f1b35) (w 0x1dc10787b5035a 0x1eb43d38afb03ee 0x664397875b0df6 0xece501856f1562))) (q (q (w 0x25842d6814307f9 0x82c52a80010b52 0x101c59f400185b2 0x13542698c8a87fb) (w 0x11b6236844489a7 0x1b611f806d0975 0x26b225dc3270045 0xf5a26ec05709ba)) (q (w 0x107c38645a99e4e 0x201c1dc87ee883f 0x1ef41dc87ca8ddb 0x2bee1dc87ce935b) (w 0x11b258fc6b10a05 0x11b620382e304b6 0x1f1a26ec40709b9 0x2daa59fc7d906ee)))) (q (q (q (w 0x28fc1ad4b6b8a66 0x14c5154a3f86be 0x96c23a4a2b996e 0xddc60c88409963) (w 0x4645a54cb38646 0x7fc5df8053016e 0x16ac5d74cb9833a 0x23fa669cbfd197f)) (q (w 0x338e3ee87cf1e4e 0x20443db868b0f15 0x1b4a50dca1b19cf 0xdac54c4cfd9ed6) (w 0x34060cb8eb69533 0x1fc2689c1971d0d 0x130426380fd088e 0x171c2ba806f07ea))) (q (q (w 0x8cc29d8897107e 0x3ae2037c595032e 0x3456297853100e6 0x34ae09c850b088d) (w 0x41c55e815d1789 0x34544948d2b0262 0x1514403840f1022 0x11f444587cb095a)) (q (w 0x2f161858ae282bb 0x34563fd8d4d103a 0x15a443480ad02b9 0x340461880d9041a) (w 0x1fc68a8bf70f6e 0x1f2c1ca803b17a2 0x22b42ef87fb1116 0x57644e86770cbe))))) (q (q (q (q (w 0x1e547128bc50f1d 0x167c5e24d018f3a 0x65c29f8b9a978b 0x2e6e3d9880b1026) (w 0x28d2689c3fb1a25 0x93c50a83e102a6 0x3042cf8acd004e 0x322a0a9c1f717a2)) (q (w 0x23cc2c38ba30796 0x34c61918d4a9a57 0x389269bc9eb19f5 0x3172007c9e1001e) (w 0x3c3f387930b3e 0x3045bc8336801f 0x1e7219bc26900ee 0x25dc51b83371602))) (q (q (w 0x167c3e243379a9a 0x1edc1918e5092ef 0x30146984b798f1a 0x128425689c89a63) (w 0xa94106856908fa 0x28c61883d90546 0x21342ef88ad0cee 0x2a3c32d865f113a)) (q (w 0x165c03b80c10f96 0x2b145bc8d311c96 0x7a408e888b17ee 0xa8e2a183650a8a) (w 0x1e9c0e38c050fb9 0x150c1b282a30f9e 0x2002151cbf7023a 0x1ff2152c7c5144a)))) (q (q (q (w 0x272640587c115da 0x2102576c9c30075 0xea40364b798ec6 0x8fc5b883f100b6) (w 0x161c6db84df05ee 0x1b62a68c8913ee 0xea62558c790755 0x21b21d5c5a90f9d)) (q (w 0xdfc03b87ed1562 0x151410085430f6e 0x22e43d18b2b0ff6 0x11f454a45a98fba) (w 0x21b60c58461141e 0x12e409f8eeb0321 0x1e2c5ab820301de 0x1e8c27983ff10da))) (q (q (w 0x64451288068323 0x19642f9864313ea 0xec5e286790cf6 0xa5c27983d31a9a) (w 0x11120c8c3730616 0xa2400d8ef314b6 0x6443e585a906fe 0x32a20c8c4f307a6)) (q (w 0x1a042dc86c5040e 0xf4c6a68a3d07b6 0x62c060837509e6 0x30520c8c78b0322) (w 0x222c6784207843a 0xca425d4a0f95a2 0x11ec17182ca8977 0x14bc19382e388e6)))))))) (q (q (q (q (q (q (q (w 0x20e60cd883894b7 0x1e441de839f1229 0x2a563d1878d0f26 0x1f9c040836b110d) (w 0x32045674b718f66 0x3d5a567c6270da6 0x34847614c058976 0x291e7638449148e)) (q (w 0xc4c5ef816f08e9 0x19e20b7c50f0a22 0x33423a44898912 0x31e61e38c8a982b) (w 0x34ba5b9cb731789 0xbac55d4c818a9e 0x153c254856710b2 0x2aee7b18baa8953))) (q (q (w 0x34c6200854f1ac5 0x2bc0248169084d 0x1004251888d0ace 0xae401d4d3b8a9e) (w 0x360e73c85490852 0x363e200849f084d 0xa0c0c782f71181 0x5bc6c74d9d9ebe)) (q (w 0x21fe1dc887e82df 0x1a046dbc5b91d69 0x83473d4dc99a7e 0x159c2b5887108fa) (w 0x37245e283950732 0x7b4381875f0e6e 0x34fc3eb87a70f22 0x1f742a687cf0182)))) (q (q (q (w 0x3c9c69f80c110fe 0x1f4c3eb84550f9e 0x244c4d1487f8f72 0x16142758b769b93) (w 0x2eaa6f9c54d0b0e 0xf1463c4bab88c2 0x16786800518f3 0x58c2b68bc90a31)) (q (w 0x291c08980f302d2 0x21dc0038545040a 0xffc25684271656 0xac61588cea9793) (w 0x8a675c4b91ea1 0x12e43894dff80f2 0xb8271bc5690ad6 0x12ac4468011015e))) (q (q (w 0x712008c54f0946 0x18b203cc1a100f2 0xc545b242e18e26 0xc563898b410ada) (w 0xb82316c54d1c6d 0x18b41108223096e 0x67c0d080228443 0x3d740ba80c685c3)) (q (w 0x12b42a185bd062a 0x58c0634315991a 0x84216417582ea 0x89449081690806) (w 0x12b42b380af0e1e 0x29f2010c4ad0ad2 0x9d45e48253025e 0x109c2b6870f1c9e))))) (q (q (q (q (w 0x150c2568529084a 0x15a2010c0210a8a 0x27620b4c56714ea 0x16f62cb82759806) (w 0x12da316ce710fcd 0x12de6448e370446 0x3cc2446c59513dd 0x27ac1e84a75876e)) (q (w 0x27862cf89e087a3 0x10946b18ec917bd 0x29f62a784a31cba 0x39025b2c3970fbd) (w 0x1eba5e4c00d080a 0x118455d495d92ba 0x2c4c17b82e49577 0x27161bf89c50512))) (q (q (w 0xd6c1b080551929 0x2e0a172ca3905ca 0x27d44364b8381de 0x2e0a601c5f30c86) (w 0x3bc5ab813f02ce 0x29420b3c3ff0406 0x26940f9866b0c32 0x2044194a518102)) (q (w 0x35606a8d369067 0x322a254c4a91a75 0x289e62d8c57144e 0x261a5abc26710e1) (w 0x2e0e45983b9072e 0x1b24c3c98713b1 0xbbc2b4406d98f2 0x12ec6ae42ef8ad6)))) (q (q (q (w 0x2eaa646ca051d1e 0x27825b6cb6d0d62 0x7c45b949e1876e 0x299c5834b738182) (w 0x1112459c2311166 0x9c46ea49e593ca 0x299e0118c8b19ae 0x1e0c134837719c9)) (q (w 0x1ddc3bf87790f12 0x259c3c84c958f0a 0xe442bc4cd78f1e 0x1a7c5fa86ab112e) (w 0x11742ca899f0d5a 0xc0c51f457988fe 0xc0e1bf828915d2 0x28fe3ca8e4b137d))) (q (q (w 0x5d67ae8175084d 0xadc7ae83e90041 0x153418a854309e2 0x306c212894d1242) (w 0x12b44ed85110a32 0xfa471681688043 0xade29485430ace 0x8625685190042)) (q (w 0xade25682b70a31 0x1e8c3c982770f19 0xcbc1c4857a84ef 0x171c2db8ee519e6) (w 0x180c3058897107e 0x2ac463882770356 0x2c106808f03ce 0x1cfc5018ced0ada)))))) (q (q (q (q (q (w 0xd947ae887707d2 0xc542a2854303d2 0x99406c89210a5a 0xadc2128427129a) (w 0x135426c818102fe 0x1444260802100a6 0x862568c1b0a32 0x3cc5a0800d19d9)) (q (w 0x109418a85450266 0x84256842702c6 0x1e9c67989a68357 0x4cc0ba41e78f9a) (w 0x6ae0d58542856f 0xb9c21681331681 0x2bc0b2804905d6 0x14a42a285670ad2))) (q (q (w 0x8625680210356 0xb9c5a088b90449 0x5a2099c0af008e 0x1240b2851907d2) (w 0x15a405785430266 0xef43f140498ace 0x1ec460e87f2815f 0x10c0688c328267)) (q (w 0x165c5f840439a46 0x149c37086191436 0xfcc02181950b9e 0x3466888a3d1406) (w 0x15ec0e38e2f19fd 0x173c3708ab11436 0x2884293861919ce 0x339c6d483b91a22)))) (q (q (q (w 0x149c2db86190656 0x5966888a210c02 0xc8c0d5c1c71b21 0x20fc6d442259ee2) (w 0x106450b868504d2 0x1fbc2cb84be85cf 0x344451081ab05ce 0x66c3db42e79262)) (q (w 0x65469180d905ce 0x3441bf822502ca 0xd941ca83071442 0x99413c892481a3) (w 0x35d43918a290b62 0x18642db866917e2 0x33bc0ca85270c02 0x1a478d42259442))) (q (q (w 0x67c0d08023044a 0x10c16685310a66 0x4745b48a030706 0x11f40ff88b901a2) (w 0x16c1ca88690966 0x12d401084a111ba 0xd942a281e90092 0x222455140438a86)) (q (w 0x1a61fc8de280b7 0x3463fd83d50fb9 0x313c3c183f91d0d 0x1dcc59d878e844b) (w 0x1512166c2250f36 0xbae02182e7840a 0x1df43de8f071289 0xdfc19c87f30f2a))))) (q (q (q (q (w 0x1a3c4568bf8862b 0xf5622f80df0832 0xee41348c7d147d 0xb343ea43e98f22) (w 0xb3628d852107f2 0xf5622f83d507d1 0x10663dc85970c71 0x1de4118859715b1)) (q (w 0xb341ea44ad8ee6 0x3872166c0d1095a 0x106416683d58b2e 0xdfc0688365062a) (w 0x23741ca847d023a 0x34625a80210942 0x384a25fcf490a2d 0x16c50844d594c6))) (q (q (w 0x16c50c87ec80b7 0x13c674287a280b7 0x12b429c8c4f0f25 0x1f7a278ca6509e2) (w 0x13c627887fb0a72 0x9e46478bff0891 0x1304284805b0a33 0xd9411681d9097e)) (q (w 0x2ffc0ee844880b7 0x14242698c8f017a 0x1340ee80728a43 0x1114225885d0a5e) (w 0xba0ebc1d70a42 0x21606b802f810a 0x110c0a480bd1e8e 0x145c49e84d30882)))) (q (q (q (w 0x75c14182b50566 0xf3426a84f100b6 0x280c07d81e9147a 0x2ec2c2405b8706) (w 0x134450083111916 0xe0c02d81dd999e 0x23741ca84b301a2 0x150c05680a90042)) (q (w 0x1514175804303d2 0x12425084b510d2 0x3460cc87a280b7 0xcf2188ce4d095d) (w 0x199433e83110a32 0x14242bd86e10dca 0x8b40ec84bf0982 0x2f225fc38306ca))) (q (q (w 0x110c2208149010a 0xad428b893d09a6 0x34425f81d70506 0xe0c0ee8a3d079a) (w 0x2a446e83950966 0x8407d8543015a 0x21a42a282eb0086 0x65402484a1096a)) (q (w 0x21602d851f0a4a 0x12b422f819907d1 0x4747698e130832 0x147c6e2808506fe) (w 0xe5423e805b0a4a 0x12d401084a111ba 0x10c2a183650092 0x71c0cc822480b7))))))) (q (q (q (q (q (q (w 0xc5470980cf1c96 0xf543f740858706 0x1ef44d787ce8153 0x1ae43c741498fe6) (w 0x52425682cd0f82 0x2142928f710152 0x3b4a042c93106ca 0x216042851d1a32)) (q (w 0x201c4088dcb1dbd 0x38d20a4c7a30f16 0x17e456683111646 0x1a3c33085dd0cfa) (w 0x215422986850d1a 0x165c5bd41d7947a 0x1f4c3f887e3044b 0x1df41128778856b))) (q (q (w 0x280c15a81d70ef6 0x5240548a3d0e7e 0x392c5e087988293 0x11f4042837f0292) (w 0x7a425a88dd072a 0x10c2a183650a8a 0x21602484a10042 0x27ec18e414980b6)) (q (w 0x128446e838283af 0x150c02484b50042 0x180a112c149023a 0x1d144048d890c96) (w 0xad651087110ece 0xb363c986b90ef5 0x251a175c1991841 0x27fc342827912c6)))) (q (q (q (w 0x1cac37b84530c96 0xbac3cd87730eb2 0x6c50182cd0a7a 0x1f8429e82ea859b) (w 0xad416682eb8f2e 0x16141da84c10a12 0x11f41028239125e 0x128451081e9072a)) (q (w 0x13642c142b59406 0xad4188cc8b079e 0x52408e81d7044a 0x128425a88dd00b6) (w 0xd942a280210092 0x27da02dc0430a86 0xf620a4c5850176 0x9c4ab806300be))) (q (q (w 0x8966bd898108d6 0x8b46f1839108d1 0x376c11283b50b0e 0x19c42db8acd1d52) (w 0x198c33b88ad0d46 0x173c30085d70c22 0x33bc0da85270b86 0x52426084d11442)) (q (w 0x4740eb8a030622 0xd940f4839508fa 0x15141008c710a86 0x8446e805b0086) (w 0xad602484a1096a 0x1d0c13b807b07e5 0x385203dca03147a 0x1f3c41883f90646))))) (q (q (q (q (w 0x3dd429d83b90fe6 0x2c3218ec0210dda 0x1f747b88e0102ba 0xa8c1da831d0f46) (w 0x31c415a807b06fe 0xd94021805b0402 0x23741ca85450a86 0x12425a80210942)) (q (w 0xa8c1da815c80b7 0x1f747b88ed3151e 0xe5401087a30ff6 0x31c418e415d9116) (w 0x3baa15ac3950402 0x5cc0428115009e 0x31c102805700a6 0x151402d8049096a))) (q (q (w 0xad4151404f8086 0x23741ca815d009e 0x12425a80210942 0xd9402185451116) (w 0x2a8c743404f8a86 0x4563c987cd0fbe 0x4520aecac30f2d 0xad626a84f116c6)) (q (w 0x147c06781991c95 0x9e4039807f056a 0x14bc2988409009a 0x5c4775844b07ea) (w 0xc1c46a81e9018e 0x21a405683950a8a 0x13c501805b0a16 0x12425084b511ba)))) (q (q (q (w 0x1ea026c0850042 0x2fdc2a1804306ca 0x128446e804f009a 0x10e02484b50042) (w 0xf3c0638bf716d1 0x16144fb814902e6 0x16c2858043023a 0x12d4250802111ba)) (q (w 0xcec11240438092 0x4546ed85b1039e 0x173c35086790ce2 0x180433485b70c32) (w 0x22b475485df159a 0x3aa41cb8c710a4e 0x1366388527115a 0xed43c989a50f19))) (q (q (w 0x134116892f161e 0x22b430c86691cae 0x288467785270c02 0xc440a484c109a2) (w 0x280c5b48c710042 0x31e4497404d823a 0x3ba40c6404f99a2 0x229c2c1405b98f2)) (q (w 0x128423e804d00b6 0x21a42b580a7041a 0x10c6538bf70092 0x150c1b2854503d2) (w 0x10744e7863a809b 0x2167b987b680b7 0x2b630085b71509 0x9c05680370f1d)))))) (q (q (q (q (q (w 0x3aa40ad8085039e 0x177c4568619159a 0x34442e785270c4e 0x38a01bcab118e2) (w 0x56c02d8a8f029a 0x82c08085e90bc6 0x21340428ea9039a 0x189c45686190b6e)) (q (w 0x149c30085c30c3e 0x2b65588c710b9e 0x380458788a11619 0x2a72071c7a30fba) (w 0x40663887ab0b2e 0x3b5401b842f0159 0xde6388527115a 0x3b541fc8b0f0fa9))) (q (q (w 0xd3c22440ad82ba 0x73403f80fd017a 0x2b4301883f039e 0x28844948be91916) (w 0x40429d803707ea 0x11f4010838301c6 0x31c409080a7041a 0xd942a281e9194e)) (q (w 0x2ac411e84a10a86 0x10c2b58bf7009a 0x3b9a01bc04910d2 0x31c441f85c700d2) (w 0x180c4848ea880d3 0x1d0c08080690c46 0x8401b837f0b52 0x150c6538c71041a)))) (q (q (q (w 0x2ac4250854503d2 0x10c2b58bf7009a 0x17ac21940378092 0x25d45088b271102) (w 0x91c1f8805f076a 0x3f478981850a1a 0x189c090847d1072 0x2c3c3c640bd8b9e)) (q (w 0x16c06c814d017a 0x82c7728e57178e 0x187c30c8669109a 0x173c29386010b86) (w 0x11f46bb8ed5015a 0x16e558874318e2 0x171c0348c3d1dcd 0x1d0c02d8603107e))) (q (q (w 0x8401b837d1656 0x329c63880a7041a 0x150c1b2854503d2 0x2fdc0268ab10942) (w 0x12443480430ad6 0x150c1be8a02806f 0x1cc011405b806e 0x1ce2b18ea880d3)) (q (w 0x14742bb8323038d 0x181c03940a79ee2 0xa8c0538c710dc2 0x150c1b2807b041a) (w 0x2ac402d80370042 0x2fdc2a281e9009a 0x1ce0218ca70ad6 0x222c03983870639))))) (q (q (q (q (w 0x31c4010807b1ee2 0x12842a18365194e 0x1240218bf7009a 0x1e5201bc05b006e) (w 0x38e43b9404d9212 0x1dca02dc7790ef6 0x66435f40738332 0x1e4429c89ae814f)) (q (w 0xfe422f89510f26 0x232205ec0a700b6 0x14e408ace670332 0x1e3c3dd87b9031b) (w 0x280c0f483f9017a 0x19840008dcc817b 0x27c45ca86030b9a 0x2cdc531819917f2))) (q (q (w 0x1d943cb87d10fc2 0x280c05e870d0e82 0x150c1b2847d1b4a 0x12425080210ade) (w 0x15ac1068ca7006e 0x8c42a281e90086 0xfe470887f2817b 0x165c72d41cd82ba)) (q (w 0x399c02642258f72 0x208434788ad0b72 0x3c1c3ea404d84d2 0x12b422f804d0f22) (w 0xdf418a822507aa 0x11f4010856f017a 0x15ac1068ca70942 0x150c01b80490086)))) (q (q (q (w 0x3a82026c54503d2 0x2f6010837d023a 0x2e240278ccf0e51 0x2f450183831da6) (w 0x329c0268021040a 0x150c2a280370086 0x1f741cb8e06809b 0x1f4a027c7fb01a2)) (q (w 0x1ae406f87f11146 0x2a3c3bc411d8332 0x182c2db811d0efa 0xb3208ec19917f2) (w 0x1e443ca8799072e 0x1ff208eca21023a 0x37c451424785d6 0xed408e82468547))) (q (q (w 0x8e42608509125e 0x7741888a210292 0x13c66780c703ae 0x12d4250847d0042) (w 0xdfc1b281e9041a 0x150c02682051656 0x329c2a280490ad6 0x732027c0370086)) (q (w 0xc8472440c78a36 0x33c72581c70332 0x3934504411d8ade 0x4762b7811d0f26) (w 0x1e4c3ef8e4d1c31 0x31c08e8a650a72 0x13c2b7811d89aa 0x150c026837f1656))))))))) (q (q (q (q (q (q (q (q (w 0x12840218ca7006e 0x1e0a01bc0210092 0x1ea021c7b114a2 0x150c1bf836517ee) (w 0xa8c3ee40499656 0x201c3fd80d10f16 0x84024811d0f46 0x15140f4854f0a9a)) (q (w 0xdc595854306fe 0x165c01986948093 0xfcc0d58f411406 0x7fc45c8307193e) (w 0x2cac5018a3d0092 0x153c2a6802106fe 0xdc2a183650a8a 0x6d43088d748067))) (q (q (w 0x28846cb819b1c1e 0x1c45c8b2f0e86 0x153c2a6802103fe 0x150c1c1854503d2) (w 0x12601b8a030066 0x13671d8c8314b1 0x13e1fc80a71421 0x9e419e8cc10ccd)) (q (w 0x1ee223844501fa 0x13403d84c1009d 0x21bc4a48539077a 0x153c6d283f90a52) (w 0x124118845f006a 0x150c1b280331406 0x8401b854503d2 0x29946e68a52809b)))) (q (q (q (w 0x280c2a6804d0f22 0x153c0198da507f2 0x15140f480490042 0x83c02d404d806e) (w 0x124026877300e6 0x171a026c54503d2 0x180c2e686610002 0x83c5fc8aaf13e2)) (q (w 0x298c59b819900ee 0x1e5c3e887e10462 0x13438687410eca 0xd9450180490a9a) (w 0xdc2a281e90a86 0xfe40c640018042 0x1efc3c787bb0f72 0x1242a78da50002))) (q (q (w 0x15140f480331406 0xeca000c021006e 0x13650183bd1316 0x2a8c03b820f118d) (w 0x1d0c13b804d0f9a 0x840008bf718e2 0x15140f4854f0a9a 0xcc2a1838306ca)) (q (w 0x602480371406 0x3804026c20f13e1 0x1e8c3f680d10fba 0x153401080490002) (w 0xcc01b854503d2 0x3dc410780e28003 0x2a2475440498f46 0x173c2e386270c06))))) (q (q (q (q (w 0x180c44b8132809f 0x83c02780ad07f2 0x2982027c53b18e2 0x1e540ae8e4b0772) (w 0x13e29d80a9009e 0xc8c3e7820f02b5 0x2ac4080804f18da 0x7a45fb8c710092)) (q (w 0x1262a183650a8a 0x227406f8677147d 0x117c134832f142e 0x12b411283b9072e) (w 0x1ef44378794809f 0x2a22027c04f0efa 0x1f3c3bc86c911c6 0x31c027805b8f22))) (q (q (w 0x16c3e8404f8152 0x12405e804f0646 0xd942a7854d0042 0x150c000837d0066) (w 0xe5c0b24049806e 0x2ac441c819b192e 0x13e1918d111442 0x1eac2cb83970259)) (q (w 0xd44f3405b809e 0x38043db878b1022 0xc1c558805b0f96 0x16c02787ac80b7) (w 0x6ac3ee404f860e 0x7fc45c8307009e 0xcc000837d0092 0x7a42a7854d0042)))) (q (q (q (w 0xdc2a183650a8a 0x1f841928b6e8003 0xce3888b2c8043 0x1f7201bca210369) (w 0xc8c3bc4049846a 0x16e19187b8809f 0x172a03dc3230fa5 0x29e3ae86ff0e66)) (q (w 0x333205ec22f1071 0x1c3c0b440c79a12 0x2a3c3c740d18ad2 0xbfc4c740e384d2) (w 0x2ec1e78b6905f6 0x101c5ea84db1416 0x68466489e48203 0x33646d3411d833a))) (q (q (w 0x2e0c29d8dda825b 0x396c1858323072e 0x1be409785448267 0xa241ff828d02b7) (w 0x3ad447189ce82cb 0x6363c88d3f041e 0x2ac4729883b0109 0x23843128603112e)) (q (w 0x23843128a86810b 0x71e1cb8d008357 0xf2c2c3822d0356 0x1304042854d0d76) (w 0x19f41448001031a 0x228c71240858c16 0x7a4100818d18e2 0xa3c223803b1456)))))) (q (q (q (q (q (w 0x1be406c80ef02ca 0x21dc14483ff051a 0x2d5c12741cd8002 0x1a0432c85b9065e) (w 0x1cac1cb83e10cf2 0x3044de8c6d0eb2 0x8bc1858c711aee 0x1e3c63889bd0f1a)) (q (w 0x2144de879d03af 0x6346388eb1039a 0xec51581e90402 0x3bc0b2828f088e) (w 0xffc14686f901b2 0x21600088770512 0x1c241918b1712d1 0x82c0a1873d0ec6))) (q (q (w 0x182c10785cd0b6e 0x3ce43ca87f30c06 0x6340428ad11d52 0x36443b8c8118e2) (w 0x7a414686f901de 0xec0008a2b0402 0xa3c1ff84470512 0x1534768408582ca)) (q (w 0x69c33f853500aa 0x69e753818c82cb 0x59c096816502b5 0x12ec181803b1902) (w 0x230476788270636 0xffc00080850892 0x1fc45468798810b 0x56e547879a825b)))) (q (q (q (w 0x19dc1f0888b0c79 0xdd41cb8a8f113a 0x37843f9879b1b56 0x21fa0b2c0011026) (w 0x222c5c387d51d62 0x21dc0c680d91cba 0x3a9c04287d30002 0x3a941018aec831b)) (q (w 0x1b8432c8132839b 0x355c55889ef1a06 0x2b442b785971a16 0x2b640eb41338002) (w 0x75a0eec607045e 0x171a0ebcc71137a 0x34140d583fb18da 0x189c0eb8603045e))) (q (q (w 0x6ae5688c7103ba 0x4b20eec8a30f39 0x182c28e853f0b6e 0x2b442cf81d70356) (w 0x22da0d5cc7103ba 0x14fc2dc8b9b1c4e 0x2a3c743865f0b6e 0x75e0608323072e)) (q (w 0x14fc5d489f50b85 0x38943ce8be30f1e 0x6140eb8c6d0f32 0x36437c813907ea) (w 0xec64081650356 0x31c400088771116 0x2140e681f1031a 0x61632b8bc48273))))) (q (q (q (q (w 0x1e343d28941151e 0x63444581390f66 0x4e60008085039a 0x5cc0878c850045) (w 0x270c01d813d196e 0x1fca087c0010402 0x171c44583fb1902 0x1eac29f86030646)) (q (w 0x31c43f88ea90f9e 0x21dc08781cd0272 0x22ec307410f810a 0x1e540cb81f11d52) (w 0x7343d5853f0f56 0x2143f8810f01fa 0x344a09ccbf710ee 0x3dc440b87a3072e))) (q (q (w 0x4f668887b70fba 0x101408f8e0b1cd5 0x15342a2812f0df2 0x4e4087888b027a) (w 0x47e0428bf7039a 0x73443b81330319 0x4ce09c808517ee 0x4ca09ec40519c1)) (q (w 0x320208fc11f1116 0x43c72e812f1386 0x222c5e287c0821f 0x4b41cb889d0cee) (w 0x47c40587d300f6 0x4e45fb81cd021e 0x43e000808510ee 0x2ae75282030155)))) (q (q (q (w 0x1f0409683970309 0x202c3e987f100f6 0x4ce1168c9a823f 0x317451b81530a9a) (w 0x2fdc5cd8bc50b3e 0x16e42ef85b715a2 0x21dc1cb8d010cbe 0xec055889d0cee)) (q (w 0x4042810f0806 0x1e546e289bc8273 0x179416385ac82a7 0x3b14234814d01ca) (w 0x54c06c842708fa 0x1d8c41b879503ee 0x22b409c87f50e12 0x104432a865f0d3a))) (q (q (w 0x47c0b283fb0242 0x43c201803b0156 0x4e60008877010a 0x274c29f8bf70f55) (w 0x11a4162826304f2 0x54c30486970d46 0x10a421280d908fa 0x7dc22a833304ca)) (q (w 0x20dc3de879500ee 0xfec56883270fea 0xec055811f02ca 0x21dc042810f0806) (w 0x25620a6c1390002 0xcbc33d826513ea 0xe5c18584551a02 0x38943ce8be30f1e))))))) (q (q (q (q (q (q (w 0x47c09c814d151e 0x43c201803b0156 0x21dc5688001010a 0x2fdc43f41398646) (w 0x1f3c5c387d51d62 0xec055811f0272 0x100c000808510ee 0x2e404640ab821e)) (q (w 0xa04100835b06be 0x3400589c306fe 0x954698400b864e 0x2ac2518e5d084a) (w 0x2e08784030016 0x2c008c0110951 0x2ae51b87b8811b 0x1f5205cc5371425))) (q (q (w 0x335c3cb410f82b6 0xd242a141398f3a 0x12ec620831a829b 0x2ccc2df80d082a7) (w 0x34240a982e682b7 0x59625d852b11e6 0x636684828f131d 0x59629581651a55)) (q (w 0x1dcc3ca89390f1d 0x37ac3ed41ab8f3a 0x7363da87a10ff2 0x536295814d0b0d) (w 0x3aa429f8e45021d 0x1b3432c86071bb6 0x31c40e688cb0da6 0x43c3f941d797b2)))) (q (q (q (w 0x1f6c54787f8821f 0x2f143e441dd8f42 0x219a112c81b0ff2 0x1efa11ac20f1cca) (w 0x1154723844f027a 0x1fe453f87da848f 0x16842dc815684ab 0x27444ef85cf0db2)) (q (w 0x2fec4248255043a 0x181c32c8bd9032e 0x32ca0abc53f0c26 0x1e3c3d08b73043e) (w 0x1bdc3ce87950f22 0x7c40ab87590e56 0x55e32c8bd91bb6 0x1e8410989d51761))) (q (q (w 0x9565ec87911a02 0x19e436988cb0449 0x8b418f815704c7 0x55e68d811f17b2) (w 0x8d2131cd1b04c5 0x1304131860717ee 0x340c12a8583048e 0x55c6848a270792)) (q (w 0x534116811f1a36 0x14ac25d832702ca 0x2d243ca415797b2 0x14fc74342358b3a) (w 0x8d43da87a10ff2 0x398c3ed426398e2 0x8d4131880e84ef 0x1e6211acbd904ee))))) (q (q (q (q (w 0x75c131c7d31692 0x28840f48235039a 0xc64173813d0a8a 0x34242a183650692) (w 0x5940a68157113e 0xc7c29584bb064e 0x1ef451687ee82af 0x73654e8ad90a7e)) (q (w 0x180c0e681c71d51 0x2a7429f85c70cea 0xd242c141c798e2 0x534046854318aa) (w 0x736000852b02ca 0x2dca0e3c1c7023d 0x1eb43df87ef041e 0x75e1fb8dd91ed2))) (q (q (w 0x8d60f881f70f19 0x340c08f81d7038e 0x14fc0eb8dec838f 0x1f3c3d38791150e) (w 0x91c23e81cd038e 0x31c46928d0301a2 0x12ec193814d045a 0x408f831f0a56)) (q (w 0x28b20e3c16502ae 0x115429f81cd87ee 0x1ef43d587f50fde 0x14fc22781cc83af) (w 0x25dc2cf87b31002 0x31c4068847d03ae 0x2c0008d3f023e 0x55c29581c705ce)))) (q (q (q (w 0x16fc59941c782ca 0x1dc5a28b0e83af 0x2c3a123cdc5041e 0x375c13bca8f1142) (w 0x76c2a342818b3e 0x66414041db86c2 0x182435188788503 0x371412383fb1d52)) (q (w 0x389456882810fe6 0x27e452b42819a7e 0xa8e3ca877d133e 0xad67158af5181d) (w 0x1adc2dc8a871cb1 0xa0468182a3056a 0x13040eb800b1d3e 0xf24068858308fa))) (q (q (w 0x47c0e38d09144e 0x53411681570002 0xc7c29584bb02ca 0x31ac692829282af) (w 0xc040ed41c78782 0x26142c181c71a12 0x5340ab837d0782 0xc9c25d852b02ca)) (q (w 0x1f4c29b8d46829b 0x21bc40241578fba 0x1dca0b2c7a10f12 0x3bea0e3c1f703f6) (w 0x203a0edc5330a5e 0xddc5a4428195aa 0x156a149c7c50f3a 0x19643678cb3043e)))))) (q (q (q (q (q (w 0xee451f86790cee 0x1e3c3d187a106ea 0x1cac37b87950f22 0xa8e69c8bd90eb2) (w 0xb1632c86d31195 0x29fc0008d3917b2 0xb3600082a317b2 0xbae73f85ab14fd)) (q (w 0x2f64166891118b9 0xb3600082a31a72 0x2bec3ed8a7b13bd 0x2f6475882cd0fba) (w 0xb3600082a31a72 0x277c03b8ad1197d 0xa8c16687cf0ff2 0xc7c0008bd91a72))) (q (q (w 0x277a166c877029a 0x91a188cc63197e 0x21dc3e78ad1063e 0x36400f80d6848f) (w 0x1eac0d78201020a 0x197c037884d115a 0x116c19986550cb6 0x14bc0058f691062)) (q (w 0xec25d8533063e 0x1fe40fb87f50f7a 0x1fec03b8ad10622 0xb340a68d4d0f9e) (w 0x13fa00fc24710ee 0x22743578333124e 0x36448585f10be6 0x2a40468aa90df2)))) (q (q (q (w 0x1df4230818b10de 0x2b4418887f9003e 0x1f3c3de87f500ee 0xc9c18f852f0ff6) (w 0xb3443b814d1a9a 0x2eac721890a803f 0xc2c1cb8ae280df 0x197a082c89d0cee)) (q (w 0x6be03b8a6b0c36 0x6bc766806f0ef1 0x1bc46f87d680df 0x2a3a037c1c71d62) (w 0x1bc3ee881d020a 0x152439a820480df 0x3b1c1a5835709da 0x1bc74f8449088e))) (q (q (w 0xc7c29780d91be2 0x2ac19483270976 0xb3443b8d4d003e 0x14bc04686f9029a) (w 0xee419b406f864e 0x10543eb408d872e 0x2a40468afb0ef2 0x35340558eb11da6)) (q (w 0x1f6c5e583aa8153 0x353445f8bd915f6 0x1f72082cbd91d62 0x35345ec810505d6) (w 0x3d642a98d14820b 0x2c03741af8fba 0x21dc166801f020a 0x2d6a037c31f029a))))) (q (q (q (q (w 0x80408f8c29045a 0x225c60e87a703b6 0x2bec06083df0cea 0x1bc054808d1e4e) (w 0x7c75880ab035e 0x5346a684bb063e 0x1dca00fc2cd10ee 0x2c33c867b1806)) (q (w 0xdd41cb808d178a 0x1e3c3d182a30616 0x7c3ce87950f22 0x21dc0a6852f1a9a) (w 0xd2c2a4401f859a 0x1b4a037c4bb0636 0x7d4339821d169a 0x1ecc76c87b4811b))) (q (q (w 0x2a628d853b0f4a 0x1e6a055c59f0d21 0x27a2082c773116a 0x11840c5847f1e5a) (w 0x20429d86f0829b 0x91e146885c835f 0x1f2c40384930f15 0x1f7440b881d0ff6)) (q (w 0xb365ce8d5a8547 0x3bb44038e0119d1 0x280c3db819b103a 0x2072175c743102e) (w 0x1e6a18acd4d1caa 0xc6e3f987d515b2 0x259208ec19f0239 0x58c07c431d88b6)))) (q (q (q (w 0xec07ccb43129e 0x80462989c31e16 0xc0e18188ee866f 0xcee3d583b70f51) (w 0x3e2028c0510ff1 0x6a418a40f98402 0x117c2b2433d87a6 0xc0a1a4c39704d2)) (q (w 0xa2477987310976 0xd8644588188697 0x20621c3c551144d 0x234470243ab8a86) (w 0xeac1c087f5072e 0x20643eb83611e5e 0x20645fb8f2e8767 0x3b5a1b0c3610766))) (q (q (w 0xcf43ce43b38176 0xdf41a987f5119a 0x1f9c29d87b31032 0x3b8a19ec81d0a72) (w 0x14dc405851d066e 0x1e743eb853b0f66 0x14e43f38361003e 0xeaa1e6c819103a)) (q (w 0xffc648433d867a 0x7c1e6835b06be 0x202c1b088190132 0x1ecc29c87e70a6e) (w 0xcf619e881d0a76 0x206419e837d0629 0x234440e85390fce 0x207429d87b31032)))))))) (q (q (q (q (q (q (w 0xd6e0ef8a96867b 0x14ec3d988d11031 0x3bbc1ad435f903a 0xc521adced71d8e) (w 0xffc1ad808b0786 0xcf41af801f079a 0x14dc40583611032 0x14ec3d985390fce)) (q (w 0xa34517433d903a 0xcf46bf435b801a 0x46e065811a867b 0x2c21afc37b077d) (w 0x66c4da4227844e 0x1f7402487a70fa6 0x14e43f540498fae 0x29fa1b0c8231a66))) (q (q (w 0x2dc43eb437b8746 0x3acc4d982808757 0x30bc3c04281901e 0x16e46f484c70f5e) (w 0x245c36986d90c26 0x24ac3e943bf8aae 0x34446d880488787 0xa041df83c3073e)) (q (w 0x33d45588d8b1a22 0x1262a281e903fe 0x360a1dfc3b90ef9 0x1221e6c20301de) (w 0x128c24f847d1172 0x1fc40c588b28093 0x20721eac80b0f02 0x2bc48a43e98756)))) (q (q (q (w 0x203c3d787d31256 0xef411987a8815f 0x322c26f847a87e7 0x323220ac551028e) (w 0x98420a82371d7a 0x32e45df80710046 0x3a0425381ff1886 0x100402485510a6a)) (q (w 0xbd46928cb480e3 0x15442c3418f831e 0x156436042618092 0x196403c86d3041a) (w 0x9941388a290046 0x2c203ccd1b0852 0x2d403c81b9037a 0xeb45ec8b7707a2))) (q (q (w 0x16141b2837f1e66 0x128c23e82610a86 0x10047408551155a 0x127c02480710a8a) (w 0x35942ab8eb28163 0x195432c883f0da6 0x224c3e740b597b2 0xdd45f841b98fb6)) (q (w 0x1b042ac86d30c26 0xcbc03a81c5041a 0x2f6405a81b9066a 0x11f443582c304ca) (w 0xaf20decd1b0036 0x2f6403c8423052a 0xd941bf83d11e66 0x2c41168d25037a))))) (q (q (q (q (w 0x128c24f847d031e 0x14d418f8aad094a 0x6c03880490aa2 0x15140f484011d02) (w 0x242c3ba40799656 0x36a46ba8de91bba 0x157c36985f30c26 0x2c66778e9f0426)) (q (w 0x3640618d2307e1 0x13842c080b11916 0xc7c6438ebf08f6 0x15445b481e90a6a) (w 0x16142708c788163 0x322a0dec5510b0e 0x13842c083f10186 0x321c058847b072a))) (q (q (w 0x1f45e48c3b037a 0x127c23e887716d2 0x129c55684a50946 0x1242a885351d02) (w 0x1e42a280710802 0x329413d85b08163 0x19945f88da91aea 0x194c2ab86d30c26)) (q (w 0x12ec6778bd919e2 0x346c5e48535063e 0x15140f480790162 0x3a04251849f08fa) (w 0x1c420080490aa2 0x1f344af899080e3 0x2d643bd40798fd6 0x1df2058c7eb0fc6)))) (q (q (q (w 0xedc3fc87f116b2 0x28ca130c33b0162 0x236439c82958316 0xaf473687b4857b) (w 0x986130828b14ea 0x984058c0b10f51 0x33c468d8f331c7e 0x35b444942619406)) (q (w 0x224a15ec81b0fea 0x1e243be82c3845e 0x3acc1178d4e85eb 0xbd414a880f0ff2) (w 0x9c454f42958e72 0xf4614a895c85eb 0x63c39c82bd05ea 0x11f400d82611a36))) (q (q (w 0x67402484a5093e 0x1c40cf81a10046 0x1eca0c7c8b90946 0x3afc5a7859b0c5a) (w 0xe54109855e8343 0x3afc0d083b507e2 0x160c26082d68343 0x1c8c4b0859b076a)) (q (w 0x32946f48da9163a 0x184c33289f51aea 0x68436986d50cb2 0xe0474f807d1d7e) (w 0x33bc39c8b6906ca 0x9862a181a19406 0x13842c183e70a85 0x22c413080c30476)))))) (w 0x6740c783cd037a 0x1242a88071032a 0x128c24f847d0802 0x24caad094a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980582641),(1,1121528813870424245),(2,9408965504507407949908),(3,1121528813870391477),(5,1139547610292084905),(7,23112782560153013690852703866910971569523290423351),(8,139103993372840),(9,396347557091360773),(13,1376393),(14,14161445013),(15,1121514518876848308),(16,8412679167994082607192),(17,13020446866),(22,138553297830077),(23,873798943896756375),(24,8523427204578330206377),(25,1884262),(27,126039150807004854073573426),(28,15033704606),(29,1638537),(32,1121528813870030941),(33,4746534508208361131866111099986002),(36,9187546031027096690869),(37,27179220998),(38,3210116312180942348338),(39,11274969128),(40,9372081019710214684796),(44,174245675650115957252559911198043689500676),(45,13422452808),(50,69521536635569528060321928),(51,7140002461225744641737884521185368),(52,7748506307153129291924),(53,68915560935102388437794967),(54,347130056145638202142319330822820839465134),(55,9187518998432940753065),(57,98967321206824),(60,41875022619825326087210322322153685012),(61,15435874387),(62,1080978823360118984),(65,152837888065559),(66,9335174024613211070633),(67,1085494519158849694),(70,563012082606710825),(71,117658348609682),(72,41875306786513272397821587230986747974),(73,127243796369430064438878241),(75,188421),(76,136903694672053),(82,10805821589),(83,1638472),(84,5111761500255229164754964839145557),(85,2292184663457153322232154608295977),(86,762641794772776756851008569394),(87,76170813101865928739356774),(88,623991300930485710774141329494),(90,844351277605776249408967409772),(92,8855193830495250866229),(94,4353872999242671775782),(98,131953275011240),(99,77076621919279674402685102),(100,311736201386923460226538691759530721321042),(102,11678343333),(103,9371954894728305049718),(104,1139548160517734580),(106,1126026914798297251),(113,102766074175576428444819525),(114,1315106069726691365),(115,1315106070263595045),(116,8523224523902394065032),(121,810742502202319010),(122,1531292598688981060),(123,1026919682362613922),(124,616563963442741677045356707976),(125,1026919682631073957),(128,9408965506706834194646),(129,6004321182859828947092691524853768),(130,4746529556447687467993549469286450),(135,1531352531200278634),(138,531478637804404789),(139,819750800968704162),(140,1035923583082487970),(141,1035927981128999077),(142,8523413693779246735528),(143,8855473106453605548134),(146,89464680084048367610806308),(150,102767181178422665667059794),(153,140204510535743),(154,12416589961),(155,1144052858851082364),(156,107603253409788055417348148),(158,1031434278851125411),(164,1148557009979555999),(166,34156102462261941607243817),(167,114859537995197537136820269),(169,1121523315238396073),(170,314474550939730096870578503684),(171,76775645018611214795669588),(173,76473782543654718807998644),(174,1053967669210669108),(175,11544125607),(176,9224444022773874507949),(178,623990695213134231860379533385),(179,75264487748623466862289032),(180,1139548160517734604),(183,72846562344939213568090309),(186,72846488526432773200355496),(189,127008761045163),(194,1535789601850622025),(195,1558357077809397842),(198,77077802691061419875950755),(200,345768926677932147230218477579917360537652),(201,72846562290880073174466728),(208,1563334043309201470725499552498101201028057621953682178098),(211,8855446061764754178084),(213,326708294684910532493365005639239317520436),(215,4722938491705206693941),(218,1878065922376876082),(219,76773504597272629678366802),(220,1135030257037328440),(221,2190757759251544668354817846485012),(222,140203504967870),(227,12080971833),(230,292186494105866033488158335026),(235,626473226597632970572810682548),(237,1121523314969731241),(238,1531362426804928636),(243,4746653364356808649832040504131666),(254,1031424932129874068),(259,11363757346091507818532),(266,132506923622598),(269,435582699598886261950160201354664556412932),(272,1148557008570163381),(274,106394770366087586282176604),(275,9298149904034420727956),(276,3911052058432744062980),(277,9298185943824139460677),(282,12215287865),(286,17047216310),(287,1080994218402152605),(290,463918595274367017),(291,130857387614403),(294,9187518998431061680297),(298,76171182081793298365677620),(299,571997215223571449766154379400),(300,4612176969611717165060),(301,13691871431),(303,8449631221636073586838),(305,8486312990565642993720),(309,1387139475112869893),(310,1459221259950293061),(311,1459221260487196741),(314,38690312232140944469360728),(315,436895897126084658),(318,459406749175250950),(319,5152348603290967173475381256396885),(320,623994323835330557705783861372),(325,67707741924590696520155218),(328,963883583378350274),(329,72542928685223894223331384),(330,5111736740244853491698338708160567),(332,871548476862227120909634297925),(333,126450682921004),(334,12987084341976450662417),(337,628946084140253227769073565822),(338,841871770675851543798077947989),(344,114912321380546),(346,500934528083396034280699518342023938367585),(347,4888645091397937381845502875017381),(349,7969898772228406386757),(350,9298240000217699975224),(353,68725986754615),(354,187475323494492),(358,7748459892241065341329863464591422),(360,4722875446256413892649),(368,13020602547),(369,75566645434563580237725866),(370,594278926672842775461981765768),(371,136901412946088),(372,1396239042001764439),(373,628946084140253222271515541630),(374,631424985500184197436768764054),(375,1139548159712133276),(381,9224430507026988785826),(385,9187519004480523354313),(387,9372067518258322251944),(390,54500619714577705414129178072508858374),(392,67704568827900441066381332),(394,1144046261781299312),(396,140203907703006),(397,8634085131777238450238),(398,18777536190792640950409243000085970964),(405,102767107391457365542535250),(411,616563963442885808727046652073),(413,1008923976489754678),(414,76775644793424633673015408),(418,594281949503896141948328329300),(420,32644723813303972547600425),(421,9187518998432269656232),(426,14967005335),(429,8523427204579068395688),(431,1013428127551529110),(432,628949711139009925954925494396),(438,1540287703919812681),(445,12544348973407935283253),(451,140203504885943),(466,58488628272479895562436742142499012612),(467,960756323161247978044495364100),(468,139103993340085),(469,72543445203066807619813438),(470,16913268957),(471,871585957879326427643212660768),(472,1144046262788374758),(473,1040455773703487679),(479,1008898684031328296),(481,138553900974173),(488,5111736740245517637557378274435180),(490,594280740356508393265670570086),(500,76775644946554717584883774),(501,9187564043223293755517),(502,7896107283535029223496),(505,963870384339017791),(510,132506923622566),(518,75566645439072127398961324),(519,267426182052153898518723575881),(521,99139296414993015154343943),(525,819754096751779894),(527,1603406818918072325),(540,7261682063566814223793992525217878),(551,1080973868778971237),(562,126035202730828597627199582),(566,130307900367051),(570,1071986469458493610),(571,1148555909863891142),(580,106691540900119108827775017),(597,139103993299125),(599,871577495398589108745979756630),(600,9335083949870005190812),(603,1139548160047980725),(605,14430134434),(606,76171182126845240645755076),(612,38690312182604646297616434),(613,4649079464414406639622),(617,132507192058014),(622,75566534736074293841854626),(627,968378385838825619),(628,13208440772759567261766),(629,1080995317913796767),(649,8892402629995650195621),(650,4888650045274046749079483991851178),(659,1945619916787433522),(686,1711438235534458972),(688,14020102025498287898677),(700,38387564232379924316930089),(720,3800475159739217780742),(721,521333856164382235238530073498803922583556),(722,459389154841640964),(723,26373832708),(724,1144051208040030334),(727,8486321998865147748406),(729,138550679412790),(730,3481897),(731,3514709),(732,3547457),(733,4722938508749717618780),(734,4686004472810878763096),(736,1769956437951381508),(737,1909591119768469554),(738,1823999633479827460),(739,1860051523867394098),(740,26105479174),(741,1073790980),(742,3383611),(743,1896080320886358066),(744,19608344267834515087767680674813067302),(745,3252503),(748,3449113),(750,3514649),(751,3547417),(752,9408879919619531792553),(761,3449129),(762,257517220538489261081367986212),(764,3547433),(765,1346618072978554884),(766,8855013685959795843113),(768,1927605518277951538),(770,2039865),(771,3449141),(774,29319698135450687801565234),(775,93700015981198792729231398),(777,3449143),(780,3547447),(782,3416379),(784,13208440772759499882534),(791,3383643),(793,30226244885681620356562948),(795,3187015),(798,8855491107651666583633),(801,3449161),(802,3481929),(803,3514697),(806,3219787),(807,129757876101316),(808,477423346976653316),(812,3449173),(814,1711436584387838005),(816,3383639),(818,3449175),(820,3514711),(822,3416411),(823,2553742961761676986173387221935310853104115794),(825,1711436585461653557),(830,3514721),(833,572025880072429660),(835,3416421),(836,3449189),(837,170431214968873),(843,3481959),(846,3383659),(847,3416427),(849,3481963),(851,277331515939669825595971338244),(852,37783101282035265012670537),(856,3023201),(857,210015244697697),(862,21269940112270350741262677988163846176),(863,1474612),(865,98967523492005),(866,11806492721256757329961),(867,4722636729087078776873),(868,169331569106985),(869,68915560935102388437794964),(871,3416445),(872,8486258940773246214184),(877,3137905),(878,37783101309058509292609577),(881,69825498636343),(885,140203505017047),(887,102767992790125914090045508),(889,3468379745758248099893),(892,1031448572905144484),(894,828761849185206418),(896,1032511212105684937581129293909),(898,77077876509571710681800809),(901,37783101309059611555962953),(905,139103322218668),(908,2031632),(911,13134644792563942072356),(912,224855228514308),(914,1135039063198040173),(916,1148531167496429742),(918,12617964804669790797879),(920,127006882062499),(922,1040435979809480854),(924,12215189561),(927,139653413519479),(929,139652339515511),(931,111225898279995991999160361),(933,8523251547150365376681),(938,38690238422646651359764521),(1012,11806492730055333478441),(1025,5111721881941993731122172143607894),(1042,96718788444594050402025513),(1044,1040455772025462947),(1045,13208440776058035019814),(1046,26306805766),(1047,13208377722364716834889),(1049,4722938500501367087159),(1050,1711438235534458933),(1051,8634112177563251892320),(1053,1720445434923434039),(1054,8523301092793580413097),(1055,3383607),(1056,342297762009759748),(1057,13208377722364716572713),(1058,3121521),(1059,72846304045480136503001263),(1060,767558491468922935149192429609),(1061,1144052858850623581),(1062,3481957),(1063,39881586526911832995989232626241617976),(1064,4612194985665668907049),(1065,1008905279020638229),(1067,1126025815018365091),(1068,139104999809227),(1069,3137833),(1071,1711437685778645045),(1072,1004422027338637506),(1073,20771479618803674398715927390475829252),(1074,1126030764498788557),(1075,76171182126811697755521108),(1078,500950148459608887296795311547884270854185),(1079,3726625153942532038697),(1080,4169306461169147494404),(1081,3383655),(1082,1387177408465379364),(1083,16711950551),(1085,1121496924677259414),(1086,186922882998277),(1088,26575241222),(1089,459414445756645382),(1090,21270224090766322954824792447021391945),(1091,4722938488406671867926),(1093,16711868617),(1094,1720444884563665006),(1095,2695465),(1096,12581255988849125736542),(1097,68725986803768),(1098,3023129),(1099,3383679),(1100,208915598680117),(1101,136903694655657),(1102,3416405),(1103,1148555360107946191),(1106,2924885),(1108,15827702778744751554580),(1109,6288118973741781927445934694088726),(1110,3547445),(1111,127008760971375),(1116,16711590057),(1118,11437512784544570728486),(1119,38690312137562602911449141),(1120,130857387729094),(1121,1148555360108077246),(1122,13577380161132323209233),(1124,1391677162620862514),(1125,208915800236124),(1126,1121500773102297238),(1127,4722938493904230006834),(1128,16711606453),(1129,1531272257656758277),(1130,2039897),(1131,4722929483404359933988),(1133,4169428084752130842665),(1136,3416373),(1138,113262516822174),(1139,107599010140683813457141833),(1140,3246897203740405923845),(1141,3137889),(1142,6936876269129219419158338951774212),(1143,1071983720075550921),(1144,1148555359436914895),(1145,1148555359436857551),(1146,1720445434923245630),(1147,576530577802059829),(1148,1071983720075288745),(1149,108203214755541699464314918),(1150,316950432383391463865967853604),(1151,12987079853770187407440),(1152,579410949233194352043008688215),(1153,4868308198224062775467277659332692),(1154,108202919607636519910301769),(1155,33249445000048516363100233),(1156,1441221706256973880),(1157,10920981455573451350052),(1158,38690312209626244464697417),(1159,1720445434923302967),(1161,2617376772),(1164,573066081850885121094959098599148150325256),(1165,16711876665),(1166,130857656180934),(1167,71939609694275014292308135),(1169,1148550411634622630),(1172,1085494518957662415),(1174,8781690634857973399710),(1177,1080989268317634665),(1178,84628054328772927718424596),(1179,127008962543780),(1180,2596428234849711248013925397495849),(1181,8486529212276762550358),(1183,4685801174718790027190489144680599),(1185,1121515610670022728),(1186,9187505488726120464470),(1187,13134568228071808999492),(1189,572025878663045173),(1190,125909249695949),(1191,8523224525002375504008),(1193,125351238590548),(1194,3947941025936226435076),(1197,14020102025498623565884),(1200,103366958029716727928602697),(1202,2190757759251544668354817846444052),(1203,13134590746069744394313),(1205,1531274456680013877),(1206,68009751590717455237308469),(1207,2393539760490099927886007181393942),(1208,1032474637598514425730978979908),(1209,12618104424505583263766),(1211,1080973870389534792),(1212,125357748158553),(1213,111225344855152483302449200),(1214,911162558709727166457323462729),(1215,1121499673590669476),(1216,1396180759429439510),(1217,911161652015353446086694477872),(1219,316951037805698617093003083856),(1220,64682217385386715759697973),(1222,70619923072275152442234436553862881288),(1223,1071983718196240547),(1224,1711438235534458977),(1225,12544200349672563974164),(1226,945858734197103359778932834398),(1227,11474771078007447167031),(1228,12544200349672563974212),(1229,1711436585461710945),(1230,102763085447247168528883785),(1231,111225898279995991999184937),(1232,103367511432038939215151159),(1233,89464680084048367610806280),(1236,584377522458408955371444445353),(1237,2810167),(1238,1144037464076968008),(1240,3449191),(1243,106390195001530327400898633),(1244,871548477452536443168008872009),(1245,108202919607636519910039593),(1246,11363577186163293044772),(1247,12987084341976450695256),(1248,12987084341976450695253),(1249,136903627710648),(1250,616566683636723464178459287688),(1251,626472924181656554387066757173),(1252,39881505392317424999251759853202014293),(1253,2892073),(1254,140204511314031),(1255,1387141674337476644),(1258,3121505),(1259,316950432568012046783952158752),(1260,1720445434923499614),(1262,103670111835338168452448288),(1263,1711438235534327861),(1264,34155733486843123907313719),(1265,14020102025498623565916),(1266,8523413684433464918178),(1268,13134590746069744132137),(1269,14363025571),(1270,13355951675504417628234),(1271,1720445434923499630),(1272,26297272829388478942191666),(1273,1040457421158785193),(1274,3481969),(1275,140204713033950),(1276,3023169),(1278,140203706376414),(1281,1753171),(1282,1126024165750923445),(1283,127008961503269),(1285,1148555359705424094),(1286,841875397453310374490657144852),(1287,136904230772821),(1289,8855193830495250989109),(1290,11806492721256891646005),(1294,1053965466496483421),(1295,3615985225196395708471),(1296,128658297356387),(1297,84),(1298,12544240887017348177993),(1299,1148555359705292983),(1300,1531274456747122756),(1303,8523427195232347029666),(1304,1144037459111157853),(1305,4722929492200452972592),(1306,4169401054355387367428),(1308,72543814322644250011418760),(1309,631419243692949443141791310002),(1310,139653010866271),(1312,248),(1313,136354475982943),(1314,1441256891703107625),(1315,571997517491910826123865686182),(1316,123159664386132),(1317,963869282814124084),(1318,1008923976355536948),(1319,15385116038861423263794),(1322,3689691127900639641604),(1325,75566645434557533259415722),(1326,2080894),(1327,292183471164033101374498988082),(1328,38690312232141494225092663),(1329,1144039664039944292),(1330,139652338999380),(1331,4685803663293585918154418714558610),(1332,38690312137559852588695605),(1334,129661648008657123765010454),(1335,69219342002078829679804583),(1336,136904231796936),(1337,8449626707038980866210),(1339,139103993372896),(1340,8449626698242082488389),(1341,14056995498251604688984),(1342,1139539913845022946),(1343,12544222869869589839925),(1344,106390195001530327535157321),(1345,136903626752072),(1347,1441222256012804149),(1349,911162558709727164258098880589),(1351,186923486978101),(1352,129757876101284),(1353,22971546112217694292983812),(1354,76774685571746596899356724),(1355,571995401465880107155968999574),(1356,12618104422856248696854),(1357,4722618714688904757268),(1360,9187532492732100952104),(1361,1053967671492370518),(1362,8855491123046238773348),(1363,1711436585461653601),(1364,9372026982012914884704),(1365,10920940896786378424337),(1366,130307900350620),(1368,17047142463),(1369,139652339056723),(1370,1711437685778513973),(1371,1071983720276877476),(1372,129758144536740),(1373,316951037805770683483469455401),(1374,8892402623398446432432),(1375,9372026982009962094644),(1376,8855473082259450224692),(1378,1835104),(1379,1616857143989387314),(1380,1008923976490000468),(1381,117656267776084),(1382,153937533927429),(1383,69792441082632751592193790185662709764),(1384,123158724812885),(1385,1531277205794627637),(1387,8634103157169857601608),(1388,576514084322132021),(1389,6653437518339196849661776165937193),(1390,11806479219253699862576),(1391,106390194929471083827011616),(1392,99136086609457797950636073),(1393,12987084341976316379209),(1394,132506923606212),(1395,1441221707330658345),(1396,9187519002281500098761),(1397,881484038544173226406745546806),(1399,1966192),(1400,37222075726222613426460783154735546388),(1401,125351037075500),(1403,3121463),(1404,1878071421746978869),(1406,2892097),(1407,61147084234341282243797929755676819460),(1408,38689795646745686936559689),(1409,2596457946921811371658809914597408),(1410,767592345487589822659620749368),(1411,11806492721256891547689),(1412,1589841045595455580),(1413,1711438235534499885),(1415,1387155418501259314),(1416,14094172730220193103966),(1417,1071983720276877513),(1418,7221161813223977782576908910477380),(1420,856682920078523877109178351620),(1421,15385116041060580737074),(1422,12618104419557713788935),(1423,106692426456441132593840176),(1424,2064508),(1425,89468923177520469366997009),(1426,84628054382827119168528416),(1427,292186494105857024639434784818),(1428,9187325326054764462228),(1429,16711950537),(1431,1490998),(1432,819750800968704165),(1433,76473782543654718807965876),(1434,163834346430501),(1436,12101964889459450740753),(1438,1535797850066878517),(1439,16644636761),(1441,9187518980837935972488),(1443,1866199586675567109017255218135060),(1444,562998337637646389),(1445,1121500773102297254),(1447,208915800236140),(1448,229256563925093),(1449,3023205),(1450,115154796490757797417754665),(1454,4868347825002288032416453661073544),(1455,1531271707766587445),(1456,1544799549951459378),(1457,292183471200949118516110704662),(1458,1008923970516992085),(1459,2109625644049796111800783270625302),(1460,140204511453366),(1461,116010826244260),(1462,316946806270182059611691491369),(1465,316946805790544185250068004919),(1466,316950433342838351573340012594),(1468,8264573732370501386244),(1469,38689205319407381590482997),(1470,11437373172956122243122),(1471,11806492730052850409513),(1472,423348651380610750363704752252519834787862),(1474,1085494518957605039),(1475,1080992560879296596),(1477,12618036865013211799607),(1478,2596428236965737314757290521722921),(1479,3210116308882675916853),(1480,14020102025498623385677),(1481,2393542227604802178607947960188936),(1482,27808503967444253914079282),(1483,1891580569482657845),(1484,563003285439946802),(1487,107598788757237480561221673),(1488,37783101241483074405310505),(1489,1148555359436652719),(1490,792374717153399439218316820525),(1491,1387137825644060713),(1493,111225898279995991260733481),(1494,1042414428565379737773794803762),(1495,1531292598688981012),(1496,1711438235534270524),(1497,1540282755446382647),(1498,7896026167064018960454),(1499,3121473),(1500,1445725857519599676),(1501,309519165960727844261875589161),(1502,572025880072536156),(1503,69520023853916902279889046),(1505,131954214576300),(1506,1585329197751697481),(1508,125907504636067),(1510,76171182081800994947072112),(1511,1531292599292960821),(1512,1261061227682373654),(1513,12618036870511172706374),(1514,140203505017022),(1515,136903694672041),(1516,16913268829),(1517,3726584599003481112582),(1518,131954080358574),(1519,13826089157),(1520,14093889002893308969047),(1521,8855491124149307170868),(1522,326709956503908519316756035667625572450356),(1523,68916667825309700869210165),(1525,77078245444449335642669231),(1526,34156102471267492534304841),(1527,136901614280841),(1528,11438017276771734716512),(1529,5152356016118171809774881007386672),(1530,13355951676603929239626),(1531,16711606441),(1532,11364221262482859532338),(1533,11437801045707048001543),(1534,1711438235534458965),(1536,114852675792884724252024917),(1538,9224412494277209637026),(1539,14056995479007869206560),(1540,2596457948433337581058570909794372),(1541,13134644789265474297892),(1542,828761849185206423),(1544,7768729923045614214247655920017490),(1545,1333127617007919140),(1546,8781713157803979686053),(1547,1121500773102297111),(1548,102763306749625409194270793),(1549,16980467941),(1550,210015244525623),(1551,1896085267950264370),(1553,1927605518277951541),(1554,188022998622263),(1555,828761849185231011),(1557,127008760520743),(1558,819753550150434983),(1559,1441220607819046953),(1560,1387155418501275701),(1561,1126024166019317923),(1562,14020097521898660569180),(1563,11437512781245968597014),(1564,8486331036855291936932),(1567,10920940906132697063460),(1569,125906430894243),(1570,14094172730220193169518),(1571,2793753),(1572,562997787881807922),(1573,26307256336),(1574,131405465313438),(1576,4764860420),(1577,1130530512412532905),(1578,8855513644349823500479),(1579,140203504623791),(1580,9408965506706431131806),(1581,140203504885967),(1582,38689205319407381456240693),(1583,292188005373825520915821674546),(1584,131956429430987),(1585,15033409629),(1586,175930249846839),(1587,11806925113558282772532),(1588,33249297426094277419147314),(1589,105015575691415),(1590,12080275508),(1591,12987084341975980875856),(1592,12215287859),(1593,594280740504289551019617910876),(1594,140202699579566),(1595,1071983720075288751),(1596,140202833862830),(1597,631421359792812173850775642274),(1599,968380583385489559),(1600,139103993372872),(1603,105014904578210),(1604,1139548160517742773),(1605,13825851550),(1609,117659958689843),(1610,5111761502069650992932370220990504),(1612,1144046258962169919),(1613,140204511314015),(1614,8449631224934608453815),(1616,1148544912465666214),(1617,77077802691065819533222057),(1618,1396242340536696919),(1620,1441214009675595817),(1621,75566645443575728972800163),(1622,9408879910273146044591),(1623,136902016950439),(1624,8781713157804114108586),(1625,841837008782196823586865463300),(1629,4340881352284805527031056983302226),(1630,1040435979809628329),(1633,1085498366040064168),(1634,999917328065290387),(1635,96718788498637245662011424),(1637,1148518521434792083),(1641,4722929492202600701972),(1642,13020618931),(1644,1148540514955804839),(1645,860287595661549730),(1646,130857387729062),(1647,1148547113099706558),(1649,871586563301899314138245169236),(1653,1139536614974202029),(1655,126458199982199),(1656,15034138713),(1657,128658296299604),(1658,139654890127489),(1659,1144037465016746073),(1660,846823530906780079676426215506),(1661,1126026914529951907),(1662,1716011104461094965),(1667,886435798775245886824387584052),(1668,1148531167496429731),(1669,126456052047991),(1670,9224435015574619676847),(1671,1144042955796766823),(1672,139653413257335),(1674,106394844153063876154064969),(1675,16913113277),(1677,138554573062273),(1678,272378244514564324466885304393),(1679,131956428775549),(1680,963883583378350277),(1682,13893099702),(1683,628949711139081983548963422332),(1684,9372026982006338330733),(1685,1148555359436857534),(1686,594275903029916456262531203158),(1687,1139548160450666696),(1690,114856808354457842120138812),(1691,1126026914798387363),(1692,139654889996417),(1694,138555110064257),(1695,131956428775508),(1696,1148555358832681135),(1697,886441239310459122617369034876),(1698,114856808354486429624016988),(1699,76775644793424633672941652),(1700,138552827412563),(1701,628941246444275995445822193746),(1702,139654084690049),(1703,1400681613029261353),(1704,8855491097757337100342),(1705,138555109933185),(1706,93701049143017298549768254),(1707,1080992568865448047),(1708,16644833369),(1711,38690238422652698673733673),(1712,1144046262788341919),(1713,9224435015574619766949),(1715,106663500767381),(1716,1026913081601327153),(1717,12214501439),(1718,131953610063935),(1719,1135030265761734742),(1720,12987516704583108460561),(1721,6937153597319948578877451872649270),(1722,93700237486278054523879480),(1724,96720264251701981606477884),(1726,594281947659014529408404734058),(1728,1148555359906357423),(1730,623994323614113751709416030302),(1731,126456051843135),(1734,579425458335557327774339121212),(1735,132506923606180),(1737,1711436585461702709),(1738,7748509414678930574004665071878238),(1740,1053942376886517823),(1741,579420622631999627387166228533),(1742,594281042772682981025601052808),(1743,12618036868861838139465),(1744,115460828308220207189229662),(1745,117661166674005),(1749,1053965466764976234),(1750,13208364209366677250121),(1751,114857324863320493289979996),(1753,1008916275277758545),(1754,125909316329618),(1755,15975889274216641462356),(1756,84628054238694336826081288),(1757,1414199006632255530),(1758,13208400238713586335751),(1759,1441222253663944721),(1760,99140403674553777119756305),(1761,12987084341976316444689),(1762,123157382692915),(1763,117659824472115),(1764,732894659248524227466248650756),(1766,1860051523867394101),(1767,1878065922376876087),(1768,767577836680365726217831694392),(1769,15237542086271746850866),(1773,102766959628342596131766326),(1774,20804460599),(1775,8855473100950074122326),(1776,128657893703713),(1778,93700385132288238238482538),(1779,93700606277036640702431335),(1780,93700606493217122753101936),(1783,292188005373825520915821674549),(1784,106663836426386),(1785,631425893449125689646114324670),(1786,26297272829388478740840489),(1787,109963377180723),(1788,61147084234342491280374567823428599812),(1789,572025880072405084),(1790,208915598811244),(1791,873797844385112213),(1793,272378244514564320618258964530),(1794,8855401024668163768412),(1796,9372081028500267327591),(1798,594280134270285107464642674788),(1802,292183471348527576355487383602),(1803,210565000339509),(1805,69521499579904509619257429),(1806,9371972933316875649124),(1807,130872418655815255791927356),(1808,9187514477239113941156),(1809,8265105214306706661462),(1810,1080987067951882292),(1811,1035951068255494246),(1812,1026943869000753252),(1813,111225898279995991999176745),(1816,2393579379407761440904856046477362),(1817,1715940184015151157),(1823,9298240000219848032368),(1835,170438665093204),(1838,139103993372836),(1839,1441222253529726993),(1840,140203505017057),(1841,123153960378452),(1846,4722929486155689418837),(1847,23019053111),(1848,423386749323591735),(1850,1080981566970929238),(1851,69520023849408354581758088),(1857,1896066026497024053),(1859,292183471533013031491092258866),(1860,316950432383391463865967853588),(1861,128453091209504457738747945),(1862,1878125847102767154),(1864,19607898000339364141698279417187581960),(1865,8855491123049929744438),(1866,111225898279995991932051497),(1867,7464521014882105008915716632264805),(1868,594281949282472145071744262238),(1869,9187514477239113941029),(1870,7140002462434670461352513964327000),(1871,1080990367829262441),(1873,107603253436825049297911904),(1875,12214501433),(1876,1387231842612805682),(1877,11438008246481795735652),(1878,4169428084750452973609),(1879,68915487143593352350146645),(1880,13422567513),(1885,128649974612012),(1887,623991300930566783266699837522),(1888,11806925112455281147966),(1894,1080992561953103956),(1897,76775202161645456945299538),(1899,1040455772562514078),(1901,9372026982013183320164),(1902,8855491107653075984456),(1903,12544930002084047847477),(1904,1531274456680013892),(1910,9372026978712769511529),(1911,127008761438415),(1912,1135007170179334207),(1914,96722921015224398659616828),(1915,68916151172330213094441044),(1916,9298240005718211592301),(1917,9187519004478375608489),(1918,69219342002085427152224418),(1919,69823804974949734934921374),(1921,1035951068255592550),(1922,25569189943),(1927,1148555360108077278),(1930,4722929494949634703405),(1932,940910601039015827219367297076),(1934,1135035764259651683),(1935,1135039059573211197),(1936,316950433158366409985731764298),(1938,1148547113099706543),(1939,1080987069293690961),(1940,881484038544362414430305001568),(1941,9408961000904961990831),(1943,1080981570527879280),(1944,55012323321861143182065704),(1946,1040457421830013086),(1947,1769956439092232196),(1949,128655075131455),(1951,819750801170038951),(1953,1661890391416750121),(1954,11437229052819841269782),(1957,1148555359436914863),(1958,94904698711896049012146226),(1961,318542182492776179177868786272968658190421),(1962,131950053400660),(1964,139646433239133),(1965,846823530685482166002322702358),(1970,316951037805770683484207906857),(1971,9187537021625664159913),(1972,125359358771293),(1974,76773504727877018872111186),(1976,17046683731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c2c184e10475 0x150c1be81a107ce 0x1294251849f08fa 0x31c40de8551155a) (w 0x8e462c40718092 0x1c4061c55118ae 0x26846b94071837a 0xdbc4f0418f99de)) (q (w 0x8ee40187de8343 0x236c3e442618fce 0x206c40787890ff2 0xbd668d8bcc85af) (w 0xb021e6c0c10ff1 0x162c23d8c7b18c2 0x15c26f82fb028e 0x127c2008a7316ba))) (q (q (w 0x1c42a88049094e 0xf9e4f5885685f7 0xbee2a8838705f6 0x19642dc896b1de9) (w 0x158410e86d30db2 0x47c16b81c70356 0x11f400d826105f6 0x128c68d8bd90092)) (q (w 0x1c41c38cf1093e 0x6ae4228982823f 0x289c08f80710705 0xe411342618aa2) (w 0x7462b81191996 0x9c401181a50a6a 0x9841bf83e714e6 0x1245568401023e)))) (q (q (q (w 0x128c03883ad0aa2 0x2d414a8dda803b 0x11f417a8d1b17b2 0x128c0388049093e) (w 0xe61bf8a03003a 0x71c68d83d10579 0x12424f847d0072 0x7600e84a300e2)) (q (w 0xe63ca807715e1 0x1c67588ad10f9d 0x208a00ec01d0a85 0xef453640b59de2) (w 0x1fac30b808106d6 0x280c3da87db1aaa 0x155c10e8cfc823f 0x208c3ee839f19ea))) (q (q (w 0x1e8c251849f08fa 0x55a0d2c01d0092 0x89e00e8049093e 0x99421480d9040d) (w 0x1b4c32c8607066a 0xf0c5fe807703f2 0x89c05c807b0f02 0x128c24f847d0802)) (q (w 0x27d471540b9834a 0x1dcc3c88bfd0daa 0x2e43ce87991582 0x694024849f08fa) (w 0x74024849f1a4e 0x128c24f8cf50946 0x20d43c7401d803a 0x1994367818f06e2))))) (q (q (q (q (w 0x33bc6ca86e10dbe 0x36dc36c40b9877a 0x21dc68d87cf1322 0x11f424f84a30092) (w 0xe47198990834b 0x2edc6334207846a 0x69401c82071322 0x127c23e8d1b046a)) (q (w 0x128c43b8bd90092 0xc24438821a8073 0x19dc1e681f707c2 0x2a3c32f889d0b72) (w 0x1e843ed87f906ea 0x1c6c40d87510ede 0x2fdc01c41a597b2 0x127c43b8d1b034a))) (q (q (w 0xe600e80490946 0x19f41ed8093095d 0x214c67886d30dae 0x2f645018cf10662) (w 0x12ba049c6d30cb2 0x1b4c32c812d0a7a 0x280c67886d70cfa 0x1faa049cbd90126)) (q (w 0x155c3d087f916f6 0x1faa049cbd90126 0x292a0d2c7f9076e 0x33c4198885314fe) (w 0x155c36986591406 0x24e5ec8093034a 0x1b5c33e8cf1137d 0x1f3c3e68557076e)))) (q (q (q (w 0x346c5ec80930fb6 0x1954330872c8127 0x1edc3e58edf04f6 0xa4c7aa42078f46) (w 0x25b43da421b8b36 0x89e3d087db0fd6 0x8b4692807d0436 0x150c0de8381046a)) (q (w 0x24c2528bf719ea 0x128c024801d0072 0x1e3a10dc47d093e 0x17fc2e28c19161e) (w 0x9241498189028a 0x2b3472b820b1b7e 0x181c30985cd0b72 0x1b3436c86590bb2))) (q (q (w 0x89c10985590da6 0x8b46928c7100fa 0xd941c08bf7046a 0x280c2528543037a) (w 0x7423180390126 0x11f424f84a30092 0xe7c10341898436 0x81e50188110fda)) (q (w 0x1e4a05cca030171 0x81c05c8cd300ee 0xdc448140b99b46 0x1f743e987cd0f72) (w 0x1e9a05ccbf70172 0x106a103c7dd1312 0x1b3444b85750466 0x2be05784c7106a)))))) (q (q (q (q (q (w 0x1edc3f681971891 0x2bbc54a8207015e 0x1cfc05c838117ae 0x2f5c05a811e815f) (w 0x19946cf87c90702 0x38241de8be10dc2 0x203c3ed87eb1046 0x86c0c4873f015e)) (q (w 0x12400e80390126 0x126251849f08fa 0xfba049c4a3103e 0x2743fb8395017e) (w 0x16dc2ee8a8f0662 0x83c0cc81ad0c16 0xb0204ec1f700ee 0x50406b80eb0036))) (q (q (w 0x77c684820b061e 0x180c2e68587045a 0x35640fb820f035a 0x1dc0cc809d167e) (w 0xc7c29787d90f3e 0xd5403f85330a56 0x12ec621854906ae 0x270c00f409d869a)) (q (w 0x83c0cc8276815f 0x2d63ec879f0fee 0x37c4297835f0df1 0x2bc05a8329064e) (w 0x2740f281e31a12 0x37c45b584bb0a66 0xca4193809d03ca 0xb41f8409d8a66)))) (q (q (q (w 0x6fc1c282211a2e 0x2942a2819d01de 0x2a5c1798bbf03fa 0x67404e835d06c6) (w 0x1de2016c0551886 0x28ec08c40a5873e 0xb460681df01de 0x15c621819d013a)) (q (w 0x1bf40778118805b 0xa1464e8cc514ce 0x27402a8057005a 0x78a016cc43033a) (w 0x3bc0848c0d018e 0x8e44724055833a 0x2d60fd8938815f 0x214205cc1fb0249))) (q (q (w 0x246436940bf8902 0x3040fd8459006a 0x1f1c40f87f71196 0x1622063c80d0f0e) (w 0x2bc0f1808b189a 0x31a016c19d005a 0x2be6a98bd9033a 0x35640578271057d)) (q (w 0x36d4502854d0132 0x3641a883590046 0x30e40f184e70036 0x33644728055195a) (w 0xb41e083cb0792 0xb6621819d013a 0x1563e98b8710cd 0x1e043e0890b1015))))) (q (q (q (q (w 0x26004808e813b 0x3352011c0890045 0x22e41834089907a 0x2be29c8be0811f) (w 0x3d12063c59f1755 0x14fc42440d78332 0x426006813c81d7 0x2eea08fc53b14c1)) (q (w 0x166c78a412588ae 0x6fe6e28ea8827b 0x2e820f1c1eb1535 0x13142bc41fd83ea) (w 0x86e2ce8b02840f 0x2db205ac59f0169 0x46f942618b3e 0xa562cf8b7284ef))) (q (q (w 0x63a16bc597130d 0x3a7c04e418f8672 0xbce2ce8e6c813b 0x24217ac5931109) (w 0x16547b240919a92 0x95668d825485f7 0x1e215ac59f0569 0x33bc0f340799406)) (q (w 0xc1e2cd8f5283cf 0x162187cdbd1081 0x15342c240598b3e 0xcc42af87da864f) (w 0x2c3a194c6550d9a 0xecc505434d8c0e 0xd465ea85511a4a 0xb921abcc790b0d)))) (q (q (q (w 0xa2404c82bf04ae 0x95e1bf889b0036 0x20d215fc3950955 0x1904186435996aa) (w 0xdb2186c37104f6 0x2f121aec3b713ba 0xe6c1ae435f93aa 0x97e011825e86bb)) (q (w 0x26ea061c0c30379 0x27a1b6c0eb0a46 0x304a1c2c333188e 0xffc2da898d140e) (w 0x3d9a1c3c1fb006a 0x21c457f43ad8112 0x221e0c45b0616 0x78443d8009816e))) (q (q (w 0xf260fd89a2816f 0x7fc0ce8113016d 0xf4619281a0816f 0x132c2e082d5128d) (w 0x944119882d043e 0xe1c33d421f849e 0x111a1f7cbc505ab 0xec07c4415923e)) (q (w 0x3bec1d681a3033a 0xc6100803081f3 0x19da126c24d066d 0x1dc18843378e02) (w 0xeb663c85888623 0x1066246848715e5 0x10643ff849b1d75 0x14bc41484ba8837))))))) (q (q (q (q (q (q (w 0x10ce472844a883b 0x1024226444189a6 0x8e4c7802303be 0x106c24c848b0ffd) (w 0x65c4648c3083bf 0x1234659441b8a7e 0x122e603855a889b 0x1e3a032c13500c9)) (q (w 0x4d63df877706b2 0x2ba186c0350619 0x15bc19e43598db6 0x15bc5318e0c867b) (w 0x1a2422e8b9e8927 0x20d429c86d30ef6 0x922250c48f1426 0x84c118818b038e))) (q (q (w 0x12843b986d90b72 0xe9a124c33d0926 0x1d6412487910b92 0x124c25086f70e56) (w 0x92619e856f06c2 0x22e43bd845510a1 0x1eec0de87e50902 0x171a1d3c37d0702)) (q (w 0x2d2c3428cef1926 0xc9c4a2817f12ce 0xe9c3f5854d096e 0x280c1e987e307f6) (w 0x1f943e683810f76 0x2fa1d3c1bd06fa 0xc9c3bd87eb08c2 0x1eec1d384e51172)))) (q (q (q (w 0x6f41be87e50702 0x324c5638438874f 0xfec22c88d119de 0x1c45c87e30ef6) (w 0x1eec50183a70fce 0x6f41be87e50702 0xe1c3148c2e874f 0x7fc3f3877b0f52)) (q (w 0x2d243c980071172 0x1eec1b2854503d2 0x10e61be87cd0702 0x1f9c10b80070f25) (w 0x213436989670abe 0x9a4514865b0cb2 0xe7c21c81df128a 0xe043dd836507a6))) (q (q (w 0x124e1be87e50f9a 0x15341abcba306ad 0xdf424987eb0943 0x36c4aa44a5837a) (w 0x16d43518c1313da 0x2fdc3bd8b0f0c12 0x11f420d87a91b8e 0x15ac2b38793041a)) (q (w 0x377c63c83e3074e 0x153400085870fce 0x1c1c3b08a030fd6 0x1f341c087bb0e76) (w 0x1f9425287e307f6 0x2f206dc1bd06fa 0x33bc3d480bd81fe 0x1e4c45c88d10ef6))))) (q (q (q (q (w 0x36c2a281e91692 0x1f9425287e307f6 0xdf450183650f9a 0x9642af40db837a) (w 0x1164186839f0d9e 0x1d6c37d872f0f4e 0x14f410980bd0f4a 0x4842178ebf07f6)) (q (w 0x42a28a0303d2 0x66c45c877484b3 0x22e43c643a798e2 0x1ed43d387751692) (w 0x18640f48ddd0837 0x9641d385270a8a 0x14f40008a0306ca 0x31243bc425987f6))) (q (q (w 0x8043b9878900e6 0x36c2a283a783fe 0x11342af44a58002 0x1164186889d0d9e) (w 0x1e443c7839f0426 0x1cac37b87590f42 0x2c740da830c889b 0xfec29e86010cd2)) (q (w 0x12b662487b88953 0x370425487c90952 0x12b43e444a9885e 0x373431f84a908b2) (w 0x15140ff844d0332 0x14f41fd8259094a 0x280c1c0836507a6 0x96600080db06fa)))) (q (q (q (w 0x11364078c490fa5 0x162429483e51709 0xf9626888c3075a 0x113600081990899) (w 0x18740da8f4d0abd 0x32946c386110d9e 0x280c10988d119de 0x1e6400083c3101e)) (q (w 0xf941be80db089a 0x66c46887ae894b 0x9642268799094a 0x1ec212cc3e501b6) (w 0x22e44688783048a 0x15140f48b490f36 0x205440487c30faa 0xd9400083e504b2))) (q (q (w 0x91606d81bd0702 0x32cc10c848d0abd 0x9661cf889d0d9e 0x2fdc2608e9f1209) (w 0x1cb41da87b30b12 0x10bc331869312c2 0x1e721f2c7c504f6 0x9640cc881b0442)) (q (w 0x280c1b283e51636 0x1c5c3a687d706fa 0x14f41c087c50ed6 0x6f440983fb01b6) (w 0x13041da8d1c87cb 0x11362a683270b0e 0x206c392839f18e5 0xf944008451089a)))))) (q (q (q (q (q (w 0x36c1be842f07f6 0x1f143eb81bd1026 0x22944a343e58702 0x113613484871452) (w 0x66c040827916c5 0x2f243d98f2f13ca 0x7a414988b911a2 0x121e3eb83ff0a8a)) (q (w 0x22e43698f1f0abd 0x113451489330cb2 0x204c0ef880104d2 0x12361cf85550f8a) (w 0x35b44f2899716f9 0x22e44688bc90f66 0x121c0f485230526 0x1f5c24683ff0a8a))) (q (q (w 0x128440d42938f8a 0x9141f2880b0526 0xdf4501838106ca 0x1ed2122c0db037a) (w 0x31e42be8c771ce2 0xdf45018365076a 0xd5c2a6852901b6 0xe1c30481ac87cb)) (q (w 0x1e840cc8077041e 0x8040ff83a702ca 0x15143ed836503d2 0x186413c88aa82cb) (w 0x121e2a0852716c6 0x128645c8bc913c9 0x1bbc03b829f1725 0x19a439684a10f42)))) (q (q (q (w 0x7443088617113a 0x1f6c3e480fd0886 0x7a43da80810a82 0x39bc39641d18a8a) (w 0x7442248279053f 0x15140f484871e3a 0x5943da819b0102 0x15343e483e50b12)) (q (w 0xe041b283570a52 0x36c0de837d1406 0x12dc3cc4165848a 0x74650f86f31442) (w 0x99c2da8a930139 0x1e0458789f10c12 0xe043e08bf7038e 0x1f4c3b387110e8a))) (q (q (w 0x6ea04ec7990332 0x2d2c04e43e588b6 0x15ac10681d10f5e 0xed463c83e302fe) (w 0x1f4c2a683270b0e 0xdf45018365101e 0x91427980db037a 0xfec5f241d182ca)) (q (w 0x2fb43dc44438f36 0x10a413289f10faa 0x198a0cac531032a 0xd541a085351d1a) (w 0x6540cc82ed00fe 0x2fdc07981c70886 0xd945a58b3307ce 0xc9c275853d1406))))) (q (q (q (q (w 0x8342c383b509e6 0x15342b5856702da 0x6d41fd8d9a82db 0xfb20cacc710886) (w 0x65425b8021120e 0x5b40c783450cc6 0x15ac2b3820d08fa 0x31e41e283e302fe)) (q (w 0xc9c2c384c1076a 0x280c1c083650a9a 0x91427981bd06fa 0x36c0e8853d02ca) (w 0x1e8460b87b48043 0x19a40cc819b0686 0x1a4c34c8b1b04f6 0x846a188150f92))) (q (q (w 0xd940b281d10a7a 0x6f41be8a030702 0x8612284f301b6 0x32cc10c84970abd) (w 0x1c543e187d5073e 0x1b3c44e87490ed2 0x37dc58d41658cc6 0x199c34b8165105e)) (q (w 0x1e9a0b2c53d0cc6 0x1e943ad86fb1966 0x2c6c235819b0286 0x1a7c44e83fb0902) (w 0x1f0c5c587b082db 0x210c45c8776832b 0x5b4349882f0f4a 0xed42c484c1032a)))) (q (q (q (w 0x23440b28b1d031e 0xe041b2842f0a7a 0x36c0de837d1406 0xd0a0b6c021048a) (w 0x1d7458e808104fa 0x74446887a483a3 0xdf4501838106ca 0x312a0e8c16d01b6)) (q (w 0x1d9c3d7872d0b4e 0x113210ccb1d0e22 0x37743d6427d873e 0x157a176c93304fa) (w 0x16cc1cf83870daa 0x128413c872d0eea 0x22e42948e5705da 0xe04240821906ae))) (q (q (w 0x842aa824509e6 0x280c06d88d102da 0x18440e8836506fa 0x7446ee87b083a3) (w 0x184406d88d1037a 0x8662408dfc83a3 0x7443678021048a 0x1ffc5e48a2e85db)) (q (w 0x1cb44cc827904d2 0x1f543d888b9073e 0x227417688090f86 0xe041b288d103a2) (w 0x36c0de837d1406 0x1ffa0e8c16d0042 0x1e0c4cc8269070e 0x1f0c3ea88b9073e)))))))) (q (q (q (q (q (q (q (w 0x198c44e86671012 0x6f406d816d0432 0x198c36783650702 0x5b6122802103a2) (w 0x5b41be88d119dd 0x8663678dfc83a3 0xd44288c2b1345 0x1ce43d2877508c2)) (q (w 0x14a410c85f111a2 0x12040e883571172 0x150401082450702 0x1ec20e8c0db02da) (w 0x5b42a081d111a2 0x2d220b6c0db037a 0x1f543cd878303f2 0xbb663b83ac83a3))) (q (q (w 0xd163c78b490f71 0x80423080bf03a1 0xe9c17684c1068a 0xe041b2854503d2) (w 0x155412280db037a 0xd5c294816d0042 0xbb65378a46817f 0xe7c2268b490f2d)) (q (w 0x1f4436e879086ab 0xd561a2846106aa 0x3bfc79a825314e5 0xbb402b80530222) (w 0x4840e88355148e 0x1dcc5a487788223 0xd561178b8e85db 0x1f5472b8af712b5)))) (q (q (q (w 0xd547828f18874f 0x106c109859b074e 0x13cc1b281e90222 0x2fc2a281118aaa) (w 0xe041be83570a52 0x8412280db037a 0x9ec62f40bf82da 0xd141318165032a)) (q (w 0x59422a826282cb 0x33bc6388235068a 0x2fdc74f41659406 0x964349435589e6) (w 0x341c37b875906af 0xe9e5a4872b0f36 0xe9c3ea8def0f21 0xd54131853d04f6))) (q (q (w 0x2fdc0e84263868a 0x14f41aa827b18be 0x1dc2e3832883a3 0x1ee41fd8481073e) (w 0x66410b81d10f86 0x1e3a0e8c53d0aaa 0x1bdc3ac879106ae 0x744395879b1a0e)) (q (w 0x7e45fb878083a3 0x59413181d10f32 0x914010816d017e 0xdf4501838106ca) (w 0x256a010c0db037a 0x2fe3e187c50b36 0x2d8206dccf90fcd 0x1ecc06d83f70336))))) (q (q (q (q (w 0x373a06dccef1016 0x596331837d1406 0x36b415384f5082d 0x1e9c3d2826904f6) (w 0x1a1c322869702ca 0xe041b286630cce 0x5b61fb837d19de 0x28a463882bf0f69)) (q (w 0x22740da88e715d6 0x6f613483f70d0e 0x36b404a84f50375 0x190434982a70556) (w 0x9a413d8343037a 0x2561fb87a70f4a 0x20bc26089fd0329 0x244c0ea41bd9b5a))) (q (q (w 0x37040de86ff0102 0x8b430886410d26 0x66c0c783b50042 0x36c227816d012a) (w 0xdf41c08a0319de 0x2540cd81b506ca 0xd9422783f702da 0xe0450180db19de)) (q (w 0x12ac3cc409586fa 0x28a45af83950786 0x36e3e9889d006e 0x66c06d86111949) (w 0x1f043e987af04d2 0x280c1c08365012a 0x63a04ac37d19de 0x198c0b6c319076a)))) (q (q (q (w 0x66c70a80db1442 0x1f4c3d783c304d2 0x46778a030f82 0x1e9c13e87b481b7) (w 0x1e920dec4511716 0xc640ca81bd1bba 0x1844331818f076a 0x1e920dec0011406)) (q (w 0x5b401b41d59b9e 0x33bc501819b02ca 0x25406d81bd07ee 0xde1b2837d0702) (w 0x1e9c3da826901e9 0x6f444e81d5006e 0x25400080db07ee 0x33bc501838106ca))) (q (q (w 0x9ec14f403786fa 0xdc3df87fd0f5a 0xde1be8a030702 0x9ec1be8a03053d) (w 0xfec7378194812b 0x36e0cd8cef036a 0x1ddc61780110f91 0x34bc1a287c88023)) (q (w 0x189c3e280111172 0x31e40f886130632 0x100404a8d0d1bba 0xd9406d85510312) (w 0x841be8a030702 0x1ed2008c033006e 0x2c6c12c8c710442 0x25639786fb0eb6)))))) (q (q (q (q (q (w 0x36e1cf859b1195 0x1ecc06d8d2f0f69 0x10046868c790632 0x2543d885510312) (w 0x443d387a50f5e 0x8450183810d9e 0x4601b837d19de 0x27dc5b48d2f18a9)) (q (w 0x841c0854d0002 0x22e411a841a812b 0x27f43d840f58242 0x10ec21e83fb0982) (w 0x3d43ba84591226 0x1d6c37d87af04f6 0x37740c783b50f4a 0x1a4c0c783b5012a))) (q (q (w 0xdc00886110cc6 0x280c1c0836519de 0x8ac58a401186fa 0x1f141868784806f) (w 0x3d674f880b0e9a 0x20920b2c8d103a1 0x166c0b2878103f6 0x19046e0821301ea)) (q (w 0x204a07ace9f0c4a 0x36c3a6876b04b2 0x1b3c4698213017e 0x30fa05fc0f5113a) (w 0x62c3d085f91d36 0x14f413d8def0d36 0x205440d8d430f12 0x15405f880f0f92)))) (q (q (q (w 0x330a05fca031d3e 0x2fdc05f831309ae 0xdf41c0836507a6 0x8e464580c3045a) (w 0x2fe0108011046e 0x33cc3c8819918d1 0x372207ac7d30f72 0x1e7437b8759006a)) (q (w 0x1a6c0cc80730bf2 0x1ce0e389051c06 0x23443cc820f0139 0x27600880bf0002) (w 0x244c16c8a930be9 0x1e6c1078df5172a 0x1d243b487150f06 0x71c039852307f6))) (q (q (w 0x1e3c1fd811480e7 0x27429e80730f86 0xe044688e9f01ea 0x4061837d1406) (w 0x31e405f89f70982 0x2fdc0108011046e 0x50c58c40118022 0x82c1988389071a)) (q (w 0x182c2e6862f0b6e 0x1dc1078b0f0c06 0x1c1c3b087931b8e 0x1f9446880738e76) (w 0x8b450183650186 0xdf400887cd0042 0x4a40a8812a813b 0x185444e85b51966))))) (q (q (q (q (w 0x7cc07f8b050c22 0x22e43bd803508b2 0x1f8c39d87070ec2 0x11f40e640bf8f52) (w 0x32243f389451276 0x1fac2a680010442 0x8411683d3017e 0x1f8c3e683810f76)) (q (w 0x4404e8c9319de 0x22a461140bf86fa 0x1f92061c3f704d2 0xf8c2b380730126) (w 0x15340618945012a 0x7b45a480770fd6 0x33bc3d480bf0f26 0x1eec3e687e3013a))) (q (q (w 0xe041b283d30022 0x84116837d1406 0x1f64a6807c8023 0xfc438984b91351) (w 0x3b5c1d980b300fa 0xe040008d25040a 0x441ff85450042 0x4bc69089368127)) (q (w 0xffc26889231182 0x10e40888292812b 0x81404a807d044e 0x15141ff80931a4a) (w 0xdf4501838106ca 0x447308021045a 0x2041fc84868127 0x1f9c3d988131002)))) (q (q (q (w 0x238410780ac812b 0x2df4243861102ba 0x31c41168a030102 0x9a41fc831c813b) (w 0x1ec43c687ad00ee 0x2743d387a51d26 0x7a45018c71012a 0x11fc1f2409d86ca)) (q (w 0x1e4c4a28aa300ee 0x2743dd87cd0fca 0xd941e981e9012a 0x841be8a030702) (w 0x24c63880111cc2 0x2762a08a5e812b 0x121a04ac0950a89 0x2b63c9815d0102))) (q (q (w 0x8b41078b8f0fd5 0x83c5c78492817f 0xd945da80ad017e 0x3984116837d1406) (w 0x7a4000809318e2 0x134422282790a8a 0x2b60108011012a 0x1e3420d886f0f59)) (q (w 0xd9405687a70f4a 0x24c1be8a030702 0x2542a281e90002 0x1ce03987e4812b) (w 0x31c40f8809d0f9a 0x9a411a804c815b 0x1e9c3d2878d0f5a 0x2541fa80ad0f52))))))) (q (q (q (q (q (q (w 0xdf4501838106ca 0x447308021045a 0x1faa026c09318e2 0x44730837d0926) (w 0x15140ec84468127 0x322c27188f10a52 0x13411b823918f2 0xfc2026c0110042)) (q (w 0x1f469080b3097a 0x12846928ed70766 0x15141ff822103fe 0x3984010838106fa) (w 0x1f6008804d000e 0x123408b88af060d 0xa445da8091001a 0x36392893304f2))) (q (q (w 0x2794616857f1a6d 0x14c0068449088a 0x365018d251dae 0x209204ac19f1a6d) (w 0x166c10c8c950c4a 0x2ed40488213091a 0x32048c7390e4a 0x13400388b900fa)) (q (w 0xe0401080111cc2 0x10ca006c36506fa 0x1f12056c3c70b02 0x25940dd822b060e) (w 0x2df2059c7251266 0x20fc05987ad0336 0x1a403a8a0d0caa 0x3d2c2608c6b10ce)))) (q (q (q (w 0x102c20480ad0b06 0xfd4294852f0a62 0x34940488279001a 0xdf450183650e72) (w 0x22e44998021045a 0x13400380930702 0x3603e80111cc2 0xda048c0db0919)) (q (w 0x213436980911e3a 0xde506865b0cb2 0xd410c85f10791 0x1f6c3dc87d70ef2) (w 0x3f43928933006e 0x1ac365887b00ea 0x340ff819d016e 0x39841be8a0306ca))) (q (q (w 0x1c1c088b900fa 0x272006c011009a 0x1f441fc819b03e6 0x143e687a70ef2) (w 0x1dda002ca030faa 0x27459381f304d2 0x2e045be40378a82 0x1f0c3c1826903e6)) (q (w 0x1504040803707f2 0x2f6c60940378336 0x16dc2fc8a29073a 0x9a4575868d0d1e) (w 0x1d6c39787b30eea 0xde49980370f4a 0x2dfc1c684f917e9 0xabc1ca856b041a))))) (q (q (q (q (w 0x16dc32385b91452 0x1a14346868f0d3a 0x1f9c134803512ce 0x1eec3f287a90ef6) (w 0xd942a68933006e 0x11f40038a030702 0x342a680051912 0x398402688b900fa)) (q (w 0xdf4010822d0022 0x8dc0ff806c800b 0x4402680070042 0x279201bc00d00fa) (w 0xfd4334872d04f2 0x7cc0e7809d0c2e 0x1dfc0cd85410102 0x143df89450f5a))) (q (q (w 0x342a68095006e 0x4402688b900fa 0xe045018021045a 0x162a183d306fa) (w 0x20d40a284950bf5 0x173c30f86d30416 0x14fc0f5813d0b36 0x46192809c801b)) (q (w 0x2ca2010c4810249 0x1468f4037833a 0x86a026c55519ea 0xde418580c10902) (w 0x1fc43cc88090f82 0x2f144ea865c80db 0x1f63f987c30f36 0x932026c04d1a79)))) (q (q (q (w 0x83401b40918062 0x2561be8c628127 0xd9466988d110a5 0x2de2056c37d0f9e) (w 0x125424b873d0e12 0x2b61be87f5015a 0xe92059cd150f95 0xee4540874d0e2e)) (q (w 0x1e2c570881c816f 0x156c2ab8159016e 0x196432286770da6 0xc8c197865b113a) (w 0x338c2308488816f 0x2dc79387d70ef2 0x1e3c03a8092816f 0x1b3c5478baf0ab6))) (q (q (w 0x26fc33c86770cb2 0x8a2049c9ad0f72 0x2ebc03a80370eb2 0x1d7c31940bf951e) (w 0x83400c8393017e 0x18c431b8ada817f 0x15cc230826f098e 0x2fc28e804f0646)) (q (w 0x278c5538159092a 0x19b444b855b0aae 0x19d432c86430d9e 0xee447f86790cee) (w 0x36460940bf8616 0x1d40ce81ff0386 0x17cc5478baf0f46 0x1e2c3ee83650cb2)))))) (q (q (q (q (q (w 0x36c33c8d1481b7 0x24c05b8339017e 0xdfc1be8095015a 0x2052049caef06ca) (w 0x2b6407881b0986 0x2de3e084c30f85 0x2d205fcd0f1021 0x1ccc6fc40db86f2)) (q (w 0x302c06e818b12f6 0x27d420f897b0f7e 0x266c36986d50d12 0xd243ed40dd8316) (w 0x3744028f1d0f92 0x1de206ecd1b0e4a 0x1ddc3bf83f90d52 0x37606e80f58f12))) (q (q (w 0x44609a81ab13c5 0x20143e4814d0f41 0x4460c58111022b 0x3d4088839b0229) (w 0x26dc6e1888281eb 0x190c33e82ad0826 0xe6c4f186d30dae 0x44601a85990616)) (q (w 0x16343f98005102d 0x26ac5be41158b32 0x56a092c78d184a 0x1f12097c54d000a) (w 0xe5c15240b7816e 0x4f65c387d2826b 0x130c3c18ead0f61 0xfbc3c14143906e)))) (q (q (q (w 0xe5c5808aa50016 0x222c5548edd0772 0x1654262856f06fa 0x5166ab854306ca) (w 0x5363f285391af9 0x1f940a681ff0085 0x2a840d78abe8087 0xef402181211172)) (q (w 0x150c1b281450fca 0xc8c2ca84c50a8a 0x3b32021c56f1d9a 0x22e455f81459296) (w 0x15bc02184c5102a 0x10c0a28814829b 0x18f45714145898a 0x222c04a867d1dba))) (q (q (w 0x1b8c65487e50c56 0x150c46887b11b32 0x5343c18145157e 0x10c40a81150ade) (w 0x2c2c75d4145898a 0x1d240aa8aa0829b 0x10c40a87690e2a 0x3b3403b8545098a)) (q (w 0xcd40898a7882a3 0x196429283ff088e 0x1b4c74487b1154a 0x36bc10e8155011a) (w 0x13040a8812103f2 0x1da438a87491aae 0x13140218815022a 0x3b342b78abf00ee))))) (q (q (q (q (w 0x13140218815073e 0x30bc40a408d9d9a 0x54626287b10086 0x18943678b910299) (w 0x10c40a811502a2 0x40a0a6c4c51d9a 0x20b42f68acf0be6 0x2a620a8c18b0096)) (q (w 0x23342f7807f0cc2 0x17b411685710206 0xd429c804b02a2 0xdf476e87e508c2) (w 0x5340e480990702 0x1d24217818b03f6 0x205408a87690e2a 0x1fcc0468ecd0086))) (q (q (w 0x10e6ab84c5028a 0x23402188b90f05 0x2ec2021caef098a 0x385c359404b8d9e) (w 0x1f5c1cb8e04811b 0x162c1da83dc8207 0x331c128822d09f6 0x16e4260821d0182)) (q (w 0x7dc36b86d90cfa 0x20da08ac79b13be 0x3a7c08841458736 0x15241b2837f016e) (w 0x10c05f8005106e 0x44657784c30f02 0x5140ff8d5f0f5d 0x2fc00288370b32)))) (q (q (q (w 0x2bbc24084c30086 0x5343aa8be2829b 0x20dc2cc81450222 0x1e0402180bf000a) (w 0x224a088caef0986 0x7dc1bf8bd71b0e 0x20dc0a28be300da 0x10c57780bf000a)) (q (w 0x266c1af80b680db 0x44403682031386 0x2fc0028145106e 0x2bbc24084c30086) (w 0xedc58483da80db 0x1b406087e306de 0x16640a288090902 0x10c05f8005106e))) (q (q (w 0x84c69a406d95de 0x20dc33b86cf0b32 0x2bbc02180bf000a 0x1f9455089c2816f) (w 0x13ec1db8c650d8a 0x1b641f083db0b72 0x84c09e8d3506ea 0x2f143e18de10b32)) (q (w 0x140a280b7106e 0x2bbc2618043017e 0x2b643e9406d80da 0x2b47138327045a) (w 0x14260883700da 0x2f8c0218aef017e 0x18ac33e8066816f 0x1e041e78ca906fe))))))))) (q (q (q (q (q (q (q (q (w 0x2dc0ff820316d2 0x52400288371c4e 0x27dc1da85450a9a 0xd942608327045a) (w 0x2fc03680ad0a86 0x2f8a033c04315de 0xe5c4808b7b03fe 0x1441b8dab027a)) (q (w 0x2b44fb83b50a8a 0x10c05f84c100da 0x1f9457780670986 0x2de57780670986) (w 0x36ac0a182030635 0x130c05b8c751b02 0xc9c2a2822d00ce 0x1b4056854d13ee))) (q (q (w 0x10c26080bf000a 0xd9474e406795de 0x27dc2a1888b076a 0x205c0028dab0982) (w 0x1f0a036caef0086 0x2a9c5e287ff1626 0x19f40368815143a 0x1304312862b0d9e)) (q (w 0x143f9806715de 0x2c1a036c043102e 0x1e0c0c5806d1e76 0x36ac3f981ff0406) (w 0x2bbc0218817000a 0x45429488ee815b 0x1fcc2608a1d00fa 0x8b4543407d9b56)))) (q (q (q (w 0x1f440a832700da 0x19c26080ad0f36 0x205c0028dab0fe6 0x1052036caef0086) (w 0x223c4d1407d87fe 0x118401a830b055a 0x1f2c13c80fd06f2 0x2c4c460878b088e)) (q (w 0x6ea056c00b07fe 0x1f747b880b780ee 0xfe43e58eed06f2 0x2aa40568edb08fe) (w 0x1b40f48aef0f46 0x10c033888b10ee 0x108455b40bf8982 0x34447983b3025e))) (q (q (w 0x2fc2a689f7064e 0x2fe03388770982 0x524479834f0865 0x150c2a689f7064e) (w 0x2aa405682a28223 0x222c05f82030222 0x2bbc02184c110ee 0x2ca056c1e900ce)) (q (w 0x222c42589e313aa 0x2b443b8cf51046 0x2ce577804300da 0x189c56e8ca90ff1) (w 0x8bc0cd81cb0c26 0x24cc06e40bf8316 0x1b403382571d46 0x2cc00280ad15de))))) (q (q (q (q (w 0xd3c2a141118406 0x111c598817d0b12 0x7fc1ff88c1156e 0x155c3fc41158406) (w 0x24cc42680dd0daa 0x45439282570222 0x1b403384c10406 0x2b45ec8d1b15de)) (q (w 0x772088c0b3000a 0x21342db86d50aae 0x2ba208acbd90d1a 0x3d4144837f1472) (w 0x6c10287051e52 0x1b40338aef0982 0x346c0888725022a 0x3d605680b3000a))) (q (q (w 0x86a097cca315d1 0x1c43ed8db30182 0x1b4c2ab8224827b 0x346c44e86590cee) (w 0x3a8c569813c8287 0x3d409781390286 0x2bbc2608725022a 0x2f6468d806d00ce)) (q (w 0x4440598005015a 0x19c260811100fa 0x3740a1832a80fb 0x32c55b87251266) (w 0x12ec22388ef020e 0x2f6403e852f063e 0x1b405680b3000a 0x15140338aef0982)))) (q (q (q (w 0x1f0c5e287f280db 0x2b617f89f680fb 0x2ce21480cb14e5 0x2f0a06ec06d14e1) (w 0x253c29881e102c6 0x2d0c47c810d0402 0x76417f844a81eb 0x8dc05d85451916)) (q (w 0x23b2083c9f7064e 0x15044c886d30cca 0x2f641e8410d876e 0x44657787b50ff2) (w 0x4564fb83b3064d 0x2aa451e836f1ed9 0xf3a097c06d0086 0x153419380bb16d2))) (q (q (w 0x1b4088812f13ee 0x64205dc3250982 0x35343ee8f5916f6 0x2aa44118a3d0b52) (w 0x374036806715de 0x178465e41118086 0xdc10687e90f12 0x19642dc899300ea)) (q (w 0x2dec33c86810f42 0x6943ed8bd9075e 0x346c1e687f906de 0x130405d8111020e) (w 0x374036806715de 0x16e43f481be8177 0x351436986d90c0e 0x84c577859b18c6)))))) (q (q (q (q (q (w 0x44c01788cd0176 0x111c63b892d0506 0x13044e68529088a 0x3282017c06701ba) (w 0x8dc11c8c8b195e 0xbe06e8067005e 0x28f451888d11a95 0x1b4021802f1566)) (q (w 0xbe05d8aef0b36 0x4365018cf70219 0x184c2dc87e905d1 0x232c10986d30db2) (w 0x29ec4f141118b36 0x4be2cd87b10676 0x2ec5778c630221 0x1b3c4cd402f805e))) (q (q (w 0xdbc06083db0cee 0x1df424083b70736 0x2bbc2cd802f0f06 0x2243a5402f8176) (w 0x4ba044c5e10402 0x280c0448cf10342 0x2ec0368aef18c6 0x19c06e802f158a)) (q (w 0x1b4217810c8223 0x2bbc5628599052e 0x2fdc3db8d290e3a 0x19c06e80bb005e) (w 0x122a017c1110086 0x16643c9821d045e 0x7c43ef80c10736 0x13ec27b821e8177)))) (q (q (q (w 0x16e44f983e10fc2 0x1b6413286890cfa 0x33c460486d30dae 0x2ec50187cd1336) (w 0x1d8421780c103e2 0x1f94240873b0e0e 0x19c3ef839b0b32 0x2ee036802f15de)) (q (w 0x120405d8d5f0ef5 0xe6c57785990fca 0x2ee036802f0fbe 0x16e401b820d0fd1) (w 0x266c03c86d900ea 0x200c3bd809906ca 0xe6c05d87a90112 0x2bbc2aa84810b32))) (q (q (w 0x1f7c3f280dd00ce 0xbc03680430fda 0x45c45c800e80f3 0x3bbc65083970816) (w 0xf3c50187cd00ae 0xed40a483650f52 0x27dc2a68543020e 0x1fb43ef80790fd6)) (q (w 0x10c26080dd005e 0x25ba007c06d00ce 0x1f7455f8197041e 0x15140f48b2b0f96) (w 0x1b43f680810a82 0xbe021800f000a 0x1e2c6ee83870c29 0x2bbc017820305d6))))) (q (q (q (q (w 0x150c1b2806d0fda 0x19c59587cb0a8a 0x72400780050086 0x44c1298efc805f) (w 0xffc4608a470166 0x1edc46880f51da6 0x2acc595803b005e 0x3c00280670982)) (q (w 0x2da007c06d0086 0xd64282402f86ee 0x11e417e82ca80cf 0x7ec050406d88e6) (w 0x46a640798182 0x309c5df40b79a72 0x31445e940bb83ca 0x3761b786790cca))) (q (q (w 0x3d62f888e10d91 0x9c402b80cd00d9 0x358c2128bdf04e6 0x10042a78e5d0946) (w 0xe5c51e89be80af 0x1b94309867d1cae 0x1d0c166828b0dc2 0xeac6788a03147a)) (q (w 0x14d2083cab1019b 0x12dc05b81070976 0x1a2083c0ed14ba 0xec40c18c8b18fe) (w 0xb944e282850236 0x2dc066801b06fe 0x2cac11e8ab114ba 0xdc06281070a56)))) (q (q (q (w 0x12c411182e11bfe 0x33ac02b80ed0296 0x3cc422b82fa806f 0x213c1d58a03147a) (w 0xd941bf8d1107aa 0x367405b87391562 0x6c59588d10a86 0x11f452e80570086)) (q (w 0x11401b8271084a 0x395a01bcceb0962 0x1b8432c86130666 0x280c3a183e9059a) (w 0x150c05b836506fe 0x71403a8ab11656 0x10a4132827105c2 0x12c4111803712fe))) (q (q (w 0xde02b8a5d19d6 0x280c51e81b7109d 0x13c08f404599e2 0x10dc22b83bf0eea) (w 0x1141bf82e504f2 0x184c4d88bf11bce 0x2ac44f783d50dc2 0x10c00d8d110e72)) (q (w 0x1dea022c0b714ba 0xd047ad89430fd2 0x1b8437386650b72 0x1cfc0e089d9041a) (w 0x1fc6b38a03147a 0x7fc5df836506fe 0x12dc05b80450132 0x14c41ff8403080a))))))) (q (q (q (q (q (q (w 0x15c01b83f50a52 0x55a01bca5d052e 0x14e471189c51c36 0x2dc18a80cf0a6e) (w 0xdc00d8b2b14ba 0x9cc138806c806f 0x13bc60a40458d86 0x1b1c2d78bf2809f)) (q (w 0x2ef2036cd110316 0x1b43c080a5098e 0x1842036cd110426 0x1b46f487d70096) (w 0x1ce468882810426 0x5040af8c871696 0x3742025ccf514ba 0x184c36783c31762))) (q (q (w 0x1b8436f8213177a 0x34441408ab113de 0x5fc0c08b4b0e72 0x13c02584750982) (w 0x13e67a8a5d17be 0x2ef4160838118c5 0x1b6260830105ee 0xdfc6318a3d1bf5)) (q (w 0x32c417882c10702 0x12c140806d08ea 0x9cc00d8cf514ba 0x109407880ed009e) (w 0xdc200801d084e 0x280c064404b9a22 0x2b243a18bd9147a 0x2cac4e28cf100a2)))) (q (q (q (w 0x33d452e84010096 0x12e01b88d10036 0x278c3ea8bb30fc9 0x155c6a8823307d2) (w 0x1461cf87d4809f 0x13c028821312b5 0x1b8433286df0d9e 0x33d44688743132a)) (q (w 0x13e0258a5d006e 0x1f92028cc9907d1 0x1b3c1de839f13c6 0x2b2c1f985750dbe) (w 0x29740258043009e 0x33d446880510e86 0xdac419404f806e 0x13c3da87db0fd6))) (q (q (w 0x10c01b88d119ea 0x10e4458a5d0096 0x100421380450849 0x1dec1cf81fc808b) (w 0x12e29c8a650f26 0x34b41cf83bd1bf5 0xcf4118804b1a8e 0xdc67a8a5d06c2)) (q (w 0x1cc425d40378086 0xda025c3030512 0x16ec09b40379116 0x28f45ec8cf514ba) (w 0x222c46887431656 0x223442d8c12809f 0x1b62f380e480a3 0x1dc2052c40701f1))))) (q (q (q (q (w 0x1b3c1cf8005156a 0x3141bd8762818b 0x3163b6889d0646 0x1d8a064c38b0369) (w 0x1634066c771000a 0x3143af40ed8b32 0x1714339806c818b 0x6c40fa801715de)) (q (w 0x364c59a406d835a 0x16440d48121067a 0x7dc4e740e581ca 0x17fc577867301ca) (w 0x1b400a85c50bce 0x53c06288e1042e 0xb6c6dd81990b22 0x2ad430e823110be))) (q (q (w 0x664064406d8d9e 0x1f4a064c6cf156a 0x36ec23380c90a6e 0x11f443a80d91522) (w 0x1a9424e846303be 0x23840fb826b0b8a 0x53c55a82db018a 0x66430e82310b22)) (q (w 0x1b3c42f806d09e6 0xcb426483c28193 0x118c0ef8a910192 0x171406c86a5093a) (w 0x7dc1358875035a 0x31447082170aaa 0x11f40cc8591029e 0x1874118885f05b6)))) (q (q (q (w 0x1b427986cf156a 0x32c416e850e8193 0x396266821508ea 0x1f4c1c58537149d) (w 0x10440ef8af901ca 0x36ec0a0806d0192 0x217c1188ab508fa 0x187436781990b22)) (q (w 0x6fc367889880db 0x297400288e10352 0x3bbc1d9406d80da 0x1b406287188193) (w 0x3c616986a681cb 0x1cea061c0770185 0x58426e40af815e 0x12ec12e829105f2))) (q (q (w 0x225405140f98a6a 0xdcc3af41078a02 0x25fc3ad410d8ec6 0x44e000876c8223) (w 0x4843ac80f51645 0x44c3b5845d0822 0x446117811081eb 0x16e4555824f01b2)) (q (w 0x141c35786b70be6 0x17c031856908fa 0x30ac462411b80c2 0x18a42f989f50256) (w 0x101c030805d0c4e 0x397c106811a823f 0x11742a780f5023e 0x18143b681130ed6)))))) (q (q (q (q (q (w 0x3343b640f58eda 0x1dac07a859f0b2a 0x101c53e40f58226 0x85207ac0f50eca) (w 0x133423a82df04b6 0x235c1cf875e8227 0x3d43b7876d0c0a 0x44c3b5876d01da)) (q (w 0x36407a876f0846 0x46e03686ac8227 0x136c52e858d0a06 0x2cc23e84470982) (w 0x184031876d0c9e 0x44c07a876f080e 0x4be3ac81210d86 0x44c0978ae50ed5))) (q (q (w 0x44e09086c30eb2 0x111c260811b0a01 0x18c247845d0eda 0x3d43b7840700c2) (w 0x1334658844a8237 0x11c0b5811b0ed6 0x2bcc07b80fb0196 0xfc01e86c30226)) (q (w 0x48a07bc7590242 0x37c030805d03f2 0x3ec06285f081f7 0x3d43b783fd01fa) (w 0x3942f840fb8eb2 0x1d9424f8a908227 0x109a07dc0f701f6 0x3dc0698147094e)))) (q (q (q (w 0x109a08dc40702f6 0x4be07b840708de 0x101c097811b088d 0x1184477875c8237) (w 0x1ab429c85070ec2 0x1dc42c680e51426 0x11f4236847b0aa2 0x4840308063084e)) (q (w 0x1d6407a876f080e 0x4be07d876b01ee 0x1ab43678bfd0ebd 0x11f43b8858d0a06) (w 0x4bc21384c109b6 0x1dbc203806100c6 0x3ec3b580f701ea 0x31435640f78236))) (q (q (w 0x46e07a876f0eb2 0x117408d804d0a0d 0x1dac07b8af3091e 0xfc031803d01f6) (w 0x3de07a876f00c2 0x16743b680070ec5 0x397a07dc76f009a 0x1dbc08f811b8426)) (q (w 0x1c3b580f501f6 0x10c3ae411f81ee 0x47c22e84610eca 0x14003876b03f6) (w 0x370a021c0f70242 0xdbc3af83a3066e 0x47e00d89c50ec2 0x117423087650eba))))) (q (q (q (q (w 0x1dac3b184070242 0x1dbc07b80fb07d6 0x101c08f412f81ea 0xfba08fc3eb0ec6) (w 0xfac3b587630746 0x10c08f875d021a 0x3d43b780f701f6 0x1ab208fc75f0242)) (q (w 0x2bcc247850716a2 0xfac3b5812f023e 0xfc031803d0086 0x3dc07d876f00c2) (w 0x1d82021c76d01ea 0x35c46e183bb012a 0x2561b287630ee2 0x397a07ac2651671))) (q (q (w 0x2a443b240f7841a 0x140c07dc47d08fe 0x13cc007806100c6 0x47e01e803f1d76) (w 0x1c3b7859d0ec5 0x167c06640078002 0x4de3b5812f8b2a 0x3dc0884139800e)) (q (w 0x7ec35b85b91b7e 0x10c000876b023e 0x46a07bc76d0272 0x47c35b85b903f6) (w 0x10c3b783eb0ed6 0x3de3b6813901ee 0xfc23e8a910831 0x4e65dc8e5e8223)))) (q (q (q (w 0x3362ce85910199 0x4e610e81f50272 0xddc05180c50bad 0x2cac3ae875f00ee) (w 0x370a062c05d00be 0x4f61b383a31612 0xfc75d81110271 0x10c07b8759007a)) (q (w 0x118446a8b388223 0x994000876b0eba 0x235414e41419116 0x24dc0a08761076e) (w 0x190c33e89e90eca 0x47c35786b50d12 0x1d6401e803f1d76 0x43b5804301ee))) (q (q (w 0x1dac2cf81110ede 0x47e088876f0002 0x1d7c2308077020d 0x15141b2875d03d2) (w 0x47c3b185431656 0x18402e805f00c6 0x3c3b580f70eb2 0x10c088876f0002)) (q (w 0x1dbc000876b01f6 0xfc0218ebb0222 0x19ba07bc76d007a 0x130426887710b1e) (w 0xe8c1b3832107fe 0xac428980f281f7 0x111c05980cb0846 0x1d8c3b7875f01f6)))))))) (q (q (q (q (w 0x1db459580010006 0xa0c07b83ff0242 0x140a079c2890ec2 0x994327847d0b3e) (w 0x19ec32c89f51452 0xedc1b383d90cf2 0x3c0028763072e 0x18402f8063006e)) (q (w 0x1db43af876b0ec2 0x10c090828901e6 0x41e4e5812281e7 0x1d8c0fd859f18de) (w 0xdc02580050ec2 0x5fc07e8b310ebe 0x1dac3b688c10892 0x484030805d00c6))) (q (q (w 0x1d82088c3ff01b2 0x14c07d8b310096 0x11243b1876f0ebe 0x2cac00080871182) (w 0x3cc088876d07fe 0xf82043c0f70242 0xd941cd80fd020e 0x150c3b1844703d2)) (q (w 0x18c00284d10a8a 0xffc030805d00be 0x3ce000876f019a 0x19e43af85d91649) (w 0x17c2a18365012a 0x43b780cd0eba 0x21c07980030eb2 0x3143b680f701b2)))) (q (w 0xc3b787590c0a 0x3d204ac76d0002 0x11f42a1842506ca 0x17cc32386af0a02) (w 0xffc03080630bee 0x18b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980582641),(1,1121528813870424245),(2,17114800353),(3,9187564043223293763601),(4,117660563300503),(5,1139547610292084905),(6,11419241678048235401476605888883400745089247608836),(7,136905305702511),(8,3615953685703272357938),(9,396347557091360773),(13,1376393),(14,9187546031027096690856),(15,1121514518876848308),(16,4612194984016065503273),(17,71939609631215274062962839),(22,77077470577593456098975911),(23,267426484283635822124312633397),(24,9187519006129790574761),(25,1884262),(27,9372067517708432384168),(28,9187546031027096690903),(29,1638537),(32,1121528813870030941),(33,129208118747153),(34,75566571647588934331302056),(36,1121526615115612389),(37,9187519004480523280567),(38,138554572284029),(39,9372081033455855018165),(40,38387748713333107682779172),(42,76171182126845786508296276),(43,139103993372873),(44,21103786595463959312112192978365235204),(45,13422452808),(50,569520428118585573870157635761),(51,316951037621289728648285913136),(52,7748506307153129291924),(53,68915560935102388437794967),(54,229264885522485),(55,9187518998432940753065),(56,15034024025),(57,579420622558131581900989022270),(60,10330613578822467108872),(61,15435874387),(62,106394106211230138722238556),(65,152837888065559),(66,9335174024613211070633),(67,1040457421493182481),(68,9408961000906169966761),(70,69826908004405),(71,1144051210724892853),(72,9187518998432873636009),(73,5152348606010644439239778492219517),(74,1085494519157563409),(75,188421),(76,136903694672053),(78,29621892683356498305671218),(82,9187537021628684099753),(83,1638472),(84,5111761500255229164754964839145557),(85,2292184663457153322232154608295977),(86,1148557009173995719),(87,14094276313011622625287),(88,623991300930485710774141329494),(89,8449626707038980866215),(90,34155954870292205649076265),(91,139654688669825),(92,10920981455571303841828),(93,69520023853918552218468502),(94,35667112149308592039059497),(95,623989483814946470259755106326),(97,292184982837843487968727736373),(98,6024492216248025827601882473627665),(99,13577312605487772540969),(100,127008761438399),(102,136897855725585),(103,9371954894728305049718),(104,1139548160517734580),(106,1126026914798297251),(107,1396146124611698710),(109,4169428084752466386985),(110,13023865240132715151364),(113,102766074175576428444819525),(114,27985420341),(115,1315106070263595045),(116,8523224523902394065032),(117,93695551328666912121307177),(118,1121467234104778769),(120,277331515939669825046215524356),(123,127004599197713),(124,5071191731404532763042662936101026),(128,9408965506706834194646),(129,8855401024668163768417),(130,4746529556447687467993549469286450),(132,125907504537763),(134,123151275597841),(135,1531352531200278634),(137,19932356661),(138,9408979019154983764174),(139,819750800968704162),(140,1035923583082487970),(141,1441222257891803153),(142,8523413693779246735528),(146,450664579540821275931996225586),(150,102767181178422665667059794),(151,136897855627281),(153,140204510535743),(154,102767550131329534155038805),(155,136905304842257),(156,9187041558037963022353),(158,38690238400128652887629841),(161,103070224362147356051603548),(164,1148557009979555999),(169,1121523315238396073),(171,76775645018611214795669588),(173,76473782543654718807998644),(174,1053967669210669108),(176,9224444022773874507949),(179,75264487748623466862289032),(180,1139548160517734604),(183,72846562344939213568090309),(186,72846488526432773200355496),(194,1535789601850622025),(195,1558357077809397842),(198,77077802691061419875950755),(201,72846562290880073174466728),(211,8855446061764754178084),(220,1135030257037328440),(223,169339824537696),(227,12080971833),(235,626473226597632970572810682548),(237,1121523314969731241),(239,128658162294893),(241,576490992430219284),(243,579425459516211980193158037586),(259,4685981960310769565737),(282,12215287865),(285,623989487541747281631124529238),(287,1080994218402152605),(291,130857387614403),(292,623994323761687703198775640191),(298,9298240000218908491828),(299,75264487748622919388438709),(301,13691871431),(303,567045152502929119836057821346),(304,34156213124709237515690025),(310,1459221259950293061),(314,38690312232140944469360728),(315,631425893781167082972886253758),(319,5152348603290967173475381256396885),(330,34155733486834875892203575),(332,871548476862227120909634297925),(333,126450682921004),(346,61149234385180179412489868812661612641),(347,4888645091397937381845502875017381),(349,7969898772228406386757),(350,9298240000217699975224),(353,68725986754615),(354,187475323494492),(360,4722875446256413892649),(362,106696227008139521461657641),(363,38387748641266718827282512),(368,13020602547),(369,75566645434563580237725866),(371,136901412946088),(372,1396239042001764439),(374,6641584539998219599912),(375,1139548159712133276),(377,563003286044205141),(378,2576158207668988363879482535878729),(381,38387748713333110032105513),(385,9187519004480523354313),(391,7261394823392441142172082740789252),(392,8264717874499565559861),(394,1144046261781299312),(396,140203907703006),(403,140204713033918),(413,1008923976489754678),(418,7379508346142130241592),(420,32644723813303972547600425),(421,9187518998432269656232),(422,1896062176394125362),(424,1148547113099739318),(429,8523427204579068395688),(430,316950432789386484268258631712),(438,7261870194180952373618037546737705),(445,12544348973407935283253),(450,217903139613466042903038165000),(451,128456891761202846606368809),(468,139103993340085),(480,61147084234340375401841265539505242116),(490,594280740356508393265670570086),(501,9187564043223293755517),(502,7896107283535029223496),(503,571997513322419684929301979177),(518,75566645439072127398961324),(519,267426182052153898518723575881),(521,99139296414993015154343943),(522,71939609694281063619567796),(524,1026889441832951884),(526,1040449725584162985),(544,8892371088304913244318),(562,126035202730828597627199582),(571,1148555909863891142),(599,871577495398589108745979756630),(605,14430134434),(617,132507192058014),(628,13208440772759567261766),(650,4888650045274046749079483991851178),(659,1945619916787433522),(686,1711438235534458972),(720,3800475159739217780742),(721,521333856164382235238530073498803922583556),(722,459389154841640964),(723,26373832708),(729,138550679412790),(730,3481897),(732,3547457),(733,4722938508749717618780),(734,4686004472810878763096),(737,1909591119768469554),(738,1823999633479827460),(739,1860051523867394098),(741,1073790980),(743,1896080320886358066),(744,19608344267834515087767680674813067302),(745,3252503),(748,3449113),(750,3514649),(751,3547417),(761,3449129),(764,3547433),(766,8855013685959795843113),(768,1927605518277951538),(770,2039865),(771,3449141),(774,29319698135450687801565234),(775,93700015981198792729231398),(777,3449143),(780,3547447),(784,13208440772759499882534),(801,3449161),(802,3481929),(806,3219787),(808,477423346976653316),(812,3449173),(814,1711436584387838005),(816,3383639),(818,3449175),(820,3514711),(822,3416411),(830,3514721),(833,572025880072429660),(835,3416421),(837,170431214968873),(843,3481959),(849,3481963),(856,3023201),(862,21269940112270350741262677988163846176),(863,1474612),(866,11806492721256757329961),(871,3416445),(872,8486258940773246214184),(885,140203505017047),(892,1031448572905144484),(896,1032511212105684937581129293909),(901,37783101309059611555962953),(911,13134644792563942072356),(912,224855228514308),(916,1148531167496429742),(922,1040435979809480854),(924,12215189561),(927,139653413519479),(929,139652339515511),(931,111225898279995991999160361),(1012,11806492730055333478441),(1045,13208440776058035019814),(1046,26306805766),(1053,1720445434923434039),(1055,3383607),(1056,342297762009759748),(1059,72846304045480136503001263),(1068,139104999809227),(1072,1004422027338637506),(1073,20771479618803674398715927390475829252),(1074,1126030764498788557),(1078,500950148459608887296795311547884270854185),(1081,3383655),(1083,16711950551),(1085,1121496924677259414),(1086,186922882998277),(1088,26575241222),(1091,4722938488406671867926),(1093,16711868617),(1094,1720444884563665006),(1095,2695465),(1096,12581255988849125736542),(1097,68725986803768),(1099,3383679),(1100,208915598680117),(1101,136903694655657),(1102,3416405),(1103,1148555360107946191),(1110,3547445),(1116,16711590057),(1118,11437512784544570728486),(1119,38690312137562602911449141),(1120,130857387729094),(1121,1148555360108077246),(1122,13577380161132323209233),(1125,208915800236124),(1126,1121500773102297238),(1127,4722938493904230006834),(1128,16711606453),(1130,2039897),(1133,4169428084752130842665),(1136,3416373),(1140,3246897203740405923845),(1141,3137889),(1143,1071983720075550921),(1144,1148555359436914895),(1146,1720445434923245630),(1147,576530577802059829),(1148,1071983720075288745),(1149,108203214755541699464314918),(1150,316950432383391463865967853604),(1151,12987079853770187407440),(1152,579410949233194352043008688215),(1156,1441221706256973880),(1158,38690312209626244464697417),(1159,1720445434923302967),(1161,2617376772),(1165,16711876665),(1166,130857656180934),(1172,1085494518957662415),(1177,1080989268317634665),(1178,84628054328772927718424596),(1179,127008962543780),(1181,8486529212276762550358),(1183,4685801174718790027190489144680599),(1185,1121515610670022728),(1193,125351238590548),(1208,1032474637598514425730978979908),(1209,12618104424505583263766),(1211,1080973870389534792),(1212,125357748158553),(1214,911162558709727166457323462729),(1215,1121499673590669476),(1216,1396180759429439510),(1224,1711438235534458977),(1230,102763085447247168528883785),(1231,111225898279995991999184937),(1233,89464680084048367610806280),(1240,3449191),(1244,871548477452536443168008872009),(1245,108202919607636519910039593),(1246,11363577186163293044772),(1247,12987084341976450695256),(1248,12987084341976450695253),(1249,136903627710648),(1250,616566683636723464178459287688),(1251,626472924181656554387066757173),(1252,39881505392317424999251759853202014293),(1259,316950432568012046783952158752),(1260,1720445434923499614),(1263,1711438235534327861),(1265,14020102025498623565916),(1269,14363025571),(1274,3481969),(1275,140204713033950),(1276,3023169),(1278,140203706376414),(1281,1753171),(1285,1148555359705424094),(1287,136904230772821),(1289,8855193830495250989109),(1290,11806492721256891646005),(1295,3615985225196395708471),(1296,128658297356387),(1297,84),(1298,12544240887017348177993),(1299,1148555359705292983),(1300,1531274456747122756),(1305,4722929492200452972592),(1306,4169401054355387367428),(1310,139653010866271),(1312,248),(1313,136354475982943),(1314,1441256891703107625),(1316,123159664386132),(1317,963869282814124084),(1318,1008923976355536948),(1322,3689691127900639641604),(1325,75566645434557533259415722),(1326,2080894),(1330,139652338999380),(1332,38690312137559852588695605),(1336,136904231796936),(1337,8449626707038980866210),(1339,139103993372896),(1343,12544222869869589839925),(1345,136903626752072),(1347,1441222256012804149),(1349,911162558709727164258098880589),(1351,186923486978101),(1353,22971546112217694292983812),(1360,9187532492732100952104),(1361,1053967671492370518),(1363,1711436585461653601),(1365,10920940896786378424337),(1368,17047142463),(1371,1071983720276877476),(1372,129758144536740),(1373,316951037805770683483469455401),(1374,8892402623398446432432),(1378,1835104),(1382,153937533927429),(1387,8634103157169857601608),(1388,576514084322132021),(1391,106390194929471083827011616),(1393,12987084341976316379209),(1394,132506923606212),(1395,1441221707330658345),(1399,1966192),(1401,125351037075500),(1406,2892097),(1415,1387155418501259314),(1416,14094172730220193103966),(1421,15385116041060580737074),(1422,12618104419557713788935),(1423,106692426456441132593840176),(1424,2064508),(1425,89468923177520469366997009),(1429,16711950537),(1431,1490998),(1436,12101964889459450740753),(1438,1535797850066878517),(1443,1866199586675567109017255218135060),(1444,562998337637646389),(1445,1121500773102297254),(1447,208915800236140),(1449,3023205),(1458,1008923970516992085),(1459,2109625644049796111800783270625302),(1460,140204511453366),(1466,316950433342838351573340012594),(1478,2596428236965737314757290521722921),(1481,2393542227604802178607947960188936),(1483,1891580569482657845),(1484,563003285439946802),(1490,792374717153399439218316820525),(1491,1387137825644060713),(1494,1042414428565379737773794803762),(1496,1711438235534270524),(1497,1540282755446382647),(1506,1585329197751697481),(1508,125907504636067),(1511,1531292599292960821),(1512,1261061227682373654),(1514,140203505017022),(1516,16913268829),(1518,131954080358574),(1519,13826089157),(1523,68916667825309700869210165),(1525,77078245444449335642669231),(1527,136901614280841),(1531,16711606441),(1532,11364221262482859532338),(1533,11437801045707048001543),(1536,114852675792884724252024917),(1538,9224412494277209637026),(1540,2596457948433337581058570909794372),(1541,13134644789265474297892),(1544,7768729923045614214247655920017490),(1549,16980467941),(1550,210015244525623),(1551,1896085267950264370),(1554,188022998622263),(1555,828761849185231011),(1558,819753550150434983),(1561,1126024166019317923),(1562,14020097521898660569180),(1563,11437512781245968597014),(1570,14094172730220193169518),(1577,1130530512412532905),(1578,8855513644349823500479),(1579,140203504623791),(1581,140203504885967),(1582,38689205319407381456240693),(1583,292188005373825520915821674546),(1585,15033409629),(1589,105015575691415),(1590,12080275508),(1591,12987084341975980875856),(1592,12215287859),(1594,140202699579566),(1595,1071983720075288751),(1600,139103993372872),(1603,105014904578210),(1605,13825851550),(1609,117659958689843),(1613,140204511314015),(1620,1441214009675595817),(1621,75566645443575728972800163),(1629,4340881352284805527031056983302226),(1645,860287595661549730),(1646,130857387729062),(1647,1148547113099706558),(1656,15034138713),(1657,128658296299604),(1658,139654890127489),(1661,1126026914529951907),(1669,126456052047991),(1670,9224435015574619676847),(1672,139653413257335),(1677,138554573062273),(1685,1148555359436857534),(1692,139654889996417),(1695,131956428775508),(1696,1148555358832681135),(1703,1400681613029261353),(1712,1144046262788341919),(1713,9224435015574619766949),(1716,1026913081601327153),(1717,12214501439),(1719,1135030265761734742),(1722,93700237486278054523879480),(1724,96720264251701981606477884),(1730,623994323614113751709416030302),(1731,126456051843135),(1734,579425458335557327774339121212),(1735,132506923606180),(1744,115460828308220207189229662),(1749,1053965466764976234),(1753,1008916275277758545),(1756,84628054238694336826081288),(1758,13208400238713586335751),(1761,12987084341976316444689),(1762,123157382692915),(1768,767577836680365726217831694392),(1769,15237542086271746850866),(1778,93700385132288238238482538),(1780,93700606493217122753101936),(1806,9371972933316875649124),(1807,130872418655815255791927356),(1808,9187514477239113941156),(1810,1080987067951882292),(1811,1035951068255494246),(1812,1026943869000753252),(1816,2393579379407761440904856046477362),(1823,9298240000219848032368),(1835,170438665093204),(1839,1441222253529726993),(1841,123153960378452),(1848,423386749323591735),(1850,1080981566970929238),(1851,69520023849408354581758088),(1857,1896066026497024053),(1859,292183471533013031491092258866),(1861,128453091209504457738747945),(1864,19607898000339364141698279417187581960),(1866,111225898279995991932051497),(1867,7464521014882105008915716632264805),(1868,594281949282472145071744262238),(1871,1080990367829262441),(1875,12214501433),(1877,11438008246481795735652),(1879,68915487143593352350146645),(1880,13422567513),(1885,128649974612012),(1888,11806925112455281147966),(1904,1531274456680013892),(1915,68916151172330213094441044),(1916,9298240005718211592301),(1921,1035951068255592550),(1927,1148555360108077278),(1936,316950433158366409985731764298),(1938,1148547113099706543),(1939,1080987069293690961),(1941,9408961000904961990831),(1947,1769956439092232196),(1951,819750801170038951),(1953,1661890391416750121),(1972,125359358771293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118406286051555 0x1db404a876b001e 0x36402180870eba 0x11fc280408781ee) (w 0x1dbc000876b001e 0x17cc34386af1816 0x1840318aab0be2 0x25601e803f1d76)) (q (w 0xdec003c0070eb1 0x1d843af8321027a 0x2274000876f1116 0x4f403b8006818b) (w 0xd943b0875f0146 0x3142eb85431116 0x43b1876f0832 0x117c3b5875d1656))) (q (q (w 0x17c302809508ba 0x3dc06c8ebb00ba 0xf401f808715e6 0x2f62003c76d0086) (w 0x97c3b040439656 0x2ce4154836504f6 0x1d6c201840504ca 0x36407f8427085a)) (q (w 0x1d7422c8aab0256 0x11f420c89df0086 0x18402e80630272 0xf401f80070536) (w 0x189c32185f30aaa 0x33472f86250d9e 0x277a043c21d03ea 0x2aac22c875d0086)))) (q (q (q (w 0x1c14d8d8f01b2 0x17cc2aa803d007e 0x397c31286cf0c4e 0x1da410e81f5019a) (w 0x114c5914043810e 0x189c2f9804315e6 0x6a40fa821d1cbe 0xfc003829b0242)) (q (w 0x26a021c0cd007a 0x21ec0e1807f00ea 0x3fc3ad819d03fe 0x2aac09580d901fa) (w 0xa6c030805d00be 0x1d6401e803f000e 0xf8203fc5f30bb2 0x17c031836517b2))) (q (q (w 0x150c043c7630aaa 0x1fc22c875d1656 0xa6c313862b0cfa 0x33401e803f000e) (w 0x7ec066811b0086 0x1fe06c81268087 0x123c38f8b530a0d 0x115c030806301be)) (q (w 0xf401f80070536 0x44c48d8aaa812b 0xfc003829b08ae 0x26e021876b007a) (w 0x141423e8ab9001d 0x1dac03080630a0e 0x7a410e8e5e8147 0x28c35b85b90a92))))) (q (q (q (q (w 0xa6c22b809b01b2 0x1d9401e803f000e 0x10c3b580ed012a 0x2f647418678812b) (w 0xe0404387610ebe 0x3b42aa809506fe 0x24d2043c0430ed6 0x17c3af807706ee)) (q (w 0x21e04385d90eba 0x143b884c700cd 0x1d8a033c06100c6 0x131c3b880051132) (w 0x21c35786d30a0a 0xa6c22b806100c6 0x3b401e803f000e 0x162a043c0430ed6))) (q (q (w 0xe6c1ee83b5148a 0x1dc400285510ec6 0x1414260800f098e 0x18c31386790d5e) (w 0xa6c22b806100be 0x3b401e803f000e 0x1d7204ac0430ed6 0xdd43af409b821a)) (q (w 0x3b402f806307c2 0x2aaa062c7630736 0x270c0f480a301b2 0xfc003829b08ae) (w 0x10c3b580ed007a 0x10aa051c0950be6 0xab4132843500fe 0x28c3ae809b1672)))) (q (q (q (w 0x141c3b2847d0802 0x19ec36789f5154e 0x18c00780c50cee 0xa6c22b806100ba) (w 0x3b401e803f000e 0x190c2f980430ed6 0x1d6a03fc763012a 0x7a40ff812b01fe)) (q (w 0x1dac22b806100ba 0xfc003829b0086 0x270c0438759007a 0x141202ec0950be6) (w 0x370c33d89f500fe 0x18c1cd805d0136 0x1c14d845700c2 0x1dac076803d007e))) (q (q (w 0x17643b87630086 0xf401f80670535 0x1d8c04d835c80cf 0x115c02f875d00ce) (w 0xf401f80070536 0x1d84021876b01da 0x1c043af406780ba 0x19dc3b487650802)) (q (w 0x1af41ee8481091e 0x17c031839b076e 0x1dac3b180ed00c2 0x1fc002804e80ff) (w 0x1d6402e876100ce 0x10c3b58457010e 0xfc003829b0aaa 0x31145a54043807a)))))) (q (q (q (q (q (w 0x174509875880bb 0x20ac4dd80fd0eb6 0x26c429b812107ee 0x231435588970d5e) (w 0x43b584c708ae 0x1c14d80430ede 0x1d9202ec03d007e 0x15bc2c9805d006e)) (q (w 0x1dbc000876b0242 0x17659587630086 0x222c3af8c6f0ec1 0x231435a867d00c6) (w 0xa6c000876b08ae 0x1d8c01e803f000e 0x19e021876f1656 0x5a402388590819))) (q (q (w 0x1d7c1cb86bd08fa 0x3c19389f7076a 0x17c03180670982 0x43b5845700c2) (w 0xf401f80070536 0x1dc42a68b2b0ec6 0x167c021876f00ba 0x43b58b2b0ec6)) (q (w 0x2232023c0430ede 0x131c46286ab112e 0xfc14d84570a6e 0x1dac0978007007a) (w 0x176021876f0002 0x143b1839701b5 0x1d743af805d0ee2 0x1dbc000876b008e)))) (q (q (q (w 0xfc003829b0086 0x1db2003c76d007a 0x11fc017403d819a 0x1dbc0008136805f) (w 0x1db201ec76d007a 0x1dc0f1403f8a8a 0x8043ac875b0ebe 0x1d5c02f803f0406)) (q (w 0x1e01e876d000e 0xf622280ad0229 0x101c26d88f906a1 0x10e5b287cc807f) (w 0x11e26385930ae5 0x2d9a02ecc1b0ea1 0x1d041fb805f91aa 0xa4013802b1836))) (q (q (w 0x17a030c74f064a 0xac030874907f6 0x1d3c1928029004e 0x2974002873c80bf) (w 0x61a030c3bd076e 0x154439e84710736 0x5640784063800a 0xe6c4c8855b0726)) (q (w 0x1cca033c0070b1e 0x143c18283170552 0x131c3a680670e7a 0x109413280630ea6) (w 0xfec26087490092 0x10ec21e874107ea 0x19b4322869711f6 0xd1c33186670d9e))))) (q (q (q (q (w 0x1d3c02f875100c2 0x9401386e90056 0xc9429e842f0052 0x10c42c880ae80bf) (w 0x1994370805f0672 0x14f401383bd068e 0x2b92031c02b064a 0x145a03fc04902de)) (q (w 0xe0418b854b00ca 0x1fc3a084510e66 0x10bc26084c70e9a 0x18843a4805f0672) (w 0xef41a386670d2e 0xa4192853d004e 0x1743a0405f8056 0x17c21f83f700c6))) (q (q (w 0x199c34b86210e92 0x14f401383bd068e 0x1760158029064a 0x19b436786e900cd) (w 0x1d4401486210cc6 0x1cf4023874d0002 0x1b84333869700ba 0xac1de83470cca)) (q (w 0x17e29e8325004e 0x264424d84990ca1 0x163c1cd839300be 0x11c3a680010ea2) (w 0x1b3c374805d0e7a 0x199437086630cda 0xd1c33386970c42 0xc9429e8027077a)))) (q (q (q (w 0x11e3a7802b0052 0x2fdc45c8bfb0e55 0x1c9a02ec54503d2 0x150c1b2805d00f2) (w 0x1d4c002873d004a 0x19ac30c85df008e 0xac3a78061068e 0x11e192853d004e)) (q (w 0x1cf202eca8f0e6d 0x36e202fc0050736 0x2fdc393807706ee 0x222c3998025004e) (w 0x18e3a780470e76 0x1cdc031860517f5 0x186434c85dd0e9e 0x18143a740638d36))) (q (q (w 0x388461b872e80cb 0x1c9c032812901b2 0x9c031872b1172 0x1d3c2178029004a) (w 0x18e34d86190bf2 0x343463a40659b7a 0x1fe2a885850b06 0x14442a282b70a85)) (q (w 0x131c3a68d8f10ee 0x10f4260807f0ea6 0x1d243a0803900c6 0x1941fa83fb07ee) (w 0x1d3c21780290056 0x3a4201cc0470e76 0x22e4397872b032e 0xd9422c872717ee))))))) (q (q (q (q (q (q (w 0x15142a1873303d2 0xa401280271116 0x1cec3a780390e6e 0x227402e4039808e) (w 0x7fc39580790bae 0x1cf41bc8025004e 0x1c9c29b8753000a 0xe429f872f17ee)) (q (w 0x11c39d888b0e66 0xe63a785450e9e 0xdf439e80c10141 0x7a4012802706ca) (w 0x130455b40478a8a 0x1b84091857501b2 0x74c30a86130b6a 0x94013853b0466))) (q (q (w 0x1d340c581e90052 0x1c9c01c87450006 0x2fa02ec5450406 0x1c9c02e8753000a) (w 0xc101874d009a 0xe43a28029004e 0x1762aa854503d2 0x277c369861301ad)) (q (w 0x1743958029004e 0x1d342cc805f0e5e 0x105202fc0050e7a 0x1d141ff805f09a2) (w 0x1cbc02e85450072 0x1774023854280bf 0x1d4c29d8bfb0c2e 0x7a402e872b00be)))) (q (q (q (w 0x4a2023c72f0a8a 0x118406c8413111e 0x150c39983650df2 0x1c9c1ad873d1116) (w 0x404288770e9a 0xa401280470ea2 0x7a401c874507fe 0x43a840478a8a)) (q (w 0x22741c38bcf0e9a 0x1cf45e885d70bb6 0x150c1b2837d0e6e 0xffc0258733004e) (w 0xe43a280310e4e 0x151402381ff0e56 0x2e4c28e83848063 0x65c1bb826900ee))) (q (q (w 0x1cac39782350e6e 0x9c45c81530122 0xc43a08029004a 0xe43a2888b0e66) (w 0x1e443b873c808f 0x9a415586490bbe 0x1c9c22f873706ee 0x1d044458733008e)) (q (w 0x94013802b0062 0x268c020874c8063 0x192444e85f91dc2 0xac22f82ab0c82) (w 0xe43a28029004a 0x9a4018873b06d2 0x22e439340298e6e 0xe1403b872b0052))))) (q (q (q (q (w 0xc84012802704d2 0xc439d873706d2 0x36428f89bc8053 0x23843308937163a) (w 0xe142eb85d504ca 0x940138077013e 0x10619080390e8a 0x1cf429c80050ea5)) (q (w 0x176c3338079163a 0x59c3a68727070e 0x1d04020872b0006 0x1d1401280270052) (w 0x1cdc1b483210072 0xa5c01d80310e76 0x18419f40298c0a 0x17540138bd08073))) (q (q (w 0x234439540418e6e 0x1ccc595873d0082 0x2cac39940418052 0xdbc05040298052) (w 0x9401380c103e2 0x10439780290e7a 0x962ea80310e76 0x1cdc19083670071)) (q (w 0x9433080290e7a 0x9c01580310e76 0x1c2e580258e9e 0x1dd41a487a4804f) (w 0x1ed2014c7ad0f56 0x167c2ce87b30002 0x167c400402b8f56 0x25dc3de40318fde)))) (q (q (q (w 0x79400481e08073 0x10600389128013 0x168a023c0250b41 0x1c2e2405d804a) (w 0x94003888080bf 0x94003882c80c3 0x19601285a680c7 0x210203fc0251469)) (q (w 0x218a042c007004a 0x9452a4087804a 0x26e003830e812b 0x16204fc0250b49) (w 0x2a4a02cc007004a 0x3cda050c007004a 0x1c1e040a3800e 0x1c0064025804a))) (q (q (w 0x1e00380dc801b 0x2012056c081110d 0xdb2057c8010002 0x1f4a05fc873107e) (w 0xfdc05740c592a6 0x33600085551016 0x1942023c0eb008d 0x155c1c98497092a)) (q (w 0x19b43678bd913c6 0x116024804481af 0x155a024c097004d 0x31dc64540d983be) (w 0x1ca206dc92909a6 0xd4c03440dd846e 0x37e326806280d3 0x3b63c284531015)))))) (q (q (q (q (q (w 0x3b6076845d0da1 0xf7a051c0a300c5 0x35042c340f1963e 0x1f9a079c3cf1916) (w 0x1468d40f5876e 0x31540a440f799ea 0x1413b800101e6 0x3ee1db87e281e7)) (q (w 0xb22083cd610481 0x68c00440df81be 0x41c26f80dc8013 0x4360008aee820f) (w 0x1e2088c20118a5 0x440540798106 0x161a041c80d1c4e 0x41e62b8583020e))) (q (q (w 0x154450580c917a9 0xc6408340c98802 0x2fc31141078aa2 0x44e0f88ca908ae) (w 0x59c5ee897f1ced 0x80c09d813f02e2 0x426084803b01de 0x19dc4b8849100b1)) (q (w 0x304134845b178a 0x13044fe800e80b3 0x2660498098822b 0x46e2b4823f05dd) (w 0x1dda030c5d300c1 0xd0a08fc99f12fa 0x183c30b86690102 0x3f40ec802b0a82)))) (q (q (q (w 0x150c223827906ca 0x1624294847703d2 0x1342688f0f0a8a 0x2062aa8d39064a) (w 0x23443be80bd0055 0xfec29e83251172 0xed402683190fe6 0x3f62ce85551a72)) (q (w 0x371429388ad037d 0xc942a281e901fa 0x20478183fb0a7a 0xed402683190fe6) (w 0x1f7c2ce85551a72 0x1e2040ca430b3a 0x2f7a01ac03500c2 0x15442c18d6309be))) (q (q (w 0x109c2128061947a 0xedc3f287e10802 0xed407a8481091e 0xed4030407988fa) (w 0x100421384250802 0x120424787f30fde 0x18623e80790fea 0x1e63f983b70fc9)) (q (w 0x3f63e68a031811 0x1f8449d80870f99 0xb1c04a40878e0e 0x1f3407e870b1e42) (w 0x21c208854306ca 0xedc1cd87070fc6 0x11c006408781ea 0x7ac47e8ba5071e))))) (q (q (q (q (w 0x292c30386130b72 0x157445c86d30db2 0x8b4058833b1926 0x15442c381071ade) (w 0x1840408555076a 0x1f8c38380f50426 0x28f403c8ac5076e 0x28f42a88a0a801b)) (q (w 0x361da8079001a 0x11a428d809f1179 0x176430986a3159a 0x1b4c36a83910316) (w 0x7a4023cb4f1466 0x150c2a28e3f06ca 0x23c411680dd0676 0x2042aa83b50b0e))) (q (q (w 0x34231800f00c2 0xedc0df4079885e 0x4444688aef0476 0x2d3c36986070aaa) (w 0x1e6030808100f2 0xcec71f822f008d 0x184040855500f2 0x10bc0068463001e)) (q (w 0x150c1b2854503d2 0x1df41db877a808f 0x1e607d87f080c3 0x8657780211499) (w 0x234419d82d11c7d 0x84c04085550042 0x28f40238079001a 0x1f7c11a80108043)))) (q (q (q (w 0xcec638822f010e 0xfec231800f0102 0x3451e804700f2 0x2fdc01080611172) (w 0x1842006c02100c2 0x1f7c3ca82e900da 0x8bc2a281e91126 0x865fb833b1172)) (q (w 0xedc5258a8f0f99 0x1b4c32c8607037e 0x23440408c631196 0x1b3c5d881b8808f) (w 0x7bc2aa868b0c22 0xfac102406d8426 0x8bc2a2806d00f2 0x8403080470676))) (q (q (w 0x422006c00d0102 0x226c0b389370572 0x32ac643402181de 0x96c238816108f6) (w 0x136c66f88c110ca 0x2d1a023c4010aa2 0x99c0424061841e 0x16241a7847680db)) (q (w 0x1e626885431186 0x211c55e81310325 0x1102040c929088e 0x160c44f83cb069e) (w 0x150c03c80810a52 0x1e600284d10a8a 0x2712040c0cb0231 0x21612b89c317de)))))))) (q (q (q (q (q (q (q (w 0xa0c17181771e7d 0x15442238445050e 0x26a043c40709b6 0x2474007409b9362) (w 0x434590409f8982 0x297448687d28163 0x2b43d340cb800a 0xdc450980cb014a)) (q (w 0x43dc87cd14ca 0x1452e85950462 0xd3437040ad90ee 0x30c3f140cb91ea) (w 0x151c1b280cb0f76 0x1cfc1918a130402 0x1452e82310002 0x2f9a061c20f0332))) (q (q (w 0x294509851d0a72 0x21dc05689c70186 0x1452e85950002 0x1eec551802e814b) (w 0x21dc3dd845b0fca 0x21dc3e6402f8646 0x307c550402f805e 0x17f41fc86e10a8a)) (q (w 0xbc29c88cf11ea 0x16540cc82310002 0xbe052800514ba 0x2fdc5a383891b41) (w 0x1894573877f0646 0x1dc30188e1112e 0x1f444bc8b0f03ee 0x16541078199005e)))) (q (q (q (w 0x2cac058800514ba 0x1cc532402f9642 0x395a039c2310a72 0x2fdc3038613161e) (w 0x1cc4468a130dc2 0x32042a1800f06ca 0x42ca88771406 0x297410781990352)) (q (w 0x40178aef000a 0x2602017cb211656 0x20ec37086130092 0x41d4800f0b2a) (w 0x1452e853b03d2 0x1443b87428093 0x179c073805080e7 0xbec242848300be))) (q (q (w 0x1dd4230820700e6 0x80c02487b10df6 0x40078a5d0462 0x23442a280050752) (w 0xef41f640498d7e 0x150c43b88d11286 0x16c0028a5d07a6 0xbc05880490f1e)) (q (w 0x1822017cb211656 0x1260df877d1d16 0x2d1c3018dd31ed1 0x1461918077161e) (w 0xfdc31383990135 0x1f440708a15052a 0x1f5c69f8d6b0f4e 0x1443e781a70f72))))) (q (q (q (q (w 0x83c11a8c7100e2 0x16e1cb8e3080a3 0x8d4038801300a1 0x16c3cb401398e2) (w 0x1e543c7879118da 0x4e0388c710026 0x1e5c1cb81851449 0x1e543ce878f0f22)) (q (w 0x16e57e8ca880a3 0x1964197887d00d9 0x2f1414a86790422 0x17e11783970646) (w 0x2c2036c071014e 0x1b40f8822f1126 0x1ce01f808680db 0x2eca022c5510089))) (q (q (w 0x1e4c3c687010cc6 0x343a185ba810f 0x2b1452e858f0746 0xacc059409b9116) (w 0x29e06982e2814b 0x2972056c65d0f19 0x2b2058c3a30d06 0x14ec685808f811e)) (q (w 0x1b7c36780b10152 0x2a652e85550746 0x2a9c60e808f0f65 0x1e92047ca5d0746) (w 0x90c2bb40ad983a 0xf6c2ad808f1a22 0x227432c86770da6 0x36840568373144a)))) (q (q (q (w 0x29742c783a30772 0x23e04d8ac50152 0x2a63d28a250f59 0x18c48786fb00c9) (w 0x2b1452e83b90b1e 0x119410485ce80c7 0x156c208801900ce 0xee4191866d0b1e)) (q (w 0x13cc1d18a5d0d9e 0x194758832e80cb 0x23c04d8ac50746 0x1b8432c86df0646) (w 0x35c3e2406580c6 0xcbc19a8373002a 0x26c2c785550746 0x2b1452e83b90646))) (q (q (w 0x18c37086590dbe 0x13a204dcd1100ca 0x23fc40580670542 0x9b41b989b90532) (w 0x26c00c87210c6a 0x23c2088d1100ca 0x1b9433e86e11362 0xb4c2c7855b02b2)) (q (w 0xee4191866d0726 0x18c36f86cf186a 0x19656283a314ba 0x1941ff88d51821) (w 0x163c1d1832300c6 0x18e0478ac514ba 0x1964096853705e9 0xe8c57789b90cf2)))))) (q (q (q (q (q (w 0x29741dc83230b1e 0x22445474065958a 0x1f143c78537098e 0x2441dc80650f82) (w 0x163c10089c3003e 0x7e0318ac514ba 0x29742c780930a85 0x7e00f8063158a)) (q (w 0x262032c0770f1d 0x29742c7801f17ee 0x152200fc063158a 0x13c03181ff0706) (w 0x922027c01f0aaa 0x15542a18383006e 0x18c00f804f17ee 0x7e5628a5d0b1e))) (q (q (w 0x13e36b867d1381 0x297456283a30d05 0x23e468806280cf 0x18a048c1db0121) (w 0x3465d409397ee 0x19c29c851d0b1e 0x23c56283a314ba 0x1cd42608b108133)) (q (w 0x26e1ff8a730326 0x26c13282c5065d 0x14c0458eb11822 0xffc06d89290096) (w 0x2974033851d0b1e 0x24c0478ac50746 0x7e0318099003e 0x29fc032899d0f2d)))) (q (q (q (w 0x232c36986590662 0x19c28e858f1d62 0x23c56283a314ba 0x12c1dc801e8097) (w 0x297403180990696 0x1e6200fc093158a 0x14dc047801f117e 0x29742c780670a3a)) (q (w 0xd200fcac50746 0x232c025c6d30bb2 0x167417683450746 0x222c2a2836503d2) (w 0x2b145fb854311a2 0x232a029c3390392 0x2b141d1859d009e 0xd8a029c053001a))) (q (q (w 0x63414784bb0046 0xb449f402381ba 0x67404888cd1696 0x138c011402d83fe) (w 0x3cac63a802d01ba 0x34c1478a5a8047 0x336c6168cfb13d6 0x101c7928445088e)) (q (w 0x18e06a8cda805b 0x111c08b8c2d1865 0x27d408f406597d6 0x3640a186d5026a) (w 0x3c033c1df1266 0x2b141d1840707fe 0x19a045c555009a 0x19e2aa804d0746))))) (q (q (q (q (w 0x1f603e82d50f05 0x300436b867d15c5 0x3ac41d1830b00fa 0x1f403687a480fb) (w 0x1e42aa804d158a 0x1f600f80531116 0x222c03c87390579 0x23e2aa801f00a6)) (q (w 0x136c023834f0889 0x1e4045808f00fa 0x11e2a1801f1116 0x1114430802d19bd) (w 0x1e40458543048e 0x136c2a880531116 0x11c033402d803e 0x2b1403c802d001e))) (q (q (w 0x2e62016c01f1116 0x2b142aa825518e2 0xec03c816700a6 0xc0a023c02d003e) (w 0xffc0238289083a 0x31ac1b14047805a 0x14a40858c750b16 0x7c02984450896)) (q (w 0x2a2033c02d083a 0xe8c2aa814300da 0x11c0ef8053158a 0xb4268888b007e) (w 0x3aba033c01f00ce 0x15540a1832f01c6 0x1a203eceb10746 0x3a4170807500de)))) (q (q (q (w 0x1f419882031136 0x19c14680790286 0x77c4458eb10076 0xe8c016803f008e) (w 0x7c1918555158a 0x13c06c402d80a6 0x2b141d1859d0077 0x7c01f802d001a)) (q (w 0x860018020808f 0x842ce8311010d 0x14c562804707fe 0x860168cf1001a) (w 0x2cf41ff8a8f010d 0x14c56283a3010e 0x11e01683ff001a 0x134422280a519b9))) (q (q (w 0x29c402385991b0a 0x7c56285550a86 0x84016800d00a6 0x13c2ab404787fe) (w 0x1341ff83a31df2 0x3004480404f8aaa 0x19dc36984af15de 0x994197889d0cb2)) (q (w 0xc8c56283a3009e 0xb4678800d00a6 0x11c2aa8003009a 0x111a001c01f0192) (w 0x136c203806500c6 0x1554026803b0aa2 0x14c00f8ac50746 0xc010802d001a))))))) (q (q (q (q (q (q (w 0x842ce83ea8043 0xb45384021958a 0x1e4c0ae8a1e8077 0x7a41918b490f1a) (w 0x7c01d80730a8a 0xb4678800d00a6 0x2e5a001c0210006 0x2b1454783a30cb2)) (q (w 0x1ce416140218d7e 0x1e940258b4e805b 0x14c562802b0eea 0x5d423e802d0077) (w 0xce445c8053158a 0xb60108543141e 0x304449813313ad 0x14a4161802b0b66))) (q (q (w 0x2b141d18555005a 0x22e40298739141e 0x1f02015c01f0042 0xb63fe87810692) (w 0xb429f859d16e9 0x28840ef80290336 0xc8c56283a30056 0x8445c800300a6)) (q (w 0x11f4161803a8053 0x16140b981790a2a 0x133c62d873918ea 0x283c01485510632) (w 0x22e40298ac50672 0x7e538801f0042 0x1ce430982f31ae9 0x1b4c2ce88ca8053)))) (q (q (q (w 0x14c56283a30052 0x222c00688b90006 0xcd2001c021003e 0x660138019002a) (w 0x156c19186d30cb2 0x2b1410985990746 0x7c0018aee803f 0x7e1cf88ca8007)) (q (w 0x19641cf83230031 0x29742c8801f0da6 0x288c001c003000a 0x665b480f2800b) (w 0x6ca00fc19d0175 0xd2a00ac015002e 0x31743c740178122 0xc8c29b83b905ea))) (q (q (w 0x1f3c05a87b88043 0xf2014c7790fae 0x12ba015c40709b6 0x1b94332867d12e6) (w 0x115c3bf402d8dc2 0x407680af0ffa 0x28543c8403b9642 0x11e612877a807b)) (q (w 0x33cc3bc80ab0f71 0x1f4a025c7cf0fa6 0x2c845ec80030052 0x14fc2e8402980e2) (w 0x662a68018809b 0xd2002c005005d 0x1764309868b00e2 0x1ee41cd88cb0da6))))) (q (q (q (q (w 0x143e78e630ef2 0x2c84017c0030672 0x2c8400187d30002 0x5fc19340358002) (w 0x29744bf8b210102 0x8c410682131696 0x62c65486c5045a 0x1dc1cb8060809f)) (q (w 0x71c1bc8d3f0646 0x1401c8e250332 0x18346bc4053806a 0x2d2031c199041e) (w 0x1dcc3c78791072e 0x2344029803300c6 0x19600280d080c7 0x12415a89f900c5))) (q (q (w 0x289c007806508fa 0x1401480710a9a 0xa601980351d3e 0x1bac080404995de) (w 0x19e0028ac480c7 0x39c2034c0b7019d 0xe5c6d9406f864a 0x2cba038c3df07b6)) (q (w 0x33c41db88d100de 0x1be0338339000a 0x6e2039c8d1165d 0x2c8400180051ad6) (w 0x1ce41618b2e80eb 0x224a03ecb2100ce 0x19c4688d6b1d4e 0x2422040cb210006)))) (q (q (q (w 0x2702043c1f10146 0x18ac33e87cd0086 0x15bc1188ca9147a 0x43f3859f000a) (w 0x22e43bd80670102 0x3a5404a408b80de 0x28a41f08309011f 0x18ac32c89f50cfa)) (q (w 0x17c65486270c52 0x3044688b2f045e 0x19c3f3859f0e0e 0x3c3f288b90ef6) (w 0x1f34000854d00c6 0x14021808119e2 0x1be0458a5d00de 0x14146b4847f1d31))) (q (q (w 0x24cc08f8ad70616 0x9fc1dc8ef68117 0x19c3758a5d0127 0x1bc040800104ae) (w 0x15bc04940959172 0x204000825700ce 0x1ac44df409380de 0x3ac477b83970116)) (q (w 0xa543dc408b8b3e 0x1ddc56b8b8c8133 0x22c1c4809900be 0x1ce4116820d0b3e) (w 0x8c695811b165e 0x24cc0498a5d0a9a 0x95c75880951172 0x2040008067000a)))))) (q (q (q (q (q (w 0x2aec3bc402380de 0x8c577408b8f72 0x1f5a011c0810002 0xe5c2de408b8116) (w 0x19c1dc8eb10116 0x22c29d80728117 0x30142a68a5d016e 0xffc08e80851792)) (q (w 0x400280230016 0x3e2011c06f0102 0x111c14782e1014e 0x23bc2a7809f048e) (w 0x1304000800f080e 0x8e040806f0046 0x304678800d07b5 0x232c36b867d00ce))) (q (q (w 0x3600280031cc6 0x145908bd91386 0x36cc29b82d680df 0x9d2039c7d30fae) (w 0x3ac403989c90a6e 0x29741dc8005016e 0x23ac2bb407380ce 0x8c429b80c100e2)) (q (w 0x3ac41cb87d30fae 0x297405b80730772 0xe0a038c067000a 0x1ce2a88547144e) (w 0x2c8403a80031d4d 0x33405e87848103 0x19c002806c810b 0x22e4688a23165e)))) (q (q (q (w 0x24e46888b90e71 0x15dc1ea8bad0dc1 0x29745588d110772 0x2cbc0cd8067000a) (w 0xf5c16780de812b 0x2eb433886790726 0xe5c597819b0a7e 0x270204cc32300ce)) (q (w 0x1e044058d8700b6 0x16e03383970132 0x1dfc1258a8b0145 0x21408980c10dea) (w 0x14fc5d686270d5e 0x326c08a822d0066 0x19c04a805b076a 0xc8c0008b2f0336))) (q (q (w 0x16e04085550076 0x14fc000859f0109 0x1445c805b0106 0x153c597846300ce) (w 0x22c468808100ae 0xdd401183230126 0x353c6e8405b80ce 0x1f341bf889b0ef2)) (q (w 0x35ac062853f0022 0x24c02d87d30fae 0x204000808b00ae 0x19c4688b2f0336) (w 0xec4dd40118046 0x28842aa8001001e 0x185434b807500af 0x66c008802301d6))))) (q (q (q (q (w 0x1de46b58739165e 0x280c52481e680b7 0x80c44d89c306ca 0x44011800500b6) (w 0x13a03acbf700b7 0x11fc3a3804f93f2 0x400787d71a7e 0x1f543e8877900de)) (q (w 0x440118067000a 0x16e02d807503fe 0x105c13c837f0575 0x11c2cf847f09fa) (w 0x37946f48eab18be 0x19c00d803b00ae 0xc5908001001e 0x171c34285cf0d5e))) (q (q (w 0x180433485c30d2e 0x28840cd85270c32 0x44597853f0046 0x6e45c805b0646) (w 0x1ac61389c30011 0x7fc0ce8bf7003e 0x3a5a004c0230036 0x20c007880b009e)) (q (w 0x202403380050002 0x6e01187810022 0x6c59080030fa5 0x245fb80230ffa) (w 0x1ec04e87e28037 0x7e0cd82031386 0x202c2cf8f431d29 0x2c82023c809001e)))) (q (q (q (w 0x1e0402380010586 0x2cbc6c381f1003e 0x288400487fd0036 0x26008802300ce) (w 0x1f401b888b0031 0x2600480110046 0x234400480010101 0x17c3c240099172)) (q (w 0x3ac400087790eee 0x1f0c06388128033 0x3fc05f804d0d56 0x4007822f0032) (w 0x2cbc39c80330336 0x19c0008e9f11a2 0x6600480110046 0x440118e9f00a9))) (q (q (w 0x6459080030012 0x19c1cd800c8023 0x4401a80191642 0x2645c80230012) (w 0x2041bf8bf70069 0x2c840028bd9001a 0x3b02008c5430002 0x1e4407282310c4a)) (q (w 0x459080030012 0x6600280b714ba 0xe6c006801700f1 0x640008b2100ce) (w 0x600080810022 0x2e2006c59f0fd1 0xec56f80a10082 0x18ac2f980e50cfa))))))))) (q (q (q (q (q (q (w 0x3447486270c4a 0x83c1db80c106de 0x1f8a006c0670b3e 0x29a2008c06711ee) (w 0xe5c4e040198462 0x14e44ec86e50cfa 0x4712806714ba 0x2452687930f22)) (q (w 0x1c4e0401b800a 0x471286f70f32 0xe5c3c98005149a 0x1e004879100ce) (w 0x27d4184808f065d 0x19e433d80f10cb2 0x1e6c13089c10182 0x62c0038063001e))) (q (q (w 0x19423e8bf70ee6 0x2c8400d854d072e 0x293400183670642 0x38943c887930f3a) (w 0x2403380050dee 0x1dc03040078002 0x71c00fc1990037 0x280c003800917ee)) (q (w 0x387a011c00519e2 0xf6c52e86810112 0x292410780c10032 0x8c3eb8d3f0f9a) (w 0x33c4003800100ce 0x2e9c03f4023800a 0x62c31380f10c0e 0x1de46bc800f08fa)))) (q (q (q (w 0x1534044802b0ace 0x83c060801914ba 0x1f5c69f87031492 0xe541cb8bd90086) (w 0x19c0028cf10046 0x6600381990002 0x29c2011c8f70f99 0x43a00cc019000a)) (q (w 0x1ee432c8b1b008a 0x1fa446d86270c4a 0x1de4107853d001a 0x66400287cd0fa6) (w 0x408181c71406 0x7a006c0670012 0x240e38067072e 0x34501800519e2))) (q (q (w 0x36003801917ee 0x25c1fb805d095d 0x1b9401685cf0cfa 0x276400883970dc2) (w 0x297439f8a3d0046 0x1c0cc8067001a 0x1467880191406 0x36ac00e8e28801b)) (q (w 0x153403280670206 0xfdc1fd8009016e 0x1400080f70106 0x46006801917ee) (w 0x44743853d1ce9 0x3dc69f8083072e 0x40338005001a 0x6450180070332))))) (q (q (q (q (w 0x1a006ca83000f 0x14c02440119116 0x240e3800100ce 0x3414b842f000e) (w 0x660008aee801b 0x1400680b702ad 0x36004842f0002 0x1534032807303ad)) (q (w 0x365fb800c803b 0x27d45fc83ff10d9 0x18a42f986070c86 0x1de43dc8f270c4e) (w 0x5c75881c71af2 0x1f4c0cc820f0122 0x3400c87911a7e 0x40048067000a))) (q (q (w 0x3ac400d400d800e 0xc8c00481c70332 0x1dca00dc067072e 0x2400d878f07de) (w 0x2bbc03383971d62 0x24400680170002 0x5c00d401f800e 0x14400680070122)) (q (w 0x40048005003e 0xc200bc007002e 0xe4029840f0016 0x1941ba847d0022) (w 0x1405b80830a9a 0x2c8400380010012 0x5c1cb83230006 0x1c200dc00d00ce)))) (q (q (q (w 0x40048005003a 0x1c0058201002e 0x7600680031642 0x64010802914b9) (w 0x2400e8033038e 0x19c00b8397000e 0x1e008801b001a 0x14005854d02b5)) (q (w 0xfc04080010012 0x189401e400d800e 0xc109879101ca 0x1405b800900ce) (w 0x1e42001c0071562 0x2b64008c53b011a 0x3452e80b71562 0x19c0048007165e))) (q (q (w 0x27e40434017800a 0x1e3c02c83a1004a 0x387475880170dee 0x418a80110016) (w 0x297405b80031642 0x1c597888b001a 0xe00280670012 0xc004800705cd)) (q (w 0x11543dc40038066 0x4033801300da 0xc597888b0a7e 0x2bbc0028009000e) (w 0x2c6c356400d8002 0x167c15a820f1b1a 0x10bc0258323020a 0x3c23e8aef0a7e)))))) (q (q (q (w 0x2c842a68a7700ca 0x19c0028e9f005e 0x1c6388b2f0002 0xc217888b0012) (w 0x2c040400f801a 0x1a2005c00d000e 0xc29f800b001e 0x1c5978009000a)) (q (w 0x31c409280668007 0x240018793000e 0x18140038b2f045e 0x8bc3138a868007) (w 0x2bbc2cf8b2f0006 0x60338001000e 0x83c3038015004d 0x2cbc00181eb0002))) (w 0xa41000e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h13 h17 h23 h29 h32 h33 h39 h45 h58 h60 h106 h116 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4149,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1410,(R u121 Z2519 121),Z3531⟩,⟨(R u12 Z484 12),Z1774,Z2755,Z3764⟩,⟨(R (R Z921 u17 17) u23 23),(R u71 Z2003 71),Z2882,Z3916⟩,⟨(R u71 Z1156 71),Z2266,Z3257,Z4042⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4166 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1525,Z2574,Z3613⟩,⟨(R u12 Z552 12),Z1811,Z2781,Z3805⟩,⟨Z951,(R u57 Z2067 57),(R u57 Z2926 57),Z3939⟩,⟨(R u121 Z1252 121),Z2340,Z3317,Z4061⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R Z1584 u93 93) u96 96),Z2632,Z3653⟩,⟨(R u32 (R u12 Z758 12) 32),(R Z1850 u116 116),Z2806,Z3840⟩,⟨Z1004,Z2193,(R u57 Z3015 57),Z3965⟩,⟨(R Z1318 u122 122),Z2414,Z3373,Z4107⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u65 Z1684 65),Z2666,Z3716⟩,⟨Z863,(R u70 Z1940 70),Z2847,Z3883⟩,⟨(R u70 Z1093 70),(R Z2221 u123 123),(R Z3184 u58 58),Z3995⟩,⟨(R Z1370 u123 123),Z2461,Z3488,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 (R u13 Z1434 13) 29),(R u121 Z2528 121),Z3568⟩,⟨Z516,Z1780,Z2760,Z3778⟩,⟨Z929,Z2025,Z2888,Z3923⟩,⟨(R u32 Z1178 32),(R u45 (R u13 Z2280 13) 45),(R (R Z3262 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1530 u93 93) u96 96),(R (R Z2591 u116 116) u122 122),Z3617⟩,⟨(R u70 Z674 70),Z1822,Z2787,Z3825⟩,⟨Z975,(R u121 Z2106 121),(R u121 Z2939 121),Z3946⟩,⟨Z1269,Z2369,Z3321,Z4067⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1609 32),(R (R Z2644 u116 116) u123 123),Z3660⟩,⟨(R (R Z791 u76 76) u96 96),(R (R (R Z1875 u5 5) u33 33) u39 39),Z2817,Z3866⟩,⟨(R (R Z1054 u69 69) u93 93),Z2197,(R (R (R Z3102 u116 116) u122 122) u123 123),Z3969⟩,⟨Z1322,Z2425,Z3382,Z4111⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1707,(R Z2721 u61 61),Z3722⟩,⟨Z873,(R u70 Z1947 70),Z2854,Z3895⟩,⟨(R u70 Z1100 70),Z2225,(R (R Z3206 u122 122) u128 128),Z4005⟩,⟨Z1375,Z2472,Z3500,(R Z4129 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,(R u32 (R u29 Z1483 29) 32),Z2541,Z3574⟩,⟨(R Z524 u76 76),Z1794,Z2765,Z3784⟩,⟨Z937,Z2043,(R (R Z2907 u116 116) u128 128),Z3927⟩,⟨(R Z1213 u96 96),(R u45 (R u13 Z2291 13) 45),(R u32 Z3268 32),(R Z4052 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 (R u29 Z1538 29) 32),Z2595,Z3632⟩,⟨(R Z682 u77 77),Z1826,Z2792,Z3829⟩,⟨Z982,(R Z2140 u58 58),(R u121 Z2943 121),Z3950⟩,⟨(R Z1294 u58 58),(R (R Z2378 u106 106) u109 109),Z3331,Z4072⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1613 32),Z2650,Z3670⟩,⟨(R u65 Z828 65),(R u6 Z1912 6),Z2837,Z3875⟩,⟨(R u6 Z1069 6),Z2203,(R u121 Z3142 121),Z3975⟩,⟨Z1346,(R Z2431 u109 109),Z3390,(R Z4116 u106 106)⟩⟩,⟨⟨(R u65 Z409 65),Z1722,Z2747,Z3737⟩,⟨Z889,(R u71 Z1988 71),Z2858,Z3900⟩,⟨(R u71 Z1142 71),(R u12 Z2232 12),Z3231,Z4013⟩,⟨(R u32 (R u12 Z1381 12) 32),(R Z2485 u128 128),Z3509,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4162 u60 60),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u29 Z1490 29),(R Z2563 u58 58),Z3579⟩,⟨(R u12 Z534 12),Z1800,Z2770,Z3791⟩,⟨Z947,Z2059,(R (R Z2911 u116 116) u128 128),(R Z3933 u60 60)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u45 Z2331 45),Z3278,Z4057⟩⟩,⟨⟨(R Z188 u76 76),Z1579,Z2616,Z3644⟩,⟨(R u71 Z730 71),Z1840,Z2797,Z3833⟩,⟨(R Z1000 u116 116),Z2170,(R u57 Z3011 57),(R Z3958 u106 106)⟩,⟨Z1306,(R u45 Z2385 45),Z3339,(R Z4102 u106 106)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u65 Z1676 65),Z2657,Z3710⟩,⟨Z845,(R u6 Z1923 6),Z2841,Z3879⟩,⟨(R u6 Z1077 6),Z2214,(R (R Z3180 u58 58) u61 61),Z3983⟩,⟨Z1353,Z2457,Z3434,(R (R Z4120 u60 60) u106 106)⟩⟩,⟨⟨Z453,Z1746,Z2751,Z3760⟩,⟨Z896,(R u71 Z1997 71),Z2867,Z3908⟩,⟨(R u71 Z1150 71),(R u12 Z2241 12),(R Z3235 u61 61),(R Z4037 u106 106)⟩,⟨(R u12 Z1389 12),(R u57 Z2493 57),Z3515,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1416,(R u121 Z2522 121),Z3563⟩,⟨(R (R Z500 u9 9) u15 15),Z1775,Z2756,Z3774⟩,⟨(R (R Z924 u17 17) u23 23),(R u71 Z2004 71),Z2883,(R Z3917 u106 106)⟩,⟨Z1158,(R (R Z2271 u76 76) u106 106),(R (R Z3258 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1526,Z2586,Z3614⟩,⟨(R u12 Z553 12),Z1812,Z2784,Z3806⟩,⟨Z972,(R u57 (R u45 Z2070 45) 57),(R u57 Z2927 57),Z3940⟩,⟨(R u121 Z1257 121),Z2341,Z3318,Z4062⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1590 32),Z2639,Z3654⟩,⟨Z769,(R Z1851 u116 116),Z2807,Z3841⟩,⟨(R u29 Z1013 29),Z2194,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z3966⟩,⟨(R Z1319 u122 122),Z2415,Z3375,Z4108⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1687,Z2700,Z3718⟩,⟨(R Z866 u17 17),(R u70 Z1941 70),Z2849,Z3884⟩,⟨(R u70 Z1095 70),(R Z2222 u123 123),Z3193,Z3999⟩,⟨(R Z1371 u123 123),Z2462,Z3489,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u29 Z1450 29) u61 61),(R u121 Z2529 121),Z3569⟩,⟨Z519,Z1784,Z2761,Z3780⟩,⟨Z931,Z2028,Z2889,Z3924⟩,⟨(R u32 Z1181 32),(R u45 (R u13 Z2283 13) 45),(R Z3263 u123 123),Z4047⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1531 u93 93) u96 96),(R Z2592 u122 122),Z3618⟩,⟨(R u70 Z676 70),Z1823,Z2788,Z3826⟩,⟨Z976,(R (R Z2112 u106 106) u109 109),(R u121 Z2940 121),Z3947⟩,⟨(R Z1291 u58 58),Z2371,Z3322,Z4069⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R u32 Z1610 32),(R (R Z2645 u116 116) u123 123),Z3661⟩,⟨(R u65 Z821 65),(R (R Z1900 u69 69) u109 109),(R (R Z2832 u23 23) u39 39),Z3868⟩,⟨(R (R Z1055 u69 69) u93 93),Z2198,(R (R (R Z3103 u116 116) u123 123) u128 128),Z3970⟩,⟨Z1343,Z2427,Z3384,Z4112⟩⟩,⟨⟨(R u65 Z396 65),Z1710,(R Z2722 u61 61),Z3724⟩,⟨Z875,(R u70 Z1949 70),Z2855,Z3896⟩,⟨(R u70 Z1102 70),(R u12 Z2227 12),(R (R Z3207 u122 122) u128 128),Z4007⟩,⟨(R u32 Z1376 32),Z2479,Z3501,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 (R u29 Z1485 29) 32),Z2551,Z3575⟩,⟨(R u12 Z528 12),Z1795,Z2766,Z3786⟩,⟨Z939,Z2045,(R Z2908 u116 116),Z3928⟩,⟨(R Z1215 u96 96),(R (R u45 Z2297 45) u61 61),Z3272,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1541 32),Z2601,Z3635⟩,⟨(R u71 Z720 71),Z1827,Z2793,Z3830⟩,⟨Z988,(R Z2141 u58 58),(R u121 Z2944 121),Z3955⟩,⟨(R Z1295 u58 58),(R (R Z2380 u106 106) u109 109),Z3333,Z4073⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1670 65),Z2651,Z3696⟩,⟨(R u65 Z830 65),(R u6 Z1915 6),Z2838,Z3876⟩,⟨(R u6 Z1071 6),Z2205,(R (R Z3155 u93 93) u109 109),Z3977⟩,⟨Z1347,Z2435,Z3425,(R Z4117 u106 106)⟩⟩,⟨⟨(R Z417 u77 77),Z1731,Z2748,Z3756⟩,⟨Z892,(R u71 Z1991 71),Z2859,Z3901⟩,⟨(R u71 Z1144 71),Z2234,(R Z3232 u61 61),Z4032⟩,⟨(R u12 Z1383 12),(R Z2486 u128 128),Z3510,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4163,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1492 32),(R Z2565 u58 58),Z3589⟩,⟨(R u12 Z548 12),Z1801,Z2771,Z3792⟩,⟨Z948,Z2060,(R u57 Z2920 57),Z3935⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u45 Z2332 45),(R u32 Z3279 32),Z4058⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1581 u93 93) u96 96),Z2618,Z3645⟩,⟨(R u71 Z732 71),Z1847,Z2802,Z3835⟩,⟨(R Z1001 u116 116),Z2188,(R u57 Z3012 57),Z3959⟩,⟨Z1307,Z2388,Z3341,Z4103⟩⟩,⟨⟨Z315,(R u65 Z1679 65),Z2659,Z3712⟩,⟨Z856,(R u6 Z1925 6),Z2843,Z3880⟩,⟨Z1079,(R Z2217 u123 123),(R (R Z3181 u58 58) u61 61),Z3985⟩,⟨Z1354,Z2458,Z3436,(R Z4121 u106 106)⟩⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z1754,Z2752,Z3761⟩,⟨Z897,(R u71 Z1999 71),Z2869,Z3909⟩,⟨(R u71 Z1152 71),Z2254,(R Z3237 u61 61),Z4038⟩,⟨(R u32 (R u12 Z1392 12) 32),(R u57 Z2499 57),Z3517,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1422 u76 76) u96 96),(R u121 Z2523 121),Z3564⟩,⟨Z512,Z1777,Z2757,Z3775⟩,⟨Z926,Z2011,Z2884,(R Z3918 u106 106)⟩,⟨Z1163,(R (R Z2275 u76 76) u106 106),(R (R Z3259 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1528 u93 93) u96 96),(R (R Z2588 u116 116) u122 122),Z3615⟩,⟨(R u70 Z670 70),Z1818,Z2785,Z3816⟩,⟨Z973,(R u57 (R u45 Z2076 45) 57),(R u57 Z2928 57),Z3941⟩,⟨(R u121 Z1258 121),Z2343,Z3319,Z4065⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1595 32),(R (R Z2641 u116 116) u123 123),Z3656⟩,⟨(R (R Z786 u76 76) u96 96),Z1852,Z2808,Z3854⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z2195,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z3967⟩,⟨(R Z1320 u122 122),Z2416,Z3378,Z4109⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1693,Z2706,Z3719⟩,⟨(R Z868 u17 17),(R u70 Z1944 70),Z2850,Z3885⟩,⟨(R u70 Z1097 70),Z2223,Z3204,Z4001⟩,⟨(R Z1372 u123 123),Z2466,Z3491,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4155 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1481,(R u121 Z2532 121),Z3570⟩,⟨(R Z521 u76 76),Z1786,Z2762,Z3782⟩,⟨Z933,(R Z2035 u39 39),Z2901,Z3925⟩,⟨Z1196,(R u45 (R u13 Z2285 13) 45),Z3266,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1534,(R (R Z2593 u116 116) u122 122),Z3619⟩,⟨(R u70 Z677 70),Z1824,Z2790,Z3827⟩,⟨Z977,Z2124,(R u121 Z2941 121),Z3948⟩,⟨(R Z1292 u58 58),(R (R Z2376 u106 106) u109 109),Z3327,Z4070⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1611 32),(R Z2646 u123 123),Z3663⟩,⟨(R u65 Z824 65),(R (R Z1902 u69 69) u109 109),Z2833,Z3873⟩,⟨(R u6 Z1063 6),Z2200,(R u121 Z3132 121),Z3971⟩,⟨Z1344,(R Z2429 u109 109),Z3385,(R Z4113 u106 106)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1716 u33 33),Z2729,Z3733⟩,⟨Z880,(R u70 Z1950 70),Z2856,Z3897⟩,⟨(R u70 Z1103 70),Z2228,(R (R Z3210 u122 122) u128 128),(R Z4009 u60 60)⟩,⟨(R u12 Z1378 12),(R Z2482 u128 128),Z3505,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4160,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u29 Z1486 29),Z2560,Z3577⟩,⟨(R u12 Z529 12),Z1798,Z2767,Z3787⟩,⟨Z942,Z2051,(R Z2909 u128 128),Z3929⟩,⟨Z1216,Z2329,(R u32 Z3273 32),Z4055⟩⟩,⟨⟨(R u12 Z161 12),(R u29 Z1547 29),Z2613,Z3641⟩,⟨(R u71 Z721 71),Z1830,Z2794,Z3831⟩,⟨Z994,(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3956⟩,⟨Z1296,Z2382,Z3335,Z4075⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1673 65),Z2653,Z3707⟩,⟨(R u65 Z832 65),(R u6 Z1918 6),Z2839,Z3877⟩,⟨(R u6 Z1073 6),Z2209,Z3158,Z3978⟩,⟨Z1348,Z2450,Z3432,(R Z4118 u106 106)⟩⟩,⟨⟨Z421,(R Z1741 u106 106),Z2749,Z3758⟩,⟨Z894,(R u71 Z1993 71),Z2862,Z3905⟩,⟨(R u71 Z1146 71),(R u12 Z2236 12),(R Z3233 u61 61),Z4033⟩,⟨(R u32 Z1386 32),Z2488,Z3512,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4164,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1494 32),(R Z2566 u58 58),Z3591⟩,⟨(R u12 Z550 12),Z1802,Z2776,Z3801⟩,⟨Z949,Z2061,(R u57 Z2921 57),Z3937⟩,⟨(R u121 Z1246 121),(R u45 Z2334 45),(R u32 Z3280 32),Z4059⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1582 u93 93) u96 96),Z2619,Z3651⟩,⟨(R Z735 u77 77),(R Z1848 u116 116),Z2803,Z3837⟩,⟨(R Z1002 u116 116),Z2191,(R u57 Z3013 57),Z3963⟩,⟨Z1309,(R u45 Z2394 45),Z3352,Z4105⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u65 Z1681 65),Z2660,Z3713⟩,⟨Z858,(R u70 Z1935 70),Z2844,Z3881⟩,⟨(R u70 Z1086 70),(R Z2219 u123 123),(R Z3182 u61 61),Z3991⟩,⟨Z1356,Z2459,Z3437,(R Z4122 u106 106)⟩⟩,⟨⟨(R (R Z471 u76 76) u106 106),(R (R Z1769 u33 33) u39 39),Z2753,Z3762⟩,⟨Z898,(R u71 Z2000 71),Z2880,Z3910⟩,⟨(R u71 Z1153 71),Z2255,Z3251,Z4040⟩,⟨Z1403,(R (R Z2511 u17 17) u33 33),Z3519,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 (R u13 Z1431 13) 29),(R u121 Z2525 121),Z3566⟩,⟨Z513,Z1778,Z2758,Z3776⟩,⟨Z928,Z2022,Z2885,Z3919⟩,⟨(R u32 Z1174 32),(R u45 Z2277 45),(R (R Z3260 u123 123) u128 128),(R Z4045 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1529 u93 93) u96 96),(R (R Z2589 u116 116) u122 122),Z3616⟩,⟨(R u70 Z673 70),Z1820,Z2786,Z3817⟩,⟨Z974,(R u121 Z2104 121),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3945⟩,⟨(R Z1263 u93 93),Z2346,Z3320,(R Z4066 u106 106)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1608 32),(R (R Z2642 u116 116) u123 123),Z3658⟩,⟨(R (R Z790 u76 76) u96 96),(R u45 Z1860 45),Z2811,Z3861⟩,⟨(R (R Z1051 u69 69) u93 93),Z2196,(R (R (R Z3101 u122 122) u123 123) u128 128),Z3968⟩,⟨(R Z1321 u122 122),Z2418,Z3380,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1704,Z2707,Z3721⟩,⟨(R Z870 u17 17),(R u70 Z1946 70),Z2853,Z3886⟩,⟨(R u70 Z1099 70),Z2224,(R (R Z3205 u122 122) u128 128),Z4003⟩,⟨(R Z1374 u123 123),Z2468,Z3495,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 (R u29 Z1482 29) 32),Z2537,Z3572⟩,⟨(R Z522 u76 76),Z1789,Z2764,Z3783⟩,⟨Z935,Z2042,(R (R Z2906 u116 116) u128 128),Z3926⟩,⟨(R Z1210 u96 96),(R u45 (R u13 Z2289 13) 45),Z3267,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 (R u29 Z1535 29) 32),Z2594,Z3620⟩,⟨(R u70 Z679 70),Z1825,Z2791,Z3828⟩,⟨Z979,(R Z2138 u58 58),(R u121 Z2942 121),Z3949⟩,⟨(R Z1293 u58 58),(R (R Z2377 u106 106) u109 109),Z3328,Z4071⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1612 32),Z2648,Z3665⟩,⟨(R u65 Z826 65),(R u6 Z1909 6),Z2834,Z3874⟩,⟨(R u6 Z1067 6),Z2201,(R u121 Z3136 121),(R Z3973 u60 60)⟩,⟨Z1345,(R Z2430 u109 109),Z3388,(R Z4115 u106 106)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1718 u33 33),Z2730,Z3735⟩,⟨Z886,(R u70 Z1951 70),Z2857,Z3899⟩,⟨(R u71 Z1139 71),(R u12 Z2230 12),Z3211,Z4011⟩,⟨(R u32 Z1380 32),(R Z2484 u128 128),Z3508,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4161,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u29 Z1488 29),(R Z2562 u58 58),Z3578⟩,⟨(R u12 Z533 12),Z1799,Z2768,Z3789⟩,⟨Z945,Z2054,(R (R Z2910 u116 116) u128 128),Z3931⟩,⟨(R u57 Z1220 57),(R u45 Z2330 45),(R u32 Z3274 32),Z4056⟩⟩,⟨⟨Z164,Z1578,Z2615,Z3642⟩,⟨(R u71 Z729 71),Z1836,Z2796,Z3832⟩,⟨Z998,(R Z2143 u58 58),(R u57 Z3010 57),(R Z3957 u106 106)⟩,⟨Z1297,(R u45 Z2383 45),Z3337,Z4076⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1675 65),Z2654,Z3708⟩,⟨Z840,(R u6 Z1920 6),Z2840,Z3878⟩,⟨(R u6 Z1074 6),Z2211,(R (R Z3179 u58 58) u61 61),Z3981⟩,⟨Z1350,Z2456,Z3433,(R Z4119 u106 106)⟩⟩,⟨⟨(R u12 Z437 12),(R Z1744 u106 106),Z2750,Z3759⟩,⟨Z895,(R u71 Z1994 71),Z2865,Z3907⟩,⟨(R u71 Z1148 71),(R u12 Z2238 12),(R Z3234 u61 61),Z4036⟩,⟨(R u32 (R u12 Z1387 12) 32),(R u57 Z2490 57),Z3514,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4165 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1496 32),(R Z2567 u58 58),Z3593⟩,⟨(R u12 Z551 12),Z1803,Z2780,Z3803⟩,⟨Z950,Z2064,(R u57 Z2922 57),Z3938⟩,⟨(R u121 Z1251 121),(R u45 Z2335 45),(R u32 Z3284 32),(R Z4060 u60 60)⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1583 u93 93) u96 96),Z2620,Z3652⟩,⟨Z739,(R Z1849 u116 116),Z2804,Z3839⟩,⟨(R Z1003 u116 116),Z2192,(R u57 Z3014 57),Z3964⟩,⟨(R Z1317 u122 122),Z2413,Z3372,Z4106⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1682 65),Z2663,Z3715⟩,⟨Z860,(R u70 Z1938 70),Z2846,Z3882⟩,⟨(R u70 Z1089 70),(R Z2220 u123 123),(R (R Z3183 u58 58) u61 61),(R Z3993 u106 106)⟩,⟨Z1365,Z2460,Z3439,Z4124⟩⟩,⟨⟨Z474,(R (R Z1772 u33 33) u39 39),Z2754,Z3763⟩,⟨Z907,(R u71 Z2002 71),Z2881,Z3915⟩,⟨(R u71 Z1155 71),Z2257,Z3252,Z4041⟩,⟨Z1405,(R u121 Z2516 121),Z3524,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
