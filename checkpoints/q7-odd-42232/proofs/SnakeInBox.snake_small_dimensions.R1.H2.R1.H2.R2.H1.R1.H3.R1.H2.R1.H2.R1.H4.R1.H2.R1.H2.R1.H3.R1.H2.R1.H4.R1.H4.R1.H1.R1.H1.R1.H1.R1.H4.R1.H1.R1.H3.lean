import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138554169589866) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 53331750412361) (lf 7449927759)) (node (lf 47832446984211) (lf 1531963) (lf 123709622509769) (lf 17249050845)) (node (lf 10805829787) (lf 141300197744801) (lf 53332690034775) (lf 3318163)) (node (lf 819750800968704162) (lf 114912455614661) (lf 130857387475110) (lf 117660227125306))) (node (node (lf 1679517) (lf 3959873587) (lf 1080978823360118984) (lf 141303419363565)) (node (lf 31337759301653) (lf 35738221977645) (lf 9150593986187843240136) (lf 1157563659344150720)) (node (lf 106113677910169) (lf 6644359235) (lf 1008928926708973774) (lf 117657945423896)) (node (lf 1044931881915957384) (lf 58829979623499) (lf 136904835915945) (lf 131954281152576))) (node (node (lf 5570256915) (lf 103366241058964) (lf 50583239802900) (lf 9445818464106941382832)) (node (lf 972865490711117960) (lf 139101174472877) (lf 1810525) (lf 3293453)) (node (lf 6644129827) (lf 116561924391109) (lf 141302345474265) (lf 123156577386536)) (node (lf 3288703013) (lf 7315529805) (lf 495455339820105770) (lf 131955623329876))) (node (node (lf 99516071190675) (lf 35737953558569) (lf 51682885648406) (lf 16712007896)) (node (lf 6241624093) (lf 105015911309487) (lf 123709890977997) (lf 3211559)) (node (lf 98967590600869) (lf 118211393151171) (lf 1892455) (lf 128654940913716)) (node (lf 3288719399) (lf 1695823) (lf 139104127639757) (lf 138553095848026)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 62128917192781) (lf 132507192058063)) (node (lf 100615582834835) (lf 279256166205636634) (lf 119311441666201) (lf 1153060608667254972)) (node (lf 10671579287) (lf 141300197630113) (lf 6510338127) (lf 3342701)) (node (lf 22542605918217) (lf 119310502125705) (lf 62129454243881) (lf 128655343566906))) (node (node (lf 647199) (lf 1482805) (lf 5839167571) (lf 132507192074417)) (node (lf 252219172996694036) (lf 68723570810925) (lf 9150593986187843141784) (lf 3195139)) (node (lf 123708011454621) (lf 111063963566275) (lf 1004422578034032798) (lf 126454038577176)) (node (lf 32438747488291) (lf 120410416455883) (lf 132506789159081) (lf 123158724870216))) (node (node (lf 10403111059) (lf 279253966913847318) (lf 121510599237829) (lf 679987)) (node (lf 10404368998033204142098) (lf 9298023808194401632412) (lf 51133398294605) (lf 3244303)) (node (lf 93469629776035) (lf 56630151028807) (lf 9445746397716005191888) (lf 136350717116456)) (node (lf 7315365933) (lf 3984911095072614334532) (lf 1941613) (lf 123159664394326))) (node (node (lf 117110136283283) (lf 66524279136297) (lf 122610110881991) (lf 2072795)) (node (lf 10805813397) (lf 864796144299262110) (lf 121510733455517) (lf 3309867)) (node (lf 56628540153895) (lf 963883583378350274) (lf 4058752127208773959718) (lf 116560447045686)) (node (lf 11879702699) (lf 14027448523) (lf 1135039063399416012) (lf 131956428636256)))) (node (node (node (lf 145138219417609) (lf 132503030833321) (lf 114912858317001) (lf 1080995317913796814)) (node (lf 118209782161559) (lf 1548349) (lf 123709622493337) (lf 141304224686305)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 6376054815) (lf 3219847)) (node (lf 92919941079177) (lf 128107668906181) (lf 66528037642313) (lf 109964048269376))) (node (node (lf 1695919) (lf 270246767524986900) (lf 6107619411) (lf 132507057856689)) (node (lf 88520954929301) (lf 106115557187757) (lf 423388948615282762) (lf 3293443)) (node (lf 1008911880453079196) (lf 1459212463857246274) (lf 53332622934048) (lf 138548666662936)) (node (lf 102815948431523) (lf 129206509461699) (lf 1080992019110232232) (lf 131954818023496))) (node (node (lf 46732801122323) (lf 12752183446) (lf 120960776315076) (lf 8121024568)) (node (lf 2214830107) (lf 4362592315) (lf 53332555767885) (lf 3277077)) (node (lf 1315075283132653602) (lf 56630687948871) (lf 9445746397715736690848) (lf 105565196386356)) (node (lf 11879686309) (lf 15906480331) (lf 68726792478797) (lf 131955757547606))) (node (node (lf 117110136348821) (lf 66524816023605) (lf 122060287959190) (lf 1794235)) (node (lf 14832345237) (lf 292768064666533936) (lf 139103322218701) (lf 3195205)) (node (lf 127004935774371) (lf 1035945575865442498) (lf 131407277777095) (lf 1490998)) (node (lf 11745452199) (lf 13893198023) (lf 1957999) (lf 1917034)))) (node (node (node (lf 13423018121) (lf 1080969475564880044) (lf 132505178579145) (lf 1974385)) (node (lf 963857191877664914) (lf 33539064504349) (lf 136904298930377) (lf 141303956250817)) (node (lf 53328528777241) (lf 5033730115) (lf 123710025162959) (lf 102264782405656)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 136905372803303) (lf 123158187999296))) (node (node (lf 1812111379) (lf 12617949348) (lf 6107586579) (lf 9445818464107210014928)) (node (lf 720660063086346376) (lf 103916399665309) (lf 14967087323) (lf 3178765)) (node (lf 2885984291) (lf 117111747322053) (lf 141302345490649) (lf 109962437656616)) (node (lf 1053944579064430763) (lf 5167996997) (lf 59930565173323) (lf 123159530176596))) (node (node (lf 46732801187861) (lf 35737953558581) (lf 120960574849172) (lf 141303956185305)) (node (lf 4093911069) (lf 4228341791) (lf 68725718556749) (lf 3277083)) (node (lf 99517413531813) (lf 127007083520195) (lf 6913024035) (lf 119858847760436)) (node (lf 15906349229) (lf 14832738501) (lf 13429734148749316948012) (lf 1785946))) (node (node (lf 1237015) (lf 35737953443865) (lf 123709622509781) (lf 8389492828)) (node (lf 2214846487) (lf 106115691421873) (lf 8265136760400524181660) (lf 3342667)) (node (lf 100617059360931) (lf 57729796874309) (lf 130857454854342) (lf 138550679928886)) (node (lf 16040452263) (lf 16040714439) (lf 7584210991) (lf 128658296356966))))) (node (node (node (node (node (lf 548883) (lf 138554572243056) (lf 548883) (lf 548883)) (lf 35737416605737) (lf 62127843434569) (lf 132507192090855)) (node (lf 47832447049751) (lf 33539064487979) (lf 136904298930391) (lf 16980484285)) (node (lf 10805829783) (lf 106115557105825) (lf 6510338139) (lf 3162467)) (node (lf 1035923583082487970) (lf 128106595147973) (lf 1908841) (lf 123157785346106))) (node (node (lf 1679533) (lf 3691405347) (lf 1080987069898670284) (lf 132507192107217)) (node (lf 31338296188951) (lf 68723839311925) (lf 8265118743802991411352) (lf 1157563658807279808)) (node (lf 123705863954585) (lf 13356277955) (lf 1008928926708973726) (lf 119856968712216)) (node (lf 1044931881915941000) (lf 58829979639883) (lf 128108608430249) (lf 138551351017536))) (node (node (lf 3025491222364862709779) (lf 279253966913945638) (lf 46734747664404) (lf 9445818463007429755056)) (node (lf 50031738724379) (lf 139101174472861) (lf 53332555817045) (lf 3326221)) (node (lf 11208532131) (lf 1630279) (lf 123709890961569) (lf 1376296)) (node (lf 4094042157) (lf 6241755205) (lf 495454789460115498) (lf 136353669906516))) (node (node (lf 117108257235091) (lf 35737953558553) (lf 47834259308566) (lf 140754200363224)) (node (lf 10805813403) (lf 105015911309471) (lf 123709890977949) (lf 3309863)) (node (lf 1368103) (lf 127007486173379) (lf 56631493189671) (lf 131953475846196)) (node (lf 3154468903) (lf 5436465223) (lf 139104127639725) (lf 1835104)))) (node (node (node (lf 1597603) (lf 132503030849705) (lf 62128917192777) (lf 132507192058031)) (node (lf 118207768879251) (lf 270248416591036442) (lf 136903762043033) (lf 141304224751857)) (node (lf 12819095707) (lf 869299194305052832) (lf 6510338079) (lf 3285391)) (node (lf 57727112224777) (lf 128106595147913) (lf 66527500755017) (lf 131953878499386))) (node (node (lf 148439304618014) (lf 31339638579221) (lf 6107603027) (lf 141303419363537)) (node (lf 252215324504653832) (lf 68723570810909) (lf 1794139) (lf 3219847)) (node (lf 123708011454617) (lf 46734143692867) (lf 1843297) (lf 128653061865496)) (node (lf 58827026554915) (lf 120410282221763) (lf 136904835670185) (lf 1638472))) (node (node (lf 84672462880915) (lf 279253416822489110) (lf 121510599237781) (lf 6577340466)) (node (lf 120407194820755) (lf 9298010295745849426076) (lf 68725718605909) (lf 3293455)) (node (lf 1351717) (lf 56630687899719) (lf 8302034753247350751392) (lf 138549740404776)) (node (lf 3984766962290204688420) (lf 14027432139) (lf 68727060930667) (lf 1753174))) (node (node (lf 99516339658901) (lf 66524279136281) (lf 122610110881943) (lf 2072763)) (node (lf 12684894365) (lf 860289795624386718) (lf 123709890928845) (lf 3277117)) (node (lf 10847144907794660253730) (lf 1035941177416278210) (lf 468430992672604198) (lf 117659958689846)) (node (lf 11879702695) (lf 14027448519) (lf 1135039063399415980) (lf 136354475212896)))) (node (node (node (lf 145140367032329) (lf 132504104607917) (lf 132505178595533) (lf 1080995317913796782)) (node (lf 118209782145171) (lf 35738222026805) (lf 136903762026697) (lf 141304224686273)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 123710025195735) (lf 92369177608216)) (node (lf 128104447402149) (lf 128106595131529) (lf 66528037642281) (lf 116561118134336))) (node (node (lf 13825851550) (lf 252230719546621972) (lf 5839151171) (lf 141303419314385)) (node (lf 119307280507029) (lf 106115557187741) (lf 423388948615282714) (lf 3326211)) (node (lf 1008911880453079192) (lf 112713432342723) (lf 53332622835744) (lf 98967321215016)) (node (lf 129204227498147) (lf 129207314800843) (lf 1117020816129196200) (lf 138551887888456))) (node (node (lf 29139004497941) (lf 12282282134) (lf 990910679573102740) (lf 991288)) (node (lf 1946378261) (lf 4362592311) (lf 68725987057749) (lf 3277079)) (node (lf 95119098552483) (lf 12027736546106405347394) (lf 9445746396616225063072) (lf 109963242962996)) (node (lf 12685025453) (lf 14027432133) (lf 68726792478765) (lf 136353804124246))) (node (node (lf 810733705035423890) (lf 31339638497305) (lf 118761685827734) (lf 138554170359994)) (node (lf 14832607389) (lf 292768064666533920) (lf 139103322218653) (lf 3227973)) (node (lf 100617059377319) (lf 1646665) (lf 131407277777063) (lf 126456051843126)) (node (lf 12819226795) (lf 14966972619) (lf 62129856929895) (lf 1966192)))) (node (node (node (lf 13423149193) (lf 3691421747) (lf 132506252353741) (lf 508967238281003088)) (node (lf 963870386419851410) (lf 68723570860085) (lf 123709622395033) (lf 141303956119745)) (node (lf 53330676293657) (lf 6644342851) (lf 123710025162911) (lf 105563317338136)) (node (lf 792726454291169416) (lf 8560262138234951729288) (lf 132506789404873) (lf 1572928))) (node (node (lf 3422724115) (lf 12617949332) (lf 1744981) (lf 9445818464107210014896)) (node (lf 972865490711134356) (lf 106115557138605) (lf 14967070923) (lf 3195149)) (node (lf 6644080675) (lf 112163609419970) (lf 123710025179297) (lf 116559507521576)) (node (lf 1053944579064422562) (lf 7315497035) (lf 59930565173291) (lf 1736788))) (node (node (lf 10182836931263069331474) (lf 31339772813353) (lf 990910679573102740) (lf 140754200363224)) (node (lf 6241394717) (lf 106115691405495) (lf 68725718556701) (lf 3277089)) (node (lf 94569275629730) (lf 118211393167559) (lf 7181459523) (lf 123157382692916)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 139104396091627) (lf 126458467762266))) (node (node (lf 47830433718291) (lf 66524816023593) (lf 119311441764553) (lf 8389492796)) (node (lf 4228128799) (lf 106115691421857) (lf 9298167940976811278492) (lf 3211601)) (node (lf 127005338427555) (lf 360328107062231048) (lf 130857454854310) (lf 105565599039546)) (node (lf 16040583343) (lf 16040845519) (lf 7449960551) (lf 131956831289446))))) (node (node (node (node (node (lf 141841429446674) (lf 138555109113976) (lf 141841429446674) (lf 141841429446674)) (lf 62125695672361) (lf 53331750395977) (lf 132507192090831)) (node (lf 10256777044239291965458) (lf 33539064487963) (lf 123709622509721) (lf 16980353213)) (node (lf 12819112095) (lf 141300197728433) (lf 53332690001999) (lf 3228003)) (node (lf 1035927981531652258) (lf 119311039013063) (lf 66528037642343) (lf 1523770))) (node (node (lf 13691617436) (lf 3691405331) (lf 1080987069898670280) (lf 132507192107185)) (node (lf 31338296188949) (lf 68723839311917) (lf 9150593986187843240088) (lf 3162371)) (node (lf 123708011454623) (lf 13624713411) (lf 1008928926708908190) (lf 123155503644696)) (node (lf 1400875) (lf 12175256455500821782594) (lf 136905372803273) (lf 116561655005256))) (node (node (lf 10134659219) (lf 279253966913945622) (lf 414377900465750036) (lf 811091)) (node (lf 50031738740763) (lf 139100905971885) (lf 53332555817037) (lf 3162383)) (node (lf 11476967587) (lf 47833655337027) (lf 123709890896033) (lf 126455112319016)) (node (lf 7315267629) (lf 7315497029) (lf 15906726059) (lf 138552693194836))) (node (node (lf 99516339626131) (lf 66524816023607) (lf 51682885550102) (lf 140754200363224)) (node (lf 10537361557) (lf 864796144299327662) (lf 121510733455565) (lf 3162411)) (node (lf 30239321546787) (lf 127008023044291) (lf 495453140528414790) (lf 102266795671606)) (node (lf 4228243499) (lf 5302214727) (lf 139104396091597) (lf 126458870415456)))) (node (node (node (lf 13020446866) (lf 132504104607919) (lf 12396644407632502292552) (lf 131407411994831)) (node (lf 100615985504407) (lf 279255615845777434) (lf 123709622493385) (lf 141304224751841)) (node (lf 12819095703) (lf 1153027620231151792) (lf 6376087639) (lf 3252619)) (node (lf 3837174991453258285064) (lf 119311039013061) (lf 66527500754985) (lf 136351925076026))) (node (node (lf 1433759) (lf 33538661834773) (lf 5704933443) (lf 141303419363505)) (node (lf 252219172996694024) (lf 95507501207548606221221916) (lf 52233044189211) (lf 3227907)) (node (lf 864779649745649816) (lf 46734412161093) (lf 53332555735073) (lf 131951596797976)) (node (lf 58827831861283) (lf 129207314784459) (lf 1117024664621465800) (lf 126457259802696))) (node (node (lf 1220629) (lf 105015642742935) (lf 119311307415701) (lf 2039929)) (node (lf 837756402579759250) (lf 1564735) (lf 51133398294557) (lf 3178773)) (node (lf 29139809902627) (lf 47834057990211) (lf 9445746397716005191840) (lf 100067638165556)) (node (lf 11611234469) (lf 13758980293) (lf 62129722712141) (lf 126458199326806))) (node (node (lf 117108525703317) (lf 35737953542185) (lf 122609976533143) (lf 1925339)) (node (lf 14832378013) (lf 1581121) (lf 139103322218709) (lf 3350935)) (node (lf 96218610196643) (lf 1035945575462789314) (lf 495453140528185382) (lf 119858981978166)) (node (lf 12819243183) (lf 14966989007) (lf 1080994218401956012) (lf 138553498501216)))) (node (node (node (lf 110512261243017) (lf 132504104607913) (lf 132505178595529) (lf 1080995317913600174)) (node (lf 118209782210711) (lf 68723839311931) (lf 119311307448473) (lf 141304224555201)) (node (lf 1318945) (lf 1153027620096835744) (lf 123710025195727) (lf 98966247473176)) (node (lf 128104447402121) (lf 8560262142083443769540) (lf 62129453998121) (lf 117660629778496))) (node (node (lf 1204243) (lf 270245118056103956) (lf 5839151123) (lf 141303419314353)) (node (lf 119307817394327) (lf 139101174472891) (lf 414381199000682522) (lf 3227913)) (node (lf 1335331) (lf 117111478853827) (lf 53332488618016) (lf 100066832859176)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 1117024664621220008) (lf 117661971955796))) (node (node (lf 46731190542357) (lf 104465886920854) (lf 120960776315028) (lf 8121024568)) (node (lf 4093878299) (lf 4228341815) (lf 68725987057741) (lf 3162395)) (node (lf 99517145063587) (lf 113812943986883) (lf 7181492323) (lf 116560312827956)) (node (lf 12684992677) (lf 14832771277) (lf 68727060930637) (lf 138552827412566))) (node (node (lf 954848893111279762) (lf 66524279119913) (lf 999917878962077846) (lf 2072701)) (node (lf 1302559) (lf 292768064398032928) (lf 139103053717709) (lf 3342661)) (node (lf 127005338443943) (lf 44535120453701) (lf 128108608413863) (lf 131953610063926)) (node (lf 16040452267) (lf 16040714443) (lf 7584211051) (lf 2031736)))) (node (node (node (lf 147339658756124) (lf 3959857203) (lf 132506252353737) (lf 508967238281003056)) (node (lf 1253401) (lf 68723570860077) (lf 136904298930329) (lf 141303419248833)) (node (lf 10625612834976808796184) (lf 5033746499) (lf 122610245099727) (lf 109961363914776)) (node (lf 1044931881915957412) (lf 8560262142083443769480) (lf 132506789404841) (lf 126456722931776))) (node (node (lf 5570207763) (lf 12148048020) (lf 51132995624981) (lf 8892402629997261095088)) (node (lf 972861642219094152) (lf 106115557138589) (lf 14967070875) (lf 3244301)) (node (lf 2886000675) (lf 116561655931074) (lf 123710025113761) (lf 117659019165736)) (node (lf 3020251173) (lf 5436448837) (lf 59930564976683) (lf 126458065109076))) (node (node (lf 10182981046451145187346) (lf 31339772813337) (lf 1761367) (lf 17181909224)) (node (lf 4093878293) (lf 106115691372719) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 98967322140834) (lf 127007486189767) (lf 7181459491) (lf 1474612)) (node (lf 1433647) (lf 15906611405) (lf 132507057873101) (lf 131956025983066))) (node (node (lf 47830836387863) (lf 66524816023577) (lf 136903762043093) (lf 8389361724)) (node (lf 2080595991) (lf 141300197744829) (lf 9298167940976408625308) (lf 3342673)) (node (lf 127005875298467) (lf 468418346611163144) (lf 1071984270166769830) (lf 109963645616186)) (node (lf 1450033) (lf 8781650092566125297862) (lf 7449960527) (lf 138553901154406))))) (node (node (node (node (lf 1335443) (lf 62126769446953) (lf 62127843418185) (lf 132507192090799)) (node (lf 87421443301523) (lf 279256166205636650) (lf 136903762043081) (lf 141304224522429)) (node (lf 14966595743) (lf 141300197728417) (lf 6510338135) (lf 3309933)) (node (lf 1384489) (lf 128107668906183) (lf 62129454243913) (lf 126456320278586))) (node (node (lf 385055) (lf 3959840787) (lf 1080987069898653896) (lf 141303419363561)) (node (lf 144128933447761928) (lf 68723839311901) (lf 9150562459341049888920) (lf 3187075)) (node (lf 106113677893785) (lf 13624729795) (lf 1008928926440472734) (lf 1245208)) (node (lf 58827831877675) (lf 113813212455107) (lf 136905372803241) (lf 117661166649416))) (node (node (lf 10403094675) (lf 252231819058266134) (lf 50583239688212) (lf 811059)) (node (lf 50031738707987) (lf 139100905971869) (lf 68725987057755) (lf 3211535)) (node (lf 11476983971) (lf 47834058006599) (lf 141302345474209) (lf 131952670539816)) (node (lf 7315234853) (lf 7315628109) (lf 1071986469458493610) (lf 119861129461846))) (node (node (lf 117108525670547) (lf 31339772715033) (lf 423386199232135190) (lf 2072811)) (node (lf 12684861595) (lf 864796144299327646) (lf 139103053766869) (lf 3244331)) (node (lf 56627600613411) (lf 127008023109831) (lf 495453140528414758) (lf 105565330604086)) (node (lf 4228243495) (lf 4058707078566841499718) (lf 139104396091565) (lf 128657893703776)))) (node (node (node (lf 40134926082057) (lf 106114751766697) (lf 12396716465226540220488) (lf 131407411994799)) (node (lf 118208171548823) (lf 855787295844155546) (lf 136904298930389) (lf 141304224751809)) (node (lf 14966579351) (lf 1153027620231151776) (lf 6376054863) (lf 3187075)) (node (lf 97318121824421) (lf 128107132035269) (lf 57731273269289) (lf 138550948364346))) (node (node (lf 1695903) (lf 270246767524986916) (lf 5704933395) (lf 141303419347177)) (node (lf 252219172996677640) (lf 106115557187765) (lf 51133398278171) (lf 3260675)) (node (lf 1008894837821505688) (lf 1459208065542299714) (lf 53332622934096) (lf 136349643374616)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 1117024664621465768) (lf 128656283091016))) (node (node (lf 29138736029715) (lf 12752183462) (lf 121510330671253) (lf 991336)) (node (lf 981871590655615122) (lf 35738356244535) (lf 68725718605853) (lf 3227925)) (node (lf 29140078370853) (lf 56630687883331) (lf 9445746397716005126304) (lf 102266661453876)) (node (lf 12684992683) (lf 14832738507) (lf 62129722712109) (lf 128657222615126))) (node (node (lf 117110136316053) (lf 35737953542169) (lf 122060287959238) (lf 1925307)) (node (lf 12684861589) (lf 35738222010401) (lf 123709890928797) (lf 3178821)) (node (lf 100616656707747) (lf 1035945575865450695) (lf 495452590436827174) (lf 123157516910646)) (node (lf 16040468655) (lf 16040730831) (lf 1135037413930401964) (lf 1884262)))) (node (node (node (lf 11275534473) (lf 1080961229026328744) (lf 132506252353743) (lf 1076488969238724782)) (node (lf 819742003801809042) (lf 33539064504365) (lf 136903762026649) (lf 141303956250849)) (node (lf 53328528793625) (lf 4765294659) (lf 123710025195679) (lf 100065759117336)) (node (lf 128104984289445) (lf 7969930299079227113608) (lf 66527500509225) (lf 119859653066816))) (node (node (lf 1543675923) (lf 103915996881045) (lf 6107586627) (lf 132506789224625)) (node (lf 119307817394325) (lf 103916399665325) (lf 423388398255423514) (lf 3326217)) (node (lf 2617548835) (lf 117111747289283) (lf 141302345490653) (lf 105564391079976)) (node (lf 1053937981860438178) (lf 1679437) (lf 1925227) (lf 119860995244116))) (node (node (lf 46732801155093) (lf 104465886920854) (lf 118761551593620) (lf 8121024568)) (node (lf 6241361947) (lf 4228341807) (lf 68725987057693) (lf 3244315)) (node (lf 99517413499043) (lf 118210990497987) (lf 6913024067) (lf 117659824472116)) (node (lf 15906218149) (lf 15906513101) (lf 68727060930605) (lf 123159932829786))) (node (node (lf 954862087519248530) (lf 66524279119897) (lf 122060220711062) (lf 68726792364093)) (node (lf 2214846491) (lf 292766964886405152) (lf 139103053717661) (lf 3162439)) (node (lf 127005875314855) (lf 57729796874311) (lf 131407143297191) (lf 136351656640566)) (node (lf 12819226791) (lf 14966972615) (lf 7584211047) (lf 2064508)))) (node (node (node (lf 1417373) (lf 3557187619) (lf 1008921229322191048) (lf 508967238012370992)) (node (lf 18143619768341) (lf 68723570860061) (lf 136903761928345) (lf 1157563659344281824)) (node (lf 106113677910173) (lf 5570617411) (lf 122610245099679) (lf 116558433779736)) (node (lf 1044928033423917192) (lf 8560262142083443753096) (lf 136904835915977) (lf 128655746220096))) (node (node (lf 1812127763) (lf 103366241058964) (lf 50583239802948) (lf 9445818464107209818288)) (node (lf 972865490711134344) (lf 139101174472885) (lf 999920078253801626) (lf 3260685)) (node (lf 3422871587) (lf 116561924366530) (lf 141302345490593) (lf 119858042454056)) (node (lf 7315234859) (lf 6241787981) (lf 58830516477995) (lf 128657088397396))) (node (node (lf 10182981059645553180693) (lf 66524279136309) (lf 51682885648454) (lf 17181909208)) (node (lf 6241361941) (lf 106115691372703) (lf 123709890978005) (lf 3309861)) (node (lf 98967590576290) (lf 127008023060679) (lf 13060772241828601151522) (lf 126455917625396)) (node (lf 3288719403) (lf 8707854109071898132676) (lf 132507057873069) (lf 136354072559706))) (node (node (lf 47832447000599) (lf 66524279021593) (lf 119311441764505) (lf 17249050861)) (node (lf 4228112411) (lf 141300197744817) (lf 1826911) (lf 3277149)) (node (lf 127005875364007) (lf 468418346611146760) (lf 127558852591782) (lf 116560715481146)) (node (lf 35737416622121) (lf 1712209) (lf 7449960495) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e3f785850fe5 0x161432748098fea 0x202e03784568b0b 0x11ca406c1550479) (w 0x1b1c015480f8122 0x1aa438886c69023 0xca2409c0050056 0xd7c2374815875e)) (q (w 0x2066151867a902f 0x17862f185e10049 0x74352870f0d71 0x1a9400245e3800a) (w 0x206e2f985668d4b 0x1aae00e86ab0d75 0x1224239481d8d8e 0x20860b48242903f))) (q (q (w 0x1102411c07f0489 0x7ec0194825809a 0x20a63048032904f 0x11c2415c3f9104d) (w 0xaec012482d88fa 0x20c60348454905f 0x20ce10e829b045d 0x197241ac47b08e5)) (q (w 0xd7c41a48378d32 0x20ee347865c9073 0x11ca41ec4c70cf9 0x1a3c32f483f8686) (w 0x210e16080249083 0xc52422c2150341 0x147c23b4847842a 0x212e23e865e9093)))) (q (q (q (w 0x196a426c47d0cc1 0xd9423b484f8d36 0x214e0a281b690a3 0x114242ac5a10cb9) (w 0xa5433e4857866e 0x216e10a831290b3 0x1b5242ec5ab0cc1 0xce422846d58e1e)) (q (w 0x21862fd856e90bf 0x92431c5a50cb5 0x144c23848658bce 0x21a62cc865a90cf) (w 0x15e2435c1f70065 0x5dc2bd486d86be 0x21c616d825090df 0x190a432c5e510c9))) (q (q (w 0x7dc17448738bca 0xc8c1b548758222 0x21e6205853290ef 0xc2a43dc29b0511) (w 0xabc11c487d842a 0x22061a5856490ff 0x220e1a5850708bd 0x15e2442c16304a5)) (q (w 0xd6c23a48878c12 0x222e0b6819e9113 0x994329488d82aa 0x224610a830c911f) (w 0x11ca414c60b1051 0xd742bc489388fe 0x225e15f823a912b 0x2fa44cc49b0aa1))))) (q (q (q (q (w 0x3c057489b8256 0x227e3058640913b 0x1fcc3d585950e85 0x228e1ec833e9143) (w 0x22963f184830f95 0x17ba453c0950065 0x22a61ee802509e6 0x1532443c367110d)) (q (w 0x15ea455c12909e6 0x210a456c60b02f6 0x5dc0d048438586 0xc941e6833e915f) (w 0x207e048881e9163 0x19f2459c0570461 0xd2c22f48b58546 0x1a9635386a4916f))) (q (q (w 0x10a4353c0570881 0x22ee13b86529173 0x8ba35cc6b90039 0x22f6138821d0526) (w 0x8c245fc1630acd 0xeec1d248c180a6 0x9121d2c5c30b82 0x207401545c38436)) (q (w 0x1aa638886a8903b 0x192a461c2d30485 0x1a2c32e48c58442 0x912464c599118f) (w 0x1a92465c07f059e 0x9fc32b48cd8866 0x23462fd8566919f 0x2ba469c40b0c35)))) (q (q (q (w 0x2be08d800f04f2 0x21e246ac5fb0ac9 0x5f42c048798236 0x2366214844091af) (w 0x187246dc429087d 0x1fc23048dd840e 0x23862cb865491bf 0x19f2471c11b0a61)) (q (w 0x9f432948e58522 0x23a604880be91cf 0x1982475c40b0a5d 0x122c32f48ed890e) (w 0x23c6048889291df 0x159241fc079107d 0x23d62f988f38aaa 0x19f247bc06f0181))) (q (q (w 0x10c446f48f98536 0x23f62e5867891f7 0x15ea364c6c90055 0x1a411d48ff82e2) (w 0x240e23d88169203 0x21a2482c6990cbd 0x27c46c49078d32 0x304022809a813f)) (q (w 0x8741174909817e 0x243619283b49217 0x1152362c70f0d89 0x86c3b2490f88fa) (w 0x39c0124911843a 0x245624388629227 0x90a48bc5a70cb9 0xa543cf4919859e)))))) (q (q (q (q (q (w 0x234128491b8f12 0x1d248fc2df123b 0x248611e823901de 0x17cc2c385cb0c35) (w 0x44417449238816 0x13c42798024924b 0x13dc27a802489e3 0x1d0400787a889ef)) (q (w 0x2a605580a90236 0x118a493c6470ac9 0x162c327492980fe 0xb9c01682e49257) (w 0x434088882c85cb 0x8400f85ec85cf 0x24be0be8256925b 0x1bda498c177049d))) (q (q (w 0x8c2f546f78e1e 0x107432045e98bd2 0x10c43db45eb8d3a 0xc34075812e9267) (w 0xa4433d49358626 0x404071812e926f 0x7f40b181a09273 0x24f62e587be9277)) (q (w 0x19e249fc107025d 0x5405c4941898e 0x1bec38886f09287 0x251632488de8de3) (w 0x12379c70d0de5 0x5c40af46a98d52 0x1fc12e8246928f 0xf5c32049498436)))) (q (q (q (w 0x131c3db43d78c76 0x252e2e5867a8f6f 0x14344a6c43108bd 0x7438086c0929f) (w 0x254606f82308d83 0x14e02982ab0461 0xaac15484d50039 0x19f24a9c67b0cf2)) (q (w 0xcc24aac4d70556 0xdfe1be837f062e 0xaa479c34b11e5 0x177c01246c58d8a) (w 0x181401945df8bba 0x106c2a749578c0e 0x174c2e8801c92b3 0x1b1c38886bb12a6))) (q (q (w 0x1aee4aa85fd0056 0x302363c1250065 0x541ce4711802a 0x18ec1f7864292a7) (w 0xfec1f6864092b7 0x257e093831492bb 0x129a4b0c1290629 0x258e2a785490256)) (q (w 0x2fa4b2c1430309 0x9bc1794967802a 0xf3448649698236 0x22ae34a88aa921b) (w 0x1952430c55510c1 0x1ab4002496b84ee 0x1abe35780048d5b 0x12358c6b10009))))) (q (q (q (q (w 0x1afc00e40058d66 0x1af635e801c8d67 0xaa00ec6c30039 0x1c142af402b8d96) (w 0x157e381855e8d7f 0x157a361c70f0dc9 0x1c3435a455f8e1e 0x1b2e38686ce8d6b)) (q (w 0x1ab2367c70d0db9 0x1c3435f46ad8e1a 0x1abe38586ae8d7f 0x1ac2359c70b0d65) (w 0x1c0401546b18e02 0x1ade37686b68057 0x72002c6ed0009 0x984410401d8dda))) (q (q (w 0x198236ec221059e 0x1bb624986e58b3e 0x8f411d81d502b5 0x1942381c0690e03) (w 0x8406647058b26 0x1c3647c875c8e17 0x942381c0070e05 0x3c4228470f8126)) (q (w 0x1fc3b6482188ae 0x131c3ec496d8e46 0x1fc24b7c70d0fc6 0x98438b49718b96) (w 0x98c389497384f2 0x1fd24b9c9730e6a 0xcd41cb45938b26 0x25de19c839692eb)))) (q (q (q (w 0x14824bcc10f0131 0x149a290c523005e 0x25c43f94523805a 0xb4416a876692e3) (w 0x23462aa88d092f7 0xfce1fb83f30651 0x16024bec59b0af1 0x9a4389417b82f6)) (q (w 0x9fc38b497f84d6 0x11924bfc97f0e6a 0xaf411d498180fe 0xe4431e498380e2) (w 0xa541784985871a 0xe724c4c2cf130f 0x90a4c5c3ed07ee 0x141c3e3498d8442))) (q (q (w 0x14343e4498f8a06 0x1cd24c7c98f0fae 0x1d324c8c73304be 0x26464c8826904ea) (w 0x1d424c9c2d10f35 0x1cca4cac73704ea 0x26564ca827b04e2 0x265e3a182750eb9)) (q (w 0x266622f83750a5d 0x1bdc352855906a5 0xf941a9c32f0dde 0x1441dc845f1332) (w 0x10fc46c84b10636 0x1f6426184310c96 0x8744c787e30f96 0x1bbe3c2875d0f76))))))) (q (q (q (q (q (q (w 0xd4a37bc21d0c95 0x10fc0288375077a 0xc8619083e30882 0x1619780050de9) (w 0xc8622f83210a5d 0x197a1a9c59f0cb5 0x31c2f143e3892e 0x266e2cc865c9333)) (q (w 0x194a4cec7d10f9a 0xb5c40e499f84ea 0x267c3a149a185b2 0x2696100861e9347) (w 0x1fcc36485f50816 0x1eac2c18599068e 0x1f435686ed0cba 0x1c9c22f846100f6))) (q (q (w 0x156c2ae87ef07c6 0x1b2633387f10aaa 0x192a4d3c3e30e4d 0x10c44d187f50d92) (w 0x1d743e587d9043a 0x1bbc3fb87430fc6 0x107a364c98f0502 0xfe41b446ef87d6)) (q (w 0x26ae16a82449353 0x32402e86cb0dad 0xbcc068803901ee 0x346118828912d2) (w 0x1b5e103826d05e1 0xc8621483210c95 0x8ba4d6c16911a1 0x9424d7c297029e)))) (q (q (q (w 0x81c17849b18122 0xfec08785249367 0x26d6481883910da 0x1314202c4050a5d) (w 0x26de23f8450898b 0x156c4dcc4370c95 0x26f604884709377 0x46c05649bf88fe)) (q (w 0x9d432849c1801e 0x27162cb87aa9387 0x26d43f749c79386 0x271c4e185830b1a) (w 0x270e28187d8936b 0x26d64da884b0fe9 0x186a4e3c47d0cb5 0x1b224e4c40b0bea))) (q (q (w 0x1ab24dac743136a 0x26d43ae44398872 0x272e475872c936b 0x1a9c32f848b0e4d) (w 0x27363dd842b0986 0x273e216842f0d49 0x27363fa89cd0fb1 0x9d44d7c21d135d)) (q (w 0x1b244d189cc93a3 0x17dc3f446c9936a 0x1b243f149b58fca 0x273630185788d93) (w 0x342364c6c90eb9 0x34610e82d10526 0x1b244e9c6690fed 0x275613a87f48d93))))) (q (q (q (q (w 0x5424ebc1070621 0x16411849d98d9e 0x1c4a4edc21d0532 0x10a423049dd80fe) (w 0x27862ad864a93bf 0x23bc3e5442d885a 0x1fcc2fa87f093c7 0x279e243835293cb)) (q (w 0x324f4c6530fe9 0xd9c01949eb86ae 0x12241af847293db 0x27c628e803293df) (w 0xca4b4c29312d1 0x27d628e89f385ba 0x277a0dac1470369 0x166c43649f78a0e))) (q (q (w 0x1d8c2fb875e93f3 0x27f626988f893f7 0x11024ffc6c90fc6 0x322500c42f00a2) (w 0x8744ed823100a2 0x281609c81509407 0x136450186d50d71 0x276c4d788f90512)) (q (w 0x322501c21d0536 0x8c435980390db2 0x1182503c21d135e 0x178a504c435007e) (w 0x242c4d78a0b829a 0x1b0438385d8941b 0x16ee2dd81ae941f 0x17401e864b0516)))) (q (q (q (w 0x1ae435986c30da2 0x255433d84d5140e 0x26bc16b82d911f2 0x242c0a6821d0462) (w 0x125c3904a118536 0x285632f8a1388fa 0x2672508c4ab1421 0x62c2b487bb121e)) (q (w 0xf9c29680ad0312 0x16f4219831f010a 0x6bc32586bb0b96 0x1b4c260814d0b76) (w 0x1b1428486c30d66 0xa2c02984d50d72 0x19ec26a8a07141a 0xb5c16a82d911f2))) (q (q (w 0x14c02689af1216 0xa6c10e8231009e 0x243a027c4ab1422 0x13c4f44085809a) (w 0x141c4df87d2809f 0x1004299418989fe 0x27fc4ea804e8317 0x9cc4d343e78d92)) (q (w 0x1b2402783e70f76 0x26fc39e404f93fe 0x1d121f3c4ff0a0e 0x1012296c7470b32) (w 0x13c3a1440589aa 0x13545038288809f 0x142c10e829b11f2 0x118418f86ac8ad3)))))) (q (q (q (q (q (w 0x8d407e814d08ca 0xc7e504805d0192 0x14cc056800f081d 0x3dc02e81af0b96) (w 0x1b44013802901fa 0xe450386fb0d86 0x1aac35c86b3029a 0x242c1188289050e)) (q (w 0x19ec26a89af0ad2 0x255410e829b11f2 0x62439740298956 0x6262838a150eee) (w 0x1acc36586d9063d 0x1fd432f8a130d7a 0x255433d84d5037e 0x12ac10e829b11f2))) (q (q (w 0x9cc0c48289050e 0x1eec014825b04ea 0x1af2014c21d0536 0x4e426a818993b2) (w 0x242c47c8287037a 0xc7e10e829b12aa 0x264413b83e70e25 0xf9c425874887cf)) (q (w 0x8d21f3c5070e7a 0x15a6000803902a2 0x15a402e8a050469 0x14b22b4c277037e) (w 0x1194299834b0816 0x282406480fd01ee 0x11f4249873d0e72 0x15a43a4865d0cbe)))) (q (q (q (w 0x1acc36586cf0db2 0xa1c26a81bf0d7a 0x23e44aa867b0512 0xa439d831f07ce) (w 0x874364829b009e 0x1bfa014c9ff0956 0x14c027c4dd0d66 0x23e433d83c7135e)) (q (w 0xa2207bc21d0536 0x1f8a18fc04f01ae 0x3fc50340298052 0x3f401f80c887cf) (w 0x3f64fe87ba807f 0x30226ec4c711f1 0x13743ec452d81da 0xa63f180290d92))) (q (q (w 0x23e22b4c4d30f6d 0x3e408e45bd8996 0x46c17946bb8db6 0xf2c20f42f3852a) (w 0x32e065800c8d93 0xbca014c0290eb9 0x8844d546d385a2 0xb6416b88108dff)) (q (w 0x1ede2fc89a48e93 0xa7433d81bf050d 0x87414c88c09323 0x87414c89509183) (w 0x254633487d88533 0x2676072804700e5 0xcc0bcc179049d 0x5fc2c049a5801a))))) (q (q (q (q (w 0x101c2e6861a934f 0x275616a88229357 0x102c47580db0a65 0x34613680d081b7) (w 0x1fd24b4c2d112d1 0xd9400649a39346 0x27f616e89ec93d3 0xcea4ffc2750e85)) (q (w 0x1e6a502c3230706 0x45c40e40d181a2 0x131629984c5022f 0x2fa36bc2930dad) (w 0x1b92506c0910916 0xb4436b46e5893e 0x28563f9879b1423 0x117a50bc68f0d16))) (q (q (w 0x285c3fb4a198852 0x285e3a189a30052 0x1fc250dc5f70fdd 0x5340d74a1d8cda) (w 0x172c50e4a1f8516 0x285c3f9829b0cf6 0x25bc4d180290d32 0x160c3304029942e)) (q (w 0x8142eb861c92df 0x2876219845e9347 0x180630083490ac9 0xa421d84dd01a1) (w 0xf9c50f4029942e 0x9cc45940d19066 0x285c01480fc87cf 0x186a014c7e30e86)))) (q (q (q (w 0x87406840fd8baa 0x34636086e90536 0x115226ec1410b75 0x13422c45bb88fe) (w 0x287e1a28a1c942f 0x117a510c34b08c9 0xa43ae4345868a 0xc941e6833a9447)) (q (w 0x159a513c451144b 0x26320b3c55902ce 0xb7c4f9498d82d2 0x9e408d82f493e7) (w 0x28ae049800c9453 0x19ea04fc09f13bd 0xa7614e8a2d8bae 0xcc619886f30d79))) (q (q (w 0x101429984d7022d 0x19f208bc40b11d6 0x1b4a517c4d7053e 0x166433046d384f2) (w 0x1594322845e9463 0x9d43824a338696 0x205e24088168e0b 0x28d616882931365)) (q (w 0x1d9a51bc4851379 0x173c0e54a39937a 0xa5c0a78205034e 0x30c26485e2834f) (w 0x72e25b84b1018e 0xa5e3f987050fe9 0x13c225bc4ed08a9 0x3a42a945cf8582)))))))) (q (q (q (q (q (q (q (w 0x146c28c80328e0b 0x28f614b87429477 0x197a51fc48f0cbd 0x290e34d8a418932) (w 0x1ab2522c69b0cbd 0x277c325807b0aba 0x1af43e5842d0852 0x1eec4d582731182)) (q (w 0x17d40d387ab0e4e 0x127424784830fe2 0x290c4508667148a 0x288c3f987f7043a) (w 0x1ec50541a7947a 0x23044d7832d0636 0x192c22180ab0466 0x10a402b8273043a))) (q (q (w 0x69c50a40ab801e 0x1eec05587aa834f 0x1264247849d0e4e 0x14ac52288a5148a) (w 0xc6e26f84548157 0x1e5a460c3230675 0x197a4d5c50d1422 0x28443ca49af8d1a)) (q (w 0x26bc24186691356 0x28443d149ab8fe6 0x69c05589ab1006 0x22ca055ca3d1446) (w 0x2ac3a141a784de 0x31c061805c8157 0x136c26c89a09357 0xd1c50ac8f9053a)))) (q (q (q (w 0x277a51ec42908be 0x12b41444a47807e 0x12b614d821d11f2 0x1afa524c35b0065) (w 0xfc00184630696 0xa1c14481a90192 0x1aac36c88110c96 0x13642e586b30d7a)) (q (w 0x23e433d829d09b6 0xfe214829b043a 0xa642ea82d701a1 0x23e433d829d0b96) (w 0x1a6c3cd40d18536 0x1fcc50881a98cbe 0x8d421e864a8d7f 0x1f020a0c14d0282))) (q (q (w 0xa6c10e872d07ce 0x1bcc201837e8e5b 0x1af44d08595001e 0x3421bfc71f0f4a) (w 0xa641bf88f90996 0x19ec2ea829d11f2 0x28f438e40d18536 0x344139871f0e42)) (q (w 0x1ed41a287a481a3 0x281c35684cb095e 0x53401c81af004e 0x1ba435e88330462) (w 0x87414d80d70d82 0x1c842658a46829b 0x1b640a682730e3e 0x17542e580d70d66))))) (q (q (q (q (w 0x19ec14e82870512 0x126439680d111f2 0x1afc24e848f0906 0xf8a068c29b043a) (w 0x264a0a6c79b0d36 0x143407b4345948a 0x1c8207bc71f0f6a 0x28541bfc50f07ce)) (q (w 0x87414d80f70807 0x9cc201871e8d7f 0x127424784830d7e 0xa6c10e852b068a) (w 0x6a21a2c7f301a2 0x5343dd41a9946a 0x28e43ca414d8e4e 0x1032201c727148a))) (q (q (w 0x162430f856d0696 0x78c06480030abe 0x192c14382890282 0x10a440885f90402) (w 0x1bf420185110a1e 0x7435586b90db2 0x136426d85cb0d66 0x23e433d829d095a)) (q (w 0x13fc14d821d0a56 0x9b412d8273029a 0x144450141418352 0x23e426583e70e42) (w 0x3de07b829b043a 0xdfc288850d007d 0x9cc38f87210e3a 0x126410e829b01ee)))) (q (q (q (w 0x50424e848f0906 0xa5c06887f3068a 0xfe0558a230a56 0x117a055c13b02a1) (w 0x6f40d740d1868e 0xfc3a140f78272 0x506109863e8277 0x12ca0a6c04500e5)) (q (w 0x106c2a941a98856 0x78e28687ca837b 0x197a14bc99f0fe9 0xfe443b43458d2e) (w 0x11cc1fb8876868f 0x100e47087aa86ff 0x206a206c6030af5 0x260c41744ad8aaa))) (q (q (w 0x157e0bb819e8a23 0xdc22fcc1070259 0x130c35346bf8646 0xb1c01246fd8856) (w 0xd4440942c5858a 0x7c2f742c7869e 0x1bc11d45ef8042 0x204623c84548e5b)) (q (w 0x14c240dc1070261 0x10a446f4833822a 0x268621488b6933f 0x30405e81030261) (w 0x281e1a588f49407 0x28462a786590a95 0x291250ac08f0261 0x8540d14a358906)))))) (q (q (q (q (q (w 0x5cc16e82549473 0x291e28088ea947b 0xab2068c50f01a1 0x19e2156c6b30dd6) (w 0x1a4c448450f89b2 0xaa61548a2c8dd7 0x16022fec5fd0d89 0x1a644314a2d8302)) (q (w 0x22ce15188b29497 0x26a526c5a10cc1 0x53c5054a4f8206 0x8bc0e082f0829f) (w 0x102c30f41c18542 0x1a5c43442a1840e 0x10ac265844090d3 0x2946265867c9417))) (q (q (w 0x192a01bc0370bc5 0xbc2217c225085e 0x4dc11745e383c2 0x79c2f14137827e) (w 0x79e0fb8182827f 0x157a117c1ed0431 0x1924353455f8b42 0x18e22f1c4d31166)) (q (w 0x143423048b3882e 0x221603c888494a7 0xc4a529c43114a5 0x140422f4a5583d6) (w 0x21ba52bc34b0862 0x188c2a74a598b3a 0x2976084809894b7 0x198a52fc69b147d)))) (q (q (q (w 0x12645254a618b4e 0x299624c835294c7 0x14ba533c2db1261 0x97c3284a698a0e) (w 0x29b6076812e94d7 0x8ea537c0e90621 0x332538c2bf01d2 0xf6c19d4a7381ce)) (q (w 0xc5e18b8a1c94eb 0x28763e6898d0f01 0x9140b4807f0e51 0x29a253bca1d0486) (w 0x1ab2268c40909a2 0x154a217c42f0446 0x1de253cc41d0d3a 0x24663d1878f1232))) (q (q (w 0x29ee34982150c85 0x29f634c82130619 0x29f4187811f0049 0x5d42bd411f8d32) (w 0x152253fc59d14fb 0x28ea540c41d091a 0x12042bc846f0c16 0x332240c59b06be)) (q (w 0x12fc338810101c6 0x10de21b843881c7 0x10e61ee80f30049 0x1852541c47d08a1) (w 0x2a160fd82eb005e 0x19f42ea829f0d71 0xae4012429f8cf2 0x2403a4a87856e))))) (q (q (q (q (w 0x94c0f382509513 0x2a3610a863a9517 0x19bc0f488530471 0x394074828f0616) (w 0x7a616d801f0476 0x1afe1ce86bf073d 0x15fa429c06f08a9 0x1144904a8f82c6)) (q (w 0x16443274a91847a 0x208e16988229527 0x19ea152c2a505e1 0x136c33e4a95852a) (w 0x22da54cc2a7152f 0x2a762188a9b8a1a 0x56a0ffc1ff0d89 0x2a7e12786c58286))) (q (q (w 0x62a2f1c26f0bc5 0x72417b418b8a12 0x125c51842f7838a 0x2a8e04c8a8a9543) (w 0x1ca552c4d30cf1 0x86c1234aa78012 0x1c0a18920848f 0x125403787109553)) (q (w 0x2ab600380769557 0x8fa557c16f049d 0x125422a423f80de 0x5160a2815a9563) (w 0x19ea559c6990cc9 0x1bc11e4ab58536 0x15c12e8230956f 0x2aee2ca89c89573)))) (q (q (q (w 0x248454880071515 0x2afe0038072957b 0x14ba560c09104a5 0x632561c503098e) (w 0x8ea0c6c0ad110a 0x2972562c291009a 0x22540194a5d8092 0xe6c1f5839e912b)) (q (w 0x6d60f881b4958f 0x12da26ec1bf09b9 0x182c53f4ac988f2 0x281e2c38a0694ff) (w 0x4ea46ac55511a9 0x191c217413b8452 0x72e21581ca885f 0x184630880310c25))) (q (q (w 0xa2309c2631045 0x61c01f40298452 0x208e04a8470807f 0x682565c1f90065) (w 0x540d14acd802a 0x2b46086882a959f 0xcfa569c9230fe1 0x2b561cd839d07a6)) (q (w 0x5405e4ad786e2 0x4ce098813301d2 0x11c256cc173049d 0xf2c2114adb811e) (w 0xf5427e4add87d2 0x1ee426587d689fb 0x12406645698ad2 0x1d3c110874c8faf))))))) (q (q (q (q (q (q (w 0x2b860bf824e95bf 0x21aa571c5150065 0x120c2374ae587ee 0x2ba60b8819e95cf) (w 0x14f409485df0c7d 0xb54110824a8a7b 0x1b261f486c895d7 0x190a576c2130629)) (q (w 0x4ac2a84aef8b52 0x2bc634e8a8c8aa3 0x11ba566c5a91599 0x4440194af386b6) (w 0x19e257bc1fb15eb 0x3a40964af98996 0x1f5e08487d695f7 0x298257ec0090131))) (q (q (w 0x163c2b54a618d32 0x13bc012456b82d2 0x8c0af4aff89d6 0x2c060048007067e) (w 0xd261a4840106f9 0x11c41bec045012d 0x15fc568857a8803 0x188452d4ad184a6)) (q (w 0x296e035823a8c43 0x2c0e0ec81d70481 0x2c160ea80f30591 0x2c1e1fb83fb11ad) (w 0x115a584c0eb0e59 0x13940124b0b88fe 0x7241564b0d89d2 0x1fac26187de855b)))) (q (q (q (w 0x1d0c2c687ee8fd7 0x88c0b288c2961f 0x9ec3ca416584c2 0xac401242238e7a) (w 0x18cc2a642b18566 0x192c14185c08567 0x15ec4d4857e8507 0x18ce0aa82388b83)) (q (w 0x4dc06f83c7006d 0x22d440c81c10462 0x96410d8243048a 0x5bc00640378546) (w 0x154c2fc8548826f 0x91624986608383 0x11f423745f98b56 0x245634c89149353))) (q (q (w 0x197432f849f0b61 0xb4c2ab80369623 0x2c4e0368024806f 0x58c0b48ac10ee1) (w 0x20be15e882e962b 0x14c225ac4cb0969 0x19f4329850705de 0x5dc1294b1789a6)) (q (w 0x17f62ff85fc9633 0x1eec3e5842b08bd 0x10a432545ff8fb2 0x124457f84549637) (w 0x85e0e88216963b 0x2c7e2bd817f1129 0x248403a801f02b5 0x3a4210854a9643))))) (q (q (q (q (w 0x3c403a4b238042 0xff41e98328964b 0xa4441e43a7874e 0x2ca636786bc964f) (w 0x2bda0dcc20f0371 0x7b431f4af787f6 0x2cb656889309657 0x1602597c1770b3a)) (q (w 0xb7c4fe4b3186ca 0x2cce046825493fb 0x114259ac2090335 0x2bca59bc5390a6e) (w 0x12142384af388f6 0x27164e287429673 0x266259dc8b10731 0x1bc58540c38186))) (q (q (w 0x2c2e0ac82409333 0x11541ec84f7058a 0x2cf623f899900de 0x226259fc47f10a5) (w 0xf644174899883a 0x2ba60aa8ae89683 0xccc1cc83cb0651 0x8542ce81a09687)) (q (w 0x2d1e16e8312968b 0x2d261e983d90aa5 0x15420dec69d0379 0x8c16545518d3a) (w 0x132c3ed42cb8042 0x2a4c3d947db8ffa 0x147c0194a939006 0x2d3657d854a9697)))) (q (q (q (w 0x1f8a0e1c1c3009d 0x141c3f14b4f89a6 0x2d4e32787f496a3 0x1fba5aacb510f95) (w 0x1fba5abc7f10aaa 0x1ec25acc7f111a2 0x1ffa5adc7fb0696 0x1ff25aec7fb11a2)) (q (w 0x2d7e3ea8801140e 0x2d863ea85070fd9 0x1f2c3f78a070f55 0x200a5b1c7f30fe2) (w 0x1fba5afc7b316be 0x19425b2c7f10bf6 0x2da63fa8b6792fe 0x1eac5b5c34b11a9))) (q (q (w 0x2db63f887cb0fde 0x1eea5b7c58316a5 0x2dc633c8b4f969e 0x2dd63fb8b7392e2) (w 0x19b4334865f0d36 0xba45b78b778b4a 0xbc005833d0722 0x8e25bcc6710062)) (q (w 0x15543de4b7b905e 0x10a43e845558f7e 0x3a403b4b7d8f82 0x152a5bfc0bd017e) (w 0x1d4a5c0c5490602 0x1d7c3ab8761140e 0x21ee10e887a9707 0x1474583858316d9)))))) (q (q (q (q (q (w 0xf3406684bf0cda 0x2c003833b0042 0xbc338803105d6 0x193c511878c879b) (w 0x5240dc819a8f1b 0x2e161fa863e8373 0x3325c1cb830ec5 0xfd425f4b8781ca)) (q (w 0x9246bc8d7160e 0x2c1e5bd807102ae 0x16a43c6869d1501 0x2c4c04c4a818b06) (w 0x5bc12981b902a6 0x2a042d74153800e 0x16be51187848373 0x11bc0a981b914be))) (q (q (w 0x16ba0dcc455160e 0x6e428e851502a6 0x11545c388d7160e 0xba4018802f000e) (w 0x19b4017803105d6 0xe441c983830672 0x54e3388b79079a 0xcc43581f30291)) (q (w 0x44408584be8373 0xcf20dcc1b9079b 0x172c54a48d78016 0x1fc43fb879b0fe6) (w 0x2dbc2d28a818f0a 0x23425bcc2dd0cd2 0x1fc43a187ef162a 0x2e2634e863e962b)))) (q (q (q (w 0x149c11d8b1500e9 0x58432f869b05fa 0x2de41728b6f0b56 0x7ec003858302f6) (w 0xb745404b158066 0x12fc3368b149503 0x6e40118007019a 0xcfc45883cd0042)) (q (w 0x235c1c183910016 0x26b43b848d782a6 0x2c563a187ef0fe2 0x19c446b4b798b56) (w 0x1cb416e8b6891af 0x18fc0b086a105fa 0x7b40fd85830b3a 0x1e1414d875c96d3))) (q (q (w 0x2e2e3fb89710cf6 0x2da42da8b8d82aa 0x27243d54b698cd2 0x2e3e3f987f10fc6) (w 0x2e3c5c8c9710fed 0xda42898b690b32 0x33425f866902f6 0x8401183d30372)) (q (w 0x2c00385830676 0x24340fd802d11ae 0xe0c0bd4b6982a6 0x1d725b4c1fb16d2) (w 0xb74535c77114d6 0x1fd45b685130d42 0x16b42d9863f02aa 0x19a40f681fb0b06))))) (q (q (q (q (w 0x46c007818c8b67 0x1e8c3f6873104f2 0x1c9a5c9c7b30e96 0x1e6c3f187430da6) (w 0x2e4c5cbc785172b 0x18fc0378699012e 0x19a42c185b102c2 0x169c5c641618296)) (q (w 0x11f4487847302c2 0x2db433480070a26 0x7b40fd802d0b06 0x33425f81b90b66) (w 0xdac010802307a6 0x235c00580070676 0x2da40a9890d005a 0x6e610e875c82c3))) (q (q (w 0xb742d9c6a30cbd 0x2e36103879a91af 0x2c544b8861d05ba 0x1fdc5b287f30e86) (w 0x2dbc2d585a50cd2 0x19b42c18b6902c2 0x12fc336890c82c3 0xda25b4c1110216)) (q (w 0x5840194b9388d2 0x76a0a9c15316d2 0xa8c3ae416182ae 0x25c433d8b998f36) (w 0x54a5cec7f71737 0xc8c19e41538ce2 0x8c1644b9f8706 0x38c2a542c98042)))) (q (q (q (w 0xe3c1e983409743 0xd04004870a9747 0x16a43c6470b867a 0x1d3c2f187188f1b) (w 0x1dfc3bd878f0f06 0x149c11c80911446 0x12fc172825302b6 0x1a6434b80230592)) (q (w 0x169c31f83410e16 0x2e8c45881530b4a 0x7ec0f6802d0062 0x178e5b7866903ee) (w 0x19ea38cc04904a5 0x19a4540474f92e2 0x2de43854a8185ca 0x2de64588583097e))) (q (q (w 0x2d7c5d2c2910e9d 0x144c32f853b062a 0x2c542d58b750d36 0x2a0416e858316f2) (w 0x19a42c08b6f0bc6 0x7dc0fd802d173e 0x2e1c06045e383da 0x2e1a540c0490132)) (q (w 0x1a4c31f4b79808e 0x1e362c1878c970f 0x160c5d3c59916d9 0xcc28e851516ea) (w 0x22c425f811116de 0xe445bb4ba98bc6 0x4441748b6f1752 0x2dde2f188b1097e))))))))) (q (q (q (q (q (q (q (q (w 0x189c2a487010f19 0x1e362d4803307fa 0x94c02480e31501 0x2de43c686110ae6) (w 0x12f4237810b05d6 0x16942cf86108f1b 0xe4c01983fd0f1a 0x42c25e870b0722)) (q (w 0x2e7c458815316ee 0x12f633485e31746 0x28b2256c1690959 0x5740ed45e38b42) (w 0x12f633884bc82bb 0x1e361c783d3083d 0x1a82516ca070f95 0x2a063c6863f0cb2))) (q (q (w 0x2dde40085fb0ff9 0x2d4a5cfc48f16a5 0x160c3c6863f0cb2 0x7ec0188583173e) (w 0xb45bc845503da 0x1c640064b9f897a 0x1c662d685810646 0x94c5d4c0490131)) (q (w 0xda25d5c90f092e 0x2eac38c4bad8646 0x1c661c88b7905ca 0x8ea402ca931009) (w 0xb2c18a4a93974a 0x11fc49c88051526 0x1604191833b06d2 0x20161c885ad0d3e)))) (q (q (q (w 0x241b4858116d9 0x24e418a80e7019a 0x201448784970cb2 0x2de422a83910b06) (w 0x1602066c90d097e 0x123c23c85ad175a 0xe445cf8719019a 0x243425f8b7908aa)) (q (w 0xb40fd81f703da 0x33625e81530062 0x2a2073c02f16d1 0x1d2c39880a984f2) (w 0x2445cb87198f46 0x13443b847300f2 0x243c2d285a70b32 0x149c540863f0d42))) (q (q (w 0x16945d348058f1a 0x160c402851316de 0x7b40fd803105ca 0x12f407382e9019a) (w 0x160423682529503 0xcd4515883496d3 0x212c2d64b9f8706 0x1a8c2938b69173e)) (q (w 0xe0c5d64b698062 0x2e96034800c973f 0xe4419a8bad88aa 0x1fdc2c085ad1736) (w 0x2625cdc031173e 0x1154129885300d2 0x144c5cd848f173a 0x7dc0668a8116d2))))) (q (q (q (q (w 0x54c17482e503f6 0x32540c4bd01ce 0x11bc019809306c2 0x1c042d7436188e2) (w 0x12fc2268baa96d3 0x1a6451281e70cbe 0x2dbc2d285a70b32 0x24145b74b9b81ce)) (q (w 0x27d45d38b52975f 0x160c5cd8baf0722 0x2a0425e80e702a6 0x1d7412f87709737) (w 0x2ebe022800c974f 0x2ec61c18335106a 0x1e3431f869916dd 0xbac01881fb03da))) (q (q (w 0x2e6e54080e71736 0x2a045cd8a5f16dd 0x2de422a4b9b897a 0xf4c2134bb3897e) (w 0xcc2ba857307fa 0x12fc5d98b791756 0x39c5b7859f144a 0x11f42d6457385ba)) (q (w 0x2a2a5d5c3610722 0x2ed600685ab008a 0x2ecc22a8325144a 0x2edc1c88b6c976f) (w 0x160c2b98bab16a6 0xd822b9c2dd01ce 0xfa45c0436188f2 0x2e060738bb3121a)))) (q (q (q (w 0x12fc5d48b190b59 0xe4424885b5144a 0x15cc52f83611702 0x1fca2b9c2dd01ce) (w 0x1fc43a187e31576 0x167c2d085ad8f56 0xcd45da4b819722 0x2dbc22a8b8116c6)) (q (w 0x2e062b980e713ea 0x2d8a2d6cb910b59 0x2d4c2d68ba98b42 0x160c4fa8b810722) (w 0x15cc571857301ce 0x11ca2b9c0e705ba 0x11541be806913d2 0x160c5c749f590a6))) (q (q (w 0x2dbc4878bb11722 0x15cc17580310a4e 0xcdc0124b8181ce 0x1c40cd800d02b2) (w 0x214c22a801900d2 0x2e3c2268a92971f 0x2e3e3fb85b51716 0xcd400688311715)) (q (w 0x2e0452f8b8f0722 0xbac0fb81ed019a 0x54c5408b9b0ae6 0x19c433484bd01ce) (w 0x8741498288819b 0x1e7450387a081cf 0x1f3a0a9c7950f22 0x287439e44bd8b96)))))) (q (q (q (q (q (w 0x1f5c25f45738ed6 0x20c621383fc8f9f 0x1de43fe89ad0e95 0x10a425e49ad9002) (w 0x9ac39344bd96fa 0x19b40664a1d8ee2 0x1fdc5c88678819b 0x13045b785a51503)) (q (w 0x2e0606683d90682 0x23ba5c3c213170d 0x19a45c04b8f8d1e 0x2e6e31f8a809703) (w 0x2e6a5d5c03105d5 0x7b40fd82dd0d42 0x166c2d48b148d43 0x1a8635085831502))) (q (q (w 0x16bc0ab87030019 0x7b40f982fd03b6 0x16ac46b865f05ca 0x130419d86a10b4a) (w 0xf642248b0d09ce 0x2e0426f80310f1a 0x30455141db819a 0x4c42d985a70036)) (q (w 0x1a640a041f385ca 0x2e4433c8b5e8283 0x2dbc0f981410d43 0x2400583350b02) (w 0x7ec0fb878d03b6 0x137c2608031005a 0x11bc2738b0d089e 0x28145c084e90892)))) (q (q (q (w 0x320a0c0cd07b2 0x55c006404b8096 0xb94086825283b7 0x16640f3890505d2) (w 0xbf40ae41e78b4e 0x168432f870105fe 0x79c2d986a10376 0x137c260833b0016)) (q (w 0x11bc2738b0d089e 0xf645028b810892 0x5065b78141019a 0x1c0c0aec1db0481) (w 0x16ac2d785b3105e 0x2dbc0a083350b4a 0x112422784df07b2 0x3345c08b0d09ce))) (q (q (w 0x6ee0fd8b2a8283 0x5020edc82f0475 0x1e6a066c0cd0972 0x79e3c2814190b2) (w 0x7ce14d82950ea1 0x42e086810b0095 0x2eaa066c66d0199 0x4ec3aa42e5805e)) (q (w 0x43401944498efe 0x1e362d2833a8d43 0xff246bc9f11351 0x19c406649f18a2a) (w 0x1fec2fd87fe819b 0x1f4447987fe8bf7 0x23ce30f87fb0f62 0x17ec2fb85f50ff1))))) (q (q (q (q (w 0x1e123fcc8f30bf7 0x13040f348f392f6 0x2a8e003815a92f7 0x16ba595c4df1145) (w 0x264c3c24b5f8476 0x152c0808bb29327 0x293c05e4b81897e 0x2692527c0c10e06)) (q (w 0x2a7c55e4b9b8e1e 0x93c3628238953f 0x24464888ade9757 0x19e01280670019) (w 0xa2a56fcbaf08e5 0x5840064bb18536 0x1c4034882f004a 0x2ed60928a7882c3))) (q (q (w 0x2e84571c51715c5 0x5220bdc00d02f6 0x2d3c3fb4ba182ae 0x34022823c976f) (w 0x944127819302de 0x7ce0f987848327 0x4da549ca930fed 0x4de128824f008a)) (q (w 0x8e25dcc5830c9d 0x13045404bbb82b2 0x2ef616787929503 0x1d0a163c081058d) (w 0x2efe30e8b8d971a 0x1ed25decbbd0ed1 0x29ba5e0c7c909a6 0xb3c2b94a6f81de)))) (q (q (q (w 0x15ce3c0876b0f2a 0xa2c14481e5035d 0x187c0e2861a835f 0xa1c07f80c8838b) (w 0x43c08484be81ff 0x1e1c168879c8ed7 0x1e0c269877e9787 0x23443c3478f8f1e)) (q (w 0x12400648d18f12 0x1e2409d8760978b 0x3841df81c28ec3 0x23f42fa861d0c36) (w 0x1d8a0e1c5cb1296 0x15321dfc78b0276 0x172c30e454d95f6 0x1e2624888528c37))) (q (q (w 0x1f5247ec08d0065 0x12745224afb9782 0x1f3e3e784709783 0x108401783ed1765) (w 0xdf41b584729767 0x1f3c5e3c51f0a3a 0xbc1f48b4c9793 0x2e021f4c90d0976)) (q (w 0x2f1c25f44bb8a26 0xb2411c4b4d933a 0x8c1278a450d8a 0x2f2e3368b14978f) (w 0x3342c1833f178e 0xcf42cf85ab0722 0x1d3c3fb4bc796de 0x8e4148866d179b))))))) (q (q (q (q (q (q (w 0x26b25e7c24f0d8a 0x2f3c3368b9116e2 0x3342c18bc70046 0x167c2d585a5067e) (w 0x2e725b8cb6f067a 0xcf42d28b9d8cda 0xe445228b7116de 0x2dc42d78b6f067a)) (q (w 0xcf65b7833d0b56 0x2e0428b89a51629 0x19b430883e913e2 0xe3c1c180cd0b06) (w 0x1a459588530b56 0x2dbc19e848f0636 0xcf45b7848f148a 0x2dbc19e8a5f173a))) (q (q (w 0x3416486328707 0xfa62478069148a 0x16c41f48a451739 0x123c18d83830676) (w 0x123c1a28b6f067a 0x1fca1c1cb6f067a 0x29140bd85f1177e 0xc6c3368b9100d2)) (q (w 0x4ec3ae417b891e 0x16841f4c7850637 0x2e7c0bd86118b32 0xf4c5c084bb0a2a) (w 0x16642d08a250676 0x2cac24783830b3e 0x5ee5b7833d0b06 0x5ec5b783910b65)))) (q (q (q (w 0x7340e881608707 0x115403880250472 0xcf419c882f0722 0x57458641618706) (w 0x20bc3818161089e 0xcf419c8b6f0b56 0x2dbc2d585af0706 0x113432f415d82f6)) (q (w 0x58616486a30476 0x19b40c98bc916c5 0x64e2d8845510a6 0xc4c49f8939097d) (w 0x196424b823d032e 0x16c40b08193089a 0x289419d802107b2 0x64e058830a82c3))) (q (q (w 0xcc1b5820908e6 0x2d343e7851f0a3a 0x1154336813716c6 0x19b45b141378b62) (w 0xb2c5ce813708fa 0xcec01083d902c2 0xcf4066815d144a 0x2c5209bc17b16de)) (q (w 0x160c11c86c5049e 0x57601182c90cda 0x197c23e866d16d9 0x169c2c1815d0d32) (w 0x148a0aec5a50f1a 0x288c46841618062 0x19b458a824f02c6 0x4dc2d3815d0597))))) (q (q (q (q (w 0x2dbc19e80cd0b06 0x1dac04c413782f6 0xcf633685ac82bb 0xcf21c1cabb0fe1) (w 0x4dc2cf85990b42 0x4de3348b6f02f6 0x1e6a0bdc49d1241 0x1cb219ec77105a6)) (q (w 0x19c409b4391855e 0x148e34e89628977 0x18722d6c21b0ee1 0xfec31f45f58bea) (w 0x2d3c33e47cf87da 0x1f2c4d087ba91a3 0x258e3f787ab127f 0x152a4d2c97904a1))) (q (q (w 0x2c6c3e542b38566 0x28fa4f8cb570f76 0x24444f84abb8d2e 0x56c4bc892104a2) (w 0xd042a98023093a 0x169c2d28abb1746 0x24862cc85130d2e 0x24490853b0cbd)) (q (w 0x2dbc33886970016 0x248625d866d019a 0x149a4f8c5831629 0x1dac23581830062) (w 0x197c4f88251049e 0x11ae2cc85a70d32 0x60c3b580311009 0x93c12886270c6a)))) (q (q (q (w 0x169c2c18b150cbe 0x2484338846b0b32 0x12ec00583250cda 0x2db2313cb6f019a) (w 0x160c313863588fa 0x2dbc33685990b4a 0x56c11c85ae8c4f 0x189c1a080230592)) (q (w 0x169c00580cd08d6 0x19c44908b6f0b4a 0x11ae25d83250cda 0x197c1f1847d1349) (w 0x11ae334846a8c4f 0x2db2402c2911799 0x134c3b449218b42 0x54c3cf49a58ede))) (q (q (w 0x2c6e1fd861482a7 0x1e0a46bc51f11ad 0x1d841df877d1392 0x214c3b0cb911446) (w 0x189c128865902ba 0x2c6c2c185b10bc6 0xcd446b8ba911ae 0xc8c192800b0012)) (q (w 0x14745a5462795c6 0x1e0e0c1824e8efb 0x189e571862716e9 0x1d3c48d81c30fe5) (w 0x10ec25587f70b06 0x70e51f869b0a56 0x16c457089f507d1 0x25a46bc47d005a)))))) (q (q (q (q (q (w 0xb456c82090326 0x235c32f86a3100a 0x149c23e890f08e6 0x2c00483350386) (w 0x189c01680310646 0xfa40bd8a448327 0xb2411c861082f7 0x8c2d8815b02f6)) (q (w 0x5ee2c183411242 0x1fbc2fd88bf049d 0x167c5ab8583162a 0x24289817b0b56) (w 0x64c5ba81930016 0x12ec3368b6f019a 0xaca0bdc67108d6 0x8ec1654193891e))) (q (q (w 0x12fc2c18b7914e6 0x214a0e1c5990b4e 0x95c58a42b3892e 0x70c016876b0306) (w 0x2407185830326 0x169c192800b0ce2 0x166458a41938b32 0x60c12b85830b4e)) (q (w 0x64c385802d0ed6 0x12fc2d285a70b32 0x64e192800b0ce2 0x70e2478bb30a95) (w 0x12fc5bc8a7316bd 0x185412885e284af 0x95c017802d0ed6 0x29cc11d42578b62)))) (q (q (q (w 0x2ea412b42cb96f2 0xcd44d483370386 0x19c400480e30646 0x70e0c983250016) (w 0x2dd40718ba31421 0x19a40bd81930386 0x241928b6f0cda 0x12e4066c0cd0976)) (q (w 0x7d40f8858082f7 0x70e47587f28327 0x1d0c3d583830fc5 0x1dd40b48b5c83eb) (w 0xd0212bc7470ff6 0x167c1a043258b4a 0x2c3388b688683 0x113c1ec85a70f1a))) (q (q (w 0xe0e5b780cd09be 0x19c409b833516c5 0xe0c50289a90cda 0x2dbc066817b07b2) (w 0x1ee420587a4826f 0xe0e45a875c82f7 0x2dbc192866d1501 0x19a409b80cd07b2)) (q (w 0x19c43808760826f 0x139c26f800b0cda 0x16841a0833b089e 0x4dc5b7859f0b32) (w 0x3362c180cd07b2 0x114422c806f0951 0xc9626f8450826f 0x1c52227c4850aa1))))) (q (q (q (q (w 0xa1a235c27504fe 0x11c225cc29b043a 0x15921c3c477070e 0x22400644bb8aae) (w 0x178e24a880a8aa3 0x184626d84d90d71 0x189e13d827d0e25 0x1fb2385c9f304a1)) (q (w 0xa0c4a5476191a6 0x1a4634886888507 0x1e3634e812b1131 0xc920a2c1cd0289) (w 0xaac54b4325891a 0x80e10182a4900b 0x17741d684e107bd 0xd5c4f98b9a854b))) (q (q (w 0x33415243ad86b6 0x18c00642a58bba 0x1a74092884680c7 0x22fe09583149133) (w 0x2eea46bc69d108d 0x106c15242b7856e 0x1a74417830c854b 0x9c4178491b842a)) (q (w 0x1c3c00649218526 0x5640cd49c9955e 0x2a06003807493eb 0x2a5e2f382c10d11) (w 0x14f610686070a79 0x214a4ebc11113ad 0x49c4324ae3892a 0x2cae3498689062a)))) (q (q (q (w 0x2d2e07480eb0475 0x1c9a0b6c16d1669 0x2d043964b3592d6 0x25c25a0c99915c6) (w 0x2c0c5864b4d8cda 0x147428f886a9607 0x2d764de8ac11362 0x74e0ea81d30335)) (q (w 0x3235bc6b70de9 0x22c0064b5f80c2 0x2dc65a781e696d3 0x1fda5c0c1290a9d) (w 0x1b743b84b9b96e2 0x1e1236ec7430f36 0x1fba5cec79b152a 0xe0c3cd493f927e))) (q (q (w 0x8f40ab8b0c8707 0x1e825cfc4590e02 0x83c1854ba3952a 0x2df446287749753) (w 0x41408680be8eeb 0x1b9e4ec86e696fb 0x27663ae82710f35 0x244a5d9c2710eb9)) (q (w 0xfd41da491383aa 0x2f1e20d882e977f 0x1d72288c5111775 0x22025e4c7850dee) (w 0x2d943d58b570b06 0x2f363f78b6f0b4a 0x197a5e7c009012d 0x2dbc3e58bd18906)))))))) (q (q (q (q (q (q (q (w 0x2d544d04bcd979a 0x2f4e3dd87ab0f96 0x1ae42208167139d 0x174455285d3145e) (w 0x19f4148823b009a 0x2d3c5b28a23154a 0x1fc43c287430fc6 0x2f342d385830f76)) (q (w 0x2f363f787f716de 0x16942c186350cbd 0x11425e6cbcd16de 0x1a6432c8b7112f6) (w 0x18bc0668b6f0d2e 0x11bc3ea462f979a 0x2ddc46a88810686 0x160c31788010f66))) (q (q (w 0x2f3432c8b570b4a 0x502317c7ef16de 0x50c0064141969e 0x200624e865e8cb3) (w 0x25ee0378497149d 0x2dca317c66d0c5d 0x293e3fb862f0cda 0x2dce39d88dd0f25)) (q (w 0x2db25bbca410b61 0x1e6c34d8b770b56 0x19b45c88785152a 0x293c3178b6f0b06) (w 0x2ebc3804a4f8fee 0x2541d6879a96ef 0x2e4458a846f152a 0x16c43368487070e)))) (q (q (q (w 0xe1e3178b6f0b06 0x1e6c3f188a51489 0x2e443f88a951246 0xe1c2d587ab0cda) (w 0x117431787850fe6 0xe1e3fb8a4f16de 0x139458685110d45 0x2db423e8a830cbe)) (q (w 0x137c24784508a23 0x160c28885b09247 0x19b42f480cd1246 0xb416f8782949f) (w 0x2641d689a8979b 0x1a8c5838a8b179a 0x115c32f870309ca 0x124c2fc85e308a2))) (q (q (w 0x17a40668923149e 0x2dbc1c3862f0cda 0x178c2c18bca8bc7 0x33449185108bc7) (w 0x18bc2c1866d0bd2 0x2dbc2f185ab070e 0x178e2fb87f28a23 0xfa2527c5f71005)) (q (w 0x2dd25e5c62f0a22 0x28b43d54bcd8cda 0x18bc33687f10fe6 0x28b65b78bcb0b56) (w 0x17a25e5c0cd08a1 0x16bc19280cd0cda 0x1ecc5278760864b 0x114426086791006))))) (q (q (q (q (w 0x17a45c880cd1246 0x11f431785830cda 0x1d865b78387145a 0x18bc3b085ab0649) (w 0xc965b783870a22 0x1fba1c3c93d16e5 0x1a345204325864a 0x1f8c4b487268a23)) (q (w 0x1d863cd87850eba 0xc92401c0931515 0x163c3a143258cd2 0xf741ea8642927b) (w 0x290613182f2945b 0x1924527c8250475 0x2f56245866096e7 0x11e02380e500e9))) (q (q (w 0x244a072c325106d 0x11c11d823d0592 0x3960728b9a9227 0x19825ebc4290ded) (w 0x3945e64bd9893e 0x6e60dc878481cb 0x1e4c5de8a410ed1 0xc7e4c8831e9483)) (q (w 0x97612c825d0e35 0xc945edc6970cb9 0x40c0964bdd81ca 0x2f7e241865a825b) (w 0x232e11082631195 0x2f745a6cb4d1529 0x19925eec7850f36 0x2f8634d8665893a)))) (q (q (q (w 0x2f745f1c69b0cb9 0x3963fb80e5064a 0x1ee43c982f30e3d 0x1da43c9871f04c6) (w 0x98c38a42f3977a 0x127c3884bbd84ba 0x233621a88cc97bb 0x1ec63d885890e71)) (q (w 0x1ec42c785870e8d 0x2f9618281a28f63 0x3925f3c6d50191 0xf442f640e58cd2) (w 0x6be01c81ae97d3 0x2e4a0ecc1d90871 0xb7456c443987ee 0x139e27384509727))) (q (q (w 0x2ef254bc693152d 0x5fc4f64bbd85da 0x2ec610e8bb093db 0x27d25c3c5e7170d) (w 0x10ec25e49f5841e 0x14f629f853c897b 0x2c8a01fc229007d 0xae40f4453f81e2)) (q (w 0xae621584b483d3 0x296a256c5890959 0x14ac01444b5857a 0x200e003880294b7) (w 0xa0a14fc29d053d 0x16422042838b96 0x21ce20c887280b3 0x8c411a826d02a1)))))) (q (q (q (q (q (w 0x1af435286cf00a2 0x10744a946cf8d72 0x3943fa49538936 0x1efe2f987be9647) (w 0x1fda5f5c49f1495 0x5063c286690282 0x1fdc5f6cb4f11f1 0xc7a5f7c6690f0a)) (q (w 0x21641688a95078e 0x8743c987c50526 0x1e6c0d38726863f 0x83416e8a6e97e3) (w 0x2fc044803300ee 0x169c00d89090182 0x2f84095849d17d6 0x5c35f49098d36))) (q (q (w 0x298624c841d14c2 0x1f2a537c5a50f55 0x29825f9c7bb17ae 0x1e12484c9090b4a) (w 0x1a5c4314a6197e6 0x136436748638932 0x1c3414d88051322 0x8a43fb89930f36)) (q (w 0xc7c2ac85570c8e 0x1eaa367c4ab0a56 0x1372386c7cb1342 0x264425c86c10dd2) (w 0x216454a84d909b6 0x1e743fe81dd1786 0x12ac18f86cf0066 0x191c28a85170a56)))) (q (q (q (w 0x16ac331431f8cd2 0x242426dc13b09b3 0x191e34d82290932 0x19143e588b70f55) (w 0xc7c3f786470d9f 0x1e1428a851709fe 0xc7e5918bef14c2 0x191e32588e516e5)) (q (w 0x1c9c3fec8df0ee1 0x19742d28bd29213 0x29863348bcd0d32 0x1dce3c388c50ee5) (w 0x1fd40a08a610fdd 0x67c0f581848283 0x16943864a618346 0x39427f86970cba))) (q (q (w 0x19b43a7470d8f76 0x1fdc5a6879a8e9f 0x2c8e3f786690e1a 0x1914233856315d5) (w 0x158e591878488cf 0xc5441782a507ad 0xa9610686070a7a 0x93c29d8a550065)) (q (w 0x14ee34d8a4513e6 0x10a41528b570ee5 0x1c343de87cd0066 0x145c28a853b0d36) (w 0x20c16342a581ca 0x178c0b484670ada 0x160c46285590e86 0x1a6c24c84d90cc6))))) (q (q (q (q (w 0x1b3c46242c78852 0x1dc43dd8429058e 0xcc3f781dd0f96 0x145429d84ff054a) (w 0x2f62152c0e50a2e 0x86c32542c78b4a 0x1934338814088cf 0x136624f885c8283)) (q (w 0xcba01bc03708cd 0x12ea009c0130d6e 0x87c0024467869e 0x1fdc56987aa800b) (w 0x12ee3f987ef0fc6 0x162410385f30c39 0x14ee26988d88a2f 0x170a29ec86b04a5))) (q (q (w 0x15b6169875d04b2 0x1eb22e1c2e115b1 0x1ec43fd87450b2a 0x94c43582508be7) (w 0x18762438b5c8c0f 0x12ee334866d0975 0x15b63b8856d0f35 0x1ade3b085ab17a9)) (q (w 0xe741cd83d30845 0x18b631681a08847 0x2f52367c4d30705 0x19c45cd470d8b4e) (w 0x5cc0d047738cd2 0x26c2105c20b14ab 0x217229ec0910a7a 0x1a6448b4ad3890e)))) (q (q (q (w 0x26b655289ac9647 0x24d610682dd1269 0x15c11a4aa58066 0x147c28e8aa4969b) (w 0x1a64477867101ca 0x2a963b984bb0282 0x2c8c55289f1106d 0x12ee33687730976)) (q (w 0xe5c4f8cadd0651 0x5c0bc800d06ae 0x26b430e880305ba 0x2b4c3308583019a) (w 0xcc3f18b910bd2 0x121c48a86690f76 0x14743b9866d0976 0x50433880e50a3e))) (q (q (w 0x5e610d8ab88283 0x1e1225dc0e90629 0xc7c2b1875d054a 0xa960a0864d0ce2) (w 0xc7e3d5893d0fdd 0x1e543b3899f0e35 0x187634687f68ac7 0x3923b9c3ab07bd)) (q (w 0x50415285130ce2 0x1a5c2d3866481cb 0x144e2e18032854b 0x19962bd83f90afd) (w 0xfc61fa83f10af1 0x24562bf8acb0af1 0x1eec3e58b551431 0x19841c481a0927b))))))) (q (q (q (q (q (q (w 0x15e40fc8614935b 0x16b43ae4a198afe 0x2a965de88c28b5b 0x205255cc68f10a9) (w 0x7ec30a481586c6 0x21ac415857a96e7 0x7ac2bd482b922a 0xf6c1a041eb83de)) (q (w 0xfdc1fd857883df 0x22b645680328683 0xbc25e1c3630af1 0x2d2c09842f1971a) (w 0x158e2b18792979b 0x332590cb210e01 0x24520f7c0e503de 0x2cb25e9c3f1064e))) (q (q (w 0x183c53e4b2d82ee 0x2f661a5856a94fb 0x2f641a586451251 0x232e46587ca97b3) (w 0x2fbe39387710f0a 0x125c40580cd0cc1 0x125c429806f1606 0x2fce13687129607)) (q (w 0x15e25f7cbef0f35 0x46c3934bf5864e 0x2fe6090830a97ef 0x1eaa5fdc2690ee1) (w 0x75c31e45918b22 0x1eaa5fec2110346 0x5640d1458b8b16 0xd641944bff8422)))) (q (q (q (w 0xf0c1de852e9803 0x82e00a820a8787 0x18f2601c8bb0e4d 0x2c3c3284c05882a) (w 0x1dfc17987c4980f 0x30262c587ee85e7 0x2cea3bac7750f15 0x9943cd478b95ba)) (q (w 0x1fd2605c7711677 0x1d0a2c8c7f30b22 0x1c722c9c7f30b26 0xd3c2174c0d8236) (w 0x6da1a7c56f0486 0x2d5c3ba41cd839a 0x1e6c13d8742885f 0x1dd6064828a8adf))) (q (q (w 0x10bc30c88090c9d 0x25964b28ace885f 0xa7e14e8611053d 0x1f12308c17d049d) (w 0x6b41434387870e 0x143e2ea850e835b 0x1f1639b827f0e35 0x303e2e885d30d79)) (q (w 0x1f02608c6710f09 0x23743a14387870e 0xcc61e183309827 0xf0e28e84691431) (w 0x10cc282834d08bd 0x1b8437186a90056 0x2c24060402b82d6 0x2d0a0b5c071092e))))) (q (q (q (q (w 0x4844a1434d86b2 0x4341754469810e 0x1aa62b487f68a0b 0xdc61b880090135) (w 0x190c370c80916a5 0x5bc0cf46e387b6 0x3404d8c1582aa 0x306610a86e0982f)) (q (w 0x2f7460c4c1b8cba 0xdc2184cc1b0612 0xdc60c28031005a 0x5cc0198355182d) (w 0x50c1b8891f0112 0x5418481a1159e 0x3444680328613 0x22c1ad8357011e))) (q (q (w 0x92184c0150612 0xf4c446c82f1616 0x1c441ce839b024e 0x21ac1854bdd802a) (w 0xc401682090342 0xc2c12681849837 0x1f8260ecc1b0342 0x61260fc5690986)) (q (w 0x85431e81a103f2 0x5541cc83db0dc2 0x1b842d484190612 0x2cc24f80150112) (w 0x106418483989843 0xccc37080150b52 0x2cc24f8c21001a 0x50c60e882f02aa)))) (q (q (q (w 0x8542d48acd159e 0x127c37080b5002a 0x1fdc2b4867c8613 0xcc1a084be9843) (w 0x2612610c2091842 0xbac189869f1052 0xabc61081a102ea 0x8ec45885a30522)) (q (w 0x11a40448049112e 0xccc1ed83d9001a 0x2d424a849b093e 0xc242d1801515d2) (w 0x10441cc40498166 0x15fa4c2c35d1163 0xc2c1ac8c21831e 0xcc043810d001a))) (q (q (w 0x2ba405a82411836 0x2cc18485a3002a 0x21c1a6800c9847 0x5d410481a0984b) (w 0x54024898482eb 0x1a7a024c3090b46 0xcfc18a8399082a 0x22bc04d8009112e)) (q (w 0x168c0ba803306ba 0x3084120433f905e 0xd74024882f067e 0x125424d849f0066) (w 0x5d405980b50912 0x12600a83090b46 0xbc6118c25105d 0xc242d18ae90092)))))) (q (q (q (q (q (w 0x2ea40124049802a 0xe741cd83d3105e 0x34388835900d6 0x124043810d0242) (w 0x21e2d1801515d2 0xfbc437886d0135 0xd745ee839d00c2 0x168c0ba80870066)) (q (w 0x3072043c049002a 0xccc4178025041e 0xd6c56a40b5975e 0x5544458033182e) (w 0x82452a43098016 0xd541ab80330136 0xc245d780b50736 0x1bc030806b0162))) (q (q (w 0x26e0438049002a 0x5cc1b8808b13d5 0x82456781a102aa 0x1245ee8087002a) (w 0x61460c81a0816b 0xd5460b80070112 0x217405a803306b6 0x12400a809b17ba)) (q (w 0x21743704089810e 0x2984086823710fa 0x1c4400a8087011a 0x26e04480490242) (w 0x2aac04d800b15ad 0x224017808f0242 0x1260438049002a 0x554043c2bf0471)))) (q (q (q (w 0x10ac21487c68113 0x26c60f84408137 0xc262d58b6e816b 0x203400640498092) (w 0xdc64fa8024867f 0x1ac388c1270e21 0xe5c2d489f0901b 0x2dea436c3330736)) (q (w 0x21b4437c02502b2 0x2034044800d1136 0x5402480bd00c2 0x17fe4c785fe90db) (w 0x341ab83431136 0x2f4030806f0112 0x21b43348049002a 0x222e5dd802490db))) (q (q (w 0xca4f8c4730a4d 0x27c20b6c15502da 0x1244b381211136 0x149c0b689eb002a) (w 0x5405e80611136 0x27c602489670242 0x544f883091315 0x193c05a87c28613)) (q (w 0x27d62c187e313e3 0x27c63f1880913e1 0xe740a183550019 0x85420a81a1159e) (w 0x226c4fa89f1002a 0x2f4030806f009a 0x21744368049002a 0x5641078ace94ab))))) (q (q (q (q (w 0xe74208802514c3 0x203400a85a306ba 0xd545a1802495ab 0x2b3c0a1800d02b2) (w 0x2dbc030880d0342 0x226c05e806f0282 0x2b5e56a8049002a 0xea41cf83d901c5)) (q (w 0x2b5c10780250822 0x226c52a814116de 0x1840378967101a 0xc2400a8049017a) (w 0xc24024888915aa 0x27ae4f584749113 0x2dbc07184fd0d7d 0x14cc3f144fd8282))) (q (q (w 0x45435f83ff131e 0x341ac832709fa 0x2224090816d13d6 0x2034037886d0612) (w 0x5405e80611136 0x27d252ac04912ce 0xc9c27e8a550b56 0x203444d800d06b2)) (q (w 0x27ac436806f009a 0x259c090888902da 0x5405e80610612 0x16ac4f844fd8092) (w 0x2ffc01249f58b52 0x1afc1cd842307a6 0xca35fc9f50737 0x48400a85a302ea)))) (q (q (q (w 0x27d6444804912ce 0x1afc0a08b6f0735 0x5b44f584fd13ea 0x48443683091112) (w 0x259c026806f00c2 0x5405e889b101a 0xccc00643098092 0xe6e00a84190732)) (q (w 0xccc07183d50731 0x2dbc1cd878b001a 0x149c24a849f002a 0xe6a071c49b0912) (w 0x223407189f10b52 0x125424d849f016e 0x540b683090912 0x2ffc1cd802481c7))) (q (q (w 0x8dc567416d802a 0x5405c82091836 0x38c5b780330092 0x10ba071c309093e) (w 0x27c433887f50cda 0x18f41ed83988737 0x684565839b0832 0x22341048a3d16de)) (q (w 0x5407180610066 0x125424d849f0092 0x682071c3090912 0x2fe21cdc01512ca) (w 0xe6c11b842f85be 0x127c5b78c19159e 0x48405c802d0612 0x250a27ec049002a)))))))))) (q (q (q (q (w 0x1afe024806b024e 0xe6412883010dc5 0x2dbc60c84110736 0x12400a888d1286) (w 0x38c0188309093e 0xc52071c6bf09fa 0x50c11b816d0d3e 0x2dbc60c81a1159e)) (q (w 0x1afc24d849f002a 0xc2407180b700c2 0x63c217818481c7 0x38c1a1893c830b) (w 0xc2424484950936 0x9041818ace81c7 0x1b82120c0491286 0x9441cd81f907ae))) (q (q (w 0xc2424f82fb060e 0x1244a186bf111a 0x38c0268241031e 0xd5445842418476) (w 0x1b82217c3330066 0x2b3227ec309093e 0x2dbc27e82150482 0xc2424f80e3009a)) (q (w 0x29ec1ea84f881c7 0x16a433488651656 0xc2424a849b042a 0x2d7a120c2bf0d7e) (w 0xe1456e823b0652 0xe3615f849b071a 0x196460d8185085d 0xafc1848061016e)))) (q (q (w 0x55400a81a101c6 0x1afc5678159004a 0x17fa0c2c0e3112e 0xccc1cc83430cd2) (w 0x184044800d071a 0x6141078025112e 0x122424a849b002a 0x38c12086bf0612)) (w 0x226184849f16de 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,22972247214609230224318482),(9,2804229396314603192329),(14,224855228514332),(20,123156577083445),(21,2069045966235925604254343743389714),(27,4612149934273346330677),(31,131945355190313),(35,116558635663509),(36,7416460411876467220631),(37,873787398487720084),(39,29017651170518961221894172),(41,4611938249146934468633),(44,414377900465627165),(49,959373384130699413),(51,7859231816388424515733),(66,1121517267924459541),(67,139101174407332),(68,8486407603546515382425),(77,119861129420883),(79,3468402264857574121497),(84,554657590089229859897397657620),(85,1315105519970877477),(87,3578997148809330630676),(90,623989487689474380795306745876),(97,27505866598602031528951835),(101,986394981894971547),(102,129758010237125),(104,47834259382345),(109,508960090515644445),(113,76170813043325184521871513),(114,136904634491092),(115,292768064599400474),(123,1342130966160039973),(126,4612194985665400275021),(127,5719862355572906663225815044677650),(133,873803341943267476),(139,2535581004225256763797054691835929),(143,75264524520494633737224351),(150,864779649611399319),(153,554662427010565454809475039382),(155,614085967448978315447620894901),(157,131952670105653),(159,292766964886396967),(160,1121522766086627540),(162,11476992165),(166,810733705035440277),(167,22972025781609006702493714),(169,72544183289049822015258688),(174,66499000716590270525923474),(176,123160269340847),(178,35737819226147),(179,495453140527947811),(181,9187437914944326279304),(182,40047699389760382158041890197635014802),(186,8560329687829772050568),(188,382838957366747161),(189,8265096218101628436561),(196,2804103279580172009500),(197,53331616145440),(198,453117488515979164605170786312),(201,127006881996971),(211,3136239259495308869657),(212,423388948615307290),(214,3947882487940049682467),(215,6044420523312590522178867751460883),(218,102266125508775),(220,12483723315),(221,9445818463005819003055),(222,72846082657525256110481568),(224,633893310309008307953239031960),(225,1080917243191853129),(226,508967238012370989),(229,232760233584327519685652611106),(230,1053937981793280162),(233,851275448671584392),(236,15906611389),(237,112163139526804),(241,14362075227),(243,105565599539292),(244,869297544702107805),(245,127558852419759),(247,1121524415018467525),(249,864793395117137981),(250,8634085142775039139948),(255,14351918205854382628894),(257,4611978786491785912361),(261,72846340826355751168843929),(267,1080961229026295973),(273,7896071247043240837177),(279,1080969476504428716),(287,959370086870974617),(288,76473450326598463425683609),(290,136904768659657),(291,252231819259592726),(299,72544183289032227681075304),(302,864774695164502069),(321,37783101322572609528414267),(331,16643432489),(332,418867204697006109),(334,68727060521005),(335,1747465382480486459),(336,34156213156237182746763305),(338,1121528813467279513),(340,68727060471853),(342,32946032777861764011687964),(344,112163139592379),(345,1121517267789979801),(347,102816485318825),(348,562999986905235482),(354,139101912670389),(355,136905372541081),(356,1135019818925662394),(357,837769047097696402),(370,113812272791734),(371,1121514519010992287),(376,58034637956453462977249336),(377,623989487468014358431043616852),(379,490928097269751840),(388,7969898769482647937177),(395,51682885541955),(397,131953476304955),(399,126457260343401),(400,29319919527919615060910130),(402,1049465171914481850),(408,29319919491880921162154012),(414,12886392895),(415,873797844854800530),(416,127558852796623),(418,136905372737752),(419,1076486768202145989),(420,3837386691424822042632),(422,8560329694428586860680),(423,65965170610928121862083263490460934182),(425,1153058409308422345),(432,557140120994469054656531415198),(440,61662338058802992224895112),(446,819742003801809045),(447,69521462848593782441025686),(449,105565196886108),(451,5111761502069060661093213288595540),(454,5132043906534666958236689596956825),(456,959372836052836505),(461,574473698879455158262861996185),(466,817073675336435017756311044138),(467,8781650092016235233475),(470,7933005284634569138334),(479,1080966177231274096),(481,594281949577759692083699589335),(486,990912328102305951),(491,9445818464106941358256),(497,140754200207513),(499,3136216737648679919641),(500,131953879056552),(504,127558852665547),(505,122609439637699),(512,67103352950425747769720981),(513,109959283408937),(514,563003286044123209),(518,1085496718383702182),(529,594281344819634416248291901576),(534,58829576888370),(539,218259165700130),(540,1004422027338637506),(548,8855392020768249675860),(551,72846082666531905810735257),(563,495453140528324675),(564,60755643640043326384799891),(565,810731503931039785),(576,1085494518890553545),(598,508965588677615657),(602,106115020071065),(603,1139534415280119956),(604,562984042241630250),(605,9445602263833278390421),(606,72544183216943293602111571),(610,16118796220724116760330877825863352345),(616,508960090045980749),(620,136902687924377),(621,77380440014867645851983925),(622,1342132618984276011),(627,1139531116745236676),(632,139103322218668),(635,139103053717676),(642,860289795624386711),(647,68727060734029),(648,139104932864201),(649,927844339857825950),(651,4169450608248899510313),(656,123160269373654),(657,41210956487186993291531205094705529025),(662,8154433744421065490568),(669,563003285574426644),(670,968387181864534169),(671,594279229125663114352330514581),(678,5192853998656006578541635566764181),(680,873798943896707223),(682,1053968770869780564),(687,9187518980837935972488),(689,64685353633661107911245888),(692,1008926177526521949),(693,3800470672084522426409),(694,105565331554326),(695,105564391546937),(697,569517102687011803016435777592),(706,8121098343),(709,109959283810407),(712,136355549610089),(713,136355549347945),(726,12215287859),(727,123157786034344),(729,9298280541413258756288),(733,990910129816936596),(734,562999986905112629),(736,8560329699376322068646),(737,102816619552937),(743,1139534415615500477),(751,132507057873052),(752,139104127639708),(753,16107036775),(756,138554573168874),(757,72846562326919315621159088),(759,138554371817629),(761,1080990367829262441),(762,508966138702266416),(764,136903493492905),(765,131957100691567),(766,213862461562910),(768,468430992672677961),(771,113261979877526),(776,127006345191587),(777,391848905400533017),(781,4612194985665601798192),(782,141303956119676),(784,72846599242925462586622112),(787,756688308402659385),(790,77682376317371318111879304),(791,76171219015830337924849850),(793,103366241099939),(794,75264266383184387798270056),(803,6678284358518523469906),(812,106663836426386),(818,127558852665510),(840,9335137998564702781628),(848,113262516879511),(850,213859441066002),(851,414377900465627161),(852,1135030266031145053),(853,216059135492124),(854,218257487577106),(855,220456510832658),(856,222655534088210),(857,220457182003228),(858,3252489),(859,616561847343023076919356063913),(860,213310356422684),(861,14757683507487614107671),(862,217708402933788),(863,7416460411876467253401),(864,222656205258780),(865,3186987),(866,94569275646117),(867,1013423178809458849),(868,123159329726664),(869,3252501),(871,864790092891037781),(873,4612122903329330503705),(874,3186971),(875,4169256928722958065705),(878,864791195288395835),(882,136904701452441),(883,1346600480524247074),(885,9335137974922853712041),(886,136904701550793),(887,1008921229187940551),(888,2761029),(889,3252549),(891,53881573171253),(894,436899197338689561),(895,32439351566358),(896,99517077930132),(897,117110136438931),(898,77379554481080115716661397),(901,113262651170966),(902,1121528812796190873),(903,118210252169363),(904,65289410719595254026281108),(908,5111721877711196084341933938491412),(918,117110606307481),(932,215509514051643),(935,131956093198396),(944,1008911882130981016),(949,990912328102043799),(953,71334740911058234872725699),(954,5719862355572906663225815178903570),(958,122610245099694),(961,8486358058452586397858),(964,1013430876733087897),(966,8892344075503443386521),(967,9298167936026860560442),(984,1080973873006846055),(987,508963937866604585),(991,8634031051746929598548),(994,7084306412612870471737),(999,9445818463006825767088),(1003,102265051635863),(1005,9298194960917522522197),(1013,9150593986731289845845),(1020,594281949503896141943093723184),(1022,819706815067078681),(1024,140754200305817),(1025,1035946124077498515),(1026,68725181423645),(1027,131956831363177),(1028,136355549855849),(1029,972894630655205529),(1031,972895730301067417),(1032,1013430876867567764),(1033,2877989338365145890834),(1034,1040451924338966723),(1035,1040455223880638665),(1036,68726725025845),(1037,1008928924963709084),(1038,2878034374362090684444),(1039,968384434092302489),(1040,118761551593629),(1041,999917878961954975),(1042,81919790981202),(1043,131405465510046),(1044,132507192058014),(1045,1044962120968954014),(1046,1121518367436087446),(1047,112163139592373),(1048,4868367632043137927903439725592774),(1049,88517196365916),(1050,968391031363518614),(1051,136905372795073),(1052,1040449725718405270),(1053,139104932921537),(1054,68725987041340),(1055,118761684787223),(1056,139104932790465),(1057,139101912703165),(1058,8892375584755768672392),(1059,9445818439364976648352),(1060,986406529182982294),(1061,140754200223957),(1062,136904768676053),(1063,1121523865665339585),(1064,1040453574143271062),(1065,990910679572979865),(1066,140754200354985),(1067,990910679573176515),(1068,68725651284027),(1069,9445818439365110866080),(1070,136903694819497),(1071,990910679573176521),(1072,58830784872486),(1073,136905372737737),(1074,139104396091548),(1075,1013430327178879126),(1076,1121528813870391512),(1077,113262516822174),(1079,918840439003750556),(1080,106115422937238),(1081,77380587593332631518388400),(1082,1004408282839204007),(1083,1035941177416278213),(1084,4169401061504159588377),(1085,562984042241630234),(1086,8892199942722308874400),(1087,106115422920868),(1088,4058752127208774099017),(1089,463924093772251209),(1090,12281241623),(1091,1085495069049020623),(1093,918837690224681116),(1094,7527140876318724554900),(1095,8120705079),(1096,9445818439365111021737),(1097,968391031161823382),(1098,8781695141206379839646),(1099,139101174407316),(1100,8892344059559652171935),(1102,2693476858882863341588),(1103,77380144830941916288123055),(1104,131954818482281),(1105,121510263562434),(1106,136903761068118),(1107,968387181864665239),(1108,1067481769648562348),(1109,9335065933273479258269),(1110,8892375605648972603550),(1111,8560329682332281020552),(1113,77380144857966264442429647),(1114,68725651284021),(1115,463922444504809545),(1116,414379000178581529),(1117,8120606745),(1118,544971292999589924),(1119,9445746381770938777753),(1120,112163609436357),(1121,292764765796057126),(1122,53881573171255),(1123,139104932995304),(1124,139104932995303),(1125,963806058345062425),(1126,213860850753570),(1127,66527433138201),(1128,123159530414140),(1129,4169459615997977436233),(1130,58830852251718),(1131,8892344059559652171936),(1132,50583374045204),(1133,50583374045252),(1134,4169459615997977174057),(1135,423386199232012313),(1136,66525352886313),(1137,436900847075991577),(1138,12684599388),(1139,8120705049),(1140,7969961814378463568008),(1141,508960090515800137),(1142,136904768676041),(1143,140754200223897),(1144,968391031162069145),(1145,105565600006207),(1146,508965588745117766),(1147,7969952806079697199240),(1148,68725651234869),(1149,423388398590812185),(1150,927842140230459543),(1151,1071984270166532259),(1152,117110606307475),(1153,1040453574143418569),(1154,136905372664001),(1155,1121528813870317761),(1156,819738701374087250),(1157,270248416993779748),(1158,128656686538949),(1159,1121517267924459668),(1160,102266796671027),(1161,76170148920002286040866968),(1162,1044962120969011358),(1163,140754200436905),(1164,623979815102181679475158564902),(1165,72846082585455016682102953),(1166,104465886863513),(1167,106115154305177),(1168,4464404833902310891568),(1169,1121520016971964612),(1170,1004408282839204014),(1171,495453140528185395),(1172,391858252256043033),(1173,8121016393),(1174,131957302050973),(1175,1040435979809480854),(1176,127006345191593),(1177,981901272838471763),(1178,633898146159757122523148566680),(1179,12684599404),(1180,123156108107928),(1181,1044928031409709095),(1183,1035945576267235401),(1184,68726725288027),(1186,423386197420040217),(1187,8523206504556082290853),(1188,391843407708078105),(1189,68727060914236),(1190,51683154124870),(1191,6107619398),(1192,2072666),(1193,72846340934452039373889689),(1194,68725986730013),(1195,132507192090782),(1196,77380144799411771899748512),(1197,9445818463007429746864),(1198,9445818460807802511536),(1199,9445602263833278390425),(1200,9445746381770938777757),(1201,1035945576268103774),(1203,7969898756287098986646),(1204,436884901942698009),(1205,66527433236505),(1206,8043600154838470156311),(1207,16711876713),(1208,131957099831405),(1209,819747501359243321),(1210,65289853509024612403929224),(1211,65289853509026811628535944),(1212,1004420374849577106),(1213,616558824954601489610138919048),(1214,1085498367583789254),(1215,819747501359702073),(1216,423386198426705945),(1217,117110941851805),(1218,70126220865768382243831944),(1219,4611978786491987329072),(1220,4611978784842518552624),(1221,8560293671679284551816),(1222,3800308534800416170025),(1223,123159933796447),(1224,562984042241605677),(1225,12886425663),(1226,864790095776915513),(1227,98967321780281),(1228,968391031027835033),(1229,140754200436967),(1230,98966449619093),(1231,423386199433338905),(1232,463922444504834121),(1233,4612194985665399988265),(1234,8265096208206829166646),(1235,1071983718196240559),(1236,1121518367436087494),(1237,83419239239165634297397269),(1238,75264192465593805678387366),(1239,139104932864216),(1240,118210252169369),(1241,4169256928723025199145),(1242,1080990369439408224),(1243,990910129817288857),(1244,53882177216562),(1245,58829979541554),(1246,999917878961954969),(1247,999917329071923353),(1248,29319144643054283937488918),(1249,14630527071),(1250,109962438058089),(1251,1153058409375523029),(1252,968380585264734377),(1253,72541157423977005262118936),(1254,1085496718383702214),(1255,213860716535842),(1256,544967994061987881),(1257,1794172),(1258,3209999211993493815321),(1259,9445737374571684036767),(1260,105565196853305),(1261,382838407678042141),(1262,6198790603742216781847),(1263,51682885672982),(1264,58829375561778),(1265,140754199715926),(1266,16108044399),(1267,1153058409308414153),(1268,1040449724778561682),(1270,8523364145387386757278),(1271,1040449724912705686),(1273,113262651236535),(1275,53332153114646),(1276,1085498367583903945),(1277,1080990366486618164),(1278,8523364145388058042551),(1279,92367097372725),(1280,50583239565331),(1281,67707815756635976940814472),(1282,128106796474565),(1283,508965588677877833),(1284,51682885197843),(1285,68725584338964),(1286,9187446923243293974664),(1287,4132561623149539852316),(1288,75264229467180991491211424),(1289,1121515618521759768),(1290,67707778863150578502148247),(1291,120960574849045),(1292,8855491125252242129094),(1293,15435964527),(1294,100065759666233),(1295,51682885574723),(1296,463922444504735766),(1297,123157383282747),(1298,13624737989),(1299,990910679573160136),(1300,3578961118363514118169),(1301,968380584794800279),(1302,9445818460807668277424),(1303,68725986779165),(1304,136905372786904),(1305,4058752127208505663561),(1306,136904298913985),(1307,1013431976378949785),(1308,8892375584755768656008),(1309,123710025162926),(1310,869295345141883030),(1311,140754200305877),(1312,524944611811520584873264242713),(1313,136904298799297),(1314,136904298922177),(1315,4169401060405856100425),(1316,968384434159337630),(1317,1121528812863561921),(1318,136904701575337),(1319,846776241922678866),(1320,68725584339004),(1321,6107619350),(1323,463924094040727625),(1324,1085498367583641769),(1325,92365486776373),(1326,117658147291287),(1327,136904298897601),(1328,70125113998060368868745369),(1329,1121528813467541697),(1330,1153058409308496073),(1331,1040437629345521833),(1332,53332488675408),(1333,100067638714472),(1334,1008927823371681944),(1335,136905372803144),(1336,1139516820744839325),(1337,851282594758877330),(1338,130305551278274),(1339,4665484103397357041798155862425641),(1340,72846082657525255842046112),(1342,1058473471284469929),(1343,132506654728361),(1344,954852741670437013),(1345,1121517267924459716),(1346,8855513644347206090934),(1347,112162871140533),(1348,954870333856481429),(1349,1035928530884771990),(1350,77380144857966264442167465),(1351,127558852591655),(1352,954862637811957911),(1353,1135039063197655188),(1354,68726725025851),(1355,1139543211641413805),(1356,68725181521949),(1357,463920795237367881),(1358,56630956449865),(1359,569516498150301508058641399960),(1360,1121528813870293145),(1361,94569275629715),(1362,6641512449416618197030),(1363,878300893853974677),(1364,954862638013374616),(1365,7859218298442515480729),(1366,954862087989067925),(1367,104465886945443),(1368,990909029500002452),(1369,1121528813937426625),(1370,68726724976693),(1371,117110136406169),(1372,1139547610426122409),(1373,136905372737749),(1374,69521056871586679282237592),(1375,810737553594581141),(1376,118209782268057),(1377,68725987041360),(1378,12147204117),(1379,8560262141533687939208),(1380,1139534415213011092),(1382,8892235963821471350937),(1383,8560194570494699405465),(1384,1044962119962255526),(1385,136903627710633),(1388,104465886994601),(1389,999917878961758361),(1391,7969961822627082551445),(1392,127006345191599),(1393,990909029500231833),(1394,1004412131129745566),(1395,1121520017173307590),(1396,8560329681232299581576),(1397,32439284318230),(1398,9445818439364976681120),(1399,77380144848943669944123561),(1400,72846562344937564031951017),(1401,999917329072120009),(1402,122609372487854),(1403,16040845503),(1404,68726725238869),(1405,9298167937128117018710),(1406,963877533245440151),(1407,123709890928812),(1408,954871434978828435),(1409,1121516718034165913),(1410,9298154414233064259749),(1411,7859231815839272689813),(1412,959366237238042777),(1413,846776247359185044),(1414,121510733455532),(1415,126455112474729),(1416,9445854494003337429145),(1417,959378882359926933),(1418,1053968768857079912),(1419,4612231007314452848705),(1420,127005875314838),(1421,1080995317913739438),(1422,1013427025690697876),(1423,8781695141206379913374),(1424,7822234731155253559442),(1425,136905372475561),(1426,995412076083191954),(1427,103912238227547),(1428,161083554103324),(1429,76473450412166856815542425),(1430,127558852468905),(1431,132506654793897),(1432,1071983719337189542),(1433,855784545655709849),(1434,83571004735541),(1435,1157548814259364036),(1436,1013431976378704022),(1437,105561236906039),(1438,9335020892327054221465),(1439,990910129817165977),(1440,7933059328929609195673),(1442,8892371081156141301896),(1443,9445602261084499468448),(1444,9445746394416463519904),(1445,12148023453),(1446,3136216737648679878681),(1447,123159530414173),(1448,15033163863),(1449,2031720),(1450,15034138719),(1451,15705358435),(1452,128658296340518),(1453,8855473093253559672903),(1454,986407080079843481),(1455,873797844385079445),(1456,1135030265761988703),(1457,1080992568866160840),(1458,15705358447),(1459,819747501359702120),(1460,968380583385440407),(1461,481942341646213193),(1462,1053968771004825704),(1463,2031849),(1464,1008922877649961085),(1465,1080995317913600191),(1466,1135039063198007508),(1467,873797844787806359),(1468,102265185853589),(1469,112163139526820),(1470,972882533544042632),(1471,65289816489409283917758600),(1472,77379554490089513994952861),(1473,72544183289049822015160372),(1474,77380144848943670346997936),(1475,9335137999663073337517),(1476,72846562344933714600403120),(1477,1135039063197696180),(1478,105564391481393),(1479,1139547609352380569),(1480,138554573144173),(1481,106115154436265),(1482,8265006128519512563771),(1483,8265006138416191176829),(1484,105565196886077),(1485,1135030265628328122),(1486,105565599539308),(1487,8080633278769701126292),(1488,815246651719729315),(1489,8855301915236033724475),(1490,959373385405841557),(1491,100067638714425),(1492,7121298999746791547040),(1493,7010609525357037322408),(1494,8117540287062723698850),(1495,106663500767381),(1496,562982392571445274),(1497,98964167204921),(1498,72846082657525255842046111),(1499,138553499222109),(1500,1908857),(1501,103366241132713),(1502,810731500172943415),(1503,1076488967493869762),(1504,136904298733721),(1505,1071984270166843587),(1506,106663500800151),(1507,8892344068356080902325),(1508,102266661781586),(1509,8707912662465063354581),(1510,1008911881795281054),(1511,878301993499820183),(1512,140754200305879),(1513,1044962120767660190),(1514,136904768675993),(1515,441400597942853685),(1516,3800421132487614603289),(1517,136905372795105),(1519,1153058409375604951),(1520,1121523865665151129),(1521,136904768757953),(1522,77682044068788768980893832),(1523,14351972229807048187922),(1524,1080994218401947820),(1525,1121528811856863385),(1526,1008922873152626741),(1527,963875885857292440),(1528,7084234318181099282482),(1529,6198790591647723200536),(1530,1071984270166810819),(1531,83569393803297),(1533,100063678767145),(1534,72846562326909967893078152),(1535,8892375578158967365768),(1536,1040442578087477443),(1537,10201538613),(1538,72846562344937562824057008),(1539,126455112474680),(1540,126457259958377),(1541,105565331071033),(1542,7379382229958327279649),(1543,1783494179231195164),(1544,1794106),(1545,6198614976004690346049),(1546,8560113508450185797768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61604485a314c1 0x341ac83330731 0x9041c6889700c2 0x542d18ae90612) (w 0x1afc0c280250112 0x2242d1834c8483 0x1afc0c28025002a 0x542d18ae9001a)) (q (w 0x18345ba43338112 0xc2424d8241092a 0xccc03084690066 0x5404485a302ea) (w 0xccc0308469112a 0x22400a85a302ea 0x18241ed863c8483 0x1962184c419130a))) (q (q (w 0x2e4030816d06b2 0x2b3c18480330242 0x941208215168a 0x168c0ba8ae9030a) (w 0x5402486bf0112 0x2d144a38ace8093 0x22600a8049042a 0x5b61cc862b12f9)) (q (w 0x5b42bb838517f9 0x125405c80771602 0x2ea418a8b7d021a 0x484044801f03aa) (w 0x8545a28acf0066 0x1de00a81750092 0x6840cf820f02bd 0x5b61f883b48113)))) (q (q (q (w 0x116a0c2c5a11659 0x1bc34382c50672 0xa8c118420f8e5a 0x17642ae864a8483) (w 0x156c2ec421f843e 0xcce1c5801a8613 0x1eec3ec84c30fc5 0xe163f587c2869b)) (q (w 0xe2e00581430b81 0xe362d3868b138d 0x115400484f50675 0x26a21dac37d012e) (w 0x10be017810f10ee 0x20b2234c47d076a 0x2d621bfc47d06fe 0x57c0cd81630cce))) (q (q (w 0x7c19d82190016 0x24c00c80730042 0x86434084548433 0x1a3c1c685250062) (w 0x25442585830d1a 0x19a42d0837f08d2 0x243a10cc47d0b56 0x281401084f500e6)) (q (w 0x11a404982191352 0x1ce2d585a106fe 0xc4557866b05d1 0x8661918877001a) (w 0x149455780311249 0xcdc066866b001a 0xb14445438d87b6 0x1a344878071071a))))) (q (q (q (q (w 0x24c04a821908de 0x1a3c2d585a106fe 0x2eea049c47d1096 0x1cc04984f70d0e) (w 0x212c2d5837f08d2 0x1a0454140738b42 0x1ce42580730127 0x24e0118a050125)) (q (w 0x11cc10cc0790ad9 0x24e347847d0126 0x13dc541821906fd 0x952049c68f0126) (w 0x149450682e7032a 0xfdc41084e71036 0x2444df88f106fe 0x16840398b3d0126))) (q (q (w 0x1a34347847d0b56 0x43c1be40739096 0x866217837c8127 0x11cc237810f0769) (w 0x1ce039884c84ab 0x19f41dd80d50559 0x40409840d58cf2 0xbc1be40eb81d6)) (q (w 0x1982080c37f10ee 0x120c238438d8b4e 0x1a5c5ef43b58a36 0x7ae0f5889e8777) (w 0x1c843e488e30f29 0x11a604d8932885f 0x1ed2273ca0b0fed 0x2f6a04dc4690136)))) (q (q (q (w 0x23245cd44698b32 0x13f62348599106e 0x1dba2b6c4690fc5 0x26c4c787c911be) (w 0x17fe23484fd0ce2 0x2742ff88e30ac5 0x1aa42cc8837131e 0x13f4338866b08d2)) (q (w 0x1f6427387ba8ac7 0x1e408a80b9009a 0x1b9400d84610a62 0x1c9c23486a90136) (w 0x11a44c7866b0ac6 0x1f8c3e584fd0ce2 0x290438f44fd88d2 0x2f543c787f709a6))) (q (q (w 0x19c42b6846909fa 0x1fda2b1c599106e 0x20dc338856303ce 0x140c29845638b32) (w 0x1e8c3f085ff8236 0x7fc39f46818e62 0x140c284850b0d72 0x14d417a83c105ee)) (q (w 0x46c54c86790a62 0x1aa43b887bb05a6 0x16645ea897308d2 0x1e6c2cc8bd50e4e) (w 0x1aa43408599106e 0x11a441b856d0ac6 0x7fe2cc84fd17aa 0x11a40ff86690699)))))) (q (q (q (q (q (w 0x2194038823a83ff 0x13f600585c085ef 0x98c007807f0159 0x1de43ea87b30236) (w 0x1cc43a587ed0f46 0x14264a28612815b 0x8940408a090085 0x1b2c35688cd00be)) (q (w 0x80c50f86bd0d72 0x1424389871d02ca 0x8a43e582d30a0e 0x124c23e84970876) (w 0x1d92021c4d509ae 0x1c5c3b686d30ce2 0x125c4b980430e6a 0x1bfc3bd4043898e))) (q (q (w 0x1e5c133807f0ce2 0x1c6c3b387370f2a 0x131c23e84970086 0x11f424980ad0fc6) (w 0x11a40ff88c9092e 0x10e5188599106e 0x58c1a1862d0af9 0x141c03f8aeb1302)) (q (w 0x17e38d87950ef6 0x1e040b2c5070a11 0x6402f87271196 0x166448b88370bf2) (w 0x1cc45b088de83ff 0x2bec17984d30852 0x10c46487e303fe 0x7fe2cc883708d2)))) (q (q (q (w 0x1f1a101cb610a11 0x8963ea84c70ce2 0x1cc426386710e45 0x131c338879685e7) (w 0x89417981650f46 0x11a446487e303fe 0x7fe3b88599106e 0x2d3a112c9a50ef1)) (q (w 0x19840ff849708d2 0x7fe46487f70b32 0x1e8c48c893b05e9 0x1fb43d182630236) (w 0x2f5424380190e62 0x1e3c110883711e6 0x11f411286a90ce2 0x23242cc866103fe))) (q (q (w 0x11f45a784690086 0x11a42cc866103fe 0x1c040228b208087 0x23242348bb683ff) (w 0xbce2cc8b2c844b 0x2f0c00642f58086 0x181c129860902fa 0x198423e8aa10132)) (q (w 0x89417a87030b32 0x2a439f44d58086 0x1c92284c7230f2e 0x2a63cc87410152) (w 0x142405484c70e31 0x5f403c8701009a 0x8e2054c24f04a2 0x171c0a281b5039e))))) (q (q (q (q (w 0x273430185df064e 0x3438080710ce6 0x2a456882e302fa 0x2a844648469106e) (w 0x1c0c26a85990dda 0x2a6021822505ea 0x5760ae83cd04a1 0x1fb43d180af0f65)) (q (w 0x2be5cb87310e96 0x574057890d142d 0xbc05486710cda 0x11f417a870309aa) (w 0x23241128aa10dda 0x20dc26080430cc2 0x2ba021c4690b32 0x28945cf804d0ce2))) (q (q (w 0x232423488370dda 0x2e7a054caa10b32 0xb40c0815d0896 0x12fa057c70308fa) (w 0x2e7c22586710596 0xd8c05785270e06 0x2c2bc857b0646 0x112c25f40af88fa)) (q (w 0xbc11e867114e6 0x196421c83690472 0x1bb4057857b0af2 0x8e2057c70308fa) (w 0x5f41c580ad11ca 0x11f4381800d0b82 0x5745f740ad8dda 0x11f4380844b0ce2)))) (q (q (q (w 0x80c3bc415d8e06 0x57401941818f46 0x182430580ad0016 0x11a441b80a9015e) (w 0x2a842cc88c90086 0x2fdc29840a99462 0x11f4054898f015b 0x11a40218a311542)) (q (w 0x1f8c2cc88370f36 0x2be17980a988d2 0x1d9c02f82810559 0x19e406c83c117ee) (w 0x8a4298852f0cfa 0x2bc37680190152 0x28c432e8aa108fa 0x17e2cc88370086))) (q (q (w 0x10bc02f81810e61 0x23240218469106e 0x28c423e8aa10b32 0x19c43c0405f815e) (w 0x2d84283879510b2 0x11a441b805f131e 0x28c423e88c90086 0x17e23487e30b32)) (q (w 0x5f4054cad1049d 0x13446c87ba815f 0x17c33e82910476 0x17e46487f70086) (w 0x2f540aec0ad0f35 0x1f2c2cc88370086 0x15b202fc56d00be 0x17e02f86711386))))))) (q (q (q (q (q (q (w 0x17c3c2804310b1 0x1fdc2cc88370f36 0xf6427d40439192 0x2c0c4cc885300bf) (w 0x22da0c0c49702d6 0x161c44085070c8a 0x87c35241cf8bee 0x80e21f83c51402)) (q (w 0xe432585b90571 0x1764101805b0076 0x10ac21f83c50656 0xe001832e8077) (w 0x8b410183090c95 0x1c2401d800300b6 0x1acc00e86d10dea 0x72406e83c50d72))) (q (q (w 0x10ac5288679087e 0x26c40828bcc8007 0x1a3c50a403b941a 0x1bc0c080bd0182) (w 0x23aa02dc47d02d6 0x5f40ff40dd8a06 0x11ca101c24f04a2 0x87e1a08915021e)) (q (w 0x23c04588ad0019 0x205c0fc8a3a844b 0x8b61af85790afe 0xab622b83d9121d) (w 0x197c33085a70d45 0xb2e21989e08573 0x90612c821b0481 0x2112179c4931495)))) (q (q (q (w 0x16a42f542f58b4e 0x16a41ce4309842a 0xccc23a4327883a 0xec5608091032a) (w 0x14d20cacbd50916 0x262c211432b8236 0xd7c2cf89030717 0x21e43d643c188fa)) (q (w 0xf6639487fb0fca 0x1f2a211c3db08a1 0x1efc3e044339212 0x11d65f887ba8873) (w 0x10ac54d44d58526 0x19e42dc84b089f7 0x4ca284c4c70c8a 0x26f404888e9020e))) (q (q (w 0x124425b4107802a 0x1c140e0413380de 0x126c00a83268383 0x23c45689e8864f) (w 0x221c23784710116 0xce403880248117 0x25f225bc45108aa 0x132c3ef450b86ba)) (q (w 0x167420645638f86 0x126c4b3456d82ee 0x6d4206457f8256 0x18f41e5866f0b8e) (w 0x6d630180230bba 0x76c0ec83db08b1 0x143447d41db8476 0x1cbc3ef87770fa6))))) (q (q (q (q (w 0x10364c1886e8797 0x16e602188990951 0xf2c2e0c5910c9d 0x17a459685dd8cda) (w 0x5d41b180330b72 0x55419489e90032 0x114411d80690472 0x1cb41e88c0107ba)) (q (w 0x11922f5c40d07b6 0x263c3e5894d12da 0x17ac2478b2d0cda 0x5d401985b90bd2) (w 0x641a1836313d2 0xf44600832908a2 0x1cb420683db07ba 0x8e40aa823b00d2))) (q (q (w 0xf2e32783ca8b73 0xb7c1e545eb9726 0x17ac01981250616 0x65c2f484a90cda) (w 0x27a42c1859d0b42 0xca42dc845106c6 0x1a40aa800d1802 0xf4411d82390e5a)) (q (w 0xf2e20683db07ba 0x19722dcc9f31261 0x17a22f5c5a117ca 0x167451c45dd8bba) (w 0x642dc85eb0bba 0xd8c4f4806f046e 0x34600832903b6 0xf2c20683db07a2)))) (q (q (q (w 0x1a6034845883b7 0xf2e2ce82150339 0x5241e585c50bd1 0x1a40ed817102aa) (w 0x76e20683db07ba 0x19a43e5894f0fb1 0x3419489e90686 0x76c15f823902aa)) (q (w 0xf6c1e883dd00d2 0x28743294069881a 0x16e655c8b6e83b7 0x1d44968b4b108d) (w 0x1a415f86670476 0x2a142bd45c58cfe 0x177618a830f031e 0x17ae08282e51055))) (q (q (w 0x182e2bd86650c29 0x17ac1868209031e 0x19ac2dc82098bba 0x1142f088651632) (w 0x171444b823900ca 0x822022c2bf0cfe 0x19604382bf0cd6 0xe143e988d90f85)) (q (w 0x19a419489e90c9e 0x17b45f488bf07b6 0x75c0aa8197001a 0x225c11c804d00c2) (w 0x1942c18045057e 0xc52030c0691572 0x8e40588ad1032e 0x5dc58c8931112e)))))) (q (q (q (q (q (w 0x19fc02282bf00c2 0x211c0768b2a80c3 0xafc10a869310ca 0x194333806080cb) (w 0x132c3ec4045808a 0x1964e187e280c3 0x11ba076c1d702b5 0x2e3430f4197843e)) (q (w 0x1c4277845483af 0x6c4543828e8413 0x155c4dc41b18046 0xe1634e8b80843f) (w 0x1e0a2dccb4b025d 0x1716545802d021a 0x1ef445c866b0fb5 0x140c3f145dd81ca))) (q (q (w 0xcae205832a8bc3 0x1fcc2f5c8eb0f55 0x1fbc50387f08bdb 0x169c33387f30f56) (w 0x26b42be462d8b42 0x564174822f03f6 0x24c40bb8a91021a 0x10c37285ab1632)) (q (w 0xbc01882e88cb3 0x1b407984548ccb 0x19fe030867c81e7 0x2002340c4990d45) (w 0x21d40ca469f8d1a 0x1a8a0cac9b11582 0x1ab6330865f0b4a 0xc5235fc5a117a9)))) (q (q (q (w 0xfec29346d38c62 0xa862ca82a08a4f 0x219431884bb0475 0x238c3d044bb857e) (w 0x1b8660687908b2b 0x14b21c5c38b08dd 0x14044d0452d80d6 0x1bd628387568dc7)) (q (w 0xafc381c6950d11 0x1c261688a288e0b 0x1c12348c4ed0d21 0x12d4109886509e2) (w 0x4ac34982bf062a 0x1c661068b46896b 0x1cbe34482f90f9d 0xb0627882c115d9))) (q (q (w 0xc5239ac02d1269 0x186a3b2c12b0d3a 0x1fcc10387f113ca 0x264c4c3461b8f36) (w 0x9e4103866f0f0a 0x1c9c3f9861b0f36 0x186c4d787f68c37 0x23122dac5b51142)) (q (w 0x15563bf87690aaa 0x1ca20f1c1e30fb1 0x117445245dd8bba 0xbc01686168c37) (w 0x1f6421587ba8edb 0x1dde21887d88edf 0x1e12219c7cb0866 0x5a412182d50cd6))))) (q (q (q (q (w 0x1fbc2d3874304b6 0x16b43b888c70b32 0x11f4482425b8eba 0x43c1be84568ef7) (w 0x956237847304aa 0x1dfe33487770f95 0x1dfc23e868b0cbd 0x7c27c8a968eff)) (q (w 0x46c0c647818046 0x19a43bf876e831b 0x135610e84d48eff 0x1f2c28688b70fdd) (w 0x1f6446385990efe 0x13543c247838cd2 0x23bc3ae879b0cd6 0x135621d868b0f06))) (q (q (w 0x2af4452814b0319 0x1d0c39382790cbe 0x1b743c2418d88ba 0x78c49f46dd8fde) (w 0x1c9c007818d0f07 0x169c3a185990b06 0x6363458669118e 0x23bc3f188830f95)) (q (w 0x1fbc36e818d1002 0x16642d3868b0f36 0x1354335877f118e 0x231c2d287ab0876) (w 0x135653788c6831b 0x60a36ec5430581 0x2640fc878b800e 0x4945c48251049e)))) (q (q (q (w 0x25e2181c30305f6 0x1e2e128824f0f16 0x1e2c16f872f0a51 0x106c18187191422) (w 0x16642d386891086 0x120c34f8669118e 0x1a2c0c6865f0dba 0x1a0c31889608607)) (q (w 0x231c345830310ca 0x1a0c3694303831a 0x18c65ab8bc88a53 0x19ac3bf8599112e) (w 0x1a0e0c688c70cce 0x2a2c1fe800b06d9 0x169c5c780b30a42 0x19a446385a50b32))) (q (q (w 0xc0c0c6868b0cbe 0x128c40180748167 0x3c427c83cf0166 0x18dc31480330d06) (w 0x1a24187831505be 0x19a42d285990b4e 0x1c64181865f0876 0x1a2c463818d0a52)) (q (w 0x16643bf86308167 0xafc078c66b0cce 0x2ce0c688c70166 0x1d2078c0f1118d) (w 0x8e45a580b71546 0x2cc07882bf112e 0x1a2c32f83030f02 0x10ec33488c70b4e)))))))) (q (q (q (q (q (q (q (w 0x130441240b3831a 0xafc25d86890476 0x231c0c6877f0d16 0x3c4059825a81e3) (w 0x1f2a059c84b0f76 0x1fbc3bf84d51536 0x19a43ec88c70b32 0x1d5a059c68b0166)) (q (w 0x9743a840f1916e 0x9e4399418d977a 0x9bc39b425b8ea2 0x1c5212dc25b04e6) (w 0x96e12d871b17e6 0x1c9a12ec5b50e85 0x1a6c3f143038d4e 0x2efc0168bd286db))) (q (q (w 0x15e225dc3f50c2a 0x2fd40b644d586ca 0x414536416d8976 0x1fda25dc315061a) (w 0x19a45ba44f98cf6 0x16d607280430a53 0x12fc1f883691431 0x150434d84831226)) (q (w 0x242da85390932 0x197402186710cd2 0xda60728a4d0b42 0x12fa1f8c3ab02d9) (w 0x2ba400683f11226 0x12642a0869b0032 0x10c33886690a72 0x39452685a10cba)))) (q (q (q (w 0x10c3348a928a73 0xcfa2a0c04701ca 0x5b41f8802100ea 0x1d607280430b42) (w 0x150425f8b251525 0x1d433480e50086 0x2ba4006407586d2 0x2864251838906b2)) (q (w 0x14e403a83410786 0x16840218a4d06d2 0x2154072407581ca 0xcfe260867882db) (w 0x5b60b6869b0a51 0x2e443388b9d0fed 0x21a20b6c16d0cd2 0x39433887610932))) (q (q (w 0x69a1b4c07502da 0x24443cd87270546 0x1c7c3098768834f 0x1fdc0d387930f6a) (w 0x57a0d3c75d1222 0x157c45784fd03a2 0xda400c81a702ee 0x3942d086710cd2)) (q (w 0xeec3b041a780ea 0x1d40d3816d0b42 0x5b4591867101ca 0x16845f08b7480eb) (w 0x19a403a8b2301ca 0x5b41528b9a834f 0x69c03a86710cd2 0x5b624b8a4c80eb))))) (q (q (q (q (w 0x1c543ab81650eb5 0x69e121821b0ea2 0x91a169c2d30ea1 0x2a9438d879500fe) (w 0x123c0d382d30436 0x57a0d3c77108fa 0x6840cf84fd0422 0x1d34137876682bf)) (q (w 0x5dc0d3818d0e2e 0x293403a816d02c6 0x21540af86a2831b 0x11f4334818d0b42) (w 0x29342498019091e 0x2220afc07502da 0x25243b8418d89fa 0x11f43ae87270f96))) (q (q (w 0x640af818d02c6 0x293423e849302da 0x6340bb85a100ea 0x6423e85a102be) (w 0x1d40b68a4d0926 0x182c0c7823882bf 0x10943b9418d860a 0x1c42268025102a)) (q (w 0x564006823b161a 0xa4427c418f9202 0x5d40c681a3031e 0x2ba45c885e90d46) (w 0x640af80430cba 0x5b45268493091e 0x57e03a86690b42 0x2d8a0bac5f90f55)))) (q (q (q (w 0x57c42686610926 0x234c3fd418d80ea 0x2d5c2fd87ab1102 0xcfc541418f9722) (w 0x2e444e9818f0f96 0x33433489230fc6 0x17a40c685830b56 0x57e0af80750cd2)) (q (w 0x196a0c6c47d0719 0x123c0af85a70d2e 0x124c356418f80ea 0x8460378a02834f) (w 0x57a123c15f0b61 0x11b449742d38cda 0xaf4185430593d2 0x26f4088853c857b))) (q (q (w 0xda6245880f06ce 0x203c1b4870f0609 0x212182c48b137a 0x21645a82410982) (w 0x214c02d854711ed 0x1b409843698916 0x94405f80bd16fa 0x2fc1998bd4817f)) (q (w 0x23ba05fc091101e 0xcce00d897b06d2 0x2dfa1b4c16b0049 0x24400d88030076) (w 0x36407085308787 0x3860f6821681b3 0xc3a1f8c6490881 0x1cc2070c31501c2)))))) (q (q (q (q (q (w 0x10963bc87d511be 0x11b639285030e45 0x1f94103c2070e11 0x1e1c3a287290f3a) (w 0x99c3b344a38ff6 0x13e64b9871b0e6e 0x13f646988dd0f21 0x1c74392846d1395)) (q (w 0x14a62c38a3288db 0xe1e3de8439070d 0x25a04cc0070131 0x1c0674097800e) (w 0x2600480ce800f 0x2752006c0350019 0x91c5b740358442 0x91e32685c0819f))) (q (q (w 0x2d221cc50708c9 0x17e432c40b58876 0xf0e18283c28a73 0x11ba078c0f10ebd) (w 0x150621083eb0a32 0x282a083c489020d 0x209c18840038006 0xe1409483fb13ae)) (q (w 0x176c2f388651152 0x10742d483090c86 0x1bc42074547842a 0x8b41c545b5865e) (w 0x217400b859f06be 0x4ac18945c1890e 0xbc1f6854c8bb7 0x125c33044218842)))) (q (q (q (w 0x179e24f88408a9b 0x17ee0b089250f15 0x182e232888510c1 0xf0a30ac4971565) (w 0x124c1a943c38916 0x18a6086809886a7 0x522318c24f04a6 0x2bfc33981570366)) (q (w 0x5f431841b39246 0x4c434682c88c6f 0x23dc0468025060e 0x6c05e81d502d6) (w 0xf8c0378ab70e5a 0x4c6376816d092e 0x21a2183c48f109d 0x293400b4659891e))) (q (q (w 0x279c1af869b0716 0x1a7442d435f890e 0x1a74364438b8256 0x167410a8a8d0c7a) (w 0x11e41b3846e8d07 0x2f1408480088d17 0x2408480068013 0x51c0e6887e800f)) (q (w 0x93c003828f03e2 0xabc0f482db10e2 0x166c20a86388013 0x4a410980248213) (w 0x1a74417830f061a 0x99c5d58770828f 0x2a7a0e6c7430e4e 0x99c39341e994be))))) (q (q (q (q (w 0x1ddc23141f18e86 0x7fa187c34b0c5e 0x55c2dc8a8b14be 0xaec1098b7b062a) (w 0x118e34c80430046 0x26423e80e50ce5 0x56e0ad86c504a6 0x112c2268b8507bd)) (q (w 0x2dec55e82f90826 0x118c0ad8239047a 0xb6c34c899b120a 0x56e16e82df0066) (w 0x11f43c5830f0f95 0x1b1439a82af157a 0x93c48281e9039a 0x17240ad825100f2))) (q (q (w 0x1eac4cd87ef0eba 0x1dc434c865d0b4a 0x1fd45c8827303e2 0x7363a1872704fe) (w 0x8c15d811f08c5 0x2e442e4815b039a 0x9cc3ae827f0fea 0x7c43b887270e86)) (q (w 0x1d0c39382790f36 0x5ac34b8a028047 0x47e037849707c6 0x2d9401d88810f95) (w 0x1fbc5ab8b910d2e 0x1f2c4c788b6839b 0x1dbc0e688ef1002 0xc7c3d5811f01ca)))) (q (q (q (w 0x10c16387ef0036 0x9b43fa87710eba 0x1d0c3cd827b04c2 0x258a08fc0231722) (w 0x3943c141e9931e 0xf8c5f587ab11de 0x1d7413a87f50d32 0x8c08f8b910e86)) (q (w 0x9d43fa86991336 0x1d0c08f8b910eba 0x504004867283e3 0x1a64021880107c6) (w 0x7a607281e88013 0x2419988010086 0x2e445f5869911de 0x260f8811f0046))) (q (q (w 0x193a15dc49b14f1 0x243fa82f9961e 0xf7e17e8238861f 0x104e3d585970c9d) (w 0x1dc4187809113de 0x1d0c00487f504d2 0x14ec3f1444b8046 0x6c25080c1009a)) (q (w 0x3012060c7bb0f96 0x1cb422580c10b36 0x1a7417e830105fe 0x8c48f88290b92) (w 0x7c418789f31722 0x243fa82690ee2 0x30608f87f70e86 0x27cc06081090825))))))) (q (q (q (q (q (q (w 0x9a43b8891f1052 0x8c3a180090fea 0x17245c8811f061e 0xd8c5dc85788183) (w 0x93c019817d0aa2 0x20a4060825115c2 0x9a43b8830f123e 0x47c3a180090fea)) (q (w 0x2072004cb910046 0x1aea011c7f10ba6 0x36423286b30146 0x14c41bb81c905de) (w 0x193c33e84050a5e 0x28e3298b510fc6 0x30600c88af03b5 0x191446681ab0749))) (q (q (w 0x62c1bb802308be 0x287c2fe811d0a66 0x1b6c00e86f90d72 0x1dc200ec5d30d66) (w 0x19240b181770496 0x3e41a184610afa 0xffc299837b01f6 0x7407a88290c7a)) (q (w 0x854060809d0022 0x61c4b885c90f36 0x131c1e386530012 0x193c2c587ef0b06) (w 0x134c19883730cea 0x303c35a85d3143e 0x28c26b8b510fe2 0x2cb43b840118fc6)))) (q (q (q (w 0x162c3f7801104ca 0x241b9864f0b06 0x2c62008c6750ca6 0x20a431e401d8122) (w 0x1f64297884907fe 0x25c430c85c90006 0x224c5a787e30f76 0x8e4b882150e4e)) (q (w 0x8e01184ff08ed 0x1d94060cbc70c85 0x1e6c10a80230d3a 0x25c42e48265174e) (w 0x8e39387710b06 0x1fd207ac48b08e5 0x8e39380f50046 0x13542be817116d1))) (q (q (w 0x25c4011808f1052 0x892011c7270b06 0xca07ac36506ce 0xc3dd40f994fe) (w 0x11fc24287d90d52 0x48402580bb0196 0x9945d3879b16be 0x743b88bd50fea)) (q (w 0x3d41b286190cea 0x3ee4b8859d0e4e 0xa084c3d5083d 0x5541e5411d8996) (w 0xcc106863a823f 0x11a44b8418b9052 0x7c633887d88357 0x1a7441488b30315))))) (q (q (q (q (w 0x2447087428317 0x1eac34e8a8d044b 0x25c40d587f5083a 0x1f2a125c6750b92) (w 0x2d9458a8881017e 0x1a642c185a70f56 0xf8c2a682c70d2e 0x2a843f78b57092e)) (q (w 0xd3c3e540bf92e2 0x160c1538bd5181e 0x1e6c19e8b150cfa 0x132c5ab80090fe2) (w 0x2fc3dd80e50fb2 0x19d43b881690fea 0xa9e5b287ef0e86 0x2fac3d584fb13c5))) (q (q (w 0x1eec4b882a70d32 0x1fd405f80e50fb2 0x127c0f442a78fde 0x7a624e848b092e) (w 0x2ab448281cd11dd 0x2a2c50680bd01d2 0x244386801b063e 0x1eac0f489710cea)) (q (w 0x13ec3e540e9817e 0x25c45f587ab01d2 0x3943ec87bb0fde 0x7343d540e9817e) (w 0x197c163801b063e 0x3a433e8b99071a 0x1eec07287d90996 0x7a44b88675017e)))) (q (q (q (w 0x2d3c00187d881d3 0xa9405f87bb01ca 0x25c430c80e9054e 0x25c2074c64d013a) (w 0x1a644cd41cd9462 0x12745a788b50f36 0x2fc021875d039a 0x1f2a05fc97101d2)) (q (w 0x298c3d584fb146a 0x3943ec87ef12e2 0x7360d58a5f0f76 0x2c8c39389690f35) (w 0x1eec4b885a70a9a 0x7a652d88f909a6 0x185a153c0e90e4d 0x11da177c63b12b6))) (q (q (w 0xbfe30b83f90a3a 0x1c2a180c0110f95 0x25c418087ab082a 0x11dc1f5870a861f) (w 0x18f434e830f0efa 0x2c8c3fa8b6f05de 0x28f44b882150b92 0xe6419c84a4861f)) (q (w 0x10342524331873a 0x8e40c8839d0662 0x1d74128825305fa 0x1fd418088bb0f56) (w 0x21c419282ef0d32 0xfe44b882150b92 0x1c9c30b83ef07f6 0xc061878a3d05fe)))))) (q (q (q (q (q (w 0x85444c869d0181 0x223c5d3879b0022 0x1dc44b885c90ca6 0x22060c5970e86) (w 0x193c3298583165a 0x182428543318cea 0xcc619887f4869f 0x131c0f841ab8356)) (q (w 0x7a43c288370706 0x10c3ae85990fc6 0x6ae0d589710662 0x1e404889c10e4d) (w 0x89633a82248663 0x93a126c24d0b01 0x17443f8436393da 0x1674004865086ef))) (q (q (w 0xdee33a858312e2 0x97e3b8825f0ca5 0x2413580490e4d 0x44329875d0f56) (w 0x4633a877104be 0x443e5882913f1 0x17244b8837b0316 0xd9c07c425f8356)) (q (w 0x8944b888290af2 0x443e5825f0f56 0x25c41bd818b0356 0xffc561418b8b92) (w 0x194c00482150c7a 0xdec33a89710b92 0xd9e47f80ca84bf 0x1f2c28f84d50226)))) (q (q (q (w 0xf54051876b079a 0x1dc364841f0f56 0x854393863d0242 0x25c42e4800904d6) (w 0xdec33a81ab0ee2 0x14ac329818b005e 0x12fa051c25f0fb2 0x1eac112868306ce)) (q (w 0x1f2c28f84d51206 0x130426987bb0022 0x172412f87d90146 0x62c1bd81ab12e2) (w 0x92c31c40118a56 0x172400887e30d3a 0x47a008c37b12e2 0x1f2c01180fb0aee))) (q (q (w 0x2e9c060800904d6 0x6ac3b886530c9e 0x25c4008818b06f6 0x1dc39340118cea) (w 0x44004826b0f56 0xdec0d587710ca6 0x19d44b8818b005e 0x1e6c44787708023)) (q (w 0x4600881ab0047 0x25c4008899b0fe9 0x1eec02186ce8147 0x28c34b87e30d32) (w 0x30600887f512e2 0x1fd40608aa112e1 0x21343e540fb8022 0x1dc407d872702ca))))) (q (q (q (q (w 0x1f8c34c879b0356 0x166406080a30d2e 0x464b880110fea 0x1fba051cc090c9d) (w 0x107457740c18022 0x44e2c5864e81f7 0x3042e4821501f6 0x301a0c5c9710d3a)) (q (w 0x4433a818b0012 0x1a7410a80fa8317 0xbbc0fd831281f7 0x2e9a0d5c215151a) (w 0x6b2071c1db01c6 0x192446683510e92 0xac423084650f0a 0xc3c4f9887d00f2))) (q (q (w 0x14cc08a81ab0c56 0x17241ff84150832 0x194c071858312e2 0x131c3ec8011161e) (w 0x19f426b86ab0d72 0x62c3f1867516a2 0x3043f885d306ee 0x2ac452e83008357)) (q (w 0xfd425f867116f2 0x1db42938b930c2e 0x131c3ec81ab0c7a 0x172433e88d10982) (w 0x25c410a858308ba 0x2c3c3f1865301c6 0x6ae33a80110316 0xc2c20783e113e5)))) (q (q (q (w 0x14c435581150df6 0xa4433b80d914d2 0x174c32980e30356 0x186458782150fe2) (w 0xdcc008837712e2 0x62c33a8b510fc6 0x262c01940d98c9e 0x82c4748121137a)) (q (w 0x1f8a0d5c489002a 0x103c0c58b4f0a6a 0x1fc42e986ab0df6 0xdcc1bb89710c32) (w 0x111c216832e835b 0x1bcc0d680a507e2 0x1fc41b98377181e 0x2960c58b4f0f76))) (q (q (w 0x4c17f8079014d 0xfc422387d9085a 0x29408c80551416 0xfec57987bb169e) (w 0xc41f084150c7a 0x62c3f183770b92 0x160c06c87cb06e6 0x4458782150b1a)) (q (w 0x30432787f112e2 0x2b6445340138e4e 0x6ac00989f30e16 0x3643e589710ca6) (w 0x443278b0f0b06 0x15603180bc8027 0x19d400980e30ca5 0x44c008864f161e))))))))) (q (q (q (q (q (q (q (q (w 0x7343f140138182 0x141c3bd87ca80c7 0x18c00987f512e2 0x18a052c0130fea) (w 0x29407287d90a06 0x18e00987f50022 0x10ac26580e90605 0x1fd400880e50fb2)) (q (w 0x2963ae87bb0026 0x1a64053c5a50cb9 0x4c3fa897101b3 0x132c5ab864681c7) (w 0x4407287d90856 0x4c3fa80a50f76 0x1e451087ca814b 0x197c0ad825108fa))) (q (q (w 0x1a6406085c9122e 0x1fd4052806312e2 0x1dc2074c6750026 0x18c04e80e91302) (w 0x2943bd87cb0696 0x3044b880130fea 0x125c066880a81d3 0x10c439387d90c2a)) (q (w 0x3042e488b701d2 0x2943bd87cb00c6 0x3a64b880130fea 0x1eaa089c69907c5) (w 0x1fd44b880e905e6 0x25c2074c0a50026 0x46600987f5120a 0x25243a1816305e9)))) (q (q (q (w 0x3a43ae897117b2 0x1f2c24b80190e4e 0x1fd4052811908fa 0x30407187ab0026) (w 0x94403c846482b7 0x1e140ad877105b6 0x1f2c3f1834b03d2 0x1eac08c847d091e)) (q (w 0x294074875d01c6 0x30400987f500c6 0xc7c5b587f08027 0x18e06083730022) (w 0x1fc41a585070c15 0x1a5c48b40a58182 0x25c403180a50fc6 0x29652b80c080c7))) (q (q (w 0x25c415289290e4d 0x18c3b880c10696 0x38e05287e30862 0x1d0c5ec88010e4d) (w 0x2943f1869701c6 0x18c3b880c112e2 0x1f8c0b282a6814b 0x1f642b58743031e)) (q (w 0xd2c0318771014a 0x1e6c060801116ae 0x20fc12440638026 0x1d0c00481690ad6) (w 0x44072847d16ae 0x1dc406080630f96 0x6340098675067a 0x39403187cb12e2))))) (q (q (q (q (w 0x46c44e40a58022 0x115c0268b5d0e4e 0x243a187e30f36 0x39423e80a50572) (w 0x4c03187cb0022 0xcc41bf40c18cea 0xae43a180090182 0x4c3cd86750fc6)) (q (w 0x44072847d06e6 0x29605280630f96 0x2941dd80cd1245 0x18c3e589710b92) (w 0x2b2052c01101ca 0x1f8c01d8503098e 0x197c1c686970036 0xdcc009879b12e2))) (q (q (w 0x2943ec80630f96 0x1f8c2b485fe8077 0x11f424584830e4e 0x18c3e580130f36) (w 0x22d2056c0a50fb2 0x1f64009879b098e 0x2b401d875d014a 0xec1a287e28077)) (q (w 0x2c5201dc0ad12e2 0xdcc18f803b0022 0x24c57340ad8022 0x2a0c3f1810106fe) (w 0x4426084c7121e 0x25c41c680ac8127 0x15a42158646815b 0x2b423e84830f76)))) (q (q (q (w 0x18c3e5801116ae 0x192a056c0a50fb2 0x86c00880c196ae 0x19f2071c7710eba) (w 0x38c21587bb0126 0x2fc056875d0546 0x1f2c05287d90076 0xdcc009879b00c6)) (q (w 0xec05187f48077 0x1e2201dc3730022 0x2c245ff8a0315fe 0x18e555801500de) (w 0x18a049c51b1045 0x9c4393875d092a 0x160c587865304fa 0x1eac00889710c9e))) (q (q (w 0x18e009879b0076 0xc8c5af85510179 0x107424d8953073e 0x1f2a052c015182a) (w 0x2943f18b17020e 0x2c3c13887710eba 0x193c329888f0b06 0xec3d5801112e2)) (q (w 0x18c3dd88e70e4e 0x25c2031c0130f36 0x1fd401d87ab014e 0x238c3f140a780c6) (w 0x1f2c28680a70d2e 0x3943ec84cb12e2 0x18c3fa80110876 0x1982009c0130f36)))))) (q (q (q (q (q (w 0x4c24389710b4a 0xec3d580630fea 0x1eec2d282448027 0x25c401d87ab0026) (w 0x1c9a009c0630fea 0x18c3fa8013017e 0x160c2cc86348027 0xee41b890505e6)) (q (w 0x145a031c4cb10b1 0x7ec35040a78b96 0x15241e98450815b 0x1af205ec02515fe) (w 0x19bc5c840e3899e 0x406241866081d3 0x19bc5c888190eb9 0x41e1f487f70f36))) (q (q (w 0x1eea08cc69b11dd 0x1e6c04280e50cfe 0x28dc28c853c82b7 0x7cc0ad87710126) (w 0x41c2d0875d0906 0x56e3fb81010232 0x214120843d0f75 0x144a01bc8b5006e)) (q (w 0x120c0498a370a32 0x1fdc01b87ee810b 0x2143ae879b0ee2 0x40408385a102b6) (w 0x1dc201bc69f0232 0x1fcc5c687f71312 0xc142d087850d1a 0x1dc41308742810b)))) (q (q (q (w 0x1e6c18285a1010a 0x2f54241865f0232 0x187414a867e810b 0x1eec07281190f36) (w 0x1e1404284830cbe 0x19e433780be810b 0x1eec30e87d90996 0x21433884830cbe)) (q (w 0x13ac50289a8810b 0x21442989990a6e 0x120c01b865f17aa 0x20b40968a10806f) (w 0x2162418209148a 0x14641b585a104b9 0xc8c27583d3010a 0x120c5228037140a))) (q (q (w 0x2e940d881b2810b 0x2bfc34683650aea 0x1e6c13186fe817f 0x1c9c15b87850ee2) (w 0x100417380bf0b62 0x1c03c8aff148a 0x248c2418209105a 0x5cc0b783608203)) (q (w 0x6ca083cbbb03a6 0xcc05f8ba505c2 0x16c434583650aea 0x1c0808093020e) (w 0x248c228882d15fe 0x640428b3708ae 0x1a342418209006e 0x28aa003c4830cc2))))) (q (q (q (q (w 0x5640aa8025066e 0x5cc56c81ed0336 0x2b840568580810b 0x198404285b102fe) (w 0x2cdc019881106fa 0x11cc28c851b0a6e 0xdc00c800715ce 0x115a003c4830412)) (q (w 0x2161be8bcf0676 0x1e24180070cbd 0xaac4dd814f0465 0x16b43ec87f10cf6) (w 0x2e443a187f70eba 0x2afc56f40938cde 0xa3c5c540bf954e 0x269c0c9860f16e6))) (q (q (w 0x8c2080c99d0b62 0x8743cd829304de 0x170c3ae87270f0a 0xdf4330804d0202) (w 0x146428d80ef0066 0x120c5738473017e 0x20445e8868d0d36 0x94a05fc037000e)) (q (w 0x13404940ef93da 0x1a3407783e91022 0x96c1da848310ce 0x2f4400683b70d36) (w 0x8455f8baf06fe 0x204401b80070676 0x293454180bf0646 0x8455f8baf06fe)))) (q (q (q (w 0x204405f83230676 0x1c01b84831506 0x53446084568127 0x13ac277882d1352) (w 0x1c5e880930a6e 0x2baa003c0370906 0xde03f8343151e 0x24e02e8001035d)) (q (w 0x2fe15f80e10471 0x2d3a077c5a3115d 0x2942080c48308fa 0x1d4c026823b0522) (w 0x1e9438e86fd1416 0x41c2058ac2820f 0x11f4243848b0c36 0x5e2083c7d90fe6))) (q (q (w 0x201c32841198536 0x125c0b58210825b 0x140406d84c482b7 0x1f9c195872a81b7) (w 0x1e520b5c79f0f5e 0x5e63d3872110f2 0xcca0bfc6370e01 0x29c4097418b8dca)) (q (w 0xafc1868315020a 0x4ec3c2412f8d1e 0x6b634d8a228327 0x26a4239810f0109) (w 0x2b14505408588fa 0x23e43c241af94a2 0x6ce04c8b768363 0x124c11c82fd0cbd))))))) (q (q (q (q (q (q (w 0x94c5458aa90286 0x73457e81b2839b 0x2aa40ff41b385be 0x28040028320839b) (w 0x1646d84d1062e 0x74e32e86810cc1 0x2dd20f4c69b14c9 0x11043da42099076)) (q (w 0x26c4c786a908be 0x2aa4380866d009a 0x20ec2bc857b0686 0x82e330849f11da) (w 0x1aa404d84410f75 0xa4433e84248437 0x26c10d804d0476 0x27cc101421b8d52))) (q (q (w 0x2d54336821a8407 0x20ec105860d0406 0x198424f88ed0412 0x263c3fe87ca8413) (w 0x93c0e682508417 0x1c9c04d820b0366 0x198424f820901ca 0xb410b41b391da)) (q (w 0xafc05f82390b72 0x1a3c2f381cd825e 0x35418c80c28413 0x12cc25889a3088a) (w 0x8ec02681670a1e 0x1dbc2fb867d0522 0x8a43ec87ef0e86 0x1fdc3f980e505da)))) (q (q (q (w 0x8243dd86a900ca 0x6cc2c1859f01ca 0x3a433c40d59486 0x132c3cd88590f0a) (w 0x1eec06a80e50fb2 0x267c3e540e98fee 0x6ce0f187270ee2 0x3a406a859f03a5)) (q (w 0x74e33689e481d3 0x82657088fd04a1 0x82e19a8aa708ad 0x1d9418981d90375) (w 0x836106869d0256 0x8d413681390311 0x1b5c1df42178462 0xb441148281030e))) (q (q (w 0x192a10dc13902a2 0x10f4064802709ba 0x242c137805d00c6 0x1ba436586d50436) (w 0x1b0435e86b90dbe 0x264414d82170072 0x20641e384b9043a 0x22d4168887b01ae)) (q (w 0x17642db801280c7 0x8744c886c10e0e 0x21ec06b8819078e 0x18c30c88b505a2) (w 0x1f642de87ba80c7 0x86e031879a842f 0x1dc40a5855f0e85 0x4645a683e70032))))) (q (q (q (q (w 0x2f8433187270932 0x46634d829b043a 0x4642cc85a10635 0x86c10b80e50452) (w 0x1f6208ccbed0f76 0xa6c3f1883d0e9e 0x9e01380c88297 0x13422c80cd0cb9)) (q (w 0x1a6450781c7046a 0x4c2db879b0fb2 0x186408c8063043a 0x17244aa883d0296) (w 0x19f42608ab5078e 0x4620a5c7e30536 0x18c3cd814b14be 0x71c59480aa80c7))) (q (q (w 0x10dc09c8bb08233 0x1843dd414b895e 0x85e03187f480c3 0x3da10dc1190c95) (w 0x8741448bb103ca 0x52c10d41e58536 0x133c55a83c7043a 0x24a0a5c29b0cfa)) (q (w 0x52c485823504ee 0x1af436886e9007e 0x133c2b186b30d82 0x252c10e84ab14a2) (w 0x19f455a83c70552 0x86e14d80630c32 0x12e443d802709b9 0xb6426e8774804f)))) (q (q (q (w 0x192c013822585ae 0x24c013c43d00a2 0x1b0436c86d10dd2 0x8d413b80df0d66) (w 0xaa44a5821d1216 0xa6c33e8ab5078e 0x10409c80fe80a3 0x1ba4325815103ca)) (q (w 0x1b0408c86d90dbe 0xaa44a5821d0d66 0x2ad414d867d078e 0x79409c86e68083) (w 0x3fe02080d71762 0x252c33e8051007e 0x86c30c82a90536 0x104013823482a3))) (q (q (w 0x19f455a821d007e 0x1b54402821b0536 0x18643e1829f0d86 0x3fa013c06302a2) (w 0xa6c33e82a91296 0x13a020c21700a2 0x9d451182990a56 0x8a410b8041030e)) (q (w 0x19f455a83c70552 0x106013843b0536 0x874325803f0155 0x1ba40f284af0dbe) (w 0x2ad41e384cf0d82 0x18644a582a90cfa 0x1fd201fc0410536 0x1ba4049805184ee)))))) (q (q (q (q (q (w 0x8d435986c10da2 0x104267803f1216 0xaa41e380270876 0x87455a867d1296) (w 0x1fcc013c0630536 0x894528805c807f 0x1ac436c86d10dd2 0xe42ac85570d5e)) (q (w 0x1d0c2b6828b0fde 0x9d45d381bf1322 0x18c11487f5141e 0xf1c01f890b004e) (w 0xa6c11a867d01be 0x192c55a80130b6e 0x242c0318051043a 0x12bc06440398536))) (q (q (w 0x6fc4c8828b05b2 0x1b3436886d50d66 0x19f455a83c7043a 0x14402e40418536) (w 0xe421e803d0082 0x19f406f890b00c6 0xe610e829b046a 0xa5a01ec69d0bb5)) (q (w 0x764310404180c6 0x105c4ad864112ba 0x38a028c12b0eca 0xa6c33e83c70296) (w 0x17601c8ab5038e 0x14ac118843d009e 0xf1c08c864b038e 0xe414d867d156a)))) (q (q (q (w 0x283a049c299043a 0x9c10e827700a6 0x19f41e38039038e 0x85c3938ab50536) (w 0x9e55a80130b6e 0x4e425789cf009d 0x216c16684b910f6 0x10408c864b0e86)) (q (w 0x874295869d0256 0x71c35c803f004e 0x2ad414d867d078e 0xf1c0c4404f8072) (w 0x2ad40e3829b0cfa 0xb6406440538072 0x409c82870516 0x61c000c05d00a6))) (q (q (w 0x1acc36c804f0052 0xf1c01c81c7043a 0x13e55a829b0cfa 0xb3410a803d0fc5) (w 0x35c02082890e86 0x19f401f804f09ae 0x9e013829b043a 0x87435986d90001)) (q (w 0x19f41e38039038e 0xa22000cab50536 0x61c00080d71326 0x9c33e821d0502) (w 0x10404940018536 0x19f411489950052 0x410b829b004e 0x115c079805e8003))))) (q (q (q (q (w 0x1bc39688531606 0x9457f885e804f 0x1f744a787d08053 0xf60f588948073) (w 0x2c7201fc33508a1 0x1060378ab702b2 0x3ec2a385e51085 0x14e10a8acc809f)) (q (w 0x1fa202ec4eb0379 0xe0a02fc7991646 0x1860318c1100c2 0x1fd2049c5a91519) (w 0x1bd43ad40ab8166 0x167c372835e8193 0x37e4148b1e81af 0x1243a140e3923e))) (q (q (w 0x3ee09582ba81e7 0x3ce3298bfb01e5 0x2ea07fc11115b5 0xe5208cc121011e) (w 0x143446f414b8b52 0x93c400862882a3 0x123425b418984a6 0x99c3a141bf95fe)) (q (w 0x7660b28714838f 0x1ce20b2c1650fc5 0x1cf439f8745153a 0x1fcc05987f683cb) (w 0x1d5c218875883d7 0x68e11b81a2842f 0x1ae20b2c1650f35 0x4c33c421b97ce)))) (q (q (q (w 0x8a60aa887e844b 0x1f9211ac49508a5 0x532120c7a90b1e 0x10320a6c4710a7e) (w 0xafc022868909ea 0x13dc10984ba808b 0x1d5a122c8650d12 0x12ca0ecc74d03b2)) (q (w 0x7643a842498186 0x13dc3438b0a83b3 0x83c588424b80de 0x83e2fc84930166) (w 0x153419c839306d1 0x2e942e28afc84b7 0x97e0888ae484bb 0x11c4129825108e6))) (q (q (w 0x9b61fb840084c7 0x1e5a10cc21906fd 0x9be03f861314a6 0xc2a138c68f07c5) (w 0x210c38141038206 0xd6133803484eb 0x8665418219121d 0x2af2140c1070b65)) (q (w 0x1a5c2348abb1002 0x2962d480a48517 0xa5e19c8411073d 0x67e0cf81d10341) (w 0x67c0b7855100a9 0xa5c0128ac7066a 0x2344b34055802a 0xe7c1ea84508343)))))))) (q (q (q (q (q (q (w 0x5cc0cf80250672 0x15600a80550066 0x5ce00a852d0421 0x1c42108c55104a5) (w 0x234c39c406d80da 0x2f3c5bb429789fa 0x50c0c14097812e 0x94c088886a8307)) (q (w 0x80406d429987ee 0x10c430f80d1040a 0xe9c41840d18fb2 0x7a41e040db8762) (w 0x11cc087809683d3 0x27f41b1409788de 0x940e8830a821f 0xfcc19b8b7b105e))) (q (q (w 0x2b8430880331456 0x254087846f1306 0x183458d41d188fa 0x74416e824d13e6) (w 0x2542dc810f08de 0x7a4003847d04c6 0x19b403a410f802e 0x110406984b280eb)) (q (w 0x1a8c4f340d3899a 0x12b439b41d181ae 0x1e7c3d087670f3a 0x80628887f683d3) (w 0xcb420383a10791 0x3b438242058992 0x2fe05f86370a86 0x1c9c3e581e311bd)))) (q (q (q (w 0x1fba126c69f0ee2 0x2a6c3168087017e 0x26c3d587cb049a 0x297c5228be3146a) (w 0x1f6434f868d0166 0x173410240bf8cd2 0x276c5eb855b029e 0x9cc4ef807b0466)) (q (w 0x2a6c3f788550e86 0x1fc43dd821d00ae 0x7ac3d587cb03c6 0x199c34f875d0e4e) (w 0x80405f86690fb2 0x1e6c52f87f70d1a 0x10c43e540578f0a 0x19a43ec805700f7))) (q (q (w 0x1fdc3468bd10fee 0x1fda02bc7f70cd6 0x1a7c23a40bf8cd6 0x1e14149821d05da) (w 0x2fc3fb868d147e 0x9bc3e5414f80ae 0x120c3b882210e4e 0x1e14176869f0cbe)) (q (w 0x75a0f1c68d0cd2 0x1c04026844306ea 0x253c31685b10c6e 0x1f6405989e50d3e) (w 0x197c24186670cd2 0x1f2c346865d0b06 0x1eec346865f0906 0x197c241809b05da))))) (q (q (q (q (w 0x1d740f1868d0cd2 0xf4c21041e38f56 0x123c22884550382 0x53c0f581e309da) (w 0x1a7c02b82ed017e 0x1fdc059868d0402 0x53e031878480af 0x16ba0e0c66f0025)) (q (w 0x46c08e41e38cde 0x19bc11242018a62 0x1eac4758a0e840b 0x93633682248467) (w 0x17b2131c7e309a6 0x724119426f89a6 0x1eac03288ea8467 0x1f8c26987f305a6))) (q (q (w 0x78c112427395a6 0x9cc3f184d303c7 0x140c13187d884e7 0x19d40e8826f0fc6) (w 0x16c433041d18fc6 0x39433a80e9020e 0x41c56985ec820f 0x74407287d90a06)) (q (w 0x1f8c21d84d304e6 0x2d433684bc820f 0xa4411d804d0882 0x19d426986790cfa) (w 0x1fca05ac1070fc6 0x9bc1b984d3000a 0x2d5405a875d0f96 0xa05ac7e3020e)))) (q (q (q (w 0x134c05a86190dfa 0x293c3a840038fc6 0x134c33e82910006 0x288a001c7e30856) (w 0x19c4021878500ea 0xc3ec810781ca 0x41a001c0b50876 0x802083c0b50876)) (q (w 0x41c3ec850309a6 0x2d430c87e30006 0x14241dc82328007 0x10fc33c867d0962) (w 0x169426980d30c8e 0x3943ec85030856 0x2d400188370b32 0x2c8c0f187e30876))) (q (q (w 0x2d43f184d30006 0x10bc04f87268007 0x2174074409f8a62 0x1f642658204816b) (w 0x21740c940d38ce2 0x1d74001849901a6 0x10ec0018499016a 0x2d600188630cea)) (q (w 0x1863ae843b00c1 0x266a074c66d0fb1 0xc03080e50d36 0xf1421f41078876) (w 0x8942db8805141e 0x2be452881c90eba 0x1f64265842b0c32 0x34c3c24107820e)))))) (q (q (q (w 0x34e083875d0276 0x132c0d88a9d0bb9 0x1d7424187d90f96 0x215432f80e50f56) (w 0x1a6c05a843b01a6 0x1a6c400800300c2 0x1fba030c00300c2 0x20040d940d3953a)) (q (w 0x11a434b843b01ca 0x2640ff41078006 0x245c21d81070c0e 0xc03086971002) (w 0x1a5c5e8802d0062 0xd14001402d8006 0xc24181068063 0x94c0c481fe820f))) (q (q (w 0x120c083828b0306 0x245c234843b0062 0xc03086971002 0x6bc030402d805a) (w 0x4c54a879a8063 0x4c4f28c12820f 0x10ec03a866d1142 0x1f6203ac02d016a)) (w 0x1fcc3cd80750062 0x31805a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,136904231067733),(2,279803768798023861742263140405),(3,9187559536327413899464),(4,1135035760232996921),(6,13020446739),(8,128658363621485),(9,15704498285),(14,1040449723704877209),(17,12886392953),(19,76171514123195423445655705),(20,8302007727800288903324),(21,2069045966235925604254343743389714),(22,136905371918421),(24,136902083584085),(26,391845606865575961),(27,70126220325262750149697561),(28,1080983771698561094),(29,1121528814071619777),(30,633898146676441623362977472670),(31,990910679573143747),(32,1013427026294808729),(33,136905372786869),(34,77380587548286189078749353),(35,116558635663509),(36,905329640121639065),(37,873787398487720084),(39,77380587593328782959190185),(40,633898146455049156085924888729),(41,8892235973167320187033),(42,4706053882526875132482804658700441),(43,16711950460),(44,414377900465627165),(45,636376444090066208016175407240),(46,72846082639509208333557920),(47,9187487447940137222208),(48,136901278277717),(49,136897586749493),(50,15034171487),(51,7859231816388424515733),(52,8744797139563191902377),(54,65289853477495015019356313),(57,1139547609352544425),(59,596757225156414555084433989785),(61,14362042451),(66,616559127186155482906608713880),(67,139101174407332),(68,70124818791601796820517000),(69,72846340961485183218540697),(73,77380144857966262361792681),(75,65289927250954464466895000),(76,963859941059395735),(77,119861130461267),(79,554661822215434070596105502805),(81,15436677241),(82,72846082571938719637774489),(83,4612194984016065601577),(84,127558852468902),(85,16980516984),(86,131405465510039),(87,127558852468899),(89,16980582641),(90,136902687563861),(94,77379554490087315307069596),(95,1532028),(96,128658296160306),(97,27505866598602031528951835),(100,1008923976355536948),(101,986394981894971547),(102,129758010237125),(103,8855491125801930940616),(104,36223755069802414468540496720983040025),(105,126449944813641),(106,75264487663039681584865448),(107,9187559539625948684481),(108,136905372541121),(109,4868367635367757786375608338006211),(110,508960090381574217),(111,8892375605648637223070),(112,77380107761789741217128608),(113,72846340961473636802683033),(114,136904634491092),(115,292768064599400474),(116,1925210),(117,1008911882332151963),(118,130303403532450),(119,8523301086196040802440),(120,69521130645004340710416436),(121,7416460412427028340857),(122,72846340961481333786484887),(123,1342130966160039973),(124,1085494517615108254),(125,8892344074403931758745),(126,4612194985665400275021),(127,972895729831108761),(128,1121515618656297053),(129,7121298999746992791703),(131,128655746375739),(132,1008927826593300680),(133,873803341943267476),(135,41377089719103668716864986158883733656),(137,1121528812662169753),(139,2535581004225256763797054691835929),(140,7969961819875954598036),(142,563011532180070424),(143,72846303896837706816471203),(150,131956831363128),(151,76473745578086434208088216),(152,75264155626141707432009881),(153,1139534415078531225),(155,614085967448978315447620894901),(159,292766964886396967),(160,1121522766086627540),(162,11476992165),(163,8892344065607301841077),(165,72845750562080487003160745),(166,39881403965418965182955435152184115349),(167,136901680930869),(168,409875400349900825),(169,72544183289049822015258688),(173,75263897371727973898723464),(174,864774697849176156),(175,1121528264315855017),(176,123160269340847),(178,1008911875486179353),(179,495453140527947811),(181,579423645611018792069317345372),(182,1121523315103834265),(185,4543806986005191790540155769921689),(186,136903493230664),(188,529898790189357822692305911894),(189,8265096218101628436561),(191,69823362113466631414022292),(192,623997043697212405267184165000),(194,136904701305001),(197,75264155626139508274430105),(198,1121528812796551337),(199,1121524965176991913),(202,616561847342982541223973527705),(203,1044962121640239302),(207,1044930232648515720),(208,65289410674559257953951897),(209,70124671222156655263391880),(211,9298280532616427413696),(212,423388948615307290),(213,596757224566096222328873885849),(214,9482747956308877836347),(217,981902378725998677),(218,8892389116999288594608),(220,12483723315),(221,9445818463005819003055),(222,72846082657525256110481568),(223,1013427027637084332),(224,12550381677),(225,1080917243191853129),(226,508967238012370989),(227,92362802389017),(229,232760233584327519685652611106),(230,5192923331459193748028073547464856),(231,508963389251969097),(233,16107921519),(235,7084306391171655860304),(236,64684615718861063743873076),(237,12215058553),(242,8486484176286327832616),(243,105565599539292),(244,72544183289037726179196992),(245,16711123056),(247,1121524415018467525),(248,1531994),(249,864793395117137981),(250,8634085142775039139948),(255,7822234731155253559447),(257,571992378819213116063534612632),(259,4169401045560301264921),(260,1040444776372428953),(261,65289853477496115269173400),(262,72846082662024456885887129),(263,76473745605119028430807193),(264,873798944165216409),(267,981902378591215668),(268,616563660916283001540808458392),(269,27203635044603238440722450),(271,56630956286002),(273,7896071247043240837177),(274,15704498268),(276,869297544567791779),(278,1044962122244219081),(279,1080969476504428716),(282,8117526769666905809044),(287,959370086870974617),(288,8486511190181134729257),(290,5192923329040751763448861060989080),(291,16107765881),(292,1906774311216573534392384674431010),(293,77682818958153849293316249),(294,14697865308),(298,626462949805720937454579925144),(299,72544183289032227681075304),(301,75263491489317905539367065),(302,38219645841889284573752592577504403605),(303,122608902725799),(310,534855084371936927982325792917),(312,1139547609218162841),(314,9335115474518916300993),(320,623997044287548750773597241469),(321,37783101322572609528414267),(331,495234050352108588164725932129),(332,1004412131129876630),(334,68727060521005),(335,1747465382480486459),(336,4169459609948582846505),(342,9187451444438664585364),(345,1121517267789979801),(347,102816485318825),(348,9298280532616628666537),(350,7121298995898702102685),(352,77380587593328784301367456),(354,139101912670389),(355,136905372541081),(356,1135019818925662394),(357,58829711106098),(361,136905305579689),(370,113812272791734),(375,633898146602663654818626011310),(376,58034637956453462977249336),(377,1121528812662235329),(379,9335137999113653026997),(380,15436415097),(387,1121523865665315009),(388,8892402623947866644649),(399,126457260343401),(400,29319919527919615060910130),(402,1049465171914481850),(403,8892344063958369771673),(405,4169401060404647960601),(415,14832083052),(416,127558852796623),(418,136905372737752),(419,1076486768202145989),(420,3837386691424822042632),(422,123159933780061),(423,132506654990537),(425,1153058409308397769),(438,141303955857504),(440,61662338058802992224895112),(446,819742003801809045),(450,72846082666534654589804701),(451,5111761502069724833965057411711060),(453,8892344059559786389657),(454,136905372663977),(456,959372836052836505),(461,574473698879455158262861996185),(470,7933005284634569138334),(481,5050874653434450910525082240876697),(491,9445818464106941358256),(492,594280740356652521646208041025),(495,1157531219925573796),(497,140754200207513),(500,131953879056552),(504,50583239548948),(513,109959283408937),(514,563003286044123209),(518,959378883769442473),(529,1067474072463122637),(537,981902378725998686),(539,218259165700130),(540,53332152991766),(548,8855392020768249675860),(551,72846082666531905810735257),(563,495453140528324675),(565,810731503931039785),(566,72543814300117452492341272),(576,1085494518890553545),(593,594280740356616511545316409446),(602,9335137992515241025689),(605,77379517592082922199187608),(620,136902687924377),(621,77380440014867645851983925),(627,138544572702740),(632,139103322218668),(635,139103053717676),(636,864791195288797241),(642,860289795624386711),(656,123160269373654),(657,41210956487186993291531205094705529025),(660,4169459613248527196233),(668,616563962446658032761161818281),(672,72543851184606650820034760),(678,136904768659609),(680,873798943896707223),(682,70730646904595100912484434),(695,105564391546937),(697,569517102687011803016435777592),(703,8301940162808614428822),(706,8121098343),(709,109959283810407),(712,136355549610089),(713,136355549347945),(714,72542633231058545838620697),(727,123157786034344),(730,33852911673072115048292418),(732,1008905833139126424),(733,990910129816936596),(736,9187559539625948684440),(743,1139534415615500477),(751,132507057873052),(752,15033163867),(753,16107036775),(756,138554573168874),(757,900782054391398492),(759,138554371817629),(761,1080990367829262441),(762,508966138702266416),(764,136903493492905),(765,4665508873382994562643542100213912),(768,468430992672677961),(787,756688308402659385),(792,963870936712634520),(793,103366241099939),(795,1040449173949014168),(812,1121528813870391509),(818,113812339941562),(837,8523409194030192042191),(840,9335137998564702724284),(850,213859441066002),(851,414377900465627161),(852,1135030266031145053),(853,216059135492124),(859,616561847343023076919356063913),(862,217708402933788),(863,1121523315238051993),(865,3186987),(866,94569275646117),(867,1013423178809458849),(875,4169256928722958065705),(880,7379562404181669642273),(881,3800466178381640802377),(882,136904701452441),(885,9335137974922853712041),(886,136904701550793),(887,1008921229187940551),(891,53881573171253),(895,32439351566358),(896,99517077930132),(898,9335115474518916210869),(901,113262651170966),(918,117110606307481),(932,215509514051643),(944,1008911882130981016),(946,8892344059559652229273),(957,1121528812796551361),(965,569519823581780690123967758488),(966,8892344075503443386521),(984,1080973873006846055),(987,508963937866604585),(994,7084306412612870471737),(999,9445818463006825767088),(1003,102265051635863),(1020,594281949503896141943093723184),(1028,136355549855849),(1031,972895730301067417),(1033,2877989338365145890834),(1034,1040451924338966723),(1036,68726725025845),(1039,968384434092302489),(1044,132507192058014),(1046,1121518367436087446),(1047,112163139592373),(1049,88517196365916),(1050,968391031363518614),(1052,1040449725718405270),(1053,139104932921537),(1054,68725987041340),(1056,139104932790465),(1057,139101912703165),(1059,9445818439364976648352),(1061,140754200223957),(1062,136904768676053),(1064,1040453574143271062),(1066,140754200354985),(1067,990910679573176515),(1068,68725651284027),(1070,136903694819497),(1074,139104396091548),(1077,113262516822174),(1079,918840439003750556),(1081,77380587593332631518388400),(1083,1035941177416278213),(1086,8892199942722308874400),(1089,463924093772251209),(1091,1085495069049020623),(1094,7527140876318724554900),(1096,9445818439365111021737),(1097,968391031161823382),(1099,139101174407316),(1104,131954818482281),(1105,121510263562434),(1107,968387181864665239),(1109,9335065933273479258269),(1111,8560329682332281020552),(1115,463922444504809545),(1117,8120606745),(1118,544971292999589924),(1119,9445746381770938777753),(1121,292764765796057126),(1122,53881573171255),(1127,66527433138201),(1129,4169459615997977436233),(1130,58830852251718),(1131,8892344059559652171936),(1134,4169459615997977174057),(1135,423386199232012313),(1139,8120705049),(1141,508960090515800137),(1142,136904768676041),(1145,105565600006207),(1146,508965588745117766),(1149,423388398590812185),(1153,1040453574143418569),(1154,136905372664001),(1155,1121528813870317761),(1156,819738701374087250),(1160,102266796671027),(1163,140754200436905),(1165,72846082585455016682102953),(1166,104465886863513),(1168,4464404833902310891568),(1170,1004408282839204014),(1171,495453140528185395),(1173,8121016393),(1176,127006345191593),(1179,12684599404),(1180,123156108107928),(1184,68726725288027),(1191,6107619398),(1192,2072666),(1195,132507192090782),(1196,77380144799411771899748512),(1198,9445818460807802511536),(1199,9445602263833278390425),(1203,7969898756287098986646),(1204,436884901942698009),(1205,66527433236505),(1207,16711876713),(1210,65289853509024612403929224),(1211,65289853509026811628535944),(1215,819747501359702073),(1216,423386198426705945),(1217,117110941851805),(1222,3800308534800416170025),(1224,562984042241605677),(1227,98967321780281),(1233,4612194985665399988265),(1236,1121518367436087494),(1237,83419239239165634297397269),(1240,118210252169369),(1241,4169256928723025199145),(1242,1080990369439408224),(1243,990910129817288857),(1245,58829979541554),(1246,999917878961954969),(1250,109962438058089),(1252,968380585264734377),(1254,1085496718383702214),(1256,544967994061987881),(1260,105565196853305),(1262,6198790603742216781847),(1266,16108044399),(1273,113262651236535),(1275,53332153114646),(1277,1080990366486618164),(1279,92367097372725),(1285,68725584338964),(1289,1121515618521759768),(1293,15435964527),(1294,100065759666233),(1297,123157383282747),(1299,990910679573160136),(1301,968380584794800279),(1302,9445818460807668277424),(1303,68725986779165),(1305,4058752127208505663561),(1306,136904298913985),(1309,123710025162926),(1310,869295345141883030),(1315,4169401060405856100425),(1316,968384434159337630),(1318,136904701575337),(1321,6107619350),(1323,463924094040727625),(1324,1085498367583641769),(1327,136904298897601),(1331,1040437629345521833),(1333,100067638714472),(1336,1139516820744839325),(1338,130305551278274),(1339,4665484103397357041798155862425641),(1342,1058473471284469929),(1344,954852741670437013),(1345,1121517267924459716),(1348,954870333856481429),(1349,1035928530884771990),(1355,1139543211641413805),(1358,56630956449865),(1363,878300893853974677),(1364,954862638013374616),(1367,104465886945443),(1371,117110136406169),(1372,1139547610426122409),(1373,136905372737749),(1376,118209782268057),(1380,1139534415213011092),(1385,136903627710633),(1393,990909029500231833),(1400,72846562344937564031951017),(1401,999917329072120009),(1402,122609372487854),(1403,16040845503),(1404,68726725238869),(1409,1121516718034165913),(1410,9298154414233064259749),(1411,7859231815839272689813),(1414,121510733455532),(1415,126455112474729),(1417,959378882359926933),(1419,4612231007314452848705),(1420,127005875314838),(1425,136905372475561),(1427,103912238227547),(1430,127558852468905),(1431,132506654793897),(1432,1071983719337189542),(1433,855784545655709849),(1434,83571004735541),(1436,1013431976378704022),(1437,105561236906039),(1439,990910129817165977),(1440,7933059328929609195673),(1444,9445746394416463519904),(1445,12148023453),(1447,123159530414173),(1449,2031720),(1450,15034138719),(1451,15705358435),(1452,128658296340518),(1453,8855473093253559672903),(1455,873797844385079445),(1459,819747501359702120),(1462,1053968771004825704),(1464,1008922877649961085),(1467,873797844787806359),(1473,72544183289049822015160372),(1475,9335137999663073337517),(1480,138554573144173),(1481,106115154436265),(1482,8265006128519512563771),(1488,815246651719729315),(1489,8855301915236033724475),(1490,959373385405841557),(1491,100067638714425),(1494,8117540287062723698850),(1495,106663500767381),(1497,98964167204921),(1498,72846082657525255842046111),(1500,1908857),(1501,103366241132713),(1504,136904298733721),(1508,102266661781586),(1509,8707912662465063354581),(1521,136904768757953),(1524,1080994218401947820),(1537,10201538613),(1540,126457259958377),(1541,105565331071033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c0d9804d02fd 0x2a743f788550fb2 0x1eac34d86750fb2 0x28d43e58bc1016a) (w 0xa7a026c0610006 0xa0c2ae855b0d4a 0x80c31b8815001a 0x1fc43a180350ee2)) (q (w 0x19b442a878513ca 0x134072867103de 0x1fcc3e587270852 0x1a6c5e0802d0876) (w 0x1840188be3146a 0x7fc38540038006 0xb600187ba801b 0x53a018c0131031))) (q (q (w 0xc63cd80310cde 0x17454b8b1308a9 0xd609584ed0922 0x13c2026c215117d) (w 0x27cc0a34061970e 0x12c203ac41b082e 0xdc205ac3a10992 0x211c082812910d6)) (q (w 0x106c34e891b105e 0x189c3e2413b882e 0x5fe2d3854c829f 0x60e10a81b50819) (w 0x114422a833900cd 0x626301863c80cf 0x6820c9c2150ec9 0x125403680550242)))) (q (q (q (w 0x12540b98ae280ab 0x174417872c80db 0x1f3a02ec12b0922 0x85418689f30846) (w 0x215c5d64173881a 0x5cc17d8aaf0343 0x1d434e81bd0a92 0x21920b9c40d09d6)) (q (w 0x1a740308689070a 0x1a744ac8274835f 0xc4457b854e8363 0x219442184f30252) (w 0x188c312869d0bca 0xfe01f80668367 0x2a2a033c40901f9 0xfa07ec2531552))) (q (q (w 0x26a43e8403f89ee 0x27a0e4c34316b6 0x140c26c85ab11da 0xb43fb409f8986) (w 0x1c720f1c66b03a3 0x140c47587530d4e 0xa043fb41ef8856 0x1c54e87ca8403)) (q (w 0x2aec3f785f902ea 0x1d0c0e088dc8407 0x178c3f985830406 0x1e6c3f78abb0cc2) (w 0x78c52f848f0fb2 0x237433789e48407 0x7043a187f312de 0x80c52686590f36))))) (q (q (q (q (w 0x7060f1848f14be 0x19bc3f184c70449 0x1d020e0c1c10fb2 0x1e643f387e5014e) (w 0x29c0e441e38fd2 0x23540f2852102a6 0x29e33a82010be6 0xf8c053816b0ffd)) (q (w 0x78c26386750d46 0x16243a140a78fb2 0x2d640b5c1eb0fde 0x19c40e080be8393) (w 0x70623e82ac817f 0x78e1ee83cf0b8d 0x1e620f2c3dd0845 0x1b82101c7930986))) (q (q (w 0x81629785310816 0x115c19d83230109 0x1f22042c47d0382 0x742119cb5511f6) (w 0x2dc2dc42638166 0xc52f87ba816f 0xfa2018c0570062 0x26cc3a1426f817e)) (q (w 0x1e143f9829505a2 0x9ce02b879b017e 0x2c140ea825b08b5 0x1c9c55b872d00de) (w 0x9cc3cd874304f2 0x15c33a80bf04de 0x4c439341d5891e 0x98413c877107d2)))) (q (q (q (w 0x2fc24786610b62 0x7563cd81d50e86 0x15c14a82d105e1 0x1fcc0ea80bf0f0a) (w 0x19b40c741d58f36 0x1f6406987aa831f 0x123c0ea8a4d0bf2 0x1f2a069c1d5031e)) (q (w 0x75406985f9000e 0x1bfc4ee857281a7 0x1e143b8822114ee 0xd14069418f817e) (w 0xb402b40d3891e 0x16ba069c0d3005b 0x96e06981d5817e 0x2fc3c280d31729))) (q (q (w 0x6c06981810fee 0xc3dd80b304b6 0x1f8a0c0c0b30fee 0x11f415c425b81a6) (w 0x2a2a130c0d300e6 0x10ca12ec70104ba 0x9ce12d850708ba 0x1d0c3f982a10f55)) (q (w 0x1bb44f2825b0f36 0x9ce13981850086 0x4c6098816d0315 0x79a0c5c0bf04e6) (w 0x96c3fb84c7017e 0x62e0c586670fb2 0xd4c45082971745 0x2e444f287f70d46)))))) (q (q (q (q (q (w 0x2fc3c2815f0cd2 0x62c33680d304b6 0x19a40e8418b8086 0x130c0bd41e78316) (w 0x291a0bdc5330a62 0x96c3dd87ab0986 0x1b940c581e70fb2 0x812139c0b30fe6)) (q (w 0x96c28387bb0986 0x62c13981e70fb2 0x9cc283815c84f3 0x79c3ec825b0986) (w 0x14e4103873a82bb 0x1c7c3c988df0ee2 0x2fc3c2827902ba 0x79c04d825b0a0e))) (q (q (w 0x1fcc22e818b04e6 0x21643c9415d8166 0x1aa4139c003040f 0x62c0f3815d0fee) (w 0x57606980bf0f0a 0x1a8c32f81010499 0x10c06987f70402 0x1f2a0c5c15d0f96)) (q (w 0x102c0eb415d82ba 0x170412d88a10f56 0x57403980b30262 0x1c7a0ebc0bf0316) (w 0x5ec102811b0986 0x96c069879b0a06 0x57405985c103ae 0x5760c586690fb2)))) (q (q (q (w 0x1eac3ec84c301b9 0x1cea06ec6690f76 0x79e3c987a50542 0x75c0ae86e501b9) (w 0x2cc3f9818b04b6 0x79c3e0415d8316 0x11b4102859483af 0x140c06981d70986)) (q (w 0x27920ebc25b0fb2 0x62c0ae80b30cce 0xa1c148823882bb 0x1dc411081a5028a) (w 0xaca0a2c0bf0f0a 0x17aa0c5c3e30496 0x116a0d2c7bb0986 0xe4c396823d160a))) (q (q (w 0x1534069815b017e 0x1fca0f3c06f092e 0x13e40c74201840a 0x3a20c7c0bf11e6) (w 0x1fdc14a825b107a 0x8163cd80bf0f0a 0x5e62fb852902f1 0x802102c6670409)) (q (w 0x96c07287d90a06 0x1f0408d817a8403 0x140c26182030e3e 0x1f6412d80d30402) (w 0x26343b8411b81ca 0x23cc27c80bf0f0a 0x15520bdc743017e 0x5ec2fc8ad30136))))) (q (q (q (q (w 0x12ac102815d017e 0x5ee2fc87ba8137 0x14944d4809904b9 0x94c1278665021a) (w 0x159c2b281630686 0x5745ab80d3017e 0x26610289e50956 0x124c33085830b4a)) (q (w 0x26e04d817b0f76 0x34c0a08669034d 0x23143b8414182ba 0x5745ab80bf0f0a) (w 0x5043ec809b0856 0x34c04f417b840a 0x204a04fc7d904b6 0x12c4062831d07ca))) (q (q (w 0x192c11389270352 0x43417481dd0a06 0x7fc09a8aa9049e 0x5ec04f80fd02d6) (w 0x10ac3fb80b313ca 0x26c21d80030986 0x2fc3c281410fb2 0x5741028b5704b6)) (q (w 0x75c04dc15d0fde 0x81405989e50cd2 0x2cc2f98098813f 0x1f6404f809b02ba) (w 0x34c05f84a30cd2 0xcaa04cc0b302ba 0x86438987390982 0x75c251818f02d2)))) (q (q (q (w 0x23cc12b824303d2 0x17cc4f2825b01a6 0x19a404d815d0166 0x1dc411084f9040a) (w 0x26605f87850132 0xc9204fc15d0fdd 0x63c053865d0bf6 0x81404d85f3070e)) (q (w 0x57405f87f70006 0x27c06980990d46 0x17cc1c386a31096 0x26c102815d01a6) (w 0x26604c87f70006 0x26c04c818116d9 0x26c18f815d040a 0x34c5aa409982ba))) (q (q (w 0x1f2c54e83d8813f 0x54c0af87d90f56 0x26404f809b01a6 0x1fda04fc20502ba) (w 0x1e1404f80b3020e 0x9ca04fc205017e 0xe340c687f70202 0x26405f87850166)) (q (w 0x98408d40a7813e 0x3f646987f2818b 0x26404f80a70189 0x9a04cc15d0136) (w 0x56c24b801b0316 0x2502013c09901a6 0x37404dc7f71722 0x9c0ae80e50fb2))))))) (q (q (q (q (q (q (w 0x27e3f9825b040a 0x94c03c89f70f95 0x1dc40ca81c902c6 0x1eec001842b118a) (w 0x2fc3c280e50fb2 0x8145ab825b01a6 0x2640ae809f09b2 0x29c10781e6814f)) (q (w 0x27e04c815d013e 0xc07286a9040d 0x2cc16387f7004e 0x1e140ae8099013e) (w 0x754013c0d3017e 0x43c2409981a6 0x86a053c0bf013f 0x28bc4c88289080a))) (q (q (w 0x192421a843900fa 0xb44441834b14ae 0x1d7c38a87530eae 0x11f45aa80a70ea2) (w 0x1e1412d82b90bf2 0x9c05f87f703e6 0x40ec407d81a6 0x9c12d80bf0f0a)) (q (w 0x2640bf807c814f 0x29a06ec0b304c6 0x5b405987f7031a 0x29e06e818501ba) (w 0x29c06ec0010ea9 0xc05f8785004e 0x34c51180b30fee 0x29e05f8785004e)))) (q (q (q (w 0x1fba080c0270eb9 0x1e42083c099030a 0x140c0bc871d12d2 0x254405f878504b6) (w 0x2640c285f900fa 0x295c3d5407d820e 0x1a8c33487d90f96 0x96c069807d07c6)) (q (w 0x41c04c85f9014e 0x14a203ec0a70fe6 0x1d8c064875313f6 0x614083807d0eae) (w 0x9c06980990bf2 0x61404c407d814e 0x1b8c26180048193 0x29c3f981010a0e))) (q (q (w 0x32407287d904b6 0x3243f787cb00fa 0x1fca002c07d0f76 0x9843dd407d814e) (w 0x312083c099000a 0x31600280c9014e 0x1fcc4de84ff0bd5 0x130c05380c50916)) (q (w 0x10ec06480e50fb2 0x316002810704b6 0x3141e181ef00f9 0x130c002802701a6) (w 0x10ec06480e50fb2 0x288a03ec10704b6 0x1403e848710ba 0x9c06980bf0f0a))))) (q (q (q (q (w 0x1e1435b8a22800b 0x1f605f80d3004e 0x2fc3c282cf0dad 0x29c3f980050ee2) (w 0x32600087f6818b 0x1d0c05f878500e6 0x1ce3cd8101018a 0x2fc06986bf0ec1)) (q (w 0x3163f78099004e 0x96c28181a50fe5 0x3943ec807d014e 0x1ce03980c50ac2) (w 0x1eac01585f70a51 0xa1c09f813d09b2 0x230c39380830102 0x1fcc5aa81650dfe))) (q (q (w 0x9c48880d30f96 0xb3c04c818700e6 0x96405f87850526 0x1dc412d80a70202) (w 0x1bfa002c79b000a 0x1e14393807f038e 0x9e0ba8771017e 0x2c0c148883d0fb1)) (q (w 0x2fc2d585af0e5a 0x153413887f70a56 0x9e01387ab000a 0x1e1421884c70491) (w 0x119c0b38507017e 0x25042eb85d50fde 0xf7a015c7f71436 0x5843c586310286)))) (q (q (q (w 0x1984581832504ba 0x17e4376865f1446 0x1424980bf0f0a 0x1fcc015874280e7) (w 0x19842c180730fb2 0x17e424986ed1082 0x14ac01387ab05e6 0x197a013c45d000a)) (q (w 0xae249800506da 0x9c0158a5f0f51 0x87c0614027800a 0x20f421b84b3050a) (w 0x1e1414e8a2f0d7a 0x12015c4c7017e 0x15c511407381ae 0x2fc26d878480fb))) (q (q (w 0x2fc0d6878480ff 0x124c3ae807f000a 0x1fe2fc800505e6 0x1d0c0b482670485) (w 0x1fc5a087270bf2 0x1dc416a8221000a 0x1cc3f780bf0f0a 0x1fba040c00505e6)) (q (w 0x20e00282f300e6 0x1f640b380670055 0x26a427f8b590cda 0x9440b18095075a) (w 0x1d0c4268583049e 0x21043fb85f70bf2 0x2eba015c0050926 0x20d44bb8975160e)))))) (q (q (q (q (q (w 0x2bcc1ad83ed0476 0x124c32f89f305fa 0x17e40028b41002e 0x19c01587f280cf) (w 0x297c3f180810106 0xbcc3e5807300fe 0x9e00280270f56 0x142d5883b03a1)) (q (w 0xac06c80d48057 0x19d403e4067800a 0x19c05f878503a2 0x9e3d580270056) (w 0xc01388eb03d5 0x1f6426185030057 0x19e00180570fc6 0x1e143ad86670191))) (q (q (w 0xc43ae4073817e 0x17c3a0407380e6 0x1417682410b0e 0x17e3f2802706e6) (w 0x1e143f480b30191 0xd2c02f88f5017e 0x1d6c3f287c90fce 0x3c202fc073004e)) (q (w 0xc43ab82170a1a 0xc63ec802700be 0x17e002869b1095 0x1f8c02f80670f75) (w 0x70c01340318062 0xc43fb84c70a06 0x11f442089050fb2 0x43af405f800a)))) (q (q (q (w 0x1f2a039c0bf0f0a 0x1f64013807314ae 0xc602f87f70062 0xdcc02f866716d9) (w 0xc441d8583004e 0xc603387bb000a 0x33c018884d01c9 0x17e018802706e6)) (q (w 0x1e1402f80631705 0x1fdc0138373017e 0xc202fc0310cd2 0x2a9a02fc05f0cda) (w 0x33453a866d0bde 0x9c1b9845508a2 0x17c34c83e30cd2 0x18e01880e5000a))) (q (q (w 0x2fc3c2848f1445 0xc4072805f1646 0x137c5114067800a 0x2fc3c2806700c6) (w 0xc402f80e51646 0x19c32d4031800a 0x17c00286990062 0x1c5401b89808063)) (q (w 0x2fc3c280010eae 0x2132000cb550062 0x2fc3c28a230b42 0xc423e8907000e) (w 0x1e0138373000a 0x288a01bc4bb0d11 0x2fc3c2826f0cb2 0x43fb405f8062))))) (q (q (q (q (w 0x61455c83070ee2 0x1402f816d0b42 0x1c92000c0070062 0x413140078466) (w 0x1fdc00180dc80bf 0x18e00080bf0f0a 0x18c0188ab903a9 0x21542244063800a)) (q (w 0x17c002869b0062 0x18c02b80010006 0x1940154001817e 0x1fdc334834d0fc6) (w 0xe01687bb0006 0x1f64015ca9d004d 0x14001877b0f96 0x50c5938238805b))) (q (q (w 0x237c3b8825d0c62 0xb439487e50f9a 0x2d540898699122e 0x1f6452f80b30fee) (w 0xc000877b0086 0x1dec3ec807b000a 0xea016c0050006 0xb400280030cda)) (q (w 0x297c5aa88b6805b 0x9c22e80050006 0xc52f87e28063 0xc94032403b800a) (w 0x297c05f8b55109a 0x10e27f80050006 0x1f443e4840b0ff1 0x4bc425858303fa)))) (q (q (q (w 0xdcc333868f1076 0x40018a5f004e 0x70a02bc02d000a 0xb4c3ec805f898e) (w 0x1fdc02180270fc6 0x27402b802d14be 0x1400185610062 0xdcc3e5884d0b62)) (q (w 0x15840168003004e 0x73c3f940318062 0xb452f80270fc6 0xb4a031c0050006) (w 0xb43f94065805a 0x1f6426388eb00cf 0x15c3fb87e300ca 0x297c013804300c6))) (q (q (w 0x2742b080050006 0x1fdc0f0811680c7 0x159c02b861f038a 0x10c2fb86011466) (w 0xc4322809d0ac2 0x1d1c20583730f62 0x297c0318741005a 0xc601380050006)) (q (w 0x1f6458181cf0e49 0xc52f80270056 0xb43f980050002 0x20bc11f402b8062) (w 0x16c0e0801b0332 0x19843e5872700de 0xc40158a130cbe 0xc52f802706e6)))))))) (q (q (q (q (q (q (q (w 0x153200dc0050002 0xc01383730b62 0x6c0c38561005a 0x61c2b085b08057) (w 0xb401383730036 0x73c50986608063 0x9c3f987250062 0xb4002800314be)) (q (w 0x268c08b402b8056 0x17dc20587b70692 0x163c01687d10f92 0x6c013802b001e) (w 0x20ec3fb884d16aa 0x3e002800314be 0xb451981d30071 0x21345aa801b0b1e))) (q (q (w 0xd2c002800314be 0x3c0e78027001e 0x26d4519402b804e 0x21345aa800f0056) (w 0xb4002800314be 0x9c00d858f0ac2 0x158400d81870b62 0x3e016802706e6)) (q (w 0x140018a5f16a9 0x2c340a28ba08037 0x17a416a80cd1506 0x43c3368b770ee2) (w 0xc9452683650aea 0x210428187d91606 0x11f442689a9105a 0x1e1427f803b0036)))) (q (q (q (w 0xc0028001017e 0x2c345e5401b805a 0x5240ab802503ca 0x1e143b882d5028a) (w 0xd945d2884d0aea 0x43c0428071012e 0x2fc098802d149a 0x11f40138373000a)) (q (w 0x171a015c0030002 0xac33981e3144e 0x5240ab802503ca 0xd942ba8ba5028a) (w 0x25c16a80710ae2 0x29340878771010a 0xdcc05f87850262 0x2104426802d004e))) (q (q (w 0x14000800308fa 0x1fba015c00f0fde 0x440fa400f801e 0x9c1b9800f02be) (w 0x1fdc016800314be 0x19c33680050cd2 0x14347809a8023 0xec01680110fb2)) (q (w 0x1452f81cc8063 0x2fc0078131005a 0x3f201cc0010006 0x279445080391722) (w 0x9c1b9803b005a 0x3c01888550062 0x1f2c06887268063 0x44033840b0e86))))) (q (q (q (q (w 0xb401383731142 0x2fc098802b030a 0x1f8c00780030002 0xe6001800514be) (w 0xd0c03c80db0e15 0x1f64016894f14a6 0x1c045d280110a42 0x14018818514be)) (q (w 0xdcc01c85f10c6e 0x3c098802b004e 0x1f2c0008003017e 0x17c01340398056) (w 0x6c3fb80110fb2 0x1c01680310cce 0x3c098802b14be 0x443ec8001017e))) (q (q (w 0xe43b880050006 0x2cec001c7f50003 0x2ecc32940058ee2 0x3e0008808800f) (w 0x12a2008c001094d 0x4250401b8002 0xae0008522804f 0x2d4a016c001026d)) (q (w 0x42c840318002 0x600085928073 0x3bc0cf822f1261 0x12fc3ec403b82ee) (w 0x542d1803a8087 0x15e4148a588077 0x302202dcba70005 0x1a54027405f86e6)))) (q (q (q (w 0x18e2d18b2c809f 0xb02032c5a300ed 0x16a40d540678d2a 0x1de21580b480e7) (w 0xa203dc3bd0b69 0x15042134029891a 0x1fe2cd80e280fb 0xc2028c69d00a1)) (q (w 0xea43ec4031801e 0x20e28e87d88103 0x1f62042c3b30fb1 0x138c3ec409789c2) (w 0x26e28a87d88133 0x1f62053c51f0fb1 0x13a43ec40b38756 0x2fe27287d8816b))) (q (q (w 0x1f62062c3af0fb1 0x12ac29240c98196 0x33628c868a8197 0x33e56081f71361) (w 0x26f2054c59b0151 0x346048880f0532 0x20e05380830065 0x34e417841b089d)) (q (w 0x35620b809b0a9d 0x19206bc1251051 0x8540fc839b0c12 0x6c2032c0530b52) (w 0x106c17281bb15ea 0xb0c15a88650b9e 0x257a06cc69d1086 0x12244b340db8586)))))) (q (q (q (q (q (w 0x1a4c06d40dd811e 0x24a06dc21510ca 0x48406e406580ca 0x1a2408481ba8127) (w 0x1a4c17d82e505d6 0x36606c838a81bb 0x20a4056851b1671 0x8541c58af100a2)) (q (w 0x18cc5d240518b3a 0x6742d4801881c7 0xbc13640e58336 0x4340f682e8805f) (w 0x5bc55782530336 0x3c60b7863081df 0x1c40128159029d 0xb14396823b0472))) (q (q (w 0x9f439340258006 0x4cc00180718f36 0x40619c823481fb 0xc083c9c50c9d) (w 0x9427a806f0202 0x2e40c882108203 0xcdc2a8804b01d6 0x1cb4080815508b2)) (q (w 0x3f40028ab700de 0xc038802509ea 0x160c596805e800b 0x17e0aa80ee804b) (w 0x194a05cc2f70d21 0x195a002c003000a 0x943d640eb8072 0xa012c58b165a)))) (q (q (q (w 0x7c01f40ef8ca6 0xfe2c180ae803f 0x1b0c35289bb01ed 0x31c0ef89ab0d9a) (w 0x248411882870272 0xb4414988bd01ce 0x10ec4738785043a 0x19ac4a8875d13b2)) (q (w 0x16001879b000a 0x1dc2063c2470005 0x239c13287270076 0x193c000879b0ca6) (w 0x193a063c003018e 0x31c01840e7801e 0x3de02d8652818f 0x194a07ec0230005))) (q (q (w 0x1e6c597874304f6 0x194a080c0c701fa 0x133402c410993b2 0x29439340598856) (w 0x239c3278b0f1812 0x43e06889b0821b 0x40407e810d018d 0x1e001879b000e)) (q (w 0x3f600385e112a1 0xc641d1837900f5 0x10ac21f84b10a5e 0x1eec3f884c30c9e) (w 0x186400380050fc6 0xc4a880fd018e 0x25fc32940058cce 0x1a5415f80450e5a))))) (q (q (q (q (w 0x1fc2003c0f7000a 0xb9418681fd0bea 0x2fa41ed832906de 0x8ec20680e3037e) (w 0x1fcc329897f1776 0xafc382872d0b92 0x3c34a84ed0cd6 0x29ac0028667000e)) (q (w 0x2d9a003c007001e 0x1c140f2840d0002 0x1c23c8005167e 0x240c0a6404589da) (w 0x65a03dc0cd08f2 0x2d2403e8381071e 0x3aa03ec12b0aa6 0x1ec28d837d1072))) (q (q (w 0x4b423c807d00b6 0x1434a804500b6 0x1c23c84511592 0x4327400789da) (w 0x1c1238063008b 0x3cc0ed400781ce 0x1f6123800500f7 0x1514451835d072d)) (q (w 0x7fc382870b0a86 0x2a04544801701da 0x18c07081290256 0x91c03e8897010e) (w 0x1c0028695057e 0x1e42bf8246800f 0x1d7413b8a530e4e 0x254400380450f96)))) (q (q (q (w 0x1e07380050ca6 0x193c2c1822d0071 0xa32003c00701ce 0x30c1d185bf0e92) (w 0x1dc2ae81cb0d56 0x1bdc165805913a2 0x1d0a00bc21d0a1a 0x2e4c51d405988d6)) (q (w 0x3cc1234077800a 0x1e60ed800501ee 0x2724557801f0415 0x22ec3ae401f88f6) (w 0x28f4524407d8e4e 0x24e048881f0126 0x16143f78a670089 0x5401f80888187))) (q (q (w 0x5dc32785830072 0x542c287ee802b 0x1f406187851446 0x1e03c8007000a) (w 0x1e40738bb91659 0x1c9c4678742802b 0x91a000c0150002 0x11400280158092)) (q (w 0x63f980070002 0x3dc00140078006 0x1c2ce8b2d0073 0x49416f8312807f) (w 0x1f621580c080f3 0x1eec03e866b0371 0x1f64a8803f0cce 0x121403381bd04e9))))))) (q (q (q (q (q (q (w 0x226002812b01b6 0xbe12a802f10ed 0xbc03b88ab0179 0x11e45648a9708a2) (w 0x13c044807d09da 0xfc00280070d26 0x302459a875c805f 0x13e01f80070156)) (q (w 0x1f8c28184c30a61 0x8543498315022a 0x1eec0178007000a 0x16a434988731086) (w 0x1c0278005042a 0x24c032404f92a2 0xc01f80a280ef 0x1a4c02780db00ee))) (q (q (w 0x2bca027c005000e 0x7c2d489f312ba 0xfc10a80390146 0x14003804f0d26) (w 0xd1c449401f8006 0x16ec1e980b10c7e 0xc4c4218685136e 0x1f60028693061a)) (q (w 0xc5443b8685136d 0xb9406580dd08de 0x3fc4a8866b0d26 0x344002847f00fa) (w 0x36c23f807700fa 0x7c00282150d26 0x1c01f802f009e 0x12408780dc803f)))) (q (q (q (w 0x56427885b9016e 0x219411d86890472 0x211c3358a71020a 0x1434982bf1122) (w 0x13200fc007003e 0x2f22017c12b01b2 0xfe3e58b570862 0x13600282bf0171)) (q (w 0x1415a82db0dd5 0xfe2b0803e809f 0x2d2c4328b9305dd 0x7c01f82bf062a) (w 0x13c00282150d26 0x2ee42b08667000e 0x2cbc3f7800312a2 0x210c01b403f800e))) (q (q (w 0x1a4c2d4887300ca 0x219406e8005042a 0x2244538866b020a 0x1434982bf108e) (w 0xde003803f0072 0x24240028693005d 0x10c40038037007e 0x7c3e589510a1a)) (q (w 0xbe33585af003f 0x1a4c39689830489 0x3201bc005057e 0x166c03f834f015e) (w 0x1b12006c005003e 0x7c127830d0426 0x1404382bf0d26 0xbe400681068073))))) (q (q (q (q (w 0x1c0178037003e 0x9a4329400d8006 0x3400f87430ee2 0x5c3e5400d8006) (w 0x3044b589c50902 0x1eec3c2842b043a 0x34335801f0eba 0x7c3a187f10e4e)) (q (w 0x19c07d8402802f 0x4ac00f875d13fe 0x1d0c0068005002e 0xf200bc951003e) (w 0x2c3c4e28829083a 0x5c001402f8b06 0x2712003c0070cce 0x5e2c18b0f045a))) (q (q (w 0x2714017848d1769 0x142768695003e 0xd402c8654805f 0x4017801f000a) (w 0x1e001800d000e 0x2ddc03086091515 0x1d44f98a811512 0x12d400f8039112e)) (q (w 0x6ba017c4f3000a 0xe403a82dd1476 0x18c201ac005057e 0x21c01a80ed0d8a) (w 0x6cc54b84b5003e 0x195201ac0050e0a 0x10ac0a887cb002e 0xd200bc74304fe)))) (q (q (q (w 0x1c9c00b8771005e 0x425a804d0f76 0x1c4a88005003e 0x22ba000c003001a) (w 0x1fda002c2150b3a 0x1e402b40078002 0x16c4ff869d042a 0xc3ae865313b2)) (q (w 0x14c12f838a801b 0x27644ff878d064e 0x28c3ae8c030ca6 0xfc2006c003001a) (w 0xc8200bc4d30456 0x1cc3e587e316aa 0x5c4ff82770e4e 0x1fdc5a787e30eba))) (q (q (w 0x194c02d800d13b2 0x2cca006c7bb0002 0x640bb805705be 0x24ac3f74005800a) (w 0x1d743d589ff000a 0x3432989d900b6 0x18c4ff40058006 0x91c3ae865300b6)) (q (w 0x160028031000a 0x364ff8a67013d 0x2bc2002c0050005 0x16742e480130c06) (w 0x6d43778578802f 0x172400981890c06 0xbe000874a803f 0x1e8a018c0010e61)))))) (q (q (q (q (q (w 0x43bc40358002 0xe600085ee806f 0x2c1201ec0010591 0x4004403f8002) (w 0x3544f983128003 0x131c3dc40098d3a 0xd6c4f989c8809b 0x16a402a404f86ae)) (q (w 0x16c00280a30e4e 0x3bc4ff827713b2 0x265a002c0030eba 0x3bc002805b165e) (w 0x1ee2002c0e70006 0x14e4a086790996 0x194c02d800d0009 0x42400180070eba))) (q (q (w 0x20c23740058006 0x3623d8b93009e 0x2cfc05a80bf1119 0xff202ac00500de) (w 0x255c31f4057810a 0x1a7403c85c90026 0x27ca02cc00500ea 0x4a404c814701aa)) (q (w 0x86002869d0042 0x16e18480d711ad 0x892030c1770151 0x2d7c0854065969e) (w 0x26c4560817d10d6 0x132c0264067800a 0x142ce8182809b 0x18f437789cc80e7)))) (q (q (q (w 0x167410a8af1036a 0xd0406540758c06 0x144037808b0232 0x142ce806908fe) (w 0x6402f8a2a80a3 0x5dc58c801d1662 0x181402b401d800a 0x22345408bae80af)) (q (w 0xff401c83d1018a 0x1402b82150c7a 0x10c023823a8073 0x89433d84c10522) (w 0x15c009803907ea 0x11dc04a8033082a 0x16a45c9800d0106 0x360028093009e))) (q (q (w 0x103420c83390295 0x18f201cc00508f6 0x1c2a02bc4150c0a 0x17244a0405f914e) (w 0x1343f1822500ae 0x16a4027800d0072 0x28c5c9805f042a 0x3cc051400d85f2)) (q (w 0x2874002800d0073 0x28a006c00d0ca6 0xca026c0050092 0xd5438589f30206) (w 0x38c0598b930652 0x103405f833908b2 0x2cc1944033800a 0x3941c4816f174a))))) (q (q (q (q (w 0x114401982370346 0x8542d4833908b2 0xce002840d017e 0xcc00d80f10341) (w 0x6e002840d017e 0x6c027c0e900c9 0x6e17c800d009a 0x17e393827f0e85)) (q (w 0x19f4148883310f9 0x8542ef805713e6 0x160c6048225098e 0x6c28184c70c9e) (w 0x1eea02bc0051306 0x1c9c52980a11416 0x194c3f180570f96 0xbe4006801b009a))) (q (q (w 0x76c01c8004801b 0x21bc002400d801a 0x8ec17d82508037 0x20402180470fae) (w 0x8410a80090036 0x34c0c9401b800a 0x8340de4021800a 0x444175882f0836)) (q (w 0x4ac1c581930042 0x20ba010c005090a 0x4ac0c98009012e 0x28a004c005042a) (w 0x6a019c0090066 0x24dc44889f30136 0xcc19f80090d3a 0x26006821500b2)))) (q (q (q (w 0x140b9848d0145 0x6c57c87ba8037 0x34004821500b2 0xb940fd86c68013) (w 0x14417891b11ae 0x140048038801b 0xbe43298009143a 0x6e02f86528013)) (q (w 0x28a004c009000d 0x194c038800500da 0x1c432940338012 0x240198b708073) (w 0x2c5c39d4033800e 0xbe2021c7370e82 0x9ec01740338066 0x294051402f806a))) (q (q (w 0x2401c80050066 0xcc2b786528067 0x2600480230012 0x17c597807f020d) (w 0xce0048653165e 0x2c6400e86650159 0x19a00ec0611262 0x1994492809110a2)) (q (w 0x740a789b1019e 0x7601980090ca6 0xd6021827b0f35 0x5f4054833b0059) (w 0x1c0401e803f0016 0xd4037872d156e 0x2cbc0178223029e 0x7432980330012))))))))) (q (q (q (q (q (w 0x433c400b800a 0x2d7c2608359139a 0x23408880bb0a96 0x37c05782090246) (w 0x166c20e849b069e 0x53c0178107000a 0xcc0048b2f0016 0x14402a40018ca6)) (q (w 0x762ce88868017 0x2d7c02580530191 0x14c053402d800a 0x3e4016836508ee) (w 0x1242ce801f003a 0x47a00ec005042a 0x1a00fc00502e2 0x15e200ec01f003a))) (q (q (w 0x7404780f51052 0x4010800b0b3a 0x9ac018400b8012 0x2c50e401d806e) (w 0x41a005c6530002 0x2c00fc97f01e6 0x2e00286530002 0x3cc32980011439)) (q (w 0x1cb2010c0050002 0x1cc0098005126e 0x1412016c009000e 0x49c15e80bb14fa) (w 0x167403a85df00d6 0x1a017c005042a 0xb4013802f00ca 0x2401080010016)))) (q (q (q (w 0x863298001143a 0x28b441481110055 0x64c417841b07ae 0x1674024805d0716) (w 0x9e002869d042a 0x5e00b893700b5 0xf7409280110379 0x190c414800d00d2)) (q (w 0x5c00c813b0c82 0x8434e8027003a 0x24329859d042a 0x26002800b0002) (w 0x24000801f0ca5 0x194c0008c0b000a 0x91a004c0e70003 0x1ec004800100c6))) (q (q (w 0x4123400b800a 0x4022800b001b 0x2401d800c8017 0x2c605800b0002) (w 0x194c00580710ca6 0x6329800b0ade 0x64c027400983e2 0x1400082af0722)) (q (w 0x3633780008017 0x2c006801315f1 0x1400083910f76 0x1fc17c400b800e) (w 0x41c002800b01e6 0x1400a800b8016 0x92005c00b008a 0x4743dd40118b06))))) (q (q (q (w 0x1b400ac619013a 0x5e00280090016 0x193a00cc00b0045 0x6400b80118022) (w 0x140208014802f 0x260038009002e 0x166c06f82e31239 0x2400c800105f2)) (q (w 0x12004c009020e 0x260c0024015855e 0x7615b8004802f 0x39a002c2290009) (w 0x24022401f8012 0x2401d80108043 0x64010801f0016 0x24e40db828e8013))) (q (q (w 0x2416d887d1726 0x4002801d002a 0x3400b802903b6 0x3c0048001003a) (w 0x163278c09161e 0x2e329800900e1 0x2be40f84005800a 0x1eec00680130002)) (q (w 0x76a002c007000a 0x24002800114ce 0x2400d40018016 0x30002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h50 h58 h59 h63 h64 h92 h114 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1170,Z2016,(R u63 Z2823 63)⟩,⟨Z490,Z1428,Z2254,(R u125 Z3187 125)⟩,⟨(R u71 Z714 71),Z1623,Z2383,Z3756⟩,⟨(R Z945 u67 67),Z1826,(R (R Z2646 u113 113) u123 123),Z4080⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1229 57),(R Z2060 u72 72),Z2887⟩,⟨Z530,Z1492,Z2270,(R Z3313 u127 127)⟩,⟨Z771,(R u1 Z1656 1),(R Z2429 u127 127),Z4022⟩,⟨(R Z1002 u92 92),Z1860,Z2682,Z4098⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1321 u92 92) u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2910⟩,⟨(R Z579 u92 92),Z1522,Z2329,Z3378⟩,⟨(R u1 Z811 1),(R (R Z1745 u66 66) u114 114),Z2473,Z4040⟩,⟨(R u6 Z1069 6),(R u6 Z1921 6),(R (R Z2722 u61 61) u181 181),Z4119⟩⟩,⟨⟨Z450,Z1380,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u6 Z653 6),Z1571,Z2357,Z3500⟩,⟨(R (R Z897 u66 66) u114 114),Z1783,Z2594,Z4058⟩,⟨(R u7 Z1116 7),Z1958,Z2787,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1194,Z2025,Z2838⟩,⟨Z503,(R (R Z1451 u61 61) u157 157),Z2258,(R Z3210 u122 122)⟩,⟨(R u71 Z723 71),Z1633,(R u63 Z2390 63),Z3817⟩,⟨Z954,Z1834,Z2654,Z4085⟩⟩,⟨⟨(R u7 Z296 7),Z1269,(R u57 Z2067 57),Z2892⟩,⟨(R (R Z550 u44 44) u140 140),Z1499,Z2274,Z3319⟩,⟨Z781,(R (R Z1687 u105 105) u113 113),(R Z2434 u127 127),Z4026⟩,⟨Z1015,Z1880,Z2692,Z4105⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1347 u59 59) u155 155),Z2154,(R u57 Z2928 57)⟩,⟨(R Z602 u5 5),Z1531,Z2334,Z3385⟩,⟨(R (R Z840 u89 89) u113 113),Z1752,Z2482,Z4045⟩,⟨(R u6 Z1077 6),(R Z1926 u166 166),Z2753,Z4124⟩⟩,⟨⟨Z457,Z1384,Z2201,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u70 Z670 70),(R Z1584 u127 127),Z2362,Z3524⟩,⟨Z907,(R Z1794 u67 67),(R Z2617 u179 179),Z4066⟩,⟨(R u71 Z1139 71),(R u71 Z1988 71),(R Z2800 u114 114),Z4143⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1202,Z2038,(R Z2853 u127 127)⟩,⟨Z510,Z1481,Z2262,Z3304⟩,⟨(R u71 Z732 71),Z1637,(R u63 Z2401 63),Z3868⟩,⟨Z980,Z1839,Z2664,Z4090⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1292 u58 58) u154 154),(R u57 Z2076 57),Z2898⟩,⟨Z554,Z1509,(R (R Z2297 u61 61) u173 173),Z3325⟩,⟨(R Z789 u72 72),(R (R Z1718 u2 2) u50 50),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4030⟩,⟨Z1035,Z1890,(R Z2696 u114 114),Z4109⟩⟩,⟨⟨Z431,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u6 Z635 6),(R u63 Z1538 63),Z2340,Z3417⟩,⟨(R (R Z868 u2 2) u50 50),Z1763,Z2486,Z4050⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),Z2761,Z4128⟩⟩,⟨⟨Z466,Z1388,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u70 Z677 70),(R (R Z1609 u64 64) u160 160),Z2369,Z3633⟩,⟨Z928,(R Z1798 u67 67),Z2626,(R (R Z4070 u50 50) u114 114)⟩,⟨(R u71 Z1148 71),(R u71 Z1997 71),Z2806,(R (R Z4148 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1213 u72 72),Z2049,Z2859⟩,⟨(R Z522 u67 67),Z1487,Z2266,Z3308⟩,⟨Z752,(R u1 Z1647 1),Z2413,Z4018⟩,⟨Z993,Z1848,Z2678,Z4094⟩⟩,⟨⟨(R u1 Z373 1),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2083 57),Z2906⟩,⟨(R Z574 u92 92),Z1513,(R u125 Z2305 125),Z3372⟩,⟨(R u1 Z798 1),Z1730,Z2467,Z4036⟩,⟨(R Z1054 u69 69),(R u6 Z1912 6),Z2706,Z4115⟩⟩,⟨⟨Z440,Z1376,(R (R Z2168 u105 105) u122 122),Z3095⟩,⟨(R u6 Z647 6),(R u63 Z1550 63),Z2346,Z3446⟩,⟨Z882,Z1775,(R u57 Z2503 57),Z4054⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),(R Z2776 u50 50),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨Z474,Z1392,Z2250,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z691 7),Z1615,Z2377,Z3670⟩,⟨Z935,Z1811,(R (R Z2641 u113 113) u123 123),Z4075⟩,⟨(R u71 Z1155 71),(R u71 Z2003 71),(R u63 Z2815 63),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4163,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1174,Z2017,Z2833⟩,⟨Z493,Z1433,Z2255,(R u125 Z3193 125)⟩,⟨(R u71 Z717 71),Z1627,(R u63 Z2385 63),Z3765⟩,⟨(R Z947 u67 67),Z1828,Z2647,Z4082⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1231 57),(R Z2061 u72 72),Z2888⟩,⟨Z533,Z1494,Z2271,(R Z3314 u127 127)⟩,⟨Z772,(R u65 Z1670 65),(R Z2431 u127 127),Z4023⟩,⟨(R Z1003 u92 92),Z1866,Z2683,Z4100⟩⟩,⟨⟨(R Z391 u137 137),(R (R Z1344 u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2911⟩,⟨Z590,Z1523,Z2330,Z3380⟩,⟨(R u65 Z821 65),Z1746,Z2474,(R (R Z4041 u50 50) u114 114)⟩,⟨(R u6 Z1071 6),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181),Z4120⟩⟩,⟨⟨Z451,Z1381,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3103 u92 92) u123 123)⟩,⟨(R u70 Z661 70),Z1572,Z2359,Z3505⟩,⟨Z898,Z1784,Z2610,Z4059⟩,⟨(R u7 Z1122 7),(R u7 Z1965 7),Z2788,(R (R Z4140 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1196,Z2028,Z2839⟩,⟨Z504,(R (R Z1453 u61 61) u157 157),Z2259,Z3301⟩,⟨(R u71 Z726 71),(R Z1634 u92 92),(R u63 Z2392 63),Z3823⟩,⟨Z967,Z1835,Z2655,Z4086⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1272,(R u57 Z2070 57),Z2893⟩,⟨(R (R Z551 u44 44) u140 140),Z1500,Z2276,Z3320⟩,⟨Z784,Z1695,Z2435,Z4027⟩,⟨Z1017,Z1883,Z2693,(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1348 u59 59) u155 155),Z2156,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z619,Z1532,Z2335,Z3388⟩,⟨Z845,Z1754,Z2483,Z4046⟩,⟨(R Z1079 u150 150),(R u70 Z1935 70),Z2755,(R (R Z4125 u50 50) u114 114)⟩⟩,⟨⟨Z459,Z1385,Z2203,(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u70 Z673 70),(R Z1586 u127 127),Z2366,Z3602⟩,⟨(R Z921 u3 3),(R Z1795 u67 67),(R (R Z2618 u59 59) u179 179),Z4067⟩,⟨(R u71 Z1142 71),(R u71 Z1991 71),(R Z2801 u114 114),Z4144⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1204,Z2040,(R Z2854 u127 127)⟩,⟨Z516,Z1482,Z2263,Z3305⟩,⟨Z735,(R Z1638 u92 92),Z2409,Z4015⟩,⟨Z981,Z1841,Z2665,Z4091⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1293 u58 58) u154 154),(R u57 Z2078 57),Z2902⟩,⟨Z557,Z1510,(R (R Z2299 u61 61) u173 173),Z3327⟩,⟨(R Z790 u72 72),Z1720,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032⟩,⟨Z1037,Z1892,(R Z2697 u114 114),Z4111⟩⟩,⟨⟨Z433,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2165 u105 105),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u6 Z638 6),(R u63 Z1541 63),Z2341,Z3427⟩,⟨Z872,(R Z1769 u3 3),Z2487,Z4051⟩,⟨(R u70 Z1097 70),(R u70 Z1944 70),Z2762,Z4129⟩⟩,⟨⟨(R Z468 u66 66),Z1389,(R (R Z2220 u105 105) u123 123),(R (R u125 Z3155 125) u127 127)⟩,⟨(R u70 Z679 70),(R (R Z1610 u64 64) u160 160),Z2371,Z3635⟩,⟨Z929,Z1799,Z2627,Z4071⟩,⟨(R u71 Z1150 71),(R u71 Z1999 71),Z2807,(R (R Z4149 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1220 57),Z2051,(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z526 u67 67),Z1488,Z2267,Z3309⟩,⟨Z758,(R u1 Z1650 1),Z2415,Z4019⟩,⟨(R Z998 u92 92),Z1849,Z2679,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z376 1),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2117,Z2907⟩,⟨(R Z576 u92 92),Z1518,(R u125 Z2316 125),Z3373⟩,⟨(R u1 Z802 1),(R (R Z1742 u66 66) u114 114),Z2468,Z4037⟩,⟨(R Z1056 u69 69),(R u6 Z1915 6),Z2707,(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨(R Z442 u2 2),Z1377,(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z648 6),Z1561,Z2348,Z3472⟩,⟨(R (R Z894 u66 66) u114 114),Z1777,(R u57 Z2505 57),Z4055⟩,⟨Z1105,(R u70 Z1950 70),Z2781,Z4134⟩⟩,⟨⟨Z478,Z1393,Z2251,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z694 7),Z1616,Z2379,Z3690⟩,⟨Z937,(R (R Z1821 u44 44) u164 164),(R (R Z2642 u113 113) u123 123),Z4077⟩,⟨(R u71 Z1156 71),(R u71 Z2004 71),(R u63 Z2817 63),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4165,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1176,Z2022,Z2835⟩,⟨(R Z500 u3 3),Z1434,Z2256,(R u125 Z3194 125)⟩,⟨(R u71 Z720 71),Z1628,Z2387,Z3769⟩,⟨(R Z950 u67 67),Z1830,Z2652,(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1232 57),(R Z2062 u72 72),Z2889⟩,⟨Z539,Z1496,Z2272,Z3317⟩,⟨Z775,(R u65 Z1673 65),(R Z2432 u127 127),Z4024⟩,⟨Z1004,(R Z1874 u5 5),Z2690,Z4102⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1345 u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z596,Z1525,Z2331,Z3382⟩,⟨(R u65 Z824 65),Z1748,Z2476,Z4042⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),(R u125 Z2735 125),Z4121⟩⟩,⟨⟨Z453,Z1382,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u70 Z664 70),(R Z1582 u127 127),Z2360,Z3517⟩,⟨Z900,Z1786,(R (R Z2615 u59 59) u179 179),Z4063⟩,⟨(R u7 Z1124 7),(R u7 Z1971 7),Z2793,Z4141⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1198,(R Z2033 u8 8),Z2844⟩,⟨Z506,(R (R Z1454 u61 61) u157 157),Z2260,Z3302⟩,⟨(R u71 Z729 71),(R Z1635 u92 92),(R u63 Z2394 63),Z3854⟩,⟨(R Z975 u148 148),Z1836,Z2656,Z4087⟩⟩,⟨⟨(R u71 Z311 71),Z1275,(R u57 Z2072 57),Z2894⟩,⟨(R (R Z552 u44 44) u140 140),Z1502,Z2280,Z3321⟩,⟨(R Z786 u72 72),Z1704,Z2450,Z4028⟩,⟨Z1022,Z1886,(R Z2694 u114 114),Z4107⟩⟩,⟨⟨Z421,Z1365,Z2158,Z3052⟩,⟨(R Z627 u69 69),Z1534,Z2336,Z3412⟩,⟨Z847,Z1757,Z2484,Z4048⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),Z2756,Z4126⟩⟩,⟨⟨Z460,Z1386,Z2214,(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u70 Z674 70),Z1587,Z2367,Z3613⟩,⟨Z925,(R Z1796 u67 67),(R (R Z2619 u59 59) u179 179),Z4068⟩,⟨(R u71 Z1144 71),(R u71 Z1993 71),(R Z2802 u114 114),Z4145⟩⟩⟩,⟨⟨⟨Z187,Z1207,Z2043,(R Z2856 u127 127)⟩,⟨Z519,Z1485,Z2264,Z3306⟩,⟨Z739,(R Z1639 u92 92),Z2410,Z4016⟩,⟨Z987,Z1846,Z2666,Z4092⟩⟩,⟨⟨Z368,(R (R Z1294 u58 58) u154 154),(R u57 Z2080 57),Z2903⟩,⟨Z560,Z1511,(R (R Z2301 u61 61) u173 173),Z3353⟩,⟨Z792,Z1721,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4033⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R Z2699 u114 114),Z4113⟩⟩,⟨⟨Z434,(R (R Z1373 u92 92) u123 123),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨(R u6 Z641 6),(R u63 Z1547 63),Z2343,Z3441⟩,⟨Z873,Z1773,(R u57 Z2499 57),Z4052⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),Z2767,Z4130⟩⟩,⟨⟨(R Z469 u66 66),Z1390,(R Z2221 u123 123),Z3158⟩,⟨Z686,(R (R Z1612 u64 64) u160 160),Z2372,Z3641⟩,⟨Z931,Z1800,Z2630,Z4073⟩,⟨(R u71 Z1152 71),(R u71 Z2000 71),(R u63 Z2808 63),(R (R Z4150 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1223 57),Z2054,(R (R Z2881 u64 64) u184 184)⟩,⟨Z527,Z1490,Z2268,Z3310⟩,⟨(R Z760 u8 8),(R u1 Z1653 1),Z2419,Z4020⟩,⟨(R Z999 u92 92),Z1850,Z2680,Z4096⟩⟩,⟨⟨(R u1 Z377 1),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2124,Z2908⟩,⟨(R Z577 u92 92),Z1519,(R u125 Z2318 125),Z3375⟩,⟨(R u1 Z804 1),(R (R Z1743 u66 66) u114 114),Z2470,Z4038⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),Z2710,Z4117⟩⟩,⟨⟨(R Z443 u2 2),Z1378,Z2170,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u6 Z650 6),Z1565,Z2351,Z3491⟩,⟨(R (R Z895 u66 66) u114 114),Z1778,(R u57 Z2506 57),(R (R Z4056 u50 50) u114 114)⟩,⟨Z1110,(R u70 Z1951 70),Z2782,Z4136⟩⟩,⟨⟨Z481,Z1394,Z2252,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z697 7),Z1617,Z2381,Z3696⟩,⟨Z939,(R (R Z1824 u44 44) u164 164),(R Z2643 u113 113),Z4078⟩,⟨Z1163,Z2005,(R u63 Z2820 63),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1181,Z2023,Z2836⟩,⟨Z501,(R (R Z1450 u61 61) u157 157),Z2257,Z3200⟩,⟨(R u71 Z721 71),Z1629,(R u63 Z2388 63),Z3816⟩,⟨Z951,Z1833,Z2653,Z4084⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1235 57),(R Z2063 u72 72),Z2890⟩,⟨(R (R Z549 u44 44) u140 140),Z1497,Z2273,Z3318⟩,⟨Z777,(R u65 Z1679 65),(R Z2433 u127 127),(R (R Z4025 u50 50) u114 114)⟩,⟨Z1013,Z1879,Z2691,Z4103⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1346 u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z599,Z1526,Z2332,Z3384⟩,⟨(R u65 Z830 65),Z1751,Z2477,Z4044⟩,⟨(R u6 Z1076 6),(R u6 Z1925 6),(R Z2749 u113 113),Z4123⟩⟩,⟨⟨Z454,Z1383,(R (R Z2196 u59 59) u171 171),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u70 Z667 70),(R Z1583 u127 127),Z2361,Z3521⟩,⟨Z902,Z1789,(R (R Z2616 u59 59) u179 179),Z4064⟩,⟨(R u7 Z1127 7),(R Z1979 u167 167),Z2794,Z4142⟩⟩⟩,⟨⟨⟨Z161,Z1200,(R Z2034 u8 8),Z2845⟩,⟨Z507,(R Z1475 u89 89),Z2261,Z3303⟩,⟨(R u71 Z730 71),(R Z1636 u92 92),(R u63 Z2399 63),Z3866⟩,⟨Z978,Z1837,Z2657,Z4088⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1291 u58 58) u154 154),(R u57 Z2074 57),Z2896⟩,⟨(R (R Z553 u44 44) u140 140),Z1508,Z2283,Z3323⟩,⟨(R Z787 u72 72),(R (R Z1716 u2 2) u50 50),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4029⟩,⟨(R Z1027 u5 5),Z1889,(R Z2695 u114 114),Z4108⟩⟩,⟨⟨Z424,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2161,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R Z628 u69 69),Z1535,Z2339,Z3415⟩,⟨Z856,Z1760,Z2485,Z4049⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),Z2757,Z4127⟩⟩,⟨⟨Z463,Z1387,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u70 Z676 70),Z1599,Z2368,Z3632⟩,⟨Z926,(R Z1797 u67 67),(R (R Z2620 u59 59) u179 179),Z4069⟩,⟨(R u71 Z1146 71),(R u71 Z1994 71),(R Z2804 u114 114),(R (R Z4147 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1212 u72 72),Z2045,(R Z2858 u127 127)⟩,⟨(R Z521 u67 67),Z1486,Z2265,Z3307⟩,⟨Z746,(R u1 Z1644 1),Z2412,Z4017⟩,⟨Z990,Z1847,Z2667,Z4093⟩⟩,⟨⟨(R u1 Z370 1),Z1312,(R u57 Z2081 57),Z2904⟩,⟨Z566,Z1512,(R (R Z2302 u61 61) u173 173),Z3359⟩,⟨(R u1 Z795 1),Z1724,Z2464,Z4035⟩,⟨(R Z1053 u69 69),Z1905,Z2700,Z4114⟩⟩,⟨⟨Z437,(R (R Z1374 u89 89) u123 123),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨(R u6 Z642 6),(R u63 Z1549 63),Z2345,Z3445⟩,⟨Z876,Z1774,(R u57 Z2502 57),Z4053⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),Z2768,Z4132⟩⟩,⟨⟨(R Z472 u66 66),Z1391,(R (R Z2222 u105 105) u123 123),Z3178⟩,⟨(R u7 Z688 7),(R (R Z1613 u64 64) u160 160),Z2374,Z3642⟩,⟨Z933,Z1805,Z2639,Z4074⟩,⟨(R u71 Z1153 71),(R u71 Z2002 71),(R u63 Z2811 63),(R (R Z4151 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z1225 57),(R Z2059 u72 72),(R (R Z2884 u64 64) u184 184)⟩,⟨Z528,Z1491,Z2269,(R Z3311 u127 127)⟩,⟨Z768,(R u1 Z1655 1),Z2421,Z4021⟩,⟨(R Z1001 u92 92),Z1851,Z2681,Z4097⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1320 u89 89) u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2909⟩,⟨(R Z578 u92 92),Z1520,(R Z2324 u105 105),Z3376⟩,⟨(R u1 Z806 1),(R (R Z1744 u66 66) u114 114),Z2471,Z4039⟩,⟨(R u6 Z1067 6),(R u6 Z1920 6),Z2719,Z4118⟩⟩,⟨⟨(R Z447 u2 2),Z1379,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u6 Z651 6),Z1566,Z2356,Z3495⟩,⟨(R (R Z896 u66 66) u114 114),Z1780,(R Z2511 u50 50),Z4057⟩,⟨(R u7 Z1113 7),Z1952,Z2783,Z4137⟩⟩,⟨⟨Z484,Z1395,Z2253,(R u125 Z3186 125)⟩,⟨(R u7 Z700 7),Z1622,Z2382,Z3746⟩,⟨Z942,(R (R Z1825 u44 44) u164 164),(R (R Z2644 u113 113) u123 123),Z4079⟩,⟨Z1168,Z2011,(R u63 Z2821 63),Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
