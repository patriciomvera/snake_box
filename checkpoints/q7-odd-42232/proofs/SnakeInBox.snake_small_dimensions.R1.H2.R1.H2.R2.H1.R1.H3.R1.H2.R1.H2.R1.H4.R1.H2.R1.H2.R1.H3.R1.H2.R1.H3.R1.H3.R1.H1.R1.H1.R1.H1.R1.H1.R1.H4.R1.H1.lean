import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 31339772813353) (lf 123709890961569) (lf 3391829)) (node (lf 99516339626131) (lf 140200551833759) (lf 1941613) (lf 1106053)) (node (lf 8265006124671490523280) (lf 7315529805) (lf 8523800663) (lf 14362484822)) (node (lf 12685025453) (lf 53332287348821) (lf 3244303) (lf 126456722931776))) (node (node (lf 1613957) (lf 136902151184567) (lf 15504007331) (lf 3408225)) (node (lf 7895918115861830975622) (lf 106115557105825) (lf 139104127639757) (lf 15033475168)) (node (lf 125906229502117) (lf 13893198023) (lf 1711436585126035516) (lf 123155503644696)) (node (lf 132504104607913) (lf 136354476007576) (lf 3227943) (lf 125358687682646))) (node (node (lf 1207006484530069508) (lf 1548349) (lf 1892455) (lf 3457387)) (node (lf 119307817394327) (lf 6778691653) (lf 140203907735783) (lf 11275395112)) (node (lf 1384489) (lf 5839167571) (lf 140204511707358) (lf 128654135607336)) (node (lf 11363464596172608782372) (lf 139103322218653) (lf 3473717) (lf 16107995236))) (node (node (lf 270353) (lf 139100905971869) (lf 16711983273) (lf 3391869)) (node (lf 12819095703) (lf 1477229060987322376) (lf 1085498367919390896) (lf 15704342535)) (node (lf 129204361732267) (lf 103367511432038389123694614) (lf 3326211) (lf 139650057355316)) (node (lf 34638307581975) (lf 1008928926440472734) (lf 3522881) (lf 16913465468)))) (node (node (node (lf 1335443) (lf 31339772715033) (lf 1013431976714698912) (lf 3539285)) (node (lf 810733705035423876) (lf 35738356162593) (lf 68726792478797) (lf 10200743941)) (node (lf 15235113123) (lf 13758980293) (lf 7986667575) (lf 15435874321)) (node (lf 11879702695) (lf 53332287348761) (lf 3227927) (lf 138551351017536))) (node (node (lf 319495) (lf 136902151184565) (lf 59930162520133) (lf 3375461)) (node (lf 18143619768329) (lf 869299194305052832) (lf 132507057823917) (lf 15436128358)) (node (lf 1368103) (lf 16040714439) (lf 139105000063196) (lf 16107372568)) (node (lf 3691421747) (lf 761931) (lf 3457321) (lf 16644751446))) (node (node (lf 1679533) (lf 4094074925) (lf 13208400238163494748198) (lf 3482023)) (node (lf 7969822186296669536392) (lf 1630279) (lf 140203773485287) (lf 12214919222)) (node (lf 10920724715757726105608) (lf 14430134419) (lf 70927023841377) (lf 139649252048936)) (node (lf 11363464596172608667668) (lf 6510338135) (lf 3408183) (lf 128658296356966))) (node (node (lf 1319057) (lf 1135012671898615964) (lf 136355549855912) (lf 3506557)) (node (lf 53330676293657) (lf 7181279307) (lf 811091) (lf 2031751)) (node (lf 7315234859) (lf 122610110881943) (lf 3482023) (lf 123157516910646)) (node (lf 93696104703966975552176150) (lf 1843297) (lf 3408201) (lf 93696104703966975552176150)))) (node (node (node (lf 1089541) (lf 35737953443865) (lf 6913040483) (lf 3473751)) (node (lf 1252047977019793414) (lf 96718788228421268288241696) (lf 13429720636300764741676) (lf 12214255621)) (node (lf 55528357437477) (lf 14832771277) (lf 16980599019) (lf 16912449553)) (node (lf 12819226791) (lf 5973385241) (lf 3424537) (lf 15301640276))) (node (node (lf 1368199) (lf 136902151184537) (lf 1603336999258325028) (lf 3506533)) (node (lf 84626873552489231146975240) (lf 13624729795) (lf 139104127590573) (lf 2031749)) (node (lf 100616656707747) (lf 6510223437) (lf 2089087) (lf 98967321215016)) (node (lf 12148170915) (lf 8389402717) (lf 3244331) (lf 126458870415456))) (node (node (lf 1433735) (lf 68723839311925) (lf 131407143297191) (lf 3473779)) (node (lf 12684894365) (lf 127008023044291) (lf 140203773452463) (lf 1106004)) (node (lf 11879653543) (lf 12544200349672429731860) (lf 1729453183732547648) (lf 117659824472116)) (node (lf 846777897163571348) (lf 123710025162959) (lf 3522871) (lf 139653412798566))) (node (node (lf 12013707411) (lf 69823350956087) (lf 61030076801099) (lf 3408255)) (node (lf 123708011454623) (lf 113263389532354) (lf 2056419) (lf 11274616849)) (node (lf 7315234853) (lf 118211661586583) (lf 3227913) (lf 16107618358)) (node (lf 105015642742935) (lf 106389051217826615441096736) (lf 3162443) (lf 105015642742935)))) (node (node (node (lf 565253) (lf 101717107974297) (lf 15772459235) (lf 3391835)) (node (lf 118209782161559) (lf 106115691421873) (lf 132507057873069) (lf 1089620)) (node (lf 99517145063587) (lf 8707854109071898132676) (lf 70926889492573) (lf 100065759117336)) (node (lf 35737416605737) (lf 136903762043033) (lf 3178785) (lf 2031700))) (node (node (lf 756683911430455428) (lf 499763) (lf 15369789605) (lf 3457383)) (node (lf 84628054252200188107194376) (lf 8338874188302428700867) (lf 132507192090855) (lf 1187847)) (node (lf 127005875298467) (lf 132506252353741) (lf 14093889002893308837950) (lf 117659019165736)) (node (lf 1482805) (lf 53332555767885) (lf 3309873) (lf 138553498501216))) (node (node (lf 1695919) (lf 139101174472885) (lf 16712081639) (lf 3449251)) (node (lf 14832607389) (lf 1035945575395639430) (lf 16175194289) (lf 15301640199)) (node (lf 1400875) (lf 1761367) (lf 3219847) (lf 128654940913716)) (node (lf 1499191) (lf 140202833862815) (lf 3440955) (lf 139653681234026))) (node (node (lf 945853788350218387) (lf 140200686117047) (lf 8781713157805590528170) (lf 3211649)) (node (lf 123708011454617) (lf 5436448843) (lf 1859763) (lf 12885426193)) (node (lf 11611234469) (lf 972895731106496662) (lf 3293453) (lf 12885590080)) (node (lf 855785096552431766) (lf 106390194929469984315408416) (lf 3342667) (lf 855785096552431766))))) (node (node (node (node (lf 1204359) (lf 31339772813337) (lf 123709622460577) (lf 3424597)) (node (lf 99516339658901) (lf 864796144030826654) (lf 68726792478821) (lf 139269)) (node (lf 11208532131) (lf 6241755205) (lf 8523800631) (lf 15033171985)) (node (lf 12684992677) (lf 5973401685) (lf 3260687) (lf 128655746220096))) (node (node (lf 1105927) (lf 136901614297257) (lf 15772442819) (lf 3440993)) (node (lf 7896026205551422750854) (lf 106115288670369) (lf 139104127639725) (lf 15301640197)) (node (lf 6641602578041397330052) (lf 14966972619) (lf 139105067180221) (lf 125354526933016)) (node (lf 7084346957107568115856) (lf 778333) (lf 3375401) (lf 126458199326806))) (node (node (lf 1679493) (lf 4362575925) (lf 61029808365607) (lf 3309933)) (node (lf 119307817394325) (lf 55531042086981) (lf 132507192058063) (lf 12080021511)) (node (lf 26940786663461) (lf 696403) (lf 140204511707326) (lf 16107503656)) (node (lf 11363464596172608782356) (lf 123160135041180) (lf 3506485) (lf 16644866148))) (node (node (lf 401425) (lf 864795044384964764) (lf 16712081577) (lf 3416479)) (node (lf 14966579351) (lf 1477229061658427400) (lf 974947) (lf 15704580202)) (node (lf 129204361715875) (lf 122610110882003) (lf 3350935) (lf 105565330604086)) (node (lf 65424633159703) (lf 1144037465621446814) (lf 3547567) (lf 17047683198)))) (node (node (node (lf 1597587) (lf 35737953542185) (lf 1013431976446263456) (lf 3359063)) (node (lf 1237015) (lf 35738221944865) (lf 68726792478765) (lf 11274616837)) (node (lf 8338730055520019054755) (lf 14832738507) (lf 16711884985) (lf 15704342545)) (node (lf 12819243183) (lf 5973401625) (lf 3277079) (lf 139650862661696))) (node (node (lf 581639) (lf 136901614280873) (lf 59930162520101) (lf 3391845)) (node (lf 31338296188951) (lf 869299194036617376) (lf 139104396091597) (lf 15704342533)) (node (lf 56628540153895) (lf 16040845519) (lf 139105000063164) (lf 16644243480)) (node (lf 434227) (lf 1558297154291384394) (lf 3506473) (lf 138552827412566))) (node (node (lf 918828892453732484) (lf 8389107765) (lf 13208400242012120989734) (lf 3359091)) (node (lf 7969822190145161576584) (lf 6912925767) (lf 140203773485263) (lf 12885426183)) (node (lf 10920724719606218145800) (lf 117661905731730) (lf 70927023841345) (lf 100067638165556)) (node (lf 103916265447589) (lf 8523620447) (lf 3424567) (lf 16108011622))) (node (node (lf 1450129) (lf 1564735) (lf 1925227) (lf 3539325)) (node (lf 1297071879269580816) (lf 181426532745291) (lf 811059) (lf 16912449543)) (node (lf 3288703013) (lf 119311441649815) (lf 3514795) (lf 125356540198966)) (node (lf 93696104730989123407757334) (lf 70925010329693) (lf 3424585) (lf 93696104730989123407757334)))) (node (node (node (lf 73733) (lf 11511056563710617518104) (lf 7181475939) (lf 3490135)) (node (lf 1252047979033059334) (lf 96718788228421268288176160) (lf 132507057873125) (lf 12214902838)) (node (lf 55528894308389) (lf 14832738501) (lf 17114816747) (lf 17046683665)) (node (lf 16040452263) (lf 6510288921) (lf 3473689) (lf 15435874388))) (node (node (lf 1630343) (lf 136901614182553) (lf 1603340847750348836) (lf 3359079)) (node (lf 84628054252200188107210772) (lf 15235342531) (lf 8855504637150434525356) (lf 16912449541)) (node (lf 100617059377319) (lf 1513262256791060496) (lf 70927023726687) (lf 100066832859176)) (node (lf 12282388643) (lf 6241820749) (lf 3457325) (lf 128657893703776))) (node (node (lf 1695879) (lf 68723570810925) (lf 1071983720075411622) (lf 3506547)) (node (lf 14832378013) (lf 127008023109831) (lf 8855513644349823500462) (lf 14362001415)) (node (lf 12416524455) (lf 12544182333624451366932) (lf 3162371) (lf 123157382692916)) (node (lf 828761849185206420) (lf 140202833862871) (lf 3178809) (lf 16108044394))) (node (node (lf 14161191059) (lf 8523341879) (lf 13355938164705535475786) (lf 3441023)) (node (lf 106113677893785) (lf 128656552321218) (lf 2056403) (lf 12080021521)) (node (lf 7315365933) (lf 122609976533143) (lf 3178765) (lf 16644489270)) (node (lf 855785096552530086) (lf 106390194929471084095537184) (lf 3195211) (lf 855785096552530086)))) (node (node (node (lf 1122437) (lf 136901614297269) (lf 15369789635) (lf 3440987)) (node (lf 118209782145171) (lf 106115691421857) (lf 139104127639781) (lf 14362001413)) (node (lf 99517413499043) (lf 14027448519) (lf 1711438235534458972) (lf 105563317338136)) (node (lf 1369129474381414416) (lf 136904298930329) (lf 3211553) (lf 16912449620))) (node (node (lf 368657) (lf 499755) (lf 15906676901) (lf 3506535)) (node (lf 88520954929301) (lf 1613893) (lf 140203907735787) (lf 1105937)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 14093884494345342271550) (lf 123156577386536)) (node (lf 33538661834773) (lf 68725987057749) (lf 3375413) (lf 139653010145376))) (node (node (lf 927837191354318982) (lf 139101174472877) (lf 16711999657) (lf 3187075)) (node (lf 10805829783) (lf 5436399685) (lf 16175177937) (lf 15301927012)) (node (lf 7181017131) (lf 103367511432038939215151174) (lf 3227907) (lf 16107601972)) (node (lf 34638441930775) (lf 140202699579599) (lf 3350935) (lf 2031856))) (node (node (lf 1220629) (lf 140200686117039) (lf 9224444023324234301610) (lf 57349)) (node (lf 7084274890716363292816) (lf 5167996997) (lf 1728691) (lf 688145)) (node (lf 12684992683) (lf 999917878962077846) (lf 3326221) (lf 117660629778496)) (node (lf 855784546461073558) (lf 123710025212121) (lf 3178833) (lf 855784546461073558))))) (node (node (node (node (lf 1335431) (lf 35737953558569) (lf 1013431976714764496) (lf 3473749)) (node (lf 702645114753925252) (lf 1144019871287591070) (lf 59930565189709) (lf 1187845)) (node (lf 11476967587) (lf 7315628109) (lf 7986798679) (lf 15033573472)) (node (lf 15906218149) (lf 48934106603545) (lf 3326223) (lf 16107700288))) (node (node (lf 73735) (lf 136901614297241) (lf 15772442787) (lf 3490145)) (node (lf 1253401) (lf 869299194305118384) (lf 139104396091621) (lf 15301910628)) (node (lf 8412490009117514285188) (lf 16040714443) (lf 139105067049149) (lf 126454038577176)) (node (lf 8855234388183685070992) (lf 6241804363) (lf 3408169) (lf 128657222615126))) (node (node (lf 1417373) (lf 4362575917) (lf 13208400242012121219142) (lf 3342701)) (node (lf 6789122479188201341064) (lf 112163408068740) (lf 140203907735759) (lf 12080701492)) (node (lf 22542605918217) (lf 712787) (lf 140204511576254) (lf 16644374568)) (node (lf 11363446580124630417428) (lf 138553297830044) (lf 3522869) (lf 138553766936676))) (node (node (lf 663569) (lf 1135012671898681516) (lf 131956832239784) (lf 3441021)) (node (lf 14966841503) (lf 1477229061658411016) (lf 974931) (lf 1966087)) (node (lf 95669055742114) (lf 119311441748119) (lf 3416479) (lf 12214501430)) (node (lf 93696104730989123407855654) (lf 1144037465621381278) (lf 3227975) (lf 139654889193596)))) (node (node (node (lf 1597603) (lf 35737953542169) (lf 1013430876934635680) (lf 3408215)) (node (lf 47832447000599) (lf 70922862469153) (lf 68726792429645) (lf 12080021509)) (node (lf 1351717) (lf 15906480331) (lf 16711876792) (lf 1966097)) (node (lf 12819226795) (lf 6510288981) (lf 3375385) (lf 14362001492))) (node (node (lf 1122439) (lf 136901614280857) (lf 1603340847750594628) (lf 3424613)) (node (lf 48930482233367) (lf 869298094524989600) (lf 139104396091565) (lf 1966085)) (node (lf 1324114369164140550) (lf 8781650092566125297862) (lf 139104999932092) (lf 138548666662936)) (node (lf 450611) (lf 1810525) (lf 3522857) (lf 139652339056726))) (node (node (lf 18119524358) (lf 8389107757) (lf 16040911047) (lf 3391859)) (node (lf 7969822190145161560200) (lf 1468229559387742214) (lf 140203773485231) (lf 12886007872)) (node (lf 10920724719606218129416) (lf 51132995624981) (lf 70927023611969) (lf 105565196386356)) (node (lf 103915996881045) (lf 69825498701911) (lf 3473719) (lf 16644882534))) (node (node (lf 1712273) (lf 4362592311) (lf 59930565173323) (lf 3359103)) (node (lf 106113677910169) (lf 113813212455107) (lf 679987) (lf 17046683655)) (node (lf 7315267629) (lf 122609976631495) (lf 3547567) (lf 126456051843126)) (node (lf 101717107957911) (lf 53332555735073) (lf 3457353) (lf 101717107957911)))) (node (node (node (lf 172037) (lf 106115288719541) (lf 7181492323) (lf 3539287)) (node (lf 100615985504407) (lf 96718788228420168508112928) (lf 139104396091627) (lf 12885426181)) (node (lf 55528894341157) (lf 15906480325) (lf 139654890217706) (lf 92369177608216)) (node (lf 16040583343) (lf 136904298930391) (lf 3490073) (lf 15704342612))) (node (node (lf 2751668233) (lf 7084382990303170461848) (lf 15906676963) (lf 3408231)) (node (lf 84628054252196339615170568) (lf 14161633475) (lf 1957999) (lf 17046683653)) (node (lf 127005875314855) (lf 132505178595533) (lf 14093889002893308969054) (lf 105564391079976)) (node (lf 12282388627) (lf 8389369941) (lf 3178801) (lf 16107962464))) (node (node (lf 1433759) (lf 106115557138605) (lf 16175128805) (lf 3539315)) (node (lf 12684861589) (lf 963883583311200390) (lf 16175194349) (lf 15033171975)) (node (lf 11342766217) (lf 12544200348022960848916) (lf 3187075) (lf 125356405981236)) (node (lf 846776247694688404) (lf 123710025162911) (lf 3359035) (lf 16644915306))) (node (node (lf 12013723795) (lf 106115691372719) (lf 9224444023324234498250) (lf 3506559)) (node (lf 123705863938201) (lf 128656686538946) (lf 2056371) (lf 12080783412)) (node (lf 90673421238059478307651620) (lf 999917878962176198) (lf 3195149) (lf 138550679928886)) (node (lf 855785096552530070) (lf 106390194929471084095471648) (lf 3244363) (lf 855785096552530070)))) (node (node (node (lf 1220741) (lf 106115288719529) (lf 15369789603) (lf 3318163)) (node (lf 118209782210711) (lf 106115691389105) (lf 130307900350669) (lf 14362386518)) (node (lf 125906229436579) (lf 14966989007) (lf 1711438235534458940) (lf 10201235480)) (node (lf 132504104607919) (lf 123159866687640) (lf 3277089) (lf 17046683732))) (node (node (lf 630801) (lf 417835) (lf 15369543845) (lf 3539303)) (node (lf 119307280507029) (lf 5704884293) (lf 132507192090831) (lf 10200743943)) (node (lf 8486285992611741450374) (lf 1080978823360118928) (lf 140204578824415) (lf 125355600674856)) (node (lf 29140480991253) (lf 68725718556749) (lf 3391797) (lf 126459138850916))) (node (node (lf 1187857) (lf 139101174472861) (lf 16712081637) (lf 3219847)) (node (lf 12819112095) (lf 5973270597) (lf 16175177905) (lf 15435874311)) (node (lf 163834346438699) (lf 103367511432038939215151126) (lf 3252619) (lf 16644472884)) (node (lf 65424767508503) (lf 140202699579551) (lf 3408193) (lf 16913399932))) (node (node (lf 46732801155093) (lf 140200686117023) (lf 9224435015574619766954) (lf 1105925)) (node (lf 8264866511433774596240) (lf 7315497035) (lf 137454121795762) (lf 1187924)) (node (lf 15906218155) (lf 999917328870719638) (lf 3162383) (lf 123158187999296)) (node (lf 1515577) (lf 123710025179297) (lf 3342673) (lf 1515577))))) (node (node (node (node (lf 1597575) (lf 35737953558553) (lf 1013431976714764448) (lf 3490133)) (node (lf 810733704834072708) (lf 1581121) (lf 59930565189677) (lf 1089553)) (node (lf 15235063971) (lf 14027432139) (lf 7986798647) (lf 15301640209)) (node (lf 15906349229) (lf 6510288983) (lf 3162391) (lf 16644571200))) (node (node (lf 188423) (lf 106115288703129) (lf 1876069) (lf 3514795)) (node (lf 13745439023113) (lf 869299194305118368) (lf 132507057823949) (lf 15435874309)) (node (lf 8412526040113757855876) (lf 14966972615) (lf 139104127525053) (lf 128653061865496)) (node (lf 1466419) (lf 761939) (lf 3424553) (lf 16107880534))) (node (node (lf 1679517) (lf 8389140541) (lf 13208400242012121219110) (lf 3285391)) (node (lf 7969822190145161576596) (lf 125357547602052) (lf 140203907735727) (lf 12214255623)) (node (lf 10920724719606218145828) (lf 14430134467) (lf 140203706269886) (lf 138549740404776)) (node (lf 11363464594523139899412) (lf 1826911) (lf 3359031) (lf 139653278580836))) (node (node (lf 1187977) (lf 1135012671898681500) (lf 136354878750888) (lf 3473789)) (node (lf 1318945) (lf 1663051) (lf 974899) (lf 2031623)) (node (lf 128654538801323) (lf 122610110881991) (lf 3449251) (lf 117659958689846)) (node (lf 93696104730989123407855638) (lf 1144036915261587614) (lf 3375433) (lf 93696104730989123407855638)))) (node (node (node (lf 873787397950718084) (lf 31339638497305) (lf 1859683) (lf 3424599)) (node (lf 1252030384833748998) (lf 96718788228421268288241712) (lf 68726792429613) (lf 12080685108)) (node (lf 29140078370853) (lf 14027432133) (lf 17114833147) (lf 2031633)) (node (lf 16040452267) (lf 53332287332377) (lf 3408153) (lf 15033172052))) (node (node (lf 1237127) (lf 136902151184553) (lf 1603340847750594596) (lf 3457381)) (node (lf 48932092846103) (lf 13624713411) (lf 139104127590605) (lf 2031621)) (node (lf 96218610196643) (lf 1712209) (lf 139104060407996) (lf 139648178307096)) (node (lf 12282405043) (lf 6510321749) (lf 3195179) (lf 125359358771296))) (node (node (lf 1302663) (lf 35738221977645) (lf 16040911015) (lf 3424627)) (node (lf 10805813397) (lf 118211393151171) (lf 140203773452495) (lf 688135)) (node (lf 11342766245) (lf 12544200349672429731908) (lf 70926889394241) (lf 12080283700)) (node (lf 846777897163571364) (lf 8523604055) (lf 3506487) (lf 138553901154406))) (node (node (lf 10134659219) (lf 8523358271) (lf 59930565173291) (lf 3383707)) (node (lf 123705863954585) (lf 129206509461699) (lf 1666396739890462770) (lf 10200743953)) (node (lf 4094009381) (lf 122609976631447) (lf 3383707) (lf 128655075131446)) (node (lf 105015777091735) (lf 106390194929471084095537232) (lf 3490121) (lf 105015777091735)))) (node (node (node (lf 303109) (lf 101717107974313) (lf 15504023779) (lf 3359067)) (node (lf 118208171548823) (lf 106115691421881) (lf 132507057873101) (lf 688133)) (node (lf 10773132750418941878276) (lf 15906611405) (lf 2072701) (lf 98966247473176)) (node (lf 1450033) (lf 123709622509721) (lf 3522841) (lf 1966164))) (node (node (lf 79790579942186610048679940) (lf 516157) (lf 15369789637) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 15235375299) (lf 69826438324327) (lf 139271)) (node (lf 100617059360931) (lf 132506252353743) (lf 14093889002893308969022) (lf 11274977320)) (node (lf 819754100241744018) (lf 8389369933) (lf 3211569) (lf 16644833376))) (node (node (lf 1695903) (lf 106115557138589) (lf 16711999717) (lf 3252619)) (node (lf 14832345237) (lf 1035941177349128326) (lf 16175194321) (lf 15033491552)) (node (lf 12416524453) (lf 12544200349672429617172) (lf 3195139) (lf 126455917625396)) (node (lf 846777897163456660) (lf 140202833862863) (lf 3391803) (lf 138554169589866))) (node (node (lf 14161207443) (lf 106115691372703) (lf 9224444023324234498218) (lf 3539327)) (node (lf 123708011454621) (lf 1679437) (lf 1859795) (lf 12214255633)) (node (lf 11879686315) (lf 999917878962176150) (lf 3244301) (lf 139650191573046)) (node (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3260747) (lf 828762948696850582)))) (node (node (node (lf 1351813) (lf 106115288719513) (lf 15772475619) (lf 3375457)) (node (lf 6715326495144419672198) (lf 106115691389089) (lf 130307900350637) (lf 15033171973)) (node (lf 125906229469349) (lf 16040730831) (lf 1711438235534327868) (lf 117657945423896)) (node (lf 132504104607917) (lf 136354006220952) (lf 3227941) (lf 123159664394326))) (node (node (lf 368645) (lf 1414164371881738282) (lf 1062975421309026468) (lf 3391851)) (node (lf 101715631349911) (lf 6778626117) (lf 132507192090799) (lf 11274616839)) (node (lf 8486322024707362447494) (lf 1728595) (lf 140204578693311) (lf 126455112319016)) (node (lf 93089501971846011145191444) (lf 139103322218701) (lf 3424565) (lf 128658162139236))) (node (node (lf 139273) (lf 139100905971885) (lf 16175112361) (lf 3375485)) (node (lf 14966595743) (lf 4765294601) (lf 16174948529) (lf 15436144742)) (node (lf 96218878664867) (lf 103367511405016791359471638) (lf 3260675) (lf 138550545711156)) (node (lf 30239992635415) (lf 1144037465621446862) (lf 3440961) (lf 17047617662))) (node (node (lf 99516071190675) (lf 140200551833775) (lf 9224444022773874507946) (lf 1089543)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 8523800679) (lf 14362001425)) (node (lf 11879686309) (lf 1777753) (lf 3211535) (lf 125357211287616)) (node (lf 35737953558581) (lf 123710025113761) (lf 3375445) (lf 35737953558581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e643d483810f6d 0x1fa604c83788fcf 0x1fae1a38349001d 0x1323f6c5670cc9) (w 0x19742bf47ef8afe 0x14723f8c04d0aae 0x9cc29b47f384a2 0x128402547f58a06)) (q (w 0x196c2fd44a38946 0x19bc2e345f18be2 0x154c32d85728fef 0x1fee00087f98082) (w 0x154e2aa85530001 0x1042aac5590ae9 0x61c186804a8aeb 0x1fe23fec47708fe))) (q (q (w 0x17fa08ac001022a 0x155c00047f98ade 0x1fe430545578ab2 0x1ffe09581e48ff3) (w 0x18ba400c08d03cd 0x1ec1a848038ad2 0x1fc63f88000900b 0x1734403c6490c71)) (q (w 0x202e0f284471013 0x14a2406c4c50a81 0x4a4085480f861a 0x9442a5851c9023) (w 0xca40ca805a9027 0x203e185880e902b 0x143240bc34309dd 0x104421748198736)))) (q (q (q (w 0x207616084309037 0x18ca40fc3130095 0x92c0e048218cde 0x116435648238356) (w 0x6bc10d81f6904b 0x209641286a6904f 0x1aba414c34306a5 0x132415c12b104a)) (q (w 0x20be2ae882d8b02 0x19ec1ac80930b12 0x20bc2d048318d06 0x4b6341867b025a) (w 0x6fc34688270d5d 0x6fe00b80150b76 0x13ba2d0c2cb05c1 0x15642d7815d082a))) (q (q (w 0x15bc325804d0afe 0xd140968505037e 0x20ac34888310d36 0x22c01f86830cf6) (w 0x8ec11e81290156 0x160432b85e4807f 0x17bc170804d059a 0x19ec0a685ab0ad6)) (q (w 0x1a0c00c80170026 0x8ee1ea840a825b 0x183c11ec6590ce5 0x15fe288852a8ab3) (w 0x15ac2f745ab8936 0xab2415c2e10b5f 0x714346482f8452 0xa2c34a882f1063))))) (q (q (q (q (w 0x17542de823f0482 0x179c2f4856f0aca 0x15742f282cd05c2 0x4c33d804d0b02) (w 0x1a0c00c8017002a 0x4b4357819701ce 0x2ac0ef81e10256 0xab2096c03f015a)) (q (w 0x90414586950442 0x1a52145c19701ce 0x9ac14481f90442 0x1a0c33d804c859b) (w 0x1a0e110850c8bcb 0x16242ae85810bc9 0x19ec096855d8126 0x16062b785d4825b))) (q (q (w 0x6ac14581bf047e 0x1a4416688270d1a 0x6ac0e241bf8252 0x1a3400b80150517) (w 0x16942b285bd104e 0x1a4435781bf029a 0x5c009812d011a 0xfc09480ab0116)) (q (w 0x4b61a28352807f 0x6fe00c80150d2e 0xb362e1856b0c0e 0x147a2eac4110861) (w 0x19bc33645e58762 0x20ce40185c0905f 0x17a441ac6630c01 0x20e631385c2906f)))) (q (q (q (w 0x20f60e2883b8c0e 0x20fe31786490c09 0x15ac303484186a6 0x1ab2421c3530ad7) (w 0x1a2c357884588c6 0x12a01fc03f108f 0x131c02d484984b6 0x15b42e2484b87ba)) (q (w 0x21361e983768b8b 0x213e0d7821503e9 0xb5a428c3cb0a71 0xddc1bd831b068e) (w 0x214e1ca83d30816 0xd5a42ac5650c69 0xd4c34b4857875e 0x216e0f284ed10b3))) (q (q (w 0x15bc2b285c70c02 0x5242d185a510bb 0x6400b80150026 0x21860d681e490bf) (w 0x171c2b785a30291 0x1594300885890c7 0x4c0a485a510cb 0x219e00c8017002a)) (q (w 0x217e422885f0d15 0xc6c18884590679 0xf4c205837b080e 0x219c3454869872a) (w 0x139428386a708b6 0x54414485f90be 0x217c2ae48298032 0xfc05680ab0cf6)))))) (q (q (q (q (q (w 0x20bc2dd485f8d5e 0x1986331866090cf 0x214a435c4c10a85 0x1a7c13786b510d2) (w 0x22c342867d01d2 0x1ab2434c69b01ce 0x39c11782ab0342 0x20a42b686088343)) (q (w 0x4c0a486970b5a 0x9ac0d0868b002e 0xfc05680ab0d2a 0x68642f86af10d2) (w 0x192a414c4b10095 0x13bc42fc5bb0cde 0x21b62b485a890d3 0x147a437c5c10292))) (q (q (w 0x86c0fa4871848e 0xf3c29c4873835e 0xb2c09a86a690eb 0x21de0a482e10d16) (w 0x18042b285a50bd2 0x209c34b834106a6 0x6400b80150026 0x21e4145868c90f3)) (q (w 0x22c00b8015059a 0x6400a812c8517 0xb360a4868a825b 0x2b4055828b0d5d) (w 0x6840468691007e 0x2ae10d850c807f 0x1ab2056c3a908e5 0xf741ed805b098e)))) (q (q (q (w 0x19f428785430a8a 0x4ac41241a18d0a 0x1a2c11588308517 0x5c00a850d0516) (w 0x20c62c785650b7a 0xe5434f854d10a1 0x68435a86af1062 0x21e62c6856f0cda)) (q (w 0x159c2ef82470521 0x13cc1bb487b8b22 0xf4c1ca854510fb 0x1abc35a887f8d3e) (w 0x1acc43d854b0a9e 0x77c0f181e110f2 0x9c443041e38116 0x6860d086b50a06))) (q (q (w 0x1aba43cc26d0521 0x91c43c854f10fe 0x21e62c885670bbe 0x1ad4281827110b5) (w 0x78c0d086b310f2 0x171c0458019002a 0x1594300858d0ade 0x215c34b41a18b1e)) (q (w 0x1abc41883950d3e 0x15943008019002a 0x21820efc1df0b1e 0x139442c41e384d6) (w 0x77c00c801503c6 0x15942e386010342 0x2e42c6858f0ade 0x81c01f80150026))))) (q (q (q (q (w 0x4ac34541a18d22 0x77e22c84630d4e 0x6840f1c3910d2d 0x172c43041a18d36) (w 0x163a2b3c6730ace 0x4c05c858d10ba 0x16522c6c019002a 0x1fdc2d145958c4e)) (q (w 0x1a2c0d4814903ca 0x1434114822f0d1a 0x12a418c0170026 0x20c43574857895a) (w 0x18aa057c37f015e 0x20c62f4862b8cc6 0x2bc2c68209108d 0x21942c740af807e))) (q (q (w 0x13940ee81e30172 0x77600c80150026 0x1abc0efc1df0d59 0x2be01f81dd015e) (w 0x14320eec6630b79 0x8bc16641e38452 0xdfc00b80130a1a 0x16f411b81c8859b)) (q (w 0x1a3416685a50aca 0x5c00a837f03c6 0x211434542cd8d2a 0x16a4422c1490b1b) (w 0xb3405c85930ad2 0x1abc00b80150026 0x1a5405781db03c2 0x2be01f86910342)))) (q (q (q (w 0x15720d0c1dd0bb9 0x2be33d80af03b2 0x15120edc19100b5 0x163a0f0c5431096) (w 0x4c05c81c903ba 0x1502166c017002a 0x21d22aec3db099e 0x140429c467b8a02)) (q (w 0x4a443b4847879a 0x6400b8013104e 0x5c11c81c49097 0xb342c785650b7a) (w 0x16a42f6884b0d1a 0x5405c85930ad2 0x8442c642cd8026 0x116c2d086a68b1f))) (q (q (w 0x2122c9c0190026 0x40c0e781d304ae 0x44220813d0012 0x164c2d0c8250cfa) (w 0x6bc413887304ea 0x164c34548258bce 0x179c412868d041e 0x11222c9c1fd014a)) (q (w 0x1a8c16588258822 0x4a409a84610d4e 0x21cc13a85a110b3 0x140404581af104e) (w 0x1a34107858c8b43 0x164c2b786330b42 0x7f4052858f0d2a 0x234348838b059a))))))) (q (q (q (q (q (q (w 0x1636045803f015e 0x18ea2c7c7ed0c05 0x141442c82cb1056 0x1a2c41381350d4e) (w 0x4c10682110d1a 0x141435341358032 0x83c345845b10b2 0x7e42b7868d0c66)) (q (w 0x1a5413c859310e6 0x7f42c686b5026a 0xfc1c5808b059a 0xfe057808d0d22) (w 0x213a057c7ed0b7d 0x12ac42b413584f2 0x6400b85d4859b 0xfe01f86ae8b1b))) (q (q (w 0x147a2c9c8411039 0x19642d345a1815e 0x16b62b685ac8b4f 0xd5a253c4a70095) (w 0x77c422482b8776 0x77e2d280170026 0x211630086630c41 0x16a62d485ed1095)) (q (w 0x158e02685630b09 0x161600c80151055 0x1662415c4ab0095 0x11122c3c5870cb6) (w 0x97c415484b8596 0x1634351482b84c2 0x163622c845d0d4e 0x1432427c8210c51)))) (q (q (q (w 0x216e11688598732 0x217634d803f0d12 0x21962b7866d10a1 0x1432145c28b0291) (w 0x1a241bf8875845a 0x16a43484877807e 0x18142b2856903be 0x21dc34b812d0c02)) (q (w 0x182a0efc85d0116 0x1fe41ad45a98cde 0x21761bf850c8c17 0xd6a307c6590c1d) (w 0x15661e688470ab2 0x211e28182710a71 0x1ab243bc66f0c51 0x198c2d248798b1a))) (q (q (w 0x5c009828a90f7 0x7142de85650b4a 0x8cc348868b0352 0xa2e00b8015044a) (w 0xfc34481df0d1a 0xfc34483990a1a 0x21fe25d85408acb 0x21e20dfc37f037d)) (q (w 0x15a630285690c5e 0x1a6c145850d037e 0x1a240ef868d0aca 0x18cc22441bf807e) (w 0x6fc35741df8ade 0xa2e417865e837f 0x1a5c34d85690259 0x7da2b2c37f0732))))) (q (q (q (q (w 0x7f428645698252 0x6fc01f86890aca 0x4e40fb403f8d5e 0x159632485ec837f) (w 0x215a2f6c13103ed 0x16f242bc0d3062e 0x9640e845bd90f6 0x21ee287854490f3)) (q (w 0x384154488184f2 0xd405c42a981b6 0xe543d040b9841e 0xf0442448838f5e) (w 0x221641485290a56 0x221e1df84af0a51 0x8740f94885910a 0x212612e88489113))) (q (q (w 0x99203ac075013d 0x712132c267008a 0x139c03e8113041e 0x222e419842e84cf) (w 0x56c1d582e90ff5 0x10b441f834e911b 0x70a448c2c1111f 0xb2c1ad489380fa)) (q (w 0x225e03e8350912b 0x44c40e48998682 0x15ce2b980409137 0x1ae4342805d0fe1) (w 0x1a160d481e680bb 0x1fea35cc08d03d1 0x120c28e489d8586 0x228615f842c913f)))) (q (q (q (w 0x1122451c4b7088d 0x6bc0e748a58596 0x1fb431648a78436 0x792454c5210fdb) (w 0x12dc22248ab84da 0x15b62b685e0915b 0x14aa2f0c50f0a51 0x9bc42848af8a1e)) (q (w 0x22c609c845290a3 0xd42459c3b10a35 0x88c0fb48b58682 0x22e61a0834e916f) (w 0xd7245dc2c1069d 0x22d245ec509011a 0x1fe41a7460b8c16 0xd0416582c106b6))) (q (q (w 0x198c32647f98a0a 0x198c2e448bf8c1a 0x173a460c1e50c9a 0xd3a461c6130c4e) (w 0x2072462c6750ad6 0x231e08981c11066 0x172a31bc6590c6d 0x215432645cb8cb2)) (q (w 0x2326095844690ab 0x171a465c07d0389 0x44c40d487790ee 0x9ac25a8542919b) (w 0x171c31981e5088e 0x18ce13585428b8f 0x702467c1ab0381 0x9ac0f248d18352)))))) (q (q (q (q (q (w 0x235611280ca91a7 0xfcc28f86610c41 0x19b4137853891af 0x147a2b7c65f0ade) (w 0x90428f466d8496 0x236e11082aa91b3 0x18922d0c5a10381 0x12d427046258c4e)) (q (w 0x237e209842e91bb 0xd2a470c7f70bfd 0x14da1a5c009001a 0x20e40e148e384de) (w 0xbc423e46078c0e 0x239628785409073 0x14da473c2510a3d 0x8f432748e9896a))) (q (q (w 0x13f211ec4ef0a6a 0x201c30848eb836e 0x23be1ad844511db 0x13f2478c4c111c9) (w 0x23d620b88f3835e 0x17aa2e8c5e30ba1 0x19642c845eb8cb2 0x18b632c862c8b23)) (q (w 0x2002301c6590c05 0x199429048f78352 0x20240f248f98496 0x23f6476835a91f7) (w 0x10c2477c50511dd 0x162a47fc34f107e 0x13404785830c8e 0x1d3c34c882a9203)))) (q (q (q (w 0x240e28785e10a5a 0x1a96352882b0ea9 0x20ae27788bf06b5 0x22fe00e80d50599) (w 0x213e222884f0859 0x13ba482c8330381 0x196c2be49078356 0x104420987c88afb)) (q (w 0x1b3c34b87f08cb7 0x3841be49098df6 0x44c48288cc9217 0xa041ee8544920b) (w 0x243e18884e0921b 0x1a04166804b0a52 0x96c12e829900b6 0x14a2488c50f04f6))) (q (q (w 0x244e26d833b0622 0x205c21688030ca1 0x245e28389158582 0x246632d873f0e6e) (w 0x246e48288c70f25 0x1d8a48cc9190e65 0x246448d820b0402 0x7fc460491b8cb6)) (q (w 0x141c0958415102e 0x1e443b5877f0e7a 0x6ac48d87bd0f7e 0x138424084951183) (w 0x9ac12082830316 0x82c46386d0923b 0x1b6c3608411123f 0x16c0d586df0d9a))))) (q (q (q (q (w 0x118c489891d04fe 0xf4c120845908ba 0x15041ed83dd1222 0x244602e850f0a86) (w 0x178242fc85f0385 0x2486488891d89aa 0x1b6c2088201118d 0x1b7c36486c10da2)) (q (w 0x220413e805b08ba 0x6ac26082410a8a 0x143c02e84c5098e 0x249616088fe9247) (w 0x117436d89278226 0x1054368838d0686 0x1b7c36b86c10dc6 0x248c1e983dd00b6))) (q (q (w 0x13040dc805d04c6 0x244426384c50976 0x248406c83ad08c6 0x1b3448f86c09247) (w 0x38442983c2923f 0x16c1ee854501ba 0x247c22e86da9253 0x24a436f86e3082a)) (q (w 0x904491804904b6 0x131c0d584bb0982 0x143c02e8911098a 0x244649080d908c6) (w 0x23063bf82431181 0x247e1c683431175 0x181412187790efa 0x44c217862f0c92)))) (q (q (q (w 0x230432d89191236 0x9ac13d827f0356 0xe341a189248c5f 0x1b5c3688113082a) (w 0x1b7c36086e30db6 0xf6c1ee862f00b6 0x13542a0854307a6 0xeb402e845908c6)) (q (w 0x1254240850f0a5a 0x18be48888af094a 0x1b7c36889170d91 0xd0c1a746d78cb6) (w 0x217e42f89069183 0x143c483c3db1019 0x76e01881da9223 0x23ee09588fb0889))) (q (q (w 0x1efc39e8507082a 0x23ea48bc76b0f7a 0x20dc17048fb8a0e 0xd0c1608035069e) (w 0x246e3c987250e7e 0x18ec1a784e50889 0x17bc33186270c02 0x81447d45ef8bd2)) (q (w 0xb82300c7190e36 0x17be16080350bde 0x1de43b2821111f5 0x205a2f7c6010bde) (w 0x1cdc283844510aa 0x196c48d85ef0e66 0x1cf410889168bdf 0x17ba300c77f0e46)))))))) (q (q (q (q (q (q (q (w 0x118c3008529075a 0x13f40d384d508ba 0xe6416482d70566 0x11641bb837d06fe) (w 0xa0413e891104d6 0x12d4070850f10fe 0x2472159c3dd11ca 0x43449245ef875a)) (q (w 0xf0c06b81d50c03 0x215632d85270956 0x1fac0b386010215 0x3641e180430092) (w 0xcfc27b84d5115e 0x17bc09f865b09f6 0x2394287887f123a 0x1164488805b07ba))) (q (q (w 0x4ac405404380ba 0x1cdc10881ad0a0e 0x1de43c987650e3a 0xa0413e826b0086) (w 0x239425a80dd10a6 0xb5c1bd839906fe 0x196c07082b3068e 0x16c1ee887f08b2)) (q (w 0x118c287891100ba 0x4ac20a880a8087 0x1cf410881ad0a0e 0x1dac3de87bf0e46) (w 0x10c231845d0efe 0xd1c16b837b0732 0x239443f84b50566 0xf7413e828101c2)))) (q (q (q (w 0x9ac22c850f00b6 0x1fea021c05d1222 0xeac11f82e9048a 0xd0c2eb8619111a) (w 0x17241d687910cc6 0x1a940f287bf0a5a 0x814283812b092a 0x1ef439e84e1035a)) (q (w 0x1dac35186d90e0e 0x4fe22e89130efe 0xfc41f7828d0295 0xa3616e82db05be) (w 0x8b427d807506f1 0x4340eb81d50a16 0x1d3c3c7828d0866 0xb2429683ad01ae))) (q (q (w 0x1a6424082cd01b2 0x112440b89030ef2 0x187c2d1864d0c72 0x19bc33186490c52) (w 0x7942e385c90b9a 0x9ec02a826b0c5e 0x125432d83c704fe 0xf4c488891309c2)) (q (w 0x131c287805d0a82 0x4ac22c80430316 0x14341cc871a80eb 0x1d40fe82050412) (w 0x246203ac04304f6 0x13ba146c4950902 0x1d414642b38c9a 0x4fc48984e1035a))))) (q (q (q (q (w 0x9fc2a083c707a6 0x10c263818b04f6 0x244422c862f04d6 0x215203ac50f00ba) (w 0xd0c1c68915034e 0x98429683ad0eca 0x1d2c3498769059a 0x125432d848100ea)) (q (w 0xf4c09f891309c2 0x9ec13f8541078e 0x9ac02184c70316 0x17448884590c5e) (w 0xe3444740758a1e 0xeb43b282c1051b 0x1da416682610a5a 0x1394283874b0d26))) (q (q (w 0x125432d848100ea 0xf4c09f891309c2 0x9ec13f8541078e 0x9ac02184c70316) (w 0x17448884590c5e 0xd0c14640758a1e 0xeb43c9828d8582 0x1ec416682610a5a)) (q (w 0x196c03a86a90eae 0x9ac3178459027e 0x12041e3827f04f6 0x244448984e1092a) (w 0x143c02e854107a6 0x118c021818b098e 0x244402e850f03c2 0x8140d688aa8087)))) (q (q (q (w 0x22bc12c86cd00eb 0x18e432485cd09aa 0x12ec3718415088e 0x141c2878543096a) (w 0x1b2423186c10256 0xc431786c5104e 0x116402186df005e 0x78612c8282827f)) (q (w 0x4940ea81a70dad 0x129434080050db6 0x125425682cd01ae 0x78429688af0902) (w 0x1b144138463027e 0xc402780510d02 0x11643178043005e 0x2242021c50f00ba))) (q (q (w 0x153c47340518822 0x73c06a8084827f 0x89428641e183a6 0x11c024826287e3) (w 0xefc1e0804a894b 0x2341c5835e8b8f 0x11c02284b28bdf 0x18be09c81fa8c03)) (q (w 0x18e63e885010f45 0x19363b385010eed 0x193428185090f59 0x1a0613787628c9b) (w 0x14d2253c4a9094d 0x1ec0e144a9896e 0x1042aa85b68d27 0xf3c1a2835a8aab)))))) (q (q (q (q (q (w 0x10430e85788b6f 0x18761e985448af3 0x12a2bec57d0099 0x14b224bc4970932) (w 0x18fa24cc52b10ae 0x19642df463f8cc6 0xf0a352c1c10b7f 0x192432046a981a6)) (q (w 0x1b0624a852a8c83 0xa42364c0f70559 0x48a366c0e9041a 0x7c0924123803e) (w 0x4f6018813c824b 0x49a07fc06901fd 0x74044401f803e 0x49e01082c48113))) (q (q (w 0x282051c02f0145 0xbc04f40a1805e 0xb160198814813f 0x40207ec06901f9) (w 0x1a407d410180d2 0x68e03581a281f7 0x21a035c06b0349 0x740424087803a)) (q (w 0x216036833c803b 0xe2036c06d0675 0x84163402d805a 0xe601982d68043) (w 0xb520d2c03305b1 0x144c43f42c78066 0xb5e032833285ab 0x203201bc013006d)))) (q (q (q (w 0x9c04742d98a1e 0x24e0138092811f 0x3aa08bc017022d 0x18c0cd40eb80c2) (w 0x24601380908337 0x17ba199c1b30c5d 0x1a424c433b8a12 0xcf601487f080d3)) (q (w 0x213a24cc0270fe1 0x104c48a45ef8822 0x156e2ad80008c5f 0x22afc55f0001) (w 0x15dc02040018ac2 0x1062bd80408ac3 0x5d2026c5830099 0x194427741758b66))) (q (q (w 0x15ee32584ee8aef 0x13ba2c1c64f09dd 0x195427745b38ca6 0x5d6324817489df) (w 0x165a309c6270c25 0x19bc30b45978bc6 0x15ee337857a8bc7 0x18622ebc6630bad)) (q (w 0x198c15946178cc6 0x160e32c85828567 0x15c22f9c65d0be5 0x195c2c445718cae) (w 0x167e32b859e8b13 0x17da2adc6570ab5 0x191c2af45f78c8e 0x136323804c8abf))))) (q (q (q (q (w 0x102000c5db0001 0xbc00740418bb6 0x14e029800e805f 0x3a2edc67d001d) (w 0xc400740238046 0xce019800e8063 0x3a027c04f001d 0x1b1400746198d76)) (q (w 0x191e374800e8c4f 0x16a007c6d1001d 0x1402d40038006 0x1e003805a800b) (w 0xde02f8025006d 0x176a00dc01b0059 0x19fc011402d8022 0x16e34386188047))) (q (q (w 0x191a2edc68f0c4d 0x1a6400746198d62 0x189e1c187f8801f 0x48a323c1111035) (w 0x5f423f412382f2 0x44c0e0417988ea 0x6ac324c20b02fb 0x7440c181248c97)) (q (w 0x894391464f83a6 0x44c41146518ed6 0x1c5c112874a8ca7 0x48e08281228cab) (w 0x195e019803108a5 0x6dc017803103f1 0x196604d81f4836f 0x19763b586530e95)))) (q (q (q (w 0x198e10882050e31 0x198c39982070e29 0x6e033801a8cc7 0x7440eb81b10249) (w 0x19be07180a080cf 0xf7e1f1805707bd 0x10941f1c1b109f9 0x140c13985388cfb)) (q (w 0x1f4c24187c08d1f 0x1b16209842c8d77 0x1b4632d84830859 0x1a0629c868f0d01) (w 0x1b5e13782730ec5 0x1a0434784ff0ed9 0x105427f88a28db7 0x1b8e34787188dbf))) (q (q (w 0xc8c23f817902c9 0x125c23a417980b2 0x1dcc34787e28dd3 0x63c0c9810a8fd7) (w 0x202e1d887ba8ff3 0x20563b784830ed5 0x1a371c6e30e5d 0x1eda40bc3db07ba)) (q (w 0x58423d481b8762 0x1eec1e487ac82c3 0xf2c1e7879e909f 0x192a427c84f10a7) (w 0x219c29c464b8486 0xbaa42ac26f0c96 0x178c2bd83ab0826 0x212446782f70b76))))))) (q (q (q (q (q (q (w 0x1fbc15385f30482 0x17ce0d583f301ce 0x188c2df8237119d 0x186a2f9c5390be6) (w 0x167407548578c06 0xebc433c3f3009a 0x154c2cc80ea90ff 0x223e12487fa8b33)) (q (w 0x1af4377887f0e41 0x1b9c35787f09123 0x1e8a455c70f1147 0x1eca457c7a50992) (w 0xf2447dc7b10992 0x240e2088413115e 0x24463c783c90f19 0x244e3a983c90ea1))) (q (q (w 0x17d248bc4110565 0xd3a48cc2eb0ab6 0xee61dc82c38586 0x233c12485530ae6) (w 0x22ea2b9c83503ba 0x83c2f9491b906a 0x1a3c3b3822110fe 0x1dec48d86210ce2)) (q (w 0x1b4c3cf8855075e 0x1eb43d587010dfe 0x1a7608983430d3a 0x3ac17585f70b39) (w 0xebc1a1891a8bef 0x233c17c888e8e03 0x18242f185c50756 0x44c1a188bb0bfe)))) (q (q (q (w 0x23a447c0650056 0x82c10780eb0b0e 0xfcc01f888f0402 0x18841ad835d07de) (w 0xd0c1d787010c1a 0x15841d682c2811f 0x904124855b0a5a 0x120429442c3919e)) (q (w 0xb041a78433075a 0xacc20987b30a22 0x161e0d5862b106a 0xae418a83130a51) (w 0x1aa41534315901e 0x6dc18a88490a5a 0x13ec27a81b3036a 0x1da411081f509f2))) (q (q (w 0xd7434782c90116 0x161c306867106b6 0x1a8438288550efa 0x1a7404787bb0f72) (w 0x6de0898343109e 0x1df418ac2310a19 0xe0439087bb10aa 0x1c7a34ec37f070a)) (q (w 0xe3c3bd86a1862a 0x1a743d6879f10aa 0x6de42781b706fe 0x1432354c1b30279) (w 0x1cd411080a5073a 0x1a3c137873310fe 0x1bc431086710a72 0x1cec39c83810d7e))))) (q (q (q (q (w 0x1ce41d783811236 0xd0c0db873b0e92 0x4a40a541b7909e 0x83c05481f9032e) (w 0x1dfc43f82210556 0x22c073826f0ed6 0xd741f985390d1e 0x169430686210ce2)) (q (w 0xd141d787070db2 0x1a3c48040a98702 0xb6c1f7861f105e 0x21fa380c35b06ba) (w 0x19d430f853904de 0x1f438086130b52 0x2a441a834f116a 0x1e841d783450702))) (q (q (w 0x1b6438387af0f8e 0x2a642781b70e7a 0x14a4296825d0945 0xbf421941b78a22) (w 0x242212ec2eb057e 0x121c32340a98152 0x1b0c37987f08c8f 0x2a605487018d1a)) (q (w 0x219a0bac48702e9 0x192c13388350c42 0xebc45d86090b8a 0x1eec37687130e92) (w 0x2492133c4e50a02 0x1ce43cf8113075e 0x99e27284e304ce 0x1c163e385010f41)))) (q (q (q (w 0x223e28083810f75 0x223c48ec38d0f3d 0x14043c6426784ce 0x14043a8488f8f3a) (w 0x1c1444782670ec2 0x1f72054c84f0152 0x23c28287cf0982 0x1d1c3e283c90702)) (q (w 0x1e6c3dc875f0f56 0x2a42a385450a1e 0x44c2c340a99156 0x22ea133c7b90e76) (w 0x180c1338587875e 0x99e1a086730ce2 0x14e43dd808f0e91 0x180c45d426784ce))) (q (q (w 0x14e41d78673111f 0xd0413387610ea6 0x1cec34e875284cf 0xfba133c2670702) (w 0xd3c1ad869d85b6 0x19d4301860f0c4a 0xebc1c085390ce6 0xd0413387af0f8e)) (q (w 0xdfc1c786a084cf 0xebc338877b1236 0x1e7c29c88550686 0x1e843d687390ea2) (w 0x972133c84f04ce 0xeb41d5855b0bea 0x185c2098795036e 0x19c43bc862d0b06)))))) (q (q (q (q (q (w 0x21541a281ab0ce6 0x1d3c3cd85390226 0x1cdc34b86cf0f1a 0x1bf43ce86990f22) (w 0xaca12ec84f04ce 0x161c3cc42678356 0x1edc3e187a9068a 0x1f8c29c86730c06)) (q (w 0x976427825d0fce 0x17d6208841311f5 0x9e43b482010585 0x15ac2e2864b0efa) (w 0xb0e2fa85b309de 0x143c47281130356 0x1a7c381873b0ea6 0x17d61a086d50f72))) (q (q (w 0x1afc34586f10fe1 0x17d4380808f0d43 0x23ee2e881e48beb 0x15ec2088413115d) (w 0x6ac1d788bb0bfe 0x1d443cf88e50686 0x1e522fac5f50f56 0x104420987930992)) (q (w 0x1e4c4788796915f 0x1d9410081e50256 0x1724325877904f2 0x22bc2bd82b30b76) (w 0x1e6c1a281ab11ca 0x17d439b878d0e9e 0xb6c1a745f584d6 0x1ef447887c085b7)))) (q (q (q (w 0x246c20a89189237 0x178c1d582f91233 0x1b6435182db0bfe 0xb6a48dc3af07de) (w 0xfbc48d857b0bfe 0xebc306862106b6 0x246248dc3410356 0xacc1a783ab05f6)) (q (w 0xd0448d88350c2e 0x1d543d083af0356 0x1f1435186d90f5e 0x24722fac5f50f22) (w 0x16ec32549198706 0x22bc118857b0ef2 0x6ac472871d0a1a 0x1d3c3cd8389068a))) (q (q (w 0x246439b878f0f1a 0xe043d048af86fe 0x17d445787910f5e 0x1d7404787448beb) (w 0x1f9c3cc87a90f6e 0xb6e16d83ee811f 0x23e2fa808f0f85 0x143c47281130585)) (q (w 0x1ee434f87030e76 0xd041e481ab0daa 0x15ec2ff88ba8587 0xd0c1d789030beb) (w 0xb0c3d5879f11ca 0xb0e48981ab1232 0x22be3d783c90f41 0x240e3db83c90f51))))) (q (q (q (q (w 0x23c48882c3115d 0x23e054826b04ba 0x2a6032806107ed 0x9140cc815b02e9) (w 0x89438d41758222 0x66a122c50d0442 0x23a12ec14d0aaa 0x8843c2408f87be)) (q (w 0x105425b823c8587 0xfde13981e6847b 0x1ffa48cc2010ffd 0xb2c477491b84e6) (w 0x248e22e87de9243 0x1c4c37686b50fe1 0x80409585669253 0x1f2a2b3c68f04e6))) (q (q (w 0x21fa495c45708ba 0x187c05487970dca 0xebc1a8492d8b52 0x1e5c498c07d125f) (w 0x19d429c826f125a 0x22543068613106a 0x24b61a2845d1256 0x1e3a499c45d0f6a)) (q (w 0x1d6a49ac3870706 0x24ce22e89351266 0x24c638d89310ef1 0x24ca49bc0d90785) (w 0x11743d34933909e 0x24ce49189331273 0x24ee295880f126d 0x144424d84750a52)))) (q (q (q (w 0x11543ed493d8832 0xebc16d493f8f9a 0x183c312835b0f32 0xd1433986750c06) (w 0xd6e49e87d485b7 0x14d449f84b5047a 0x1edc0d5834505b6 0x213c49987e70eba)) (q (w 0x24cc3f189330f52 0xe0449687e085b7 0x1ee43af87ab0fca 0x213c04782db0f36) (w 0x5400b81c4811f 0xb0e161877085b7 0x1ea638c82310ec5 0x7d2496c12b0dbd))) (q (q (w 0x2641bb49338132 0xb7616e869c927f 0x1fea34ec19b0299 0x225a4a0c7090dba) (w 0x2640634897871e 0x250e22c8792818f 0x8843b287970ace 0x251642a87790a1a)) (q (w 0x169c467824904b9 0x1214107825d8b7e 0xe6438e8035085e 0xd0c34b86fb128a) (w 0x19c40d584130566 0x215408986730c5a 0x12042bf8794928b 0x19c4159842f0686))))))))) (q (q (q (q (q (q (q (q (w 0x1e5a2bfc6730c5a 0x15ca4a3c79308b2 0x1be43658949871a 0x1af44a4494b89d2) (w 0x1f44a582310dde 0xb6c338850d128e 0x19cc2df81ab038a 0x15824a4c41109d2)) (q (w 0xeb42ad83ef0662 0x1a643678795036e 0x15ca4a5c0a90dfa 0x24c44a5807d0d7a) (w 0x25241bf83990152 0x1894301867109d2 0x6ac0e282db0cea 0x19cc2df88cf0492))) (q (q (w 0x6ac46782410afe 0x15ce08986730b7e 0xe6438e83430b0d 0x7f4107850d06fe) (w 0x180c42a89450ae6 0x24ac32845738ce6 0xebc446457f8a1a 0xe6438e86bd0686)) (q (w 0x50c36f81e50afe 0xa3c46782db00c6 0x90c10586cd047e 0x172c2df81ab04de) (w 0x185c2eb86730c6e 0x15fe33b856d0ce2 0x8843c985670ec9 0x19de3c8877908ae)))) (q (q (q (w 0x22363bf84570f01 0x8c439184570e49 0xebc11e8897111a 0x6ac28686770686) (w 0x2a436787f0847b 0x1894301823d06fe 0x16fc0d582db0cea 0x1af42cc40a98ce6)) (q (w 0xd0c1d7889707e6 0x18942df82db0152 0x8f41bf81ab0cea 0x1ca2054c6730c06) (w 0x83c33bc72308ba 0x15fc11e83990152 0x1b92054c6730c06 0x15fe36c823d88ba))) (q (q (w 0x43c0ae85b10ab6 0x82c467823f05b6 0x16fc0d5826f0486 0x24ae33885d70ce6) (w 0x24c63c8845d0f2d 0x223644685670ec5 0x1c6422b85670e49 0x91444682310e46)) (q (w 0xe6433b45678a1a 0xd0c1d788970ace 0x15cc054892b1262 0xc52054c6730c06) (w 0xf2c05445738732 0xfd417c82ea8153 0x166c2fc80eb81d6 0x215420985570002))))) (q (q (q (q (w 0x2a605488aa87eb 0x9722cdc4b7128d 0x44c3168431057e 0x5342de88ce84bb) (w 0xaac15381970482 0x97431183f301ce 0x9ac08985f309d2 0x1e4212ec53904de)) (q (w 0x6dc1d6825d127a 0x83c01a859b0f2a 0x14341bf83990e3a 0x1b3c3bc87650442) (w 0x1bf434c86970df6 0x12d429c826f0d1e 0x20f444b425d8a6a 0x8c4340459b80fa))) (q (q (w 0x7f42cd82450dc6 0x83c2cd45bd8a1a 0x224444786228be7 0x16f41bf83990be6) (w 0x8dc0e145bd8226 0x1f444b86090b8a 0xebc1a181ab041e 0x185c23883aa8cef)) (q (w 0x188c31087270b06 0xe643918891127a 0x16f433b856706fe 0x6ac12e8343075e) (w 0x14d425a853904de 0xf9402a813c84bb 0xde41bb82d1059e 0x11c41ad87c287cb)))) (q (q (q (w 0x185c1a783ab0582 0x188c31086030b06 0xc41f2837f10fe 0x7e427d81b3036a) (w 0x1cac04c821f03ea 0x1e1c1a183af0cee 0x1ac4373870f0fd6 0x9ac0d5825d0f32)) (q (w 0x14d425a853904de 0xd6e08787fa84bb 0x2a605483cb04b9 0xfd43e2845d0fb9) (w 0x185c31288970756 0x19c433a86030b06 0x1acc37581ab0ce6 0x9761e583af0686))) (q (q (w 0x1e24396822110b1 0x1a3c13786770eea 0x1f841e5825d0a72 0x23c35080a90f36) (w 0x1f4422c87de8153 0x192c2dd857b0822 0xe6428682310f16 0x6ac08985f30e5e)) (q (w 0xf9649187c684bb 0xebc1a1874904ba 0x23c05487e30f3a 0x97622c87b48153) (w 0x11743da43f58f62 0xe6439045678f5e 0x16f60fe820f0a1a 0x1f43be85730e41)))))) (q (q (q (q (q (w 0x16f40d581c50c96 0x10441fa45bd8226 0x6ac2de85bb0af6 0xd0c04785670e76) (w 0x2a43db80a90f1e 0x128c295408f8e02 0x159e46f87948153 0xb92219c1130865)) (q (w 0xc01845bd806a 0xd041ae45f3800e 0x1b340d081c28cef 0xe6412241a180fa) (w 0x43c46746818e36 0x15cc3d042498492 0xb041ab46998e46 0x1b3620987a48d63))) (q (q (w 0x1b8e3d285730e4d 0xb041a784e91039 0x17c031814c8dfb 0x4e416985f28fd7) (w 0x21661cc83f0907b 0x21fe2bd8629085d 0x1dda446c6071169 0x1eb2447c78b04da)) (q (w 0x90c0d048918682 0x49e093843e8343 0x1bf405c83ed05c9 0x1f41c780350582) (w 0x15ac2e085651006 0xb821f6c5c30b2a 0x3a438b48b58582 0x248e209875891bf)))) (q (q (q (w 0x1c0c34f86d50fe1 0x24f620888c69257 0x16fc32983e50fc5 0x25161dd866d0cca) (w 0x2d24a3c2490ff5 0x18624a4c5c30b2a 0xe341f74619800a 0x1adc000494b85f2)) (q (w 0xbac2fc80018082 0xeac2c184711296 0x9241e583430a6a 0x178c417862505b6) (w 0x199432f86690b7e 0x1ade0d583bb0cda 0x19942df86531261 0x22ac35b83b10cda))) (q (q (w 0x19b4432865e8ca7 0x194c04746b78762 0x21961bf82448ca7 0x24aa4a5c3050ff5) (w 0x3aa329c6a10ca6 0x158c02685f90b3a 0x18941d5853508e2 0x19a42c185e3105e)) (q (w 0xf2c33686650cbe 0x206c373870f0686 0x213a026c1ab0f32 0xbfc2fb40eb90b2) (w 0x21741a783f307de 0xd0c2c183ab08e2 0xfbe1e586030356 0x1b3c3b2886510cd))))) (q (q (q (q (w 0xf2c29a83ef0df6 0x19a42f1882f0c4a 0xec433686650cbe 0x8040fe808f009a) (w 0x24ac329820f0416 0x15f42e98212809b 0x180c39b8343112e 0x19b4139826f0cca)) (q (w 0x1bc435f83b10d6e 0x23c329804d0e76 0x21942cc83f2809b 0x1ddc3f1872f01d6) (w 0x2514100820b041e 0x189437686b50f76 0x1e74405866d0cd2 0x136047804d0e92))) (q (q (w 0xc00380050bb5 0x3a4148408f8dea 0xc1c03640eb848e 0x84e0d683f680db) (w 0x93428e8169047d 0x13602687008523 0x7ca0d0c1ab0341 0xd417043ef826e)) (q (w 0x1f5420987c287ef 0x10fc091847c88e3 0x167620885828b33 0x174e04c839911a9) (w 0x1a5437c86cb0fe1 0x68610681a08bb7 0x1b94356870d0fe1 0x17e605781c28bef)))) (q (q (q (w 0x19b2329c20f1125 0x19842e446a1815e 0x1bd61da866c8d6f 0xcc43fd480b8cc2) (w 0x217609588608663 0xd4a1f7c1b307dd 0xecc3fd486780fa 0x105415948d58756)) (q (w 0xac013835e928b 0x2a628880a8929b 0x6dc054825b0b8d 0x1fac08987068153) (w 0x12be2578828929f 0x2a2414c8030aed 0x79a054c1b70782 0x1b743f844998932))) (q (q (w 0x1bdc3f849518e12 0xd4a4a9c6c70d22 0x8044a349559076 0x25661e0852c92af) (w 0x1acc38886eb0fe1 0x98e0c382628dd7 0x16ca449c20d1125 0x87c063495b8ad6)) (q (w 0x1b6438387fa818f 0x197c2f183aa92bb 0x25861da879892bf 0x1e5a063c0f9018d) (w 0x25243444963876a 0x54009803f05b6 0x3e410f80cc8d13 0x25261e787a0843f))))))) (q (q (q (q (q (q (w 0x159e24084950acd 0x2596032805f05c9 0x3324b3c6650cd9 0x1c017496981f2) (w 0x20ec1a8496b800a 0x92c1da81c312db 0x25c610d81f292df 0x702414c8290859)) (q (w 0x16fc217897389d6 0x91c28e49758c5a 0x82c08989748a3b 0xacc2e4497584a2) (w 0x1f4303835292ef 0x10324bcc341070a 0xe14433497b81ea 0xacc30648678682))) (q (q (w 0x207a4bfc35f12fb 0x14ac294825f04c2 0x97c130804a903f 0x2dc14481ea9303) (w 0x21b42cb85d10296 0xd419d86110c2a 0x4ac04685050596 0xa26476844883d7)) (q (w 0x12a476c50506be 0x225224ec49f093a 0x3742a2449f8a0a 0x40608080fb07fa) (w 0xfca1fec57b0cbd 0x14244004845908a 0x19fc00887f0912b 0x8cc28640118d0e)))) (q (q (q (w 0x71427489548467 0x71233fc2c1103a 0x23720e2c11307da 0x111c2408197065e) (w 0x201c216814b05ca 0x1734315886d0aca 0x4ac28388610b92 0xe5428641978822)) (q (w 0x1a1e1ca81e287db 0xd3a4aac3d705b1 0x260e41a82b30852 0x7924c2c6610a36) (w 0x9d40fc498784e2 0x1f44b749898266 0x2636165833a9317 0x20624c7c4f30a81))) (q (q (w 0xa7c20349918462 0x262e1a1898a9327 0x7524cac5d103d1 0x25a20eac1d3052e) (w 0x104441549698736 0x19fa4ccc2cb132f 0x1f40e2467f8226 0x1ac61c886b0838b)) (q (w 0x266e28684610469 0x1f41c286071131 0x267623182348c0f 0xa3a4cfc4150b65) (w 0x50c4d0c2510a96 0x13bc09588fa8287 0xa3e0b5828e91f7 0x93e127810f0381))))) (q (q (q (q (w 0x268e1a183b506a1 0x22f24d2c3b50a3d 0x150a4d3c343070a 0x20bc47149a984f2) (w 0x6460c8813c91c7 0xd7a4d5c4ff0099 0xed4473435f8682 0x259e3018966935b)) (q (w 0x15a24d7c3cf06b9 0x13ac40e45698116 0x26ba33fc1130cfe 0x2740fd49af868a) (w 0x90c0d589049363 0xb2c16083f69367 0xb04420867e936b 0x26de26485429083))) (q (q (w 0x2102350c6a11045 0x5cc2b0484180fa 0x4443fd49b98ab6 0x2a600880a88223) (w 0x8c02d802d0fe1 0xb606980fc8047 0x74202dc41311fd 0xc2417849bb89ea)) (q (w 0x26f61e785348613 0x1ff2251c0110945 0x4402547fd8022 0x212600888488097) (w 0xb32442c0111109 0x440f042cd8022 0x125e008849683c3 0x129a2e3c0110b8d)))) (q (q (q (w 0x4403444a78022 0x195e008865680d3 0xc2019c0110065 0x4402940318022) (w 0xbe008802e80a7 0x1ba2027c011009d 0x440db46e98022 0x17ce00885f2836f)) (q (w 0x127241ec0111079 0x44257449d8022 0x25ae008896a895f 0x207a4c0c0111301) (w 0x1cc0f040118022 0x141c42e407383a6 0x234392481f8f46 0x14240f281e70256))) (q (q (w 0x384050485d903e 0x6a40ff81e4937f 0x6a428489969383 0x1de03b866e932f) (w 0x10602086450921 0x1916268827b0a85 0xf744e1c27d0a89 0x228624688a0938b)) (q (w 0x18b42df89730861 0x128c130852c92e7 0x36402549c78a22 0xe2c49049c9862e) (w 0x22661c288989397 0x6460fb819103e9 0x192a4dbc513136d 0x28a445c1131116)))))) (q (q (q (q (q (w 0x28e06680cb00de 0x33615985c91001 0x24124e5c3cf1395 0x199c28d49058402) (w 0x2736160842d1006 0xed428d49cf8776 0x24861a0892093a3 0x7d24e9c483085d)) (q (w 0x7820a9c1fb02a6 0x20024eac1d300de 0x9e42a2480184e2 0x7d435481f893af) (w 0xef415e834e8d53 0xef624a8528857b 0x27662a683cb108d 0x183c33b49db8ce6))) (q (q (w 0x40c09246778ce6 0x277e0d7897093bb 0x27863418573013d 0x7a24f1c1ab0b65) (w 0x6a40f4486390c6 0x2408181e093cb 0x27a609881f293cf 0x233a4f5c07b03ad)) (q (w 0x80408984331066 0x273e20889ce93db 0x70a4f7c9950c79 0x146a4f8c07d0406) (w 0x6b40f449f38a92 0x2754004819093eb 0x232a4fbc1af03c2 0x150a437c03510de)))) (q (q (q (w 0x7da469c5d111a6 0x27e60d780990432 0x23424fdc1030321 0x15a40a448d183fe) (w 0x15a62c885a7016e 0x27f6004811d03c1 0x27fe120807b03a1 0x1822500c27310c1)) (q (w 0x142f94a038b2e 0x76e02e81da8be7 0xc00380050cad 0xe144c5465780ba) (w 0x8744c44a05841a 0x281e2a588e69313 0x22b24d7c501135d 0xcac0bc48ad882a))) (q (q (w 0x93e105824e82f3 0x23da4d9c20b1365 0x140c4c348f78a12 0x25063538940930f) (w 0x262a075c54f01d5 0xe144da498b8356 0x20062808800936b 0x25ba504c5310099)) (q (w 0x8140f5496f8356 0x5e00b811083d7 0x2352088c4111399 0x6d432c48d58686) (w 0x22b627f88ac8cb3 0x1b4247bc20311ed 0x81c40046d188d6 0x27360dc8a089003))))) (q (q (q (q (w 0x7aa4b7c34312dd 0x83c0e241eb8716 0x17ce02e85f2838b 0x17ca504c09d06ed) (w 0x3841624a0b8326 0x1ace35987f0941b 0x150a507c19509a5 0x132c2a04a11899a)) (q (w 0x284250ac3db1427 0x4cc0f94a1784fe 0x3a442288969433 0xf244154a1b871e) (w 0xec41da878e943b 0x174001896a943f 0x1514506854092d7 0x3841414a0d80ba))) (q (q (w 0x7fc10587329443 0x197632e87329447 0x1d3a1fec3fd0a35 0x6b43a54a258686) (w 0xd041c18050944f 0xb0416585ee9453 0x10b428c834e8bdf 0x111228cc62b106a)) (q (w 0x183431a849f0a66 0xd0420882cb0a32 0x111616083830a02 0x14ea299c22103e5) (w 0x197a515c2b30ce2 0xe541ba48e391c6 0x28be0428404945b 0xbc2518c3cf0c4d)))) (q (q (q (w 0x180c45c42b18562 0xf540474a338cca 0x67c156408f87a2 0x20361eb880c946b) (w 0x3ea51bc4b70eb1 0xc841584a39819e 0x13dc07180788563 0x4ac2244a3b89f2)) (q (w 0x28fe117850c947b 0x271e02e89c70a51 0x1094520c18d02c9 0x592521c47508f6) (w 0x63e23e8475031e 0x17400180070045 0x291e1c3849e948b 0x209c10d806f0c9d))) (q (q (w 0x2132524c1b50012 0x128c23b484d872a 0x89c03344a380ba 0x6140eb42278106) (w 0xc4404241d7830e 0x1ec2042c4070816 0x1e12525c7690256 0x1862526c7df04e2)) (q (w 0x192230cc05d000e 0x104c4e9464989ce 0xd141e4849e93a7 0x1ff602e87fc949f) (w 0xb12025c05d0095 0x17442442c580ba 0x221602e88849093 0x22fa166c05d0599)))))))) (q (q (q (q (q (q (q (w 0x17424b48bf80ba 0x171e02e85c6892f 0x205a253c05d094d 0x174003481780ba) (w 0xe02e8002800f 0x1ba2002c05d0009 0x1740db46e980ba 0x20f602e883c836f)) (q (w 0x12ba24ec05d0939 0x1744c044af80ba 0x4602e80109303 0x2722054c05d0151) (w 0x5bc147405d80ba 0xa3e165882a82df 0x4e609c813108d1 0x12234c4d10a85))) (q (q (w 0x150c07283d704f6 0x124e4c4f3131e 0x1044434416382c6 0x12ac4c04a518c96) (w 0x2956296852914a7 0x187252bc15908ed 0x5b44a54a598a1e 0x19944d0881311ce)) (q (w 0x12a0b6c54b0bbe 0xb3212ac25704aa 0x149e29381d10106 0x11ec23a810902c9) (w 0x62403541098a22 0xd04280882a82cb 0x205c1a3837c9297 0x296e00d80ca9343)))) (q (q (q (w 0x297626784d112d5 0x297e09d827f03e5 0x1aa530c11d03a5 0x114092406b82fe) (w 0x28620bfc1e1003a 0xb9250cc1af042e 0x35c00e4a6385ae 0x177433085e494cb)) (q (w 0xae2075c24701d6 0xc3e176832d061e 0x4ee09d883d06f9 0x13a2eec4c10a8d) (w 0x11444d0837d0692 0x27414080550666 0x167c2b0445187ba 0x17964b581f68b3f))) (q (q (w 0x76c0d7821504ea 0x6640a6483d84ee 0x62c270416f82de 0x27413b81fa8333) (w 0x29a614089b094cf 0xca52ec09d14b9 0x25bc3c4403385a2 0xb3c4d042d180fa)) (q (w 0xf5c47249a1800e 0x9fc140800694d7 0x29be263854294db 0xebc44b4a718a1e) (w 0x7ec228813a94e7 0x17ca228c54714ba 0x139445d4a5d87b6 0x29761ee8a5c9177))))) (q (q (q (q (w 0x29d63c3854b0fc5 0x29de12f84ad0a55 0x221253cc2750555 0x82c0a4488592b2) (w 0x13c423c49598226 0xed43e7447988f6 0x29ee1dd877c88f7 0x29f63b385050ed9)) (q (w 0x29f428485070f45 0x1e341c7871e94fb 0xe143904a7f8f3e 0xe243c74a818702) (w 0xe2653f8a810e3a 0x1e1253fc5050c71 0x2a0e3ef8a818a96 0x2a163ef85490f69))) (q (q (w 0x196c3df84150f79 0x18e627f8638950f 0x1ef2544c2cb0f95 0x1f82545c7bf096e) (w 0xa742704a7594ea 0x29fc31c87ac853b 0x2a3616588ac94ff 0x2a3e3df87a10f7a)) (q (w 0x1e4a525ca4b0e75 0x1e9a548c795082a 0x1ca2549c7970682 0x1e143ad87b50342) (w 0x2a5e20a8446952b 0x32406580cf010d 0x1d4c2a487608193 0x1eb445287d09533)))) (q (q (q (w 0x9fc00248a594fe 0x13d40854a9b8502 0x13fc281876c953b 0x6540c68476953f) (w 0x1aee35d87dc9543 0x2a72551c5690ce5 0x141c3e84a9d89e2 0x1d52552ca9f0eee)) (q (w 0x9a2553c77f04a2 0x1c92134c0470092 0x1ef43ab87b1038a 0x139c27f87930e7e) (w 0x2aae54287dc9553 0x21e24a5c2cb1295 0xd044774879835e 0x1e142a787b4955b))) (q (q (w 0x2ac610a864e955f 0x74a51bca370ead 0x12dc29d4ab3835e 0x2ade02c8282956b) (w 0x1ce255cc3830f59 0x1e7240fc767103e 0x6b44144ab99572 0x23ae4c088ea9577)) (q (w 0x1df255ec19f09c1 0x1e2255fc54b0a92 0x2afe55f87b90a9a 0x1dfa0ccc1950331) (w 0x1e40274ac190e2 0x92c123874c809f 0x2ac60d78ab080f3 0x1502561c29f0815)))))) (q (q (q (q (q (w 0x85c5594ac5832a 0x2a0e54187dc842f 0x1f7c3da854d0f09 0x1e1c2a787b6958f) (w 0x10940274ac98fc2 0x1b343d0404f89f2 0x2b2e136877e8d9b 0x1382566c0090249)) (q (w 0x9bc3bf4acf833a 0x54e27a815295a3 0x1edc395838f0f31 0x2b56139876495a7) (w 0xba513c1ab144d 0x167c08b4ad780de 0x1e34523878e822f 0x4dc0fd459f8f26))) (q (q (w 0x127c3b64a4789f6 0x1dec136881e95b3 0x12ec2a34adb8ece 0x1dc4544833a95bb) (w 0x291c0184a898e52 0x2b7e27d81fb0be6 0x2b863d188bd0e49 0x2292448c8910f39)) (q (w 0x137c15548a5900e 0x6bc49989f695c7 0x1054452857695cb 0x1ddc44881ad0256) (w 0x22963ec87d10e92 0x1d2573c0790a3d 0xe41bd40758256 0x238e471887095d3)))) (q (q (q (w 0x21c2575c2c91159 0x24743c6456f8ade 0x2abc3ee491d926a 0x1e04136876c926b) (w 0x13f4083864e95db 0x2bbe0d7821b1566 0x1cfc3c0864b0ead 0x23243a54af18f7a)) (q (w 0x2b5c0c84af38e62 0x1b443f6889e95eb 0x1fb656c87668da3 0x227e3c082710ed9) (w 0x1cba526ca4d0ee1 0x1eb43bb878b03d6 0x114a56cc7d10e92 0x218a193c3270656))) (q (q (w 0x218e1008035011a 0x138257bc4c7159d 0x211c3b74af98346 0xcac2704afb8f06) (w 0xd0424f4afd863a 0x1dfc423876a95ff 0x1d3c0898736908f 0xb2c1c18aac9603)) (q (w 0x1e1c2a687b6955b 0x1ae438e4b038fc6 0x252c3de46b98eca 0x1c8a582c7910f42) (w 0x1c7a583c7910722 0x1e2a584c3830722 0x2afc3f287bb0a9e 0x1ee40e2872c8fcb))))) (q (q (q (q (w 0x1d7c3cd87470f8a 0x25d64ba8664957f 0x1d92585c4111095 0x2b62586c7370256) (w 0x141c3b94ad99122 0x4ac54b4b0f8f9a 0x1ce43d187a50ece 0x1b5e36b888e9623)) (q (w 0x15c447c0db0109 0x106c20e802e9627 0x1ecc4968768962b 0x12dc4774b178e76) (w 0x15f42da819a91df 0x16d600186188afb 0x24b40d48809130d 0x83c05a46198256))) (q (q (w 0xb8c17f82d69633 0x29404842ff85c2 0x92c0d5823e8123 0x158c2fe82fe9637) (w 0x106c20e8af485ff 0x106e0d7843f03a6 0x1daa2b1c83d03e9 0x274a57ac73d1192)) (q (w 0xa42244b1d8226 0x21c43c044498056 0x102407a839e963f 0x4344f5439f880a) (w 0x1bfc16582e293d7 0x27a2171c06500be 0x1841fc49e98366 0x6ac3a9406580ca)))) (q (q (q (w 0x2c860d5875087f3 0x582591c0090039 0x14ba0b0c497097e 0x792592c4ad04b6) (w 0x6b447d4b278b92 0x2ca62ff889891f7 0x2342595c1ab0af5 0x11e2596c4311066)) (q (w 0x742036c4e100da 0x2042597c0cf01a2 0x9fc2a1481182b2 0x131414185469663) (w 0x1e32599c05700b2 0x1e8259ac7931616 0x2cde3de879115fe 0xaca59cc2e30e11))) (q (q (w 0x92c4824b3b835a 0x2c3435c4905835a 0x21843b246b98f26 0x3741414b3d961a) (w 0x1d44048a3c8507 0x151a5a0c2cb167f 0x134a5a1c4c704f6 0x14a269c05700aa)) (q (w 0x14e19483250572 0xc963c282430eb5 0x2d163aa84110ead 0x1d943a588970e31) (w 0x9b444a4b478ed2 0x2ade02b8ab6912b 0x16d25a4c11f042d 0x6822dac27b04fa))))))) (q (q (q (q (q (q (w 0x201c42541a184da 0x2d043ba4b4b8aee 0x1e725a0c7470f12 0x1f1a5a6c795096e) (w 0x28dc3b04a8b9516 0x27ee4fd8826969f 0x27a5a8c2670ea9 0xe40708b538016)) (q (w 0x6ac12188c696ab 0xf361e6862696af 0xd41398209032d 0x27dc08689d296b3) (w 0x6442118ad696b7 0x19f40d78aef09fa 0xb2c2ac4ad78436 0x40c018455989fe))) (q (q (w 0x1ec086859295df 0x164e16081d1039e 0x17fc40e89eb06a5 0x164c0d3857b0c52) (w 0xe2c38e49eb8582 0x3845714b5d8706 0xe6c065840b0146 0x118c00d823101f2)) (q (w 0x2c04431871c8197 0x1cdc3b28b0d0e9e 0x2b8e1cd83f090c7 0x1d4410581ab118d) (w 0x25e25afc7390ef6 0xb0455d4979841e 0x282c4b588269577 0x6c44fe496b8502)))) (q (q (q (w 0x9dc09e897093fb 0x106a4b8c1af00aa 0xf8a20dc439086a 0x28a43e04435883a) (w 0x20a221cc7a70f2e 0x14142f74b618582 0x2d8e4d587608bdf 0x2d96100820f0e31)) (q (w 0x23ca038c0710039 0x2d9e230821b0836 0x73a529ca530a59 0x1c60c281d700e2) (w 0x1e743c7854d0ef1 0x1d24448892683af 0x15344e648918ec2 0x1d543e3877f0f5e))) (q (q (w 0x2da64ad834e939b 0x1cba5b5c54d10a9 0x2db63b08749038a 0x14aa5b7c09b0321) (w 0x86c4fb4b71830a 0x1434062839c96e7 0x2a5654a879696eb 0x1d4221cc4390f95)) (q (w 0x1d5c3a787551452 0x1d9c1e6876a96ef 0x10442fa43cd8eee 0x1c6c03e86b096f3) (w 0x13b440281d08d63 0x17244004805834e 0x5b2400c1ad0566 0x25dc03a4b7b8b06))))) (q (q (q (q (w 0x20725bfc1ad16fb 0x80c38d4b81821a 0x83c4204b8383fe 0x1cfc39283411083) (w 0x1e8c1c187a30eae 0x6b41038894970b 0x2e0c1038716912b 0x2e1e20a857a840f)) (q (w 0x12dc4a286710a6d 0x2e2e42e87149713 0x1e725c6c50703cd 0x1d825c7c78f0a92) (w 0x2e463a9874d0a9a 0x1d0a5b6cb6d0f8d 0x1f043ad8729038a 0x1c7444a87649727))) (q (q (w 0x1db25cac78d0ef2 0x18c14a4ae195c2 0x61c02e429580c2 0x61e157830880bb) (w 0x18e203bc36f00ed 0x6c453043098a62 0x85610a88788c73 0x84a103c287040d)) (q (w 0x144425142138a06 0x21e62898a148947 0x31a50ac387149d 0x108445840c7872e) (w 0x10861a18a72872f 0x1d21dec5110779 0x12b455e40758a0e 0x270e1ec89c29163)))) (q (q (q (w 0x12a2527c38315fd 0x1140b044a989fe 0x29160028a4482c3 0x212a51ec5071479) (w 0xe44420484b8a0a 0x13e27b804e9083 0x2c2a464c5071191 0x6544b54a618a0a)) (q (w 0x89e022822692d7 0x238a2b7c54b0add 0x82c30c48e38a96 0x15f6031857c8c33) (w 0x2cfa20bc4170835 0x6d45b7441b8a0e 0x21be107886e957b 0x156257fca7d1621))) (q (q (w 0x23d45b34387870e 0x23d627f8b888ab3 0x2d02075c54f01d5 0x14145a54b0b8a0a) (w 0x200628488009623 0xac2452c64d1149 0x63423f8aa1061a 0xac60ed84530cae)) (q (w 0x107c1eb854301ca 0x195e26485130a82 0x221644288871091 0x221e53b85c714a9) (w 0x15742a083dd0561 0x132420f8513136e 0x107e28889c68563 0x13a4dbc513142d)))))) (q (q (q (q (q (w 0x95c113404f8846 0x95e21b8416844f 0x23aa20bc0091579 0x141443144378a4a) (w 0x1de42a7878e90c7 0x1c842a7871a91d7 0x2a6c52384fc938f 0x1c5250bc0050366)) (q (w 0x90c0d588930c96 0x2af61218b5e948f 0x2cfe20c84931541 0xc0038005001d) (w 0x1e13d8a6e800b 0x1c8a007c27b1421 0x146a508c77f1126 0x1eaa28ec51d14f6))) (q (q (w 0x9fc5374a7b9616 0xacc46c88049617 0x2252402c8350cc2 0x1dac46cc8bd1186) (w 0x9fc50c4b418e46 0x69c2998a269433 0x2d2e31a8a3c8a67 0x17825afc60306a1)) (q (w 0x8144c34a5394a6 0x28e1cd80a296cf 0x2dea5b7c2550559 0x2dee0d4827103fe) (w 0xac013802911d9 0x2c340d489869713 0x2e5e39b820b0eca 0x182a5ccc2cb1479)))) (q (q (q (w 0x256c44b460b8682 0x17e62fc851e92b7 0xa945cdc0d101f9 0xc40fb4b9d8556) (w 0x76c0fb4031805e 0x17b604c85ec973f 0x1f4a5d0c183003d 0x7fc3424ba38c32)) (q (w 0x7fc10287308d0b 0x1d840d58b6c974b 0x21ca5b6c79d0f76 0x224a5d3c82703b6) (w 0x1df439087530486 0x1d439e4ba98f1e 0x2bea5d5c77f0ed6 0xe4c38e44a98952))) (q (q (w 0x227c29c4393871a 0x13b442044a98952 0x2afc3af87c50e8e 0x71255fc79b0e5a) (w 0x1cd43bf874d0352 0x1ec257dc7630e36 0x15340264bad962e 0x1d1c03a8774975f)) (q (w 0x1d439d4bb18f12 0x24ca5d9c77d0ed2 0x2e7e04c8225173e 0x1fea4aec6a312b9) (w 0x2ed635586e10e16 0x2e760ce82751739 0x2e7c5ce85f30bc9 0x7fc2fc45e58442))))) (q (q (q (q (w 0x6a44f845f38352 0x23462dd88d08bf3 0x11924f8cb850f79 0xab25c2c39b0466) (w 0x74402580cf819e 0x8c407c80a2976f 0x2dee2088b7a8147 0x21025dcc4450ef1)) (q (w 0x1d7c3a3872d0682 0x2eee3d5879b0f8a 0x1ef43b58b990e79 0x3742054bbd8f42) (w 0x265e1658996977f 0x16a5e0c22d1031 0x2bec3be405b8582 0x2f0e209889095f7))) (q (q (w 0x1d2439788410f8d 0x1daa5e2c79d0ec2 0x22e25e3c7550352 0x21043a148b98706) (w 0x1c8a5e4c7c10e52 0x1d543d0876b11ee 0x2f2e59780fe91ef 0x28f20bfc17f0c9d)) (q (w 0x4ac104808d13de 0x1aa25e6c2cb0a0a 0x1f3a5e7c2790442 0x153c3c04a7b94f6) (w 0x2f343b14bd18f62 0x1e0438d877b0e6a 0x2f3427681ea97a7 0x2f5e105871497ab)))) (q (q (q (w 0x1f825ecc4c10a81 0x2f6e3ea87c30906 0x1f3a131c60104c5 0x1d025eec7570496) (w 0x2e663e487a51732 0x7d25efc01b0189 0x17543e24be18432 0x1bcc4a786f097c7)) (q (w 0x4dc0d981fa929f 0x17244f2413784fe 0x1e3c527879e97cb 0x98c2944be78f62) (w 0x236439942638a5a 0x2af43a84be98e2a 0x2fae1dd8ae6957b 0x1eba5f6c0271201))) (q (q (w 0x1f0a5f7c78f0582 0x2b2c3b54bf18582 0x9c1af86d29597 0x2545f0435f8056) (w 0xa040024be1835e 0x163cb887b05b2 0xa0453680030061 0xc603f8b488007)) (q (w 0x187203fcbb30f61 0x122c2b04a6d958a 0x25145934ac58912 0x2ece5f88798964f) (w 0x2fc63ce82c10f8d 0x4740c7830b0095 0x106424e843f0242 0x132c2648038831f)))))))))) (q (q (q (q (q (w 0x7040a18986893b 0x19ac2df85cb0ada 0x9441388a0702da 0x1f8c43a872e8287) (w 0x13263ce837f0722 0x14ac29483bf1301 0x261e12c852a90eb 0x102a5f9c3af0f39)) (q (w 0x24ba5fac31f0656 0xc5c1e1492f8686 0x2fe607183e097ef 0x1ebc1a183af1435) (w 0xe443904bfb8eaa 0xebc3cd4bfd8726 0x1eba5ffca1f0f72 0x322600c791075e))) (q (q (w 0xe441a94c038132 0xd0c3ce4c0580fa 0x79613981e4980f 0x30261ea839506ed) (w 0x1dea605c6d710c1 0x1dd2606c7ab0a96 0x1de2607c7630a96 0x14ba608c789076a)) (q (w 0x1f12609c01d01ae 0x268c1a98c158582 0x205640a8774982f 0x30661a283430f19) (w 0x218260dc3b51181 0x1b3455d497792ee 0xd3a366c7a10ece 0x2aee3c78bef17fa)))) (q (q (q (w 0xcc260ec3cb0add 0x15942b685bd02de 0xd3c302860910da 0x1c4c3a48bf1006a) (w 0x211a0b7c6b50dda 0x180c417834f0582 0xf2c1f986230c3e 0xd0c07486d702de)) (q (w 0xcc62fe8a6282df 0xeb45ff850f14a5 0x193c037817e8bfb 0x11f230fc10300df) (w 0x12c1e2817b0a22 0x108c21f8313055e 0x3ea157c05d01b2 0x1014205864f81a6))) (q (q (w 0x24cc06e8bca8d6b 0x174e11681af0ba6 0xf12529c3cb1435 0x90c49e4bcb81b2) (w 0x2b162ad8ac4983f 0x23161a188c513b1 0x106a610c1ad16f1 0x13a40f54c238596)) (q (w 0xf1c04241eb97aa 0x184c05b835d01ce 0x23f4225435d8b2a 0x6ac528444b8a0a) (w 0xebc1a1859a91fb 0x126c20c859894a3 0x2f561e98a6c8b33 0x174c4fc81550035))))) (q (q (q (w 0x3096288898682ab 0x21e44e2c9c51489 0xd1c1bb4c27801e 0x150c19585449853) (w 0x2d043bf4c2b956e 0x108c1784b418f42 0x178423b8479077e 0x10445d54c2d8a22)) (q (w 0x30b2617c5cb0b06 0x14ac0bd84bb12aa 0xef42e38511092a 0xadc19b82f0985b) (w 0xade23c87fd09c2 0x28ec20580db009d 0x1ff621184250046 0x9043fe807b10bd))) (q (q (w 0x12f425f84d7148a 0x171c0c0817b056e 0xef41df83c10a56 0x1ac23fec511092a) (w 0x1e42358cb35148e 0x17fc358885f9422 0x13bc2bd86350b8a 0x8940f68c090566)) (q (w 0x3415a843709fa 0x117423e82f10016 0x2a428584630ffa 0x12d412083ad03fa) (w 0x12f425f8a450972 0x171c0c0817b056e 0xef41df83c10a56 0x2e0d58511092a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,631411686762739092706796355746),(2,9408979010355669090388),(3,1148555360107765935),(5,42041886283447405375842177090453127221),(7,1148555359705112751),(8,1139548160517513397),(11,3726584599003481112582),(13,1376393),(14,85772108734610),(15,1026919682631073957),(16,15302435010),(17,13020446866),(22,1008927823371681944),(23,106663500767378),(24,8449433044007928406163),(25,1040449724778561682),(27,145138219417609),(28,126457663250626),(31,188421),(32,32947139744644018567512068),(33,1148557009912471767),(37,13691617436),(38,9371954894728305049718),(39,1058470717673357460),(40,32644797613788317690273874),(41,72241656596165144261968018),(45,32342492331373769687449636),(46,15906611389),(50,12987084341976316444689),(51,68915708522567426532245652),(52,1139548160852983969),(53,1080961229026295973),(54,596759038729742034799741501610),(55,564556275180358766082416378007),(56,71635791616700342242345112),(57,7785354760954615988376),(58,1396172513696210985),(59,122609707712663),(60,105565196886077),(63,93700237531319549295919200),(66,8855450587357031022752),(67,98966516703378),(68,98966516727957),(71,8302039254095782854708),(72,152842384621591),(73,152837888065559),(79,819742003801809042),(80,963857191877664914),(81,616562149537548458132774264968),(84,139103993340097),(85,136903694672053),(86,13355938164705535475805),(87,3121461),(92,84628054238694337497210900),(99,8302003213204337139860),(100,65288783471741156182868104),(101,616566985646785908254812061849),(102,2393566995775759166459895710367769),(103,7121289990348714778773),(117,4612122903329531953177),(125,864779649745649816),(126,1008894837821505688),(127,1008911880453079196),(128,77078245349856147724796056),(132,76473339803783099279851692),(136,38690238400131952362094677),(138,30528181089079712802717700),(139,22971509232241996432801796),(145,98967523492005),(146,1026915284316102818),(147,8707894651364081942692),(150,1531272257656758277),(154,1148524020133961878),(155,1148518522038804630),(156,1117024661265506467),(157,571995401465880107155968999574),(158,1035923583082487970),(159,14020088499305169035317),(161,1416267476577595485535928780150590879790317572),(169,1130507972356939926),(170,75263897380735173287911577),(176,9224457533571145785517),(177,1058459173606678686),(178,1080961228892078247),(182,69787045954232404243156014271750520836),(183,23203881038947817457468233950617746469802226417689),(186,15680214403342947164201),(188,9224430507026988785826),(190,93091014622876103306788905),(191,564556275180358766082416378002),(195,13826089157),(199,75566534727074790765928604),(200,69520023853916902279889046),(203,40045082711300253605995639620707360776),(204,1085497266528575663),(205,167130062790700),(208,38689205278860139389427737),(209,864788446912544936),(210,126458200121538),(219,139103993299137),(223,8523224525002509672598),(226,30528955996454795054751769),(234,7121303499498463723668),(235,1144037463540375636),(237,113262516822174),(238,3416373),(239,15237542086271545425958),(240,6789217068525211025554),(241,136903694753973),(242,93696437024584029312532518),(245,3800421128089568092185),(259,810731500172943415),(265,1396185707231764502),(266,1139516820879220884),(267,824258248953856148),(271,68010047216058077268836488),(275,8412584591856715931801),(281,136903694557337),(285,8302007728900270194847),(286,16711983111),(290,1121515066752499736),(292,1387139475112828969),(295,11363487112521276825641),(298,112163139592373),(299,8449631204041739903144),(302,136904701640800),(305,626473226597619456474856554676),(306,138551351550132),(307,1878065922376876085),(308,138552223989949),(321,864796144030826657),(324,12654997915952208199718),(325,3137917),(326,3984951637366207643733),(327,292184982727190046773837709362),(328,114859537995197537136820269),(330,11806492703664571351057),(334,72846562344924367744917689),(340,869298093987979415),(343,8671001160467279749284),(344,140203505017047),(345,1878065922376876082),(347,340322414742109348454379951039530306715804),(350,12544348968460132958285),(353,1121528261026250806),(354,131404995747998),(355,117661570228418),(358,139104396091548),(360,623979811486182958878882701337),(362,140203907703006),(363,184724396580940),(364,1148557009375445199),(365,1387139475112869893),(366,106390194929471084095397957),(369,1477298332434628625),(383,99135459379616995749199878),(388,126458199531639),(391,589327771199949475862355165379),(394,136903694753945),(402,131954281709629),(403,1040455773703495846),(408,123322535097198477125910536),(409,1040435979809480854),(413,12617964804669589348377),(414,2617376772),(421,14363025571),(429,22971546112217694292983812),(430,39189189046648681732312652510097197141759080185864),(431,12618536781614682906631),(451,38690312164586949588959294),(452,123159664853081),(457,10201342041),(459,1071983718196240547),(463,74961702850860256048316573),(476,102762421346443917250936909),(478,139104396075228),(486,5152296604669684849237541058682934),(495,139653010940118),(497,1126024165750907043),(498,139654687866980),(502,136904298913976),(503,855785096552505507),(504,136903694672025),(506,136904230879328),(507,12101460467608145174553),(508,123157382692915),(510,316950433342838351573340012594),(523,8486470648993630453907),(525,3800470670434919440425),(527,139103993299125),(528,1531277205324603417),(537,13134568224770857803817),(538,1126025815018348707),(540,8855473108653567737948),(546,38992543718573098159235157),(548,1612353544697692167),(549,272377941951022987637919629350),(552,631419243692949443141791310002),(564,1148555359436652719),(568,136355147186275),(572,1071986469458493610),(573,1135033556780425301),(587,132507057873052),(588,767558489956262898957153337348),(590,1148549312391209154),(591,12618036868861905264722),(593,9335124487216131555484),(594,112712828297396),(595,132507057823900),(596,7748459894053642657207494244221022),(599,139104127590556),(612,139650124464217),(617,1080995317913796767),(631,1945619916787433522),(652,8458084231035540741558126498168900),(654,114856217869496299065016405),(659,626470506403786288129927168153),(665,9187347847901124804659),(681,26105397252),(682,1373639670742777860),(683,26373832708),(684,75567051235902807319437493),(685,26642268164),(686,1148555359436857551),(687,26910703620),(688,1783467236833492996),(689,62266800982128803282567318),(690,3481929),(691,107603733083701102684831780),(692,573066081850885116258075160963170582077448),(693,3514709),(694,3547457),(695,4686036009553142448193),(696,3252489),(697,136903627645081),(698,1769956437951381508),(699,1909591119768469554),(700,1823999633479827460),(701,1860051523867394098),(702,35187660783622),(703,16710926343),(704,3383611),(705,1896080320886358066),(706,12544348973408136634373),(707,12544240887017079742546),(708,3252503),(710,195729781825541),(711,3121493),(712,3449113),(713,3813548622131431893012901215772754),(714,3514649),(715,3547417),(716,626473226413129483444362313896),(717,1967621538214139726163142689194009),(718,15532689991451099676722),(719,103371644088248671415205970),(720,316950432383391463865967853604),(723,3449129),(724,3383639),(725,139103993372860),(726,3547433),(727,3514697),(729,1927605518277951538),(730,1148554258247327935),(731,12618144968447101689926),(734,12101460473105703313433),(735,3449141),(738,3547445),(739,139103322218668),(741,3449143),(744,3547447),(745,616561847342982539574571638920),(746,1603338098971279396),(747,3416379),(749,1572928),(750,1148550411634589886),(752,140204713017564),(753,3383643),(754,5050916746115980415073934231617694),(757,3449161),(758,64986552030362042941857945),(759,4058770141607484907605),(760,2761035),(761,316950432383413984063262203924),(762,292184378264271232259861397554),(763,240),(764,11363577188362450542617),(766,1148550411164491869),(768,1080994218402152605),(769,3449173),(771,227807264501303328064137478169),(773,292182262422707962826025648148),(775,3449175),(777,3514711),(779,3416411),(780,38387342839902749579452457),(782,1148555359034204350),(783,4624845006277499011749904620126359),(786,3514721),(787,3800484194429753286741),(789,3416421),(790,3449189),(791,4353918048985860972594),(793,140204511707199),(795,3449191),(796,1031425481885638804),(799,3416427),(800,3481963),(802,1148555359436677295),(803,13134563722272956588073),(804,93091678890315289844949033),(805,1387164214929825833),(806,139652339515511),(807,995401081570967704),(808,9187505471133934075928),(809,93090424327064095132295193),(810,9187311813598091051032),(811,140203505017057),(812,968378385838825619),(813,128658296316003),(814,762639979686937866331388051510),(816,3416445),(817,819747501359243321),(822,1711438235534327861),(823,1004420374849577106),(827,115759001083088888255914006),(829,1720445434923245630),(830,1126029113553232035),(831,881443836595145818845928038420),(832,9187446928192639074328),(833,136903694753975),(834,93696104744503220824875030),(835,1121520016703365301),(836,5608206545964795052037),(839,1720445434923302967),(841,11363865418738669363250),(844,9187505475531980849176),(846,752757006757598156903558709256),(848,4722929483404359933988),(850,15532428756830967447588),(852,69520245219352135603650710),(857,138546786729990),(858,68010268680583499725652120),(859,3121463),(860,51512250241535284751863936940404834354),(861,1135039063198040173),(864,1139548160853369020),(866,1603340848153272388),(868,8301904131263823216797),(870,4746648412596651508318637354819666),(872,69517957557332831262769212),(875,139650863120447),(877,115460902140262185182421086),(879,1612358492768493606),(881,9187532497130147725336),(884,75566756128543770521714844),(885,2064508),(890,1711438235534270517),(894,107606942186586264849522724),(896,1474612),(898,1144039664039944292),(980,9187311814698273783832),(1010,1144052858851164289),(1011,136354475982937),(1012,7969961829224420925593),(1013,1333096278779002897),(1014,846820508001854119571368853558),(1015,26306805766),(1016,1073790980),(1017,14020102025498287677493),(1018,1720445434923434039),(1019,3383607),(1020,8818561578617231671459),(1021,342297762009759748),(1023,767558491468922935149192429609),(1024,38387010726461175289536537),(1025,3481957),(1026,567621563939461498816280772805306570416210),(1027,3481959),(1028,2941239),(1029,1878071421746978869),(1030,1148555360108028111),(1031,139104999809227),(1032,8338730052221281853479),(1033,14020097521898660306997),(1034,9298212980818958983222),(1035,1148540514955976878),(1036,136904298659993),(1037,136354475253853),(1038,1603336999258464292),(1039,767592345487589822659620749368),(1040,3383655),(1041,1387177408465379364),(1042,13208400238163696074790),(1043,1121496924677259414),(1044,35667296630268925854646322),(1045,292183471422314553749837234226),(1046,26575241222),(1047,3383679),(1048,2924873),(1049,2924853),(1050,3416405),(1051,2793801),(1052,619041354937035041993534226602),(1053,2793781),(1054,927847638929694901),(1055,2924885),(1056,3726625153941189763097),(1057,15827702778744751554580),(1058,103065648925530853865095200),(1059,945855105870118013699806232670),(1060,139101912703165),(1061,1612349146651181143),(1062,9408960997608574828694),(1063,139653010866271),(1064,14093889002893308862529),(1065,123159664648287),(1066,316951037805716631489700339753),(1067,2842965),(1068,136903627563161),(1069,136903627546777),(1070,6288116494233228545185136960225321),(1071,762639980055746609628255264818),(1072,11437512784544570728486),(1073,3691844257059239451996489255649330),(1074,1121496918502408216),(1075,12544177830023884349465),(1076,1391677162620862514),(1077,1148555360108077246),(1078,3481897),(1079,25691629246885207082303513),(1080,1711438235534327873),(1081,1121500773102297238),(1082,1139548160517742773),(1083,2924855),(1084,140203504885967),(1085,140204712902846),(1086,1130525566757953686),(1087,35667296630268925854498852),(1088,1148557008100139191),(1089,9187505488726120464470),(1090,1139548160047980737),(1091,1139548160853287093),(1092,7121298996998348021926),(1093,3984951637364059840553),(1094,1866199587280140699289012062797844),(1095,72543851211628798138376343),(1096,42207329747535454098361736284114452565),(1097,93090424349585941761245209),(1098,1396163717603188761),(1099,102762273749971679968665625),(1100,12544200349122673680409),(1101,13134536697925339619369),(1102,30528513202534481903271940),(1103,8486367065098930667583),(1104,1603350193599430733),(1105,2031632),(1106,76775423657701022918574206),(1107,1121499673590669476),(1108,1607853793696514108),(1109,248),(1110,1612358492768493638),(1111,1026943874704900191),(1112,9335137999663073337517),(1113,1711438235534458977),(1114,12101519024300046729224),(1115,9187302805307043135638),(1116,1531274456680013892),(1117,12544321954009664127061),(1118,103366625961301253300871193),(1119,1139543212782231701),(1120,1531274456747122756),(1121,2810167),(1122,314466089824209517645438394423),(1123,250093509754444113242552156201),(1124,13208364209366475661353),(1125,93090424309049696622772249),(1126,13134568225872584024105),(1127,1387141674337476644),(1128,15200409883701489868836),(1129,8782914783367853745058313572597798),(1130,856682920078523877109178351620),(1131,316950432568012046783952158752),(1132,28413003779759010407178265),(1133,9187347847901326213280),(1134,1085497266528452719),(1135,6641512467009475346465),(1136,2793783),(1137,4686036009554216190017),(1138,140204713033950),(1139,14020102025497213935669),(1140,14094388903002306953278),(1141,1008911878305325140),(1142,255045270022387710269136879638),(1143,2576130969965625055522026970300486),(1144,1148557009375518942),(1145,1126024165750923445),(1146,38690312182604646297616434),(1147,767591741024680021946532659262),(1148,1891580570220855349),(1149,292184982727135989282577506345),(1150,35667112162819391525134377),(1151,250093510012824647008917159972),(1152,243207575561175046),(1153,136354475982943),(1154,37782916823603373620502569),(1155,1148555360107946191),(1156,84),(1157,8191322758108935610527),(1158,1148555358362853535),(1159,8892402629996522873008),(1160,123159664386132),(1161,1008923976355536948),(1162,4353918045687124762674),(1163,15385116038861423263794),(1164,767558491468922934599302397993),(1165,767561212105604037860844257321),(1166,15034138713),(1167,1531279405153484885),(1168,33249260510085932907159637),(1169,1053941275630002228),(1170,30528992921487383668080676),(1171,250093510012824647008917037097),(1172,2080894),(1173,1835104),(1174,13208440772759499759657),(1175,1531277205526192148),(1176,16710926420),(1177,7932955736791659724953),(1178,1135039062526656641),(1179,123160135041213),(1180,136904567341142),(1181,9335178530961282015435),(1182,255046176605950345314029682729),(1183,8191327264458147291289),(1184,126450682921004),(1185,136905371730004),(1186,15385116041060580737074),(1187,762594035856640976868962516996),(1188,1026938371308290143),(1189,314467903434326891722021969970),(1190,12618104419557713788935),(1191,10921499411318416277521),(1192,15435874308),(1193,1490998),(1194,1148557009375469775),(1195,762594035819747488721543413764),(1196,89464237186548563846676488),(1197,2393566998798442753975027784630297),(1198,125351037075500),(1199,1715923141249351754),(1200,16644022365),(1201,16107151453),(1202,180325813092369),(1203,1535797850066878517),(1204,75263934175139728844816520),(1205,77078208555454890702725301),(1206,11400502217102437531668),(1207,4612082381927599218708),(1208,616563659920014688778083123359),(1209,127243169063020373735809060),(1210,115154796490756145734393897),(1211,292183470979475585346254028838),(1212,215427259018350417844965285913),(1213,8302025743848535466137),(1214,1544799549951459378),(1215,292183471200949118516110704662),(1216,139101912670389),(1217,8458056991518973157711964254388274),(1218,69288605738238684148605590989976518706),(1219,1139548160517480629),(1220,869295345141883030),(1221,4612082381927599218713),(1222,12618036865013211652121),(1223,140203706269907),(1224,136904298733721),(1225,68010268698602296349024441),(1226,130870573657116822674391062),(1227,255046176938117856474744414261),(1228,292184982837870511216095019058),(1229,75264081852679509943681176),(1230,75264524466447039625330840),(1231,15790944410682190872626),(1232,9408807858725817925782),(1233,1531292598688981012),(1234,1711438235534270524),(1235,12617996332616766644249),(1236,1148555359906439351),(1237,76775054497614274967363687),(1238,14020102025496744173621),(1239,1540300897455366166),(1240,7932955736241568268447),(1241,3984960646212582023209),(1242,99135717692590173318357017),(1243,140203504623791),(1244,4021732515176540848132),(1245,1130506872912519316),(1246,14093889002893308969047),(1247,963875333819523218),(1248,93696104744503220824875046),(1249,1148555359034024095),(1250,9408965495710039941294),(1251,8265006119721876037656),(1252,9408911458012405178531),(1253,38387453520385335926341657),(1254,628942456993697348629369372772),(1255,38690238400131952362135637),(1256,1711438235534458965),(1257,1603350194002108452),(1258,6789217068525211025559),(1259,1148555358832697527),(1260,1720444883153985591),(1261,1891581668994064439),(1262,1026915284316119205),(1263,1121500773102297254),(1264,75263602232830542012932242),(1265,1927605518277951541),(1266,93696104703966975753502742),(1267,6789217068525412442264),(1268,855785096552456355),(1269,3813548622129218283724056069578834),(1270,32644723678175640747941929),(1271,108505445994246182942326806),(1272,569521334739010164166348292181),(1273,14020097521898660569180),(1274,11437512781245968597014),(1275,69520023853918551547347096),(1276,968374537346662553),(1277,5050889499344677236342639264309398),(1278,1031425481885638808),(1279,828761849184362517),(1280,11437553347727542640678),(1281,2793753),(1282,37782141979267693183123481),(1283,14020097521897586565173),(1284,8191327264458147291295),(1285,131405465313438),(1286,1148555358832746647),(1287,8855513644349823500479),(1289,1148555359705350351),(1290,188023401357399),(1291,631424986238126017978182123670),(1292,1148518522441556137),(1293,2596388618048186522742979423543321),(1294,292183471532995018192094543922),(1295,15033409629),(1296,864796144030826647),(1297,819747495520706613),(1298,12080275508),(1299,12215287859),(1300,3984960646214394241109),(1301,314472437348890322047164989490),(1302,9187491980683735875782),(1303,72543851211630997833105612),(1304,4685936921015357202517),(1305,14056833363716747206724),(1306,8892199941622528843936),(1307,8634112153374935605300),(1308,864779649745617045),(1310,13208332681418425950249),(1311,136903694753961),(1312,105014904578210),(1313,75566645439072127398961324),(1314,13825851550),(1315,93093486900937887264022581),(1316,75264044810566526567760019),(1317,8486511180289757937703),(1318,1144046259633831999),(1319,1540287703718486101),(1320,29319587324378007657021465),(1321,2596462895357238010270445252026393),(1322,1139548160853246133),(1323,9224444023324234498091),(1324,1148557008301646014),(1325,7969822194543677874326),(1326,1148540514955804839),(1327,9408879910273146044591),(1328,1612349146651205719),(1329,101561870344135151981199368),(1330,121506236637330),(1331,7932969247040450379935),(1332,9408807852129016660127),(1333,1148557009174143183),(1334,9408965501208672002223),(1335,1148555360107741359),(1336,1148557009375183023),(1337,12544222866021097578521),(1338,1144052860461777025),(1339,1139548160852926637),(1340,7121271975400449630368),(1341,623991300930530754469680873570),(1342,126458199982199),(1343,139653413519479),(1344,1080969472343269501),(1345,1144052859924906113),(1346,1144046261780881533),(1347,128658297356387),(1348,103372013050134155076755538),(1349,9371999958216395841636),(1350,1612358492768493655),(1351,108207494967689080189476964),(1352,128658296299604),(1353,16107880531),(1354,72543814183012867064725566),(1355,13208400242012389695526),(1356,9371954894725687779380),(1357,1148531167496429731),(1358,1130496976099770531),(1359,126456052047991),(1360,9224435015574619676847),(1361,521343162078902469811642220633541813936136),(1362,139653413257335),(1363,8412580087704446599229),(1364,569521335107945045640539529335),(1365,1144052859925168257),(1366,4058747620860099223637),(1367,1080987068757188733),(1368,68915892985504563731906708),(1369,828762948898160788),(1370,115457101777675395225337918),(1371,113812339941558),(1372,139652339056729),(1373,102767107391430977263468626),(1374,4340911078564403500334796516270145),(1375,76170739359924533415051388),(1376,114856365443448888741363804),(1377,68010268680583499793031353),(1378,4612176969611717165060),(1379,1144046261781397633),(1380,1135043460573167745),(1381,1026926280371372095),(1382,1026915284316102803),(1383,8892402629995650359471),(1384,1026926276680384575),(1385,136354475475033),(1386,100064081641535),(1387,5071218966085360156933259036893352),(1388,628943061087672275569277599870),(1389,767592345487634866357978972216),(1390,1148550411903025342),(1391,522472963416333114554352582802),(1392,6937153601551189208745129422815314),(1393,136904298651801),(1394,569517404844670723730265407652),(1395,14020390286112351821916),(1396,69521425955105635424551062),(1397,1612398076529303655),(1398,1035933479626129471),(1399,106663836426386),(1400,93095774639526633083830374),(1401,7261553302689458410345494594994228),(1402,7261667193777535575138099901792354),(1403,9408924974858399916207),(1404,596759038729620420015468937384),(1405,4624944044805335474108460868214848),(1406,1085497267535339696),(1407,886435798775245876927977603158),(1408,810740298682105893),(1409,1144050659827908737),(1410,4665518774180015603704449985085490),(1411,125354526933081),(1412,117657945448533),(1413,1148555360107684015),(1414,819747498071064615),(1415,136354878374007),(1416,4058747620859629420594),(1417,8855450587357030637719),(1418,125909316329618),(1419,886435798553740825156054212704),(1420,693273020323384008928659669000),(1421,1414199006632255530),(1422,13134644789265272578089),(1423,114856439230425183579586652),(1424,117659824472115),(1425,89620667891861),(1426,1139543211641413805),(1427,2393589283532169581763360593428518),(1428,15200531495736849113113),(1429,1860051523867394101),(1430,250093509127277334933721751588),(1431,828761849185181853),(1432,1148555359906357423),(1433,9408924967161751404726),(1435,103371644106263070327423064),(1436,1477307135976734737),(1437,1878065922376876087),(1438,767577836680365726217831694392),(1439,9224457533572957855919),(1440,4624919286004549640364786031722578),(1441,1148550411030372527),(1442,1035953270701187124),(1443,841866933275382580497449893942),(1444,1031424932129874068),(1445,15348154993968733937705),(1446,1144042955662483540),(1447,9371999958213174616116),(1448,126038929220835513843073106),(1449,878301993499820183),(1450,69520835582720887303110807),(1451,30528992889949539946373161),(1452,4888375182383597552494856810864665),(1453,59155311222254845720162275489420763237),(1454,10201276503),(1455,15532572889613377093652),(1456,35667296630268926056087602),(1457,76775054497614274967167028),(1458,819738698890780713),(1459,93696436785892698970464294),(1460,292183471348527576355487383602),(1461,314472437016844425119624765481),(1462,76775202269731848002404478),(1463,7527140877968797466784),(1464,1139548157296091301),(1465,75264118597542821405950104),(1466,616561847306053009983669436552),(1467,69521647307008072653439028),(1468,292184982837861504016706060338),(1469,1416267480898357314824608358275079673336610820),(1470,292184982727135990931777798185),(1471,35667112149308592643039273),(1472,1603372183831986261),(1473,864774695164502069),(1474,9187559539077065482393),(1475,15237542088470904324146),(1476,3800470680332000706567),(1477,51512250320763447265876055910439600152),(1478,93695551328666912121307158),(1479,1144037459312484436),(1480,9371954901326180130868),(1481,594280134270285120656768671794),(1482,11437945201585510613076),(1483,767577836680406258614478053429),(1484,886435798775245869227235360823),(1485,1008910231185637528),(1486,596754805902723687135543804056),(1487,75263565298804501731590297),(1488,1026924630970269861),(1489,594281945703366888979964534825),(1490,810740296265965623),(1491,9187406390848056967318),(1492,93095553116461563034468402),(1493,93700163600222567883661412),(1494,886435798775290912924251447392),(1495,628941246444456139982283481153),(1496,93701049043938105942311015),(1497,16644866117),(1498,128649974612012),(1499,505137873636036091580498968748),(1500,475407967629304598659422937152),(1501,76170739314888537141346428),(1502,886434589775639286003964608610),(1503,8302034751047790485663),(1504,136904298635417),(1505,42207329747535454098388759531146117205),(1506,76775202071566866254381138),(1507,1026920782679015475),(1508,72543961648863668024786997),(1509,138553297830077),(1510,31133455808758555827576857),(1511,631424684154186520116147323030),(1512,8486511185784699068518),(1513,4665484105211853053298862142783538),(1514,1148555359034204335),(1515,6198790591647723200536),(1516,1148555360108077278),(1517,1135043461244551277),(1518,1135033562014990397),(1519,6789158511833712345236),(1520,855784546662342809),(1521,107603696131604037837029412),(1522,125732638923754648883216406),(1523,12618608897491292913758),(1524,3691814541660453434537133342203944),(1525,114855037223832386125176917),(1526,29688424751120),(1527,125359358738501),(1528,139653278580805),(1529,139646433239133),(1530,1076484020496883872),(1531,130307162087580),(1532,1008928926440472727),(1533,4624944041176565406575956096196633),(1534,123155503587413),(1535,16913268829),(1536,125359358771293),(1537,534855083523314641897801269384),(1538,12544168821175362166809),(1539,17046683731),(1540,9187491976835109216406),(1541,767599598230850743701644697638),(1542,9298122889031645651030),(1543,9298023804342285361206),(1544,138551350763584),(1545,9335115454173387333778),(1546,1135032458745126981),(1547,102767992853125728721059860),(1548,1753171),(1549,1531292598688981060),(1550,4686036009553343774785),(1551,255046176605972863312166535209),(1552,292184982837861504016706060343),(1553,3800470679780768276521),(1554,1139540463868977333),(1555,1148555359705292993),(1556,999917878962053270),(1557,1148555357826056374),(1558,1148557009375551713),(1559,8539459001830422094901792951910450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302426b80db0815 0xcfc60c839507aa 0x13c614883883db 0x102c07780db0112) (w 0x13e5228511011e 0x1d540278a311579 0xeb4285845d08c6 0x12e43ab84bd097e)) (q (w 0x171c0c0817b056e 0x12541df83c10a56 0x2a43a683bd0e9e 0x14444438c2d0ec2) (w 0x29140f6800b09ae 0x5ec15b84bf097a 0xf042e3852b0302 0x14441de8495077e))) (q (q (w 0x217c5238b008017 0x13e0dc82430382 0x1432044c2811489 0xf3c477408f846a) (w 0x210447e87a883db 0x1ddc28788870e96 0x2c399876f03da 0xe0c165850d08c6)) (q (w 0x10441a1876714fa 0xa0c04242b58eda 0x29b44428ab70507 0x10de2878a5907a6) (w 0x11f652283d71425 0x2c4225cc9c3001e 0x11642fb46b1868a 0xa44f286c68f53)))) (q (q (q (w 0xf6c52247fd804e 0x11b41d5483987ba 0x13a4330861713e6 0x45c40e446d8762) (w 0x217e07a82cc822f 0x3ea327c64f0809 0x151a477c4f5165e 0x143c5814a1187a6)) (q (w 0x8644994a139592 0x24ce0d687668433 0x1ce43c688410f41 0x22543924a318e3e) (w 0x1fea51dc7810eda 0xeac29082fd02d2 0x176430d8665047e 0x11745bc87c682d3))) (q (q (w 0x1eec1c78343075e 0x1ddc0d68aa50fa2 0xe3e2b9872f0f3a 0x6a446588330cfd) (w 0x1f41c881130402 0x180403884b28c37 0x12ce072890a80e3 0x76a33fc3470045)) (q (w 0x12ce01984530966 0x1eba485c3cf0f55 0x1e3a523c7c70796 0xe443cc4a6d8796) (w 0x13ec0394b358e56 0x6160c2812480e7 0x2912406c4f31019 0x1fea604c27d04f6))))) (q (q (q (q (w 0x30a61a18391057a 0x2eda616c10d13ed 0xbb403585151302 0x6bc41e827505de) (w 0x3f659780fc80d7 0x5964ef81650555 0x3f40b2827900d5 0xd941b582b90ab2)) (q (w 0x6440118121087a 0x95c20b89f712e2 0x142c4fe8457035e 0x144c613406b8732) (w 0x5962c789a28243 0x24745f3892f0b3d 0x95e30786031832 0x1e2c3bb80750e91))) (q (q (w 0xbb636d82b98fa2 0x1d42177c2510f09 0x144441443d949e 0x6a4283899e8a2b) (w 0x156638c87250e4e 0x151423483dd1489 0x1804295483d8aba 0x3a44228356925f)) (q (w 0xb04394878500fa 0x2fec3bf43578eb6 0xd5e56383570e46 0x1f0221ec43d0ead) (w 0x6f41aa4845923e 0x18b43018583103a 0x305c4ff89a4837b 0x188c31086030cc2)))) (q (q (q (w 0x1741df80708c43 0xc7c30081010812 0x23942a2896b0996 0x143c43a839b13ae) (w 0xf6450c8a4480bb 0x118c115805d07ae 0x1ec4610876880e3 0x16414241018f1e)) (q (w 0xd2433f460180ae 0x11fc18682f08c47 0x13dc1a3830d88ee 0x25c60d689768cff) (w 0x1ffa4bbc8091191 0x8040d488cd10ee 0x1f443bb874910ef 0x7ea4cfcaa50f8e))) (q (q (w 0xf920fdc0dd01b6 0xf963d6884f0c4e 0x1e741d787d102aa 0xf943e841558f76) (w 0x1eea1f2c7bb075e 0x23fc3f183af15c6 0x12f425f8a448fc7 0x27fe1ec8a44897f)) (q (w 0x14a440783130b31 0x49a189c5110942 0x3640258183055e 0x106424d85ab0a52) (w 0xf6400241838a22 0x143c4aa8b0b148a 0xabe26e82ac800b 0x1cdc3b28b0d16cd)))))) (q (q (q (q (q (w 0x1286162837a87b3 0xa0428688e503de 0x143c30e839507a6 0x27dc21d84648b33) (w 0x10ee571821b10ea 0xa0a50cc33d0291 0xf4c5ea855d0b32 0xa0e2878a59072a)) (q (w 0x8a4ffc3d713fd 0x12c42e340818102 0x63a258c52b0a5a 0x107c2d5801101b2) (w 0x1782008c5110936 0x8643f3418f8b8e 0x143c258449b95a6 0x144444387968963))) (q (q (w 0x12bc0c745ab969a 0x63e258825f04c2 0x14aa257c5cb13b5 0x3092258c529126e) (w 0x33c03347e7892a 0x96416684ad09ba 0x12b607283e0819f 0x84a0e6c1cd1825)) (q (w 0x22f410486150ba2 0xc4c0c14213811a 0xe542cc84368307 0x10de4868a448627) (w 0x29122ccc879136e 0x1c421d43d787ae 0x986130892e80e3 0x24362968bf70a55)))) (q (q (q (w 0x24be4ef89bf104d 0xf5a49bc2c10e39 0x29e21ebc9d71386 0xa6457e49bf833a) (w 0x96c51a49db8a5e 0x3e607c8a5a946b 0x221a51aca350b8d 0x2c2c1eb4a598a1e)) (q (w 0x129c0c289d487af 0xa941ff80d115ee 0x6745a189bf07de 0x34613c8135035e) (w 0x177409e810313ed 0x9e40f980d113fe 0x1545ce40d1835e 0x296e13e8a4487ff))) (q (q (w 0x1916322855d107a 0x21402380d3145d 0x263c226837a808f 0x1cca226c84d07a6) (w 0x5f63a5876b02fa 0x289c2df8c2f15e1 0x29e61e787a2945f 0x1e743e884111121)) (q (w 0x9cc55a48918f8e 0x75c2fa8a8a956b 0x19cc36b82ed0a76 0x13bc2e882b90b06) (w 0xae41e58aa5150e 0x13bc2b585d11576 0xbb65528a870b66 0x1f1c3ce8bc30fb1))))) (q (q (q (q (w 0x166c31787268fb3 0x104c4ad459b8226 0x166e2cd87410e2a 0x166e2cd862f0eb1) (w 0x2c02382c7051399 0x15dc401842f0b36 0x1ecc317878e8b37 0x27362fa8b0492b7)) (q (w 0xf343b44abb950e 0x21dc39b43cd8eda 0x1dea43bc7930f22 0x2b4e3a887391366) (w 0x29141f084c70a81 0x150c07288e495ef 0x1d3c56a887696cf 0x248e491875490ef))) (q (q (w 0x29c653889ff10f5 0x1d9c50ec2cb1439 0x2e7653e876d0ed2 0x161e2d9856b0b0d) (w 0x2a363a08a8d0e71 0x14c43a88b910cf5 0x1d3442087789723 0x6ac3984bb78e36)) (q (w 0xe540218b6c9787 0x84c3934b6d88ba 0x2c42109c76f0e82 0x1c9c39281ad096e) (w 0x172456d4bf78e3e 0x2fdc0d688010566 0x2fde51887509003 0x1d0439d84130b0d)))) (q (q (q (w 0x1d4c491858697f7 0xbb22c3cbfb0c36 0x25c40d68a4b075e 0xd0c5528a870dae) (w 0x186e1d788c485db 0x1da42a683af02dd 0xbb40b7c7190ec6 0x65e01a8196918b)) (q (w 0x2fc43bb87490fa2 0x116436b88c50e5e 0x2314176876a918b 0x75c02642ed88b2) (w 0x1eec1d787d8918b 0x2d023ddc5110a1e 0x1dda491c7a1068a 0x1d2c399876916d6))) (q (q (w 0x210438c4c138ec6 0x30863a587330eca 0x10445e68be917a5 0x22f430681dd15e2) (w 0x307a45eca271682 0x1c5438d87251706 0x2fdc45e87170e3a 0x30645a08c21144e)) (q (w 0x1164231845d06fe 0x22f623182350a1a 0x1e4c3a788fd0ef1 0x1e8a5a0c7910e6e) (w 0x1d443bd873911fa 0x230c03a4be98f42 0x1dac3bf8b370f7a 0x23f43e84c1f8e7a))))))) (q (q (q (q (q (q (w 0x1d843e3878b0e92 0x1e0430d87b0984f 0x1b5c5c88c13132e 0x2fa41c18a2f0ce6) (w 0x30646138b410582 0x1a9c4a84b9194fa 0x2a4a8c383132e 0x116422e8a37168a)) (q (w 0xe6c15a850d12a2 0x2fa45a088bd1722 0x1b5c51786730a76 0x116453e8c19184e) (w 0xe0c60f845d08c6 0x118c22e8b4117d2 0xad660c845914fa 0xe0c5d588c3093d))) (q (q (w 0x22f63c887a10f7a 0x295a461c3831331 0x2a1c240823f0976 0x231c4f68581081e) (w 0x2bb45d282430b76 0x1db43c0873f15e2 0x25461608a270eae 0x230c4cbcabd0ef5)) (q (w 0x289c53e89510822 0x2d0460c88bd0a1e 0x117415a8c1914fa 0x175215ac45908c6) (w 0x44c4ac82df85be 0x18ac208812b147a 0x1734403886d0b92 0xe54005850c92a3)))) (q (q (q (w 0x12dc39d874112b3 0x1d2413889d90a76 0x1044021846312a2 0x1cca4ccc5cb0ce6) (w 0x10c55289990c96 0x7742318459056a 0xb7c0a449998b92 0x4ac51e81130402)) (q (w 0x18ac20887350ec6 0x1734403886d0b92 0x2666231899905bf 0x276451b89590ea5) (w 0x1d843a5874d15e6 0x172c40386731332 0x10c55284630b9a 0x25662088459056a))) (q (q (w 0x1cc43a580750e99 0x2ebc39d499988c6 0x2bac1bc49ed88c6 0x28ac339833f0c6e) (w 0x2c3a084b7156a 0x22c4f683950a1a 0x118c13886850ffe 0x2a9415c81a90086)) (q (w 0x288c22c82b50086 0x231c3b242b988c6 0xae43998a270486 0x266420884631446) (w 0x80460542b992b2 0xae439a87630256 0x10c55289591332 0xae62318459056a))))) (q (q (q (q (w 0x157c11a858b0121 0x1a1403f83950a1a 0x2463fb827106b2 0x2bc442a85bb0a9a) (w 0x1db43c0873f0fa2 0xae435387570dba 0x116415a8043154a 0xada15cc45d08c6)) (q (w 0x171c1df817b0302 0x14ec06c87af096a 0x1444339852b13b2 0x1efc2e583bd092a) (w 0x4ac30c82711382 0x1dac3bf87bd0f8e 0x2a9415c87550e7a 0x118c22e82b50086))) (q (q (w 0x202436f40d988b2 0x2a43df827310c2 0x10843c8417b8a0e 0x20d43098a150d32) (w 0x5ec3d785c90b9e 0x118c39e812b0402 0x79422e84590f7a 0x118c39e82010256)) (q (w 0x117422c87bd0a0e 0x185425a88d282f7 0xe0c1658a4f0896 0x143c3d08c190f22) (w 0x141c0bd87c70086 0x1dac3de812b0402 0x11743aa8bc70e7a 0x5ee06c845908c6)))) (q (q (q (w 0x28c435c82c11171 0x15ec0fe82310bfe 0x178454382ab075a 0x135426c84bb01be) (w 0x150c538832b07c2 0x118c287845d10f6 0x10c60c845914fa 0x16944a787f08303)) (q (w 0x7960d48a870566 0x79215ac4951485 0x6a43fe81e7007e 0x167a01fcc1914fa) (w 0xfc306820117f6 0x22c415a8a870566 0x255418e8323123a 0x9f452284c505b2))) (q (q (w 0x5ec22e818104d6 0x118c28780070352 0x36460c845914fa 0x127c39f403f8086) (w 0x2a1c15941818e72 0xc8c12d8a4283cb 0x1b042a18b6707c2 0x2a424a84bb05aa)) (q (w 0x306401f85c903ca 0x1174021850f14fa 0xfe0d480d908b2 0x6041af83b912ad) (w 0x24742cf8be71672 0x118c22e81e50152 0xfc55281a901b2 0x15940ee883508b2)))))) (q (q (q (q (q (w 0x16342e786130b9a 0x96e0bd85c90c56 0x229415bcabb10ed 0x2a9424084950573) (w 0xae655282b88657 0xa8407684bf09c1 0x1ec5c58231018a 0x79c303888d0116)) (q (w 0x118c00d8459103e 0x144436082410352 0x1ce4514873e81db 0x21dc13980ed0402) (w 0x144425883111122 0xeb4195825b0572 0xfc06c8aa5123a 0x118c22c817b0352))) (q (q (w 0x1a9c3f840ed88ba 0x6041af82010ffe 0x6a42f4860d1672 0x260c0c0c91d154a) (w 0x79e48e8aa50352 0x79c39b89190f25 0x1e720f3caa50352 0x230c3e842b995aa)) (q (w 0x2a9415c82730f5a 0x267c0db82b68657 0x96c23181e701da 0x364552832b123a) (w 0x11640bd81a9007e 0x6042cf40ed88ba 0xeb40db81e50c1a 0x118c22e832b01da)))) (q (q (q (w 0x1164552825b02f6 0x3b606c81a9007e 0x2ad439f889b0f25 0x18d433888031732) (w 0x2a1c45281e50aee 0x118c22e80ed0152 0x2a940d4817b01b2 0x78201fc459007e)) (q (w 0x8540d780cf039a 0x1141e18b2481db 0xd0c38e41818092 0x79e1a18736839b) (w 0x1e4a12dc3430f21 0x169450c42b78686 0x26e2195c20f006a 0x233421881c1057e))) (q (q (w 0x13b4274862b03ba 0x44c1078459056e 0x118c0f3845d04b6 0x11da0e0c6cf0df6) (w 0x704195435f892a 0x1a2408983430df6 0x105c0768a25041e 0x13b4341822106fe)) (q (w 0x79c22c845d04b6 0x306442c81cd08c6 0x6e41f488c48657 0x191c24287fa8773) (w 0x2c2e087951006 0xe54286804f1116 0x1b3c3bc83b90f1e 0x139427486970df6))))) (q (q (q (q (w 0x117412d804309da 0x83c1958459056e 0x79c60c8859039a 0x20cc465400b88c6) (w 0x83c089800b103a 0x118c0f384ed09d2 0x21640e6845d04b6 0x3a4551400b9832)) (q (w 0x1e3c10883b990a2 0x4341a1877903ae 0x6bc4fb837f072a 0x2c512821b0156) (w 0x21640e680350656 0x30640218c0709ca 0x2e22c846303ce 0xcae3b284af07b1))) (q (q (w 0x28944648c251699 0x18ac0e088210ace 0xd40a485a50b46 0x13a42b981cd0412) (w 0x96c0f38c190086 0x2c343b2869708ba 0x118c22c82b70016 0x28942d588c88383)) (q (w 0x17344a8878f100e 0x13b427483d90656 0x7363b281e7180e 0x33c29584f5039d) (w 0x434580822904b2 0x118c0e687790382 0x117412d8c190086 0xd0c0058459056e)))) (q (q (q (w 0x1d64a880748017 0x9c427785d10931 0x1d434586f10e92 0x1164552800b0352) (w 0x1d62318ba50822 0x1d84398827111f5 0x2c2318ba500ea 0x1d62088459154a)) (q (w 0x1d439988fd0e95 0x1164552800b08c6 0x12fc077840a80eb 0xf040ac84a309ae) (w 0x8d41de823f081e 0x1efc2ec824312e2 0x9c430c8a2f0a1a 0x1f1c100812b072a))) (q (q (w 0x2f1c39e876b148e 0x2a9400580750eaa 0x118c22c80d9078e 0xb7c605407588ba) (w 0x1d8c3a6812b0402 0x117403a877f0e6a 0x1d622c8aa508c6 0xf2c57880910b75)) (q (w 0x1b743b687810fa2 0x2a9403a86a70eae 0x1174231845901b2 0x309c1e78be880eb) (w 0x117455280d900ea 0x1d6005845908c6 0xb8440e81451785 0xb0420888c3104a)))))))) (q (q (q (q (q (q (q (w 0x1594306862b0596 0xe0c24f8611100e 0x6ac106804e8123 0x1d54391877f009f) (w 0x127c30681dd0122 0x1ec20a2c9f10706 0x1d5c3c0873f16d6 0x51457187050122)) (q (w 0x118c22e8be9079e 0x116453f80750016 0x16a448089ae8383 0x736160834f0bfe) (w 0x2fc408984110fc5 0x1d243e88ab9178a 0x11740e087610f8e 0x1d4005845908c6))) (q (q (w 0x2edc47e87008383 0x70442c8bc509fe 0x1174005846300ea 0x17fc5e1857a856f) (w 0x1c541c8807d06a6 0x104427f82b70e62 0x70442c8bc50582 0x1174005846300ea)) (q (w 0x1cfc4208724856f 0x118c15b82df8eae 0x70442c800b08b2 0xeb41de42b780ea) (w 0x15ec2b58a8706a2 0x6ac02785bb0b86 0x2c1c39184ff00fa 0xadc3aa877f0f7a)))) (q (q (q (w 0x1d40e08859178a 0x2c22c846308ba 0x4342a683b8809f 0x2ac0d789f71106) (w 0x8443de84ff0436 0x1d61ac873d0e46 0x14444ec88870f5d 0x17242e581e50ce6)) (q (w 0x1dfc3b58bab035a 0x2a3a0e0c7bd09fe 0x221c3088511100e 0x1d41ce8949166e) (w 0x11645838723006a 0x2ac22e84630e7a 0x1e842a6838680eb 0x1d457188590f5e))) (q (q (w 0x1ef43e38ad10382 0x1164231845d0efe 0x20bc42840758016 0xebc48f854d0bfe) (w 0xeb420f87b28383 0x1044165862703da 0x1dea0f6c7b10f3e 0x70436586f9039a)) (q (w 0x213c1f281ed075e 0x7640558ae306fe 0x29fc05280750016 0x73622c804f10b6) (w 0x10441e783831295 0x1e043c5877b035a 0x7040f642b78ec6 0x6b446141c1923a))))) (q (q (q (q (w 0x7043d687770fa2 0x73415b8bc1109e 0x2c22c885b14fe 0x2e020e6c04f00ea) (w 0x86c2f489f70c56 0x1cbc56c89b50822 0x7b63d687490fa2 0x97c4ee8a49125d)) (q (w 0x221c2888a870b26 0x6bc4fb837f073a 0x118c22e821b0156 0x200212fc00b08b2) (w 0x2c44389530a22 0x118c331845914fe 0x29fc42781c085c3 0xb842888a868383))) (q (q (w 0x97c15b81c1110e 0x1164231845d03da 0x73402780750016 0xe4430d81008383) (w 0x1f4439283ad110e 0x107c288876d0f02 0x2a941608a870822 0x40430d816e83db)) (q (w 0x198c176841f075a 0xb04005846308ba 0x2ff422c8aa500ea 0x1c6a0b7c04f039a) (w 0x1cd43b1878116b2 0xb0422c846302de 0x7345fe804f00ea 0x1ddc331819682df)))) (q (q (q (w 0x1e2c3a487d10e5e 0x11642318bfd02de 0x1b5c0e680750582 0x65c397416f809e) (w 0x65e26487490fa2 0xe4412fc2c116b1 0x18a42438116856f 0x2de42bd89150766)) (q (w 0x1a2c3788741035a 0x45e1c88aa5056e 0x15dc1d981751281 0x1cfc3e481ad16d2) (w 0xb041c881170f02 0x23ec38a4117954a 0x7f40cb81170e4a 0xe544a985110a1a))) (q (q (w 0x1b5c0f6816f110e 0x1164231845d154a 0x1d416081b90016 0x45e0e081cd009e) (w 0x1cec2d7832f0b79 0xebc31881990e42 0x164c47f84310a46 0xa1427e8511150e)) (q (w 0x209c4ef809d06ca 0x4340bf81070206 0x27dc20b837f072a 0x45c10d80ab035e) (w 0x118c22e81cd0382 0x1d4160800b08b2 0x25ac5f0404f809e 0xc4427084c515ee)))))) (q (q (q (q (q (w 0x2c2c29381a30962 0x2f040218463035e 0x143c53b8a55045a 0x45e136897080eb) (w 0xf2449081ad0ed9 0x406160810116d2 0x24ca0b7c8af1179 0x5bc1608b690202)) (q (w 0x2d9c25a84bb150e 0x247453e8c2b15ee 0x11745e085fd00ea 0x10c005845908c6) (w 0x2bc2080c04f0a1e 0x15ec5f485bb1622 0x150416a84b5150e 0x3645138a7d078e))) (q (q (w 0x2c22c846308ba 0x2d5a06cc50f0086 0x1ef43c0873f0416 0x2a6c00141758eae) (w 0x69c2a282d90007 0x143c4908b11078e 0x65e0d5875482ff 0x23941e3882b0122)) (q (w 0x5d4165817f096a 0x11d2048c50f1616 0xef424a84bb1276 0x116422e840f150e) (w 0x2445f4417f8a1e 0x14ac25284b08123 0x14144cb87a08383 0x24740bf81750122)))) (q (q (q (w 0x40406c8ae3044a 0x2c22c846308ba 0x512048c04f0086 0x2ac0ba8bf70a0a) (w 0xf1c4ff839d02fe 0x2c22c846308ba 0x143c58580910086 0xb640444101809e)) (q (w 0x143c58581010a8a 0x298451d4101809e 0x2da441087f71266 0xb0425a834f0bfe) (w 0x5fc57b816f16ce 0x36444385fd17fa 0x2440808a7d1856 0x117402780430a1e))) (q (q (w 0x13e005845908c6 0x2da41188587126d 0xeb40bd82ab173a 0x17841e380df144e) (w 0x21ec48e817f130e 0x270c26a84d90976 0x2c22e8b6704fa 0x29f4231804f0a1e)) (q (w 0x256a048c04308b2 0x14b424083ad0b36 0xa5c14e8a2702f6 0xe7428681e303fa) (w 0x10c22c8a7d0016 0xad40bf83c7063a 0x25540c082d90646 0x24452284c50a86))))) (q (q (q (q (w 0x118c027850f000e 0x183401f843c81b3 0x2c51382b3173a 0x24741e3845914fa) (w 0x255416c817f0086 0x143c0038091148a 0x33c4c34091809e 0x117406c82310122)) (q (w 0x246287804f08c6 0xf5c5e784c517f1 0x1c04889d71352 0x116423180430a1e) (w 0x9dc3544091809e 0x7e206cca45012a 0x6540c989bf0182 0x14ec33b8b2081bf))) (q (q (w 0xaac1358a2b0203 0x5161bf808b0182 0x2dd4339807b16bd 0x1aa4135829b0a76) (w 0x12f454387d9028a 0x14a41d680df01b2 0x135426c89870a56 0x118c00d845d096a)) (q (w 0x29fc1bf82210016 0xe74048884f08b2 0x243a06fc04f0d06 0x14ac29484b10532) (w 0x22fc156416f809e 0x884231801b16ea 0xb3407984dd009e 0x5fe0278683073a)))) (q (q (q (w 0x5bc1888acf0d51 0x118c0bf85290962 0x37c027822108b2 0x4f429989cc82ff) (w 0x2a1c3ec81a5001a 0x14a4084832d075a 0x212426f84dd101e 0x118c22e82a70556)) (q (w 0x29fc341837f0016 0x8844df84590122 0x21241564109809e 0x4240b784ab09ba) (w 0x25410a89bf148a 0x37c0bf80bd0182 0x24442783df073a 0x13c0c082210d06))) (q (q (w 0x212403482ac812b 0x2d42034c4ab09ba 0x19c4301834f0582 0xfe206fc53b0ce6) (w 0x37c52385f50796 0x12d425f8a8701bf 0xdfc135827702de 0x2aa429483ad0d06)) (q (w 0x105c0768bc500d2 0x118c027822108b2 0x2c04a88590122 0x1364155410988ba) (w 0xdac522802d065a 0x4243548369013a 0xffc258880f0622 0x1164231809510b2))))))) (q (q (q (q (q (q (w 0x88403485290d06 0xefc4244095809e 0x1a42958529012a 0x28d204ac04f0442) (w 0x2409e41098802 0x7cc050819302df 0xa6c07884e103ea 0x5bc337417f8542)) (q (w 0xf9a0b7c1f503e6 0x10240b7827713b6 0x212419c817f137e 0x24422c84630a5e) (w 0xe54571809509ea 0x13c34182210212 0x148c26e86c882df 0x13c110816f059a))) (q (q (w 0x148c157416f812a 0xb040d58b6882ff 0x7365438a371516 0x2a1c5e28aa901be) (w 0x2aec0e6810081bf 0x29fc42787bb0116 0x85406f8573018a 0x118c00d845908ba)) (q (w 0x1a0c1bf80910016 0x14bc1d6816f0a22 0xa9c135809502fe 0x692062c04f0442) (w 0xf7c0c8832d001a 0x11642318573017a 0x13c11086830122 0x4060b7809509ea)))) (q (q (q (w 0x4041ce84170039 0x31406b83c30616 0x9dc26f84d9148a 0x118c29782a7055a) (w 0x26fc0b7868308b2 0x13c110809502fe 0x40616f87bc818b 0x7941a782c1032d)) (q (w 0x7342238635106a 0xebc1fc4197950e 0x1d040e287b2834b 0x111c36f8a370dc6) (w 0x30040d282b30c6a 0x2f145548a87032e 0x15d433c41978202 0x10c41f5855102e2))) (q (q (w 0x18a44b285370b1a 0x15ec41485e90ce2 0x69451582bb0566 0xc3c60084b500a6) (w 0xdac0178a4501be 0x2a74533826b06d2 0x65c09481f303ee 0x2f141ac84171552)) (q (w 0xa1c0058517073a 0x13c4341837f0122 0x116454384f509e6 0x144411089bf02ce) (w 0x7c42482f7012a 0x118c22e80c504b2 0xbe027816f0302 0x7dc14c88dd0289))))) (q (q (q (q (w 0x18345f3405383e6 0x28dc0e68267075e 0x5164278a7f150e 0xfe43d886b10f3d) (w 0x247c42b83aa82cf 0x6ac5824171875e 0x5140b381710eaa 0x34010831905ce)) (q (w 0x1eec19a8053027a 0x15cc06c8a7f109e 0x212412c8525005e 0x118c4df817f018a) (w 0xdfc11080910016 0x2a1c27a804f0d06 0x116422e80950a22 0x247c3de402f82de))) (q (q (w 0x19cc1d689210c06 0x28ac29d852f1642 0xb340fa826b0536 0x1eec0b380f30182) (w 0x118c53f884f073a 0xdfc11080910016 0x2a1c27a804f0d06 0x116422e80950a22)) (q (w 0x2d82029c02f02de 0x14bc60081a50902 0x9ac14d802d01be 0x2aa409481f303f6) (w 0xd6442c8b6d032e 0x884048800b08c6 0x13d4027868306fe 0x117404a8511150e)))) (q (q (q (w 0xb6017816f08b2 0xb43dd814500a5 0x2c22c846308ba 0x13c341837f0122) (w 0xb60b780950a22 0x2cbc0618acd0039 0xb412c8215039e 0x13d40b78181005e)) (q (w 0x11743418221012a 0xf3200ec04f08c6 0x2453281ad0ae6 0x6042ff81250af6) (w 0x1ec1bf810906a2 0x26ec1d681cf03c6 0x2a1c295852f09ea 0x8a43f38259019e))) (q (q (w 0x13c005846308ba 0x24422c801d154a 0x2e6455a8756805b 0x229448e87ed007e) (w 0x18d4338860d109e 0x2c0168a270566 0x116422e8a87154a 0x118c00e80910a22)) (q (w 0xebc2fa817a805f 0x2ff40808b170796 0x18d40178573071e 0x14445138a870566) (w 0x13c005846308ba 0x24422c801d154a 0xf2c0bd402f805a 0x2a945b48bef0582)))))) (q (q (q (q (q (w 0x2f1400e8bfd08b2 0x2c016809108c6 0x291c0bd405388ba 0xb400e809108ba) (w 0xebc0db8bac812b 0xacc0298635075a 0x2f1400e8aa5009e 0x40404a84110122)) (q (w 0x118c22c800b005a 0xb400e8a2708ba 0xfc5bc875680a7 0x14a451383ad079a) (w 0x8c4427891d00d2 0xbc04a80530ae6 0x2a94027800b08ba 0xb40488459003a))) (q (q (w 0x32c07180f8805f 0x15cc11880a30736 0x7402784630036 0x24b4610403f805e) (w 0x2a341c183cf0426 0x4045438bf7177a 0x1c541608c0480a7 0x9cc3ff873100d3)) (q (w 0x2a2c57a40959842 0xe5428681fd012a 0xfc5e2810100a6 0x16cc2e486350ad6) (w 0x2a45138a8703ca 0x74552802d005e 0x118c22e804f0122 0x1d4200ec00b08b2)))) (q (q (q (w 0x10c15c402d979a 0x6b45e689710f1a 0x2c3420885070412 0x1e4439b87650e3a) (w 0x74005846308ba 0xbe00e84590f26 0x79201fc01d1285 0x1e3c0548bc1144e)) (q (w 0x18d431d8613142a 0x1e3420882cb147a 0x29f43c887370eca 0x1164231845d0ae6) (w 0xfc017801d0016 0x1d3c4a88b96809f 0x1e34021885b0f3a 0x1d943bc84111846))) (q (q (w 0x118c22e87910e6e 0x13c01f802f003a 0xb2c144849e805f 0x91447e8716807f) (w 0x1d42027c7230e2a 0x1e82029c7570a0a 0xb52048c7bd0a0a 0x272c3ce4095878e)) (q (w 0x1c741ce80050b56 0x9bc1c340a38f1a 0x1d43c781d702aa 0x2d0405580a315c6) (w 0x1de43c684110a0a 0x118c22e87910f26 0xbc00e800b08b2 0x1e7427f8b4080eb))))) (q (q (q (q (w 0x1164231845d0147 0x1d4021801d0016 0x2a600e84590f26 0x8440748aa30a71) (w 0x13fc086826f006a 0x1c743c781d714da 0x78439b87930ef2 0x105c1bf83950f3a)) (q (w 0x2a410d80ab035e 0x118c03a804310b2 0x10e017801d08b2 0x209c52480bd01d9) (w 0x229c084818113ba 0x85412c80cf0a5e 0x884341846308ba 0x155203ac02f0086))) (q (q (w 0x10c4124819b057e 0x169431485bb029a 0x104427f82670af6 0x2a610780350356) (w 0x1e745b680050739 0xa1c005871d0152 0x1a5c01780430d06 0x11643c987370df6)) (q (w 0x1e442318b010e9e 0x1600e807508ba 0x1e3c3c685051439 0x6ac0028ae310b2) (w 0x1e443c9874f0822 0x74005845908ba 0xbc021868306fe 0x1f945f5400580ea)))) (q (q (q (w 0x2e3c487790efa 0x1d5a00ec0050f09 0xbe39287b114e6 0x10e39384210eb1) (w 0x1d61038b830e99 0x4623080110305 0x1d6a054c0050bed 0x1e143cb87df14a6)) (q (w 0xcfc56387b50e52 0x1f2c4d58bf28183 0x275a060c0c1158e 0x30e279868306c6) (w 0x151460484c50f69 0x1ed2062c4f3131e 0x13cc0628839000e 0x27244f084a0818b))) (q (q (w 0x270c30e839507a6 0x32e1a4862309e6 0x232457984210e29 0xacc2bd86350bfe) (w 0x23843ff40cf8a0e 0x1c9c3ac820f0842 0x1e5c06784150e82 0x10c3ca40d98a0e)) (q (w 0x37e1d788448087 0x2a1c2bd85ff0f2e 0x289c28380d908c2 0x32c062833f0f96) (w 0x263c262826b096a 0x9f413d8a4510f2 0x1dc427980c30a8a 0x9f413d8a45098a))))))))) (q (q (q (q (q (q (q (q (w 0x30c279898f0a8a 0x156451388ca81b3 0x38e304856b0b8a 0x2d1c20a81a9019d) (w 0x1e5c1d780e3005e 0x6a4528402f8eb6 0x1e5439387590ede 0x12d43fc810d005e)) (q (w 0x3c13d80070a86 0x143452281fd045e 0x3641b183dd07b6 0x13cc19f84f7018a) (w 0x32c061862309f6 0x1e5a017c4f30c8a 0x116c22b8a271726 0xe542798bd90f6a))) (q (q (w 0xbc22d82350a1a 0x116c11a850d06c6 0x188c279855d1536 0x30e279883d005e) (w 0x2b7a062c4f30a89 0x3141ee83db00ee 0x19fa062c349068e 0x32e31184f302c6)) (q (w 0x14343fc81570469 0xd8c1ee8a450a86 0x188c27d84f309ee 0x1d32062c0c5005e) (w 0x33e3bc871b05a2 0x1d7c3dc81a10f35 0x3663c4872d0eea 0x31627980c50a89)))) (q (q (q (w 0x2ea42838b870085 0x197c30185bf168e 0x289c06c8ae70cca 0xf6c2a2404397fe) (w 0x2a52062c4f3018a 0xbc062826b126a 0x38e4ce850c81b3 0x1d4a076c1750f25)) (q (w 0x2bec331854f1316 0x3b402188eb138e 0xdfc22e8a87157e 0x23ac3cd404381c6) (w 0xb54231804281e7 0x241c54d80e306c6 0xbc06180c501b2 0x10e19f84f30c46))) (q (q (w 0x150206cc9150e45 0x444cd8a0f06c6 0x13cc01780c3018a 0x3142328ab7000a) (w 0xbc02180050186 0x426208891481f3 0x12043b887c10a0e 0x1e5c3e58a270382)) (q (w 0x13cc07c8461000a 0x3e601780c30086 0x90c03e896d1125 0x5163be872107f2) (w 0x536210883b1125 0x14320aac729064a 0x5520b3c37b03de 0x190405641558356))))) (q (q (q (q (w 0x51420a8ba90b82 0x2ff40aa87b307f2 0x12d400e87970eb6 0xf6c0e085410902) (w 0x1f2c07c8a9b0b32 0x30c0628043000a 0xcfc2798623005e 0x288455b8ae8803b)) (q (w 0xca40b3404387a6 0x2f542a080431536 0x31400e839507a6 0x188c279802f0186) (w 0x15c35a401d868e 0x33a017c0390636 0x10e3bc871b0722 0x102c056c3370bed))) (q (q (w 0x2a41e240c381a6 0x30c07d840b0622 0x2b420240c3872a 0x3ea056c3950186) (w 0xf12061c085008e 0x3ec203840b0672 0x34e19f804e818b 0x1d7c3a388410f89)) (q (w 0xed40e688e281f3 0x13fc069839101f2 0x10c54380ed0146 0x11400f87f90196) (w 0x188c27d84f7018a 0x11745e28a4503fa 0xdec04e80ad0186 0x14341118347005e)))) (q (q (q (w 0x1419f801d072a 0xdec04e80ad0186 0x1161ca8347005e 0x2b63a682110e61) (w 0x2b4107820d0e69 0x1c6c5eb8716815b 0x37404240ad815a 0x18040a2c0c3018b)) (q (w 0x193a0aac459072a 0x30c0b3cbf5063e 0xccc1b8809d072e 0x55422c8623072a) (w 0x23a022c01d008a 0x30e1ca804508b6 0x1f7417783b50be5 0x1f43b88a830086))) (q (q (w 0x1d43cb87290eb6 0x27a03ac01d0ee2 0x118c017837b1626 0x1141ca8349068e) (w 0xe54022808f0186 0x3e41da856e805f 0x3b405184ff01a6 0x65402180cb150e)) (q (w 0x11745e280e315be 0x2b42fb800508b2 0x741a48347067e 0x291403b83c7072a) (w 0x11601783d107aa 0x58c0af85c704c5 0x1d428681570216 0x1184231812f116e)))))) (q (q (q (q (q (w 0x13ec27984f7008a 0x291403b83950c46 0xbe01783d107aa 0x1ca43ad83911315) (w 0x1cb407c879a808b 0x7c5d08b7080eb 0xc5c270408f89e6 0xca415180f7078a)) (q (w 0x27c1bd840b080a 0xd2402b83d1066e 0x137c5e582a88147 0x36c203840b0672) (w 0xe541a4837b13c2 0x56458d40c3800a 0x14ec0948b4f0216 0x171432e827312e2))) (q (q (w 0x19c42c184ef0bb2 0x1fe406581e5150e 0x188c27d833f09ee 0x34e5138a45154a) (w 0x19743ab891b0e61 0x13bc2e485c51046 0xbc40b08a8703ca 0x34c086801f0092)) (q (w 0xf1c1ea8a45144e 0x1d405180390186 0x116422e8aa5178a 0x7f411785f7000a) (w 0xe5401786830a1a 0x741a384f3067e 0xbe54c8b62803f 0x1c8a051c1010f25)))) (q (q (q (w 0xe4c44b834f126e 0x1cec42087ae8187 0x1342a48b8f0e42 0x116455480a3005e) (w 0x7419f8bc5157e 0x11742318005003e 0x287c0b288e6805f 0x28c05487b88147)) (q (w 0x1c843c7807d17fa 0x7c00e8ac70efa 0x115c06040d3805e 0x34c017801f003a) (w 0xebc1e583568183 0x118406040e38f2e 0x34c1c987df01c6 0x1d6c017801f003a))) (q (q (w 0x13fc4f140c1805e 0x116c3e087cb0822 0xcfc23080c30ad6 0x6fc3e540d3875e) (w 0x140c27f87710586 0xd405a808b009a 0x18242cb8743041e 0xe4c394807d0842)) (q (w 0xeac1748946816b 0x17fc30485e30b8a 0x1d0c3e98421041e 0x1ab4372870d0e52) (w 0x2f2405a8aab0022 0x13ec1d783cb01a6 0x1d6c0608287003e 0xcfc311801d005e))))) (q (q (q (q (w 0x743ef802f0f2e 0xbc00f87b5005e 0x50a00fc573003b 0x2d60d4802f8416) (w 0x11342ae80bf0109 0xe6427983d31032 0x89460140c188b2 0x1f7a069c3990692)) (q (w 0x1dc406083b5016a 0x1c343cb87cb0fba 0x3063c286ad0dca 0x2a1c25d83d30a81) (w 0x44c05a8b2d0fa2 0x1db423d82510582 0x1ef435387090dba 0x11743c987810f9e))) (q (q (w 0x34c06084f308b2 0x1d0a060c01d0036 0x306060873f08b2 0x3043ab84590eb5) (w 0x1192060c3f5003e 0x38e00282830626 0x1fdc11f88111381 0x192c4b985bb0bb2)) (q (w 0x44c0d48785064a 0x1f0404782c10eb6 0x1f2c3b8850308ae 0x1f7c52687430f2e) (w 0x1428681fd01c6 0x7c1fa80d30182 0x188c27d84f70036 0xe64119801d0732)))) (q (q (q (w 0x2fc1bd401f803a 0xf4c43c849d010a 0x3060c18464811f 0x143da8ae30ee1) (w 0x34c2f6801a8217 0x7431184fb044a 0x20541e982d481a7 0x199450385210eee)) (q (w 0x1944160811312e6 0xed4128845d0a1a 0x288c3b487650eea 0x1d2c3b884630e66) (w 0xe64052810b0ec6 0x1eba085c0d3003a 0x7fc128893d08ba 0x1ed43dc873b0352))) (q (q (w 0x4be3c787530efa 0xe4522809706f5 0x13cc40683d317aa 0x1c1c05a4143868e) (w 0x1f1c3e286a30db2 0x27942038951075a 0x7f4283808b017e 0xc5c57c40bf8256)) (q (w 0x101407a83c50092 0xc6c02c83290816 0xd1c05f837b0072 0x2df205fc4410286) (w 0x5562838441150e 0xdea05fc3d1017d 0xe4065809707aa 0x6a40aa8347017e))))))) (q (q (q (q (q (q (w 0x8ea04bc33f0882 0x25c25f84d701de 0x25e19f81a902aa 0x1d845a2827112e1) (w 0x7f4283833f012e 0x25e09584410286 0x44c2bd86290ba9 0x1dfc0d482c10822)) (q (w 0xcfc04b87790e9a 0x2dec39e40978a0e 0x1cc437887470e6a 0x25c3a4868b0d7e) (w 0xcfc22e850d0286 0x141c220801d0732 0x23c59387d2812f 0x206430e854104d6))) (q (q (w 0x2d409587df07a6 0x1d0c0d481ff076a 0x1b9438687970fba 0x25c3ad87850d5a) (w 0xd1c279833f025e 0x42c283801d0732 0x2e8c3ef408f803e 0x1e143a180e30182)) (q (w 0x23c00287b50eb6 0x8cc085801f0882 0x742b9801d0732 0x140c610876a803f) (w 0xf243b3408f89ca 0xebc14640978ed2 0x4fc0578648816b 0x144c56b40af84a2)))) (q (q (q (w 0xcc1b98332817f 0x6cc0da84b28067 0x24fc0728b9f058a 0x3061cc87e905a6) (w 0x2e7a019c6590065 0xcc07280c109f2 0xe6449f87e905a6 0x6fc3114033844a)) (q (w 0x89404c803309f6 0x5b412886a48067 0x6a4089887e8183 0x44c2bd88d081c7) (w 0x44c060410b8352 0x51a060c2050352 0x4be09585a50afa 0x141c20a89451695))) (q (q (w 0x51e16583450287 0x6c20b85d30191 0x1e4a064c099044a 0xe2c46c415588f6) (w 0x150c26689fe82af 0x1d8a0afc5130a8a 0x198c38d87350412 0x58e13680ea82c3)) (q (w 0x144c4db828108f9 0x5b624f8ae082cb 0x296a0b7c4930bed 0x3c2a085450996) (w 0x205c1ba41718a26 0xe4c5fe878e82eb 0x5fe1a1877882f7 0x1edc1d680e7080d))))) (q (q (q (q (w 0x165421083510166 0x6ac0e185c30ad6 0x2ce106807d0486 0x27a44b7820f0e89) (w 0x1e1c44082790fc2 0x1d7459a807d0166 0x22c19f872b0f32 0x2644fe80d300ee)) (q (w 0x4e203bc3650c46 0x74c13282d901a6 0xd241a38aef01aa 0x29740fa8a9b04f2) (w 0x1dc0fb8623026e 0x241c09c40b389f6 0x2cc0e780d301ab 0x2a6c1a38aef09e6))) (q (q (w 0x7d41a481f70c46 0x532059c4fb00ee 0x1edc39582430356 0x4de3cc875d0f0e) (w 0x536311880d0271 0x53407f8bdf026d 0x9e409880d3010e 0x2a6c05982810692)) (q (w 0x13ec03b81f703ea 0xfb42e940878c46 0x21c039801b01aa 0x4c457782791536) (w 0xd1c03b81f703ea 0x13cc27d83490c46 0x129c134812680e7 0x4e428781cf0106)))) (q (q (q (w 0x107421a811d0c72 0xc40114077835e 0x4ec1cc8077027a 0x9fc4d08a5d06ee) (w 0x2644fc82790502 0xc60d780730432 0x1de1348bcb0811 0x47c0e783a1031e)) (q (w 0x2d2451c8461035e 0xdf409d831b0322 0x6bc039813506ee 0x20e018805713fa) (w 0x4f2043c3b50e6d 0x27540f8811f08a2 0x27f40d780730106 0x7d2041c0590062))) (q (q (w 0x47c09989d50006 0xa040ed4003835e 0xd42b486648133 0x1edc43880e90422) (w 0x1e1c3a2872b0fc2 0x27450585468167 0x6bc041809903ea 0x2ffc0d780b28107)) (q (w 0x2ac155849b1592 0xda458a88f30a1e 0x2b940fa8659021a 0x76c0018a5f0312) (w 0xf741ed8a5d01fa 0x6bc039808307a6 0x2405040038062 0x26004809e8063)))))) (q (q (q (q (q (w 0x862011c09b0045 0x14044de4073835e 0x2661a381748107 0x12a204dc4410da1) (w 0x543fd409f953e 0xfe282803e8143 0x2c9a059c35902d9 0x1a1c03540d38a0e)) (q (w 0xce01980c880d7 0x1512064c50f0a85 0x87415240d593fe 0xf4c1ba40fd84f2) (w 0x47e4ba87f281ff 0xe2c16585e905fd 0x4c60b2815e824f 0x229a019c3990065))) (q (q (w 0x3840184133821a 0x4e619184ac826f 0x12a09dc9ff0a8d 0xa9c15280f7033e) (w 0x6bc2b1404b84aa 0x1e9424187a0829b 0x122c241895c82cb 0x1efc2478bb482db)) (q (w 0x2b143df416d82da 0x5d638386a30db2 0x16da0c0c4f51361 0x12243df41838a02) (w 0x17e20b6c16d091a 0x62628381a910d2 0x1e00389071389 0x5220c8c48b1851)))) (q (q (q (w 0xf545044017802e 0x49e01a8126832f 0x3ea0cdc5f105ad 0x2e140238085045e) (w 0x1452023c50d08ca 0x1e9a07dc37f02da 0x3520d0c39508b2 0x69628780d588d2)) (q (w 0xe543d580050f4d 0x6de0958116836b 0x3ee1da893901f5 0x1e340d087a3036a) (w 0x57c1ca8c1907d2 0xb0422e876a8343 0xed409388351182 0x1c6437b86c70eca))) (q (q (w 0x2a5a0dac0050eea 0x2cc1e38547096a 0x16cc2bb8613100e 0x30640da812b035a) (w 0x6d620a85050882 0xf1c2a384b51621 0x11042d986130166 0x118c39941bf8a0a)) (q (w 0xdfc0da81bf035a 0x1c520dac4151832 0x1d1c5e18737140a 0x88411180cf0e62) (w 0x187a067c1fd0436 0x6bc43981bf88ba 0x70639889f713be 0x21c0e08b2b1651))))) (q (q (q (q (w 0x143a387370e2a 0x30641bf80cf08c6 0x140d0839b072a 0x2ce40938722819f) (w 0xacc31485e7163a 0x6e40d58b2b00ea 0x2e240a085050882 0xed451441c1882a)) (q (w 0x1d3c3aa81c582da 0x187c4fb407580ea 0x1d44ef81af10e6 0x30641bf845d0382) (w 0x6d40678141000a 0xfa41ca839b02be 0x11040d08505082a 0x19840c88520839b))) (q (q (w 0xed403c8127106a 0x1bcc3af874f0e2e 0x25fa0c8c6c30d1a 0xacc165812717da) (w 0x14142d98613129a 0x179c2208b39082a 0x8840c881ab1656 0x76406781cd0436)) (q (w 0x11042828415036a 0x30641cd837f07d2 0x33e00281a1072a 0x262c10784630e7d) (w 0x1c943c980050f9e 0x5b453e8914836b 0x11740688a870f7a 0x1f3c1cd83950452)))) (q (q (q (w 0x3462318793000a 0x5b41608a330a41 0x91c22e81cd8f7a 0x1f3c0af80d10f02) (w 0x1d5c00281550f26 0xdfc1cd81a1036a 0x6fc4fb40d188b2 0x1db410d89df10e6)) (q (w 0x118c06881a7035a 0xdfc06781b50eae 0x28a2067c4590736 0xed422e87bf02da) (w 0x33c3eb87c90f2a 0x6840af800508b2 0x9342458520819f 0xed441a86611852))) (q (q (w 0x151c25a884a81a3 0x183431a849f078e 0x1f740c7875a836b 0x6d44a280d10356) (w 0x1e5c1ca8c1906fe 0x1ab4372839b0e52 0x10540d085050e1a 0x2ab20dac15f0fa6)) (q (w 0x3242a284b5078e 0xed421c41bf8a1e 0x6d40df87dd0d76 0x6841ca8441082a) (w 0x6863cb815f0fa6 0x120c460883f0d89 0x1f4c3e081b58582 0x6fe3cb8457076a)))))))) (q (q (q (q (q (w 0x1f2c0df81a50fb9 0x57c1bf80cf0342 0x1c9c4c6876e819f 0x6961da81b48343) (w 0x1c520ebc20f1315 0x76e39887371316 0x2d9438b82090e95 0x7b654487a683c3)) (q (w 0x7b420881ad12f9 0x7b653e87cb0ee2 0x18341ca8c191675 0x7b660c81ec83e3) (w 0x1d5a0fcc3950736 0x219c1d68155083e 0x1e4c41a81e51182 0xb541e380b283ff))) (q (q (w 0x7fc543860d040f 0x55416081ad16d2 0x30643c987250eda 0xda0ffc00514fa) (w 0xb2c0d681430676 0x1d940d28774806f 0x20b417f8571006e 0x29f44a682cb1672)) (q (w 0x2cc1e382d50342 0x1460c85e90c1a 0x7c410381e4806f 0x104453e8c19035a) (w 0xe6c0fc81ff006e 0x6861f4837f072a 0x1d943ba82c11835 0x7fc01b88350342)))) (q (q (q (w 0xdfc1f481f9000a 0x1dfa01bc3950736 0x174428988950972 0xcec306861503ca) (w 0x1dac39182cb035a 0x30641cd80370f7a 0x283a01bc39514fa 0x23944428c2b0022)) (q (w 0x46067850f000a 0xdc0d0c45d0bed 0x1cb40d28726806f 0x1e5a0d2c71d0e46) (w 0x7320f8c7c1038a 0x91c0f8879302aa 0x118423187850fba 0x1b940938742839b))) (q (q (w 0x17a459c87cb0e52 0x1c3406887d283e3 0x20d409687290dca 0x4b63cb87dd03e2) (w 0x3e42c988ef00ed 0x13d43cd872d0f8a 0x1cf4068812680ef 0x1c1c36c86a30f7e)) (q (w 0x26d404340d18f7a 0x15ac2d788c102aa 0x344160842d0c62 0x21e0d2816d150e) (w 0x7040c8862b16b5 0x1b3c3c88737024e 0x21c3c987950df6 0x142c5438077034a))))) (q (w 0xcdc262854108ba 0xdfc1f481cd025a 0x9e41ca8c190736 0xa0452289ff0262) (w 0x1de067803704fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224855228514308),(1,77077470577593456098975911),(2,16980582641),(3,1148555360107946177),(4,819744752983539863),(5,114857324944409480335360064),(7,1148555359705112751),(8,5172640921855173165258245179908278),(11,6003843329540486884986602309877766),(13,1376393),(14,1121514518876684440),(15,1121514518876684384),(16,15302435010),(17,968380584794800279),(22,4340881344729055872265393944207385),(23,172884213449413511115654800775025931632644),(24,963859941059395735),(25,75263897380735173287805081),(27,77078208514932941161676887),(28,126457663250626),(31,31133455840301897644392486),(32,32947139744644018567512068),(33,9298023803244316721208),(34,8855247886884784480312),(35,5050914272049770274665582697234590),(37,72846082585455016682127541),(38,9371954894728305049718),(39,338959124832588194562898801535579216035864),(40,32644797613788317690273874),(41,1035945574119956532),(45,32342492331373769687449636),(46,347130056145638202142319353358960985301173),(50,12987084341976316444689),(51,68915708522567426532245652),(52,841850007206747510061557784616),(53,5050914271747132946340362386317480),(54,596759038729742034799741501610),(55,564556275180358766082416378007),(56,347130056165942898293640113938479065784501),(57,968378385771700377),(58,41875428515627170262155802262951837748),(59,77078319280968525655253079),(60,105565196886077),(63,93700237531319549295919200),(64,873797844385112213),(65,1720445434923434071),(66,8855450587357031022752),(68,1148531167496429742),(71,68915487143616995340050551),(72,1035953272983052388),(73,152837888065559),(74,140203907702879),(75,1008923976489754678),(76,9408812373322172489902),(77,38690238395628352734527548),(79,945856920660845050928649199710),(80,342297762345385990),(81,554635827838160413216601448468),(84,2072825),(85,136903694672053),(86,864790095777169465),(87,309520979091157806577810317353),(89,846820506821127390865136476242),(90,486444291670679637),(92,84628054238694337497210900),(95,5172631014103618509052995293323432),(96,172884213631955199664213819403245969260548),(97,841868141094023718949161156661),(98,72543851211628798138638495),(99,8302003213204337139860),(100,140204713033918),(101,8781708643209840279710),(102,2393566995775759166459895710367769),(103,1148554809278406846),(105,264950301272471737584941678630),(106,1148555359436939454),(108,564546601449196805299624099864),(111,1531355830002917461),(113,292186493995163040600390279209),(117,4612122903329531953177),(118,69521647207928884877901922),(121,1135030264285634644),(125,41376967989983420228364562346430603346),(126,9408708775686329204905),(127,9408852906269715611846),(128,569521333484577515159121731666),(132,4353918046786837717042),(133,2393574426740540896194773240946729),(136,38690238400131952362094677),(138,30528181089079712802717700),(139,35666927609800915056779302),(143,38690238400130850434228265),(144,140203504885953),(145,98967523492005),(146,1026915284316102818),(147,1029997246067458163278801403910),(151,8437737430112067081591179532599302),(152,140203504967863),(153,1121499673590669349),(154,1148524020133961878),(155,963875334557728919),(156,1008928926440448191),(157,1148548761964232878),(158,1035923583082487970),(159,14020088499305169035317),(161,32342566073304170633773097),(162,594279229125663114351793922200),(163,3948067150367910412329),(166,7600927854263769931926),(169,1130507972356939926),(170,138553900974173),(171,3468379744109316202521),(175,140203504967870),(176,864791195288797241),(177,4612122903329129291801),(178,8634103164867244302422),(179,591803349047092354351751217304),(180,571695147521385066424735960900815107964932),(182,128658162294893),(183,15906726117),(184,140203504943297),(186,1053967665519763556),(188,9224430507026988785826),(189,15033630809),(190,6247546713595395000950996790067250),(191,12885581888),(192,9261233903387966488735),(193,1540300897455366214),(194,1067478467288015010),(195,13826089157),(196,255045269911684715733108301849),(199,1148557008570163381),(203,8302007728900404600991),(204,1085497266528575663),(205,181975617511500),(208,2040037),(209,864788446912544936),(218,4612167959119028486229),(219,292184982727135990931844948009),(222,8539186627515617519712403183927349),(223,9187559541276289245272),(226,70730572725760003324698709),(234,7121303499498463723668),(235,4612082381927397793817),(237,54407860673282948014211112),(238,3416373),(239,15237542086271545425958),(240,819754098428944425),(241,136903694753973),(242,126039150807004854073573426),(243,11274969128),(245,3800421128089568092185),(246,8855473100954839220325),(253,824256599485063327),(267,824258248953856148),(271,68010047216058077268836488),(275,8412584591856715931801),(286,16711983111),(292,1387139475112828969),(295,11363487112521276825641),(299,15533194461137402052628),(301,15301640275),(302,136904701640800),(303,4888375182383597552504202659700761),(304,76473782543654718807646365),(325,3137917),(327,292184982727190046773837709362),(328,114859537995197537136820269),(330,11806492703664571351057),(344,140203505017047),(345,1878065922376876082),(350,12544348968460132958285),(355,117661570228418),(358,139104396091548),(362,140203907703006),(365,1387139475112869893),(366,106390194929471084095397957),(369,1477298332434628625),(388,126458199531639),(390,75566645434563580237725866),(394,136903694753945),(403,1040455773703495846),(408,123322535097198477125910536),(413,12617964804669589348377),(414,2617376772),(421,14363025571),(429,22971546112217694292983812),(430,39189189046648681732312652510097197141759080185864),(431,76473782548160517928403114),(452,123159664853081),(457,10201342041),(463,74961702850860256048316573),(497,1126024165750907043),(503,855785096552505507),(504,136903694672025),(507,12101460467608145174553),(510,316950433342838351573340012594),(525,3800470670434919440425),(527,139103993299125),(537,13134568224770857803817),(539,9408965495710039859374),(541,5132068675008003051513772483453096),(546,38992543718573098159235157),(548,1612353544697692167),(550,77078208519436540722208918),(566,126035202730828597627199582),(568,136355147186275),(572,1071986469458493610),(587,132507057873052),(591,12618036868861905264722),(607,132507192090782),(617,1080995317913796767),(652,8458084231035540741558126498168900),(654,114856217869496299065016405),(681,26105397252),(683,26373832708),(685,26642268164),(688,1783467236833492996),(690,3481929),(693,3514709),(694,3547457),(697,136903627645081),(699,1909591119768469554),(700,1823999633479827460),(701,1860051523867394098),(702,35187660783622),(703,16710926343),(704,3383611),(705,1896080320886358066),(706,12544348973408136634373),(708,3252503),(710,195729781825541),(711,3121493),(712,3449113),(714,3514649),(716,1148555359705292983),(718,15532689991451099676722),(720,316950432383391463865967853604),(723,3449129),(724,3383639),(726,3547433),(727,3514697),(729,1927605518277951538),(730,1148554258247327935),(734,12101460473105703313433),(735,3449141),(739,139103322218668),(741,3449143),(744,3547447),(746,1603338098971279396),(747,3416379),(749,1572928),(750,1148550411634589886),(753,3383643),(754,5050916746115980415073934231617694),(757,3449161),(759,4058770141607484907605),(763,240),(764,11363577188362450542617),(769,3449173),(771,227807264501303328064137478169),(773,292182262422707962826025648148),(775,3449175),(777,3514711),(779,3416411),(782,1148555359034204350),(784,480520577399077341537780247198880158621778),(785,14430134434),(786,3514721),(787,3800484194429753286741),(789,3416421),(790,3449189),(791,4353918048985860972594),(793,140204511707199),(795,3449191),(799,3416427),(806,139652339515511),(808,9187505471133934075928),(809,93090424327064095132295193),(810,9187311813598091051032),(811,140203505017057),(813,128658296316003),(814,762639979686937866331388051510),(816,3416445),(822,1711438235534327861),(829,1720445434923245630),(830,1126029113553232035),(831,75566645434557533259415722),(832,9187446928192639074328),(833,136903694753975),(835,1121520016703365301),(839,1720445434923302967),(841,11363865418738669363250),(846,752757006757598156903558709256),(848,4722929483404359933988),(856,495452590436966450),(857,138546786729990),(858,68010268680583499725652120),(859,3121463),(861,1135039063198040173),(866,1603340848153272388),(870,4746648412596651508318637354819666),(877,115460902140262185182421086),(884,75566756128543770521714844),(885,2064508),(890,1711438235534270517),(894,107606942186586264849522724),(896,1474612),(980,2040039),(1010,1144052858851164289),(1013,1333096278779002897),(1015,26306805766),(1016,1073790980),(1018,1720445434923434039),(1019,3383607),(1021,342297762009759748),(1022,11437801045707048001543),(1025,3481957),(1026,567621563939461498816280772805306570416210),(1027,3481959),(1029,1878071421746978869),(1033,14020097521898660306997),(1034,9298212980818958983222),(1037,136354475253853),(1038,1603336999258464292),(1039,767592345487589822659620749368),(1040,3383655),(1041,1387177408465379364),(1042,13208400238163696074790),(1043,1121496924677259414),(1045,292183471422314553749837234226),(1046,26575241222),(1047,3383679),(1048,2924873),(1050,3416405),(1051,2793801),(1052,140202699579566),(1056,3726625153941189763097),(1057,15827702778744751554580),(1059,945855105870118013699806232670),(1062,9408960997608574828694),(1063,139653010866271),(1065,123159664648287),(1068,136903627563161),(1069,136903627546777),(1070,6288116494233228545185136960225321),(1071,9335137999114458112153),(1073,3691844257059239451996489255649330),(1074,1121496918502408216),(1077,1148555360108077246),(1078,3481897),(1079,25691629246885207082303513),(1081,1121500773102297238),(1082,1139548160517742773),(1084,140203504885967),(1086,1130525566757953686),(1089,9187505488726120464470),(1090,1139548160047980737),(1091,1139548160853287093),(1092,7121298996998348021926),(1093,3984951637364059840553),(1095,72543851211628798138376343),(1097,93090424349585941761245209),(1098,1396163717603188761),(1100,12544200349122673680409),(1102,30528513202534481903271940),(1103,8486367065098930667583),(1104,1603350193599430733),(1105,2031632),(1107,1121499673590669476),(1108,1607853793696514108),(1109,248),(1110,1612358492768493638),(1111,1026943874704900191),(1113,1711438235534458977),(1114,12101519024300046729224),(1117,12544321954009664127061),(1120,1531274456747122756),(1124,13208364209366475661353),(1126,13134568225872584024105),(1127,1387141674337476644),(1130,856682920078523877109178351620),(1131,316950432568012046783952158752),(1132,28413003779759010407178265),(1133,9187347847901326213280),(1135,6641512467009475346465),(1138,140204713033950),(1139,14020102025497213935669),(1140,14094388903002306953278),(1142,255045270022387710269136879638),(1143,75867179559304133224939672),(1144,1148557009375518942),(1146,38690312182604646297616434),(1147,767591741024680021946532659262),(1148,1891580570220855349),(1151,250093510012824647008917159972),(1153,136354475982943),(1154,37782916823603373620502569),(1155,1148555360107946191),(1156,84),(1157,1135024762365378655),(1158,1139548159712133276),(1160,123159664386132),(1161,1008923976355536948),(1162,4353918045687124762674),(1163,15385116038861423263794),(1166,15034138713),(1167,1531279405153484885),(1169,564565342529852251021092044888),(1170,30528992921487383668080676),(1171,250093510012824647008917037097),(1172,2080894),(1173,1835104),(1176,16710926420),(1177,117659958689843),(1178,1135039062526656641),(1179,83569662271512),(1184,126450682921004),(1186,15385116041060580737074),(1188,1026938371308290143),(1191,10921499411318416277521),(1192,93997782959215902684782633),(1193,1490998),(1198,125351037075500),(1199,1715923141249351754),(1200,16644022365),(1201,16107151453),(1203,1535797850066878517),(1204,75263934175139728844816520),(1208,35666927609799265789337638),(1209,127243169063020373735809060),(1211,11474370266437777809449),(1212,215427259018350417844965285913),(1213,8302025743848535466137),(1216,139101912670389),(1218,69288605738238684148605590989976518706),(1220,869295345141883030),(1221,4612082381927599218713),(1222,12618036865013211652121),(1223,140203706269907),(1224,136904298733721),(1225,68010268698602296349024441),(1226,130870573657116822674391062),(1233,1531292598688981012),(1234,1711438235534270524),(1235,12617996332616766644249),(1236,1148555359906439351),(1238,14020102025496744173621),(1239,1540300897455366166),(1241,3984960646212582023209),(1247,8892199939423438495904),(1251,8265006119721876037656),(1255,38690238400131952362135637),(1256,1711438235534458965),(1257,1603350194002108452),(1259,1148555358832697527),(1263,1121500773102297254),(1265,1927605518277951541),(1267,6789217068525412442264),(1269,3813548622129218283724056069578834),(1271,108505445994246182942326806),(1273,14020097521898660569180),(1274,11437512781245968597014),(1275,69520023853918551547347096),(1276,968374537346662553),(1277,5050889499344677236342639264309398),(1279,140202833862830),(1280,11437553347727542640678),(1281,2793753),(1282,37782141979267693183123481),(1283,14020097521897586565173),(1286,1148555358832746647),(1288,1148548761964437694),(1289,1130539860945797249),(1290,188023401357399),(1291,631424986238126017978182123670),(1293,2596388618048186522742979423543321),(1295,15033409629),(1299,12215287859),(1302,9187491980683735875782),(1303,8539463964471280610920513317814354),(1310,13208332681418425950249),(1311,136903694753961),(1312,105014904578210),(1314,13825851550),(1317,8486511180289757937703),(1320,29319587324378007657021465),(1324,1148557009375469749),(1329,101561870344135151981199368),(1332,9408807852129016660127),(1333,1148557009174143183),(1335,1148555360107741359),(1338,1144052860461777025),(1340,1035945570563047519),(1341,623991300930530754469680873570),(1342,126458199982199),(1343,139653413519479),(1344,1080969472343269501),(1345,1144052859924906113),(1346,1144046261780881533),(1347,128658297356387),(1352,128658296299604),(1353,16107880531),(1360,9224435015574619676847),(1362,139653413257335),(1363,8412580087704446599229),(1367,1080987068757188733),(1368,68915892985504563731906708),(1369,828762948898160788),(1371,113812339941558),(1376,114856365443448888741363804),(1377,68010268680583499793031353),(1378,4612176969611717165060),(1379,1144046261781397633),(1380,1135043460573167745),(1381,1026926280371372095),(1385,529896371895068790510588829782),(1389,767592345487634866357978972216),(1390,1148550411903025342),(1393,136904298651801),(1395,14020390286112351821916),(1398,1035933479626129471),(1403,77078245457960134524911774),(1406,1085497267535339696),(1407,886435798775245876927977603158),(1408,810740298682105893),(1409,1144050659827908737),(1411,125354526933081),(1412,117657945448533),(1413,1148555360107684015),(1415,136354878374007),(1416,4058747620859629420594),(1420,693273020323384008928659669000),(1421,1414199006632255530),(1422,13134644789265272578089),(1423,114856439230425183579586652),(1424,117659824472115),(1425,89620667891861),(1429,1860051523867394101),(1432,1148555359906357423),(1433,9408924967161751404726),(1434,16644243545),(1435,103371644106263070327423064),(1436,1477307135976734737),(1438,767577836680365726217831694392),(1439,9224457533572957855919),(1441,1148550411030372527),(1442,1035953270701187124),(1449,878301993499820183),(1450,69520835582720887303110807),(1454,10201276503),(1459,1148557009979555999),(1460,292183471348527576355487383602),(1463,7527140877968797466784),(1465,75264118597542821405950104),(1467,69521647307008072653439028),(1468,292184982837861504016706060338),(1471,35667112149308592643039273),(1474,9187559539077065482393),(1478,93695551328666912121307158),(1479,1144037459312484436),(1482,11437945201585510613076),(1485,1008910231185637528),(1491,9187406390848056967318),(1493,93700163600222567883661412),(1496,93701049043938105942311015),(1497,16644866117),(1500,475407967629304598659422937152),(1501,76170739314888537141346428),(1503,8302034751047790485663),(1504,136904298635417),(1507,1026920782679015475),(1511,631424684154186520116147323030),(1512,8486511185784699068518),(1513,4665484105211853053298862142783538),(1517,1135043461244551277),(1518,1135033562014990397),(1521,107603696131604037837029412),(1522,125732638923754648883216406),(1527,125359358738501),(1530,1076484020496883872),(1531,68916667735237712751018066),(1532,1008928926440472727),(1534,123155503587413),(1535,16913268829),(1540,140201558548671),(1542,9298122889031645651030),(1543,9298023804342285361206),(1544,138551350763584),(1546,1135032458745126981),(1547,102767992853125728721059860),(1548,1753171),(1550,4686036009553343774785),(1556,841837008782066208752311255044),(1557,1148555357826056374),(1558,69520023853918551547248677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a443a781ab0d61 0x6ac3ad40878f26 0x143e540d19622 0xd6c43740f980ee) (w 0x25e4303833d0606 0x1d043ac87830486 0x1b8438586ab0e4e 0x2b406884eb082a)) (q (w 0xe6c21d808701f2 0x4c413c83951832 0x239425a80050a1e 0xdc13f89ff00ee) (w 0x2c443e540d1819e 0x1743ad8a870356 0x12d406884610446 0x27fc03b800511ca))) (q (q (w 0x306401b813104fe 0x235201bc0cf072a 0xd441d183a902b6 0x16042f1856b047e) (w 0x90c44985bb0b86 0x1bfc3a88b2100fa 0x1c202ec6d30d36 0x1742878005031e)) (q (w 0x9e43bd81310f4a 0xdc3c6839b0e3e 0xe5460c80cf04d6 0x3ec3d5407186fe) (w 0x30641f4813100e2 0xe5401b87a30f1a 0x5240b5814a80e3 0x173441a886d1852)))) (q (q (q (w 0x824095881f0b92 0x220c2308739006a 0x1bfc1bf83b516f2 0x29f43d186d30d36) (w 0x42203bc9330ece 0x63c43a88830902 0xfa403b87ab0a1e 0x1e34067826b1832)) (q (w 0x29f43d1839b0e3e 0xe5401b80711266 0xb0442189e280ef 0x5bc3d240d18822) (w 0xfec3bd852900ba 0x3444418011110a 0x262c03e87ab0a1e 0x1d9c03b87510406))) (q (q (w 0x1c7c3d1807114fa 0xdfc1f480370f1a 0x9ac1ca8c190736 0x14240664011819e) (w 0x463d48010806f 0xf4c3d0838b1245 0x2f0439181e3078e 0x2eaa02ec0110156)) (q (w 0x11643de8a8712ee 0x1742a384b50f82 0x2ac3b581e302be 0x44286822b0e7a) (w 0x6b406987be80bb 0x1e841e9825b05aa 0x11643de812b03d6 0x2f0439181e30efe))))) (q (q (q (q (w 0x1cf40fe80ab0ed6 0x9ac008850d0456 0x57202ec7c100ba 0x156c29085b10912) (w 0x93c58d87fb076e 0x172433081dd0bae 0x118c3de873d1756 0x1a8c36c870708b2)) (q (w 0x2a9c3aa877f178e 0x1743e080050f8a 0x2c2c3e040719596 0x1de038854513fe) (w 0x2a1c0cb86b10f41 0x131c2608a450f7a 0x4c400884f30f82 0x1743aa80710356))) (q (q (w 0x1e4203bc077096a 0x442868651140a 0x6ac06487c503b2 0x1dfc02e875500e2) (w 0x1dc2a383d30f42 0x4ec26287c080ef 0x1de03b80cd80b2 0x2b8c3e083370d69)) (q (w 0x9fc14089ff148a 0x1c6008807100ee 0x4419b8ac30a19 0x9ec13e8a4513fe) (w 0x148435b88f680ef 0x264c18d83ad06ea 0x92c28689911586 0x23944c787c50d76)))) (q (q (q (w 0x9ac02e87550022 0x5c413e8a4504f2 0x1c403b827b13fe 0x2fd414f850c819f) (w 0x9ec13e8a45019e 0x334067c0710022 0x14841d28472819b 0x18d4330863f128a)) (q (w 0x1ef454385071192 0x3c452240d38f7e 0x34c22c84d1010a 0x14f43e281750496) (w 0x33c0af87550a1e 0x1745e384b5019a 0x8bc39e86830ed6 0x34e03880110a1a))) (q (q (w 0x23409589ef1191 0x1e8453e87bd150e 0x1cf4069861d01aa 0x8bc3918bc70ed6) (w 0x14344c8868303fa 0x57c038805d0022 0x2f92069c4b5019e 0x3e63de81e50256)) (q (w 0x148412483b70ac1 0xd7433485c30ab6 0x3e422c80350716 0x1dac39e808d0a12) (w 0xd140fe822f0e46 0x5d428689910d06 0x1f140d5824b0f42 0x34c2a380c907a6)))))) (q (q (q (q (q (w 0x1c4067815f019a 0x1b64351805d0eaa 0x291202ec0110e0e 0x143c5358b671662) (w 0x150459889fe80e3 0x1d603a8ad28193 0x27fc09d81ef10fa 0x3363ac875f0906)) (q (w 0x33413f8a1100e9 0x2b8c24182230192 0x1d643af850d0d06 0x4409881ab0eae) (w 0x1c427687a900ba 0xcdc2324075944e 0x4ec1408a450d6a 0xacc09340c993fe))) (q (q (w 0x19543988751068a 0x1d5c36186f300a6 0xe2c309849e819b 0x141402780cf8b66) (w 0x1cfc0b6888a809f 0x2a1c02787cf0f02 0x2b4a027c3450d06 0x1e8c3d287ab0906)) (q (w 0x76402780cc81a7 0x1a0c11180d3150e 0x9fc2a383c707a6 0x1a0c57182230192) (w 0xfa409880710a1a 0x1d43d4805d0022 0x112408a8822809f 0x16ec2c688a1129e)))) (q (q (q (w 0x15ec401886d100e 0x1453d8a7d0aee 0x1ce2038c41108ca 0x2b6c3bd876712a2) (w 0x1d944a887788193 0x28441358b3d03ce 0x13941a183450192 0x326008850d03fa)) (q (w 0x7740f2850702f9 0x26cc5c68732819b 0x3342e48bb102da 0x50c3b140cd8486) (w 0xb2406687350f06 0xdd416a826b0116 0xf4c00f8a11109a 0x119400280c900e2))) (q (q (w 0x13c03a87a907d2 0x174008850d03fa 0x151c55b814480e3 0x184c4c6877a8193) (w 0x1d8c38d85070b66 0x3e65ae882a819b 0xacc0c485c91729 0x90c20880f90e3e)) (q (w 0x1a6c19e811681f3 0x7f407c82cb0dfe 0x33420880110a1a 0x33c3b340cd8822) (w 0x29f420880cd0e32 0x3241e383d31832 0x1ea40388463170a 0x174008804f00ea))))) (q (q (q (q (w 0x1d441a2815680e3 0x1c5c06483c707a6 0x1d2c3d48011170a 0x1d42066c74d009e) (w 0xb24165833f01fe 0x118c398841b036e 0x1d2c3a68507019a 0x14340fe804f00e2)) (q (w 0x1c602e84110022 0x1d2c38b802d0e61 0xcec51e8714805b 0x15dc30988070596) (w 0x336208834513c6 0x1ce43d5816d1209 0x218a066ca7d019a 0x1d9c3b788150c5e))) (q (q (w 0x284453e802d019a 0x1194002807702be 0x10440388991045e 0x13c03a87a900ba) (w 0x38a016c0110a1a 0x2a1c53e87a3068a 0x1f3c0af8a1102da 0x119439f800500ee)) (q (w 0x44286805d045e 0xb4027876d0eae 0xeb44bd40718f52 0x11dc0b484db092e) (w 0x144c16a8159078e 0x1f3c2078a871636 0x28bc002810b0bb2 0x1d423282350e7e)))) (q (q (q (w 0x1a9c36e80110a1a 0x90c576805d0e12 0x14243ab80710f02 0xb41a2804f0eda) (w 0xf1c0ab40758f52 0x118c5c280c90e4a 0x1db4008834500ea 0xb40388781009e)) (q (w 0x222c39f40758f52 0x11c0b68a8708c6 0x38455b87cf0a26 0x21342a388e50a82) (w 0x1d43d183d3003e 0xb43ab80710f02 0x1ea402e801107d2 0xd1401b402d809e))) (q (q (w 0x5a01bc7150e72 0x1b4c38f88a1006a 0xd14315886d0dfe 0x21740db85c90b9a) (w 0x104422081ad0256 0x29ec01b826d0a0e 0x11945e9800504da 0x5e0d684410822)) (q (w 0x172446c809503c9 0x1c941a288950716 0x119453e87a30f02 0x5c3d48037835a) (w 0x174286822b03fa 0xb405581e31782 0x4405589530022 0x2d4c01c404f805a))))))) (q (q (q (q (q (q (w 0x21f422c8b5480e3 0x263c51680c91666 0x13c1e985470a82 0xb40f18bc10156) (w 0x21f430e402d8022 0x291420580dd01b6 0xf4c26384c509ae 0x11c28984d2809f)) (q (w 0x21345168329141a 0xfa4232822b003e 0xb4027850d07a6 0x223c522401f8022) (w 0x7c26884cf089a 0x44016804f07a6 0x7c0f6805c803f 0x1194111802d098e))) (q (q (w 0x131c5c280110a1a 0x59a027c02d13fe 0x1194117814500ae 0x44286802d170a) (w 0x135c5df8a4480eb 0x15140ca8075098a 0x13e0168011009e 0x27fc52280570189)) (q (w 0x130426884cf01aa 0x13e0168011009e 0x7ec07780f10469 0x113c22d8085148a) (w 0x13d426084d1099e 0x13c286802d0a7a 0x59c02340758022 0x2e1423284d3045e)))) (q (q (q (w 0x1434016853d0a26 0x11e03a8011009e 0x3b4043816d0bdd 0x3bc07880d31776) (w 0x118c26b8a450816 0x2a1c02384c7098a 0x144c287853d00ea 0x12d402e8011009e)) (q (w 0xda023c01f005a 0x7c02e8953002e 0x7f40558bc103c6 0x11c008850d0456) (w 0x22541ae85ce802f 0xd4284838b011a 0x1e243d587750e5a 0x2ac00f8c190e8e))) (q (q (w 0x143c286822b03fa 0x133c22c81450a8a 0x11c5e0801103c6 0xb400b84d113fe) (w 0x1e9c1c281be8023 0x116400887970e52 0x11c5e080170cae 0x2abc008c1a1003e)) (q (w 0x1f6c00bc5171506 0xb61ca8a1e803f 0x1a9c3b6889f0181 0xde3c086dd0e12) (w 0x1f72023c0b50f19 0x24d430186650a36 0x16402a83e6809f 0x1d6240852080bb))))) (q (q (q (q (w 0x1de0748211016d 0x2b1a042c10d11fd 0x1ba043c7e5000a 0x22744b9409593ce) (w 0x239c08f8665091e 0x2de089820b04a2 0x1c8c3b589a70f41 0x116438640c19292)) (q (w 0x32622e8706818b 0x250427f82b30822 0x44389870d018a 0xd0c01e803b0356) (w 0x17dc48f80c8819b 0xed441a80cd0e06 0xe9c15940c98e1e 0x1c4c0088702819b))) (q (q (w 0x32606486fa819f 0x118c105845d0e79 0x6ac06640d38bee 0x1e4a066c661140e) (w 0x2c6c23780cd09fe 0x1244235816d08aa 0x34c16d85790c86 0x281c18280c903ba)) (q (w 0x175c137854b0522 0x198440985f70356 0xd3447a8154819b 0x11ac0b68455019a) (w 0x70c2bc86430922 0x92c28b80d305b6 0x152c14880c903ba 0x9bc40983050356)))) (q (q (q (w 0x17dc3308a070bae 0xe9c27f8916819b 0x33440584590f26 0x6ac2a58a070bee) (w 0x31c38e40cd8cc2 0x804107807b0eca 0x2c0439b88cf038e 0xe9c3368b8f08c6)) (q (w 0x6ac0dc83430f2e 0x30640ee86610496 0x13fc20882b302fe 0x31e06685310356) (w 0x123c069c0c90ff5 0x36e29080d5891a 0x31c35386dd02aa 0x31e330824b0a2e))) (q (q (w 0x1cf44b482010d25 0x1c8c11884630036 0xe0c4d140dd8bf2 0x15cc10f87a100f6) (w 0x6c32987230736 0x3743b584630e7a 0x1dfc00dc1dd106a 0x92c0d5845d0f5e)) (q (w 0x26942a485f701bb 0x24c406686610496 0x6c3e040c7818e 0xed406d401b8f22) (w 0x92c3cb86ad0dca 0x115c00d84590cc2 0x6e063824b0356 0x1b5434f80d501b9)))))) (q (q (q (q (q (w 0x19b42a48b8f150a 0x145c00d8bff0a42 0x33429886610496 0x1a5436580d48037) (w 0xfa400b80dd019a 0x2c3bc85210cda 0x145c0dc801b1822 0x33429886610496)) (q (w 0x1ccc10187148017 0x2fe200bc1b903c2 0x6e2a18bcf0996 0x1b5434f80c90fe1) (w 0x5641918478818f 0x9ac0728b1b07c2 0xc1c0cc40cd8a86 0x108c1918a4505e2))) (q (q (w 0x2c6c0ac847708f2 0x12ec2a1826b01ca 0x5b428985f705aa 0x445ff85210902) (w 0x175c330824b0a2e 0x2e00589290342 0x33628980cd0a81 0x1f043bf84bb0242)) (q (w 0x206c28f40d58022 0x37600587da81b7 0x2c330824b01b5 0x564319823e81b7) (w 0x332070c51308f2 0x144c00585b5120e 0x150c071c5d70976 0x12040b685130976)))) (q (q (q (w 0x2b2406383b10a42 0x1984125851701b6 0x31e06e84270016 0x34e35786e701a5) (w 0x11d41918187087d 0x106407184bb15ba 0x145c56487db0a26 0x148424080c70f86)) (q (w 0x92c00580db0762 0x2b143ea40db8cc2 0x1abc37380c901b6 0x92c00583b10a42) (w 0x2c06940db8cc2 0xec429084890916 0x48a069c6610496 0x106425d847708be))) (q (q (w 0x36c06987d50a26 0xec43e185210902 0x31c330824b0372 0x2c3db800b0fb6) (w 0x34e1da8790818f 0x2e00580c91145 0x1e62064c4110f41 0x10206dc7c3103a)) (q (w 0x2c2f440dd85fa 0x38e12382948017 0x33e2a7854b019d 0x253a062c0c50e1d) (w 0xa542ef85a708ba 0x5040dc820b04a2 0xe0c17140e9819e 0x27e437d80ef8dfe))))) (q (q (q (q (w 0x22c03d80b10dde 0x6bc10d882703a6 0x434094812b0dee 0x17c03087eb0296) (w 0xf4062894100c6 0x169c2c886f30076 0x38c07485df0bd6 0x1cc07740b1819e)) (q (w 0x17ac2b6829304d6 0x91c4d286650cd6 0x81437786f70df6 0x3a437980b10422) (w 0x25040318061019e 0x2c601d803d018a 0x141416581df0bcd 0x252067c6ff05c6))) (q (q (w 0x21cc09480cf00e6 0x6bc114814113be 0x2574208868306fe 0xf4062894108ba) (w 0xd0c31040738076 0x1bec2a48065012b 0x145c343802d0e06 0xb6389837f0452)) (q (w 0xb2c2f385a90305 0x1c4c01686ff05c6 0x1a0c1bf807304f2 0x3144a081af08ba) (w 0x2c437c803b007a 0x4840b680b480cb 0x78c38186fb005a 0x2c437c80cf0d0e)))) (q (q (q (w 0x104403286f70256 0xf4062894112ba 0x97c37d402d8076 0x1c42d87130dde) (w 0xb420884f5019e 0x1bdc095845d12ba 0x250405886f900ca 0x1e01d803d018a)) (q (w 0x1be4003837f03c5 0xe0c37d40078162 0x1174412895c805b 0x15cc00e83790592) (w 0x7a4045802d0dfe 0x52c2d188210fee 0x6a4100806300be 0x1bdc09585070de6))) (q (q (w 0x3144a0837f0d06 0x1bca00ec03b007a 0x268a005c0070016 0x1bec03e80b91406) (w 0x2c59c85730dde 0x18400386f3003a 0x1c3405886f9018a 0x1c44002870c800f)) (q (w 0x1c32003c70f000e 0x1c3c00386f108c6 0x4c01287fa800f 0x118c3da400b800e) (w 0x7611b85388027 0x44c016c81d0d9d 0x1b6420884630d7e 0xec22084648077)))))))) (q (q (q (q (q (q (q (w 0xd141e783608077 0xf636a80110dda 0xd8202fc23d0dcd 0x184c01383450792) (w 0x17c36c88250c76 0xf401580290a0a 0x18ec30986e7004e 0x141402f86d9104a)) (q (w 0x37201ec02b0052 0x22cc28f83ab02e6 0x17e00385490762 0x1afc03e83911631) (w 0x9c42c84610d7a 0x1b9c01e86d3004a 0x80423086be80c3 0x1b3c03086c70ffa))) (q (q (w 0x174431d85950dce 0x117403540618c7a 0x82428686cb0d8e 0x118435f81fd0422) (w 0x1b4c373885b0d7a 0x216c5b94063807a 0x1944fa86c680cb 0x1afc0318149021a)) (q (w 0x9c03086c308c2 0x1b9c2208029004a 0x17442d6803d0da6 0x8244fa40618c7a) (w 0x1af42e88029004e 0xf436986e710b6 0x194086802c804f 0x110435f80270d8e)))) (q (q (q (w 0x18ac31e803d0da6 0x112403086d90c6a 0x22d2013c6e70d86 0xa628686cf06fe) (w 0xac36180270456 0x18ec2d786e7004a 0x9e22480610db2 0x1b9c012802b0051)) (q (w 0x7f411187fc804b 0x18ec2d786e7004a 0x18436c863d0ba2 0x9c01d80270892) (w 0x112431a862b00c2 0x2a8441c40278dce 0xa628985430a82 0x1b9c01384110afd))) (q (q (w 0x1b9c23186e4804f 0x247c41b80248057 0x4436a86cf075e 0x1b9c01384ff0dda) (w 0x44c52886ce804b 0x940fe821b0d86 0x139c36c802b0d7e 0x216435e80110daa)) (q (w 0x13fc37685070d8e 0x1b9c01e86d3004e 0x1b92012c6e7047a 0x1b9c01286dd08b2) (w 0x9e00387f1004b 0x742015c3c90f1d 0x274c3c1402d8176 0x274c3d9403b8efe))))) (q (q (q (q (w 0xf601d854f0f5e 0x3cc3dc891f0f89 0x186318856b17fe 0xf82031c4bb06bd) (w 0xc9c27e845306da 0x21ac47884c101ca 0x1d145bf877280e7 0x285c058cb0f0f0e)) (q (w 0xcfc1a5836f120e 0x46427e854116ce 0x414031811d150e 0x284c58180730f9a) (w 0x40c08387db1592 0x29a405840b98362 0xd2c26284c7148a 0x1f3427e80b9067e))) (q (q (w 0x2c0c0318073150e 0x6c43ed8ac91426 0x40c08e81050232 0x2d43b44063820e) (w 0x1423240738ed6 0x1cd205cc4410163 0x292c0958c150a9e 0x11040d6897116d2)) (q (w 0x1d8c07587188177 0x2ff405d87690eea 0xcfc05c8bff01e6 0x243205cc85b02c2) (w 0x143449a82610396 0x20e41b18a6f099a 0x2ee04385450a86 0x153c3b880050ee9)))) (q (q (q (w 0x1f02062c7690ec6 0x2a1c208867f0976 0x141c05c40cf8882 0x2ec06280cf04d6) (w 0x2aa05cc0871856 0xd2c05c882706ca 0x40c08e81050232 0x6c4031810709fa)) (q (w 0x5b4454803c8173 0x18460a8be28177 0x74412080bb00c3 0x2f605e8bff01e6) (w 0x30a2030c06101e5 0x91c126856b0d2a 0x271c01e80bb0c62 0x2f45ff80f300c2))) (q (q (w 0x6c4413821b0156 0x144c081811d021a 0x18c04380b90a1e 0x15ea030c007004a) (w 0x1fdc03f854f02fe 0x464086803d0c52 0x110408e8513150e 0x18406281ad0a0e)) (q (w 0x1acc03180870172 0x18c04380b90a1e 0x1f3a01ec025000e 0x16a030c93508b2) (w 0x1ed43e087d3075e 0x1e5c42d82b102f6 0x1408e810d0696 0x41c28784fd067e)))))) (q (q (q (q (q (w 0x1f2c0d88063010e 0x1601e8063000a 0x24d4030845917a1 0x16031803d000a) (w 0x209c4ef8ae3026d 0x1dfc5dc8788807b 0xe44028405b8f02 0x10441a1811680c3)) (q (w 0x1d1c3e2879b0256 0x2492031c54b0f9e 0x1de460884110722 0x1e043bf871b02fe) (w 0x7f45528c0f00c6 0x216c1ca850d0156 0x440588929021a 0x10441c1803e80c7))) (q (q (w 0x1f14485879b0256 0x16c2a587cf0e8e 0xf46078c0d1832 0x24a43d480b100c6) (w 0x40c08e81190022 0x4dc0f9403f800a 0xfc3ed405b83ee 0x2f6c45489d280c7)) (q (w 0x1fe3e187e10faa 0x21e1a5810707c5 0x1e1c3f0824700fd 0x144c03fc7e112c2) (w 0xfc08e810d010e 0x21e002806314b2 0x135c29783191301 0x84163845309aa)))) (q (q (q (w 0x41c081811d001a 0x107c00682f50163 0xfc53a811b0b8e 0x2e60318087000a) (w 0x1024270885f11dd 0xc9c19b84c30346 0x46405c805700b2 0x46c2e381070206)) (q (w 0xfc0438a75110e 0xe7a02bc063000a 0xbcc0588327066e 0x72c29782cd0956) (w 0x41c081800d00ae 0x29d408d85c7083e 0x18c002803f010e 0x47408c846680af))) (q (q (w 0x15e01f805700c7 0x1022031c03f00c5 0xfda043c40d06ce 0x2ecc39580db1062) (w 0x3d459a84710e8a 0x135422982c9010e 0x114a043c41f059a 0x2c617a83210986)) (q (w 0x260419c80210631 0x136c04340218a5e 0x3403180b10042 0x40c08e8119021a) (w 0x107c02b803f020e 0x1f6c002811b0b8e 0x43403f4005807e 0x8601f8005023a))))) (q (q (q (q (w 0x12ec28988790619 0x3408281070042 0xfc0028a750fb6 0xdc3e7400580ae) (w 0x1f12010c7570e7e 0x1a8c3bf873d005e 0x943aa876b178e 0xe0c305402f800e)) (q (w 0xf243bd40378596 0x1c2bc403f8efa 0x94003882c80af 0x9400387ee80c7) (w 0x21e012855280ff 0x1fea058c0250aad 0x15f205cc007004a 0x1c44e40bb804a))) (q (q (w 0x941ad40bd804a 0x1c05040cf800e 0x9409740a1804a 0x1c01280b681b7) (w 0x1e0038040804b 0x23b430a84eb1329 0x2341c582090676 0x1ef2020c2cb0256)) (q (w 0x34c01740218042 0x23606487a2805f 0x146a05bc2790a8d 0x9fc04440c982da) (w 0x34e1e487a68113 0x16a06ec119042d 0x24c03b405b8366 0x24e1a5867c80ef)))) (q (q (q (w 0x3c00882790035 0x11d2007c1210a26 0x6e28985430272 0x249a071c4610065) (w 0x2f044fb40e9871a 0x18a077c21b08b2 0xf2412e40638b12 0x118c39d40f19206)) (q (w 0x5c43d981470bee 0x6b41e480f10f62 0x240c1e38279012e 0x4c0a1873a81e3) (w 0xb2c1a283c9035a 0x4a404588ec8027 0x8841bf81f303ea 0xb2c00980970d06))) (q (q (w 0xf243d98415068a 0xf243d883c702e2 0xf1c078854509ea 0xf243da40139206) (w 0x3c41e380130bba 0x15042628c088027 0x59402340978a8a 0x1e8c20a845d115e)) (q (w 0x1e943cf87a708b2 0x240c1e381710026 0x116400f4013909e 0x22bc0e2802a808f) (w 0x1e7c0238bd108ba 0x7c3f2854f05aa 0xf1c4818013007e 0x2fbc04d40138a2e))))))) (q (q (q (q (q (q (w 0xb5422e87b3115e 0x1ed41238013078e 0x213c12e87b1007e 0x1da01fc0d30057) (w 0x1e32023c03500c6 0x1e8c3d08165139e 0xfc22c845d05aa 0xac00983c70792)) (q (w 0xf243d2402b909e 0xf2439c403f8f66 0x34c3da40638e76 0xf1c0b8884e80ef) (w 0x1ec60b409b8056 0x8a40f181d306fe 0x2c744e98913021a 0x324332862d0c06))) (q (q (w 0x287c60c8517115e 0x118c031809709ea 0xf1c009809b007e 0x117449489110056) (w 0x1832009c07710a6 0xfbc037402b818e 0xfe42c821b10e6 0x1baa031c1030279)) (q (w 0x104406c40778152 0xcc204bc71d0e46 0x21c2fd40018002 0xa2c04f408794c6) (w 0xacc06d409b8192 0x1cd40d482010226 0x104412882530ec6 0x1d2c09f8762813f)))) (q (q (q (w 0x2c7c2ce8ac08153 0x198428f86730472 0x1a8c00340c78ce2 0x34e48f876a800f) (w 0x24a41e585490d1d 0x247c00340d99256 0xeac17e846b02e6 0x185c4f980c90a3e)) (q (w 0x19cc33886030cc2 0xd0c2a483bb01b2 0x36649589290796 0x36e246848f0171) (w 0x1a443b5876d0222 0x15241dd87a901b2 0x2c206cc92b1252 0x152403f868f0d22))) (q (q (w 0x1fe49589290796 0xd3a058c45d01b1 0x24ac1a183bb071a 0x3c603f86730c06) (w 0xb743e588ad00bd 0x109c05880f10032 0x1894339863701b2 0xd0c30b85490cea)) (q (w 0x1fc33886610796 0x115c49583bb1252 0x30742ed405f81b2 0x1fe494892b0776) (w 0x1ec4d282570cc9 0x229c55980650482 0xf2c23182210a92 0x24a42fb805f08b2))))) (q (q (q (q (w 0x5cc00340b19256 0xeac23682fb0852 0x20141a789f30a3e 0x19c430186610c2e) (w 0x277c13585390ce6 0x39c4df80b100c6 0xeec0d7809507e6 0x117411085490a2e)) (q (w 0xd0c341837f08c6 0x17c03f84590796 0x13449589290bee 0x24ac494854908c6) (w 0x30b43ab40078bee 0xb04074885911fe 0x11643de873f0612 0x88422e846306fe))) (q (q (w 0x13fc27284e30d06 0xb0404289f6809b 0x86c22c8033071a 0xc2427284e30f7a) (w 0x17dc22c83bb009a 0x24a400384ff00be 0x118c2fb845d1256 0x118c2fb40338bee)) (q (w 0x1c9407187bc80ff 0x1cfc1e58a1b015e 0x1ea418487810eae 0x13fc026803300fe) (w 0x17c2fb800709ca 0x24ac1dd89290a92 0x43c15e80a0800f 0x19942d087150c06)))) (q (q (q (w 0x26b41288a1b0146 0xce0d583430776 0xeec01988df11ad 0x1c5c06786a08067) (w 0x16442c282bd008e 0xeec57386650c06 0x76c28b80430686 0x17e021804d8a9e)) (q (w 0x1184143804d1255 0x1ca2026c35903b2 0xc4ef826b01d6 0x24ac22e80070436) (w 0xc0bd804c8007 0x1ca410887428007 0xe22e800308c2 0x1d6c022820f0e85))) (q (q (w 0x1ca43c2868300d6 0xe230800308ba 0xe001857301c5 0x119441c83691311) (w 0x13c06f404593ae 0xeec28b8045009b 0x1c2cc816d1256 0x241c21b40458006)) (q (w 0x11600380451616 0x4f41be800d0071 0x2245228181013a 0x2b402f404f89e6) (w 0x11c39e405f8a2e 0x164401d842f0e46 0x1406486650c5a 0x434031882700de)))))) (q (q (q (q (q (w 0x2dc02f821b00ca 0x24ac1dd804f098a 0xdfc42c835903b2 0x144c0b68a8709ea) (w 0xc0038463008a 0x9fc01f805e800b 0x76449580051686 0xdfc42c800306b2)) (q (w 0x1c231804509ea 0x1794439805e800b 0xf6c1ee83690a7e 0x7644958463000a) (w 0x13d41bf885906b2 0x132002c007008a 0x1449583bb0a2e 0x1c022851302da))) (q (q (w 0x2e6c46d403b8006 0x222404e815101fa 0xec13c846502a6 0x1c02284f5000a) (w 0x1192002c8590006 0xb3c04c403b8006 0x277c011808904fe 0x85c06e814f104e)) (q (w 0x1994301835100f6 0x24ac1dd8247134a 0x26b2011c0070686 0x8c3ad80c30b1e) (w 0xeec1c987850076 0x216400183431256 0xe0028683003e 0x118c5fe80ab00bd)))) (q (q (q (w 0x216400286830006 0xe0ec892b06b2 0xe24021854f0065 0x145c23183f1015a) (w 0x2ac03c80131256 0x162fb86830006 0x92c47f813300a5 0xd0c49583bb0582)) (q (w 0x68404884e306fe 0x7e00282410006 0x12040b684bb01c1 0x19941d5852105ce) (w 0x180c2fb85810bc6 0x24400f88bb0bfe 0x24ac1dd84e70342 0xc00980070686))) (q (q (w 0x2fa00fc00506fe 0x33427b874d08c6 0xb5425d801b1352 0x12040b6854f0a26) (w 0xb5200dc5210a3e 0x118c5438781001e 0x91c11c857b16f2 0x160433285f70036)) (q (w 0x109c48f85ff0c06 0x1c1a1892b0776 0x7c002837f0006 0xa9c0d7802c801f) (w 0x1dfc3aa8279026a 0x89412582470342 0x7e00780070482 0x183433085d70035))))) (q (q (q (q (w 0x7c2fb81a1166e 0x1c49583bb001e 0x141bf80030026 0x3c1ce8004801f) (w 0x1cf2001c7a90006 0x189c3aa4005923e 0x2f7403a400f8eae 0x144c25d82e708ea)) (q (w 0x1994207865b0756 0x17fc3018b690bc6 0x1ef40d4891f0582 0xd0c1dd85170eda) (w 0x6c0158a148037 0x24ac1dd8381001e 0x1ea453e8013000e 0x3e2fb81a10006))) (q (q (w 0x6a42bd85ff123d 0x1d9c3d08751011a 0xd0c49583bb001e 0x68400187a914fa) (w 0x5b448f80d4801f 0x4fc12585210902 0x15ec2ec86650bfe 0xd0c49583bb0b06)) (q (w 0xb9c4af401b800e 0x1e4240847f0a42 0x20e40148543031a 0x48416a84bb078e) (w 0x7e2078a870a26 0x34c283846301d9 0x2a428387808047 0x8c3018665027e)))) (q (q (q (w 0x7c00181ab0036 0x1c0449583bb0686 0x8e003800f0f52 0x5b4080850700e5) (w 0x8c2b9812108c6 0xeec00f81ab0036 0xc00383431256 0x17dc380800f0f52)) (q (w 0x58c39a400f8342 0x1644023401b8e2a 0x1ccc38c851d0cca 0xc49580c50ec6) (w 0x8e0758780803f 0x52a014c0b50f79 0x8240f480a70176 0x1428381ad0256))) (q (q (w 0x153c2908351049a 0x19942ff85a30b92 0x15ec04b81e507fa 0x6b401485070b06) (w 0x1174543816d00e6 0xc1a1892b0776 0x216c5fe84630f52 0x10443bf4005801e)) (q (w 0x4ac04b897101d6 0xae0d683430a0e 0x6c01580230e49 0x6340368481003e) (w 0x150c1358b3f0316 0x12ec43c81611072 0x14289812105aa 0x24ac1ac885b17fa))))))))) (q (q (q (q (q (q (w 0x3c23187a90006 0x89c3744005800e 0xa428d840f17a2 0xeec48f86030cca) (w 0x5dc520401b8f7a 0x11d423c8afd084a 0x2bdc00d8481003f 0xeac2a182e701ca)) (q (w 0x144c16a84bb0166 0x17fc3e485a90bc6 0x1e8c3de891f036a 0xc1a1892b0776) (w 0x118c002891d0026 0x6e3d48007001e 0x144c25d801f0a85 0x2ada00fc2d50646))) (q (q (w 0x108c0c2808103aa 0x5e2011c4f9084a 0x7c24b80230126 0x12ec2a180e515ee) (w 0x118c001851305aa 0x1e0028007001e 0xd0c36681ad051d 0x2a1c0b6807302da)) (q (w 0x29f4009801b000e 0x1448e80030f52 0x1a5405c400388ba 0x6400a8354800b) (w 0xe00185f6800f 0x147c33282c10379 0x10441a183b5013e 0x118c5528021005e)))) (q (q (q (w 0x145c008892908b2 0xc2fb87010342 0x20bc3fa865c801f 0x4e332865f0b7e) (w 0x280422184590201 0x16fc2e585830cba 0x24a404786650026 0x4e51380030022)) (q (w 0x16e421585a50d39 0xe4402b8b69130a 0x93424682c1006a 0x1a343aa87170e62) (w 0x4c336851f13a2 0x44494808f144e 0x118c1da83430006 0x4e0d0800f050e))) (q (q (w 0x4c0f080170e61 0x3c4c885f708c6 0x2b8c001400f8006 0x259c60b4013801e) (w 0xd0c1da807d0722 0x68428b87290eb6 0xb0436240158026 0xc042478000802f)) (q (w 0x159433285bd13a2 0xd41a786050c06 0x1c5c39882c10722 0x6841f4868d0eaa) (w 0x5400184630026 0x2192000c3b50686 0x1c42086fd004a 0x18b430180690226))))) (q (q (q (q (w 0x118c00986f50cca 0xed41a18015001e 0x75c39e400f8002 0x3c00cc723160e) (w 0x4c00a84630002 0x36c21940018342 0x2f2007c007126e 0x83c1aa81c904a6)) (q (w 0x1a4089800f00fa 0x18b430185bf000e 0xd3c16080c0800f 0x274433286030c1e) (w 0x2f2007c3b50686 0x16341a780c1091e 0x24a431686030c1e 0xed41a180030022))) (q (q (w 0x23444f867a8027 0x561a189eb0822 0x5400dc949108d 0x199433989a50482) (w 0x24a41bf850b0026 0x422c8a7f1782 0xb9200ac0030022 0x230430285650016)) (q (w 0x5cc00d848d0582 0x4c3328673134a 0x41da8bc11252 0x1ad2005c0030022) (w 0x3c0058015065e 0x4402e80551252 0xc0008bc11612 0x2e9c018806e8017)))) (q (q (q (w 0x118c00581af0436 0x16400180011782 0xf1c04d400b80aa 0xe41bc837b0196) (w 0x15402c800d0012 0xed41a180c68013 0x4455289290db6 0x1c41bb400d8006)) (q (w 0x188c00683c7145a 0x2c1ca80ab0012 0xed45e080111252 0x164000800308b2) (w 0xce45b7400980aa 0xc40c2400b8806 0x120400780ef029a 0x6741bf800b09c2))) (q (q (w 0x2411481e30d0e 0x2f0423180111252 0x15402c80010006 0x1a1c26b86b48013) (w 0x20c1e38aff072a 0x2a9431b882f0a6a 0x3244ef86650cbe 0x12d425f8193032a)) (q (w 0x4449480550012 0x118c22c83b51782 0x12004c0010006 0x5cc5608247091a) (w 0xed433289d1134a 0x18b42c68026800b 0xf40374005800a 0x3bc0d78063104e)))))) (q (q (q (q (q (w 0x365e0846308b2 0xab41e384df0811 0x2c8c07b80d7003a 0x5612080111252) (w 0x2c13588e909c1 0x2e024819f0096 0x15ec00e83cf0119 0x4942ff81cf034e)) (q (w 0x19c03d8015182e 0x19cc4d282410016 0x3c24080130cca 0x1a1c1bf8a7f001a) (w 0x24002822903c6 0x118c28b80111252 0xc22c83431782 0x1c6a000c45d0002))) (q (q (w 0x42fb40058722 0x1f41c880d08003 0x2cac31440098686 0x2438a81130baa) (w 0x6420883430582 0x11641a1810109fe 0x44494807f0bee 0x17a404340098006)) (q (w 0x2e0288519091a 0x1cc41608391006a 0x1a343aa8b450e2e 0xd0c1f481010012) (w 0x1fc2fb8459076a 0x1d32004c0030002 0x1a04607400f862a 0x2074314857b0352)))) (q (q (q (w 0x104408984ff0ef6 0x1dfc39a8781088a 0x2941cd800f1322 0x17dc22c83430012) (w 0x24a4000854b0a2e 0x2603f80030022 0x5fc60884110015 0x116416080350f02)) (q (w 0x1dfc39a871b000a 0x145c1f48a810d2a 0x2f0400889290a96 0x24ca002c0030002) (w 0x2de42ea810d01de 0x40088929088a 0xc0f1837f0d0e 0x6bc4fd400b8582))) (q (q (w 0x26bc059808b01de 0x4449487a314f2 0x18142d488030016 0x2f0416088c10bfe) (w 0x29fc0f1837f0452 0xc34383430022 0x14232800b876a 0x2ac44f3805a8027)) (q (w 0xdc3b5807b035e 0x1cf444189490082 0xed400987230f7a 0x24a41f48a7f0686) (w 0x78c1148bc10022 0x4e00180050d0e 0x16f417c819b05d5 0x18142f185650756))))) (q (q (q (q (w 0x258c1e788c10bfe 0x1d0c3d38a930582 0x4c22c87290f82 0x140f1868706fe) (w 0xfa403f80091782 0x11ac00180111252 0x233403440098342 0x18a42ff8c17160e)) (q (w 0xd0c04b857b00fa 0x40427f80158356 0x1a1c00889291322 0x1ea403f8a870686) (w 0x240d0816d0a2e 0x18438b40198006 0x28fc00784590202 0xed400c875b0eaa))) (q (q (w 0x24a4000854b0686 0x240d0816d0022 0x3e0018687072a 0x2ddc4c880150201) (w 0xed43d48a8714fe 0x4428b81e30686 0x240d0816d0006 0x22643914015801e)) (q (w 0x23e43018bf7000e 0x6e460c800902da 0xc00a839b0342 0x532003c3b5001e) (w 0x16413a83ef00de 0x6840d785f7001a 0x88400a839b001e 0x11645bb400d8006)))) (q (q (q (w 0x6840b6800d0bee 0xed4003800f0012 0x1d540da8758801b 0x1f4c22c80128033) (w 0x1ef2009c1a10012 0x1dac3d084590082 0x6d43e0873d0e46 0x3432680190026)) (q (w 0x240d08011076a 0x541cd837f001e 0x2a006c0070006 0x2a4c441875108b2) (w 0x54003800d0682 0x3c0d0800307d2 0x6ec290400780fe 0x304427f891506aa))) (q (w 0x199c3d4878102fe 0x1d3431888030ad6 0xb0403f8005002e 0x1c3bf87830826) (w 0x152c00481a102da 0xc00889290002 0x22ac03b89090a2e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h33 h36 h39 h45 h56 h58 h60 h106 h116 h122 h123 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u100 := (R u36 Z1799 36)
  have u109 := (R u45 Z2276 45)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1377,Z2474,Z3708⟩,⟨Z453,Z1579,Z2753,Z3898⟩,⟨Z791,(R u6 Z1921 6),(R u57 Z3011 57),Z3996⟩,⟨(R u70 Z1097 70),Z2224,Z3385,Z4096⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1408,(R u121 Z2529 121),Z3759⟩,⟨Z522,Z1627,Z2787,Z3924⟩,⟨Z889,(R u71 Z1997 71),(R (R Z3183 u58 58) u61 61),Z4024⟩,⟨Z1207,(R (R Z2275 u100 100) u106 106),Z3501,Z4125⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z1481,Z2594,Z3806⟩,⟨Z560,(R u36 Z1707 36),Z2837,Z3946⟩,⟨Z951,(R u57 Z2067 57),(R (R Z3258 u123 123) u128 128),Z4043⟩,⟨(R Z1291 u58 58),Z2371,Z3568,(R Z4149 u56 56)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1526,(R u116 Z2688 116),Z3874⟩,⟨(R u71 Z729 71),(R (R u36 Z1823 36) u52 52),(R Z2909 u128 128),Z3969⟩,⟨Z1034,Z2196,Z3327,Z4062⟩,⟨Z1339,(R Z2430 u109 109),Z3619,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1383,(R Z2485 u128 128),Z3715⟩,⟨(R Z473 u106 106),Z1595,Z2761,Z3903⟩,⟨(R u65 Z837 65),(R u70 Z1938 70),(R u57 Z3015 57),Z4003⟩,⟨(R u71 Z1142 71),Z2230,Z3425,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1414,Z2547,Z3775⟩,⟨Z532,(R Z1637 u128 128),Z2792,Z3928⟩,⟨Z898,(R u71 Z2003 71),(R (R Z3205 u122 122) u128 128),(R Z4028 u56 56)⟩,⟨(R u57 Z1220 57),(R u45 (R u13 Z2285 13) 45),Z3512,(R Z4129 u60 60)⟩⟩,⟨⟨(R u70 Z279 70),(R u29 Z1486 29),(R Z2618 u52 52),Z3830⟩,⟨Z577,Z1746,Z2843,Z3950⟩,⟨(R Z975 u52 52),(R u121 Z2106 121),Z3267,Z4047⟩,⟨(R Z1295 u58 58),(R u45 Z2383 45),Z3574,Z4153⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1531 u93 93),(R u116 (R Z2698 u100 100) 116),Z3878⟩,⟨Z758,(R u45 Z1860 45),(R u57 Z2926 57),(R Z3974 u60 60)⟩,⟨(R u6 Z1067 6),Z2203,Z3335,Z4069⟩,⟨Z1346,Z2435,Z3653,Z1346⟩⟩⟩,⟨⟨⟨Z35,Z1392,(R u57 Z2490 57),Z3721⟩,⟨(R (R Z496 u9 9) u15 15),Z1610,(R Z2776 u56 56),Z3909⟩,⟨Z858,(R u70 Z1946 70),(R u121 Z3136 121),Z4011⟩,⟨(R u71 Z1153 71),(R u36 Z2238 36),Z3434,(R Z4116 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1420,(R (R Z2565 u52 52) u58 58),Z3782⟩,⟨Z548,(R u65 Z1679 65),Z2797,(R Z3934 u60 60)⟩,⟨Z926,(R u36 Z2022 36),Z3211,Z4032⟩,⟨(R u121 Z1251 121),(R u45 Z2332 45),Z3521,Z4141⟩⟩,⟨⟨(R u71 Z309 71),Z1494,Z2639,Z3839⟩,⟨(R u70 Z673 70),Z1786,Z2850,(R Z3958 u106 106)⟩,⟨(R u116 Z984 116),(R Z2140 u58 58),(R (R Z3290 u56 56) u60 60),Z4053⟩,⟨(R Z1318 u122 122),Z2413,Z3579,Z4157⟩⟩,⟨⟨(R u65 Z402 65),Z1541,Z2712,Z3882⟩,⟨Z775,(R (R Z1900 u69 69) u109 109),(R u121 Z2939 121),Z3981⟩,⟨(R u6 Z1076 6),Z2211,Z3353,(R Z4073 u56 56)⟩,⟨Z1365,Z2457,Z3661,Z1365⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1404,(R u121 Z2519 121),Z3735⟩,⟨Z510,Z1615,Z2783,(R Z3918 u106 106)⟩,⟨Z873,Z1952,Z3172,Z4017⟩,⟨Z1174,Z2259,Z3469,(R (R Z4120 u60 60) u106 106)⟩⟩,⟨⟨(R Z190 u100 100),(R u29 (R u13 Z1434 13) 29),(R u116 Z2571 116),Z3789⟩,⟨Z553,Z1687,Z2833,Z3940⟩,⟨Z939,Z2051,(R Z3234 u61 61),Z4038⟩,⟨Z1269,Z2340,Z3550,Z4145⟩⟩,⟨⟨(R u71 Z313 71),Z1520,(R u116 Z2678 116),Z3861⟩,⟨(R u70 Z679 70),(R Z1796 u100 100),(R u116 Z2892 116),Z3965⟩,⟨Z1004,Z2170,Z3320,Z4058⟩,⟨Z1322,Z2418,Z3593,Z4161⟩⟩,⟨⟨(R Z417 u77 77),Z1567,Z2749,Z3888⟩,⟨Z784,(R u6 Z1909 6),(R u121 Z2943 121),Z3989⟩,⟨(R u70 Z1089 70),(R Z2220 u123 123),Z3378,(R Z4091 u106 106)⟩,⟨(R Z1373 u123 123),Z2461,Z3670,(R Z1373 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1378,Z2479,Z3710⟩,⟨Z459,(R Z1581 u93 93),Z2758,Z3899⟩,⟨(R u65 Z821 65),(R u6 Z1923 6),(R u57 Z3012 57),Z3999⟩,⟨(R u70 Z1100 70),(R u36 Z2225 36),Z3386,Z4097⟩⟩,⟨⟨Z88,Z1410,(R u121 Z2531 121),Z3760⟩,⟨Z526,Z1630,Z2788,Z3925⟩,⟨Z892,(R u71 Z1999 71),Z3193,Z4025⟩,⟨Z1210,(R u45 (R u13 Z2280 13) 45),Z3508,Z4126⟩⟩,⟨⟨(R u70 Z276 70),(R u29 Z1482 29),Z2607,Z3816⟩,⟨Z566,Z1710,Z2838,Z3947⟩,⟨Z952,(R u57 (R u45 Z2070 45) 57),(R (R Z3259 u123 123) u128 128),(R Z4044 u56 56)⟩,⟨(R Z1292 u58 58),(R (R Z2377 u106 106) u109 109),Z3569,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1528 u93 93),(R u116 Z2691 116),Z3875⟩,⟨(R u71 Z730 71),(R (R u36 Z1824 36) u52 52),(R u57 Z2920 57),Z3970⟩,⟨Z1043,Z2197,Z3328,Z4064⟩,⟨Z1342,(R Z2431 u109 109),Z3620,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1386,(R Z2486 u128 128),Z3716⟩,⟨Z474,Z1601,Z2762,Z3905⟩,⟨Z840,(R u70 Z1940 70),(R u116 Z3098 116),Z4005⟩,⟨(R u71 Z1144 71),(R u36 Z2232 36),Z3427,Z4101⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1416,Z2548,Z3776⟩,⟨Z533,(R Z1638 u128 128),Z2793,Z3929⟩,⟨Z907,(R u71 Z2004 71),(R (R Z3206 u122 122) u128 128),(R Z4029 u60 60)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R (R u45 Z2297 45) u61 61),Z3514,Z4130⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1488 29),(R Z2619 u52 52),Z3833⟩,⟨Z578,(R u36 Z1754 36),Z2846,Z3953⟩,⟨(R Z976 u52 52),(R (R Z2112 u106 106) u109 109),Z3268,Z4048⟩,⟨Z1306,(R u45 Z2385 45),Z3575,(R Z4154 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1534,Z2700,Z3879⟩,⟨(R (R Z760 u14 14) u15 15),(R (R (R Z1875 u5 5) u33 33) u39 39),(R u57 Z2927 57),Z3975⟩,⟨(R u6 Z1069 6),Z2205,Z3337,Z4070⟩,⟨Z1347,Z2438,Z3654,Z1347⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1400 u60 60),(R u57 Z2493 57),Z3722⟩,⟨(R (R Z500 u9 9) u15 15),Z1611,Z2780,Z3910⟩,⟨Z860,(R u70 Z1949 70),(R u121 Z3142 121),Z4013⟩,⟨(R u71 Z1155 71),(R u36 Z2241 36),Z3436,(R Z4117 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1421,(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨Z550,(R u65 Z1682 65),Z2802,Z3935⟩,⟨Z929,(R (R Z2035 u39 39) u56 56),Z3219,Z4033⟩,⟨(R u121 Z1257 121),(R u45 Z2334 45),Z3531,Z4142⟩⟩,⟨⟨(R u71 Z310 71),Z1499,(R Z2646 u123 123),Z3840⟩,⟨(R u70 Z674 70),Z1789,Z2855,Z3959⟩,⟨(R u116 Z986 116),(R Z2141 u58 58),Z3317,Z4055⟩,⟨(R Z1319 u122 122),Z2414,Z3581,(R Z4158 u56 56)⟩⟩,⟨⟨(R u65 Z403 65),(R u29 Z1547 29),(R Z2721 u61 61),Z3883⟩,⟨Z777,(R (R Z1903 u69 69) u109 109),(R u121 Z2940 121),Z3983⟩,⟨(R u6 Z1077 6),Z2214,Z3372,(R Z4074 u60 60)⟩,⟨(R Z1370 u123 123),Z2458,Z3663,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1405,(R u121 Z2522 121),Z3737⟩,⟨Z516,Z1616,Z2784,Z3919⟩,⟨Z876,(R u71 Z1991 71),(R (R Z3179 u58 58) u61 61),Z4019⟩,⟨(R (R Z1187 u23 23) u56 56),Z2268,Z3470,(R Z4121 u106 106)⟩⟩,⟨⟨(R u6 Z256 6),(R u29 (R u13 Z1436 13) 29),(R u116 Z2580 116),Z3791⟩,⟨Z554,Z1693,Z2834,Z3941⟩,⟨Z942,(R Z2059 u100 100),(R Z3237 u61 61),Z4040⟩,⟨Z1275,Z2341,Z3563,Z4146⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1522,(R u116 Z2682 116),Z3866⟩,⟨(R u71 Z717 71),(R u36 Z1800 36),(R u116 Z2897 116),Z3966⟩,⟨(R u29 Z1013 29),Z2191,Z3321,(R Z4059 u56 56)⟩,⟨Z1328,Z2425,Z3613,(R (R Z4162 u56 56) u60 60)⟩⟩,⟨⟨Z421,Z1569,Z2750,Z3895⟩,⟨Z786,(R u6 Z1912 6),(R u121 Z2944 121),(R Z3993 u106 106)⟩,⟨(R u70 Z1091 70),(R Z2221 u123 123),Z3380,Z4092⟩,⟨(R Z1374 u123 123),Z2462,Z3689,(R Z1374 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1380,(R Z2482 u128 128),Z3712⟩,⟨(R Z469 u106 106),(R Z1584 u93 93),Z2759,Z3900⟩,⟨(R u65 Z824 65),(R u6 Z1925 6),(R u57 Z3013 57),Z4000⟩,⟨(R u70 Z1102 70),Z2227,Z3390,(R Z4098 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1411,(R u121 Z2532 121),Z3762⟩,⟨Z527,(R Z1635 u128 128),Z2790,Z3926⟩,⟨Z894,(R u71 Z2000 71),Z3194,Z4026⟩,⟨Z1212,(R u45 Z2281 45),Z3509,Z4127⟩⟩,⟨⟨(R u70 Z277 70),(R u29 Z1483 29),(R Z2615 u52 52),Z3817⟩,⟨Z574,(R (R Z1741 u100 100) u106 106),Z2840,Z3948⟩,⟨Z954,(R u57 (R u45 Z2076 45) 57),(R (R Z3260 u123 123) u128 128),(R Z4045 u60 60)⟩,⟨(R Z1293 u58 58),(R (R Z2380 u106 106) u109 109),Z3570,Z4151⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1529 u93 93),(R u116 (R Z2696 u100 100) 116),Z3876⟩,⟨(R u71 Z732 71),(R (R u36 Z1825 36) u52 52),(R u57 Z2921 57),(R Z3971 u56 56)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2200,Z3331,(R Z4066 u106 106)⟩,⟨Z1344,(R Z2432 u109 109),Z3645,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1387,(R Z2487 u128 128),Z3718⟩,⟨Z484,Z1607,Z2770,Z3907⟩,⟨Z845,(R u70 Z1941 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4007 u56 56)⟩,⟨(R u71 Z1150 71),(R u36 Z2234 36),Z3432,(R Z4113 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1417,(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨Z534,(R Z1639 u128 128),Z2794,(R Z3931 u56 56)⟩,⟨(R (R Z924 u17 17) u23 23),Z2005,(R (R Z3207 u122 122) u128 128),Z4030⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2329,Z3515,Z4131⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R u29 Z1490 29),(R u116 Z2626 116),Z3835⟩,⟨Z579,(R (R Z1772 u33 33) u39 39),Z2847,Z3954⟩,⟨(R Z977 u52 52),Z2124,Z3274,Z4050⟩,⟨Z1312,Z2388,Z3577,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1535 29),Z2706,Z3880⟩,⟨Z771,Z1879,(R u57 Z2928 57),Z3977⟩,⟨(R u6 Z1073 6),Z2207,Z3339,Z4071⟩,⟨Z1351,Z2450,Z3656,Z1351⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1402,(R u57 Z2499 57),Z3724⟩,⟨Z506,Z1613,Z2781,Z3913⟩,⟨Z863,(R u70 Z1950 70),(R (R Z3155 u93 93) u109 109),Z4015⟩,⟨(R u71 Z1156 71),Z2255,Z3437,(R Z4118 u106 106)⟩⟩,⟨⟨(R u36 Z161 36),Z1422,(R u116 Z2568 116),Z3786⟩,⟨Z551,(R u65 Z1684 65),Z2806,Z3937⟩,⟨Z933,Z2040,(R Z3232 u61 61),Z4035⟩,⟨(R u121 Z1258 121),(R u45 Z2335 45),Z3545,(R Z4143 u56 56)⟩⟩,⟨⟨(R u71 Z311 71),Z1518,(R u116 Z2674 116),Z3841⟩,⟨(R u70 Z676 70),(R Z1794 u100 100),(R u116 Z2886 116),Z3963⟩,⟨(R u116 Z987 116),(R Z2142 u58 58),Z3318,Z4056⟩,⟨(R Z1320 u122 122),Z2415,Z3589,(R Z4159 u60 60)⟩⟩,⟨⟨(R u65 Z408 65),Z1565,Z2747,Z3885⟩,⟨Z778,(R (R Z1904 u69 69) u109 109),(R u121 Z2941 121),Z3984⟩,⟨Z1079,(R Z2217 u123 123),Z3373,Z4075⟩,⟨(R Z1371 u123 123),Z2459,Z3665,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1406,(R u121 Z2523 121),Z3756⟩,⟨Z519,Z1618,Z2785,Z3920⟩,⟨Z880,(R u71 Z1993 71),(R (R Z3180 u58 58) u61 61),(R Z4021 u106 106)⟩,⟨Z1198,(R (R Z2271 u100 100) u106 106),Z3472,(R Z4122 u106 106)⟩⟩,⟨⟨(R u6 Z257 6),(R u29 (R u13 Z1445 13) 29),(R u116 Z2583 116),Z3792⟩,⟨Z557,(R u36 Z1704 36),Z2835,Z3943⟩,⟨Z947,(R Z2060 u100 100),Z3251,Z4041⟩,⟨Z1277,Z2346,Z3564,Z4147⟩⟩,⟨⟨Z315,Z1523,(R u116 Z2684 116),Z3868⟩,⟨(R u71 Z720 71),(R u36 Z1801 36),(R u116 Z2898 116),Z3967⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z2193,Z3322,(R Z4060 u60 60)⟩,⟨Z1332,Z2427,Z3615,(R Z4163 u56 56)⟩⟩,⟨⟨Z437,Z1570,Z2751,Z3896⟩,⟨Z787,(R u6 Z1915 6),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3994 u106 106)⟩,⟨(R u70 Z1093 70),(R Z2222 u123 123),Z3382,Z4094⟩,⟨Z1375,Z2468,Z3696,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1381,(R Z2484 u128 128),Z3713⟩,⟨(R Z472 u106 106),Z1587,Z2760,Z3901⟩,⟨(R u65 Z828 65),(R u70 Z1935 70),(R u57 Z3014 57),Z4001⟩,⟨(R u70 Z1103 70),(R u36 Z2228 36),Z3422,(R Z4099 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1413,Z2541,Z3763⟩,⟨Z529,(R Z1636 u128 128),Z2791,Z3927⟩,⟨Z897,(R u71 Z2002 71),Z3204,Z4027⟩,⟨Z1216,(R u45 (R u13 Z2283 13) 45),Z3510,(R Z4128 u56 56)⟩⟩,⟨⟨(R u70 Z278 70),(R u29 Z1485 29),(R Z2616 u52 52),Z3823⟩,⟨Z576,(R (R Z1743 u100 100) u106 106),Z2841,Z3949⟩,⟨(R Z973 u52 52),(R u121 Z2104 121),(R (R Z3262 u123 123) u128 128),Z4046⟩,⟨(R Z1294 u58 58),Z2382,Z3572,Z4152⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1530 u93 93),(R u116 (R Z2697 u100 100) 116),Z3877⟩,⟨Z739,Z1852,(R u57 Z2922 57),(R Z3973 u60 60)⟩,⟨(R (R Z1054 u69 69) u93 93),Z2201,Z3333,Z4067⟩,⟨Z1345,(R Z2434 u109 109),Z3652,Z1345⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1389,Z2488,Z3719⟩,⟨(R (R Z495 u9 9) u15 15),Z1609,Z2771,Z3908⟩,⟨Z856,(R u70 Z1944 70),(R u121 Z3132 121),(R Z4009 u60 60)⟩,⟨(R u71 Z1152 71),Z2236,Z3433,(R Z4115 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1419,(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨Z537,(R u65 Z1673 65),Z2796,(R Z3933 u60 60)⟩,⟨Z925,Z2011,(R (R Z3210 u122 122) u128 128),Z4031⟩,⟨(R u121 Z1246 121),(R u45 Z2330 45),Z3519,Z4140⟩⟩,⟨⟨(R u71 Z308 71),Z1492,(R u116 Z2627 116),Z3837⟩,⟨(R u70 Z670 70),Z1783,Z2849,(R Z3957 u106 106)⟩,⟨(R u116 Z981 116),(R Z2138 u58 58),Z3280,(R Z4052 u106 106)⟩,⟨(R Z1317 u122 122),(R u45 Z2394 45),Z3578,Z4156⟩⟩,⟨⟨(R u65 Z396 65),(R u29 Z1538 29),Z2707,Z3881⟩,⟨Z772,Z1890,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3979⟩,⟨(R u6 Z1074 6),Z2209,Z3341,Z4072⟩,⟨Z1354,Z2456,Z3658,Z1354⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1403,(R u121 Z2516 121),Z3733⟩,⟨Z507,Z1614,Z2782,(R Z3917 u106 106)⟩,⟨(R Z866 u17 17),(R u70 Z1951 70),Z3158,Z4016⟩,⟨Z1163,Z2256,Z3439,(R (R Z4119 u56 56) u106 106)⟩⟩,⟨⟨Z162,(R u29 (R u13 Z1431 13) 29),(R u116 Z2570 116),Z3787⟩,⟨Z552,(R u65 Z1685 65),Z2817,Z3939⟩,⟨Z935,Z2045,(R Z3233 u61 61),(R Z4037 u106 106)⟩,⟨(R Z1263 u93 93),(R u45 Z2337 45),Z3546,(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1519,(R u116 Z2675 116),Z3854⟩,⟨(R u70 Z677 70),(R Z1795 u100 100),(R u116 Z2891 116),Z3964⟩,⟨(R u116 Z992 116),(R Z2143 u58 58),Z3319,Z4057⟩,⟨(R Z1321 u122 122),Z2416,Z3591,Z4160⟩⟩,⟨⟨(R u65 Z409 65),Z1566,Z2748,Z3886⟩,⟨Z781,Z1905,(R u121 Z2942 121),Z3985⟩,⟨(R u70 Z1086 70),(R Z2219 u123 123),Z3375,Z4076⟩,⟨(R Z1372 u123 123),Z2460,Z3666,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1407,(R u121 Z2525 121),Z3758⟩,⟨Z521,Z1619,Z2786,Z3923⟩,⟨Z886,(R u71 Z1994 71),(R (R Z3181 u58 58) u61 61),Z4022⟩,⟨Z1204,(R (R Z2273 u100 100) u106 106),Z3491,Z4124⟩⟩,⟨⟨(R u6 Z259 6),(R (R u29 Z1450 29) u61 61),(R Z2592 u122 122),Z3803⟩,⟨Z559,(R u36 Z1705 36),Z2836,Z3945⟩,⟨Z949,Z2064,Z3253,Z4042⟩,⟨Z1290,Z2369,Z3566,Z4148⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1525,(R u116 Z2686 116),Z3873⟩,⟨(R u71 Z721 71),(R u36 Z1803 36),(R u116 Z2904 116),Z3968⟩,⟨Z1031,Z2194,Z3323,Z4061⟩,⟨Z1336,(R Z2429 u109 109),Z3616,(R Z4164 u56 56)⟩⟩,⟨⟨Z450,Z1578,Z2752,Z3897⟩,⟨Z789,(R u6 Z1918 6),(R u57 Z3010 57),Z3995⟩,⟨(R u70 Z1095 70),Z2223,Z3384,Z4095⟩,⟨Z1376,Z2470,Z3707,Z1376⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
