import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 12886425658) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 6644342821)) (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 7315529805) (lf 8389501005)) (node (node (lf 10671546515) (lf 13422362629) (lf 10671546515) (lf 10671546515)) (lf 11363446580124630417428) (lf 6107586579) (lf 811091)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 123709890977949) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 10920724715757726105608) (lf 16107700336) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 1450129) (lf 3375473) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 5436465227) (lf 7584211051)) (node (node (lf 87971199107208) (lf 16912449541) (lf 87971199107208) (lf 87971199107208)) (lf 11437233557518980268054) (lf 14295793812) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 100065759117336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405495) (lf 6510338139) (lf 3211543))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 16644735060) (lf 32438613270563) (lf 32438613270563)) (lf 1477224663142137864) (lf 1117024664621465800)) (node (node (lf 29139004465171) (lf 3375485) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849709) (lf 16040714443) (lf 132507192058063)) (node (node (lf 2214830101) (lf 13422878792) (lf 2214830101) (lf 2214830101)) (lf 34638710399019) (lf 12765570287955625001034) (lf 210014103650366)) (node (node (lf 2751766563) (lf 109962437656616) (lf 2751766563) (lf 2751766563)) (lf 141300197728417) (lf 53332690051153) (lf 3227941))) (node (node (node (lf 1286289) (lf 3490139) (lf 1286289) (lf 1286289)) (node (lf 1053944579064422562) (lf 138553901154406) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979607107) (lf 15906726059)) (node (node (lf 117110136316053) (lf 1089543) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 132505178595533) (lf 1657386792527724592)) (node (node (lf 2214846487) (lf 10200743953) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 68725718605909) (lf 3162371)) (node (node (lf 30239321546787) (lf 126455917625396) (lf 30239321546787) (lf 30239321546787)) (lf 97322144410151951708749891) (lf 1153045214564942032) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 123157785346106) (lf 127005875364007) (lf 127005875364007)) (lf 117111747322053) (lf 195719646969892)) (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 14027432139) (lf 132507057873069)) (node (node (lf 1253401) (lf 14630469637) (lf 1253401) (lf 1253401)) (lf 12617949348) (lf 51132995624981) (lf 17181909224)) (node (node (lf 53328528793629) (lf 15435874321) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401697964) (lf 123709890928845) (lf 3326221))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 119860189937736) (lf 128104447402149) (lf 128104447402149)) (lf 13893165251) (lf 127558852591782)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 5302214727) (lf 7584211023)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 12752183446) (lf 1818822) (lf 1711436585126035516)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 106115691372703) (lf 6376087631) (lf 3490073))) (node (node (node (lf 79791760605864921497911300) (lf 3227987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 128657491050586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035269) (lf 1117024664621220008)) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 8781650092566125297862) (lf 1080995317913796814)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 34638576115755) (lf 122610379350219) (lf 141304224751809)) (node (node (lf 3557105701) (lf 126455112319016) (lf 3557105701) (lf 3557105701)) (lf 9445602264933595480224) (lf 1585320401457348640) (lf 3408169))) (node (node (node (lf 1679493) (lf 3342685) (lf 1679493) (lf 1679493)) (node (lf 4094009387) (lf 16644964464) (lf 4094009387) (lf 4094009387)) (lf 129206509478091) (lf 68727060930667)) (node (node (lf 7822230220957683957892) (lf 10200743941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 123709085556937) (lf 132507192074449)) (node (node (lf 4228112411) (lf 12080021521) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 53332555767885) (lf 3227907)) (node (node (lf 56628540153895) (lf 138550545711156) (lf 56628540153895) (lf 56628540153895)) (lf 111063963566275) (lf 1153045214564843680) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 16644522042) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 954875284611965060) (lf 1612349146651181126)) (node (node (lf 1695919) (lf 3359083) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 14027432133) (lf 139104396091565)) (node (node (lf 10330428896601853558792) (lf 15435874309) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366241058964) (lf 1531274456545771540) (lf 17181909224)) (node (node (lf 10625756950164884652048) (lf 16107044881) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3260687))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 128104984289417) (lf 131954818023496) (lf 128104984289417) (lf 128104984289417)) (lf 1646665) (lf 132506789404841)) (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 7449731143) (lf 7449960527)) (node (node (lf 120409073901723) (lf 12080021511) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 14899789974) (lf 16980484317)) (node (node (lf 6644129827) (lf 128653061865496) (lf 6644129827) (lf 6644129827)) (lf 864796144299327646) (lf 123710025195727) (lf 3277083))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204361732267) (lf 126458870415456) (lf 129204361732267) (lf 129204361732267)) (lf 936859236700815496) (lf 59930565173291)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 62128917192783) (lf 1076488969238724782)) (node (node (lf 10805813397) (lf 15704342535) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 14967070875) (lf 141303956250849)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 123710025212113) (lf 3522857))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 10256524826167014998022) (lf 12080021509) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834789) (lf 8265082710607389065360) (lf 132507057660081)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 68725987057693) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4899512387) (lf 811075) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3424579) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 14631305306) (lf 31339370061863) (lf 31339370061863)) (lf 56630151028807) (lf 13208364209366475784230)) (node (node (lf 401425) (lf 3506539) (lf 401425) (lf 401425)) (lf 7449468971) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 84122774184073) (lf 16107044869) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680295) (lf 121510330671253) (lf 1925339)) (node (node (lf 106113677893785) (lf 16912449553) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 9298167940976811278492) (lf 3195157))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 123159530176596) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12101424440460528091144) (lf 136905372803273)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 1405154423445291032) (lf 51133398278171) (lf 7449862207)) (node (node (lf 11476983971) (lf 98967321215016) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 14967070927) (lf 3277089))) (node (node (node (lf 368669) (lf 3539285) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 138553498501216) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 13355938164705535475786)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 62128917192777) (lf 1657386792662171696)) (node (node (lf 14832345237) (lf 2031623) (lf 14832345237) (lf 14832345237)) (lf 11584834533905444192282) (lf 53332555817037) (lf 1157563659344281824)) (node (node (lf 810740302977712260) (lf 109963242962996) (lf 810740302977712260) (lf 810740302977712260)) (lf 5033746499) (lf 123710025113761) (lf 3260715))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 11879686315) (lf 6241755211) (lf 7584194637)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286613) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3383707)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 46734412161093) (lf 6913024035) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 100617059360931) (lf 109963645616186) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342723) (lf 7315431461)) (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 6241755205) (lf 8389500973)) (node (node (lf 12282159251) (lf 13422862408) (lf 12282159251) (lf 12282159251)) (lf 11363464594523139899412) (lf 12470404363979179180050) (lf 811059)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 121510733455565) (lf 3244301))) (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (node (lf 10920724719606218145800) (lf 2031808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13893181639) (lf 130857454854342)) (node (node (lf 1712273) (lf 3408241) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 5436465223) (lf 7584211047)) (node (node (lf 87971199090824) (lf 16912523388) (lf 87971199090824) (lf 87971199090824)) (lf 11437260579116744491030) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 8265006124671624773776) (lf 102264782405656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 114912455614661) (lf 1117024664621465768)) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 14966972615) (lf 132507192058031)) (node (node (lf 4093911069) (lf 14227767303) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 12765570287955625000986) (lf 210014103650366)) (node (node (lf 3557072931) (lf 116559507521576) (lf 3557072931) (lf 3557072931)) (lf 869299194305052832) (lf 53332690051105) (lf 3211559))) (node (node (node (lf 1417361) (lf 3539291) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 117110136348821) (lf 139269) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 123709085573321) (lf 141303419363565)) (node (node (lf 4228128799) (lf 10201735192) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 51133398294557) (lf 3187075)) (node (node (lf 56627600613411) (lf 128654940913716) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 1013431976714698912) (lf 3309873)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 126456320278586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 918844288368394372) (lf 1603340847549022244)) (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 13758980293) (lf 139104127639757)) (node (node (lf 31338296188951) (lf 14630821978) (lf 31338296188951) (lf 31338296188951)) (lf 12617949332) (lf 46734814781461) (lf 17181909224)) (node (node (lf 53328528793625) (lf 15436226662) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401697948) (lf 139103322218709) (lf 3162383))) (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 123158724870216) (lf 128104447402121) (lf 128104447402121)) (lf 15503777987) (lf 130857387475110)) (node (node (lf 1812127763) (lf 3506545) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 6375989323) (lf 7584210991)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 12282282134) (lf 1818774) (lf 17249050861)) (node (node (lf 3422855203) (lf 119856968712216) (lf 3422855203) (lf 3422855203)) (lf 105015911309487) (lf 6376087583) (lf 3522841))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 131956025983066) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595131529) (lf 1925227)) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 1712209) (lf 1080995317913796782)) (node (node (lf 6241624093) (lf 15033171975) (lf 6241624093) (lf 6241624093)) (lf 34638576115739) (lf 14967087323) (lf 141304224686305)) (node (node (lf 3557138469) (lf 128654135607336) (lf 3557138469) (lf 3557138469)) (lf 1153027620231053472) (lf 12986944728738600452128) (lf 3424553))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 120410282221763) (lf 62129722712141)) (node (node (lf 1237015) (lf 10201636888) (lf 1237015) (lf 1237015)) (lf 33538930286643) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 6375596059) (lf 12080783412) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 68725987057749) (lf 3326211)) (node (node (lf 56628003266595) (lf 102266795671606) (lf 56628003266595) (lf 56628003266595)) (lf 1613893) (lf 1153045214430625952) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 1612349146651181094)) (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 14832771277) (lf 1135039063399416012)) (node (node (lf 10330428900450345598984) (lf 15436128358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1499191) (lf 1531270608053633044) (lf 2072811)) (node (node (lf 106113677910169) (lf 16107315312) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 16644636744) (lf 792726454291169416) (lf 792726454291169416)) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 82814444134824463330082835) (lf 3473779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 7449862223) (lf 7449960495)) (node (node (lf 837756402579759250) (lf 12080701492) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813337) (lf 1794139) (lf 16980353213)) (node (node (lf 87650737709102135901454371) (lf 131951596797976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864796144299262110) (lf 123710025195679) (lf 3178785))) (node (node (node (lf 237585) (lf 3424597) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 128657893703776) (lf 102815948431523) (lf 102815948431523)) (lf 1044945627757707400) (lf 59930564976683)) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 53331750395977) (lf 1974385)) (node (node (lf 12684894365) (lf 15704580202) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 141303956250817)) (node (node (lf 99517413499043) (lf 100067638165556) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (lf 4094009381) (lf 1679437) (lf 68726792478797)) (node (node (lf 10256632912558071889926) (lf 12080685108) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 33538661834773) (lf 8855378520966094717072) (lf 141303419314353)) (node (node (lf 10805829787) (lf 12483436602) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 68725718556749) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412128323) (lf 811043) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 15033958496) (lf 31339370061861) (lf 31339370061861)) (lf 12027628456416746422278) (lf 131407277777095)) (node (node (lf 663569) (lf 3162479) (lf 663569) (lf 663569)) (lf 4228243495) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 88520954912905) (lf 16107217008) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 14765695172) (lf 1925307)) (node (node (lf 123708011454621) (lf 16912621692) (lf 123708011454621) (lf 123708011454621)) (lf 4228309039) (lf 9298154428528259072156) (lf 3227925))) (node (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 126458065109076) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12101424440460528091144) (lf 136905372803241)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 16040730831) (lf 132507192090855)) (node (node (lf 1946378261) (lf 1572871) (lf 1946378261) (lf 1946378261)) (lf 1405154423445192728) (lf 52232909905995) (lf 25636487262)) (node (node (lf 93469629776035) (lf 100066832859176) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744801) (lf 14967070879) (lf 3359011))) (node (node (node (lf 630813) (lf 3359067) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 128658296356966) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829040083011) (lf 13355938164705535475754)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 14832607389) (lf 2031751) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 68725987057755) (lf 1157563659344281792)) (node (node (lf 810742502000967812) (lf 116560312827956) (lf 810742502000967812) (lf 810742502000967812)) (lf 5570617411) (lf 141302345490593) (lf 3309867))) (node (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (lf 11611234469) (lf 7315497035) (lf 7584194605)) (node (node (lf 10671562903) (lf 12483338298) (lf 10671562903) (lf 10671562903)) (lf 31339638464533) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 123709890978005) (lf 3211529)) (node (node (lf 127004935774371) (lf 131953610063926) (lf 127004935774371) (lf 127004935774371)) (lf 5167980613) (lf 7181459523) (lf 3178809))))) (node (node (node (node (node (lf 548871) (lf 3440955) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 195720318304324)) (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 7315497029) (lf 139104396091627)) (node (node (lf 12282224791) (lf 14227767301) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608667668) (lf 1744981) (lf 679987)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 139103053766869) (lf 3260685))) (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (node (lf 10920724719606218129416) (lf 16913006716) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007486189767) (lf 130857454854310)) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 6376005711) (lf 62129856897103)) (node (node (lf 1269787) (lf 139271) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 1335331) (lf 12886147096) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 6510338127) (lf 3408153))) (node (node (node (lf 79790579942186610048679940) (lf 3244369) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 1080992019110232232)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 16040714439) (lf 131407411994831)) (node (node (lf 6241394717) (lf 14228185172) (lf 6241394717) (lf 6241394717)) (lf 33539064487979) (lf 12765570287955624935450) (lf 141304224751857)) (node (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620231151792) (lf 53332555735073) (lf 3227943))) (node (node (node (lf 1679505) (lf 3195229) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 16644915306) (lf 3288703019) (lf 3288703019)) (lf 12175328513094859710530) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 1187845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 132505178595529) (lf 132507192107217)) (node (node (lf 6375612447) (lf 11274616849) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 68725718605901) (lf 3195139)) (node (node (lf 30239724216359) (lf 131953475846196) (lf 30239724216359) (lf 30239724216359)) (lf 13624713411) (lf 1153045214564941984) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 128655343566906) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 954873085387358340) (lf 195720318058532)) (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 14832738507) (lf 139104127639725)) (node (node (lf 31338296188949) (lf 15033171973) (lf 31338296188949) (lf 31338296188949)) (lf 12148048020) (lf 51132995510293) (lf 2097401)) (node (node (lf 53328528777241) (lf 15704342545) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 15503843527) (lf 136905372803303)) (node (node (lf 5570224147) (lf 3359091) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 7449731147) (lf 7449960551)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 1622166) (lf 17249050845)) (node (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 12913153249393756454942) (lf 3195163))) (node (node (node (lf 6198790635083801870468) (lf 3342675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380318609451) (lf 16644784218) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 128107132035209) (lf 61030211084363)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 53331750412361) (lf 1080995317913600174)) (node (node (lf 10805813403) (lf 15435874311) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 14832853195) (lf 141304224686273)) (node (node (lf 88253503491431971867082756) (lf 131952670539816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1153027620096835744) (lf 1585320401457250336) (lf 3457321))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 16913465468) (lf 3288703013) (lf 3288703013)) (lf 129206509461699) (lf 8389501035)) (node (node (lf 30238247673875) (lf 11274616837) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 4228112407) (lf 12214255633) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 53332555767837) (lf 3350935)) (node (node (lf 56628540137507) (lf 12886392886) (lf 56628540137507) (lf 56628540137507)) (lf 42336097181763) (lf 843875) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 13423345736) (lf 26940786663461) (lf 26940786663461)) (lf 43435608825923) (lf 1612345298024710182)) (node (node (lf 139273) (lf 3441003) (lf 139273) (lf 139273)) (lf 3154468903) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 10330428900450345582600) (lf 15704342533) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 34638441930791) (lf 12544200348022960848916) (lf 2072795)) (node (node (lf 123705863954585) (lf 2031633) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 139103053717661) (lf 3326223))) (node (node (node (lf 188423) (lf 3539273) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 138551887888456) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 14027448523) (lf 7449927759)) (node (node (lf 981871590655615122) (lf 12214255623) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772715033) (lf 52233044189211) (lf 141304224522429)) (node (node (lf 11208532131) (lf 16644243480) (lf 11208532131) (lf 11208532131)) (lf 860289795624386718) (lf 15101321423) (lf 3211553))) (node (node (node (lf 368657) (lf 3473749) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 131956428636256) (lf 129204227498147) (lf 129204227498147)) (lf 1044949476249747592) (lf 61030076801099)) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827363070096) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 14832378013) (lf 16107044871) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 1810525) (lf 141303956119745)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 385041) (lf 3473761) (lf 385041) (lf 385041)) (lf 7315234853) (lf 5436448843) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 12214255621) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 1572881) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 68725718556701) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 123157516910646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5167947843) (lf 7181492323) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 15436611686) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12027736546106338197510) (lf 131407277777063)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 87971199107220) (lf 2031621) (lf 87971199107220) (lf 87971199107220)) (lf 11437260579666835947558) (lf 120960574849172) (lf 1794235)) (node (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (lf 4228309023) (lf 1826911) (lf 3277077))) (node (node (node (lf 1237127) (lf 3293515) (lf 1237127) (lf 1237127)) (node (lf 1044931881915941000) (lf 128657088397396) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1477220814650114056) (lf 132506789159081)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914795126800) (lf 13893198023) (lf 132507192090831)) (node (node (lf 4093878299) (lf 1572999) (lf 4093878299) (lf 4093878299)) (lf 1405154423310975000) (lf 52232909905947) (lf 25636487230)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 106115557105825) (lf 1008928926708908190) (lf 3424547))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 131956831289446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979623499) (lf 13355929156955920744490)) (node (node (lf 99516339658901) (lf 57349) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 101553901283135817486237712) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 16912449543) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 53332555816989) (lf 1157563659344150720)) (node (node (lf 810742502202318980) (lf 119858847760436) (lf 810742502202318980) (lf 810742502202318980)) (lf 5570650179) (lf 123709890896033) (lf 3178801))) (node (node (node (lf 647215) (lf 3391845) (lf 647215) (lf 647215)) (lf 11879686309) (lf 5436448837) (lf 68727060930637)) (node (node (lf 12282175639) (lf 1572869) (lf 12282175639) (lf 12282175639)) (lf 11363464596172608782372) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 123709890977997) (lf 3227913)) (node (node (lf 100617059377319) (lf 16644489270) (lf 100617059377319) (lf 100617059377319)) (lf 5704851525) (lf 7315677253) (lf 3211577))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 119859250413626) (lf 127005875298467) (lf 127005875298467)) (lf 117111747289283) (lf 195720318304292)) (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 7315628109) (lf 132507057873101)) (node (node (lf 6715326495144419672198) (lf 14228168788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 51132995625029) (lf 203416228479026)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 121510733455517) (lf 3293453))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 116561655005256) (lf 97318121824421) (lf 97318121824421)) (lf 15503794375) (lf 1071984270166769830)) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 7449747535) (lf 62129856897071)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 12752183462) (lf 14966907031) (lf 208915598639164)) (node (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (lf 106115691372719) (lf 6510338079) (lf 3424537))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 126458467762266) (lf 58827831861283) (lf 58827831861283)) (lf 128106595147913) (lf 1117020816129196200)) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 16040845519) (lf 131407411994799)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 12765570287405265141786) (lf 141304224751841)) (node (node (lf 3020234789) (lf 123156577386536) (lf 3020234789) (lf 3020234789)) (lf 1153027620231151776) (lf 1585320401457348688) (lf 3375401))) (node (node (node (lf 1417349) (lf 3277149) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 138554169589866) (lf 3020251173) (lf 3020251173)) (lf 113813212455107) (lf 7584194667)) (node (node (lf 7822122132367603810436) (lf 1089553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 2080595991) (lf 11275477032) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 68725718605853) (lf 3219847)) (node (node (lf 56628003282983) (lf 16644472884) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 9445746397716005126304) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 131953878499386) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 954875284410613892) (lf 1892455)) (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 15906480331) (lf 139104396091597)) (node (node (lf 10330428900450345598996) (lf 15033475168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366241058964) (lf 1531274456545771588) (lf 2040040)) (node (node (lf 10625473221738958618640) (lf 15704662122) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 128656283091016) (lf 128104447385737) (lf 128104447385737)) (lf 8486430125394151096454) (lf 132506789404873)) (node (node (lf 3422773267) (lf 3391859) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 6375989319) (lf 61030076833871)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 14899789974) (lf 17249050813)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 864796144299327662) (lf 15101321435) (lf 3244315))) (node (node (node (lf 7379382255801213173892) (lf 3375445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664867) (lf 138553095848026) (lf 96218878664867) (lf 96218878664867)) (lf 1044949476249747652) (lf 61030211084331)) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 62127843434569) (lf 1080995317645164718)) (node (node (lf 10537361557) (lf 15436144742) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 14967070923) (lf 141304224555201)) (node (node (lf 95119098552483) (lf 16644374568) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 1585320401323032608) (lf 3506473))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 30238650343447) (lf 11275378728) (lf 30238650343447) (lf 30238650343447)) (lf 31339638579221) (lf 132506252353737) (lf 141303419347153)) (node (node (lf 6375596055) (lf 12215001142) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 68725987057741) (lf 3416479)) (node (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (lf 46734143692867) (lf 876643) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 14228652116) (lf 31338833174565) (lf 31338833174565)) (lf 56629748359235) (lf 1612349146650951718)) (node (node (lf 270353) (lf 3457387) (lf 270353) (lf 270353)) (lf 4228243499) (lf 14832738501) (lf 1080994218401956012)) (node (node (lf 88520954929301) (lf 15704563818) (lf 88520954929301) (lf 88520954929301)) (lf 34638441930775) (lf 1531274456545656852) (lf 2072763)) (node (node (lf 123708011454623) (lf 2031761) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 8265136760400524181660) (lf 3473683))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (node (lf 8560081976655523119240) (lf 119860995244116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154308) (lf 128108608430249)) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 14027448519) (lf 7449927727)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 51133398278219) (lf 1153060608667254972)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 15101321375) (lf 3244321))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 16644833376) (lf 102816082649251) (lf 102816082649251)) (lf 1044949476249731208) (lf 61030076801067)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 12684861589) (lf 16107233392) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 53332555817045) (lf 141303419248833)) (node (node (lf 774711505958748292) (lf 12886376500) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644342851) (lf 141302345490641) (lf 3244331))) (node (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (lf 7315365933) (lf 5167996997) (lf 8389533805)) (node (node (lf 10268893331) (lf 12214902838) (lf 10268893331) (lf 10268893331)) (lf 33538930286629) (lf 8855446076609772716176) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 1573009) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3547567)) (node (node (lf 96218610196643) (lf 126456051843126) (lf 96218610196643) (lf 96218610196643)) (lf 5704818755) (lf 6913024067) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 15705047146) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13490512067) (lf 128108608413863)) (node (node (lf 1319057) (lf 3309935) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 1695823) (lf 62129856929895)) (node (node (lf 84122707067016) (lf 2031749) (lf 84122707067016) (lf 84122707067016)) (lf 11437260579666835947542) (lf 14765695124) (lf 138554170359994)) (node (node (lf 7084274890716363292816) (lf 98966247473176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11732412989545260630046) (lf 53332690034767) (lf 3162391))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 1477224663142154248) (lf 136904835670185)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914660876304) (lf 14966972619) (lf 132507192090799)) (node (node (lf 6241361947) (lf 13422362631) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 50033349713947) (lf 25636356158)) (node (node (lf 29139809902627) (lf 12886278184) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728433) (lf 1843297) (lf 3457315))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944578930204834) (lf 16644882534) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979639883) (lf 13355938164155175485482)) (node (node (lf 117108525703317) (lf 1105925) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 101553901350691461298487312) (lf 1657386792661942320)) (node (node (lf 2214846491) (lf 16912539772) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 51133398294605) (lf 1157563658807279808)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 141302345474209) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 6241787981) (lf 68727060930605)) (node (node (lf 100615985488019) (lf 1572997) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782356) (lf 6107586627) (lf 9445818463007429755056)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 139103322218715) (lf 3178765)) (node (node (lf 127005338443943) (lf 138550679928886) (lf 127005338443943) (lf 127005338443943)) (lf 5704884293) (lf 7315677221) (lf 3277113))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b2537c0e10a41 0x1dc44634a7181fa 0x1fa53ac72314e7 0x22fc3c64a778f1a) (w 0x29e6005807f0eca 0x28aa53dc1ed03de 0x109c2944a7d87fa 0x2a061ca873c94ff)) (q (w 0x1a2e346868b00e1 0x1dfa3f8c8d10fe1 0x2a0e02f8761117a 0x1d840054a858016) (w 0x2a1e3b180c50ec3 0x1e02544c69f0c25 0x2a3602f8a8b8ece 0x72c5414a8f8f1a))) (q (q (w 0x1de44274a838016 0x1dbc3f382fe9523 0x29f653e8a389527 0x220254ac1e90639) (w 0x2a663028a978ee6 0x223254dc0bb0a21 0x2a7e3fb8a9d9152 0x197a550c31d0c26)) (q (w 0xac40494aa38bde 0x22464688890954b 0x2a9e2f7866d0cb1 0x2aa62f786670cb5) (w 0x206a552c4c51549 0x922555c837117a 0x17c40054aad851a 0x1c1a3b3c7670eca)))) (q (q (q (w 0xdec0384aaf89f2 0x2ace2f686069563 0x221a55ac3fd0c11 0x18543f28ab791a2) (w 0xb5c19881e90602 0xb641b182fc9573 0x1f6644e87d89577 0x2af621386330c51)) (q (w 0x2afe31687510e11 0x1cfa560c37f0799 0x20ac561c779119e 0x2b1e27c8512958b) (w 0x18a2413c8b9104d 0x1d4c3854ac9884e 0x2b3645d88d49597 0x1f3c419c7751065))) (q (q (w 0x2b46213852c959f 0x2b4e01380250601 0xcb41d483a70125 0x200256ac8e511be) (w 0x2b5e1a888018ef2 0x1f1256cc7490e15 0x17b430447c59172 0x2b7620c861095b7)) (q (w 0x233a56fc55b0e4d 0x2a5c3f54ae191a2 0x2b96462885095c7 0x215c573c8790fd9) (w 0x2152575c30115d3 0x144c576c8811152 0x1c32578c60915df 0x1dd442b4af38e92))))) (q (q (q (q (w 0x2bd61c080708eeb 0x1fba57bc2cf0475 0x1a7431247ef8eee 0x2bee16783cc95f3) (w 0x222257ec2010655 0x21f43098aff8ede 0x2c0e3f887e49603 0x2b1e0148025158d)) (q (w 0x6d418483b90e19 0xcac19482ad041a 0x1d543844b0591be 0x2c2646288c2960f) (w 0x2c2e3d688bf0f41 0x1cea586c1b704b9 0x2c3e3f28779119e 0x145a588c6350e15))) (q (q (w 0x8844764b138ad6 0x2c5e203851a962b 0x1c1c3f288d11159 0x1f363b987cc9633) (w 0x233c3bc88a10db1 0x2c7616783ca9637 0xfa258fc37f078d 0x2b3c220446788ce)) (q (w 0x1eb645f87ac959f 0x2c8603f812f0f1a 0x2c8e39f84b30e79 0x23b2592c63f0e1d) (w 0x2af4488863f03d2 0x102428d4abd83be 0xc743818618964f 0x2ca6213852e8c33)))) (q (q (q (w 0x1cf2595c6390e11 0x21e43d44b2d959a 0x2af655e870e8f53 0x21f2597c69100e1) (w 0x16bc295487d918a 0x2cce46287e69663 0x9c011863f1629 0x2cd6253873a962b)) (q (w 0x2cde2d486b10e85 0x233a59cc62d0e11 0x1dc44394a919522 0x136442985cf1677) (w 0xab40494b3d8a2e 0x2d0659987a4967f 0x940118115060a 0x2b844374b43804e))) (q (q (w 0x188a5a3c73b168b 0x8043124b49884e 0x2d361d083289697 0x2d3e2f686a30c25) (w 0x18425a8c5ed0c29 0x2d563518b538bda 0x1fa25abca7310a5 0x1a3c5974b5994e6)) (q (w 0xa40138ada965f 0x2d762d2874096b7 0x1c9a5afcaef1569 0xab41d94b6196b2) (w 0x2b8443d4b638306 0x1f2e45d87ca96cb 0x18625b3c6b50e75 0x18662968413157a)))))) (q (q (q (q (q (w 0x2b5438781df1629 0x23d455e8616962b 0x1dc43e3888b162a 0x1cec46788d50ef2) (w 0x1ddc3e84abd8d46 0x240426c84408eef 0x2c5430c88f48fa3 0x1dc43e387f51116)) (q (w 0x1cfc46788d50ef2 0x130c21389110d46 0x1866295852d0b3a 0x231c3e3c6770e45) (w 0x15ac28b88530ee2 0x2b1421c4b15920a 0x14ac296859d0826 0x240426c80290046))) (q (q (w 0x1d4c48689190c32 0x186607588fd0eaa 0x16742138abd1221 0x14ac29684c30826) (w 0xe5438e88f8957b 0x23d41048ad4958b 0x16ec2178093158a 0x156c28d890907c6)) (q (w 0x1dc443985c70aaa 0x240426c8439105e 0x167420984c3157a 0xa4011852b0a5a) (w 0x1d5448688e511be 0x1d4c48c87491242 0x24344908919162a 0x23f43aa87490ea6)))) (q (q (q (w 0x18640758029004a 0x18661f1842e8873 0x1c322e2c5c50881 0xb5c47844398872) (w 0x23d458288f0957b 0x18fc4768335066e 0x2cec4174ac58c66 0x136421e85cd15ab)) (q (w 0x1c3c2098ac51202 0x8c295852d0b3a 0x243448c88fd0052 0x2b1647e87550ea6) (w 0x214642888c510e1 0x248448c856b1679 0xa401287490ea6 0x2c565ad8910960b))) (q (q (w 0x10e40858ac50e19 0xd8c1a94ac581d6 0x1fc3b687949677 0xc223cac86d0edb) (w 0x94589486d86de 0x129459a4b138052 0x2b16562891c966b 0x203259ec6770e49)) (q (w 0x2274409480d917e 0xe7e03f839f0f22 0x220439e877311ad 0x24445ad88138d46) (w 0x2adc43d4b698c6a 0x1a8c5808b5a96d7 0x2da4488831b0bda 0x2a4439d4b018c6a))))) (q (q (q (q (w 0x38458289049523 0x144090811f030e 0x23143e44b059202 0x10e621c891c96d3) (w 0x244258ac6331629 0x2c143198b151026 0x237c01083171602 0x2b1447480eb11ca)) (q (w 0x1d4c48c8755121a 0x1e7c45e87fa9027 0x23f440980f30672 0x1c3c562800111ba) (w 0x648e843911e2 0x1c8c079cae11181 0xcc458088ec8673 0x220458a87d08f3f))) (q (q (w 0x1fac3b78773105a 0xb641b183030fce 0x1e7c47a8b4d11f2 0x1d4c48689211232) (w 0x1c3c47e87550e92 0xa401380250046 0x10e448e800101d6 0x1de446787428003)) (q (w 0x2474000870c8873 0x1dcc44086088003 0xf04185477390aa 0x1f460ef862a8f3f) (w 0x188a409c3930e7d 0x108c29748818d82 0x20c246fc5b511bb 0x6d418448319152)))) (q (q (q (w 0x2c060fb823891cb 0x1782582c2cf0789 0x2da43f34b158b6a 0x2da63808ab48fcf) (w 0xc2a5b6c4250c45 0x6740904b6f86fe 0x5d40bf83c896e3 0x2dd62d08a4c96e7)) (q (w 0x10c08a4b778e2a 0x17a44c34b79866e 0x103a5bdc09f0146 0x164434c4b7d892e) (w 0x22025bfc49b00e2 0x16442f24881885a 0x8143124b818336 0xe0c57a4b838d86))) (q (q (w 0x2e16100823a95eb 0x2e1e181835d0799 0x17bc52f86bb14c9 0x6d41864b898bda) (w 0xe2c03583889717 0xf94245840e8713 0x20de45e88368717 0x2a125c6cae30c0d)) (q (w 0x49c095846108ba 0x90c12385430a82 0x1e4c435889e971f 0x143a44fc07f0d72) (w 0x2e4e3028b9195da 0x29d443f4b9587fa 0xff45ccc605172f 0x2e7606582fe9737))))))) (q (q (q (q (q (q (w 0x2e7e46587750a21 0x1d825d0c66d0e45 0x2bbc30247618ec6 0x2e8e1fe86048ec7) (w 0x17a5d2c0cb0a21 0x18dc311477f8efe 0x2ea63568612974f 0x1bea5d5c0c705fd)) (q (w 0x11ec2314bad8da2 0x8ca5d7c65f0cb6 0x2a3c03f4bb183be 0x136435086d6951f) (w 0x1d9645f87649767 0x17bc5dac6670c09 0x2ee634e8622976f 0x2cb618e8b2d0fe9))) (q (q (w 0x1c945ddc35d0611 0x2efe3368724977b 0x1c2a5e0c0bb0619 0x13f45424bc38e8a) (w 0x7a430a4bc589f6 0x2f263a58736978f 0x1ca25e5c56b0e45 0xfec3024bcd8cda)) (q (w 0xc3e070830e979f 0x1b5a5e8c4d90dc1 0x29cc43f4bd389b2 0x2f5610a86d894e7) (w 0x1cf25ebc2df063d 0x29cc5df4bd98726 0x1dc443f860697b7 0x2f7e356861097bb)))) (q (q (q (w 0x1de45f0c87b0c0d 0xff45774be3919e 0x17bc3034be59746 0x1a845f1873a97cf) (w 0x2fae103862897d3 0x2fa25f6c2070c55 0x1cea5f4c5ef0cce 0x2c0c18f4bef8d42)) (q (w 0x2fc61fe850e9607 0x2b6a5f9c1c90601 0x2fde1f58bf58392 0x1c1a5fcc35d0e4d) (w 0x184a456c779115a 0x2b025fdc5ed03da 0x482560c0a1013e 0x2ec28a4bfd81fa))) (q (q (w 0x27c04e8bfc97ff 0xbf45718ab49803 0x22ec4454c038392 0x1fd2603c8d5180b) (w 0x302646a87f59176 0x1c1c3098aff115d 0x13642e34aff83d2 0x30360f486129817)) (q (w 0x1152607c0cb0601 0x274608c4270c66 0x235439d4c138146 0x1cea60ac88b0ee2) (w 0x7245594c178d46 0x2ec1f585209833 0x1a7c2fa86109837 0x307e5848870983b))))) (q (q (q (q (w 0x16f2610c5c90e4e 0x20438685d30a96 0x3cc39d4c23810a 0x1c9a613c723184b) (w 0x308c4cb4c2981e6 0x30ae07081229847 0x233c616c8d11141 0x1cec618c6d7185f)) (q (w 0x262c2f68bc69867 0x264c31d862d12ce 0x230444587230cee 0x233c46a87790ee2) (w 0x1dbc46187228ee3 0x1de446087228edf 0xd8c3934779910e 0x2d865b082fc919f))) (q (q (w 0x2f1e04f809d1855 0x41a61ac6690e45 0x20449380e101b6 0x21de43c8876924f) (w 0x1bea5a2cb450b91 0x1ee40c74c378d3a 0x30e603f8791113a 0x2236454888d0c21)) (q (w 0x2f9a3c7c78f00fd 0x2b9c17f4c3b8cce 0x22a44534ae790ae 0x30fe46b86df187b) (w 0x31063508c3117dd 0x1892621c393064d 0x1d544bb4c4583f6 0x263a624c997188f)))) (q (q (q (w 0x199433686f90d76 0x17a2625c0a30142 0x18403285991892 0x313661180a3013e) (w 0x313e5aa8c070e7d 0x22c2628c72d1899 0x1a8c383873b159a 0x2ce45d64acd8bda)) (q (w 0x28c0508083010a 0x314e2098528975b 0x235445d888b16aa 0x1364619488b97de) (w 0x222c4c5863312f6 0x2eb44c986670d42 0x1c4c3988709131e 0x261c4c18c230b42))) (q (q (w 0x1cc66288c4d0b16 0x1ab437d8685131d 0x222e05180a10d3a 0x17a2398c731132d) (w 0x1cc42cb859b0e5a 0x28c04f806100ca 0xff428b47319846 0x30ce0ef8326975b)) (q (w 0x2e8e2f686771745 0x1fe2626c6770dad 0x1c644c747f9902e 0x314638e8972931f) (w 0x314262ac1430b91 0x22ec4174c51872a 0x1c8c21f88c7105f 0x259c26c86770086)))))) (q (q (q (q (q (w 0x315e609863512f6 0x1de633b877916a9 0x315c4c984131316 0x1c3c60089630826) (w 0x25dc38687531326 0x308c2aa89870a52 0x2dea62bc99b132e 0x308c62b85bf188e)) (q (w 0x1a844c74b7b932e 0x1dc4387498f9326 0x266c209898f0e7a 0x263e3a9870c8ee3) (w 0x14a44b7877112ee 0x2dec2aa896f18a2 0x1dc639889971846 0x235a5bdc7531671))) (q (q (w 0x22ec3d3488d911a 0x1cc438a87708f4f 0x1dc645d887e8e63 0x1dbe36b876f1145) (w 0x143c43fca7510a5 0x22ec4294a7587fa 0x29d633b8a7490a7 0xbf23b9c7730a1d)) (q (w 0x22f444d4c4785b2 0x18445b586049137 0x31461f2847096d7 0x22ca62bcae305f9) (w 0x22f43c54a999532 0x17b42f78a5a8f17 0x316e4ad809298b3 0x31760e48c571831)))) (q (q (q (w 0x2a661fe8a99155d 0x317e16c82d713d5 0x1dca5a0cb4105fd 0x318e0e48c6187fa) (w 0x1482632c4f917e1 0x22d2633c02d0062 0x215e42b8aaf10f2 0x2cfa557c4f90a1e)) (q (w 0x17d45504b3f807e 0x31a621985c69543 0x2e4a457c8af0e0d 0x1c2a5c9c3fd09f2) (w 0x17b45ca4c6b8c76 0x31b624a84f0972b 0x31be1d480f90651 0xc34184815701cd))) (q (q (w 0x31ce1dc832698e3 0x31d62c7859100e1 0x31de2ca859300e1 0x1c9a618cc311501) (w 0x231c439857118aa 0xec404683ae98ab 0x5fc0c1852a875f 0x1b403586968763)) (q (w 0x31ee103832e98f3 0xd4a63eca8113d9 0xc9a63fc2df072a 0x17c42004c818402) (w 0x208a641c6070c1a 0x1bc34a4823917a 0x2c2445146938d26 0x321636c86958e4a))))) (q (q (q (q (w 0x1bf2643c5ed0c25 0x28fa644c75709de 0x11b41f44c8b8cee 0x323e2148528991b) (w 0x221a648c63f0e21 0x61c2e64887985a 0x324e356873a985b 0x3cc3924c958b42)) (q (w 0x6f40ef8234992f 0x326e2ad87229933 0x28f264ec1b703b5 0x6f45d84c9f8cce) (w 0x207645f881c9763 0x10043c188b9103d 0x2a2c3ef481f80be 0x30d2545c2bb00be))) (q (q (w 0x1d940054ca18ab6 0x2fbc0798c348ecb 0x329634a86d69947 0x3132087c31b021d) (w 0x235c18dc8a9114e 0x1bdc24a86fc914f 0x32a62ad8a36994f 0x2cf2655c6690e49)) (q (w 0x1812461c8c51186 0x21ac3c34cad8e02 0x19dc5e8478780be 0x32c60a482fe995f) (w 0x32ce063836b05fd 0xe7465ac5a70e7d 0xa7c14e831c996f 0xda42b7805e9973)))) (q (q (q (w 0x32ee392872306d6 0x15c465ec36b0e4d 0x1a04341805e997f 0x1fa660c8bf0f02) (w 0x1a24038478b8f16 0x13b42f34cc38d0e 0x19d4339805e998b 0x1e3445f87811976)) (q (w 0x1e0665f86b100fe 0x1fa23c6c8c51125 0x12c09147e99176 0x32ee2ce85e29127) (w 0x225a663c427089d 0x10cc36b48979152 0x1bdc25d86fe9993 0x131c25c86fc9997))) (q (q (w 0x333e0cc83cc999b 0x482668c42d0c55 0x1bc1c84cd38096 0x9e613c82d28723) (w 0x31421c5c0310715 0xbc0ec4c518916 0x75e01781d683b3 0x10420edc02f03b5)) (q (w 0xc420544118062 0x103e018840e8817 0x842106c03f0419 0xfc1074211807e) (w 0x68e04f81a2841f 0xb4a0eec02f03b9 0xfc10542d38142 0x41e01e81068417)))))))) (q (q (q (q (q (q (q (w 0x682552c0411549 0x99455641a1813e 0x13e01d804e955b 0x67a026c03b0099) (w 0x28416a419f813e 0xb4605082d085ab 0x39a074c02d01d1 0xb407240e7805a)) (q (w 0x13ce05184f281cb 0x13c227ac0a309e9 0x28c27b44f18146 0xee01d805089ef) (w 0x10ba028c0310819 0xc45be440d8082 0x18660208618885f 0x2b025bec0a318d9))) (q (q (w 0x28413c4ac18e92 0x31b613d8c9c84f3 0x122067c025019d 0x26c26e40498046) (w 0x137e04d84de89bb 0x11a022c0230089 0x26c26d40478046 0x1006014840089b7)) (q (w 0x106a20ec0390839 0xdc0fa441b8072 0x7c601b81f083eb 0x7320f9c03703e5) (w 0x26415d41cd804e 0x34601280d08577 0x63a0c8c0970321 0x26415f418f812e)))) (q (q (q (w 0xaf604c82bc857f 0x2e02078c03501e1 0xdc53d4b818e9e 0x2dae2f68b6a94f7) (w 0x2a64ec5ef1531 0x1dac00547698ed2 0x1dae3c2805e8017 0x17a3c1c78300bd)) (q (w 0x1e4403f405f8f12 0x1fe3c9807e8f0b 0x6ca059c7970165 0x1ef40d947898f76) (w 0x6ce3df81b28f23 0x140a1f0c81907c1 0x213428147939092 0x140e42585028f2f))) (q (q (w 0x1c1a3ddc8b30e0d 0x22d438347bd9162 0x1c1e45b87068f7f 0x21820d9c8a90365) (w 0x205c3d5481990f2 0x202e40b880a8f57 0x1e2240bc8d110b5 0x2314401478991a2)) (q (w 0x2126462885c9007 0x1e42425c8c5115d 0x22ec1f047919176 0x1ef645d87bc87c3) (w 0x1e623e9c8bd0fa5 0x22fc3ea4799917e 0x20e645f88388fab 0x1df2426c8bf10c9))))) (q (q (q (q (w 0x22e43cd477d9172 0x1e8e45c87a28f37 0x1da23e0c8b90f81 0x22e43c947699172) (w 0x1dae44e876a8f27 0x20f23c2c89d0f09 0x21ac03f483d90d6 0x2e40a800a80ff)) (q (w 0x7a02fc81500bd 0x22c00f403d807a 0xfe01f801e8117 0x7a020c041003d) (w 0x22400f4087810e 0x20564a4801e8113 0x7a42dc939003d 0x253c00f485d925e))) (q (q (w 0x2196495801e90c3 0x7a435c933003d 0x254c00f48799282 0x22a64ad801e913b) (w 0x7a457c95f003d 0x251400f48b1927a 0x7e4ab801e9167 0x24a009c0130125)) (q (w 0x5c0494015802a 0x1260198048802f 0x11a022c0330089 0x25402440478066) (w 0x11604a80448093 0x13a023c095008d 0xac026404f8056 0xee015803a809b)))) (q (q (q (w 0x31b2049c2a104f1 0x242c40a4279805e 0x216e47d885a902b 0x218242ec8ef10b9) (w 0x23ac43248619226 0x21ae479886a90cb 0x227243cc90310f1 0x247c454489d922e)) (q (w 0x22be49188ae9153 0x22ca458c8ff1161 0x246c00f48b3920e 0x22d60e38ab2803f) (w 0x22de504855b140d 0x1c8a45cc6330e1d 0x102c28d48b7916e 0xc2c14181d69177))) (q (q (w 0x22fe06d88bd861a 0x18aa462c1c91575 0x1c92468c041007e 0x19dc462890796b2) (w 0x6445f490b86c6 0x277c2ad89dc917f 0x1f1c48bc72506c6 0x24be08183289257)) (q (w 0x24ce29081590a35 0x22de45b89170e45 0x279a48bc6771255 0x24ae4e78a111216) (w 0x554091844b0075 0x148428f84970b32 0x24f604e803a9273 0x11424a0c40508a1)))))) (q (q (q (q (q (w 0xb418649458812 0x186c2964949805e 0x16f404681810d9e 0xe5439f46cf898e) (w 0x19dc3368a62929f 0x255e2f7860492a7 0x31644adc66d0c09 0x31b634f865892bf)) (q (w 0x33564fd8bef13f1 0x253c4f64cd7929e 0x336e1ca89ec99b3 0x2ea266cccd91401) (w 0xf42964ba98bea 0x12fc1f44cdd8082 0x18bc31144bf8986 0x33865df8a6499bf))) (q (q (w 0x338e4fe894f1421 0x6ea672c2050c55 0x682673c2ab055e 0x19b44fc4ce982f2) (w 0x38c1be830a99d7 0x135c2688a8e99db 0x12e4261845499df 0x295c2ad8a4c99e3)) (q (w 0x33d616f831c99e7 0x29e25bbcb7714ad 0x1eb453b4cf78be6 0x33ee429885e99f3) (w 0x4e40a085430a22 0x2cd43c287b9031e 0x13e42ab85c70b92 0x33fe3d9818e99fb)))) (q (q (q (w 0x4ec06587610252 0x17cc2a185c9014a 0x21dc680c5110be2 0x236442987bd1092) (w 0x2fca681c8d511a6 0x17c467b4d058196 0x341e2f68a3a99ef 0x143a684c5ed15fd)) (q (w 0x1c4c5244d0b87fe 0x63c3b587b89a1b 0x253c42588d29a1f 0x344e3d1878e9a23) (w 0x196a096ccf90259 0x33e640b8891171e 0x173268ac2d91095 0x1c2268bc09b012e))) (q (q (w 0x1c4c50f47098c66 0x346e26c843e9a33 0x2a1268ec79b0f05 0x2ce45234d1f8256) (w 0x1cec5f786ad1496 0x348e3898a649a43 0x34961cc8397151d 0x13c2693c2b70dbd)) (q (w 0xe5418f4d29896e 0x3443cd87ae9a57 0x302467a4d2d825e 0x253c1ca833103d2) (w 0x32c2ab85109a5f 0x34ce26584369a63 0x34d63518b471815 0x28ba69bc8370efd))))) (q (q (q (q (w 0x29e269cca6309b2 0x34ee28084ff0252 0xbf269ec1e91751 0xca269fc35f038a) (w 0x6042de4d4181fa 0x29fc5688b49098e 0x351626985c69a87 0x78c53c4d478ab2)) (q (w 0x63c2e74d4983ce 0x353627f884a9a97 0x3f42954d4f8bf6 0x182460d83009aa3) (w 0x350a6a9c87d1666 0x7246a94d558c5e 0x35660d083c89aaf 0x7242f782d91aa5))) (q (q (w 0x130c63785bc9ab7 0x26d407e8d510a5a 0x1c346aeca2313fa 0x356c6afc331066e) (w 0x1f8c15e82249ab7 0x28cc6ae807f0086 0x35763868959132a 0xe644a78c4706be)) (q (w 0x35866af873f072e 0x358e4c4894d151d 0x2a5c30386711ab9 0x7242f78d610fd6) (w 0x1cfc1cb8399129e 0x357639d8d5f0d62 0x35565348d5514bd 0x35543848b2b14b9)))) (q (q (q (w 0x234c39d86ad1aba 0x7245f48d5b0f92 0x356e3868a4c9aab 0x35566aa8d5d8b42) (w 0x31026afc70d14d9 0x273a620c66709b2 0x35566aa8d618e1a 0x35966af870d1a45)) (q (w 0x209c6b3c3d10839 0x10c3c7843f0882 0x35566aa8d649ad3 0x279a6b2c5010ed1) (w 0x35566aa8d6b8e1a 0x35b62ce80eb0a55 0x35546b7c70d14ad 0x35c607e811c9aab))) (q (q (w 0x2fc627c855717e1 0x35126b9cc0b1365 0x13f43b04d758ad2 0x34043de4d7789f6) (w 0x293427c85570b42 0x1c34520891d12b2 0x212446a885305b2 0x340646c887711a6)) (q (w 0x2bae0658aeb1749 0x1fbc2a1834305fd 0x2e944278859102e 0x13e416c83370196) (w 0x35044da4d798aae 0x29046718d791af7 0x1cfc1c9833f0e1a 0x29346908d0c99c7))))))) (q (q (q (q (q (q (w 0x2b8c1804ce399c6 0x6fc0e28bc49a1b 0x34046ae8ce29a43 0x142c3044ce39abe) (w 0x35761808d018e02 0x2a3269fc2d91a7d 0x35826afc56d0ad2 0x2a02671cd5519c6)) (q (w 0x1aec3114d558d42 0x35ac6718d6e9afb 0x34b60528d2c99c7 0x15e2590c2991641) (w 0x311a434c05f10d2 0x7243064d6b8392 0x36060c785ca9aff 0x135e33c84d70dad))) (q (q (w 0x11026c1c71914cd 0x2940974d858086 0x1eb43ea824b06ae 0x1f463e882209b0f) (w 0x362617f813b06a5 0x362e00b8013007d 0x29b26c6c1790791 0x338e671870d0e2a)) (q (w 0xb641b080cd05fd 0x13ec2fd87bc9b1f 0x1b5c15b8cee9b23 0x32c5d64d938db2) (w 0x287c3508a209b2b 0x36663518a1c9b2f 0x258a6cdc3fd0c19 0x302a4b7c96f1802)))) (q (q (q (w 0x2cd42e34c0190e2 0x32e468980f09b3b 0xfcc2874cb9863e 0xffc3bf43f389f6) (w 0x872689c5171aee 0x143a6cfc293053a 0x29925b4c3fd16d2 0x10b46c54da18bde)) (q (w 0x3f45684da3840e 0x2f864568be09b4b 0x369e18085ef1631 0x234c18f8d6d0e7d) (w 0x3f44ff4da98fe6 0x1cfc2ce852b1b52 0x36ae3f28b3315c2 0x2de26d6c1b904b5))) (q (q (w 0x10c1fe8b690b8a 0x1fac4188a970196 0x17163f687a90eea 0x36be27d84fd0ec9) (w 0x36c652a86a114a5 0x1d923b3c5f30ecd 0x2d221f9c77f07e6 0xff421e4db38c5e)) (q (w 0x36de20984369b6b 0x36e64f186a113c9 0x29da6ddc5ef13c5 0x36721f9c78b07e6) (w 0x36f61f98d9d8b4a 0x6fc0628959132a 0x363c69f8ad305fe 0xe6416c8363188e))))) (q (q (q (q (w 0x231c3f48853072e 0x232c43b88c115c2 0x35026dfc56b119e 0x4dc0c74dc18726) (w 0x1e2c13f87b3071e 0x61c25383c70796 0x129e2e4873b0b8e 0xcdc4fe8dc11369)) (q (w 0x295c1ca8dbf1b87 0x24a46de4dc5939e 0x1fa44624dc792c2 0x233c6e5c8c71b93) (w 0x1a0c3408a849b9b 0xc0c0e18dae9b9f 0x1fec19d80cb174a 0xb646ce878b14ee))) (q (q (w 0x374649688ed12ca 0x1eea6e9c5ed1805 0x1c346e24dd5953a 0x3142884dc599c6) (w 0x6fc6d74dd789fa 0x3346ecc3030a22 0x1eb46eb8ddb825e 0x2c4c4ac899514ee)) (q (w 0x1fa442982d906c6 0x37762b588cf118e 0x363c17f80c5025d 0x14cc6ee4ddf85b2) (w 0x37762d285a7139e 0x364407e89350ed1 0x1f641258da90a56 0x32c3d787b11b8e)))) (q (q (q (w 0x34fc17f8ddf037e 0x14cc16c8c471b1e 0x167439e82990fd2 0x214c6eb873f0b4e) (w 0x29dc3d88dda9b23 0x3341814dc78f0a 0x4bc6efc1c91bb7 0x24d44b687850f62)) (q (w 0x37866eb85331aa2 0x37844b089291b8d 0xb646c88331066e 0x1cf414c87e90a66) (w 0x1cfc2d285a70b3a 0x36ba6c8c8531bae 0x33418185110352 0x1e1453b87b1025e))) (q (q (w 0x375c6c88965125a 0x214c58485331626 0x232c43b88c70fd2 0x20041a8829906a6) (w 0x169c39e836305b2 0x2304570873f0b4a 0x1f926c8c56b119e 0x2b5e69f826b15ae)) (q (w 0x4bc6e3c0c50605 0x195c1258059038a 0x20041a983510362 0x231c46087e90f7a) (w 0x1a0c3bf4de185b2 0xd446e488049bc7 0x379616c83630532 0x338c6e28d911add)))))) (q (q (q (q (q (w 0x2cd40c785cc9b23 0x379e2ce8d509b8b 0x21cc3da8dc514ed 0x242814dc591aa) (w 0x1a0c5464503800e 0x15bc6f38dc51bd3 0x32fc1b18725119e 0xe544fe8399072e)) (q (w 0x2943d8812e9b8b 0xb6469f82ff0ed6 0x24744ac8dc49bd7 0x1e0439d4dc5936a) (w 0x29dc3ed85a50496 0x6fc546878706ae 0xd8c6238d3f1bd6 0x32fc1cb839905b2))) (q (q (w 0x235440288cf0ade 0x37be38c8a649bdb 0x169453b8a8d0cea 0x37ba6f8c3970732) (w 0xe646f8873b0f02 0x233c2b78cbf072e 0x256446a83630e4a 0x1fb43d481109bdf)) (q (w 0x8c5628ad31be3 0xb646e28def004a 0xd5a562c9951b92 0x2a405287bd0cae) (w 0x29dc3ce8d8701a2 0x3f408f4dc58f0a 0x2b166e58ac49b93 0x37be4f88d511351)))) (q (q (q (w 0xd8c3928cbf1bd1 0xe6453b88cf0ade 0x1c644fc4de9872e 0x37d605d851e9be7) (w 0x1732328c6510495 0x367459a856f1a1e 0x17ec32c4df78b4a 0x2a346c3845b0ce6)) (q (w 0x1ce43c78a770ed2 0xe6416c83630b4a 0x1c34562445b872e 0x37e626685cc8bf7) (w 0x37ee3da8a77031e 0x370a6fec1c50605 0x37d41814dc3872a 0x370c2fd4df58392))) (q (q (w 0x1ab452f45fb99c6 0x37fe16686fe9b87 0x37143ce800701a1 0x7241814dc58f0a) (w 0x2a346fb8a769c03 0x381653987249c07 0x35122fdc70d0bf5 0x72c1814d458ade)) (q (w 0x232c43b85c89c0f 0x17ee2fd8d609c13 0x2b5a68ecd1d01a1 0x37ac1a94ad785b2) (w 0x235446987e91006 0x2a3453b8de50e7a 0x233c392856f15ae 0x16942d382d906c6))))) (q (q (q (q (w 0x1cf405e8b209bcb 0x2b8417f835306a2 0x231c46087e91002 0x169c16c83631bca) (w 0x2d646594b218b4a 0x2c246d44e0b997e 0x14cc16c8de51c1b 0x383e4a1897d120a)) (q (w 0xd4c0b3856f1bd5 0x2c24401831f119e 0x235446987e90fea 0xb641b18e0f0e7e) (w 0x383e4be89050a66 0x23043f488011b11 0x29026c4ccbf118e 0x25646f24e118e1a))) (q (q (w 0x2d0c6a888e89c27 0x44c02184dc9687 0x24747094e158b9a 0x92c3348e149c27) (w 0x1ec0b3815f01a2 0x210c3cd87db00f2 0x6fc0528e159bd6 0xd4454687830f0e)) (q (w 0x2b4c62382ff06a6 0x1e9c3f4880310ee 0x1cfc46a88d311b2 0x15bc56b89951c26) (w 0xb641b188cf0e4a 0x26545904e138a66 0x195c3de8793000a 0x1e6c3ec80d10496)))) (q (q (q (w 0x169c09787af0f62 0x1cfc0df80a50532 0xbfc1a983510e7a 0x2b845698c471a7e) (w 0x231c46087e91002 0x14cc16c83631c26 0xb641b18d88800b 0x44c3d388048caf)) (q (w 0x3544097892906a6 0xc01a80330f62 0x195c16c8de50ed6 0xd8c3928ad70ade) (w 0x233c2e185a70b3a 0x3ac5a081128f27 0x147c29589610176 0x2d0c3c980951aa2))) (q (q (w 0x16742aa82d906c6 0xd4a3c9c8cf0b86 0xc7c09787f31006 0xc01a89350f62) (w 0x195c16c8de50ed6 0x1c9456b88cf0ade 0x23d2001c5a706c6 0x60008ad31606)) (q (w 0x147c6d480bb1525 0x1e4c000800312da 0x233c2aa82d906c6 0x1e0c3c38e148003) (w 0x6fc0528d17151a 0x311c17f835306a2 0x1fa4401887715a6 0x235446988d90f4e))))))))) (q (q (q (q (q (q (q (q (w 0x15bc56b80010e7e 0xb641b188cf0e4a 0x14cc6e587938cae 0x379c4da47af9c22) (w 0x2a4e38687d993fa 0x16ec2dc83a718b5 0x2b5e4cb8d511a82 0x72418180a501a1)) (q (w 0x24744ca87830f36 0x1c942b7826b0e1a 0xb641b188cf197e 0x200c1a983511612) (w 0x1cfc46a88d30fd2 0x1ebc19883371526 0x92a3d7c2d906c6 0x1ebc6b04b0380f2))) (q (q (w 0x17ee6c88ce30bf6 0x34fc13887e70449 0x1dac43341c5838a 0x4fc1a945778aee) (w 0x17ee2fd8d6e8f5f 0x4ba3f3c1691bd5 0x2902055c1670156 0x249400541679b7e)) (q (w 0x219e232883f00be 0x1cfa5a0c55b1b99 0x233c4608ae116ea 0x3cc39f4b438ad6) (w 0x156c2d088cf16eb 0x11d427f854098b7 0x171c53b8a8d0eca 0x29326c4c5a11b3a)))) (q (q (q (w 0x50467f4b419682 0x345c6ce85c90f16 0x338c3868b4099ff 0x2d066b08d6f0bf6) (w 0x129a654c56b1951 0x23044658ae110ee 0x25644ca8a23119e 0xe4c19f872119e6)) (q (w 0x17ec54983970732 0x2d04198833719c6 0x356a253cd6f0e1a 0x338c2538d6f18b6) (w 0x352a253cd610bf6 0x1e2c70187b30902 0x1c644f145fb9b3a 0x5c00a886a9527))) (q (q (w 0x13c25a0c96b0026 0x33dc3de4ce38912 0x1504095834b095a 0x231c46088170a86) (w 0x356e341872499ef 0x12045474d6186ca 0x1c8c2e38d9d06ca 0x1cfc1cb83990e4e)) (q (w 0x129e25389e69adf 0x22d2695c2df1a55 0x12c421f4d918d06 0x1c342534dbf966a) (w 0xe641cb8a76894f 0x349e3558d269bcb 0x24a2708c6b517f5 0x33bc6a54e139a82))))) (q (q (q (q (w 0x38563a68a229a97 0x272a70bc0bb17e5 0x27345f78e198e32 0xc040df8dbc9c37) (w 0x2b945998dd71a7e 0x135c5464dbd85b2 0x4543d388729c3b 0x26c04b80950b9e)) (q (w 0xb641b08baa9c3f 0x1fd46eb8cb89757 0x32e62e7887310a6 0x32c2709ce131269) (w 0x11dc2324cb186c2 0x2124287854107ae 0x21cc43888530f7a 0x33f641c84f919fa))) (q (q (w 0x2692710cd5113f5 0x32c2711c9ed1aa2 0x385c28f4cb185b2 0xcc68d893e9c4b) (w 0x359c22040338072 0x29b268dc043087e 0x134c2e64d6796ee 0x392713ca8d031e)) (q (w 0xc9a714c14f016e 0x354449a42038406 0x18aa716c9291c57 0x120c2e34e2f8412) (w 0x17b46a94e319b0a 0x33bc6c04e338392 0x38d6021843c9b03 0x253c4ff8dc10e7d)))) (q (q (q (w 0x38e65f78d229c6f 0x150a71dc4650a8d 0x19ac36b4e3d824e 0x121c4344e3f89aa) (w 0x302c0a285cc90d3 0x2fdc28d4e4189b2 0x390e26185bc97ef 0x1c4c0e48be914c9)) (q (w 0x38f62ae8e3c9c8b 0x3f46a083bb0241 0x273c7228a688777 0x359c53684a71c2a) (w 0x357c6eb83f29acf 0xc740f081e514ee 0x1fd442982d9072a 0x169c3f48d8f1a7e))) (q (q (w 0x2b1400243f38b4a 0x1656286570a0a 0x3732562c2991bb9 0x295c4e7800519e6) (w 0x1cf4562873e800b 0x2004570835306a2 0x2d0c2b588cf1182 0xb6400281671482)) (q (w 0x1652b89cf06c6 0x27f419b8ad71369 0x1d744e780050662 0x59e2538d670e42) (w 0x59c5268dc118b5 0x27f419b89b514ae 0x273c6b380050662 0x29ac5f78d82800b)))))) (q (q (q (q (q (w 0x28920b3c7530e92 0x59e0b38ac58e2a 0x1b438c84bd08e1 0x38a407283e30aa6) (w 0x102a238c51f0a36 0x148456bc3e3088a 0x11c42c1858701ca 0x14ac294870f0206)) (q (w 0x2d0e084874913fe 0x14ac294810308e1 0x2d0c5128c7d0b0a 0x4240b3859d0e72) (w 0x354463e4cf3872a 0x35444db4c7d934a 0x31f43a489ff1acf 0x33cc0b3859d0e72))) (q (q (w 0x38c451a4167872a 0x37945308a8d1172 0xe6467786a90d46 0x31f64cc895d072e) (w 0x31f46c988690b8d 0xe642828bab19de 0x34fc16c8ad3072e 0x389a63ec99912ba)) (q (w 0x1ecc45c8a351c82 0x1a8c6f2878b14c2 0x25741cb83990d52 0x21a46c947b39332) (w 0xb645698cb119e7 0x6fc6c34dc19a7e 0x19ac1ae82ff188e 0xad40c38a8d0786)))) (q (q (q (w 0x364c36f85cb0f6a 0xb645698cef1b02 0xd846b5466b9a7e 0x31f43d98dc10cd6) (w 0xe641c985330a0a 0x34fc16c8ad3072e 0x19ae512899912ba 0x19ac2ce8b431acd)) (q (w 0x28944ff875314d6 0x20bc3f483950e2a 0x30f4469880311aa 0x59c46c887711ae) (w 0x37f2335c4a7000a 0x28d21afc2d906be 0x213445c85791816 0x3794530805900ba))) (q (q (w 0x1ce435486a30f66 0x26644ae85330a0a 0x2ec1af45799242 0x14142aa8cf30a3e) (w 0x38743da47b38a66 0x24844cc895d1b02 0x19ec36c484d866e 0x1ecc4264ad38572)) (q (w 0x2b4c490899912ba 0x22e456d8a608f67 0x172c1f584d9146a 0x2ec0a481410a42) (w 0xb643d983610606 0x29ac2bc8de70392 0x28944ff89b70ea6 0x21dc33583370e2a))))) (q (q (q (q (w 0x23643b887e9187a 0xe5c0b388d511ae 0x142538399072a 0x15e63508d8282cf) (w 0x29ac335c7531449 0x29aa3d9c73d0af2 0xcdc712484d8af2 0x22e47198a609687)) (q (w 0x33ce2ce8c5298fb 0x10c26c8c0b087e 0x2d0c2aa8c7d146a 0xb645a1ca6b066e) (w 0x1b5c65888689acf 0x213451a84d91816 0x141416c8d3f18fa 0x29ac49089990a66))) (q (q (w 0x208c20d4c7d9bce 0x1b7c40d84d11963 0x18241e882190802 0x17b462784d7169e) (w 0x141421888b914c2 0x21a41b087ae8433 0x28d426c8c0b0dae 0x213456981c90432)) (q (w 0x141416c8de718fa 0x200c49089990a66 0x385c08f44d194d6 0x7a453088b9127a) (w 0xcc418f831d01d6 0x359c4db84d113fe 0x30f443b8a250ea6 0x1fa43fa882f180a)))) (q (q (q (w 0x234c46b88d90ee2 0x59c38a87b311aa 0x59e00282d9094e 0x21cc41783fb1b09) (w 0x7243e844d19a8e 0x1f34418843f0826 0x12dc27a47af8fd6 0x1f460c58a8e8f67)) (q (w 0x16840e48be91a31 0x1d143a48a211432 0x48a426c4a7000a 0x199c50f4869985a) (w 0x2eac69f8a8c95a7 0x13443d78be9866e 0x22e451a804309b2 0x1aa43518de514c2))) (q (q (w 0x257439f873b0d3a 0x29ac2d089211332 0x2d0a268c3370ea6 0xb6441787e90ea6) (w 0x235446988d910ee 0x205c43744d189a2 0x26dc2d08e368f5f 0x21342538a4f09a2)) (q (w 0x27fa5a1c00502ce 0x30b61c983951a82 0x17b435182191aa5 0x30b445c8a610392) (w 0x1d4c53585a105b2 0x129c52784d1136e 0x234c0028167109a 0x30f446a8c050ee2))))))) (q (q (q (q (q (q (w 0x21a210ccb4311ae 0x26dc16c83010176 0xeec4ff83310392 0x86449e8a3509b2) (w 0x235446c87e910ee 0x29ac26889b71686 0x168400284a70ea6 0x28940b3884d149e)) (q (w 0x1b820b3c167109a 0x302c6af82b9038a 0x71626c8873114a 0x2fa410cc3f91b09) (w 0x714268c7e9105e 0xcdc39d86a91bca 0x8620e2c4d90086 0x6346de8a8d105a))) (q (q (w 0x1b7c15c8d5f0b9e 0x32c19b8873114a 0x2fca10cc4d109b2 0x1346065833705b2) (w 0x361421f83ef0839 0x1734720818e909b 0x209420d486989b2 0x2fce198831e9687)) (q (w 0x35e43548cfd14ed 0x1cec5f78399072e 0x25d4616c2d90e7e 0x340c2ab85a11276) (w 0x24ec2d084f90aae 0xb6450b8a1911fa 0x1d243a287151442 0x362c07f832898fb)))) (q (q (q (w 0x81c10488af19fb 0x188c3128421084a 0x248e4cd89230c66 0x28d40e28d41136d) (w 0x1a743518a611246 0x253c39d839313fe 0x24844cc895d0e7e 0x2d520e2c75314d6)) (q (w 0xc0453087eb153a 0x14a40e48413084e 0x28d426c82189247 0xe5c39c8de51246) (w 0x24844cc895d05b2 0x169c2ce875314d6 0x86606583370b4a 0x2132491c6331691))) (q (q (w 0x2ccc268484d8086 0x28d426c884d105a 0x1db453088291246 0x1cf434e86ab0d46) (w 0x29ac4cc895d0432 0x8662d285a70ea6 0x33bc6af8c391971 0x1aac69f8d8f14ee)) (q (w 0xe541988a811b56 0x8644db8de713fe 0xb640e285a70b4a 0x29ac490899912ba) (w 0x1fa426841c58ea6 0x77c5a7421991aa 0x22e453080fd065a 0x30141c9839513fe))))) (q (q (q (q (w 0x313c2098a7089a3 0x22e45308d2f13fe 0x2fcc4ff44d189a2 0xe640b0812101fa) (w 0xae40c38a8d1bf6 0x1b7c2e6856d056e 0x28d426c8c0b1aea 0x26dc2bc84d1127a)) (q (w 0x26644ae82d90432 0x30f446a87f51242 0x58646c887711ae 0x104c2138b5514c1) (w 0x8663a98a6b0a52 0xfe42e18d211749 0x2eac6c28b790602 0x134616c83370196))) (q (q (w 0x379c4ff833107e5 0x28d426c84d1136e 0x30140b0859d0432 0x214c3d387e9105e) (w 0x26644ae81c511aa 0x5863a98a6b1242 0x29ac4cc895d1859 0x340c2ab85a10ea6)) (q (w 0x293c2d084f90aae 0x24844ae82d902c2 0x59c63e8a43144a 0x26fa0b0c005094e) (w 0x129c0b089d10e92 0x33046f24161800a 0x264452e8b6718ba 0x25541b182d91232)))) (q (q (q (w 0x37a20b3c8b91216 0x37b43f588311b7e 0x134c22041c5918e 0x37943b28be907da) (w 0xbfc6df81bf017a 0x7143f4882f1576 0x26440b38a310086 0xcdc70583631232)) (q (w 0x242c39d873f05b2 0x129c3a98533066e 0x25520b3c00502c2 0x1d4c0b081671216) (w 0x59e19b8005094e 0x71605d85550a3d 0x1fa458482ff119e 0xcdc0b388d511a6))) (q (q (w 0x59e0b0836305b2 0x32fc392856f1bc5 0x26ca10cc363119e 0xe4c4a789fb1a82) (w 0x17cc6c343ed8e7e 0x181c181805d00b6 0x1dc43f488011906 0x19dc10c88c71182)) (q (w 0x37943c5881d0392 0x10c445c89111312 0xe64282836305b2 0x350447443f3872e) (w 0xd8c59e44d191ea 0x2ec1af8a8c8af3 0x15542b7851f09a2 0x23a661c85c9109b)))))) (q (q (q (q (q (w 0x2fce1ab81bf0495 0xb640a081390606 0x15c42e4814180b2 0xd8c6f287d511d2) (w 0x23a61cb83990726 0x23a44b08d4112d9 0x232c3f4880110ee 0x1aa42bc88c71182)) (q (w 0x1cec3a983ed17de 0x384c4a7873f0726 0xfb639f894f0726 0x233c2aa82d91be9) (w 0x235446987e91612 0x5841b1816707da 0x36220b3c005094e 0x2aec69f80bd037e))) (q (q (w 0x205c570887705fe 0x231c46088cb0fd2 0x316c4678399072e 0x24644c88a4b0ab6) (w 0xcdc705836312aa 0x2c2448b43ed85b2 0x242c1f648e991a6 0x27ea1f6c753066e)) (q (w 0x316c1c983951a82 0xfb43a989b31496 0x129c002816102ce 0x24244c08d24922f) (w 0x22dc2b7855b0cfe 0x22de19f88cf197e 0x1e1451487b910d1 0xe642ad898107e6)))) (q (q (q (w 0x22dc4658877072e 0x26c04b85ca87e7 0x17240a08c3890d3 0xfcc4348de50faa) (w 0x232c3f4880110ee 0xd8c45b88c71182 0x5840b384a707da 0xe5c1cc8bef000a)) (q (w 0x1cec35186a90e7e 0x253c1c98e13122e 0x5840b383ed0e7e 0x245c47484a7000a) (w 0x10da0b3c16102ce 0x11145468a3109a6 0x1484131882f07d6 0x233c0728071118e))) (q (q (w 0x11c42aa85830b0e 0x104c4fd81030e1e 0x14a429583951bca 0x26444c9891b1642) (w 0x16842ce89551232 0xcdc70581090b4a 0x2d423843ed85b2 0x116a1f9c52b0a3e)) (q (w 0x1b7222dc0bd037e 0xae433f87eb187a 0x37946928be908e3 0x245e19b890a91d3) (w 0x26ca1f6c75307da 0x35444b64c2d9c42 0x11c44264c4f92c2 0x1ce42d28de51a4a))))) (q (q (q (q (w 0x15c42b7859d189e 0xe541c984d10b82 0x94013830288e3 0xae433f86d889a3) (w 0x104c3bc89ae909b 0x31f64d385291172 0x27bc45c8c1913ed 0x1b5c26c8c7d1aa2)) (q (w 0x1dc461e86770b3a 0x11c446788c71192 0xe5439c8c2d1c5a 0x383400144718b3a) (w 0x26cc6168d510662 0x167416c89191322 0xd7c70140038b42 0x1fa4570887709a2))) (q (q (w 0x1c9446388c11196 0xd8c16c86ab0cee 0xc0c10d86de98fb 0x235c3f48c3d05fe) (w 0x2ec63e873d11aa 0x15bc2b885c10a3e 0x169c1b182d90aaa 0x31f62ce8e2d189e)) (q (w 0x1c052835f0495 0x92c0df83029973 0x32e409780590276 0x1fc3c287db0f62) (w 0xd4439e86ab0d42 0x1fa44008ae106a6 0x31f446788c71182 0xd8c16c8c4f1c5a)))) (q (q (q (w 0x16942d385a10b3a 0x3c458580aa98fb 0xbfc18f8353014a 0x23043f487f51002) (w 0xcc40008657118e 0xfb4238800318fa 0x16843a9836305b2 0x19f46c940018b4e)) (q (w 0x1fa461e8be91a7e 0x22dc6f288c71192 0xcdc7058b210e72 0x24242d285a705b2) (w 0xe2d08981128e 0xcc417f8b331b51 0x24e44f980bb072a 0xc4d5870f1aa2))) (q (q (w 0x168400089831496 0x129c3a981670b3a 0x5841b1872105b2 0x22345b34001800a) (w 0xc0a001c6b50832 0x1fa430481679836 0x1e2c10c88c70ee2 0x28540e485ed0006)) (q (w 0x1c3c3168639143a 0xe5c47e89751276 0x8661b182d90732 0x2c2446785551be9) (w 0x1cfc46a88d30fd2 0x8661b182d90432 0xfb619b85551b99 0x354429489a507e6)))))))) (q (q (q (q (q (q (q (w 0x2c82238ccdb1432 0x1fa426889751276 0x382c2d08363118e 0xcdc3c982d9066e) (w 0x388a446c5a10a0a 0x34b41a948b78662 0x23043f4880105fe 0x22dc32b8793118e)) (q (w 0x16842d38471111a 0x43af82190b3a 0x1416c84a70a0a 0x60b083630e42) (w 0x200c55d87e717e5 0x1cec46a88d30fd2 0x34943c386a90fb6 0x250c51f86690cfe))) (q (q (w 0x15ac2ad890512fa 0xd8c46787250ade 0xb6419b8e0b072e 0x322a10cc3371b96) (w 0x11c646787250ad6 0x1aa451f479386c6 0x1f9e2b7856b1a4a 0x21a64be856b10d1)) (q (w 0x320a3f3c5710fcd 0x5042e586d50392 0x1ee46c08c0b00b6 0x37943c287d5103a) (w 0xe6451f8bef0d52 0x1cec16c84d1072e 0x37dc61c85c88283 0x1fa426883970732)))) (q (q (q (w 0x5046ef82d906c6 0x134440087710fce 0xb641b188c70fd2 0x21a44608ae10e76) (w 0x5063c988cb10ee 0x15ac4f88d411351 0xd7c67f83950726 0x1fa41cb83990282)) (q (w 0x21dc4608ae1118e 0xe4c70987931196 0x28fa0a0c219072a 0x15ac2e0890511d2) (w 0x382c39c85a50ade 0x116a10cc2d9066e 0x134455d82ff1a7e 0x23043f488971002))) (q (q (w 0x86446788c71192 0xcdc70585a106c6 0x32c70f421985b2 0xbfa1afc97d0ad6) (w 0x32c467845b96b2 0xd7c10c89430ad6 0x8661b182d9066e 0x352a36ac56b1bdd)) (q (w 0x1fa426888cb10ee 0xe5c3c287b9118e 0xd8c1cc80cd0b4a 0x143a3c9c2d9119e) (w 0x36bc3b487bd07ae 0x4bc1ab87930482 0x1eb470080c5019a 0xe5c1cc8de50f1e))))) (q (q (q (q (w 0x230440088530b4a 0x233c46387e909a2 0x168461682d906c6 0x313c71683950b3a) (w 0x167410c86d51bde 0x5061ca87530282 0x33fa10cc3371739 0x36746f28dd91bce)) (q (w 0x2b8443b8219134a 0x230446588530fd2 0x24ec2b588cf118e 0x285c66d88fd12ea) (w 0xb641cc83970282 0x1f6c581414186c6 0x15bc33487871bd6 0xd4c1a88a3f037e))) (q (q (w 0x2aec69f88cf0e4a 0x2c2440184d10432 0xd8c46a88d30fd2 0xcdc1af82d91c16) (w 0x24144a18b208483 0xd7c16c8e0b18b6 0x2d64467435f866e 0x1b562b5821907af)) (q (w 0xb64120873f06be 0x11c2120cc5b06c6 0xd8c39f88d31612 0xcc432b8e0e86bf) (w 0x167462d8a371bde 0x376a238c24106be 0x13f46d7812f037e 0x29dc3ed87b11bc2)))) (q (q (q (w 0x1fa4268807f0f0a 0xd4414c8353118e 0x6fe16c88c11002 0xdc49483231c55) (w 0xcc46d44035806a 0x1cf401a81bf189e 0x230458487f515c2 0x11c42b588cf118e)) (q (w 0xd7c2ce85a70b4a 0x316c1b182d90482 0xb6436a8a168483 0x25d40df429986c6) (w 0x1cf40b5859d006a 0x2b841a9873f1646 0x231c46087f51002 0xa6450b856b119e))) (q (q (w 0x50462d82410ea6 0x1416c84a70002 0x234a000c16106c6 0x271470d80359186) (w 0x27220a0c9cd0ab6 0x302c35189c11172 0x2b8443b81bf8e76 0x50446788c11196)) (q (w 0x2702120c9cd06c6 0xaec22286df09b2 0x23241318521187a 0x161c467807101ca) (w 0xfcc08185550b06 0x1f74294852b0e1e 0x169439c89c50f16 0x424120859d0b42)))))) (q (q (q (q (q (w 0x23bc4b3896502c2 0x26ec1cb8399125a 0x26fc3a989cd072a 0x9060008005094e) (w 0x19dc0e582bb0dc1 0xcec4e08abb09b2 0x27243ee87fb1172 0x1cec35486a30f16)) (q (w 0x23043f48c3d15c2 0x50446788c71192 0x2734120899d1bce 0xe5c4dd89bf0ea6) (w 0xd8c2538399072a 0x4496896502c2 0xd8c01a4141800a 0xa663508e188483))) (q (q (w 0x316c4e282410e7a 0x27343a989be8483 0x129c0a0824106bf 0x5060008161000a) (w 0x26740658dd105fd 0x27340df859d1aa2 0xe5c4dd89bf0ea6 0x6fe16c8399072a)) (q (w 0x1cf41af82991389 0x2b8443b81bf18b6 0x230446588530fd2 0x270c2b588cf118e) (w 0x5841b180010282 0x286a000c005094e 0x59c6bf41418e92 0x1c9446387710fd2)))) (q (q (q (w 0x271c16c81c90cee 0x50452a8a5906c6 0x58600284a70002 0x15cc2ba867f1a49) (w 0x1cec46787250d52 0x1f943f78ae1119a 0x371c3b3416786c6 0x35044d641bf8392)) (q (w 0x252c16c81670432 0xd8c4e38985121a 0xe4c253814114b2 0x28e4002839513ea) (w 0x35444fa41678002 0x26b42ce83950483 0x271c0b08167122e 0x40a08a5514b2))) (q (q (w 0x1cfa0b0c4a7000a 0x59e1b18035806a 0xcdc19882411359 0x59e0b3859d1216) (w 0x59a120c1b10ca1 0x29644e38a5502c2 0x425380050282 0x5043a98a1a8283)) (q (w 0x1625380050002 0x143a0a0c0bb0a45 0x1df43c1416189f2 0xa6643b85ca82cf) (w 0x172a1afce09119d 0x144f343f3983e 0xf94245840a88e3 0x184a328c51b07cb))))) (q (q (q (q (w 0x2d5232bc5f903c6 0x1b5639e88d5180a 0x275a3c9cc3f0e79 0x129c4f484710e92) (w 0xd9439247e7800a 0xfa3fdc2bd04e2 0x824210842519fa 0x18cc3128623040e)) (q (w 0x23cc34e86a313c2 0x19dc6c9486992d6 0x30f442687c70ae2 0x1cec46988d71612) (w 0xe641ca89d310d2 0x25a449888f10726 0x1a8c49189e090d3 0x2f54559488d8d3a))) (q (q (w 0x278445bcb4f0cee 0x30f460287711172 0x1cfc46a888d11ae 0x1c92434c9d910d2) (w 0x230e1b2888d8cfe 0x21cc62a8d450efd 0x15bc2b88d2491d3 0x1aa447888c30f8e)) (q (w 0x1b8248bc93112d2 0x3514692867f0572 0x232c61e88771c82 0x24c447889171192) (w 0x21a435484d912d2 0x277c3f3847113ca 0x1cea48bc0051372 0x21a426c8917114e)))) (q (q (q (w 0x277c3f3847113ca 0x2772453c0051372 0x245e605855b0e32 0x35142e685710fa1) (w 0x278a3e8c4d91816 0x277c43486a1122e 0x279439f88d910ee 0x1cfc46b8c3d189a)) (q (w 0x26e443484d9114e 0x144f2847113be 0x80c43548698fce 0x274c08281031682) (w 0x1a8c36a8393072a 0x109c211841f13c2 0x1b56294852b0826 0x15c4453c3670e4d))) (q (q (w 0x15bc33e8722922f 0x24a646189170efe 0x1e2c494831b1191 0x24c447883970e72) (w 0x13642d285a712d2 0x1aac15b87928637 0x1cf43508a928f27 0x1e2c49488c115c2)) (q (w 0x276426c831b0f26 0x169c2d289dd0daa 0x2794434859d0b42 0x24c447889df1372) (w 0xc6e3f3800512d2 0x275a36ac62d0e1d 0x14238831b0ea6 0x1d3c536431b894e))))))) (q (q (q (q (q (q (w 0x167453f44719446 0x1f9e0d6824a894f 0xc6a434ca7f1439 0x6745fe447188e2) (w 0x24b63508d229253 0x146c69183eb176d 0x341452049318b16 0x23543b887e91262)) (q (w 0xcdc16c892d0e76 0x19e46bf492d8636 0x2a1c3bf493987fe 0xb6469f8d8f0602) (w 0xb641b08dda9287 0x1b8426585ea92d7 0x98c15c867b18ea 0x1f426d87929307))) (q (q (w 0x87c1e381f50726 0x2e1c18182b506ba 0x210c3b08047018a 0x2a343bf877b0f86) (w 0x250c198896b1306 0x17c42f685f31272 0x247416c85bf0392 0x26544ac8997123e)) (q (w 0x179203ec9b5033a 0x1ef23c9c57f0b5e 0x1e4c52684f900fa 0x1fa461e89311482) (w 0x235446b87710f96 0x24b44da819d1c72 0x29b421882d90636 0x212a03ec47114d2)))) (q (q (q (w 0xa3c15e47938bea 0x1cf23e1c2250442 0x162c28f492d8d42 0x27c05185e89287) (w 0x2a1e45186d69307 0x1a84333887d0996 0x162c69189310bc2 0x17bc3338be09263)) (q (w 0x290427c871314ca 0x72438a8a4d1262 0x1f42ce8a6914da 0x288c23882d90636) (w 0x28c61185ea80fb 0x27f2498c983013e 0xcdc19889b51252 0x2a4e0ce83c69307))) (q (q (w 0x1cf2581c3fd176d 0x2c861cb8b0b8d56 0x2d6604d80990dbd 0x394248801b0815) (w 0x17844a1851b033a 0x2e062c58b810bca 0x1cf25c3ca970f75 0x22445708aa90682)) (q (w 0x17bc55a8c0310f6 0x7243898a650d42 0x28cc4c18b811482 0xb6418d8e450b3a) (w 0x11c45348a6d127a 0x2fba03eca2300fa 0x260e5db847196ca 0x1f44e74b819396))))) (q (q (q (q (w 0x2e763aa870c80fb 0x1cec5f786a314b5 0x2fce574851297ab 0x13ca60dc1c91875) (w 0x308e2f285eb0972 0x306a2d6c7950b59 0x15ec28f47958ee2 0x30ee1f1840a985b)) (q (w 0x289461fc7470e19 0x31f618d8c4f973a 0x6742f2407d80fa 0x322e3ba87be9907) (w 0x49c0684cb98a26 0xcfc4954cc18256 0x33be40588cc9257 0x33f646088170a81))) (q (q (w 0x2cf63f788cd1679 0x27f267fc555119d 0xe5449583371af6 0xd8c53480350726) (w 0x6746b84d0380fa 0x24ae4958a689a0b 0x202c53b88db1641 0x15942b38353151a)) (q (w 0xb6446788c30a6a 0x236e2d585a906c6 0xcc44da8d5113f9 0x340c2ce892b066e) (w 0x2e74510492b80fa 0x1b8421a821e9a07 0x371402e82b90802 0x1d9c3e280c103ea)))) (q (q (q (w 0x1f2c53b878f103a 0x1fa416c830309a2 0x181c2f885f31afe 0x24ea02ec7710392) (w 0x120c71d41f5973a 0x1e6441c8cf71982 0x232461e8a7700ba 0x134446088171002)) (q (w 0x35fc3f482d90606 0x72430385f10e02 0x1b8202ec8c70ee2 0x7d402e809b0132) (w 0xe541cc83630cee 0x30f44858337072e 0x1aa43518bef1192 0x1764608ae10e76))) (q (q (w 0x72433b81bf0c0d 0x1dc41cb839914ee 0xd8c46387e909a2 0x2b8439d86a905b2) (w 0x7d42bc805d1182 0x19dc370405d9a06 0x30f402e809b0132 0xd468185791192)) (q (w 0x1d9a01ac3631a06 0x11f46f28a8d0182 0x134418186d7166a 0x30f457086071afe) (w 0x230415c87710fd2 0x1c9464288c71192 0xd8c16c81c90cee 0x25d202ec1f50e72)))))) (q (q (w 0xd402e80c1973a 0x4fc2bb405d9a06 0x230c46d83530cfa 0x2c2440188cf0e4a) (w 0x29e221ac36305b2 0x6c42f8816b014a 0x181c181835106a6 0x23043b887e91002)) (w 0x72433b8725118e 0x10d44698b211646 0x7d41b182d90b7e 0x363))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8264952085320292589621),(1,463924643997802569),(2,1008905283852263477),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(25,1477290636524396551),(26,616566683414894089453972135977),(29,109962438246537),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,116561655931074),(46,616566683414894072411541905449),(47,15089778950057228369924),(62,8855247895680810180661),(63,14942214005766452543494),(67,873787398823231620),(68,873794545850138756),(69,932351786366419076),(73,131954281685163),(85,1270064574820999191),(89,128149162370373057381564435),(96,16711950353),(103,10182836931263069331474),(104,10182981046451145187346),(114,810733705035423890),(115,954848893111279762),(116,954862087519248530),(120,1252017190694215698),(121,3137917),(131,819742003801809042),(135,693265464647754940030610776084),(150,1582171564033141253508066162376710),(160,120960574849045),(176,1531274456948449348),(179,9777116656828877504516),(199,1297054836638056472),(200,1297089471455674396),(207,864779649745649816),(208,1008894837821505688),(209,1008911880453079196),(216,2776749052118771007396834309067467056471998468),(217,128451984121095870547787811),(223,65304572520229736636910210005596160004),(226,14294949909),(230,10773132750418941878306),(235,94569275629730),(236,98967322140834),(237,98967590576290),(238,98967590600869),(248,10846928735012546469922),(249,10847144907794660253730),(250,16711950343),(257,104465886994595),(261,819750800968704162),(262,1035923583082487970),(263,1035927981128999074),(264,1035927981531652258),(268,93090424327064095132295193),(288,10994750414719189090347),(316,12080996517),(332,15827743316089871400992),(349,1369121227842879528),(350,1369155862660497452),(351,1369155862660481064),(360,1080961229026328744),(361,1080969475564880044),(362,1080969475564863656),(391,959370086870974617),(397,123157383282747),(412,210564866211932),(431,37782510954696407830143008),(452,1135012671898730676),(453,14228742341),(456,9298082356639026282652),(463,193137688850243785514731831302),(471,105565935583414),(472,1564831),(477,1157531219388473480),(491,1391681010508718133),(496,127243058445614023782727747),(498,13624737989),(502,8154023862972193251353),(505,14056855885013754445856),(512,11953868503918762827842),(517,112163609419970),(518,1035941177416278210),(519,116561924366530),(520,116561924391109),(525,1468216364308684866),(526,1468229558850871362),(535,121510263562434),(540,227056533880894),(557,14056689230934203318292),(563,932357836096700611),(568,196270409736286),(595,15503794271),(607,122609439637699),(616,1387141674136125445),(619,1657386792662081613),(621,12396644407632502292552),(622,12396716465226540220488),(623,12396716473473078771788),(632,1008921229322191048),(633,1080978823360118984),(634,1080987069898670284),(635,1080987069898653896),(641,1801489334609272867),(699,1947341606001797778061369811271684),(700,1711436585461309493),(726,237713202851774099552966148102),(738,765076263865765949088377110553),(765,285878490665693550357046995383777497551349558076817412),(780,1035941177416278213),(808,120960574906568),(811,1612349146650714147),(821,1157563659411398780),(837,9335119983611806351492),(841,138554573168874),(842,202868284817468),(871,8855513643799665172698),(874,16712081639),(899,237501088940082),(900,140754200355017),(920,1810577),(944,14351864145614343290884),(945,3984938119419493122068),(946,14499438098204019703812),(947,1769969080590188548),(948,14647012050793696116740),(949,14794631044877875544068),(950,15089787958356128956422),(951,4612194985665668808784),(952,3449189),(953,3615976216347537866788),(954,3514709),(955,3547433),(956,563012082741248070),(958,3252489),(959,14315015698961427202052),(960,517249969158873018266992701427225173475332),(961,14610163604140780027908),(962,14794640053176776130566),(963,14942204997467551956996),(964,124825206662251983023669283),(965,14351918195407746891782),(966,3416427),(967,14610172612439680614406),(968,127243058301481241373081635),(969,1878059875398467634),(970,1896077572711030825),(971,15052948534298516406290),(973,3252501),(975,1157531219254321300),(977,3252503),(979,3449113),(980,3514649),(981,3547417),(982,3219739),(983,2892123),(985,1080987069898653895),(989,233103042428978),(990,231453774987314),(991,235302065684530),(992,3252517),(993,752757008528485587979675664392),(994,3252519),(995,208915598811228),(998,3481897),(1000,32154429971678521008880133346533593942607945318404),(1001,3186987),(1002,3219755),(1004,136345817628696),(1011,10994736874783114616871),(1012,3449141),(1015,3547445),(1016,3383607),(1018,3449143),(1020,3547447),(1021,114859169046798117036761134),(1024,3383611),(1025,3416379),(1029,3547451),(1030,3219773),(1033,25637150814),(1034,981891382267494490),(1035,3383643),(1036,3514715),(1038,3219781),(1039,1703910595355922394420617379184644),(1041,3187015),(1043,3252551),(1047,3449161),(1048,3481929),(1049,3514697),(1051,3187019),(1052,3219787),(1054,3318091),(1060,3416411),(1061,229254751731762),(1062,13577366650333440614441),(1064,2892117),(1065,3449173),(1067,1535781355110703154),(1069,873800593164091450),(1070,873790697559441448),(1072,1035934577795940454),(1074,873787398353469464),(1075,17613853160288775911932482322849480708),(1076,122059281137766),(1077,873797294629208116),(1078,106115422920868),(1083,3514721),(1084,900826588974825544),(1086,3416421),(1087,187475122028636),(1088,132506722296015),(1091,3023207),(1093,9445872508945898004583),(1094,1711436585461317677),(1096,3383659),(1097,905316444572688532),(1099,3481963),(1101,3187055),(1102,1053948976305422442),(1103,2271904730338006148787891343589382),(1107,1711436584052023325),(1108,136352462291090),(1110,227055728476210),(1111,1135013769598091388),(1112,106665514123410),(1113,954869784503271508),(1114,1603340847884378153),(1115,911232080909540184201303482409),(1116,16711999689),(1117,990909029701714114),(1118,99517077930132),(1119,117110136438931),(1121,1711436585461309485),(1122,11363757331797856657449),(1127,1711436584052023349),(1128,8781690617263169880196),(1134,122059683864726),(1135,123708951306390),(1138,103366241083555),(1140,8519572712786697987837128723267588),(1155,169882935984188),(1157,4612194957624632320041),(1163,1711436584387567645),(1169,136905171460297),(1171,7859132730048387391633),(1172,1013416031312617608),(1173,74962256064002685279838249),(1174,210014305083454),(1175,12752183443),(1176,17181712529),(1177,14295793821),(1180,13134590733973505613865),(1182,13423149193),(1184,7859249834636969795720),(1185,139103322153108),(1186,7859249836836194402440),(1188,1482885),(1191,210013029621815),(1193,131957099831405),(1195,195720318378052),(1197,1603350194002083908),(1199,13135135749246232125508),(1205,11363577187812560371741),(1207,9731227672),(1217,62129588387908),(1223,16712081601),(1335,117111143178393),(1336,13289054361),(1337,3121509),(1338,4612194975768520573001),(1339,14462598659850004201478),(1340,1582191371073917402547305542893572),(1341,2089281327771555914135819929124868),(1342,1008922878186094661),(1343,15503966409),(1344,210014103363639),(1345,12629004730223369785420599748915675140),(1346,1541626551262151142884897198227460),(1347,1873559574775955536),(1348,13208377722364716924966),(1349,188181697009966716149051817988),(1350,14499483139698522718212),(1351,1582216129875072045039775274549252),(1352,22885023838),(1353,9445746381771073093785),(1354,93695551328666912121307177),(1355,3481957),(1356,3984938122718229372978),(1357,1531305793096949842),(1358,3481959),(1359,2941239),(1360,272379151208766884959312298022),(1361,1630363545428901930),(1362,1076469725167599760),(1363,1630371791967707210),(1364,1630365194897940522),(1365,2711877),(1366,1342104578082299938),(1367,3615976219646274076722),(1368,61662338094838385642438788),(1369,195720318345252),(1370,1603335349118509092),(1371,3383655),(1372,255045269358160792482652389396),(1373,11363757331797856657444),(1374,98959737905157),(1375,136905372786913),(1376,1139547607875887249),(1377,27716730942),(1378,14698414204),(1379,186923084324869),(1380,127558852616358),(1381,136905372795073),(1382,508963389050601522),(1383,1337613074693652488),(1384,15503794326),(1385,128655746277485),(1386,2892105),(1387,128106796474565),(1388,139104932921537),(1389,195719982514212),(1390,13208364209366475857993),(1391,1711436584387829820),(1392,3383679),(1393,2924853),(1394,3416405),(1395,12580949705037439189012),(1396,2793781),(1397,227806659927695040259314450457),(1398,2924885),(1399,1607831801718931476),(1400,3615944689499939045396),(1401,16980582593),(1402,9334971341736573534340),(1403,8892375584755768672392),(1404,127558852329583),(1405,9445818439364976648352),(1406,127005875314838),(1407,33249260510079333622497321),(1408,8560077473055761522824),(1409,1603343596932210761),(1410,9445818439365111021737),(1411,136904768757953),(1412,3416445),(1413,210014304714799),(1414,1053937981860438181),(1415,20737540190),(1416,140754200354985),(1417,1531292599292960773),(1418,1153045214430625999),(1419,120960574922947),(1420,169881123831858),(1421,1724940787072729136),(1422,9445818439365110866080),(1423,9445872482560639410336),(1424,210014304690223),(1425,25636233278),(1426,16711753897),(1427,120960574922953),(1428,127008492822678),(1429,140754200436937),(1430,4058562950183015301158),(1431,9335137999109827461252),(1432,15101288598),(1433,3416373),(1434,25636249679),(1435,1720433887635169342),(1436,140754200436967),(1437,94905288805022433649508378),(1438,169882936025148),(1439,927846537807249552),(1440,927840490963058740),(1441,1765453939715137602),(1442,1724931989905834016),(1443,23690330206),(1444,130857454854345),(1445,1071984270166646953),(1446,106115422937238),(1447,196820165517350),(1448,196819494158374),(1449,196819964190790),(1450,196820165517382),(1451,3121493),(1452,202317723713553),(1453,23891599365),(1454,1720435537305264190),(1455,29621818896386251586568212),(1456,37782326334113491792052260),(1457,1004408282839204007),(1458,3137893),(1459,210013633888335),(1460,13135613054937746448420),(1461,495455339551440964),(1462,1071984270166843593),(1463,139101174407316),(1464,1013416029299327112),(1465,9445602263833278406807),(1466,25569247294),(1467,139104865747039),(1468,84627500836372126210662420),(1469,136905372786881),(1470,1067476271016558792),(1471,71637488901824698408632452),(1472,8633832893362184159272),(1473,1085495069048692899),(1474,8560329682332281020552),(1475,196269402898482),(1476,136355617038435),(1477,99517010829460),(1478,169881795051556),(1479,470968576149796767899684002923542193684484),(1480,1607835650211070020),(1481,3984938123268387938377),(1482,3984960641266122113097),(1483,196271215050844),(1484,563009333626634308),(1485,4612172461069388390473),(1486,16711950529),(1487,1715922041267961876),(1488,208915598762076),(1489,13134644792563941941321),(1490,12544200348022960726041),(1491,1071983718397690025),(1492,196819762864166),(1493,11363460092572981239833),(1494,1531274456545697812),(1495,7343049350197241128486661276581930),(1496,792726452276879397),(1497,13577312604388932198473),(1498,1603343596932317252),(1499,195720653922372),(1500,127558852591727),(1501,12148047933),(1502,1711467375209980012),(1503,208915598762044),(1504,12148047893),(1505,139104932995304),(1506,1724210337328127398455371941068804),(1507,117110136316049),(1508,9335137998564702781628),(1509,1711436585126076501),(1510,1711436585058926652),(1511,1603340847549096009),(1512,13577312604388260913200),(1513,13577312605488510935113),(1514,1720503715951943774),(1515,11437260581316170539030),(1516,25637150830),(1517,196271215042620),(1518,231454446207012),(1519,1612347497383739462),(1520,486442641329111076),(1521,210563725279268),(1522,3984938119419493163028),(1523,195720318378020),(1524,7971749568271073798052581579292676),(1525,1044962120432017571),(1526,1071983718196240547),(1527,210014305083486),(1528,1531277205727518793),(1529,1391659019605147668),(1530,1603338096756564009),(1531,13135072689504123265065),(1532,208919893876828),(1533,1612349146650828835),(1534,100616052613256),(1535,12544457057050213105732),(1536,15348200029416862744649),(1537,242661940067096226279310377001),(1538,3449191),(1539,3137895),(1540,3137847),(1541,12987016787982040137801),(1542,13208364209366475661353),(1543,93090424309049696622772249),(1544,1121523314768552072),(1545,136904701452433),(1546,24092983390),(1547,210014305050718),(1548,1603340847884443689),(1549,1603343596931948585),(1550,1612350796187099206),(1551,3121505),(1552,4612122919274463854624),(1553,77380107905922523895234720),(1554,25569378398),(1555,563010433809367132),(1556,210564866080828),(1557,959366237170901128),(1558,123709756711060),(1559,3137905),(1560,4169459615996366512183),(1561,12752183335),(1562,1711436585461702748),(1563,9445818463005818880111),(1564,193132549993065123368197554182),(1565,112163609436357),(1566,3481969),(1567,16980582625),(1568,508965588275281993),(1569,12282282047),(1570,1071984270166532259),(1571,11363464597822077575204),(1572,17248821393),(1573,8892375605644878651501),(1574,1657393389933281360),(1575,16711950460),(1576,128656686538949),(1577,1818695),(1578,1891580569482674205),(1579,13171245515396144840740),(1580,15705358435),(1581,4612122917623183138869),(1582,32644797429120939409686569),(1583,102266795630643),(1584,3615976216347537907748),(1585,29622077164319030540410921),(1586,1531274456948449353),(1587,1745029),(1588,106389051217826614434390085),(1589,140754200436905),(1590,109411956125732189210689610),(1591,106115154305177),(1592,7822234728955559166084),(1593,1157531219791372454),(1594,9335065932720770252932),(1595,9335047913924214259844),(1596,131957302050973),(1597,1040435979809480854),(1598,1121495274537058363),(1599,1414163272303042586),(1600,127006345191593),(1601,9445746397716005003417),(1602,4612194985665668546608),(1603,196819964190758),(1604,72846562326919315621159088),(1605,187473309876274),(1606,1058459725174702275),(1607,14899863747),(1608,140754200109225),(1609,210013902397534),(1610,1720433888440623195),(1611,210564866211900),(1612,1044931881914916901),(1613,1711436585126076507),(1614,3984978655114875707442),(1615,1053958868621434964),(1616,14020088508102268952667),(1617,563012083009699932),(1618,4612194985665668710460),(1619,9445818464106941358256),(1620,981901275388715101),(1621,1711436585461702716),(1622,195720318181444),(1623,13577366650332568428592),(1624,1751943140833026114),(1625,93091900048575593386844185),(1626,210013230972959),(1627,210013230915615),(1628,3615944689499939160084),(1629,1013430876397371487),(1630,1711436584051974173),(1631,1711436584387518493),(1632,83419239239165634297397269),(1633,8892398125842777112708),(1634,77380144799411771899748512),(1635,1044962121103253700),(1636,111225344864161879969816645),(1637,9445818463007429746864),(1638,9445818460807802511536),(1639,9445602263833278390425),(1640,130857387548838),(1641,905316444572688534),(1642,14094393464879741386806),(1643,14094393464879741386811),(1644,1720480623255535710),(1645,105565330595899),(1646,106663500726404),(1647,1085498367583789254),(1648,1711504213547130940),(1649,1008921229322182856),(1650,1071983718196175011),(1651,131403384914083),(1652,1008928922883293336),(1653,1053942376752324662),(1654,117110941851805),(1655,3121467),(1656,1044957722989633672),(1657,778311),(1658,11437260581316170539046),(1660,37726237701609613682603340368872850858710633857028),(1661,2842965),(1662,14056842373115293614154),(1663,1711489362824749109),(1664,1603328202158407701),(1665,136905305628784),(1666,1013416031312617620),(1667,126458065084500),(1668,4058747612061388652585),(1669,1531274456545771597),(1670,13171227499348166475796),(1671,188180185373013794954013704196),(1672,3615985221895981555762),(1673,462799306858638164499079739519266533195780),(1674,1878054926186668085),(1675,193520556818449),(1677,812187196989004174504354979865),(1678,1703910586891928834940339568640004),(1679,123875410563966681466545386598760192196612),(1681,16980574314),(1682,1582216135013560243774555336785924),(1683,1657386790648406057),(1684,1008921229187940551),(1685,1396148323836420118),(1688,102762273745468080341295129),(1689,1477295581642145860),(1690,4169428084752600760393),(1691,12212086874558538317828),(1692,8855491107651666583633),(1693,15121652085187000624538223610226065412),(1694,1612347497383387177),(1695,11363460092572981370921),(1696,12752183449),(1697,1044962122177134793),(1698,12987070831177568460873),(1700,17115392637100354808231985657279463428),(1702,1878054926790713394),(1703,1878059874593038386),(1704,14899667097),(1705,126038375449184045097173028),(1706,1720437187243630647),(1707,126038375449184045097173033),(1708,5192851514010108884821016019435672),(1709,208915598377005),(1710,881506398395621404264207106084),(1711,118780540864369113610452996),(1712,208915598368813),(1713,4665206772184756009858194104090628),(1714,119989245278008415965200388),(1716,446467414680003430744182654815005625679878),(1718,778263),(1719,4259959620605636202423322158640991844914216964),(1721,871582328814331690534245572632),(1722,12986944728738130665545),(1723,14351949740946371952644),(1726,1085496718383702214),(1727,1603340845535633449),(1730,12101424440460393652249),(1733,62266099929281262238433412),(1734,77379480572492335946268831),(1736,1603350193733214249),(1737,4103490942438558604681512558470662736918396932),(1738,12544200348022356746265),(1739,131957100380271),(1740,126456723021935),(1741,1603340846676647972),(1742,1720568578212331599),(1743,10920972421984172711972),(1744,16644915299),(1745,571988448961663563937520681092),(1746,127007083389081),(1747,32341791192950138336477204),(1748,1873531533605134386),(1750,837765199746654375),(1751,14499523693536048365572),(1752,1080992568462663776),(1753,132507124949193),(1754,1477227411921223688),(1755,1477290084553793604),(1756,1080992565509873716),(1757,128654940856372),(1761,136354877792363),(1764,100615582810248),(1767,2535571091333553544242414296809476),(1769,255041340459950029028301619241),(1770,197368914526258),(1771,1531274456545533971),(1778,14462598669197799194630),(1779,12282175583),(1784,11400340052877007552520),(1785,120408737923126),(1788,12986944728737727979552),(1791,77380144848956864553558189),(1793,34897276692587550453281043164595659307010538651652),(1794,196271215050812),(1795,11363464594523139973140),(1800,1612345296749518883),(1812,98966449619093),(1815,1071983718196240559),(1818,12101392913613734617113),(1822,104575662488404121520398365),(1823,13577312605488443662409),(1825,1008928926708850846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c221acb9d11f9 0x29da0d8c4350182 0x248c49f41bf837e 0x5ac34e81bf129a) (w 0x2c8439e8b2307fa 0x2acc306860706a6 0x1dc43f4880115c2 0x19dc39288c71182)) (q (w 0x6c41b182d90392 0x6fe59e84d08363 0x26433b86950dc1 0xb640df81b10136) (w 0xd4681805d06c6 0xd603e831b1256 0x1764df8b9d139d 0x1f60d482670495))) (q (q (w 0x17618d803500b9 0x5441e486f10bd5 0x6fe16686fa8363 0x1d2c39b81b1165d) (w 0x10d605a80e48363 0x13b42f5819d0652 0x147c0d88af50706 0x27f4511874b0b16)) (q (w 0x247c4cb8a6d1482 0xe541c9805d0636 0x11f627c85428363 0x17aa268c19d0245) (w 0x13bc01d469589da 0x56c0ab85eb0246 0x6741e5827f071e 0x13e40e48da68077)))) (q (q (q (w 0x1c543898a4d14ca 0x2a4c4da80cb066e 0x2c3c10c46e18e96 0x67437d89b50d3a) (w 0x17842f5859d077a 0x2bd42c784ed0d1e 0x288c3a586e106ba 0x6c448f899714da)) (q (w 0xe4c02e82d90636 0x5061f581408363 0x6c41dec7510e19 0x18620d8c05d0636) (w 0x2c52370c52d0986 0x6744da479989ce 0xcdc46247cb878e 0x18bc5fb8a5e91b7))) (q (q (w 0x1c9434e86650dea 0x2a5c57088cd0e76 0x236c3f587e50fde 0x1d5c1b185e10b3a) (w 0xd5a1f6c3ed09de 0x1f4c546813f0fce 0x8943fd87dd0fbe 0x7245df86830442)) (q (w 0x24744ca8a330086 0x23344678725090e 0x1f943f787cd1002 0xcdc1b182d90fd6) (w 0xcdc52083ed118a 0x1740d883970da6 0xe4c3e583ed8636 0x288c02e831b0eae))))) (q (q (q (q (w 0x1fee35d86248fcf 0x1f2e51187570f95 0x1584462c7191499 0x1fbc46688cf19c2) (w 0x236e1b182d90432 0xe4c02e831b0f96 0x2d9a3e5c7e70362 0xec4da47e78b52)) (q (w 0xe2446d83ec8077 0x6c419f87210f96 0x1d5c1c989310076 0x6c439087cb0712) (w 0xee02e831b067e 0x6c600a80170079 0x2ac21c4c5f51511 0xb7417f43ed99da))) (q (q (w 0x80411c47cb817a 0xc7c14d832091b7 0x24ae0b88a769247 0x5ec0834a89895e) (w 0xbfc57485109527 0x2d3c44386d89563 0x1a8c33b829b0522 0x2a265468a88910f)) (q (w 0x1812574c59d0a51 0x235c3b88c3d1992 0x19dc679873b11aa 0x2a2a587c6a30bda) (w 0x9cc241828f0296 0x1c8c3928b590db2 0x18145ad8b4f116e 0x30145848c3d1566)))) (q (q (q (w 0x235446988d70ee2 0x22de35185ed0cee 0x12bc58ac3d10835 0x11fc2e084da967b) (w 0x181454b88c90e46 0x1db44208829167a 0x19dc5ac86d70f16 0x1cf444381710bda)) (q (w 0x1cec2578b0f0072 0x2a2223fc6a3116e 0xc9c4b644db8072 0x100427e87bd0632) (w 0x69c1c9881d0eca 0x136c5a1848303be 0xf44241814b04e6 0x2d6c5a787230e4a))) (q (q (w 0x30145848ab30c0a 0x11fc45288a30ee2 0x19dc01c8b0f095e 0x1cf4443873b0bda) (w 0x256218cc6a3116e 0x17043c5894b03ea 0x52c139877f166a 0x2acc3928b590dae)) (q (w 0x120c43e8b09114a 0x1de44448c050052 0x221c18c861116d6 0x22dc39e873b02e2) (w 0x7d633b85ed0d46 0xc662f982db1095 0x310a1e8c3691ab5 0x2d3c23fc73d03be)))))) (q (q (q (q (q (w 0x1de60e18a8289b7 0x20762f982db0f79 0x1002443cb870c09 0x1c0c17e440188ee) (w 0x1dc43f48607116f 0x17bc5c38c1a9507 0x2c3e43e88a29513 0x34c259ec84b0fe5)) (q (w 0xe1c0384b8789f2 0x3841854385870a 0x2f9e0e58be6870f 0x2a125fbc8ad1181) (w 0x240a621c3ff07ee 0x18e4430885d1ba6 0x3c006862d0c76 0x1ecc22b4cc98022))) (q (q (w 0xc4015806908a6 0x47c0ba81a280d3 0x7d443044578246 0x244a670c6350f67) (w 0x338402e4cf78c66 0x34666f883009a07 0xbfa690c8c70e49 0x17cc5424907920e)) (q (w 0x1ecc00f4d2d8be2 0xb40158dc88f67 0x315e62b8d7e9a5f 0x2172573cae70a2d) (w 0x18b431d886117ea 0x2fd6008800f001a 0x2ad4180870117e5 0xb4a5f9c1c907fa)))) (q (q (q (w 0xbc11c823d0546 0xc02033c0670056 0x1d822e2c1c90b8a 0x2ad26a3c5f10be6) (w 0x238401089391a5a 0x68a49cc1c911ce 0x20bc2204d2d81f6 0xad42658c369a97)) (q (w 0x88c22086130cca 0x1f344188a9d0c0a 0x33d43f987f710fa 0x8f261bc5ed03d2) (w 0x356e015802f059e 0x2b9442585fd0a1d 0x359e35d8db28bfb 0x1c8a286c50d0601))) (q (q (w 0xcb22fecb090bfa 0xaca6b5c1fd074e 0x2d726b8c1ff0586 0xe6465a4b5d8d52) (w 0x23ce4a488f2996b 0x203e3b5880f06d9 0x7a6bcc3d308c5 0x1c343a9870f19c2)) (q (w 0x25244358005123e 0x23ec008800f001a 0xccc26888ea99c3 0x13426bdc02d0056) (w 0x7a6c0c02d0056 0x44007800d1a06 0x14844594d0385d2 0x343888d031992))))) (q (q (q (q (w 0xc40168011001e 0x1d546bd82df06c6 0x44007800d1152 0x33262b98722805b) (w 0x23dc670802d11e5 0x2bcc457402d91f6 0x340078011005a 0x22ce63388b2805b)) (q (w 0x3c006802d1151 0x1d34582402d8022 0x319e38b88ae91e7 0x33861ce80ef063d) (w 0x2272446c3691119 0x120c3914d038e36 0x1cfa6bdc6811afe 0xc7e1ce831f02de))) (q (q (w 0x2aa26c1c6b10f15 0x18e42294d878d42 0x2ae455a841310f2 0x44007800d0392) (w 0x17b406580310056 0x356a018c1f51236 0xc447788798c76 0x2052018c1f51236)) (q (w 0x15ac2b0890f1662 0x231c190872301d6 0x343f287e90fe2 0x243a48dc011001e) (w 0x144255cc56b160e 0x1c8c46388531a26 0x246c18081c31572 0x19dc483836b06d2)))) (q (q (q (w 0x8e46ad81df003e 0x84006802f0c6a 0x23840158011001e 0x32c19982d711ce) (w 0x6440878b229573 0x1dac54687b914ee 0x7941b5856b0ae6 0x246c1e889070e46)) (q (w 0x2b8447388e10042 0x1fa446387ed0f52 0xc043f287f119c2 0xb5c19980cb0392) (w 0x43c3368d02821f 0xc44898ab910ba 0xb448f886d10d6 0x3c0068011005e))) (q (q (w 0x1d4c595403191ee 0x1a40fa8cf6821f 0x346c0810f003e 0x373a0f2c011001e) (w 0x17cc2f880cd018a 0x72455a8bf31afe 0x239c47080210662 0x243a3dcc3fd05ae)) (q (w 0x1c0453a856b1b02 0x21e400f86770c0a 0x240c1fe87b911de 0x23dc01888eb03ca) (w 0xb448f886d10d6 0x3c0068011005e 0x243c6c088ea8063 0x1c8c489856b1572))))))) (q (q (q (q (q (q (w 0x21e400f867703ea 0x1ee6008800f001a 0x1c8c2fd839b1b51 0x3604487856b196e) (w 0x334065836911d6 0xcc40e4830105fa 0x1fbc46487b910ba 0x2a5c43e8ae110ee)) (q (w 0xc443d8883110a 0xb5c47388e10042 0x247c436886b11ee 0x34008802f005a) (w 0x18cc3d94021801e 0x44007800d0c72 0x4401088b28063 0x1712010c00f001a))) (q (q (w 0x2e3418045c58196 0xb40108c668bf7 0x86008800f001a 0x16b2016c715115d) (w 0x1c3a2d6c73f1646 0x1c4c44e47b38c6a 0x7ce3e281f28f73 0x1b7a470c4af0c21)) (q (w 0x8447f48e789b2 0x13e42b085108043 0x244e2b0872691ef 0x246e2e784a509b9) (w 0x212a55cc4a309bd 0x178a5c6c2e309fa 0x6741e14cf7832e 0x344e156820c9a07)))) (q (q (q (w 0xb4a6c4c0fd1699 0x59439f42d3854a 0x18d446d416382c6 0x84015802f02cb) (w 0x181433387b88057 0x2e8c1fe802f915e 0x18ec31f801f1206 0xac43085ed10fa)) (q (w 0x1ee6008800d001e 0x22ba46dcd5b11fd 0x7c03381f515b2 0x32043dc886111b6) (w 0x247c008800f001a 0x2da448140678042 0x2b9443e81e50ad6 0x216c6338d81121e))) (q (q (w 0x23ac6c0890f0002 0x217419b81c91162 0x247c4a4886b00ce 0x6007800d0022) (w 0xcdc4758d810009 0x1d2438587b910ba 0x34008894910d6 0x1c6440a4067801e)) (q (w 0x233c5df8561113a 0x23ec03388af06c6 0x252443580210742 0x3c0068011123e) (w 0x82000c8ff0002 0x1a8c26d40679a5e 0xac43c8861003e 0x219419b88ef1162))))) (q (q (q (q (w 0x2224469806703cb 0x247c4a4886b0002 0x84008800f001a 0x2b8460281e48003) (w 0x252443580211182 0x4400088c7123e 0x22cc033800f001a 0x6008800f001a)) (q (w 0x1822010c4170879 0x1cf20f2c3f10be2 0xc9c1c984db8d5a 0x19c47547b983be) (w 0x252443587050b8a 0x216e007800d0022 0x2ad244ec70f123d 0x22c60e48bf30e06))) (q (q (w 0x2052017cba3005d 0xb62ab856b005a 0x19c43280cb0a2e 0x252443588830eea) (w 0xff4007800d0022 0x218400f85ed005e 0x34008802b10f2 0xae1fe890f001e)) (q (w 0x334062867b1271 0x2fd44588d7f003e 0xff4008800f001a 0x1dd4016850e805f) (w 0x217442d802f1106 0x252443583fd0056 0x243c007800d0022 0x3c0068b9d1166)))) (q (q (q (w 0x240c47f80010022 0x1bcc3ac4001913a 0x22a2015c3c70786 0x44007800d0002) (w 0x23fc579891e8003 0x44007800d115e 0x23fc087891e801b 0x1d54034400f8002)) (q (w 0x3c48f80310e22 0x6006800111fe 0x1cfa006c1f5003d 0xb6462e400f8b56) (w 0x7e02180208023 0x861fe8aef1161 0x179a016c6311695 0x2ae421e402f8dca))) (q (q (w 0x2aea018c0431b0a 0x32c010406787ae 0x70c16d830080d3 0x1bce1d08c8087af) (w 0x71c40ac1c11509 0x79c6cf861290b7 0x2acc45a881490bb 0xffc1fb8778902b)) (q (w 0x219626c8c308ef3 0xed2435c4a51255 0x54418548798656 0x1c5c43c83c4913b) (w 0xc2243cc74d06fe 0x21e416782cd03ae 0x21c01f803d0112 0x68243cc00106fe)))))) (q (q (q (q (q (w 0x1c5c1da48b382aa 0x236e1bf83c4916b 0x22d244ec37f1139 0x446d80870112) (w 0x401f803d0656 0x8b438588a891b7 0x224184827d05a2 0x236c43c837f0002)) (q (w 0x22a60a883c290f3 0x22c38a85bd0a61 0x4043803d0082 0x96e13d825a91b7) (w 0x21e643c874f11b5 0x207a46dc4990815 0x32fc1ea856f0ad6 0x207e584884b0e46))) (q (q (w 0x1c2345c0010d15 0x457a40718002 0x23be0008b2e91d7 0x31c247dc00116fd) (w 0x466148ff8002 0x243e0008c749207 0x234248fc00118ed 0x402048d18002)) (q (w 0x24ae0008cdc8083 0x22a01fc001007d 0x401e408b8002 0x21e0008086807b) (w 0x362a044c0010111 0x46d149398002 0x6c600081b09293 0xfb21c2c0010709)))) (q (q (q (w 0x17fc45b40018002 0xa4013860c87db 0x13bc3ab85ea950b 0x1d3416786fe9577) (w 0x2b440c0810695df 0x50c5474af594fe 0x35142e385c9099a 0x2cbe3408bce899b)) (q (w 0x18c45a5c1ff0c49 0x1fa445b860896d3 0x4fc09648b78ee2 0x4b62a3854102d2) (w 0x4ca5bfc0b50a3d 0x154c38e8173029a 0x2e8e27f8d64829b 0x2f3e24d815b00e1))) (q (q (w 0xac41da808f0d99 0x2fd640c88d897e7 0x2c2a633c5ff1095 0xde40384b0b8522) (w 0x6c073437786ee 0xcac689832898e3 0x27ac69e8a0c98eb 0x330e333865898ef)) (q (w 0x1bda66ec3830d15 0x2c341844d13859e 0xd6c1e1871b0542 0x1ac185814f02a2) (w 0x7d44c942a18742 0x38428f4b0d9336 0x356e2b58b9a9a5f 0xff436b8b0f0c09))))) (q (q (q (q (w 0x15ac61a4d6589b2 0x36062b08722986b 0x13726c5c6771731 0x1a043914d8f9086) (w 0x369e33686069b47 0x23fa6d5c18b0b91 0x2f926dec30d016a 0x12cc36b4dbf8196)) (q (w 0x9bc36c4dc1894a 0x1cf2137c67f0e4a 0x371e3558dc58736 0xfe62b983f90a1d) (w 0x24c26e4c5750e4d 0x84411949319892 0x249c38781db0c6a 0x102c00e83e30a5a))) (q (q (w 0x18c032851b0a3e 0x1cc4050809d0106 0x249e1f3840c80c7 0x8f411d81b503b5) (w 0x264c3a2888a9893 0x19ec3bf488b8d46 0x37360da81d69b97 0x373e1ae81bd0611)) (q (w 0x19b42f78bbf0c0e 0x264c3168c4a9ba3 0x16946fc4c4b8cee 0x18e46ad897a9ba7) (w 0x1d4c37d86fd0cca 0x1a8c44589931336 0x261c05180a10d3a 0x28e2f689771262)))) (q (q (q (w 0xd74445cc290e79 0x27c1e583cd0726 0x15ac4c987530142 0x25dc498898703ea) (w 0x2bcc4cd40a38146 0x28e4bb80a31bb3 0xf341ba805d12e5 0x2b045a080a1013e)) (q (w 0x2c4404280830102 0x28c4c589770e92 0x262c4bb87491672 0x32b428740a18146) (w 0x304c4bd497387fa 0x231c3b8885312e6 0x266c625856b0e46 0x261c051898b0142))) (q (q (w 0x7d46ec40a19262 0x304c4c5810f1326 0x1d4c58640a392ee 0x3924b9c9770e92) (w 0x6c45d4ac18036 0x262c4b9870c9177 0x2f4410d811092e7 0x1eac45280eb0c1a)) (q (w 0x20d4417852d10fa 0x102c6c2842b105a 0x147c28d80bb07d6 0x258c31a89670086) (w 0x2844bf8bc70e1e 0x266c62580650e62 0x261c26c89730e92 0x25dc3a989931262)))))))) (q (q (q (q (q (q (q (w 0x343210dc0a312f6 0x259c0e48d7f0662 0x2ff44b7806305ae 0x2ec07283eb0212) (w 0x274030851f0a36 0x19439888bb013e 0x21404180811682 0x1d2410d899b1896)) (q (w 0x25fc4bb89730e1a 0x1864cb80a30142 0x1adc39e829b190d 0x2ec1ae830a80c7) (w 0x17cc0d3860680cb 0x20e07781128103 0x2161fe856b1b15 0x103a04ec2d70641))) (q (q (w 0x7e4193409f803a 0x28e0db81d68143 0x7246bf8ae3188d 0x17b46ad40ef8662) (w 0x86e1b18724834f 0x2d9a14dc0e10619 0xccc17f43218b4a 0xd8c48347318196)) (q (w 0x22ee546886a906b 0x23fc6de801918e9 0x258e00c80e49263 0x171a4b3c0fd0655) (w 0x33d24b7c5a10ab6 0x2f641934973872a 0x24e600a893892ef 0x297a4bdc061167d)))) (q (q (q (w 0x23424bfc9cf0402 0x1840098017002a 0x21824c5cb6d130f 0x18400a8013002e) (w 0x264e05c8a9290c3 0x249a0dbc1b704b5 0xa9c6d6425b897a 0x9061358240924f)) (q (w 0x21aa135c3d30801 0x1b0c5b443d38136 0x21ae2fa8bde8803 0x358a4cbc5ef1985) (w 0x25c61c499b9222 0x2a4e01b8d48812f 0x1de202ec2e900b9 0x9c42d4779804e))) (q (q (w 0x2c362f68b9a90b7 0x1b2a01dc2130075 0x2f9a364c6c90122 0x192c4af46cb8ce2) (w 0x16174800492bf 0xd22e2c3370b89 0xba401d40358426 0x2cfe65487228077)) (q (w 0x14aa49cc0611271 0xabc49c4b41820a 0x2db6025823a96d3 0x2a925cdc04b0479) (w 0x12442074bc782fe 0x22ba5ecc45308aa 0x18400a80170026 0x2f7e0fe8326915f))))) (q (q (q (q (w 0x13d25f3cdd51839 0x2912609c4b50912 0x30e66548a390ac2 0x6c2625c5ed0c09) (w 0x4ca654c0610026 0x19dc5074cad8172 0x35260e489bc9987 0x274a6adcbf70e45)) (q (w 0x256a6b1c9d505be 0x824193495b8bde 0xa7c256889e9b5b 0x205c39f873b0a82) (w 0x130c4bd489f95c2 0x37666128ba09bab 0x376e42588d30e85 0x8243124ddd872a))) (q (q (w 0x37861fe8b6a9bbf 0x2e6211cc1fb0471 0x2e6633685ef0ad6 0x1bea6f1c13b10cd) (w 0x1842ec819b1206 0x37a60fa89e48bb3 0x29d26f5c31b13a9 0x37be6c58ded8e02)) (q (w 0x37c61ca82df0645 0x338a6fac8d31501 0x4040434ce3896a 0x37de16683cc8203) (w 0x1dfa6fcc63d0dfd 0x6742f44dfb8fa6 0x38063ab8d129bfb 0x2db2704c1f513d1)))) (q (q (q (w 0xd1c2a14b6d8c7a 0x108c2944e0b8e4e 0x383e0a8819e9c1b 0x384e2f286ef0bc5) (w 0xcba656c17b1959 0x18dc564432f8206 0x385631a86249593 0xf9e25e83e708dd)) (q (w 0x382225ec75318d5 0x12f44f2870d0e92 0x321a704c7b313c2 0x38663a08e17980e) (w 0x1c270dc0b51179 0x387603085890b1a 0x41a70fc2af0415 0x388e2958e21816a))) (q (q (w 0xcac3148bc70c49 0x1b8c0174bc780c2 0x38962b58ba0805f 0xc42713c0dd0615) (w 0x38b61438e2b850a 0x38c6141815b0719 0x1841c3830d0002 0xdde03083769c67)) (q (w 0x13ca595c7511655 0x38de2f285e90926 0x369a71cc28303b5 0x3847194da78bde) (w 0x38ee0a983869c67 0x1842c3858300e1 0x1b0421286269c83 0x13f453d4e458c5e)))))) (q (q (q (q (q (w 0x9dc4074e4789f6 0x1a2e030868a9c93 0x2a92038c06100e1 0x1840274aa580c2) (w 0x136030804c809f 0x23ba475c06111d5 0x18447d48ef80c2 0x240e030890291f7)) (q (w 0x247a487c061121d 0x18400b491f80c2 0x4e0308012802f 0x252200ac0610029) (w 0x1840d8494980c2 0xe1603083848363 0x2f3a000c0610001 0x18466e4bcf80c2))) (q (q (w 0x33761d0832680c3 0x1c2725c45d151d 0x521b8c37306e2 0xd1432d425984b2) (w 0x2354469878d0f7a 0x39362c68902868b 0x30563568c151751 0x1c2727c1f9007d)) (q (w 0xdec0384e5181be 0x237c4bd4e5386fa 0x259c07e8d4118de 0x2bbe3188aee9cab) (w 0x172a6c1c6b31b05 0x387428f4b47968e 0xb4613e82d09caf 0x396631282091315)))) (q (q (q (w 0x75a72dcb091935 0x23fe47f80e700d6 0x1b40a884f30bc5 0x10f455c84409cbb) (w 0x8244a48530887b 0x10b400980409573 0x1f043c14e5f8856 0x1b043618ca88f83)) (q (w 0x1b1c3628ca89cc3 0xc94730862a9cc7 0x399e00a8e5e9ccb 0xe9c734cca90655) (w 0x1bea735c3a912f6 0x12e44a04e6d854a 0x2f1c6404e6f94fe 0x39ce10086311ce3))) (q (q (w 0x399a73ac42b0c55 0x399e21683a9074e 0x18ac36086c30029 0x39e621580409cef) (w 0x8ca73dc2011591 0x174c28d4e7d8586 0x148449980e49cff 0x86c67783529d03)) (q (w 0x8241974e8386c6 0x231c7124e858026 0x347e0938d1e9d0f 0x22b2744c1d50621) (w 0x13bc2f44e8b85ce 0x3a3e24b8e529d1b 0x8ea11cc1d10471 0xf2a748c2cf0c62))))) (q (q (q (q (w 0x3a561618e93874e 0x17aa5f3c5f517cd 0x1a5274bc491092e 0x5bc08946958eae) (w 0x37f2089c18b0b92 0x1bc1c7416f8eae 0x15845234dfd80da 0x383c2f14e9994c2)) (q (w 0x29ac4c18a669c1f 0x3a764a9860c9d37 0x183274fcb650c09 0x1cfc750c8d50ee2) (w 0x3a9616482889d47 0x3a9e5338c1514c1 0x3aa652e8c1514c5 0x2992755c1e91829))) (q (q (w 0x1822756c77112be 0x370c5324eaf8ee2 0x136c5b2895e9b87 0x3ac65328a5f14da) (w 0x29b2759c95f143d 0x1cfa75aca6512b6 0x31647574eb791aa 0x16e42a94eaf9d6e)) (q (w 0x14a275cc1331d6f 0x394c1844ebb888a 0x3afe60a8a3a9d7b 0x3a2760c5f50c25) (w 0x3a608f812102a2 0x2cea5dbcbb714cd 0x254c3024ec385b2 0x3b145db8a6a9d8b)))) (q (q (q (w 0x1b42458eb8976f 0x1c7400e80190816 0xc6c509448b811e 0x53e0a781329d73) (w 0x3af407181d300e1 0x3b1e0fa8a0e9d8b 0x3ae675c831b1416 0x122c22285b90a51)) (q (w 0x25ec15481ba8917 0x5f42a94ec9802a 0x3b267648ecb8306 0x21ea766c01d00a1) (w 0x3b3e3048ac39586 0x16740de83931d5d 0x1bea768c2b119ca 0x3b4400a4ed38eae))) (q (q (w 0x3b561c98eb09da3 0x4cc2a987191da1 0x3b2c0368ec90032 0x741f5840f0716) (w 0x3b2e2458ecd088a 0x34f2766c03513cd 0x199c5354ed1980e 0x2eda76bc95314ce)) (q (w 0x316439f88d50ee2 0x3b2a76cc59d176f 0x95c0dd4ecb8e3a 0x29b43b88da69db7) (w 0xe4c39f88d514ca 0x3a7474d4edd837a 0x3b7e39f88d50ee2 0x3b7a76ec7151db9))))))) (q (q (q (q (q (q (w 0x1c542ce8edd0c5a 0x3b2409981bd0aa6 0xe4c1f5840b00da 0x3144046801d0032) (w 0x111467241338916 0x147a099c2b10266 0x3aba764c553029e 0x4cc1c983eb0b3a)) (q (w 0x642458c511d92 0xab415481bb037a 0x4ce38c8ecb011a 0x5f42a9871918a1) (w 0x4cc00a4ec98306 0xa22099c48b1d92 0x1c74099448b83a6 0x11141f180508267))) (q (q (w 0x1b4037838c9d97 0x11242488410871b 0xe4c1f58eb09dbb 0x3b2c15682b10c56) (w 0x7d45344edf8e2a 0x3b8e18d8a009dc3 0x1bc1c681d70612 0x1bec20887530ea2)) (q (w 0x3b7409986390c76 0x3b7c38a82b1054a 0x3b963af870c9dbf 0x29aa773c9530e49) (w 0x14a25daca67176a 0x3b7c1f58ed91d96 0x3b2c1c987150c56 0x1c1a76fc2ad0562)))) (q (q (q (w 0x53a59dcb3b1016 0x1d3437d40b7816e 0x29b47128a56829f 0x234c5848a4114ca) (w 0x3ba62ce85b10e7e 0xe4c774897b1cd1 0x5a734c183076a 0x154c0c180510b72)) (q (w 0x32a2774cedf0716 0x18cc31f8c751d6e 0x60c1da8e691dd2 0x3b7c1c581330aa6) (w 0x39a42a885289cd3 0x3ad22a8c7151d96 0x7a41c44e699586 0x7660ec82889d6b))) (q (q (w 0x13c22a8c71d0aa1 0x298276fc4490922 0x2842774ca670d5a 0x2dc28f4eeb8636) (w 0x2346288eed8aa6 0x3b22777c5510122 0x2b0c7594ec9811e 0x1bec3ae862d144a)) (q (w 0x16bc2ce83eb1dbe 0xa9477783930122 0x1d7676483b30562 0x2b0e31585270655) (w 0x101429681030111 0x1c343204eb3888a 0x16bc3af8ac31d66 0xac41568eef0eba))))) (q (q (q (q (w 0x3b2409983b3075e 0x3994298475d8aa2 0x10a40204ac39cbe 0x14ac2948ca90206) (w 0xfac5618ed49ccb 0x2b0e4c78ec9074e 0x3ace00b80131255 0x2b0c76ac5b91cd5)) (q (w 0x3baa561c75d0266 0x18ac1f1804101b6 0x3b3a778c6310a3e 0x388408c8233037a) (w 0xfac30c86470a5a 0xa9415680910726 0x2d40444ecf98b2 0x3bce22284050a5a))) (q (q (w 0xac4778851f1d9e 0x167476483b5055a 0x8cc0de8eae9d9f 0x1bec3a98ece9d5f) (w 0xac41528eef1dbe 0x4cc56183b50122 0x16bc3ae85511d92 0x3b2456183b51dde)) (q (w 0xe9c7648e649587 0x35266a489d49d9f 0x3b547674edf8636 0x36c73c852c9d9f) (w 0x3b56697851f1c42 0xf34027811b0a3d 0x3b9c0de835d0466 0x234c3b88b091d3a)))) (q (q (q (w 0xe4c324873f11aa 0x1d641da82a5055a 0x2dfc568411b9d36 0x2dfc757864296ff) (w 0x46c22584050112 0xa94156839307d6 0x16747648ecf076a 0x3b5476f8ea28237)) (q (w 0x2dfe2ce8ed70c6a 0x46411981bd1d45 0x191430c852d1c42 0x3b5c1c983eb16fe) (w 0x147c2ce82a5055a 0x147c77983b50122 0x3b2476783b50236 0xfac2ce8e688237))) (q (q (w 0xed4777811b173a 0xe4c3ae8ac31d9e 0x1c542a88ec90266 0x4ce35687428237) (w 0xd4a08dc71d0235 0x154650889e705b2 0x294c4fa8eb5138d 0x27a23aeca5514a2)) (q (w 0x2b0e50989d1006a 0x2dfe5088ecd139d 0x26f24c3c6cd130d 0x3a0a63bca0b18ee) (w 0x34f44e84e8385b2 0x3a7653389ff14c2 0x3abe5368ee114bd 0x287a08dc7190235)))))) (q (q (q (q (q (w 0x10e443d4ec98cda 0x3b3e166814e9d9b 0x3b7e5368d8b14d1 0x14a2770c0910769) (w 0x3bc624b8eef95ae 0x394c1854ef38236 0xac47364ef59dd6 0x46c2a58ef29cdb)) (q (w 0x3bce1b189d68237 0x276a770c08f1dc1 0x18aa77bca0500ba 0x16e44bd80170562) (w 0x233c4f34ef98306 0x5fc6544efb9422 0x3b7e62c8ede9dfb 0x14a277fc63d0815))) (q (q (w 0x18e42054ef99df2 0x3c0e6058a149e03 0x3c1652e86ad14c5 0x3c1435186a114b5) (w 0x3c1e5d08a1e9e0b 0x27a2784c57b085d 0xe547584f0b8392 0x3bb2758ca1113fa)) (q (w 0x3bb62a985e302e6 0x4c107825f0565 0x53426481730032 0x103c1c5806f0aa6) (w 0x3b1406d803c82e7 0x255a12fc329041f 0x2832264c9f919d6 0x1ab45404ceb92b6)))) (q (q (q (w 0x284c5308a6713fe 0x3c3e656852a9e1b 0xf94205855300da 0x1782789cebb1e23) (w 0x3bfc77a4f158892 0x125c21785191e12 0x39da77aca231e26 0x24ac1038c7b0a4e)) (q (w 0x39de2dc85bb1d0a 0x33ae264839519d5 0x28444fe83951cd1 0x16743238e771cd3) (w 0x2f7c0d84e7787d6 0x16ec206852d0206 0x39dc3188eb10b72 0x3ab47434e7787d6))) (q (q (w 0x29945368a571482 0x97c5114e8587d6 0x3a14204851f1dd6 0x18bc31e8eb10a96) (w 0x3bd408d83eb1cee 0x32a4101892a84bf 0x16ec296892f1cef 0x2d944ab4e858b72)) (q (w 0x1b0c1638ed29d0f 0x3bd42d7825e9d5b 0x39dc194425f8e2a 0x317e62f8d629cef) (w 0x14b46b1c0b51255 0x3bfe1b183569deb 0x394c038848b010d 0x2aea789c0e301b6))))) (q (q (q (q (w 0x1c6412f4f17832e 0x18ac5c588d084bf 0x192422288bd0032 0x3adc00a4f198c86) (w 0x32b409040b7816e 0xe2c2258553029a 0x6040bc8120829b 0x39c67280b7029a)) (q (w 0xe2c217844b11a2 0x2de222840f00da 0x3c6405b80191de9 0x2dfc32484450c86) (w 0x53675d8648816f 0x6ec0de8ea10e75 0xfac2ce8ed71256 0xe2c00c8e1a8717))) (q (q (w 0x131c36682ab0a5a 0x1a743248445029a 0xe2e32180b70c3a 0x339c01e832f1cd1) (w 0x16ec2dc859d130e 0x11141f58ebb0a5a 0x774321861d0c92 0x103c03780b70716)) (q (w 0x7765f688d0816f 0x2bd40ee861d064d 0x152c28f8d2f01b6 0x19242228643029a) (w 0x1304628414d816e 0xcbe0e981ba83bb 0x82a1c5c14d1dd5 0x39400c80b50652)))) (q (q (q (w 0x1d6c0cd8091033a 0x3bb478a85e318a2 0x82473444c18892 0x16cc2d889870c3b) (w 0x19241f584c10b3a 0xc9c73444c18c86 0x18ac0ee8eed0b3a 0xe2c7848c2d0982)) (q (w 0x111432183eb029a 0x46c05b86490892 0x18dc76f40b784be 0x5362aa84970816) (w 0x7e401f80b50619 0x77619483270452 0x8a62948e851d61 0x3c141c5ce9f0e75))) (q (q (w 0x3b2c1f582288983 0x154a114c0510c6e 0x2d9467545b39e1e 0x16746408e688eb7) (w 0x19061f586411e22 0x2894468c1f51441 0x2d47274af5943a 0x27ea656c329064e)) (q (w 0x93c0dd4ce583ea 0x388406f8071039e 0x2d40d881f71d0a 0x14b42dd85b91dea) (w 0x1114204851f0a52 0x14a20d8c2290c82 0x75418441cf8b5e 0x2dc0a681b08453))))))))) (q (q (q (q (q (q (q (q (w 0x2de12f811b07d6 0x27920a6ca730435 0x320d8ca0f119e 0x4c4578861002a) (w 0x282c4a789f6801b 0x27ec4a78a0e849f 0x2942127c24f0d46 0x1c6405b425f8ad6)) (q (w 0x111616f89fc816f 0x2da0e6c7c10399 0x345c4c240b78e2a 0xd4c14b824a8c83) (w 0x9c436b47c186ae 0x9fc1c742718dbe 0x22be6cc8a2090c3 0xfe01e803f0659))) (q (q (w 0x1cea196cbef141d 0x15ac502424f849e 0xf2675ca131412 0x1744f140b98172) (w 0x1744f24d99941a 0xcb45064e1b941e 0x19a436c432d99ae 0x3a86261840c9c9f)) (q (w 0x3ade50f86ad1439 0x3c3276fcd411261 0x1cea74ece9d180e 0x3bcc50048af915e) (w 0x97c5304f0d8e4e 0x29ac2b58a5484bf 0x97e12f8a3a9e1f 0x16e4710840d0a59)))) (q (q (q (w 0x3c562d98f118b76 0x153c04784b51c1d 0x1744eb44b598a2 0x16bc776454f9402) (w 0x38a4788855298a3 0x37341c683089c1f 0x3c460378327173a 0x5ce21781730bc5)) (q (w 0x167476c875b0659 0x1c643648e9d02e6 0x103c788806f05aa 0x3b7408d8b9d07d6) (w 0x18cc31f86391d96 0x3b7a0b9c0b700a2 0x31da364c3271b9a 0x301457084c91502))) (q (q (w 0x132646388c10ee2 0x25b449a85a51a49 0x335c39e875d11ea 0x21ec5708ab71502) (w 0x33ac0a583650c0a 0x3c142648ee70e46 0x1c6476b8c591d3a 0xfac239806f0d92)) (q (w 0x18e4207811b02e6 0x2dc02886330c7e 0x18fc31c854e82e7 0x2e740b980b700a2) (w 0x18cc0b98eb9016e 0x2dc02886390c7e 0x3bb42ce838a80a3 0x3b5c62c8f05096a))))) (q (q (q (q (w 0x34bc22483eb0e32 0x2e740288c2d1e12 0x2dc31f854f016e 0x31420b9c0b7173a) (w 0xe2e1f2840b0922 0xef40288f0902e6 0x3a1c6cc4173816e 0x18d46d68cd9081f)) (q (w 0x112631687191dae 0xe2a207c40f0659 0x14478481730c66 0x3b9405b4173816e) (w 0x3c4c0d0438b82e6 0xc2413d827d0786 0x147c69780e300e2 0x102472981730236))) (q (q (w 0x3225ac38b00a2 0x226044808b010e 0x1464720831103a6 0x18fc72988bf096a) (w 0xe2c0288409016e 0x5cc05b863f1d72 0x34bc0ee8f148117 0x1b424b86450a3e)) (q (w 0xf0a0eec3e50816 0xb0c296838b822e 0x16ec2dc800d081a 0x147c6568e0f0b66) (w 0x7746fe8ee50c8a 0xf94205806d092e 0x2dc028811b0116 0x3a14083408b82e6)))) (q (q (q (w 0x16ec2dc840d0a5a 0xe1c28f80db0b66 0x125c03683e5071a 0x77631c8f01131e) (w 0x18ec0ee898f1dc5 0x2dc028811b0116 0x373c306408b82e6 0x234c3b88b091dce)) (q (w 0x2ef20eec32d11aa 0x1dc4584860d037a 0x10ea25ac8d511a6 0x26dc52c84d90086) (w 0x20bc51a8a6b13a2 0x104c19688d5096a 0x81419381070a5a 0x16e4495859d130e))) (q (q (w 0x1c6476b85b30b76 0xfac28f8d2f01b6 0x1b424b862d0c6a 0xcb631983e50816) (w 0xca419382071ac5 0x16cc2ce840e8877 0x147c38c8ed70876 0x102c0368497065a)) (q (w 0x18cc316863507ca 0xfac02881730116 0x14638a80b70236 0x257a045cedb0029) (w 0x15ac51e40b797b6 0xcb61b7838682e7 0x28fa028c71d00a1 0x1a84535443b9e1e)))))) (q (q (q (q (q (w 0x132678589d0896b 0x18aa2a7cf051849 0x2c6a2d9c4c3098e 0x29b23aecbef0d42) (w 0x1cea05bca65016e 0x3b9c5da48bf9e0a 0x235446987711612 0x24d662c8f050e76)) (q (w 0x261e25c84c70df5 0x28825dac1c9139d 0x270a5deca1f17de 0x35925edc9db0392) (w 0x1cea616c5ef0d42 0xb1c00b4c519d6e 0xac3ab85b10792 0x5c5ef8eb08057))) (q (q (w 0x1c6432385b90b76 0x1b0c30e862a8b63 0x16c42dc85bb002e 0xfac38c859d07c6) (w 0x16c6028871d0236 0x29c445e815119d1 0x394c2dd802b1d62 0x100c1f1801d0236)) (q (w 0x1c64317863d1dd6 0x16bc2d88a2307d6 0x39a2015c71d00a2 0x2f7c32145b19b5a) (w 0x16c230ec7191d62 0x16ec00b861d0b3a 0xfac38c802b0b72 0x1c5438e80510236)))) (q (q (q (w 0x16c64ad8a248057 0x14a230ec5ef14cd 0x144015864387c6 0x287c5b285b08057) (w 0x18b42ce83eb18a2 0x16c60158719131e 0x16c24adc2c70791 0x35fc4e545b18e2a)) (q (w 0xd7449a4b6592ae 0x2d944ab89e2926b 0x130662c84c093c7 0x29620b9c17314a5) (w 0x299c51a8a43185a 0x30b6319893c96cb 0x5a63bc4c70d99 0xc9a656c5b90b76))) (q (q (w 0x3b5c2074cd7841a 0x19146d68ed5081f 0xe2c0834ce9811a 0x24d40468bdf0586) (w 0x33a431a870d0ebe 0x10142d7851f0a5a 0xf8c00e801b07d6 0x11221c5ccad0b3a)) (q (w 0x75c5ce838d0612 0x1302224c06f0c8a 0xfac20884490c6a 0x2e7457a44119dae) (w 0x7420886330893 0x10461c58cad0b3a 0x130676b8b6514d5 0x3b5c6d681dd081d))))) (q (q (q (q (w 0x22fa0eec6450982 0x13045db840f8eb6 0xfac0ee863517be 0x2edc2078e9c83bb) (w 0x1ac07388bc881f 0x103c07e8eb90d92 0x77431f86330a5a 0xfac656838b0822)) (q (w 0xf8c00e801b0236 0x167402887190056 0x1c54321871d0b62 0x1462a5802b80a2) (w 0x29b45088363016d 0x29cc6d340b793ce 0xaac153862a8237 0x27ec0f48ea883bb))) (q (q (w 0x14ba1c5c9cd14ba 0x3bc2207c041007a 0x289a015c02b00a2 0x2992028ca3909b2) (w 0xaf2208ca5f10d6 0x1c9a2d8c78b0fba 0x15ec28d464386d2 0x1d6e1d1895a8d93)) (q (w 0x22fe2f083c10bc5 0xfa249acb091955 0xce439e495b883e 0x2d96782873c8673) (w 0x1c25dbc8391bc9 0xb641a84cad88e6 0x30144354ce986c6 0x373e6e084af114a)))) (q (q (q (w 0x2802707c89711ad 0x2a044fd4cdb99b6 0x34e436b4e69941e 0x148a69cca6314a6) (w 0x39ac1944e8581b6 0x27fc4328a589d0f 0x10620f804090cb 0xd1646983451269)) (q (w 0x369a23fc47f1d81 0x1ee45d449358392 0x1cea3dcc88911a6 0x2224469886b19e6) (w 0x13bc2f04e9d8d5a 0x3ade1ba87369d63 0x3a363ab819d1d19 0xf6e25783db0835))) (q (q (w 0x374643e8b091ba1 0x52c2548d371af1 0x2efc553848304e6 0x1dc46ec8da712be) (w 0x234c3c68b0911aa 0x12ac6bc4d378e76 0xffc34086049d97 0x28e13d80a29dab)) (q (w 0x37226d1c56f1b45 0xdc30a4dc986d6 0x1a240df40378072 0x3b6624386048073) (w 0x3b6e0f386b7190d 0x107c735892f1ced 0x17641e44e778846 0x3b7635f82c70746))))))) (q (q (q (q (q (q (w 0x1372453c575114d 0x245c69244dd9082 0x128e25186109dbf 0x2f2a245c2550915) (w 0x1a0476a8ee394e6 0x36443418ee29dd7 0xfdc2ba88149dc7 0x2e344af8ed51742)) (q (w 0x34f4444887d1612 0x1ee240ac66d0bda 0x20544fe87b99ba2 0x25644ca8a5f14ca) (w 0x53460c4b8d923a 0x1c745088b8d13ce 0x299433689cf14be 0x10420a6ca4114da))) (q (q (w 0x247469b873b180e 0x297c53286ad132a 0x2e845848e9c971b 0x3aec532851b0aaa) (w 0x1c645c6859d029a 0x297c323853314da 0x564188414d8e2a 0x34de0ce83cc980f)) (q (w 0x1dfa75dc75715f5 0x3345e24eed87a2 0x27f25e2c5170a1e 0x2a040ef8393064e) (w 0x22244698ba90e7a 0x29b438e8a111ba2 0xf42778ca5f0d5a 0x118a780c6cb14e6)))) (q (q (q (w 0x196439e84af176e 0x301444b8ae10822 0xfc446388c91182 0x284405b821b07f6) (w 0x1ab477889e70e3a 0x17b438c8a650cda 0x265452f8a3314da 0x53431e853312b2)) (q (w 0x1d5c72983c4816f 0x358476f414d859e 0x2ede17a85128823 0x29b276fc1c30f81) (w 0x14cc05b8719171a 0x282416c89de816f 0x284497803e971b 0x2de38a80b6807f))) (q (q (w 0x39a778c1d50465 0x35744254f098032 0x1cda6aec87d1666 0x1762785c6910702) (w 0x22b22ecc2c70d7e 0x35744444f1185b2 0x17b40e483311a7a 0x60c6c64f1385ae)) (q (w 0x35dc74587609b1b 0x3af278ac77f1d17 0x8a278cc07103aa 0x664477437b86f6) (w 0x3c6e3a68737079a 0x34278ec3a717bd 0x7d45214f1f8152 0x54c1854f21947e))))) (q (q (q (q (w 0x9e41194f2382a2 0x3c9e0fb8e7c9e4b 0x3c1205bc0b71d5d 0x3a3c1c34f298e32) (w 0x2952747ca6f1a5e 0x8a40384f2b83ea 0x38b67168e409e5b 0x2c2439282f1103d)) (q (w 0x16e42dd897a903f 0x3cbe6a889671a82 0x3cc6141827f0465 0x3cce15381b90421) (w 0x17b455987790c09 0x2de38a80b69e6b 0x321a79bc0c50ef1 0xa3c36c4f3983d6))) (q (q (w 0x2a7461e86a7190e 0x3cf607b803c9e77 0xc46091822f0621 0x1c9279fcab51485) (w 0x66c2f34ef39de6 0x285c7128a1a9e83 0x299a7a1cf0702e6 0x74c7204f4582e6)) (q (w 0x3d1e29188bd061a 0xd4409d81a91e29 0x1a0c38284fb06a6 0x2ad40d3850f0a2e) (w 0x2304400885307fa 0x1c9c46387711daa 0x6c278ac5ed0ad6 0x330c3914f498f8e)))) (q (q (q (w 0x3d3616483c29e97 0x3d3e39186771441 0x3d460bb817f0241 0x3b62636c5f518d9) (w 0x33479b44838906 0x3cde19889e69db3 0x28f2000c0010451 0x1ab45174f538d5a)) (q (w 0x3d5e00d81069eab 0x37827acc70d016d 0x19b43568c5398a6 0xe5419a8c369eb7) (w 0x3d6c50f4c378086 0x2dc31c8a17142a 0x3d766a889309eb7 0x231c602886b143d))) (q (q (w 0x155429484131e0e 0x2dc3a98f5b0a36 0x28947ac86eb0056 0x287405b8f590ea6) (w 0x3c1e05b8f590ea6 0x2d7a7acc1e91be1 0xc2c18480bb037a 0x21ec55a4b5f87fa)) (q (w 0xcdc6014f5b915a 0x3c1e38c8f069ebf 0x1ee60fa87b914c5 0x1dba5e0c1bd1781) (w 0x2e745124f618cee 0x3c1c38c87b89ec7 0x273440a89fa8f73 0x24644aa8991147e)))))) (q (q (q (q (q (w 0x1c643dc81f514c6 0x69c52a47b99e0e 0x20560fa8f211462 0x3b5c40a8b9d11a1) (w 0x2dc3dc863f0e32 0x358c45e47b99e0e 0x3d747ac89fe9ecb 0x21f43fc8607037a)) (q (w 0x104c5a98889111e 0x14ac76b852901d6 0x1a8c50989d10e32 0x1ee42f68f0714d6) (w 0x1c6476b8c528ff3 0x1a8c3fc863f146a 0x2dc3dc8a6b1486 0x3b4473447b99e0e))) (q (q (w 0x1fe653189cd13f6 0x160c72080010ebd 0x1914000c51b0e1a 0x1c64349802b0d92) (w 0x2341d48cd6911f 0x335c73b852899af 0x1c342c1875f1d8a 0x223c592851b0a42)) (q (w 0x1c64349802b0d92 0x223e05b87b91e0e 0x3c1451281f50ff1 0x74c4ad80888ff3) (w 0x394c720854d0612 0x148406d85830ff2 0x1c64349802b0a36 0x1ee47838645111e)))) (q (q (q (w 0xac36480008ff3 0x1ee478387190d26 0x1a6a000c0b70ff2 0x1a8c53547b98936) (w 0x223e15682108ff3 0x205676b88150981 0x470d81f51585 0x1fe46f0495b9e0e)) (q (w 0x378266bca43146a 0x7d451f8a311e0a 0x1c642098ed719ae 0x256c31f8f070a52) (w 0xac28d495b816e 0xac38c869299af 0x3ae47b3c6c91eb3 0x2ec430a4f698c7e))) (q (q (w 0x231c3f48c050606 0x2ec6763872306c6 0x29ac51a87f910c9 0x38241648bb11426) (w 0x1c3408c8c5f0ebe 0x2ec05a8e811aa2 0x146c29085551c82 0x316476b802b0d92)) (q (w 0x3c1c32287190d26 0x14a4209852b0002 0x3c1c7b480b712b6 0x605b895b0002) (w 0x219619883371341 0x18fc0de8f5d13ed 0x2b845168da71502 0x231c46084d90ee2))))) (q (q (q (q (w 0x294412f8bcb0ede 0x97e53086691476 0x3c1412f8b9d1439 0x3c1c52e871914b6) (w 0x97e05b80011416 0x2c0c02e863f1459 0xd8c65588c70ee2 0x278438c8a5b14ba)) (q (w 0x282c78380b704be 0x97e0008a611476 0x114420f8ec51255 0x160c06d876f0996) (w 0x146c290804d0aaa 0x1a4c0158a1d14de 0x97c32287191e0a 0x29847838a5d0cee))) (q (q (w 0x3744543495b8002 0x28b452d8f0509b2 0x2dc4ad863f0e32 0x29847838a5d0cee) (w 0x3ca436b495b8002 0x23245168c3d09b2 0x278402e821b0c7e 0x19dc7b38a5112b6)) (q (w 0x97c52e8a0b016e 0x6783800114c2 0x212fcc8b0a1d 0x40c63a40018e2a) (w 0x17b41fe825e92b7 0x28546ca89a4950f 0x32ae46388531763 0x1c1454dca9b0615)))) (q (q (q (w 0x3c1e000870e9b2b 0x2125fbc5ed17ed 0x3cac52840859bda 0xccc4d24ded94b2) (w 0x1a619b80689e53 0x28ea0cfc175033d 0x91c5d74f219e42 0x13ec53b88391b5e)) (q (w 0x3c441cb89751276 0x275c5008ae10e7a 0x287c2d385f50d5a 0x21dc5898d9d18a2) (w 0x232c429889715c2 0x3c3446388c91182 0x285c50e8a1b0ad6 0x1bfc66584f09627))) (q (q (w 0x3d763338d649e57 0x3d9e50d8a1f142a 0x28b27b4c48f0d2d 0x294452e8a5b1eba) (w 0x3dae05287c094b7 0x7ae35381eb0c25 0x35e25e7c287179d 0x11dc7654d7988ee)) (q (w 0x3c2e3a68f0a9d97 0x3bfa4a4c2091291 0x1a447674eff85b2 0x3bc61648ef09d9f) (w 0x39ba41ac2d91069 0x176c2ec4e6f8846 0x7ae2fc81ea8bb3 0x397201ac2e90069)))))))) (q (q (q (q (q (q (q (w 0x5c00645db82b2 0x16c604c85b0801b 0x13326c9cb591b25 0x345c6b744cd9a2e) (w 0xa861bc82a09a2f 0x389a1bcc42b1df1 0x644ad437d86fa 0xd16334834492b7)) (q (w 0x207a3c0c6b30f01 0x72c559481f804e 0x64c1e54d6f8cf6 0x3342b685109c4f) (w 0x3be644b87ba9cbb 0x3db63a98c6b0635 0x3db27b7c0f3129d 0x60c7134f6d85d2))) (q (q (w 0x1bf45be86f69c4f 0x3dc6648805c96fb 0x365260fcc1f1815 0x2b94584884b17f2) (w 0x344616f8d1097f3 0x33944ff4d958bda 0x3dce31c870e99cb 0x15b47bac18d0b91)) (q (w 0x3de678287409eef 0x234a7bdc2e30ed1 0xe4c70c4f7d9ba2 0x322e6458ba49c33) (w 0xcaa22dc45b0e4d 0x3aac50f4f7f92f6 0x2882755ca1d137e 0x305450f4f679ece)))) (q (q (q (w 0x3c1452d4f81943a 0x20567908c59102a 0x296e195897b0651 0x205638a87191029) (w 0x29545158b0314a5 0x114c24884f49f07 0x7d45624f8588aa 0x8ea562ca21143a)) (q (w 0x19b47a24f87858a 0x32a27a2c7270e4a 0x1c140344f89820a 0x1c545898a249f17) (w 0x2c4e38e85330e32 0x28527c6c63b0e1d 0x1dc45848f431e7e 0x18e462888d511a6))) (q (q (w 0x3cbc49881bd0e1e 0x16747c6871918b2 0x2c4c38a871d1e0e 0x3d0c5124931958a) (w 0x336438c88d31612 0x1c5438e8f070b3a 0x7f411d49319262 0x3dfc6a042c5858a)) (q (w 0xccc6074b1381fa 0x25444c68a8e9e7f 0x3d4c51d4915922a 0x27fc0f48ea69e87) (w 0x1c8a753ca6113a2 0x3a9c2b5854f8a9e 0x3d4e06583029d4f 0x37a64f08de913d1))))) (q (q (q (q (w 0x2056498898f1029 0x1144609cc1307d1 0x1341018089083e 0x3a9c797895b074e) (w 0x1a4c592870f0056 0x3c840068ded1dae 0x1c6440a810f0e2a 0x16ec2dc859d1262)) (q (w 0x27da006c71d1e0e 0x234450e408999ca 0x26bc0fa89b2902b 0x1cc616b873091a3) (w 0x196a498cc970e7d 0x23444db4c978bea 0x16bc38e8f069d4f 0x1d446354f07801a))) (q (q (w 0x3d567aa8a2c9e5f 0x3dfe31284c50c51 0x3e3e3148b690c45 0x285c50f85ef1ecd) (w 0x3e463508a3c9ecf 0x103a7c9cd9b145d 0x2c4200bc017002a 0x383c39e4f958e92)) (q (w 0x1a8433385ef0cb2 0x3e6615886cc9f2f 0x3e3c4bd8aa50c49 0xe460368390954b) (w 0x14a27c9cda71f25 0x3e4451f4f9b885a 0x27340348a309f23 0x131c3114f9d9366)))) (q (q (q (w 0x2b546054f9f8986 0x30a6614873a95ab 0x3d725c1cb830029 0x3c8c0d14f5d8bde) (w 0x283c67a89fa9f43 0x23fe47f88bc9f47 0x2d2a738c2011ce1 0x2c3c36b4b4b8d8e)) (q (w 0xaa7d2c4d91836 0xac3874fa78d26 0x3847168a6f1f53 0x55428f4e2d9a5e) (w 0x27627d5c1a302a2 0x9840ec4fad9816 0x9865e98a1483b3 0x29b2313c1ff0c4d))) (q (q (w 0xfa27d7ca650cda 0xfec5474fb18c3e 0x3ed61b18ca49f67 0x21861e388610795) (w 0xb2c11e82850df1 0xb2c0ea823c9f6f 0x3eee38283529f73 0x31327dec6650cc5)) (q (w 0x2aac6bc4fbf89b2 0x1e3464b4aab84d6 0x27941b18a0e9f83 0x31b45304fc394d6) (w 0x29827e2ca6714d6 0x2f3c7154fc796a6 0x3f2602582c49c57 0x28fa7c1cf831471)))))) (q (q (q (q (q (w 0x306c4e3405180a2 0x189a7e5ca5313be 0x17bc78846278c6e 0x3f3e2b58f0c9f9b) (w 0x394c1438153071d 0x54e1e283cb06e2 0x280a1c7c6351695 0xff45194b039606)) (q (w 0x2c0e5818a0c9fa3 0x9727e9c1ef190d 0x6d4108425d84f6 0x6e41054fd59736) (w 0x1a9e3538fd29faf 0x116a009c013002d 0x81c19340178666 0x332633e8cc89fa7))) (q (q (w 0x265a7e8cfd11481 0x20d44f34fd98d42 0xa140384fdb9422 0x14ac07d80129fbb) (w 0x3dc73c862a8027 0x38c71d81229fbf 0x1e0c5d185769c77 0x120c178836b1096)) (q (w 0x2c242f78ba1177e 0x21f46d381c30d96 0x394c744807085e3 0x114c0cc84911fc3) (w 0x3f8e025889308aa 0xb0c11d897b0785 0x8427f2c091011a 0x3f9411d83c3064a)))) (q (q (q (w 0x7fc161823a9fcb 0x394c7a680709fcf 0x37422a84530922 0x64c04388930842) (w 0x12c11c80f502fe 0x12ec5a440878c6e 0x21c654842508aa 0x21e02586371fce)) (q (w 0x394c03882c91fc9 0x2f6207acd630806 0x74458080150846 0x107c2294239803a) (w 0x45c11c8d6301ea 0x21c02580e101ba 0x107c293840e81eb 0xb0c5cd81d101ee))) (q (q (w 0x108c65441179fc6 0x3ec07a8fe3022e 0x45e1bf830881eb 0x18f4757423983a2) (w 0x12ee07a863f010e 0x2992580cef100e1 0xe265348a5f0712 0x37606e81991125)) (q (w 0x1144778840300e1 0x224e04884b90422 0x16f4161874f1a6d 0x3f402588931952) (w 0xf420f837f01f6 0x37425d80f70472 0x21c07a863f016e 0x8e401e841f0a52))))) (q (q (q (q (w 0x304a043c0f70976 0x100c22984510c7a 0x21e41bf8b711e5a 0x47c06980dd0472) (w 0x21e206ec04b010e 0x47c0698239083e 0x37606e80870096 0x3d60e88f270029)) (q (w 0x3d402080870a59 0x64c025811f01a6 0x292a020c08719a6 0x18fc757423983ea) (w 0x104678863d0c6e 0x2372020c0dd0096 0x103a06ec041010e 0x37407a852f083e))) (q (q (w 0x334c06981930082 0x106043804b023e 0x21e0258fd50475 0x76a06ec2cf16d9) (w 0xb3c7488b9b03f6 0x3d3207ac04b0082 0x64c07a82831ea2 0xb3c7488b9b1272)) (q (w 0x288207ac04b1fce 0x18d4738423b8e92 0xe142048524881f 0xe161c380e10e6a) (w 0x290a223c4471279 0x30e45278a590aae 0x12ee2ae8f7488a7 0x21e620b841914f1)))) (q (q (q (w 0x224e0e486771505 0x14b233cc6791b95 0x2d400d852b1d42 0x2f0a46ec5211d02) (w 0x164c20549398c76 0x3884083851f0036 0x2db630c85289693 0x14aa5e1c08f0302)) (q (w 0x302c50746e18dc2 0x146a5ecca091406 0x199c36b4c138e5a 0x1bc56b8c129953) (w 0x372e2aa851a9827 0x286c569cad317a5 0x235c61e8a151442 0x16743898f0518a2))) (q (q (w 0x1d1c3a48c130a52 0x16746db85289827 0x22844178ae118a2 0x286c56984d9114a) (w 0x1c4c5108f05142a 0x304c48f851b07d6 0x18fc31a87470e92 0x76a49cc70d1272)) (q (w 0x1b403780e50032 0x14a40c08b4881cb 0x24e438741db8a5a 0x2b4e2d08c0a9273) (w 0x2d264fa85a113e5 0x1c9c23d813d1c91 0x20d45004c138e46 0x36de3fc873a98a3))))))) (q (q (q (q (q (q (w 0x285a740c5b70a55 0x28d2750ca250ac2 0x23dc2898f2787fa 0x28e453e850e9e5b) (w 0x2b2e5658a249ea3 0x23fa7a2c7191e89 0x289247fc8bd016a 0x2f1c1934f758ab6)) (q (w 0x16845274bc7840e 0x34865418d209fab 0x34bc7f1c4970b31 0x3f9671d8e2d14de) (w 0x212a7f3c0a70bf9 0x3f9c06782f31a8e 0x12143bf876b0f3a 0x1c8c2878277028e))) (q (q (w 0x2c2457284f91226 0x32463aa8c90890b 0x1abe22f86af0cb1 0x2b446d980fb1cc1) (w 0x387e70f86289cc3 0xff452784531bdd 0x5dc7d04def946e 0x34b27d0cbfd1a82)) (q (w 0x3f9408f81230e92 0x244a696ce3b01c2 0x81c47f4fe786ba 0x14427f4c3270652) (w 0x6047c740c98192 0x2e0c01e4feb8a4e 0x14ac07bc0fb01ee 0x5845274b838856)))) (q (q (q (w 0x38c4a14fed9e4e 0x125c28f4fef91de 0x1d7a7f9c5211fe3 0x3fd6386870f0c76) (w 0x152628d854907d1 0x25127fbc4ef08a1 0x18ec57b4ff989d2 0x5600a8eb295ef)) (q (w 0x3ace167863d1911 0x2bae2ab84f915d5 0x2d9c35a84af0c2d 0x3fee3338a2e8c2f) (w 0x3f411584470a5d 0x111e3878fa112ce 0x31927fec6771935 0x3ffe605885190a2))) (q (q (w 0x33c47c250018aae 0x109c3198a7f1f0b 0x40163d980a2a007 0x1dba803c4990a35) (w 0x172804c4d90ab6 0x1cfa805c62d0c6a 0x347214fc73b053e 0x1c1eb82fd028e)) (q (w 0x125c7194d1d8386 0x356a719cd2f14de 0x6a40e6500d89f2 0x20141a88563156a) (w 0x19c41ae825f152e 0xff43dd87bd0cde 0x2d7e27c8c9d16be 0x4b26b6cd6d1a55))))) (q (q (q (q (w 0xb84171876908c2 0x403e14f84cc825b 0x14a2808c5a1196e 0x1c25c1c8811706) (w 0x146c28f840901c6 0x40566148a6ca027 0xf1a80bc42519bd 0x5280cc74f11d6)) (q (w 0x22c280dc6c30d82 0xcc416b8c0f15c6 0x1fea458c0cb0392 0x1fea571c2010c62) (w 0xe941e4501d924e 0x4074331501f86e2 0x1a1c37c84890e36 0x3c62244c6bb00de))) (q (q (w 0x39e41f44f1999da 0x40867358c80a03b 0x123c811d01d1255 0x8d2812cf190932) (w 0x1a4a813c631059e 0x7440dd90270cc2 0x126c742902503f6 0x29a2330cf190932)) (q (w 0x74481150258d42 0x3a14330837f0612 0x3c6424c848f0936 0x17bc16f8b5e891f) (w 0x29345208a111466 0x265448e89fd14ca 0x8b41e2839305d2 0x3e541bf82130c6e)))) (q (q (q (w 0x3c8c57d46618e2a 0x1c4c18580e718f2 0x39e395848f06fe 0xf1c1138bf30c49) (w 0x3b845524b5f879a 0x3dfc3664bf382ee 0xf1416182270c4a 0x1c5c3308b5f17e6)) (q (w 0x2d434588ef15fa 0x39c5b7830901ae 0x2d61bf848f0e56 0x1a5c7b484992039) (w 0x34c14281d11256 0x2d41bf8b6f0612 0x2bec0aa8f1a81a7 0xdfc167874d11de))) (q (q (w 0x35c38980d281af 0xe9400a40b5816a 0x1b14363801481a7 0x292c6f78a2881af) (w 0x89e2d08a3881cf 0x3e3a330c5a11edd 0x125434b468b9f3e 0x1cae35089b08d9b)) (q (w 0x26c6071858d0a3d 0x16dc29581750bc5 0x14b47f5852896bf 0x94c1bb835a97e7) (w 0x16d45f9425380de 0x3a1621583778a52 0x339e1028ce70c49 0xaca67bc5b719ed)))))) (q (q (q (q (q (w 0x5410282590d8e 0x3c6e202844e840b 0x17dc6a64f698842 0x1c641f386628bef) (w 0x35363ab8f4087cf 0x3d062ad8cfd1935 0x23da791cf230341 0x25ba7b7cd8116ae)) (q (w 0x3dfe51c8a3700a2 0x3cfa6dbcdb714c1 0x3644954f3f85ae 0x309e2d08c2681b3) (w 0x2e9457288711e05 0x3e7e6328a309f1f 0x3ffe52e8fff1459 0x28b26f7cdef1495))) (q (q (w 0x40765188a3503ea 0x28943af8b111029 0x168407350238e2e 0x1c8c724891281cf) (w 0x3e7c42988c718aa 0x35d4320891914d6 0x39c6f788511816 0x2ec4298f2c9bdf)) (q (w 0xdbc7fe830b118e 0x28a451a89d909f2 0x1c7419f8def1462 0x408e8118b250e2e) (w 0x2c2479680651225 0x196439887110a6 0x1d745548b8f1559 0x1f5c41d84650cce)))) (q (q (q (w 0x2d6405784a90ed2 0x1e3461e847d0a82 0x6bc46988d71092 0x2d543de80370e76) (w 0x301427c8b4f0d46 0x17b41fb83ff0052 0x23c04883b2806f 0x37c0ad851e815f)) (q (w 0x40a624b8520835f 0x3342815c1830029 0x2cf467a4cd18d8a 0xfd45464b3d85be) (w 0x128c36b43f58eca 0x33f439144a38d4a 0x259c5b184468d4b 0x1afc00a44479a82))) (q (q (w 0x18e43af46bf8d7a 0x20225b1c70f0e1a 0x2fd42a14cfd9032 0x3e167c2852897eb) (w 0xdfc816c74f0e6d 0x40c640c8898a05f 0x30c270fce1f0c45 0x162c5e450338d42)) (q (w 0x40d60ce85ea9793 0xb34477890f205d 0x1d341bf83cd06fa 0xbec2895037833a) (w 0x21ec4278ab52073 0xb1c749503b915a 0x243c1c08df69d27 0x37de0fa89c88703))))) (q (q (q (q (w 0xefe37c83bf0de9 0xca458f81751e45 0xa144818698963f 0x1d5c1e6503d8936) (w 0x3b32820c19d207f 0x2f744524ecd872a 0x1fc2d58eca97bb 0x12ac12487db107a)) (q (w 0xabc15186f68957 0x4ce1ca8132907b 0x1b4201ec0ff0079 0x286207fc08f011a) (w 0x1e0a821ca1709f2 0x388429050459746 0x14b40ed8181208f 0x13e44e141db8a52))) (q (q (w 0x13e451d5049938a 0x89c51b504b948e 0x53e163814e844f 0x1502826c58f11d5) (w 0xb643df4cfb99f6 0x1d163a2870ca09f 0x286a725c45f1c95 0x3f3e5128a171f9e)) (q (w 0x20b426c8b5d1ad1 0x7ec5644b5d91a6 0x294469889e09593 0x275a4d7c9af148e) (w 0x215c5c34d319e52 0x292c2d0838a90af 0x275c19b89be8717 0x16dc71b4d69934a)))) (q (q (w 0x316a71bc08f032e 0x1a44e34f29872a 0x114c543901ca0a3 0x219a829c60f0b7e) (w 0x150439d83ef0d52 0x3fb461a8cc9111a 0x2b1c2878e5d1bae 0x214c584884915c2)) (w 0x302c439887110de 0x7df 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1049465171914481850),(1,463924643997802569),(2,123156577083445),(5,15089733908562725355524),(6,1121522766086627540),(7,210012828319775),(8,32644797429122588878479401),(9,122059616534681),(10,13825851550),(11,309512817329053221160864653332),(15,99135717566478937183559705),(16,25692699261632521009700884),(21,129758010237125),(22,1085498367583641769),(23,72846599242925462586622112),(24,6815701749346197538292087801585689),(25,1477290636524396551),(26,131945355190313),(27,1042379669033146972872030986309),(28,77380144857965713075740845),(29,1116927346164015145),(30,873798943896756375),(31,106665380077737),(32,905329640121639065),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,8855446078258770772049),(46,131952670105653),(47,15089778950057228369924),(48,1139541013624791229),(49,210030746722351),(50,874061837441627045458747236434),(51,4612100382032457539620),(52,3136315827835799674905),(56,13691617436),(62,1342130966160039973),(63,14942214005766452543494),(64,195720317820963),(65,84626873656075871471214600),(66,4612194978517769429065),(67,574473698879455158262861996185),(68,1135039062929227830),(69,7600900822769125843102),(73,131954281685163),(75,23575750731575332442406918),(78,11437233557519181594646),(79,116561924366499),(80,104465886945443),(81,11476992165),(85,1270064574820999191),(87,113812339941562),(89,128149162370373057381564435),(90,9335119981415266427049),(91,136355080093915),(92,106663500800151),(96,16711950353),(100,12544200348022960529433),(103,10182836931263069331474),(104,10182981046451145187346),(105,927847638929727662),(107,131407411994782),(108,959373384130732181),(110,8892235973167320187033),(114,923336890731659413),(115,623994323614131782601941983327),(116,7822230219308483625096),(119,32643506157037429142757417),(120,1252017190694215698),(121,3137917),(122,596757225156414555084433989785),(123,72846340961476385648615575),(127,131407344877727),(128,106663500832919),(131,819742003801809042),(135,136905372541121),(137,871594416043363449824990142472),(139,139101174407332),(141,209465354575908),(150,2433861836607928409737972631427313985704641059885557006340),(153,14093794414105383624759),(160,120960573808661),(166,72846082585455016682102953),(167,76473450493255290950525103),(169,77380550681814691621617840),(176,1531274456948449348),(177,25635856415),(178,9187518980837935972488),(179,9777116656828877504516),(183,8892344075503913148569),(185,8634085149369223168093),(199,1297054836638056472),(200,1297089471455674396),(207,864779649611399319),(208,1008894837821505688),(209,1008911880453079196),(211,4612172463818503004233),(215,117110673219737),(216,114856808138313647308800092),(217,128451984121095870547787811),(219,102266259726501),(223,77380144857966262831554733),(226,14294949909),(230,1541591888941272553707278082113540),(231,15101288646),(235,94569275629730),(236,39216972425023949205077171292744253602),(237,9335011877982114857112),(238,127006881996971),(242,195717969240100),(245,1612350795918204963),(248,10846928735012546469922),(249,14647174186978827886626),(250,8389533799),(257,104465886994595),(258,71032915225967506482290846),(261,819750800968704162),(262,1035923583082487970),(263,64382827039865519780061333),(264,1035927981531652258),(268,93090424327064095132295193),(269,1711436585125765173),(275,1008926177526276180),(276,103366241132713),(284,1080983765725798490),(285,1157564209167204464),(288,1342132618984276011),(295,14094393462680987287646),(297,7010605020657361379482),(300,1058459173606678686),(301,126457461932231),(302,1053937981793280162),(303,3615976216347537866802),(304,111228554966928626138579041),(309,1459212463790161989),(311,14021182889409192509485),(312,1657386792661942317),(316,12080996517),(332,15827743316089871400992),(333,117110136406169),(335,25636356143),(336,869297544702107805),(349,1369121227842879528),(350,1369155862660497452),(351,1369155862660481064),(354,8892375579258613211272),(360,1080961229026295973),(361,1080969476504428716),(362,1080969475564863656),(376,8458074322074875739739718055673860),(391,959370086870974617),(392,70426865783568316243320980),(396,229253677752355),(397,123157383282747),(399,14094708618988599263263),(400,210013633912911),(406,959372836052836505),(407,815246651719729315),(412,563010433809350718),(418,948299853193923863182257569851),(431,37782510954696407830143008),(440,112163139592379),(443,127558852812998),(444,127008291446975),(445,106115020202153),(446,106115020071065),(448,77380587593328784301367456),(450,9482765981703912988825),(451,117110606307481),(452,13208985781440727531558),(453,594281949503914146450293784673),(454,1135019818925662394),(455,1121525515335098537),(456,1135019818925662388),(463,193137688850243785514731831302),(471,105565935583414),(472,1564831),(477,1157531219388473480),(478,16712081633),(479,72846562344937562891100349),(488,208915598319661),(489,14462675240287337824262),(491,1387139475112747028),(493,1468225710895726663),(496,127243058445614023782727747),(498,13624737989),(499,8781713157804114108586),(502,11363685296194319745077),(503,23021081841433031649448188306226852474629887795234),(505,14056855885013754445856),(506,7971157823259966379557825250639876),(508,12544348966810664149065),(512,132506654728361),(517,112163609419970),(518,1035941177416278210),(519,136904701305001),(520,63140865341167904900768945786106986500),(525,1468216364308684866),(526,1468229558850871362),(535,121510263562434),(538,810733705035440277),(540,227056533880894),(541,9298240000219713241181),(542,831994842449487004186045874184),(546,136351656140851),(547,75263897277149083323506841),(548,1135044011403034849),(553,1135030266031145053),(555,8265006121922510094472),(557,37782326334113491792052244),(563,932357836096700611),(568,196270409736286),(574,12765570287955625025562),(575,14094924861593392865383),(577,195719647174733),(578,69288544809297669760874730286313684996),(580,8892389116999288594608),(581,71335294173754012357468323),(583,8744797139563191902377),(593,111234383782268798545707087),(595,15503794271),(597,15786103801519406409080031750452805638),(602,1135039055815106667),(605,12986944728738532925465),(606,136905372475561),(607,122609439637699),(608,76171182126842490926989436),(612,1135006073419169829),(614,3925101312243646365339898694696243487249055748),(616,1013416029299310728),(619,1657386792662081613),(621,210013902397502),(622,14315177848892333588552),(623,12396716473473078771788),(632,1008921229322191048),(633,1080978823360118984),(634,1080987069898670284),(635,1080987069898653896),(641,1801489334609272867),(646,762599174861357561160967536676),(676,8228234262304131678403),(679,72544183289000887573004380),(680,94909827262577441050689562),(699,1947341606001797778061369811271684),(700,1711436585461309493),(726,945815207554394462858520952838),(728,33852800861986789043453958),(729,127008559980710),(738,29319587400939201322360857),(748,72846451614928575923609761),(749,72543851211623300177567893),(763,1878057675569782834),(765,32644612943664154335805460),(766,15385147558010427162674),(779,1720571877149761574),(780,1035941177416278213),(782,138554169589859),(787,8781690621113876734121),(800,193529079644177),(801,1711436584051974189),(808,120960574906568),(811,1612349146650714147),(816,1715924790449496119),(821,1157563659411398780),(828,14315182367881767813124),(837,1044962122109862046),(841,138554573168874),(842,8892344074404200194208),(850,37782916783066031587999818),(851,1612350795918270511),(855,109411771653785653128945743),(863,132507192090782),(868,123709756711108),(869,195720250826797),(870,1080994218401996972),(871,8855513643799665172698),(874,16712081639),(880,126457260581014),(889,1040437629345521833),(899,237501088940082),(900,140754200355017),(917,1053925883272618008),(920,11363577188362450542617),(930,16980582641),(941,77380144655277889911382176),(942,508966138702184496),(944,14351864145614343290884),(945,3984938119419493122068),(946,14499438098204019703812),(947,1769969080590188548),(948,14647012050793696116740),(949,14794631044877875544068),(950,15089787958356128956422),(951,4612194985665668808784),(952,3449189),(953,3615976216347537866788),(954,3514709),(955,3547433),(956,210470662604424519479910858758),(958,3252489),(959,14315015698961427202052),(960,63140865375838991487669998701407944708),(961,14610163604140780027908),(962,14794640053176776130566),(963,14942204997467551956996),(964,124825206662251983023669283),(965,14351918195407746891782),(966,3416427),(967,14610172612439680614406),(968,127243058301481241373081635),(969,1878059875398467634),(970,1896077572711030825),(971,15052948534298516406290),(972,1153054010859290831),(973,3252501),(975,1157531219254321300),(977,3252503),(979,3449113),(980,3514649),(981,3547417),(982,3219739),(983,2892123),(985,16711999657),(988,1135039063399309484),(989,233103042428978),(990,231453774987314),(991,235302065684530),(992,6369414459848786694579663816376346),(993,752757008528485587979675664392),(994,3252519),(995,208915598811228),(997,11363464596172608577555),(998,3481897),(1000,32154429971678521008880133346533593942607945318404),(1001,3186987),(1002,3219755),(1004,136345817628696),(1011,210013633863759),(1012,3449141),(1015,3547445),(1016,3383607),(1018,3449143),(1020,1135039055815106663),(1021,1085496718383702182),(1024,3383611),(1025,3416379),(1029,3547451),(1030,3219773),(1031,188185324230183448801647394820),(1033,25637150814),(1034,131956831944829),(1035,3383643),(1036,3514715),(1038,231452701007907),(1039,567611759402302399128611075080575586181136),(1041,3187015),(1043,3252551),(1047,3449161),(1048,3481929),(1049,3514697),(1050,4612172439626495467540),(1051,3187019),(1052,3219787),(1054,9445818463007429484711),(1060,3416411),(1061,229254751731762),(1062,13577366650333440614441),(1064,1589821252104265801),(1065,3449173),(1067,29622261658783013325389849),(1069,188186834760201105790816354310),(1070,886454532439454422123831173156),(1072,633901469562049421034107699356),(1074,819738698890780713),(1076,122059281137766),(1077,196819762864198),(1078,106115422920868),(1083,3514721),(1084,17115291237433247915540746219387142148),(1086,3416421),(1087,187475122028636),(1088,132506722296015),(1091,486442641329258546),(1093,563010432735363132),(1094,1711436585461260333),(1095,1035932929870848162),(1096,3383659),(1097,127244054709397895025958953),(1099,3481963),(1101,3187055),(1102,1139516820744839325),(1103,562165081495519316631958159016609311752198),(1107,1711436583582261277),(1108,7121298999746992775317),(1110,227055728476210),(1111,1720507014487474270),(1112,3136275285543548690457),(1113,1008927823371681944),(1114,1139515721300426910),(1115,15532464787827211018276),(1116,16711999689),(1117,15786225513309700026372409321471393796),(1118,99517077930132),(1119,8302034753246813757629),(1121,1711436585461309485),(1122,16644923482),(1127,1711436584052023349),(1128,1080990364607684632),(1133,130305551278274),(1134,8486461650591341248664),(1135,123708951306390),(1136,13208364209366475989071),(1138,103366241083555),(1139,13577312605487772540976),(1140,8519572712786697987837128723267588),(1141,139101912703165),(1143,139104396091548),(1145,9335137974922853712041),(1147,1531292598890307604),(1149,1067481769648562348),(1151,7822234731155253559447),(1153,132507057873052),(1155,37782916629923850497703956),(1157,4612194957624632320041),(1159,139103322218668),(1161,1711436583985127484),(1162,579387977797812130688010534940),(1163,1711436584387567645),(1165,7140240110045289810226628444880928),(1167,139103053717676),(1169,11437233557518980341782),(1171,102266125508775),(1172,1013416031312617608),(1173,13020446866),(1174,210014305083454),(1175,12752183443),(1176,563009333357953084),(1177,14295793821),(1178,1603350194001715241),(1180,139104932765865),(1182,13423149193),(1184,7859249834636969795720),(1185,139103322153108),(1186,7859249836836194402440),(1188,1040440927611838622),(1191,210013029621815),(1193,131957099831405),(1195,195720318378052),(1197,126456119492755),(1199,1603407919570575428),(1201,810737553594581141),(1203,12282282137),(1205,11363577187812560371741),(1207,1585335794821455952),(1209,1396148323836420134),(1211,210019003187310),(1213,113262516822174),(1215,1116993324109840424),(1217,62129588387908),(1219,9445818463006825767088),(1221,8781695141206379839646),(1223,16712081601),(1225,100065961246871),(1227,1630365194897940554),(1229,569483248557709473859642834972),(1239,6896588785367528708635392838639698),(1240,123709353795741),(1265,13135135721761327120452),(1325,113261979877526),(1335,117111143178393),(1336,13289054361),(1337,3121509),(1338,4612194975768520573001),(1339,14462598659850004201478),(1340,1582191371073917402547305542893572),(1341,2089281327771555914135819929124868),(1342,1008922878186094661),(1343,15503966409),(1344,210014103363639),(1345,15532644931812305838116),(1346,23891640325),(1347,3800443657084633423922),(1348,4169446090902021226537),(1349,188181697009966716149051817988),(1350,14499483139698522718212),(1351,1582216129875072045039775274549252),(1352,22885023838),(1353,2089281327771039405301756061679620),(1354,93695551328666912121307177),(1355,3481957),(1356,3984938122718229372978),(1357,12544632746364417777746),(1358,3481959),(1359,2941239),(1360,272379151208766884959312298022),(1361,1630363545428901930),(1362,1044962120968954014),(1363,1630371791967707210),(1364,1630365194897940522),(1365,3320792278522405650501),(1366,1342104578082299938),(1367,3615976219646274076722),(1368,227806659927713056307292815380),(1369,195720318345252),(1370,1603335349118509092),(1371,3383655),(1372,8523395661787611512982),(1373,8892344074403931758752),(1374,98959737905157),(1375,136905372786913),(1376,878300893853974677),(1377,9298239979326845288572),(1378,131956832166080),(1380,127007083274403),(1381,1135044011470159996),(1382,508963389050601522),(1383,1337613074693652488),(1384,15503794326),(1385,12987016787981905911881),(1386,12138466560591400763465),(1387,128106796474565),(1388,139104932921537),(1389,195719982514212),(1390,13208364209366475857993),(1391,1711436584387829820),(1392,3383679),(1393,1085496718316200105),(1394,3416405),(1395,227806659411204222243425370132),(1396,1622111),(1397,240187873819958729394325061657),(1398,2924885),(1399,76473450484245342916714665),(1400,3615944689499939045396),(1401,16980582593),(1402,138554573111488),(1403,9187564022331767832712),(1404,127558852329583),(1405,9445818439364976648352),(1406,127005875314838),(1407,33249260510079333622497321),(1408,61662338058802992224895112),(1409,107603031922750680258486330),(1410,9445818439365111021737),(1411,136904768757953),(1412,3416445),(1413,210014304608303),(1414,4612172463818167459913),(1415,3023205),(1416,140754200354985),(1417,113261979877529),(1418,1468216364308684869),(1419,120960574922947),(1420,169881123831858),(1421,1724940787072729136),(1422,9445818439365110866080),(1423,633901772937215970259500441752),(1424,210014304690223),(1425,25636233278),(1426,16711753897),(1427,120960574922953),(1428,127008492822678),(1429,136905372737737),(1430,4058562950183015301158),(1431,1603350193397932105),(1432,15101288598),(1433,3416373),(1434,25636249679),(1435,1720433887635169342),(1436,140754200436967),(1437,309514631529470910843974991898),(1438,29621708125842119395303462),(1439,14020507397294648033377),(1440,14899667103),(1441,1765453939715137602),(1442,1724931989905834016),(1443,4058720597063177469984),(1444,1008926175513010230),(1445,1058473471284469929),(1446,106115422937238),(1447,196820165517350),(1448,196819494158374),(1449,196819964190790),(1450,196820165517382),(1451,3121493),(1452,202317723713553),(1453,23891599365),(1454,4638708825873842398372132220742747002257932294),(1455,123709823778975),(1456,37782326334113491792052260),(1457,1135044010329055424),(1458,1720507014756220990),(1459,210013633888335),(1460,131405465313438),(1461,495455339551440964),(1462,1035949973911961797),(1463,139101174407316),(1464,1013416029299327112),(1465,9445602263833278406807),(1466,25569247294),(1467,139104865747039),(1468,84627500836372126210662420),(1469,136905372786881),(1470,633898146676441619514552549552),(1471,1117024661466939560),(1472,8633832893362184159272),(1473,1085495069049077913),(1474,8560329682332281020552),(1475,12544222869319833788441),(1476,136355617038435),(1477,99517010829460),(1478,1008908583192756275),(1479,470968576149796767899684002923542193684484),(1480,1607835650211070020),(1481,3984938123268387938377),(1482,3984960641266122113097),(1483,196271215050844),(1484,563008783803654212),(1485,8560194570494699405465),(1486,16711950529),(1487,1715922041267961876),(1488,208915598762076),(1489,14647124667723489001476),(1490,12544200348022960726041),(1491,1071983718397690025),(1492,196819762864166),(1493,11363460092572981239833),(1494,1531274456545697812),(1495,7343049350197241128486661276581930),(1496,102766074229647661184229429),(1497,13577312604388932198473),(1498,136350716567589),(1499,102761830983068566870712357),(1500,127558852591727),(1501,12148047933),(1502,1720507014755909726),(1503,208915598762044),(1504,12147007509),(1505,1035937878679740567),(1506,462799306858620840592785710223284575977476),(1507,127558852468899),(1508,9335137998564702724284),(1509,1711436585126076501),(1510,1711436585058926652),(1511,15906611389),(1512,13577312604388260913200),(1513,13577312605488510935113),(1514,1720503715951943774),(1515,11437260581316170539030),(1516,871582331471126758487709417530),(1517,954862088324022309),(1518,202867143884836),(1519,104465886994601),(1520,486442641329111076),(1521,210563725279268),(1522,3984938119419493163028),(1523,4169446102448839639090),(1524,7971749568271073798052581579292676),(1525,1044962120432017571),(1526,1071983718196240547),(1527,210014305083486),(1528,1531277205727518793),(1529,127558852657350),(1530,14130629349410131820570),(1531,209463877976114),(1532,126037194979183609986588754),(1533,1612349146650828835),(1534,100616052613256),(1535,12544457057050213105732),(1536,15348200029416862744649),(1537,242661940067096226279310377001),(1538,3449191),(1539,995398883889938589),(1540,3137847),(1541,12987016787982040137801),(1542,13208364209366475661353),(1543,93090424309049696622772249),(1544,1121523314768552072),(1545,7707625162205517230153575222607876),(1546,58830785069094),(1547,210014305050718),(1548,1603340847884443689),(1549,1603343596931948585),(1550,1612350796187099206),(1551,14056927944257194131529),(1552,4612122919274463854624),(1553,77380107905922523895234720),(1554,25569378398),(1555,4612181473766536872027),(1556,563010432869826620),(1557,959366237170901128),(1558,1121524415823413385),(1559,3137905),(1560,4169459615996366512183),(1561,12752183335),(1563,5192893576766296567811674495852569),(1564,1008926177526521949),(1565,112163609436357),(1566,3481969),(1567,16980582625),(1568,508965588275281993),(1569,1724175665335251888982071854546948),(1570,1071984270166532259),(1571,11363464597822077575204),(1572,8560099994902725992584),(1573,195720318345284),(1574,1657393389933281360),(1575,16711950460),(1576,58035302093306951146840084),(1577,8190849824066592481353),(1578,1891580569482674205),(1579,267415602438437107638873694244),(1580,15705358435),(1581,4612122917623183138869),(1582,32644797429120939409686569),(1583,102266796671027),(1584,3615976216347537907748),(1585,29622077164319030540410921),(1586,1531274456948449353),(1587,1878060973500547109),(1588,106389051217826614434390085),(1589,140754200436905),(1590,13355951675504417628234),(1591,106115154305177),(1592,954870333856481429),(1593,1157531219791372454),(1594,1035928530884771990),(1595,1080995317913739438),(1596,131957302050973),(1597,1040435979809480854),(1598,1121495274537058363),(1599,1414163272303042586),(1600,127006345191593),(1601,9445746397716005003417),(1602,4612194985665668546608),(1603,196819964190758),(1604,72846562326919315621159088),(1605,29622077164319029198209049),(1606,1058459725174702275),(1607,14899863747),(1608,1121520015763841193),(1609,210013902397534),(1610,1720433888440623195),(1611,13355938164705535516714),(1612,1044931881914916901),(1613,1711436585126076507),(1614,3984978655114875707442),(1615,1053958868621434964),(1616,14020088508102268952667),(1617,563012083009699932),(1618,4612194985665668710460),(1619,9445818464106941358256),(1620,1657386792662163536),(1621,115157563880697610224967733),(1622,11544002637),(1623,13577366650332568428592),(1624,1751943140833026114),(1625,93091900048575593386844185),(1626,210013230948383),(1627,210013230915615),(1628,3615944689499939160084),(1629,1013430876397371487),(1630,1711436584051974173),(1631,1711436584387518493),(1632,83419239239165634297397269),(1633,1080966173539803194),(1634,77380144799411771899748512),(1635,1044962121103253700),(1636,1711436585461522509),(1637,9445818463007429746864),(1638,9445818460807802511536),(1639,9445602263833278390425),(1640,129208120107174),(1641,905316444572688534),(1642,14094393464879741386806),(1643,1062977619929817301),(1644,1720480623255535710),(1645,105565600006207),(1646,106115422937254),(1647,1085498367583789254),(1648,11437233557518980210713),(1649,123159329726664),(1650,1135039059707355190),(1651,1044962118888358051),(1652,11585118262331840045098),(1653,9298167936026860560442),(1654,117110941851805),(1655,3121467),(1656,1044957722989633672),(1657,778311),(1658,11437260581316170539046),(1659,1013430876397641887),(1660,37726237701609613682603340368872850858710633857028),(1661,12581102847218529484874),(1662,2842939),(1663,1711489362824749109),(1664,1603328202158407701),(1665,8301904132363603280025),(1666,1013416031312617620),(1667,126458065084500),(1668,4058747612061388652585),(1669,1531274456545771597),(1670,13171227499348166475796),(1671,188180185373013794954013704196),(1672,441404446032224311),(1673,77380144857966264442167465),(1674,1878054926186668085),(1675,520014602124711450491128193193480449736708),(1676,138665304511909035328179175432),(1677,812187196989004174504354979865),(1678,419241834482153723785581903619685368332292),(1679,15121510078609214046209153087049875460),(1680,4612172440176251281444),(1681,16980574314),(1682,1582216135013560243774555336785924),(1683,1657386790648406057),(1684,1008921229187940551),(1685,1396148323836420118),(1686,77682671397712058498883720),(1687,120960574726297),(1688,864790094702649399),(1689,1477295581642145860),(1690,4169428084752600760393),(1691,9445746381770938777753),(1692,911196413097301902847384584298),(1693,15121652085187000624538223610226065412),(1694,1612347497383387177),(1695,11363460092572981370921),(1696,12752183449),(1697,1044962122177134793),(1698,12987070831177568460873),(1699,1751954682080706564),(1700,837768498012176421),(1701,1896059428487593992),(1702,72846082666534654589804701),(1703,1878059874593038386),(1704,14899667097),(1705,126038375449184045097173028),(1706,1720437187243630647),(1707,126038375449184045097173033),(1708,5192851514010108884821016019435672),(1709,4612172461069388365874),(1710,126034132639500296744484900),(1711,118780540864369113610452996),(1712,208915598368813),(1713,106663500767381),(1714,34156213174252132622835785),(1715,132506923622601),(1716,864790095777169465),(1717,869295345141883030),(1718,1396168115247054903),(1719,1603343596663513133),(1720,71939609532131683140452521),(1721,871582328814331690534245572632),(1722,12986944728738130665545),(1723,14351949740946371952644),(1724,1486237360290619461),(1725,14021128846211247677481),(1726,1085496718383702214),(1727,1603340845535633449),(1728,1711436585126027349),(1729,14352066847730554765318),(1730,12101424440460393652249),(1731,199019188805674),(1732,106115422937241),(1733,563012082405703748),(1734,9445737374571684036767),(1735,14462751801482010001480),(1736,1603350193733214249),(1737,500914421684394360923036200985188322295812),(1738,463922444169076791),(1739,131957100380271),(1740,8855491099960051826794),(1741,1603340846676647972),(1742,1720568578212331599),(1743,10920972421984172711972),(1744,16644915299),(1745,208915598680141),(1746,127007083389081),(1747,195721459228708),(1748,1873531533605134386),(1749,12986944728738600050713),(1750,127006345191599),(1751,14499523693536048365572),(1752,1080992568462663776),(1753,132507124949193),(1754,1477227411921223688),(1755,14094447511377026187358),(1756,1080992565509873716),(1757,128654940856372),(1758,954862637811957911),(1759,32644613074284487991795737),(1760,1657386792527847503),(1761,136355147202671),(1762,210014103330863),(1763,210014304657455),(1764,1711436583582212125),(1765,14295793757),(1766,94569275646117),(1767,4169450608248899756111),(1768,229260322119787),(1769,1585320400450560032),(1770,1004412131129745566),(1772,563010433742258268),(1773,4058725100662133604402),(1774,33249076024624198285975602),(1775,1071984270166646959),(1776,4058770141606411051078),(1777,144292685089085652270550895188233391587332),(1778,14462598669197799194630),(1779,12282175583),(1780,1135039062929211444),(1781,1008908583193346100),(1782,1135039062929571936),(1783,2810220603309908588976692374500542451345211444),(1784,1396148323769171990),(1785,120408737923126),(1786,228705801035831),(1787,1035920281661481000),(1788,77380144848943669944123561),(1789,11031495253841127014404),(1790,1135019818724311220),(1791,77380144848956864553558189),(1792,72846562344937564031951017),(1793,34897276692587550453281043164595659307010538651652),(1794,196271215050812),(1795,11363464594523139973140),(1796,1121502422168313908),(1797,7708172341677220509474403788480563),(1798,14899863753),(1799,3137899),(1800,1612345296749518883),(1801,8892398120349648781472),(1802,1121527164602491046),(1803,210563859537958),(1804,860248008880275494),(1805,1080966177231274096),(1806,123709890928812),(1807,8560329690579020873890),(1808,819742003801809045),(1809,999899183438823573),(1810,1711436585058967637),(1811,9445737374570878591129),(1812,98966449619093),(1813,1067474619869798548),(1814,1121516718034165913),(1815,1071983718196240559),(1816,9298154414233064259749),(1817,1135024216569454745),(1818,12101392913613734617113),(1819,9445813953358340825247),(1820,103915929772194),(1821,959366236969574536),(1822,104575662488404121520398365),(1823,13577312605488443662409),(1824,121510733455532),(1825,1008928926708850846),(1826,1085494517682479270),(1827,2089298664070889265111775794298884),(1828,269893900405549592242462785540),(1829,17780270328602092265278209970992627716),(1830,8892398125847408255189),(1831,13577366650333441122352),(1832,959378882359926933),(1833,112163139592373),(1834,1013420430030463129),(1835,123709353722004),(1836,8781695141206379913374),(1837,1878069771338784859),(1838,12544222866021097578525),(1839,1040440927007817886),(1840,132506654941337),(1841,1076489519061254295),(1842,999899734268461214),(1843,1040440928283123895),(1844,14094393438491462467694),(1845,113262651236535),(1846,9445818463005819003055),(1847,8523355142587386716296),(1848,127558852468905),(1849,132506654793897),(1850,130857387450534),(1851,905332939461943454),(1852,127006948999314),(1853,127007083389097),(1854,7121231435306550722696),(1855,1157548814259364036),(1856,15100797078),(1857,4612172441275964235802),(1858,127558852812995),(1859,113262651170966),(1860,846776247359185044),(1861,8377598313280522735265044985069572),(1862,8892344075503443386521),(1863,117110941851801),(1864,8892371081156141301896),(1865,9445818439364641153184),(1866,9445602261084432310432),(1867,1153045213423902880),(1868,9298194960917522522197),(1869,9298240005711365652548),(1870,27918164071),(1871,210563725279300),(1872,1135023667215573083),(1873,486440441366429732),(1874,71333744647247422305935524),(1875,1135039062928982040),(1876,8855491124144743628838),(1877,8634112159974756696119),(1878,72846488535439421625344175),(1879,138555110064358),(1880,9445818456959444811977),(1881,8892402623947866644649),(1882,13208377722364716572713),(1883,9445872506202152771771),(1884,76171182108828090672513192),(1885,8892344059559652171936),(1886,112163139526820),(1887,8486457095857577295910),(1888,1612349146919657510),(1889,11585118262331840045082),(1890,7859231815839272689813),(1891,1080966173539754042),(1892,128655746375789),(1893,1486240109874995269),(1894,1607845546419511351),(1895,9335137999663073337517),(1896,1724937488067649577),(1897,72846562344933714600403120),(1898,1603350193397997645),(1899,138554573144173),(1900,25692219556204164505796614),(1901,196819493969961),(1902,5192893616666457123424463413010607),(1903,52178243255081260602010120081843200026),(1904,113812272791734),(1905,4612149942521025634345),(1906,1135044011402985664),(1907,1711499815500619836),(1908,1135035764393869423),(1909,563003836001329229),(1910,960756323050346804231322861572),(1911,128108004475077),(1912,7121258459103539544200),(1913,14020390286112150356027),(1914,108864671596693),(1915,8855392020768249675860),(1916,199567937781810),(1917,14020642490993509113948),(1918,113262516879511),(1919,11585118260682169860122),(1920,68726657818669),(1921,106392851688470108567224412),(1922,131957100691567),(1923,136904634491092),(1924,954852741670437013),(1925,1139543211641413805),(1926,14020390289414376366172),(1927,9298240000213002199125),(1928,1860040527677186101),(1929,3948067149268398809129),(1930,170158299238519165949625360481938172854276),(1931,8892344074403931758751),(1932,959378883769442473),(1933,8560248631284561658051),(1934,106115154436265),(1935,10182981076687983411221),(1936,1135039062929473620),(1937,1008905833139126424),(1938,6641620594089442721928),(1939,1135017065582338117),(1940,4612122917622981779509),(1941,633898146602654643219580125360),(1942,102767992727026588422127636),(1943,136905372737705),(1944,851275448671584392),(1945,126456052408487),(1946,7220805245081456353340006162628614),(1947,1116991667460038697),(1948,1612349146650763299),(1949,1914091971288031279),(1950,106663500783767),(1951,11363577185613537116185),(1952,37782916796577929981739082),(1953,1053968770869878868),(1954,114857251031329648493436988),(1955,8080633278769701126292),(1956,14020606462196490149980),(1957,14020606462192798892090),(1958,7121298999746791547040),(1959,1711499812682047580),(1960,102766959763461580337676370),(1961,93090424327064095132254233),(1962,1053968770064572488),(1963,878301993499820183),(1964,1135039063130857669),(1965,3615944689500274704420),(1966,4169459615447751761993),(1967,242661940067096224629841535001),(1968,563012083211010128),(1969,138555177050236),(1970,873797844787806359),(1971,72544183262027124739407982),(1972,8560329698827103183043),(1973,52178243255081260601996605983754985491),(1974,9187564039375807799349),(1975,563009333156814868),(1976,9445854494001390379061),(1977,16712081609),(1978,1135012665723953243),(1979,12986944728738130272281),(1980,14094393464882962612286),(1981,119988322814695694584037380),(1982,210568624447595),(1983,871582331471207837581767057492),(1984,1053968769527562278),(1985,107603253436822849469349984),(1986,8855482113652927545480),(1987,8892375574860164022408),(1988,113261980008599),(1989,3136275284443902844953),(1990,16712081577),(1991,33234594397070566741340435021805559833),(1992,1080992567657357396),(1993,107603031922717144818294820),(1994,1139547610426122409),(1995,62129588224062),(1996,1080995317913600191),(1997,15503966415),(1998,594271671346753880898440675381),(1999,102767550005180364734816341),(2000,8265006136767796158600),(2001,767595366769121160316886384678),(2002,279807698323514002842111615017),(2003,9298240005718681542853),(2004,136905037144261),(2005,1008923427405570206),(2006,871570240589225271613673144372),(2007,138555110015085),(2008,8597223180926402977959),(2009,12961453745653626024509715028163739652),(2010,37783101322573158076080181),(2011,72846562326909967893078152),(2012,8892375578158967365768),(2013,11584929111147557642266),(2014,1071985917487825005),(2015,13577366650333441040457),(2016,15385080012813586194474),(2017,9298239979326844829757),(2018,896344759624742164810521477194),(2019,13209003790334295916614),(2020,72846340826355751168843929),(2021,107603032030833776471711840),(2022,1860045475479511093),(2023,114857251031325798861062324),(2024,136353670561861),(2025,127006345191587),(2026,1135026961187086431),(2027,819750801170038951),(2028,199019188805706),(2029,74960263815619088436625428),(2030,130305819451548),(2031,8781690601870007148695),(2032,7527140876318724554900),(2033,9298167940976811221148),(2034,76171514123193772030501000),(2035,1711471770638966869),(2036,69823288358016634351583384),(2037,1044962122109927575),(2039,9335137999114458538165),(2040,117111747289236),(2041,14295867540),(2042,1135044010328981673),(2043,8892344063958369992840),(2044,8301994212603360493704),(2045,1053952271551668296),(2046,1711436585461620827),(2047,4868347817744526730097136465829973),(2048,4169401061505367711817),(2049,9187559539626552664200),(2050,136904701206693),(2051,130306893586637),(2052,37783101322573159217193033),(2053,1121524415822520373),(2054,37782916801080430097506354),(2055,4259921471263128762021278720678215859725975556),(2056,4259921471263128757069216332081797151089278980),(2057,990909029500231852),(2058,9298275966336650412092),(2059,1085498367583838409),(2060,9335065923376331079840),(2061,132507192058014),(2062,1135039062929375304),(2063,77378779596215884910428319),(2064,1040444776573755561),(2065,41377089701771600513166125829488025652),(2066,136355548881003),(2067,8892371081156141301924),(2068,121510330736788),(2069,122609372487854),(2070,9335115474518916210876),(2071,9335115474518916210869),(2072,2974043),(2073,4169450608247355957303),(2074,9445746396615688069273),(2075,9335137992515241025689),(2076,102761830983068567139164197),(2077,242661940399196172998576349234),(2078,9298244510966770606236),(2079,8892344059559652229280),(2080,8892344059559652229273),(2081,119860996079699),(2082,1845904794950037420999055448784900),(2083,7859195780993396179095),(2084,981901278274281512),(2085,1035947775290556499),(2086,1139534415615500477),(2087,1927594522087743541),(2088,554647916026431890785581834265),(2089,41875550185335663973398598518875766834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c17e83d12021 0x72457087ef10e2 0x213c42c8ae510a6 0x27347cf82d70662) (w 0x29ac48c895513f6 0x39c2298def07de 0xfac4c143ef8b7e 0x235c61e8ca890cf)) (q (w 0x30d62158622958f 0xf341e281771165 0x32a63d98f069167 0x2aaa698cd3113d9) (w 0x2aae7e286d709b2 0x2224602878d114a 0x14a42098b5516d6 0x1414299859d1b9e))) (q (q (w 0x29ac5308ee914ce 0x128c5554dd78e2a 0x235c602878d187a 0x2f544c188d511a6) (w 0x29ac5308ee914ce 0x1c5428285331bae 0x375e7d486c89557 0x37b476b8c591555)) (q (w 0x33cc4354aab8e2a 0x2f4c52e8ee99926 0x3b5c782901d1a72 0x23046028c3d15c2) (w 0x155439188c71192 0x37b476b8aab0a36 0x18fc01587150d92 0x32a438a86930e1e)))) (q (q (q (w 0x38422b4aab8f66 0x34e6555864488af 0x2ab42d185011c79 0x1f4c3c5876100be) (w 0x403a40dc81b1042 0x1724489818b06d2 0x214c5708871118e 0x16845c3884f15ca)) (q (w 0x592410c9551232 0xccc7a989fb037a 0xb64463845b0fd2 0x1c745078fc30362) (w 0x13c4108a4b1e0e 0x29ac21d8b251462 0x26cc0658a2115b2 0x5961748a3f0b7e))) (q (q (w 0x390a0d8c7191555 0x35045388d51075a 0x413c16b8a0f13f6 0x1ecc52e85ed115a) (w 0x16fc7cf884f0eea 0x6c452584f90aae 0x29aa556cb25147e 0x413c50787171042)) (q (w 0x2e1c2ab84f90eea 0x3c1c51885ed1496 0x59431a863f14ba 0x59651f8aad1366) (w 0x31ea31fc5571725 0x2ae2410ce790a4e 0xea4314868b064a 0x60c5894aad9cce))))) (q (q (q (q (w 0x2c4e538842d1aa2 0x29c4589892f1041 0x35dc51f48219aa2 0x2ec3bf884b0a3e) (w 0x121c1f685550292 0x1c9439382ff0386 0x26444aa891905fa 0xfb658483d11666)) (q (w 0x24d4497c71b14c5 0x3f0c3d989cd1627 0xb5c6d4887d07da 0x29ac41089fb13ca) (w 0x97a1f6ca2115e6 0x13e41fe83ef0be6 0x2ec1ae845a87df 0x1d540ce84d1078e))) (q (q (w 0x292c2b083ef14aa 0xb5c5188a3f0e3a 0x27ec4e68331127a 0x2c4a1f7ca6b00ba) (w 0x1662589c7eb152e 0x1484091849702aa 0x2c4c18080bb0a3e 0x27ec1988a6b05ae)) (q (w 0x2e7438e81c91042 0x386c1f6839307de 0x2734198893d15e6 0x27ec4f28a210f66) (w 0x1c644a941559042 0x231c39f872301ce 0x39e427885315c2 0x145c05d879f0245)))) (q (q (q (w 0x29ac49e870d01ce 0x295478787b307fa 0x28c451f8155173a 0x37bc38e8a0e81cf) (w 0x295478780e7072a 0x28c441089fb173a 0x288451f815505d2 0x34b42ef8c2a81cf)) (q (w 0x8ec07343ed9a5e 0x1c343d9893d07da 0x2f82073c8b902aa 0x35fa0aac2d70392) (w 0x1ec35c43ef95da 0x302454a45df80f2 0x2d345ce8eb88d73 0x2a3a3cfcaf301fa))) (q (q (w 0x1e7c5104b138252 0x1e7e0738b2505d2 0x350463a83b911c9 0x1c3459280fd12ce) (w 0x2884073879f13ca 0x13e47478a3e8f3f 0x1c6c76348e59a22 0x16841c588e51727)) (q (w 0x2e745358a550bda 0x14cc0738a5d15e6 0x2794020879f13f6 0x185c2d8438b9442) (w 0x234c10e831f1db6 0x7a43e487f31112 0x35ec68e9044843b 0x2c24599884b1aba)))))) (q (q (q (q (q (w 0xda41b5821d10fa 0x273419881c916c2 0x255448c85ed164a 0x1e7c4fd82d71322) (w 0xe2c08480e714ba 0x29ac3aa8a550ab6 0x8763868a210e92 0xb5c2f683311aad)) (q (w 0x2bcc38e8eb88717 0x3c1c7168b9d164a 0x39c510821d1496 0xeec115832a843b) (w 0x874073864501fa 0x309a115c9fb0e1a 0x3c1452583bb8ab6 0x16c65358d391dae))) (q (q (w 0x39c52e8f291725 0x185e5ce8a5513ca 0x185c3cfc7191495 0x39c5ce8a550b62) (w 0x8ae1158a6b043a 0x3847f090291a5d 0x87407386450456 0x2c245d0892e8457)) (q (w 0x1cfc62d88d31d8e 0xf0c2d089e50726 0x8c45258a550622 0x15542c38e1d02b6) (w 0x37c0cc851f0246 0x1c3c322822b00d6 0x39c52e8af314d6 0x1c32115ca21043a)))) (q (q (q (w 0xc4649e823187da 0xba45ce8def14a9 0x29ac2b0821d1462 0x8ac7838a4b147e) (w 0x2ad21f6c33f01ce 0x21ec6d4891305ee 0x1ef4456884b118e 0xfb44f282d70bda)) (q (w 0x13e410e8a3114ba 0x28fc0738f071496 0x16c64fd8a6b0456 0xf1c1ae8bf71225) (w 0x13e452e8755033a 0x28fc0738f071496 0x144230bca6b0456 0x414c52a48e5890a))) (q (q (w 0x13e410e8a5d0c2e 0x8ac7838a4b147e 0xb5c2d8839301ce 0xfb61f689fb13ca) (w 0x2354469885311c9 0x2e7452a85a10e7e 0x24641f68a0f072a 0x13e4084899112aa)) (q (w 0x292c51f8a6b0ac2 0x2884073822b1e0e 0x31540e643ed93f6 0x214c17287730d06) (w 0xff40d3821302ca 0x3e7c82985ed1dd6 0x29744c889190c8a 0x28c4535856109f2))))) (q (q (q (q (w 0x3c1c52585a1147e 0x2d345078b9d14aa 0x87451083ed01fa 0x3a20b2c0e70456) (w 0x3f449e895b1f42 0x5960b2870e81d3 0x5960b2823b0e19 0x181210ec2a505a1)) (q (w 0x8ae38087230a0e 0x8ee00a86c51315 0xfb659082b71635 0xf1a283c56b1749) (w 0x26aa10ec3cd043a 0x27b22d8c9ad0b42 0x185e4d289bf066a 0x35ca472c19b1845))) (q (q (w 0x16c64d389ad0b62 0x36da497c1651365 0x544611495b9faa 0x2f4a4c5c58d0a3e) (w 0x3a8450c49b3985e 0x27142b089c29637 0x41e00c81069727 0x4d200cc0190269)) (q (w 0x354495401b8036 0x40e081892a81ab 0x1aba06dc0db1255 0x34e405b41358bea) (w 0x128e2f684a28d5f 0x408a074c82101d1 0x1364535492b8b7e 0x16d42944be194b2)))) (q (q (q (w 0x40225fbc4f3096e 0x398a611c6690d42 0x109c1bb4c278302 0x86c6778ce886ef) (w 0x18140e183f498f7 0x35721fac7670c0e 0xc02677c7010e0a 0x23da68ec2dd018a)) (q (w 0x36aa242cae5090a 0x58c0c74d398b4e 0xf2415880149aaf 0x35340cd84c71b1a) (w 0x1a1434888ef11f6 0x13bc31e8eb30dfe 0x175c29448fb859e 0x304431984271f0a))) (q (q (w 0x175e592804d0e12 0x284a0bac1751c41 0x71c6cd4c118e26 0xa4c3c5467b8cf6) (w 0x33bc18c42938966 0x263c76344b38386 0x282c5008af31426 0x33be5ce8a009417)) (q (w 0x28026b9c715140d 0x109c0e74d7b931e 0x36ae3aa8708839f 0x28226dbcd731425) (w 0x35cc6754def99de 0x14146f785bf0aae 0x146c7ac870e99d7 0x281c39086d30aaa))))))) (q (q (q (q (q (q (w 0x33ac5028a090ab6 0x35ce1f5851a99d7 0x28046758af31425 0x33ac6bd8a0e99d7) (w 0x398c3314ceb99de 0xcac5af83b30552 0x236c1038491064e 0x147c5ce80db0816)) (q (w 0x1c3c319851b07ca 0x18ac2e986ce96bf 0xc9c21583790a52 0xde6386870f0daa) (w 0x15342468cef0b31 0x24cc1bc861f07d2 0x1c3428d870f0e5a 0x9540dd46cf9416))) (q (q (w 0x1b2470e871f03a6 0x34e415b8b5c84ab 0xe4c12a8a0917a2 0x1b3c06d8207064e) (w 0x232c5848c3d10ee 0x284c66187231192 0x26f428d85210e5a 0x25c449b87b30e1a)) (q (w 0x1b545078ceb0c1e 0x268c50588b91406 0x1d1c1c642b794de 0x3e403883c10346) (w 0x47c1418e3b1856 0x38414d8387127a 0x68e45c87b30e1a 0x75c00e8ff10815)))) (q (q (q (w 0xc2c14188b90f66 0xe3650582b7061a 0x13642d08ad51b09 0xf064d18a031412) (w 0xf043a38b5f0e3d 0x1264203802b140e 0xfac5078ceb00e2 0x1c3c28c80e30346)) (q (w 0x22e436a87b3137a 0xadc1c6870d1416 0x281c67783c0871b 0xe34142802b0783) (w 0x68c1f58a0f19d6 0x1b543d989bd0e1e 0xe3650582b71172 0x17bc50687190781))) (q (q (w 0xc243978a131b16 0x1ecc38689bd071a 0x283c15b83eb0346 0x33ac50586d51172) (w 0xade39c8b5c8347 0x1e9c43b811317b2 0x231c4658b090d56 0x284c6618f4b0ede)) (q (w 0x282c3078971126e 0x283c50484d919d6 0x1d24089ca030086 0x282c45c86d51402) (w 0x268c0d189eb066a 0x1ecc4de41a399de 0x68e3868a0b0346 0x1ecc1c6c8b90621))))) (q (q (q (q (w 0x68e50581a30783 0x2b846bf831f1f65 0xda41b587710fea 0x1aa435588c71182) (w 0x13643b78f4b16c2 0x283c5098d491986 0x2e743a987491412 0x25c449b8a010e1a)) (q (w 0xcc462f8ceb11f2 0x26f40d189d513d6 0x22e45018a0b0f66 0x307c7a545199416) (w 0x2bcc5048a131bce 0x283c5018a01173a 0x282c28c86d51172 0x22e4089451999d6))) (q (q (w 0xcdc3698a0b173a 0x268c0d189d5137a 0x44e50587b30a32 0x282c0898b7b141d) (w 0x2e745d98a088227 0x199c60d887d1146 0x2c445068a03137a 0x1d243898a0f0e12)) (q (w 0x275450581130e8a 0x132089ca010346 0x109c3aa8f850f66 0x29d460841a38e12) (w 0x143c42a8a971606 0xff46bd8a0f19d6 0x282c38786331406 0x36da28cc113140a)))) (q (q (q (w 0x33ac38084f91b16 0x280c1fe8d7b141e 0x44c5028a0b0c66 0x1432089c70f0a32) (w 0x9340d9450d8c02 0x18060828e768a33 0x1b3e0ce87571639 0x344c37c875719c5)) (q (w 0x2b72396c631059e 0x1ad4470472f8d6a 0x125c20547a796ce 0x19e40e5860c91c3) (w 0xb2c6fc48f98efe 0x2e40bd801a8597 0x24dc0bd8018926f 0x6e412e886c82f7))) (q (q (w 0xc9c0bd835b054e 0xdbc15083a1169a 0x66c166807084bb 0x1d5c72983c7078a) (w 0x25c67358d40926f 0x1be24d1c0fd15f9 0x10b407b49bda036 0x124c27840f78856)) (q (w 0x14a407d868a93d7 0x7448134a018a5a 0x28261668e1c9407 0x1b42505c31b0225) (w 0x119a506c6f71996 0x40c00a8429080e 0x3c7419480a1020a 0xeb419444679e32)))))) (q (q (q (q (q (w 0x283e3609016875b 0x2b562da85b70029 0xc9a192c3250c55 0x1c740894add9292) (w 0xb5c58c87309607 0x2d760df8e1c9633 0x37e25afc5671979 0x2d9e3ab82cf09de)) (q (w 0x64c6a88cf10029 0x2f660258fc917fa 0x1c847d7898f12a5 0x1b22608cec912a7) (w 0xc6c5814c2b8056 0x185414e86109607 0x2d062db8b40853b 0x3c6a65ec5b51c19))) (q (q (w 0xfac6e54cc3883e 0x2c24302872319d7 0x33c674e8cef90fa 0x231c46a8cb70f01) (w 0xc6c5ce89d69a93 0x228c4264d7b93ce 0x36e46dd8cef101e 0x19dc369896911e2)) (q (w 0x274a4eac9d50e36 0x2196432899f066a 0x526dbc2d71939 0xac477e4db9832e) (w 0x1784248851a9b77 0x3bca6f3c0711c3a 0x1c6c76b4def8cee 0x38fc1cd88ba9bf3)))) (q (q (q (w 0x228c6d48bbd0dae 0xdac43d887d15c2 0xb5c7808c1b1a42 0x275c6cb8a1f0392) (w 0x25d447e893b137e 0x275c33b83310e36 0x28944f68a15137e 0x1c3c322882102ca)) (q (w 0x44c02e8d7a9177 0x2bd245dc8bb1c37 0x2e7445d8e438c6a 0x2ffa45dcc3f0e1e) (w 0x3ac598811f1636 0x85c3808df1023f 0x214c3fa8d9b0c0a 0x85e50b83fd0ee2))) (q (q (w 0x2a0458d87191b2d 0x289446388d50e46 0x34ac380811e97ff 0x214c3fa82170c0a) (w 0x19dc1fe8bff0ee2 0x26fc4f68a25142e 0x44c5ce8165142a 0x24f4410870d0e8e)) (q (w 0x112208fc70f0c6a 0x47e08f870d0e8e 0x145210bc5611b15 0x410c1fe8d9b1782) (w 0x231c3b88853142a 0x2c6c33b871d0e46 0x2e740b28a170e3a 0x22ec3868747023e))))) (q (q (q (q (w 0x1c343a38b9d144a 0x174c2c48eee823f 0x1c3c08f8d2f14de 0x178a08fc8bb0e1a) (w 0x26c45ce852b033e 0xebc102871e833f 0x6f41c98ea2875f 0x95c0458ed70566)) (q (w 0x187c16a83af0e36 0x5452d86350c36 0x16d42db8527081a 0x30ac06d819f0b3a) (w 0x162424884990a3e 0xfac56b83e300de 0x22e3a38b9d023e 0x187c06d825304a9))) (q (q (w 0x67e70e87470856 0x2e7471183b115ea 0x26c4295817b0e8e 0x7e473242538d92) (w 0xace1148f3103fa 0x67c06d83ab04a9 0x3e6c215861f002a 0x94c5a082b30c8a)) (q (w 0x146c2958e1d02f6 0x22c73f85210d92 0x1d1c4d8811f009e 0x101c081408b8e1e) (w 0x8cc0ea81d100e2 0x67e0fe8bdf054a 0x8246d68dbb0c55 0x3884387819f0c8a)))) (q (q (q (w 0x174c73f80150a3e 0x14a429685b50b6e 0x26c408f804f0116 0x3d5c20585208117) (w 0x22c386419f9c42 0x94e41a8d7a8117 0x72418082d719a9 0x9544ea89e484ab)) (q (w 0x23243918ee70296 0x221454b8ae10fde 0x273212ac9e310f6 0x95474d42b39702) (w 0xcfc38d8ed70566 0x2b044b18ef484ab 0x3b5c12981128567 0x1b1c7cc835b144a))) (q (q (w 0x35a43228e2f03ba 0x7767218e290176 0x38840ee8bf315e9 0x16d42db8157002a) (w 0x1d54294852d0566 0x22c28f870d0e8e 0x252419541dd823e 0x146c1f5825484a7)) (q (w 0x94c70d851f0176 0x14ac2ce8e810e8e 0x1c3423987551ad2 0x1b44b18d630dc2) (w 0x147c08f808b0816 0x94e28d81dd07c6 0x234c5848ef31449 0x24c1ad8113177a)))))))) (q (q (q (q (q (q (q (w 0x7fc76b823705a6 0x397c1298635071e 0x14ac3708e810b3a 0x3941c889631ac6) (w 0xf8c205806d00de 0x146c28f8e2903ba 0x1d1c3aa811f009e 0x1482049c08b0e1a)) (q (w 0x14ac29484351876 0x24c2e985890b1a 0x22e08f808b0e1a 0x2792049c2510cc5) (w 0x396525892f170e 0x29d20eeca9f1529 0x156c32142518ac2 0x1c3c31c8ac484a7))) (q (q (w 0x3440038f6a84ab 0xdfc10e8308800f 0x35ac2da801481a3 0x87607e8b411aa2) (w 0x29c46a884c312e1 0x37444518bb285a7 0x30e43d9800c85ab 0xe3e6d68014801b)) (q (w 0x302c4aa8919201d 0x1c8c13b8d390b42 0x352c43943918e4e 0x21c45848ffc8757) (w 0xec626c896f075f 0x21cc46388d50721 0x11ce1fe89568723 0x149e4fa8db11501)))) (q (q (q (w 0x29822e9c0df0a39 0x2e5c6d346438ff2 0x1b2676b8a6314d6 0x1c3c2a68fb106f1) (w 0x3b1406d8f050a36 0x1d7c28d8f470b06 0x2aac387870d0056 0xde638a86931bae)) (q (w 0x115a2a6c6331e09 0x3dd450c44579c76 0x34e425d8a8e8e8f 0x1dc40e38877165e) (w 0x16841c886c91196 0x3b5c6d8855b1936 0x2e744c8891912aa 0x24bc51889cd1496))) (q (q (w 0x17bc35086b30d62 0x365c78286350a9a 0x168460f4391896a 0x294a364c55b0e46) (w 0x292451786c9173a 0x365c1c88a6714c6 0x36621c8ced70a9a 0x21451e8e2d0e3a)) (q (w 0x34e415b47f994c6 0x21dc3fc872b1816 0x254439188cb1612 0x298c35589cb131a) (w 0x155428d8172856f 0x3b5c30785bf056e 0x153451786930056 0xe447828a670c6a))))) (q (q (q (q (w 0x294c5ce8a1e82e7 0x104c6da417382e6 0x30ac2d785291f22 0x28c449780430d26) (w 0x3c1431a89cd0a9a 0xade1c881730d42 0x1c8c2aa851b0875 0x2a5c41988c9056e)) (q (w 0x1a4c0158ed71106 0x5cc3508391096a 0x1e2c0c6877e856f 0x234c19a8cb7022a) (w 0x33bc05d89fb0f4a 0x30ac6d8852106f2 0x27940e383fd147e 0x24d46d38957165e))) (q (q (w 0x28c44e68043056e 0x255448c8991125e 0x153435086b30d62 0x1a4c0158ed70c6a) (w 0xe440b984b50bde 0xea479141739e0a 0x3e7a15bcb1f01a2 0x2bcc0b943798aae)) (q (w 0x19fc5e841739b2e 0x5cc38742b98572 0xe46673801482e7 0x68221dc8e10a41) (w 0xf141e68177113a 0xc6a25ac74906fe 0x113449e454d8eaa 0x56c0ab85eb09a2)))) (q (q (q (w 0xf1c6fe827f00e2 0x56e583819d0796 0x67a13fc71b0225 0x67e294852d0302) (w 0x1da2226cf8b0b89 0xfec3c18301017a 0xae465f87030be6 0x1fb40f286071afe)) (q (w 0xcdc44188cb1156 0x36022e2c6770392 0x168452a472b81e6 0xe4c7f447ed9496) (w 0x3f540fa8a468ff3 0x1fb66f687ed0b42 0x256c4c1803711a9 0x29ac5338a4f14c2))) (q (q (w 0x37b47908ed70a9e 0x3c1c57987ed08a6 0x378a2a7c70f0c66 0x71c1ec84a9014e) (w 0x14542a1854109ae 0x30f456d8fc70cae 0x30143de80371092 0x234c46b877110a6)) (q (w 0x256c27c85ed11aa 0x29ac5278a610c86 0x1d9a053c92113a2 0x22ae6c58515014a) (w 0x22ac23b83f708c9 0x1aa40b48a771072 0x214c39d873f053e 0x1c8c4608ae1118e)))))) (q (q (q (q (q (w 0x205c23bc5430cee 0x253439186a51182 0x412c52389111312 0x20e678381f50cee) (w 0x12ec76d8321151d 0x21c444488d31a72 0x13e42f68eeb17f2 0x24bc5258a5d1dc6)) (q (w 0x255448c8991139a 0x153c32580a71072 0x3c846f684530fda 0x1c3c3198f0715e6) (w 0x19dc74c8722814f 0x2e74053454f83ea 0x1a045cb8ed4814f 0x22e40538af49073))) (q (q (w 0x22ae38c8172814f 0x55e141815700e1 0x281a141ce6b1a05 0xd64e289dd006a) (w 0x50e0a181470229 0x51e2f982e51159 0x12be25484af0a81 0x29fc5688181020d)) (q (w 0x23861b087c09177 0x148205bc631016d 0x39b24a8c4051582 0x67482083cb179e) (w 0x25d24b1c2c70eae 0x7244b28635160e 0x3c1c1b182d90606 0x37bc07349718a0a)))) (q (q (q (w 0x39e31a8f2f160e 0x25d42688c2d160d 0x258458482e901ce 0x3c1c4b880bb0196) (w 0x15844c28981132a 0x233c2828b330ad6 0x1c6460840e79612 0x2586584821b09a3)) (q (w 0x147a4b8c6311a25 0x2c24073897d19fe 0x25f6332821a81cf 0x2e8c4c4c7d70f81) (w 0x212c38c89810a72 0x1c9c5df8c110bfe 0x238c4018b090436 0x15418181c3124a))) (q (q (w 0xd8c16c80e70176 0x2c242bc40e79666 0x311c19b89a891c7 0xe4c5ed8b9302b6) (w 0x114c29c8353097a 0x1c8416c82e9067e 0x13e44018b3306c6 0x13e451f88cf0ea6)) (q (w 0x3404181415b9612 0x2496599887d0392 0x292c49284bd2091 0x212c821815b146e) (w 0xd8c16c81f50bda 0x1f044b58dfa924b 0xc642f885ff1a3e 0x2ccc1b182d91a2a))))) (q (q (q (q (w 0x1a0434180e71006 0x244c523498d8cda 0x2c241b189251476 0x1c8422988ce924b) (w 0x18b42bc8a4a9397 0x1ca24eacb09160e 0x24644aa8561131a 0x2c241b18a3f02b6)) (q (w 0x27543aa85791672 0x2c244e58b09124a 0x56c58d88ce82b7 0x28820adcb090e42) (w 0xcfc7e78579157e 0x3c1c584872105d2 0x8644e6492582b6 0x1c2c3168635125e))) (q (q (w 0x2ccc3aa82d906c6 0x56c7838b090af2 0x18b45834219924a 0x3c1c5848579147e) (w 0x86610c892502b6 0x2c241b187211e89 0x4ba0adc21902b6 0x2b7c3cf421980f2)) (q (w 0xd8c2bc8ee714aa 0x31ac4e2479f9612 0x311c1818007066e 0x200c599836305b2) (w 0x12f44e249258a0a 0x1f6c3ce89250392 0x28643c3876b0ea6 0x39c1e889611212)))) (q (q (q (w 0x32fc56f879f02b6 0x192c1b18727090e 0x56e584821b1822 0x1e7c0ad898f1435) (w 0x26ec199899c82b7 0x56a3cfc2e910ca 0x15e45104925877a 0x56c5ce89251612)) (q (w 0x2e8c0d48efe82b7 0x49c58949258a72 0x200c6748ec3048a 0x56c48e895901ce) (w 0x256448e8a7892c3 0xf146fe8152931b 0x267603e8ce882a7 0x200c16c892518cd))) (q (q (w 0x2c241b187270436 0x3b0c10c8240924b 0x212c097816919d2 0x200c16c8509018a) (w 0x37241b187270436 0x1c3e085611612 0x1e1c3d8879d0fb6 0xb641e883190ed6)) (q (w 0x121c01280e71006 0xd8c39381490436 0x2ccc1b183031612 0x2c2410d8c110c96) (w 0x351c776400785b2 0x212c00380bd12b2 0x121c012815b01ce 0x2c2439381490436))))))) (q (q (q (q (q (q (w 0x2ccc16c83630606 0x52629c88c4800f 0x1c284851f1481 0x1c9c2aa80bb02b6) (w 0xb641b183031612 0x2f3c01740079666 0x139c66586fd199a 0x5402782c48433)) (q (w 0xf2c0a9819716ce 0x41020a9c2cf1cd6 0x273a10cc19d0432 0x1afc0e486fb059e) (w 0x159c692896114ca 0x121c13a84d1149a 0xd8c10d87270cca 0x1c01380e71612))) (q (q (w 0x56c4ac849f011e 0x2ed2120c75709ce 0x72400340b7816e 0x1f042b38bcc858b) (w 0x2e8c68f87d70f06 0x17dc2f6884b165e 0x28cc52f81cb0386 0xb144e7863d0c62)) (q (w 0xb644ac80b7149a 0x200c584887d06c6 0x1c013815b01ce 0x212c27f812e816f) (w 0x1e0c2ff87b10ed2 0x57434080270ed6 0x2d9c027823716d2 0x1d5c0de86651a26)))) (q (q (q (w 0x8de4e782cf12b2 0x99c11b81c50e51 0x31fc1ca8ce90352 0x32c520880313fa) (w 0x26d465987cb05fe 0x1c12080b71666 0xd8c16c80e702b6 0x1d5c0a941c59612)) (q (w 0x27f419981c482a7 0xba419f89cf02a6 0x26d405b82410e42 0x2de00381c902b6) (w 0x70c5df81490f81 0x1f6c2ff884b1f5e 0xb6452b8cbf0f0e 0x9d401380e71006))) (q (q (w 0xd8c3938487000e 0x56c39080b70436 0x238c0ad8a691612 0x1e40b4899c816f) (w 0x2efc3e080b1025e 0x1dac3d8880305b2 0x39c01387870fb6 0x9d41b18727090e)) (q (w 0x5260038b090436 0x1d5c0ce839310c1 0x15c409f8a5706a6 0xb64174833f026e) (w 0x29a440183630e42 0x3c7a09bc15b11c6 0xcec17f884b0a12 0xb641ca81c90bfe))))) (q (q (q (q (w 0x1ffc3ce81091666 0x39c05b81370ed6 0xd8c393848704ea 0x1c0138b090436) (w 0x24940a4884a827f 0x56c4ac82d90bfe 0x9d401380e70f06 0xd8c3938487000e)) (q (w 0x33a40d48b090436 0xd8c3938137027e 0x2dc00388031612 0x3f8a003c15b1446) (w 0x34bc7168521035e 0x2c9a05bc0e1070e 0x1c2073c0711c3a 0x1afc76941378592))) (q (q (w 0x172209fc1970bba 0x12c420d41499236 0x54e32b81e316a2 0x26020d7cb0b0575) (w 0x309c29641c58e32 0x8de215862b0a52 0x25d2120c1051cc5 0x3044ca42678eaa)) (q (w 0x2c247fe81c48183 0x25e433b8bd11146 0x265431686331322 0x2644cc80c1130a) (w 0x1c3c4ca40c18e26 0x199c36e40c18182 0x26620e2c0990136 0x25d41ae837f177e)))) (q (q (q (w 0x24544518b090612 0x1d402980730182 0x9d602a807700ae 0x245436981730389) (w 0x15c03a805300e6 0x26420e2c05500ee 0x30413a81c50daa 0x1e544524275932a)) (q (w 0x26440b986dd058b 0x1cc48a80990136 0x1dc02b807500a6 0x25d45bd80c100aa) (w 0x14c03989150cda 0x15403b805700ea 0xbfe060827512d2 0x1cc48a82c50389))) (q (q (w 0x1dc02b807500a6 0x30413a896900aa 0xbfc4cc87451322 0x1d144c841c5932a) (w 0x22946d386df1332 0x26c416882f10fa 0x22e44bc42758132 0x104c34e8275087e)) (q (w 0x25404d86290c4a 0x7140de80c1122a 0x1cc03a807700a6 0x87c0ef805500ae) (w 0x7140de8099012a 0x1c542d08980812b 0x21dc3208da71332 0x2543e487cf10fa)))))) (q (q (q (q (q (w 0x24543858267130a 0x14c0e281bd0182 0x15c039807500ee 0x2f7436d409580aa) (w 0x18b44c881730cce 0x6f404c809b012a 0x30448a85ef038a 0x15c03a805300e6)) (q (w 0x2564ca805500ee 0x19204cc4050a35 0x263c4ba406589f2 0x3060fa899a8137) (w 0x1dc0298057012a 0x2644039807500aa 0x25dc4b6409b8136 0x17b45a78c0d03be))) (q (q (w 0x228457088a5180a 0x1d144c886a316b2 0x2544cd809b1332 0x15403b805300ae) (w 0x3eaa04ac07300ea 0x26e6a88bfd02f2 0x1b7c0bcc71302e5 0x25604a8994838b)) (q (w 0x2d9c47d868f11d5 0x9d62c4869484cf 0x409a162c4e70029 0x65c16242ff837a) (w 0xc663ab83c90dfa 0x265404a87b312c9 0x121e5798994880b 0x14c02b84050181)))) (q (q (q (w 0x1cc03a805500ee 0x14c25e899080a7 0x266404a8965132a 0x24e47fa4053890e) (w 0x14e029897480ab 0x14c01181670091 0x15e2b98d0a8047 0x27ba039cb1b0f8d)) (q (w 0x12dc37e4075810a 0x18f4689407796fa 0x30616c8c8a812b 0x24ea0b3c2e11ef5) (w 0x7d44ae84058e92 0x25543a9893a890f 0x121e4ac8487096f 0x121e243870d12b1))) (q (q (w 0x2f4a2fbc7551275 0xcc41788a51156 0x17dc4a586c9128e 0x24fc4ae86770da6) (w 0x12dc243894d1172 0x2802019c70d080a 0x3962202c637084e 0x3e6a243cc6f2036)) (q (w 0x36342f444b78b6a 0xce01989588bef 0x1c8a312c19d1575 0x2b52268cb0909a2) (w 0x18a6277816f12c6 0x2b8440b8bef08ed 0x19dc35287231182 0x14c019856109f2))))) (q (q (q (q (w 0xd6c0bd852c88ef 0x27e04f81d682f7 0x4760c980fb0239 0x18a60ce86291575) (w 0x27c45028227129d 0x297c6ca89fc8c83 0x18f422746db9422 0x11162228a10889f)) (q (w 0xdda36ece1d2025 0x14c53d470b8c5e 0xcc0298b8e8f2b 0x14c01987808f8f) (w 0x1f2e0298a928f03 0x2a323bfc0530efd 0x14c3c147cf80a6 0x17e029805e8f07))) (q (q (w 0x1daa3c3c0530f0d 0x14c03f476b80a6 0x14c3c2407f8066 0x14c3b647858066) (w 0xcc3c5476d8066 0x14c3c7478b80a6 0x14c53b478f8066 0xcc3b047ff8066)) (q (w 0x1da601987688ec3 0x218601980531a75 0x2a3b2c0330ec9 0xcc68b400b8066) (w 0x25e01980969157 0x231601980531c05 0x34922bbc0530aed 0x3792471c0530066)))) (q (q (q (w 0x364a47dc03300a6 0xcc3b349158066 0x246e0298be88ecf 0x35da492c0531abd) (w 0xcc6d7493b8066 0xcc02987d0927f 0x23a602988e88fa3 0x1de21e9c03307a5)) (q (w 0x216a3bcc03300a6 0x133242dc03300a6 0xcc5d144cd8066 0xcc0298cf8928f) (w 0xcc029889e9297 0x25360298e46913f 0x360a4aac0531c91 0x351a4acc03300a6))) (q (q (w 0x14c68f495d8066 0xcc5e249618066 0xcc78a496580a6 0x14c40f496980a6) (w 0x203e029880e903f 0x25b602980331e69 0x25d602980331db1 0x104602980330821)) (q (w 0x2a2a4bbc0331d15 0x14c0e6497980a6 0x14c01982f0839b 0x26060298c1285e3) (w 0x261601980531885 0x21e6019805310f1 0x4b233cc0530cf1 0x12aa096c0530066))))))))) (q (q (q (q (q (q (q (q (w 0x1212255c03300a6 0xe7a242c03300a6 0xa4a1cfc03300a6 0xfd2149c0530066) (w 0x392a1fac0530066 0x206a4c8c0530066 0x171240dc03300a6 0x35222e2c03300a6)) (q (w 0x16b24cac03300a6 0x23e22d6c03300a6 0x14c68748f980a6 0x14e029898c9333) (w 0x1dfa019c03302cd 0x1d843bf41678f16 0x15044a78980931b 0x217c46388d50a86))) (q (q (w 0x266e79e852a9303 0x26764e78f3713f9 0x15144a3855d0f05 0x38f44c849cb8a8e) (w 0x19d4339877e93ab 0xca40ef8e188ce7 0x409453246758656 0x278e608872293bb)) (q (w 0x21b22bbc14b0aed 0x5cc4ee4a0583a2 0x18442548c6c93bb 0x23544698c050f1a) (w 0x17d43518dcf0e76 0x281e2098e348953 0x296e29585db0869 0x1cdc48f82cd1165)))) (q (q (q (w 0x91c4b04a6391de 0x29de06d851e94cf 0x38448f87351d11 0x26ce4d98c948e6b) (w 0x2db253cc28f12f1 0xe143864a7b8b7a 0x7760ee8eb4870b 0x31d2370cbc30dc1)) (q (w 0x29e44734a8b8206 0x301461e8b4f04e2 0x14b40c18dd494f3 0x2a36295832b0652) (w 0x2b8443a896f12b5 0x2a3e6c2882b1062 0x234206801d0421 0x35b44a74211811e))) (q (q (w 0x3b5c0b986d6881b 0x229420681130e36 0x20ac4178ae10fe2 0x2a4e19a8043087e) (w 0x1e3a54fc3950225 0x8b415b4827904e 0x1d1408b8749096a 0xade1238760845b)) (q (w 0x2aae12282431321 0x2f22560ced10265 0x1b047f54ac59fde 0x36cc53f8ad10c5e) (w 0x2c6e4758ea49627 0x12ea58fc8eb2059 0x2a523d7ce3d0f5e 0x1f140f84a95866a))))) (q (q (q (q (w 0x199c7d241f18f1e 0x5cc3348bd28f8b 0x2d665248a451496 0x2db66938c2f1641) (w 0x28625bece170e79 0x1d4c50c4b818e92 0x2e065c08a4e971f 0x2e0411c87b3148d)) (q (w 0x1e3a11cc70d171e 0x291a022c0450efa 0x2e063878a290c66 0x2e025c7c71b1821) (w 0x263c52581f5010a 0x293c28285bf08a6 0x2bcc50c4b819432 0x228a5c0cb811727))) (q (q (w 0x29245ac85ef19de 0x292633b86d30b7e 0x104c2588ae90fa1 0x10fc5e982b91a4e) (w 0x136441688711146 0x1aa43ff42b98086 0x229465a8bd30963 0x1104415882f15c2)) (q (w 0x1f3c5b6851b07d6 0x230c48b85550ade 0x10c15c8b090e46 0x271448482311356) (w 0x44c26c86770472 0x2e4c5278b81146e 0x1c6c5148239127a 0x28dc45c8a291492)))) (q (q (q (w 0x293c0fa8a471702 0x1c6c52442319726 0x293c5c08a371452 0x7d452388b91726) (w 0x8c401a8b93149e 0x286201ac2390da6 0xd601a8a4b131e 0xd45228b9d1431)) (q (w 0x8e635583ec8463 0x24a21f6c2311499 0x206c135482b927a 0x31b464b84d70db2) (w 0x209c20d482f8d3e 0x109427284549213 0x11562ca88ee884b 0x29fc21385bb0d15))) (q (q (w 0x26ae2148c8c8d17 0xb3c31880770c45 0x27161748b0280ef 0x286606280cd1319) (w 0x882514c7d50ffd 0x27444f484c9066e 0x291627c8b948443 0x41e0838f571ec9)) (q (w 0x3f5a0dac1b50419 0x1d945a1420d854e 0x228c5a98bfb0946 0x73c78342a79112) (w 0x2a3c6758d34839f 0x3f546054035806a 0x34d2251ca5908a6 0x298478384531faa)))))) (q (q (q (q (q (w 0x1c6c4ee4a4794b2 0x1c747ea873b1493 0x18b45ce8a5911a6 0x1c342a68a130e1e) (w 0x1872525c38d144a 0x284c5258d530e36 0x1324512870d0a9a 0x27a416b89d10662)) (q (w 0x27a2198c9ff071a 0x235c4ad8e2d0716 0x29ac5a78889153a 0x2e743868a590ea6) (w 0xcc453081e9144a 0x31ca198c9d113fe 0x3841c388bd1716 0x263c3868d891d72))) (q (q (w 0xcc44108331173a 0x387428e4331944a 0xcac0c1897a8717 0x2c9408f461d8986) (w 0x284e198870f0c76 0x1c3450982d30ebd 0x292e198870f0c76 0x251c47387e10575)) (q (w 0x30f46b786a717f6 0x235c3b88c050f7a 0x2484118895b11aa 0x29842f6864314d6) (w 0x2dc4f481b105ae 0x292c4ff8a1314b2 0x1c3c3d98a350c76 0xcc61988213164a)))) (q (q (q (w 0x23f0c6450e1d 0xac38e851b0a96 0x152e38c86930e1e 0x235c2ae855914f1) (w 0x1fb44ad8d3511aa 0x28d40458a5917c2 0x29843218921164a 0x84c2a5823114d6)) (q (w 0x2f843f6803491cf 0x26dc218808b14b2 0x152c5308a6b0662 0x40a01ac8e713a2) (w 0x25044a2830b1d8a 0x3ae42de84b918e6 0x14a43868cdd020a 0x104c4ff81df0a5a))) (q (q (w 0x30145a98c0d169e 0x190c52c895b11aa 0x152c5358a610bda 0xcc4473804d13a2) (w 0x2e7401a901d144a 0xeac6054035944a 0x147c290855507d6 0x296468c8fd50176)) (q (w 0x28d4045804317c2 0x29ac4e88331136e 0x152e6d590028757 0x14b4473c4131525) (w 0x2f8453583ab01d6 0x26dc19a8a350116 0xb5c26489d10662 0x27fc561871d13d2))))) (q (q (q (q (w 0x14b40c081068757 0xeac47381078a52 0x29ac4e889b713fe 0x152c0458a3517c2) (w 0xeae01a8331009a 0xf0a473ce6715b9 0x3af4729807104fa 0x5408184bf080e)) (q (w 0x14a46768dad1fa6 0x31da13ec10511ce 0xe9c1928e6b0d8a 0x239c294827d064b) (w 0x22c54681051e46 0x88213ec04d0a96 0x12fc0ef83eb159e 0x8864e880430b66))) (q (q (w 0x8242a482371f4d 0x40c11080150b7a 0x14b40c083251fa6 0x28d40458be10a52) (w 0x1c3c4db804d0a96 0xcc401a83ab04fa 0x399c30f83268413 0xd41d5870f0412)) (q (w 0x22e40454209944a 0xd43d982088443 0x2cd43c584dc806b 0xd44c78a248413) (w 0x21d438c84a2806b 0x13045f084411062 0x3c9c4e88043173a 0x263c53580351486)))) (q (q (q (w 0x1d545234325946a 0xcc601a87b30e1a 0x28d44c78a6b064a 0x1912192c9b7144a) (w 0x84c386870f0cd6 0x29ac1988a248757 0x28d41d589d11f1a 0x114c42884a28663)) (q (w 0x28d452185331ec6 0xcc401a86d514d6 0x1c6408f84c08757 0xd436a83ab149e) (w 0x1c42192c331064a 0x44c174854d2016 0x2224469847e8663 0x11fe6488a248757))) (q (q (w 0x1cec39e85ab073d 0x222446987a71db6 0x37e460c44a38bda 0x2b0c02e84a310fa) (w 0x73c1188a610c86 0xc9405389e913a2 0xc9445c8313006a 0x1c243aa8a248947)) (q (w 0x190c68444bf864a 0x27fc16b84bf14c2 0x274405389e90946 0xc940e7823109f2) (w 0xc9423f80351486 0x11fe5928324839f 0x13243b8803715b5 0x8c422988d5014e))))))) (q (q (q (q (q (q (w 0x3c1c4ad87ed08fe 0x73c52c88b914c2 0xc9401a8a4314d6 0xd431c8aca806b) (w 0xb7c0ee4035864a 0x28844f68a1d137e 0x3f6201bccdb143e 0x73e44888ad0a76)) (q (w 0x26320eec4f91b7d 0xb94230845d0486 0x224445686590cb6 0x1d0c2d587fe864b) (w 0xd2617383490eca 0x23ec3ff85ab1bb5 0x1f3c2b180c888ff 0xd24456884f08fe))) (q (q (w 0x117412282470486 0x196432d845f08c2 0x90e38b80348193 0x168426c8ac71779) (w 0x286c50a8a21143e 0x1c4c0b987150462 0x11fe01a8c4f0e8a 0x128e2d08b45129d)) (q (w 0x94225fc36711c5 0x29d4515425189f2 0x3c1c12882308983 0x1302128ca2b0a0a) (w 0x4142260c56109f2 0x13264d68a2b097a 0x103c006801713e9 0x1c74089805d06c6)))) (q (q (q (w 0x1c1427c82311e0e 0x364d680cb0a0a 0x338400bcb210b59 0x414226ec333072a) (w 0x234c26e89f5081e 0x44c5c6815b0fe6 0x130412882310e3a 0x295417489ad1456)) (q (w 0x13e4264400d801a 0x1ed2128ca1b001a 0x4e405581910f5a 0x2bdc63f89c716f2) (w 0x33d43f281df1002 0x1cc46708d2b072a 0x2e3408980cb0666 0x2ae17482310e3a))) (q (q (w 0x13244e387011ebd 0x1fcc05589f5081e 0x2e341b1815b0f4a 0x8c4783871d0226) (w 0x28ac174800d04a2 0x13c28289ad1436 0x44c4bb8840801b 0x20c4436843d003e)) (q (w 0x21540de81c10d02 0x3d443b98b95109e 0x30e42f6804309f2 0x3c1c52889c70462) (w 0x1b4c36a84bd14fa 0x14144d68a2b121a 0x3650d800d13be 0x2ae00684c114a9))))) (q (q (q (q (w 0x16744198a070a51 0x29f47c189831106 0x294c52a89ad1456 0x3c1c38c87b3138e) (w 0x3405582310a0a 0x1c742938112801b 0x13046f682311042 0x2b8452a800d0e42)) (q (w 0x263c2828f8310f6 0x8c2006c7191436 0x263c52a800d0982 0x43c50d400d9436) (w 0x22e400640ab801a 0x3605587211bda 0x282a055c8b9049d 0x17fc7b741918e36))) (q (q (w 0x1e7c0658c8b15d6 0xb5c27c856b1d4e 0x11da127c7210112 0x93c0b281f51222) (w 0x168439080a71bd2 0x93e2828f070462 0x2c24128c71b13c5 0x93e7b9824e8983)) (q (w 0x27b2260c4c110e1 0x22e412744c9931e 0xca127c00d164a 0x319450a44dd88c2) (w 0x149e2b588d510a6 0x141478386d51e9d 0x152429382308a93 0x149e2b588d31612)))) (q (q (q (w 0x9dc14f88fd0999 0x1724391872702be 0x205c43888c70a86 0x31944278ae510a6) (w 0x15ac27c85a1142a 0x1b54510415f8a4e 0x93c0af8b811e0e 0x15ac042800d0a0a)) (q (w 0x57e1278a15001a 0x342b584d111a5 0x39a4540807489a3 0x134436a871902e6) (w 0x15ac783871d0226 0x1d6127800d0a0a 0x13460b98c2513c5 0x214c5848ffd06f1))) (q (q (w 0x2602293c8d511a6 0xde448c89fb10a6 0x15262d084f90ad6 0x302c4f7871b153d) (w 0x15247fe88cb10ee 0x1b5426885270e7e 0x15262d0856b05d2 0xde4605890108ed)) (q (w 0x231c465885310ee 0x227a2a5c5a10ad6 0xde44fd884f196e 0x1344325854b1ffa) (w 0x168427c856b0a4e 0x6e4331454b8c1e 0x1bd441e8ce30416 0x199425e86bb0ff6)))))) (q (q (q (q (q (w 0x1d4c316872313c6 0x64625e81908373 0x4b2105cc6513dd 0x19543c787bd157a) (w 0x1cfc14f889f095a 0x82c65b894f0776 0x205c2a081911822 0x231c460885315c2)) (q (w 0x15242a586d30372 0x57c127856b0c1e 0x1d411885a109f2 0x31947aa415f801a) (w 0x44c39d856b0e36 0x64600685a1129e 0x64442988c704a1 0x16842b5894f0226))) (q (q (w 0xb5c1b64191801a 0x17b440887bd1a22 0x31944808a2d0f0e 0x150c23d813d04ee) (w 0x212439187270a82 0x235446988531612 0x168427c856b0322 0x5a43ff4191801a)) (q (w 0x1f3c39f829f0a86 0x1a043418ae1102e 0x213c4298c550006 0x27dc10585ed161a) (w 0x57c0c888f513de 0x1d411884f90b42 0x1d6127800d0ad6 0x16c42d08b871f59)))) (q (q (q (w 0x3c1c0afc23101ca 0x231c4298505081e 0x302a0c8c8cb10ee 0x5940d8901d0fda) (w 0x232c43b81911042 0x5940d8854e8323 0x6e603a87211042 0x21cc4298d35135d)) (q (w 0x34e43c5420b9816 0x23a4190829f049f 0x2b944298ae110e2 0x297449780e5109e) (w 0x13e42b5820b1232 0x141478382310b42 0x2a445c3420b801a 0x28c44ec89a70d46))) (q (q (w 0x8c42d0820b145a 0x9dc0dc840f1e0e 0x2c940c887230e4e 0x3439085050ad6) (w 0x1c6c7a4419180ea 0x6e6006856b13c6 0x1c343af8d891415 0x305c4d7420b8e42)) (q (w 0x39427c85a10416 0x342828f070462 0x231c429819100ea 0x3960dc88c115c2) (w 0x82e4ec80cb134d 0x208445c8b0302bd 0x232c429887701ca 0x15ac0c881b9118e))))) (q (q (q (q (w 0xce2072c075001a 0x342b585050ff2 0x1c64608817300ea 0x103c00685a11702) (w 0x57e03a882101ca 0x342b5871909a1 0x149c4098fe88323 0x22e40af81910462)) (q (w 0x34282840f1042 0x1f820afc07501ca 0x2c32053c721014e 0x24bc0c6877f0d06) (w 0x17246ba878b1232 0x1941cb83991a6a 0x149c7ff83210e7e 0x24ac5928113203a))) (q (q (w 0x3c1c11885a1014e 0x15ac07282e902be 0x19600687210a0a 0x150c0b484ad073d) (w 0xe7a053c29f0a82 0xa7c190854302d2 0x168457088170e7e 0x1cfc053873a81cb)) (q (w 0x2662053cae1102e 0x12142e488d302c6 0x32fc7b98a1507f2 0x13e447e8065170e) (w 0x9dc437884f0b42 0x15ac46087230e4e 0x2a6c4eb415f801a 0x2304393835d02be)))) (q (q (q (w 0xc4c2b580a7109e 0x342d084f900ea 0x3c341ae8a9a80eb 0x15ac42788c10e4e) (w 0x17e43b240a7801a 0x22b432a83df113e 0x12b4095834b0ffe 0xa7c65a85410a86)) (q (w 0x2b8440b873f0e76 0x168403a833f014e 0x1b4c006856b09f2 0x3c1a03ac8fd00ca) (w 0x141403a8b810daa 0x192006c065001a 0x11f2006c00d131e 0x9428a4065902e))) (q (q (w 0x112400640758052 0x3459588b90e42 0x57e38d84d0814f 0x5a634e81df1c29) (w 0x8c403985611955 0x1ce05387210a0a 0x268433b80cb18a1 0x2a040b4805c8323)) (q (w 0x1fcc4698191063a 0x44c62f8cdb02b6 0x34c40398f070e3a 0x3408f85051442) (w 0x341de89d7014e 0x1ce59c8f0680bb 0x1760068b9d00b9 0x343868751023d)))))))) (q (q (q (q (q (q (w 0x233c13f4169814e 0x304442988c70323 0x15840658f6f1e5a 0x8c44688de909f2) (w 0x14143908ca9081e 0x176053816900ba 0x27920dcca751f39 0x6e42b084f914ea)) (q (w 0x13e402e8169014e 0x3dba0dcc2310ac2 0x6e4518820b0cee 0x6e605381690462) (w 0x304441a80cb1349 0x2e746bd8d690e32 0x1740dc871d0226 0x1ca02ec169001a))) (q (q (w 0x17400687510a0a 0x1f3c1b3827e80e7 0x1204341843d1086 0x36144f18d811226) (w 0x21544298831118e 0x26e41fe80430a1e 0x16fc47889d9133e 0x31ac3698169014e)) (q (w 0x13e402e800d0ea2 0x17603982310ac2 0x8c42b0819113c5 0x214c5ce8bb08323) (w 0x5a40538191118e 0x1cc1188561001a 0x16d40b7405d80ba 0x482039c01509ce)))) (q (q (q (w 0x3207cc19501f2 0x29d45104121877a 0x13e409080a7142a 0x6f46de41698ac2) (w 0x29c28287711f26 0x3c220c8cc1100ba 0x27b4081830b0bb6 0x23547738a8106ba)) (q (w 0x10ac0b98191118e 0x44c2948f9b0e32 0x3c1c38e8b310b5e 0x3408f81690462) (w 0x48402e80a70a0a 0x20ea006c00d173a 0x3450b405d8ed2 0x1c841de8af4814f))) (q (q (w 0x47c3908ff4823f 0x48408f89c48243 0x19cc12789a482d3 0x21dc1b58c9b0136) (w 0x23640018c291612 0x1ab44f681e711a6 0x3aac7c08c950bea 0x3450b88fd143e)) (q (w 0x286c2d08a1d137e 0x286c3a3871b023e 0x285449e81690462 0x47c39080050226) (w 0x394428f409b8242 0x6742c582751e16 0x5a61678d368243 0x2aec0c8cecf121d))))) (q (q (q (q (w 0x1d341c0419589de 0x139c73589368373 0x157c2a041e789da 0x1fc3f1420b88ba) (w 0x9de16b8922849f 0x2fac74281030a59 0x2c0213fc4270c5e 0x2bec0bb819b12f6)) (q (w 0x13b43ab814d1ca6 0x13e43c9438189ce 0x12044aa439f9482 0x171c39187271156) (w 0x21cc46388d518aa 0x4d4230882e87bf 0x1d244f643f998da 0x1c344f8800d13fe))) (q (q (w 0xfac6c589fe887b 0x34bc29085550e6a 0x1ecc4fd89f70bda 0x384386870f0c76) (w 0xe140444449887a 0x11241c683110c72 0x222188c70f087a 0x1c343a9843d95e6)) (q (w 0x5cc3e2444993da 0x1d4c4fd847b93f2 0x26ec5ce89f50e1a 0x274c4f688b913de) (w 0xcc2240c4490622 0x27b422484810e36 0x222188c31113a6 0x2bcc3a983110f66)))) (q (q (q (w 0x10f2044c70d13da 0x1ecc4f6870f0c76 0x8c46e88df28623 0x27fc33b86c90572) (w 0x2244d088f515e6 0x2e744fa83111376 0x27b436a89fb0573 0x1c4c23d89f48663)) (q (w 0x26ec4f789ff189e 0x10f64e989fb0622 0xfac20990470a59 0x17144198d85087e) (w 0x268402188f509b2 0x26ec04489d313f6 0x27bc198843d0622 0x22c4fa43318daa))) (q (q (w 0xcc645c86d50662 0x1c244f78b492001 0x1d2438a89f513e6 0x27c400689ff189e) (w 0x1b544fd89ed0662 0x36ac3168e368663 0x27ca224cb070eaa 0x44c43b871d12de)) (q (w 0x23d421e890b0b8a 0x274c43289fb09b2 0xc444dd80891342 0xcc422489f513de) (w 0x2ce44fd89ef0572 0x25bc38e8230887b 0x20c40ad88750226 0x24cc159415b905a)))))) (q (q (q (q (w 0x10fc1f584130a42 0xae44e9815b0882 0x27ec00684d913e2 0x10f43a4875313fe) (w 0x2244d089ef0086 0x11244fa83111376 0x43c0d1415b8662 0x27b4044815b0c66)) (q (w 0x1c842648ce48113 0x27b2044c08913ee 0x22604489ff15e6 0x17b45a8829d03e1) (w 0x68e58489e282b7 0x2bec68981772035 0x3c62118c2cf078a 0x1c214ec2cf0912))) (q (q (w 0x146c28f840901b2 0xae635d86f881b3 0xc72188c06d1315 0x1e3a040c08105c2) (w 0xb3c82041f383e6 0x10f656a8d508663 0x181c220c2f70e49 0x9d472983868893)) (q (w 0xc1c28f447b833a 0x120658b8a76860f 0x383212ec71b04b9 0x16dc710448595aa) (w 0x12b653f8ad10a3e 0x1f3a25ecad51a99 0x19f40b344c98d02 0x34e1d180d28a4f)))) (w 0x40641e2819b026d 0x23ba09bc74f11d6 0x1d5c0c887371a9a 0xa93)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1049465171914481850),(1,463924643997802569),(2,123156577083445),(3,229256563482677),(5,1842008533760098308),(6,16711131221),(7,210012828319775),(8,32644797429122588878479401),(9,122059616534681),(10,13825851550),(11,115456585169752790955155486),(12,981874339568910491),(13,981891931754954907),(15,99135717566478937183559705),(16,25692699261632521009700884),(17,2804229382568962916361),(21,129758010237125),(22,1085498367583641769),(23,72846599242925462586622112),(24,6815701749346197538292087801585689),(25,1787965339641208836),(26,16913473660),(27,4868357730335105475051072636018744),(28,77380144857965713075740845),(29,1116927346164015145),(30,873798943896756375),(31,106665380077737),(32,905329640121639065),(34,2877899263073795112969),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,8855446078258770772049),(41,74956278805445373977673746),(42,1121519466813325481),(43,1531292598487629901),(46,1490727762825199620),(47,1842014031989407748),(48,1139541013624791229),(49,210030746722351),(50,15237433993832704942106),(51,4612100382032457539620),(52,3136315827835799674905),(56,13691617436),(57,8892344059558712557721),(58,1531274456545771525),(59,633898146676437115914522468521),(62,1342130966160039973),(63,222656339492894),(64,107605835413450544845873187),(65,84626873656075871471214600),(66,4612194978517769429065),(67,574473698879455158262861996185),(68,16711598134),(69,1121528263711826120),(73,8781713157803979694253),(74,77380144857966262361792681),(75,2877899259225504448536),(76,120960574890179),(77,9187514486585700622389),(78,11437233557519181594646),(79,7822338329890272903333),(80,104465886945443),(81,11476992165),(83,136903426310269),(85,115461603332720217512394846),(87,113812339941562),(89,128149162370373057381564435),(90,9335119981415266427049),(91,9298280532616427249817),(92,106663500800151),(96,29622077164319029600886809),(100,4259935080065726246156995236682741340600213508),(103,10182836931263069331474),(104,77380587588807589803393184),(105,113262651236539),(106,959373384130699413),(107,131407411994782),(108,8117526769666771746978),(109,959373385405841557),(110,8892235973167320187033),(114,1022569605868661915266578858038),(115,1013427027637010588),(116,67707668218731977506095257),(119,32643506157037429142757417),(120,1252017190694215698),(121,3137917),(122,596757225156414555084433989785),(123,8892375605648502759575),(124,1013410532143865992),(127,131407344877727),(128,106663500832919),(129,106664910143639),(131,891812793925566616),(135,136905372541121),(137,16711630906),(139,139101174407332),(141,209465354575908),(142,106113543643284),(143,1121522766153515133),(144,9335137992516583301273),(150,36267367550848847772746870389987736727366463242244),(153,14093794414105383624759),(154,13355929156956256428111),(155,9335065923376331079849),(159,596758434229893701691321483425),(160,120960573808661),(161,10330451431642890444808),(163,227054654545955),(164,871611341558262914637089013792),(166,72846082585455016682102953),(167,76473450493255290950525103),(169,108210888596555718231138339),(170,3984938117768413618217),(171,112162870960277),(173,886396200846194710691126198302),(175,9187559515430652199004),(176,1531274456948449348),(177,25635856415),(178,136905305038960),(179,23576857594774246886965252),(180,77380144799395826833367193),(183,8892344075503913148569),(185,136905305702511),(186,819743653069250709),(188,139104932986991),(189,65893762935437774848082076),(199,1297054836638056472),(200,76473450493249244509110465),(202,76473450493249243166810272),(207,7859231819688704393368),(208,1008894837821505688),(209,229263878889564),(211,4612172463818503004233),(215,14094681628726513729576),(216,136905305579689),(217,128451984121095870547787811),(218,1035923583082487973),(219,102266259726501),(220,9335137992517120172192),(223,77380144857966262831554733),(226,111230510578575437300629552),(230,188182603630526434778720468996),(231,124825760321310163221569586),(235,94569275629730),(236,39216972425023949205077171292744253602),(237,9335011877982114857112),(238,32644613101307735023460377),(242,195717969240100),(243,8892344068356080853173),(245,1612350795918204963),(248,23576045938032805247467550),(249,30830486299436118354182174),(250,8389533799),(257,104465886994595),(258,71032915225967506482290846),(260,115456548208702953215082526),(261,104576031423285595912945741),(262,100067035119783),(263,64382827039865519780061333),(264,8486403103245489987743),(267,4612194979067458134084),(268,633898146455049156085924888729),(269,1711436585125765173),(270,1013416031312748697),(272,1121528264114577621),(275,1008926177526276180),(276,103366241132713),(277,14021128846213328314451),(278,626472924107865080545418846360),(280,633898146602654647067132526761),(283,129208120008870),(284,508966135480573993),(285,8671014676764122529950),(288,1076489519061459095),(289,16711639164),(295,167680758104094),(296,208919759659100),(297,14020088499305101828141),(298,1121522765750935744),(300,1058459173606678686),(301,126457461932231),(302,981890834189705397),(303,3615976216347537866802),(304,111228554966928626138579041),(307,77380587593328782959190185),(309,1459212463790161989),(311,14021182889409192509485),(312,1657386792661942317),(314,8892344070555909496992),(315,11437233557519181668374),(316,12080996517),(318,5050914272351448183110397802643608),(319,1085494518890438839),(321,68009678281179353870368921),(329,1751961284318208030),(332,15827743316089871400992),(333,117110136406169),(334,596758131887785350791488250025),(335,25636356143),(336,869297544702107805),(339,69122147965480291470022703284410793988),(345,891811692736086165),(347,117571983858024474969522180),(348,72846488553457669969150128),(349,1369121227842879528),(350,1369155862660497452),(351,1369155862660481064),(354,1085491219281592478),(357,77380144848943669944098985),(360,1080961229026295973),(361,12953510041),(362,54708505532546536245567561),(376,126035128862781461175377924),(383,8892371081156141301797),(387,990909028694925477),(391,959370086870974617),(392,9445813953359213297821),(396,4888650044064751854962995279298734),(397,123157383282747),(399,14094708618988599263263),(400,210013633912911),(402,562164749229097570219575013296928326828036),(406,959372836052836505),(407,815246651719729315),(408,8892344059559652171929),(412,563010433809350718),(418,948299853193923863182257569851),(420,519969735386028427293172324555856571285508),(431,37782510954696407830143008),(440,112163139592379),(443,127558852813001),(444,102767550005180365070360661),(445,106115020202153),(446,106115020071065),(448,72846082607973014214877320),(450,9335174014715727093913),(451,117110606307481),(452,13208985781440727531558),(453,1013427027301466260),(454,9187518997331415728281),(455,1040444776372428958),(456,8560329694975859384478),(463,126039667234707603188310066),(469,1873598057682919527),(470,102816619421846),(471,1589839395522617435),(472,563012082338586697),(477,563010433809391707),(478,16712081633),(479,72846562344937562891100349),(480,1121523315103932569),(488,208915598319661),(489,1765463286167887918),(491,1387139475112747028),(493,1468225710895726663),(495,126941823182455337807937540),(496,127243058445614023782727747),(498,13624737989),(499,8781713157804114108586),(502,1785946),(503,1535786851125076009),(505,14056855885013754445856),(506,973128469260990032959909281796),(508,18482006821439823091943128905371548684303678125333748434354180),(512,132506654728361),(514,127007083274393),(517,112163609419970),(518,1720545485917716535),(519,136904701305001),(520,940872212367771638941302087684),(525,1468216364308684866),(526,1468229558850871362),(530,8892375605649040023688),(535,121510263562434),(538,810733705035440277),(540,227056533880894),(541,995412629060599956),(542,123707340472473),(544,14020088505350134079525),(546,136351925583923),(547,75263897277149083323506841),(548,114861087508179586424184885),(550,3579051196403711025177),(551,8892267502764704694441),(553,1135030266031145053),(554,1139543212782493909),(555,8265100717307773264008),(557,37782326334113491792052244),(563,7859182274594238537897),(568,196270409736286),(569,1603340848153141321),(571,4612194976868434878468),(573,8892344070555104092313),(574,12765570287955625025562),(575,136902621003900),(576,990909029768667298),(577,195719647174733),(578,123708951306414),(579,72846340961473636802683033),(580,8892389116999288594608),(581,71335294173754012357468323),(583,8744797139563191902377),(593,3579082731497110036512),(595,15503794271),(596,508966138702258255),(597,235231277369251942769885536290),(598,69823768108487033637748888),(599,12765561280206010441799),(600,1765473183785664542),(601,1878047777616207907),(602,76473745578086434208088216),(603,15503990991),(605,12986944728738532925465),(606,72846082657520857258508445),(607,309508586679016413513128443908),(608,194076352684124),(612,14499703851815465615364),(614,479138343779741987956530602379912535064580),(616,9187559541269175451740),(619,1657386792662081613),(621,210013902397502),(622,119989835609852520901795844),(623,12396716473473078771788),(632,1008921229322191048),(633,1080978823360118984),(634,1080987069898670284),(635,1080987069898653896),(641,1801489334609272867),(643,102763306790157805840408601),(646,762600988545306953025147281458),(652,578529539658616447770048764928558920663075),(659,2535581007851443782699451441971204),(676,626470506440697811568388743356),(678,9482747956308877836347),(680,94909827262577441050689562),(699,237712598388891330330898038788),(700,1711436585461309493),(726,14093744867360509378590),(745,990909029164490905),(747,1121528264114380952),(748,72846451614928575923609761),(751,13503521126143666995231),(763,633893309866182856396590284959),(765,32644612943664154335805460),(766,15385147558010427162674),(768,905332939461943447),(779,864791195288797241),(780,1035941177416278213),(782,1004412131129876630),(786,8892344074403931758745),(787,8781690621113876734121),(788,1085491218744877209),(799,3984938126017167007817),(800,115460680896443387546615892),(808,120960574906568),(811,1612349146650714147),(816,1715924790449496119),(826,824241202563702878),(828,1747458785141817348),(829,13134590733973237112873),(837,127558852763849),(841,138554573168874),(842,8892344074404200194208),(850,37782916783066031587999818),(851,1612350795918270511),(855,8855491125801930940616),(860,115758447536633894559694889),(863,132507192090782),(869,195720250826797),(870,1080994218401996972),(871,8892344059559786389657),(874,16712081639),(877,9150620990741028782162),(878,1013427027637084332),(880,126457260581023),(889,1040437629345521833),(899,237501088940082),(901,132506655137993),(917,1724947384008138837),(918,596759038729724008855957414057),(919,1612345298024783945),(922,77682818958153849293316249),(930,16980582641),(941,77380144655277889911382176),(942,508966138702184496),(944,1751936541212688388),(945,3984938119419493122068),(946,1769950939722170372),(947,216060678782980),(948,1787965338231652356),(949,1805985234970443780),(950,224855362748446),(951,4612194985665668808784),(952,3449189),(953,3615976216347537866788),(954,3514709),(955,3547433),(956,3136257270044453732370),(958,3252489),(959,1747438439814627332),(960,940872212884411088938564042756),(961,1783467236833591300),(962,220457316237342),(963,1823999633479925764),(964,124825206662251983023669283),(965,213860246470686),(966,3416427),(967,217708537167902),(968,127243058301481241373081635),(970,255039224581488759049782706180),(971,15052948534298516406290),(972,1153054010859290831),(973,3252501),(977,3252503),(979,1720571877149917263),(980,3514649),(981,3547417),(983,29319919523413264909443097),(985,16711999657),(988,1135039063399309484),(989,233103042428978),(990,231453774987314),(991,235302065684530),(992,6369414459848786694579663816376346),(993,752757008528485587979675664392),(995,7017978670445036409790575547867140),(997,255039224581425708654999519236),(998,3481897),(999,1769956437951479812),(1000,479138344104267969859840472735965161660420),(1001,3186987),(1002,3219755),(1004,136345817628696),(1008,1121528264047263912),(1011,210013633863759),(1012,3449141),(1014,9298240003519054299231),(1015,3547445),(1016,3383607),(1018,3449143),(1021,1085496718383702182),(1023,215509513912350),(1024,3383611),(1025,3416379),(1029,3547451),(1030,3219773),(1031,22971841336692315527544836),(1034,131956831944829),(1035,3383643),(1036,3514715),(1037,31608596910420216748407497223438236767691204739076),(1038,231452701007907),(1039,69288544848913867081129281626046824485),(1040,15503646873),(1041,3187015),(1043,179775386009630),(1045,8301935659209926705305),(1048,3481929),(1049,3514697),(1051,3187019),(1052,563003835665784909),(1060,3416411),(1061,229254751731762),(1062,13577366650333440614441),(1065,3449173),(1067,29622261658783013325389849),(1069,2804202359321729925138),(1070,886454532439454422123831173156),(1072,225330175238654026754770034692),(1075,108309479514206),(1076,122059281137766),(1077,196819762864198),(1078,106115422920868),(1083,3514721),(1084,255037713608641146354984435716),(1086,3416421),(1087,187475122028636),(1088,132506722296015),(1091,486442641329258546),(1093,563010432735363132),(1094,1711436585461260333),(1095,1035932929870848162),(1096,3383659),(1097,127244054709397895025958953),(1099,3481963),(1101,3187055),(1102,1139516820744839325),(1107,1711436583582261277),(1108,7121298999746992775317),(1110,227055728476210),(1111,1720507014487474270),(1112,3136275285543548690457),(1113,77379517592082922199187608),(1114,1139515721300426910),(1115,15532464787827211018276),(1116,16711999689),(1117,1040442027056324760),(1118,99517077930132),(1119,8302034753246813757629),(1121,1711436585461309485),(1122,520009945222549892265812205740744759246852),(1133,130305551278274),(1134,8486461650591341248664),(1135,123708951306390),(1136,52178243255080958149180773441946755098),(1137,23576857671343687828996100),(1138,633897843965317315749763096733),(1140,1039986903416344969218399502340),(1141,139101912703165),(1143,139104396091548),(1145,9335137974922853712041),(1147,1531292598890307604),(1148,960749069052707266935260413956),(1151,7822234731155253559447),(1153,132507057873052),(1155,37782916629923850497703956),(1156,2878016373708953075742),(1157,4612194957624632320041),(1159,139103322218668),(1162,61146779990770796011112817503074746372),(1163,1711436584387567645),(1165,973113960970590063238840524804),(1167,139103053717676),(1170,14499577742232557813764),(1171,102266125508775),(1172,1013416031312617608),(1174,210014305083454),(1176,563009333357953084),(1177,14295793821),(1178,1603350194001715241),(1179,8892344065607301841077),(1180,139104932765865),(1181,1751946989861617668),(1182,13423149193),(1183,1769961388371099652),(1184,7859249834636969795720),(1185,139103322153108),(1186,7859249836836194402440),(1187,1787979085415464964),(1188,1040440927611838622),(1189,562164749229097570219685738814962668101636),(1190,255041340828965974745089818628),(1191,210013029621815),(1192,7859218306139835039896),(1193,128655813484653),(1195,195720318378052),(1196,213862461562910),(1198,213861655527428),(1199,1603407919570575428),(1200,225328059175747842285173432324),(1201,72846082662024456885887129),(1202,6896247071901274332296635362852868),(1203,12282282137),(1204,2535556245424138992274185426264068),(1205,11363577187812560371741),(1206,107598382906339412232339474),(1207,1585335794821455952),(1208,77380144857966264375058601),(1209,1396148323836420134),(1210,382843905034723349),(1212,22971398560786952654913540),(1213,113262516822174),(1214,1711498158917771317),(1215,1116993324109840424),(1216,8518921546956674294852568243142660),(1217,62129588387908),(1218,25692219515670119061798916),(1219,9445818463006825767088),(1220,8032611661429480801512135193804826),(1222,22972025741072761161400324),(1223,16712081601),(1224,264946674236686412472698241028),(1225,100065961246871),(1226,1039907416027241510930628386820),(1227,1630365194897940554),(1228,22971214034791723016847364),(1229,122058811130009),(1230,1116992775226982457),(1233,127005875314841),(1237,129206509404355),(1240,123709353795741),(1241,279807698323514006142257422409),(1246,72846488539946319787458718),(1253,57491078444189398967406892503074553860),(1258,3858174576317636185872762697997317640739340292),(1262,16108044399),(1265,208922913775708),(1269,1008927826593300680),(1280,127558852591769),(1281,72846303896837706816471203),(1282,869297544567791779),(1284,8892344074954492879025),(1285,1121519465001287848),(1286,633898146602663654818626011310),(1287,132506654990537),(1292,210472778704296257388619669508),(1300,164382223220766),(1314,3984960641266524790857),(1316,16107659375),(1325,594279229125618075056179708053),(1329,5192923329040751763448861060989080),(1331,2170443155649904483204641665015812),(1335,117111143178393),(1336,13289054361),(1337,3121509),(1338,4612194975768520573001),(1339,990909029030469794),(1341,69521499751084181312544926),(1343,15503966409),(1344,210014103363639),(1345,15532644931812305838116),(1346,23891640325),(1347,3800443657084633423922),(1348,4169446090902021226537),(1349,1035934579205406882),(1354,93695551328666362029875225),(1355,3481957),(1356,3984938122718229372978),(1358,3481959),(1360,272379151208766884959312298022),(1361,1630363545428901930),(1362,1044962120968954014),(1363,1630371791967707210),(1364,1630365194897940522),(1365,264946674236744958718098243588),(1366,1044962120096538807),(1367,3615976219646274076722),(1368,227806659927713056307292815380),(1369,195720318345252),(1370,1603335349118509092),(1371,3383655),(1372,8523395661787611512982),(1375,136905372786913),(1376,3948067154216469585961),(1378,9335137992516583260341),(1380,127007083274403),(1382,508963389050601522),(1384,15503794326),(1385,12987016787981905911881),(1386,15101321390),(1387,128106796474565),(1388,139104932921537),(1389,195719982514212),(1391,1711436584387829820),(1392,3383679),(1393,1085496718316200105),(1394,3416405),(1395,227806659411204222243425370132),(1396,1622111),(1398,2924885),(1399,76473450484245342916714665),(1400,3615944689499939045396),(1401,16980582593),(1402,138554573111488),(1404,127558852329583),(1405,9445818439364976648352),(1406,127005875314838),(1407,33249260510079333622497321),(1410,9445818439365111021737),(1412,3416445),(1413,210014304608303),(1414,4612172463818167459913),(1415,3023205),(1416,140754200354985),(1417,16175128777),(1418,1468216364308684869),(1420,29621818896379103888711705),(1421,626468994028900554141009780900),(1422,9445818439365110866080),(1423,9335115474518916300993),(1424,210014304690223),(1425,25636233278),(1426,16711753897),(1427,120960574922953),(1428,127008492822678),(1430,4058562950183015301158),(1431,1603350193397932105),(1433,3416373),(1434,25636249679),(1435,1720433887635169342),(1437,309514631529470910843974991898),(1438,29621708125842119395303462),(1439,14020507397294648033377),(1440,15100993695),(1443,4058720597063177469984),(1445,1058473471284469929),(1446,106115422937238),(1447,196820165517350),(1448,196819494158374),(1450,196820165517382),(1451,3121493),(1453,23891599365),(1454,5192893617573557325527650999599297),(1455,1711436583984865309),(1456,37782326334113491792052260),(1457,1135044010329055424),(1458,1720507014756220990),(1459,8892393616748611903657),(1460,131405465313438),(1461,495455339551440964),(1463,139101174407316),(1464,1013416029299327112),(1465,9445602263833278406807),(1466,25569247294),(1467,139104865747039),(1469,136905372786881),(1470,60480052248614),(1471,1117024661466939560),(1473,1085495069049077913),(1474,8560329682332281020552),(1475,12544222869319833788441),(1476,136355617038435),(1479,12550381677),(1480,1607835650211070020),(1482,3984960641266122113097),(1484,563008783803654212),(1485,8560194570494699405465),(1486,16711950529),(1487,1715922041267961876),(1488,208915598762076),(1490,12544200348022960726041),(1491,1071983718397690025),(1492,196819762864166),(1493,11363460092572981239833),(1494,1531274456545697812),(1495,7343049350197241128486661276581930),(1499,102761830983068566870712357),(1500,127558852591727),(1501,12148047933),(1502,1720507014755909726),(1507,127558852468899),(1508,9335137998564702724284),(1509,1711436585126076501),(1511,15906611389),(1513,13577312605488510935113),(1514,1720503715951943774),(1515,11437260581316170539030),(1516,72846340826361249263853721),(1518,202867143884836),(1521,210563725279268),(1522,3984938119419493163028),(1523,4169446102448839639090),(1526,1071983718196240547),(1527,210014305083486),(1528,1531277205727518793),(1530,14130629349410131820570),(1531,1080987619654467784),(1533,1612349146650828835),(1536,15348200029416862744649),(1537,242661940067096226279310377001),(1538,3449191),(1539,995398883889938589),(1540,3137847),(1541,12987016787982040137801),(1542,13208364209366475661353),(1543,93090424309049696622772249),(1544,15704498285),(1546,58830785069094),(1548,1603340847884443689),(1549,1603343596931948585),(1550,1612350796187099206),(1552,4612122919274463854624),(1553,4612194984015663161417),(1556,563010432869826620),(1560,4169459615996366512183),(1561,12752183335),(1562,130857454854339),(1563,5192893576766296567811674495852569),(1564,1008926177526521949),(1566,3481969),(1568,508965588275281993),(1570,1071984270166532259),(1571,11363464597822077575204),(1572,8560099994902725992584),(1573,195720318345284),(1574,1657393389933281360),(1575,16711950460),(1577,8190849824066592481353),(1579,267415602438437107638873694244),(1580,15705358435),(1581,4612122917623183138869),(1582,32644797429120939409686569),(1583,102266796671027),(1584,3615976216347537907748),(1585,29622077164319030540410921),(1588,106389051217826614434390085),(1589,140754200436905),(1590,13355951675504417628234),(1592,954870333856481429),(1594,1035928530884771990),(1596,131957302050973),(1597,4612172441275964235818),(1598,1121495274537058363),(1599,1414163272303042586),(1600,127006345191593),(1601,9445746397716005003417),(1602,4612194985665668546608),(1603,196819964190758),(1604,72846562326919315621159088),(1605,29622077164319029198209049),(1607,14899863747),(1609,210013902397534),(1611,13355938164705535516714),(1612,1044931881914916901),(1613,1711436585126076507),(1614,3984978655114875707442),(1615,1053958868621434964),(1616,14020088508102268952667),(1617,563012083009699932),(1618,4612194985665668710460),(1619,9445818464106941358256),(1622,11544002637),(1623,13577366650332568428592),(1624,1751943140833026114),(1626,210013230948383),(1627,210013230915615),(1628,3615944689499939160084),(1629,1013430876397371487),(1630,15101190345),(1631,1711436584387518493),(1632,83419239239165634297397269),(1633,1044952225498603715),(1634,77380144799411771899748512),(1635,1044962121103253700),(1636,1711436585461522509),(1639,9445602263833278390425),(1640,129208120107174),(1641,905316444572688534),(1643,1062977619929817301),(1644,1720480623255535710),(1645,105565600006207),(1646,106115422937254),(1647,1085498367583789254),(1648,11437233557518980210713),(1649,123159329726664),(1652,11585118262331840045098),(1654,117110941851805),(1655,1878118150991347810),(1656,7858875984734499692642),(1657,778311),(1658,11437260581316170539046),(1659,1013430876397641887),(1661,12581102847218529484874),(1662,2842939),(1666,1013416031312617620),(1667,126458065084500),(1670,13171227499348166475796),(1672,441404446032224311),(1677,812187196989004174504354979865),(1678,11363577186163292930067),(1680,4612172440176251281444),(1681,16980574314),(1684,1008921229187940551),(1685,1396148323836420118),(1686,77682671397712058498883720),(1687,120960574726297),(1689,1477295581642145860),(1690,4169428084752600760393),(1691,9445746381770938777753),(1692,1585320401322631193),(1694,1612347497383387177),(1695,11363460092572981370921),(1696,12752183449),(1697,1044962122177134793),(1698,12987070831177568460873),(1702,72846082666534654589804701),(1703,1878059874593038386),(1704,14899667097),(1706,1720437187243630647),(1707,1720533389544751128),(1708,5192851514010108884821016019435672),(1709,4612172461069388365874),(1710,126034132639500296744484900),(1712,208915598368813),(1714,34156213174252132622835785),(1715,132506923622601),(1717,869295345141883030),(1719,1603343596663513133),(1720,71939609532131683140452521),(1721,14765695045),(1724,1486237360290619461),(1726,1085496718383702214),(1727,1603340845535633449),(1728,1711436585126027349),(1730,12101424440460393652249),(1731,199019188805674),(1732,106115422937241),(1733,563012082405703748),(1734,9445737374571684036767),(1735,14462751801482010001480),(1736,1603350193733214249),(1738,463922444169076791),(1741,1603340846676647972),(1742,1720568578212331599),(1743,10920972421984172711972),(1744,16644915299),(1745,208915598680141),(1746,127007083389081),(1747,195721459228708),(1748,1873531533605134386),(1750,127006345191599),(1753,132507124949193),(1755,32644945142701061795405877),(1756,1013423178809458849),(1757,131405465510039),(1758,954862637811957911),(1759,32644613074284487991795737),(1760,1657386792527847503),(1761,136355147202671),(1762,210014103330863),(1763,210014304657455),(1764,1711436583582212125),(1765,14295793757),(1766,94569275646117),(1768,229260322119787),(1769,1585320400450560032),(1772,563010433742258268),(1773,4058725100662133604402),(1774,33249076024624198285975602),(1775,1071984270166646959),(1776,4058770141606411051078),(1779,9445746397715535069340),(1780,1135039062929211444),(1781,1008908583193346100),(1782,1135039062929571936),(1784,1396148323769171990),(1786,228705801035831),(1787,1035920281661481000),(1790,1135019818724311220),(1791,77380144848956864553558189),(1792,72846562344937564031951017),(1794,196271215050812),(1795,11363464594523139973140),(1796,1121502422168313908),(1797,7708172341677220509474403788480563),(1798,14899863753),(1799,3137899),(1800,1612345296749518883),(1801,8892398120349648781472),(1806,123709890928812),(1807,8560329690579020873890),(1808,819742003801809045),(1810,1711436585058967637),(1811,9445737374570878591129),(1813,1067474619869798548),(1814,1121516718034165913),(1815,1071983718196240559),(1816,9298154414233064259749),(1817,1135024216569454745),(1818,12101392913613734617113),(1820,103915929772194),(1822,104575662488404121520398365),(1823,13577312605488443662409),(1824,121510733455532),(1826,1085494517682479270),(1830,8892398125847408255189),(1831,13577366650333441122352),(1833,112163139592373),(1834,1013420430030463129),(1835,123709353722004),(1837,1878069771338784859),(1838,12544222866021097578525),(1839,1040440927007817886),(1840,132506654941337),(1842,999899734268461214),(1843,1040440928283123895),(1845,113262651236535),(1846,9445818463005819003055),(1847,8523355142587386716296),(1848,127558852468905),(1849,132506654793897),(1850,130857387450534),(1851,905332939461943454),(1853,127007083389097),(1854,7121231435306550722696),(1856,15100797078),(1857,4612172441275964235802),(1858,127558852812995),(1859,113262651170966),(1862,8892344075503443386521),(1863,117110941851801),(1864,8892371081156141301896),(1865,9445818439364641153184),(1866,9445602261084432310432),(1867,1153045213423902880),(1870,27918164071),(1871,210563725279300),(1875,1135039062928982040),(1876,8855491124144743628838),(1878,72846488535439421625344175),(1879,138555110064358),(1880,9445818456959444811977),(1881,8892402623947866644649),(1883,9445872506202152771771),(1885,8892344059559652171936),(1886,112163139526820),(1887,8486457095857577295910),(1888,1612349146919657510),(1893,1486240109874995269),(1894,1607845546419511351),(1897,72846562344933714600403120),(1898,1603350193397997645),(1901,196819493969961),(1902,5192893616666457123424463413010607),(1903,52178243255081260602010120081843200026),(1904,113812272791734),(1905,4612149942521025634345),(1906,1135044011402985664),(1907,1711499815500619836),(1908,210030746755175),(1909,563003836001329229),(1912,7121258459103539544200),(1915,8855392020768249675860),(1916,199567937781810),(1917,14020642490993509113948),(1919,11585118260682169860122),(1920,68726657818669),(1921,106392851688470108567224412),(1922,131957100691567),(1923,136904634491092),(1924,954852741670437013),(1925,1139543211641413805),(1928,1860040527677186101),(1929,3948067149268398809129),(1931,8892344074403931758751),(1932,959378883769442473),(1934,106115154436265),(1935,10182981076687983411221),(1936,1135039062929473620),(1937,1008905833139126424),(1938,6641620594089442721928),(1940,4612122917622981779509),(1941,633898146602654643219580125360),(1942,102767992727026588422127636),(1945,126456052408487),(1948,1612349146650763299),(1949,1914091971288031279),(1951,11363577185613537116185),(1952,37782916796577929981739082),(1953,1053968770869878868),(1956,14020606462196490149980),(1958,7121298999746791547040),(1963,878301993499820183),(1965,3615944689500274704420),(1966,4169459615447751761993),(1968,563012083211010128),(1970,873797844787806359),(1971,72544183262027124739407982),(1972,8560329698827103183043),(1974,9187564039375807799349),(1975,563009333156814868),(1976,9445854494001390379061),(1977,16712081609),(1979,12986944728738130272281),(1980,14094393464882962612286),(1982,210568624447595),(1983,871582331471207837581767057492),(1987,8892375574860164022408),(1988,113261980008599),(1990,16712081577),(1991,33234594397070566741340435021805559833),(1994,1139547610426122409),(1995,62129588224062),(2001,767595366769121160316886384678),(2007,138555110015085),(2010,37783101322573158076080181),(2011,72846562326909967893078152),(2012,8892375578158967365768),(2013,11584929111147557642266),(2014,1071985917487825005),(2015,13577366650333441040457),(2016,15385080012813586194474),(2021,107603032030833776471711840),(2022,1860045475479511093),(2024,136353670561861),(2028,199019188805706),(2029,74960263815619088436625428),(2030,130305819451548),(2031,8781690601870007148695),(2034,76171514123193772030501000),(2035,1711471770638966869),(2041,14295867540),(2043,8892344063958369992840),(2044,8301994212603360493704),(2045,1053952271551668296),(2046,1711436585461620827),(2050,136904701206693),(2051,130306893586637),(2053,1121524415822520373),(2054,37782916801080430097506354),(2058,9298275966336650412092),(2061,132507192058014),(2062,1135039062929375304),(2063,77378779596215884910428319),(2064,1040444776573755561),(2067,8892371081156141301924),(2069,122609372487854),(2071,9335115474518916210869),(2072,2974043),(2073,4169450608247355957303),(2074,9445746396615688069273),(2075,9335137992515241025689),(2076,102761830983068567139164197),(2077,242661940399196172998576349234),(2078,9298244510966770606236),(2079,8892344059559652229280),(2080,8892344059559652229273),(2083,7859195780993396179095),(2086,1139534415615500477),(2087,1927594522087743541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ac67080ed0f29 0x1d5c6628b1e8a97 0x60c26380148a9f 0x66c1e485e70562) (w 0x1a3c47788eb0b22 0x157e37286e70eae 0x3622d8c09914ed 0x41429840998132)) (q (w 0xf0c0828f2281b3 0x2a022d9cd410652 0x334481045c592b2 0xb743b445db8402) (w 0x17e602e84628bcf 0x52316c00b0f2d 0x1f3c6c746338846 0x26648f80988c77))) (q (q (w 0x1176230845d1319 0x90a321c1131421 0x3e3c4d34655801a 0x13e42d08d3513b2) (w 0x28fc5bd8ebe8cd7 0x114c11381df1946 0x1c7450b8b9d19ba 0x1c5c01a800d147a)) (q (w 0x3479044538e36 0x11c449a4673806a 0x88655f822088e3 0x47e2298b9d023e) (w 0x1c8436a825d1dc9 0x1684268425d823e 0x1c6c50d868f8ab6 0x1b2636a811f07da)))) (q (q (q (w 0xad40bd88a90a3d 0x1b6411f855506ba 0x228c6c387231dce 0x2a5c43e88911192) (w 0x29545298fcb10f6 0x5cc387861f0d1e 0xe8466e8b7b0e36 0x2e3c12e86c90de6)) (q (w 0x5ee08f83ed08a6 0x30445298cf114a1 0x324c50e425d98b2 0x156c5d088c115c2) (w 0x9742d08a1f07da 0x5ec1f684530e36 0x156c0af425d823e 0x1c841f687ed1bda))) (q (q (w 0x9744c7817b023e 0x37b208fc71d0486 0x1234331415f8776 0x126c803417b8936) (w 0x285c2ab8a1a84bb 0x123672d88d288a7 0x1c741f68c230485 0x28e451f871b147a)) (q (w 0x73c43d46c9944e 0x1b220e7c4710bde 0x285c36a88b9173a 0xf8c0cf44718caa) (w 0x67e7f985210816 0x396a32acabf0115 0x16845de88d31822 0x1c5c01a86d50e36))))) (q (q (q (q (w 0x1b9e38e83ec8d93 0xd2364ca1b0d92 0x40141ad47099efa 0x16741c9852b1326) (w 0x294c384873b0e7a 0x1c741f689530776 0x21b41b78b7b02e6 0x11c41c6871b0d92)) (q (w 0x1c5c01a811f0f66 0x21a42388655071b 0xe345ce860f0b3a 0x2884426880e8cab) (w 0x15942b389bf11fa 0xba419f84d10e4a 0x2c243d98173006a 0x2ef446b8c3d11a6))) (q (q (w 0xe345ce8abf0caa 0x3044373871b0e2e 0xe3638d8717006a 0x73a110c22108e1) (w 0x277c4e38fcb05ae 0xd43478a5314aa 0x1ecc08f80890e2e 0x1b9c38d8221071a)) (q (w 0x30440af811f8daa 0x57e38d8173006a 0x1b9a0e7cbfb07f1 0x57e38b8b9d02be) (w 0x90c0af811f1029 0x28e2110c98f02bf 0x28dc1dd8a17173a 0x3408f871d1e86)))) (q (q (q (w 0x57c3a280351822 0x47c50e42438e36 0x33c450f438d8442 0x304408f8c59071a) (w 0x1c6c0af8745006a 0xd208fc2210486 0x28a4124415f83ea 0x90e38c83ec8443)) (q (w 0x313c39088b915e9 0x3450b83bd0116 0x47c505438d989e 0x33ba238c38d077b) (w 0xd52268cc1118b2 0xe3450d43558252 0x133669c84cc8cab 0x236460288771db6))) (q (q (w 0x1cfc4df8a1511aa 0x156c2d08adf134a 0xfb45ad8d610caa 0x44c01a84d10e32) (w 0x24f41c68fe5023e 0xa268cb0910fa 0x2cbc208868f8b4a 0x28542f68b5b1436)) (q (w 0xe3443e8b0909a2 0x134608f8113006a 0xf7c47187711b21 0x269439f8d450976) (w 0x16844df88fd142a 0x1f9c08f81130ab6 0x287c38c83ed1436 0x134443888d31d3a)))))) (q (q (q (q (q (w 0x11c47f282e9006a 0x28743a2893d071a 0x1d1401a800d142e 0x134638a83ec88e3) (w 0x152364c00711a5 0x13e42684055871a 0x1c4605380348e13 0x1b5438ec38d1dc9)) (q (w 0x196c55586588e4f 0x175c390847e8e63 0x11fe39387450782 0x3d9a3a3c7130e4d) (w 0x175c23f8751871a 0x175e39387470e8a 0x3fec1f6855715a5 0x19e23a3c715193e))) (q (q (w 0x1d471e812b12ba 0x168427c847d1a22 0x1c641f68a170aae 0x30f443b82610e8e) (w 0x235c46c88531092 0x22454088d511a6 0x11fc2eb88b91042 0x1c9c32a811f0226)) (q (w 0x1d639387451442 0x9864e585590a89 0x1c9c03a874502f1 0x28c5dd835080eb) (w 0x44c04482df047e 0x1cd46974179823e 0x38c4292447f8e1a 0x47c2258387061a)))) (q (q (q (w 0x384387838d08ae 0x1d7c02a8470861b 0x1c4c3868075071a 0xe343898b628897) (w 0x1ae44df444b8896 0xfb42d08a1d19b2 0x22416f86170caa 0x149608f8cdb0226)) (q (w 0x112e22587130e21 0x214c43b8f0306f1 0x285c45788d511b2 0x195478383ed0b42) (w 0x3c1c1f6838d08a6 0x14cc03a852486f3 0x16f42944453964a 0xcac19380af02fe))) (q (q (w 0x184c30881df0826 0x168445788d5180a 0x316432a838d023e 0x112c0b9853300ea) (w 0x114c3878639015f 0x95603a825488a7 0x287412a845307d9 0x1d14057425580ea)) (q (w 0x1d450e871507da 0x1d43a28036815f 0x44c05786170896 0x954238871d023e) (w 0x2be7c6803780ea 0x2bc1bcc05506f1 0xde03a8255006e 0x115c49e847f016d))))) (q (q (q (q (w 0x1d42057c037071a 0x2de22580af02e6 0x22212acc9f1365 0x13e42d08d11088e) (w 0x44c78383ed142e 0x316432a838d023e 0x1d601b80750896 0x2dc03a83850619)) (q (w 0x2bc0534037806e 0xdc3a28f73006a 0x1d61c683bd006f 0xdc1c68f8d0635) (w 0x21ea053c11f0226 0x258413040af9296 0xc362078074816f 0x285a1c2cbab0e61))) (q (q (w 0x288202ac07500aa 0x29c1bc440f814e 0x19ac2074379861a 0xe341bc8a1d01d2) (w 0x3c1c1f68557006e 0x15432a8505061a 0x3a6592831a80ab 0xe3408f811300aa)) (q (w 0x13e46ed4055806e 0x287450b86a30bda 0x195478383ed0b42 0x288402a8cdb18be) (w 0x156053811f006e 0xe3408f80e90225 0x24e418d40a7806e 0x44c307809b006a)))) (q (q (q (w 0xdc4eb838d023e 0x1ecc03a4037814e 0xde01b8075943a 0xdc03a860f00a9) (w 0x15603d812e806f 0x44c38683c10a99 0x28ba03ac037023e 0x396c6e883ed0e32)) (q (w 0x29e5ce80368137 0x47c089900b2039 0x1c343a487530e1e 0x36a2074c03713b2) (w 0xcd416f83950136 0x9f44d386770112 0x44c31a80751382 0xd45188a2b023e))) (q (q (w 0x1c3c4c780a715e6 0x2bcc80e803701d2 0x31f203ac037131e 0x47c08987211272) (w 0x47c7b881128137 0x47c2a6811281d3 0x26c6f480e9006e 0x2c9401b810f1172)) (q (w 0x2d4467980aa8137 0x1fdc3fa8a9d11aa 0x2c944e681e9152a 0x26c5798e8f1d4e) (w 0xb7c01b810f1172 0x47c0898089072a 0x7a419a8b2c8157 0x2c940558df70d46))))))) (q (q (q (q (q (q (w 0x2bcc7478ea7006a 0xdc08788b90136 0x44c044839505be 0x90c62c40ab823e) (w 0x36a45848cef1ffa 0x29744e48677066a 0x22416f83950156 0x37b4592811f0226)) (q (w 0x2e747478ea7006a 0x26c08788b915e6 0x2dd47fe40ab806e 0x316438c83ed0fda) (w 0x3a652e80351bda 0xee422886010651 0x3af4184851b0926 0x181c30281bd07d6))) (q (q (w 0x2c94747804d0e1a 0x16747bc412f806e 0x3ff41f680010e32 0x234c0978a971192) (w 0x37b408f80e919de 0x2e7433b80ab0e1e 0x297404d8af3006a 0x3a601b810f1172)) (q (w 0x245c20886a91229 0x2a5c4648da31186 0x19dc677812f1146 0xe6401b8af3006a) (w 0x3af2097c11f0226 0x24425c81b5128a 0x3164186c7190b7a 0x41473b8529025e)))) (q (q (q (w 0x3a41c983270652 0x37b44888a5d1392 0x2bcc0878b9d1172 0x2c9401b8e8f009a) (w 0x57a074c09b0156 0x83a097c03715e6 0xc2c29689451282 0xee470684230972)) (q (w 0x3a3c026870d1cd6 0x3aa20afcb25006e 0x39dc2948ae9061a 0xca409781df020a) (w 0x2ac074815f064e 0x26c5ce8e8f009a 0x1d408788b9164a 0x43c3394075806e))) (q (q (w 0x1d401b8af31172 0x3457980348137 0x1d404d8a270157 0x2bcc01b4075806e) (w 0x3a600680350137 0xdc579898f1bd9 0x38246f5410f814e 0x22457980351e52)) (q (w 0xfb401b811f0226 0xda097c10f0b7e 0x72c471415f85a6 0x12ec6a285ed0c12) (w 0x231c43889190ee2 0x3d2462d80071a6a 0x47c0898de91d4e 0xd42ad85a100ea))))) (q (q (q (q (w 0x29ec24f83ed021e 0x57c46e83eb0dc2 0x263c2df80750862 0x43c01b812f15e6) (w 0x29740038c00825f 0xd42ad812f13c2 0x44c2d08af3131e 0xfb403a8037023e)) (q (w 0x3db47bf412f821e 0x16fc03a8431006e 0x47c089800710e2 0x28f40b9825482bf) (w 0x28fc03a8a3b07da 0x43a107c7130e8a 0x4bc4ed803502be 0x43c097820f01d2))) (q (q (w 0x1abc38740e981d2 0x1c6407480750862 0x3a601b898f01d2 0x47c08987b30635) (w 0xdc0748b7b0116 0x2f4a045c0750862 0x22cc39b410f97ba 0x57e36a80e8825f)) (q (w 0xd4006811f1ded 0x3a43d9815f0116 0x3a47ca83bc841f 0x3bda107c037041e) (w 0xdc3aa80e91622 0x313c045800d02be 0xb52045c11f041e 0x22c38c8a3d0cd2)))) (q (q (q (w 0x29c03a8a3f1472 0x3a41d883ec81d3 0x29c03a8a3f1472 0x235c61e81c481d3) (w 0x12d411682b50c82 0x3a401a871515b2 0x28fc0458037023e 0x1d421880a700a2)) (q (w 0x236443b8d3881d3 0x10443e7873f0ffe 0x57e08f8113122e 0x21dc39f84bb11c5) (w 0x57c46088cb15c2 0x30145978d911db6 0x89c00183df0ee2 0x3c1c51d8c3907da))) (q (q (w 0x1b5401a8d071386 0x3a43a2875318d6 0x44c4828a391352 0xdc04582e9023e) (w 0xdc0558075014e 0x2cfc07986408157 0x22461881730e32 0x47c08986731042)) (q (w 0x10c405380511472 0xd4006867700ea 0xdc57980ab02ca 0xda006c037131e) (w 0x43f64051931e 0xdc5ce811f0e1e 0xdc579859d00a2 0x44c6ca8088814f)))))) (q (q (q (q (q (w 0x212470540ab823e 0x3a608f81131612 0x34e414f887902b5 0xb9c074887111a6) (w 0xc3de8c0505ca 0x34d448c85ed07be 0xc4c0d883ed0ab6 0x47c0898ded0156)) (q (w 0xd405382e900ea 0x183c04d8051173a 0x1c3c32280370116 0x183c02880750862) (w 0x3a602881b08157 0x1e547d1810b0645 0x2241ca84a30316 0x14448c811f0226))) (q (q (w 0x1adc79c876081e7 0x358448b815f0efe 0xf7c602811f0226 0x119a0afc08b05d2) (w 0x2304570873f0726 0x1fd459780f302be 0xba448c83df0ee2 0xfb42ad80750006)) (q (w 0x1440458037001a 0x140427f855b1a6a 0xd46f680e907da 0x2e7403a80a70136) (w 0x1c043078051006e 0x1f42074c0ab0e0a 0x1b7c1388035051e 0x30f443b86130136)))) (q (q (q (w 0x235446b88d9180a 0x29c351873b0006 0x23b405587010c1e 0x271c02889cd09b2) (w 0x1d401b8b9d01d2 0x26e0288ea68007 0x24f41178e53061d 0x26c0708d2d1fe6)) (q (w 0xc3868af30e1e 0x345ce80750862 0xe30780370116 0x183c00182130fc1) (w 0xe02880750862 0x5c2b2856702cd 0x2c246b087231b82 0x19dc48682391b52))) (q (q (w 0xb7c52a8af3006a 0x67c710815d072a 0x1fdc61e80750862 0xcd469587f511aa) (w 0x9f404489c7135a 0x29441e080510f66 0x22c01b8b9d0006 0x14ac075811f0226)) (q (w 0xcba00bc00d0b3a 0x146c4018e4102f2 0xe54540802b11a6 0x3d9404481730d26) (w 0x10ac30f827d0e32 0xfb471680010f66 0x14a42958af30b42 0x44c2ce80170e1e))))) (q (q (q (q (w 0x3401b808b023e 0x390466b400180a2 0x6ec0e9807104ba 0x253c469880302f2) (w 0x44c04483950002 0x10ac06d870f0c3e 0x9f40cf80e3020e 0x47c1e080510f66)) (q (w 0x22c03a8431006e 0x19443314017801a 0x97400b871f02f6 0x5e40dd81d300e2) (w 0x187c46980db1006 0x253c071861b0856 0x2240cf8107072a 0x44c1e087b304fa))) (q (q (w 0x14403a8431023e 0x34579870f0002 0x302a006c0370116 0x1d41f6855b075e) (w 0x294457980350002 0x3452e8037173a 0x1aba000c00300a2 0x1c3c00680010e32)) (q (w 0x602880750862 0x279c6508a731269 0x29b453289cf14ae 0x10ec53b40038002) (w 0x11d42e3400d81b6 0x1a0472d8f4110e2 0xae38d8642802f 0x191a01ac5a10485)))) (q (q (q (w 0x432440378002 0x1d60008a5e80a3 0x279a044c0011369 0x4520408b8002) (w 0x29e0008a328137 0x1d62055c00114d9 0x453440e18002 0x3ce00089fc81d3)) (q (w 0x288a083c00114c9 0x448e41138002 0x57e0008a56823f 0x2e220b2c001139d) (w 0x469141738002 0x5ee0008b7682f3 0xea0cfc0010fb1 0x44bf403b8002))) (q (q (w 0x6ee0008b7e8363 0x15420e2c0011df5 0x4757420f8002 0x8b60008fae844f) (w 0x3f6a117c0011fa1 0x41c442558002 0xa3e000901484fb 0x1b6a16ac0011b41)) (q (w 0x4029430d8002 0xc3e000844480a7 0xe7a197c0011339 0x46e143798002) (w 0xe26364894e8003 0x2aa2042c56b0109 0x1d40838c931c1e 0xfb21c6cf0501d2)))))))) (q (q (q (q (q (q (q (w 0x406c016439f8aa6 0xebe477903c805b 0x99a1d8c593164d 0x18bc21242678e9e) (w 0x9e01381cc8773 0x3d2014c0291309 0x18f45ec40f58c6e 0x960128a18839b)) (q (w 0x82a1dec06f1635 0x2fdc27b420b89f2 0x103e03688e48783 0x862212c62f090d) (w 0x1a2c6a142198eae 0x11161b284be8877 0x1042223c63d0539 0x2a141fa44119b46))) (q (q (w 0x26004815287eb 0x5a0a9c69f1365 0x1c1409640178ade 0x112e132881a825b) (w 0x7600e842b1c3d 0xfb2229c5b907d9 0x15f41f644578af6 0x11c62bf83ec88cf)) (q (w 0xfb223ac58107d9 0x16ec1f6447f8b5e 0x11ae23583ec890f 0xfb225ac58507d9) (w 0x161c1f641318262 0xfb62c183ec8977 0x6a237c53308dd 0x14cc00c401b8a66)))) (q (q (q (w 0x12fe29985968033 0x16f227bc5330b35 0x14cc38f45258a66 0x14ce29985988a9b) (w 0x14322a8c4f91e59 0x18c4118450d8e06 0x6be0d782be8463 0x112a096c2df0259)) (q (w 0xab46a042bf851a 0x383400a42ad92ce 0x18746a842df95aa 0xafa225c0fd14e2) (w 0x1b64230826b0352 0x1964554813509ae 0x21243c688a50c0e 0x2dac4448c0510fa))) (q (q (w 0x7ac3b6426b983a 0x106c41288290eca 0x41c33380e883d7 0x2fe05f8028857f) (w 0x212c23e82e512c1 0x11842a044d79092 0xf8226bc84909ae 0x251c3ff83f1082a)) (q (w 0x914123812912c2 0x17bc1a883530ca6 0x19bc33887830f9e 0x197c1a7854687c3) (w 0x1c1417382e508ba 0x200c33885ef07c2 0x3eea1a7c78d1092 0x21244018e3d024e))))) (q (q (q (q (w 0x193c1aa895887c3 0x4a4093816686ab 0x1ac4359864d0a8a 0x91c27f80b6882b) (w 0x190a05bc65f0a82 0x251c3c145538e2e 0xb3c01b83be8ab3 0xefe4c384e1098e)) (q (w 0x235446983e1069d 0xca40798133072a 0xefc29281810306 0xd7447583b1014e) (w 0x41c0af811f0cca 0x1c5c321817b0e9a 0x44c268800100ea 0x60611682bf0136))) (q (q (w 0xb344c38d8d0a49 0x19940c08737123e 0x26c08984d10e9a 0x23ca0c0c22d057e) (w 0x3cac27880371cda 0x411a1a7c2cd0e9a 0xb2c5b4844301ba 0xb2e00a8f1d012a)) (q (w 0x3cc6a88e6b1ab1 0x14a416581651582 0x3772165c2cd0a56 0xb2c1a743bf861e) (w 0x1c5c321817b002a 0x247c2c9859500ea 0xf12165c74d0e6e 0x3544097434f916a)))) (q (q (q (w 0xb341658091069e 0xb2e3a68737123e 0x5945608e8701e5 0x28340df84f10c7a) (w 0x23c04680ff16e6 0x247c2c982cd0596 0x5ec3a681070e6e 0x3fe03a87170c86)) (q (w 0x14043bf82b706a1 0x376c1f088031a9e 0xade099839511a6 0x200c1a98a6706a1) (w 0x1d0c6ed88d309fe 0x194c12382608597 0x2124401834f86ae 0x14fc29c80b686a7))) (q (q (w 0x2de424878d06a6 0x2dc4448c33190d 0x19c433785ef023e 0x197c1a68546816f) (w 0x206444a8e3d1322 0xe6405b904f0f7a 0x3cc1658393072e 0xdfc04582d9056e)) (q (w 0x40c080ff06ba 0x57c08f866500ea 0x41c338866f0bde 0x1c5c32184d102f6) (w 0x8b415f809b0226 0xc0c19b8cc0816f 0x197c44a87e9188e 0xd343b589910f3a)))))) (q (q (q (q (q (w 0xc0a07fc2d9024e 0x1dc43f486090282 0x201442f834e8283 0x5940e4814101fe) (w 0xe541cc80f31ce6 0x17bc08f82cb072e 0xb6404d86710cde 0xd540a0880481ff)) (q (w 0x10542ae877f11c6 0xb64338866f0bde 0x238a0a0c1c90d62 0x6061ab8351024e) (w 0x5040b2809500ed 0x193c0c088091032 0xb6407f869d0d62 0xd74399837f0116))) (q (q (w 0x19bc0af811f0cca 0x13440bd874d0ce2 0x3fe04d87170c86 0x193c20a8cfd0301) (w 0xe4c16541418d62 0x17bc08f8141078a 0x13440bd86710cde 0xb342aa87170c86)) (q (w 0x1d343328737123e 0x2a8c81885408283 0x7640d2894708ba 0x4ac094878b0516) (w 0x190c08388e306b2 0x60608f87830efe 0x235c2a283430e85 0x2a8c44c88971032)))) (q (q (q (w 0x190c083818108be 0xd044a38dda8303 0x1d0a0ecc4d1048e 0x234c32f845f11c6) (w 0x6044038803112e 0x5ec08385ef03b2 0x247c166855509a2 0x1e0c174874d0e6e)) (q (w 0x47c38b864306c2 0x18c45898f2a8303 0x247c16685930302 0xd620c0c74d0e6e) (w 0x238c43181291016 0x1ac4327841512b2 0x5041b0877f0302 0x5ec338866f023e))) (q (q (w 0x26c38b864309a2 0x2dc07f87370aaa 0x44c3a68665020e 0x4ba0a0c2bf045a) (w 0x5040c0c08b070e 0x3fc39b891f059a 0x1d343328107016e 0xafc089809b045a)) (q (w 0x50416c81808283 0x3fc39b891f059a 0x1d3438b8643016e 0x41c332809b0226) (w 0x3c2205bc2bf045a 0x1bc6e681d712ce 0x8c42688159097e 0xdfc18581170e6e))))) (q (q (q (q (w 0x22c28280ff8e9a 0x44c19f830f05b2 0xc9c4798dcc8283 0x1bc46987430726) (w 0x15540ac84bf09ae 0x45c39b817b09a2 0x44c3a6837f0616 0xb6404581410002)) (q (w 0x17bc08f8705061e 0x50619f8505020e 0xe5c1cc89d50a81 0x155c3de8ddb10be) (w 0xcdc044415989f2 0x5660ac84d08303 0x17bc0af811f0002 0x8b415f80b70282))) (q (q (w 0x1994083866f0ce2 0x3cc3848d1083af 0x1d344b841d98bde 0x25ac30189648463) (w 0x1dfc42987e90ada 0x376c3a1893b11aa 0x25aa15bc15f023e 0x214c3f485150c06)) (q (w 0x369405342cb819a 0xc2e4d1816518c6 0x57c08f864f02b1 0x2220acc6710bde) (w 0x38f21a1c3371a82 0x155c27c82cb10be 0x2e1c4c88cfa869b 0x155c1858089069a)))) (q (q (q (w 0xe5c1cc84d109f2 0x19c42f7815f023e 0x2e1c21c884e869b 0x13e42ab830b0112) (w 0x376a185c5ef02be 0x1545d7434f8bde 0x17c3b5883f0f62 0x200c3c6896b06b2)) (q (w 0x70c46a88d30fd2 0x13f427d82b70e86 0x47c1a6830b069e 0x764338866f0bde) (w 0x36cc053405582b2 0x7247e6887b156a 0x1c24089823102ca 0x15434e85ef0cca))) (q (q (w 0x121c229801480ab 0x22c07f811282b3 0x14140eb81d900aa 0x8b415f80b70282) (w 0x1994083866f0ce2 0x25ac0e1893e80ab 0x1fa449287cf0596 0x8b40bd8054816f)) (q (w 0x1cdc36089ea80ab 0x1d341ba823115de 0x5063a68eb681ff 0x3ca0ebc9590e79) (w 0x1542a941d99e26 0x1944274055845a 0x16845fa873a80cb 0x16841ef42318e0a))))))) (q (q (q (q (q (q (w 0x88614b8220856f 0x44a14bc3eb04bd 0x162c28d8409163e 0xb2e02a8665045a) (w 0x2b5430c86c3029d 0x76c28d88bf0986 0x44c0908b1f09da 0x8b415f858b1792)) (q (w 0x53e16580550cca 0x1ef446a864f1501 0x4a42e2877e8597 0xb2c1ac8351027a) (w 0x202c338866f023e 0x13e43de88d50e0e 0x41c16a84d1072a 0x190c0a7809b01e6))) (q (q (w 0xccc044413d861e 0x394c276816e829f 0x4f609e822c8597 0x3044185c7170155) (w 0xa2c124413d827a 0x10c19a82228493 0x6e00d80b88447 0x2e616382af0df5)) (q (w 0xcce2ea87330791 0x2c7c27680b9064d 0x2b541d382c70666 0x4f4332822d0eae) (w 0x162c116433380aa 0xd46826822c869b 0x8b447584ed0bc1 0xd4419980550eae)))) (q (q (q (w 0x11d4038435180aa 0xd4481f435388ce 0x154116890f059a 0x30627c80c086ab) (w 0x3c240da88ff0655 0x22c5b7811703aa 0xe841d386430182 0x17d40ce80890a0a)) (q (w 0x3060cb901b00ea 0xf121abc2d90aa5 0xd542ee85490182 0x11c44878591059a) (w 0x4f40838555045a 0xd4419980550eae 0x30439b822c8183 0xd4433280550eae))) (q (q (w 0x19942a7822c8183 0x379a09ec33300aa 0x26c199822d1e16 0x4f40cd87570182) (w 0x30404d834d00aa 0x36140b2405580aa 0x1bdc41884cb0c62 0x143c16088550df6)) (q (w 0x2d0404480152036 0x9fc053822f1aa2 0x13e4487874b0aaa 0x44a060c09b08e2) (w 0x1b9c321413d80aa 0x1bc03584f6845b 0x36b47c483288583 0x44c817808a8667))))) (q (q (q (q (w 0x194287434d866e 0x2112032c563024e 0x4f415f43518ed2 0x124c25c84f4827b) (w 0x109c53f804d08a2 0x2d5215fc51b14de 0x243c2f541eb83d6 0x64c80d43558e9e)) (q (w 0x13944de80868793 0xf7e31e82cf0122 0xabc04386c101e9 0xabe06e863d059e) (w 0x105604680911549 0x3b84736902b0a9d 0xdd4477904d09da 0xdd63ab88eb0706))) (q (q (w 0x9c4585824f035d 0x169c2d287390dbe 0xf0c1b8864284e3 0x333a21cc393072a) (w 0x37c72b44438706 0xa1c69b445f80d6 0x125427944758592 0x130e07d8cd2897f)) (q (w 0x190c1ae83a30785 0xe8e58480070e4a 0x24b439f8035020d 0x131e0af83cb0726) (w 0xd54207849500e1 0x11d4207c90f0e9e 0xd5226bc19d0e9e 0x1d3c23a8697092a)))) (q (q (q (w 0x21f4584844886ab 0x125620282268893 0x13ce19784f18e26 0x3f6458581c30955) (w 0x2a0430386cb0cb6 0x21ec44b86d917de 0x1eec44388a311a6 0x13d616b884b115a)) (q (w 0x3f640e1805d1af1 0x21f43c68c4b0c0e 0x101403a84a9054e 0x10c408f84fd09f6) (w 0x2adc5a7807480bb 0x8cc43d863703be 0xb241428957047a 0x2c9c28d807107d6))) (q (q (w 0x199402e809b096a 0x9940e7453f8096 0x21243c68c3d1e76 0x235c03a838d180a) (w 0x1d7420288d511a6 0x13e42d0898317de 0x31e416a84f50a7e 0x1254279810713ba)) (q (w 0x3cc197811302be 0x3a4045811f0cca 0xd5434941cf8862 0x73c2788355833a) (w 0xb520e7c32f0226 0x18408344f18e26 0xa343a78aa91a6e 0x2f4c36c815f056a)))))) (q (q (q (q (q (w 0x234c46b878d187a 0x18633286ab1b8e 0x12fa279d0391b35 0x11fc29485e3085a) (w 0x89c53a85550ac2 0x14fe05380e90156 0x92a207c68d081d 0x2c8c0b5881d1452)) (q (w 0x234c49888c71b8e 0xd8c2bc8e8318f6 0x10e40698643000e 0x1bc16482870786) (w 0x1a6a2a3c66504c6 0x26c25b854704ba 0x103c05582270a7e 0x3a40ce83550c96))) (q (q (w 0x25bc72d8870881f 0x3ec295853f82b2 0x234c263408d811a 0x199400a82c30746) (w 0x14a21d1c0ab0116 0x246048842d0a7e 0x10fc6e98cb70089 0x116416887111a6)) (q (w 0x104c02280070055 0x7fc36381870c56 0x24400a83a30516 0x1a4c11380e1011a) (w 0x42433282130156 0x3a40af84d90116 0xb5c278884a808b 0x2772046c0f30116)))) (q (q (q (w 0x2344518bd30e26 0x22c207815f0cca 0x3a4089832f01e6 0x103c02281cf014e) (w 0x22c079832f0226 0x90a046c1cf014e 0x38604d809189f2 0xd7416180d30785)) (q (w 0x15e439280150c86 0x2a5c2aa88c919ee 0xe8e38086051b16 0x8dc1c9820501a9) (w 0x167416181ff0e7e 0x33dc2f1851d002a 0x3a0a102c4b7033a 0x34c39f86430a7a))) (q (q (w 0x115c7a682c90872 0x8145e787b90936 0x12dc25f83a307d6 0x234c022819d01c2) (w 0x2ac34982270892 0x1994079832f0226 0x73c05380e90116 0x2fba022c08d0e02)) (q (w 0x181432d8fd90956 0x72c3b8878d15c2 0x229445188a10386 0x27748198bd3021e) (w 0x1c040458665020e 0x13640798061011a 0xcbc02284d702be 0x73c05380e90226))))) (q (q (q (q (w 0x1832022c0450e26 0x18643e8b090882 0x236079814f0115 0x2be2070c4550a35) (w 0x167406a873b03f6 0x3dc00a852b023a 0x280444084010856 0x234c43580750c62)) (q (w 0xcbc08984491112 0xb54083808b0cca 0x23402280e10156 0x3124142823c81ab) (w 0x110a070c04b0c7a 0x43e16788ef0e9a 0x53e31888811549 0x1d426d844911a5))) (q (q (w 0x240c08382d5029e 0xf1466781930726 0x43c0558665079a 0x234022808b059e) (w 0x35ca0a7c113065e 0xb3c070822f179e 0x44c197808d008a 0x3b2c32c414f829e)) (q (w 0x41c16a87810e76 0x20fc28e80df1206 0x326c65b805f0aaa 0x2b841e88723197e) (w 0x21c44378b090f1a 0x43c055811f0cca 0x57c05383fb07d6 0x38411780f30116)))) (q (q (q (w 0x2340228113059e 0x4647db41cf865e 0x24cc12e852100e2 0x90c06a41198a5e) (w 0x16742d081190826 0x1bbc371815f07d6 0x384117814f0dd6 0x2340228113059e)) (q (w 0x123425d4119865e 0x37c21c851d0e7e 0x26620a7c06d0332 0x31a465b85cd0ae2) (w 0x112406a88d30866 0x240c08382d51e02 0x4240e78119029e 0x43c055811f0cca))) (q (q (w 0x57c05383fb07d6 0x22c16780e1045e 0xcbc046804501e6 0x174c03840d58226) (w 0x410423a8275179e 0x8bc06a8757033a 0x44c16780e107d6 0x356197808d008a)) (q (w 0x67413a845f00e1 0x13e42f688868233 0xed420a847f00ea 0x17ac1b881830dda) (w 0x67433286951c26 0x41045e787570d9e 0x11d408c809b059e 0x22c16b80d50eae))))))))) (q (q (q (q (q (q (q (q (w 0x44c197804501e6 0x3ca41214119811a 0xe74462414f8c86 0x368c65f873d0736) (w 0x21dc464899507a2 0x220c54b877115c2 0x3cc083895710f6 0x22c08f86650212)) (q (w 0x4640af80d50156 0xcbc0468045021e 0xd8c01540d58226 0x66421c80351262) (w 0x3cc06a86871206 0x2ac04582cf0cca 0x114087811902be 0xd6089832f011a))) (q (q (w 0x4a022c2af0129 0x1d9c3de401395aa 0x1ffc2d6812b0a7a 0xc5439e40d582d6) (w 0xb2448741199d82 0x5ae3a78d370e6e 0x23e07a808f07bd 0x1f7c03c82bb195d)) (q (w 0x3d66a287cf1332 0x32dc39d86a9012d 0x84c07a41999b8e 0x29c0af811f0212) (w 0x30f4446887701d2 0x234c46b88d91612 0x2ac07481090332 0x19fc4cc40f582be)))) (q (q (q (w 0x1aac1cd83390cfa 0x170c2d385a5012e 0x3a408f810901ea 0x32ba04bc15f0156) (w 0x169403f87e3035e 0x3a45708dc7014e 0x3d4524828e81eb 0x30f44008c7f0c86)) (q (w 0x51409c88c91182 0x1641b58cbf0312 0x57c0558213012e 0x32fc2b883f2812f) (w 0x1c8c65b852681eb 0x1aa45848ae1111a 0x2d1c438886f0d56 0x1cea09cc0f50b96))) (q (q (w 0x5166e38cb70962 0x8b20c4c6ab0961 0x2ac0a288d3000e 0x8b20a2c0e902be) (w 0xda433f8931072a 0x15bc2ad81450f9e 0x2ac08f80f50272 0x3a4053815f09b2)) (q (w 0x168412189dc81eb 0x4c609881848273 0x230461e8ae104e1 0xdac65f888b1192) (w 0x1dbc33e867f0f9e 0x29c26c811f0426 0x25c07a813901d2 0x57c19780f3011a))))) (q (q (q (q (w 0x32920a2c08b0156 0x15bc3e783690cfe 0x136408f81450ae2 0x3d409c80e9014e) (w 0xcbc079808d012e 0x51604580ab02be 0x30f40748fbf014d 0x5143ff8dc711ae)) (q (w 0x3d42d385a50272 0x234197815f012e 0x2ac07480f30116 0x2b54742899a812f) (w 0x2ac7b080e881eb 0x8bc05d838a8273 0x9b447c830307d6 0xaec02c826306d2))) (q (q (w 0x1fc3c586d90fc6 0xe743b887e9187a 0xce446388c90736 0x133c26a86770e46) (w 0x47c19782130272 0x3a4079808b05ae 0x4e604b80ab014e 0x23045708cbb0e75)) (q (w 0x93a0a2c0ab111a 0x371c39e81af073a 0x1c9464288c115c2 0x1cec1e9873c830b) (w 0x1c6c16a41999b8e 0x190c0cc88d30892 0x6141b583630f9e 0x132c26784d5028a)))) (q (q (q (w 0x19dc2aa80a7023e 0x2cc3b441458156 0x15dc3c18535062e 0x1c042f9873b0e7a) (w 0x2b846cd81e507f6 0x30f43b880610892 0xdac45288a31142 0x1b5c17c82f706d2)) (q (w 0x84c33b8145194a 0x22c16b811f065e 0x2ac05380e901e6 0x44c04b819d0b7e) (w 0x231a030c139011a 0x3a0c469893101aa 0xe5400383630af2 0x1aa433b871b0c86))) (q (q (w 0x16fc03089dd0d56 0x22c16b811f012e 0x18605580e901e6 0x184c30881ef10f1) (w 0x36dc045409797f6 0x41c09e80a701e6 0x4e674b851a8167 0x40ca0a2c2710e79)) (q (w 0x3cc3898107027a 0x190c07480a709b2 0x2ca0c2c0610e2e 0x23ac09c809b0e26) (w 0x1d3c197816b209a 0x23401a8113033a 0x1840c2815f09a2 0x40d427488ea80c3)))))) (q (q (q (q (q (w 0x2ce3a7816b209a 0x13d20c2cf331e49 0x41c09e82d513ba 0x666074808b01e6) (w 0x13e4566840500e9 0xb5c268815f0b42 0x2cc07480f30116 0xcbc046803500c2)) (q (w 0x2f520e7c09b0226 0x1014389813d17c6 0x73c25a85a101d2 0xd403080b302be) (w 0x13c4089832f011a 0x73c48f83bd037a 0x796089832f006a 0x9ec0c286371735))) (q (q (w 0x73c48f82c903ca 0xcbc030804b0226 0x219c28d4185811a 0x3a4389817b020e) (w 0xcbc04680610166 0x6160898035030a 0x66407484f900b9 0x41c09e82d513ba)) (q (w 0x234030808b01e6 0x6160c2809b065e 0x6120ccc4f91599 0x125419741858e26) (w 0x1860c28061011a 0x53a0c2c1930985 0x1c6fa414f8e36 0x41dd822d039f)))) (q (q (q (w 0x1d34055814f00aa 0x23c157809502be 0xd404680f30c52 0xcbc08980610116) (w 0x22244698118811f 0x22c07985f50892 0x1840898055020e 0x256185800100ea)) (q (w 0xed439b89eb1cd9 0x4663a683b71dc2 0xf8463f81290e61 0x4cc46988030f1a) (w 0x53e1ca85f50b42 0x3cc08f835d09a2 0x41c03a800100aa 0x57c03081130156))) (q (q (w 0xf140c9811883cb 0xd404681e5079a 0x1d34321832f059e 0x79603081130156) (w 0x6740b583750d9d 0xcbc08980ab03ca 0x73c0308035011a 0x22c00080950c86)) (q (w 0x3a0204ac08f01e6 0x380410c901b1b76 0x5ae31882cf0d9e 0x26c2d084f9069d) (w 0x60c0be851b073e 0x406c67184910926 0x1bfc7958b1d0d3a 0xb3c04582d712e2))))) (q (q (q (q (w 0x57c3188107011e 0xd4030809502d6 0xe54089832f011a 0x34a20bec0f30c86) (w 0x1cb4311839f0926 0x1a74092859d0df2 0xd8c7418f291262 0x22c3a680ab039e)) (q (w 0xe540af8631059e 0x25c41e4817c824b 0x23c0798643024a 0x18404a816b00aa) (w 0x44c197808d006a 0x5f63188b82824b 0x5f425c85250dcd 0xb3c0c9901b0df2))) (q (q (w 0x188a0bec16b0c62 0x25bc37341e5885a 0xd7439288cb10ee 0x132c0f280d30786) (w 0x18c402a82cf0df2 0x5ac07f80ab02be 0x23c04a812502fa 0xcbc046803500c2)) (q (w 0x56409841e58226 0x1b0c1dd80fb074a 0x5f40f2869d2036 0x57c09280ff0156) (w 0x44c02a809502d6 0x18401a808d065e 0x34a415c4095811e 0x5ac07fcd7d0912)))) (q (q (q (w 0x1562092c2cf0c62 0x17b434087bd17f6 0xeec39d88d5180a 0x29cc59741318b42) (w 0x7b43c8416b9b46 0x251c35b824d0386 0x1e1c3c181310fb6 0xb5c2f687bd1e52)) (q (w 0x1a0c0e586068263 0x5ac3b8813102fb 0xa7c0b341318bda 0x231c46a8253196e) (w 0x17b40b5868f0262 0x1f5412641318b42 0x1ffc3ca81c30f12 0x140427f8cb700a6))) (q (q (w 0x230435b87bd15c2 0xdac5af828f118e 0x1684794813100b2 0x2ac16b811f0ab6) (w 0x2df202cc5ed0d1e 0x4c61cd86b703de 0x3cc0af80590485 0x1c4c32580a70116)) (q (w 0x23c04a812500ea 0xcbc046803500c2 0x1ba411a40598226 0x5bc6fe81570422) (w 0x16dc1d2811d0a5e 0xb3c35f86bd1b76 0x2cea08ec6cf0662 0x37c20abc5010256))))))) (q (q (q (q (q (q (w 0xf3c3d1879501e2 0x198c35b846f0f1e 0x33a4094823f012e 0x1cbc3f9811f041e) (w 0x22c32180071112 0x1ca434187ce83cb 0x4a409385390ffe 0x37c43d180f083df)) (q (w 0x1512102c7950f1e 0x198c22c83e51b96 0x5742d580150552 0x13fc08481ef040a) (w 0x1e435b809683df 0x2cbc27c809b03de 0x1dc43de8819119a 0x79440288091016))) (q (q (w 0xb5c08f810902ae 0x222439787f30726 0x17b40458643000e 0x139c1b88243014e) (w 0xd7408e8ed309da 0x1d402c83310d9e 0x25438980ab024a 0xb3c0798035011a)) (q (w 0x23c197811300c2 0x166121813c806b 0x4032030c243020d 0x18f402740798ac2) (w 0xf32046c233046a 0x394c1668689027e 0x1542047c46706a6 0x2f2a04ac56110fe)))) (q (q (q (w 0x30440af81070236 0xa541ec8908812f 0x1e9c32c8c970b4e 0x324c2fa8ec110d6) (w 0x4f408380750002 0xd6c00c86e68237 0x67409c401986de 0x59208ec5930e9e)) (q (w 0xfac2488aef01de 0xd7428d806d11de 0x15438b86430116 0x23bc39b837f0e26) (w 0x3cc2c9874d00da 0x1d4000814e81df 0xd7426880f301de 0x1d3403688ef0e6e))) (q (q (w 0x1c5c321811f0b26 0xb4c389810700aa 0x3be0bd8c4080db 0x2c9c0a7cbd3014d) (w 0x2fba0abc0e902be 0x55c4508ae102f6 0x57c03680e90d3e 0x4f403a8593023a)) (q (w 0x163c34a406d8c96 0x6740dc411d833a 0xa0c0ec808a82af 0x17ac37884e7206e) (w 0x26c0ce81570e6e 0x23ac0b481650242 0x154a08ec74b023a 0x195c64b81578692))))) (q (q (q (q (w 0x2b8455b88911db6 0x255c44383cf10f6 0x131422883eb085e 0x4f42fa811f093e) (w 0x26c27c86ad0c96 0x4d41ec81568373 0x21ac32b8659192e 0x2b8455b8891115a)) (q (w 0xa240de8ab310f6 0x6e4368828b0556 0x26c166869109f2 0x162c487904d0322) (w 0x4f42fa811f08e2 0x59427786ad0c96 0x1d408e8267009a 0xd74008864282af))) (q (q (w 0x1cdc0a0834d0116 0x99c0b2874b205e 0x157c0cd81948023 0x4f40ab801111de) (w 0x1d408e80890c96 0xfac28d822e8023 0x192c09e85f5110e 0x5941cc87ca82af)) (q (w 0x2b5478e8ba90e86 0x76c5708ab70b3a 0x104c20c887b0a52 0x146c1f58b6b12ae) (w 0x1344321850109fe 0x192c09e811f0e2e 0x55c053811d0d5a 0x474384809a823b)))) (q (q (q (w 0xb64321411d82ae 0x50681781410116 0xf340f382c70979 0xd5c0458717061e) (w 0x50447783830336 0x26a08ec74b023a 0x1554238858b148a 0x4f400880a7023a)) (q (w 0x44c008c0750c96 0x1c2c053411d8c1e 0x506456887b08e6 0x13e4325813d05aa) (w 0x1d4238858b0136 0x55e38b830f023a 0x162c2e884e70181 0x44a060c90f0d22))) (q (q (w 0x1a443a586ff059a 0x47403a80c1121e 0x2e4423940c182ae 0x30431780a7045e) (w 0x26c27c811d00ea 0x4f42aa84710b16 0x2e5405340c18c96 0x190a0abc09b023b)) (q (w 0x150a0cac0f3077e 0x14a0dcc7050696 0x3f0444441d98cae 0x4f402981d9048e) (w 0x1a7c13541d98c96 0x57c083813d00ea 0x1ffa0edcc59023e 0x67413a41e58b46)))))) (q (q (q (q (q (w 0x5fc15283b283df 0x7e4050832b0466 0x77c60a81b083f3 0x81623580da8363) (w 0x1c20fcc1d103f1 0x12441e0420f8902 0x8661108aa88423 0x39ba035c06b0131)) (q (w 0x2e9c2928103009a 0x109c6d2810517da 0x1e0a04ccad114fe 0x251c4b087d711c2) (w 0xb6c2f3423585b2 0xf8c3728622846f 0x146c0a888db0bd6 0x8f6477858b1286))) (q (q (w 0x1a846e081710431 0x134210ccbef125a 0x2edc55a424d86f2 0x93e43e8ae51096) (w 0x189c129cad514fd 0x754487426b884e 0x109c717825284db 0x94c1208b2884a7)) (q (w 0x9043638ad48483 0x11fc294424184a6 0x9b6136830884a7 0x1822138c44b1a81) (w 0x9ee16e8029176e 0xb9c2b1832510f5 0x32741fe8b950c0a 0xa0e05384f90bea)))) (q (q (q (w 0x17bc33881c70c0d 0x7962cf81e48513 0x1e843ff80f104ed 0xf3c02942778eca) (w 0xa3e77c865a8517 0xa5625b8a7f14b5 0x12dc7358b41071d 0x3f72154c113054b)) (q (w 0x40bc08b80e304ba 0x38e4a1858b0226 0x16d40ce86190565 0xc4410885e10bd6) (w 0x18dc1bb42ab8a36 0x23e4062895c8573 0x97478c42bb8a26 0xb0e2c58113205e))) (q (q (w 0x6741aa8139163d 0x4e62c581130e9e 0x1782164ce6b026d 0x243c56a902f0d9a) (w 0x1d3c1bf82291e3a 0x13a416442298226 0x2b52164c11309c6 0x39aa169c1131e3a)) (q (w 0x17842c781371c1a 0xb4c089874f0592 0x2cc3898354826f 0x18dc21d40b38226) (w 0x44c1d88f188593 0x8660e0821885a7 0xfc050806b12a1 0x6146b5863280d7))))) (q (q (q (q (w 0x259a050c0fd14e2 0xb420c2c2ad036a 0x39ac19941b58546 0x6662d081988547) (w 0x170445288d50289 0x1a8c56687bd1916 0x32d40f541458bda 0x7ae5708ab70642)) (q (w 0x14c5908f3b11ad 0x34e40e185a50c06 0x15b44b58f770a2e 0x1c5c0dd42ad8196) (w 0x302c16480a685a3 0x1e3443b86590a6e 0x235446988d90f7a 0x57c07485a117de))) (q (q (w 0x22c26880f305ae 0xb544ee8107027a 0x54c26842f78e26 0x54e0af80e9014e) (w 0x305441281ed0ec9 0x168428084ff0836 0x12a40af811f03b6 0x134409e810700ea)) (q (w 0x1d427a81530862 0x22c07480f305ee 0xb5408389dd027a 0x29a0a9c5050e26) (w 0x3be0af80e901de 0x260c6b7824707f1 0x1e3461e8f3b071a 0x16740ac87711092)))) (q (q (q (w 0x383446a88d311ae 0xe9c7358b650c86 0x1d403583930742 0x3bc2188e7b0142) (w 0x3a408f811302a6 0x41c09e815f0116 0x1de2035c5050e26 0x23646ae88771eee)) (q (w 0x54e5f7898311a6 0x1014044885709a1 0x3cc16b809b02be 0x12cc2d3805283b7) (w 0x13ec04482a702a6 0x12a427a805d09fa 0x76c03a81990262 0x47c01a80f305ae))) (q (q (w 0x29c16a813d0116 0x57c035809b1eba 0x3a438989dd020e 0x21dc7bb897880bb) (w 0xa3413288d907fe 0xe345f789830eba 0x41c09e80e9023e 0x1f94156896c82a7)) (q (w 0x7ac43d884f10de 0xb640a284fd09f6 0x1d404487170c86 0x44c02e8e7b0142) (w 0x84c09e808b023e 0x1ac04d8f5d014e 0x1c4c4ee810702be 0x31e4159405d81d2)))))))) (q (q (q (q (q (w 0x2dac1d88413163e 0x4e428d83eb0556 0x44c3a7858b1286 0x1d402e89dd027a) (w 0x51664e84d080d7 0x152c25582211bb5 0xfdc134813518da 0x1ef44438b19112a)) (q (w 0x338426884f9051e 0x51405380b30112 0x22243538b4f17f6 0x3cc16b824d0fe6) (w 0x22c074811f006a 0x41c16a89dd027a 0x1ac04d807500ba 0x51409b80a68167))) (q (q (w 0x2cc38b864305b2 0x4f4045806b0136 0x1342035c05d020e 0xb5c15c80a71532) (w 0xb5409e808b01e6 0x1342059c06b00ba 0x268c053808903ba 0x4f404580b31cf6)) (q (w 0x255a059c06b05aa 0xfac321859d1d9a 0x1c5c09c829501e6 0x162c4a182a90a36) (w 0x277403580b30136 0x1c4c02e813d020e 0x2d4136902e80bb 0xa0a035c11306fe)))) (q (q (q (w 0x2ce321809b023e 0x16ac58a8245104d 0x221c1478be70b52 0x10c4114830f032a) (w 0x1c5c27c86430166 0x41c09e80e90136 0xb5403a84d113ba 0xb0c02e806b0e26)) (q (w 0x1c243de406b80ba 0x3cc1878d5511aa 0x1c5c32181071cf6 0x277404d8d65014e) (w 0xb54035815f01d2 0x54a059c713027a 0x10404480b302f6 0x84c04d8d65014e))) (q (q (w 0x4f4035815f01d2 0xb54089805d13ba 0x310405340b38e26 0xb4c07740b581d2) (w 0x1ac38981070166 0x1a144b8405d80ba 0x1ae089874d0d76 0x2a5c0ef82ff0c15)) (q (w 0xe5438487bb167a 0x3cc16b87170c86 0x1ac02a808b006a 0x2e12059c11300ba) (w 0x2ca077c9a3009e 0x1ac04d822f05aa 0xb3c318826701de 0xbfa059c11300ba))))) (q (q (q (w 0x1fbc4b98f3f03be 0x4de42788590fe2 0x8f457784ed163d 0x1d3413380b30b16) (w 0x2ce02e86310226 0x1de401180ed0221 0x15b42898f3f0396 0x1dd43d487ef0ad2)) (q (w 0xb5c3df87071916 0x1e341c240238196 0x1d0c46a88d30fd2 0x2240bd8643072a) (w 0x15408382d501e6 0x1c5c089811f0116 0x1ac088c03509a2 0x2e0a035c6311ce2))) (q (w 0x1a740ae806b1c4e 0x10044408077002a 0x1d3431880b31626 0x1ae089805d059e) (w 0x1de0cb83a90795 0x460898011020d 0x2ce035805d0e26 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15705358447),(1,76170960720853417929351259),(2,123156577083445),(3,229256563482677),(4,13209336986884242743331),(5,1842008533760098308),(6,959376684813295778),(7,210012828319775),(8,1139543212581241057),(9,123708883976345),(10,13825851550),(11,4612122919274396926029),(12,477902286040486009566215258268),(13,5977456734395329339483),(14,1044962120230682792),(15,99135717566478937183559705),(16,25692699261632521009700884),(17,16285010552571365969502884436176601113),(18,25692477869176789232009237),(19,22971509232241996432949276),(20,3136257265096450080786),(21,1925178),(22,1085494516071604382),(23,72846599242925462586622112),(24,6815701749346197538292087801585689),(25,1787965339641208836),(26,12215287865),(27,128108541313192),(28,77380144857965713075740845),(29,34638576132137),(30,873798943896756375),(31,106665380077737),(32,905329640121639065),(34,633898146602515014587224760473),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,131957033337000),(41,2877989338365145890834),(42,132506856202349),(43,1531292598487629901),(44,893018),(46,16980508841),(47,1842014031989407748),(48,868442),(49,210030746722351),(50,28413114451216253611106333),(51,4612100382032457539620),(52,3136315827835799674905),(53,139103724535977),(54,76473044552278635218935915),(56,13691617436),(57,8892344059558712557721),(58,1884262),(59,9445746381770603233439),(60,4612172461069321281586),(62,1342130966160039973),(63,222656339492894),(64,107605835413450544845873187),(65,84626873656075871471214600),(66,563012082338537545),(67,574473698879455158262861996185),(68,1245208),(69,1474612),(70,8892123369982295048344),(71,633898146565729628224763633754),(72,15771279443),(73,8781713157803979694253),(74,76169705896360454983950356),(75,1053965466496311332),(76,71939609671755917717594203),(77,1736788),(78,11437233557519181594646),(79,7822338329890272903333),(80,905329640255856793),(81,11476992165),(83,1638472),(85,2064508),(87,485941499038807354403889826750246588735492),(89,139103321882793),(90,1080973868913139806),(91,69958594535055681069666811043958325252),(92,77380144848943669407244455),(95,25692219515670119061856277),(96,1139543211977187435),(100,4259935080065726246156995236682741340600213508),(103,10182836931263069331474),(104,77380587588807589803393184),(105,113262651236539),(106,573098978479005656339619723143670795558916),(107,131407411994782),(108,122059079737503),(109,959373385405841557),(110,8892235973167320187033),(112,72846525293794839064027289),(113,139103322153141),(114,1022569605868661915266578858038),(115,1013427027637010588),(116,1966192),(119,8560329691678599676073),(120,1252017190694215698),(121,1490998),(122,8560329705421890928793),(123,8892375605648502759575),(124,1013410532143865992),(127,596758434229925232388351787184),(128,106663500832919),(129,106664910143639),(131,1917034),(135,9335137999112310694041),(136,5132046387553233579106082982051870),(137,192),(139,139101174407332),(140,344405803104566069668412684557052733038750),(141,115465772828323776794730568),(142,7379184074874600202322),(143,5),(144,9335137992516583301273),(146,596758434229920711744213557401),(150,540425889951718565415396725176370899304452),(151,633901773380077441266581110936),(152,6912663599),(153,14093794414105383624759),(154,13355929156956256428111),(155,464185196159247599133666307396330181795865),(158,1917037),(159,596758434229893701691321483425),(160,4888632710784264749840145199022130),(161,10330451431642890444808),(163,227054654545955),(164,871611341558262914637089013792),(166,72846082585455016682102953),(167,13577704420305493917793),(170,3984938117768413618217),(171,7822320266558864851026),(172,14966702170),(173,886396200846194710691126198302),(175,1835104),(176,1531274456948449348),(177,25635856415),(178,1376296),(179,23576857594774246886965252),(180,77380144799395826833367193),(181,563003836001263689),(183,8892344075503913148569),(185,16175194211),(186,819743653069250709),(188,2072682),(189,16980377695),(190,1603350193397735469),(192,83566709350441),(194,1035928530884796569),(196,215511863255070),(199,1297054836638056472),(200,76473450493249244509110465),(202,6863008511031851597906),(207,6375784472),(208,1008894837821505688),(209,229263878889564),(211,4612172463818503004233),(215,1720542186711646248),(216,824250548211138600),(217,128451984121095870547787811),(218,1080961228623634597),(219,102266259726501),(220,104575551798932478733279283),(221,131953879056552),(223,77380144857966262831554733),(226,1711470125062791260),(230,8892235973168259735705),(231,563010430520713269),(235,1752110268949184542),(236,18279055414909408562669486732063522834),(242,1765464386619269166),(243,8892344068356080853173),(247,8892344070555909496985),(248,23576045938032805247467550),(249,30830486299436118354182174),(250,8389533799),(252,58035302354555869292945544),(257,104465886994595),(258,64382863973879465500647514),(260,115456548208702953215082526),(261,12765628835850292469837),(262,100067035119783),(263,8117526758670178992284),(264,131955422724293),(267,4612194979067458134084),(268,63478101621766621327870868988193218597),(269,1711436585125765173),(270,1013416031312748697),(272,23576378033471526839533598),(273,89463204123841691059011609),(275,16913400038),(277,14021128846213328314451),(278,737338),(279,14228717637),(280,4058720595963598495770),(282,427412266969547655196163672719884716097540),(283,1787965339506991108),(284,508966135480573993),(285,8671014676764122529950),(288,1058472921126215863),(289,1925210),(292,10995047629754472947746),(295,126034132639514591737970741),(296,208919759659100),(297,15101116506),(298,6862999512079604842516),(300,1058459173606678686),(301,126457461932231),(302,15906545869),(303,3615976216347537866802),(304,7017953911644213732114844082192388),(309,1071983720008327337),(311,14021182889409192509485),(312,1499289),(314,8892344070555909496992),(315,421963096293700297374441063617383582810116),(316,12080996517),(317,59157542074355938311269647907220111388),(318,1612420623699329062),(319,1085494518890438839),(324,195720250761257),(325,7194581494808709414930),(329,1751961284318208030),(331,7268458568388285448242),(332,15827743316089871400992),(333,117110136406169),(334,596758131887785350791488250025),(335,25636356143),(336,869297544702107805),(337,127007419015351),(338,127008694083767),(343,72846599080778281130467481),(347,126941823182454238229200900),(349,484618584977394653929560391133286231146500),(350,1369155862660497452),(351,594281042588165999043001360552),(352,1135028616360730715),(354,1085491219281592478),(356,127008627040425),(357,72846082666519809907663001),(360,139104328515752),(362,1917027),(367,123708548432030),(376,126035128862781461175377924),(387,990909028694925477),(390,1035930181091180626),(391,12483739699),(396,4888650044064751854962995279298734),(397,123157383282747),(399,14094708618988599263263),(400,210013633912911),(406,959372836052836505),(408,8892344059559652171929),(409,127007418990775),(412,563010433809350718),(417,855784538339975209),(418,948299853193923863182257569851),(424,1517749360589422596),(425,123709890592858),(427,16978976819),(431,37782510954696407830143008),(440,112163139592379),(443,127558852813001),(445,106115020202153),(446,106115020071065),(448,72846082607973014214877320),(451,117110606307481),(452,563001634427691061),(456,8560329694975859384478),(469,1873598057682919527),(470,102816619421846),(471,1085497817156591772),(476,1085494517682479240),(477,563010433809391707),(488,208915598319661),(489,1765463286167887918),(491,1387139475112747028),(493,1468225710895726663),(498,13624737989),(499,8781713157804114108586),(502,121510330736730),(503,1535786851125076009),(506,118790096345335697382801426),(517,112163609419970),(518,1720545485917716535),(520,114852564986300248021753860),(526,1468229558850871362),(530,8892371085555798565017),(538,810733705035440277),(542,123707340472473),(546,37781809897340870790176772),(547,596758131850810791253706711209),(549,12819292313),(550,3579051196403711025177),(551,8892267502764704694441),(553,14966972506),(555,123709890928730),(557,37782326334113491792052244),(558,264946674236677399775751061508),(563,123709890863194),(565,112713566543962),(567,927853687049044059),(569,1603340848153141321),(571,4612194976868434878468),(573,8892344070555104092313),(574,12765570287955625025562),(575,15101321306),(576,990909029768667298),(577,195719647174733),(578,123708951306414),(579,14966579290),(581,71335294173754012357468323),(583,8744797139563191902377),(593,3579082731497110036512),(595,15503794271),(598,69823768108487033637748888),(599,12765561280206010441799),(601,1878047777616207907),(603,15503990991),(608,194076352684124),(612,14499703851815465615364),(614,479138343779741987956530602379912535023620),(616,2072666),(621,210013902397502),(622,119989835609852520901795844),(623,12396716473473078771788),(633,7221379650770842174934977385799733),(635,9298154425229186924635),(641,1801489334609272867),(643,102763306790157805840408601),(646,93090940984534540164202549),(652,578529539658616447770048764928558920663075),(658,1008928925903208539),(665,9298167940975871361115),(676,626470506440697811568388743356),(678,138554170097755),(681,2072634),(687,9335138000214775570625),(700,1711436585461309493),(728,990909029500231842),(729,67706967197418981246279856),(748,72846451614928575923609761),(749,1058472918978584745),(751,13503521126143666995231),(763,633893309866182856396590284959),(764,222852783929093840212819329028),(765,32644612943664154335805460),(766,15385147558010427162674),(780,1035941177416278213),(786,8892344074403931758745),(788,1085491218744877209),(790,27203930368168594872877060),(797,277323052425806766473933455364),(799,3984938126017167007817),(801,1523770),(811,1612349146650714147),(816,1715924790449496119),(826,824241202563702878),(829,13134590733973237112873),(839,463924644199129161),(842,8892344074404200194208),(850,37782916783066031587999818),(863,132507192090782),(871,8892344059559786389657),(878,1013427027637084332),(883,1531994),(889,1040437629345521833),(900,16979238995),(901,132506655137993),(917,1724947384008138837),(919,1612345298024783945),(941,77380144655277889911382176),(942,508966138702184496),(944,1751936541212688388),(945,3984938119419493122068),(946,1769950939722170372),(948,1787965338231652356),(949,1805985234970443780),(950,224855362748446),(951,4612194985665668808784),(952,3449189),(953,3615976216347537866788),(954,3514709),(955,3547433),(956,3136257270044453732370),(958,3252489),(959,1747438439814627332),(961,1783467236833591300),(962,220457316237342),(963,1823999633479925764),(965,213860246470686),(966,3416427),(967,217708537167902),(971,15052948534298516406290),(972,1153054010859290831),(973,3252501),(979,1720571877149917263),(980,3514649),(981,3547417),(983,29319919523413264909443097),(989,233103042428978),(990,231453774987314),(992,6369414459848786694579663816376346),(993,752757008528485587979675664392),(995,7017978670445036409790575547867140),(998,3481897),(999,1769956437951479812),(1001,3186987),(1002,3219755),(1012,3449141),(1015,3547445),(1016,3383607),(1018,3449143),(1021,1085496718383702182),(1023,215509513912350),(1024,3383611),(1030,3219773),(1031,22971841336692315527544836),(1035,3383643),(1039,69288544848913867081129281626046824485),(1041,3187015),(1045,8301935659209926705305),(1048,3481929),(1049,3514697),(1051,3187019),(1052,563003835665784909),(1060,3416411),(1061,229254751731762),(1065,3449173),(1067,29622261658783013325389849),(1069,2804202359321729925138),(1070,886454532439454422123831173156),(1072,225330175238654026754770034692),(1083,3514721),(1084,255037713608641146354984435716),(1086,3416421),(1088,132506722296015),(1091,486442641329258546),(1095,1035932929870848162),(1096,3383659),(1097,127244054709397895025958953),(1099,3481963),(1101,3187055),(1102,1139516820744839325),(1107,1711436583582261277),(1110,227055728476210),(1112,3136275285543548690457),(1113,77379517592082922199187608),(1115,15532464787827211018276),(1117,1040442027056324760),(1118,99517077930132),(1135,123708951306390),(1137,23576857671343687828996100),(1140,1039986903416344969218399502340),(1141,139101912703165),(1143,139104396091548),(1145,9335137974922853712041),(1147,1531292598890307604),(1151,7822234731155253559447),(1153,132507057873052),(1155,37782916629923850497703956),(1157,4612194957624632320041),(1159,139103322218668),(1163,1711436584387567645),(1165,973113960970590063238840524804),(1171,102266125508775),(1172,1013416031312617608),(1174,210014305083454),(1178,1603350194001715241),(1179,8892344065607301841077),(1181,1751946989861617668),(1182,13423149193),(1187,1787979085415464964),(1188,1040440927611838622),(1190,255041340828965974745089818628),(1191,210013029621815),(1195,195720318378052),(1196,213862461562910),(1198,213861655527428),(1199,1603407919570575428),(1201,72846082662024456885887129),(1202,6896247071901274332296635362852868),(1204,2535556245424138992274185426264068),(1206,107598382906339412232339474),(1208,77380144857966264375058601),(1209,1396148323836420134),(1210,382843905034723349),(1213,113262516822174),(1214,1711498158917771317),(1216,8518921546956674294852568243142660),(1217,62129588387908),(1220,8032611661429480801512135193804826),(1224,264946674236686412472698241028),(1227,1630365194897940554),(1233,127005875314841),(1237,129206509404355),(1240,123709353795741),(1262,16108044399),(1265,208922913775708),(1280,127558852591769),(1281,72846303896837706816471203),(1282,869297544567791779),(1284,8892344074954492879025),(1287,132506654990537),(1329,5192923329040751763448861060989080),(1335,117111143178393),(1337,3121509),(1338,4612194975768520573001),(1343,15503966409),(1344,210014103363639),(1345,15532644931812305838116),(1347,3800443657084633423922),(1348,4169446090902021226537),(1349,1035934579205406882),(1354,93695551328666362029875225),(1355,3481957),(1356,3984938122718229372978),(1358,3481959),(1360,272379151208766884959312298022),(1363,1630371791967707210),(1364,1630365194897940522),(1366,1044962120096538807),(1367,3615976219646274076722),(1368,227806659927713056307292815380),(1369,195720318345252),(1370,1603335349118509092),(1371,3383655),(1372,8523395661787611512982),(1378,9335137992516583260341),(1380,127007083274403),(1384,15503794326),(1386,15101321390),(1387,128106796474565),(1389,195719982514212),(1391,1711436584387829820),(1392,3383679),(1393,1085496718316200105),(1394,3416405),(1395,227806659411204222243425370132),(1398,2924885),(1400,3615944689499939045396),(1405,9445818439364976648352),(1406,127005875314838),(1407,33249260510079333622497321),(1410,9445818439365111021737),(1412,3416445),(1414,4612172463818167459913),(1415,3023205),(1417,16175128777),(1422,9445818439365110866080),(1424,210014304690223),(1425,25636233278),(1430,4058562950183015301158),(1431,1603350193397932105),(1433,3416373),(1434,25636249679),(1435,1720433887635169342),(1438,29621708125842119395303462),(1440,15100993695),(1445,1058473471284469929),(1446,106115422937238),(1448,196819494158374),(1451,3121493),(1454,5192893617573557325527650999599297),(1456,37782326334113491792052260),(1459,8892393616748611903657),(1460,131405465313438),(1463,139101174407316),(1464,1013416029299327112),(1482,3984960641266122113097),(1484,563008783803654212),(1485,8560194570494699405465),(1487,1715922041267961876),(1488,208915598762076),(1490,12544200348022960726041),(1492,196819762864166),(1494,1531274456545697812),(1500,127558852591727),(1507,127558852468899),(1511,15906611389),(1513,13577312605488510935113),(1515,11437260581316170539030),(1521,210563725279268),(1522,3984938119419493163028),(1526,1071983718196240547),(1527,210014305083486),(1528,1531277205727518793),(1533,1612349146650828835),(1537,242661940067096226279310377001),(1538,3449191),(1539,995398883889938589),(1540,3137847),(1542,13208364209366475661353),(1543,93090424309049696622772249),(1544,15704498285),(1548,1603340847884443689),(1549,1603343596931948585),(1552,4612122919274463854624),(1556,563010432869826620),(1560,4169459615996366512183),(1562,130857454854339),(1563,5192893576766296567811674495852569),(1566,3481969),(1570,1071984270166532259),(1572,8560099994902725992584),(1574,1657393389933281360),(1577,8190849824066592481353),(1579,267415602438437107638873694244),(1580,15705358435),(1581,4612122917623183138869),(1582,32644797429120939409686569),(1584,3615976216347537907748),(1588,106389051217826614434390085),(1592,954870333856481429),(1594,1035928530884771990),(1599,1414163272303042586),(1600,127006345191593),(1601,9445746397716005003417),(1603,196819964190758),(1604,72846562326919315621159088),(1607,14899863747),(1612,1044931881914916901),(1613,1711436585126076507),(1614,3984978655114875707442),(1618,4612194985665668710460),(1619,9445818464106941358256),(1622,11544002637),(1624,1751943140833026114),(1626,210013230948383),(1627,210013230915615),(1628,3615944689499939160084),(1630,15101190345),(1631,1711436584387518493),(1633,1044952225498603715),(1635,1044962121103253700),(1636,1711436585461522509),(1640,129208120107174),(1646,106115422937254),(1647,1085498367583789254),(1648,11437233557518980210713),(1654,117110941851805),(1658,11437260581316170539046),(1659,1013430876397641887),(1666,1013416031312617620),(1670,13171227499348166475796),(1672,441404446032224311),(1677,812187196989004174504354979865),(1678,11363577186163292930067),(1680,4612172440176251281444),(1687,120960574726297),(1689,1477295581642145860),(1692,1585320401322631193),(1694,1612347497383387177),(1695,11363460092572981370921),(1696,12752183449),(1702,72846082666534654589804701),(1704,14899667097),(1706,1720437187243630647),(1707,1720533389544751128),(1709,4612172461069388365874),(1710,126034132639500296744484900),(1712,208915598368813),(1715,132506923622601),(1720,71939609532131683140452521),(1726,1085496718383702214),(1727,1603340845535633449),(1728,1711436585126027349),(1730,12101424440460393652249),(1732,106115422937241),(1736,1603350193733214249),(1741,1603340846676647972),(1742,1720568578212331599),(1743,10920972421984172711972),(1745,208915598680141),(1746,127007083389081),(1747,195721459228708),(1748,1873531533605134386),(1756,1013423178809458849),(1758,954862637811957911),(1759,32644613074284487991795737),(1762,210014103330863),(1763,210014304657455),(1764,1711436583582212125),(1766,94569275646117),(1768,229260322119787),(1772,563010433742258268),(1775,1071984270166646959),(1776,4058770141606411051078),(1779,9445746397715535069340),(1784,1396148323769171990),(1791,77380144848956864553558189),(1792,72846562344937564031951017),(1794,196271215050812),(1795,11363464594523139973140),(1800,1612345296749518883),(1801,8892398120349648781472),(1806,123709890928812),(1808,819742003801809045),(1810,1711436585058967637),(1813,1067474619869798548),(1817,1135024216569454745),(1818,12101392913613734617113),(1820,103915929772194),(1822,104575662488404121520398365),(1823,13577312605488443662409),(1826,1085494517682479270),(1830,8892398125847408255189),(1831,13577366650333441122352),(1833,112163139592373),(1834,1013420430030463129),(1837,1878069771338784859),(1838,12544222866021097578525),(1839,1040440927007817886),(1840,132506654941337),(1842,999899734268461214),(1843,1040440928283123895),(1845,113262651236535),(1849,132506654793897),(1850,130857387450534),(1851,905332939461943454),(1853,127007083389097),(1854,7121231435306550722696),(1858,127558852812995),(1859,113262651170966),(1862,8892344075503443386521),(1863,117110941851801),(1864,8892371081156141301896),(1865,9445818439364641153184),(1866,9445602261084432310432),(1871,210563725279300),(1878,72846488535439421625344175),(1880,9445818456959444811977),(1881,8892402623947866644649),(1885,8892344059559652171936),(1886,112163139526820),(1897,72846562344933714600403120),(1898,1603350193397997645),(1901,196819493969961),(1902,5192893616666457123424463413010607),(1903,52178243255081260602010120081843200026),(1904,113812272791734),(1905,4612149942521025634345),(1907,1711499815500619836),(1908,210030746755175),(1909,563003836001329229),(1912,7121258459103539544200),(1919,11585118260682169860122),(1920,68726657818669),(1924,954852741670437013),(1928,1860040527677186101),(1931,8892344074403931758751),(1932,959378883769442473),(1934,106115154436265),(1935,10182981076687983411221),(1937,1008905833139126424),(1940,4612122917622981779509),(1952,37782916796577929981739082),(1958,7121298999746791547040),(1963,878301993499820183),(1965,3615944689500274704420),(1970,873797844787806359),(1972,8560329698827103183043),(1975,563009333156814868),(1987,8892375574860164022408),(1988,113261980008599),(1995,62129588224062),(2010,37783101322573158076080181),(2012,8892375578158967365768),(2014,1071985917487825005),(2028,199019188805706),(2031,8781690601870007148695),(2035,1711471770638966869),(2043,8892344063958369992840),(2044,8301994212603360493704),(2046,1711436585461620827),(2061,132507192058014),(2063,77378779596215884910428319),(2067,8892371081156141301924),(2071,9335115474518916210869),(2075,9335137992515241025689),(2077,242661940399196172998576349234),(2080,8892344059559652229273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eb40d684790bf1 0x1dd45d4865b0cb2 0x13ec20c8ab71122 0x378443d888309fa) (w 0x44ab8dbf0196 0x154083808900ea 0x22c053809b045e 0x215a09ccc59023e)) (q (w 0x26c0af808906ae 0x1c4c62c80b30116 0x13420a2c4d100d6 0x255c441877517e2) (w 0x54e04d80a7045e 0x57a022c0a10089 0x2cc02a810702a6 0x1743a6810f008a))) (q (q (w 0x51638981450226 0x4440998c0919c1 0x5ec083803501e6 0x22c38b864305b2) (w 0x3a7c3a141118112 0xf2c291839307d6 0xe0c39981a1086a 0x54428f41338226)) (q (w 0x4bc1e688b311de 0xb3c33a81050266 0x4440bd805518b2 0x1c4c03580750002) (w 0x17405981450e9a 0x112c08c41118226 0xf3447981930233 0x43c036804511d6)))) (q (q (q (w 0x1ac16781070222 0x1c5c3a687130166 0x116089805d028a 0x243c79180410231) (w 0x23bc39b830903aa 0x2bec38b889d02ee 0x44c3a6837f160a 0x2b12022c05d008a)) (q (w 0xb4202ec11306fe 0x6d4193406b808a 0x2f8c39e83930b66 0x1c4c4ee813d05aa) (w 0x1ac1bf8117037a 0x762035c0450226 0x4d428084ff0732 0x224445687431db6))) (q (q (w 0x306443d8ae1156e 0xb6408380750002 0xd041a182fc80db 0xb643a1865b0726) (w 0x246c2698d1a8167 0x1f0c3ee87df1046 0x43e19b80431a7e 0x3f46a08e670a59)) (q (w 0x2cc358810f0112 0x224441987770fde 0x21ec441888515c2 0x1b4c58980a70c0e) (w 0x1c4c0838055023e 0x1140b281c90226 0x1140b2806d0c1e 0x1684089871300aa))))) (q (q (q (q (w 0x1ac0af84d10aa6 0x1b6389808b05aa 0x1f0a059c5f30c0d 0x3f63c380430fc6) (w 0x218422e81e504c1 0x43e27f85010eca 0x1d341c38ced14c5 0x3732088c11306fe)) (q (w 0x11419383c5059a 0x44c08b837f0e9a 0x40578ab28233 0x18fc0538a0f00ea) (w 0x6f416a81191cd6 0x41c02a811f022e 0x134427c85570e26 0x5ec0af86430226))) (q (q (w 0x1b408887170136 0xd84087405580d6 0x34fc17e86b303c2 0x1fbc59b874312e6) (w 0x221457087f1102e 0xb5c303815510f6 0x190c1ca85a10392 0x59408f84d10e2e)) (q (w 0xb5409e80f3008a 0x57c02a8035020e 0x6ca035c7130116 0x4a4029885b03c2) (w 0x15042a184610256 0x217c1058e3d0f8e 0x1ef43dd86b30d62 0x16841878643032a)))) (q (q (q (w 0x134438b855709f2 0x59402a80f3023e 0x41c04d815f008a 0x216a02ac71305aa) (w 0x44402a406d81da 0xfac15f40af80d6 0x301410a827d1306 0x2fbc3ae88d517c6)) (q (w 0x168405780e9016a 0x1140b2805500d6 0x41c16a813d02be 0x22202ac71309a2) (w 0x2ad460780a70c4a 0xb64788887b0fca 0x15406085530392 0x13e402281650226))) (q (q (w 0xbbc5f2406b820e 0x22431280a7193a 0x13e4060806b066e 0x1140b280550226) (w 0x41c09e809b0116 0x1ae38982d509a2 0x306c43d8f110aa5 0x41c384804502ca)) (q (w 0x26c04582d501d2 0x17ea035c71300d6 0x22419b851f0176 0x724389813d0242) (w 0x190c16c804502ca 0x44c02a858b0e2e 0xc0c1a08742815f 0x3f6405d8aa90a76)))))) (q (q (q (q (q (w 0x22443f7851f13ba 0x2a2443d888515c2 0x2bc07484d11836 0xb5432181c905b2) (w 0x1c5c0b2808b02f2 0x114035858b0e26 0x1b0463a406b80aa 0x3c246388f650322)) (q (w 0x4645b781e71cd6 0x16440899037008a 0xe9c56a8548815f 0x44c1bf811903ce) (w 0x2d42af902e816b 0x502057c113015e 0x26c008830f09f2 0x4f438b805d015e))) (q (q (w 0x1344389810705aa 0x322008c05500d6 0x67443d80891122 0x6f4068860717c6) (w 0x41c09e811f022e 0x1c4c4ee804505aa 0x1c5c32181130e9e 0x134404d84f90022)) (q (w 0x1ac071805500d6 0xf4194401180aa 0x39ac21082070476 0x283c66f87fb1bbe) (w 0xb201ec6bb0c5e 0xb63ab82cf00ee 0x29fa022c71b0279 0x1b9c12a405588fe)))) (q (q (q (w 0x44055805d812a 0x1ae13f808b0196 0xcdc089802d02c9 0x22404d808b00d6) (w 0x13e42b0829680d7 0x109c2778253198e 0xd402e40958c5e 0xb5416b80950196)) (q (w 0x1ac079808b0156 0x44044809b027a 0xd8c3808c0280bb 0x190c19b806905b2) (w 0x2ac571871b02ca 0x446b380a70116 0x199438d825480d3 0x44c0b2875712e2))) (q (q (w 0x1a401a80f31162 0x17435d8d67014e 0x22c04d80890196 0x14aa02ec0110156) (w 0x311407a406988fe 0x1ae35d86311696 0x724341836918ad 0x1a041f78056812b)) (q (w 0x24a408940af804a 0x34ca05ac9a3127a 0x44c416816f0826 0x32746ae847f04a6) (w 0x72409e810705aa 0x17c405740c18116 0x7240108f5b0be6 0x3040488095812a))))) (q (q (q (q (w 0x3984053808b0156 0x158455740af8022 0x1ac07b82d500d2 0x2bc0b286311402) (w 0x2ad2035c0110156 0xb5c03540af9a1a 0x8bc05a803501e6 0x26c045805d1cc2)) (q (w 0x7f41628ed280bb 0xb3c03b808d0d7e 0x176456a406b8eae 0x2d62778eb10bd6) (w 0x137c1f88417086d 0x17c3bf88470ec2 0xf446e4827a8183 0x2b9458484b31096))) (q (q (w 0x7240b240c990fa 0x199454b8b670c12 0x1ca2068c76310aa 0x1fbc46383050c06) (w 0x2ac2071c85910a6 0x3d61b58575019a 0x2e7a068c0d10a25 0xa407bcdc90aea)) (q (w 0x18a404480cb01a2 0xb7416d87050156 0x2d5c4b240d18022 0x22c0688112821f) (w 0x3482068c0750bda 0x1a0c088c3690396 0x22c05580d1022f 0x38c28840d18022)))) (q (q (q (w 0x122071c36b0aea 0x32c60781150392 0x1ffc0b186290112 0x18c76a87cf0ef6) (w 0x234c43d87e50f4e 0x212c45687a51112 0x10c42f680ab023e 0x2402441198022)) (q (w 0x12cc3d28889022a 0x1e0c3bd88250ed2 0x61c41c80cb0f9e 0x3a342f485550112) (w 0x13f427d847f1d62 0x2ac08f811909f2 0x1d5c27784310bda 0x33422d40098022))) (q (q (w 0x20e2024c36b0aea 0x2408941158ae6 0x44055808b0092 0x4404580ab022e) (w 0x145c5768ed48013 0x13f449d80290efe 0x1d40688008822f 0x334071810e8013)) (q (w 0x1c1402d8dc90aea 0x2404d405b85b6 0xb3c070400980ba 0xbbc07b80aa81a3) (w 0x25b2070c0110e0a 0x38401486831c0a 0x17b404d80ab15e2 0xbb416e82db0e0a))))))) (q (q (q (q (q (q (w 0x1d400882eb05de 0x78c15e821e81c3 0xa4023833b1db6 0x18243bd87df0ffa) (w 0x32c06282fb0f9e 0x38e2f6811f019a 0x1a743038c99190d 0x2d9c75982cf0cca)) (q (w 0x22419b81650c7a 0x155408985ed0c4a 0x22c36980e30a22 0x1f2401a83130862) (w 0x15c43d884b1112 0x26c2f688ad109e 0x190a071c0110156 0x5f407140f78742))) (q (q (w 0x22c05588ad10f6 0x44a071c0110bda 0x40c00a8203074e 0x94c034841f0846) (w 0x38407184f91682 0x26c0458009006a 0x302004c05d00ea 0x22dc2b988c707a2)) (q (w 0x33417a82f318c2 0x26c055811f0b7e 0xb7416d87050bda 0x1b3c03540e18022) (w 0x4f40de81130742 0x2f9457881650cca 0x190c36980e10042 0x20b416b80f305b2)))) (q (q (q (w 0x1c1412788890e5e 0x2bc2010c5ed0136 0x1ae38282ed05de 0x862f6809b0042) (w 0x1cbc55a81c30181 0x15cc43d8683018a 0x221c65c882d1112 0x93c54380f5115a)) (q (w 0x5b407840c18bda 0x7b43f9809d063a 0x1f3c01287a10966 0x32c06686830d02) (w 0x35440798b0d018b 0x13f406585090112 0x30427c847f09f6 0x1b4c2df811f0156))) (q (q (w 0x15d457340e18022 0x15cc3c140e386d6 0x1da407181cb022e 0x13ec07080af0386) (w 0x16fc36980c109fa 0x1d42f680ab023e 0x90c09c40af8022 0x13e423f8d510226)) (q (w 0x8405780352076 0x22c00480a7045e 0x17403a85ed0136 0x7f42428b688013) (w 0x3acc3ab8077011a 0x36240794021859e 0x17616c82d70c86 0x1d5c0ce8e930879))))) (q (q (q (q (w 0xb3c31880ee815f 0x21146ab81488183 0x8dc5d28e5d0f6e 0x142c6ad40e18e0a) (w 0xffc2b580e10602 0x2b8443b860b07ee 0x232c3b888530fd2 0xb544f188c71182)) (q (w 0x47c3698d67027a 0x10c4055815f0ad6 0x1de2070c1c90022 0x25c5cc8d5b09fa) (w 0x15ac09e810705aa 0x25e00880ab02be 0x3cc16b80491ace 0x22c07081651cf6))) (q (q (w 0x1dca070c0110156 0xb6c16e805b0052 0x62c023405b8e0a 0x36743e181490ffe) (w 0x1df43ef884310ba 0x1f24438888911a6 0x1246ae87830f9e 0x3b8c0e48eeb00b6)) (q (w 0xfa023c5ed0ad6 0x367469c80630516 0x21c444488d30742 0xb6c16e80c90c86) (w 0x2ac2b5870505b2 0x25a02dc0110bda 0x16c02488570486 0x5942f681cd0112)))) (q (q (q (w 0x57c2188075008e 0x44369811f0156 0x213c07286e681c7 0x98c62440e58626) (w 0x397404480290096 0x190c07285070a1e 0x1c1416c82db05ba 0x18f4055856b0116)) (q (w 0x8b2072c011059e 0x32c42b845b06c6 0x44055815f0ad6 0x22c07080e281e3) (w 0x1f4c28c87ea81c7 0x192c0e183d703da 0x4c404b81170efe 0x1242f6811f1dd6))) (q (q (w 0xb5c22d836906c6 0x44055815f0ad6 0x57c065802301eb 0x13042e740238bda) (w 0x3d3403381870c86 0x223c0de8e390996 0x2e6c37c8c4903ee 0x34402580dd010e)) (q (w 0x3cc0118089055e 0x59431e82cf01c6 0x22c08f86d3008e 0x10c4055815f0ad6) (w 0x8e00880e100ea 0x11e6c480050c85 0x8e04d80090045 0x190c025cd890111)))))) (q (q (q (q (q (w 0x57c0b28005089a 0x29c04580c1000b 0x2540488096810f 0x124053822f02ca) (w 0x4404d80ab05ae 0x231c38d81c48123 0x143c12f885305aa 0x190a04ac0110156)) (q (w 0x214c09b88c704a2 0x15ac04480cb175a 0x29c055809b02be 0x70c13b40978022) (w 0x21dc3058cb71b3a 0x232c3b887f515c2 0x4f44f188c71182 0x30600880ab023e))) (q (q (w 0x190c46387f512e5 0x77c332871b0e46 0x42406087fb024a 0x1c0427e84fb012e) (w 0xb5c0488631012a 0x15ac045808701e6 0x26c011822f0156 0x246008800902be)) (q (w 0x16e02e805b0111 0x36240e180670c85 0x3c43bf80891276 0x1402d8049150e) (w 0x17b4775856b023e 0x2ac0af81a70d06 0x31407a405b8022 0xb5c54384fd09f6)))) (q (q (q (w 0x1d40d3805b01e6 0x15ac045811f0122 0x26c01180a70156 0x44c008800902be) (w 0xcdc02380888047 0x240458e7b02ca 0x240438023006a 0x16e01180350136)) (q (w 0x301444b8ae10235 0x278c46388c91182 0x90c00880ab0ad6 0xcdc0b280e510ae) (w 0x17b401a808b0112 0x11a02ec43100ea 0x26c045805d0142 0x24011803502be))) (q (q (w 0x70c029404780b6 0x21c40318ab51a72 0x2b945708ab7152e 0x32c5d6884f10aa) (w 0x17b434780ab0ad6 0x2dc463405d8022 0x36243fe8643038a 0x84c02e80890676)) (q (w 0x1a0427e84fb000a 0x69c035903b0d06 0x17b402380a7045e 0x22c08f805b00ea) (w 0x26c004815f0ad6 0x8c01a83130156 0xaea002c1130022 0x2ccc57280c90a1a))))) (q (q (q (q (w 0x1c8c6e4887d0456 0x47c5848cc90cee 0x14074809b0116 0x92004c0110156) (w 0x2a0c30383690be6 0x15c28783f712ea 0x3dbc463877110a6 0x8e27c85611b02)) (q (w 0x4405585790459 0x32c6828088804b 0x8c37382550176 0x44055808b0cee) (w 0x62459a8c4c8047 0x33243e740478ffe 0x72c541405b87a2 0x13f402b405d86d2))) (q (q (w 0x17402bc7cf07ea 0x16c463877110a6 0xc7c6e38049008e 0x47c01180f305ae) (w 0x4405586770116 0x35fc68e80288047 0x1bcc0b240298392 0xdac066889304aa)) (q (w 0x4405586770116 0x1ae73d822e80b7 0x1fcc45188d30045 0x26c00280e90012) (w 0x12402b80468013 0x2408940239b8e 0x19dc6c080248013 0x12a012c0110156)))) (q (q (q (w 0x22c0b281bb066e 0xbec28a4047806a 0x39ec053822f1b36 0x19dc27c8561008e) (w 0x231c42987710156 0x140748035004a 0x11e008808b0136 0x13ca024c6e70375)) (q (w 0x26c73d80a7045e 0x1c0403586048097 0x214c02380490096 0x22c01288c70ee2) (w 0x1407486770136 0x44c00880350156 0xa2004c009004b 0x1fa43b881c90166))) (q (q (w 0xa473d81648053 0x17404280a700b6 0x57c2b58723118e 0x3a433b80090136) (w 0x44055808b000a 0xb5c65b80228053 0x47c02e802901e6 0x231c42987710116)) (q (w 0x230457088c9187a 0x26c0af856b0e46 0x1407486770012 0x9408980110156) (w 0x160088005044e 0x26277862f0de9 0x3224011c2c70029 0x3c5c026901b0772)))))))) (q (q (q (q (q (q (q (w 0x1b9a012c62f0c4a 0x40480d40299936 0x37fc70e404795a2 0x1d5c317802509de) (w 0x1d5c76e8ad48093 0x6743ad80128097 0x11c13540138eae 0x18c42778f691592)) (q (w 0x304435d8e00808f 0x14aa02bc6310cca 0x311472f8ad50202 0x3a1435d8d7d1696) (w 0xdc418c405b8c62 0x1a7411f8ca71ae2 0x1d5c1678aa70cba 0x10d428e405d8bde))) (q (q (w 0x10ac276819b0816 0x1ae2f08c830bca 0x25cc591808103e5 0x2b404e4085872a) (w 0x2b84206408783be 0x2b5429440918fe2 0x406c0cb85f6812b 0x387414382810dfa)) (q (w 0x18bc27780250092 0x13bc5ae80b4804b 0x25e05a8e4d0093 0x12409f901f0d7d) (w 0x38742c48689059a 0x1d5c04b4049816a 0x1bdc2738022812f 0xdc3ab86bf0dea)))) (q (q (q (w 0x2d47268b668047 0x176474a409d8eae 0x2aca050c52915aa 0x96c0de82791f7a) (w 0xb3c10e80a1011a 0xdc2056c005013a 0x252059c16903de 0x1d5c05940959e3a)) (q (w 0xdcc0258e128167 0x12e481858d0336 0x1a0c39282730c0d 0x2ee27f8234816f) (w 0xb642b880c708b5 0x1a0c26440c186c6 0x72c3b883f4818b 0x95469088c7017a))) (q (q (w 0x47c06080c50e4a 0x2ac045864306c6 0x4ec76f40c18022 0x230422d8b611002) (w 0x1a0c0628cbf0ae2 0x3c7a064c36305b2 0x1ef44008eff0276 0x348446388c100fa)) (q (w 0x304064872504aa 0x1fc3ff879b0fb6 0x1e9c0318cb50f1e 0x1c1b1888911a6) (w 0x2ac08f864305b2 0x1c6c00885ed0116 0x3060af85050c96 0x18c65a81c303e1))))) (q (q (q (q (w 0x234c69087a71752 0xd8c0e78c5d1112 0x8b42f682d9000e 0x4f408380010776) (w 0x22c055860f0182 0x1a62060c01102be 0x4405540c98022 0x32e00882268157)) (q (w 0xa066c0111c65 0x4427b40038022 0x376008853281a3 0xb02070c0110a99) (w 0x77c4b940118022 0x18c473987fb01e6 0x190c00387f30636 0x30403a808b0156))) (q (q (w 0x8dc3de40e3800a 0x1e0c0e183f1128e 0x1dc459786070c0a 0x38e38d80e281cb) (w 0x2c3cb8f2901e5 0x255c05483d51ce6 0x70c3b887bd0636 0xd8c10d8d21118e)) (q (w 0x1414321825505b2 0x22c055811f000a 0xa4055400b82be 0x18b404390268153) (w 0x1ac402940878a0a 0x16841dd8501053e 0xc7c45683d5010e 0x70c73980f305ae)))) (q (q (q (w 0x369c4ab8165037a 0x1dc43fa8ae1126a 0x1405488c71182 0x2c04580ab023e) (w 0x38c09e810705aa 0x57c00280c100ea 0x62c31d85ca8017 0x3c747c4407b80f6)) (q (w 0xfc0794087969a 0x234c39f83890726 0x1e2a054c0ab000e 0x212060c9591b8a) (w 0x19dc0798cb51642 0x53a042c0ab03ea 0x2142ed8e7b13ba 0x228c46981650ee2))) (q (q (w 0x1c48588c70fe6 0x2ac07486770af2 0x255c5e9881e810b 0x235c5f18771187a) (w 0x3c0433b88d511a6 0x32941b5877e81c7 0x30405384d902d6 0x2fbc2ce85a514fe)) (q (w 0x277478080e3196e 0x3cc38d810705aa 0x3a433b811f0de6 0x32c04286430156) (w 0x21401540e382be 0xc37340f182be 0x21432180e301e2 0x3a4065815f0116)))))) (q (q (q (q (q (w 0x39cc07940038016 0x2ac1c4831b0017 0x11401440858116 0x32fc3e740298156) (w 0x41a022c3d11b46 0xc08940e38e36 0x251c43089888007 0x1ffa078c2d91ab6)) (q (w 0x1e9c03188e3001e 0x17b4003888911a6 0x47c2b380c50056 0x1d405586810d06) (w 0x1ef440080ba801f 0x19c46388c10386 0x47c32181c505b2 0x3c38d808b0156))) (q (q (w 0x192c04580750bda 0x2ac12186810d06 0x16ac6cf87fe801f 0x1cfc39e8b23018a) (w 0xec3e488d30ace 0xac0e4800700ce 0x90c007805b02ca 0x2ac08f867701d2)) (q (w 0x2ea007c0030116 0x1ef440080f10906 0x18c0e581c30ee2 0x348446388c10f4e) (w 0xd8c10d888911a6 0xee2f682d9000e 0x1d40e4805b02c9 0x47c1b1803b1a42)))) (q (q (q (w 0x90c015864b0156 0x3e00780030116 0x176c460809101e5 0x2ac32181bb0af2) (w 0x32c38d80e90116 0x3ba403a400f801e 0x41c17888d31112 0x22c08f85bf0156)) (q (w 0x1ac034402b8a0a 0x115c23f805504a6 0x59201dc757000a 0x23040e480910016) (w 0x2ac1b1821b1a42 0x225402e400b8116 0x156318899101ca 0x1541b580c7120d))) (q (q (w 0xb5c6d4831f0736 0x39cc04480a701e6 0x1fcc08880b3008e 0x16fc05582f111a6) (w 0xec282808b023e 0x12dc005864301a6 0x3f2023c0050006 0x4c5d080890aca)) (q (w 0x2a5c1ae836b1192 0x72449a80a71a42 0x190c0238165004a 0xac25b803b0016) (w 0x44416a86d30eae 0x41c17887c9027a 0x47c00185bf0156 0x2e00285050116))))) (q (q (q (q (w 0x1f3c0e4836b1a41 0x29c3ee8e3f035e 0xa441e98a7f0f16 0x31342ce84a502e2) (w 0x27745f7892d0db2 0x234c00580e90196 0x41c08882f11146 0x14282800f027a)) (q (w 0x16fc04580ab023e 0x10a401f40038006 0x2e04a83a1010e 0x3e1a001c0030225) (w 0x16dc2f4400f83fe 0x4e0cb875709de 0x3a340ce875b15a9 0x282480f403b8eae))) (q (q (w 0x65c3ab82750bca 0x4141d640478b6e 0x176395873a80ab 0xfa033c1050a49) (w 0x1ae20f84231cd6 0x1ac2948f1d02b1 0xc0c0e587c0810f 0x21e45d480bd0162)) (q (w 0x2004281815b03e2 0x231c46087e90f7a 0x1ffc3c287d5008a 0x22244698063196a) (w 0x1a3c16c800706c6 0x21c053822d0bda 0x47c05580350626 0xcdc0b2850502be)))) (q (q (q (w 0x22c00180890226 0xfc05480f6808b 0x14a42728066807f 0x18f40358cc30a5a) (w 0x1e2c703877e80c7 0xe640c6810d0fd2 0xd8c1af88c7072e 0x190c0e28c5b05b2)) (q (w 0x156c044808b023e 0x38a033c5a10156 0x5ac0338cdd0362 0xfc03180a70d1e) (w 0x59408980450b42 0x17b41388089066e 0x2ac0018035000a 0xfe0af80750116))) (q (q (w 0x9e4464897d0cc5 0x77c0568233152e 0x284209825b16a2 0x1d5c16780770d7e) (w 0x126414280c8808b 0x2d9c0358021089e 0x112010c4ef013a 0x1c4448021009e)) (q (w 0x2bc002800b0c86 0x2ac0158003006a 0x22419b8165000a 0xc01a80af0116) (w 0x1e01f811300ea 0x41c6d38a730051 0x72404286430e36 0x57c0558313033e))))))) (q (q (q (q (q (q (w 0x39cc0b2808b066e 0x2e0018007006a 0x6fc2f58bcf2081 0x5403884e7059a) (w 0x48c07c80df2036 0x3a4c01281ef127a 0xb43ab819d000a 0xc01a80070016)) (q (w 0x860c0808a800b 0xd40168165000a 0x44c00580070006 0x1c8c2b08a38800b) (w 0x58c04140079936 0xa600280ca8017 0xae33e84d50edd 0x39ec6d2802102c9))) (q (q (w 0x6ea016c003006a 0xc01a89a31b12 0x3ed201fc029000a 0x1bcc2ed864313ba) (w 0x136401f802102ca 0xd4045802d014e 0x19dc014815f0006 0xa94055800501d2)) (q (w 0x44c00180350052 0xa6a002c2e90007 0xada010c003030a 0x2da404640298ab6) (w 0xc1c0cb87991da6 0x2c74276858904ba 0xb3c23d814d160a 0x3874107402d8006)))) (q (q (q (w 0xd600181d503a2 0x9746f380b915a9 0x26c4193893700de 0x3af201fc00303ce) (w 0x39946f3858903a6 0x39ac1d385b50f32 0xc4d88b41007e 0x3143ff403f8eae)) (q (w 0x2d0473b8252808b 0x304435f86fa80c7 0x79c3ab80770cca 0x23c2f240678006) (w 0xc23f8757033a 0x7c1a8803080d7 0x14014401f8382 0x395410e882a8053))) (q (q (w 0x1274102852280e3 0x21606680028107 0xc012848f16cd 0x41406b8098804b) (w 0x24a043cad10482 0x39c7ab846f0d8e 0x3fe456a85b71362 0x109c53f8ad1197a)) (q (w 0x1554256408b8006 0x24e1be8002811f 0x18c4167805b01fd 0x124467b825880b7) (w 0x18ac73a8ad701b6 0xf94331820d0ff6 0x1aec25b851f0a36 0x14a202dc00300b6))))) (q (q (q (q (w 0x122c2e8800d0856 0x16c70e82cd037e 0x25600186bb0eae 0x16c04a85891ca5) (w 0x18c414e405b8006 0x7fc73e40958006 0x13c1088cf7002a 0xd425b8d2f0a36)) (q (w 0x30d204cc0031362 0xca419981030d8a 0xa04ecbc7155a 0xea44a440a19e32) (w 0x23fc19583290a62 0x220455683328153 0x963ab8024815b 0x2c63bf88e303ad))) (q (q (w 0x362056c62f0159 0x40a059c427090e 0x268c73a804f03f2 0x2e6001820115fa) (w 0x27604e85db00a1 0x29ba05dcf891d0d 0xc78c8d2f092e 0x31e2298c8e817b)) (q (w 0x232064c46b07d1 0xb2c19840cd924e 0x186428d40d98006 0x115c1298eb10f32) (w 0x1a5206fc47f0eae 0xed472984ed12c6 0x1b3c19880d90306 0x3c6206cc003033a)))) (q (q (q (w 0x3b844bd819704ea 0x26c401a802d011a 0xc06c82cf0eae 0x24dc2018a8a805b) (w 0x1e6456a8e6b0406 0x1347fb87571d62 0xc0098e7700e2 0x34404f8c06806b)) (q (w 0xd400884971ca6 0xfc0098e771fee 0x460018071009a 0x3aec77082b11b71) (w 0xd60018e53029a 0x3ba046c2cd2081 0x27e3188e7b059e 0x10b42da8bed0151))) (q (q (w 0xfc04f82a30d82 0x280a054c003015e 0x1be2057c00303f6 0x32068c6c109c2) (w 0x562071c003186a 0x38c310853101c2 0x322072c0950c62 0x1884080840701c2)) (q (w 0x3c6406880e3002a 0x25424782cf0c62 0x20a04ac0e50006 0x1be434e83bb07da) (w 0x3c6400184eb0812 0x18c424784471822 0x20e00180af059e 0xc04c837b1c39)))))) (q (q (q (q (q (w 0x32674780028133 0x33a068c36f0005 0x141b640cf800a 0x39e002833c81cb) (w 0xa077c3090005 0x33b400140f1917a 0x3de150800281eb 0xa07ccdbd0005)) (q (w 0x394c00140fd94de 0x40675e800281ff 0xa081c32d0005 0x3bc400141059ba2) (w 0x436002880e8213 0xa087cfb90005 0x1401341119c56 0x45e47f8002804f))) (q (q (w 0xa020c0410005 0x36c00141199362 0x46e36e800281b7 0x2602090ca050005) (w 0x11ec0014005800a 0x4962d880028247 0xa095c3810005 0x34001412f8902)) (q (w 0x4ce6978002801b 0x1cfa001c0190005 0x212a00cc5ab073a 0x9c3b585030356) (w 0x21f430380b70906 0x9e58487250296 0x11c01187570091 0xc00d40238096)))) (q (q (q (w 0x2d3402a80a306b6 0x34407b80ef0742 0x7044a388ac8037 0x2842c4812e8093) (w 0x4141d5404b8242 0x1d412181070002 0x9c46940558156 0x4f400084db0672)) (q (w 0x1d42f68243020e 0x141432180f3072a 0x154055811f0426 0x245c65a8166804f) (w 0x2c2446a8d911b46 0x1fcc3fa86b510fa 0xe5419a8a95165a 0x2ac08f813103d2))) (q (q (w 0x3dc042808881ef 0x57c03a802702ca 0x15418780f30c86 0x229c6b0877e804f) (w 0x2d42090c0ab023e 0x30143de894d07b6 0x1db44148121118e 0x32d4190873f0f16)) (q (w 0x17b408a8131072a 0x1e2a097c0ab023e 0x48469c893b1c22 0x30143de8b0910ee) (w 0x4bc46a88d311b2 0x15ac2f68131022a 0x48209ac0ab023e 0x22209bc0ab1b46))))) (q (q (q (q (w 0x26c2188041026a 0x34e4067413582be 0x236442988770a2e 0x1ffc3cd8cb711aa) (w 0x13f41b387cf0f06 0x2a1c4b481310d06 0x8bc0d3868f02d6 0x15ac1ca85ed014e)) (q (w 0x33e055811f0136 0x13ec09b86b51961 0x1ef45848c0d0c2a 0x4bc46a88d3180a) (w 0x10c409a816503d2 0xc3c013809b019e 0x17b4321805501e6 0x9e373815f00ea))) (q (q (w 0x314c053405581be 0x404d806308fe 0x9c03a8243027a 0x119c01a406380aa) (w 0x11fc3ab8eb31d62 0x118c6a68cac819f 0x1da4084883b06a6 0x2ea45fd865903be)) (q (w 0x13f443d8ab71122 0x221c4af8419082e 0x8bc0278de10256 0x36423f80cf014e) (w 0x26c01380750bda 0x18c18780f300aa 0x90c000813d020e 0xd4a067c0ab023e)))) (q (q (q (w 0x1d5c27780b50072 0x29c1178c368073 0x2a74606869d0072 0x1ac0448a950fee) (w 0xe61ca87570bda 0x2242398629014d 0x2a84444833510fa 0x41c09e80011a7a)) (q (w 0x7a41ca809b0072 0xc3c067816500ea 0x9c321806301e6 0x332013c6e700aa) (w 0x1af42348663036e 0xb3c05e8f1d0176 0xe6050868700de 0x2ac08380011bb1))) (q (q (w 0x39c08584a280ab 0x1d840f68cf50646 0x3584062877f0ffa 0x2c2472d8da3122e) (w 0x13fc46a88d30fea 0xc341ca894f0a02 0x84c01c80f3061e 0x156c2d0805500ea)) (q (w 0x47c321802702be 0x63414c40398156 0x82420888e31196 0x1a043418cb50e7e) (w 0x112031c0ab023e 0x2c2443b891700f6 0x1a0403188d311b2 0x116055811f0d06))))))))) (q (q (q (q (q (q (q (w 0x2acc0dc80490f1d 0x1dc440b8cb50e7e 0x396c46388c111a6 0x16842ad85ed1936) (w 0x2ac08f86b70d6a 0x11140c68c208093 0x18e08f80ab11c6 0x2c2443b84cd15bd)) (q (w 0x18c39f88d311b2 0x1243418681008a 0x16842ad86b50d6e 0x12608f80ab0c86) (w 0x12bc56d8c690089 0x195c30881bd128e 0x21dc07787831db6 0xd9c3b88c051092))) (q (q (w 0x235446988d906ba 0x1cec61486830d02 0x156c2f680490776 0x2ac08f86430b42) (w 0x1140108088808b 0x860b2815f00ea 0x4cc049849701b9 0xc3c07b808901fa)) (q (w 0xe40b2802101e6 0x9c0af80750da6 0x214c01440218c86 0xe6055811f17e2) (w 0x2ec7a0849f08c9 0x1da478e86831076 0xb9c17283f7017e 0x1ef43d788f702c2)))) (q (q (q (w 0xa400b808910a6 0x16842ad85ed0082 0x26c01c80a709f2 0x5e08f80ab02be) (w 0x30a43de83470461 0x17b404480490052 0x190c0af85a10ab6 0x47c055809b09f2)) (q (w 0xc3400b816504e2 0x190c010809b09f2 0x15432580750da6 0x9c0af855b0b42) (w 0x168402a871b0156 0x2ac013815f0ab6 0x8601f802c802f 0xdc11182b50ded))) (q (q (w 0x1a744818097014e 0x2a7469e8c0d020e 0x7a454a87f70f9a 0x4641ca802102ca) (w 0x17b401f80f3061e 0x224321875700ea 0x472010c0170246 0x19c03b8f1d05be)) (q (w 0x2ac167809b0eae 0x29c0628a988053 0x49c0948eb30ffe 0x11f434e86b50d6e) (w 0x217c2b08643032a 0x13e42f6830f0f7a 0x29a016c0ab023e 0xd201bc09b150e))))) (q (q (q (q (w 0x3acc5b38eb10936 0xc3c016859d006e 0x13e42b087570052 0x5c03a80ab0136) (w 0x7a014c0270042 0xb9c42a86811062 0xdc6308161172a 0x1c4053822f0112)) (q (w 0x16fc2f686d30022 0x59404d84f90ac2 0x7e055811f00ea 0x3ac314893d16e1) (w 0x1fcc19a8df10112 0xe540f4884b167a 0x17b400f80f3061e 0x13e4321801700ea))) (q (q (w 0x59401380210136 0xebc07c401f8052 0x1d5c5b388df1d62 0x158427c81570b6a) (w 0x66c069804b0136 0x3aec0b48b05027a 0x3443ab80750e36 0x6f407740218156)) (q (w 0x34f4444887d1b4e 0x8c01f810701e6 0x2ac03a816501a2 0x9c00b801f0042) (w 0x1f5c12480148047 0xfdc22880330846 0x36444af865b07d6 0x2224170887d0f1a)))) (q (q (q (w 0x440798d3d15fe 0x1c6c083813d0002 0x13bc009803b009a 0x594068833f0bda) (w 0x47c04d84f900ea 0x4f40ab40018156 0x7c01080010e36 0x13e42b08075002e)) (q (w 0x2ac01380230136 0x3f9c1e640018226 0x1cc3f982c71612 0x2dc407580fb1be2) (w 0x460558757033a 0x3a42009c0c90225 0x20c027800f012a 0x4318815f015e))) (q (q (w 0x3e00981130156 0x101c33180a30201 0x38448189ab08da 0x2fb407880db018e) (w 0x3d415186c1085a 0x68a00bc00f0002 0x22ec0928da90aaa 0x2c200fc0ab01e6)) (q (w 0x47c1ca8b23196e 0x2f5c1ea806c8043 0x1fd43de8da712ae 0x245c01088d50ee2) (w 0x2ac19a83951ac2 0xf54076862c8043 0x1ef44ab8bd70102 0x8446387710fea)))))) (q (q (q (q (q (w 0xb5400f80a702d6 0x402c8243020e 0x190c1ca830f0a0a 0x2240b280f3066a) (w 0x7e055811f0026 0x1e0c4a3895d1a21 0x245c0f080ed0efe 0xc745eb8da31ac2)) (q (w 0x235446987f51612 0xcd41ca85a1129e 0xc3c00f80ab023e 0x4c044801701e6) (w 0x3c0b2815f0c86 0x2a4000400f8226 0x5d42f24017801e 0x11fc22b80690a3e))) (q (q (w 0x94481805a803f 0x7c07081190002 0x5c00787570026 0x6c373400f8226) (w 0x3c08980011ce6 0x18c416480e2802f 0x1ef44a381a50d3a 0x1cfc4608817025a)) (q (w 0x1e3c16a8c9b118e 0x168472d88d3196e 0x57c1dd86b10d66 0x1c6c083813d01e6) (w 0x400780170dce 0x369a00fc0ab023e 0x251c00f81650382 0x1cfc3c7812d0f7a)))) (q (q (q (w 0x234c3b88817196e 0x231c46086b10d66 0x168464d83bb1cb6 0x41c09e82d50dce) (w 0x5c079815f0e36 0x5e08f80ab001e 0x7e2158f570a59 0x7c00682570005)) (q (w 0x11c06980150232 0x3c00980a9096e 0x44c00b8001004a 0x114c08b8ab88007) (w 0x27c15180b31c8a 0x18bc5e384250006 0x2e64030400f8002 0x4e117815f0136))) (q (q (w 0x2a40558003001e 0x2ee4540400f8002 0x109c31786e70c86 0x278c4608ae101e6) (w 0x57c2b580011ace 0x2ac00780030136 0x4e05580030026 0x13b41a980ff0119)) (q (w 0x1d5c0ce816f0bca 0x65c017401588fe 0x1bfc37e83532036 0x18c4167812b021e) (w 0x54027847f0eae 0x210200bc0010e16 0x36140188b350182 0x2b843d488330016))))) (q (q (q (q (w 0x11cc08a887b1106 0x90c083813d05aa 0x8bc2df809b0da6 0x3c07983350006) (w 0x22400b81650086 0x438580a7002a 0x2e08980ab0026 0x11940c783d91c69)) (q (w 0x15042e487b50bbe 0x238c41b889b0e82 0x205c4188871018a 0x214c03288e915c2) (w 0x1684427885515ca 0x57c24f864317e2 0x1b4c05482a30e36 0x2c2b084f90c1e))) (q (q (w 0x1a04341866d0136 0x8bc0538ae302ca 0xc000813d007a 0x582007c0ab023e) (w 0x1584000803d045e 0x2ac001809b0016 0x5605680008027 0x3c00184730135)) (q (w 0x214c00981070ee2 0x4c00a80a68027 0x2c2b08723118e 0x2ac00780030136) (w 0x2d5c5f8400f8226 0x359c0534007800e 0x2c000815f0072 0x4e09e80030136)))) (q (q (q (w 0x3ab412c84ed07cd 0x1cc668862b1fbe 0x2dc400880fb03be 0x3cc00580030136) (w 0x1d5c004893d001e 0x1aec332871b0c86 0x4f4000801300ae 0xa4c09040118156)) (q (w 0x141128ce11502 0x1f243f988d3118e 0x97c2fe88530bfe 0x22419a804302c2) (w 0x1c6c321830f0022 0x26c005856109f2 0x8bc007868101e6 0x29c02b81650006))) (q (q (w 0x199400987570012 0x2ac000813d0d76 0x32dc0294005823e 0x1acc3588ae108c2) (w 0x230417182e10d4a 0x389403c85a10776 0x46b3810705aa 0x26c005856109f2)) (q (w 0x1400780f30006 0x29a004c0ab02be 0x26c0af8009000e 0x2ac002800b0006) (w 0x4ac80d86fc800f 0xcc457d804f032e 0x1d5c0008631059e 0xf1c07d83b48013))))))) (q (q (q (q (q (w 0x6745b8871b058e 0x2449e87572082 0x392008c0010e16 0x77c4128973101a) (w 0x104c257862b083a 0xcd40218e350286 0x13e430780110112 0x205c3f8800f01e6)) (q (w 0x21643d58831109e 0x18340e38473020e 0x59430285f102e6 0x231c394835d0012) (w 0x2a5c00280a710a6 0x1c2c117816110aa 0x2c2b08001000e 0x44c05580030136))) (q (q (w 0x85a001c0e90003 0x2ac001809b045e 0x1e00080ca800b 0x2600186770155) (w 0x35c05c85db000d 0x39ec57e8c8102fe 0xddc164400b800e 0x3ff2007c0070c6e)) (q (w 0x4600180ab0cc2 0x3c008809902bd 0x90c00580f30226 0x2e00380010c86) (w 0x26c73d8a75014d 0x3e00180ab000e 0x31fc1ac83650495 0x2c8c0c480d50faa)))) (q (q (q (w 0x2a044a781470032 0xc3c1ca80111b8e 0x2b84400800f01e6 0x15846c088c71182) (w 0x190c005809b09f2 0x2ac12180090c96 0x2e38d8003023e 0x22a007c087000d)) (q (w 0x12b408d8e210222 0x2b4406485b7009a 0x57c003800b14fe 0x190c00780f30022) (w 0xe42007c1130486 0x8443068cf7037a 0x1c8c2aa851b07d6 0x244006887b1182))) (q (q (w 0x2240af8335096e 0x7407980850022 0x190c33b8165013a 0x90c005800f00a2) (w 0xc0558001000e 0x168423b400d8226 0x2ac04d824102be 0x3e0038003023e)) (q (w 0x3c07984a7129d 0x36044608ae10c86 0x3404d86770486 0x3e00180ab000e) (w 0xac03e873906b1 0x294061877f0fb6 0x14543c5807f00a6 0x16a42d5867b1b36))))) (q (q (q (q (w 0x8e43b888531002 0x1c0c2f885f308ee 0x360400288c71182 0x8bc12184f90ac2) (w 0x3404d800f014e 0x2c0b2864b0c86 0x47c05580030cee 0x2e08380058e36)) (q (w 0x136462681051145 0x57c2298a7f014e 0x2ac4ee82a50546 0x1c00080030016) (w 0x384006c113000a 0x1bcc00d400f800a 0x44c007800d000e 0x118c2508c30801b))) (q (q (w 0x35841b3805f107e 0x2c241ee84791dce 0x234c1a283391f2e 0x3cc4ee8d55072a) (w 0x2c00082d5001a 0x2ac08f80090006 0x3e5a007c22d000a 0xe541a283390a6e)) (q (w 0x3407989dd1aaa 0x2c00182d5001e 0x400280090156 0x40c0478ba08023) (w 0x277400783bb02be 0x2c0088643001a 0x405580070012 0x8646d34007800a)))) (q (q (q (w 0x30f444b8ae10512 0x231c46488c10ee2 0x57c0258165000e 0x190c4ee800f0776) (w 0x24001800b0022 0x1e00280010156 0x4341378b0f016d 0x2e8477385670aca)) (q (w 0x4416a800f13ba 0x408f80030156 0x882009c00b000a 0x1cf40d484cf04ca) (w 0x31347278aa90032 0x30f444b8ae11b4e 0x231c46488c10ee2 0x277400380a70026))) (q (q (w 0x44007800d01e6 0x4055800b0006 0x1e2003c113000a 0x225c16a899709ba) (w 0x16ac3c78d811192 0x3cc2b083390736 0x1c04d805d0b52 0x47c007800d13ba)) (q (w 0xc00480ab0016 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h107 h108 h114 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,(R Z4077 u32 32),Z933,Z933⟩,Z1715,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z301 71),Z3780,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),(R u6 Z1921 6),(R u50 Z2770 50)⟩,⟨⟨(R u107 Z513 107),Z3915,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2359,Z3373⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R Z975 u52 52),(R Z4098 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1775,Z2639⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3826,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1962 7),(R u63 Z2808 63)⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z3935,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,(R Z1346 u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨Z787,Z4017,Z787,Z787⟩,Z1561,(R u63 Z2385 63),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,(R Z4120 u60 60),Z1009,Z1009⟩,(R (R Z1825 u44 44) u52 52),(R Z2694 u114 114)⟩,⟨⟨Z427,Z3873,Z427,Z427⟩,Z1193,(R u71 Z2000 71),Z2838⟩,⟨⟨(R u6 Z644 6),Z3956,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1430,(R Z2297 u61 61),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4036,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1629,Z2437,Z3491⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3739,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1056 u69 69),Z4156,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1869,(R u125 Z2735 125)⟩,⟨⟨Z463,Z3897,Z463,Z463⟩,(R u57 Z1231 57),Z2040,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3979,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2335,Z3317⟩,⟨⟨Z900,Z4057,Z900,Z900⟩,Z1661,(R Z2482 u108 108),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z4082,Z942,Z942⟩,Z1730,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u70 Z1935 70),Z2783⟩,⟨⟨Z527,Z3921,Z527,Z527⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2124,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z743,Z4003,Z743,Z743⟩,Z1529,Z2366,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z981,Z4104,Z981,Z981⟩,(R u107 Z1783 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3830,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R u63 Z2814 63)⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1566,(R u63 Z2396 63),Z3437⟩⟩,⟨⟨⟨Z164,Z3701,Z164,Z164⟩,⟨(R Z1025 u5 5),Z4135,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1837,(R Z2699 u114 114)⟩,⟨⟨Z434,Z3877,Z434,Z434⟩,Z1200,Z2005,(R Z2853 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1439,Z2304,Z3303⟩,⟨⟨(R u50 Z860 50),Z4042,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1637,(R (R Z2458 u44 44) u64 64),Z3509⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3749,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1065 6),(R Z4162 u60 60),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1881,Z2755⟩,⟨⟨Z472,Z3903,Z472,Z472⟩,Z1269,Z2048,Z2891⟩,⟨⟨(R u7 Z700 7),Z3983,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2340,Z3321⟩,⟨⟨Z907,Z4061,Z907,Z907⟩,(R (R Z1687 u105 105) u113 113),(R Z2486 u108 108),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R Z4087 u60 60),Z950,Z950⟩,(R Z1745 u114 114),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3801,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2794⟩,⟨⟨(R Z551 u44 44),Z3927,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2140 u44 44) u58 58),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R Z763 u32 32),Z4007,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1533,Z2371,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z996,Z4109,Z996,Z996⟩,Z1799,Z2680⟩,⟨⟨(R u1 Z386 1),Z3837,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u7 Z1977 7),(R u63 Z2820 63)⟩,⟨⟨Z622,Z3947,Z622,Z622⟩,Z1377,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 Z3192 125)⟩,⟨⟨(R u1 Z811 1),Z4027,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1583 u127 127),Z2410,Z3446⟩⟩,⟨⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1034,Z4141,Z1034,Z1034⟩,(R Z1847 u108 108),Z2707⟩,⟨⟨Z443,Z3881,Z443,Z443⟩,Z1212,Z2019,(R Z2858 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3969,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R u125 Z2318 125),Z3307⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,(R u1 Z1644 1),Z2463,Z3515⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R u50 Z2760 50)⟩,⟨⟨(R Z496 u43 43),Z3907,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1274,Z2059,Z2901⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,Z2345,Z3333⟩,⟨⟨Z919,Z4066,Z919,Z919⟩,(R u50 Z1696 50),(R u57 (R u50 Z2496 50) 57),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3625,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R Z4093 u32 32),Z956,Z956⟩,Z1752,(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3808,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R Z2804 u114 114)⟩,⟨⟨Z555,Z3931,Z555,Z555⟩,Z1333,Z2161,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z777,Z4011,Z777,Z777⟩,(R u63 Z1550 63),Z2379,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u92 92),Z4115,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R Z1821 u44 44),Z2690⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u71 Z1993 71),Z2829⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1398 u32 32) u60 60),Z2283,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z830 65),Z4032,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,(R u107 Z2419 107),Z3472⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3715,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4145,Z1043,Z1043⟩,Z1852,(R Z2721 u61 61)⟩,⟨⟨Z454,Z3885,Z454,Z454⟩,(R u57 Z1223 57),Z2028,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z3973 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u61 61),Z2331,(R Z3311 u127 127)⟩,⟨⟨(R Z895 u114 114),Z4051,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1653 1),Z2470,Z3522⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u6 Z1914 6),(R u50 Z2765 50)⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,Z1281,(R u57 Z2070 57),Z2908⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2354,Z3341⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1704,(R u57 Z2503 57),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4078,Z935,Z935⟩,Z1720,(R u50 Z2560 50)⟩,⟨⟨(R u71 Z302 71),Z3782,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),(R u6 Z1923 6),(R u50 Z2771 50)⟩,⟨⟨(R u107 Z516 107),Z3916,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1294 u58 58),(R Z2086 u43 43),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2360,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z976 u52 52),(R (R Z4099 u32 32) u60 60),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u107 Z1777 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3827,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u63 Z2811 63)⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z3936,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,(R Z1348 u59 59),(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z789,Z4018,Z789,Z789⟩,Z1562,Z2386,Z3425⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,⟨Z1013,Z4121,Z1013,Z1013⟩,Z1826,(R Z2695 u114 114)⟩,⟨⟨Z428,Z3874,Z428,Z428⟩,Z1194,(R u71 Z2002 71),Z2839⟩,⟨⟨(R u6 Z647 6),Z3957,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,(R Z2299 u61 61),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u50 Z854 50),Z4037,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1634 u92 92),Z2439,Z3500⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3741,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R Z1874 u5 5),(R Z2749 u113 113)⟩,⟨⟨Z466,Z3899,Z466,Z466⟩,(R u57 Z1232 57),Z2042,Z2887⟩,⟨⟨(R u7 Z694 7),Z3980,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2336,Z3318⟩,⟨⟨Z902,Z4058,Z902,Z902⟩,(R u65 Z1670 65),(R Z2483 u108 108),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4084,Z945,Z945⟩,(R Z1742 u114 114),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u70 Z1938 70),Z2787⟩,⟨⟨Z533,Z3922,Z533,Z533⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2126,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z746,Z4004,Z746,Z746⟩,Z1530,Z2367,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4105,Z987,Z987⟩,(R u107 Z1786 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3831,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u7 Z1973 7),(R u63 Z2815 63)⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u125 Z3186 125)⟩,⟨⟨(R u1 Z800 1),Z4023,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1571,(R u63 Z2398 63),Z3439⟩⟩,⟨⟨⟨Z187,Z3703,Z187,Z187⟩,⟨(R Z1027 u5 5),Z4136,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1841,Z2700⟩,⟨⟨Z437,Z3878,Z437,Z437⟩,Z1202,Z2011,(R Z2854 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3963,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1440,(R u125 Z2305 125),Z3304⟩,⟨⟨(R u50 Z863 50),Z4043,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1638 u92 92),(R Z2459 u64 64),Z3510⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1883,Z2756⟩,⟨⟨Z474,Z3904,Z474,Z474⟩,Z1270,Z2049,Z2896⟩,⟨⟨(R u7 Z701 7),Z3984,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2341,Z3327⟩,⟨⟨Z911,Z4063,Z911,Z911⟩,Z1693,(R Z2487 u108 108),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4088,Z951,Z951⟩,Z1746,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R Z2800 u114 114)⟩,⟨⟨(R Z552 u44 44),Z3928,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1322,(R (R Z2141 u44 44) u58 58),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z771,Z4008,Z771,Z771⟩,Z1534,Z2372,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z998 u92 92),(R Z4110 u60 60),(R Z998 u92 92),(R Z998 u92 92)⟩,Z1800,Z2681⟩,⟨⟨Z391,Z3839,Z391,Z391⟩,Z1158,(R u7 Z1978 7),(R u63 Z2821 63)⟩,⟨⟨(R Z627 u69 69),Z3948,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1378,Z2276,(R u125 Z3194 125)⟩,⟨⟨Z814,Z4028,Z814,Z814⟩,(R Z1584 u127 127),Z2412,Z3469⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3710,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4142,Z1035,Z1035⟩,(R Z1849 u108 108),Z2710⟩,⟨⟨Z450,Z3882,Z450,Z450⟩,Z1213,Z2022,Z2859⟩,⟨⟨(R u70 Z673 70),Z3970,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R Z2324 u105 105),Z3308⟩,⟨⟨Z876,Z4048,Z876,Z876⟩,(R u1 Z1647 1),Z2464,Z3517⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3760,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),Z1905,Z2761⟩,⟨⟨(R Z498 u43 43),Z3908,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1275,Z2060,Z2903⟩,⟨⟨(R u71 Z714 71),Z3988,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2346,Z3335⟩,⟨⟨Z921,Z4068,Z921,Z921⟩,Z1698,(R u57 (R u50 Z2497 50) 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R Z4094 u32 32),Z962,Z962⟩,(R Z1768 u43 43),Z2626⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3818,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2805 u114 114)⟩,⟨⟨Z564,Z3932,Z564,Z564⟩,Z1339,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z781,Z4012,Z781,Z781⟩,(R u63 Z1552 63),Z2380,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1002 u92 92),Z4117,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R Z1822 u52 52),Z2691⟩,⟨⟨Z421,Z3861,Z421,Z421⟩,(R Z1184 u32 32),(R u71 Z1994 71),Z2833⟩,⟨⟨(R u6 Z638 6),(R Z3953 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1400 u32 32) u60 60),Z2287,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4033,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1623,(R u107 Z2421 107),Z3477⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3733,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z4153,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1858,(R Z2722 u61 61)⟩,⟨⟨Z457,Z3886,Z457,Z457⟩,(R u57 Z1225 57),Z2033,(R Z2882 u52 52)⟩,⟨⟨(R u70 Z679 70),(R Z3974 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1475 u89 89),Z2332,(R Z3312 u127 127)⟩,⟨⟨(R Z896 u114 114),Z4052,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1655 1),Z2471,Z3524⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3775,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u6 Z1915 6),(R u50 Z2766 50)⟩,⟨⟨(R u107 Z507 107),Z3912,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1283,(R u57 Z2072 57),Z2909⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,Z2356,Z3352⟩,⟨⟨Z928,Z4073,Z928,Z928⟩,(R u50 Z1705 50),(R u57 Z2505 57),Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3593,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z937,Z4079,Z937,Z937⟩,Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2781⟩,⟨⟨(R u107 Z519 107),Z3917,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1295 u58 58),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,Z1525,Z2361,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z977 u52 52),(R Z4100 u32 32),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1778,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3828,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2812⟩,⟨⟨Z580,Z3939,Z580,Z580⟩,Z1365,(R (R Z2169 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z792,(R Z4019 u32 32),Z792,Z792⟩,Z1563,(R u63 Z2390 63),Z3433⟩⟩,⟨⟨⟨Z162,Z3691,Z162,Z162⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,Z1828,(R Z2696 u114 114)⟩,⟨⟨Z431,Z3875,Z431,Z431⟩,Z1196,(R u71 Z2003 71),Z2844⟩,⟨⟨(R u6 Z648 6),Z3958,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1433,(R Z2300 u61 61),Z3301⟩,⟨⟨Z856,Z4039,Z856,Z856⟩,(R Z1635 u92 92),Z2450,Z3501⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3743,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),(R Z4159 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1875 u5 5),Z2753⟩,⟨⟨Z468,Z3900,Z468,Z468⟩,(R u57 Z1234 57),Z2043,Z2888⟩,⟨⟨(R u7 Z695 7),Z3981,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2337,Z3319⟩,⟨⟨Z903,Z4059,Z903,Z903⟩,(R u65 Z1673 65),(R Z2484 u108 108),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z4085,Z947,Z947⟩,(R Z1743 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2788⟩,⟨⟨Z539,Z3923,Z539,Z539⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2135,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z752,Z4005,Z752,Z752⟩,Z1531,Z2368,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4107,Z990,Z990⟩,(R u107 Z1789 107),Z2678⟩,⟨⟨(R u1 Z383 1),Z3833,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u7 Z1974 7),(R u63 Z2817 63)⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1373 u92 92) u123 123),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u125 Z3187 125)⟩,⟨⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,(R Z2404 u43 43),Z3443⟩⟩,⟨⟨⟨Z188,Z3706,Z188,Z188⟩,⟨(R Z1028 u5 5),(R Z4137 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1844,Z2703⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,Z1204,Z2016,(R Z2856 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3967,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1442,(R u125 Z2310 125),Z3305⟩,⟨⟨Z866,Z4044,Z866,Z866⟩,(R Z1639 u92 92),(R (R Z2460 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),(R Z4165 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1890,(R u50 Z2758 50)⟩,⟨⟨Z477,Z3905,Z477,Z477⟩,Z1271,Z2051,Z2897⟩,⟨⟨(R u7 Z703 7),Z3985,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u32 32),Z2342,Z3328⟩,⟨⟨Z913,(R Z4064 u32 32),Z913,Z913⟩,Z1694,(R u57 (R u50 Z2490 50) 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R Z4090 u32 32),Z952,Z952⟩,Z1747,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3805,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R Z2801 u114 114)⟩,⟨⟨(R Z553 u44 44),Z3929,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1327,(R Z2142 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z772,(R Z4009 u60 60),Z772,Z772⟩,(R u63 Z1547 63),Z2374,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3660,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u92 92),Z4111,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1812,Z2682⟩,⟨⟨(R u65 Z396 65),Z3840,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u71 Z1988 71),(R u63 Z2823 63)⟩,⟨⟨(R Z628 u69 69),Z3949,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1383,Z2280,Z3200⟩,⟨⟨(R u65 Z821 65),(R Z4029 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1586 u127 127),(R u107 Z2413 107),Z3470⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3712,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4143,Z1037,Z1037⟩,(R Z1850 u108 108),Z2712⟩,⟨⟨Z451,Z3883,Z451,Z451⟩,Z1215,Z2023,Z2862⟩,⟨⟨(R u70 Z674 70),Z3971,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1452 u61 61),Z2329,Z3309⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,(R u1 Z1649 1),Z2465,Z3519⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3761,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),(R u6 Z1909 6),Z2762⟩,⟨⟨Z501,Z3909,Z501,Z501⟩,Z1277,Z2061,Z2906⟩,⟨⟨(R u71 Z717 71),(R Z3989 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,Z2348,Z3337⟩,⟨⟨Z924,Z4069,Z924,Z924⟩,(R u50 Z1699 50),(R u57 Z2499 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),(R Z4096 u32 32),(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1772 u43 43),Z2627⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),Z1952,Z2806⟩,⟨⟨(R (R Z576 u92 92) u108 108),(R Z3933 u60 60),(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,(R Z1344 u59 59),(R (R Z2165 u105 105) u108 108),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z784,Z4015,Z784,Z784⟩,(R u63 Z1553 63),Z2382,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1003 u92 92),Z4118,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R (R Z1823 u44 44) u52 52),Z2692⟩,⟨⟨Z424,Z3866,Z424,Z424⟩,(R Z1187 u32 32),(R u71 Z1997 71),Z2835⟩,⟨⟨(R u6 Z641 6),(R Z3954 u32 32),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1401 u32 32) u60 60),Z2289,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1627,(R Z2432 u127 127),Z3481⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z4154,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1860,(R Z2725 u61 61)⟩,⟨⟨Z459,Z3895,Z459,Z459⟩,(R u57 Z1226 57),Z2034,(R Z2883 u64 64)⟩,⟨⟨Z686,Z3975,Z686,Z686⟩,Z1481,Z2333,(R Z3313 u127 127)⟩,⟨⟨(R Z897 u114 114),Z4054,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1658 1),Z2476,Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3776,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R u6 Z1918 6),Z2767⟩,⟨⟨(R u107 Z510 107),(R Z3913 u32 32),(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1291 u58 58),(R u57 Z2074 57),Z2910⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,Z2357,Z3353⟩,⟨⟨Z929,(R Z4074 u60 60),Z929,Z929⟩,(R u50 Z1707 50),(R u50 Z2547 50),Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4081,Z939,Z939⟩,Z1724,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),(R u6 Z1925 6),Z2782⟩,⟨⟨Z521,Z3918,Z521,Z521⟩,Z1312,Z2122,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1526,Z2362,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4102,Z978,Z978⟩,(R u107 Z1780 107),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z376 1),Z3829,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z2813⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u107 Z2214 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4020,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1565,(R u63 Z2392 63),Z3434⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,⟨Z1022,Z4134,Z1022,Z1022⟩,Z1835,(R Z2697 u114 114)⟩,⟨⟨Z433,Z3876,Z433,Z433⟩,Z1198,(R u71 Z2004 71),Z2845⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,(R Z2302 u61 61),Z3302⟩,⟨⟨(R u50 Z858 50),Z4040,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1636 u92 92),(R (R Z2456 u44 44) u64 64),Z3508⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3746,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4160,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1879,(R u50 Z2754 50)⟩,⟨⟨Z469,Z3901,Z469,Z469⟩,(R u57 Z1235 57),Z2045,Z2889⟩,⟨⟨(R u7 Z697 7),Z3982,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2339,Z3320⟩,⟨⟨Z905,(R Z4060 u60 60),Z905,Z905⟩,(R u65 Z1679 65),Z2485,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z4086,Z948,Z948⟩,(R Z1744 u114 114),Z2594⟩,⟨⟨(R u71 Z312 71),Z3792,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2793⟩,⟨⟨(R Z550 u44 44),Z3924,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z760 u32 32),Z4006,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1532,Z2369,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z993,Z4108,Z993,Z993⟩,Z1795,Z2679⟩,⟨⟨(R u1 Z385 1),Z3835,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u7 Z1976 7),Z2818⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u125 Z3188 125)⟩,⟨⟨(R u1 Z806 1),Z4026,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1582 u127 127),(R u107 Z2409 107),Z3445⟩⟩,⟨⟨⟨Z189,Z3707,Z189,Z189⟩,⟨Z1031,Z4138,Z1031,Z1031⟩,(R Z1846 u108 108),Z2704⟩,⟨⟨Z442,Z3880,Z442,Z442⟩,Z1207,Z2017,(R Z2857 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3968,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,(R u125 Z2316 125),Z3306⟩,⟨⟨Z872,(R Z4045 u60 60),Z872,Z872⟩,Z1640,(R (R Z2461 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R u50 Z2759 50)⟩,⟨⟨Z480,Z3906,Z480,Z480⟩,Z1272,Z2054,Z2899⟩,⟨⟨(R u7 Z704 7),Z3986,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,Z2343,Z3331⟩,⟨⟨Z916,Z4065,Z916,Z916⟩,Z1695,(R u57 (R u50 Z2493 50) 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,(R Z4091 u32 32),Z953,Z953⟩,Z1749,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3806,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R Z2802 u114 114)⟩,⟨⟨Z554,Z3930,Z554,Z554⟩,Z1328,(R (R Z2143 u44 44) u58 58),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z775,(R Z4010 u60 60),Z775,Z775⟩,(R u63 Z1549 63),Z2377,Z3407⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,(R (R Z1820 u44 44) u52 52),Z2683⟩,⟨⟨(R u65 Z399 65),Z3841,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1170,(R u71 Z1991 71),(R u63 Z2824 63)⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,Z1389,Z2281,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,(R u107 Z2415 107),Z3471⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,(R Z4144 u60 60),Z1041,Z1041⟩,(R Z1851 u108 108),Z2713⟩,⟨⟨Z453,Z3884,Z453,Z453⟩,(R u57 Z1220 57),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3972,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2330,Z3310⟩,⟨⟨(R Z894 u114 114),(R Z4050 u32 32),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1650 1),Z2469,Z3521⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3762,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u50 Z2764 50)⟩,⟨⟨(R u107 Z504 107),Z3910,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1280,Z2063,Z2907⟩,⟨⟨(R u71 Z720 71),(R Z3990 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2351,Z3339⟩,⟨⟨Z925,Z4071,Z925,Z925⟩,(R u50 Z1701 50),(R u57 Z2502 57),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u52 52),(R Z4097 u32 32),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u107 Z1774 107),Z2630⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3824,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),Z1958,Z2807⟩,⟨⟨(R (R Z577 u92 92) u108 108),(R Z3934 u60 60),(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,(R Z1345 u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z786,Z4016,Z786,Z786⟩,(R Z1555 u32 32),Z2384,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4119,Z1004,Z1004⟩,(R (R Z1824 u44 44) u52 52),Z2693⟩,⟨⟨Z425,Z3868,Z425,Z425⟩,(R Z1189 u32 32),(R u71 Z1999 71),Z2836⟩,⟨⟨(R u6 Z642 6),Z3955,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2294,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z847,(R Z4035 u32 32),Z847,Z847⟩,Z1628,Z2435,Z3483⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1055 u69 69),(R Z4155 u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1866,(R Z2726 u61 61)⟩,⟨⟨Z460,Z3896,Z460,Z460⟩,(R u57 Z1229 57),Z2035,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3976,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2334,(R Z3314 u127 127)⟩,⟨⟨Z898,Z4055,Z898,Z898⟩,(R u1 Z1659 1),Z2477,Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2768⟩,⟨⟨Z512,(R Z3914 u32 32),Z512,Z512⟩,(R Z1292 u58 58),(R u57 Z2081 57),Z2911⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2358,Z3372⟩,⟨⟨Z931,Z4075,Z931,Z931⟩,(R u50 Z1710 50),(R u50 Z2548 50),Z3585⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
