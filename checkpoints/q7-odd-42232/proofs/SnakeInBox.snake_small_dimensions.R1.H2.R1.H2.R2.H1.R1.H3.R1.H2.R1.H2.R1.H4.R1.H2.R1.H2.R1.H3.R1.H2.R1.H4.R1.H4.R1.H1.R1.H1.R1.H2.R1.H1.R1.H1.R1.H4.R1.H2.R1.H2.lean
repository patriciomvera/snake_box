import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2418934 : Store4 := (node (node (node (node (node (lf 548883) (lf 270246767524986900) (lf 16980385997) (lf 116561655005256)) (node (lf 252219172996677640) (lf 139100906021045) (lf 68727060930605) (lf 252219172996677640)) (node (lf 3422855203) (lf 4899528771) (lf 141304224686305) (lf 3422855203)) (node (lf 3288703013) (lf 62128917192781) (lf 3277151) (lf 3288703013))) (node (node (lf 147339658756124) (lf 4362543145) (lf 15101321423) (lf 131956428636256)) (node (lf 981871590655615122) (lf 11732417495893935505438) (lf 7584211051) (lf 981871590655615122)) (node (lf 10773132750418941878306) (lf 8560226109437932765320) (lf 3178765) (lf 10773132750418941878306)) (node (lf 4228259887) (lf 5704933443) (lf 123155503644696) (lf 4228259887))) (node (node (lf 10403094675) (lf 279256166205636634) (lf 884772) (lf 10403094675)) (node (lf 1286293) (lf 7121298999747529801888) (lf 1974385) (lf 1286293)) (node (lf 11678310562) (lf 7315529805) (lf 3195163) (lf 11678310562)) (node (lf 16040583343) (lf 14966907031) (lf 105565196386356) (lf 16040583343))) (node (node (lf 99516339626131) (lf 68723570860061) (lf 131407411765419) (lf 99516339626131)) (node (lf 14966841503) (lf 4899512387) (lf 9445818463007429755056) (lf 14966841503)) (node (lf 1400875) (lf 6375989323) (lf 3178813) (lf 1400875)) (node (lf 132503030833321) (lf 14967070923) (lf 2064508) (lf 132503030833321)))) (node (node (node (lf 1597587) (lf 103366442524820) (lf 1008926177527169180) (lf 131954818023496)) (node (lf 6789122479188201341064) (lf 106115557138589) (lf 139104396091627) (lf 6789122479188201341064)) (node (lf 11208532131) (lf 13893165251) (lf 141304157569248) (lf 11208532131)) (node (lf 7315234853) (lf 12396716473473078771788) (lf 3244397) (lf 7315234853))) (node (node (lf 13691617436) (lf 106115288703129) (lf 1008928926708908190) (lf 138554572243056)) (node (lf 2214830107) (lf 105015844126878) (lf 7584211023) (lf 2214830107)) (node (lf 99517413531813) (lf 12175328513094859710530) (lf 3293453) (lf 99517413531813)) (node (lf 7449468971) (lf 12470404363979179180050) (lf 98967321215016) (lf 7449468971))) (node (node (lf 29138736029715) (lf 104466222637226) (lf 901158) (lf 29138736029715)) (node (lf 6375612447) (lf 9445602264933327044768) (lf 62129789599792) (lf 6375612447)) (node (lf 252227970163589156) (lf 1679563) (lf 3277089) (lf 252227970163589156)) (node (lf 62126769446959) (lf 14564368537) (lf 123157382692916) (lf 62126769446959))) (node (node (lf 117110136316053) (lf 68723839311917) (lf 129758144315562) (lf 117110136316053)) (node (lf 53330676293661) (lf 5704851525) (lf 1024108) (lf 53330676293661)) (node (lf 102816082665643) (lf 14027448523) (lf 3350935) (lf 102816082665643)) (node (lf 1080961229026328744) (lf 15101288661) (lf 119859250413626) (lf 1080961229026328744)))) (node (node (node (lf 145138219417609) (lf 1515577) (lf 6510338139) (lf 128657088397396)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 139104127639725) (lf 7969822190145161560200)) (node (lf 1351717) (lf 40136872591368) (lf 3187075) (lf 1351717)) (node (lf 12684992683) (lf 132506252353743) (lf 3252619) (lf 12684992683))) (node (node (lf 1695903) (lf 105565532881048) (lf 53332622835744) (lf 1695903)) (node (lf 4093911069) (lf 292768064666533920) (lf 909391) (lf 4093911069)) (node (lf 1368103) (lf 129207314800843) (lf 3244303) (lf 1368103)) (node (lf 11879702699) (lf 5704925204) (lf 116559507521576) (lf 11879702699))) (node (node (lf 29139004497941) (lf 104466155389082) (lf 16108036264) (lf 29139004497941)) (node (lf 10805829787) (lf 5570601027) (lf 141303419347177) (lf 10805829787)) (node (lf 128104447402149) (lf 15906513101) (lf 3309863) (lf 128104447402149)) (node (lf 11216124826914795126824) (lf 119311307448473) (lf 1523770) (lf 11216124826914795126824))) (node (node (lf 152834129715218) (lf 95507501207548606221221916) (lf 62129722712109) (lf 152834129715218)) (node (lf 123708011454623) (lf 117111478853827) (lf 17249050861) (lf 123708011454623)) (node (lf 129205167038635) (lf 16040714443) (lf 3342663) (lf 129205167038635)) (node (lf 3959840803) (lf 14698586317) (lf 138550948364346) (lf 3959840803)))) (node (node (node (lf 13423018121) (lf 31339638497305) (lf 6376087583) (lf 128657491050586)) (node (lf 120407194820755) (lf 4362592303) (lf 1135039063399415980) (lf 120407194820755)) (node (lf 29140078370853) (lf 128107132035269) (lf 3350935) (lf 29140078370853)) (node (lf 15906218149) (lf 132506252353737) (lf 102264782405656) (lf 15906218149))) (node (node (lf 1812111379) (lf 34638710399003) (lf 15101272273) (lf 1812111379)) (node (lf 12684861595) (lf 141300197744801) (lf 131957436268750) (lf 12684861595)) (node (lf 1324083581899038754) (lf 1053962173398221003) (lf 3195157) (lf 1324083581899038754)) (node (lf 12819226795) (lf 14564368533) (lf 131952670539816) (lf 12819226795))) (node (node (lf 10182836931263069331474) (lf 33539064504365) (lf 60480388161610) (lf 10182836931263069331474)) (node (lf 12819095707) (lf 13624713411) (lf 9445818464107210014928) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 3211569) (lf 8560118009301034123428)) (node (lf 132503030849709) (lf 51683154083914) (lf 1785946) (lf 132503030849709))) (node (node (lf 86871620378770) (lf 106115557187741) (lf 8389533805) (lf 86871620378770)) (node (lf 1008894837821505688) (lf 116561655931074) (lf 901214) (lf 1008894837821505688)) (node (lf 837765199746654370) (lf 1712209) (lf 3178833) (lf 837765199746654370)) (node (lf 33538661834773) (lf 16980336797) (lf 123158187999296) (lf 33538661834773))))) (node (node (node (node (lf 548899) (lf 252230719546621972) (lf 16980385949) (lf 119860189937736)) (node (lf 88520954929301) (lf 139100906021037) (lf 8389501005) (lf 88520954929301)) (node (lf 2886000675) (lf 1468216364308684866) (lf 141304224686273) (lf 2886000675)) (node (lf 4094042157) (lf 62128917192777) (lf 3318163) (lf 4094042157))) (node (node (lf 1417373) (lf 4362543129) (lf 15101321375) (lf 138553498501216)) (node (lf 981886983952629915) (lf 106115691405487) (lf 62129856929871) (lf 981886983952629915)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 3195149) (lf 95119098552483)) (node (lf 7449485359) (lf 5704933395) (lf 128653061865496) (lf 7449485359))) (node (node (lf 10403111059) (lf 279255615845777434) (lf 557092) (lf 10403111059)) (node (lf 1548445) (lf 9445602264933595545776) (lf 62129856946257) (lf 1548445)) (node (lf 1384489) (lf 7315497029) (lf 3277083) (lf 1384489)) (node (lf 8781505959783715651750) (lf 1630359) (lf 109963242962996) (lf 8781505959783715651750))) (node (node (lf 117110136283283) (lf 35738221977645) (lf 130857723322570) (lf 117110136283283)) (node (lf 1318945) (lf 46734412128323) (lf 679987) (lf 1318945)) (node (lf 58827831861283) (lf 6375989319) (lf 3277117) (lf 58827831861283)) (node (lf 132504104607917) (lf 14967070875) (lf 105565599039546) (lf 132504104607917)))) (node (node (node (lf 1597603) (lf 101167217803412) (lf 1135030266031079580) (lf 138551887888456)) (node (lf 7969822190145161576596) (lf 139101174472885) (lf 132507057873101) (lf 7969822190145161576596)) (node (lf 11476967587) (lf 113263121064130) (lf 141304157438144) (lf 11476967587)) (node (lf 7315365933) (lf 114912858317001) (lf 3309933) (lf 7315365933))) (node (node (lf 647199) (lf 101716973658265) (lf 1843297) (lf 647199)) (node (lf 1946378261) (lf 1581121) (lf 7584210991) (lf 1946378261)) (node (lf 94569275629730) (lf 129206375243971) (lf 3326221) (lf 94569275629730)) (node (lf 4228243495) (lf 1744981) (lf 1376296) (lf 4228243495))) (node (node (lf 46730922074131) (lf 104466222637210) (lf 573478) (lf 46730922074131)) (node (lf 4228112411) (lf 9445602263833815416992) (lf 62129655382064) (lf 4228112411)) (node (lf 252224121671548936) (lf 15906480331) (lf 3178789) (lf 252224121671548936)) (node (lf 62126769446957) (lf 15101272265) (lf 128654940913716) (lf 62126769446957))) (node (node (lf 117110136348821) (lf 68723839311901) (lf 130857655943338) (lf 117110136348821)) (node (lf 53330676293657) (lf 5704884293) (lf 8389492796) (lf 53330676293657)) (node (lf 129204361732267) (lf 14966989007) (lf 3195205) (lf 129204361732267)) (node (lf 3959857203) (lf 15101288653) (lf 123157785346106) (lf 3959857203)))) (node (node (node (lf 145140366901257) (lf 35737953542185) (lf 6510338127) (lf 131955623329876)) (node (lf 10404224882845128286226) (lf 139100905971869) (lf 139104396091597) (lf 10404224882845128286226)) (node (lf 29139809902627) (lf 43985364615176) (lf 3195139) (lf 29139809902627)) (node (lf 15906218155) (lf 123709085556937) (lf 3187075) (lf 15906218155))) (node (node (lf 1695919) (lf 105565532782744) (lf 53332622835744) (lf 1695919)) (node (lf 4093878293) (lf 292768064398032928) (lf 909359) (lf 4093878293)) (node (lf 2751782947) (lf 129207314768067) (lf 3260687) (lf 2751782947)) (node (lf 11879702695) (lf 46734747664404) (lf 119858042454056) (lf 11879702695))) (node (node (lf 46731190542357) (lf 1548349) (lf 15638003880) (lf 46731190542357)) (node (lf 10805829783) (lf 5033746499) (lf 141303419314385) (lf 10805829783)) (node (lf 128104984289445) (lf 1679557) (lf 3195179) (lf 128104984289445)) (node (lf 11216124835161333678124) (lf 123709622395033) (lf 1572928) (lf 11216124835161333678124))) (node (node (lf 87421443301523) (lf 95509714816837451367415836) (lf 8389501035) (lf 87421443301523)) (node (lf 106113677893785) (lf 117111747289283) (lf 17249050813) (lf 106113677893785)) (node (lf 129204361715875) (lf 14966972615) (lf 3195211) (lf 129204361715875)) (node (lf 3959840787) (lf 16980336853) (lf 109964048269376) (lf 3959840787)))) (node (node (node (lf 368669) (lf 3825639465) (lf 12913153249393756454942) (lf 131956025983066)) (node (lf 120409073901723) (lf 4362592287) (lf 1135037413930401964) (lf 120409073901723)) (node (lf 3020234789) (lf 128107668906181) (lf 3178761) (lf 3020234789)) (node (lf 15906349229) (lf 1008921229322191048) (lf 105563317338136) (lf 15906349229))) (node (node (lf 3422724115) (lf 34638576115755) (lf 15101206689) (lf 3422724115)) (node (lf 1286299) (lf 106115557105825) (lf 131957436268718) (lf 1286299)) (node (lf 96218610196643) (lf 5167996997) (lf 3227925) (lf 96218610196643)) (node (lf 16040452267) (lf 14295802005) (lf 138549740404776) (lf 16040452267))) (node (node (lf 10182981046451145187346) (lf 33539064504349) (lf 60480388161578) (lf 10182981046451145187346)) (node (lf 14966579355) (lf 13624729795) (lf 9445818464107210014896) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 3309873) (lf 8560118005452542083208)) (node (lf 106114751783081) (lf 51683154083866) (lf 1835104) (lf 106114751783081))) (node (node (lf 1253401) (lf 139101174472891) (lf 7584194637) (lf 1253401)) (node (lf 1335331) (lf 116561924366530) (lf 901182) (lf 1335331)) (node (lf 1053937981860438178) (lf 53331750412361) (lf 3342673) (lf 1053937981860438178)) (node (lf 29140480991253) (lf 15101239501) (lf 128655746220096) (lf 29140480991253))))) (node (node (node (node (lf 141841429446674) (lf 270246767524872212) (lf 16980287693) (lf 123158724870216)) (node (lf 84122774184073) (lf 139100906021021) (lf 8389500973) (lf 84122774184073)) (node (lf 3422871587) (lf 13490512067) (lf 141304224555201) (lf 3422871587)) (node (lf 7315267629) (lf 12396644407632502292552) (lf 3178861) (lf 7315267629))) (node (node (lf 1679517) (lf 3825541145) (lf 14967070927) (lf 131957099724906)) (node (lf 981886983818403986) (lf 106115691405471) (lf 925807) (lf 981886983818403986)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 3244301) (lf 99517145063587)) (node (lf 3154468903) (lf 6107586627) (lf 131951596797976) (lf 3154468903))) (node (node (lf 84672462880915) (lf 105016045559963) (lf 7248314404) (lf 84672462880915)) (node (lf 1302559) (lf 9445602264933595545760) (lf 62129789829200) (lf 1302559)) (node (lf 26940786663461) (lf 14027432139) (lf 3178785) (lf 26940786663461)) (node (lf 1450033) (lf 122060287819926) (lf 116560312827956) (lf 1450033))) (node (node (lf 99516339658901) (lf 35738221977629) (lf 130857723322538) (lf 99516339658901)) (node (lf 53330676293663) (lf 5704818755) (lf 671794) (lf 53330676293663)) (node (lf 10994520702001000833058) (lf 7449731143) (lf 3277119) (lf 10994520702001000833058)) (node (lf 132504104607913) (lf 14698504347) (lf 109963645616186) (lf 132504104607913)))) (node (node (node (lf 13020446866) (lf 103366241058964) (lf 1135030265628426396) (lf 119860995244116)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 132507057873069) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 1646665) (lf 141303352131776) (lf 11476983971)) (node (lf 11879686315) (lf 123709085573321) (lf 3342701) (lf 11879686315))) (node (node (lf 148439304618014) (lf 106115288604825) (lf 6510329936) (lf 148439304618014)) (node (lf 4093878299) (lf 35738356162593) (lf 909419) (lf 4093878299)) (node (lf 98967322140834) (lf 129207314784459) (lf 3162383) (lf 98967322140834)) (node (lf 7449468967) (lf 46734814781461) (lf 102265856147496) (lf 7449468967))) (node (node (lf 46731190509587) (lf 855787295844155546) (lf 132506789159081) (lf 46731190509587)) (node (lf 6375596059) (lf 4765294659) (lf 141303419363561) (lf 6375596059)) (node (lf 252227970163572744) (lf 14027432133) (lf 3227941) (lf 252227970163572744)) (node (lf 62126769446953) (lf 15101272217) (lf 131953475846196) (lf 62126769446953))) (node (node (lf 954848893111279762) (lf 68723570810925) (lf 1941613) (lf 954848893111279762)) (node (lf 10625612834976808796184) (lf 11953868503918762827842) (lf 1024060) (lf 10625612834976808796184)) (node (lf 102815948431523) (lf 16040730831) (lf 3211591) (lf 102815948431523)) (node (lf 3557187619) (lf 16980386011) (lf 128655343566906) (lf 3557187619)))) (node (node (node (lf 110512261243017) (lf 35737953542169) (lf 6510338079) (lf 138552693194836)) (node (lf 10404368998033204142098) (lf 1564735) (lf 139104396091565) (lf 10404368998033204142098)) (node (lf 2751766563) (lf 128106595147973) (lf 3219847) (lf 2751766563)) (node (lf 11879686309) (lf 132505178579145) (lf 3219847) (lf 11879686309))) (node (node (lf 13825851550) (lf 1531963) (lf 6510215200) (lf 13825851550)) (node (lf 10805813403) (lf 292766964886405152) (lf 132507192090831) (lf 10805813403)) (node (lf 3154452519) (lf 981897982156300482) (lf 3293455) (lf 3154452519)) (node (lf 12819243183) (lf 5704810516) (lf 123156577386536) (lf 12819243183))) (node (node (lf 46732801155093) (lf 35738222026805) (lf 1925227) (lf 46732801155093)) (node (lf 14966595743) (lf 5570617411) (lf 141303419314353) (lf 14966595743)) (node (lf 128105521160357) (lf 1941709) (lf 3309867) (lf 128105521160357)) (node (lf 97318524526761) (lf 1794139) (lf 1638472) (lf 97318524526761))) (node (node (lf 10268893331) (lf 106115557187765) (lf 7315742797) (lf 10268893331)) (node (lf 123708011454621) (lf 117111747322053) (lf 140754468831420) (lf 123708011454621)) (node (lf 129205167055019) (lf 16040845519) (lf 3293515) (lf 129205167055019)) (node (lf 11289668610479358230546) (lf 14698586269) (lf 116561118134336) (lf 11289668610479358230546)))) (node (node (node (lf 630813) (lf 3825639449) (lf 15101321435) (lf 138553095848026)) (node (lf 120409073868947) (lf 4228341807) (lf 1957999) (lf 120409073868947)) (node (lf 3557105701) (lf 8560262142083443769540) (lf 3211529) (lf 3557105701)) (node (lf 8707709976289488486564) (lf 1080987069898670284) (lf 109961363914776) (lf 8707709976289488486564))) (node (node (lf 5570207763) (lf 34638576115739) (lf 9445746397715736690848) (lf 5570207763)) (node (lf 1319069) (lf 141300197728417) (lf 131957436039342) (lf 1319069)) (node (lf 11275657378) (lf 7315497035) (lf 3277077) (lf 11275657378)) (node (lf 12819226791) (lf 118761551593620) (lf 1474612) (lf 12819226791))) (node (node (lf 99516071190675) (lf 68723570860085) (lf 60480320782378) (lf 99516071190675)) (node (lf 12819095703) (lf 111063963566275) (lf 9445818464107209818288) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 3162419) (lf 8560118009301034123400)) (node (lf 132504104607919) (lf 51683154018330) (lf 1917034) (lf 132504104607919))) (node (node (lf 18143619751945) (lf 103916399665325) (lf 7584194605) (lf 18143619751945)) (node (lf 2617548835) (lf 116561924391109) (lf 770110) (lf 2617548835)) (node (lf 1417261) (lf 62128917192783) (lf 3162451) (lf 1417261)) (node (lf 31339638464533) (lf 16980386005) (lf 131954281152576) (lf 31339638464533))))) (node (node (node (node (lf 1335443) (lf 103366442524836) (lf 16980287645) (lf 128656283091016)) (node (lf 119307817394327) (lf 106115557138605) (lf 110016824881924623630434348) (lf 119307817394327)) (node (lf 225203073663139875) (lf 13893181639) (lf 141303419248833) (lf 225203073663139875)) (node (lf 4094009381) (lf 12396716465226540220488) (lf 3195245) (lf 4094009381))) (node (node (lf 1679533) (lf 106115288703145) (lf 14967070879) (lf 138554169589866)) (node (lf 1286173) (lf 105565935485086) (lf 7584210991) (lf 1286173)) (node (lf 99517413499043) (lf 12175256455500821782594) (lf 3260685) (lf 99517413499043)) (node (lf 4228243499) (lf 6107586579) (lf 138548666662936) (lf 4228243499))) (node (node (lf 1220629) (lf 105015911211163) (lf 901190) (lf 1220629)) (node (lf 4228128799) (lf 9445602264933595480224) (lf 62129789829168) (lf 4228128799)) (node (lf 2066251531580122365960) (lf 13758980293) (lf 3211553) (lf 2066251531580122365960)) (node (lf 35737416622121) (lf 14564368585) (lf 119858847760436) (lf 35737416622121))) (node (node (lf 117108525703317) (lf 68723839311925) (lf 1071986469458493610) (lf 117108525703317)) (node (lf 53328528777241) (lf 46734412161093) (lf 2072701) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 3309887) (lf 10994736874783114616866)) (node (lf 864788446912544936) (lf 122060489179290) (lf 116560715481146) (lf 864788446912544936)))) (node (node (node (lf 40134926082057) (lf 846777897163456660) (lf 1826911) (lf 123159530176596)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 139104127639757) (lf 7969822190145161576584)) (node (lf 93469629776035) (lf 43985364631620) (lf 3162371) (lf 93469629776035)) (node (lf 11611234469) (lf 132505178595529) (lf 3285391) (lf 11611234469))) (node (node (lf 1433759) (lf 105565532881064) (lf 6510329888) (lf 1433759)) (node (lf 2214830101) (lf 292768064666533936) (lf 7449960527) (lf 2214830101)) (node (lf 98967590576290) (lf 129206509461699) (lf 3211535) (lf 98967590576290)) (node (lf 7449600047) (lf 5704925252) (lf 105564391079976) (lf 7449600047))) (node (node (lf 46732801122323) (lf 103366643761306) (lf 16108036296) (lf 46732801122323)) (node (lf 6375858207) (lf 5033730115) (lf 132507192074417) (lf 6375858207)) (node (lf 97318121824421) (lf 1712333) (lf 3227943) (lf 97318121824421)) (node (lf 11215908654132681343016) (lf 14564270233) (lf 138550545711156) (lf 11215908654132681343016))) (node (node (lf 954862087519248530) (lf 68723570810909) (lf 7584194667) (lf 954862087519248530)) (node (lf 106113677910169) (lf 112713432342723) (lf 8389492796) (lf 106113677910169)) (node (lf 129204227498147) (lf 13893198023) (lf 3227975) (lf 129204227498147)) (node (lf 3557187603) (lf 15101288605) (lf 131953878499386) (lf 3557187603)))) (node (node (node (lf 11275534473) (lf 4362543157) (lf 6376087631) (lf 123159932829786)) (node (lf 120409073885339) (lf 4362592315) (lf 1135039063399416012) (lf 120409073885339)) (node (lf 3557072931) (lf 128107132035271) (lf 3227907) (lf 3557072931)) (node (lf 12684992677) (lf 132506252353741) (lf 1245208) (lf 12684992677))) (node (node (lf 1204243) (lf 34638710399019) (lf 123710025113761) (lf 1204243)) (node (lf 10537361557) (lf 141300197744825) (lf 132507192090799) (lf 10537361557)) (node (lf 3154436131) (lf 1053955576194228418) (lf 3326223) (lf 3154436131)) (node (lf 11745452199) (lf 14564368581) (lf 128654135607336) (lf 11745452199))) (node (node (lf 46732801187861) (lf 68723839311931) (lf 61030211084363) (lf 46732801187861)) (node (lf 10671579287) (lf 13356277955) (lf 132506789224625) (lf 10671579287)) (node (lf 6789194545579406164104) (lf 1695823) (lf 3178801) (lf 6789194545579406164104)) (node (lf 106114751783085) (lf 52232909905947) (lf 1736788) (lf 106114751783085))) (node (node (lf 10671562903) (lf 106115557187757) (lf 7315742765) (lf 10671562903)) (node (lf 123708011454617) (lf 112163609419970) (lf 7449862207) (lf 123708011454617)) (node (lf 129205167022243) (lf 8781650092566125297862) (lf 3342667) (lf 129205167022243)) (node (lf 1482805) (lf 16980336845) (lf 119859653066816) (lf 1482805)))) (node (node (node (lf 630829) (lf 35737953443865) (lf 123710025195727) (lf 128657893703776)) (node (lf 837756402579759250) (lf 4228341791) (lf 7584211051) (lf 837756402579759250)) (node (lf 3557138469) (lf 7969930299079227113608) (lf 3227913) (lf 3557138469)) (node (lf 3288719399) (lf 6107603027) (lf 116558433779736) (lf 3288719399))) (node (node (lf 10134659219) (lf 279256166205636650) (lf 884804) (lf 10134659219)) (node (lf 12684861589) (lf 106115288670369) (lf 131407344681134) (lf 12684861589)) (node (lf 11678318759) (lf 5436448837) (lf 3227927) (lf 11678318759)) (node (lf 16040452263) (lf 1777815) (lf 102266661453876) (lf 16040452263))) (node (node (lf 117108257235091) (lf 68723570860077) (lf 130307900137643) (lf 117108257235091)) (node (lf 14966579351) (lf 1613893) (lf 9445818464106941382832) (lf 14966579351)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 3195187) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 50033282596890) (lf 1966192) (lf 106114751766697))) (node (node (lf 252219172996694024) (lf 103916399665309) (lf 68727060930637) (lf 252219172996694024)) (node (lf 2885984291) (lf 1630279) (lf 7382745150) (lf 2885984291)) (node (lf 3020251173) (lf 53331750395977) (lf 3277139) (lf 3020251173)) (node (lf 270246767524986916) (lf 15101239453) (lf 138551351017536) (lf 270246767524986916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ae2e982170b79 0xef2316c211040e 0x494105462f80d2 0x18ce16c84628c63) (w 0x14ba31ac52f0059 0x1401685130b2a 0x18e617486048c6f 0xa231dc2750495)) (q (w 0x15e2247c491091e 0x148231ec52d0b26 0x18fe010850f0b26 0x190e02b8641800a) (w 0x12322c33308d1 0x127c224450f8a1e 0x8428a8522893f 0xa2323c52f0a47))) (q (q (w 0x1194235819b0696 0x19261fb80288697 0x18fe002811f0c7d 0x183a325c5130009) (w 0x5a412646398c72 0x193e23984588c9b 0xa2328c46f08b5 0xba42214653850e)) (q (w 0x15be2c8856e8cab 0x13ea2a7c5910a9d 0xa340144657894a 0x196e0f282ca8cb3) (w 0x13f232ec41109f9 0x95c276465f881e 0x198e0f282c88cc3 0x14bc2a0c5950a81)))) (q (q (q (w 0x13ea297c02d012a 0xa9a332c4fd06ce 0x1254014466781c2 0xd761ae84f88cd3) (w 0x111a335c4130866 0x6f401a466d85fe 0x19c625284488cdf 0x19a2339c4a5088d)) (q (w 0x124c27046698926 0x19de20984fe8ceb 0x13a233cc4b109f1 0x2741f3467b88f2) (w 0xb428c85368cfb 0x14de13a82068a33 0xd7232dc2270cb5 0x11e4275435d86b6))) (q (q (w 0x14cc2c785648cff 0x13e22b2c02d0542 0x4ec0ad4681893a 0x1a160f282c28d07) (w 0x822343c0bd0cd1 0xf4c21e46898516 0x8b407b808e8d17 0x19261fc86488d1b)) (q (w 0x34e06980dd058d 0x1a3e27a828d0c91 0x1a4634784950c91 0x126a349c35305f5) (w 0x126e1aa80290806 0x19a232cc28f0cb1 0x196234ac4f5080e 0x1a562818695080a))))) (q (q (q (q (w 0x1a5e16c834705f5 0x80234cc2e9087d 0x99c276469b80aa 0x1a7623984e884cf) (w 0x7bc287c5110a1d 0x1a7e02a83b08a23 0x1a62290c5210041 0x9540ff46a188de)) (q (w 0x802351c21703d6 0xcf4193405180a2 0x131219ec45d08b6 0x191c01646a58706) (w 0x1454172864a8c8f 0x144e2ca85128a2b 0x10fa325c46f087d 0x1aa623a86a785d6))) (q (q (w 0x1aae1d083a30c81 0x832356c1f309c9 0x12b422446af80d2 0x1ace25684468d63) (w 0x13e235ac2970cb9 0x11cc22046b78942 0x1aee14a84fc8d73 0xeba35ec49d088d)) (q (w 0x3ac21746bf85d2 0x1b0e08e82028d83 0x13b2362c11d0885 0x4740ff46c784a6) (w 0x1b2e1c1842c8d93 0x10fa366c4a509f1 0x47422046cf88da 0x1b4e16f83bc8da3)))) (q (q (q (w 0x8be11780690465 0x1b4a36ac0630419 0xbfc35e46d3808e 0x1b5e23684f48d7b) (w 0x13a236cc25d09d9 0x11b426e46db88da 0x110a36ec4e9093a 0x12b427c46df8222)) (q (w 0x14c6298802c8dc3 0x13ea371c46f0881 0xe7c35f46e5852e 0x1ba624e84fa8dcf) (w 0xc3a375c29509f5 0x8b416046ed85d2 0x1bc6058842e8ddf 0x7fa379c47d0881))) (q (q (w 0xb6419b46f583d6 0x14b62c9852c866f 0x174237bc1eb09c9 0x2fc03646f983d6) (w 0xa237dc20b040e 0xa2200c4010806 0x13b237ec407080a 0xa5c2e946f18de2)) (q (w 0x155a380c4fb0dff 0x73e0e7802d0a5a 0x125e24b80270931 0x94412480b90695) (w 0xd2e19782dc8173 0x3e224cc1610ca1 0x185205ac0d1016a 0x5dc12440d18cf6)))))) (q (q (q (q (q (w 0x1c1620884f88e07 0x18f61c3863d0059 0x4ba383c18f0491 0x16542b547098216) (w 0x1c2e0ba82488ad7 0x1216ac2d50605 0xd4426f45138a26 0x160c294435189b6)) (q (w 0x9bc27644df8042 0x14a620a84fc84df 0xb2386c19302f5 0x5c4124452d8a5a) (w 0x1c4624784f48e1f 0x1c4e245848d0051 0x70a343c68709e9 0x54048471582d2))) (q (q (w 0x1bae25286ea8e2f 0x73a38cc17108d1 0xdb4270471b882a 0x3cc165471d89b6) (w 0x1c8624484f48e3f 0x11a2391c38b063d 0x128427d47258662 0x23e00a808e8e4f)) (q (w 0x85607582150561 0x1c2219bc347066d 0x140c3484709831e 0x1628b80048d23) (w 0x8228bc5270041 0x14ac01045258a4a 0x149e299802c8043 0x7d2016c5350059)))) (q (q (q (w 0x157c0fa452b8aba 0x14ce2be83a883eb 0x14aa1d4c57f0751 0x164c299452b8b26) (w 0x14d62ca85388a67 0x15ca29cc5950aa5 0x16542c345538b2a 0x7d62ca81f48abb)) (q (w 0x14ea28fc5910a3d 0x164429f453b8b22 0x15362c8854c8a7f 0x145a002c5910009) (w 0x163c29345178b1e 0x157e2c185748a4f 0x82016c5830059 0x46c22040218ad2))) (q (q (w 0x3ac10f82b48ad3 0x118c0c9846a843f 0x7ac10986c8856b 0x8240cb812a88d7) (w 0x63423245738416 0x15d606083bc831b 0x15f626684d108c5 0x15fe23c84730c49)) (q (w 0x17722c1c473087d 0x13f22c3c5df0d6e 0x118a2c7c5d10dfe 0x1c4c23245918e26) (w 0x3c0a6459382ee 0x11cc2ee4595844a 0x16ac112859688e7 0x1ac14482088d93))))) (q (q (q (q (w 0xe041be864680d7 0x2e60bb80b88e53 0x1cae1b583730649 0x16f2235c25508d5) (w 0x1702396c5ab0436 0x16a2397c5af0436 0x1cbe3978221042e 0x152407680a907b5)) (q (w 0x10b4217835d0a4e 0x15140764731873e 0x1cd617583ae8e67 0x1cde247865909e9) (w 0x168c39cc407080a 0xa7c14e86468e77 0x11d423b825b0e7b 0x1cfe27e84f9095e))) (q (q (w 0x13223a0c7390c0d 0x4640ff41cd839a 0x1d042f9411984b2 0x1d0e1bf842c8e83) (w 0x18de09a81330c6d 0x13923a2c0ed0869 0x1b4c10143a5874a 0x8e41ee46d38886)) (q (w 0x47422081ff08ae 0xea211cc21b03d6 0x110c101803d05c2 0x180c08e852709ca) (w 0xa7c14e84af0472 0x7ac1d584fd09f2 0x47436942398436 0x8e41e3821b03d6)))) (q (q (q (w 0x96c29985208473 0xf423a847705a2 0x110422181ff0406 0x8e4208811d09ca) (w 0xf60f583ab0436 0x86c220873f0de9 0x58c0834239823a 0xe941d38005022e)) (q (w 0x16aa083c1eb09ca 0xa5c27e403d807a 0x104439c85af074b 0xf42dd85b30b6e) (w 0xb7c36b8444874f 0xf761018047077a 0x115e27a8407091d 0x14fc03844af8bf6))) (q (q (w 0x38c335807f0a62 0x165402481c5058e 0x1d04257873b001e 0x80c1ee83c9078e) (w 0x47410d81ff04a6 0xb1c071842e80e3 0x169c3058595038a 0x7fc12983c9078e)) (q (w 0x17fc369821b03d6 0xa5414f829d00e2 0x86c0f5846b09fa 0x1ce42fb4071823a) (w 0x1c4208861d0c32 0xf601e83a708d6 0x170435b86950b99 0x1702038c411074a))))))) (q (q (q (q (q (q (w 0x1c42e58739074a 0xf42e785c70822 0x41c0cf852c807b 0x181429285210b2a) (w 0xf241e384750b42 0x1b4c22084170832 0x96439c861f0472 0x11ac37a85f904b6)) (q (w 0x172408e81eb0436 0xf431185b50c2e 0x1c61cf84e4807b 0x1fe0f585b10b66) (w 0x41e1d083a30a1d 0x19ca0e2c39f0d3d 0x11b4220423985fe 0x1bd412984f5074f))) (q (q (w 0x1fc30a821b023a 0x12be0e2873087bb 0x80c1d6c3ad0885 0x7ac08e85338dee) (w 0xf742cac21b0a7f 0x7ac08c407f80fe 0x1fa1eec21b0233 0x1294310407f807a)) (q (w 0x13f411e84e48c07 0x171c1cf841107b6 0xf403f85c50b92 0xfdc1fc8736807b) (w 0x184c35b861100ff 0x8f623585f50d22 0x71c02d853b0a61 0x85415880390152)))) (q (q (q (w 0x16e1008241055e 0x1bd2054c1a90a5d 0x47422241a9823a 0xa5c12a805a838f) (w 0x11b4368405b83d6 0x16c2fa828d09ea 0x8f420a84130c92 0x116a02dc5b10436)) (q (w 0xe04262421588ea 0xfcc02d423d88f6 0x1116007831280b7 0x16e01e805b0bc1) (w 0x96c297c0570401 0x1fc2db453b83d6 0x1fe34885b90942 0x17f22e3c16f08c9))) (q (q (w 0x2a230bc5fb0942 0x804120823f009e 0x13f420a84130a76 0x16bc14b825509f6) (w 0x10b230cc1eb07aa 0x1514296866b86ba 0xe8417183ae8da7 0xe8c02783b085c7)) (q (w 0x186629f86188daf 0x148417186d70009 0xa74398c52d0a62 0x13e427d84150826) (w 0x47c08b807f0a76 0x52203fc1eb0a66 0x51a0d6c1a3035a 0xe04081801303a6))))) (q (q (q (q (w 0x25421a824306fe 0x155c290854101da 0x14b431a851b0a8a 0x105420981ad0e62) (w 0x46429d84fb09fa 0x7ac1018055009e 0x1b4c076842e828f 0x186429f807e8a67)) (q (w 0x16e02d803d0e5a 0x86402a81eb0405 0xe8c289407f823a 0x16c2f0453f8742) (w 0x4741d3868e80b7 0x1866256861e874f 0x16d41d3846b0bf1 0xf601e805b0c46))) (q (q (w 0x139422181f10a29 0x1484171851280b7 0xec2171c0530096 0x14b431a82e30a7e) (w 0x1484026851285c7 0xec41d782eb05ca 0x13629686350a7e 0xe9e2e584a10b99)) (q (w 0x10b228ac4a50b99 0xf42de468f8e52 0x19ae209866a807b 0x6a2369c1170a7d) (w 0x1b6401e47378436 0xd7407684328e77 0x2522a3c5470c6a 0x104c2a3473f8a86)))) (q (q (q (w 0xa7c08c85230c6a 0x10ca08cc297053a 0x1294309454786f6 0x14b405787328e83) (w 0x148a399c66b085e 0x1d1e14e86350906 0x120c29184b30c69 0x1d2e24284ea8e93)) (q (w 0x10543a3474d84be 0x1d2427d47478826 0x13a412f82610e8e 0x1d1e209841509da) (w 0x19ac12f83410c8d 0xa7c27684e9085a 0x1bc43a4c4fd053a 0xf42e487470e9f))) (q (q (w 0x12142b4403d8e76 0xa7c14e86348e77 0x1d4610d853a8e8f 0x51e10d811d028d) (w 0xa7414f87510a65 0xb8a299c4fd052e 0x7ac1ee82030226 0x142171c0550432)) (q (w 0xb8a028c1eb04b6 0x44c10142e38cd6 0xa7414f82e28227 0x14434742e389fa) (w 0x17d41ee85030c26 0xa7c10c82e30c2a 0x86627e8297053a 0x177c2a283810e89)))))) (q (q (q (q (q (w 0x1784281852d0232 0x105414e82970dfe 0x51a08cc21b0826 0x1d4408c814788d6) (w 0x175a08cc5d707aa 0x4662d5811900fe 0x8662eb82190a65 0x46601e81190b56)) (q (w 0xb8e07687290865 0x3b430d87290869 0x149c2fb85490a06 0x1d440a3829d052e) (w 0x1874306807f07ba 0x104420a84130b66 0x1ccc12d820080ff 0x152414b81eb05c6))) (q (q (w 0xa7c27c84a90a4e 0x51e1ee84fd053a 0x8642d984af0b61 0x13f414f829d052e) (w 0x1fe01e811900fe 0x46629385810835 0x8fc02780cd0151 0x2a60f582010482)) (q (w 0x178203fc07f0bb5 0x1fc20885d907e6 0x174c28185de80ff 0x1a3a10cc4fd052e) (w 0x51a171c29d053e 0xb8c27e41478436 0x86410d805107ba 0x3b4293854885c7)))) (q (q (q (w 0xf403f821881db 0x1fc01e82e3028e 0x1b642ed85e10b56 0xb5c18a82f6807b) (w 0x51e23785fa80ff 0x10ba10cc25d0cfd 0x9540d442e381d2 0x12be1cf83ae88d7)) (q (w 0xbda299c25d0e6d 0x11221a3c2d9068e 0xf42de45458266 0x97c24084ea807b) (w 0x120613084ec84bf 0x1204290847f09d1 0x12ac27d425f84be 0x152628285e088ff))) (q (q (w 0x11ae10d846b0bf9 0x11ae23586ff0cad 0xeba2a4c03d0a92 0x106c1cf852305ce) (w 0xb9e29386350b02 0x71e175847b038d 0x74a20dc0210af5 0x4c0a6814b033e)) (q (w 0x13c02d851d0ab2 0x4741018055075a 0x7ac1ee83fd0c26 0x18a410d82ab061a) (w 0x1c443718610809f 0x6a412983fd0806 0x100202dc21b023a 0x6a6388814b851a))))) (q (q (q (q (w 0x74e10183ad09c9 0xf402d83ad823a 0x13c2f0821b03d6 0x13e2358549007a) (w 0x4741fe86550c25 0x1cf202dc6290c12 0x86c2eb853b038e 0x12a42c3873907ba)) (q (w 0x11fa0e3c4fd09f2 0xeb43004559853a 0xd8c37643ad83d6 0x10ac29d82e706ba) (w 0xa7c2eb83dd0436 0xff41d684a509f6 0x1312173c21b0ab2 0xb9c0e343ad88de))) (q (q (w 0xf402d85e1007a 0x13e235804f0a92 0xe1202dc4030351 0x13c2d541a98af2) (w 0x71e08e86e2809f 0x13a173c4ad09f5 0x8642dc43dd8a66 0x3fc0bf81668433)) (q (w 0xf7410c446b847e 0x78c26e404f809e 0x175c1fe85e08433 0xe7c1ed43dd807a) (w 0xf762ca83dc8a93 0x19e22c0c41709f1 0x14cc1ee4417882e 0xd8c067863487bb)))) (q (q (q (w 0x1e606b80788a67 0x14ca2cac2290a6d 0x7b427245f78a46 0x9b6136874a8c1b) (w 0x1c3231fc1170c7d 0x1a3e125824f0372 0x1bb60d2810302c9 0x1ca6125819104a1)) (q (w 0xeca399c0bb049d 0xa4c014473780aa 0x1a410442938522 0x1d2e08f84408e8b) (w 0x13be242826909dd 0x1d4617582e50c81 0x152e083854b0241 0x36e07080db0499))) (q (q (w 0x13e23a9c17508c9 0xaba3aac4a90826 0x19da3abc2b30162 0xe7c1d846778952) (w 0x1a6e10e869a8eb3 0x92214fc29f0a51 0x158c138452984ea 0xb3c193475b8a2e)) (q (w 0x1d7e24184e88ebb 0x158a342c5030d09 0xe404945638a2e 0x1d8e29f86348ec3) (w 0x14ba3b2c5130a65 0xd8c223452f84ca 0x1da61e483bc8ecf 0x1dae13280e90561)))))))) (q (q (q (q (q (q (q (w 0xeba3b6c181055d 0xa04106476f85ca 0x10d41ad83868ee3 0xd661ac83888ee7) (w 0xe260d5819f055d 0x13f23bac1ef09c9 0x118a3bbc0c70192 0x191a3bcc331096a)) (q (w 0xc04188477b8536 0x1dfe20c84fc8efb 0x1df23c0c26b09d9 0x47c102477d801e) (w 0xd64188426384c6 0x80a188c00f088a 0x19021acc11703da 0x190608d8445822a))) (q (q (w 0x112202dc50500b5 0x148a0d6c135035a 0x18dc31a8149030a 0x11042b484448293) (w 0x11140d68148888b 0xb9431f41498c82 0x2f407c444585d6 0x3e624a84f4817b)) (q (w 0xc7a31fc18f02f1 0x30420483bb0772 0x10260e586468773 0x18d2320c31b05f1) (w 0x13ec33287770346 0x140c0f284e08f07 0xdec05886468f0b 0xdee3a1842d085e)))) (q (q (q (w 0x1004334828309e9 0x6bc31e47878806 0x13f4335842d0196 0xebc17582e90a92) (w 0xa2065c4110e0a 0xa21aac3550186 0x92c12880c30322 0x6860d0847e84a3)) (q (w 0x9fe13e827f0051 0x116223fc17708d1 0xa04124463d88de 0x1e2e0f284da8f13) (w 0x1e3601685510271 0xe1a089c1ed0225 0x274127441b8836 0x1e460c282ae8f1f))) (q (q (w 0x1e4e1ad83670989 0x1e5614c84b309f5 0x10223c1c7830561 0x11f429044098392) (w 0x1e6614d84fc8f2f 0x104c2a3479b882a 0x60e0c181d08a8f 0x1d123cec3410869)) (q (w 0x12a426247458452 0x6ac224479f86fa 0x11023d0c4b309f6 0x1c03747a381fa) (w 0xed4023820e8f4b 0x19b418f47a78222 0x9ce2b182728cdb 0xed22b1c10b0255))))) (q (q (q (q (w 0x10c03c47a9808e 0x18fe085863e80f3 0xf72027c1f7009d 0xcc25d43dd8286) (w 0x2dc01444b98972 0x1eae23b874a8977 0x5721eec1f707b9 0xd3417d47ad802a)) (q (w 0x10323d7c323064a 0x1a5c1f380bb06a6 0xda41a2839c8f63 0xe8408b86428f67) (w 0x10e021809e8c87 0x16b23dac0230819 0xdcc33747b7823a 0x3d438984dc86e7))) (q (q (w 0x3c401a40f5886e 0x1ee606e8044886f 0x11223ddc1e30595 0x5840ce47bd8262) (w 0xf6406687608f7f 0x3dc21e476187be 0x1eb622687ac8f83 0x93a3e1c4ad0b95)) (q (w 0xa5432f47c5812e 0x10e06b80428f8f 0x1c141cf84a50195 0xdbc16d83348197) (w 0xdbe149871081af 0x5e23e4c3f707f2 0x5e623484630376 0x1f2e1fd83ff0051)))) (q (q (q (w 0x8323e6c48f08c9 0x65c09747cf8332 0xfd41f88028825f 0x1f4e24484668fa3) (w 0x47c220818b03fd 0x1f560c5875a83ff 0x1f5e25a84b70069 0x364141816d0491)) (q (w 0x1db23ecc0a10052 0x62c3c8476d830e 0x1e1e28087868f23 0x8be103822f0419) (w 0xa23edc2830df9 0xa23eec2850506 0x2823efc27904ee 0xd23f0c24f01b2))) (q (q (w 0x12a42c0417382e6 0x160609282068953 0xa4a1ffc3ff0e25 0x1f9627a87e3880a) (w 0x1f9e2cb82230ba5 0x194a387c2830e1d 0x13440ce42898512 0xc1c1e244d189aa)) (q (w 0x6560ca81e889ab 0x1bec03680230255 0x194e199817883d3 0x13722a6c54d0a49) (w 0x76c0ab46fb836a 0x1fae03487688fd3 0x1a2a107c129041d 0xd4c144468b8732)))))) (q (q (q (q (q (w 0x1fbe1a282dc8fdb 0x3e2190c2ef0642 0x190c1d740f98522 0xa4632a86d7076a) (w 0x1f12321c5070f81 0x1194245871304fe 0x1f1619685908f83 0xa1401447f18052)) (q (w 0x18a43258626850b 0x834115806c8c53 0x1b142e747f3840e 0x142c26e46c58b76) (w 0x99c2e541e783ce 0x1fde2c187f58bf6 0x160c2e5811d0b6d 0x15fc21f45838886))) (q (q (w 0xf42f8457f8c52 0x1fe633d85ee8c53 0x11923fdc50709b9 0x16623fec1c10372) (w 0xbe22ccc5e70d36 0xbf217cc31505ae 0x137218ac319069a 0x4b40ce47ff8a06)) (q (w 0xc641a6839a825b 0x200e11582089003 0x16fa402c4ad0c4d 0xb9c2fd47b78f6e) (w 0x2026144820c900f 0x118a405c2890da9 0x9fc106480d8382 0x2ec06c809e901f)))) (q (q (q (w 0x1a4c004809f87ce 0x2ee14a865f0d2e 0xc406c833707cd 0xf1402183e69023) (w 0x204e01982a88087 0x10c1e2833701ba 0xd4c03f83f5076e 0xa2410440bb8176)) (q (w 0x1bee0e086fa866f 0x10a05dc7c70175 0xbf41a383f5076e 0x1ff4154481586a6) (w 0x205418d83c501ba 0x205605d835300fe 0x3841f0880d0551 0x170205dc0bb102a))) (q (q (w 0xd212ec25d04ae 0xd2392c16f0e4a 0xc4409480d86ea 0x304061820c9027) (w 0x205e1f78028902b 0x27e0048333013d 0x12f2320c3b70c81 0xdd61f0846306ea)) (q (w 0x119423483310979 0xf1240cc7fd02e2 0x1bec15380dd01c2 0xfcc1f486410a16) (w 0xbdc18c807f0d26 0x1e41e2481b86a6 0x1d140c7824f07c6 0x20763e88277101e))))) (q (q (q (q (w 0x160c0b887250259 0x9dc0f1881d0d8a 0x1fc40d82a3054a 0x190405d835305be) (w 0x1a4c1f987d10776 0xcc40086fa825b 0x4b609684508b07 0xbda392c0e11021)) (q (w 0x20642bf4801889a 0x2ec16f83f30fa2 0x1a4c1a9812d1002 0x20461bb8034825b) (w 0x13440ce86fb099e 0x91c12280290dbe 0x1ec41f383ef0136 0xb5c18a82df0f8e))) (q (q (w 0xd4c05d812d05b2 0x133e36f819c848b 0xa0c15381b9036a 0x192416f87250d22) (w 0x192438c82450176 0x4b416c80bb048a 0x142c2c182a6848b 0x9141f483f30e4a)) (q (w 0xf9c12384ce89a3 0x1f4413b82950cbe 0xb7c22981e109a2 0xbc43e882d90176) (w 0x1f4438c812d048a 0x4b416c80bb048a 0x133e16f857e848b 0x143427a44d1848a)))) (q (q (q (w 0x160e324828307da 0xa8c01a842506ed 0x1c9426884b90b06 0x4b416b82d90176) (w 0x203216bc315048a 0x18cc12383e701c2 0x91e16c84690ffa 0x91416b83f30afd)) (q (w 0x2ec096824705be 0x6e40da819c8177 0x91620f8376825b 0x91e25284ad0c49) (w 0x1a4a16bc3e90d25 0x4742e7441f87e6 0x17b414b85fa89a3 0x17c414b85fe8b07))) (q (q (w 0x197e239843e8c67 0x107c36fc2df0bc2 0x1be637c85bc8e4b 0x5e23dbc7b70885) (w 0xf43db4179800e 0x6360c684dc8f6f 0x6323e3c50b0fae 0x5bc234418d8a16)) (q (w 0xf9c06f8044901b 0x266406800d0132 0x37e093813f021d 0x1142b980730465) (w 0x11843db80df001a 0xbc0c6809907ca 0xbdc40083190f8e 0x1a4c1dd87d105ae))))))) (q (q (q (q (q (q (w 0x1ce39282df06a6 0x202204cc17308c9 0x1f441dd8465031e 0x2f206fc3530d26) (w 0x133416382c30452 0xb5c39280bb01be 0xa2434987d103c6 0x63c23240df86a6)) (q (w 0x1edc2e3800d1016 0x34c06a83c4827f 0x37c09f84cd058e 0x20040f187b70512) (w 0x1a4c3e882d700fe 0xb7c03983530c82 0x1ce20f87250176 0x19ec2fe40d588a2))) (q (q (w 0x19ec2ef40df8bfe 0x5ce0948206827f 0x17320c6c073099d 0x10fa17bc5ef0db2) (w 0x17c217bc2f708f2 0x119424e84ed0e02 0x83440482530322 0xbdc2f041918252)) (q (w 0xb7c1dd87d10322 0x35422787b105ea 0x11a206ac073031a 0x1a4c3e883e102d6) (w 0x177a0c8c425006a 0x64406a42f7894a 0xbc1ba4191831a 0x63403980d50322)))) (q (q (q (w 0x35610e859680e7 0x63623181bb08d1 0x161a039c2d700e5 0x8cc2b94191881e) (w 0x8ce01f800c8377 0x482039c41f00e5 0x16642df41218a9a 0xb1c11680b485af)) (q (w 0x127c30f40b58586 0x13240c284c48633 0x64118815686eb 0x107e25285fc8463) (w 0x75e0b581d70339 0x173217bc2f709f1 0x160a027c5ef009e 0x17ca230c4fd095a))) (q (q (w 0x13e224fc5e5052e 0x178a2a6c3a5083e 0x13b412e85bf04ce 0x118c0c684bc84bb) (w 0x16663d086468b07 0x203a320c2750e89 0x1f44383c27f0e0e 0x2ec34983530776)) (q (w 0x13442dd472580e6 0x5460a881c289a3 0x1b120e1c1c70b55 0x12b42ee41c78cbe) (w 0x5a40a8819c8cbf 0x171408e85b082a3 0x118623084f88d8b 0xb1a3dbc65f09f1))))) (q (q (q (q (w 0x109c01a47c783ba 0xf840c68809884a 0xdea36fc6df1017 0xa0c32640c7818e) (w 0x1a44207846086f7 0x1b7c324880906f6 0x64440580bb07c6 0x1f7c12641919016)) (q (w 0x11a41f28728849b 0xdee3e881710fa2 0x9441f28719038d 0xb7c03987251002) (w 0xd4c1f987d10176 0x5a60b4881084a3 0x2d412484d3099a 0x17821f1c1e10fbe))) (q (q (w 0x4a440744618fee 0x114c04d83e308c2 0xbc41f380430e32 0xb7c03f825105b2) (w 0xedc0c883530176 0xfcc3e883bb07ea 0xdec2bf425187d2 0x94422782f100e6)) (q (w 0x1ce1f980bb05be 0x76626b81d91021 0xd2122c3910489 0x26c0ec82450e2a) (w 0x1c1c0e341d987ce 0x764266868b0106 0x1e4005844d027a 0xb7c1e2857f07ce)))) (q (q (q (w 0xbf418d807f0176 0x1ec41f780290e32 0x1cc34b82fb0322 0xc6c03f804306a6) (w 0x1ec41f7869705fa 0x1e61a980730322 0x13d426681690491 0xa0c18a807f0176)) (q (w 0x1e41f3809b0c92 0x1cc34b83530322 0xd40ea8150827b 0x4f422884b906ee) (w 0x2ec14187190136 0xf9c324831500fe 0x1a5c1a9819100f2 0xc6c03f804300e6))) (q (q (w 0x64403c83f905fa 0x10e039869706a6 0x1ce01a809b07cd 0x1f0c17382670c4d) (w 0x1ed203cc80709f6 0x1ca43e8407f804e 0x4f615187c68177 0x13b4217817d018d)) (q (w 0xf3432140c78fa2 0x5a61f5881682a3 0x1d4a0c8c7fd0e15 0xd2420641c7896e) (w 0xf9c3e881690186 0x75604e87290496 0x13ea0ecc30505b9 0xf443174245848e)))))) (q (q (q (q (q (w 0xbee38085d084a3 0xbf62f386e50be9 0x1fd218dc3050019 0xc9c22e43778d3a) (w 0x14e42a982cd0dda 0xdee299844308ea 0xa643d586d106c6 0x1ac435984d1046a)) (q (w 0x16ec37088050b9e 0xddc31386330bfe 0x13203cc3d500f2 0x151427d8363019e) (w 0x5a21bbc4f9088e 0x141c1cc83b78432 0xf3424e8376879b 0x33c1ee856486ef))) (q (q (w 0xbb21f1c2e706c6 0x14cc16683ef8ad6 0x118627c844709f6 0x1aca23ac69d0bb9) (w 0x13e4224813507c6 0x189c2dd88050b9e 0x1e603c82ab08ea 0xf74368811d06f5)) (q (w 0xdee3d581ab06c6 0x154402b83590271 0x14b401686a90a42 0xd8c3d5837b0b62) (w 0x1bb21bdc1ab019e 0xc9c22c845d08ee 0x13940fac1f50002 0x1aa429c85530a7e)))) (q (q (q (w 0x17142998545052e 0xf541bd85a90b82 0x13e435983630e5e 0x1ac417381ab095a) (w 0xa82193c07907e6 0x17dc016853b0ace 0x1aa417380cf0356 0x1acc1b186b10f56)) (q (w 0x1e4348832686f7 0x18dc29f8774864f 0x13ec1b180cf0a66 0x1514223844909f2) (w 0x86c22182e5035a 0x99415843dd823a 0x162c29684df0eee 0xf8e3c884870b0a))) (q (q (w 0x6c0ff81ef0291 0x86c2968585090e 0x116414d83e288b3 0xd0c0d683dd0962) (w 0x86c22182e50da2 0x144410141ad823a 0x162c26f80570226 0x44e10d84870b0a)) (q (w 0xb94089817d0c91 0x110c1f983430c22 0x172c2db86d1023a 0x130403c84e7064e) (w 0x44e07b868a80f3 0x14e40fa43278a0e 0xb4c22e41f58aa6 0xf8e0f9823b0c6e))))) (q (q (q (q (w 0x85216ac36305a9 0x7d60fa801f02ca 0xa8416a83e309c9 0xb429885670ade) (w 0x8560678363026a 0x1b9416a81f509c9 0x14c410a85390ade 0x4cc09a84ad0a66)) (q (w 0x1acc17380cf06c6 0x7dc1ea844909f2 0x16ea0fac30d095a 0x41427242158d3a) (w 0x15442b7813905aa 0xa64067802d0a62 0x112435982e706c6 0x1a442d783e3895a))) (q (q (w 0x12b40fa84f9042a 0x1e603c8453061a 0x10fa0fac3610eb9 0x112a10ac2eb0906) (w 0x116600181330606 0xdda23bc4150099 0x4a1bbc73b0db6 0x62c28f814d043e)) (q (w 0x14c42b4811b030a 0x13dc14c854508ee 0x87e11084150826 0x177225cc7910ad1) (w 0x1e043bd407980f2 0x1d243ea84ec899b 0x158a268c4e90de2 0x3a421844d3831e)))) (q (q (q (w 0x10a218c523070e 0x10ca26bc2df0d9e 0x15ec31a83870eee 0x154601085230a23) (w 0xf361e6848d02d1 0xeda2b1c56f08b1 0x127413385f50a0e 0x1d7c221846d08c2)) (q (w 0xc342e286c50da2 0x4621dbc7a10732 0x13dc067844706c6 0x99c2de457b8f42) (w 0xdde3d083770ba6 0x116408387750009 0x148429282e50ada 0x47413784430a46))) (q (q (w 0xeda2bfc2150e76 0xf342ff437786ee 0x18541ee81ad093a 0x115426083770b9e) (w 0x14ac01d83b086ef 0x15b422c810709ca 0xac4291852104ae 0x95e39d830d0f02)) (q (w 0xa21dbc3cd0ba5 0x95c1db43dd82e2 0x95c11085d284af 0x127408c8777079a) (w 0xf542bd84fb0cca 0x175c3af87a10856 0x4ac25d820c84af 0x924381824b02e2))))))))) (q (q (q (q (q (q (q (q (w 0x116614a863304fe 0x12ee09a84b30891 0xddc0fb82570bc1 0x148a12bc45300f2) (w 0x104c20a86350f02 0x11dc2b1853086ef 0x176c25d8413082a 0x158e39d852b861a)) (q (w 0xe1c27680b10869 0x18d429685230af2 0x183c2c2c413082a 0x1d7c25d830d0ac6) (w 0x158e26085e10e76 0x2c42c5c3870869 0x158c229462f8af2 0x192212bc5ab04ae))) (q (q (w 0xa5414b85eb0e1e 0x18de34885f88ac7 0x158a295c3ed0a55 0x87e2b48791043e) (w 0x146c009804b0761 0x10540a4852d0746 0xb9410f86370826 0x46c0c28443029a)) (q (w 0x14ac00d801f0ad2 0x46e25d83ed061a 0x112c27b81450565 0x3a417682cd088e) (w 0x121c291843f0882 0x104c31a855d0ad6 0x10fa0a4c4150976 0x3ac3ce8435067e)))) (q (q (q (w 0x61634885f481d7 0x174a08dc11b0bad 0x46e08d82210d22 0x148c2ab81d10ead) (w 0x13ec25986350a5a 0x1db43c8844083a3 0x95c08d85aa843f 0x133208dc07908a6)) (q (w 0x6b42e742578ebe 0x13f412b81ad88b2 0xaac25d84550cf2 0x13361f584c108b3) (w 0x133439d81ad0971 0xaac1f584550982 0x274322800c899b 0xa42e3872902e2))) (q (q (w 0x18d429180a70e26 0x13f424e82950536 0x1d7c39d84f90cf2 0xfac26686150bce) (w 0xf72266c3a50976 0x92c295c249012e 0x1704326c27f0c87 0xfac186857f0b1e)) (q (w 0x17fc27e82950cf2 0x1a2e27c849d079a 0x17d41e6c6810799 0x114c08d84cd0d16) (w 0x1cec0d644cd80f2 0xaac22a84fd08b2 0xa8c07a82c6835b 0x18ea07ac4b703ba))))) (q (q (q (q (w 0xeda22cc2890a56 0x133411084f9093a 0xede08d807908a6 0x79c26e81b108cd) (w 0x9c245832d072a 0x130427c81ad093a 0x10c20d6c2ab0a16 0xa6c31a852d0af2)) (q (w 0x13bc3af867909fa 0x12ec0d686150c1e 0x1e4229830d0982 0x13420d6c3b70236) (w 0x17fc2fc875f0afe 0x1cf20d8c4f90962 0x10c62f581e78902 0x15fc26885c908b2))) (q (q (w 0x13f414a875f0e76 0x13e425880790bc2 0x46c1db81ad0362 0x1f120d6c453061a) (w 0x127403c81ad004a 0x1c2a0d6c11b09f2 0x1cf427e41b18fbe 0x19e42a844598cf2)) (q (w 0x1d7c378873b0976 0x13040d686150c1e 0xedc08d8453061a 0x13bc12b84fc835b) (w 0xede27c84b10966 0xede1db83cd0b5d 0x1e8433c84850aa1 0x16d4378875f09d2)))) (q (q (q (w 0x13040d685bb076e 0x46c03c8453061a 0x13408a814c835b 0x1b040be82ad0026) (w 0x146c1108649085e 0x1c3c14240138a5a 0x4c2b1404d8c86 0x13f433c830d0536)) (q (w 0xbac1a0843e8027 0x1ddc2968579070e 0x18dc0a6c42f085a 0x4a142c6790982) (w 0xa12009c4f90966 0xc3400984f90966 0x13f414a804c8027 0x93a026c3a50bce))) (q (q (w 0x1340c2428587ca 0x4e1f683f70026 0x13e433c84b30299 0xfb400985b10b6a) (w 0x114c0d6830d0982 0x119a009c11b00f2 0x1363e88171050a 0x12743e8817108c9)) (q (w 0x46e03c801309f6 0xddc221811d0b91 0x178439d875f08c2 0xa5427b864304fe) (w 0xfa41d5830d0236 0x12ec22980790026 0x19841bb85ea8237 0x3ac0a441858ebe)))))) (q (q (q (q (q (w 0x12ec0c286230b4e 0x115418682510442 0x99c2df41498756 0x12e40a4803d0c52) (w 0xa5c2e841498442 0xfa4260811b0292 0x10c22980790026 0x1cec3af85848237)) (q (w 0x130408d85ff0bf2 0x114c00983e9061a 0x1f7c026411b8976 0x14b43178522809b) (w 0x13b42ed84150c6a 0x1784332830d0ebe 0x52625d87d102fa 0xb42b381e70541))) (q (q (w 0x1cec3af8363019e 0x52427b84470bc2 0x130425d811b0556 0x46e229801307d2) (w 0x1d7c27787a106ed 0x13ea0c2c5af0293 0x8d4026849d0542 0x5f4014404d8556)) (q (w 0x16b424085230aea 0x18d40168567009a 0x1054209875f0f42 0x16ec2da8185078e) (w 0x1e400983e90236 0x1f42026c04308a6 0x1e4009804d091a 0x1542026c01307e2)))) (q (q (q (w 0x1cec3af86790de2 0xc3425d85e10bb6 0x46e3ef864280f3 0x4c02683e900f1) (w 0x1f4203cc4c108a6 0x1e8433c855102fa 0x16d418686f10ebe 0x1341f480790b76)) (q (w 0xfcc26084530026 0xccc0ec40138026 0x148c2598510809b 0x1e633c84f90042) (w 0x7840b881290339 0x6b60b4818584fa 0x6743c781230019 0xc4a128c6c70443))) (q (q (w 0x1484142c0110682 0x10fc297869b0a36 0xebc12984e3020e 0xba41108217022e) (w 0x18542ff85cf0caa 0x9440be81430c16 0x8863ef822084a3 0x9460b8864504a1)) (q (w 0x171c087849d0f79 0x884128410f8246 0xfac0b881e10c8a 0x4c22681ad02d2) (w 0x8861968468835b 0x946196867d0019 0x1ca012c0250fe1 0x1ce1998779038e))))) (q (q (q (q (w 0x30e04b80c3049d 0x30e06182210819 0x8860ea87b90069 0x25c1f38331001a) (w 0x27400642a18182 0xa84128840c86ef 0x1cc061817702ea 0x1662061c1ad081e)) (q (w 0x9463af81ad84de 0x88402f81410461 0xcc4285839b0df6 0x1e3c1f38277032e) (w 0x1cc006809d03aa 0x6140f08171004e 0x5c4087840f0fa2 0x113406183e90fa2))) (q (q (w 0xcb423f40c38026 0x182c34c8614821f 0x12343e886db03ab 0x4c22680c308da) (w 0x4642bd86648187 0x88601a80c50f42 0x12cc12180cd0231 0x3fc22484f706ce)) (q (w 0xebc271854b01fa 0x18542f882e90caa 0x1de411042318c16 0x784363819d02d6) (w 0x10ac0fb82310252 0x50c22680c302fa 0xb2a0b5c3d50026 0x1fea110c22d01ee)))) (q (q (q (w 0x9de078843b0fae 0xc2c3fd84390789 0xaa4409849d01a6 0xa540aa84fb03ae) (w 0x103c22682c70596 0x97428384ed04a6 0x9740f0827703c2 0x63421b82c681a7)) (q (w 0x34c199809f0ef2 0x974276850704a6 0xc4a04fc1e1081e 0x15414240d38022) (w 0x162428d83b5090e 0xe840028107087e 0x19541d781170746 0x182c30a85cf05d2))) (q (q (w 0x13040b5809f03af 0x1154009844d0286 0x67204fc17d0186 0x34091c12302de) (w 0x27c03f416b8d8e 0xb7435e859080ff 0x10c0b5809f8666 0x1b1c36a81e10046)) (q (w 0x6b42df416b8252 0x17ac36c85c884bb 0x9741308598850b 0x120c1428413082a) (w 0x5ac12ec4ed09d2 0x1fc1f4817d0026 0x26203fc5e10186 0x2cc3ea4099896e))))))) (q (q (q (q (q (q (w 0x17ac1748149076a 0x52624185e50bce 0x148407d8107075d 0x1814307800d05d2) (w 0x104c20a859882d7 0x984241818b02d6 0x1fc0b484e90292 0x13b4009844d03ee)) (q (w 0x2c32941498186 0x20540aa820882d7 0x5e419680290182 0x5ac0a484ed04a6) (w 0x52600980c300fe 0x2663bc80990069 0x13b4274818b04b9 0x30c03f814902d2))) (q (q (w 0xf5421582308293 0x185430586550312 0x149c056873e82ab 0x13dc2598243047e) (w 0x152c07e80ff0892 0xebc056c4e30746 0x5543118413082a 0x62417485f107aa)) (q (w 0x1854305865503aa 0x3fc0fb81d681ff 0x185432a81d50312 0x13043e881490c16) (w 0x1154009844d0286 0x75203fc07f0186 0x4c22687d109d2 0x1fe03f848d08da)))) (q (q (q (w 0x11d2061c1290fe5 0x40c09c40ff80fe 0x14c42a9854f067a 0xd8c2998301019e) (w 0x1ac435982e70356 0x189c30588050293 0x11340a183d501fe 0x61203fc07f0026)) (q (w 0x15c35540ff891a 0xa420aac3b5075e 0x3fc3e8416b85d2 0x5360a6860482f3) (w 0x127414a80250c99 0x4c07f84f909fa 0x141c161402580fe 0x13420c2c227050e))) (q (q (w 0x18043028661042a 0x141c14482c28463 0xa5411fc1e5044e 0xfac1d284fd0be6) (w 0x4c22685e50462 0x8c601281f700fe 0x178a0c2c1e10309 0x1d7c0f3425d84ae)) (q (w 0x12cc14a818504ba 0x5f433c84f909fa 0x121439e825c830b 0x17d212ec75f0d32) (w 0x8fc12e85e7074a 0x13e427e84b3052a 0x61401480a70cf2 0x9403f801307d6))))) (q (q (q (q (w 0x134421841858462 0x1d7c34c848504ae 0x1d340f3425d89fa 0x1e8427e825d0bce) (w 0x8c433c81850ebe 0x61601281f700fe 0x121a118c3eb047d 0x8c42ae86230e86)) (q (w 0x13f414a86330e8e 0x17c433c86550312 0x614305861503aa 0x4c22684c1004a) (w 0x17ca012c45500fe 0xa5413682570236 0x7ec1d9411b8b86 0x45c290810709ca))) (q (q (w 0x5d421b418584de 0x1fec12482c70722 0x17040f287df0a0e 0x6242368257030a) (w 0x1d7c17486550d32 0x46c24e85d7052a 0x1e8433c84f909fa 0x180208dc44d07d6)) (q (w 0x13442e4414d829a 0x1a640c48257030a 0x19e43af82e90caa 0x19e40a685d709fa) (w 0x1134260811b0f42 0x195408f81d68237 0x53630586150b9e 0x11340a184c10236)))) (q (q (q (w 0x9bc22c411b88aa 0x17942e1875f0e9a 0x6140f385be8313 0x1d7c34c84fd090a) (w 0x61633c82e90caa 0x6142f386d90b89 0x46c22a814d0312 0x11340a184c1004a)) (q (w 0x1812012c07f0026 0x1d7c136826f00f2 0x13040bc85c307d2 0x1134305802500fe) (w 0x1d3c30240798026 0x13f414a849f0462 0x179208dc44d0bca 0x1e408d85c30db2))) (q (q (w 0x1fc009844d0c16 0x46e1f4802480f3 0x2ea0a6c3f5013d 0xa5405c800d013a) (w 0x53427c84fd093a 0x276012807f09ae 0x5f43af80c70861 0x6bc33c85e10fa2)) (q (w 0x1e401284f909fa 0x9608d809d00fe 0x1214220818709d5 0x9403f87b680f3) (w 0x48c3c7800c804b 0xa0c0f0807f82e2 0x1ce24480730c92 0x27628c857105a9)))))) (q (q (q (q (q (w 0x90412182530f7d 0x3341d7811109c6 0x183c08c82e90caa 0x1f402c40b98bd6) (w 0xdfc3ce81170626 0x121c1d1853f003a 0x195434c83af076a 0x3ac2cf407d85d2)) (q (w 0x17d4108822b03a2 0xa4c0948691040e 0x5f41fb81430982 0xdfc24340bb8c92) (w 0xb84180843f061e 0x17140f584e50752 0x179c00680370176 0x18d429e858d00fa))) (q (q (w 0x13041ea85270a32 0x1054324817d09ce 0xd9c25985c70172 0x11541ea849d09ee) (w 0xde32481e10912 0x19541d780fd0ec5 0x6ac1b185d705d2 0x13ec2238449019e)) (q (w 0x1cc1fc809f006e 0xfcc1f685d5081e 0x17ac0f585c8806f 0x12240218036813f) (w 0x85c1574037889a 0xdc00940b984aa 0x1b4c2214037804a 0xb8c3bd40bb89ca)))) (q (q (q (w 0x31e2f585e30e86 0x1f629a855d00f9 0xe943a385f90bea 0x12cc348849f018e) (w 0x130427c84fd0cf2 0x19240be845509ce 0x11341f9807307da 0x1ce01b80250026)) (q (w 0xf8427c849d0569 0xdc01280730c92 0xc0c16a876e806f 0x6ac28c857100e7) (w 0x1acc3588413082a 0x181c302860105ce 0xdfc28e80d2818f 0x172c0b580550176))) (q (q (w 0x2ee17483b50c3e 0x2ec066c4ad0291 0x44402384e30ee2 0xba432a83b5075e) (w 0x3ae066861081a7 0x203a069c0c701a6 0xed408885cb008e 0x1d0c174865502d6)) (q (w 0x1b84303861f0c22 0x7dc05640d381a6 0x17b405d8413082a 0xebc06684e30c3e) (w 0x31c07582e90caa 0x17b403e8746815b 0x19e4303861f0c22 0xf5405686e109fa))))) (q (q (q (q (w 0x34c27381430982 0x19241f683f302fa 0xdc0a183d507ee 0x4e009844d004a) (w 0x96113812902ad 0x92a01bc00700d9 0x122c087407d8372 0x41c356850e815b)) (q (w 0x112c1b283028177 0x92a063c1330a8a 0x2d613d82a3016a 0x4fa066c0d10c25) (w 0x4143c640d38026 0x3ae27d84e50356 0x1fa2069c0d30bc1 0x1fb43a240fd8276))) (q (q (w 0x19ec310410f8fd6 0x48e33d85e08237 0xa209dc75f09a1 0x9b40d6414982e6) (w 0x7ec221414d8ebe 0x5e6094802882d7 0x13e20c2c3e30dc1 0x91c2fe862507c6)) (q (w 0xbec14a8788830f 0xa4c27a8193048a 0x1f2412383f70c92 0xfb406980130a1a) (w 0xfb4069418981a6 0xa2c0b986488327 0x6240098451044e 0xfe4388417381a6)))) (q (q (q (w 0x4c06983ed0a1a 0x14fc3c180b88313 0x7ac0e984e5022e 0x184c2f78217052e) (w 0x129405cc5fd0b9a 0x624129828305f6 0x34c00983f30c92 0x135c336418982e6)) (q (w 0x13141bc81ad894a 0x114400a81b9894a 0x2e412a85ee83a3 0x113a05cc5fd0b9a) (w 0xec20e8c01303a2 0xf3c0dc41d589c6 0x13d4236801503af 0x61c06981930a1a))) (q (q (w 0x50c227830d0312 0x17b20c9c01308a2 0xfdc0eb87dd08de 0x91c18681870dca) (w 0x7420ebc143002a 0x75c2fd846f079e 0xc340c4818701a6 0x64c2288143089e)) (q (w 0x1d400641898026 0x74600985de8327 0x55c1b6870908cd 0x6b409887b3073a) (w 0x192424881df0ce2 0x8b400a817307ee 0x113c069818907da 0xf3c0e8801308a2)))))))) (q (q (q (q (q (q (q (w 0x6e2098c013089e 0x1c6a0dcc61f08de 0x13242168357033e 0x19c40d68379073a) (w 0x50c1fb864902fa 0xf3c0dc84a50556 0x34c0c483ed002a 0x7440098451089e)) (q (w 0x12640ce41318262 0x6dc08681408313 0xfdc3ee84f4821b 0x94c38082d6835b) (w 0x129409884f50df2 0xfb428681ad0172 0x4c0b980d307e6 0x1440b885ee8173))) (q (q (w 0xed40888445033a 0x15434f84e303a6 0x17342d28613043a 0x6762e686130dae) (w 0x3aa03fc1df00fd 0x16fc20a8559013a 0x146204ec3630b92 0x144c09b84fb019e)) (q (w 0x15c42b582ed0dae 0x11ec16683030ada 0x19c418684410886 0x3ae3398363094a) (w 0x17442ac84770bb5 0x27407581170bae 0x19cc186814306c6 0x1fc27c8671094a)))) (q (q (q (w 0x19640ef819d094a 0x113c228804d0172 0x10c09881730026 0x5f41f683f707e6) (w 0x118a021c0d30c92 0x1363d9839d06da 0xe8c12d84450769 0x7ac27281d30402)) (q (w 0x184c2f7821d00aa 0x13e203fc5cd0b4a 0x77c0c4409d813a 0x1b8c27a81110a1a) (w 0x168a05cc5cd0b96 0xb52075c59b030a 0xd6429f86cd0ada 0x62610e80550d3e))) (q (q (w 0x6242fa81850c21 0x3ae0c3867301d6 0x189410e837b09f1 0x6943b241858b4a) (w 0xb9c36b87a305ca 0x11bc32586510dc2 0x19cc33881890b46 0xaac2eb8185030f)) (q (w 0x1f7405c80eb81d6 0x19c205cc2470286 0xfba04ec673013a 0x1e7c1688747067e) (w 0x192c2728657098a 0x18442f3846f03d6 0x1fc04e81870c1e 0xfb412381430172))))) (q (q (q (q (w 0x11441f983f70c92 0x5cc069844f061a 0x10e00980430262 0x1d740d085530a65) (w 0x19cc2c382e70eaa 0x10fc354863d098e 0x17342e485cb0b8a 0x91c0a180eb048e)) (q (w 0xfcc32483ed0922 0x4c4021846d07aa 0x113c18680d302e6 0x10fa009c01308a2) (w 0x14ba021c441088a 0x11ec0aa407f89c6 0x11240cf84c6813b 0x77c16040b9894e))) (q (q (w 0x3ae113833681a7 0x1392098c6e30bf9 0xa2410341738df2 0x61e2568610830b) (w 0x172a0c4c1bd0281 0x2dc036419d88de 0x46c31140418082 0x63431f846880db)) (q (w 0x129c1c48448816f 0x129c09b84488237 0x66e0cd8354826f 0x7d20cfc33b0eb9) (w 0x77c01241a58676 0x2963ec80a4804b 0x2a205ac1db0169 0x3e420040a986ce)))) (q (q (q (w 0xe7c1ef40f98a02 0x29600380a4835b 0xec20dbc47d0e95 0xe5433a41b980ae) (w 0x10e36b804283a3 0x5020ebc7f90be1 0x56e0af815b0366 0x13220d9c13f0bc1)) (q (w 0x78621984ff055a 0x1f02073c0e7085d 0x9fa0f3c4b702ea 0xd404d824f015a) (w 0x5dc0f387c1096a 0x177423785de815b 0x6760ce85cc83cf 0xc94191834d0739))) (q (q (w 0x7ee32a860a83eb 0x169203ec07d049d 0x10410442018cf6 0x80610085a68457) (w 0x93a118c4a10c79 0x1234232423f82da 0xd3c1ce424582e2 0x7a60f4857284af)) (q (w 0x203c13e818f049d 0x97607786ee84b7 0x23a13ec67b0c11 0x3542de408f845a) (w 0xa0e0cd87ce81ab 0xeb205ec0bd058d 0x11c426342858946 0x63c0bd41cb8396)))))) (q (q (q (q (q (w 0x21604283c482f7 0xff42f484110bd5 0x124101428787e6 0x1c5a024c21d03de) (w 0x22600a8089077e 0xf0c0fa4291845a 0x50401981bf06a2 0x232043c015010e)) (q (w 0x3dc15e8087079e 0x49410480eb002a 0xa44116820b029e 0x57415d8088810f) (w 0x8b400a8209010e 0xa241078028810f 0x57433782c08113 0x3ae019802f03b6))) (q (q (w 0x3ae075814102b9 0x53e14480d30051 0xa2401481df01d5 0x1eba075c23305de) (w 0x4943418035060e 0xc1419141bf8016 0x20c0df823301d6 0x8b400a806900ca)) (q (w 0x21e03b8087079e 0x3ae092828b0fe5 0x6fe1c98693063d 0xbbc0fac34f063d) (w 0x186c05d825e8417 0x75c1cf83a10c3a 0x142416282750766 0x8cc07d80cd037e)))) (q (q (q (w 0x11c032814f05de 0xf3c11680150e2e 0xbe416f8013089a 0x32066c10f010e) (w 0x9401440fb8c62 0x3ec00582ef0282 0x49407e40fb8066 0xd404482ef001a)) (q (w 0x33404180f301f6 0x1dc03a822d002a 0xc7c1c58184819b 0x49407e8035060e) (w 0x20c0a740fb801a 0x2220a7c22d00ca 0x8b40a7871701e6 0xc1418f87ef079e))) (q (q (w 0x8b400a80cd01f6 0x33603b8075079e 0xb741a283690671 0x3cc38b414f862a) (w 0x6fe1168065030b 0x4a4012812d0281 0xc7c17782890052 0x540058305029e)) (q (w 0x6fc08780870026 0x133c07d412d879e 0x8b400a8497025a 0x21c03b8075089a) (w 0x1c8a07dc0cd079e 0x5dc014800d05de 0xc1c13a824f02e2 0x762096c0350552))))) (q (q (q (q (w 0xa400682ef0656 0x6f40ab8025024a 0x8b400a812d03b6 0x4c1e781bf0142) (w 0x9603b8075010e 0xc7a066c0cd01f6 0xb041778025029e 0x20c09481530052)) (q (w 0x341828689040e 0x6fc066828b01d6 0x21c009810f00ea 0x961168015079e) (w 0xa2c10580c30051 0x1a40df80eb001a 0x8b4012808d00ba 0x3ac18d4075802a))) (q (q (w 0x23402e8069037e 0x21e0128015045a 0x1d2061c12902b5 0xc840bc4075810e) (w 0x2c214801302b6 0x21e02e800c8027 0x541168025011a 0x49407e8034819b)) (q (w 0x6fc00980cc81d7 0x23c07780eb0d1a 0xc6c00a822d004a 0x8b4046805d01d6) (w 0x9404780ef002a 0x1134217806c8027 0x1a3420780130e56 0x9404780e3002a)))) (q (q (q (w 0x9426a401380ea 0xc6c1e2406d8026 0x3bc009806d01d6 0x54046808f00ba) (w 0x4e1e78025045a 0x1482012c19b0fc9 0x8140f7850f04ca 0x135202ec4e50c1a)) (q (w 0x514090406d8842 0x110426387a30302 0x33623d879680eb 0x1762075c4110d95) (w 0x182a07dc5db0822 0x11cc2f040fd85d2 0x48637f85d0821f 0x4b63078639075d))) (q (q (w 0xfe2b9803f03d1 0x1c12096c39f0259 0xd841944145894a 0xe40d68549029f) (w 0xec27240018002 0x1640fc84e48077 0xd0c28b853d0076 0x13a41d7818b0166)) (q (w 0xec201dc39f09da 0x140c390405980a6 0x8c0b887cc82b7 0xe6422683248047) (w 0x66e237860682f3 0x1e220d6c6a10bb9 0xa9a0dec2810fc2 0x8b433140338066))))))) (q (q (q (q (q (q (w 0x13e40d784fc837f 0xf4c00a8178835f 0x1f7c15282c682f3 0x1ac144814883b3) (w 0x54c165406b844e 0x54e15280348293 0x4aa0f4c2a50491 0xbc418e41998332)) (q (w 0x12cc14e84fa83f3 0x82e0bb824e840b 0x93c12480d9054d 0x6dc23e807481b3) (w 0x3b605880ec80eb 0x83e232837108d1 0x172019c0310065 0x80c1a182e509c6))) (q (q (w 0x474368844304c6 0x184006405d8426 0x100414687ba80c3 0x3dc28382ca8407) (w 0xb420c81a48427 0xd840b285550abe 0x116022800c834b 0xc6018802f097d)) (q (w 0x8ce2d9839f0b61 0x97e30f846f0c41 0x652131c7db08ad 0x63c0de4195836a) (w 0x30437e83f300c6 0x1b61e5806c831f 0x65616581950589 0x282003c0070141)))) (q (q (q (w 0x2403740a18012 0x17e02f800c8013 0x1d2006c0630019 0x14ec0544063803e) (w 0x1d627181d280df 0x10ba01dc03b0eb1 0x13ea054c4150eee 0x16620dac4ab0532)) (q (w 0x125424d41bd8ebe 0xe6422684e10912 0xac19441d383ca 0xf6c1ec80010126) (w 0x68c2964001873e 0xe0c35284cb0f26 0x45c03a860c8057 0x96012845680eb))) (q (q (w 0x68e07b8507037d 0x420dfc4190f31 0xd041da831300aa 0x45c083851b0a42) (w 0x110c34c811d023e 0x12c43b3426585d2 0x78c3e5428d8cf2 0x136c38e84be8523)) (q (w 0x10842118034853b 0x86610c87ca8543 0xaa6378841b0865 0x105429685790b15) (w 0xaa63d0866b0552 0x175a0fcc30503f1 0x65410342ad8d42 0x18402242af8516))))) (q (q (q (q (w 0xad6172844280c3 0xcd2096c12d0c1d 0xaee232846906e2 0x12f215ec0f103b1) (w 0x104431042c78322 0x2fc01442d18c36 0x2c15d40bf832e 0x2c40598080832f)) (q (w 0x27604e843e8103 0xf62142c37d0509 0xb56181835f06c6 0x34014830503e9) (w 0x1fac1de8575002e 0x1ea41064017878e 0x141439c41f58526 0xb86113853685af))) (q (q (w 0x56a173c773085d 0x8b43d6415b8cb2 0x11343c542ed83ca 0xbe601780d885df) (w 0x1d1414482f50779 0x16ea17ac3d100d2 0xc06009828b0d8e 0x8ce2d882330761)) (q (w 0x1a442dd810f09d1 0x19142db86e30b72 0x44426981990466 0xc0417a8229040e) (w 0x82404380470026 0x16ca087c3010452 0x6f20ccc5b10076 0x2b406285ad04c2)))) (q (q (q (w 0x62c23684730132 0x19ec2dc84ed09d2 0x4c03d8199051a 0x8ca04cc10f05ea) (w 0x11c09386490026 0x2642dd8689040e 0xbd41148301021e 0x80c15740998026)) (q (w 0x3dc00982290a0a 0x1784089813e815b 0x1aec162410f815a 0x3dc087840f0d8e) (w 0x43e05685e10452 0x43c28380ad0365 0x43e36385e0815b 0x11c34441138516))) (q (q (w 0x1ec01d83b10bc2 0x1d142eb839f0452 0x19240938086827f 0x1b8c2ee848f0c8a) (w 0x81c032811109a6 0x177c09182290d12 0xaa43bb80ec80cb 0x62c260830d0976)) (q (w 0x82402383b50686 0x178427484ed0cd6 0x1a442ed85d700f6 0x1d1409f85d900ca) (w 0x4c11482ab0226 0x22a009c099015a 0x13e2032c0ef00ee 0x7ec30a409981f6)))))) (q (q (q (q (w 0x1a1c32d40ad8d72 0x3be09282e081db 0x10a207dc52d0351 0x3841b940db81b6) (w 0xb6c18485828227 0x49628f85308247 0xe441cb82bd0069 0x137c2ad413f8ff6)) (q (w 0x61611681848333 0x65a0d4c21b0d85 0x101437e83f302de 0x1f74052823e82df) (w 0x29620286fd07e6 0xf2033c0670309 0xc141dc418585ae 0xbc40c9419780be))) (q (q (w 0x1340cb8769011a 0x19c247840502de 0xb5c0c2822d002a 0x64c022406787e6) (w 0x113c0868158808b 0x11416c8469016e 0x8b43b480650146 0xc241a5404583be)) (q (w 0x38409183c480cb 0xf1203bc07704ba 0x63406980d70106 0x1dc01a84290ffa) (w 0x1141dd805f00ca 0x10140b784f303be 0xb5c39c84070dfa 0x17aa022c22d07e6)))) (q (w 0xfcc2f785e9028a 0x19e1e4806705ae 0x13406d8085063d 0xbc418280650ed2) (w 0x4d8792 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,449219581772658368276835742474102397698069),(2,218257487577106),(3,981874339568910491),(4,954870335467126933),(6,959373385405841557),(9,110513872085145),(11,64382716368401679103885474),(16,224855228514332),(17,1139541563380555949),(18,1153060608600088757),(21,117572205408125438044741662),(22,222656339492894),(24,16040935583),(25,13893107903),(27,954852741670437013),(29,68725584338968),(30,123157383282747),(31,64079857656638373778096279),(32,116558635663509),(33,59379332587548),(34,344405636951093836071234038704928265150617),(36,29139474259987),(38,21925156367799618098242824720946849571667600294041),(39,1080966177231274096),(40,265743167897444377),(44,46734747344921),(45,139103993340097),(46,382841706011500564),(47,959373384130699413),(48,7158151941202839290006),(49,508967234052612124),(50,129206509404355),(51,5132043911974980720455110895239321),(53,959378883769442473),(54,123708951306390),(55,2251582701816766806388228986699829),(56,6107602994),(57,12027705024757707112519),(58,46733002711075),(60,1024045),(62,103366643802266),(63,3136320327037581959197),(64,274750365541539848),(67,873797844385079445),(68,61662338072320388378099860),(71,65289410719595254227607702),(76,15034171502),(78,4169347004013637632034),(79,1008908583192756275),(80,981891931754954907),(82,1139527816263786652),(84,794655),(86,1135023667752558628),(90,77380587516749996168175785),(91,1062978718233215141),(92,7584186415),(93,1751946988720971810),(94,633893007081312119729127932056),(95,112162870960277),(97,70124486754714268900540552),(99,1468213065370902563),(101,6510305365),(102,213312839983132),(104,138552693104724),(105,58337681405931763935813792),(106,12080840761),(108,864794495098929322),(111,138554572800064),(115,53332622417945),(117,62128917274697),(118,77380587593311189900632233),(119,869297544567791779),(122,5192893616666457123424463413010607),(124,139104395993269),(125,29017208394613598349279262),(126,1135017065582338117),(127,8892389092256921264297),(131,213860716535842),(135,2064573),(137,122608902725799),(140,3542202753600092225566),(141,508942496047759407),(144,12886425663),(146,145690525548574),(150,1008922878186094683),(151,103915929772194),(152,1080969470866358308),(155,7583686691),(157,563003286044016692),(158,77380144655277889911382176),(159,5192893617573557325512256091717806),(162,7584096347),(163,1053947873505157184),(164,633895727164397243246023319712),(165,139103321989309),(166,68724711661598),(167,12175328522440708546626),(168,8892344075503913148569),(169,927847638929727662),(170,3136288803489256407074),(173,1139543212648136897),(180,15101288620),(181,37386952531989),(183,1139540463869141155),(185,12483723346),(188,8892344063958369771673),(189,1053937981793280162),(193,11216124833512066236456),(195,128657088438356),(196,12819161250),(199,9335011870834148286613),(200,1062978717293699247),(201,106663500783767),(202,633897842784581568847011946656),(204,167680623869980),(205,1053952271551668296),(206,1080992565509857332),(207,1486237360290619461),(208,7583703087),(209,8892344059559786389657),(210,235231277369251942769885536290),(212,29140413915156),(214,128650444447817),(215,770095),(216,8670888555083097137327),(217,2064624),(218,7583834159),(219,7583735853),(220,46734747541533),(221,7084364968206871494804),(222,562992837327831068),(223,6107439135),(225,92366560911413),(226,50033483751449),(227,1085497268340482223),(229,508967238213574701),(230,508967236401635369),(231,23576414886428377191088158),(232,77380587593332631518388400),(233,77380587593328782959190185),(234,5704671252),(235,138554572750906),(236,77378779596215884910428319),(240,4169459609949992255553),(243,16108044397),(244,869298094726267039),(250,9334971335137825562692),(252,8560262144832692625603),(255,30789882757165),(256,138554572472344),(257,77380587593328782422245536),(258,483375),(261,1058449279075770522),(263,129758144356522),(265,72846082535912671599263897),(266,8389304397),(268,633898146676459634463287673025),(271,35738289111085),(272,77379554359467530467483801),(277,7822266265150013268120),(279,7859177769894965215396),(280,7584178250),(284,1630321),(286,62129789739085),(287,846779545894019226),(290,1085498367852109997),(291,16108044399),(294,7527140881267734954138),(296,562992837931925534),(299,131956429430990),(301,7527113854721228750996),(303,1080992568462647392),(305,1153060608600088763),(306,382851602958426140),(307,8389140533),(310,8389042221),(311,8389042205),(313,37479504587904174864564252),(315,72846488553453819128053921),(318,131954818129992),(319,112162871140533),(321,130304276013204),(322,62129588412495),(323,1139527816196120634),(324,112163139592373),(326,79),(328,1085491219550183601),(329,139101912670389),(334,77380144848957965675659438),(335,6510043167),(336,15101321390),(342,116555816722505),(346,5704802340),(349,8707921668563799654570),(355,72544367783523702149710011),(360,1080987070501879903),(362,12027687008709527527490),(363,1139539913442238657),(369,53332622712861),(371,12396716474022498992160),(374,8892235973167320187033),(375,77380144857966262361792681),(379,1966174),(380,864794495098896543),(381,12886425710),(382,954868686601961556),(392,831929559864841930209755471897),(396,1053965465691095078),(403,8892344075503443386521),(414,99740438883837766401540138),(419,13624737989),(428,30789882634260),(430,663631),(439,9445872505651323117724),(442,62129789599789),(443,986394983572717723),(467,1080992565509873716),(494,1058458075168858268),(511,1085497818096607445),(512,16980385964),(516,34155032438498081972142108),(523,745551),(527,131954281144384),(546,3136257270044453732370),(565,737844302235972945069583220773),(569,15704498285),(570,1917053),(575,1062978718233223331),(576,8389091357),(583,139104127639708),(596,7584047183),(599,6107603012),(617,11476992165),(649,216058464321554),(650,131953475838004),(651,220457182003228),(652,224855362748446),(656,213310356422684),(657,216059135492124),(658,217708402933788),(659,220457316237342),(660,869299194237984938),(662,213860246470686),(664,217708537167902),(665,1765463285496799278),(667,869297544769216676),(668,3219755),(669,382838407678042141),(671,216059739791394),(672,3219739),(675,53331616145440),(676,51683154108442),(678,131954281005115),(679,3252519),(681,3219787),(684,7583785007),(690,2877980340513350729758),(692,7248125993),(695,3252551),(702,1157557611157856458),(704,846777897163497635),(707,16108044382),(711,12886425694),(713,8892402629444485013660),(714,869297544567750809),(763,28714792440736857998065692),(769,131956428628064),(774,5503361059),(779,1080992566315180096),(780,128657893744736),(789,12886376505),(790,105565734076473),(794,215509513912350),(797,869299194237984922),(798,62129789821002),(800,959372836052836505),(803,2878034374362090684444),(805,7584178244),(807,68726859587658),(808,62129789820970),(810,5704851492),(811,925758),(812,139101912703165),(814,6510305342),(815,1917039),(816,8389140539),(818,647230),(819,122608432963758),(820,139104396091548),(821,794703),(823,113262516822174),(824,925734),(825,925766),(827,62128917176382),(829,1024113),(831,8389533756),(834,76473450290568017609162921),(836,1139516820946329748),(838,68010047216050380687458440),(839,8744810636617775857818),(841,14228693186),(842,139104395894977),(844,7248453705),(846,1024107),(849,35738087759908),(851,7248453709),(852,7181344845),(855,959370086870974617),(857,876614),(858,53332421386299),(859,7584178270),(863,5704925257),(867,1548413),(868,11275534393),(869,62128917299273),(870,925790),(872,7248191529),(875,5704687635),(876,8389091381),(877,1941629),(878,9445818447610508189807),(881,7584178212),(882,7382507579),(883,6107603017),(884,1957950),(885,1564785),(886,1342104577746755623),(889,7583670308),(890,270248416993779748),(891,5503410229),(892,12483723315),(894,16980287660),(897,1058450378654703779),(898,7382769755),(900,12080996517),(902,1067481766225600674),(903,1139539911093215405),(905,132507057873052),(908,1062978718233223341),(911,77378373745326615895974041),(915,7584178238),(918,12080971833),(920,210473382687559193589367160860),(921,103366643761309),(922,5704925261),(923,382851052867067929),(924,1153060608600088769),(926,2878034383708946268188),(928,131955623321684),(930,959372836119945369),(934,8389091373),(936,3136257265096450080786),(938,7584096335),(939,292768064398032925),(940,6107602964),(941,22971952030670855738851356),(943,1024077),(944,85232627959588627222331413),(948,117111142949012),(949,3578961118364051087389),(951,5704925251),(955,270367),(958,328800160690020377),(959,6107414559),(960,8389140509),(962,76473450484245892672528553),(963,139104395993275),(964,1139515171880214698),(966,2877899263074399174686),(969,62129655504975),(970,532527),(973,6510092319),(976,47),(977,7248076835),(978,954862087989067925),(979,6936804533557734703141),(981,7181082669),(987,1917022),(993,128654940954676),(997,15101239468),(1001,9335137999664885350570),(1002,32946032777861764011687964),(1003,132507192090782),(1009,139102516650165),(1011,12886147129),(1013,117111143178393),(1021,72846562344933714600403120),(1023,76473450493255290950525104),(1025,846776247090618516),(1027,128655745876030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2418934,get4 s2418934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2418934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x92415c82b70115 0x5c4026805f0326 0x1bf420283f302de 0x13c416b806704f6) (w 0xb1a026c7390792 0x1c6401182bb065e 0xa1c365405f82e2 0x13c01e85e50bd6)) (q (w 0xfcc279805f008a 0x13c402686fd080a 0xf639c82d70792 0xbdc04c84a505a1) (w 0x11616b869507e6 0x1852026c5390c69 0x6bc31a404f8dce 0x2ec2bc405f837e))) (q (q (w 0xe4055809280cf 0x170c02a859c8073 0x216004819280ef 0xd41c8842102a1) (w 0x6fc20b852c8117 0x24e116871e811b 0x159201cc5410071 0x1d6a04cc0a90cd6)) (q (w 0xa340de40a38166 0x2ee1e5843c8157 0x35e0f282270585 0xeca06dc2a302a5) (w 0x101c05240e182d6 0x140c14580ec814b 0xed417482e681db 0x824113812a821b)))) (q (q (q (w 0x432091c275041a 0x9c400e80b30162 0x2c60c585610af2 0x195408f81170139) (w 0xd040aa409d85d2 0x47c34c82e90626 0x992059c655022e 0x4410e873700a2)) (q (w 0x195408e82e90166 0x160f7800480a3 0x2ce12481710df9 0x111a086c0691005) (w 0x13dc2218513059a 0x7fc10f811f03de 0x15543764117842e 0x13602681648257))) (q (q (w 0x5ea0a4c1490329 0x66c304410b8216 0xec4029875082a3 0x1b442e54053875e) (w 0x17620a9c45b0b6e 0xf9c2ec415582d2 0x226113808882b3 0x7e20b2c50503a5)) (q (w 0x9c12d4169878e 0x5ee282820282d7 0x31a0c2c1e905f1 0xcb42ec40038006) (w 0x63619985d8818f 0x17620c9c4250bb1 0xfa42ec41958662 0x66e1f585d8832f))))) (q (q (q (q (w 0x17620d7c3ed0bb1 0x109c2ec41d3883a 0x7e61fb85d883d3 0x17620fdc3f30bb1) (w 0x25c2ec409b8136 0x7fe1f285d8812f 0x1762101c3f90bb1 0xfc42ec420787ea)) (q (w 0x85e1bb85d88413 0xce210dc3d50669 0xf54050423387aa 0x1e1ea80068143) (w 0x18a12dc3d50815 0xd04264401b8036 0x68c3964063898e 0x4dc28c41a381aa))) (q (q (w 0xc0c2b685710a26 0x51e0a385fc826f 0x39607480e50c8d 0x3a627a81f90cb1) (w 0x64c01a425d8a06 0xb4c359419383d2 0x18d42a9845d067a 0x79405a829c83d3)) (q (w 0x199431a40b58a06 0x1f408542618f36 0x7e4014410b849e 0x4ee208813a84cb) (w 0x992085c0410215 0x69c02642658406 0x69e0b08528809b 0x24a138c759035d)))) (q (q (q (w 0x1e1424986690cb2 0x19ca143c50303ca 0xec41d0866b026e 0x38c0648091008e) (w 0xc7a023c0d50422 0x3261da82df0472 0x15c41728303088d 0x10c01084430986)) (q (w 0xe04064805703fa 0x11c21a837906b6 0x16f40db86d70d9a 0xf3c3968015061a) (w 0x44c176404381aa 0x18ac0d1832702f2 0x10f2023c0d50e5a 0x57418b81b30a0a))) (q (q (w 0xf0401a866f03b6 0x3dc34680dd060e 0x541e982110c56 0x2434940c98e5a) (w 0x5418f80c10776 0x14140a4400987a6 0x5740ab80bf0366 0xe3401a81db0cde)) (q (w 0x1cb431582110726 0x1a3406e80c90012 0x5431580f70122 0x261e982110e5a) (w 0x2fe16485050365 0x2fc0ef84010365 0x1cb4315821101ee 0x2606a80470012)))))) (q (q (q (q (q (w 0x57c08481890d09 0xbb400a81e5089a 0x92436c85d0808f 0x57c08481890bc2) (w 0xbb400a81e5089a 0x16f40978709008e 0x540f2815f0212 0x354108844d05da)) (q (w 0x80a023c62b0e5a 0x11c2ef81b3028a 0x177205fc0090bb6 0x354315803d0e4e) (w 0x212060c0470bbe 0xa5406040858f4a 0x24404286fd01a6 0x18ac10883cf011e))) (q (q (w 0x2fc06a872d002a 0x175a042c0470366 0x11c2ef80438086 0x10fa047c0090bb6) (w 0x23e047803d03ce 0x35431581b305be 0x1da40214091808e 0xc7c1b583c50106)) (q (w 0xf3c00a83070122 0x242ed85df010a 0x10e02380d50e5a 0x354315808f0365) (w 0x95c18f4083808e 0x20c16f844705fe 0x541e784a50086 0x177c06a80090e5a)))) (q (q (q (w 0x105409b4015808e 0x1b341d083a306c6 0x10e252844709ca 0x1be402184050bad) (w 0xc340d9865904f6 0x177c004862b0bb6 0x1782004c015008e 0xd3c32c40158cfe)) (q (w 0x18ac396810f050e 0x2742eb404781aa 0x16f43158659080a 0x177c00a80090baa) (w 0x113a00ac253008e 0x5600a80090982 0x146c02886950bad 0x19ac14f82050a5a))) (q (q (w 0x242ea85bd0c56 0x18ac087827b0ba2 0x52c27685e0808f 0x542ef80470bb6) (w 0x53200ac62b04a6 0x140c2f086650152 0x16f416082cb052a 0x1cb40f282130bb6)) (q (w 0x35410880150c56 0x178436e84fa808f 0x19a437487fe80a3 0x79414a82b900a2) (w 0x18ac06a80f30e5a 0x1a140a685e080a3 0x10d420a837900a2 0x11c0718547085e))))) (q (q (q (q (w 0x79410985db0b7a 0x84400a862b0e5a 0x11e00485d501aa 0x14611081df0801) (w 0x13241ba81a1039d 0x1b2c20a841309ee 0x492041c3830556 0xc4c27d80110956)) (q (w 0x105401e85d705d2 0x1c9c33b85dd09fa 0x35439681430c56 0x16f42ed8383043a) (w 0x242ea80470bbe 0x105401585208023 0x11e43af826d04de 0x20c00885e109fa))) (q (q (w 0x1cb40a1862b0bb6 0x177c00485d50b7a 0x11c0d94009808e 0x4428280508023) (w 0x18ac00480150e5a 0xa3c049400981aa 0x460f286690a06 0x91400ac0c70051)) (q (w 0x54231402b88c6 0x36c0ff824c802b 0x11e10781710e32 0x85a028c18d08c5) (w 0x14604b80510b26 0x32041c0c708d1 0x9dc16540858b02 0x55414481e3091a)))) (q (q (q (w 0x9e4399408f8336 0x1d12048c59302ee 0x51c21f40938516 0x3063eb87d2817f) (w 0x3fc117818f0375 0x5bc01284f30dfa 0x186417d40c78912 0x612064c1210cba)) (q (w 0x1a3c050802f0e1a 0x4a40dd400b8016 0x10443db402f841a 0x34e1fe81fb0bb6) (w 0xbe1068127005d 0x3562ed81210cb9 0x176a017c02f0df9 0x31c06a40e38cba))) (q (q (w 0xff4012850d03f6 0x30206ac0d3018f 0x61401980a10436 0xce387817102d6) (w 0x1fac1a380b70d5d 0x143406a80690066 0x101420381fb07fa 0x1bf40698491004a)) (q (w 0x8fc0c28006804b 0x1c142ed400782da 0x8cc16e4033848e 0x11341828169071e) (w 0x2940c7822f001a 0x3241dd81fb080a 0x941fe81fb0066 0x1e24090400d805e))))))) (q (q (q (q (q (q (w 0x7ec0718025852a 0xff408686af09a6 0xbc063800d005f 0xbe14b85ea801b) (w 0x1942006c7e30019 0x26c3eb4033809a 0xa54059404d80a2 0xbe01785f880a3)) (q (w 0x7ec034c4110bb5 0x2ca050c3fd0137 0x29627e829509e6 0x28606982630142) (w 0x1bda052c0a504c5 0xbc12a824107ae 0x27c2fc85eb0b92 0x2840fd858f0822))) (q (q (w 0x13f2006c00d07fa 0x39421a402f80a2 0x160f6800480a3 0x27e01b80410d1d) (w 0x17542ef82ad0bb9 0x1e4c06780328143 0xce35b87270942 0x2ce220865502a1)) (q (w 0x6ba05bc3850399 0x16439e40c18dce 0x56247801480b3 0x3341c284090995) (w 0x102406684c6818f 0x3042ea40c98a5a 0x6ba060c00d0bae 0x15e406340cf873e)))) (q (q (q (w 0x2c043809e818f 0x10040d78283000e 0x40401940078502 0xca005c6e309ca) (w 0xca043c60d0f56 0xbac07d409f80ea 0x34e262864b06ba 0x9ca06ac1050271)) (q (w 0x72408d875700c6 0x33435340638532 0x38e31a852d0a46 0x7606a801d016d) (w 0x14b4071801f018d 0xacc0c182b0803f 0x7c00e84e4816f 0x12942eb8671073e))) (q (q (w 0x14b42bc85310a9e 0x340da84a9037e 0x3042ef830d0856 0x1e3200ec5d3035e) (w 0x7e0df8417036a 0x1e1c37c80710bad 0x740d780f9001a 0x10fc0538444803b)) (q (w 0x1c623686690882 0x1482060c39f0371 0x61c17e40c78f56 0x110c060875081e7) (w 0x13940f681ef0f56 0x382060c11d073e 0x1a8a070c1ef0ea2 0x3ee0f5825508d6))))) (q (q (q (q (w 0x187a080c28109e9 0x14fc0dc409f813e 0x1d5403a86350e62 0x4260db81b50f36) (w 0x1392086c19f0461 0x44e31a810f8a7e 0x156427d823b02c6 0x178c1428651053e)) (q (w 0x17e430b85fb0bfa 0x72c3d180328237 0x1b9430f825f0632 0x4343254033848e) (w 0x6d43aa86350aa6 0xcc38285dd0f36 0xce00e82470bbe 0x8d4081817f0349))) (q (q (w 0x18f409880b90892 0x2fc08d85870ca2 0x17d42fd85fd028e 0x74123800d0066) (w 0x80c0fc836e8067 0x152401c805e8173 0x1e6c35a84110eb2 0xdf406440398172)) (q (w 0x784171829b0532 0x80c00a405f89fe 0x742ed40158046 0xe633580388047) (w 0x8c01c87410e09 0x74286800d0172 0x15c02e40398066 0xa6c08c80e3003e)))) (q (q (q (w 0x195c14684f9036e 0x17240da80750892 0x7e30786210c06 0x1d43b5821f0e61) (w 0x12cc258841509ee 0x153400a85ee80af 0x18ac00f80cb00ae 0x343a0849d0066)) (q (w 0x42401c801d0a2a 0x18ac00f87410a2a 0x56006801d0072 0x45c0dc87350bed) (w 0x13ec3ca85330a7e 0x13e402ec44700ea 0x1ca05fc6130b9a 0x146402885710706))) (q (q (w 0x1124339801b00c6 0x1054209823d0dca 0x175c11e805f0212 0x18ac00f8015017e) (w 0x139c006801d0072 0x7e03f81b8802b 0x10c0d581eb0ac9 0x19c420a841309f6)) (q (w 0x170427c8039813a 0x17f420f80cb0172 0x3400a85f50bf2 0x56019801d0a1a) (w 0x7a2019c6a9018d 0x177414c802502c2 0x104c20a865f09f6 0x4ac0f440258046)))))) (q (q (q (q (q (w 0x13ec14c87ab005a 0x3cc2e28449046a 0x1f0a028c611030e 0x1742de405780ae) (w 0x104c20a805100ae 0x3401180250c56 0x8ec0b1810e804b 0x6ac299856503d2)) (q (w 0x12b42238449100e 0x105401285f50bf6 0x1a400680230826 0x1392011c7b7003a) (w 0x1d4012c10701c2 0x1c12019c0330f56 0xf72028c60f030e 0xa04127820303f2))) (q (q (w 0x144a02bc489009a 0x138c0f981f10ede 0x7d417580e480bb 0x5f40a18129016e) (w 0xc08a865480bf 0x4a4316805e8007 0xa429f80030b56 0x13940fc82930406)) (q (w 0x14642b8852d0aae 0x98402e8413082a 0x4842ed85d10f2a 0x130401180570bae) (w 0x163c00e800d002a 0x174c00a802300ae 0x1274101802a80af 0x1202ec48909f6)))) (q (q (q (w 0x1cc4272811f056a 0x18d400f80750a7e 0xa642de866b0a62 0x176c3cd85d700ba) (w 0x3400e80570c56 0x44a002c023002a 0x174a00ac66b00ea 0x3ec2de4005800a)) (q (w 0x12cc31a85d10a72 0x176c17d879b0cca 0x15c00281210ba6 0x160118455003a) (w 0x175c00fc0cb0bb5 0x1400e800d0047 0x14140038100800b 0x1e201800500b6))) (q (q (w 0x34a006c46f010d 0x17740f381ad0942 0x131c0c0800a803b 0x172c1d3819d0dc6) (w 0x17442ac801c8017 0x1c2eb82f70832 0xff42ef842b035e 0x2c00685dc800f)) (q (w 0x5cc2ef8007046a 0x33c2eb4007800e 0x1402d83fd000e 0x1c04d8586800f) (w 0x1882005c005008a 0xbc208870f0dd6 0x1413d80070dfa 0x1a417b400d83f6))))) (q (q (q (q (w 0x173407585c2803b 0x3ac2ce402f8b92 0xbc0e285a50b42 0x5c4023402f8bae) (w 0x80c0fc848f0052 0x1a642ea4045800a 0x16f42ac8014808f 0x10542e885df0bae)) (q (w 0xbdc37c80090bb6 0x1c005802f008a 0x4b406585d6802b 0x30a017c0070016) (w 0x7e40448029006e 0x2c00c844f0406 0xbc0028015044e 0x1a2200ac00b0142))) (q (q (w 0x1414585370216 0x175c00f8044805f 0xe200fc00b000e 0xaac2f785bf094a) (w 0x1d40b34037800a 0x13dc037824304b2 0x16f401685550072 0x105400282ab0ab2)) (q (w 0x1be42ed80370826 0x252016c0070012 0x149c29d85430dae 0x177c2ac85bd005a) (w 0x105420985d7006e 0x742ed845505ee 0x1c0058009003e 0x17243d5809e803b)))) (q (q (q (w 0x7e310861f04be 0x91c00282ab0071 0x175c00f802d8b0e 0x2c004801d046a) (w 0x177a00fc5bd000e 0x176c2de85d7005a 0x76003800b003a 0x13f420886570c41)) (q (w 0x10431d8295008a 0x1c005802f0d12 0x76002801d044e 0x129422480d50085) (w 0x17442ac85310a9e 0x176c20984150bae 0xbdc005830d0286 0x177c0038015003a))) (q (q (w 0x1c3c0208122802b 0x8a00ec0050c76 0x1d42016c007014a 0xd6402484430de6) (w 0x16ac02a811d01ce 0x1b242eb85bd0b2e 0x1c05280150bb6 0x93c15b822a805f)) (q (w 0x7e401481710e1e 0x1413d80b90406 0xdc01785de806f 0x6a2016c0a5005a) (w 0x165c2d5805503aa 0x5400685d70b7a 0x9ec381801c805f 0x104431086eb000a)))))))) (q (q (q (q (q (q (q (w 0xb4006802f006e 0x70c2de400d800e 0x177c00a800d0bba 0xa540d38650803b) (w 0x142ee87270942 0x362ef801d001a 0x8f400d853f00b1 0x129432b86710006)) (q (w 0x15bc31a85970b56 0x1d5414f85590a62 0x17442ed800b0bae 0x177c0038015001a) (w 0x1140a285da8007 0x2cc2eb400b800e 0x4c2ca86410222 0x2c0018005003e))) (q (q (w 0xf4002400b8bbe 0x47c37a400d8006 0x1d5403a873104b2 0x175c29d8559053e) (w 0x176c00685d10b7a 0x36003800b0012 0x17742e8853b0065 0x10440fd85d70b7a)) (q (w 0x242ed800d0b0e 0x176a006c00b000e 0x24c0024007800e 0x10d405780cc802b) (w 0xe0c296843f076a 0x17542ac829f05d2 0x543aa85d10bae 0xc00680130016)))) (q (q (q (w 0xe2ef8007000a 0x1e074849504c9 0x1da005c1c50b2d 0xe7c13883af05d2) (w 0x140b281af0bae 0x8b40bd400d8006 0x3200ac00501ee 0x1400180150d2a)) (q (w 0x2c37385c2801b 0x32c2e4400b8bae 0x3a42368046802b 0x175c00280030a06) (w 0x7440ad400b8016 0x140f2844d0a06 0x540f780708037 0x1427286f9016a))) (q (q (w 0x1440068003073e 0x2c00d844d001a 0x70405e40158006 0x1964177829d0062) (w 0x794226850303a2 0x54132401d800a 0x2c00d801d092a 0x972005c003001a)) (q (w 0x2c01180050022 0x1434a8003001a 0x3b4002400b8006 0x1a005c0030016) (w 0x8c003c0050a06 0x1400186950006 0x1434a8002801b 0x16f406085d68023))))) (q (q (q (q (w 0x1c00585ab0bba 0xc002800d00b6 0x3e400140058022 0x1482001c005001a) (w 0x1482002c781011a 0x9b41378215004a 0xc2f0400780ea 0x16f400480070017)) (q (w 0x25c389804c800f 0x1e00385d68013 0x36309800301a1 0xa82008c1dd0069) (w 0x20200ac50701ea 0xe6410c401b801e 0x1f5a00fc3ff003b 0x78c00e827703b2))) (q (q (w 0x763e583fb091a 0x193c27d82370349 0x4cc21f856909d6 0x112427c8153026a) (w 0x11cc2e585a90f86 0x1b4434e85b68047 0x8e005802308e6 0x4200fc507003d)) (q (w 0x1f5c26c84db0722 0x31412840118a0e 0x1b6c008402584da 0x943eb801f08a6) (w 0x99c2e9401f851a 0x6ca00fc007003e 0x16f400f80258006 0x4200fc00b0046)))) (q (q (q (w 0x11d4005402388a6 0x6f439e877e805b 0x12043a6828d0ebe 0x4fc1cb81b0805f) (w 0xa542e883ff0ff6 0x31420c87d709fa 0xbc2de826f037a 0x1e414681e50a0e)) (q (w 0x7c0058007032e 0x142e9401f805a 0x163d0875f00f2 0x2da016c7810155) (w 0x1ddc14d87810332 0x1e843af8079005a 0x7c00281968063 0x16012800b000e))) (q (q (w 0x36c0c9819502b1 0x1e004824b00fa 0x105427e82ab0131 0x1e842ed826f0156) (w 0x16f400280790db2 0x1e6c2e9401f8016 0x17e2019c0790156 0x2c137803304ce)) (q (w 0x1e43cd802c8067 0xcc2e785c90b82 0x1600f80050006 0x185200fc0030c15) (w 0xc313402d8006 0xde00181d68067 0x37a01cc00301f9 0xc100403d8006)))))) (q (q (q (q (q (w 0x10e00180ac8083 0x96a022c003009d 0x82401440038006 0x108c05d4029840e) (w 0x11e07885070732 0x141c1fd829103b1 0xa7c055404981e2 0x53c000404d8902)) (q (w 0x13e0fb80048003 0x146002820900d5 0x1d34026c04d0bb5 0x174202ac00b0ba2) (w 0x2c02a8197005e 0x2c4054852c80ab 0x1e84274866b09da 0xdc2f385eb0982))) (q (q (w 0x1f5c26e4037809e 0xda02bc46d08e6 0xaac02a8079009a 0x15c15f808e806f) (w 0xf2c1cc8047087a 0x140e984730a0e 0x141c114808e809b 0x28c3ac4059800a)) (q (w 0x23a02dc04f09da 0x142838473044e 0x1df4033831080bb 0xba432a85ab022a) (w 0x1642cb805d0baa 0x13a4239867b009a 0x177c215875f005e 0x15433d85d10bae)))) (q (q (q (w 0x19842e9402f806e 0xbe005802f0ba2 0x167a01bc04f0275 0x1ac002404d8076) (w 0x13b405183b480ab 0x4c0024059809e 0x17e01b860e80bb 0x18400240638076)) (q (w 0x16c4112859e80c3 0xf4111804080cf 0x1413a8006807b 0x10a020c02f000f) (w 0x102019c0330f4e 0x10e155847500c6 0x4f416282a50115 0x1ec02180f70a0e))) (q (q (w 0xbc320822904ea 0x1040194043800a 0xb40178275008a 0x17401c8005003e) (w 0x19041148043005a 0x162019c005005e 0xbc11a848305d2 0xaac27684e90316)) (q (w 0x1904009800d04fa 0x360028033005e 0x7c01c87a70ca9 0xb411482750026) (w 0x140178641001a 0x9fc2458082801b 0xaa009c1770416 0x12740c6845f00c2))))) (q (q (q (q (w 0xa9c27d815901ba 0x1f412582950cce 0xbc00486c7049e 0x140048012803f) (w 0x11d40178009803e 0x2aa00fc00d0027 0x174c015c1bf04d6 0x13a400684ed0316)) (q (w 0x12006c00b003e 0x9d4002401f844e 0xce02787d4805b 0x1201cc22f0009) (w 0xfc002404181fe 0x5e00b8004807f 0x12021c5290009 0x48c002404581de))) (q (q (w 0x16606b8004809f 0x92002c0850009 0x104014400d801a 0xc42fe4029805e) (w 0x340148051007a 0x572014c4730286 0x36c00c80590afa 0xb740a08065060a)) (q (w 0x140e382f30656 0x7940228055009e 0x104006802d003e 0x1f2c2fc4005805e) (w 0x1040a18031006e 0x11b4002802f08e6 0x1f9a00cc4730052 0x11b400c800d000a)))) (q (q (q (w 0x88c018400588e6 0x11e400285de8033 0x1c012400589d2 0xd0c02d401f805e) (w 0x8d427683af0316 0x7c014c39f005e 0x7e00285d70556 0xc615181750085)) (q (w 0x7e23a801f09d1 0x22014c02909d1 0x17d2004c02f003e 0x66006859f0032) (w 0x4142b782d50895 0x149435f84e505ca 0x1e04025834300a6 0xec0148759095e))) (q (q (w 0xe7c27684e90316 0x50c26080090032 0x11d4012801f000a 0x1d841678000800b) (w 0x8428b85770a86 0x9a43ac84e90686 0xa427683af04d6 0x61cf802f046a)) (q (w 0x5a004c5070039 0x9c1a4835308fe 0x2401140038006 0xdc2da40098092) (w 0x168400d8604802f 0x13a42418033006e 0x1b2400b802f046a 0xcc0538003001a))))))) (q (q (q (w 0x13b423680090906 0xaac11a800709d2 0xe2001c005005e 0x94c0c880d909a6) (w 0xbc27484ed08da 0x17a001c003000a 0x2040de40098002 0x18040628417001e)) (q (w 0x13400880670b62 0x2400684530002 0x1422a80030556 0x1b415f803e801f) (w 0xd402b843d0122 0x11c1cc83cb0fae 0x13b4236818b001e 0x141c018800d09d2))) (q (w 0xaac0038009002a 0xb400284550006 0x1e0098005805e 0x62c000802b0be9) (w 0x1400384e909da 0x11d4012800308aa 0x16 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u60 := (R (R (R Z4074 u27 27) u91 91) u124 124)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2418934 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1292 u58 58) u154 154),(R u110 Z2369 110),Z4102⟩,⟨(R (R Z553 u44 44) u140 140),Z1514,Z2768,(R (R Z553 u44 44) u140 140)⟩,⟨(R u1 Z800 1),(R u51 Z1749 51),Z3304,(R u1 Z800 1)⟩,⟨(R u6 Z1069 6),Z2025,Z3754,(R u6 Z1069 6)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u60 Z1393 60),(R u107 Z2413 107),Z4143⟩,⟨(R Z628 u69 69),(R Z1555 u27 27),(R u63 Z2808 63),(R Z628 u69 69)⟩,⟨(R Z866 u2 2),Z1848,Z3372,(R Z866 u2 2)⟩,⟨(R u7 Z1118 7),(R u57 Z2072 57),Z4024,(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1451 u61 61) u157 157),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u65 Z399 65)⟩,⟨(R u110 (R u70 Z677 70) 110),Z1634,Z2859,(R u110 (R u70 Z677 70) 110)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R u6 Z1921 6),Z3443,(R (R (R Z950 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1156 71),(R u107 Z2214 107),Z4050,(R u71 Z1156 71)⟩⟩,⟨⟨Z453,Z1491,Z2742,Z453⟩,⟨(R u71 Z732 71),(R u50 Z1696 50),Z2911,(R u71 Z732 71)⟩,⟨Z1004,(R u7 Z1973 7),Z3598,Z1004⟩,⟨Z1202,(R u110 Z2304 110),(R (R Z4075 u27 27) u91 91),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1318 u89 89) u122 122),(R u110 Z2377 110),Z4109⟩,⟨Z574,Z1519,Z2781,Z574⟩,⟨(R u65 Z821 65),(R u107 Z1783 107),(R (R Z3311 u124 124) u127 127),(R u65 Z821 65)⟩,⟨(R u6 Z1076 6),(R Z2035 u8 8),Z3813,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1413,(R Z2432 u127 127),Z4163⟩,⟨(R u6 Z635 6),(R (R Z1586 u91 91) u127 127),(R u63 Z2814 63),(R u6 Z635 6)⟩,⟨Z882,(R Z1875 u5 5),Z3378,Z882⟩,⟨(R u7 Z1126 7),(R Z2086 u43 43),Z4032,(R u7 Z1126 7)⟩⟩,⟨⟨Z424,(R (R Z1476 u89 89) u125 125),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z424⟩,⟨(R u7 Z695 7),Z1638,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z695 7)⟩,⟨(R (R Z973 u52 52) u148 148),(R u110 (R u70 Z1940 70) 110),Z3472,(R (R Z973 u52 52) u148 148)⟩,⟨Z1172,(R u107 Z2253 107),Z4055,Z1172⟩⟩,⟨⟨Z463,Z1496,(R (R Z2751 u113 113) u125 125),Z463⟩,⟨Z755,(R u50 Z1707 50),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z755⟩,⟨Z1032,(R u71 Z1988 71),Z3613,Z1032⟩,⟨(R Z1212 u72 72),(R u110 Z2356 110),Z4081,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1375,(R u63 Z2385 63),Z4118⟩,⟨Z579,Z1525,Z2788,Z579⟩,⟨Z845,(R (R (R Z1823 u44 44) u52 52) u164 164),Z3318,Z845⟩,⟨(R u70 Z1091 70),Z2045,Z3854,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1424 u91 91) u124 124),(R (R (R Z2459 u46 46) u64 64) u176 176),(R u71 Z312 71)⟩,⟨(R u6 Z647 6),(R (R Z1610 u64 64) u160 160),(R u63 (R u51 Z2823 51) 63),(R u6 Z647 6)⟩,⟨Z898,Z1892,Z3385,Z898⟩,⟨(R u71 Z1139 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z4037,(R u71 Z1139 71)⟩⟩,⟨⟨Z433,(R (R Z1480 u89 89) u125 125),(R (R (R Z2695 u114 114) u115 115) u124 124),Z433⟩,⟨(R u71 Z714 71),(R u1 Z1649 1),Z2896,(R u71 Z714 71)⟩,⟨Z981,(R u70 Z1947 70),Z3505,Z981⟩,⟨(R Z1186 u8 8),Z2264,(R (R Z4063 u27 27) u91 91),(R Z1186 u8 8)⟩⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z1502,Z2757,(R (R (R Z500 u3 3) u27 27) u43 43)⟩,⟨Z775,Z1721,(R u110 Z3198 110),Z775⟩,⟨Z1039,(R u71 Z2000 71),Z3651,Z1039⟩,⟨(R u57 Z1234 57),(R u110 Z2360 110),Z4088,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1389,(R u63 Z2398 63),Z4135⟩,⟨Z619,(R u63 Z1543 63),(R Z2801 u114 114),Z619⟩,⟨Z856,Z1837,Z3328,Z856⟩,⟨(R u70 Z1102 70),Z2054,Z4018,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1431,(R u110 Z2472 110),(R u1 Z373 1)⟩,⟨(R u70 Z667 70),Z1623,(R (R Z2853 u115 115) u127 127),(R u70 Z667 70)⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1902 u69 69),Z3413,(R (R Z919 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),(R u110 Z2156 110),Z4044,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1486,(R (R (R Z2721 u49 49) u61 61) u181 181),(R Z442 u2 2)⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z2906,(R u71 Z726 71)⟩,⟨Z999,(R u7 Z1965 7),Z3546,Z999⟩,⟨Z1193,(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R Z4068 u27 27) u91 91),Z1193⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1510,(R u50 Z2764 50),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z787 u72 72),(R (R Z1743 u66 66) u114 114),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z787 u72 72)⟩,⟨(R Z1051 u69 69),Z2011,Z3689,(R Z1051 u69 69)⟩,⟨Z1275,(R u110 Z2365 110),Z4094,Z1275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1293 u58 58) u154 154),(R u110 Z2371 110),Z4104⟩,⟨Z554,Z1516,(R u50 Z2770 50),Z554⟩,⟨(R u1 Z804 1),(R (R Z1768 u3 3) u43 43),Z3305,(R u1 Z804 1)⟩,⟨(R u6 Z1071 6),Z2028,Z3756,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 Z277 70),(R u60 Z1394 60),(R u107 Z2415 107),Z4145⟩,⟨(R Z630 u69 69),Z1562,Z2809,(R Z630 u69 69)⟩,⟨Z872,Z1849,Z3373,Z872⟩,⟨(R u7 Z1120 7),(R u57 Z2074 57),Z4027,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1454 u61 61) u157 157),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u65 Z405 65)⟩,⟨(R u110 (R u70 Z679 70) 110),Z1635,Z2862,(R u110 (R u70 Z679 70) 110)⟩,⟨Z951,(R u6 Z1924 6),Z3446,Z951⟩,⟨Z1158,(R u123 (R u107 Z2216 107) 123),Z4051,Z1158⟩⟩,⟨⟨Z457,Z1492,(R (R Z2747 u113 113) u125 125),Z457⟩,⟨Z739,Z1698,(R u57 Z2928 57),Z739⟩,⟨Z1022,(R u7 Z1976 7),Z3602,Z1022⟩,⟨Z1204,(R u110 Z2306 110),Z4077,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1319 u89 89) u122 122),(R u110 Z2379 110),Z4111⟩,⟨Z576,Z1520,Z2782,Z576⟩,⟨(R u65 Z824 65),(R (R Z1795 u67 67) u115 115),(R (R Z3313 u124 124) u127 127),(R u65 Z824 65)⟩,⟨(R u6 Z1077 6),Z2038,Z3816,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 Z296 7),Z1415,Z2435,(R u7 Z296 7)⟩,⟨(R u6 Z638 6),Z1587,(R u63 Z2815 63),(R u6 Z638 6)⟩,⟨(R (R Z894 u66 66) u114 114),Z1884,Z3380,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),Z2117,(R (R Z4033 u27 27) u91 91),(R u7 Z1127 7)⟩⟩,⟨⟨Z425,(R (R Z1477 u89 89) u125 125),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z425⟩,⟨(R u7 Z700 7),Z1639,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z700 7)⟩,⟨(R (R Z975 u52 52) u148 148),(R u70 Z1941 70),Z3488,(R (R Z975 u52 52) u148 148)⟩,⟨Z1178,(R u107 Z2254 107),Z4058,Z1178⟩⟩,⟨⟨Z466,Z1497,(R (R Z2752 u113 113) u125 125),Z466⟩,⟨Z758,(R u50 Z1710 50),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z758⟩,⟨Z1034,(R u71 Z1993 71),Z3633,Z1034⟩,⟨(R u57 Z1223 57),(R u110 Z2357 110),Z4082,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1386,(R u63 Z2390 63),Z4119⟩,⟨(R Z601 u5 5),Z1526,Z2793,(R Z601 u5 5)⟩,⟨Z847,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3319,Z847⟩,⟨(R u70 Z1093 70),Z2048,Z3866,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1426 u91 91) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u71 Z313 71)⟩,⟨(R u6 Z650 6),(R (R Z1612 u64 64) u160 160),(R u63 (R u51 Z2824 51) 63),(R u6 Z650 6)⟩,⟨(R u51 Z902 51),Z1895,Z3386,(R u51 Z902 51)⟩,⟨(R u71 Z1142 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4039,(R u71 Z1142 71)⟩⟩,⟨⟨Z434,Z1481,(R (R (R Z2697 u114 114) u115 115) u124 124),Z434⟩,⟨(R u71 Z717 71),(R u1 Z1653 1),Z2902,(R u71 Z717 71)⟩,⟨Z990,(R u110 (R u70 Z1949 70) 110),Z3519,Z990⟩,⟨(R Z1187 u8 8),Z2267,(R (R Z4064 u27 27) u91 91),(R Z1187 u8 8)⟩⟩,⟨⟨Z501,Z1506,(R u50 Z2758 50),Z501⟩,⟨Z777,Z1724,(R u110 Z3200 110),Z777⟩,⟨Z1043,(R u71 Z2002 71),Z3663,Z1043⟩,⟨(R u57 Z1235 57),(R u110 Z2361 110),Z4090,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u60 Z1390 60),(R Z2404 u43 43),Z4136⟩,⟨Z622,(R u63 Z1544 63),(R Z2804 u114 114),Z622⟩,⟨(R u50 Z858 50),Z1839,Z3351,(R u50 Z858 50)⟩,⟨(R u70 Z1103 70),(R Z2059 u72 72),Z4019,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z376 1),Z1439,(R u110 Z2476 110),(R u1 Z376 1)⟩,⟨(R u110 (R u70 Z668 70) 110),Z1627,(R (R Z2854 u115 115) u127 127),(R u110 (R u70 Z668 70) 110)⟩,⟨Z925,(R u6 Z1912 6),Z3415,Z925⟩,⟨(R u71 Z1152 71),(R u110 Z2161 110),Z4046,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1487,(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z443 u2 2)⟩,⟨(R u71 Z727 71),(R u65 Z1679 65),Z2907,(R u71 Z727 71)⟩,⟨Z1001,(R u7 Z1967 7),Z3550,Z1001⟩,⟨Z1194,(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R Z4069 u27 27) u91 91),Z1194⟩⟩,⟨⟨Z527,Z1511,(R u50 Z2765 50),Z527⟩,⟨Z792,(R (R Z1744 u66 66) u114 114),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z792⟩,⟨(R Z1053 u69 69),Z2016,Z3696,(R Z1053 u69 69)⟩,⟨Z1277,(R u110 Z2366 110),Z4097,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1295 u58 58) u154 154),(R u110 Z2372 110),Z4105⟩,⟨Z555,Z1517,(R u50 Z2771 50),Z555⟩,⟨(R u1 Z806 1),(R u107 Z1774 107),Z3306,(R u1 Z806 1)⟩,⟨(R u6 Z1073 6),(R Z2033 u8 8),Z3810,(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 Z278 70),(R u60 Z1395 60),(R u107 Z2419 107),Z4158⟩,⟨(R Z631 u69 69),Z1563,(R u63 (R u51 Z2811 51) 63),(R Z631 u69 69)⟩,⟨Z873,Z1850,Z3375,Z873⟩,⟨(R u7 Z1122 7),(R u57 Z2081 57),Z4028,(R u7 Z1122 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1457,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R (R Z417 u89 89) u105 105)⟩,⟨Z686,Z1636,(R (R (R Z2880 u52 52) u64 64) u184 184),Z686⟩,⟨Z952,(R u70 Z1935 70),Z3469,Z952⟩,⟨Z1163,(R u107 (R Z2218 u105 105) 107),Z4052,Z1163⟩⟩,⟨⟨Z459,Z1493,(R (R Z2748 u113 113) u125 125),Z459⟩,⟨Z749,(R u50 Z1701 50),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z749⟩,⟨(R Z1025 u5 5),(R u7 Z1977 7),Z3610,(R Z1025 u5 5)⟩,⟨Z1207,(R u110 Z2311 110),Z4078,Z1207⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1320 u89 89) u122 122),(R u110 Z2381 110),Z4114⟩,⟨Z577,Z1522,Z2783,Z577⟩,⟨(R u65 Z830 65),Z1799,(R (R Z3315 u124 124) u127 127),(R u65 Z830 65)⟩,⟨(R u70 Z1086 70),Z2042,Z3817,(R u70 Z1086 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1418,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z641 6),Z1595,(R u63 (R u51 Z2817 51) 63),(R u6 Z641 6)⟩,⟨(R (R Z895 u66 66) u114 114),Z1886,Z3382,(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),Z2126,Z4034,(R u7 Z1129 7)⟩⟩,⟨⟨Z428,(R Z1478 u125 125),Z2692,Z428⟩,⟨(R u7 Z701 7),(R u1 Z1644 1),Z2890,(R u7 Z701 7)⟩,⟨(R (R Z977 u52 52) u148 148),(R u70 Z1944 70),Z3491,(R (R Z977 u52 52) u148 148)⟩,⟨Z1181,(R u107 Z2256 107),Z4059,Z1181⟩⟩,⟨⟨(R Z469 u66 66),Z1499,Z2753,(R Z469 u66 66)⟩,⟨(R Z760 u8 8),(R Z1715 u2 2),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R Z760 u8 8)⟩,⟨Z1035,(R u71 Z1994 71),Z3644,Z1035⟩,⟨(R u57 Z1225 57),(R u110 Z2358 110),Z4085,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨Z187,Z1387,(R u63 Z2392 63),Z4121⟩,⟨(R Z602 u5 5),Z1534,Z2794,(R Z602 u5 5)⟩,⟨(R u50 Z849 50),Z1828,Z3320,(R u50 Z849 50)⟩,⟨(R u70 Z1095 70),Z2049,Z3868,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1428,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z661 70),(R (R Z1613 u64 64) u160 160),Z2835,(R u70 Z661 70)⟩,⟨(R u51 Z905 51),(R Z1900 u69 69),Z3388,(R u51 Z905 51)⟩,⟨(R u71 Z1144 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z4040,(R u71 Z1144 71)⟩⟩,⟨⟨Z437,Z1482,Z2700,Z437⟩,⟨(R u71 Z721 71),(R u1 Z1655 1),Z2903,(R u71 Z721 71)⟩,⟨Z992,(R u110 (R u70 Z1951 70) 110),Z3524,Z992⟩,⟨Z1190,Z2276,(R (R Z4065 u27 27) u91 91),Z1190⟩⟩,⟨⟨(R u107 Z504 107),Z1508,(R u50 Z2759 50),(R u107 Z504 107)⟩,⟨Z781,Z1730,(R (R Z3206 u122 122) u125 125),Z781⟩,⟨Z1045,(R u71 Z2004 71),Z3668,Z1045⟩,⟨(R Z1237 u27 27),(R u110 Z2362 110),Z4091,(R Z1237 u27 27)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u60 Z1391 60),(R u107 Z2409 107),Z4138⟩,⟨Z625,(R u63 Z1549 63),Z2806,Z625⟩,⟨(R u50 Z860 50),Z1846,Z3352,(R u50 Z860 50)⟩,⟨Z1105,(R Z2061 u72 72),Z4020,Z1105⟩⟩,⟨⟨(R u1 Z377 1),Z1440,Z2486,(R u1 Z377 1)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1629,(R (R Z2857 u115 115) u127 127),(R u110 (R u70 Z674 70) 110)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u6 Z1915 6),Z3417,(R (R (R Z948 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1153 71),(R (R Z2167 u105 105) u122 122),(R (R Z4048 u27 27) u91 91),(R u71 Z1153 71)⟩⟩,⟨⟨Z450,Z1488,(R (R (R Z2726 u49 49) u61 61) u181 181),Z450⟩,⟨(R u71 Z729 71),(R (R Z1687 u105 105) u113 113),Z2909,(R u71 Z729 71)⟩,⟨Z1002,(R u7 Z1968 7),Z3553,Z1002⟩,⟨Z1198,(R (R (R Z2300 u46 46) u61 61) u173 173),(R (R Z4072 u27 27) u91 91),Z1198⟩⟩,⟨⟨Z538,Z1512,(R u50 Z2766 50),Z538⟩,⟨(R u1 Z795 1),(R (R Z1745 u66 66) u114 114),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z795 1)⟩,⟨Z1057,Z2019,Z3697,Z1057⟩,⟨Z1283,(R u110 Z2367 110),Z4098,Z1283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1317 u89 89) u122 122),(R u110 Z2374 110),Z4108⟩,⟨Z560,Z1518,Z2777,Z560⟩,⟨(R (R Z814 u49 49) u145 145),(R u107 Z1777 107),Z3310,(R (R Z814 u49 49) u145 145)⟩,⟨(R u6 Z1074 6),(R Z2034 u8 8),Z3811,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1412,(R u107 Z2421 107),Z4160⟩,⟨Z633,(R (R Z1585 u91 91) u127 127),(R u51 Z2813 51),Z633⟩,⟨Z876,(R Z1874 u5 5),Z3376,Z876⟩,⟨(R u7 Z1124 7),(R u57 Z2083 57),Z4030,(R u7 Z1124 7)⟩⟩,⟨⟨Z421,Z1468,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z421⟩,⟨(R u7 Z694 7),Z1637,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z694 7)⟩,⟨(R Z972 u148 148),(R u70 Z1938 70),Z3470,(R Z972 u148 148)⟩,⟨Z1168,(R u107 Z2251 107),Z4054,Z1168⟩⟩,⟨⟨Z460,Z1494,(R Z2750 u125 125),Z460⟩,⟨Z752,Z1704,Z3158,Z752⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),Z3611,(R Z1027 u5 5)⟩,⟨(R Z1210 u72 72),(R (R Z2328 u105 105) u125 125),Z4079,(R Z1210 u72 72)⟩⟩⟩,⟨⟨⟨Z161,(R Z1321 u122 122),Z2382,Z4115⟩,⟨Z578,Z1523,Z2787,Z578⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1820 u44 44) u52 52) u164 164),Z3317,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1089 70),Z2043,Z3823,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1423 u91 91) u124 124),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R u71 Z311 71)⟩,⟨(R u6 Z644 6),(R (R Z1609 u64 64) u160 160),(R u63 Z2820 63),(R u6 Z644 6)⟩,⟨(R (R Z896 u66 66) u114 114),Z1890,Z3384,(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1130 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z4035,(R u7 Z1130 7)⟩⟩,⟨⟨Z431,(R (R Z1479 u89 89) u125 125),(R (R (R Z2694 u114 114) u115 115) u124 124),Z431⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),Z2892,(R u7 Z706 7)⟩,⟨Z978,(R u110 (R u70 Z1946 70) 110),Z3501,Z978⟩,⟨(R Z1184 u8 8),(R u107 Z2258 107),Z4061,(R Z1184 u8 8)⟩⟩,⟨⟨(R Z472 u66 66),Z1500,(R u50 Z2754 50),(R Z472 u66 66)⟩,⟨Z771,Z1720,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z771⟩,⟨Z1037,(R u71 Z1997 71),Z3645,Z1037⟩,⟨(R u57 Z1226 57),(R u110 Z2359 110),Z4086,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u60 Z1388 60),(R u63 Z2396 63),Z4132⟩,⟨Z616,(R u63 Z1538 63),(R Z2800 u114 114),Z616⟩,⟨(R u50 Z854 50),Z1831,Z3321,(R u50 Z854 50)⟩,⟨(R u70 Z1100 70),Z2051,(R (R Z4017 u27 27) u91 91),(R u70 Z1100 70)⟩⟩,⟨⟨Z368,Z1430,Z2470,Z368⟩,⟨(R u70 Z664 70),Z1620,Z2836,(R u70 Z664 70)⟩,⟨(R u51 Z911 51),(R Z1901 u69 69),Z3390,(R u51 Z911 51)⟩,⟨(R u71 Z1148 71),(R u110 Z2154 110),Z4043,(R u71 Z1148 71)⟩⟩,⟨⟨Z440,Z1485,Z2703,Z440⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),Z2904,(R u71 Z723 71)⟩,⟨Z998,Z1958,Z3545,Z998⟩,⟨Z1191,Z2289,(R (R Z4066 u27 27) u91 91),Z1191⟩⟩,⟨⟨(R u107 Z507 107),Z1509,(R u50 Z2760 50),(R u107 Z507 107)⟩,⟨Z784,(R (R Z1742 u66 66) u114 114),(R u63 Z3231 63),Z784⟩,⟨Z1048,Z2005,Z3670,Z1048⟩,⟨Z1269,(R u110 Z2363 110),Z4093,Z1269⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1392,Z2410,Z4142⟩,⟨(R Z627 u69 69),(R u63 Z1550 63),(R u51 Z2807 51),(R Z627 u69 69)⟩,⟨(R u50 Z863 50),Z1847,Z3353,(R u50 Z863 50)⟩,⟨(R u7 Z1116 7),(R u57 Z2070 57),Z4021,(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1450 u61 61) u157 157),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u65 Z396 65)⟩,⟨(R u70 Z676 70),Z1630,(R (R Z2858 u115 115) u127 127),(R u70 Z676 70)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R u6 Z1918 6),Z3425,(R (R (R Z949 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1155 71),(R u123 (R u107 Z2206 107) 123),Z4049,(R u71 Z1155 71)⟩⟩,⟨⟨Z451,Z1490,Z2736,Z451⟩,⟨(R u71 Z730 71),Z1693,Z2910,(R u71 Z730 71)⟩,⟨Z1003,(R u7 Z1971 7),Z3555,Z1003⟩,⟨Z1200,(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R Z4073 u27 27) u91 91),Z1200⟩⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z1513,Z2767,(R (R Z552 u44 44) u140 140)⟩,⟨(R u1 Z798 1),Z1746,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z798 1)⟩,⟨(R u6 Z1063 6),Z2022,Z3703,(R u6 Z1063 6)⟩,⟨(R (R Z1291 u58 58) u154 154),(R u110 Z2368 110),Z4100,(R (R Z1291 u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
