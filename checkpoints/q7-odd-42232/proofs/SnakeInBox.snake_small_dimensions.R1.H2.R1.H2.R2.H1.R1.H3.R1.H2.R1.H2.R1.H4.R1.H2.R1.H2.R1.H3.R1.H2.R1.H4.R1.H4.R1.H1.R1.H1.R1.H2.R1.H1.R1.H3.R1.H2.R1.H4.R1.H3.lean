import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2312359 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 141300197728441) (lf 6913024035)) (node (node (lf 647175) (lf 1187845) (lf 647175) (lf 647175)) (lf 3288719399) (lf 114912455614661) (lf 131957302050988)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 4362575925) (lf 12765570287955624935450) (lf 3195163))) (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 6644342851) (lf 131407143297191)) (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 12819226791) (lf 58829979623499) (lf 69826438291535)) (node (node (lf 50031738724379) (lf 16107044881) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 62127843418185) (lf 210015244501054)) (node (node (lf 106113677893785) (lf 128656283091016) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956087) (lf 14832853149) (lf 3309867))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 13758963909) (lf 61030211084331)) (node (node (lf 10134659219) (lf 10200743943) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 981897982156300482) (lf 140203773485263)) (node (node (lf 1286173) (lf 11274715176) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 1810629) (lf 3187075)) (node (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 14967070879) (lf 3359035))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315267629) (lf 118211393151171) (lf 1941613)) (node (node (lf 30238650327059) (lf 14630469639) (lf 30238650327059) (lf 30238650327059)) (lf 3691405347) (lf 14832738507) (lf 132507192074449)) (node (node (lf 14832345237) (lf 14630469684) (lf 14832345237) (lf 14832345237)) (lf 11584834533905444192282) (lf 14899929238) (lf 3260685)) (node (lf 56628540153895) (lf 35738356228145) (lf 14966988961) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 141300197695649) (lf 195720318304324)) (node (node (lf 1302673) (lf 10201636888) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 128107132035269) (lf 62129856929895)) (node (node (lf 84122774184073) (lf 12885426193) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 14027448519) (lf 203416228479026)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 122610245001371) (lf 3178789))) (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 13356277955) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 12175256455500821782594) (lf 132507192090855)) (node (node (lf 10404368998033204142098) (lf 92369177608216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 14027448521) (lf 140203773386943)) (node (node (lf 7084274890716363292816) (lf 126458199326806) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 1810589) (lf 3309873))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361715875) (lf 56630151028807) (lf 13355938164705535475786)) (node (node (lf 1220629) (lf 425991) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 6241394717) (lf 109962437656616) (lf 6241394717) (lf 6241394717)) (lf 105565532897448) (lf 14765555860) (lf 3293443)) (node (lf 3557138469) (lf 105015911309471) (lf 17114587343) (lf 3195197))) (node (node (node (lf 1286277) (lf 3506557) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 7896134315035445444742) (lf 7315742765)) (node (node (lf 84023517546408279848181766) (lf 15704342535) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 33538930286643) (lf 15906513101) (lf 141303419347153)) (node (node (lf 2214846487) (lf 17046683700) (lf 2214846487) (lf 2214846487)) (lf 104466222637226) (lf 712777) (lf 3211535)) (node (lf 88859811084653856798556166) (lf 11806208975238779568160) (lf 140752388325584) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 10920724719606218145828) (lf 9445602264933595545760) (lf 195720318058532)) (node (node (lf 1433735) (lf 1089588) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 936859236700815496) (lf 62129856897071)) (node (node (lf 101715094446217) (lf 14362001425) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 14966972619) (lf 25502253116)) (node (node (lf 8191210140627843104918) (lf 119859653066816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565801365676) (lf 120960977551514) (lf 3162407))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 1613893) (lf 128108608430249)) (node (node (lf 1543675923) (lf 15704563818) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 129206509478091) (lf 140203907735783)) (node (node (lf 120407060603027) (lf 105563317338136) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 16174948557) (lf 1153061708313116862)) (node (node (lf 3422855203) (lf 126458467762266) (lf 3422855203) (lf 3422855203)) (lf 96111964126363120197550110) (lf 69825364451407) (lf 3391797))) (node (node (node (lf 7379454313395251101828) (lf 3408249) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 131407546245323)) (node (node (lf 10182836931263069331460) (lf 12482723847) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 8855234388183685070992) (lf 7315497035) (lf 1974385)) (node (node (lf 10805813403) (lf 128654135607336) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 6376054855) (lf 3449251)) (node (lf 92370051022980) (lf 140200551833775) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 44535120453701) (lf 7584194605)) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (lf 33538930286629) (lf 8707854109071898132676) (lf 141303419314353)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (lf 104466155389082) (lf 1794139) (lf 3326223)) (node (lf 127004935774371) (lf 141300197744829) (lf 140752388227232) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 1597507) (lf 1612345298024710182)) (node (node (lf 1695919) (lf 12483338298) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 1044949476249731208) (lf 61030076833871)) (node (node (lf 828750302635278472) (lf 15435874321) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465954168982) (lf 16040845519) (lf 2089087)) (node (node (lf 10805829789) (lf 139650862661696) (lf 10805829789) (lf 10805829789)) (lf 1564735) (lf 6241869853) (lf 3457321))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 11953832472922519257092) (lf 128108541313192)) (node (node (lf 1812127763) (lf 17046741118) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 120410416439491) (lf 140203907735727)) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (lf 3825639449) (lf 5839151171) (lf 17249067201)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 12913148743045081579550) (lf 3359031))) (node (node (node (lf 368645) (lf 3539321) (lf 368645) (lf 368645)) (lf 4094009387) (lf 127007083520195) (lf 130857723322538)) (node (node (lf 702645114753925252) (lf 13422362631) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959857203) (lf 7315497029) (lf 1657386792527724592)) (node (node (lf 10805813397) (lf 12482723892) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 47834326425623) (lf 3211529)) (node (lf 30239321546787) (lf 9371810785588483047582) (lf 140202699579551) (lf 3522881))) (node (node (node (lf 385041) (lf 1105925) (lf 385041) (lf 385041)) (lf 15906218149) (lf 5436416069) (lf 892973)) (node (node (lf 118209782145171) (lf 11274616849) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608782356) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 51133398278171) (lf 3227925)) (node (lf 100617059360931) (lf 141300197744817) (lf 811075) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 106115557105825) (lf 7181459523)) (node (node (lf 385055) (lf 1089553) (lf 385055) (lf 385055)) (lf 4228259887) (lf 128106595147973) (lf 130307833036972)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 7449731143) (lf 811091)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 4362575917) (lf 12765561280206010400794) (lf 3277083))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 5033746499) (lf 130857454854342)) (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 16040452263) (lf 50033081278531) (lf 69826438291503)) (node (node (lf 50031738740763) (lf 16107315312) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 12396576851988690042896) (lf 141304358887647)) (node (node (lf 10805813401) (lf 131954818023496) (lf 10805813401) (lf 10805813401)) (lf 69823350956079) (lf 14832853197) (lf 3178801))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 918844288368394372) (lf 59930565173323)) (node (node (lf 10403094675) (lf 10201653272) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 1053955576194228418) (lf 140203773485231)) (node (node (lf 1946378261) (lf 100066832859176) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 14832672917) (lf 3195139)) (node (node (lf 3557072931) (lf 139654083887216) (lf 3557072931) (lf 3557072931)) (lf 140200686117039) (lf 14967038159) (lf 3391803))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 127007486173379) (lf 7584194667)) (node (node (lf 47832446984211) (lf 14630838362) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 15906480331) (lf 132507191877809)) (node (node (lf 14832607389) (lf 15435874356) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 14430027926) (lf 3293453)) (node (lf 56628540137507) (lf 35738222010417) (lf 17248805025) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (lf 31339370061863) (lf 141300197630113) (lf 195720318304292)) (node (node (lf 1433745) (lf 11274616837) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 114912455598217) (lf 69826572574827)) (node (node (lf 101715094462613) (lf 12886089792) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 14966989007) (lf 3080248)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 122060556427466) (lf 3195173))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 13624713411) (lf 130857387475110)) (node (node (lf 1450129) (lf 15435874309) (lf 1450129) (lf 1450129)) (lf 62125695688745) (lf 12175328513094859710530) (lf 140203907735787)) (node (node (lf 102815008792731) (lf 10200973336) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 132505178595529) (lf 140754603065566)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 1826911) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3473779) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 56630687899719) (lf 13355938164705535475754)) (node (node (lf 29138736029715) (lf 1105972) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 5436448843) (lf 9372026984762365821102)) (node (node (lf 4093878293) (lf 117659019165736) (lf 4093878293) (lf 4093878293)) (lf 105565532897432) (lf 1761367) (lf 3326211)) (node (lf 88253503491431971867082756) (lf 140200551866551) (lf 17114587295) (lf 3277117))) (node (node (node (lf 1417349) (lf 3539325) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 8486430125394151096454) (lf 7315742797)) (node (node (lf 87421443301523) (lf 15704580202) (lf 87421443301523) (lf 87421443301523)) (lf 31339638579237) (lf 14832738501) (lf 141303419347121)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 104466222637210) (lf 712729) (lf 3244303)) (node (lf 88859811120685952352403462) (lf 11806208975238511067168) (lf 122060556337312) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (lf 10920724715757726105608) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 1695879) (lf 12214255621) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 8560226109437932765320) (lf 69826572574799)) (node (node (lf 720660063086346376) (lf 14362484822) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107859607) (lf 16040714443) (lf 25502122044)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 105565801365660) (lf 122060489179290) (lf 3211559))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 4899512387) (lf 132506789159081)) (node (node (lf 1812111379) (lf 16107044869) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 120410282221763) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 16174948553) (lf 140203706269886)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 96114251527134608856825886) (lf 69825364451359) (lf 3424565))) (node (node (node (lf 237585) (lf 3424633) (lf 237585) (lf 237585)) (lf 1053944579064422562) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 10268876947) (lf 12483354682) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320592) (lf 5436448837) (lf 1657386792662171728)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 6376054807) (lf 3482023)) (node (lf 94569074278532) (lf 140200551833759) (lf 140202699612367) (lf 3375425))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 4899528773) (lf 7584194637)) (node (node (lf 118208171548823) (lf 17046757502) (lf 118208171548823) (lf 118208171548823)) (lf 31339638464533) (lf 1695823) (lf 132506789224625)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 52233044189259) (lf 3391763)) (node (lf 100617059377319) (lf 106115691389089) (lf 140752254009504) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 4765294659) (lf 1612349146650951718)) (node (node (lf 927837191354318982) (lf 12885426181) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 1663051) (lf 61030076833839)) (node (node (lf 828750302635262088) (lf 15436226662) (lf 828750302635262088) (lf 828750302635262088)) (lf 101167352037526) (lf 8781650092566125297862) (lf 69826438225983)) (node (node (lf 106113677910169) (lf 117661166649416) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 1567303803656044572) (lf 3162411))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 112713432342723) (lf 131957033337000)) (node (node (lf 5570224147) (lf 139271) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 129206509461699) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 128653061865496) (lf 120409073868947) (lf 120409073868947)) (lf 4362543145) (lf 5839151123) (lf 17248952513)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 14967070935) (lf 3408183))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 7315234859) (lf 118211393167559) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 13422878792) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 7315628109) (lf 141303419363565)) (node (node (lf 12684894365) (lf 12885426228) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 3178765)) (node (lf 56627600613411) (lf 9371806279240076607646) (lf 9371950412022486253726) (lf 3547567))) (node (node (node (lf 647185) (lf 1089543) (lf 647185) (lf 647185)) (lf 15906349229) (lf 44535120437257) (lf 132507057873101)) (node (node (lf 118209782210711) (lf 11275477032) (lf 118209782210711) (lf 118209782210711)) (lf 11363446580124630417428) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 52232909905947) (lf 3277077)) (node (lf 127005338427555) (lf 141300197744801) (lf 811043) (lf 3359063))))) (node (node (node (node (node (lf 286727) (lf 3359067) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 141300197728433) (lf 7181459491)) (node (node (lf 647199) (lf 1187973) (lf 647199) (lf 647199)) (lf 7449485359) (lf 128107132035271) (lf 131957301805228)) (node (node (lf 1677910037) (lf 12482723857) (lf 1677910037) (lf 1677910037)) (lf 30239992635415) (lf 7449862223) (lf 811059)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 4362575901) (lf 12765570287405265141786) (lf 3522847))) (node (node (node (lf 73733) (lf 3424615) (lf 73733) (lf 73733)) (lf 128104447385737) (lf 5570650179) (lf 130857454854310)) (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 16040583343) (lf 58829979639883) (lf 110620845065368920025317422)) (node (node (lf 50031738707987) (lf 17046683665) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813337) (lf 114912858317001) (lf 141304358887615)) (node (node (lf 12953329821) (lf 139651399532616) (lf 12953329821) (lf 12953329821)) (lf 69823350956063) (lf 14832853149) (lf 3211569))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 1630279) (lf 59930565173291)) (node (node (lf 10403111059) (lf 11274616839) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 1053962173398221003) (lf 140203773452495)) (node (node (lf 4093878299) (lf 102265856147496) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 1810581) (lf 3219847)) (node (lf 3020234789) (lf 140200686117023) (lf 17114587351) (lf 3440955))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 127008023044291) (lf 7584194667)) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 14027432133) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 15704342580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 122060220711062) (lf 3326221)) (node (lf 56628540203047) (lf 35737953509409) (lf 17248788689) (lf 3162439)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31339370061861) (lf 7121298999747529801888) (lf 195719646969892)) (node (node (lf 1695889) (lf 11275378728) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 128106595131529) (lf 69826572574823)) (node (node (lf 88520954929289) (lf 13422362641) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579666835849238) (lf 16040730831) (lf 7315628093)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 122060556427418) (lf 3227941))) (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 13624729795) (lf 132506789404873)) (node (node (lf 1712273) (lf 15436128358) (lf 1712273) (lf 1712273)) (lf 35737416605737) (lf 113813212455107) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 16174948559) (lf 140754603065534)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 69825364451415) (lf 3309875))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 56630687883331) (lf 13355938164705535279146)) (node (node (lf 29139004497941) (lf 12214255623) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 5167996997) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 119858042454056) (lf 6241361941) (lf 6241361941)) (lf 101717040758936) (lf 6376054867) (lf 3350935)) (node (lf 95119098552483) (lf 140200551866543) (lf 122610245099727) (lf 3162431))) (node (node (node (lf 1679493) (lf 3359103) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 8486466157489704943750) (lf 7315742765)) (node (node (lf 100615582834835) (lf 16107044871) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 15906480325) (lf 132507057660081)) (node (node (lf 6375612447) (lf 105565330604086) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 598041) (lf 3260687)) (node (lf 96218610196643) (lf 11806208974138999439392) (lf 140752388325536) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 10920724719606218145800) (lf 9445602264933327044768) (lf 1612349146651181126)) (node (node (lf 1433759) (lf 12214902838) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 1044945627757707400) (lf 69826572574767)) (node (node (lf 828750302635278484) (lf 14630469649) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 14966972615) (lf 208914457788476)) (node (node (lf 10625473221738958618640) (lf 128655746220096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916332482716) (lf 1810525) (lf 3227943))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 5167947843) (lf 131957033582792)) (node (node (lf 3422724115) (lf 16107217008) (lf 3422724115) (lf 3422724115)) (lf 91880723694654925561987088) (lf 129206375243971) (lf 132507192058031)) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 8855378520966094717072) (lf 17249067249)) (node (node (lf 3422871587) (lf 131956025983066) (lf 3422871587) (lf 3422871587)) (lf 106115691405495) (lf 69825364418639) (lf 3473717))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 1417261) (lf 113812943986883) (lf 131407411765419)) (node (node (lf 10537312403) (lf 12885426183) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497287824) (lf 6241787981) (lf 1657386792662171696)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 33539064487963) (lf 5839052823) (lf 3547567)) (node (lf 94569275629700) (lf 7084410014100092207262) (lf 140202699612319) (lf 3408193))) (node (node (node (lf 918828892453732484) (lf 3473791) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 40136939708425) (lf 7584194605)) (node (node (lf 118209782161559) (lf 10200743953) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 5436465223) (lf 141303419117745)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 52233044189211) (lf 3490067)) (node (lf 127005338443943) (lf 141300197744825) (lf 843875) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 5033730115) (lf 131407277777095)) (node (node (lf 1187857) (lf 12885991488) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 50033081294923) (lf 69826438324303)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 1712209) (lf 210015244632158)) (node (node (lf 10805829785) (lf 119860189937736) (lf 10805829785) (lf 10805829785)) (lf 35738356244511) (lf 1810651) (lf 3195179))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 13490495683) (lf 1925227)) (node (node (lf 5570256915) (lf 1187847) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 129207314800843) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 131951596797976) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543129) (lf 6107586627) (lf 141304291786944)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 106115691372719) (lf 14967070927) (lf 3424567))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (lf 3288703013) (lf 127007486189767) (lf 129758144315562)) (node (node (lf 30238247673875) (lf 14362001415) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 14027432139) (lf 132507192107217)) (node (node (lf 14832378013) (lf 13422362676) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 122609976533143) (lf 3195149)) (node (lf 30239724216359) (lf 1581121) (lf 17248805085) (lf 3178821))) (node (node (node (lf 253959) (lf 1106053) (lf 253959) (lf 253959)) (lf 8707709976289488486564) (lf 5436416009) (lf 132507057873069)) (node (node (lf 6715326495144419672198) (lf 426001) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 6375989323) (lf 9445818464107209818288)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 12765570287955625001034) (lf 3227927)) (node (lf 127005875298467) (lf 106115557171377) (lf 7181492323) (lf 3408215))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (lf 1384489) (lf 141300197728417) (lf 7315677221)) (node (node (lf 9961593105864873607174) (lf 10200743941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 114912455614601) (lf 1957999)) (node (node (lf 88520954929301) (lf 12483436602) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 14027448523) (lf 679987)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 122610379350219) (lf 3211553))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 6644392003) (lf 127558852591782)) (node (node (lf 1187977) (lf 14630469637) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 58829979607107) (lf 110621361574202983892762670)) (node (node (lf 10404224882845128286226) (lf 17046839422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655861) (lf 14027448525) (lf 141304358756543)) (node (node (lf 12953329817) (lf 119861129461846) (lf 12953329817) (lf 12953329817)) (lf 69823216705591) (lf 1810637) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 56629748359235) (lf 61030076801067)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 1053962173263995074) (lf 140203773452463)) (node (node (lf 6241361947) (lf 105564391079976) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 1613973) (lf 3227907)) (node (lf 3557105701) (lf 105015911309487) (lf 14967038111) (lf 3522875))) (node (node (node (lf 1679505) (lf 3473789) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 127008023109831) (lf 893035)) (node (node (lf 84023517438318590189256710) (lf 15436144742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 92484965266054652776169490) (lf 14832771277) (lf 132507057856721)) (node (node (lf 1302559) (lf 16107044916) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 122060220711062) (lf 3162383)) (node (lf 88858040197222780681601030) (lf 11806208975238779568176) (lf 14832771233) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 9445602264933595545776) (lf 1603340847549022244)) (node (node (lf 1302663) (lf 425989) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 1044949476249747652) (lf 62129856897103)) (node (node (lf 88520954912905) (lf 13422960712) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579116744491030) (lf 13893198023) (lf 25502253148)) (node (node (lf 14966841503) (lf 117660629778496) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 999920078253801626) (lf 3309861))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 111063963566275) (lf 132506789404841)) (node (node (lf 1204243) (lf 15704342533) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 120410416455883) (lf 132507192090799)) (node (node (lf 102814874558611) (lf 102264782405656) (lf 102814874558611) (lf 102814874558611)) (lf 3825655833) (lf 14027432137) (lf 140754602934462)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 52232909938719) (lf 3375413))) (node (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 56630687948871) (lf 13355929156955920744490)) (node (node (lf 10182728842672787832836) (lf 12214919222) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7084346957107568115856) (lf 6241755211) (lf 9372022478413690945710)) (node (node (lf 6241624093) (lf 126455112319016) (lf 6241624093) (lf 6241624093)) (lf 105565532782744) (lf 5839151175) (lf 3416479)) (node (lf 774711505958748292) (lf 140200551866527) (lf 140202699612375) (lf 3277119))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 1646665) (lf 925805)) (node (node (lf 118207768879251) (lf 16107233392) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 15906611405) (lf 141303419314385)) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (lf 103366643761306) (lf 189121771929624) (lf 3293455)) (node (lf 100616656707747) (lf 106115691421873) (lf 1153043565163184288) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 10920724719606218129416) (lf 9445602263833815416992) (lf 1612349146651181094)) (node (node (lf 1695903) (lf 12482723845) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 1044949476249747592) (lf 69826438324327)) (node (node (lf 828746454143238280) (lf 14630920282) (lf 828746454143238280) (lf 828746454143238280)) (lf 104465954168998) (lf 16040714439) (lf 208914457788476)) (node (node (lf 106113677910173) (lf 131954281152576) (lf 106113677910173) (lf 106113677910173)) (lf 105565801250972) (lf 6241869901) (lf 3309863))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 5167980613) (lf 131957033582760)) (node (node (lf 5570207763) (lf 17046683653) (lf 5570207763) (lf 5570207763)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 140203907735759)) (node (node (lf 120407194820755) (lf 119856968712216) (lf 120407194820755) (lf 120407194820755)) (lf 3825639465) (lf 6107619411) (lf 141304358904001)) (node (node (lf 6644097059) (lf 139652607492186) (lf 6644097059) (lf 6644097059)) (lf 106115691405487) (lf 69825364418591) (lf 3522869))) (node (node (node (lf 630801) (lf 3473785) (lf 630801) (lf 630801)) (lf 3020251173) (lf 118210990497987) (lf 130857723322570)) (node (node (lf 10537345173) (lf 12886007872) (lf 10537345173) (lf 10537345173)) (lf 3691421747) (lf 6241755205) (lf 1657386792661942320)) (node (node (lf 14832345243) (lf 12214255668) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 52232641470487) (lf 3383707)) (node (lf 1368103) (lf 9371810785588751483038) (lf 140202699579599) (lf 3440961))) (node (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (lf 12684992677) (lf 5436416071) (lf 893005)) (node (node (lf 118208171532435) (lf 10201735192) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782372) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 128655075131446) (lf 6375596055) (lf 6375596055)) (lf 4362575931) (lf 51133398278219) (lf 3522835)) (node (lf 127005875314855) (lf 106115691323553) (lf 876643) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (lf 128104447402121) (lf 5570601027) (lf 131407277777063)) (node (node (lf 139273) (lf 13422362629) (lf 139273) (lf 139273)) (lf 16040452267) (lf 50032947060803) (lf 69826438324271)) (node (node (lf 50029725442067) (lf 15704662122) (lf 50029725442067) (lf 50029725442067)) (lf 104465886920854) (lf 62127843434569) (lf 210015244632126)) (node (node (lf 12953329823) (lf 126457259802696) (lf 12953329823) (lf 12953329823)) (lf 69823350956091) (lf 14832853197) (lf 3244331))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 13758931139) (lf 61030211084363)) (node (node (lf 82814444134824463330082835) (lf 1105937) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849709) (lf 129207314768067) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 6107586579) (lf 3162371)) (node (node (lf 93469629776035) (lf 131957099724906) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372703) (lf 17114587355) (lf 3522871))) (node (node (node (lf 630829) (lf 3375485) (lf 630829) (lf 630829)) (lf 4094042157) (lf 127008023060679) (lf 130857655943338)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 13758980293) (lf 141303419363561)) (node (node (lf 12684861589) (lf 14362001460) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 14899929286) (lf 3244301)) (node (lf 56628003282983) (lf 35738356260913) (lf 17248805073) (lf 3195205))) (node (node (node (lf 385031) (lf 139269) (lf 385031) (lf 385031)) (lf 1433647) (lf 12101424440460528091144) (lf 131957302051020)) (node (node (lf 7895918115861830975622) (lf 1187892) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608667668) (lf 7449731147) (lf 9445818464106941382832)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 12765570287955625000986) (lf 3162395)) (node (lf 127005875364007) (lf 106115557171361) (lf 6913024067) (lf 3424599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271609e800f00e9 0x271e193832b12b5 0x271c4b6833312ad 0x25bc2b489709393) (w 0x273619d89429397 0xccc4b649cf92da 0x274e07a856293a3 0x213a4eac3450231)) (q (w 0x1c24385884510de 0x27663a8886493af 0x1da404349db8e1e 0x1d0c42e876893bb) (w 0x7944efc00d010e 0x117c2af49e183c6 0x27961c0871093c7 0xe9c38f49e78cde))) (q (q (w 0x12f42e9858a93d3 0x27b643787b893d7 0x27c618389ef909e 0x18439f885b0eb5) (w 0x1cfc00649f3801a 0x27d634486168e7f 0x1843aec7450eb9 0x6fa3b4c76913ef)) (q (w 0x138c03a49f98542 0x27ee32c865f04f6 0xc224fec1e1060d 0x1d4c40e49ff81be) (w 0x280609d858c903b 0x280e1e785d90e65 0x2142502c843104d 0x282640c8a0790c6)))) (q (q (q (w 0x1d2505c4310c19 0x26a506c4e304de 0x21bc4154a0f854a 0x199c324482b90be) (w 0x198c3254a118bee 0x93432f4a138bee 0x1b1c28b809a942b 0x283e28b8a0e942f)) (q (w 0x1d143a185f90019 0x28662fa860a8e8b 0xbda50dc86f1041 0x1ec250ec2d906f6) (w 0x17142f84a07940e 0x21343f44a1f8e72 0x288622f86268fd3 0x21ca511c5c70be1))) (q (q (w 0x117c2b14a2590aa 0xa401382fa944f 0x1f063ab87c09453 0x18323cac84d0f29) (w 0x1d3c40c8a2b8bea 0x112430a4a2d90a2 0x214c42a883e945f 0x213a519c6d71463)) (q (w 0x21bc4364a359436 0x1c7c51cc84f146f 0x28f640e87b49477 0x214443187b105f5) (w 0x1ede3aa87b6947f 0x1c7a520c59d0b19 0x1582521c75710da 0x14cc2f84a458b8a))))) (q (q (q (q (w 0x29262d58560948f 0x1eba525c74f1045 0x16ac3904a4d93da 0x29462e38560949f) (w 0x2144529c86310c1 0x295e358872c94ab 0x29662e684bd0b25 0x1c4a52dc7530f31)) (q (w 0x281430b4a5d86ee 0x20ec36a4a5f90ae 0x1052530c86d0eae 0x1a4c38e4a63859a) (w 0x28e651c872094cb 0x1e02533c66f1431 0x141438f478190ba 0x214c3854a698e42))) (q (q (w 0x29b63eb8a6b8ea2 0x29be42988550fad 0x1d5c538c84f0e15 0x1c7c53ac86d14e7) (w 0x1dfe42d877e94ef 0x214a53cca750e41 0x21bc3e94a7b8ea2 0x289438f4a7d8f72)) (q (w 0x1c2c3468a3a944b 0x29fe43188189477 0x1c72540c5bb0ac1 0x2a162d58a8394ea) (w 0x1c2a543c8630f61 0x13e438e4a3f947e 0x2a2e150809a9513 0x1caa546c45f0c45)))) (q (q (q (w 0xf2c1b54a8f8d8a 0x2a4e0fb86249523 0x185a54ac3b50631 0x186254bc5f50d1a) (w 0x17d430a4a998bea 0x1eca54ec68d1537 0xa45154a9f93b2 0x205c3064aa18056)) (q (w 0x1cba551c86d0eae 0x28dc40b4aa58b8a 0x2aa6350871c954f 0x29c43ab88211531) (w 0x2aae16b82fa94e3 0x22aa556c66f0e1d 0xdec1ae4aaf9542 0x21c3a687709563))) (q (q (w 0x2a223b8c8130e9b 0x19bc388481389ee 0x1852559c3771513 0x2ade2fe8ab58896) (w 0x1f3a3e4c85d0f91 0x21c1d8876d106a 0x1f3e50d88168763 0x1ffa3fdc86f0ff5)) (q (w 0xe843904ab990aa 0x2af651b885e9577 0x21443854abf8e1e 0x22ba561c74f1583) (w 0x2b0c3d84ac58cce 0x2b0e35986228f63 0x2b1e2e1845b0ac9 0x1c723f5c8430fd5)))))) (q (q (q (q (q (w 0x215c3854ac98d0e 0x1d4e3cc87531597 0x188a3ccc62d0c49 0x69c08c4acd88ba) (w 0x1cba568c347159f 0x62c2094ad38782 0x1a0c3804ad582fe 0x2b5e0328067015a)) (q (w 0x2b6605480ad0be1 0x1a0a56dc6b50dfd 0x119c5614add89de 0x1cbc1e28a0e9587) (w 0xd0418b4adf8e56 0x2b8e0fd862495c3 0x7dc1184ae58d6a 0x27a2574c34115cf))) (q (q (w 0x1c4c42f875710da 0xe4c037839095d7 0xe4e42d87ec8723 0x1a943b78811106d) (w 0xe0438947ed810e 0x2bbe1e0841495db 0x199c3874af19206 0x21443a7886115e7)) (q (w 0xe641b9841295eb 0x1cfe3a0873e95ef 0x1d06318833f11f5 0x2be611881f71205) (w 0x182429c9db10a5 0x18c4487475b8eb6 0x2bee3308a1893b7 0xccc16c837505ed)))) (q (q (q (w 0xc9c578890a95fb 0x2bc605580a90666 0xc2257fc66713c9 0x1da40434b0185ae) (w 0x1d0e42e87428ed3 0x2c0e2fb86630c11 0x1862582c6670e21 0x14e439f4b0783c2)) (q (w 0x2c2e21b86089613 0x206a586c6970c2d 0x82436a49d993b2 0x2c4616f8308961f) (w 0x1852589c9d91609 0x205c3054b158d2e 0x1d563aa87d8962f 0x182a3ecc5f70c15))) (q (q (w 0x2066428874f1032 0x2be258cc1fd0c4d 0x2ac0538321065e 0x2c6e343872a95f3) (w 0x185258ec68b0e39 0x16542f74b1f8d0e 0x2c8e15986d49643 0xbfa592c1c705f5)) (q (w 0x2ca61c08b27838e 0x1c22595c3730e25 0x462596c757108a 0x247a597c8f701ea) (w 0x2cce3458b318cae 0x29c1908339165d 0xd0c08c4b358152 0x2a40538b3781ea))))) (q (q (q (q (w 0x2cee42a88249673 0x21543de4b3d90e6 0x292e52588468f7b 0x2cfe0f087090c2e) (w 0x18225a0c1e10c2d 0x21cc38e4b438cc2 0x241a3a8c8250ea2 0x71c50c4b4586d6)) (q (w 0xcf45978902968f 0x2a405383210656 0x2c7e2228b1e965f 0x2d2634485fd0c29) (w 0x2d1a5a5c1c705ed 0x29ac4324b4d8cc2 0x1c2a5a8c713169f 0x19bc59a8b5390a6))) (q (q (w 0x1bf259ac59511fe 0x1c3c34386610bba 0x1d3c43688610e3a 0x2ac42788510eae) (w 0x249c2d58595015a 0x2cd659a89230b8a 0x1c2a5aacabd0e39 0x2af43894b35966a)) (q (w 0xe641b9872116af 0x2ac0548415082e 0xc84597890b0bba 0x249c2d58595166a) (w 0xc9c47f4b358b8a 0x2d6e337892296b3 0x21b45aec86f1075 0x2c1a5b0c6d316bf)))) (q (q (q (w 0x19bc4294b638bea 0x198437e4b658e16 0x218438e870f0d0e 0x21443ab874f10da) (w 0x2b4055870b109e 0x2d9e5b2892290db 0x16ac2ca8b5910da 0x2cd448185c5124e)) (q (w 0x16742ed486d8bba 0x2cd6436808d0112 0x2da631685f51235 0x1bfc5b48569121d) (w 0x247a5b5c0ad0156 0x1ac4355891b0bfa 0xb5c47f4b6b96d6 0x14dc5b588450e12))) (q (q (w 0xd0c2b588f6908b 0x2ac05483c1082a 0x21142df891696d7 0x1c4c422c85f0eae) (w 0x2ac054841306e6 0x1c525b6cb6b1206 0x241c330837b108a 0x2db439483bb0dfa)) (q (w 0x240c05680ab11fe 0x18cc47d484596d6 0x217c3874b6b921e 0x2daa3abc8210eae) (w 0x2dae38585690676 0x1bfc37e866110a6 0x2daa429c0ad0156 0x1aac48f8ad715ea))))))) (q (q (q (q (q (q (w 0x211448580ab10a6 0x2cd443689130b2a 0x165455648458bba 0x1c2a429c8451246) (w 0x214447f886d8666 0x214e42988610e9e 0x1c2c19085dd15e1 0x2cac2064ad7966a)) (q (w 0x2a41908af10e4e 0x242c59a85950156 0x21443a7886110a6 0x1c4a3a7c8ff15ae) (w 0x21145b3485386f6 0x1b523a7c5950e9e 0x16545a848458cde 0x2bc6337860895af))) (q (q (w 0x192a595cb4f15d9 0x1994387482b9056 0xcfc57c88fa966b 0x2d9e34386fc95f3) (w 0x209e42188270c29 0x1f623b5c76b010d 0x112c54d4b6b8cc6 0x2dbe1cf871e96db)) (q (w 0x157a420c8431081 0xe7c5a24b7188ca 0xe6418b4b458732 0x2dd6343871e96e7) (w 0x18925bbc6870cad 0x2bb44854b7983e2 0x248c431873b10c2 0x23fc3858b6510a2)))) (q (q (q (w 0x2b405485f10b2a 0xccc47f4b7b8e9e 0x2dfe39d890b16fb 0x242c2d68739124d) (w 0x23fc22283330ab6 0x46c06d85430922 0x15ac48788f70232 0xc8405385370ad2)) (q (w 0x1c3c43288550ffe 0x248c2ca89170cde 0x2a42f88b7b16fe 0x2ba23ffc74f015a) (w 0x23ec2b6891b13b6 0x23dc222833f153a 0x1ce459c89270abe 0x2cbc5ac890b1206))) (q (q (w 0x2ac05387ff1226 0x1c3c4328855104a 0x2dec5bf89230cde 0x2b405485f10b2a) (w 0x1a1c59947ff8e9e 0x2c9616b8b2493b7 0x1ffa599c3990e3d 0x2bdc38f47ff8b3a)) (q (w 0x2ce633786d295ef 0xc223dfc7db0f7d 0x1ee25bdc8650f7a 0x1d5c54e47b994e6) (w 0x209c43a47578cde 0x206e42a881a904f 0x2bc2539c6bb0e55 0xacc36c4b818bea))))) (q (q (q (q (w 0x2e161e5831e9707 0x20ca5c3c2d905ed 0x1f3c304483390b6 0x10ac26147cf8c2a) (w 0x2e2e51e82f69713 0x18523b3c85b0ecd 0x292e22587091496 0x2e362fa85f71371)) (q (w 0x2e2e0e38b8b168d 0x25aa5c7c5d90e5d 0x1caa5c8c2d905ae 0x1ae437f4b938b8a) (w 0xf343964b958586 0x10c5454b978d72 0x2e660c585609517 0xc1a423c8470e11))) (q (q (w 0xca45cdc2df0736 0x261c1bb8994973b 0x2e860788318973f 0xfc418b4ba3877e) (w 0x281c17b4ba58802 0x20965128824974f 0x209e38288270e3d 0x1c82512cb6113d1)) (q (w 0x2ea61d78b618b6e 0x25b25d5c1fd063d 0xe9c1ae4bad873e 0x7dc18b4baf85be) (w 0x18442fc84389763 0x216c3f24bb38c16 0x19fc03986808fcb 0xda40aa89fa8cff)))) (q (q (q (w 0x294c41e468186e2 0x2ede36a8bb58e22 0x1bfa5dcc5f50c2d 0x20825ddc73b0a66) (w 0xdcc388482196ba 0x2ef60258ad096bb 0x2a925dfc5cf0e65 0x16ac38e4bc18e72)) (q (w 0x2f1612683689787 0x17aa5e3c6970e39 0x1a1c3994bc98a5e 0x2af655e87109797) (w 0x188a5e6c04b0231 0x6f41b44bcf888a 0x2f4e27c86d897a3 0x74a5eac66f16b9))) (q (q (w 0x21743ef4bd78376 0xa0c14083068fbf 0x1f8642687e097b3 0xad4030875d0f49) (w 0x2f6e22285648ebb 0x2eea3a1c7430019 0x104a5eec2cd0c66 0x2ed43694bdf834a)) (q (w 0x2f8623c86d2976b 0x2f8e37c84e90dfd 0x2a225f2c6650e21 0x2144430c86310c2) (w 0x184408876297cf 0x2fa60a682f88ec7 0x2fae066838905f1 0x2fb6148828f060d)))))) (q (q (q (q (q (w 0x21a5f7c3890e25 0x19f403a47678ece 0x6241b54bf18cf6 0x20b6431882c97e7) (w 0x46a3d9c8550f65 0x210c4184bf58096 0x210e02584969063 0x2fde25e86bd0cad)) (q (w 0x1b4a5fcc4d50da5 0x1434380447188e2 0x142c37f4bfb8df2 0x12f432b4bfd8a32) (w 0x2cce53a8b3297ff 0x18aa600c1a70be5 0x12f42c54c0388ce 0x301e0398396980b))) (q (q (w 0x182a604c26905a5 0x302e38282e10396 0x73a5c4c4df1711 0xc40e841cf8062) (w 0x74e01881d283a3 0x80a221c0330885 0x10c10242038086 0x75601881d4840b)) (q (w 0x402169c0ab05a5 0x10c10041018082 0x3fe02080fe8403 0x283a07ec04101f9) (w 0xfc0274a0f808a 0x13601f804c809f 0xb520d4c0a90351 0x2ac16742d58156)))) (q (q (q (w 0xb4605582d0859f 0x14d206cc02f01b1 0xfc0284535815a 0x11ae022846a80a3) (w 0x11b2234c04508d1 0x2ac604446d808a 0x2f5e1358bd69813 0x122068c02701a1)) (q (w 0x2942914025804a 0x10e601584388093 0x1142229c03d08a5 0xec0f54451807a) (w 0x79e01d81e683d7 0x3a20f4c03b03d1 0xa40e540e98072 0xad605182b48397))) (q (q (w 0x652067c027019d 0x28c15d41958142 0xade05182b68577 0x39a15cc0a30571) (w 0x11450b40e78072 0x285e1a18ba28a47 0x2b7a5d1c689156d 0xec4f04adf808a)) (q (w 0x1f3e2fa87ce93c3 0x323a3c7470019 0x1d2c00647498e92 0x1d2e3b08060801b) (w 0x1823afc75f00c1 0x1db404340618eca 0x21e3b780868ec3 0x2fa3b2c775017d))))) (q (q (q (q (w 0x1dcc05f476d8eee 0x5ee3c2817a817f 0x1c22173c7ad05cd 0x2124384476f9096) (w 0x1dce40a88008e13 0x1f1a3b2c8150ec9 0x1f6c3b647758fb6 0x5ee3ed817a8edb)) (q (w 0x1f0a3bbc86f1009 0x218c403478590c6 0x2fe43180be8f5b 0x1c223e1c863108d) (w 0x216c3c8470990aa 0x1e6e42d879a8f23 0x1e2a3e3c85b0f99 0x21743ce478b90ba))) (q (q (w 0x1f3642e87ee8f3b 0x1de23edc85d1015 0x21343be4779909a 0x1e36426878c8efb) (w 0x1d2a3a3c84d0e8d 0x20d43b0474b906a 0x1fbe40887f08ec3 0x21a3a4c8110e91)) (q (w 0x1f443d540879022 0x363e8800c8f57 0x82030c7d100c1 0x24c01040418082) (w 0x1f4643c80208127 0x8201ac0350041 0x10c010403f807e 0x11602280208087)))) (q (q (q (w 0x82047c08f0041 0x22fc01040918122 0x200647180208fe3 0x82402c8d30041) (w 0x239c0104807918e 0x204646180209017 0x8240ac8cb0041 0x23ac010483591b6)) (q (w 0x21264798020908f 0x82425c8cf0041 0x237c010484d91ae 0x86477802090ab) (w 0x26a00ac0150135 0x6404d4017802e 0x26e43e809a8033 0x9604f80370049))) (q (q (w 0x132027c02d009d 0xb4028404d805a 0x216e1498c0880a3 0x1f4242ec03117ad) (w 0x21ec01a47d18046 0xfe016803e806b 0x26a3f8c8830fe1 0x22a4400409b910a)) (q (w 0x201644c88049003 0x202a403c88d100d 0x2224408480b915a 0x205644888149023) (w 0x211a41ac8a11069 0x22e442448479162 0x212e44a884a9093 0x2152426c89d1099)))))))) (q (q (q (q (q (q (q (w 0x22d40104855914a 0x218e16b8c0a8043 0x73a437c1c51431 0x9bc32f41cf84d6) (w 0xcc45a5426b8cae 0x71c50e487985b2 0x73e0dd81ce90fb 0x22a632b826b0d09)) (q (w 0x18aa2acc5590615 0x4f2456c0450086 0x22fe2c888a900e2 0x1522461ca9f0e21) (w 0x22a2463c02f0066 0x1962465c42b087e 0x3e418c48cf84d2 0x24dc06f897291a7))) (q (q (w 0x146053805091af 0x124246dc43d0921 0x2d8c4bd48df8882 0x1c82471c955137a) (w 0x199c4df48e7874e 0x17dc30448eb8cde 0x25f455d896a91df 0x2d2e333860891e7)) (q (w 0x23bc4e04b63971a 0x30260c4813c97af 0x2702605c6890c91 0x2f5e5eb8c0d8cce) (w 0x2eb639088e71759 0x303e1cf83a712d9 0x2c32479cbad11e5 0x14542364b0d8bfa)))) (q (q (q (w 0x1140208562975b 0x1454288842e9823 0x305631686229827 0x144432f826b049d) (w 0x2fc432b4c178132 0x9345f886589833 0x30760fd862a9837 0x307e14f82a3037d)) (q (w 0x308619f8047042d 0x24a2611c66712ed 0x24b2612c32f065a 0x30966128943067e) (w 0x1a02613ca551609 0x145424b4c29849a 0x8fc32d4c2b8a16 0x30be16f8306985b))) (q (q (w 0x250a1bac37510f1 0x255a43cc941064e 0x21e643c832d066e 0x30c64398a7b0e16) (w 0x30ce4a3833712b5 0x30cc19d83331281 0x30d62fd89de9867 0x30d261bc78113b9)) (q (w 0x17d43e14c358bf2 0x30ee3e188709873 0x49a61ec77d0ed5 0xb643e14c37986e) (w 0x26c435d89b2987f 0x2002620c5f50bee 0x245c00c8015002e 0x310e05c8584922f))))) (q (q (q (q (w 0x27ca622c7790ebd 0xcdc38549f3824a 0xeac1d48768988f 0x312e438871c9893) (w 0x1d6a626c3a70611 0x31462558c4f8726 0x85c10a81ad03d5 0x315607a831898a7)) (q (w 0x1f0a62bc6971505 0x316e3018c598a7a 0x1da262ec0f50ac1 0x1c8262fc91911ca) (w 0x30cc3854c618756 0x319629f874698c7 0x188a526ca4d06e9 0x14445c44c678d52))) (q (q (w 0x31ae0e3861098d3 0x2e1a636c85114fe 0x10a3d8c1c70f62 0x104a637c019002a) (w 0x90c32c4c718306 0x31d6346899298e7 0xc245f68c3d01cd 0x108621087c281cf)) (q (w 0x30f6142828f0421 0x27e04f80a3042d 0x31de0fe846718dd 0x25ea58bcb2d162d) (w 0x292263cc9990736 0x21c4184872101b6 0x6f41274a498f76 0x1d162fd874498f7)))) (q (q (q (w 0x277263ec45f0c55 0x18b45464c7f8f9a 0x25943458966951b 0x259c34689629903) (w 0x32162fb89649907 0x8ea643c7b310f9 0xcdc3d846478c8e 0x322607a81168f63)) (q (w 0x1c42645c2cb0e01 0x311406749d993b2 0x323600b8806988b 0x323e2cd874b1019) (w 0x32460b780b90251 0x1fcc03088bb0019 0x15d43904c938956 0x213c3c28a3706ba))) (q (q (w 0x5c40a4c9590a2 0x325e47f80150032 0xd5c27f8c350e11 0x1ddc2bf857d024a) (w 0x1c2a61ac86510be 0x1c424f8c1e113e2 0x326e1be8c998cf2 0x313264ec3bd192d)) (q (w 0x19e44374c4d85be 0xeac1d489dc993f 0x1c4412d835a9943 0x136c4fb425b86fa) (w 0xb641bc8be89947 0x54c06180d8994b 0xec0e38212994f 0x7fc3154037806e)))))) (q (q (q (q (q (w 0x32ae0c485909953 0x1612229c4530ab5 0x15fa656c57f099e 0x1e6c11d4caf8242) (w 0x30d629b8c349963 0x22fc655ccab0b15 0x10a42418442917f 0x32d61cf87209967)) (q (w 0x10e265bc5f50e11 0xdec5444cb98cee 0x32f662e89789977 0x32fe15786750da9) (w 0x21c254fca9f10a5 0xad436c486190c2 0x21861bd88609983 0x1ec2661c5f51379))) (q (q (w 0x7145d94cc586f6 0x110a663c7df13ee 0x185a664c42b09be 0x3272300c60103b6) (w 0xa3c10a4c9d877e 0x2c3c50c4215850a 0x1c42587ca970cde 0x33361be8ccb8cea)) (q (w 0x1c4a667c7e10ebd 0xaa42064cd186fe 0x264c4f1898e99a7 0x12403087f899ab) (w 0x33662fe87c299af 0x85c10982810571 0x336e345871e8427 0x17ca59bc1a7166d)))) (q (q (q (w 0x2b6405480ad0e9e 0x27e0e3809e8e9f 0xea456cc6950e3d 0x29405186d699bb) (w 0x1dbe40e876e99bf 0x33865818aa71639 0x338e2e385c318dd 0x26e2672c5691291)) (q (w 0x339e38e8b1d0d1a 0x16e25b5c1c716d5 0x290c3e945b98ee2 0x290e0d385ec8ee3) (w 0x15f2674c77510d5 0x3242675c85f0eee 0x16646244ced8efe 0x190438f4cef8b2e))) (q (q (w 0x21dc66e464186b6 0xd744fb877513ba 0x33342ba85970b32 0x16c41bd82d910a6) (w 0x21cc32047758b66 0x51c64746418f8a 0x33343ba835d0ce6 0x294c3c288530e22)) (q (w 0x32ea3bac37b05b2 0x32ec4a94877969e 0x2cdc2b4894a99e3 0x31ba679c0511292) (w 0x7f40ff88bf097a 0x285c18c831701da 0x2544343888d11f6 0x1c74346894f163a))))) (q (q (q (q (w 0x7245d948bf92a6 0x22fc4a68cef0b2e 0xe6444583510b2a 0xe7c4a383a71286) (w 0x1c743498ca10fbe 0x254c33788c511f2 0x22fe2ce88be99eb 0x33d445f8c351299)) (q (w 0x200c679846f0ade 0x28dc38e86930e9a 0x33c4432885f1036 0x231444588f906a2) (w 0x250c1d483ab0732 0xc841cf8947074e 0x254c43b83391252 0x2ed433789528adf))) (q (q (w 0x254c2ce85eb0a3a 0x252c2d6894d034e 0x21dc19c892918ba 0xe9c4a1895306f6) (w 0x1c6c2d5839f128e 0x29044a6456f8ade 0x24a462e894b0b5a 0x47438588790672)) (q (w 0x32ec42f87c106ba 0x1c842d5877510a2 0x23e41bd82d910c2 0x8ea3bac8c51116) (w 0xbe212bc1af04ae 0x15bc3ba4803940e 0x15222b7ccc512a6 0x69c20847759416)))) (q (q (q (w 0x1dd6064877490c3 0x36243bc2cb0df9 0xd0c08d48bf8182 0x14c42f94a07834e) (w 0x30d62d8871c9417 0x36219ac335190d 0x237c2a48515002a 0xb1416580750882)) (q (w 0x67c38e86870dfa 0x17cc46385ab034a 0x1c442ca86610bd2 0xcd4432887310a6) (w 0x1cec3a7837b0a66 0x1aa431243358206 0x33c62d88aa8990f 0x102679c1a70235))) (q (q (w 0x17a267ac0170032 0x27d267bc5950b56 0xb7417c49f58bfa 0x5e44ee4cf98196) (w 0x3f267ec50119f7 0x2b7c2af40fd830a 0x2a5c41086d495bf 0x1a34337828d0506)) (q (w 0x33fe2af89109043 0x2084680c9f719f9 0x1c7c1318437029e 0x1824550870f0e22) (w 0x206c5298a371432 0x19bc41f883d1076 0x20ee01e868d0bea 0x20ec681c4770da5))))))) (q (q (q (q (q (q (w 0x16ac67f868d0cde 0x182241dc44b088a 0x21d440d884108e2 0x19bc41d871d10e6) (w 0x72a238c68d0bea 0x1e943c782b513ca 0xa040a789f70ec6 0x1b5413181ad09ae)) (q (w 0x2c3c387871119be 0x28643048aa1152e 0x206c59d8a531082 0x19bc439887110ea) (w 0x12241dc68d0bea 0x122269c50109a6 0x219c3878b0f89aa 0x1fd42698609103a))) (q (q (w 0x19bc66f86d30ece 0x1c7c41081790bea 0x1c742808471007a 0x3402269c68d1076) (w 0x1f7c21c4821807a 0x1142680c4d719ff 0x106c68087e70aa2 0x206c52986090e1e)) (q (w 0x1404269883f107a 0x1c742fa866f08e2 0x122238c68d1076 0x18440987f908f2) (w 0x337c369814f04c6 0x294c41f8a190e22 0x2cec01584d714fe 0x18543e787571046)))) (q (q (q (w 0x17d4346883b08e2 0xb6c3e144718cde 0xe1c64c44d38bf6 0x58c27080748eaf) (w 0x31423f3c58d0b26 0x109c32185b109a2 0x1eb43e1857f0b06 0x13463b78608884f)) (q (w 0xda2321c4cd0871 0x60c0d4476f8796 0x20ee38282f68307 0x206c3d98c518c16) (w 0xe0c26a8cd69933 0x335e388870f070a 0x331e0248cc70fed 0xe8416b8b7b13c9))) (q (q (w 0xcc40e38c9896f7 0x6cc11c4d018702 0x5f42f54287850e 0x341e518870a9a0b) (w 0x9b41b84d098da6 0x10a42364d0b86d6 0x343e29984969a1b 0xdaa688c1330b21)) (q (w 0x113c4ef4d138732 0x7243ec49df889a 0x19e41c187168fb3 0x345e28885909a2b) (w 0x8268ccb2d10bd 0x11c44054d1b8cde 0x347e43287109a3b 0x3222461c8c305f1))))) (q (q (q (q (w 0x1cfa690c02f005a 0x1c2a691c5f90bf6 0x34960e388199032 0x2222693c5330931) (w 0x69c20b4d2999e6 0x34b60d384149a57 0x1962697c3a1060d 0x2fb438f4d318496)) (q (w 0xb46794d33875a 0xef418e4cf3805e 0xb45034d3583e6 0xb041534a07805e) (w 0x172404d4d3783ea 0x34ee14c82d09a73 0x2cfe34485fd167d 0x1c2c15483210451))) (q (q (w 0x20fc427888d0daa 0xc43848b2d167e 0x2cfe33185fd005a 0x200429b8adf10a9) (w 0x4c008800f0b26 0x271416f8b3f110a 0x1a41dd87251132 0x14643438895110a)) (q (w 0x3c40580210a26 0x4c00888b1040a 0x1adc036806b0d8a 0x1cba034c09b0d82) (w 0x26c28c80690e72 0x1b4c23b861480d3 0xcb452f870a80d7 0x1654463488583c2)))) (q (q (q (w 0x8a41908b65138b 0xb40188885111a 0x4400780211016 0x202c2fe86870026) (w 0x1b0c458800f0022 0x1b1c14c82a30026 0xc644a80690d72 0xf1439c85cb0e5d)) (q (w 0xe2a018c03100d3 0x1caa3e5c74b0f96 0xfcc2f648858e72 0x297e01888849163) (w 0x2b7e1e183c51a71 0x26a018c0310e59 0x1ce40184b3f8496 0x34f620e84a88063))) (q (q (w 0xc269fc7390e59 0x34a2018ca5f15be 0xbc0168321064a 0x297e2ca8548864b) (w 0x4140b7855301cd 0x239c534835d0162 0x1ef451b87c10612 0x214c575886510be)) (q (w 0xb7c441887b138a 0x1d6a082c37b074e 0x5dc3b384db028e 0xd7412d88530e22) (w 0x239c534830917da 0x27b43e088650e3e 0xbe43d787b3146e 0x8c1bd8325020a)))))) (q (q (q (q (q (w 0xe9c16f888310f6 0xc444a88911172 0xd1c67941059132 0xcc0168d2682df) (w 0x347256fc633064b 0x12542b5885508be 0xb40098011001e 0x18c468e4cf38066)) (q (w 0x840b7881119e6 0x4c008800f15be 0x347626a8cc099e7 0x2042665c3871995) (w 0x44007816f0ada 0x22e467988a10026 0x32c3b64cf38062 0x134c2fc873f01ba))) (q (q (w 0xb5c43d80230f86 0x20042ce854881bb 0x3c06780b7084e 0xbc00980110046) (w 0x1de417d88830066 0x220c38786770ebe 0xb5c54382f70712 0x214452987570046)) (q (w 0x49a213c3270e16 0x2714213876d8166 0xe2417d83510efe 0x1c2c4288a8705ee) (w 0x109e19381c705ae 0x31ac400c4d70e1d 0x5dc390487b8cee 0xae24e2c3af0612)))) (q (q (q (w 0x107c21c8c2117b2 0x1c0c692860d0cde 0x109c065812701ba 0x1e943bf87e1138a) (w 0x21ec4fb875b0ebe 0x1d5c17d82f70712 0x2a1c52d8a3713da 0x213c42c8a7f14a6)) (q (w 0x8c385885110ae 0xb5c1a883dd1106 0x1612011c1c7064e 0x143c31540dd89fe) (w 0x220e34e8766884f 0xdcc693c5950e25 0x33cc01188069a53 0x22e40098011001e))) (q (q (w 0x224408288950062 0x1c8453485b88047 0x22541918b2a8063 0x231c2ca8023113a) (w 0x4161c083e68047 0xdc244ac5950bd9 0x1852679c24b079a 0x92c1b84d418a02)) (q (w 0x1cac1e78d389a87 0x1cd45cb86ab0e5a 0x8e01188909a73 0x1e9a6a2c5c90e55) (w 0xa041f347a78f2a 0x1e4c0f34d47851a 0x15ac0b788889a93 0x67c2f5416f914a))))) (q (q (q (q (w 0x35362ca870e9a97 0x10326a7c203063d 0x1f526a8c343034e 0x3d454047d594a6) (w 0x355607a8a949aa7 0x1b7c3974d578686 0xa5c1694d598e66 0x5ac0b6872085a7)) (q (w 0x162c28c865682d7 0x356e169822882db 0x1c82690cd210045 0xf2c3964d5d8b5a) (w 0x358629686f69abf 0x8c1e483c70135 0x358e16d873e8137 0x359621985f90c19))) (q (q (w 0x1c7a6b3c2a90df5 0x11c40104d698d2e 0x35b62da8aa89ad7 0x3361c480cd05fd) (w 0x353a6b7c5b30e41 0x8c008809501f6 0xe142cc87129a9f 0x35ce5e586149ae3)) (q (w 0x17ba6bac62f1525 0x61407f4d778dba 0x19e41c187109af3 0x35f635d872c9af7) (w 0x2872698c6bf1a61 0x22d469c8899153e 0x2caa44cc5950cde 0x197254fc8c70b2a)))) (q (q (q (w 0x26c2608d4f167e 0x124419a845b100a 0x2b7c299862d100e 0x20442b68835064a) (w 0x1b454f884d166e 0x16740118033005a 0x22e433788b50cc2 0x231c33388471132)) (q (w 0xce00780130022 0x8c2b58a071111 0x1b454f889c80db 0x3482019c033114a) (w 0x15b442a8889068a 0x223456f88a10ad2 0x19bc45a8033038e 0x3c00980110046))) (q (q (w 0xce463859516a6 0x22344448c8902dd 0xccc19b8339109a 0xb40098011001e) (w 0xcc1908023005e 0xf045e0400f9122 0x4e1a0831c8023 0x8e0e182db05f5)) (q (w 0xb644258b851009 0x3c021804105ae 0xd041da8bb0805b 0x77c61e8616805f) (w 0x1a34456880a8067 0x13dc67d406d8d0e 0xb5c5d3870a8137 0x3c036416f864e))))))))) (q (q (q (q (q (q (q (q (w 0xc96343862a80db 0x130219ac1550279 0x16b438e488989be 0x22462b48834911b) (w 0x192244cc4ed0885 0x3c4fd489d8d0e 0x1d600780749143 0x2fc2452c00f1419)) (q (w 0x3c34048b5801e 0x22b600788ac8d03 0x3042022c00f0089 0x3c02148b9801e) (w 0x24e00780928087 0x23a020c00f0081 0x3c60c408f801e 0x2460078090918f))) (q (q (w 0x306a4fdc00f1851 0x3c6374a07801e 0x2a7e0078c76941b 0x338a56fc00f19e9) (w 0x3c3f34b2b801e 0x1f9e3448964801f 0x2cfe16b8323060d 0x5c00c80151021)) (q (w 0x345c2c64b8591ee 0x1c2c5048b02974f 0x3046303883a97e3 0x306601580290c21) (w 0x306e299873b0be5 0x29a40b5828513b9 0x644254c298e3e 0x31be4818017002a)))) (q (q (q (w 0x1b1c63bc3c30e59 0x338e1e2872e9913 0x1892585c6771615 0x33ee3178cf583ea) (w 0x30da68bc5330bd1 0x16142be8171028e 0x1acc2e1851a986f 0x319629e8c649a43)) (q (w 0x34e6277816300e9 0x1b0c4ba847112f5 0x28c436a4d4f8d7e 0x1f0a6bfc2b30e16) (w 0xdfc3ad4d818c0e 0x360e38787130ce6 0x1cca56cc28315b1 0x1a026c2c3cd0d86))) (q (q (w 0x27e6328827913f2 0x15626c3c24d0cb9 0x198c32445598e0e 0x362e16686f89b13) (w 0x248a6c6c37712d5 0x1d3c5bf8d8f88e2 0x1e5c0f34d918e16 0x363e39d8d8e9b27)) (q (w 0x1a1c5a285890cad 0x16ac2ed871d0e42 0x19842ca891f0bd6 0x27945768b05072e) (w 0x194031808d0702 0x1c6405680a90112 0x28dc4288a531216 0x363c2a58b45909e))))) (q (q (q (q (w 0x11b421686569b2b 0x125c68684989b2f 0x36446ca88fe9a1b 0x23ec3188ae89b23) (w 0x40419983371216 0x46c08c80d3192e 0x15ac2b488f7121e 0x224046870b0642)) (q (w 0x2ac05480a70116 0x21ec47d4ae98a96 0xe242068c8f068e 0x1c44387839906e6) (w 0x248c33787570e42 0x2204046873b192e 0x2a404e808b0112 0x2ae2b588f70156))) (q (q (w 0x23ee306870505f5 0x29fc0558b4511fd 0x213c51b885114a6 0x176c2b885ab15d2) (w 0x22405480ad0bd6 0x2ae38c854b011a 0x402574cd910e9d 0x2d1608d81190182)) (q (w 0x246c3a787ff0155 0x30ec6ae40ab95d2 0x4ec2c84ae98a6e 0x1f563ea83e89877) (w 0x364640e886713cd 0xdba6cac6670c15 0x28243064d998276 0x367633187ce9b37)))) (q (q (q (w 0x244a6cfc26107cd 0x2a42f585bb0156 0x12fc2c54da1815a 0x13dc28286d29b47) (w 0x36961c183e689ef 0x1c7a6d3c3770e21 0x2ec26d4c3a30d46 0xeb438f4dab8682)) (q (w 0x340443243ad8d2a 0xe645ba4d0193ca 0x1ffc2e285ea96eb 0x36b605680a91226) (w 0x19d633a82b10da9 0x325a6d7c32b0619 0x332c3b44db193ce 0x165c4fb4db3875a))) (q (q (w 0x332c5b28db58b32 0x1a4c1d789dd192e 0x28dc38e8721075a 0x1c2c428884f14a6) (w 0x245c59b890316b2 0x368447b89130b56 0x248c2b685690bd6 0x242c39c873b124e)) (q (w 0x22c0448881011a 0x2b405480a7013a 0x2763a787ff117a 0x22063a787190e79) (w 0x36b245ec14d191d 0x220448bc9270ad2 0xdaa440c09d07ba 0x741cb8399027e)))))) (q (q (q (q (q (w 0x36842d584c10e42 0x18c04680670bd6 0x2b4054808900ca 0x2741ee86570ffe) (w 0x249c385884f146e 0x1d3c44086870e6a 0x19844f288fe80c7 0x1c2c4288a5300c6)) (q (w 0x1d3c4408b7f013a 0x294c57f8c9680c7 0x22c044808d10a2 0x15a44898b2f0e16) (w 0x18e031891f013a 0x17aa440cb4f13c9 0x2ac4898b2f150a 0x2743ff80ad0152))) (q (q (w 0x29aa031c91700c6 0x2d6a055c09d16fa 0x1c4465a89270e6a 0x16ac055886510e6) (w 0x1ffc05680a90bd6 0x18c48383770e9e 0x5241f44063813a 0x21445298db0813b)) (q (w 0x248c4858b7d0e16 0x22404687350e72 0x276a045c74f0116 0x28dc46d871d0982) (w 0x1a1448d884f08be 0x19c36884710e16 0x176c2d580a700ca 0x23404489271b42)))) (q (q (q (w 0x2a405685eb0116 0x196031890f0ffe 0x29fc30486671661 0x1b9436f870b10a2) (w 0x125c21884c116d2 0x29c033849111b6 0x22c04689271b42 0x18c48787ff015a)) (q (w 0x19e3a780651246 0x1c844818399063d 0x75c4278a371576 0x117c48d8a710e16) (w 0x242c03384450aba 0x1d3c03289230e76 0x249c6d085db0b56 0x17ac045808d0112))) (q (q (w 0x243c3ff80a9015a 0x1d0457c406580c6 0x363c59b891b11ee 0x2cbc5ac890b1206) (w 0x249c6d085db00ca 0x29c044808d0116 0x18c48785eb0e9e 0x18e05487ff015a)) (q (w 0x1961d0832b14ed 0x74a033c42d08d5 0x22611982310372 0x17d40f088250c2d) (w 0xcec385408b8742 0x7f40ea81be811b 0x2a61d28720814f 0x1c7a055c25f056d))))) (q (q (q (q (w 0x29fc30440ad96ae 0x2ee20dcc8510bea 0x1d06351871f051a 0x182a3a7c3c115c1) (w 0xc2a3ffc5fb035a 0xeec396482585ae 0xfb414182b691b7 0x2a1c62848f787d2)) (q (w 0xe6c58848ff94fe 0x241e0f783169207 0x1962485c81d1595 0x97c108490f849a) (w 0xdec388491384c6 0x246e4fb809a922f 0x30ba48fc3cb062d 0x5c5064923874e))) (q (q (w 0x276e0318a8a924f 0x22b2506c0d3018d 0x18c00a8019002e 0x29de0628d78915b) (w 0x2132545cacd1159 0x18c00b80150032 0x5400c880a9597 0x1262566c063002e)) (q (w 0x3f257cc4950a12 0x143c03340fd818a 0x2c4614d8c7a80cf 0x34d220ec41d0c85) (w 0x1aec31546438682 0x2cc601e8cfc965f 0x33ea04dc0a50135 0x17f458a4b578d6a)))) (q (q (q (w 0x2d6628c8c16962b 0x317a5adc5f71b11 0xcdc6924b699156 0x2dee1918b7a96fb) (w 0x331a4efc03d13bd 0x54c03a4b7f814a 0x19a43ec4c1780c6 0x2d8e31e8b628fb3)) (q (w 0x1582493c063124d 0xa8c4934c5181f6 0x31ee025823098bf 0x23aa663c18b141d) (w 0x157a67dc6610cae 0x34962eb8cfd88b6 0x1caa69ac6c30e59 0x36262eb8d798d82))) (q (q (w 0xe5a6c7c3d11a69 0x36b61228da182be 0x36c6031824b0d01 0x15826dbc1f3062d) (w 0x1f9c4b14db981e6 0x17d430447e792ce 0x18c00a8ade9b77 0x259c57689969b7b)) (q (w 0x1caa6dfc70f0cde 0x3706031872f198e 0x26226e1c0c50279 0x19bc4cb4dc58cde) (w 0x162c0ab813c9b8f 0x71c4a24dc98b26 0x346668c870e9b97 0x255a6e6c4e10985))))))) (q (q (q (q (q (q (w 0x2d2a6e7c95905be 0x7ec0df4b4b8bee 0xa4427f87ec9ba3 0x1ddc390871d0afa) (w 0x27e40484dd3946e 0x12dc099813b00ea 0x156a6eac063097e 0x375e2db872102ea)) (q (w 0x37663ad879b0471 0xa9460f827706d1 0x20541248dd50cb2 0x12dc25f8c9700ea) (w 0x4ec0998139097a 0x162c4b04ddb80c6 0x377e28a89da9bbb 0x325a6f0c49b1421))) (q (q (w 0x17a42f685290302 0x37965aa8af29bc7 0x2b826f3c56112bd 0x22d437e4de983e6) (w 0x37ae03185e1034a 0x259a6f6c269059d 0x37be4b1896908e2 0x37c635f86c30d5e)) (q (w 0x1632075c0eb011d 0x23a6f9c12d0b42 0xf0c64b40f781ee 0x18cc3804df5878a) (w 0x37e635b872a9bef 0x160c2be81730ed9 0x37ee39a872a8edb 0x51c3ad857919d9)))) (q (q (q (w 0x96c1ae830909b6 0x33644f68a5d1b4e 0x21444278a530f0a 0xddc16f89c70e16) (w 0xf4c4ad895912ae 0x258c64b83c5079e 0x1aac35886b712ca 0x23f44478dfb054a)) (q (w 0x6cc658425b8732 0x51c332875b1a8e 0x30bc1ae835b09b6 0xb7c52e8da7199a) (w 0x21443c28a5306ee 0x21643aa884f13da 0xa1c3cd875a9963 0x192c324814f0996))) (q (q (w 0x185c33a87110da6 0x258c3328b350bfa 0x325c36086c512ca 0x28146588959079e) (w 0x215c529882d1082 0xe6447e888f10a2 0x256c152868712ce 0x96c4e3870b138e)) (q (w 0x19d60d385f08997 0x33b6385832f1256 0x19242bb85951bb9 0x294c4168cd9166a) (w 0x33b26a3c5fd0cca 0x25944b18d4710a2 0x1b04362851305be 0xeec64b89590a1a))))) (q (q (q (q (w 0xa9439284cb078a 0x132e12d89670d0e 0x2214676c9c70e15 0x335c5c14d478996) (w 0x188c31889410cde 0x23f4447895d08ba 0x15a44af4ddd89e6 0xc3406d85671bfb)) (q (w 0x1c5a2b3c62b03ae 0x21445298385013a 0xf9a38bc8590eaa 0x37f2158c3830562) (w 0x325c6ee856708ce 0x32c44ac83cf079a 0x23f4447895b138e 0x132c12d89670732))) (q (q (w 0x215c420885114a6 0x255c6a3884f13da 0x255c265872b0e72 0x1cac39c89c68acf) (w 0x256a6eec9570996 0x23f44478cb10e72 0x1cac12d89670732 0x37744ab8d470996)) (q (w 0x7840f181ca8997 0xb8c20d87469963 0x32c4183861905c2 0x36fc26b875f0f1a) (w 0x19bc53386090e2e 0xeec4ad82b10bea 0x258c6ee84cb12b2 0x28144f687550ace)))) (q (q (q (w 0x213c42c8a7f14a6 0x255c6a3885110ae 0xe6447e888f1192 0x2aca158c25b12ce) (w 0x159e4b384cb94a6 0x25940eb826b1ab5 0x145c2878b490c32 0x7042188491088a)) (q (w 0x219440d8a670c12 0x12c2fa866f1b4e 0x257c2b4895d0a52 0x30cc19e892b18ba) (w 0x208c428870b0642 0x96c4b389630ace 0xf4c64b83cb12b2 0xac41e0895b07a2))) (q (q (w 0x1c5e6fe895c8acf 0x2a4c495863118ba 0x256c3858c33067a 0x2a4c26588509527) (w 0x325c4ad85670d8a 0xf4c1e083d112b2 0x96c4b382b10796 0xf4c1e88c9684b7)) (q (w 0x159e5298b048563 0xddc549cc270e15 0x255c6fa89c712b6 0x325c1e689590562) (w 0x369a613c25b031e 0x259432c8661169e 0xa741e68959184e 0x325c4ab895b138e)))))) (q (q (q (q (q (w 0x1ca40c782b11bea 0x96e12d85c904b6 0x3572158c73b1b15 0x1ca64b0885f146e) (w 0x255a613c32f12ad 0xcf4197895b193a 0x11c44b14c9d9256 0x4526a3c6251963)) (q (w 0x25926adc0d301de 0x13a432b8a250d16 0x1d42f584dd0a3a 0x46c2ae80d70a8a) (w 0x6fc0e682250232 0x18ac2328d5b1172 0xc840d386350cde 0x28960318967138e))) (q (q (w 0x37f2658c6311961 0x351c658895d144a 0x12c5a24a2592ce 0x257c2b481a712ba) (w 0x31ee3198c7a9a8f 0x46c13b80d70729 0x22642a44d5b8452 0x34e41ca801f01ae)) (q (w 0x89413b8d8b03a6 0x1a5c4b2422580c6 0x16a457588a11b7f 0x228603183730b2a) (w 0x1964438856712c9 0x17cc2d586e70e42 0x89411588a10bda 0x69c20b83731ab6)))) (q (q (q (w 0x2d5c4b18c7b0e76 0x271c1db8959144a 0x25a41cc895710f2 0xa74152832104b6) (w 0x32c44b34225852e 0x25740258c7b0462 0x30cc07a895f0ad2 0xa5c11283bd0636)) (q (w 0x96c4b48c9713b6 0x285c43c42258642 0x15a44ae804b1866 0x6042b0811912be) (w 0xc84112818f0316 0x170c67e4225993a 0x15b44af895d0acf 0x3d456348a18ad6))) (q (q (w 0x304c0fe8092944b 0x123c2f58c1b0c6e 0x34c2a385450096 0x69c08a81190636) (w 0xd542bf4ac78a52 0x259c60d85950e26 0x1eb42fa847115d2 0x21c429b896314a6)) (q (w 0x146439089610c56 0x25a41cc85ab0b7a 0x1ca4556435584b6 0x1cec2ca859d12ce) (w 0x2b1a394c5f10bd6 0x1ca428a8355062a 0x28944af81a70a52 0xc8412d89690732))))) (q (q (q (q (w 0x256411288a11256 0x170c62e4355876a 0x1ca64ae856912be 0x894450892b06aa) (w 0x11c439d896686ab 0x119c28489630be2 0x24ac0d385c30abe 0xd5443c8d471142)) (q (w 0x25c190825b12d2 0xd5611288a11256 0x259c512cce112c9 0x237c31984311152) (w 0x14542888c2b0922 0x378a563c5ab0a32 0x124431985410e7a 0x8c264ec25b092e))) (q (q (w 0x68c18a80750592 0x151c220811b022e 0x11c44b386330932 0x2b1c64e845d12c6) (w 0xc844b4804b0a52 0xf6461988a11256 0x25c04c825b06aa 0xf643948063044a)) (q (w 0x264450892b06aa 0x89612d8225012e 0x1c2a18ac2970df5 0x5642f54225844a) (w 0x15242d58533116a 0x10c439089670b2a 0x17d430484710e1e 0x25944288a5314fe)))) (q (q (q (w 0x213c51b83991ad2 0x198412d8969044a 0x16ac2af435580c6 0x25941aa86588e53) (w 0x96c4b483991ad2 0xa94112884f146e 0xa8463e8963053a 0x63c5cc4355854a)) (q (w 0xdba1aac355192e 0x2dd44b44ac78266 0x8944278a3704b6 0x31f61cc8a4e96eb) (w 0x213c51b825b12d2 0x123a64ec58d044a 0x14cc68b842d0dca 0x138c33f8b890986))) (q (q (w 0x95c2fd860e9963 0x255c16f83610476 0x25641bb895b077a 0x135c658863d1bb6) (w 0x1c3c0a7859b00be 0x294c53f86610e22 0x162c08e88510f0a 0x27743ed879d0b56)) (q (w 0x232447e87210b6e 0x61c64b827f14d2 0x35744b0859d193a 0x25a41cc835512be) (w 0x8944278a3704b6 0x258c3cc89668c1f 0x19644b28d690d16 0x325c4ed829d0c1e)))))))) (q (q (q (q (q (q (q (w 0x167464e871f030e 0x257c6ae896116ea 0x96c4b4839906aa 0xd56112884f146e) (w 0x20344ee85b30b35 0x53c131874b13ee 0x2bcc34f860b1616 0x183e2fb8b050cce)) (q (w 0x29044b08d5d1bcd 0x28dc1cc87210b56 0x96c4b48225109e 0x1d223ccc1870316) (w 0x37443d08815015e 0xd844b181c10476 0x17e42fa85fb0c22 0x323c58584370e0a))) (q (q (w 0x375408e895906fa 0x1e144b0858d097e 0x16540a7827f0b56 0x197c33087110e1e) (w 0x259414e86870cb2 0x29fc529871f0c1e 0x232444788fd10a2 0x28dc1cc8a690e42)) (q (w 0x96c4b48225109e 0x257c216855e901b 0x20342b88d5d0982 0xa7432c865f09c6) (w 0x183c4b28799192e 0x29a439086870b56 0x23f444788c90e3e 0x29fc12d89690732)))) (q (q (q (w 0x213c51b885114a6 0xd561aa895d044a 0x25723ccc66512c9 0x143c406cc150c1e) (w 0x232457985950b16 0x294c53f88fd111e 0x1a1c1aa84f310a2 0x35a44b187210b56)) (q (w 0x28dc38f868b12ce 0x25a41cc8225109e 0x119c2af4b7584b6 0x25846ae895f193b) (w 0xd546b4896316ea 0x28dc1cc87210b56 0x96c4b48225109e 0x35742af895e96eb))) (q (q (w 0x195c25e850f12c2 0x1a1c1aa8b7512ca 0xe6439085ab0e3e 0x25a4112884f146e) (w 0x5640d44b7584b6 0x17ac2a483fb020e 0x118428488990bd2 0x257c2b0855f19fa)) (q (w 0x16ac1aa80971aba 0x213c51b83990e42 0x2dd4330870f0b2a 0x2144529825b12d2) (w 0x30144b04cb1844a 0x1c842d583551962 0x16544278a370732 0x25a45ba86610e1e))))) (q (q (q (q (w 0x8944288a5304b6 0x223c464880c9963 0x21445298a7f11fa 0x1a1c390835509e6) (w 0x1a2c4b38d6912c6 0x28dc38f8cb112ca 0x25a41cc8225109e 0x35744b0480d84b6)) (q (w 0x119c287895f0b16 0x25946b48963101a 0x198438785951962 0xe6439085ab16ea) (w 0x2144529825b12d2 0xd54112884f146e 0x119c2968d20844b 0x20360e0827c84b7))) (q (q (w 0x2dd62f686e90bd5 0x1cca658c1851b85 0x18c45104d218d8e 0x12dc6f980749443) (w 0x12ec1284d5b80c6 0x10b426044bb803e 0x644024dc38a1e 0x20160318017002a)) (q (w 0x197432b829f049d 0x37562d185909ba3 0x18c2d385a900e9 0x2fce0c78bf29bb7) (w 0xf341b4829f0e65 0x189c66386249bbb 0x3232663c0630636 0x35da646c0630032)))) (q (q (q (w 0x139c29a46db8db6 0x265a6bbc5ed0be2 0xc7a6f1c9c30742 0x4fa6f3c72d18be) (w 0x377414f837102aa 0x1ccc2af85171b7a 0x29142e280f901f6 0x37fe13b81d29be7)) (q (w 0x1d26cac5f71b29 0x168e03185a50b46 0x1acc2d2c45d0c51 0x99c17b4e018c5a) (w 0x1d2701c1c91432 0xda41b582450266 0x99c3e54e0580c6 0x1d603180749c0f))) (q (q (w 0x13a507c063141d 0x18c026404f80c6 0x229603188a4809b 0x22d2291c0630a45) (w 0x18c34048b580c6 0x6603180188d03 0x5a00ac0630029 0x18c463401780c6)) (q (w 0x27ee03189fa918f 0x2a7a503c063140d 0x18c56f4a9f80c6 0x2cae0318b2a95bf) (w 0x34e2007c063001d 0x18c4fc4d3980c6 0xa7c3568c8c80c7 0x524fcc6570cba)))))) (q (q (q (q (q (w 0x34ba704c6ad0d5e 0x34be19482e103b2 0x1fb2133c2671b3d 0xc5a6cfc71f14d2) (w 0x12843b44e0b876a 0xe3c1c680748943 0x383e37785ec9c1b 0x1c42124c249002d)) (q (w 0x16643b44e11969e 0x27746da8d829c27 0x1c8453485b30ece 0x33744288a53199a) (w 0x360a6dac84f146e 0xeac6668cef0ece 0x33343498c34999b 0x294c51b8cdd1b6a))) (q (q (w 0x17ca666c851109e 0x14b46004cef8b2a 0x99c4fb8c289b07 0xfa41f385970b32) (w 0xddc1cf8a5d1b4e 0x36d62d488b487cf 0x1d4634b87511619 0x60e2f981830bd1)) (q (w 0x385619e832f12d9 0x3854498832b1259 0x2bb40c988949c2b 0xe043eb886507d2) (w 0x30a40a48ca2912b 0xfa44f28aed04c2 0x1f5c4328873020a 0x12dc03a41058702)))) (q (q (q (w 0x9862c6858b0266 0x30a637886e504f9 0x30a416a867f04f9 0x25c03a813f097a) (w 0x7dc18d4ca38132 0x1cb435b8dbc9c2f 0xd0c54a4e19972e 0x1a7e34f88829c37)) (q (w 0x452441c29505a1 0x1bea70ec347034e 0x356a70fc6af0586 0xf2c3994d5b8b82) (w 0x388e02881189c43 0x389636286c71b79 0x2972713c3d1062d 0x18c43144e2994aa))) (q (q (w 0x38b658289a09c57 0x1c40ac85350bd5 0x5400b88549c5f 0x1b146014e318032) (w 0x119c00a80449c67 0x1cdc3984e3588ca 0x1e343af4e378d62 0x1bdc13a82ce8f1b)) (q (w 0x1ad46de4e398dfe 0x1af46de4e3b8d66 0x5c71a4e3d8d7e 0x5400c88489c7f) (w 0x390e14b86fc9c83 0x17ca722ccc71b55 0x18bc7224e478a6a 0xdaa722c1f70682))))) (q (q (q (q (w 0xd0470b4e49876a 0x3936232862a9c97 0x119c1df83bd1c7d 0x3ec1df831e9c7f) (w 0x39461c083e89c9f 0xc72729c0fb1c49 0x169272ac3d301e2 0xd1472a45a58d8a)) (q (w 0x395e0f9831e9cab 0xd7272cc7a911ed 0xdec48b8ce999d2 0xf4c2e587329cb7) (w 0x397e076834e9cbb 0x27ca715c45f1c55 0x3cc6de49f38242 0x157c2b084671cc3))) (q (q (w 0x399635d87329cc7 0xccc733cb4f13cd 0x1ab43578dbc9cd3 0x2e9c5c485909cd7) (w 0x39be1de84149cdb 0x1cec5054e718582 0x390600b8e409417 0x39ce5dc8a350e15)) (q (w 0xe5273ac73b0ce9 0x40273bc07100e6 0xdc273cc185018a 0x231a73dc18b030a) (w 0xc1a73ec075096e 0x13546474e7f93c2 0x3a0e38786d31d03 0x31ba742c56910a9)))) (q (q (q (w 0x3a1e19083270636 0x259c4b289c717e1 0x88c13e4e8992ae 0x6a408b8349044e) (w 0x4cc2f5810100ea 0x157c2a3848d06ce 0x143c2838443174e 0x7c00d858b095e)) (q (w 0x174c1dd83cb012e 0x3a2e24485e8844f 0x89e1138363174d 0x2572746c2d713e1) (w 0x2c0c4d54e8f8ad2 0x16f42c54b03935a 0x3a4e47586109d23 0x1c84553caa70c11))) (q (q (w 0x270c4df85f71d2b 0x21cc40d86109d2f 0x17ac1fd873c9d33 0x3a442c485070bd2) (w 0x25a2113c227174e 0x3a6e4aa8c0d16fa 0x17a274ec81b0c19 0x366c3854e9f8e6a)) (q (w 0x3a865048bd69b37 0x366a751c66716f9 0x704752cc33171a 0x18cc2f4873b1946) (w 0x12f428384430c5a 0x6c218858b095e 0xd8c0998367003e 0x89e2de8227174e))))))) (q (q (q (q (q (q (w 0x2d8c4b281c712a1 0x3a9e5c68ca38c1a 0x17aa754c5fd0c2d 0x2572755c5e907f6) (w 0x258c4af89651746 0x2ac616c8ab09d5b 0x17aa757c8eb0c11 0x4f45d34eb182a2)) (q (w 0x7c00d844300e2 0x4f2759c097044e 0x11c44c44eb582a6 0x29e31880a69d6f) (w 0x4f40a885bd0bd5 0x122404b801b174e 0x1bf2113c2271d66 0x2a8c3904ba78e76))) (q (q (w 0xa9414e86589547 0x255404689989d67 0x3aee39e85e89d73 0x78440b8a1b13e9) (w 0x27044e1897b17ae 0x3ae275ec955137a 0xcac5f84ea19d42 0x27044cc89c312f6)) (q (w 0x3b0670a870a9d7f 0x1c84439881b1d5d 0x5a757cb8d1d7a 0x6fa75ec3cd079e) (w 0x3b161508ec3848e 0x2e24763c5bf0b15 0x3a4a764ceb3044e 0x3b2e39088731036)))) (q (q (q (w 0x110c038813d1cd9 0x3b3604a801f0036 0x2694767c569135d 0x2a8e5c68aa31da3) (w 0x2fc2769c1a500e9 0x27044e1897b064e 0x3fc18d8ecb1dab 0x88c5fa85ab0b76)) (q (w 0x1bc1aa81d50c66 0x39b409e8eb502a2 0x372476483990862 0x70400d82271712) (w 0xa8414e8ecd037e 0x1632764ceb3012a 0x5a765c18f030e 0x3b261138ecb1d92))) (q (q (w 0x3a62766c62f03a9 0x70475f872119f6 0x10c422180731d9a 0xedc152801f0732) (w 0x2e242c585ab078e 0x3b2c00b8ec5079a 0x1c8267dcec9044e 0x18b43188ebf1862)) (q (w 0xf1c1cc843119f6 0xedc5c4858b0b56 0x89c7658017079a 0x29ec6764c319d92) (w 0x3b4439088731396 0x3a92676c5ab0b76 0x11043198075101a 0xcac53a480d8862))))) (q (q (q (q (w 0x20364068cec94eb 0x110403a81cd04f9 0x30c44068eaf0c6a 0xa5c14e83990862) (w 0x5c1e383cd076e 0x162c2d581331d96 0x39b41b182271712 0x36445eb480d9d92)) (q (w 0x30c64b489c31332 0x2032676c8eb1d2a 0x89c76580171d66 0x203627286fc844f) (w 0x1c2c4288a7f1d4d 0x23ac3884cfb9866 0xfce1f985f29b23 0x31407f8eb50235))) (q (q (w 0x3a960618eb49d33 0x25a21f9c3f507e5 0x29e45eb4ea79daa 0x271c4e84eaf9216) (w 0x3ad60f089f493a3 0x544238ce10041 0x16ac2de8e410032 0x3b162de80189d7f)) (q (w 0x9f2764c1d104f9 0x18cc39b81d10722 0x18ac31b4ecd8de2 0x6a408b8311068a) (w 0x61c75283c10bd6 0x3b5439c83d49dab 0x4c403a872b1d9a 0x24c129848d018a)))) (q (q (q (w 0x141c04c850f0886 0x2e2426f85130856 0x39b40c382270b16 0x31407f4ecd8b7e) (w 0x3b5e21484689dab 0x3b6604c8b890b15 0x3b6e3168ed70c55 0x263c76ec5691319)) (q (w 0x33ec19986331dbf 0x3b6c1cc8eaf044a 0x16ec2d582a10862 0xf5c1528ed90132) (w 0x3aba76dcecb1d9a 0x120c76b4ee18642 0x18ac5c68cec9daf 0x16ec04c8ed70862))) (q (q (w 0xa8476c85ab1db6 0x3b2c1cc83d7054a 0x118402242a19d9a 0x15842af8dbd01f2) (w 0x6400a88b899db 0x162a771c5cd1db7 0xa8439d8d171992 0x17dc3338e949dcb)) (q (w 0x6400a8e95908e 0x3b942d585bd1c82 0x89c1cc8431077a 0x3b961508ecd1d96) (w 0x4f40aa8ee1082d 0xa5c1cc84311cda 0x25a2770cecb07b6 0x3b82773c97b064e)))))) (q (q (q (q (q (w 0x110c00e85e10b56 0x1cec37e848909ca 0xa9476c82970542 0x3b2c7668ee507b6) (w 0x36fe6df89628bc3 0x162c5c485071d55 0x372e6e589589d57 0x10c41de8ebf1d55)) (q (w 0x15a44d24eab9d96 0x3b8621f80749d7f 0x3a4c6c882f11449 0x294c439881b1d5e) (w 0x3a9c512c72110e2 0x16ac47584311d2e 0x178475583db1db2 0x89c1cc8ecd0542))) (q (q (w 0x10ac04942a19d96 0x6474a45e19712 0xf2c749c5bd1c82 0x16ac1cc8431078e) (w 0x3aae31781d09d2b 0x3aac74489d11d5d 0x16ec0e085ab1546 0x10f421f807504fa)) (q (w 0x3b1c1ec82970122 0x3b2c1cc84311d2a 0x162c1b1813306ce 0x89c736813b0bc2) (w 0x10c474943d98542 0xf641db83bb0b56 0x39b409d85e10b16 0x89c1cc8ecb0542)))) (q (q (q (w 0xf6604c83d48543 0x26344c98ba3132d 0x15ac4974aa3931e 0x3a4e59e8b149747) (w 0x25a21fac3f51161 0x1b2c45648b19902 0x320616c8e5a8d97 0x30ea72dcee70e15)) (q (w 0x162a74ac0150a22 0x35a22f0ca010bc2 0x3acc1504eab967a 0x4f42448eb09d9b) (w 0x16fc6e4858d1992 0xa8476589eb002a 0x1bc6e84eb19d9a 0x3b666648591027a))) (q (q (w 0xfcc2b58acf1021 0x3b8c04980411c62 0x3b642468489087a 0xa847658eb107ae) (w 0xc6a1f9cecd044e 0x12f44ed8dbd07ea 0xf5e1ed83d70b16 0xf5c1f98b590029)) (q (w 0x89c1508ecb1d62 0x301400a43d79d9a 0x196439285e887e7 0x1c96195870a87eb) (w 0x1224130824507e9 0x1cf21fac2a107ae 0x17ac2f483fb0dbe 0x332424483f50cb2))))) (q (q (q (q (w 0xa84130858b048a 0x15ac49f43f587ae 0x2d662df83f487f7 0x33242c883670cb9) (w 0x3ac674a88b8980b 0x325c0d383331595 0x15ac19088110232 0x1c844398a7b0e16)) (q (w 0x212402080930b56 0x10f475888551023 0x89c1cc8c05091a 0xfd47668e950542) (w 0x89e5ac8ecb07ae 0x164c0ab81870279 0xf5e0fb862a8543 0x256a1fac2a51c85))) (q (q (w 0x19d25acc37b06ee 0x6fc04846758e72 0x390e7568966980b 0x3ab64b38b3512c9) (w 0xa8600e84bf0541 0x157a4f8c32d13e1 0x283c3954eb18b9e 0x3902766c5cf1d62)) (q (w 0x196425e86870e3e 0x17346de4ee58cba 0x110a774c9e3144e 0x2bc44e14eeb8c66) (w 0x2836506803e95e3 0x89a776c5bd0a35 0x1a5c4df42278b3a 0x1a2c4dc4eef9376)))) (q (q (q (w 0x2e7a777ceef0d1a 0x3b1a778c71315e6 0x3b1e664844309d6 0x16fc39a859d0bd1) (w 0x3bd600a813c9de7 0x3bca77bc2c50df9 0x3562763cec70912 0x265277cc2270b7e)) (q (w 0x162a77dc987073e 0x13ae664844309d6 0x6c0e882531851 0x5441c88075027a) (w 0x25c04c8d170bd6 0x2e2426f85070c66 0x16742c5858d09d6 0x25dc61188ee9dfb))) (q (q (w 0x2d2e5a589869dff 0x13ac39d859d1d15 0xe9c5a54efd9dfa 0x28dc3908b4b9dfe) (w 0x3c06428884f14fe 0x30967808c250e15 0x3bfc5b1832d12a1 0x2b7c493831e9e03)) (q (w 0x7fc18f4f03802a 0x16446588ef51e0b 0x32c472b8ef49e0f 0x170478386390b22) (w 0x2d2a783c5bd1712 0x3abc385885114fe 0x2e9a785c8791e13 0x3c3e35a8f0d858a)))))))))) (q (q (q (w 0x16ec2d58f0b1da1 0x24d42b489329e23 0x3c4c6a389c69e27 0xc844e58327065e) (w 0x3c1c7888ed11e12 0x89c218844300e2 0x16ec2e0859d0b56 0x3a6a197cef91dfa)) (q (w 0x29fc5b149c7971a 0x3abc3858efb10a2 0x306a74dcc331a8f 0x10c474d4efb834e) (w 0x1c2c19083169e0f 0x317c38e887314f6 0x69403a88770d0e 0x1104783873b1836))) (q (q (w 0x17042de89c70b56 0x156430c49c78b3a 0xcb42688a1b13da 0x25ec16f881703c2) (w 0x2f5c60689bd12aa 0x15665c6898b135e 0x23cc439881b1e01 0x30941908b45034e)) (q (w 0x18cc4e385591e12 0xcbc24684890c5a 0x3bf42d585c10b76 0xcbe77c82270862) (w 0x36f22acc1891d49 0xc6418b804103f2 0x138f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,15089733908562725355524),(7,999919526484476058),(8,140202162528439),(9,7121298996997744017558),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,1387139475112747028),(18,145140366901257),(22,9408713264989821378611),(23,1040437629345521833),(24,7748194932568920649095976520384518),(25,886454532439454422123831173156),(26,106663500726279),(27,1333096279584350215),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,1513254010252525640),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,586854610503392973041473765539),(50,69826370871351),(51,126457461932231),(52,17114341535),(53,911232071944355007634801967177),(54,7158066364011812626543),(58,13691617436),(67,14942214005766452543494),(68,8560118009301235474568),(69,4685968447310448222249),(70,25233465385),(71,106663500832914),(72,106664373272722),(73,113812473921682),(77,14462675240287337824262),(78,96717496956336108619628573),(79,1333096279584350225),(83,70428452293638345199009955),(84,1720444882952658975),(85,11216124833512066236456),(86,572017631990104124),(95,126033542186047456325828627),(102,11363446580123690835993),(103,1243008891927830546),(104,1243022086335823893),(108,85772108734610),(110,104576178997238185388007450),(115,28317832031714857941190544562782150670487830790150),(116,10256777044239291973655),(117,873787398823288983),(123,968380583385489559),(126,100065961246871),(127,963857191877664914),(128,963870386419851410),(130,8518926489951012281881251255730180),(181,210015244001311),(182,8707921669664318021834),(183,32989040255012),(189,130869688240410236721250326),(193,9445723872019407405208),(202,1297054836638056472),(212,864779649745649816),(220,207265190436932),(229,10773132750418941878306),(231,11476992165),(232,11275640994),(233,11544076450),(234,11544101029),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(256,819750800968704162),(257,1035923583082487970),(258,1035927981531652258),(265,6166585413865649138679527527186440),(266,10920972421984172711944),(274,1564724),(275,1062977619862528191),(292,1058459173606678686),(299,1342130966160039973),(301,1085494518219399370),(304,8670969634721742938284),(307,11806407135271785529389),(309,130857655943341),(323,1342104577746755623),(336,71032583252144118314819770),(344,8892402629997260972201),(346,11215908654132681343016),(347,11216124826914795126824),(348,11216124835161333678124),(349,11216124835161333661736),(359,864788446912544936),(360,1080961229026328744),(361,1080969476504428716),(362,1080969475564880040),(371,122103647846613067556470802),(394,72846562344937562891083951),(402,127006881923183),(407,596758434193036241241678299322),(410,851282594758877330),(426,13825990708),(442,1387144423317872681),(456,12886450362),(457,3187019),(470,1720444884227645487),(472,1582186424452580546205703156662278),(491,1071983718196240553),(492,7637816842660053696670),(499,520014601475679293119973091949611313053700),(505,71032583247640517277892755),(506,9445818463005819003055),(509,139648178307159),(526,178125917454405),(528,1878046129221296178),(531,1071983718800384166),(540,1459208065542299714),(545,112163609419970),(552,12027664488512367419458),(553,56831109137904124992277285376623132694),(564,963883583378350274),(565,1035941177416278210),(566,1035945575865442498),(568,8523751527),(592,145655974592827369775372087065332959723524),(605,7637866384454172639403),(613,229255758225467),(616,486442641329258546),(617,229253677752355),(629,999919527222878402),(635,1657386792527847503),(657,1148549312122773662),(666,1080978823360118984),(684,122608030015637),(691,14430101705),(695,1080956278068961333),(721,14832853164),(722,9408884439712907468966),(732,235235811468354868127023104006),(752,70730351792736861527957666),(768,1612349146650714147),(775,517288350941779767915428028359038096949252),(800,1039908020416364322709259640882),(801,869295345141883030),(803,90069069184355891866329122),(826,1148539964730384537),(831,16108069098),(832,1071985916682657962),(847,117572721930475793989894150),(869,76775645036653653402173598),(877,8892407134145973289120),(900,231453774987314),(907,14362935348),(914,25233465399),(916,14430027871),(927,14351864145614343290884),(928,1720571878760570927),(929,14499438098204019703812),(930,1769969080590188548),(931,14647012050793696116740),(932,14942159955973048942596),(933,14794631044877875544068),(934,15089787958356128956422),(935,1148524020133863590),(936,572015983461122086),(937,2433080),(938,3547457),(939,25501802541),(941,14315015698961427202052),(942,1541621601013594069809542570573828),(943,14610163604140780027908),(944,14794640053176776130566),(945,14942204997467551956996),(946,129660319644891343849947155),(947,14351918195407746891782),(948,1582216129875072045039775274549252),(949,14610172612439680614406),(950,7018411948854286449054533474811925),(951,1148521271623344298),(952,176480139984958),(953,3514711),(954,1603402420199915541),(955,3383643),(956,3252501),(958,3252503),(959,3186971),(960,3219739),(962,3416379),(965,3219749),(966,10810134324956612395012),(968,3186983),(970,3252519),(972,128650444644404),(973,3186987),(974,3219755),(979,2498855),(981,3350833),(982,3416411),(984,32989308690473),(985,3449141),(987,3547445),(988,2547768),(990,3449143),(991,3547447),(992,3383611),(993,229254751731762),(995,3187007),(996,3219773),(997,1541621604640814286542195166150660),(998,3219787),(999,495455339551440964),(1000,106663500726277),(1002,14056711752231344865312),(1004,195720250826797),(1005,3219805),(1007,3219781),(1008,3252549),(1010,3187015),(1011,1080992568865316916),(1012,3252551),(1013,3481929),(1014,2271904730338006148787891343589382),(1015,3318091),(1016,106663500726289),(1021,3383639),(1023,195720317820963),(1024,208914457665605),(1025,13909115278344526905364),(1026,927843789497942074),(1027,873790697559441448),(1029,1035934577795940454),(1030,77380144857966262630260912),(1032,42207512323886022780537926327393247294),(1033,210015244394575),(1034,106663500726324),(1036,59380205027364),(1037,3449189),(1038,3481957),(1040,1927017100693637863179502787624964),(1042,11437233557519181594646),(1043,4685968447310783823923),(1045,14056914439506498437162),(1046,3416427),(1048,3481963),(1049,3187055),(1050,900826588974825544),(1053,11363640238757300838436),(1056,3481969),(1057,8560226109437932544153),(1058,202317723713584),(1059,1053948976305422442),(1060,1144020968852832382),(1061,873798394140835894),(1062,873803891698974784),(1065,208913383776309),(1066,963876983758012502),(1069,131954281685163),(1070,1400997),(1072,9445602264933595545753),(1073,881501563540767069599198150660),(1078,25233465397),(1079,1603340847884378153),(1083,77380144857966262831554733),(1084,12215189561),(1085,1711563576638349353),(1086,1387141124581662761),(1088,59377990434869),(1089,1080961228892078247),(1090,140203706269889),(1092,981897982089142466),(1094,1720444884026613847),(1096,900826588974825559),(1098,126946656792336658199937077),(1100,130305551278274),(1102,13356519129057466269770),(1104,13891960857),(1106,130305752391836),(1108,1080994768224878794),(1110,1071983718733037726),(1112,1144046262451822644),(1114,132507057873052),(1116,118210520432786),(1118,28110846062271158376595460),(1119,85772108750997),(1121,3984766966688788135956),(1123,1085498367852232860),(1125,1080994768224821443),(1127,1071986469458288813),(1129,968378385838825619),(1131,8043600154838470156311),(1133,1153061708312879291),(1135,936861435925414024),(1137,108208232837426736717086790),(1139,1720444882952609847),(1141,16108044397),(1143,195720318378052),(1145,14094177265709348806750),(1147,6491123774564741343056225133461536),(1149,107605761446326966176481300),(1151,15385070979222629425188),(1153,11437274092115052650518),(1155,855785096552456355),(1157,2924600),(1159,1071986469458370723),(1161,10920747242002669969446),(1163,208914457518133),(1165,15786225513309700026372409321471393796),(1167,1148520721666203814),(1169,11437553315291949621286),(1171,113261375971486),(1250,115463853326510728799469599),(1251,62266837902639098355761298),(1252,12886392889),(1253,117661167435830),(1254,819747495520706614),(1255,864791195288018998),(1256,105565330546741),(1257,118210789040281),(1258,6752269527285920612488),(1259,53881573146674),(1260,23958749244),(1261,113262516822174),(1262,14462598659850004201478),(1263,2089303612203088261587729672962052),(1264,2089281327771555914135819929124868),(1265,127008492937417),(1266,208914457567285),(1267,208914793111605),(1268,1720444884026351671),(1269,1148547112361484495),(1270,3383607),(1271,3088695),(1272,463904850171019305),(1273,15121510078609214046209153087049875460),(1274,1612350796187099174),(1275,14499483139698522718212),(1276,596758434229790089760484769832),(1277,1071985916682657955),(1278,93695551328666912121307177),(1279,93694961032856553415655449),(1280,999920078253678739),(1281,1148548761293119647),(1282,3481959),(1283,8892402629444485013660),(1284,3088741),(1285,1085488470234243232),(1286,7158066368411604271241),(1287,131404995747998),(1288,199018987479114),(1289,1630365194897940522),(1290,1071985917487964323),(1291,106115154305177),(1292,195720318345252),(1293,3383655),(1294,1387141124581662756),(1295,1148536116439687328),(1296,1040449724912836774),(1297,1153039716066787487),(1298,628946084139798303176699445310),(1299,127008023060630),(1300,1387139475112869893),(1301,195719982514212),(1302,207264854605860),(1303,13208364209366475857993),(1304,3088753),(1305,1697919189308276784),(1306,3088743),(1307,3383679),(1308,207266465431614),(1309,572019281995743288),(1310,2924853),(1311,252230719546621972),(1312,14899962010),(1313,1153043565163061401),(1314,17114521750),(1315,1153054010657808544),(1316,125736217911864370571698226),(1317,33249260510082084213694514),(1318,1400655222199984169),(1319,210021687222334),(1320,14429708438),(1321,3416445),(1322,3121529),(1323,1153061708514517182),(1324,1058466323385409690),(1325,3481897),(1326,208913383825467),(1327,13154549853),(1328,1724940787072729136),(1329,77380144655278989221634208),(1330,1720444884227965007),(1331,195720653889572),(1332,210015244378174),(1333,3448888),(1334,2629688),(1335,3088705),(1336,56629546909734),(1337,1153061708111864030),(1338,25703227447),(1339,117658147291287),(1340,69825297104952),(1341,3449209),(1342,2629943),(1343,3416421),(1344,14698602646),(1345,69826371108920),(1346,122604070223928),(1347,3416373),(1348,25502294076),(1349,8781695141206379839646),(1350,1085498367583903945),(1351,1153061707843354831),(1352,1148521271623344282),(1353,7181140024),(1354,869297544769233046),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1359,69823399079013472785457310),(1360,23891599365),(1361,886437612163975308768954900544),(1362,140754602877118),(1363,210563725279300),(1364,1720444883556876367),(1365,11363446581224343371796),(1366,25502294108),(1367,23892639749),(1368,1414164371814653978),(1369,208914793111611),(1370,13208364209366475923529),(1371,13208364211565834723401),(1372,3449175),(1373,1720444882952658999),(1374,25703579708),(1375,25703579740),(1376,3407928),(1377,1085495069049020623),(1378,15704367109),(1379,986391685037899933),(1380,210022760964190),(1381,927847088032825408),(1382,1035941175671111782),(1383,869295893421146248),(1384,869287647083937928),(1385,1153061707239137463),(1386,9445602263833278406807),(1387,14831550520),(1388,1720444884227596335),(1389,77380144830941916288123055),(1390,130307833176236),(1391,927837191354376338),(1392,869299193969451174),(1393,1071984270166581411),(1394,1085495069048692899),(1395,70126220762173494508462216),(1396,4685914397519326462002),(1397,4685968441262798757943),(1398,208913383825461),(1399,77380661164109754487144608),(1400,13135225826736404709444),(1401,25502244956),(1402,25300918364),(1403,945863568387721800245870182461),(1404,1044948926493917320),(1405,195728975388708),(1406,1387144423317872676),(1407,208914390458421),(1408,11437260579666835972118),(1409,13135162773048992120900),(1410,25502244924),(1411,13208332681418425950249),(1412,117571246064808974679588868),(1413,195719647043657),(1414,1612358492768493606),(1415,1513260607523635272),(1416,102266125508775),(1417,23958741052),(1418,1612358492768493638),(1419,486442641329111076),(1420,1044962120432017571),(1421,140754602934383),(1422,1720444884228071518),(1423,1612420071593664610),(1424,1153043564357484637),(1425,13577312605488510672937),(1426,11363446581224343412756),(1427,11363464596172608708628),(1428,11363487114170745561108),(1429,1004420926081917090),(1430,227055728476210),(1431,1148547113099509926),(1432,14462675234789779685392),(1433,105011884179512),(1434,208914793455708),(1435,968380035038912648),(1436,202317723713616),(1437,3449191),(1438,3137895),(1439,11437274093764252966950),(1440,13208364209366475661353),(1441,195728975347780),(1442,64684320570944889677881480),(1443,1603340847884443689),(1444,1612350796187099206),(1445,107603031859698087391428671),(1446,1603411766384435241),(1447,3121208),(1448,6174507064),(1449,7248511032),(1450,209465488818270),(1451,132506654728361),(1452,12885401659),(1453,1630365194897940554),(1454,25502916716),(1455,3137905),(1456,1720444882482872351),(1457,195728505659460),(1458,7584055352),(1459,9445818463005818880111),(1460,569483248557709473859642834972),(1461,1603343596931948585),(1462,1612349146651091017),(1463,1720444884026400827),(1464,127008492937411),(1465,101167352037439),(1466,1085497817224151200),(1467,129758144315503),(1468,1071984270166532259),(1469,4685959419219801448470),(1470,59380205002793),(1471,7220805238432106194649495996956676),(1472,195720653889604),(1473,13577312604387119996969),(1474,927837191354384408),(1475,11363464597822077575204),(1476,128656686538949),(1477,32644797429120939409686569),(1478,15705358435),(1479,1153061706769350815),(1480,102266795630643),(1481,140754603065559),(1482,77380661380308926557708457),(1483,1153061708514156719),(1484,122060220653727),(1485,11437274092115052650534),(1486,11437274092114985426982),(1487,1053947878404079677),(1488,855785096552374425),(1489,102264782643258),(1490,1157531219791372454),(1491,8892402629995650359472),(1492,1720444882482815007),(1493,1040435979809480854),(1494,1035950524204638402),(1495,11585127268431583174682),(1496,1040435979876753577),(1497,107606351922292306368299012),(1498,508967238280806460),(1499,508967238280642608),(1500,196819964190758),(1501,8892402627796157341872),(1502,905329639316201622),(1503,1148548761561784510),(1504,140202162528446),(1505,210021687222382),(1506,1058450378654703779),(1507,1720444883825385566),(1508,999920077314269344),(1509,140202632265839),(1510,7416419872882147139734),(1511,130857454854215),(1512,855787295844130979),(1513,13577312606038266601520),(1514,25502916721),(1515,1603421121025130564),(1516,11437233557518980358191),(1517,122060220317767),(1518,1085498365570457769),(1519,9445602264933595480221),(1520,13577312605488510738501),(1521,9445818464106941358256),(1522,208914793455676),(1523,25300967484),(1524,93090719474970923953963037),(1525,11363446580124630360089),(1526,11437481256048577101871),(1527,208913383727133),(1528,62129588174904),(1529,122608164495519),(1530,7416419872882147139732),(1531,1062978720179642575),(1532,13577312605488510902349),(1533,9445818463007429746864),(1534,9445818460807802511536),(1535,1071986469458632911),(1536,1153042464846127257),(1537,1071983719337287846),(1538,7158124924003725639826),(1539,112712828297372),(1540,1004404981955256466),(1541,109411956125732189210689610),(1542,139653681234029),(1543,864791192536604731),(1544,11363685296194319745077),(1545,122609439637699),(1546,1085498367583789254),(1547,112161730027669),(1548,23891640325),(1549,1085488469965807776),(1550,1071983718196175011),(1551,131403384914083),(1552,10920801280799883427865),(1553,128655075156022),(1555,100059383758873),(1556,77682376290325531360313508),(1557,1044957722989633672),(1558,8781713157803979694253),(1559,11437260581316170539046),(1560,9372026982010767523908),(1561,12886278201),(1562,1720444884026613839),(1563,3858156880637391879129872562009310750438457350),(1564,229255087276082),(1565,990912328102273171),(1566,10920972421984172711972),(1567,1878054926186668085),(1568,1148549311249539162),(1569,104575551794423932041486355),(1570,188180185188519328770460614660),(1571,25233367081),(1572,21103076649220553042591711637287256068),(1573,228706942304350),(1574,11437553315291949621270),(1575,12212086874558538317828),(1576,122060220588191),(1577,6004321182253668927820097734909960),(1578,968378385838825625),(1579,572015983461122104),(1580,1878054926790713394),(1581,1878059874593038386),(1582,122060220588185),(1583,131405465313438),(1584,1720444882952609823),(1585,25234505896),(1586,14647124667723489001476),(1587,1085496718383702214),(1588,128657827389637),(1589,1603340845535633449),(1590,1697916437710413865),(1591,927841590474686518),(1592,77379480572492335946268831),(1593,1071986469458256035),(1594,8486367034861421453376),(1595,1153061708312879279),(1596,9371810780636921716795),(1597,72845197051658138817970329),(1598,210021687746687),(1599,12212095882857438904326),(1600,486422848576331802),(1601,1080990362929848372),(1602,15704285236),(1603,1085496718383702182),(1604,1153061707843117231),(1605,77380144848956864553558189),(1606,7600842277073078861864),(1607,28110846062271158846357508),(1608,1270064574820999191),(1609,17613853160288775911932482322849480708),(1610,933445176447453751115191377970),(1611,113261375897652),(1612,15532644931812305838116),(1613,25501851693),(1614,127008492937423),(1615,195719982325801),(1616,118479416146543790858043398),(1617,13135135749249117732932),(1618,11363613216609780801565),(1619,10403119253),(1620,1071983718196240559),(1621,120960977551519),(1622,12765570287405265166362),(1623,104575551798932480008347677),(1624,102265051635863),(1625,128106796474565),(1626,1720444882952659003),(1627,231454110531634),(1628,1459226207484158018),(1629,208914793062453),(1630,8855437072705629585462),(1631,1657386792661655593),(1632,7464679435843839488376080238477352),(1633,139653412798563),(1634,3959857193),(1635,8560329686730864517286),(1636,13624737989),(1637,208914793013293),(1638,933445177185323512411352776708),(1639,11990725945674023698436),(1640,208913383776285),(1641,7121298999747529670705),(1642,8191259697812104462400),(1643,940867073842742464209714544644),(1644,1878059875398467634),(1645,1720444884228071486),(1646,1720444884227678255),(1647,202317723713553),(1648,572019282264440900),(1649,1153061707239137439),(1650,109962437779496),(1651,14094366441079263076446),(1652,14056698240332883968026),(1653,14056842373115293614154),(1654,8191322743263917785246),(1655,140751448309853),(1656,1720444883556851791),(1657,1148547110146531482),(1658,1071984270166581417),(1659,140751447777373),(1660,11363464596172608577555),(1661,1053968769528168516),(1662,122060220784841),(1663,1769956439830863938),(1664,59377990410281),(1665,13577312605488510738503),(1666,999920077515251867),(1667,3022904),(1668,508967238280806456),(1669,104466155413658),(1670,70126184003807081819349128),(1671,1085495067035615368),(1672,990912328102273181),(1673,103366643630143),(1674,208913383825453),(1675,1153054010657964233),(1676,486442642000461874),(1677,1080970574069645421),(1678,61150653938432733568450751920949526568),(1679,28186607676),(1680,1148544913472209071),(1681,1751954682080706564),(1682,140202162643145),(1683,25503178812),(1684,25503178941),(1685,9445602263833815416985),(1686,9445602264933327044761),(1687,11437553318590417281059),(1688,1062978720179380399),(1689,115463853326510728799469615),(1690,1153061708111528111),(1691,71939609532131683140452521),(1692,130306960498860),(1693,1080995314088116392),(1694,12175256455500821782597),(1695,140203706032318),(1696,13208364209366475989071),(1697,1058450378587496602),(1698,140754603065551),(1699,5152311464786228860956092618276920),(1700,14462490573459618586658),(1701,999920077515530399),(1702,25503178860),(1703,8818602113212900843574),(1704,7121298999747462693017),(1705,120410953146521),(1706,7932969249239876427929),(1707,968380035307593881),(1708,1148550411768807614),(1709,1058466322579816607),(1710,1720444882751512638),(1711,1153061708312830135),(1712,9445818464107210014927),(1713,117570471166459235906142212),(1714,195717969240100),(1715,8892402629997261094961),(1716,1720444883825385534),(1717,8855310942778535436391),(1718,1720444883556819023),(1719,1720444882751307807),(1720,208913316716573),(1721,108208269694890480801431622),(1722,1085498367583641769),(1723,9445813951709476094112),(1724,1153061708111790287),(1725,25501900845),(1726,1153061708111863998),(1727,4169459615995359854633),(1728,1878060973500547109),(1729,9445818454209658888345),(1730,1148547112495440047),(1731,1062978718233223331),(1732,1153061708111732943),(1733,77380144857966264442167465),(1734,837769590611615798),(1735,1153061708111470767),(1736,208923317321788),(1737,14905212431228647825442),(1738,23891632164),(1739,71939794188745597435625671),(1740,986391685037899923),(1741,53880633622564),(1742,4169459615448154292292),(1743,63473212942080005790860637184259653638),(1744,105565801250965),(1745,1058467972988494019),(1746,11806208975238511067181),(1747,208914457567291),(1748,1720444883556638767),(1749,1040437629546848425),(1750,8670834509688343978133),(1751,11437274093764252844054),(1752,1071985916682657967),(1753,34897588905745247314003201139159307699053926596612),(1754,132507057873117),(1755,855785096552505513),(1756,122060220391577),(1757,195720318345284),(1758,113261375897751),(1759,1053968765165625396),(1760,1153061707239186583),(1761,119860459299015),(1762,131953878474810),(1763,131954281128000),(1764,8191340768108593004690),(1765,102265856147493),(1766,1053963822665654466),(1767,102266795622451),(1768,8707921659766498492578),(1769,4605276765550311644441555680910001317462802438),(1770,120410282213530),(1771,115465033918148490453106719),(1772,1541606744826354489052078899593220),(1773,1810604),(1774,1148539963388158127),(1775,1004412131129745566),(1776,199025228628075),(1777,9372026958915654115383),(1778,572017632996999260),(1779,77380661222659848177696918),(1780,869299193969500329),(1781,633898146676455129762806235297),(1782,864788446912536744),(1783,139654084739124),(1784,131407411535924),(1785,9408821380520890294455),(1786,1148531167630712884),(1787,77380144848943669944123561),(1788,1153061708514443471),(1789,140203907727582),(1790,14361894964),(1791,12684927138),(1792,1085494517682479270),(1793,107605761603952953134563373),(1794,8670956115124821655739),(1795,2210970833029067331860461986643972),(1796,1085498917607686291),(1797,869297544769233062),(1798,112163139592379),(1799,8892380104301737549984),(1800,7248248888),(1801,15454121343415196740905966772840087556),(1802,105565331324985),(1803,1040432681274646678),(1804,77380661380285835404099735),(1805,869297544701878422),(1806,869287647083937940),(1807,72846488553457668425375913),(1808,1148548761762881719),(1809,7379526384184972222614),(1810,1148549312122437783),(1811,1148519072331587750),(1812,207264116383803),(1813,8781690628810659405990),(1814,1711496514683600956),(1815,72543740522151658665517205),(1816,963883581633183830),(1817,1148544913002586278),(1818,8523364145386782736542),(1819,9408924972110560370878),(1820,633898146676441610717519790248),(1821,1085498917339250839),(1822,1076489519061254295),(1823,8523364145388058042551),(1824,1144027566728003710),(1825,108207716346633462725804084),(1826,1085494516742807721),(1827,77380107883396829176987808),(1828,869298094726373530),(1829,1040437629076971670),(1830,1071983719337189542),(1831,968380035039019167),(1832,11806208975238511108128),(1833,9408915964910835785879),(1834,9408663729243554046105),(1835,855784546259771542),(1836,8194885795352738790836591013462048),(1837,206725233164414),(1838,140203705950367),(1839,7084382990852120830099),(1840,968387181260513431),(1841,1040453574143099033),(1842,1148547113099706558),(1843,62126769504309),(1844,7583834165),(1845,1085498917607686295),(1846,1053963273782206618),(1847,77378373727311667630825632),(1848,77378373727311667563667616),(1849,60480052199462),(1850,1085489569947197593),(1851,13758865594),(1852,117659959255191),(1853,102815747006615),(1854,8892402629446632571036),(1855,3456755715068729765043245875887660757487321092),(1856,28110846084789156983209988),(1857,63145794006325346101084260460157599748),(1858,963876983758012489),(1859,62266099924775463050223669),(1860,8855491103258720108596),(1861,9445782426513024032965),(1862,3800308533151081603113),(1863,13422485556),(1864,120960977592522),(1865,1724948483452756038),(1866,67405731997299143102152851),(1867,628946084139730746433509818430),(1868,529894558653877319850764984456),(1869,5152311464786228860978634821451844),(1870,231453774872612),(1871,1148550411030593744),(1872,9371999937321648504900),(1873,58830449188905),(1874,102265185853589),(1875,9372026982010096435268),(1876,1612349146919657510),(1877,1616862092395864126),(1878,1711499815500349492),(1879,9371999883438867333176),(1880,140202431144134),(1881,129758144225455),(1882,13208377722364716572713),(1883,1080966173673971770),(1884,1693493110754312318),(1885,9372026975415577477312),(1886,1148531167496462499),(1887,139651399532631),(1888,206721072414872),(1889,842269348727128227),(1890,1004423126514516126),(1891,9408924973209870704834),(1892,71333560125763489681965218),(1893,120960977461407),(1894,9445881504055223115934),(1895,139652339056713),(1896,139652339662974),(1897,112163139453089),(1898,963857192078999703),(1899,1049456374747553989),(1900,39216992786671689746988098661119148178),(1901,968387181260587166),(1902,109964048392256),(1903,117661167517760),(1904,108314982973596),(1905,8228234263402032414878),(1906,7748509413470189388489250858844222),(1907,139650191573049),(1908,8523382168583197278366),(1909,8892380094404589273257),(1910,8781636581767243186374),(1911,1080992568865448047),(1912,1711496514147663964),(1913,140203907571920),(1914,7600896323567142273179),(1915,77380144857966262831554735),(1917,1085488469965807769),(1919,1603410122418716726),(1921,927845989125308574),(1922,1040435979809579158),(1924,628944268980429155832907202616),(1925,628944268980429178375110377540),(1926,8892402629995650359471),(1927,8892393620047616549039),(1929,117661167190040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2312359,get4 s2312359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2312359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a612cb911b9d 0x1cdc3964dcf98e6 0x325c5ac87b09df3 0x3bf600a8c8d100a) (w 0x332431c86a90cad 0x162c2ac85909e03 0x3c1e516870a8ab3 0x3a2a788cc331505)) (q (w 0x10278ac6df0b82 0x397e18f83171cbe 0x4c42c685e302c9 0xa4c11f86fd00ea) (w 0x151c1c88efd0122 0x196425e84b70492 0x22c6374efd8cae 0x32345668acb063e))) (q (q (w 0x1ab462f8e6b1c82 0x3bf434386af1c12 0x4dc6e780748117 0x17042c64dcf825a) (w 0x3bf665584b71b9e 0x1224316808b1e2a 0x3b1c19782271e02 0x302400d8dd08117)) (q (w 0x1cc26f84eb0b22 0x22c775863300e2 0x1962045c59d065e 0x21dc7694dd18492) (w 0xd7a769c73b1836 0xcdc7834f1586f6 0x25146e58959130a 0x33242448ed29e2f)))) (q (q (q (w 0x22c1978657096e 0x38c44088e8a9da7 0x3b644258563074e 0x201418f8045007e) (w 0x317c73580171c82 0x1abc36f8e090d5a 0x3b1c19782271da6 0x20460cf8c1a865f)) (q (w 0x22c1978cab1992 0xe844b5408b8b3a 0x144c5c4432f92fa 0x3b1e7858ea69cd7) (w 0x2a9e7778aa70e39 0x265a744c9d11d11 0x25e2769c99308e2 0xd140c14ed988e2))) (q (q (w 0x3c666d58bb10e7a 0x206c5a58a251d2d 0x3c64768871d10e6 0x3b5c0fa862b0d0e) (w 0x17042de85bb0d96 0x23ac218858b0b56 0x1c427286351992 0x16ec2af4a258886)) (q (w 0x1ccc735858a9697 0x80278cc5bf1d2f 0x32c409e83190036 0x18ac39e81a50812) (w 0x3a2c2f580970132 0x18dc2c58b891cd6 0x3c6e31d84890906 0xa7c03780a70081))))) (q (q (q (q (w 0x3c143158cb1018a 0x16f476386cb03fe 0x39b478d85ab0312 0x18dc11384311e32) (w 0x29e045863b0906 0xc5c18f83451da9 0x150478c46cb83e6 0x261c48b89649d8f)) (q (w 0x3a7441788650c92 0x81477782290382 0x4f418c801b1d4e 0x102c0a884091962) (w 0x26474585eb0e7a 0x126c5c48b8d012e 0x163424684890c62 0x23ac21884eb0b16))) (q (q (w 0x3c0a74ecec70a82 0x2a9c75346cb8d96 0x28943188b8d0d96 0x16f42dd8b890b22) (w 0x3b1c74e85ab0b82 0x89c2188541014e 0x22b2053c08b11d6 0x1c8c59786590536)) (q (w 0x39945fb8d7d0baa 0x1afc0c48ef48a83 0x13ac32b8dd500e2 0x18c45fb8cc90886) (w 0x289633789ba8e47 0x26144dd8cbb12c5 0x28144288a531772 0x17d45124aa790ae)))) (q (q (q (w 0x4dc0474a258c22 0x375611f86589afb 0x214c4b34e9d8d86 0x90c0df4ec79312) (w 0x3c0e0e681be9dab 0x2b3400b8b810041 0x3c166e880909703 0xbe25c0c0151701)) (q (w 0x3c6e4bc8967064e 0x8fc04881ed037d 0x5c6b58e409e3b 0x330c5784d6b959a) (w 0x330e00a8d6a95e3 0x2bc26b5c1cd0451 0x213c53f8a370e3a 0x239c4ba4f1f90a2))) (q (q (w 0x239c4c44f21930a 0x2bc4790868d12f2 0x213c78f8a7f146e 0x37144f24f2190a2) (w 0x3a7403a4f2392b2 0x5f40a88ef51e4b 0x163424484b70bd6 0x16fc4f584eb0b16)) (q (w 0x28943064f278b3a 0x24b2512c85114fe 0x37c4496c3270672 0x1afc0e08a250e16) (w 0xc6411f865904fa 0x102c03a8cb11dea 0x5440d38409080e 0x1cf425e84b70bd6)))))) (q (q (q (q (q (w 0x3a2c2c5858d0912 0x1674113843109d6 0x102604580a71e4e 0x1afc32c829b0c55) (w 0x39042b788148817 0x102c00a8017100a 0x16f476b808b0e46 0x29c79384090b76)) (q (w 0x195c14f865c8817 0x3b4c65a8f228e47 0x294c51b8ae115e2 0x21444278f2114fe) (w 0x217411483210e16 0x25e2512c29b0526 0xc5c6f883271a9e 0xa8c78f870b0642))) (q (q (w 0x10c451286590d0e 0x15ac4954a259986 0x289276bc95f1be3 0x102c31a8637091a) (w 0x89c20485ab0b7a 0x22e04580a71e4e 0x13ac2c684891a09 0x22e2ce808b0b82)) (q (w 0x1c2a053c0c10081 0xb7c3e140c19006 0x102e3c681ca8813 0x1cc23c6c21d0819) (w 0xe044be48038d56 0x540988f24944b 0x3c8609680749e3f 0xd7c1ae82890475)))) (q (q (q (w 0x13c1a582289e47 0x3c9e2e08d4a9e4b 0x196462f8c050d99 0x3a4625e8e90980b) (w 0x266263acc75132d 0x4a794c9690666 0x6fa009c0410086 0xaf413e4f2b8492)) (q (w 0x5b625e816c9e5b 0x5f436f86e10bdd 0x3cbe2e0858d1b9e 0x25f2798c1850b1d) (w 0x6347984f338742 0x31e663c898a9e63 0x1023ccc79912cd 0x15bc4b34f35818a))) (q (q (w 0x199436a4f379312 0x261448b89629e73 0x3cf60a483ec9e77 0x3cfe4bf839f1319) (w 0x3c4c2b6856b1335 0xc5c085831e9e27 0x3d0e2d585ec9e83 0x162a5b7cb6f12b5)) (q (w 0x3c46de4f458b76 0x2d6451289589e8f 0x2564576897c944b 0x2e727a4c71316b2) (w 0xdd44b14b9d83c2 0x255a1bac94f1326 0xc5a7a5c9411682 0x23c6614f4d83fe))))) (q (q (q (q (w 0x3fa7a7c0910126 0x1c8c3664f319e62 0x1aac73e46cd8cae 0x3a7e2df8e9e9ea3) (w 0x3d4e4cf85691351 0x1da2761cec3002d 0x2c4c5b14f558e82 0x3d5e2df85e09627)) (q (w 0x26527acce851069 0x2a0c4244f5b8cce 0x3d7e12683709ebb 0x192a7b0c38117c9) (w 0xe844ba4f63905a 0x1cec2f44f659326 0x378e6f189789ecf 0xa9a636c66f18d9))) (q (q (w 0x20ac5f242198432 0x9040df482b8cca 0x211c67088489ed3 0x7ec00b4ce18042) (w 0x3db62de8f6b9d86 0x10c42f085ab19c1 0x40408b818299c3 0x7ec1a48ee90a8e)) (q (w 0x9dc39e8f6903fa 0x1d41208369071a 0x18ec24684890882 0x39b4099813b0272) (w 0x3a9c5aa8d908307 0xa9c5d883730d0e 0x91c110822306d2 0x7c42de80171ed6)))) (q (q (q (w 0x146431542218b56 0x1a2c5304b558a2a 0x8842754ee9963a 0x3c6467081830c62) (w 0x10c473681390276 0x366a0c1c08b044e 0x201c2fb81c7066e 0x8862188815108e)) (q (w 0x25444bb81c702dd 0x7547b64ce192ca 0x30ec110844300e6 0x13ac6648cab0c5e) (w 0x60e04581830c5a 0x1aec2418bbf08d1 0x8865fb82270a82 0x201c19b8c6d0e15))) (q (q (w 0x120e50088150042 0x1b42a0c3371505 0x20540108849100e 0x6342a380c680db) (w 0x16ac036813b1d2a 0x22c69884310906 0x2a0a036c1830442 0x10442486871d0e)) (q (w 0x195c2d588150086 0x33242758c3b1956 0x34c45fb806d0c62 0x1b60c182210116) (w 0x886316862f1e01 0x93400b813906e1 0x2fdc698822100da 0x1b604582270306))))))) (q (q (q (q (q (q (w 0xc84193831d1095 0x26520c1c0410086 0x1d2110c9770742 0x162c2c684df0266) (w 0x212e7ab808a8907 0x60c4258c571091 0x30ec40a880b108e 0x89c2f085ab18d2)) (q (w 0x3c622f0c06d0116 0x1cdc77b484b844e 0x2c4c6704c578d72 0xda41c68eba98db) (w 0x18d424484830482 0x39b6777871c9b37 0x217c40d8a3717ae 0x16f400b4bd790ca))) (q (q (w 0xdcc75dc369048e 0x16ac2188bd71b22 0x3b0e2de8ec297af 0x366c6348cab17ad) (w 0x212c04585e1044e 0xe3467d4bd780da 0x120c319824106d2 0x1784113843109d6)) (q (w 0x366e5eb806d0116 0x282c1ff89c718d9 0x1d400d83730b7a 0x4cc6558431071a) (w 0x10c467d8c690b22 0x2f440e78ec287ff 0x178411383ff06d2 0x31a46558bd700da)))) (q (q (q (w 0x27020e7c08b1b36 0x69c78943ff9626 0x1a1c5418321082a 0xffc4e3c73b174e) (w 0xdcc1cb82cd1e8a 0x16ac03682270862 0x366c63485910266 0x1cc319884b0116)) (q (w 0x2f5c0e78eeb09ca 0x32ac2f082271d76 0x73e0458d9b18d2 0x201c63181c71459) (w 0x5a2f0c8151016 0x9dc2f089fb183e 0x10c41b48a01071a 0x162c25e806d044e))) (q (q (w 0x984122858d0272 0x2e02425c1cf0116 0x325c36589d11216 0x301409c8d851d62) (w 0x4e4500838d04ee 0x212c7758369048a 0x137c25e82451966 0x10c42c5858d04c2)) (q (w 0x73c036808b044e 0x4ec6798e949097 0x6340634a2d8baa 0x16441b2865c97af) (w 0x21243438540980b 0x32ac32b89f9102a 0x16241b549f99876 0x2a0a366c6cd183f))))) (q (q (q (q (w 0x8442481830d1a 0x3a52634c8151016 0x1d40af8c6917ae 0x16ac1b882450496) (w 0x2f5e60285891ebe 0x27e62d58c1f13f1 0x1aac5168ef90bc1 0x22c113843113f2)) (q (w 0x27e6036884b039e 0x3d4473e8ac91c81 0x60c385884f146e 0x32ac40a80910126) (w 0x1c403984df1876 0x89c5e289f91dd6 0x212c2d581cf0116 0x178477e8e9493f3))) (q (q (w 0x92c32a8075071e 0x30142c48371048a 0x17862188c0509be 0x2b266c385891ebd) (w 0x212c564806d0bc1 0x27e4113808b039e 0x1a1c3558f5c8bc3 0x20541b281830cb6)) (q (w 0x3bac26f8c3b0b22 0x2b242d589f90bc2 0x89c04581cf1096 0x212c2df86cc8bc3) (w 0x1b42f082270116 0x2f5a366c1cf02da 0x1b3460284df0b7e 0x22c113884b0bc2)))) (q (q (q (w 0x62036c1cf00da 0x22e655816d0e46 0x8f414f880d00e9 0x265455d8976839f) (w 0x3d9434b8a370bc3 0x1c2c7578a83109e 0x17ca366c3ff1392 0xc741148f31021a)) (q (w 0x1a1c3708a830642 0x43616181f3054e 0x1b344e384e51c19 0xdcc6ff83ff021a) (w 0x18e416181cf06d2 0x7c00e82270862 0x10ac04585910266 0x383467d410d80da))) (q (q (w 0x74411e82bf04fa 0x43421d863300ea 0x10c42de85bb0032 0x22c09985ab003e) (w 0x1b421585911956 0x142c28c86fc821b 0x142e1348368863b 0x9f2406c019063a)) (q (w 0x3b8440682bf039e 0x3c4a0e7c01f03a2 0x39e41a48547022e 0x9cc15381ff0b76) (w 0xd9402880751c1a 0x73c2de80190d6a 0x4cc316862f044e 0x1b42158cab0b22)))))) (q (q (q (q (q (w 0x3bdc1cb42bf821a 0x1ad415f807309ca 0x89c0e785bd0032 0x10ac2c88cab0266) (w 0x436086862f00da 0xe840e7c569131d 0x1c2c4288a7f1dfe 0x1c2c4288a531c5a)) (q (w 0xcb44a342bf9d5e 0xafc1a4c9cf0656 0x8f476242bf9d42 0x10ec03a8c2909cb) (w 0x203600f863903a2 0x3b8411e821904f9 0x89c40685bd0032 0xa9a10cc6f10dbe))) (q (q (w 0x16f400c880d83e6 0x1b362d58cfb0d9a 0x89c366843f1c19 0x10c41b986f10dbe) (w 0x866099821906ca 0x74403a84e504f9 0x1bc4099843f003e 0xafa272c2190c5e)) (q (w 0x16ec00c82a703fe 0x16ac2188e0d0b7a 0x16441b283731956 0x1bc436f843f0856) (w 0x864272862f0c5a 0x32ac2c88227021a 0x436036842b0116 0x434036843d0c69)))) (q (q (q (w 0xafe11e8f2c8433 0x1c842f08b1d1bc5 0xafe1c682be86cb 0x16f400c823d06d1) (w 0x4cc21f8075044e 0xd9434383d6847b 0x30c442f8a370e3a 0x8f41b98e0d0e22)) (q (w 0x10c42d588eb0852 0x86421e863b087e 0x22c2c88cab021a 0x4362df806d0856) (w 0x16f420982c50031 0xddc4cc42198e76 0x3a6211ec98b07fe 0xc5c10f81f31dc6))) (q (q (w 0x351c19089c90632 0x16ac2188639047a 0x1ad46548f0a843f 0x3a842d585bd0032) (w 0x10a400f821f0c5e 0xcd460481510432 0x32ac0458591003a 0x89c036810d0856)) (q (w 0x3a6c11e421f8862 0x86410f862d0c66 0x32ac19a85ab0862 0x164400e8c0902a2) (w 0x1b4086842b0116 0x3c247534219844e 0xb0420683210682 0x87e2d585bd0032))))) (q (q (q (q (w 0x10c410f843d0c75 0x746048151066a 0x1cf42de8e46843f 0x8f424485f2847b) (w 0x89c10c821f0e7a 0x544038808b1956 0x1644086801d1812 0x4362df806d0856)) (q (w 0x86638984db0e21 0x17aa10fc667130d 0x4342c542279c1e 0x2b82036c06d0856) (w 0x1782086c3410f1a 0x104a11ec71d0d2e 0xa4c2074335858a 0x31ac4a8429386d2))) (q (q (w 0x23bc4b2436591de 0x2a8c4ca436586ca 0x16f42e0801887af 0x13966f2896487ff) (w 0x9f2036c59d00d9 0x26522f0c2cb1c1a 0x3aa2366c96515da 0x303c63c46f183c2)) (q (w 0x212e35c87308f1b 0x271e00c81390b25 0x1d24e7c32d1d19 0x69c11349f990ee) (w 0x2b2625c80189547 0x2f5e3b387a30571 0xcd2602cd0b0b45 0x1ab432b4335876e)))) (q (q (q (w 0x1abc6d84c09897a 0x38c260fceb3181f 0x5c00c80151122 0x325c2a088069123) (w 0x15062d58017002a 0x17aa007c00f06d5 0x2cc2203c5e9080e 0x342c0074c298f3a)) (q (w 0x4ec6028a00801f 0x4cc2598074980b 0x17aa259c58d0b16 0x2afc38f4c31834e) (w 0xa9c09c8016957f 0x1adc37e4c3b86e2 0x32344e78c9698d3 0xf341e78c6f159a))) (q (q (w 0xf2c1e680150732 0x168c2c649cf879e 0xe34137836898db 0x351e777871e99f7) (w 0x24aa6c2ce0d1c91 0xd6a6c3c337067e 0x2a8a6cdc37b05b2 0xc9c4b74e0f8b3a)) (q (w 0x16846584e2d92ba 0x19c723c58b0b26 0x3a362dd855f0ac2 0x140441f8b3b1629) (w 0x17fc30a483f89ee 0x244446e85b89d37 0x3a9e07680409d43 0x2562757c83110e9)))))))) (q (q (q (q (q (q (q (w 0x2c344df4b6f96de 0x340c5a44eb19376 0x21944338b3b1082 0x37842c54d038d12) (w 0x264a6f0caf30b2a 0x152275dc96315fe 0x1b40d48491021e 0x89c372817d02a2)) (q (w 0x2904299859d1a2e 0x20b45298de09d87 0x1a5c78885ab1bc3 0x318c4288a531d76) (w 0x3b8606485489d8b 0x71c2ca843105fe 0x25443668ca30702 0x2e34762899512ca))) (q (q (w 0x2a1c5298a7f1866 0x3652366cc6310a2 0x14cc73a4ec5838e 0x75c1908b729dc7) (w 0x21c4586870b1ad2 0x258a5b9c82310a2 0x17a2751c94f1d46 0x11143944eeb8b46)) (q (w 0x21c458a87298e3a 0x34f277bc6971046 0x1f8c1c9806100f6 0x98c0a7841d0fba) (w 0x2bcc5828a1109ae 0x20b46518d951542 0x257a3eeca7f14a6 0x1c742a8894b16fa)))) (q (q (q (w 0x208c4388ef7162a 0x15c434b86670fba 0x2e347518b8d08de 0x2cc420d8cfe8fbb) (w 0x281454186150e3e 0x1c2c4278a3710ae 0x2cc62ce8d168837 0x69c1628e9501b1)) (q (w 0x2e9c68b8549034a 0x14cc2ce88111836 0x1f8c21c4cff8e76 0x106c3438cfe9d2b) (w 0x328c43e8033130e 0x29fc5438a5b140a 0x1c2c036885110ae 0x71c19b86610cee))) (q (q (w 0x26e44b2895116fa 0x18e423787dd123a 0x6a220dc6cd171a 0x291a366c17d02a2) (w 0x53c64747dd834e 0x53c4104cff89ae 0x1d046b4826309ae 0x2d8c5798b05162a)) (q (w 0x294c5028a371b2a 0x214442b884f14fe 0x13ec6278d3c9043 0x284426b8263029e) (w 0x37946ca8b63160a 0x20b452988731036 0x34f2627c71d10e2 0xf1c61d4de589fa))))) (q (q (q (q (w 0x2d0c0364c3b8482 0xab46d24b438862 0xf401d8618855b 0x19dc4008dba9b4b) (w 0x1c4a400ca5314fe 0x21445298385013a 0x13c2751c8590eaa 0x19ec25b8ef78b3e)) (q (w 0x3c0626d86089dfb 0x3c260ef86a31771 0x3c2e33d806d1df9 0x842694cd290bdd) (w 0x30f438f8283051a 0xedc6f58412987b 0x27e2788c6af058a 0x13d430a49f9916a))) (q (q (w 0x323600a8c8c9e33 0x37442a480d30089 0x5f40368ec30352 0x1b9436f873b02a2) (w 0x345c1138e911b46 0xfaa36fc59d1482 0x2832761c0a10146 0x12fc2c4804d0212)) (q (w 0x365c6e886570922 0x1abc1ff85408213 0x16ec2e081090d0e 0x167436f8e910a92) (w 0x42603686390a66 0x71c2a0c14d05fd 0x1b7e1da8e048b13 0xdd2084c1090835)))) (q (q (q (w 0x214453f8a871b76 0x10c45638c631e2e 0x56c2c885490ca6 0x17cc0d2815102b2) (w 0x1b9c45a85a30cc2 0x106c084867d0dca 0x5662d182608213 0xdd6350844f0c29)) (q (w 0xdc42e8824b0029 0x106e09d8c0514b2 0x3bf2007c139001d 0x307c00b46538a62) (w 0x302460f89c6941b 0xe641b84a59897e 0x2ad428085b8958f 0x1c6c0bc83a30c2a))) (q (q (w 0x323c42b8ea3140a 0xccc57686770e16 0x3b926cbc5f513ca 0x24b4385884f146e) (w 0x103c0d38399076a 0xe342f08223082e 0x91403686530e76 0x283404888150592)) (q (w 0x365a111c59d1d22 0x88c4268333169e 0x1f4440a88350fe2 0x954506880b006a) (w 0x3a4450082610272 0x18cc2b8859d1482 0xd608485ab14b2 0x16ac01a867d02b1)))))) (q (q (q (q (q (w 0x9861a38d2a806b 0x17860e6824304f9 0x4f47048dd507e5 0x16745208da31e5e) (w 0x231a1f9c06f00e6 0x194e25f842f163e 0xd601a85ab07e5 0x302400b86af1ba1)) (q (w 0x12dc60b85488fa3 0x1fc62d18c6d0b16 0xd601a806d0b56 0x1b9c37285ab1dd5) (w 0x152201ac0350cfa 0xe3439d826101b2 0x16746cb8a01132a 0x1bc12a85ab0ae2))) (q (q (w 0x22bc474891d0592 0x294c4dc89a112ca 0x183c4cf46e590a2 0x1a5c34e891911ca) (w 0x16ac3338de11832 0x1b94307ca5314fe 0x3d9c4ca46e590a2 0x214452985ab1b2e)) (q (w 0x1b9e45788e9123a 0x1d426e89650eae 0x168c636858b0266 0x183c4dc89a10dca) (w 0x214452985ab0ae2 0x24ec1cc8d2c8dcb 0x51c190833906ba 0x323c3778995194a)))) (q (q (q (w 0x1e1454386e71b2e 0x200445788e9123a 0x214c2ca82d906f6 0x261c4b2885114a6) (w 0x2652373c9b91342 0x326c37382cd1b2e 0x26e44d0898712ca 0x18cc48e88e9115e)) (q (w 0x2412373c85114a6 0x20846b4864b06a6 0x213c51b882d0d2e 0x199c60c8a53160a) (w 0x199c79d885114fe 0x18cc2b886e50dce 0x214453f8b4314a6 0x25941bd89868dcb))) (q (q (w 0x1b965c686e48dcf 0x167449d8aa31329 0x26844b2856d0666 0x15440bc8ea08ddf) (w 0x2c546b487410a02 0x162c033855f1ea6 0x202e2d585710b2a 0x11cc143890d1851)) (q (w 0x2c546b487410c96 0xa1e3338697161a 0xccc49c8e0f1325 0xa1c4cf89630ada) (w 0x219c40d883116c6 0x21c44058af310ca 0xd44377860f1046 0xa1e12a85ab0c66))))) (q (q (q (q (w 0x89c653819d1d49 0x1674405c5490b1a 0xa1e38585ab050e 0x219c38785950b15) (w 0x2d0c6648661103a 0x424319828700da 0x2722143cb8d0b56 0x3d4c26e8e7516e6)) (q (w 0x3642af8c170c1e 0x152409980670dde 0x120c5008c6d0b16 0x1a0a06cc5a30b56) (w 0x364405806d09da 0x1b9438582870b46 0xd42d581090c66 0x3662988f0a806b))) (q (q (w 0x323c04381491cb1 0x3c8a143caed074a 0x5340a382fd0386 0x1c846508c490f3a) (w 0x200451b88531936 0x213c5298a870f0a 0x120e16c837b10a2 0x14b411481f3124d)) (q (w 0x1d44fc804f04ee 0x103c0d2819f034e 0x18cc06c873b082a 0x36b2307c341059a) (w 0x152470286811c1a 0xa1e1c082868dcb 0x1c8434383990dc9 0x20562ce86ef8e3a)))) (q (q (q (w 0xed4426ce0d1c09 0x25741998e2d131a 0x28dc5a1881493f3 0x1c2c428884f14fe) (w 0x267c2fa80d913f2 0x205608480350c66 0xe6479f860f12dd 0x1c7439088e70d0e)) (q (w 0x2424fcc63312fe 0x22443e880d30ca6 0x17042a489330282 0xce43308c8f0b76) (w 0x245c4298c9b1016 0x294c4008b430e16 0x21c440d8b3b14f6 0x167474889f910e6))) (q (q (w 0x17d4486889f0ae2 0x18cc4ae897f133e 0x205601a8109102a 0x1b46648d111169) (w 0x214c06c86ee90a7 0x157a377c6330b3a 0x28367a289f980ce 0x88a5a7c59d0b76)) (q (w 0x1d4329898f1e5e 0x34c06b8333116a 0x3c4c2a4895f0bea 0x29ec38585691ea6) (w 0x2d3c37788731676 0x18cc2ce80d910a6 0x36640a80350212 0x272a111c1390fa1))))))) (q (q (q (q (q (q (w 0x32d4473898f0c1e 0x18cc2b48e8d1302 0x1c841cc871d0d0e 0x256465a895a8c1f) (w 0x205430781088ca7 0x2152307c0d9006a 0x34c33087d1097e 0x152448b85c10ab2)) (q (w 0x17d45a1895f1016 0x2d3c7a98f131302 0x206c52985690b3a 0x364307887310e2) (w 0x3660848633102a 0x15660848633169d 0x1a5c38e8c4f1d25 0x227c48689a10c1f))) (q (q (w 0x228c488860e8ddf 0x52447b460f9356 0x1bbc2b4860e902b 0x11cc58a460f9ea6) (w 0x3642ac860e88e7 0x15c40848633006a 0x260416c895e806b 0x241c469801281b3)) (q (w 0xedc20940138682 0x1abc61641099c1a 0x1abc6f54559916a 0xb64596460f858a) (w 0x214e0c78c708ddf 0x29646398d991091 0x4e41b7489f848a 0x91435686af1c82)))) (q (q (q (w 0x16842d188b5113e 0x234e794870a913f 0x1c3c4328b7394f6 0xd45b94c09981a) (w 0x297444f898a96e7 0x227e4cc85951812 0x61c09988b50fa1 0x21241268bc506de)) (q (w 0x37621b7ca011b46 0x27944b447d1835e 0x2194606899914bb 0x227c1b7803516e6) (w 0xdbe01a8b7310ca 0x303403683f30fe1 0xdbc4c58da70cc2 0x2dcc43280351332))) (q (q (w 0x1634111884886df 0x19f452c8d271402 0xdcc58289c102b2 0x2dcc432836f0722) (w 0x15b44d24223806a 0x15b4551893e86df 0x1cec2ce8b31134a 0x3022111c0350446)) (q (w 0x161c2d085a30ab2 0x16f42e08e410b2a 0x324594896887e7 0x266419d83f30a92) (w 0x3ae44288a8712aa 0x3ae44288a7f1686 0xd411189bd0bea 0x306c0d383fa87e7))))) (q (q (q (q (w 0x88c2dd89af0b3a 0xfce1f980350c72 0x269411185bb1d9d 0xd601a83f30c66) (w 0x330a111c4711359 0x24aa1f9cda31e3a 0x39a44c943fb8666 0x1b2a2acc9bb12c6)) (q (w 0xb5c44a89790732 0xe0438580c114f6 0x11c44cb89670666 0x3242af817d0ab2) (w 0x152424285291482 0x167474585ed0bd2 0x4146bd8286890b 0x1a8c52988010eaa))) (q (q (w 0x214442c8a7b0d42 0x259c199870b1506 0x248445988ed132e 0x1564103857108e2) (w 0x18d431b84850b56 0x6fa143c0350e7a 0xc9c5804485849a 0x27ec20d8f4e8ab3)) (q (w 0x7340c283f28837 0x69c02580750232 0x329c25b8f4f068e 0x29042c581530186) (w 0x2d0c7488da30a92 0x21444108a7f137e 0x11c445989210bea 0x24f21f9c5ab0b3a)))) (q (q (q (w 0x259c19c8327197a 0xb1c0f68c3a8b0f 0x36f40538cb11cf2 0x4640a98c17030a) (w 0x24f40d3804b0236 0x12dc2c382230ad6 0x3a446d18a410b16 0xc842ce86871dde)) (q (w 0x29040d38ca683db 0x110429785490bd6 0xe64426473d8b3a 0xba441389891b22) (w 0x294c3e1896705b2 0x15442a686151046 0x7b439e85870446 0x17d42d583f30e16))) (q (q (w 0xffc66143f388e2 0x36c4297873d1e4e 0x259c24189890dca 0x2aa43438e910732) (w 0x1c745e38e6d0e42 0x213c53f8a371686 0x22cc49085f510a2 0x120e2ce847111da)) (q (w 0xb04153885d0451 0x36f42c3c3bd03e6 0x69c0258119168a 0x1704111856b127a) (w 0x3bbc0f68e910b76 0x7b6190859d0d0e 0xc6c57083bd15bd 0x24f44bc80d3142e)))))) (q (q (q (q (q (w 0x259c7488339064e 0x15240eb8c4f137e 0x2cec5a18bb90c2a 0x7b438e88731036) (w 0xfcc241870b0642 0x11c449088b30b3a 0xd431a86370ae2 0x3a920f6c5f5050e)) (q (w 0x12c08d840d076e 0x246a1f9c2c1034e 0x1c7c12f8ad909aa 0x120e0a786d50da6) (w 0x12dc4c286df12e9 0x3d140bb89170ab2 0x1a5438d85b912c6 0x16541b984831dde))) (q (q (w 0x27b4387871109ee 0x213c5298841146e 0x24642b8885110ae 0x26ec33788ab11ca) (w 0x354c4ba44f78a96 0x1b7e19c83271272 0x13de27b870b12c6 0x20242cd805f1a39)) (q (w 0x120c34a87670f46 0x28dc3878711029e 0x215c4278a531082 0x22ac472891910a2) (w 0x26a42db85b50cde 0x1b2c1b183f28907 0x3c45208e99159a 0x17ac193852912ea)))) (q (q (q (w 0x69c02589630232 0x15ac2ce89390642 0x13dc4d484830e16 0xf7410385710b56) (w 0xe6420d43f39376 0x16544c286871b46 0x245c38e8ce70e42 0x213c5298a370e1e)) (q (w 0x1c2a20dc9bb10a2 0x16ec4b1841b0dbe 0x24e42b589a88837 0xb041ff8da28907) (w 0x46c08c840d014e 0x120c1a381a70096 0x2614343839913f6 0x339c390859506e6))) (q (q (w 0x1c3c38889170e3a 0x21444278a53146e 0xffe4b189bb0cde 0x3bbc74885871599) (w 0x53c74144f78d0e 0x210438787110eae 0x1c74438887514a6 0x12c08c80f109ee)) (q (w 0x167449c8975034e 0x1c2c2b58321064e 0x106c4d4896307fe 0x22ac4dd866f07e6) (w 0x18dc2b881ed1232 0x7b614380350c6a 0x1c3c1c484d7191d 0xa1e0e48a530e22))))) (q (q (q (q (w 0x1c44387826319fd 0x22dc492857114a6 0x29fc5338af10cde 0x26f401a89c310a2) (w 0xa1c53343f383da 0x24942b88a7f15e2 0x270c33789bd116e 0x9a460b428792d2)) (q (w 0x39242648369081a 0xdcc1c48c8f076a 0x1d5c388870f1316 0xffe45b8925122e) (w 0x18543a186911a91 0x153c29d85391532 0x299c0e182eb0e12 0x22dc1ff88651036))) (q (q (w 0xc8433785f511e2 0x46c4d782871046 0x24fc0d3804b1aa6 0x25a472d8339064e) (w 0xfcc385832111a6 0x18dc10386350ae2 0x7b401a89c3137a 0x7b61358158806b)) (q (w 0xa1e4c9833312c5 0x9de13b82730451 0x8121f9cc3f1895 0x24ba1ffc29b037a) (w 0x1ea220dc9590672 0x5a40ca44f78fde 0x161e2b589ae82d3 0x1a445dc82810da9)))) (q (q (q (w 0x1c92348ca051082 0x16fc6fd46df9c52 0x1cf601a86ab0dcb 0xd23f8c0ef0081) (w 0x12fc04548218e6a 0x21265ac87108117 0x21361e689fb0121 0x17ba44ac3470829)) (q (w 0x173c5cc489f834a 0x234e2e78d591d9a 0x202a48dc3d10e59 0x1674598858b1992) (w 0x296601a85bf1042 0x647188b6d1069 0x1ae45668017002a 0x24246ec48358d0e))) (q (q (w 0xe04327869b0386 0x365455084d70712 0x2d8c58286671422 0x2cb2551c7d91d76) (w 0x3382182c619060a 0x2b7e4b289950702 0x1f42570caf518c5 0x193c131869b11fa)) (q (w 0x2a8c01584d7029e 0x2c143338d951bc2 0x29fc5c68ca31d76 0x318c428882d14a6) (w 0x2b842ca858b0936 0x1f467108adf06a2 0xe643b18ec31211 0xa2c11c8d590f42))))))))) (q (q (q (q (q (q (q (q (w 0x162c24d864f035e 0x199c41683511bc2 0x29fc6ca8263029e 0x294c5798595160a) (w 0xa2c71089c88517 0x378455084d70d0e 0x29fc01a8af316c6 0x21643aa885114a6)) (q (w 0x296439e8b8d1d76 0x2db2145c85114a6 0x1c2c42b8a051636 0x26544d089ab0666) (w 0x3882550c9b912ca 0x1c2c4e48e9f0dc2 0x1674550828b0b7e 0x234c52c873d0b7e))) (q (q (w 0x3562145c0351042 0x1cf43e886b7139e 0xa2c319803514b2 0x379a145c0350b7e) (w 0x21f2370c3cb1c32 0x15a44d047d1866e 0x26ac2df8b311043 0xa2c39b88d30e7a)) (q (w 0x1ae463b473d806a 0x37843438730939f 0x1cc435b88351046 0x332440583bb0272) (w 0x16745208b310b16 0xa2c39b88d30b7e 0x1cc2145c73d006a 0x1ae46de473d8732)))) (q (q (q (w 0x7b625e81ec9017 0x234e0be81511de9 0x29661e78c05011d 0x2a8635c83c30e61) (w 0x2a8e01a859d13d5 0x1522556caad1d8d 0x16745208adf9d4a 0x19fc036809715c3)) (q (w 0x1c3a551c28b1546 0xb1c2064af19b8a 0x245c728897c95eb 0x214442c8a530eaa) (w 0x64c11483210e16 0xe644ed827504f2 0x89433086850bd6 0x1b4244848d0e66))) (q (q (w 0x1cca246c59d15c2 0x29042468b1b830e 0x6fc10e85e0891b 0x4dc0478391039a) (w 0x19540368ae11ab6 0x162c6d18a410ca2 0x162c25b848d0b3a 0x18dc01a87390b3a)) (q (w 0x6fe551828b0c6a 0x2540c386c90e65 0x19fc0368a4115c2 0x2a8c1458035037e) (w 0x5400b8d1a837f 0x12367308560843b 0x46227bc4f70569 0x2b822f0c1810316))))) (q (q (q (q (w 0x290474585ed02fa 0xa2c31a81bf0b3a 0xa2e2fe8c0a837f 0x17aa328c11d06c1) (w 0x356c2c546558346 0x1b045ff4aa38b46 0x2ca62b4898095c3 0x1ce45694b4392fe)) (q (w 0x25c04a86c896b3 0x2dce2fa896296c7 0x19425ccc4d71e01 0x113c5a44651846a) (w 0x2ffe1e887329773 0x254a1ecc09707b1 0x2e764cb8979173a 0x33a2602c5130985))) (q (q (w 0xb7c1bb8da70736 0x302e6df89689813 0x262a614c1c11b29 0x137429a4c2d9d6e) (w 0x3bbc34489c09877 0x30fe27786848d13 0x256a625cf371385 0x2e72627c9411646)) (q (w 0x26ec4b38997149a 0x1632526c9531312 0x301403884e1027a 0x2e7600a80191b92) (w 0x1f0a584c53b1611 0x2cc7914c71971a 0x1a6c0f28ea898e7 0x28405183ec83cb)))) (q (q (q (w 0x31de13d8d388d37 0x34f2215c42b1111 0x26425d4889899a 0x13362668de48977) (w 0x1e32550c7371541 0x7fc54f478d86a2 0x328e1a08e70953f 0x3c52150c2a11b45)) (q (w 0x28b45004cbd85b2 0x1a263098688945b 0x37ca426c6c31099 0x178c3074cc38796) (w 0x87600c821c8c1f 0x37aa031c24d00c5 0x5847174ce78bc6 0xa4e1db829282c3))) (q (q (w 0x218a5ebc0a317ad 0x249c74348639832 0x2b865708f1e99d3 0x2e025d9cc191765) (w 0x29466b4b818032 0x2dfe60c8b7e99af 0xc2407280e31cfd 0x1a26368868881cb)) (q (w 0x33a267fc33b1afd 0x4dc5704ce99b7a 0x19c40e48a1895c3 0x210e29988429a23) (w 0x27ea68dc3c31a69 0x1c8438e83990d0e 0x213425f865e9a3b 0x271a426c6c30496)))))) (q (q (q (q (q (w 0x2542ea8a59097e 0x33ca2eac1391ebe 0x1752426c84d0276 0xf3c39745d5879e) (w 0x33ce2268e9a94b3 0x25e2693cd0b04a1 0x249c18d4d2b9c42 0x2c0269ac3c70792)) (q (w 0xca44a04b018646 0x3aac58a43298646 0x34f61e38db69a73 0x164e2c98dcd0b19) (w 0x35261848c4d1e65 0x8f611e8f650e41 0x25926acc0fb1b79 0x7cc1184d698cce))) (q (q (w 0xedc6074d7f8586 0x23a448e87689b2f 0x1bc3424d99915e 0xeec3974dad80e2) (w 0x373676c89749b93 0x5ac1f44dd592f6 0x379611189a89bb3 0x12ca6f5cc2d1309)) (q (w 0x9e40e944b38b46 0x88633382209be7 0x211a55ecabd0e41 0x5456580211ec2) (w 0x192a702c019002e 0x1a1c0564e098bfa 0x386628485f09c1f 0x38a6289850f0c45)))) (q (q (q (w 0x38be3138c5f0c45 0x39063248eaf0e3d 0x38bc4ed8a0f0c49 0x301e0388c06941f) (w 0x196272cc1bd0c49 0x189272dc2450cfa 0x1892730c29b053e 0xdc214ac299052a)) (q (w 0x146431142999a4e 0x2b9400b4d278a2a 0x39c604a829895cb 0x3482580c7bd1601) (w 0x1b1c60e4e7f879a 0x307600f801708d2 0x33d2741c6bf0cbd 0x174c5474cf58d7e))) (q (q (w 0xc2453e8e508ba7 0x3946664865e94fb 0xc7a743c66f1769 0x94c7644e8b94ee) (w 0x3a360fa862884a7 0x130c2c980711961 0x38341b445939c8e 0x3a4e1c080c09c8f)) (q (w 0x162c09c8e291121 0x16fc73f859d1482 0x3a6e3588dfa9d33 0xaf61c682bd0819) (w 0x30740f886c5084d 0x4e460ecac91eb2 0x1674520858b1402 0x3a6431d85bf1cfe))))) (q (q (q (q (w 0x280435886e49403 0x28065298ef08dcb 0x1cbc0c380151839 0x2b7a2e9c63b0ba6) (w 0x22b260ec58d012a 0x61c1ea81f7084e 0xf562c6858b0e66 0x20b46c88a11173d)) (q (w 0x39544e4442794a6 0x109c428870b1e26 0x1a1c362861f173a 0x30742e9873907aa) (w 0x162c2c6849b1992 0x167431d85bf0dca 0x6c1c8825287ab 0x16fc74d83d484a7))) (q (q (w 0x16340c38a0e8723 0x17aa1eac58b1c52 0x1cd436288d31876 0xf543978d210e66) (w 0x1b942ce8a410b16 0x2cba1c8c3910b7e 0x39940c3846913b6 0x16fc52089eb1b46)) (q (w 0x2efa1c8c3910b3a 0x148c02285931d7a 0x3140c2846708ca 0x173c5408a411696) (w 0x164c2b040c58722 0x7b450188ac87ab 0x7b635d85cf1cfe 0x2a04520818b15bd)))) (q (q (q (w 0x7b415084eb0b3a 0x3141c885cf1cca 0x7b61bd8962818b 0x5c1238ebd06d1) (w 0x8cc13c86fa8543 0x378442343918592 0x1adc41a80171046 0x1cdc39744eb8d0e)) (q (w 0x12bc1508e848a47 0xa86259839700ea 0x1a6c78d88b31179 0xe047b082d70cd6) (w 0xf5c72189e515da 0x294c5438a050eaa 0x1c2c428885710b2 0x15221ebc9c91396))) (q (q (w 0x1b2c18f834f0216 0x144c7358c5f062e 0xf5a085ce210796 0x3142b882a104aa) (w 0x4e408581330276 0x16fc2ce8a410b16 0x21b452a8f608543 0xa844d1898d12ba)) (q (w 0x167466485488543 0xa8441089aa87af 0x2b241e6884a8543 0x3bcc298852d0986) (w 0x4e42ce858b0e6a 0xa862df82a11482 0x3a942c9cb631635 0x162c52080c507ae))))))) (q (q (q (q (q (q (w 0xa842e7c5bf0b3a 0x1ae446985ec8ba7 0x1cd4779852d0e56 0x16fc2ce8a410ba6) (w 0x1ce46e442a18542 0x16fc15085cf0ba7 0x1cc456484ea8b9f 0x1ce41dd813b0272)) (q (w 0xf1429144eb9542 0x13ac44286b7173a 0x290406285cf1542 0xa842df859d0b16) (w 0x16742c580671696 0x25d2150c5bf018a 0x13ae4c989851812 0x2602291c6610cb5))) (q (q (w 0x22d46e745cf96da 0x162c2c684b7025a 0x2134448412d9b46 0x2d3c150859d13d6) (w 0x3a941eb40c5818a 0x16742c58a41018a 0x173c4bf40c58b7e 0x290468280c487af)) (q (w 0x16fc2c584b70a6a 0x316150859d13d6 0xa8406286ab1bf5 0x1b0c39840c58b7e) (w 0x2f944b342a18786 0x116421745cf92ca 0x7b60f689848cd7 0x1b964b3837b1311)))) (q (q (q (w 0x2f32410ce05192d 0x43c2484835868e 0x43e294850f0bd6 0x294c4108b5d1bb9) (w 0x23ac4e4870b10a2 0x208462e810a9043 0x329c08781390ba6 0x16fc2c585491482)) (q (w 0x1c2a085c0c50b3a 0x44424a410f9392 0x43c7a083190c3e 0x3014213845910a2) (w 0x17ac399852f0d0e 0x6740348593030e 0x329c0858ea51962 0x314520854902a6))) (q (q (w 0x16fc2ce858b0936 0x9f40e088188217 0x38841b383631d12 0x43e5c688eb0cfe) (w 0x3a5c08782530279 0x1d402582d51c52 0x125c39c81510352 0x14a428785e90bd6)) (q (w 0x2e2403680970132 0x42c21884411cd6 0x16fc520858b0cfe 0x24aa085c0c50b3a) (w 0x395a087c92d184e 0x12fc782415387a2 0x1c403788a90d0a 0x254426813c8353))))) (q (q (q (q (w 0x94e1a5822a827b 0x18aa13ecf2118d9 0xb564ed8a0f1966 0x31b21a5c04b1a19) (w 0x4f21b1cae11d3a 0x4f604a86c30352 0x18dc0d4cad11595 0x11459784951d26)) (q (w 0x5c674802d007e 0xb664b8dbd124e 0x293433789c91a11 0x12c08883678632) (w 0x6fc343846d092a 0x39943998a450a3a 0x1a40c381850bd6 0x329c01685d5033a))) (q (q (w 0x368c09e85490192 0x2904062859d13d6 0x6a2016c10b0b7e 0x2e1442b880710da) (w 0x17d42b5881d16fa 0x21545978acd1702 0x291410e803f008a 0x325c6de8927002e)) (q (w 0x7bc5538ec0830f 0xd9a0d4cf0303ae 0x44c34381a9069e 0x122c39c85470e66) (w 0x39942f585ed0a3a 0x3b2c0be81850486 0x61c2ea8aa3011e 0x368c09e802d0862)))) (q (q (q (w 0x2904062859d13d6 0x1c2a016c10b0b7e 0xb5427589d10372 0x19841e1822507a2) (w 0x10c436183630e66 0x30c09b85491dea 0x27ac0168131145a 0x162c25b8a41023a)) (q (w 0xb608585bf0b3a 0x35fa061c2c31019 0xc7a085c3450096 0x8b208ec3d103f2) (w 0x4de0fa81318096 0x44a09ec1f70b49 0x1cd4598417d8096 0xb6062802d0b7e))) (q (q (w 0x1bba062c6311d19 0x56c1ca41878bee 0x103c20a8e0d04f6 0x6a63c581ca82b7) (w 0x259a0dcc32b1399 0x257a0dfc979064e 0x200a10ec971064e 0x6bc1af42d58e6e)) (q (w 0x10b423443638252 0x109e35c891a86cf 0x335a275c19b1129 0x34245298a051772) (w 0x2d222a3c85110ae 0x29ec3924593946a 0xf522dfc8650b4b 0x1eac3fc43d596e2)))))) (q (q (q (q (q (w 0x2e0a2e9c049056a 0x1b0c5ff45d599ae 0x9d413d84128c3f 0x19f446786f88f17) (w 0x20365f988ac9007 0x255a410c68b16b5 0x2582423c96b122e 0x412425c983122e)) (q (w 0x37042af484d8f7a 0x1e9c15a4855948a 0x6b4140825d03d2 0x143428c85f08f4f) (w 0x1d7c6328c8e912b 0x2e6417683890f86 0x294c2fb8af3160a 0x29fc6ca81c30fb2))) (q (q (w 0xb7406582fa8fb3 0x37944d740cb8672 0x124e2928492915b 0x22f60fa82c10461) (w 0x124201ac02d0069 0x6845fa48cf88aa 0x6422a84928343 0x170c4ed443b8876)) (q (w 0x317418d83190b8e 0x974104840a8927 0x97650c86d50ffe 0x2612469c1f71441) (w 0xdaa493c989153a 0x1d3a4e6cd0b1b42 0x17142f4474f83e6 0xa5614a8ada93d7)))) (q (q (q (w 0x28864b983a11321 0xcba516c6671365 0x25b2197cc790f1a 0x2aec4b8478d9b1a) (w 0x29367008dbc946b 0x319c3548dc30cad 0x2a9e64c8d1e9547 0x2b2648a802d1249)) (q (w 0x1a6625286990c91 0x38ea56fc517092d 0x2a365138a8d01e6 0x349c717818d0ac5) (w 0x6347174ae18abe 0x2b940204b1b8aba 0x2f22020c0f301de 0x18b424b40ef8b4e))) (q (q (w 0xfc4488b318a66 0x5c00c8015008a 0x11401f8d0e9693 0x2d3e00b8019002a) (w 0x36f45a785631121 0x5c00c8015008a 0x2e0600b8eda969f 0x323419b81c71e0d)) (q (w 0x325c5c088910c66 0x1242566cacd0862 0x22e44484b818a66 0x11401f8acd1702) (w 0x2d3c00b8019002a 0x22442b18b489123 0x6400a80451b7a 0x2b3c5c24891802e))))) (q (q (q (q (w 0x5401f8dbd067e 0xcfe19080170032 0x38c42b58ad11709 0x5c00a803f1b7a) (w 0x201c2b18acd8032 0x540228dbd067e 0x325a022c0170032 0x1160228acb0666)) (q (w 0x1144488e670041 0x2b2c00b8019002a 0x3245928c6e8043 0x4640898a870686) (w 0x2b340d38851191a 0x2e1464b80210e16 0xfc6de8e310ad6 0x11400b80150032))) (q (q (w 0x5c00a80191172 0x5e29788de802b 0x6606b81a30225 0x125a010c1c7154d) (w 0x41201fc5330c66 0x136c2cd40458666 0x31943e1433f9012 0x78449148078386)) (q (w 0xf145c74891865a 0x5245ccd89002a 0x23e0498091011e 0x24600a85c91af1) (w 0x3c8a049c5371495 0xd1c5314a4b824a 0x1c74148872094c7 0xec41288cc8523)))) (q (q (q (w 0x175c00a4aa78072 0x4f400a45d98bb2 0x311209ec3d107a6 0x1c01182f70296) (w 0x32dc439414b8386 0x2b36025803e9597 0x2b3e39a85c50e61 0x2c964c082df12e1)) (q (w 0x3222098c13104a5 0x2344a242538e72 0x13545c14b4992fa 0x19dc40086a50e1e) (w 0x27743a689f71072 0x117460a483994a6 0x21e40f08a70969f 0x525c2c9571282))) (q (q (w 0x321a5c4c6b50d66 0x370a5c7c1f70c5e 0xee42094b9d9ab6 0x2541278b9f9c1a) (w 0x21445298a5c9773 0x7c5dc89990e4a 0x19f45f18b8f12f6 0x19845ab80150332)) (q (w 0x1be445a86ff0a5a 0x59252ec6a90c5e 0x294c6ed80d516ba 0x4ac4cc872510a2) (w 0x7c45888bb90086 0x25ec52e86250332 0x5433e8be3171e 0x1be433088b516ae)))))))) (q (q (q (q (q (q (q (w 0x18bc35486ff0a5a 0x3565ce8c668087 0x10c33e86a90cbe 0x1bfc2968b57002a) (w 0x18bc35486f917c6 0x5966ed85f28087 0x1bb645a86ed0332 0x195c37b84dd01a9)) (q (w 0xb2431786a90dda 0x14c437b46ed8086 0x68c49f4a5d8cf6 0x14b44d7856b02ca) (w 0x1d437680151586 0x10c16482c314ba 0x2a8a021c62f0d52 0x545fb80710c5e))) (q (q (w 0x35432b41658586 0x18bc354807102ca 0x2cac23440d58592 0x12d431185eb0932) (w 0x86c32b84e109be 0x1d4161862f03e2 0x25c16486a901aa 0x596354862f0c4a)) (q (w 0x54376c4b1118d 0x1aa406a807502ca 0x158206ac2c30592 0x126400a846902fe) (w 0x195c26f84b51c52 0x1aa464386230436 0x161a0b2c2c30c5e 0x68c00a893f1586)))) (q (q (q (w 0x178c0b280750332 0x1bac16482c301aa 0x2a8a06ac62f0dea 0x177c2968015025a) (w 0x59635486fb0bca 0x203449f815f02f9 0x26bc2b4856b134a 0x93c2f58b2b031a)) (q (w 0x66404b81f10cbe 0x38d4768417d973a 0x1aa4311817d1516 0x59433e88b50dd2) (w 0x321c06a8b5703e2 0x16fc6a6417d8c5e 0x2d5c0b2866102fa 0x25ec39d89990c5e))) (q (q (w 0x59602180d5171e 0x5f633d85310df5 0x1aa402180d502ca 0x1aa40be40438c5e) (w 0x18bc166822a81ab 0x5f61dc801482cb 0x66635e86bf0029 0x5210dcd271c5d)) (q (w 0x38f432b8d310962 0x137e0bf85ea849f 0x161e2b18b1b0abd 0x352a2f1c46515c1) (w 0x1afc15345e58b8e 0x7ee00a81fb0492 0xa9e49e856b1359 0x116433dc43d091d))))) (q (q (q (q (w 0xf141e180148d7f 0x17fe2ff8c588dd3 0x227a375cdc30cb5 0xea438f46f58e76) (w 0x19e4709480d8d46 0x28dc38887130e82 0x213c5298801140a 0x1d244fc85110ae)) (q (w 0x55e1b58cfb02ae 0xf3e1e783cd0029 0x267a551c68d1119 0x972561c9a308e2) (w 0x350a12ecd110ce2 0xd0454a4671878e 0x197c27184c09637 0x1af460144e38cb2))) (q (q (w 0x1b6e63b86da9657 0x10d63a1843513ed 0x2d762fa85fb03d1 0x1a3e3478f190da5) (w 0xc7a5cecceb0e1d 0x525dcc18102fe 0x23da357c6ad0d5e 0x331c5d84bbf8f46)) (q (w 0x525e4c1f70c5e 0x525e6c515031a 0x525f1c5c90b96 0x4841ae4bff8b92) (w 0x2b4c0348bfe9807 0x2ffe1628e6e95a7 0x3c40d38c1b1c45 0x69c5ff8d83002a)))) (q (q (q (w 0x14b418e85f0980b 0x105463b83bf002a 0x30146ed82cb082e 0x301649481a717fe) (w 0xed44aa856f1289 0x220c18b8c098782 0x302420a841104e6 0x24a40d38941180a)) (q (w 0x142c4418316980b 0x13b4609450b881a 0x12c4293824f0a36 0x60c00a8e3d08c6) (w 0x6f414d82030532 0x16f40ac418386e2 0x5462f8db082b3 0x253a0acc159062e))) (q (q (w 0x12cc04781fd13ea 0x2cec51b8b1d0b56 0x25445f2886510be 0x75c0c1813f02b2) (w 0x285c70d831701da 0xdcc1c68e0d071e 0x302449481a70a16 0x1ce44aa856f128a)) (q (w 0xce4602873b12a6 0x2504619832110f2 0x13bc63b815681db 0x566333895082af) (w 0x60e16283c30829 0x105a101c42715a5 0x1332127c1a70e76 0x1e843f780870b66)))))) (q (q (q (q (q (w 0x21a231c4fd0472 0x25a2259c90511a2 0x104a266c98b05b2 0x31c047451b878a) (w 0x1fbe6ae895e818f 0x220e4c8839f1305 0x1592250c4a50941 0x1b0c00a44a581f6)) (q (w 0x175c6fc49f58d82 0x301623286228baf 0x30264ad83a112d1 0x1842314cb890c51) (w 0x63c50749d993b2 0xb5c0e38b169827 0x20c04286a4983b 0x21364268b3e984f))) (q (q (w 0x332446588990cad 0x14dc5658d5c9133 0x124e07a84929197 0xaae66e82ab14c1) (w 0x2466c783d30121 0x52236c01f08d9 0x29862ec8a5994b2 0x2752565cc0912ad)) (q (w 0x363c56949d58096 0x1b0400a4b3f8e72 0x40600d81009877 0x4fa07fc01b01fd) (w 0x7409f401b8036 0x2be057808e803b 0x23a09dc13b011d 0x3e404740d381a6)))) (q (q (q (w 0x4d609a808e81f3 0x3102047c12f011d 0xb4661412f805a 0x231e35488c6827f) (w 0x1a62620c1351ce1 0x17d434746998bfa 0x29f616b8a7c8d1f 0x972191c3231099)) (q (w 0x241c07c425d80be 0x18240e18434909b 0x1cba21ac7450c16 0x2446c7890797c6) (w 0x31662228926988b 0x1c72636ca2516a1 0xc962d5855d064a 0x1cac1e986b71009))) (q (q (w 0x25ac2138be30e5e 0x28941998b50884f 0x1a541d1871e8abb 0x2d861d28b608e5f) (w 0x2efa637c8011ea9 0x5342cd4bbf8292 0xe04576889f05fe 0x294c44b890511a2)) (q (w 0x13644048851150e 0x3c245a3860d0ece 0x24144688dcb0bea 0x214453f820712b2) (w 0x2bb226cc857140a 0x324306843114be 0x29fc52fc2ff1076 0x21445128a8714a6))))) (q (q (q (q (w 0x25644be8dcb1692 0x31e62b6892e9693 0x2e52646c1f7063d 0x1a44024c998c66) (w 0x1052547cbe3151e 0x25aa659c1a70686 0x171442a4cb78926 0x25f419783229987)) (q (w 0x25ac44b890511a2 0x36c2ad4ce99316 0x341622f8b4a99d7 0x331a2dac5b514c9) (w 0x29960fb8dab0682 0x1cec14a8b891515 0x16ac2f842958a66 0x2ecc0a78cce9517))) (q (q (w 0x24146e28af10e22 0x376c4084ccf912e 0x1cec14a86a91006 0x21ec3ab8987199e) (w 0x214453f8a530fb2 0x25146e583370e16 0x225c48288d114ca 0x2e8a687c95908de)) (q (w 0xccc5a48bc9068a 0x26225a4c95912fa 0x25f41998b491cce 0x26044b589591a1e) (w 0x1cc0168dc29693 0x19640eb8b1119d2 0x321c63386a90cae 0x2c144f289870cc2)))) (q (q (q (w 0x289473389890b7e 0x25f4195830112b2 0x1ce41298a8e8b7f 0x2e8e5a485bf151f) (w 0x25146e5887b199d 0x294c4ac875714fe 0xad425987a8999f 0x33a668486d90d26)) (q (w 0x33a426a88130ed1 0xc9c3ab8ccf040e 0x225c48288d112b2 0x1c440a78989075a) (w 0x294c578898b1b8a 0x2ea442b884110a2 0x1da64c5884f146e 0x63c165878b0e01))) (q (q (w 0x14cc60d87dd1bb6 0x69c3b4873b052a 0x2604237856b125e 0x2e8c5a485bf07ba) (w 0x16fe1938958852b 0x2d242df82950e15 0xa5422f8ae0852b 0x16fc7338958852b)) (q (w 0x1cd44c4873912fa 0x1c2c2c989868ed3 0x24bc402833d0c3e 0x1da44b58c5d01f6) (w 0x1ce439a897d1312 0x157c2b084451b82 0x157a2c9cd250b8a 0x215c2d58a0518b2))))))) (q (w 0x1b44346870b1506 0x37423b4c98b130a 0x3cac35781c115f6 0x214453f8b15130e) (w 0x20140fc8857140a 0x111422b80fb01f2 0x262c67e855f0ac2 0x7e614a89850b26)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,15089733908562725355524),(7,999919526551707807),(8,140202162528439),(9,7932973756138441334953),(10,13825851550),(11,112713432350856),(12,86321931665544),(13,981874339568910491),(14,981891931754954907),(16,486421748863377449),(17,1387139475112747028),(18,145140366901257),(22,2089179),(23,1040437629345521833),(24,7748194932568920649095976520384518),(25,886454532439454422123831173156),(26,15638249691),(27,1333096279584350215),(31,1085478024403820680),(32,596757225156455090229926371479),(33,9372031486162768306302),(34,1039908018792848177288831877124),(36,1513254010252525640),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,71637525696214962529476771),(50,69826370871351),(51,126457461932231),(52,17114341535),(53,911232071944355007634801967177),(54,129758010237125),(58,13691617436),(67,14942214005766452543494),(68,8560118009301235474568),(69,1062978719441445059),(70,25233465385),(71,873801142919995547),(72,1153061708111536311),(73,33249260510084283572494386),(77,14462675240287337824262),(78,96717496956336108619628573),(79,1333096279584350225),(83,106663500767381),(84,1720444882952658975),(85,11216124833512066236456),(86,572017631990104124),(87,13020446739),(95,126033542186047456325828627),(96,270246767524986900),(97,72846562137745039782396073),(98,8781690621113876734121),(99,873787398487720084),(101,1387137824704372755),(102,11363446580123690835993),(103,1243008891927830546),(104,1243022086335823893),(105,106663500783765),(106,8892389116999288594608),(108,117660227125299),(110,104576178997238185388007450),(114,421967250557172199599835668075929242042372),(115,28317832031714857941190544562782150670487830790150),(116,10256777044239291973655),(117,873787398823288983),(118,11274756136),(119,122059549647008),(123,968380583385489559),(124,968380584794800279),(126,100065961246871),(127,963859941059395735),(128,963870386755453079),(130,8518926489951012281881251255730180),(132,77378779596215884910551200),(133,72846340826355751168843929),(134,70427050291551896889270432),(135,12215058489),(142,1148518522038804630),(150,72846562340428466511110303),(151,140203772371034),(152,574464933835221558874237878436),(154,873801142920011931),(155,574474001110883039772300050585),(157,986394983572717723),(158,77077581330124838779936937),(159,140202162479287),(165,51176819439514443145693861434781466628),(169,1148518522038853782),(171,1067474620675244219),(172,128654135631912),(173,77379997130867645116514480),(176,8855437067760981745813),(178,72846303896839356083912868),(180,1297054836503805975),(181,210015244001311),(182,1062978719441445071),(183,32989040255012),(189,130869688240410236721250326),(190,927847638929727662),(193,77380661380287484470354080),(195,1860045475479511093),(202,1297054836638056472),(204,131407411994782),(208,60755643707602818621972628),(212,14499375053308271304738),(220,100066832949305),(223,131953610063929),(229,10773132750418941878306),(231,117660629672000),(232,11275640994),(233,11544076450),(234,11544101029),(242,1612347497383387183),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(246,126456320278589),(252,7647065177801504163522267573575738),(253,71032915225967506482290846),(256,819750800968704162),(257,1153061708514205879),(258,1035927981531652258),(265,6166585413865649138679527527186440),(266,10920972421984172711944),(268,25501999164),(269,1044962122109862046),(270,117659958689849),(271,128655343591482),(272,8633941017688607137855),(273,1080981566836760662),(274,1564724),(275,1085495618200895648),(286,115461049885357061880930398),(292,1058459173606678686),(295,8892199941622528868505),(297,140203236270255),(299,1342130966160039973),(301,1085494518219399370),(302,61151708623732728287013357033615392772),(304,9445602263833278488729),(307,11806407135271785529389),(309,130857655943341),(315,6973698017312745242760),(318,999919527491109023),(323,126456722931769),(325,13355951675504417628234),(328,210015244501039),(329,9445602263834016809135),(330,1044962120633368634),(332,8633932013241286017178),(336,9445881512851785916591),(339,131955757875312),(341,38387564232380471254048809),(342,11806208975238511042601),(344,8892402629997260972201),(346,11215908654132681343016),(347,11216124826914795126824),(348,11216124835161333678124),(349,11216124835161333661736),(350,58337681401428164442693792),(351,8707732500335073534116),(359,864788446912544936),(360,1080961229026328744),(361,1080969476504428716),(362,9408924974309583626430),(371,122103647846613067556470802),(386,1022646675111050293410137563159),(394,72846562344937562891083951),(398,9445818463006825767088),(401,2576026970609248827863570103451652),(402,115460939173380065542201471),(404,92363339276343),(407,1144019870952112191),(410,77380144655277889911382176),(415,1747456585045327900),(420,105565331456057),(421,574473699359187614264108327065),(426,13825990708),(433,427441509965115563361383630296997228150802),(434,1603410121479520324),(435,963883583579685063),(439,139651399532569),(442,13208440770560141221967),(456,596759038582046463027678879880),(457,3187019),(470,1720444884227645487),(472,1582186424452580546205703156662278),(487,140201558532283),(490,70730683843137388762742970),(491,108206756962795046262595642),(492,932350688801276086),(499,520014601475679293119973091949611313053700),(505,38387453497865138430500917),(506,9445818463005819003055),(509,83567246254104),(511,126456052408487),(515,999920077515530429),(516,1878054926186668087),(517,1541591888941272553707278082113540),(525,102264782405689),(526,178125917454405),(528,1878046129221296178),(531,9445881516147903774774),(533,119860593516741),(538,65305546098163960627262069445190795268),(540,1459208065542299714),(541,70125261608049452212535432),(545,112163609419970),(552,12027664488512367419458),(553,56831109137904124992277285376623132694),(561,172879228499638258845803380607088704225286),(564,963883583378350274),(565,1035941177416278210),(566,1035945575865442467),(568,8523751527),(569,13208440772759499907141),(577,126458199736422),(578,1058448727910678691),(582,999917328602087577),(585,118209849516185),(592,17780270328602092265278209970992627716),(594,999917328065290399),(601,14942700412120273895454),(605,932356736383549611),(613,229255758225467),(614,139650460008499),(616,486442641329258546),(617,229253677752355),(620,62643642144018342417617269794141446174),(623,999920077515251863),(625,8781708644858772078762),(626,8633648244128194723892),(629,77378373754329416634458265),(635,12212032834112997130280),(645,4868256207162478308274349630881952),(653,77380661164111953040507039),(657,1071985917487825005),(666,1080978823360118984),(672,93090719474970923953848349),(675,513164586893548148632209158878677728428036),(684,1396149973036736534),(686,864793389211066421),(691,14430101705),(695,1080956278068961333),(707,1044962121573056710),(708,93090719474970923953889309),(713,9408807862025157664826),(721,14832853164),(722,28253364279),(730,1720444884227907663),(732,235235811468354868127023104006),(735,102258474164279),(743,1711499815500087348),(745,1643068319514161015744497386356776),(746,7708226807412688053135834408624132),(747,1153061708514386127),(748,140202699579566),(752,860288694569083016),(753,127558852731075),(754,990910129481719967),(767,1878057675569782834),(768,1612349146650714147),(775,8892389112048935887009),(783,1148547112495407279),(788,8892375605648435757214),(800,1039908020416364322709259640882),(801,869295345141883030),(803,90069069184355891866329122),(808,11585325479042191155250),(809,14094177265705657548852),(810,999920077515235481),(821,1040442578087477443),(824,1058448729051619482),(826,1148539964730384537),(829,1044949476249747651),(831,16108069098),(832,1071985916682657962),(836,1144042955796766823),(839,13578415989046484197455),(840,1914091971288031279),(844,13355929156956256428111),(845,1441187618913452049),(847,117572721930475793989894150),(855,132507192090782),(863,1044962121103253699),(869,64685132263725575039074459),(870,105563922063512),(877,8892407134145973035168),(879,50581897437239),(880,77380661380294631497326750),(882,131953878499389),(883,128655343566909),(884,140201558548671),(885,71939794188738999694713002),(886,8892402629445827535004),(887,1860040527677186101),(888,13208364211565834461225),(890,8892330563605519409309),(900,231453774987314),(907,14362935348),(913,129758144315567),(914,25233465399),(916,1720493263679242311),(919,1720444884227727407),(926,1153061708313116735),(927,14351864145614343290884),(928,1720571878760570927),(929,14499438098204019703812),(930,1769969080590188548),(931,14647012050793696116740),(932,14942159955973048942596),(933,14794631044877875544068),(934,15089787958356128956422),(935,1148524020133912745),(936,572015983461122086),(937,2433080),(938,3547457),(939,25501802541),(941,14315015698961427202052),(942,1541621601013594069809542570573828),(943,14610163604140780027908),(944,14794640053176776130566),(945,14942204997467551956996),(946,129660319644891343849947155),(947,14351918195407746891782),(948,76775276016179041037402168),(949,14610172612439680614406),(950,7018411948854286449054533474811925),(951,1148521271623344298),(952,176480139984958),(953,3514711),(954,1603402420199915541),(955,3383643),(956,3252501),(958,3252503),(959,3186971),(960,3219739),(962,3416379),(966,864793395250831414),(968,3186983),(970,3252519),(972,131957099700276),(973,3186987),(974,3219755),(979,3763424048353619796005),(981,3350833),(982,3416411),(984,32989308690473),(985,3449141),(987,3547445),(988,2547768),(990,3449143),(991,3547447),(992,3383611),(993,229254751731762),(995,3187007),(996,3219773),(997,1541621604640814286542195166150660),(998,3219787),(999,495455339551440964),(1000,169328750534697),(1002,14056711752231344865312),(1004,15385066471772026617860),(1005,3219805),(1006,9445818455308767862937),(1007,3219781),(1008,3252549),(1010,3187015),(1011,1080992568865316916),(1012,3252551),(1013,3481929),(1014,2271904730338006148787891343589382),(1015,14094276312459450499124),(1016,968380583385440407),(1021,3383639),(1023,195720317820963),(1024,27985240141),(1025,9445818464107142906029),(1026,927843789497942074),(1027,8458747758735979285422374134005764),(1029,9408924976507532853399),(1030,1720444883556589615),(1032,1085488469965807775),(1033,210015244394575),(1034,53175285961242823747539360430483111965),(1036,59380205027364),(1037,3449189),(1038,3481957),(1040,1630372891680661578),(1042,11437233557519181594646),(1043,4685968447310783823923),(1045,4169459615447818666026),(1046,3416427),(1048,3481963),(1049,3187055),(1050,7416460405278793474198),(1052,312070061352191358618593702970101029732166489356681220),(1053,11363640238757300838436),(1055,38387564223372725196677199),(1056,3481969),(1057,8892375589155761365145),(1058,202317723713584),(1059,1711470125196869686),(1060,208920095064123),(1061,1711487717651349594),(1062,64986920996772013998940311),(1065,9445737374571684036767),(1066,140754602934487),(1069,131954281685163),(1070,1400997),(1072,9445602264933595545753),(1073,107605171330660042675683368),(1078,25233465397),(1079,1603340847884378153),(1083,77380144857966262831554733),(1084,12215189561),(1085,1711563576638349353),(1086,1387141124581662761),(1088,59377990434869),(1089,8043645209528924586047),(1090,140203706269889),(1092,1486237360290619461),(1094,1720444884026613847),(1096,11437553339481406758953),(1098,140753529069728),(1100,1080994768224846021),(1102,13356519129057466269770),(1103,62642445422426978305882626429649207300),(1104,13891960857),(1106,130305752391836),(1108,1080994768224878794),(1110,1144046262184230998),(1112,1144046262451822644),(1114,132507057873052),(1116,9445881512851316154542),(1118,70126220802706440843501704),(1119,85772108750997),(1121,3984766966688788135956),(1123,1085496718316355740),(1125,4685936915517463314482),(1127,7674777890300112691336),(1129,1040449724912951465),(1131,8043600154838470156311),(1133,1153061708312879291),(1135,936861435925414024),(1137,108208232837426736717086790),(1139,1720444882952609847),(1141,16108044397),(1143,195720318378052),(1145,14094177265709348806750),(1147,6491123774564741343056225133461536),(1149,107605761446326966176481300),(1151,15385070979222629425188),(1153,11437274092115052650518),(1155,140754602672302),(1157,2924600),(1159,1071986469458370723),(1161,10920747242002669969446),(1163,208914457518133),(1165,1153061708312797359),(1167,1148520721666203814),(1169,11437553315291949621286),(1171,108207716328594869120974906),(1174,100065759141941),(1250,115463853326510728799469599),(1251,67103463590368790980288686),(1252,12886392889),(1253,117661167435830),(1254,864795594610393237),(1255,1153061708514205871),(1256,105565330546741),(1257,118210789040281),(1258,7416415369282519769238),(1259,53881573146674),(1260,59378191794212),(1261,113262516822174),(1262,14462598659850004201478),(1263,2089303612203088261587729672962052),(1264,2089281327771555914135819929124868),(1265,127008492937417),(1266,208914457567285),(1267,208914793111605),(1268,1720444884026351671),(1269,1153061707105099984),(1270,3383607),(1271,3088695),(1272,463904850171019305),(1273,15121510078609214046209153087049875460),(1274,140203773485214),(1275,14499483139698522718212),(1276,1035949974515966152),(1277,1071985916682657955),(1278,93695551328666912121307177),(1279,93694961032856553415655449),(1280,1878129700360372316),(1281,1148548761293119647),(1282,3481959),(1283,8892402629444485013660),(1284,3088741),(1285,1085488470234243232),(1286,8486502193984647651528),(1287,1044962120968954014),(1288,199018987479114),(1289,1630365194897940522),(1290,1071985917487964323),(1291,106115154305177),(1292,195720318345252),(1293,3383655),(1294,1387141124581662756),(1295,1148536116439687328),(1296,8043645207329901330495),(1297,1153039716066787487),(1298,12886425661),(1299,127008023060630),(1300,1387139475112869893),(1301,195719982514212),(1302,128657491075162),(1303,13208364209366475857993),(1304,3088753),(1305,1697919189308276784),(1306,115460311799385591351263297),(1307,3383679),(1308,207266465431614),(1309,572019281995743288),(1310,2924853),(1311,252230719546621972),(1312,14899962010),(1313,1153043565163061401),(1314,17114521750),(1315,1153054010657808544),(1316,125736217911864370571698226),(1317,52178243255090629814032643203130474515),(1318,72846303932862655343345815),(1319,210021687222334),(1320,14429708438),(1321,3416445),(1322,3121529),(1323,1153061708514517182),(1324,9445881505703886545070),(1325,3481897),(1326,9445818464107142906061),(1327,940942035618321827289853501476),(1328,9445881501855595847854),(1329,77380144655278988214927513),(1330,1044962120096473257),(1331,195720653889572),(1332,210015244378174),(1333,3448888),(1334,2629688),(1335,3088705),(1336,56629546909734),(1337,1153061708111864030),(1338,25703227447),(1339,117658147291287),(1340,69825297104952),(1341,3449209),(1342,19647332217234683332919318),(1343,3416421),(1344,14698602646),(1345,69826371108920),(1346,122604070223928),(1347,3416373),(1348,25502294076),(1349,140751448309855),(1350,1085494518219350169),(1351,1148544911526019130),(1352,1148521271623344282),(1353,7181140024),(1354,869297544769233046),(1355,1612358493171146790),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1359,8523364145387386757278),(1360,1148550411030372527),(1361,14093884491596093415511),(1362,140754602877118),(1363,1396215943801511943),(1364,1720444883556876367),(1365,11363446581224343371796),(1366,208923316928604),(1367,23892639749),(1368,1414164371814653978),(1369,208914793111611),(1370,13208364209366475923529),(1371,13208364211565834723401),(1372,3449175),(1373,1720444882952658999),(1374,572016532612694076),(1375,572017633064091710),(1376,3407928),(1377,1080990367828926536),(1378,15704367109),(1379,102815746965567),(1380,8456454161),(1381,1144019870682701876),(1382,1085478024403820697),(1383,1148550412104294590),(1384,869287647083937928),(1385,1153061705292898478),(1386,9445602263833278406807),(1387,14831550520),(1388,1720444884227596335),(1389,77380144830941916288123055),(1390,130307833176236),(1391,8818588616709818097800),(1393,1071984270166581411),(1394,8892375605648972603550),(1395,70126220762173494508462216),(1396,4685914397519326462002),(1397,4685968441262798757943),(1398,208913383825461),(1399,77380661164109754487144608),(1400,1711499812279124026),(1401,25502244956),(1402,58337681405931763935813792),(1403,945863568387721800245870182461),(1404,1044948926493917320),(1406,1387144423317872676),(1407,208914390458421),(1408,15532451278127773425686),(1409,13135162773048992120900),(1410,25502244924),(1411,13208332681418425950249),(1412,14351958748145626693636),(1413,195719647043657),(1414,1612358492768493606),(1415,1513260607523635272),(1416,102266125508775),(1417,126451018399804),(1418,1612358492768493638),(1419,486442641329111076),(1420,1044962120432017571),(1421,869297544702009494),(1422,1720444884228071518),(1423,1612420071593664610),(1424,1153043564357484637),(1425,13577312605488510672937),(1426,963872587053187123),(1427,11363464596172608708628),(1428,117660227018810),(1429,1058472920455176358),(1430,227055728476210),(1431,1148547113099509926),(1432,1085494517279801480),(1433,105011884179512),(1434,208914793455708),(1435,968380035038912648),(1436,202317723713616),(1437,3449191),(1438,3137895),(1439,140203504705719),(1440,13208364209366475661353),(1441,117661167468602),(1442,64684320570944889677881480),(1443,1603340847884443689),(1445,14698602694),(1446,1603411766384435241),(1447,1085498367583838409),(1448,6174507064),(1449,7248511032),(1450,127008559980710),(1451,132506654728361),(1452,140202632290487),(1453,1630365194897940554),(1454,1324112719359836199),(1455,3137905),(1456,1720444882482896927),(1457,1080995317913796767),(1458,7584055352),(1459,9445818463005818880111),(1460,569483248557709473859642834972),(1461,1603343596931948585),(1462,1612349146651091017),(1463,14094177265705657679924),(1464,127008492937411),(1465,15435849780),(1466,1085497817224151200),(1467,129758144315503),(1468,1071984270166532259),(1469,4685959419219801448470),(1470,59380205002793),(1471,881445951957044213214049804316),(1472,1085478024404041864),(1473,13577312604387119996969),(1474,819747498070949940),(1475,11363464597822077575204),(1476,132507192058014),(1477,32644797429120939409686569),(1478,15705358435),(1479,1085496718316200105),(1480,102266795630643),(1481,140754603065559),(1482,77380661380308926557708457),(1483,1153061708514156719),(1484,195719647174733),(1485,11437274092115052650534),(1486,3984920108869878431818),(1487,77378779596215884910428319),(1488,855785096552374425),(1490,1157531219791372454),(1491,8892402629995650359472),(1492,1720444882482815007),(1493,1040435979809480854),(1494,1035950524204638402),(1495,11585127268431583174682),(1496,1040435979876753577),(1497,13135541006139197554724),(1498,508967238280806460),(1499,508967238280642608),(1500,100616455331999),(1501,8892402627796157341872),(1502,905329639316201622),(1503,64474048443968267093948503598886617117),(1504,140202162528446),(1505,210021687222382),(1506,1058450378654703779),(1507,1720444883825385566),(1508,1085494516138827945),(1509,140202632265839),(1510,122608902586519),(1511,130857454854215),(1512,855787295844130979),(1513,13577312606038266601520),(1514,25502916721),(1515,277322145214811609954594832390),(1516,11437233557518980358191),(1517,122060220317767),(1518,1085498365570457769),(1519,9445602264933595480221),(1520,13577312605488510738501),(1521,17114587310),(1522,208914793455676),(1523,25300967484),(1524,93090719474970923953963037),(1525,11363446580124630360089),(1526,11437481256048577101871),(1527,208913383727133),(1528,62129588174904),(1529,122608164495519),(1530,7416419872882147139732),(1531,1062978720179642575),(1532,13577312605488510902349),(1533,9445818463007429746864),(1534,9445818460807802511536),(1535,77380144655275690619691168),(1536,1153042464846127257),(1537,94904034426425971558465565),(1538,1071984270166909123),(1539,13758890173),(1540,1144019862696681524),(1541,1144042963648503860),(1542,139653681234029),(1543,1085496715564769455),(1544,11363685296194319745077),(1545,1044962122109927615),(1546,1085498367583789254),(1547,112161730027669),(1548,23891640325),(1549,1085488469965807776),(1550,3984938117768413618217),(1551,1085497268340482223),(1552,10920801280799883427865),(1553,128655075156022),(1554,12483739699),(1555,13503521126143666995231),(1556,23892107371),(1557,1044957722989633672),(1558,1144046259230531642),(1559,11437260581316170539046),(1560,999920077515530393),(1561,12886278201),(1562,1720444884026613839),(1563,3858156880637391879129872562009310750438457350),(1564,229255087276082),(1565,1148549312391004318),(1566,115463336817676664395079716),(1567,131957301944492),(1568,8633950029289935356063),(1569,104575551794423932041486355),(1570,140754603040951),(1571,25233367081),(1572,21103076649220553042591711637287256068),(1573,1144046259231064176),(1574,11437553315291949621270),(1575,111228259710937055728861236),(1576,122060220588191),(1577,6004321182253668927820097734909960),(1578,968378385838825625),(1579,9408924974858399916207),(1581,1878059874593038386),(1582,122060220588185),(1583,131405465313438),(1584,1720444882952609823),(1585,25234505896),(1586,14647124667723489001476),(1587,1085496718383702214),(1588,77380661380311125581226160),(1589,1603340845535633449),(1590,105565599268920),(1591,4650225384835819051416242140555970131907362820),(1592,1878129702909657138),(1593,52178243255081260601996605983754985491),(1594,8855473088856519991360),(1595,15906611389),(1596,102264782528570),(1597,72845197051658138817970329),(1598,210021687746687),(1599,12212095882857438904326),(1600,486422848576331802),(1601,1080990362929848372),(1602,15704285236),(1603,1085496718383702182),(1604,1153061707843117231),(1605,77380144848956864553558189),(1606,1040435979809530006),(1607,28110846062271158846357508),(1608,1270064574820999191),(1609,17613853160288775911932482322849480708),(1610,933445176447453751115191377970),(1611,113261375897652),(1612,77380661380295731948413097),(1613,25501851693),(1614,127008492937423),(1615,195719982325801),(1616,118479416146543790858043398),(1617,9445602261084432310432),(1618,11363613216609780801565),(1619,10403119253),(1620,1071983718196240559),(1621,120960977551519),(1622,12765570287405265166362),(1623,104575551798932480008347677),(1624,102265051635863),(1625,9445602264933259935897),(1626,1720444882952659003),(1627,7932937722391135993910),(1628,1459226207484158018),(1629,208914793062453),(1630,1414162722144469018),(1631,1657386792661655593),(1632,7464679435843839488376080238477352),(1633,17181958359),(1634,3959857193),(1635,8560329686730864517286),(1636,13624737989),(1637,208914793013293),(1638,933445177185323512411352776708),(1639,15385665523650191228986),(1640,208913383776285),(1641,7121298999747529670705),(1642,8191259697812104462400),(1643,114851937724944148463099908),(1644,1878059875398467634),(1645,1720444884228071486),(1646,1720444884227678255),(1647,202317723713553),(1648,1053942379637981244),(1649,1153061707239137439),(1650,109962437779496),(1651,72846562340429014454632609),(1652,33616611800796450398612442295992187603546171310110),(1653,12618253041643951898694),(1654,8191322743263917785246),(1655,140751448309853),(1656,1720444883556851791),(1657,1612349146651091011),(1658,1058473471284469929),(1659,140751447777373),(1660,11363464596172608577555),(1661,1067459227311104173),(1662,122060220784841),(1663,508967238280683561),(1664,59377990410281),(1665,14056927950305380589641),(1666,127008291610825),(1667,3022904),(1668,508967238280806456),(1669,104466155413658),(1670,70126184003807081819349128),(1672,1603343596663513133),(1673,103366643630143),(1674,208913383825453),(1675,1153054010657964233),(1676,486442642000461874),(1677,1153061708111552687),(1678,14094370921041806483550),(1681,1751954682080706564),(1682,140202162643145),(1683,127558852796623),(1684,14020678539583616950432),(1685,77077876509566760127430710),(1686,9445602264933327044761),(1687,11437553318590417281059),(1688,1062978720179380399),(1689,115463853326510728799469615),(1690,7600918848713849757846),(1691,71939609532131683140452521),(1692,572015983460925502),(1693,1080995314088116392),(1694,842274297670394025),(1695,140203706032318),(1696,13208364209366475989071),(1698,140754603065551),(1699,14094393464882962882622),(1700,767580859659038056000489144342),(1703,8818602113212900843574),(1704,7121298999747462693017),(1705,120410953146521),(1706,7932969249239876427929),(1707,968380035307593881),(1708,968387181864665239),(1710,1720444882751512638),(1711,1153061708312830135),(1712,9445818464107210014927),(1713,117570471166459235906142212),(1714,195717969240100),(1715,8892402629997261094961),(1716,15704367156),(1717,55617081735402543207702664),(1718,1720444883556819023),(1719,1720444882751307807),(1720,208913316716573),(1721,108208269694890480801431622),(1722,1085498367583641769),(1723,9445813951709476094112),(1725,25501900845),(1726,986394981894971547),(1727,72846340749794557503545480),(1728,1878060973500547109),(1730,918840439406518426),(1731,10201014313),(1733,77380144857966264442167465),(1735,1153061708111470767),(1736,208923317321788),(1737,14905212431228647825442),(1738,23891632164),(1739,1085496715766096047),(1740,579387977797812130688010534940),(1741,1414164371814653994),(1742,4169459615448154292292),(1743,63473212942080005790860637184259653638),(1746,196819494387719),(1747,208914457567291),(1748,1720444883556638767),(1749,1040437629546848425),(1750,16108069021),(1751,11437274093764252844054),(1752,1071985916682657967),(1753,34897588905745247314003201139159307699053926596612),(1754,132507057873117),(1755,855785096552505513),(1756,122060220391577),(1757,195720318345284),(1759,1053968765165625396),(1762,131953878474810),(1763,131954281128000),(1764,1153061707239137467),(1765,102265856147493),(1766,1080990366620966966),(1768,8781713157804248031390),(1769,4605276765550311644441555680910001317462802438),(1770,1144046262183968822),(1771,115465033918148490453106719),(1772,945882908765365463143800045599),(1773,1810604),(1775,1004412131129745566),(1777,9372026958920352137279),(1779,77380661222659848177696918),(1780,869299193969500329),(1781,1144046262184001594),(1782,864788446912536744),(1783,139654084739124),(1784,10201260084),(1785,15906152610),(1786,1148531167630712884),(1787,77380144848943669944123561),(1790,14361894964),(1791,12684927138),(1792,1085494517682479270),(1793,107605761603952953134563373),(1795,2210970833029067331860461986643972),(1796,13355938164705535516714),(1797,869297544769233062),(1798,112163139592379),(1799,1076430136104435772),(1800,7248248888),(1802,105565331324985),(1803,1040432681274646678),(1804,1153043564290695328),(1805,869297544701878422),(1806,869287647083937940),(1807,72846488553457668425375913),(1808,1148548761762881719),(1810,1148549312122437783),(1811,1148519072331587750),(1812,127558852665547),(1813,8781690628810659405990),(1814,109963377180729),(1817,1148544913002586278),(1818,8523364145386782736542),(1819,9408924972110560370878),(1820,633898146676441610717519790248),(1823,8523364145388058042551),(1824,38387453542908282603651134),(1826,1085494516742807721),(1827,918840439607877802),(1828,869298094726373530),(1829,1040437629076971670),(1830,1071983719337189542),(1831,968380035039019167),(1832,1071985917353828522),(1833,9408915964910835785879),(1836,1071984270166548643),(1837,1085498367852109997),(1838,140203705950367),(1839,58639986656818365231055010),(1840,127558852403371),(1841,1040453574143099033),(1842,1148547113099706558),(1843,62126769504309),(1844,7583834165),(1845,131407344656581),(1846,14094393464882962882654),(1849,60480052199462),(1850,1085489569947197593),(1851,13758865594),(1852,117659959255191),(1853,102815747006615),(1854,8892402629446632571036),(1855,1148544913472184495),(1856,28110846084789156983209988),(1857,1058472919582498986),(1859,62129789599804),(1861,7896062248093343768728),(1863,13422485556),(1864,129207382008015),(1866,1837510434241421378),(1873,1697892797807788061),(1874,102265185853589),(1875,873798943896707223),(1876,1612349146919657510),(1878,1711499815500349492),(1880,108207716346633456886612006),(1881,129758144225455),(1882,13208377722364716572713),(1883,1080966173673971770),(1887,139651399532631),(1888,206721072414872),(1889,1441187619047669777),(1890,195720250826793),(1892,71333560125763489681965218),(1895,139652339056713),(1897,1080990367292055616),(1898,1058441031329284259),(1899,14362542132),(1900,1080963974650716214),(1902,109964048392256),(1903,117661167517760),(1904,14765555733),(1905,1085489569477435545),(1907,139650191573049),(1908,4685981960860928294960),(1910,8781636581767243186374),(1911,1080992568865448047),(1912,1711496514147663964),(1915,8707849605472270762180),(1916,1148550412104114366),(1917,1085488469965807769),(1919,1603410122418716726),(1926,8892402629995650359471),(1927,8892393620047616549039),(1928,633898146565720605632010608815),(1929,14362935448),(1933,93096143367198535896678420),(1937,6369414459848786694579663816376346),(1938,495234050868901181444603543704),(1940,139650862661689),(1946,106663500800151),(1948,1657386792662163504),(1950,96717496956335008839499805),(1952,855784545655660693),(1953,140752253616223),(1955,927842140230459543),(1956,208920095703132),(1957,108205576227017358863777844),(1958,1040435979876753583),(1961,126458200129638),(1965,128655746244672),(1967,1058450378587398298),(1968,1711429987988938805),(1969,15385080012813586153514),(1973,8523323606392395554974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2312359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c1d28a25113d 0x16ac2dd8aa90e42 0x23444278a3703f2 0x262c4be8897120a) (w 0x1c2c14a89850b26 0x26142c987691312 0xd0c24941f9852a 0x1bdc5a689448ed3)) (q (w 0x1e2e299873b17ba 0x18540b385010761 0x1a1c357871d0e3e 0x25643ec89870f16) (w 0x29fc5028a370e82 0x1c2c4288857109e 0x225c48288d1185a 0x7e41ee85931316))) (q (q (w 0xa544c2896b0bea 0xc8465b841a83f3 0x67c51141f983f2 0x1f643c589870d5e) (w 0x1cec299885114fe 0x24144688c2d0e16 0x7e44ac85bf112e 0x140614a89850b26)) (q (w 0x288e0d3873b14c5 0x158406d8c251a91 0x28dc4f688f30b56 0x14044be8725109e) (w 0x262c0fc83010b7e 0x7e614a89850b26 0x14062df82d713ad 0x1c42213c735084d)))) (q (q (q (w 0x1f0c53385bf85da 0x2b862fa8a7f14a6 0x1d3e39c874f15a5 0x21444a2886d12fa) (w 0x26246e28ae116fa 0x2564280896b084e 0x14dc14a89850bea 0x7e44c0802d1306)) (q (w 0x25142a28bf48a03 0x106c19b81a71802 0x67c54545458642 0x261c34386af0e3a) (w 0x214453f87d90f16 0x234439d85450e16 0x14cc4c58897120a 0xa544c28501185a))) (q (q (w 0x166c3ab88148f17 0x203c52988010eaa 0x136442888590f52 0x1c2c44f84b30e9a) (w 0x28941998b6116a2 0x35b43a0878b12fa 0x24144688a371436 0x1b444c58981112e)) (q (w 0x26140fc8501185a 0x1cec2a241f9852a 0x213c385833312fa 0x2614616853303f2) (w 0x7e64ac8501052a 0x84428183df17ad 0x39cc53882f70066 0x1b446e585f51c06))))) (q (q (q (q (w 0x2a1c53f820711a2 0x215c5028a5b10a2 0x27f40f0882502ea 0x213c4f6896b184a) (w 0x184c31b83370e16 0x18da14ac1f9040e 0x12ce0fc82070c26 0xb7432b849b186d)) (q (w 0x16b46ae87c30d0e 0x14063d68537111a 0x59c40286af1e19 0x3345c08c6f08b6) (w 0x26043b4892f009a 0x327c76289870a02 0x2a1c44b890511a2 0x296c50280330a66))) (q (q (w 0x109c4c58cf110ae 0x213c51b82950602 0x198430980351306 0x372c3068431168e) (w 0x29fc25985f5040e 0x7e419b870b10a2 0x16cc054403392fa 0x33c401984d90153)) (q (w 0xc0425984271316 0x1c2c4278a37052a 0x184c01a8983066e 0x1ca44c0403383f2) (w 0x260c55189270d1a 0x18cc4c48613006a 0x28dc42b8a0503f2 0x371457040cd909e)))) (q (q (q (w 0x262c2c989810a6e 0xd44c18851019a 0x251431989890c26 0x30b2066c1f90066) (w 0x25f4193896b0e9e 0x2514319886d0e16 0x2562019c1f90066 0xcc4ac40cd819a)) (q (w 0xcdc4ac4033819a 0x261431889450e16 0x2142066c1f90066 0x18c431680cd199e) (w 0x11bc0fc8033130a 0x3362188ee08067 0x2a1c63581f985f6 0x1c2c382885114fe))) (q (q (w 0xa5619b81c716fa 0xbec1938cb71651 0x24bc1a385490192 0x1d7c4be87470196) (w 0x279c21887050bf6 0x3594308860b1996 0x234453f8a53150e 0xa544a28897120a)) (q (w 0xcc4bf89891b8a 0xc9c65b40cb92b2 0x1c2c4c083210836 0xcc4bf89590ad2) (w 0x33a428f8db28967 0x241446889c5075a 0x2104019897f112e 0x213c4f68a3710ae)))))) (q (q (q (q (q (w 0x214452989e71996 0x2fa26cc9590966 0x36c1cc87210aea 0x13644b58e4b1b56) (w 0x1f0c6918a8f1316 0x1d7c3ad897d18ca 0x70c17882ed05ea 0x28dc66589e70e22)) (q (w 0x21444278a530196 0x371414a89450966 0x225c48288d11312 0x16642cb859512b2) (w 0x31ac38281f88197 0x2d46b141f996fa 0x7e438682ff05ee 0x23444a28dcb1aca))) (q (q (w 0xcc4bf8959112e 0x21445438a7f0b2a 0x348c30541f98966 0x5bc17d870d0162) (w 0x38c6028980852b 0x31943e18d23015e 0x7c418582950386 0x321c4b58c2503ae)) (q (w 0x23440fc862f171e 0x213c4f68a8714fe 0x294c3ab875b0ebe 0x165c4ac84b310a2) (w 0x1aa44828599112e 0x2e3c4b542958196 0xa5419b8327128a 0x12cc42887d9130e)))) (q (q (q (w 0x256444b890511a2 0xef440240cb8196 0x25144b58bb1142e 0xc8419b841b064e) (w 0xefc402429592b2 0xe242a042f5877a 0x7e443d875b09b3 0x225c48289451b96)) (q (w 0x294c3ab8a8714fe 0x7e64ac84b310a2 0x1842280c2f51b55 0x53c3868c8f09ae) (w 0x33a44c4451f82de 0x1506103827f16ae 0x16346be81f11da9 0x32ac2e0827d097e))) (q (q (w 0x136c26a8541100a 0x1d5c42b88410992 0x27144ac885114a6 0x14046128a3712d6) (w 0x3a444be829503f2 0x12cc42789ed0b2a 0x2fa22a0c02d1316 0x7042a08c8f0712)) (q (w 0x14044b58c250a3e 0x29fc4be829503f2 0x3a445298757150e 0x214446887d9130e) (w 0x256448288970966 0xa562ca80cb1306 0x7e44c48b8f065d 0xf7419989e7008a))))) (q (q (q (q (w 0x23443ec8987052a 0x29ec4ac8897120a 0x262c259885114a6 0x32e0658983005a) (w 0x9f20fcc3a10089 0x12dc12482430b82 0x1db42168983015e 0x33c0eb80b70c56)) (q (w 0x372c61082fb0422 0x2a1c019897f128a 0x196442b8a5b0f5a 0x1aa433086570936) (w 0x1de4579898715e2 0x19bc15c877f0ebe 0x13cc3b187a915da 0x1d6c4688d330ece))) (q (q (w 0x1c3c33b87130712 0x294c3ab88970196 0xc9c4e2890510a2 0x28dc4f6895905ae) (w 0xac2121c4b3109e 0xd0c127427d8c5e 0x2c442b682cb125e 0x393c12480f8852b)) (q (w 0x10b417a8469063e 0x25ac14a862b0a1e 0x196432b827d0486 0x19841b989870d52) (w 0x1c4c5798af11e92 0x12cc4288a530e1e 0x90e065803312fe 0x2a3c4ac855d12f9)))) (q (q (q (w 0x32e06582431316 0x156422283991ae5 0x29142e280db0abe 0xb5c3e185371302) (w 0x32c4c285f512b2 0x2814428802d1306 0x90e42789ed10ae 0x299c4be874f1b95)) (q (w 0x25ac213898913ce 0x214453f8a530486 0x12cc065898512b2 0xe245f48b508487) (w 0x28ba124c2d7064e 0xb5c4e2427d8d42 0x71c0f34295864e 0x33a011c2fb0046))) (q (q (w 0x2a1c01180b70ada 0x1d7c3ca87790e82 0x9f463782951002 0x241444b8a530eae) (w 0x213c51b89ed11a2 0x215c5028a9912b2 0x21443e1803312fe 0x17d4121898b0966)) (q (w 0x2ca2011c0cb130a 0x25ac190841b0926 0x17d413e8c6f052a 0x294c3ab803312fe) (w 0x281442880cb130a 0x2344482889710ae 0x12cc4278a3713da 0x2de4ac82431316))))))) (q (q (q (q (q (q (w 0x1d1c0e384331455 0x8c16d82dd03ce 0x1d0453f8a99016e 0xa54400875f0f2a) (w 0x25fc2fa827d18de 0x261452987570066 0x215c50288510196 0x27b44688905112e)) (q (w 0x262c259884f146e 0x31e2011c9590486 0x1114225898113a6 0x31bc14a896b0046) (w 0x28dc44b890511a2 0x294c3ab884f13da 0x281413e895910a2 0x90c4c584b310ae))) (q (q (w 0x25fc06589850bea 0x170409640238066 0x196473e823f100a 0x11ac5a583d70d0e) (w 0x16644c1808b02da 0xe2445a87130b2a 0x28144c380230282 0x214442b8a530fb2)) (q (w 0x26141218c2d0966 0x241446889590196 0x302011c033112e 0x25644b58c25064e) (w 0x2aa43508d408067 0x32e1648df6816f 0x146a096cc5717c5 0x1ce4577416d833e)))) (q (q (q (w 0x3cd40c2801c847f 0x90c0c2801a8487 0x1cdc35888da830b 0xbd65f187308487) (w 0x5217dc6671275 0x26821ebc3bd077e 0xcdc6b444278cce 0x199c4d5444b82b2)) (q (w 0x247463789b888d3 0x1522235c6670cf2 0x15a423444939bb6 0x14062b484268967) (w 0x146e03a85a30de9 0x147e39d8ef710ee 0x16f443b84af0a35 0x12be39d852d1dda))) (q (q (w 0x146e33386791b31 0x10623284670081 0x158c2af80f30435 0x5416286f88437) (w 0x301407c45419712 0xf1471b40f99712 0x2e246b085408a8b 0xb2c6ed45418e76)) (q (w 0x15d62e2855e8abb 0x26e22c9c44b16a1 0x2fec36746f58cce 0x1cdc63447298df2) (w 0x31424386fa8ed3 0x545c482971afe 0x18b45d88e170316 0xbea243c1f71c02))))) (q (q (q (q (w 0x121c1a2878b8ad6 0x11a2243c8eb0cc2 0x3e2243c48711a6 0x117c58c8a2701f6) (w 0x201647580f98c5a 0x188a295c52b092d 0x227e475862d1712 0x3c40268b3111d5)) (q (w 0x3a9a44fc487113e 0x11643c580f115ca 0x23ac316889f08ba 0x11a23c5c80508d2) (w 0x201617d88050ad6 0x1654636489f884e 0x304c0ce83c90bd6 0xc6418d83d713b6))) (q (q (w 0x1e2c243844b0c5a 0x17aa46dc8eb0a66 0x112c0ce818f15ae 0x249e7ad8d690702) (w 0x249c5c483150029 0x14cc243862d0cc2 0x1ec44c3431591d6 0x1ec67ad83810cce)) (q (w 0x9cc3d8813506d9 0x5437d82cf04d2 0x2eac18f81ff0c42 0x236c1a18d69062a) (w 0x18b4330889f0a66 0x1e2c243815911d6 0xf243144269884e 0x310400a42cf8622)))) (q (q (q (w 0x2c64167831f03fe 0x34d418c42cf8c5a 0xf5c18a42cf859e 0x17ac0c480c68623) (w 0x4445608a010b2a 0x54299819d092e 0xc6418f834303fe 0x2c64243844b0622)) (q (w 0x23ac3c582cf0c5a 0x4462138269100a 0x23ac31685330d7d 0x2d3a088c4270222) (w 0x23ac21381110d66 0x2cca134c5690223 0x188418d831f0642 0x9a423480fb0d0e))) (q (q (w 0x23ac3588c0d1712 0x11a42e384a4859f 0xb3c4758b8904d2 0xc462b682fa859f) (w 0x4442b1831581ea 0x170c2e38014890f 0x136c6ec851a894b 0x1d547788a690e1a)) (q (w 0x21647518a53146e 0x3d6c3858851109e 0x1894475862f0896 0x7fc1e883c7181a) (w 0x38fc1cc82cf04fe 0x63c62842cf890e 0x121c23382cf002a 0xf4607d8a50859f)))))) (q (q (q (q (q (w 0xf4454f8315063d 0x44616784870222 0x446088826908d1 0x1402134c1c71879) (w 0x367a167c8eb0c5a 0x2b3c259431591d2 0x23ac35a862d084e 0x69c1a68292890f)) (q (w 0x3c3c29881091c1a 0x8c149c2c50e76 0x444611866111ce 0x3034385884f146e) (w 0x23ac317844b090e 0x2d441bf8022869b 0x16cc28d85990526 0x44433b86610b62))) (q (q (w 0x9fc475862f0896 0x121e1a68487181a 0x28b404c829307a9 0x11a41a685ab090e) (w 0x18bc0888661059e 0x190418a429391d6 0x271428d805306fe 0x27b4534821f05be)) (q (w 0x1c2c4278a7b146e 0xe641db83c3181a 0x19dc368827f0526 0x112c0888c230c26) (w 0x324a149c8eb0c5e 0x5dc2c0857f084a 0x1c341bf81b301c2 0xd741b08c2f0612)))) (q (q (q (w 0x213c3c287ad13da 0x48c04282df10a2 0xf6c0168a2d0e16 0xe64611867702ce) (w 0x21633c88af043e 0x13cc6cc837f1805 0xb41e28a2d002a 0xb3e33c83990cee)) (q (w 0x7741678d9f1819 0x23a448e8085185e 0x1b4410f82df0cce 0x1e140888c230c26) (w 0x213c4f68a3710a2 0x56422582930e16 0x2161cc88eb0c5e 0xb3e69982d71ad1))) (q (q (w 0x11a45168467095d 0x23ac3308ba90b66 0xc521a6c1111846 0x184c368891d059e) (w 0xd344f681111846 0x2e2400a83990e42 0x2141218c0d0772 0xa4c385884f146e)) (q (w 0x216475862f0896 0x14b4257850f0a3d 0x21633380848487 0x96c26384e10bd1) (w 0x16ac2d6846916e2 0xd36475852d145a 0x126c29b825b08d1 0x2d440a285810afe))))) (q (q (q (q (w 0x1c841d7851b0b32 0xbd4606834d0522 0x44461186770e76 0x213c51b88510f5a) (w 0x18bc22582930e16 0x1acc2798a2d010a 0x1bcc2f8425b91d6 0x16645a883730826)) (q (w 0x1cec0cf82cf0a36 0x16ac71b8c0d0b62 0x28dc0888c230cee 0x112c385884f13da) (w 0x28b404288eb0c5e 0xa4c12d801502ce 0x12ac4748c7e869b 0x15fc21284ff0c7e))) (q (q (w 0x16645a881450b02 0x31946e943d580a6 0x338416b814b0e1a 0x22bc33c875f1ad2) (w 0x1ec040856d0d3a 0xa4454183d50a36 0x308c30986770da2 0x21443d68a870222)) (q (w 0x109c385884f146e 0x23ac317844b0c5a 0x96c00a8167145a 0xbd212dc34d0526) (w 0x96c60686b10e6e 0x96e04288eb0526 0x4e4670837306d5 0x28dc473821f010a)))) (q (q (q (w 0x18bc225870b109e 0x30340888c2311d6 0x1fb21a6c25b005a 0x24741a6801509e6) (w 0xb3c30986d111d2 0x1c841d78a8313da 0xa4c385884f146e 0x3034475862f0896)) (q (w 0x444611825b005a 0x3c10f434d8cce 0x1b440b38315074e 0x303416780850c26) (w 0x28dc4f6825b005a 0x18bc225870b109e 0x16ac0888c2311d6 0x3e333891d069a))) (q (q (w 0x3c5c482430029 0x96c036834d0b56 0x3e47586610526 0x1b647586610a82) (w 0x942042c5cb0a89 0x3834095836d1cb2 0x367c1cc83a7043e 0x27b40428c0d059e)) (q (w 0x2474385884f146e 0xb2c333807511d2 0x1bdc37c844b0a62 0x1b44330873b1b16) (w 0x444611861311d6 0x1b40b38095001e 0x1b8c2988b9e8487 0x16ac2f8819f0e76)))))))) (q (q (q (q (q (q (q (w 0x28dc4f4871d043e 0x23ac39d8687109e 0x112c385425b833e 0x1ac4606825b0527) (w 0x308c036824311d6 0x171c6dc42438222 0x15a42b6846905f6 0xb343808533084e)) (q (w 0x3c330873b0486 0x280a007c8eb00da 0xc8c6b4406d8d62 0x308c562807f051e) (w 0x444110871f1eb6 0x29f46b4407f801e 0x1fc28d816b02ee 0x2aec534832b0cee))) (q (q (w 0x4441108f5b1846 0x1e428d407f801e 0x19dc534807f00ee 0x29d400781110442) (w 0x3c0888f5b1846 0x90e751872480ff 0x308c195822100fe 0x1fe0078f5b0222)) (q (w 0x1caa110c32b0485 0x1cd45cb824397c6 0x37c522846884b7 0x240c1f480db02d2) (w 0x294c4f68ef10e1a 0x1e1c3858851109e 0x19dc761826713ee 0x96c10f832b158a)))) (q (q (q (w 0x37e4758f5b0442 0x308c06f85a50fad 0x1fc60686b10222 0xe6c0078f5b11d6) (w 0x3034358825b043e 0x23ac0078f5b00fe 0x1da2007c1111846 0x18e437c407f8a5a)) (q (w 0x37e62b86b90a66 0x35a2088cddb1485 0x29ec3858169864e 0xf5c3908c2310e6) (w 0xb34531831d0732 0x23ac39d81a70b56 0x6210fcc0d0cc2 0xb1403a8015031a))) (q (q (w 0x18e402886f90596 0x1cec29885330a5a 0xb3e43b8dda8443 0x2a0c34382210be6) (w 0x16ac606821f0896 0x23ac007873b034e 0x298c06f421f8cc2 0x87c5f182c50786)) (q (w 0x23ac39d800f0cc2 0xdcc2c9421f834e 0x541e2816d14c6 0x44416581a71542) (w 0x290c73a852d0b2a 0x886475873b043e 0x1ca41b982a50825 0x112c31c8b510df2))))) (q (q (q (q (w 0xc5600788eb0cc2 0xdcc611816916a1 0xc54531826107ae 0xb2c2ca852d0442) (w 0x1f740888a431cea 0x23ac39d81a7043e 0x87e2b6842682d3 0x18cc10f42218a66)) (q (w 0xbec39d86610e02 0xc5647582cd02d2 0x2fba191c00f0de9 0xd0469e434d8b32) (w 0xbec1108314875f 0xc42110c8eb02d2 0x14cc6fb431582d2 0x109618a842687ab))) (q (q (w 0x11aa234cddb1a2d 0x2e341918da5158a 0xd437b446b801e 0x16cc38f8a2d0d0e) (w 0x11a2243c66102f2 0x23ac18a84270e76 0x166466883b0895f 0x121c0ef846b00a6)) (q (w 0x1c7c30b8b41145a 0x1c0434380351506 0x14cc25782cb10ee 0x369405b8315084e) (w 0x213c5298a05146e 0x112c385885110ae 0x1984606822102b2 0xf74191800f171a)))) (q (q (q (w 0xf520acc8eb0e76 0x5b2110c73b059a 0x1fc00a819f1a52 0x11a218acaa10e76) (w 0x214452983150596 0x14cc110844b0e16 0x564475873b0cc2 0x5660b482fb043e)) (q (w 0x5403a851511bd 0x376c2f98811034a 0x1a1c5d38877058a 0x5642d58c0d0e3a) (w 0x213c51b8169009a 0x14cc110844b0e16 0x1984475873b084a 0x5642128533025a))) (q (q (w 0x45a096c8eb0cc2 0x1f54389411781a6 0x3d6c1998d6882b3 0xe946ec4169825a) (w 0x18641478614843f 0x23ac39a885485f7 0xc4218ac4b30b8a 0x16e42dd823d18ba)) (q (w 0xe143898599145a 0x152c33b851b00a6 0x36944288a530966 0x2e3442b8a0504fa) (w 0x213c51b8da9001e 0x4b47ad8315181a 0x1146b4423d8646 0x8f403b807d074a)))))) (q (q (q (q (q (w 0x4b47ad8ac514f6 0x1c2a03ec315181a 0x1f603e823d82d2 0x2efa188c4570cf5) (w 0xe9428d876700b6 0xe04576869b008a 0x2b1433b88eb0da2 0x1d544288a5314f6)) (q (w 0x2dc6d28da910b2 0x28140078b8d0646 0x28dc0968f5b10ae 0x81c6b4823d109e) (w 0x39ac247416982d2 0x18542d584450b16 0xaa437d86871506 0x16640a48a2d07da))) (q (q (w 0x19841c287130b2a 0x4b47ad8323171a 0x215c502885114a6 0x14cc11e88590eaa) (w 0x112c03e842711d6 0x359a18ac00f02d2 0x5ac38f83eb0d0e 0xc5405b846b074a)) (q (w 0x2e3433081690896 0x4b47ad8323001e 0x28dc42b8a0510a2 0x8f442c8755109e) (w 0x1f421388eb0a66 0x2a46b8846a82d3 0x5a401a80b7145a 0x213c5298a05146e)))) (q (q (q (w 0x2e3411e885110ae 0x4b47ad8323001e 0x32c5f18468801f 0x19842998735172a) (w 0x109c319800f181a 0x1bf2065c8eb00fa 0x64c35c83ed0552 0x16542f485f317c6)) (q (w 0x1cd46b4838115da 0x109c47586610a66 0x112c0078c0d00fa 0x21643aa885114a6) (w 0x4b47ad80cb0526 0x32e204896e80fb 0x4b6395891b17c5 0x17142af8e191aed))) (q (q (w 0x8f6046895a82d3 0x24ac682856d12b9 0xa4e6f8896112be 0x1efc42c823d1281) (w 0xc8e5f18a58862b 0x3ce21eac56b12bd 0x1c42204c9670566 0x1cca212c3df00fa)) (q (w 0x3ce44b344278b8a 0x109421386870d62 0x10964b2839912b6 0x5418681d71655) (w 0x1aec7328a030732 0x1e6444e44279cfe 0x59c0368a030942 0x75c0ee8e33002a))))) (q (q (q (q (w 0xc3475182ad0e0a 0x109c4b284250612 0x294c47e888f1192 0x215c4208851105a) (w 0x171473f88590eaa 0x1b64ad856b12be 0x102634386b10811 0x280c00a84670ac9)) (q (w 0x102673f89410812 0x280c00a84670ac5 0x39fc20489650d76 0x102406d806c8813) (w 0x257c2e288571082 0xca418a823d0ad6 0x24ac14989571282 0x36c522406d92b6))) (q (q (w 0x257c03689591206 0xca449583150ad6 0x160a036c95712b6 0x1d0c0938597093e) (w 0x1d844ee878313ee 0xc3438382e303ba 0x16ac2b080db0612 0x2a45348ea3055a)) (q (w 0x2b2c69783e71576 0x15ac4af806d12d2 0x294c3d68a370eaa 0x8f4428884f10b2) (w 0x223c4648293062a 0x256c194894111fa 0x2d02036c92b12ae 0x302438285c51796)))) (q (q (q (w 0x784186830b0732 0x1a1c5ed861a83bb 0x8f61cc8c090e66 0xc1c3828bdb0c31) (w 0x77406d81e1047a 0x215c502884f13da 0x171455d896883bb 0x28dc4ad81dd0b56)) (q (w 0xca476083d5109e 0x258c4ab892b12b6 0x1bea036c94100da 0x2a0a0eece611bda) (w 0x31ca11ec6930b62 0x2732067c0cf000e 0x1a7c61a4293994e 0x241a156c0a90ece))) (q (q (w 0x246a186c7391912 0x104413982d11a76 0xf041a181a71966 0x190c2e1801484e7) (w 0xb4607a83d118ba 0x9da18ac63115cd 0xf5c00a8af503e6 0xf5616889ac8653)) (q (w 0x283475284810a91 0x29042ce83d10abe 0x35c2a443e78b76 0x283407e8cb10902) (w 0x29042ce8b4b1502 0x16742f583e70b76 0x1a2c4d943e78b76 0x2542ed4409936a))))))) (q (q (q (q (q (q (w 0xf1c00a44258132 0x1302213c3690792 0x112e32c865d0a26 0x1962235c19f173d) (w 0x12744ee41dd83ba 0x17e409289f30e8a 0x112e00f844a8903 0x121e7a68f470631)) (q (w 0xb962fd82e51659 0x3c8a24eca310db1 0x18bc01a437986f2 0x128619b8954893f) (w 0x52257cd310029 0xddc5a841098212 0x12ce1a28a7686ef 0x1082263c59916a1))) (q (q (w 0x15a4486441f883e 0x138633089168843 0x1a43578d1b0485 0x17d42bc87c28a03) (w 0x8d448a8b6906be 0x362c32c849f0c5e 0x15c02980550f0a 0x146e03d807900ee)) (q (w 0x24445d783d11201 0x2c22049c0930af2 0x29044888d7d0356 0x22c2e083e71012) (w 0x1f0c04989150b36 0x1aa40cf8b690bea 0x249428d86870d5e 0x88439d890d0a02)))) (q (q (q (w 0x14c02a878506a2 0x1e403b805710fe 0x23e42ca88bb00f6 0x1f43308a870fa2) (w 0x19bc490837b0e26 0x22e52982d9122e 0x24241998a6d07d9 0x28c050837b0116)) (q (w 0x24e5298cba8117 0x201a0d5c63d00f9 0xb641998afd1822 0xd7a1f3ca8706f6) (w 0x6bc65e435f93e6 0xd7a1f6c57918ca 0xd7e3c28c5b0c8a 0x25dc49d83c114c5))) (q (q (w 0xcdc193833901da 0xce40d3893a8a37 0x60a28dc7350a36 0x1cd416a82f50c1e) (w 0xf0c12142d58d56 0x37c1a38f128a3f 0xb5462b82c50a66 0x147c1868bc105ea)) (q (w 0x150206fc7350d56 0xfb4638862f010a 0x165c2cc81c90ebe 0x1f4438a8a1d12a2) (w 0x26cc47488af0a36 0xdec16c80df00fa 0x22c3c28a8714a6 0x147c3964085805a))))) (q (q (q (q (w 0x103c73b815a81bf 0x14dc46e83ec85ab 0x32941328c8f0ebe 0xb641998afd1452) (w 0x136c0458785150e 0x294c1bd8713122e 0x202a186c7351986 0x17b4567852d02fe)) (q (w 0x1714522839913d6 0x14dc2bc898f06ba 0x1e1416c830d1322 0x1c4c2ca8735005a) (w 0x264a186ca5306f6 0x1aac358899519b2 0x3acc3228994881f 0x146e33083991b36))) (q (q (w 0xd7e302866d06bd 0x1f0c5f1851b0e59 0x294c48b830d081e 0x146e16c87850e6a) (w 0x8d428d873d06b5 0x103c1af89950cb2 0x226c46a89910f86 0xb4045878505b2)) (q (w 0x245c26d86610e6a 0xc34529837b0e26 0xccc60887c286bf 0xdec48b8a8705b2) (w 0xc361af830d14a6 0x245a1afc18317c5 0x212207ca530356 0x245c330830d0356)))) (q (q (q (w 0x14342f7408594a6 0x1ce468d41ab82c6 0xdec52980851b22 0x294c0428d90861b) (w 0x1ce445c451b86f6 0x37c0348c3a8a3f 0xc3428d85418e72 0x1ce435d80de861b)) (q (w 0x1ce4150851e8a37 0x346c2a042a18b8a 0xccc6e3451f8e72 0xf9c4cb4541922e) (w 0x1d7c647809311da 0x245c26d8a1d04ca 0xdec3898ca50116 0x21418685411452))) (q (q (w 0x21654382d914a6 0x3602186c2571b35 0x245c3c282d907da 0xf9e529837b0e26) (w 0x1d8c3bd87a1019d 0x1e1416c87570e96 0x245c26d80270116 0x294c1bd8713029a)) (q (w 0x18f4543837b05fa 0xb64529891700fa 0x2a1c1bd8b870672 0xfb639d8cb2819f) (w 0x288c4964541859a 0xcdc076832712da 0x1bfc5fe86da8a8b 0x35fa2b2c52d17f6)))))) (q (q (q (q (q (w 0x67c1108015009e 0xb341eb841505aa 0x1bdc356807c85ab 0x1cec52989170cc2) (w 0x2fdc03e45818a5a 0x2da22c1c661006a 0x181c6d288c50c5e 0xeac6628c490752)) (q (w 0x323c42b8c95140a 0xb6419c8beb0e16 0x136c014808b150e 0x245c132837b0e26) (w 0x1d7a1d4c0cf14a6 0x24dc2c9c59907ce 0x9942c183a91182 0xdec48b871309b6))) (q (q (w 0x33c014808b14a6 0xf9a2c0c58109e6 0xea4647875f0102 0x2a1c16c833917d6) (w 0x1c4c26d80290116 0x294c48b826506f6 0x22c2c94081819e 0xdec38984db0052)) (q (w 0x33c529891704ca 0xea424f89368753 0x1f4404088c11252 0x2a1c3e84081950e) (w 0x142078f2287cf 0x1e1464783a90af2 0x1f0c13287630f42 0x1c4c48b84db0c0e)))) (q (q (q (w 0x33c0148a5306f6 0x3b2002c2d90116 0x1cec190892d05aa 0xb54652800485ab) (w 0xdec1a8871307ce 0x2042c08a8714a6 0xce45f58c8e8103 0xa40458a8705b2)) (q (w 0x1c4c26d80cf04ca 0xea4529891706f6 0x24c04088ed127a 0x14ec29c87488103) (w 0x181c79187c30f42 0xa43c28a53160a 0xf540d782d584ca 0x5340a38f1b197a))) (q (q (w 0x1e1454382d9191e 0x33c13280290116 0x245c1bd871309b6 0xd440428c4b14a6) (w 0x23b41d4809311da 0xc321eac0810126 0x2f4094808302e2 0x1e1416c8b051e46)) (q (w 0x1d8c3d0874b0f06 0x1c4c26d808b0052 0x294c48b826506f6 0xfb42a24083819e) (w 0xd740768399059a 0x140a38ca507ce 0xdec16c871307aa 0xf743c28a8714a6))))) (q (q (q (q (w 0x2a7c31240818102 0x6bc2bc80828253 0x33c3c28d9b1562 0xc36529837b0e26) (w 0xea4041800706c5 0xc341d5839f11aa 0x1d2c30387830f86 0xa4045878505b2)) (q (w 0x1c4c26d80cf04ca 0x294c040891706f6 0x315416a898e800f 0xe640d7893111aa) (w 0xc8419c89d10666 0x51c652835d197a 0x1e1454382d9000e 0x2043898917019e))) (q (q (w 0x24fa003ca5306f6 0x3ca477383990a82 0x51c652835d0672 0x294c1bd82d90e26) (w 0x1c4e18785150e 0x1522040c0850126 0x20400240838862 0x143e88954800b)) (q (w 0x165438085000e 0x1c3c1c286770ec5 0x165c3b140078e26 0x2e9a003c0070b32) (w 0x2060cf85e70d5e 0x76c54c850308a1 0x2b6415a40858c02 0xcdc3a9809e8117)))) (q (q (q (w 0x1b5c490409f91fa 0x28c05286870d52 0x51e2b6890c819f 0x52132c3810d35) (w 0x33f450f8aa102fe 0x24442998a450b8a 0x5fe2b6856b121a 0x1a3416acd0719bd)) (q (w 0x2f340f98ba4861b 0x3bc29780171802 0xd8e5de81a70096 0x208c4928a9716d1) (w 0x24c11f831503ae 0x1d448282c704ee 0x15c02980551c1a 0x23e403d807900ee))) (q (q (w 0x35c47e8363013e 0x27c47c804b0236 0x9de0d38c1b1242 0x29c16381ef1ad5) (w 0xd8e220843d00ea 0x2eb21d4c2c71ad5 0x14bc00b84990c62 0x7bc1d4807501de)) (q (w 0x305a1d4c363014e 0x34f40868af50876 0x24c48283b506d6 0x9dc33786d9107a) (w 0x28c0528c1b1242 0x69c08d80f111fa 0x27c47c804b177a 0xca429488ce821b))))))))) (q (q (q (q (q (q (q (q (w 0xd8c1d4810d1bb6 0xc9c06b890101e2 0x69c5de88fd0236 0x15a447a890d0096) (w 0x27c47c854b0ad6 0xce447e410d8642 0x23d40258b3684ef 0x244404f88f904ee)) (q (w 0xc9c47e4277821a 0x9de13b83639202 0x15b447a82d106c5 0x4344888277121a) (w 0x23f2086c09f11f2 0x43608689090666 0x16542778b670159 0xd8e3328d9884ef))) (q (q (w 0xea6385866f0939 0xf5608680a3014a 0x24141f3c0051581 0xfb647e810d076a) (w 0x14cc188884d0631 0x15ac48689110c66 0xd042a088f50ada 0x2482188c09f11f2)) (q (w 0xc461f6831107aa 0x434536826511f9 0xc4618882659212 0xc7a1f6c10d0e15) (w 0x2182207c3170966 0x23c03a443b868e 0x1a34519870a811f 0x1c945378ec2893b)))) (q (q (q (w 0xc36086830c893f 0x127a259c34718f5 0x127e1888901021a 0x1a1c5ee44ef9212) (w 0x44416384ea8a07 0x2ef45a2818d0316 0x13ae0258347034e 0xfb4428800511f9)) (q (w 0x12ce16684b28a83 0x24943878cf70e39 0x14cc0bf86870cc2 0x28dc39d8bdd0442) (w 0x23d4428884f14a6 0x1c2c04f88f90966 0xeec69f417f821a 0x1b5c343868d124a))) (q (q (w 0x248438588571082 0x2942a0890502fe 0x24820bfc10d0146 0x1adc19145418752) (w 0x96e39a825b172e 0x17ba0bfc17f04c9 0x540cf816d18ee 0x2f7411082cd0d6e)) (q (w 0x18cc2998b9517c6 0x1ac45ca824284cb 0x90e29986310e6a 0x15ac47a819d0be5) (w 0x38ac13a891115ba 0x18c464386ff0dee 0x23e40bf89190a66 0x1dc47614323813e))))) (q (q (q (q (w 0xc44480810d0742 0x17c42e389108af3 0x12cc0cf88f50ad6 0xc8c34385791212) (w 0x246412189250a66 0xc8e04f88f902fe 0x24242bc86870c49 0x90c49283230e76)) (q (w 0x23e40bf89190c62 0x2e243124243813e 0x5fc48c86310486 0x1892121c09f11f2) (w 0x23e40bf89190c62 0x43416a417f813e 0x24840bf868705ab 0x90e210817f8486))) (q (q (w 0x28c05083a107d5 0xc8e1888901021a 0x1086492825b1209 0x288c48483a10736) (w 0x15e61cc809f11f2 0x1a1c4fa83631a11 0x1714522873301e6 0x29402a83a1124a)) (q (w 0x1e403b805700a6 0x24841cc810d00f6 0xd8e18889010af2 0x24920b4c73902d1) (w 0x24240d38169093a 0x2942bc892106c6 0xc44480810d0146 0x15c5b482431222)))) (q (q (q (w 0x1e402a807b00a6 0x24342b688f500ee 0x169c505436382fe 0x30940028a48893b) (w 0x1274706890511fa 0xc3449082cd049e 0xc44480810d124a 0x27c47c8347034e)) (q (w 0x15e62968014861b 0x5a433a8aa101e6 0x69c18685c5148a 0x15c5b482431222) (w 0x1e402a807b00a6 0x24342b688f500ee 0xd8c277836302fe 0x15845278924861b))) (q (q (w 0x156447e4363948a 0x1ef451b836301b6 0x2841f587d70fa6 0xc44480810d0146) (w 0x171473f8e628143 0xe841cd8925120a 0x244418889010142 0x23d2050c30d0486)) (q (w 0x243448480a10ada 0x5fc0a340a182fe 0x36540e08164828f 0x33c16a8d991242) (w 0x15c02980550d0e 0xc3403d807900ee 0x2840a388f5068e 0x214453f809f11f2)))))) (q (q (q (q (q (w 0xc3431288571082 0x18bc2a040a187da 0x28c052830d0142 0x286086809f11f2) (w 0x294c51b8af70e21 0x15e2051c851109e 0x1cec0d286ff173e 0x2840fa8e5b00ea)) (q (w 0x18bc16680d50d52 0x295a052c09f11f2 0x30bc49283990e6e 0x43405289051246) (w 0x2840eb83111202 0x33e12d8924814b 0x24245cd83230841 0x75c1888901014a))) (q (q (w 0x1d5442789ed0142 0x2484086870b10b2 0xe641b440a587aa 0x1a6c24f890506e6) (w 0x213c4f689011736 0xffc38588590eaa 0x2840eb80a50622 0x36c41024147821a)) (q (w 0x39cc343831113f6 0x2840eb80a516d2 0x1e403d8053021a 0x5fe02a805700ee) (w 0xe6418382d711f9 0x27b4480817f0487 0x75c188870b109e 0x3be20bfc10d0142)))) (q (q (q (w 0x248c61789250732 0x51c484817f120a 0x2945b48e730d0e 0x2840eb83111202) (w 0x14c385884f13da 0x15c03b807900f6 0xf54490810d00aa 0x14dc5228910814b)) (q (w 0x1f0c4928ac901b6 0x241416f89230616 0x75c1888901021a 0x14c6cc85f70142) (w 0x15c03b807900f6 0x294067814780aa 0x213c4f683d51242 0x33e086870b10a2))) (q (q (w 0x104c37f819f0af1 0x7d4166817f8e76 0x27c47c862f0142 0x245216acb0506e6) (w 0x16ac24d8573138e 0x2e2438e8a111882 0x2bcc16a86870d66 0x51c51b882d14a6)) (q (w 0x213c4f683d51242 0x1d54191890910a2 0x24640f881f510b2 0x2946cc80cf161a) (w 0x14c3858857140a 0x15c03b807900f6 0x23e40eb810d00aa 0x240412180a1013e))))) (q (q (q (q (w 0x1c2c42789ed0622 0x14e05081d7021a 0x37fa02ac5d91cc5 0x1014118823303e2) (w 0x66c075883480af 0x4ac25a807480ef 0x1e61268245026a 0x1a5c69c84231c81)) (q (w 0x2b6c14b8a5680f7 0xb1c11f409f8c5a 0x1ce41a384eb0222 0x18dc43688d5034e) (w 0x39d463140a18c26 0x23c405085330c66 0x215c2ad85ab0b5a 0x2a644148a050ee6))) (q (q (w 0x15a42b588d91182 0xd447085371192 0x184c01d8039007a 0x11c447840a18a96) (w 0xccc46440a5805a 0x16ac4608e7511aa 0x281443a871d0ad6 0x23642998a9b14e2)) (q (w 0x23c401d803d0ad2 0x33e05288ed005a 0x12c4648c471189 0x281442b856b1182) (w 0xf42998d0d1532 0x2842a586130076 0x23a474880a511da 0xb447880cf0d2e)))) (q (q (q (w 0x2962b488d90b3a 0x33e01d803d1531 0x1aac29987350ded 0x1984337807d11da) (w 0x1f0c17488c8821b 0x434529870b0e22 0x156c2d688f10bea 0x20a4502877310ae)) (q (w 0x15a446c80cf1046 0x14dc0508039007a 0x29c201cc0a511c2 0x28601d803d0666) (w 0xee01d803d14e1 0x23440028823019d 0xc9c46088cd1aaa 0x235401d83210672))) (q (q (w 0xe601c88dd0142 0x232201dc56d1181 0x117c10d40398072 0x17144f1403d8c62) (w 0xe446988e48143 0x18c40fb8626814b 0x2372067c03911ca 0x331c243410d8ad6)) (q (w 0x117408688c1068a 0x7dc31880a5019e 0x2372052c03911ca 0x43607a80cf8ad2) (w 0xee05288d90076 0x296052856d11b1 0x29446083451c2d 0xee01c88e50076))))))) (q (q (q (q (q (q (w 0x215c52d80371191 0x231419d80378e16 0xdc462403b8076 0xcac3dc8aa6806f) (w 0xee464803b119a 0x2302052caa10029 0xc9c19c88cd05a2 0x2a9a095c03b11aa)) (q (w 0x144f688d1005e 0x51e3858851109e 0x4ae19b812b1189 0x27b4553810d1c35) (w 0x331438588d1109e 0x43601d88d5066e 0x235401c814711c9 0x4ac06741478076))) (q (q (w 0x43446040cf828e 0x232406788c50ada 0x214c2f840cf91b2 0xdc0a388c8821b) (w 0xdc09588c8806f 0x7dc6638f408257 0x2314466863117ea 0x69c4648337064e)) (q (w 0x4ac46e856b1182 0xec46a803911ca 0xde01b8321019e 0x1ce40d3835f0fb9) (w 0xd840a28c908073 0x964323403b86b6 0x1e843e18baf06c2 0x39c04380bb0172)))) (q (q (q (w 0x313469989c50a0a 0xb7c4f488e7074e 0x2e602980370f0a 0x29639b85d70149) (w 0x123a05dc7370305 0x24417a40cf8c66 0xdda048c6ab1b1e 0x14642ed412b8372)) (q (w 0x51e02989e0828b 0x27da0c1c0530eb5 0x14c3af41b980a6 0x18602980608487) (w 0x1d2a126c0530ec5 0x14c04342d580a6 0x14c3a64087806e 0xdc3b3430d806e))) (q (q (w 0x14c3b5431180a6 0x14c4ee4323806e 0xdc39f435b806e 0xd8601b874686bf) (w 0x1d22006c0370019 0x14c0734363806e 0x14c64740e7806e 0x14c01b8c4886ef)) (q (w 0xdc0298ca08737 0xfb601b874487ab 0x26a1ffc05313bd 0xdc632409b806e) (w 0xdc0298c368843 0xdc0298dd2891f 0x12d60298e06893f 0x13be02980371999))))) (q (q (q (q (w 0x412282c0371a45 0x27ca082c053006e 0x367a28cc03700a6 0x16e22a0c053006e) (w 0x1f2a2bcc053006e 0x14c3ae458180a6 0x164e01b8b088b07 0x102a072c05301c9)) (q (w 0xdc3ec440b80a6 0xdc02245a580a6 0x14c41c404580a6 0x14c0a545b9806e) (w 0x976029825c8297 0x118e01b805308c5 0x179e029803718dd 0xec601b80530761))) (q (q (w 0x10d602980370869 0xab601b80530559 0xc601b80530061 0x7e2300c0531d01) (w 0x12020fcc03700a6 0x1a01bc03700a6 0xc440c1400780a6 0x257c29b896080a7)) (q (w 0x14362868ade8903 0x1c3a302cf631079 0xc9c4bb460780fa 0x53c1bb461792ca) (w 0x1862312c2630c33 0x119c6bb462789ae 0x245c4bf46298abe 0x2b6436a463792ba)))) (q (q (q (w 0x1b541408b0c8c7f 0x19063468841140a 0x2b6414486051e71 0x1a34320887519b6) (w 0x1ec22846058bfa 0xc440bc85b71a72 0x174a03dc5fd0fca 0x9641f1820b08ee)) (q (w 0x1c4470486d50da6 0x294c4168841161a 0x21d426784fb1676 0x28ec720887310e2) (w 0x1a3438f8abf1a72 0x38221f1c6050bfa 0x20b415a871104b2 0xe94438820b14a6))) (q (q (w 0x1c7454187511dd2 0x1fe403d83110f56 0xf8c302868d0fea 0x1b4c267804880f7) (w 0x20b4420870f0516 0x1146438887514a6 0x15cc0dc80030951 0x1c3c0a78259099e)) (q (w 0x82c0f340038e22 0x1c2c36a83030366 0x2cec53d8841161a 0x3824001886510ce) (w 0x1fcc1ad868d0516 0x5e41918795061a 0x1b4a001c60507c6 0x219c41e870f161e)))))) (q (q (q (q (q (w 0x2c740018831105a 0x1ee346807b08a2 0x20b430a84fb0515 0x1c7443988711676) (w 0x6ce2fe868d107e 0x21d459d884100d5 0x20f4035420b90e6 0xc417882d1676)) (q (w 0x1a3403d820b163a 0x25a2001c1b30bfa 0xc4c063406b8ca6 0x15840b088be80f7) (w 0xf2c7458a90818f 0x6ce1c9818282c3 0x44a105c18f1bbd 0x79a089c19d01d6))) (q (q (w 0x160a145c3230f2a 0x1a4c1ad430397b2 0xf8e30c870e8627 0xb2c122844b1d91) (w 0x11ac00a444b80e6 0x11465d3852d0a62 0x3b12155c6950555 0x38e2235c87d147a)) (q (w 0x11de31686b1013e 0x126227dc34517e9 0x8c2292c4410a4a 0x45a138c22f04e2) (w 0x10f413881ef1d4e 0xd14292807515f2 0x3c44ea41178096 0x15ce1c08a5e8a4b)))) (q (q (q (w 0x1f0a2e9c1c7147d 0x14aa302c2430842 0x9343d4452b88ba 0x1c2c50486108c83) (w 0x6861a381a08c87 0x3a522e9c3370ba5 0xb6c16e860d001a 0x15ac49d400d8e0a)) (q (w 0x19161538bf11356 0x3920d0c0d70341 0x214442785ff13da 0x17fe2cb818281cb) (w 0x1832323c1550309 0x7bc24246538872 0x2a4148835a8cbb 0x19ee09a836a8cdb))) (q (q (w 0x49a34bc37f0735 0x4620a1c0b30286 0x2b1a08cc19d01e2 0x2c4184469b8496) (w 0xd9e71483668d3f 0x1ab60548cf10621 0x214449181d90171 0x2e642789ed146e)) (q (w 0x52359c2cd04c1 0x5235ac1170216 0x17c4165819f00fe 0x14cc62b8be308d2) (w 0x1b5e04387a880ff 0x541f78c770ed1 0x267a1f7c3c3078a 0x1adc06f46db8ada))))) (q (q (q (q (w 0xf0c1e280150e6a 0x20ec3ba82fe878b 0x29fc0e385950702 0xcc43858851150e) (w 0x24c27789608663 0xe1479e409390a2 0x1b8e2e28e208d6f 0x78438589ef1b5d)) (q (w 0x2e5c530433b8676 0xbec14545d78bae 0x44a379c5f51532 0x4dc0f8801501a6) (w 0x137a37ac04b045a 0xccc4b044df831a 0x132c42887018e16 0x1f44f24729805a))) (q (q (w 0x1cfe3d182b68e7b 0xda23a1c33307cd 0xb8418347458c8e 0xe044b047478ffe) (w 0x1d2e3928be70e93 0x175a3a6c8570e01 0x93a3a9c9b70e6a 0x36ac4d8475b859a)) (q (w 0xe6451189b50d1a 0x2f8c4db871d0e42 0x9c403a475d8b56 0x12c31881a101de) (w 0x15a44ce475f834e 0x269c0fb875f0ec3 0x8fc4db476385a2 0x26d403a8471058e)))) (q (q (q (w 0x267477181a101de 0x69c3b189b10ad2 0x328a3b1c2d1134e 0x1d8c3ae84250e72) (w 0x1d7616881a710e2 0x1d8e30582f10e21 0x294c53f85f50cde 0x2ec44d88a23136a)) (q (w 0x1d740028983076a 0xcdc4a68339126e 0x264419389730642 0x66c292475d8666) (w 0x149631986b48337 0x179a3aec75d12c1 0x26723b3c5f5016e 0x2e641bb47698ada))) (q (q (w 0x1b1400a476b84c6 0x1ce406f825300d2 0x37e0d288b480d3 0x1894582425388a2) (w 0x26cc3038d951732 0x21445298a7f114e 0x6e23b8c75d0e16 0x15a44d347738cee)) (q (w 0x2c143128d948eeb 0x294c45389b30c0e 0x1c2c4288a7f1616 0x17c2312c5f70eba) (w 0x311a1fbc3f707f2 0x2f8c4db89611472 0xb344a683f70b56 0x1c821fbc2970732)))))))) (q (q (q (q (q (w 0x135402943f99516 0xa5416b82491a66 0x25cc4db8b651996 0x1b641da83bb09f2) (w 0x28dc4f6884b0daa 0x213c5298a871082 0x19bc385885110ae 0x258445383f7136a)) (q (w 0xea44da40538552 0x33144c143a98552 0x14b44a680150772 0xa5c4b083a9059a) (w 0x2212029c0530a3a 0x5f21d4c3c317c6 0x235c018417d876e 0x27142ac8bed034e))) (q (q (w 0x16ac4b985ef05ae 0x212c38f8721076a 0x213c5298a3713da 0x2d4c385859510a2) (w 0xe644b08ba70cc2 0x14e1d489b700a6 0xc446b81a707f1 0x25cc16b89c50ab2)) (q (w 0x260c38f83b50d2a 0x213c0498a3713da 0xee61cc8961114e 0x38c2ab83ed0f85) (w 0x27142ac835b0062 0xed434a897305ae 0x260c38f872114d2 0x213c0498a3713da)))) (q (q (q (w 0x1cec4da870b10a2 0x26dc1cc8961114e 0xee438540e38752 0xea44db8053136a) (w 0x149c454405381c6 0x1c7c0be84090a0e 0x213c0498a371306 0xe6445386d10e16)) (q (w 0x38e02983a9136e 0xa5469985690061 0x2e4400287bb10e2 0x5f44ce89731306) (w 0x26d4296853307ae 0xea44db805301c6 0x14e3ae839912c2 0x26da071c75d0e15))) (q (q (w 0x12a21d4c0531a7e 0x180c26784fd0366 0x34220d9c64b0c9a 0x2fe404dc1b90136) (w 0x2c741c481b30512 0x332c5f28b3519b6 0x294c4168841146e 0x10244288857109e)) (q (w 0x26cc33283a901c6 0x1d743688961114e 0x2fe431f809a8367 0x1d74453871d0e3e) (w 0xa2645386188137 0xea6017887b1299 0x21c3d4887b1981 0x13541d48973052a))))) (q (q (q (w 0x1a4c34a89b10512 0x1c44387809b0d1a 0x294c53f896107ba 0x12c425d808e8513) (w 0x92c1228079002a 0x260c337828880f3 0x24c4208a3713da 0x38c4288857109e)) (q (w 0x147c0d9408f914e 0x6ce1c48a888127 0x294c0d98ccb011d 0x24c4db80e310a2) (w 0x33bc5a8408f92c2 0x1d7439d86fd0806 0x24e1b9808f136a 0x863ae802112c1))) (q (q (w 0x288c5ee8769126d 0x26d40298021129a 0xdcc0498661011e 0x1442880e28043) (w 0x842988e0d1306 0x8604789b512c2 0x2e9a049cc4712c1 0x1cec162833501be)) (w 0x21dc376807481bf 0x6940cf88b5002a 0x23c4da85330e76 0x367))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,572019282331656295),(2,27984879669),(3,14943574117595279097860),(6,881436280218391847012558733316),(7,15704514669),(8,140202162528439),(9,7932973756138441334953),(10,13825851550),(11,112713432350856),(12,86321931665544),(13,981874339568910491),(14,981891931754954907),(16,1071976571035164762),(17,1523770),(18,145140366901257),(22,2089179),(23,1040437629345521833),(24,115457101651563058035015710),(25,837769590276046868),(26,15638249691),(27,16451042332821105475138180444626051076),(28,9408924955615939723417),(29,777511577262194832877031866391),(30,1040449724912836761),(31,1085478024403820680),(32,72846340961481333786484887),(33,9372031486162768306302),(34,15495837014806988496900),(36,1513254010252525640),(38,11275534473),(39,13423018121),(40,13423149193),(41,1071976571035181146),(42,1148544913002315929),(43,636371306413488170488376402056),(48,1842014031989407748),(49,71637525696214962529476771),(50,69826370871351),(51,126457461932231),(52,17114652865),(53,14094456492185048825908),(54,864791195288797236),(58,13691617436),(59,60755680641623363023003801),(60,8670884048183659610267),(61,58639728370867339409965204),(62,1917037),(63,9445881516151260389569),(64,72846488553451620104798369),(65,14765162565),(66,886463599383047497444481114147),(67,222656339492894),(68,8560118009301235474568),(69,945878073062303178507988336680),(70,25233465385),(71,1071976571034542170),(72,1153061708514549943),(73,206722816491561),(77,520012605564879842824445788540223254528028),(78,96717496956336108619628573),(79,77380661380308376802107567),(80,140203236450505),(81,933484167994867997496878940268),(82,9408924967162288283806),(83,106663500767381),(84,1720444882751332383),(85,11216124833512066236456),(86,572017631990104124),(87,13020446739),(91,14094924830806597451855),(92,933445176189055215596311224344),(93,9408924951217289158816),(95,126033542186047456325828627),(96,270246767524986900),(97,72846562137745039782396073),(98,8781690621113876734121),(99,72543740499633660528623765),(101,126037896212163589038473275),(102,14764515349),(103,8892267502764704694441),(104,1243022086335823893),(105,106663500783765),(106,8892389116999288594608),(108,117660227125299),(110,104576178997238185388007450),(111,596759038692726932418745295023),(113,25234718810),(114,62641958614884720797132731964388163588),(115,421968579764885573702909716409178833223698),(116,10256777044239291973655),(117,873787398823288983),(118,11274756136),(119,122059549647008),(123,968380583385489559),(124,1085494518219350199),(126,100065961246871),(127,963859941059395735),(128,963870386755453079),(130,126941896825298849968332804),(132,633887567320965733768578203806),(133,72846340826355751168843929),(134,77378927170169024342655135),(135,12215058489),(136,1153043563350950041),(137,7158066371160383324296),(139,70125335395019149645414553),(140,828762947421675656),(142,1148518522038804630),(148,71939646596770361905701022),(149,819747497332711483),(150,140754603065527),(151,140203772371034),(152,574464933835221558874237878436),(154,873801142920011931),(155,574474001110883039772300050585),(157,986394983572717723),(158,77077581330124838779936937),(159,140202162479287),(161,1270046982769172501),(162,9372022472365571752094),(163,255039224581488759049782706180),(165,6247170341737602923058332694675460),(169,1148518522038853782),(171,1067474620675244219),(172,3394493677627224031264),(173,77379997130867645116514480),(176,77076917053675704140742808),(178,72846303896839356083912868),(180,9408920459713363583136),(181,210015244001311),(182,9445881489759759892639),(183,32989040255012),(189,130869688240410236721250326),(190,113262651236539),(191,596759038581978912332809896110),(193,1747438439814627332),(194,119857237680279),(195,1860045475479511093),(202,1297054836638056472),(204,131407411994782),(205,7416460412975978897561),(208,905329639316234393),(212,14499375053308271304738),(213,77380070998916429761478813),(217,589330491135429116093013434458),(220,1769956437951479812),(223,131953610063929),(229,10773132750418941878306),(231,117660629672000),(232,11275640994),(233,11544076450),(234,11544101029),(238,4888650045274046785122025443164328),(242,1612347497383387183),(243,10846928735012546469922),(244,10847144907794660253730),(245,10847144912193109418018),(246,126456320278589),(252,15495837014806518734852),(253,71032915225967506482290846),(256,819750800968704162),(257,1153061708514205879),(258,1035927981531652258),(261,122608902725799),(265,6166585413865649138679527527186440),(266,10920972421984172711944),(268,25501999164),(269,1044962121572991129),(270,117659958689849),(271,115464222261397151128420383),(272,1085497266058829993),(273,1080981566836760662),(274,1564724),(275,1085495618200895648),(286,572019281190576184),(287,9408708773487305949344),(289,1783467236833591300),(292,169328482099229),(294,1823999633479925764),(295,8892199941622528868505),(297,5192893617573520287905621323661473),(299,1342130966160039973),(301,17114734779),(302,7464808181607999058473310184767492),(304,9445602263833278488729),(306,9445881516148911513769),(307,11806407135271785529389),(308,115463336817676664797782057),(309,130857655943341),(312,8560118007651766681736),(313,77380661375783884775817369),(315,5192893612434589484400611940614204),(318,13208440770560141156425),(323,126456722931769),(325,23576045938032805247467550),(328,210015244501039),(329,864795594610376853),(330,14094708658021262073887),(332,8633932013241286017178),(336,140203504885953),(339,131955757875312),(341,4685981960857706684457),(342,117582129842010983993188398),(344,8892402629997260972201),(346,11215908654132681343016),(347,11216124826914795126824),(348,11216124835161333678124),(349,11216124835161333661736),(350,58337681401428164442693792),(351,8707732500335073534116),(359,77380144857966263704092865),(360,968380035039043737),(361,1080969476504428716),(362,1805985234970443780),(370,227054654545955),(371,122103647846613067556470802),(378,1153061708312854702),(381,1612345298024710191),(385,421962763946136531938058883914973818617860),(386,1022646675111050293410137563159),(390,224855362748446),(392,213860246470686),(393,14462819373070820950046),(394,69822882502625414641688712),(398,9445818463006825767088),(401,217708537167902),(402,115460939173380065542201471),(404,4178654278824748253938819565600904),(407,1144019870952112191),(408,51131653201961),(410,77380144655277889911382176),(413,3800322047248498499606),(415,1747456585045327900),(420,105565331456057),(421,574473699359187614264108327065),(422,208913316618269),(426,13825990708),(429,215509513912350),(431,1751936541212688388),(432,1787965338231652356),(433,1823994135250616324),(434,1603410121479520324),(435,8560329699376523444423),(439,139651399532569),(442,13208440770560141221967),(443,3431499763460834820100),(444,52178243255080958149180773441946755098),(456,596759038582046463027678879880),(457,3187019),(461,314460346836157933512206548996),(470,1720444884227645487),(471,869297544702058665),(472,23576414949485369715179550),(482,140203907358911),(487,140201558532283),(488,14429905055),(490,1765480878152605755),(491,113262651236535),(492,932350688801276086),(497,114851937765475444859437060),(499,3959881781),(502,216060678782980),(503,77077913326486017703141565),(505,38387453497865138430500917),(506,9445818463005819003055),(509,83567246254104),(511,255041944849009797557095907332),(515,999920077515530429),(517,188182603630526434778720468996),(519,7896062248093545185435),(525,102264782405689),(526,178125917454405),(527,229252805451826),(528,1787979085415464964),(530,1144036915530088623),(531,927844889882189994),(533,119860593516741),(538,973128469260990032959909281796),(540,1459208065542299714),(541,9445602264933595422873),(545,112163609419970),(549,4888645093211030823734736051347624),(552,633898146676459616869356535982),(553,56831109137904124992277285376623132694),(561,2576101250941131395784070798860322),(564,1153054010657808556),(565,481917599480193065),(566,1035945575865442467),(568,8523751527),(569,13208440772759499907141),(571,633902378027486222762865328296),(576,119861129404468),(577,126458199736422),(578,1058448727910678691),(579,8523323608043005337753),(582,999917328602087577),(583,57491017589530227767376192838092308498),(585,13154746516),(590,132504910045344),(591,68623971425746554798507030023783464990),(592,1144006672785023029),(594,14967038126),(599,8707921675710759395486),(601,8892235973167320187033),(602,269893900516243570783747801092),(611,50031806054429),(613,229255758225467),(614,139650460008499),(616,486442641329258546),(617,229253677752355),(620,11363613214960311894045),(623,120960239001751),(624,208923114561589),(625,8781708644858772078762),(626,8633648244128194723892),(629,77379148567129455058034841),(631,13909417050858192330756),(635,12212032834112997130280),(637,7416415369282519769236),(640,1153061708514549953),(641,1085478024068276335),(642,213861655527428),(645,4868256207162478308274349630881952),(646,1076487868183552136),(652,225328059175747842285173432324),(653,140203505017025),(655,17114685633),(657,1071985917487825005),(658,72845197047150690161623193),(661,8892375605649040023688),(666,1080978823360118984),(672,945824577541351404649922805790),(674,8892186427517057835061),(675,513164586893548148632209158878677728428036),(684,1396149973036736534),(686,132505983787185),(690,77380144830928720873521312),(691,14430101705),(695,1080956278068961333),(697,114861088332314675914383396),(698,17114521798),(700,3505286745255513014302),(704,188186231035255650212670308356),(705,188186230592479744849797677060),(707,1044962121573056710),(708,93090719474970923953889309),(713,1751948089373245444),(721,14832853164),(722,229255355473924),(730,1720444884227907663),(732,4650206287982931116500403031261280622067548164),(735,1711427235585876005),(743,1711499815500087348),(745,29140413915156),(746,7708226807412688053135834408624132),(747,1153061708514386107),(748,140202699579566),(752,860288694569083016),(753,127558852731075),(754,990910129481719967),(755,69293758047160790136698516317545922564),(767,14315092285994689593348),(768,3431499766209613889540),(770,8458007468476313027856074497294340),(771,25503285340),(775,8892389112048935887009),(779,128655075131449),(780,3431499763461975801860),(783,1148547112495407279),(786,1053962166753509449),(787,3431499759613685104644),(788,77380107932945221909282976),(795,1711477822046699592),(800,1373639670742876164),(801,59378191761444),(802,8855491115351334748216),(803,119859452272791),(808,11585325479042191155250),(809,107606351877256310094839844),(810,999920077515235481),(814,8670811988390464225443),(821,1040442578087477443),(822,118488824206714809048744001),(824,1058448729051619482),(826,1148539964730384537),(829,7158192487895150117023),(831,16108069098),(832,1071985916682657962),(836,1144042955796766823),(839,13578415989046484197455),(840,1914091971288031279),(843,314460346836157934612724940804),(844,13355929156956256428111),(845,1058448728514576447),(847,93694038668630720082255891),(854,117582129842008784969932846),(855,132507192090782),(857,9445818439364976648345),(858,596757224049506310275896410265),(859,11806335077677344882717),(863,1044962121103253699),(869,64685132263725575039074459),(870,105563922063512),(875,167680758104094),(877,126457259802649),(879,50581897437239),(880,77380661380294631497326750),(881,1148548761293119671),(882,131953878499389),(883,128655343566909),(884,140201558548671),(885,71939794188738999694713002),(887,1860040527677186101),(888,13208364211565834461225),(889,886396200846194710691126198302),(890,4706091018612433559108895506727065),(896,206722816491585),(900,231453774987314),(907,14362935348),(913,129758144315567),(914,25233465399),(916,1148480033426776123),(919,1720444884227727407),(926,208922913284149),(927,14315177831297999798312),(928,1720571878760570927),(929,4362559541),(930,8043636202882311872663),(931,107605835413450544845873187),(932,119852807757885),(933,981846847214067767),(934,233111095558209),(935,140200686051497),(936,572015983461122086),(937,8892312546456821022810),(938,3547457),(939,25501802541),(941,8892199941622528811161),(942,14630469689),(943,571995400949294712448326353049),(944,119860189937751),(945,14021128836866808160309),(946,129660319644891343849947155),(947,8458710699116307389715012967956484),(949,881442930085271069356984598532),(950,7018411948854286449054533474811925),(951,1148521271623344298),(952,128657490985050),(953,1769974579893338116),(954,119861129461833),(955,3383643),(956,3252501),(958,3252503),(959,3186971),(960,3219739),(962,3416379),(966,864793395250831414),(968,3186983),(970,3252519),(972,131957099700276),(973,3186987),(974,3219755),(979,3763424048353619796005),(982,3416411),(985,3449141),(987,3547445),(990,3449143),(992,3383611),(993,229254751731762),(995,3187007),(996,3219773),(998,3219787),(999,495455339551440964),(1000,169328750534697),(1005,3219805),(1007,3219781),(1008,3252549),(1010,3187015),(1011,1080992568865316916),(1012,3252551),(1013,3481929),(1015,14094276312459450499124),(1016,968380583385440407),(1021,3383639),(1023,195720317820963),(1024,27985240141),(1025,9445818464107142906029),(1030,1720444883556589615),(1032,1085488469965807775),(1033,210015244394575),(1034,53175285961242823747539360430483111965),(1036,59380205027364),(1037,3449189),(1038,3481957),(1040,1630372891680661578),(1042,11437233557519181594646),(1043,4685968447310783823923),(1045,4169459615447818666026),(1046,3416427),(1049,3187055),(1056,3481969),(1057,8892375589155761365145),(1058,202317723713584),(1059,1711470125196869686),(1060,208920095064123),(1069,131954281685163),(1070,1400997),(1073,107605171330660042675683368),(1079,1603340847884378153),(1083,77380144857966262831554733),(1084,12215189561),(1085,1711563576638349353),(1086,1387141124581662761),(1088,59377990434869),(1089,8043645209528924586047),(1092,1486237360290619461),(1094,1720444884026613847),(1096,11437553339481406758953),(1098,140753529069728),(1100,1080994768224846021),(1104,13891960857),(1106,130305752391836),(1108,1080994768224878794),(1110,1144046262184230998),(1112,1144046262451822644),(1114,132507057873052),(1118,70126220802706440843501704),(1119,85772108750997),(1121,3984766966688788135956),(1123,1085496718316355740),(1125,4685936915517463314482),(1137,108208232837426736717086790),(1139,1720444882952609847),(1141,16108044397),(1143,195720318378052),(1145,14094177265709348806750),(1147,6491123774564741343056225133461536),(1149,107605761446326966176481300),(1151,15385070979222629425188),(1153,11437274092115052650518),(1157,2924600),(1159,1071986469458370723),(1161,10920747242002669969446),(1163,208914457518133),(1167,1148520721666203814),(1169,11437553315291949621286),(1250,115463853326510728799469599),(1252,12886392889),(1253,117661167435830),(1255,1153061708514205871),(1257,118210789040281),(1258,7416415369282519769238),(1259,53881573146674),(1260,59378191794212),(1261,113262516822174),(1265,127008492937417),(1266,208914457567285),(1268,1720444884026351671),(1270,3383607),(1272,463904850171019305),(1274,140203773485214),(1276,1035949974515966152),(1277,1071985916682657955),(1278,93695551328666912121307177),(1279,93694961032856553415655449),(1281,1148548761293119647),(1282,3481959),(1283,8892402629444485013660),(1287,1044962120968954014),(1288,199018987479114),(1289,1630365194897940522),(1290,1071985917487964323),(1292,195720318345252),(1295,1148536116439687328),(1296,8043645207329901330495),(1297,1085473625820438681),(1298,12886425661),(1301,195719982514212),(1306,115460311799385591351263297),(1307,3383679),(1308,207266465431614),(1313,1153043565163061401),(1314,17114521750),(1315,1153054010657808544),(1317,52178243255090629814032643203130474515),(1318,72846303932862655343345815),(1321,3416445),(1322,3121529),(1325,3481897),(1326,9445818464107142906061),(1330,1044962120096473257),(1331,195720653889572),(1332,210015244378174),(1333,3448888),(1336,56629546909734),(1337,1153061708111864030),(1340,69825297104952),(1341,3449209),(1343,3416421),(1345,69826371108920),(1346,122604070223928),(1347,3416373),(1348,25502294076),(1350,1085494518219350169),(1353,7181140024),(1354,869297544769233046),(1356,196819494158374),(1357,196819964190790),(1358,1612358493171146822),(1361,14093884491596093415511),(1362,140754602877118),(1364,1720444883556876367),(1365,11363446581224343371796),(1366,208923316928604),(1367,23892639749),(1369,208914793111611),(1370,13208364209366475923529),(1371,13208364211565834723401),(1372,3449175),(1373,1720444882952658999),(1374,572016532612694076),(1375,572017633064091710),(1376,3407928),(1377,1080990367828926536),(1381,1144019870682701876),(1382,1085478024403820697),(1383,1148550412104294590),(1384,869287647083937928),(1386,9445602263833278406807),(1388,1720444884227596335),(1392,15385093523612199698485),(1393,1071984270166581411),(1394,8892375605648972603550),(1396,4685914397519326462002),(1397,4685968441262798757943),(1398,208913383825461),(1402,58337681405931763935813792),(1407,208914390458421),(1408,15532451278127773425686),(1409,13135162773048992120900),(1410,25502244924),(1411,13208332681418425950249),(1413,195719647043657),(1417,126451018399804),(1418,1612358492768493638),(1419,486442641329111076),(1421,869297544702009494),(1422,1720444884228071518),(1423,1612420071593664610),(1424,1153043564357484637),(1425,13577312605488510672937),(1426,963872587053187123),(1427,11363464596172608708628),(1429,1058472920455176358),(1430,227055728476210),(1431,1148547113099509926),(1435,968380035038912648),(1436,202317723713616),(1437,3449191),(1438,3137895),(1439,140203504705719),(1441,117661167468602),(1442,64684320570944889677881480),(1443,1603340847884443689),(1448,6174507064),(1449,7248511032),(1450,127008559980710),(1451,132506654728361),(1452,140202632290487),(1453,1630365194897940554),(1454,1324112719359836199),(1455,3137905),(1456,1720444882482896927),(1457,1080995317913796767),(1458,7584055352),(1460,569483248557709473859642834972),(1461,1603343596931948585),(1462,1612349146651091017),(1463,14094177265705657679924),(1464,127008492937411),(1465,15435849780),(1466,1085497817224151200),(1467,129758144315503),(1468,1071984270166532259),(1469,4685959419219801448470),(1470,59380205002793),(1471,881445951957044213214049804316),(1473,13577312604387119996969),(1474,819747498070949940),(1476,132507192058014),(1477,32644797429120939409686569),(1478,15705358435),(1479,1085496718316200105),(1481,140754603065559),(1484,195719647174733),(1485,11437274092115052650534),(1486,3984920108869878431818),(1487,77378779596215884910428319),(1488,855785096552374425),(1491,8892402629995650359472),(1492,1720444882482815007),(1493,1040435979809480854),(1494,1035950524204638402),(1495,11585127268431583174682),(1496,1040435979876753577),(1497,13135541006139197554724),(1498,508967238280806460),(1499,508967238280642608),(1500,100616455331999),(1501,8892402627796157341872),(1502,905329639316201622),(1504,140202162528446),(1505,210021687222382),(1506,1058450378654703779),(1507,1720444883825385566),(1508,1085494516138827945),(1510,122608902586519),(1511,130857454854215),(1512,855787295844130979),(1513,13577312606038266601520),(1514,25502916721),(1518,1085498365570457769),(1519,9445602264933595480221),(1520,13577312605488510738501),(1521,17114587310),(1526,11437481256048577101871),(1528,62129588174904),(1529,122608164495519),(1535,77380144655275690619691168),(1539,13758890173),(1541,1144042963648503860),(1542,139653681234029),(1543,1085496715564769455),(1544,11363685296194319745077),(1546,1085498367583789254),(1548,23891640325),(1549,1085488469965807776),(1550,3984938117768413618217),(1551,1085497268340482223),(1552,10920801280799883427865),(1554,12483739699),(1555,13503521126143666995231),(1556,23892107371),(1557,1044957722989633672),(1558,1144046259230531642),(1559,11437260581316170539046),(1560,999920077515530393),(1561,12886278201),(1564,229255087276082),(1566,115463336817676664395079716),(1567,131957301944492),(1569,104575551794423932041486355),(1570,140754603040951),(1571,25233367081),(1573,1144046259231064176),(1574,11437553315291949621270),(1575,111228259710937055728861236),(1577,6004321182253668927820097734909960),(1582,122060220588185),(1583,131405465313438),(1584,1720444882952609823),(1587,1085496718383702214),(1589,1603340845535633449),(1594,8855473088856519991360),(1595,15906611389),(1596,102264782528570),(1598,210021687746687),(1600,486422848576331802),(1601,1080990362929848372),(1602,15704285236),(1605,77380144848956864553558189),(1606,1040435979809530006),(1611,113261375897652),(1612,77380661380295731948413097),(1613,25501851693),(1614,127008492937423),(1615,195719982325801),(1617,9445602261084432310432),(1619,10403119253),(1620,1071983718196240559),(1622,12765570287405265166362),(1623,104575551798932480008347677),(1625,9445602264933259935897),(1626,1720444882952659003),(1628,1459226207484158018),(1629,208914793062453),(1631,1657386792661655593),(1634,3959857193),(1636,13624737989),(1637,208914793013293),(1641,7121298999747529670705),(1642,8191259697812104462400),(1643,114851937724944148463099908),(1645,1720444884228071486),(1646,1720444884227678255),(1649,1153061707239137439),(1650,109962437779496),(1651,72846562340429014454632609),(1653,12618253041643951898694),(1654,8191322743263917785246),(1657,1612349146651091011),(1658,1058473471284469929),(1660,11363464596172608577555),(1661,1067459227311104173),(1662,122060220784841),(1663,508967238280683561),(1664,59377990410281),(1665,14056927950305380589641),(1668,508967238280806456),(1669,104466155413658),(1670,70126184003807081819349128),(1672,1603343596663513133),(1673,103366643630143),(1674,208913383825453),(1675,1153054010657964233),(1676,486442642000461874),(1678,14094370921041806483550),(1682,140202162643145),(1683,127558852796623),(1685,77077876509566760127430710),(1686,9445602264933327044761),(1688,1062978720179380399),(1689,115463853326510728799469615),(1691,71939609532131683140452521),(1694,842274297670394025),(1698,140754603065551),(1699,14094393464882962882622),(1703,8818602113212900843574),(1704,7121298999747462693017),(1705,120410953146521),(1707,968380035307593881),(1708,968387181864665239),(1710,1720444882751512638),(1711,1153061708312830135),(1714,195717969240100),(1719,1720444882751307807),(1722,1085498367583641769),(1725,25501900845),(1727,72846340749794557503545480),(1730,918840439406518426),(1731,10201014313),(1736,208923317321788),(1737,14905212431228647825442),(1738,23891632164),(1739,1085496715766096047),(1740,579387977797812130688010534940),(1741,1414164371814653994),(1742,4169459615448154292292),(1747,208914457567291),(1749,1040437629546848425),(1750,16108069021),(1751,11437274093764252844054),(1752,1071985916682657967),(1754,132507057873117),(1755,855785096552505513),(1757,195720318345284),(1759,1053968765165625396),(1763,131954281128000),(1764,1153061707239137467),(1766,1080990366620966966),(1768,8781713157804248031390),(1770,1144046262183968822),(1771,115465033918148490453106719),(1773,1810604),(1777,9372026958920352137279),(1779,77380661222659848177696918),(1780,869299193969500329),(1781,1144046262184001594),(1783,139654084739124),(1784,10201260084),(1785,15906152610),(1786,1148531167630712884),(1790,14361894964),(1796,13355938164705535516714),(1797,869297544769233062),(1798,112163139592379),(1799,1076430136104435772),(1800,7248248888),(1802,105565331324985),(1803,1040432681274646678),(1806,869287647083937940),(1807,72846488553457668425375913),(1808,1148548761762881719),(1810,1148549312122437783),(1811,1148519072331587750),(1814,109963377180729),(1818,8523364145386782736542),(1819,9408924972110560370878),(1826,1085494516742807721),(1827,918840439607877802),(1828,869298094726373530),(1830,1071983719337189542),(1832,1071985917353828522),(1833,9408915964910835785879),(1837,1085498367852109997),(1838,140203705950367),(1839,58639986656818365231055010),(1841,1040453574143099033),(1842,1148547113099706558),(1843,62126769504309),(1844,7583834165),(1846,14094393464882962882654),(1849,60480052199462),(1850,1085489569947197593),(1852,117659959255191),(1853,102815747006615),(1855,1148544913472184495),(1857,1058472919582498986),(1859,62129789599804),(1863,13422485556),(1873,1697892797807788061),(1875,873798943896707223),(1876,1612349146919657510),(1878,1711499815500349492),(1880,108207716346633456886612006),(1881,129758144225455),(1882,13208377722364716572713),(1883,1080966173673971770),(1887,139651399532631),(1890,195720250826793),(1895,139652339056713),(1897,1080990367292055616),(1899,14362542132),(1900,1080963974650716214),(1902,109964048392256),(1903,117661167517760),(1904,14765555733),(1905,1085489569477435545),(1907,139650191573049),(1911,1080992568865448047),(1917,1085488469965807769),(1919,1603410122418716726),(1928,633898146565720605632010608815),(1929,14362935448),(1937,6369414459848786694579663816376346),(1938,495234050868901181444603543704),(1940,139650862661689),(1948,1657386792662163504),(1952,855784545655660693),(1953,140752253616223),(1956,208920095703132),(1957,108205576227017358863777844),(1958,1040435979876753583),(1961,126458200129638),(1967,1058450378587398298),(1968,1711429987988938805),(1973,8523323606392395554974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2312359 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3924144c0790cad 0x18b44d881e112e6 0xea65e286f706d2 0xea433083e311fd) (w 0x6cc20982a90422 0x26cc43d875701be 0x1452d8ec51306 0x214442b8a7f14a6)) (q (w 0x2f744a681c70126 0x14c4b088a70a66 0x23c4da875d0e76 0x21ec30c40938042) (w 0x104c166894d01bf 0x22d4388870f034a 0x29fc39d88a70cc2 0x214452980210eae))) (q (q (w 0x14c04789b501c6 0x1e41b5408f92c2 0x23c1b48bc50cae 0x214400289830042) (w 0x864b0805301c6 0x84029c6251365 0x15e2010c093133a 0x2a0c38f8179051a)) (q (w 0x18544d384490ea6 0x28dc4c18ab71d52 0x215c4278005140a 0x84343896110a2) (w 0x1d7438585fd0eba 0x24e16b8d32811f 0x1aac4d8808f1365 0x15e2047c0210d62)))) (q (q (q (w 0x17d45b68741016e 0x14a0bcc71f02f2 0x28dc0bc89b10d52 0x2a0c42b884f140a) (w 0x1d7404789b70e16 0x17a2029c0210d0e 0x843438753150a 0x253419b85330e76)) (q (w 0x2584029899d0442 0x345c0cf8144811f 0x260c047807f1836 0x844b08851000a) (w 0x1c2c029899d0e76 0x2674110894d066e 0x253203fc96100a6 0x14c4ce8221188e))) (q (q (w 0x112c03e408f92c2 0x260c6ed838d0e1e 0x23c4288a53000a 0x14c4ce822112c2) (w 0x2d4a029c07f0b2a 0x1fe3ae80530cc2 0x843ae86871505 0x26dc35c8be2811f)) (q (w 0x17a401085ab011e 0x14c36e807f0b2a 0x26a029c0210e76 0x28dc66587110712) (w 0x215c4278a531082 0x1d745a9870b10a2 0x26d4010868712c2 0xd0c243407f80a6))))) (q (q (q (q (w 0x26d4337807e811f 0x1a44db407f80a6 0x13dc444409b80fe 0x192436a868f0d22) (w 0x20b45b5866317e2 0x344442b8a051082 0x516385885114fe 0xb5c0a3853b0f85)) (q (w 0x25cc0b38cf3089e 0xa8459f89f5134e 0x39cc54d81451366 0x214442b8a05025e) (w 0x25841ee88a70e16 0x1fc4db80210d0e 0x14c4da809b1362 0x1d7454140218eba))) (q (q (w 0x2642029c6870b56 0x21cc53d80210e4a 0x26e3a1896080ff 0x151c385412f9306) (w 0x26cc3ae86650ad2 0x1b1c36189b51362 0x17145f189a70d72 0x26444538053136e)) (q (w 0x1c02029c6870042 0x26444db85ab1472 0x5161cc8be30042 0x844c883c7025d) (w 0x25cc1958a78828f 0x4bc4c84147828e 0x4be0a283cd0042 0x26da03fc07f0e41)))) (q (q (q (w 0xe640a2812f028e 0x4be2d580211322 0x26ca0a2c72512e5 0x158c3a88c070dd6) (w 0x7fc14d89b1084e 0x170c029831f03ae 0x16ac53c8a211106 0x2794330812f094a)) (q (w 0x1c2c4288a5312c2 0x26dc3ae80211322 0x191c1b841478b8a 0x1f20d9c42702f3) (w 0x27940a381b30496 0x28844418a5312c2 0x16ac3858a7910a2 0x26442e184a5025e))) (q (q (w 0x1d742e289b70042 0x1be42ef86fa828f 0xcfa146c2c30cc2 0xe5c38887130282) (w 0xcfe0108bf306e6 0x253431d846f0ba9 0x349c32b81f70cc2 0xcfc2ed851116aa)) (q (w 0x26444da8147114e 0x14c34082450042 0x1a3418889b1025e 0x16d44c189b31442) (w 0x1cbc3908b610e3a 0x210451b8cb5163a 0x214442b884f14a6 0x26d40a389a70b56)))))) (q (q (q (q (q (w 0x1c2c38c80211322 0x1d2c4da433f8eba 0x8439489908753 0x36c426589828773) (w 0x844c880e310a2 0x2f8c4da812f00a6 0x38a19fc33f136e 0x26444da8f6114aa)) (q (w 0x258419f89b30042 0x294c03e8da6867f 0x1d741e6c70b10a2 0x2444c180211322) (w 0x1cd42e585c90dc2 0x96c4c143e3867e 0x26441f1814487ef 0x2e6c1fb41458042))) (q (q (w 0x7840a2884f13da 0x326404f894d1362 0xcfc39a8be30a66 0x25cc01089910656) (w 0x51c4d3876107c6 0x51c3b089a6813f 0x166c15b86b6828b 0x294c40087551af6)) (q (w 0x1c2c5a8885110b2 0x26443688381056f 0x258419f875d0042 0xc3440780870f52) (w 0xf8e0e38572861b 0x294c53f875d12c2 0xa441868851150e 0x28dc55489a716c2)))) (q (q (q (w 0x26dc0a380e3109e 0x16ac0108991013e 0x1ec069834e861b 0xc7c18c8c8d0312) (w 0x14545e680151756 0x2aec4b986bf182a 0x1094097884f146e 0xc344d8862d0a66)) (q (w 0xcfc04f89b7028a 0x26442d58053028e 0x3c55e40538042 0x642158a21118e) (w 0x2f3424c8381191a 0x210c02589610a2a 0x15ac0468937129a 0xc344d8862d00a6))) (q (q (w 0x26dc21281450a66 0x51c4d3833f013e 0x844c885ab025e 0x258458081f880a7) (w 0x278c4d388a70aa6 0x1fc010899100a6 0x1ee01089731442 0x1fe299873508ed)) (q (w 0x1bdc23482750dfd 0x1ec4db87350d62 0x25cc1d480530a66 0xea203dc0211322) (w 0x26444b9807b0c5a 0x399c4b0407b8042 0x26444da808d8eba 0x189c477409f8042))))) (q (q (q (q (w 0x26cc0078607160a 0x34044b0400f914e 0x4bc33081dc825f 0x294c6bd800f0d52) (w 0x1c2c4db885114fe 0x844c8894d00fe 0x27c3ae862d0a66 0x294c6bd800e80ff)) (q (w 0x2644385885114fe 0x2f22007c75d0042 0x1fc2b58937068a 0x278c4d3807b013e) (w 0x1d244c8407b80a6 0xb9c20f407f8042 0x183421c80090016 0x2a1c5298a7f0ae6))) (q (q (w 0x27c0e38960813f 0x21c3f087a911ee 0x2dc1d2839f0646 0x1adc39a8283136e) (w 0xddc68b8ea30292 0x2d4433c86770b2a 0x28dc3aa807f0e22 0x213c42c8a53140a)) (q (w 0x17d4385885110ae 0x26c42378991114e 0x84368830100f6 0xa2a03fc0530eba) (w 0x33fc73981670ffe 0x260c710868713ea 0x1a444db868f0772 0x11c440e8841140a)))) (q (q (q (w 0x14c3ae866f0e9a 0x26d401089910602 0x1fc2fa87711362 0x264203dc07b1362) (w 0x1fe4b980210e96 0x1cc41cc874902b1 0x64c2ca80211322 0x27e02987350be2)) (q (w 0x27c355807d16a5 0x14cc39a8d170b2a 0x1144b0405380a6 0x2884071809f94f6) (w 0x1fc4da8053136e 0x229c03d89730656 0xdda029c0211322 0x21447518a530432))) (q (q (w 0x1d54133871080f7 0x214442c807b14a6 0xe84453809e80f7 0x844c8832b0e16) (w 0x8404d899080ff 0x1bec09a86ae8137 0x81c2788639087e 0x1e8c03a82b70a62)) (q (w 0xaa412280790fb6 0xdac1b4835b0622 0xe940a086b7178a 0x1ec1bb86610732) (w 0x1d2438987110b2a 0x26c4c1800f114e 0x294c6bd88590eaa 0x214440080211322))))))) (q (q (q (q (q (q (w 0x28dc3a085f504fa 0x1c2c42b8a05109e 0x26d43ae8053133a 0x258203cc9b108e2) (w 0x1f6c3d182b7164e 0xe940a6835b0622 0xdcc389807b06ee 0x9f43a0847100f2)) (q (w 0x229c4d885f51002 0x28dc42b8a05150e 0x21445298d7b109e 0x1d74029899d0e16) (w 0x253203cc0211322 0x136c5c783770b12 0xe0457689e5136a 0x35ec03c89611cce))) (q (q (w 0x3c4288a53150e 0x2644453875d0e16 0x3e03f89730042 0x1e6010808d1321) (w 0x26d439a85d70ee9 0x25843a1898300f2 0x14c4ce800f136e 0x6a007c0211322)) (q (w 0x384185402182aa 0xcb4223835f05c6 0x215c50281e1160e 0x292029c84f13da) (w 0x176203cc73719c6 0x1e639b8079139e 0x2cac03dc3d71b55 0xb741b0407f83ee)))) (q (q (q (w 0x26e05a869e811b 0x2f4204fcd1d1cd9 0xe5a052c1bd02f2 0xb400740b582c6) (w 0xde2fd803681c7 0x24c2097c2090f4d 0x1ac409641458ad6 0x17a40ae8524825b)) (q (w 0x14cc5f181190be2 0x30a0a3c04b068a 0x17ba061c24b078e 0x2f8c39941498e6a) (w 0x5661448658829b 0x39ec1b4802106e1 0x94403781848043 0x1be14c87450532))) (q (q (w 0x14d4244848b0459 0x25e04b84df0a92 0x192c4a88b7d12c9 0x2e343858851105a) (w 0x379c14f81b282bb 0x2641e5802d1abe 0x242c3044163812a 0x177447585490862)) (q (w 0xd3c00e80d304b6 0xda41b8840102aa 0x54c151829b1c42 0xb404a8163023a) (w 0xf2c18c8321063e 0x192c4dc411d971a 0xdcc3b78e73046a 0x29ac41788651b22))))) (q (q (q (q (w 0x96c475814d0d0e 0xc64190831f03ae 0x47608e8b8d0796 0xf2c18f81ff17c5) (w 0x10c41b24153823a 0x94403984c5085e 0x4d46c883730ede 0x388431086c5002a)) (q (w 0x214453f8a5302a6 0xc8401688eb0e16 0x2eac14c81f70632 0x4741e5831f03fe) (w 0xa7c371407384b6 0x1cc1e580990366 0x3d04041411d805a 0x1c441b981610c12))) (q (q (w 0x1c2c4288a7f14a6 0xc8412d88eb171a 0x4742ee829b123e 0x2640d9829f1c42) (w 0x58c01680730796 0x4d67a082928107 0x247c190825b0c89 0x1ce409a85490862)) (q (w 0x388408e85dd0536 0xf2c04c81b3053e 0x4760b1802d00e6 0x3a9c2148ca90105) (w 0x91c09a8549023a 0x388439c85dd0536 0xf2c04c81b3053e 0x20e0b1802d00e6)))) (q (q (q (w 0x389208ecbe316b1 0xc841a7815d01e2 0x2d404b41538d0e 0x38947298161180e) (w 0x247c1a283cb026a 0x2d8c09f80fe812f 0x5340a98345012e 0x90412d88eb10b6)) (q (w 0x8d4052891f0376 0x1cc041806f0042 0x20c08e802d0796 0x1be39a80908043) (w 0x1ce4288c251871 0x3512041c7350a01 0x1caa048c6ab0e6a 0xcac76f40978b56))) (q (q (w 0x2c944eb40a59396 0x25fc0658ac0816b 0x120205ac0b50ad2 0x2d429b898107ce) (w 0xb400780a50bea 0x2d636f898e814b 0xd2a052cb930149 0x4ac70a80cb8c66)) (q (w 0x14cc4b6878d16a2 0xd244fe894681ff 0x1f0c3dd81450196 0x3fc16f86df0bea) (w 0xfd207fc5330c26 0x17a40d18be3116a 0x4ae29987350be6 0x3c29b80730e15)))))) (q (q (q (q (q (w 0x16540958e15005a 0x3c29b80ff00e7 0xf3c0528b93005a 0x1cd404183990122) (w 0x2f8a07fc6ab00de 0x16544a58d171932 0x25c459280b513e2 0x2942998b9301fe)) (q (w 0x20c1cc8091079e 0x2d6355806f0e6a 0x260403780730149 0x2d435587351726) (w 0x1ce04883cf0106 0x11344a283050675 0x60c37b835f0c66 0x1c3c68a86610cee))) (q (q (w 0x281417082e300e6 0x215c4278a530f86 0x17d43928ea310a2 0x25ac4be85370656) (w 0x3c05a88971302 0x2942998b93005a 0x20c1cc8091079e 0x1ce355806f0e6a)) (q (w 0x2cbc741842d09c5 0x63c5f189db053a 0x4aa048c02d14e6 0x2e742418f530b2a) (w 0x3acc32f86610936 0x1cd45c989a90a6e 0xb400780730d56 0x1bc1ec8091053a)))) (q (q (q (w 0x25c35587350106 0x3d4a04bc6ab0e6a 0x2f8c00a8181148e 0x1bc1ec8091012e) (w 0x1aac39a8b930106 0x20da037c25b00e6 0x1bc3964073800e 0x188a037c6ab0e6a)) (q (w 0xd1c027409186ce 0xc9c53c4097845a 0x19c41b88dd50732 0xd1418d40a58496) (w 0x54435a40b581ea 0xe442d1858f0bd6 0x4642de850f0a2e 0x12c42185331a1a))) (q (q (w 0x354c4af8e8f006a 0x24ac61989c90642 0xa07fc95b067a 0xfc001c9670f32) (w 0x25740258b15088a 0x223443985691676 0x15540bd403f92ca 0x1c2414583590b5e)) (q (w 0xa041f083e5046e 0x20ac432886b09ea 0x2ed430a8ea9176e 0x17f44b385cf0f32) (w 0x1cd40a3412b92ca 0x4ac085c6330216 0x81c1808ab712ba 0x25a4010895912ca))))) (q (q (q (q (w 0x4ae19e892b007e 0x208c529807d1091 0x844ac8a250256 0x3c240803f12d2) (w 0x24ac1438c331392 0xfe4af895b067a 0xb407f80031e51 0x3a3a001c965050e)) (q (w 0xfc60587e70216 0xcf44958c331392 0xe001895f12b6 0x317425281f30169) (w 0x30cc4e48003007f 0xe4ad833d1256 0x2e8205ac6331bdd 0x272419089f507a6))) (q (q (w 0xc4ad833d1256 0x4642868c9681ff 0x15a44ae804b016a 0xfc4af832101fe) (w 0x30cc4ad833d1256 0x2acc4ac40b59392 0x16bc675831a81ff 0x111454c86f303ae)) (q (w 0x36ec17284310922 0x206c55c8b3b0cde 0x14a407f886510be 0x257c10383010096) (w 0x13cc4ac803f0902 0x259c72e8c971d1e 0x3c0378be31c42 0x257c1438321005a)))) (q (q (q (w 0xcf44958003007e 0x2d44e48c3312b6 0x9c41698bb0805b 0x293205ac1f7062a) (w 0x18c470b80b51afe 0x42e2c7800e81ff 0x2d2095c06f0041 0x385a05ac04b0c62)) (q (w 0x12c07f40f581ea 0x2e246ba40ff83ee 0x24c407a81ce826b 0x2724619895b0672) (w 0x46407f41458642 0x5144c640ff8096 0x30cc4e4832101fe 0x3fe4ad83391262))) (q (q (w 0x3a0a2c3631b25 0x209c11880351196 0x31d418b8399052e 0xa1c1908e271e52) (w 0x263c0f9804b01fe 0x256c19c8931007e 0x389a01ac9c91866 0x272461981f30642)) (q (w 0x10e0378042828f 0xaf207ac34501e9 0x1cdc101414d876e 0x4f6318813c82a3) (w 0x9920a9c73902d9 0x18c453241558e6e 0x5b6316852a82c7 0x37a2047c3d7011d)))))))) (q (q (q (q (q (q (q (w 0x12946764179877a 0x606014840a82f7 0x9ca09bc631026d 0xccc2a241858e72) (w 0x64e1a083288313 0x1a5a0d9c3511559 0xd0c28541bb86fa 0x73e60c8434837b)) (q (w 0x24a02bc40100ad 0x40a54093864e 0x21600580848003 0x9da02cc05904b9) (w 0x12dc007414b89ce 0x80e25f800e83c3 0x3a104c5cd001d 0x16740074219897a))) (q (q (w 0x8c62cf800e845b 0x3a11ac5a1001d 0x16f400742378b76 0x91e2e0800e8483) (w 0x3a128c5d1001d 0x4cc00741398272 0x97625c800e8267 0x3a09dc13b001d)) (q (w 0x162c00742658b1a 0x3e2c8800e84cf 0x72138c5710981 0x15c400d401d8ae2) (w 0x9ce2e18c9c8037 0x6f20acc90f02b1 0xb6c00041bd876a 0xde09180368003)))) (q (q (q (w 0xaea02cc05b00b1 0x3b4c4cc405b8116 0x2cb417487108117 0x36ec40b881d10ce) (w 0x17d4218895b1b8e 0x22a13bc0ff1326 0x12442948015028e 0x274c4c7854f04ee)) (q (w 0x12c08c80ff088a 0xce449883211866 0x99a045c9c912b6 0x21d45518147845a) (w 0x264c4cb8a9d140a 0x9f642f891684ef 0x38844be86ef0cde 0x17d44cb82771332))) (q (q (w 0x14dc0a342819326 0x11542878bad0502 0x152c29484910a2e 0x99c10c89948507) (w 0x266463a87cf0cc6 0x14dc071822d0482 0xa1e2188993132e 0x1a24144cd9d1329)) (q (w 0x2a8a149c0e30432 0x134214bca9d167a 0x38844be82d90cde 0x144414982971332) (w 0xa22149c5f50a26 0x2f8c14086870d82 0xa064c989970526 0x266413b82970481))))) (q (q (q (q (w 0x264c4cb82930502 0x541418431050e 0x317213bc04b0232 0x9dc4c78281894a) (w 0x3fc190808b006a 0xce44988c331392 0x263a01acedd12b6 0x272401a808b807e)) (q (w 0x256c19c89311866 0x68c11a85ea806b 0x45c6ed865484ef 0x145c22a8bad0722) (w 0x12c56685331a1a 0x152c2b4898d0c66 0xce449880350642 0x272461980ff12b6))) (q (q (w 0x30cc19c89310116 0x2e2201ac95b1392 0x73437d80d30226 0x1afc16486f504f2) (w 0x2b3422e804b0a66 0xb0c0e981368117 0x17ac0c68bcd0202 0x68c00c80d709f6)) (q (w 0x11040458ddb00ea 0x24c4566804b0932 0x3fe4c7856b0a66 0xd1c20b815f0229) (w 0x44e5128d908203 0x24aa08ac0050835 0x34b408741379142 0x69c6f841a38642)))) (q (q (q (w 0x2f8c1e18739082a 0x7341a38df0839b 0x25920e6cbe30582 0x215c5028eb50a3e) (w 0x30946428b2c83a7 0x74c03489628507 0xa0a0e9c94112ae 0x1ce44278e651b92)) (q (w 0x9642cb85828507 0x7947048f39029e 0x25943cc85cf1d5a 0x21444168a53111e) (w 0x1b4442b8a051082 0x54c154884483cb 0x258c0f289f517aa 0x73439886870506))) (q (q (w 0x38c29b81d3040e 0x294c4ab873907ba 0x54e42b884110a2 0x1ce40a98aa512bd) (w 0x476651811c82a7 0x15ac49581a7030a 0x68a0c2c95f0e72 0x21e439c83c30582)) (q (w 0x74e0aa8e8e839b 0x288c0f2c56d1255 0x4da12cc15512ba 0x9646fa852d1cea) (w 0x4de0e9895f0b8a 0x15b449581a702d1 0x34944ae41d388de 0x1c2a0e9cdf503a6)))))) (q (q (q (q (q (w 0x74e4b381d302a6 0x18ac75685091641 0x258c0d3851b0d8a 0x27fc07281d71256) (w 0x256461284f3185e 0xf0c1dd8df517c6 0x54c52989ed0732 0x259c3858851109e)) (q (w 0x257c4ab8739111e 0x29144af40e581c6 0x36c64287c30a6e 0x54e071806f0612) (w 0x38dc34386f112c5 0x1bc4b285c5159e 0x14dc64287c284b3 0x54c1cc825912be))) (q (q (w 0x54e071806f1282 0x27b40a9825b1849 0x214442b884f140a 0x4de4ab81370e16) (w 0x39609b81d301c9 0x1ce40d182c70221 0x7345f18879021e 0x2254395413781ca)) (q (w 0xf0c5f181a70e72 0x43c07241539bea 0x21e2072c13702a6 0x39209bc10f1446) (w 0x2d64072415382a2 0x54c2e2818483a7 0xb2072c0e503a6 0x54e07289c90c3e)))) (q (q (q (w 0x25940018a251525 0xe0728002830b 0xb8c04d80e1017d 0x8e4091839d0a7e) (w 0x1e6c188835f03ce 0x72c25387890f22 0x2d6c50986991646 0x210434889ed00b2)) (q (w 0x213c0d68a7f105a 0x39cc40c885110ae 0x259c3f387990e16 0x25944b18b73111e) (w 0x16412d818480b3 0x3944ad80e30006 0x10e400581808007 0x16612187e10baa))) (q (q (w 0x15a4222857512bd 0xe0c02c87ff14e2 0x1824502868f0e22 0x294c42b884114fe) (w 0x165c2cc870b10a2 0x2dcc40c80e316ca 0xc03789670cde 0x223c072895b12c6)) (q (w 0x15a409f895e8137 0x26c0c0805312ae 0x6e40c1835b00b2 0x1c443478a250706) (w 0x210450286910c12 0x165c2cc8a7f14a6 0x2d9440c885110ae 0x2dcc44780e30e16))))) (q (q (q (q (w 0x19bc072895b12c6 0x14e001806f12ce 0x311401687271b6d 0xc844e48c3302a6) (w 0xe072800300a6 0x184410b847b0ba9 0x21445298a7f111e 0x21045c182b314b6)) (q (w 0xb6072895b10ae 0x1c6431e80730d4d 0x3944ad888f01c6 0x52029c0030c26) (w 0x17141398a031cfe 0x1b44001811300b3 0xaa4792407381ca 0x394c31086d500aa))) (q (q (w 0x157c03986870d8e 0x39400189e3148a 0x21044288a530cde 0x1564af85c510ae) (w 0x4f4039c0f50e2d 0x30cc19e8bb11256 0x3944ad83211392 0x369c4ac409b8006)) (q (w 0x2fe072895b0796 0x15ac4ae80a112bd 0xc5c1a2892b0ada 0x28600181f7017e) (w 0x39944b28c2900a9 0x29fc001854b0b8a 0x17ec3e1405590a2 0x1e3c5d981cb10c6)))) (q (q (q (w 0xe0c030824d0fc6 0x2d9438885970b32 0x1c2c4288a5314fe 0x38c4af85370ad2) (w 0x19bc072895b111e 0xf3c4818958817f 0x154522827301b6 0x81c0508957017e)) (q (w 0x2144529866f0006 0x26c385884f13da 0x14a02ac0e512b6 0x11e423e8365042a) (w 0x335a029c4f91282 0xb40e28053111e 0x25046278b8309f2 0x294c4208a5b00aa))) (q (q (w 0x1c2c428885714fe 0x3944ad866f0136 0x4b44e483cc805b 0x1cd403780e512b6) (w 0xb44b3825b12b2 0x1084121402d8006 0x944104801480a7 0x26e24d826680ab)) (q (w 0x25e166809702c9 0x2e22050c13906d5 0x8d403a40bf833e 0x4ec13240e18462) (w 0x3d346ac831881cb 0x44e19c893481eb 0x3a091c33701d9 0x82c259412d8266))))))) (q (q (q (q (q (q (w 0x272409b8ee3159a 0x3b9a09ec10f10f2 0x59637481539db2 0x12c61885430921) (w 0x27242948164830b 0x59450f815282cb 0x62c5a2803d12ea 0x12c4e481a715a2)) (q (w 0x19d20a9c32110f2 0x43c4e481cd17c6 0x125c5e6875e82cb 0x3b644ba8631117a) (w 0x2d120d6c04b15a2 0xf40f8845900ee 0x37540e5c1a70096 0x12c0d3811b030a))) (q (q (w 0x6342528b44830b 0x12c56881a7030a 0x6140fa8dcc830b 0xc840b28ee7035a) (w 0x43c09e88791392 0x6160fa8dd482cb 0x1da0d6c13d1ba9 0x18c40f88495087a)) (q (w 0x4f40c28015035a 0x12c4e481650a52 0x11b4102407790f2 0x5407980770396) (w 0x14a40258ad1030a 0x2724190813d02ca 0x6343af407790f2 0x12c56881a7168a)))) (q (q (q (w 0x21e44e483211baa 0x1de38c8077027a 0x21e403b803d1b99 0x38341ca4077827a) (w 0x68c20882c702be 0x14bc03b897b0e72 0x4f40b2811b02a6 0x12c4e48321034e)) (q (w 0x144b5407790f2 0x1de03b810e827b 0x87428e84a50be1 0x219c42085690db2) (w 0x1dc716866f0e22 0x272c25285ec82a7 0x31dc70786f882bf 0x398a0b2c3730b2a))) (q (q (w 0x6b610e8185894a 0x1dc716810f0ad2 0x276423c8bb483a7 0xfc469b866f0d0e) (w 0x21e41b980771c5a 0x26450742059392 0x8140df4095812a 0x217404a81370346)) (q (w 0xb040fa822b0382 0x21e44e4832103a6 0x21c47a18720812b 0x3b9c4b58165000a) (w 0x15941cc86e902fa 0x43c0c481a70e76 0x21e44e482cd12ae 0x15a4150821c8133))))) (q (q (q (q (w 0x19bc5448d030c2e 0x25d404c81bf1baa 0x1dc71689c9012a 0x31f40d1409586e6) (w 0x69c0b48ee70c52 0x26603b89c9021e 0x17742af861d0cb1 0x376c163826d0132)) (q (w 0x26643c89c918ee 0x393419280d31c39 0xfc40fa8d4f03f6 0x17942f984a5080a) (w 0x59613981a7080e 0x2ce426e84e916ed 0x2640b2851d0a6a 0x28dc433884110f2))) (q (q (w 0x5a4773827310be 0x15a410e810f034e 0x272471683731512 0x2ce204cc6d100ee) (w 0x185c77f868b08f2 0x8740b48ee70132 0x219c40d88410ad2 0xdcc7168a8910ca)) (q (w 0x1b4431a810f034e 0x2664e4809500ee 0x1ba429683ef0291 0x27240d381cd17c6) (w 0xedc09e4149821e 0xe64390815f10e2 0x4f42d58226827b 0x4f639d81a712ae)))) (q (q (q (w 0xd740b9857b0061 0x1f0459687210ad2 0x1a8c612896b146e 0x1c4c0568e0d10be) (w 0x3b9c09e85950296 0x62439d83990292 0xb3431789750bea 0xdcc04a809912f2)) (q (w 0x255c08788791392 0x1d6a04ac0771c5a 0x43c43c89c90642 0xdec4b54099812a) (w 0x104415483bb02a6 0x69c39c81cd04c2 0x255c43c89c90642 0x2640df8095021e))) (q (q (w 0xbcc08f8764827b 0x2764381870507da 0xc407484790c12 0x2194434881b0ad2) (w 0x14840dc83890e22 0x19bc19c805b0db2 0x1df418887a306b6 0x1c7c34a8a690646)) (q (w 0x376c77082fc81d3 0x1ecc218860b0e0a 0x72443289d91036 0x47e12a8757070e) (w 0x1c3c01883890bfd 0x20f452985691512 0x27241ee831101d2 0x47c4498879040e)))))) (q (q (q (q (q (w 0x255c03b8e2d0cde 0x3b9c38f869514d2 0x3a604c81bf027a 0x1fc4233817d1789) (w 0x2dc44b5855f0ac2 0x16dc0b9821d1902 0x272466d861701d2 0x3b9c04a810f12ae)) (q (w 0x6fc337813d1baa 0x1fc2074c5ab0132 0x1584232817d178a 0x16942af82730c2e) (w 0x294c2b48847043a 0x27242d580e910e2 0x38b44ab810f1126 0x4f46ea809500ee))) (q (q (w 0x3a604c81bf0cde 0x11e40be8cd30db1 0x2104308896b04e6 0x21d4178837b1036) (w 0x1c8455e89cb10e6 0xc846ea866f01d2 0x25403b8e2d12ae 0x2640df813d1dce)) (q (w 0x3a608789c9034e 0xb046ea81851395 0x69c0748399081a 0xc8404a8099027a) (w 0x1dc08788791392 0x256120826680ef 0x3a607080998432 0x24413580e104cd)))) (q (q (q (w 0x47e10c865681c3 0x4f6163827b04c1 0x18420a4c4e90a69 0x10dc3d285fb0352) (w 0x97c2c1805b1616 0xb04112840c8297 0xdcc2f2801502a7 0x198438787110b2a)) (q (w 0x25620afc273034e 0x1c8447383991b62 0x17942f580150b56 0x22a20b2c02d12d2) (w 0x17742af846504e2 0x8b461f85a7027a 0x57c42f8a3702ca 0x15a410e82730292))) (q (q (w 0x37bc33f83210d0e 0x21e40168e2d034e 0x5964e48077064e 0x30fc55f839915e9) (w 0x5a6330859518ee 0x1b4c10e851d02bd 0x21d452988410ad2 0x1984716832110e2)) (q (w 0x1dc19389c910f2 0x1a147068af482bf 0xe644ac85eb09d2 0x1c7438f89e90b56) (w 0x5940b48def02be 0xc9c0168969034e 0x272443c81bf00ee 0x2bd4342415f8642))))) (q (q (q (q (w 0x17b42f580570a5e 0x2bd461f41658c62 0x17840c6816518ee 0x12c0d38bbd168a) (w 0xb40af8def007a 0x272443c8321064e 0x294c3b1415f80ee 0x1a5415a416594fe)) (q (w 0x22413c823282d3 0x1582044c04b0c66 0x3942020c21b0082 0x20c1ed8549053a) (w 0x38340c786dd01ae 0x4442f980750d06 0x31dc0d3873b093a 0x1cec511824f027a))) (q (q (w 0x57c19082cd0112 0x20e4e48879021e 0x4464e48225026d 0x17aa09bc077064e) (w 0x217c28e8a371786 0x6fc3378711176a 0x43c4e481a7026e 0x1dc193802d12d2)) (q (w 0x2bac0a68958827b 0xc8409e85951bb6 0x1dc193802d12d2 0x4f608789c9034e) (w 0x25641cc838d0819 0x16546ed8aeb015a 0x17ac28e8e86815b 0x53608789c9034e)))) (q (q (q (w 0x25a46ed82c70159 0x4f425240ad805a 0x6fc2b4821d029a 0x43c0d380ad026e) (w 0x272443c8077064e 0x147426f413d8642 0x19bc01e8bb5168a 0x38b40258bbd1bde)) (q (w 0xc840d380ad027a 0xc9c016810f1392 0x4dc0df887900ee 0x4f6252848c815b) (w 0x4942bd83ed0e11 0x239c0b9835b0062 0x30944ac83a7175e 0x874139813d1a62))) (q (q (w 0x217c51b87c10ad2 0x38b4337871110ca 0x320c34a86930c62 0x20c08781bf1162) (w 0x223c43c802d12d2 0x4440568077064e 0x4f2088c077064e 0x15a410e827319ea)) (q (w 0x22c4641810f1c5a 0x2b434381110562 0xb44b489c90106 0x49643c8077064e) (w 0x1d4275805715e9 0x2d140c6818b01de 0x6845de803d00af 0xac464181250096))))))))) (q (q (q (q (q (q (q (q (w 0x43c4e48321034e 0xc9c01689690106 0x2b4343887900ee 0x78403a40ad8222) (w 0x37ba088c6571cb6 0x1dc193802d026e 0xc3c0eb875e824b 0x2ef45a280db031a)) (q (w 0x257c2b48e2d0096 0x25a41d381250642 0x69c16f8879005a 0x43c03b83271392) (w 0x54c09e414d8f7a 0xc84439814d04e6 0x2b443c812506e6 0x1dc19389c9034e))) (q (q (w 0x37443f84153821e 0x157c2b0846501e6 0x194432c40f384e6 0x35743e2822d04ca) (w 0x16ac079895f029a 0x1c7c47386871162 0x494041810f02a6 0xc9c0168969074e)) (q (w 0x20e09b807705be 0x12c01e85e11689 0x3ac21e849481e7 0x217411781f10396) (w 0x3cc5a28e7906da 0x18c401e81a7177a 0x43c4e483210096 0x21e409280ad06e6)))) (q (q (q (w 0x1dc193808312b2 0x5f41398dfc81d7 0x3ac2b48e2c81e7 0x3cc20682c1035a) (w 0x43c4e48321034e 0x494056837310f2 0x1dc193808312b2 0x47a03bc0eb1c5a)) (q (w 0x1a5418940838d7a 0x54706867a815b 0x86410181e102fa 0x3ae698890f0cae) (w 0x1c8c00a824704cd 0x43e698813c81e7 0x12c0d380571779 0xf60d0803d0c62))) (q (q (w 0x4ea02bc2030cad 0x47e0998057140e 0x8a41158633009d 0x192c34e84a8824b) (w 0x1c413841378c9e 0x7e00f8a07142a 0xdb2038c21904cd 0x15fa0a6c00f114a)) (q (w 0x25ea0a9c70706ae 0xb5c0e089550cba 0x30417f8b27099a 0x57e60689e48183) (w 0x1c2430582eb0e15 0x32ca0b9c81b14f6 0x12720c2cefb0aba 0x329c2a44189834e))))) (q (q (q (q (w 0x25612e80948317 0x2eca0c6ceb11385 0x2b2c3f7418f838a 0x256c03289568347) (w 0xccc01a40659162 0x6b61e481908353 0xfea05ac3450169 0x257201ac035067a)) (q (w 0x16b403541bf83ca 0x4e4357406b92be 0x784007811f823e 0x7360e184208397) (w 0x26fa0e9ca35131d 0x90a0c3c989030e 0x108428c879f06f2 0xb6c04641e585b2))) (q (q (w 0x7c61238014811b 0x1b62102c13300e9 0x278a104c52109b6 0x31622f80c5094a) (w 0xfa2105c2410029 0x157a055c3eb0156 0xfc6194215846e 0x130c085403f806a)) (q (w 0x6e00d8f5e8217 0x99210dc23718b9 0x99210ec139048e 0x34cc2a0422b8d9a) (w 0x385c0788134845f 0x8c619080351866 0x9c01488fb111d 0x71430540278056)))) (q (q (q (w 0x32a014c5f70cd2 0x49c2c2402b8a66 0x9cc4f180c6838b 0x20842d5809a818f) (w 0x328c140409b963a 0x128419c893f034e 0x26ec16b8c388467 0x268a11cc97912ce)) (q (w 0x361c07642518ad2 0x99409c801484b3 0x1654132407180e2 0x15602a807084bb) (w 0x121a135c3391275 0x5f4209426d87ae 0x67c1df841484e3 0x9ae13589648507))) (q (q (w 0x182a143c569133d 0xe3c13842898bf6 0xa4e11b89e284e3 0x25c214bc2370ac1) (w 0xa764c7829b83f2 0x9a604982691285 0xa7e37787af10f9 0x1a1c35781970145)) (q (w 0xb345ee8661116a 0x3092051c73b0442 0xc434389c50222 0x9dc56588b50e3e) (w 0x152c4b482371dc6 0xc64ab80770a66 0x345c2f9860f0949 0x22d408f41978a66)))))) (q (q (q (q (q (w 0x108c6eb42a18266 0x60c2f3848f06be 0x1eb42d6834d1aba 0x294c3ab8801000a) (w 0x164a151c4d30e82 0x972159c56b0002 0x22d411b8b51023e 0x9760a0834d0712)) (q (w 0x88416683470111 0x317c2528cfc8113 0xd04141812503e6 0xade1668bdd0e76) (w 0x1cec0d38bff0501 0x1dc0b181228503 0x6ae0d586c88577 0xaf605985b30b09))) (q (q (w 0x2ce2160c5d30956 0xb261ad80ad1026 0x1bda169cb3f0041 0x6fa16dc5330c5a) (w 0x15a44af82e5966e 0xb6c173c95d00a2 0x1cec330807d0d52 0xb1400a42f392ce)) (q (w 0x2e240b68bbb058b 0x18b477d8811009a 0x53c3b5860a809b 0x165402682e682db) (w 0x39144b382f316a6 0x18b40ee42e792ce 0x25620eec6a90a66 0x34c42a082f3873e)))) (q (q (q (w 0x9cc1e8801504fe 0x7744ae856912be 0x259c4b486130152 0xbca0eeca3712b6) (w 0xbce0a08ea30222 0x3d241b9811f06d5 0xd54179837716a2 0x19dc35481dd0106)) (q (w 0x223c330807d0cce 0x294c6bd884f12ce 0xb9c4ad870b10a2 0x15ac01241dd92d2) (w 0xe8c1ef8c53004b 0x11bc07c895f1aba 0x1d6451b83010c26 0x397c00f896481f3))) (q (q (w 0x7fc1e382ad1c9a 0xf445c4801504fe 0x25742b4895f04e6 0x6e40c1879701f2) (w 0x259c4478597000e 0x25044ad8d7b146e 0x5207cc14f144a 0x36c472d80a101d2)) (q (w 0x5b464286a9044a 0x1c441b98a2501f2 0x25a444781dd16a6 0x29fc42782e712ce) (w 0x215c52d885114a6 0x15dc32740f98e16 0x6c40d78b2d026e 0x60c0c083930016))))) (q (q (q (q (w 0x36545828b99029e 0x2594642807d0c0e 0x35ec07c8207171e 0x213c53f8a53105a) (w 0x25a4447870b10a2 0x3e6173895b12ce 0x1b6410b847b16fd 0x29fc13182af0c22)) (q (w 0x215c52d884110a2 0x2a418841378e16 0x4dc2c081830e5e 0x28dc11e84ef0b2e) (w 0x294c388814f109e 0x2d94337870b10a2 0xaa46a88df0835f 0x19bc44786010db2))) (q (q (w 0x53c1b988571082 0x4da0d8c70b16ca 0x16d411281b100be 0x213c51b829312be) (w 0x294c3888b65029e 0x6bc337870b10a2 0x2f3c23f41b1911e 0x2ce4321820f0d0e)) (q (w 0x186430084d70412 0x215c3f588410cde 0x7765b2814f0e16 0x17c65f8693026d) (w 0x6c44ae863b03ba 0x53c42b88410da2 0x1c2c4288a530e22 0x25040d78b650cde)))) (q (q (q (w 0x4de4b480f9111e 0x6c66bd86011705 0x25040d7813712b6 0x215c4208969111e) (w 0x21445298711029e 0x3e45b2866f0e16 0x2a40dc82c8826f 0xbc4ad8d7b0e5e)) (q (w 0x223c277859712b2 0x215c420885114a6 0x25720eec84f146e 0x180436c81630296) (w 0x81c0a7866f111e 0x256466e837d07ba 0x52e3378711005e 0xda4207824b00a9))) (q (q (w 0x26c4b2822506d6 0x7dc0ee814b144a 0x1c441b9814f026e 0x294c4168841146e) (w 0x214442b884f14fe 0x19bc5b2870b0b2a 0xca04dc96901f2 0x24ac06880b9021e)) (q (w 0x15a44af82730ada 0x134121895d0ef2 0x223c2ca870d0b32 0x259c330894112ae) (w 0x2e62b680b88067 0x43c49540d1896a 0x3441bf89590ada 0x25742b4895f04e6))))))) (q (q (q (q (q (q (w 0xf74447873b05b6 0x2d444b386a90cc2 0x1f433c86770066 0x1c2c04d895712d2) (w 0x2e42c040339282 0x24ac06985488173 0x121421886a91c9a 0x25644b281d71842)) (q (w 0x244c12f81d50c22 0x9541318c9b0052 0x25742b4895f0172 0x16542cb8599009a) (w 0xf740198b530e22 0x26c4ab8969111e 0x296c4288a5314fe 0x259c4a0870b10ae))) (q (q (w 0x17dc58581828053 0x257413f85410622 0x29a47518a8d027a 0x1b46bd80a904e6) (w 0xa44ad81a31596 0x26c4b4888f0c26 0x28dc4288a5314fe 0xa64b3870b109e)) (q (w 0x30941d389c5045d 0x199c35480eb12b2 0x255c309866100fa 0xce4b389ed146e) (w 0x3a400a81a50669 0x3ac72d80a1116a 0x15041cc83a712b2 0x17dc4e28d330d52)))) (q (q (q (w 0x1cec0b68705190a 0x28dc53f888f0c26 0x2d4c4b3884f13da 0x2144529871106e6) (w 0x255c4b480330e16 0xa4385884f0136 0x44411a80708173 0x1a9413f8d33184a)) (q (w 0x199c33b81831066 0x28dc309866100fa 0x562068c68713da 0x5b4074cc85116a) (w 0x165451282650266 0x1a1c0688b530e22 0x1c7c5348ea30b56 0x256c5658d7b1576))) (q (q (w 0x223c4b380290172 0x29fc04d895712d2 0x213c51b885114a6 0xec62640298e16) (w 0x17c11d838b074e 0x1e743e487db0b36 0x17ec4e282c90f02 0x19bc0b687050bee)) (q (w 0x21043c28a7f029e 0x28dc1d689ed10ae 0x25a40d7803b909e 0x294c3378711111e) (w 0x2d944a0870b10a2 0x6bc388814f0362 0x2104014866f16ca 0x1c2c428885714a6))))) (q (q (q (q (w 0x255c4b4888f1282 0x1aa415840298136 0x2e6317866100fa 0x1d1c0f440f98052) (w 0xb7c1d389231a66 0x29fc0dc85810f26 0x213c4f68a3710a2 0x69413841378e16)) (q (w 0x35437f80750a5a 0x36544ac89650d52 0x4dc12a82631936 0x29fc529873b0e22) (w 0x2d4c42885970b32 0xf7444786130e16 0x306c05f8bdc8297 0xb3407c814a817f))) (q (q (w 0x81c04d895712d2 0x7a207cc0290c5e 0x36bc184828f036a 0x16ac3cb856101b6) (w 0x68c55d871f000e 0x294c51b89ed1af6 0x184c3858851109e 0x256c4ab8969111e)) (q (w 0x81c04d80f91596 0x2f7a07cc9670052 0x150440180750732 0x271469986a901aa) (w 0x5b43828c850bee 0x259c44786130e76 0x213c4f68a3714fe 0x294c38883730e1e)))) (q (q (q (w 0x213c019870b10a2 0x18bc16689570e16 0x604305403392ce 0x99409980e91732) (w 0x1d1c424859512b2 0x16ac34380d116a6 0x35ec55d871f14d2 0x29fc5298a3713da)) (q (w 0x1c2c428884f1d46 0x256c4b38957111e 0x645ab8bcc81a3 0x1264220807504ee) (w 0x18bc025808b159a 0x2b2c06840198a66 0x26c4b480f90066 0x310a019c029040e))) (q (q (w 0x2d74183830b0e36 0x1f341f687950956 0x17e44e282c90646 0x206436a87030e0a) (w 0x19bc131825f1b2a 0x210442887ad14fe 0x28dc1d689ed10ae 0x2d942cb870b109e)) (q (w 0x4dc05482c88117 0x8f42cb808b0372 0x28dc1d688571082 0x294c388814f109e) (w 0x2d94337870b10a2 0x294c01d87108117 0x2d94337870b10a2 0x18c03a403b8116)))))) (q (q (q (q (q (w 0x80c099813b02b2 0x99c132807103c2 0x289438f85ab0d0e 0xf741d08abb00ca) (w 0x28dc388808b0076 0x1654428884f14a6 0x1b443378b650e16 0x255c01482070066)) (q (w 0x184c44789690136 0x14cc6458dda8053 0xce39d862d009a 0x252c25883fd01e9) (w 0x195c7248d8508a2 0xed40ac8d310ad2 0x1cec35489451292 0x17ec61086528077))) (q (q (w 0x8440f5800b0002 0x18e0e38c3d0572 0x18c4a980330075 0x90c3cb87a90fc2) (w 0x19e433b8005049a 0x28dc013834d00fa 0x29fc5298a8714b6 0x1c2c4288857109e)) (q (w 0xf7433080290c26 0x16c424f403b8602 0x764386835b0842 0x18c108816f052a) (w 0x296c5438a7f038e 0x213c4f68a3710ae 0x1f843cb81b90cce 0x9343d482b90486)))) (q (q (q (w 0x2144529834d0cee 0x642032c6790e16 0x3934252819f01ee 0xcc4a485691296) (w 0xe64279801512a6 0x5642a0835b0402 0x1aa414a8d31121e 0x1944a98943128a)) (q (w 0x141a682690372 0x1f433386790cee 0x296c51b89ed004e 0x213c53f8a53150e) (w 0x1c2c01d885110ae 0x1984014861307ba 0x18c04980648077 0x296c5438a7f128e))) (q (q (w 0x213c4f68a3710ae 0x1f8412687a90f2e 0x2144529834d0486 0x22e33c86770e16) (w 0xbdc0a187070b09 0x252a04dc1c7164e 0x49c07a85850a6e 0x6540818cf9069e)) (q (w 0x13fc04d894311ee 0xd6c27985b11506 0x2a40fc83990746 0x1dfc0458381020a) (w 0x6e40c187a90f0e 0x1d541a68027049a 0x2a1c3d68005146e 0x216453d8a7f14a6))))) (q (q (q (q (w 0x184c3858851109e 0xa401d86770cf2 0x16c406e8a828077 0xa54555835b0166) (w 0x18c61e87030a0a 0x1eb454381c716fa 0x27b451b885714b6 0x60c0dc89e5109e)) (q (w 0x1f8412687a90f2e 0x165c52987570486 0x1c2c4288a7f1832 0x1292031cb530b32) (w 0x1522045c73b1e22 0x119405385310886 0x22c2af85610bd2 0x15a44a58273003e))) (q (q (w 0x1aa439d804d1292 0x25144a3895312a2 0x1c442d2837300c6 0x294c0028c1913ca) (w 0x2d4c428859514fe 0xa401d86130e16 0x1084386876c803f 0x23400085d305ee)) (q (w 0x33140e38d65008e 0x1e0c12187ad150e 0x21ec3ab834d05aa 0x1c2c4288a7f14a6) (w 0x401989a48003 0x296c0e383dd0426 0xd3412687a910ae 0x294c43d8757116e)))) (q (q (q (w 0x1aa433086570936 0x29fc76289c11386 0xee4aa870b10a2 0xec023c5731331) (w 0x294c53f8a87038e 0xee4aa870b10a2 0x26e2188ee10ba5 0x2d4c32187050b2a)) (q (w 0x25540e3803b16fa 0x25a00fc029003e 0x2de40bf8df303ea 0x1c8434383990562) (w 0xee166862f1506 0xd6c56a827f0029 0x16ac2d885b30ac2 0x98478982730076))) (q (q (w 0x165c1b980bf0372 0x2e438787110b2a 0xee51b82cd0e76 0x268c15383470079) (w 0x3da04bc9ad0ad2 0x15842d884651a3a 0x54252835b0abe 0x198433b8d310372)) (q (w 0xdac09e818a8167 0x1a1c06288991b62 0x6e41ad85b11506 0x1c442ca859706e6) (w 0x25c13980b30e1e 0x24c14a85410732 0x26244df802f12f2 0x184c01385a50076)))))))) (q (q (q (q (w 0x28dc0028a8714fe 0x1d5c1a6884f13da 0xa400f885114a6 0x2bc27f81c48077) (w 0x347461386a50a6e 0x1c7414888f303a6 0x16b414d8cd48127 0x20dc3c180930b56)) (q (w 0x19dc5c7824d05aa 0x3fa049c61300fa 0x14cc35f809313ca 0x18bc3ab834d146e) (w 0x26340fc896e8127 0x25c2b4829c812f 0x2e3c39e8994812f 0x9c2d28093012e))) (q (q (w 0x1eb45438a5314fe 0x3dc2b04093800a 0x33d45bc8e35094a 0x18bc2f186a918ce) (w 0x226c2d28994812f 0x24c04b807d13ca 0x3ec153409394a6 0xd14279831f002a)) (q (w 0x6e45d8835b03ee 0xe641d18de31a62 0x2a46c886610cee 0x265c1c089e5020a) (w 0x1d5c1a688b31312 0x1451b803b0126 0x21444278a7b14a6 0x3c4a01dc01f0052)))) (q (q (w 0x16541b980bf0d66 0x24e39d870f0e22 0x22f407881170029 0x6845de804b007a) (w 0xec385403d868e 0x1c2c2d288508077 0x10c4e088b70153 0x7c01d89c30052)) (w 0x3f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2211007974253003155156402299805700),(1,17114644532),(2,27984879669),(3,14943574117595279097860),(6,881436280218391847012558733316),(7,120959836307546),(8,140202162528439),(9,7932973756138441334953),(10,13825851550),(11,112713432350856),(12,8892371085554187706458),(13,71031402507370224764026971),(14,878288799226093659),(15,1144041306462052408),(16,140203437547703),(17,1523770),(18,145141373927433),(19,195733739732997),(20,139653479333940),(21,72846267097938897615003801),(22,2089012),(23,1040437629345521833),(24,4259864325262208492510381435200970294515105838),(25,8892393620047146786984),(26,12886147129),(27,245139633608178875969919213572),(28,9408924955615939723417),(30,8560329692229026521241),(31,118210386387001),(32,8892375605650046771353),(33,1085496718316085374),(34,15495837014806988496900),(35,7708197155792265872931976015945764),(36,1513254010252525640),(38,8892371096001695981736),(39,13423018121),(40,13423149193),(41,27506124898046812728033284),(42,8670960624771561537626),(43,1071986469458436186),(44,1148548762367090875),(45,115463631965586241928658984),(48,1842014031989407748),(49,314470623886391936556061859881),(50,172882053798812942333085079365479813160964),(51,126457461932231),(52,17114652865),(53,945862964699647315914772930612),(54,864791195288797236),(55,17114734827),(56,8670969634719595348058),(57,8523296582595943538740),(58,13691617436),(59,1491001),(60,140203907539137),(61,1040444776573755561),(62,1917037),(63,8671010164367865340073),(64,72846488553451620104798369),(65,1062978720179544154),(66,108210888596563415215185955),(67,222656339492894),(68,1085478024068276377),(69,72846451605916978622464187),(70,1787965339506991108),(71,1040444776573755545),(72,8781695141207252492488),(73,114856845234482474221117548),(74,120960172187738),(75,1085496718316462249),(76,129207381909594),(77,990829854729846825),(78,96717496956336108619628573),(79,115461271246283196341411934),(80,855787295844065370),(81,113950150887778754023989375),(82,42207857226377293964224690057424650293),(83,106663500767381),(84,58827630616580),(85,6491123774564741352063424522420256),(86,1765480880501809182),(87,13020446739),(90,72544072477968894795260057),(91,14094924830806597451855),(92,1085494516742692973),(93,9408924951217289158816),(96,6247611102495077572169437635059732),(97,72846562340409222574235817),(99,8855477608954727694485),(101,596756620066324459212292563097),(102,14764515349),(103,8892267502764704694441),(105,106663500783765),(108,117660227125299),(111,7708197090806451946577796977205252),(112,589330491652073074091305271386),(113,2089050),(114,8191345267310241005658),(115,421968579764885573702909716409178833223698),(117,71939794188746145781997658),(118,11274756136),(119,122059549647008),(121,8707921669663445565530),(122,8523364149236147355831),(126,100065961246871),(128,633883637278926216860286525590),(132,633887567320965733768578203806),(133,579423041886041826690633777242),(134,77378927170169024342655135),(135,71335294367427490045452441),(136,72846562344939210748952666),(137,963853888912826421),(138,1878103309395894325),(139,70125335395019149645414553),(140,828762947421675656),(142,9445881489759424290976),(143,8892393622245230207066),(145,11274756149),(146,72844569826326987182211224),(148,71939646596770361905701022),(149,140203907309751),(150,990902981246558298),(151,459402349652533285),(152,574464933835221558874237878436),(154,1085494516071604382),(156,102815008776282),(157,873801142919979098),(159,140202162479287),(162,163424407381515613989675089924),(163,14899822682),(164,1080994216724250824),(166,586850076551958582461176430682),(168,140203907358903),(169,104575551798932478733279283),(170,1148550409621086377),(171,1067474620675244219),(172,1071986469458370715),(173,77379997130867645116514480),(174,70730646706394930900041770),(175,14020669538975928033333),(176,77076917053675704140742808),(178,1878060424818532405),(180,752705931449748067019622023208),(181,210015244001311),(182,107598382883825814625296388),(185,1896074823328219189),(188,106115154436265),(189,968374536876867742),(190,113262651236539),(193,1747438439814627332),(194,77380144691309435910807705),(195,124830446366310417776132149),(196,132504910045337),(197,120959433662616),(198,108208232882491324453748774),(199,107606351922292306368372777),(201,510089633608660625748821000328),(203,77380144844446668326248641),(204,131407411994782),(205,7416460412975978897561),(208,905329639316234393),(212,12885368885),(213,42540164235228253759184977416978432157),(214,67102282895142189979091094),(217,208923316158523),(220,1769956437951479812),(221,38386272807148185377529860),(222,594269556464596983270958432409),(223,13423018036),(229,72846488553451071154380890),(230,14647124667724764323844),(231,118790096345335697382801426),(232,11275640994),(240,129206375243866),(242,427412266969547655196163672719884716097540),(243,10846928735012546469922),(246,126456320278589),(248,122609372348506),(253,71032915225967506482290846),(257,129206240960602),(258,918837139864772698),(261,122607224733786),(265,6166585413865649138679527527186440),(266,14430027866),(268,129206509461594),(269,118209782161498),(270,120958829715546),(271,115464222261397151128420383),(272,1085497266058829993),(273,1080981566836760662),(275,1085495618200895648),(277,8191345266208984465498),(278,1810522),(280,1085494516675698745),(281,633902074836629476737905270837),(283,14967038042),(284,15385665547840386891858),(286,572019281190576184),(287,9408708773487305949344),(288,14966972506),(289,1783467236833591300),(291,14966579290),(292,169328482099229),(294,1823999633479925764),(295,8892199941622528868505),(296,131954818023511),(297,5192893617573520287905621323661473),(299,1342130966160039973),(300,11275534393),(301,17114734779),(302,940907276308458881702580101149),(306,122060555894874),(307,122060556288090),(309,128653061865529),(310,8523323609692272779417),(313,15503909071),(318,226506643562549),(320,8892299023563110146201),(321,9445602261634725052575),(323,126457259802711),(324,195720317796387),(325,23576045938032805247467550),(326,72846562326918214364504173),(330,14094708658021262073887),(331,14429634650),(332,8633932013241286017178),(335,3615931166055868047401),(336,1085496715363180634),(337,38094646352610753158428316926104708848572721938436),(339,131955757875312),(341,4685981960857706684457),(345,7890619933181898667603600509075460),(346,11215908654132681343016),(347,596752086114817991795497271448),(349,1040442027793653813),(350,856692893937932671975084433427),(351,8707732500335073534116),(352,258938082943955678590207976663591969538596015144427539),(354,1085480772847411358),(356,118488825292100462663024670),(359,77380144857966263704092865),(360,968380035039043737),(361,140200686084279),(362,1805985234970443780),(370,7933000777735735410740),(378,1153061708312854702),(381,1612345298024710191),(385,421962763946136531938058883914973818617860),(392,213860246470686),(398,9445818463006825767088),(401,217708537167902),(407,1144019870952112191),(408,51131653201961),(422,208913316618269),(429,215509513912350),(434,1603410121479520324),(439,139651399532569),(442,13208440770560141221967),(443,3431499763460834820100),(457,3187019),(461,314460346836157933512206548996),(471,869297544702058665),(472,23576414949485369715179550),(482,140203907358911),(488,14429905055),(490,1765480878152605755),(491,113262651236535),(497,114861088332314675914383401),(499,3959881781),(505,38387453497865138430500917),(511,255041944849009797557095907332),(525,102264782405689),(526,178125917454405),(528,1787979085415464964),(531,927844889882189994),(541,9445602264933595422873),(545,112163609419970),(552,633898146676459616869356535982),(553,56831109137904124992277285376623132694),(561,2576101250941131395784070798860322),(565,481917599480193065),(568,8523751527),(569,13208440772759499907141),(585,13154746516),(594,14967038126),(599,8707921675710759395486),(611,50031806054429),(614,139650460008499),(617,229253677752355),(620,11363613214960311894045),(624,208923114561589),(626,8633648244128194723892),(637,7416415369282519769236),(641,1085478024068276335),(642,213861655527428),(653,140203505017025),(655,17114685633),(657,1071985917487825005),(672,945824577541351404649922805790),(684,1396149973036736534),(691,14430101705),(695,1080956278068961333),(697,114861088332314675914383396),(705,188186230592479744849797677060),(707,1044962121573056710),(722,229255355473924),(730,1720444884227907663),(732,4650206287982931116500403031261280622067548164),(735,1711427235585876005),(745,29140413915156),(747,1153061708514386107),(753,127558852731075),(754,990910129481719967),(755,69293758047160790136698516317545922564),(768,3431499766209613889540),(770,8458007468476313027856074497294340),(771,25503285340),(775,8892389112048935887009),(780,3431499763461975801860),(795,1711477822046699592),(800,1373639670742876164),(810,999920077515235481),(814,8670811988390464225443),(821,1040442578087477443),(822,118488824206714809048744001),(824,1058448729051619482),(826,1148539964730384537),(840,1914091971288031279),(845,1058448728514576447),(854,117582129842008784969932846),(855,132507192090782),(857,9445818439364976648345),(859,11806335077677344882717),(869,64685132263725575039074459),(875,167680758104094),(877,126457259802649),(882,131953878499389),(883,128655343566909),(884,140201558548671),(889,886396200846194710691126198302),(900,231453774987314),(907,14362935348),(927,14315177831297999798312),(928,1720571878760570927),(935,140200686051497),(938,3547457),(939,25501802541),(947,8458710699116307389715012967956484),(953,1769974579893338116),(955,3383643),(974,3219755),(982,3416411),(985,3449141),(987,3547445),(990,3449143),(992,3383611),(993,229254751731762),(995,3187007),(1000,169328750534697),(1007,3219781),(1008,3252549),(1010,3187015),(1012,3252551),(1021,3383639),(1024,27985240141),(1030,1720444883556589615),(1032,1085488469965807775),(1034,53175285961242823747539360430483111965),(1037,3449189),(1038,3481957),(1042,11437233557519181594646),(1046,3416427),(1056,3481969),(1059,1711470125196869686),(1070,1400997),(1079,1603340847884378153),(1083,77380144857966262831554733),(1085,1711563576638349353),(1088,59377990434869),(1096,11437553339481406758953),(1098,140753529069728),(1100,1080994768224846021),(1108,1080994768224878794),(1110,1144046262184230998),(1114,132507057873052),(1119,85772108750997),(1121,3984766966688788135956),(1137,108208232837426736717086790),(1141,16108044397),(1159,1071986469458370723),(1163,208914457518133),(1167,1148520721666203814),(1250,115463853326510728799469599),(1253,117661167435830),(1258,7416415369282519769238),(1266,208914457567285),(1270,3383607),(1276,1035949974515966152),(1277,1071985916682657955),(1282,3481959),(1288,199018987479114),(1292,195720318345252),(1297,1085473625820438681),(1298,12886425661),(1301,195719982514212),(1307,3383679),(1313,1153043565163061401),(1317,52178243255090629814032643203130474515),(1321,3416445),(1325,3481897),(1326,9445818464107142906061),(1331,195720653889572),(1332,210015244378174),(1336,56629546909734),(1341,3449209),(1343,3416421),(1345,69826371108920),(1347,3416373),(1354,869297544769233046),(1356,196819494158374),(1365,11363446581224343371796),(1367,23892639749),(1370,13208364209366475923529),(1373,1720444882952658999),(1374,572016532612694076),(1376,3407928),(1377,1080990367828926536),(1381,1144019870682701876),(1388,1720444884227596335),(1392,15385093523612199698485),(1393,1071984270166581411),(1394,8892375605648972603550),(1396,4685914397519326462002),(1398,208913383825461),(1402,58337681405931763935813792),(1407,208914390458421),(1409,13135162773048992120900),(1410,25502244924),(1413,195719647043657),(1417,126451018399804),(1419,486442641329111076),(1421,869297544702009494),(1422,1720444884228071518),(1423,1612420071593664610),(1430,227055728476210),(1436,202317723713616),(1439,140203504705719),(1441,117661167468602),(1443,1603340847884443689),(1448,6174507064),(1449,7248511032),(1455,3137905),(1456,1720444882482896927),(1458,7584055352),(1460,569483248557709473859642834972),(1463,14094177265705657679924),(1465,15435849780),(1466,1085497817224151200),(1469,4685959419219801448470),(1470,59380205002793),(1474,819747498070949940),(1476,132507192058014),(1477,32644797429120939409686569),(1478,15705358435),(1479,1085496718316200105),(1484,195719647174733),(1487,77378779596215884910428319),(1491,8892402629995650359472),(1492,1720444882482815007),(1497,13135541006139197554724),(1500,100616455331999),(1502,905329639316201622),(1504,140202162528446),(1506,1058450378654703779),(1507,1720444883825385566),(1513,13577312606038266601520),(1518,1085498365570457769),(1520,13577312605488510738501),(1521,17114587310),(1526,11437481256048577101871),(1535,77380144655275690619691168),(1541,1144042963648503860),(1543,1085496715564769455),(1544,11363685296194319745077),(1548,23891640325),(1549,1085488469965807776),(1550,3984938117768413618217),(1551,1085497268340482223),(1554,12483739699),(1555,13503521126143666995231),(1557,1044957722989633672),(1558,1144046259230531642),(1560,999920077515530393),(1561,12886278201),(1566,115463336817676664395079716),(1570,140754603040951),(1573,1144046259231064176),(1584,1720444882952609823),(1589,1603340845535633449),(1595,15906611389),(1596,102264782528570),(1598,210021687746687),(1613,25501851693),(1615,195719982325801),(1617,9445602261084432310432),(1619,10403119253),(1622,12765570287405265166362),(1623,104575551798932480008347677),(1628,1459226207484158018),(1629,208914793062453),(1636,13624737989),(1637,208914793013293),(1646,1720444884227678255),(1650,109962437779496),(1651,72846562340429014454632609),(1657,1612349146651091011),(1661,1067459227311104173),(1668,508967238280806456),(1669,104466155413658),(1673,103366643630143),(1675,1153054010657964233),(1676,486442642000461874),(1678,14094370921041806483550),(1685,77077876509566760127430710),(1688,1062978720179380399),(1689,115463853326510728799469615),(1694,842274297670394025),(1699,14094393464882962882622),(1707,968380035307593881),(1708,968387181864665239),(1710,1720444882751512638),(1714,195717969240100),(1719,1720444882751307807),(1730,918840439406518426),(1731,10201014313),(1736,208923317321788),(1739,1085496715766096047),(1740,579387977797812130688010534940),(1741,1414164371814653994),(1749,1040437629546848425),(1750,16108069021),(1752,1071985916682657967),(1754,132507057873117),(1757,195720318345284),(1759,1053968765165625396),(1764,1153061707239137467),(1770,1144046262183968822),(1771,115465033918148490453106719),(1773,1810604),(1781,1144046262184001594),(1783,139654084739124),(1784,10201260084),(1785,15906152610),(1797,869297544769233062),(1798,112163139592379),(1800,7248248888),(1806,869287647083937940),(1807,72846488553457668425375913),(1826,1085494516742807721),(1827,918840439607877802),(1828,869298094726373530),(1844,7583834165),(1846,14094393464882962882654),(1849,60480052199462),(1863,13422485556),(1873,1697892797807788061),(1875,873798943896707223),(1883,1080966173673971770),(1887,139651399532631),(1890,195720250826793),(1895,139652339056713),(1897,1080990367292055616),(1899,14362542132),(1903,117661167517760),(1905,1085489569477435545),(1911,1080992568865448047),(1917,1085488469965807769),(1929,14362935448),(1937,6369414459848786694579663816376346),(1956,208920095703132),(1957,108205576227017358863777844),(1961,126458200129638),(1973,8523323606392395554974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2312359 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f435480eb0045 0x33944a5403b8cc2 0x1c3c388861910f6 0x9c00287570076) (w 0x214453f8a53150e 0xee116804d0e16 0x34c40cc824700e1 0x13641bb407181d6)) (q (w 0x1c4330870f0167 0x16943ab887b137e 0x214453f8a53150e 0x312c4a9870b038e) (w 0x7c11680291166 0x110c45f8548817f 0x17b42328531034a 0x157c2b085e91486))) (q (q (w 0x1cec026803b046e 0x7c014822d017e 0x1984038807c8077 0x21445298092817f) (w 0x14c408540938e16 0xa5c02085e901fa 0x8dc13980970bc6 0x391439d80b90126)) (q (w 0x197a020c22d0c5e 0x9bc0cc813b0406 0x1a140508bc5029a 0x150403883991b5a) (w 0xdcc30985a5137e 0x1c3c38886190992 0x22cc0028989017e 0x34cc14a8a530eae)))) (q (q (q (w 0x2624017897905ae 0x213c0028a3713da 0x104116870b10a2 0xee01d801f0052) (w 0x34c448781f101c9 0x106354808300ae 0x8a02bc7050135 0x198403e804107ce)) (q (w 0x37c4a34093845a 0x30644f287570e22 0x2d4c4288a7f14a6 0xa4049809b8e16) (w 0x62c08382268127 0x4e46648ae50a92 0x8b4072826504ce 0xec00f80928143))) (q (q (w 0x294c54385728127 0x1c2c0e3885114fe 0xa40498953132e 0x87409a40938076) (w 0x178c05040b9845a 0x28611b8273052e 0x4d41238bb90bd5 0x2fe299822d03ee)) (q (w 0x316116822b0bd5 0x543308e1f00f9 0x16ac1238241157a 0x14cc05f832f018a) (w 0x384205fc62f0032 0xa3400a40d180fa 0x16ac1238241157a 0x1aa4197809701c2))))) (q (q (q (q (w 0x289405f80d1171e 0x2b8c6f940bf8c5e 0xb0c37d80b90262 0x314120801503ea) (w 0x2e2431780190a66 0x39a00cc22d043a 0x1c7c53481770aa6 0x1ef451b83a11576)) (q (w 0x230c432885f0162 0x3b7c1c089e516f6 0x272c78982d70206 0x4b2050c07d0142) (w 0x10404b88b50122 0x2e2400c80b90142 0xa411680bf043a 0x24c01d801f0c5e))) (q (q (w 0x87404184ae8033 0x1c446c889890cc2 0x1c2c4288a53000a 0x265c1c0801f045a) (w 0x6600c80290076 0x255438880df16a5 0x270402080430cc2 0x142d287571316)) (q (w 0x1c2c4288a7f14a6 0x270c00f8029045a 0x5a200cc019116e 0x2ecc59c86d9038e) (w 0x1ea43fb87e10092 0x165c12681b90486 0x39a43378b651832 0x215c4208a7f047a)))) (q (q (q (w 0x21445298ccb069a 0xa4237801f8e16 0x664094403b8032 0x914249404187a2) (w 0x43c32c84a5018e 0x52021c2731a62 0x5f46d881570bca 0x9cc44c80430292)) (q (w 0x20e252855e8087 0x12ac6cc82bd0ba5 0x30f438187050a0a 0xd940e38b7d0866) (w 0x215c52d87ad12a2 0x60c1c9884f146e 0x294c1a68a7f1832 0xc42048c70b10a2))) (q (q (w 0x1c0c38285050582 0x71c5be8c3d1aca 0x28dc42b8a5b0f5a 0x214453f8c19109e) (w 0x250a049c3930e16 0x161c0568041052a 0x16c4a586d504e6 0x1e9404885690126)) (q (w 0x165c2d281b90306 0x19bc5b2801f1832 0x215c4208a7f047a 0xd3442789ed146e) (w 0x1c2c4288a531996 0x19cc2cb8b528083 0x18ec73480408123 0x64368803b0052)))))) (q (q (q (q (q (w 0x261c01789768083 0x26040178970812f 0x1fc021896a8143 0x5ea021c0970142) (w 0x27ec13984270496 0x25f44ca898f12da 0x16cc39083990086 0x1a1c0568167052a)) (q (w 0xdcc3d2805b0daa 0x1c442d285690372 0x39a4337801f1832 0x28dc42b884114fe) (w 0xd34002884f13da 0x1c2c4288a531996 0x1b4401d80910052 0xee02082070032))) (q (q (w 0x306430c84d706c9 0x1b444758d910c0e 0x21445298ccb14fe 0x5f467d40418e16) (w 0x1c445486850432 0x21ec68489450d0e 0x1c4430c84c909aa 0x19bc5b28c190136)) (q (w 0x332c53f86d10ade 0x104385885114a6 0xec00c8029045a 0x16c4e286d68083) (w 0x1b6404b86950d26 0x1c1426a89951672 0x36440b686190b4a 0x28dc4f68c191996)))) (q (q (q (w 0x29fc52980051082 0x1c2c4288857109e 0x23ac1038e6916ca 0xec00c80290da2) (w 0xef442340438082 0x547b581fb144a 0x14140b38295015e 0x1e8c10182190622)) (q (w 0xaa402d81c11152 0x184434386950d26 0x132426b8b390db2 0x5b41c486190c02) (w 0x27b460c8ccb0e22 0x29fc5298841146e 0x1c2c4288857109e 0xa4734866f16ca))) (q (q (w 0x10410380190da2 0x2df201dc03b0086 0x1a9a020cc6b00ae 0x20dc5f6858317a6) (w 0xc0c36a4043849a 0x25ec021c2d70086 0x184c0208955005e 0x165473489990cde)) (q (w 0x29fc45b85a516ca 0x213c4f688571082 0x144c58a531996 0xeca02bc70b10a2) (w 0xc1c41287c702ea 0xbc15a897b0f46 0x25543828285025e 0x2e6459c86d90c22))))) (q (q (q (q (w 0x15c26a84d710f6 0x332c388898b0712 0x294c002884113da 0x214442b884f14fe) (w 0x19bc5b2870b1332 0xa400c803b1cd2 0x96c4c340198c26 0xb5c695402980de)) (q (w 0x14dc69887c317c6 0x27944d68c110cc2 0x1aec4cb80590702 0xa44df89890a36) (w 0x2a1c00280270b4a 0x1c2c4288a7f14a6 0x9f2014c02d01c6 0x6201dc989030e))) (q (q (w 0x1a44ca40298052 0x247c1a2816080af 0x10c4b6407183ee 0x164020894700e2) (w 0x15c28d86bb12fa 0x214453f87190c26 0x213c4f688571082 0x16542d283730e16)) (q (w 0x14665834d0e22 0x39a43378b650122 0x29fc5298a87004e 0x38c014870b10a2) (w 0x43200cc019005a 0x9d437f8b89033e 0x1340198ddb04f6 0xa7a013c62d0a66)))) (q (q (q (w 0x25244d0897f0bee 0x26aa014c5370ad2 0xce4a5898108d6 0x17d455a8cf30019) (w 0x19f4165831c8083 0x3bec0c28ddb07ae 0xb3c0cb40439dc6 0x65c6da804d8a66)) (q (w 0x2045cf86ae80af 0x169c33e82cb009a 0x118a026c1971bb6 0x1c44508871f06a6) (w 0x20b451b8dbb10de 0x77c0ed8a7f14a6 0x2a0c0ae8851109e 0x25046df870b1ce6))) (q (q (w 0x644b4896312ca 0x16944a8405980fa 0x1c2c5be88511116 0x6402c807d171a) (w 0x3b8c63e818480b3 0x255c51b8df10e76 0x3a3c4a089ed1122 0xdda038c70b109e)) (q (w 0x2894035839f013a 0x257c038895b1e92 0x2004529888f1bde 0x21643aa884f146e) (w 0x1c2c4288a7f193e 0x644b1894112d2 0x1cec02b406b86a2 0x15c02882e480af))))))) (q (q (q (q (q (q (w 0x16e2038c3d10d5e 0x2dbc1cf821f1d46 0x1ac038895b144a 0x18f41a8889112ae) (w 0x21044478def00b2 0x327c42c875513da 0x1d044a0885114fe 0x28144278a37016e)) (q (w 0x2dcc4b1870b10ae 0x52035c9690032 0x345c60d82410c1e 0x1fe39d822d043a) (w 0xe6439d81851be1 0xb8c17083fe8103 0x2044ab8b851752 0x1fc6ae85370f86))) (q (q (w 0x21447478959111e 0x1d2040c84f146e 0x166408f81cb1a16 0x22d45a883990b2a) (w 0x179c0a083851d46 0x223c040895b16c2 0x25044288a7f193e 0x213c51b80b70e82)) (q (w 0x25a43858857140a 0x22c2af408192b2 0x11143438a5d1c1a 0x1c431c8b851e96) (w 0x258c5b9873b009a 0x1c642b8a050032 0x159c00a83c7181d 0x16cc2dc409787a2)))) (q (q (q (w 0x3d2c55d8ea30062 0x25c4ab8acb00da 0x27b4420888f0c7a 0x25044288a7f193e) (w 0x213c51b80b70e82 0x25a43858857140a 0xe14263403192b6 0x213c51b86ad0306)) (q (w 0x27e4133406d8e16 0x1b404bc22d046e 0x257c038895b0062 0x1d0403589590102) (w 0x20045028a37193e 0x214442b884f14fe 0x2dcc4b189410e16 0x646f7888f12d2))) (q (q (w 0x194031403180b2 0x18c03f8f5280c7 0x253c4c281c7187a 0x1961ee86d1000a) (w 0x14dc3e182dd0545 0x1fc011406b8bea 0x1be412082c480e3 0x87408f86af04ca)) (q (w 0x1c431c80230103 0x2814002806b045a 0x213c3fd8a3710ae 0x2d1c330873b155e) (w 0x1612011c85114fe 0x21420e81710842 0x16cc3f287e10e42 0xd343b381830486))))) (q (q (q (q (w 0x143d6846f00e2 0x28ac4008a530eae 0x84a038ca7f038e 0xe4c3d284ab0002) (w 0x1d5c1a681830372 0x8b40404001838e 0x18e44cd8d650002 0x1984011898100e2)) (q (w 0x294c31e81c7168e 0x1cec1ee86d1000a 0x20042fa8a05016e 0x28dc53f8aaf00ca) (w 0x214442b8a5b109e 0x1fc67240018e16 0x44a2894b00d6 0x1403285f5016e))) (q (q (w 0x28dc42b8a0514b6 0x29fc557884f0ff6 0x152000c70b10a2 0x30f4031822d1b2e) (w 0x144a78985038e 0x213c51b885714b6 0x1c2c4288a7f155e 0x8e00083dd0da2)) (q (w 0x1bdc37c852d0589 0x8b2031c73b0d5e 0x171c2f385ed069a 0x294c3ab8167033e) (w 0x70c176860480cb 0x2864388814106ee 0x18c33088b516a6 0x19435780570c72)))) (q (q (q (w 0x8c2fa80b71002 0x215c502873b0002 0x29fc557884f146e 0x1c2c4288a530eae) (w 0x253c1988aec8003 0x307c10540239326 0x8b410e811f04ca 0x19844be898f00d6)) (q (w 0x29fc0e38b470ae6 0x15e0028a8714a6 0x179c188873f0d6d 0x252c4a38b6115da) (w 0x1b4402b8a530eae 0x15e2fa80b70e82 0x25b44878c1f02f5 0x1d9c0b382950d5e))) (q (q (w 0x15cc330897d04ba 0x2a1c53f81c7168e 0x1965298757000a 0x9741c0821f0ecd) (w 0x15c0328945128e 0x281400280010046 0x1fec4f68a3710ae 0x2abc42c8755109e)) (q (w 0x2144529875714fe 0x7a000c0190e16 0xddc0c1823d0126 0x2d940e3887b09b2) (w 0x1d5c4dd894f0cde 0x1a1c0ac8e488047 0xbfc0208dd506e6 0x152406485d31556)))))) (q (q (q (q (q (w 0x17d45be8661155e 0x8b40e38a2b0862 0x29fc5578a8700d6 0x17d405b80051bd6) (w 0x376c0c540419002 0x7440bd80a5057e 0x16cc6ea809f1aae 0xd343b38167052a)) (q (w 0x37ac5298757155e 0x17d45be8661000a 0x29fc0e38a2b0862 0x391a02bc47112a6) (w 0x99c12583b703c2 0x8b402ac23700aa 0x281402088ad00ae 0x1fec4f68a3710ae))) (q (q (w 0x254c0028deb109e 0x2abc000802308e2 0x214453f8a53150e 0x16431e80310e16) (w 0x1b405940418032 0x71c0208ed315da 0x11c43a0880112a6 0x16431e80010046)) (q (w 0x28dc42b8a05150e 0x1d5c53f8aaf109e 0x64385885114a6 0x9410940018062) (w 0x2343ac87a50866 0xd343e181b90486 0x294c43d87570a6e 0x71c5158a670bea)))) (q (q (q (w 0x18e4031402394fe 0x96116807f043a 0x18c23a83d111c5 0x1341098639134a) (w 0x8c0dc89af0f4a 0xf7439d8025069a 0x2abc42b8a0514b6 0x21ec002898b0eae)) (q (w 0x2d1c3308a2b14a6 0x25540e38a671386 0x1c2c4288a7f137a 0x44aa81c7008e) (w 0x214453f8a53150e 0xc402c80190e16 0x2f7440886ae8003 0x65c6da82208047))) (q (q (w 0x183c65140258e76 0x2862018c55f094a 0x19c0e0885d0a46 0xd041688031024a) (w 0x26e2020c025059a 0x6445589630152 0x25a42d289c0808f 0x1c8468986e6809b)) (q (w 0xdcc3b385b3178e 0x15243598ca7009a 0x98c30c8373029e 0x28645cc87110862) (w 0x281451b8aaf1b76 0x215c4278a7f14a6 0x2d4c385859510a2 0x2e3439d8001008e))))) (q (q (q (q (w 0x3832023c07d0032 0x2692026c6b30312 0x15ac2b4893f0112 0x2f7458f80ce80af) (w 0x5e404140598a66 0x13639d804c80c7 0x6941c7808b16e9 0x1b6a032c8b50b52)) (q (w 0x13449c870b0146 0x11c0008005130a 0x1c600c89bd12c6 0x339c12081e10211) (w 0xa843578265001e 0x1c4428400f843a 0xe6c6b740718e16 0x17d405b88010bce))) (q (q (w 0x131a03fca531936 0x2814428807f06fe 0x1c2c4278a3710ae 0x1c44131860a80ff) (w 0x1340df40818cf2 0x1fc38580a312b2 0x30c12984148107 0x1cec4c089710682)) (q (w 0x31e44bf4085859a 0x92c72340899446 0x22e5d384510a62 0xe64042808900ca) (w 0x16cc14a86af0e42 0xd3403585e702ce 0xb3439d807f0106 0x2dc3fd89ed0146)))) (q (q (q (w 0x213c51b8857140a 0x214453f8a530102 0x1c5a032c5f50e16 0x2d0a041c70b0146) (w 0x25c0418005001e 0x29fc5578065045a 0x6438588510146 0x11c00082cd0e76)) (q (w 0x941b7400f80e2 0x13449f856b135e 0x792032c0051316 0x1f045968b0b0a7a) (w 0x9543da87af103a 0x404064807505f2 0xc1c06d81e31c3a 0xdcc1cc898b0ab2))) (q (q (w 0x288c026897b184a 0xb4435981a70312 0x944d2856d127e 0x1943dd8057135e) (w 0x18f400082cd0e76 0x22dc03885f5008e 0x3b3a026c00f12d2 0x8b401189a5012e)) (q (w 0x64023800f009a 0x128c2c2400f8002 0x309c51b81270cda 0x16c43858a83109e) (w 0x1f0c5b482dd011a 0x114210821f0746 0x29ec0e18a370eaa 0x1c2c2b9884f10b2)))))))) (q (q (q (q (q (q (q (w 0x2c1400287ad14fe 0x6e454383811822 0x1e0c00388370486 0x279433b834d05aa) (w 0x1b4452987571156 0x8e00c89631326 0x8740a086af0221 0x19dc2ca802306ee)) (q (w 0x2bb44c289b90cc2 0x14582875713ca 0x264c1c088ab14a6 0x26f4560801912c6) (w 0x5ea011c00f0032 0x1abc68e896d0186 0x179c0b385b3052a 0x1ac1a68995131e))) (q (q (w 0x1b44ad897d0b4a 0x2043fd89ed00fe 0x21444008a7f14a6 0x28142fa80b70e82) (w 0x1c2c4278a3710ae 0x1ea440a8b50808b 0x1d043b38087070a 0x2aa023c5f5016e)) (q (w 0x5ac1d28ea30c82 0x20442c8755008e 0x20042fa8a7f14a6 0x215c502874110a2) (w 0x11e385884f146e 0x904390869b0029 0x87415082650b56 0x142d2897d132a)))) (q (q (q (w 0x114116804712b6 0x28dc42886d1040e 0x79a022c70b109e 0x2342268a7105f6) (w 0x14dc26987c305ae 0x215c50288510bea 0x1abc061404d8e16 0x25ec06083d102f6)) (q (w 0x10843e182d705de 0x1344d785730386 0xd3400382430f2e 0x29fc0408a87040e) (w 0x144c583810bea 0x214452989e50cee 0x30c00a40578e16 0x924357824112f6))) (q (q (w 0xa841bb821d04ca 0x262c33b859500ae 0x140af89e515da 0x20402289691332) (w 0x29fc5298a87155e 0x8c2fa870b10a2 0x3e0008019001e 0x27c6ea83af02f5)) (q (w 0x8e0b385b3052a 0x1ea402d86d5015a 0x15a412681b91352 0x2104103801f0122) (w 0x213c4f68a3710ae 0x37ac3ab8a7f155e 0x26f47348ed3000a 0x294c3378711029e))))) (q (q (q (q (w 0x26ec5b2870b10a2 0x5f44fd80ae803f 0x1e8c10182190a0a 0x1b64343805b1152) (w 0x5b430084c91672 0x1c440a7801f06ee 0x39a43378b651da6 0x81c4dd89bd1372)) (q (w 0x213c51b88571082 0x146f58a530eae 0x214453f8aaf0b4a 0x8c3b3401f8e16) (w 0x2abc035834d0446 0x37ac529875714fe 0x8e2fa80b7000a 0x1f0c6eb844d0119))) (q (q (w 0x1d9c0c182430566 0x28dc42b8a05150e 0x294c3ab884f0ff6 0x1c2c42888010bea) (w 0x80c04a80f2808b 0x69c56189d51d4e 0x70415385690cba 0x1c446ea84d90cc2)) (q (w 0x1141c4824916a2 0x26fc5438a53115a 0x29fc55785a508e2 0x1c2c42880051bd6) (w 0x26fc011822d00aa 0x28dc42b8a0508e2 0x37ac42787fb13da 0x29fc55785a5000a)))) (q (q (q (w 0x8e00f870b10a2 0x70c0a780530c31 0x2b8453387111732 0x1d5c53f866f16ca) (w 0x17d4385885114a6 0x11c0118ed2808b 0x2abc00f80451386 0x37bc385885114fe)) (q (w 0x640008207001e 0x25d429b8c1c8003 0x261403c812b1352 0x3b1440f87b70fa2) (w 0x1f45c680e3129e 0x24e2007c06f1372 0x554511899f0ada 0x264a007c3c5001e))) (q (q (w 0x1bc03e800f1102 0x169428f89b8801f 0x1c2c73488511326 0x3e455800f1376) (w 0x24a438a85951df5 0xdec3848b8b10ca 0x25aa00fc5f505b2 0x24bc60e80390686)) (q (w 0x17d4014801f128a 0x15ac071853700de 0x96c019401f84b6 0x3c03c806f003e) (w 0x19d200fc06f00fa 0x2ec3748be30a5a 0x3c4c0d383471446 0xb403c801f02aa)))))) (q (q (q (q (q (w 0x384200fc0010032 0x2bfc4d54023944a 0x16fc3e18537131e 0x17d453f8a531432) (w 0x1bc01680e31582 0xa42eb80228053 0x1bc39a801f00fa 0x64000802d001e)) (q (w 0x8e43378ae0803f 0x1f0c1768d908047 0x23ac305802d14a6 0x8c6228a7f0bea) (w 0x2abc02289ad0a6e 0xb400780e314fe 0x439c801f0032 0x1144c440299582))) (q (q (w 0xce53f8005155e 0xa42e28dc91582 0x4016800f0e72 0x8a014c01f0032) (w 0x26b409f8573039a 0x19dc12183e3009a 0x265c00389e50f2e 0xd3402280330eae)) (q (w 0x29fc5298a87155e 0x7c014870b10a2 0x4071802d001e 0x355c49f40018032) (w 0x3e39d808a800f 0x1c2200cc6790ee5 0x70c2198421011a 0x2c2c30586090486)))) (q (q (q (w 0x5e46ac401f9036 0x26403d40239636 0x16d42294029845a 0x4ea019ca370ff6) (w 0x7bc00a8299012a 0x4a01cc21d03e6 0x18c1da802308c2 0x45c61586548047)) (q (w 0x14cc319804b0196 0x67407881ac808b 0x11e3388015048e 0x115c22d83d70025) (w 0x48c16881a88027 0xfc03b404d80ee 0xa94276815a807f 0x8842b380590d9e))) (q (q (w 0xb3439d802517ba 0x219c270865a80a7 0x104114881d10ba 0x11140338a9903ae) (w 0xb3414186af0062 0x106c19c89390e76 0x96401181151046 0x1dc01f8281009e)) (q (w 0x2c4a018c0010642 0x24cc018826b08e6 0x4541bd882300a6 0x96401185f50836) (w 0xc8414083391272 0xfc03b873b0466 0x9e434140238002 0x4c15b80cf09da))))) (q (q (q (q (w 0x6fc29980250442 0xc8403b828104b2 0x401f80230002 0x17cc63b8ba68047) (w 0x69c1eb852d112a 0x403b8a230d66 0x1c72012c73b059a 0xc64388f130a06)) (q (w 0x24ec33086af001d 0x4542d28165076a 0x1cec09182cd0506 0x3e19c88870642) (w 0x16ac2d6822d1a2d 0x17d400780311e26 0x9449a873b00ee 0x419c81230352))) (q (q (w 0x6a40128939127e 0x8c00083390246 0x9639d8042801f 0x942ca8c0b09c9) (w 0x1dc2b4895d1df6 0x44b4802312be 0x8b45214025801e 0x25a401285ab0b5a)) (q (w 0x1cec011800f12be 0x45c2d48044804b 0x1dc747802b0c66 0x30cc007802312be) (w 0x3b5a012c001004a 0x3e0128023001e 0x3c000815100ed 0x4007802d0352)))) (q (q (q (w 0x17cc63b824e801f 0x1d429682cb10ee 0x46406b8b89002a 0x9c0c480510236) (w 0x1cec19081a717fe 0x403b800f1c8a 0x1dc72280ed1b0e 0x3a011c00f0002)) (q (w 0x401180770462 0x8e1028d84801f 0x3182012c1230001 0x64c03a40278b6e) (w 0x11140c680170132 0x81c4dd86f30516 0x32e4306402b845a 0xbf43da881d0c16))) (q (q (w 0x1f84015800b0386 0xdd43a080270646 0xb64002882310e2 0x17d44b38deb0dca) (w 0x3c4e189a31376 0x26436580468017 0x22cc4b385a5137e 0x36c400a402b801e)) (q (w 0x39b438e80990d0e 0xac438402d845a 0x268c116819b005a 0x24f402689ad0ad2) (w 0xed400789670672 0x8a015c00100ee 0x16ac0778e0d15ea 0xc8400583b50056))))))) (q (q (q (q (q (q (w 0x6840cd804b064e 0x15a44d184fb0192 0x69c03b804d135a 0x259c0008339127a) (w 0x62005c00f1386 0xf544328917069a 0xfcc57487090d42 0x14dc2d685f505b2)) (q (w 0x106400d8ea68033 0x294c4008d91001a 0x3612006c00f14fe 0x11140538017003a) (w 0x1ff4438855b013e 0x5e29b85ad01b6 0x1f0c17582e90019 0x6475b83b5002e))) (q (q (w 0x22cc4e1800b0a6e 0x2ef402589bb0bea 0x6840d384fb0336 0x1344d685691346) (w 0x1dc4b38339127a 0xea005c00f0002 0x2cfc29b88eb0042 0x1344d6800b01c6)) (q (w 0x403b8339127a 0x259c012800f12ce 0x26400a400b801e 0xeec5e0400d843a) (w 0x4c0338146802b 0x48c03b8237042a 0x18540db828a8027 0x9c2da85510c36)))) (q (q (q (w 0x208c438871d101a 0x1a3461688ad000a 0x1dc180800f0026 0x38c00083370016) (w 0x70c0a28a988027 0x299c2a785390a76 0x219c40d87090d22 0x17d4337891710ca)) (q (w 0x14411821b135e 0x262c26688b7127e 0x2c03b83010026 0x38c0008339066e) (w 0x66238800a8027 0x8b4006cd3d0019 0x6c01c8e0a8037 0x48c1da8321045a))) (q (q (w 0x4e00080770026 0xb4419c8011127d 0x69c08e40118246 0x48c45681130e72) (w 0x19bc596827c8037 0x1d3c4c584cd0bea 0x48c007801b0a6e 0x1dc00c80110026)) (q (w 0x1a008c00b0002 0xbc458b4007802a 0x5cc432871105d2 0x26bc29b85f50cde) (w 0x4400c800705a6 0x403b83390026 0xc6f740078016 0xca003c00f000e))))) (q (q (q (q (w 0x2f46cd80090e36 0x1747918257039e 0x1b6436a80490d16 0xbf40e481c300b6) (w 0x1e843f480db0192 0x2ef427d87a30fea 0xc44043832306b6 0x206c3d987c11ea6)) (q (w 0x15a42da8cdd004e 0x20f4438886510be 0x7b416c80051976 0x69c19b83dd130a) (w 0x1dc09182d11352 0x44b183391272 0x2600580070cde 0x351c56c85b70761))) (q (q (w 0x21c436a85b5005a 0x26e477785a5107a 0xd4433789a91156 0x8b4006822d043a) (w 0xed4168830107ba 0x392400e80d2801b 0x1c444dc8373178a 0x66c00b8a530b4a)) (q (w 0x2ef402584fb0342 0x69c4b188ab001e 0xa1c1da82d11352 0x3c3378009001a) (w 0xb444d483210016 0x258c09183391272 0x26003800100ee 0x2f8c17a81ab0729)))) (q (q (q (w 0xb4c21d8ca3058e 0x1ce459f83c1047e 0x24e40d38009137a 0x1c4b181230672) (w 0x3c000832100ee 0x9cc1eb80f4800f 0x41908077000e 0x2e12889ac8013)) (q (w 0x26ac581868b17c1 0x461d58d6e801b 0x7c0e785fb1495 0x4e3ce881b06f6) (w 0x376c17e80cd0c21 0xa2200ac2550392 0x4c0908f230386 0x44164879d002a))) (q (q (w 0x1f04006863d0052 0x217c66e881b0f66 0x32ec41e887110ca 0x266c002837b0cde) (w 0xc0445180a101b2 0x3c003802f0016 0x2cb42a68b1c801b 0xb6442f85f710e2)) (q (w 0x25fc31b89a1000a 0x162b4800f11d6 0xdec55e83991b55 0x15a4017897f0cde) (w 0x3400280290b5a 0xaec091802f0016 0x1dc004800f000e 0xf46f840058002)))))) (q (q (q (q (w 0x257c74780070c62 0x9042948c308017 0x1b62006c22d04da 0xe6c1068d5d16be) (w 0x1f8c27980491766 0x6e4030826d0fee 0x326c0d985990b2e 0x19bc0078a7f14a6)) (q (w 0xc8403b800d08de 0x165c0dd4011800e 0x4e00781b30e22 0x54c68c80370af9) (w 0x560dc8597195a 0x32ba00bc05f031d 0x1ddc00b80150b32 0x4c432885f1036))) (q (q (w 0x9c6ae82c90fbe 0x4441e88710b6a 0x14dc237866f0556 0xc8403b800d0b5a) (w 0x12b4335400d800e 0x7f47068ea70882 0x2a54705808f037a 0x1dc190800d12b2)) (q (w 0x3c4b3888f000e 0x3a3c12c81a701da 0x24002895f0016 0xaec75f40058002) (w 0x40028969135e 0x1c03480070012 0x140d48000800b 0x260078def000f)))) (q (w 0xe00480070005 0x30cc01a80b500e5 0x14003800100ee 0x3001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h60 h61 h62 h64 h106 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2312359 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,Z945,Z1626,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z294 7),Z3900,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1116 7),Z1826,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1322,(R u7 Z1976 7),Z2911⟩,⟨⟨(R u71 Z720 71),Z4080,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 Z1494 62),(R Z2300 u61 61),Z3443⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u1 Z1650 1),Z2639⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),Z1860,Z2823⟩,⟨⟨Z590,Z4007,Z590,Z590⟩,Z1375,Z2023,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,Z1541,(R u112 Z2359 112),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R u106 Z1730 106),Z2704⟩,⟨⟨(R u65 Z396 65),Z3943,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,(R Z1900 u69 69),Z2846⟩,⟨⟨Z633,(R Z4032 u90 90),Z633,Z633⟩,Z1406,(R u122 (R u106 Z2160 106) 122),Z3318⟩,⟨⟨Z845,Z4161,Z845,Z845⟩,Z1567,(R u112 Z2412 112),Z3589⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1073 6),Z1783,Z2753⟩,⟨⟨Z486,Z3961,Z486,Z486⟩,(R u57 Z1231 57),(R u70 Z1940 70),Z2891⟩,⟨⟨(R u70 Z677 70),(R Z4054 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3376⟩,⟨Z907,Z1592,(R u112 Z2470 112),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1632,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z301 71),Z3904,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),Z1837,Z2807⟩,⟨⟨Z555,Z3989,Z555,Z555⟩,(R Z1345 u59 59),(R u71 Z1991 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1500 62),Z2317,Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3791,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,(R u65 Z1670 65),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R Z1874 u5 5),Z2833⟩,⟨⟨(R Z602 u5 5),Z4015,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1380,(R u112 Z2042 112),Z3257⟩,⟨⟨Z786,Z4126,Z786,Z786⟩,Z1549,(R u112 (R u106 Z2368 106) 112),Z3550⟩⟩,⟨⟨⟨Z163,Z3837,Z163,Z163⟩,Z1043,Z1752,(R Z2721 u61 61)⟩,⟨⟨Z421,(R Z3947 u90 90),Z421,Z421⟩,Z1202,Z1905,Z2855⟩,⟨⟨(R u6 Z648 6),Z4036,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1423 u90 90) u124 124),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3325⟩,⟨(R u50 Z863 50),Z1572,(R u112 Z2416 112),Z3599⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3878,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),Z1794,(R u50 Z2760 50)⟩,⟨⟨Z499,Z3969,Z499,Z499⟩,Z1270,(R u70 Z1947 70),Z2899⟩,⟨⟨(R u7 Z691 7),(R Z4062 u90 90),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1476 u89 89) u125 125),(R u60 (R u44 Z2231 44) 60),Z3384⟩,⟨Z921,(R Z1610 u64 64),(R u112 (R Z2482 u108 108) 112),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z973 u52 52),Z1636,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),(R Z3908 u90 90),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R Z1847 u108 108),Z2813⟩,⟨⟨Z567,Z3995,Z567,Z567⟩,Z1353,(R u71 Z1999 71),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z735,Z4093,Z735,Z735⟩,(R (R Z1529 u90 90) u126 126),(R (R Z2327 u105 105) u125 125),Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1693,Z2683⟩,⟨⟨(R u1 Z370 1),Z3930,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1178,Z1881,Z2837⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1386,(R u112 Z2051 112),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z800 1),Z4134,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1555,Z2396,Z3564⟩⟩,⟨⟨⟨Z190,Z3859,Z190,Z190⟩,(R Z1053 u69 69),Z1768,Z2729⟩,⟨⟨(R Z447 u42 42),Z3951,(R Z447 u42 42),(R Z447 u42 42)⟩,Z1212,(R u6 Z1915 6),Z2859⟩,⟨⟨(R u70 Z661 70),Z4043,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u44 Z2175 44),Z3333⟩,⟨(R (R Z895 u90 90) u114 114),Z1578,Z2421,Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1800,(R u50 Z2766 50)⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,Z1280,Z1952,Z2903⟩,⟨⟨(R u7 Z700 7),Z4067,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1480 u89 89) u125 125),Z2276,Z3390⟩,⟨Z928,Z1617,(R u112 (R Z2486 u108 108) 112),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1640,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3912,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R Z1851 u108 108),Z2818⟩,⟨⟨(R Z578 u108 108),Z4003,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),Z3211⟩,⟨⟨(R u112 Z769 112),Z4101,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1534,(R u62 Z2339 62),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),(R Z1715 u42 42),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3938,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1187,Z1889,Z2841⟩,⟨⟨Z622,Z4026,Z622,Z622⟩,(R u60 Z1391 60),(R u57 Z2078 57),(R u112 Z3300 112)⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,(R Z2404 u48 48),Z3572⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3864,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1065 6),Z1775,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z468 u90 90),Z3955,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 Z1223 57),(R u6 Z1924 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z4049 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,Z2185,Z3352⟩,⟨Z900,Z1585,Z2427,Z3619⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3896,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u44 Z1810 44),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z516,Z3981,Z516,Z516⟩,(R Z1292 u58 58),(R u7 Z1968 7),Z2907⟩,⟨⟨(R u7 Z706 7),Z4073,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,Z2283,Z3415⟩,⟨Z935,Z1622,(R u57 (R u50 Z2496 50) 57),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,Z947,Z1627,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z295 7),Z3901,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1828,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1327,(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 Z1496 62),(R Z2301 u61 61),Z3446⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,Z992,(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),Z1863,Z2824⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,Z1376,(R Z2033 u48 48),Z3245⟩,⟨⟨(R u112 Z778 112),Z4109,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1543,(R u106 Z2360 106),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R Z1742 u114 114),Z2706⟩,⟨⟨(R u65 Z399 65),Z3944,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R Z1901 u69 69),Z2847⟩,⟨⟨(R u6 Z638 6),Z4033,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,(R u106 Z2161 106),Z3319⟩,⟨⟨(R u50 Z854 50),Z4164,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1569,(R u112 Z2413 112),Z3591⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),Z1784,(R u50 Z2754 50)⟩,⟨⟨Z490,Z3962,Z490,Z490⟩,(R u57 Z1232 57),(R u70 Z1941 70),Z2895⟩,⟨⟨(R u70 Z679 70),(R Z4057 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3378⟩,⟨Z913,Z1598,(R u112 Z2471 112),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,Z956,Z1633,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3905,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),Z1838,Z2808⟩,⟨⟨Z556,Z3990,Z556,Z556⟩,(R Z1346 u59 59),(R u71 Z1993 71),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4089,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,(R (R Z2323 u105 105) u125 125),Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,(R u65 Z1673 65),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3927,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1170,(R Z1875 u5 5),Z2834⟩,⟨⟨Z609,(R Z4016 u90 90),Z609,Z609⟩,(R u60 Z1382 60),Z2043,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z792,Z4127,Z792,Z792⟩,Z1550,Z2382,Z3551⟩⟩,⟨⟨⟨Z187,Z3839,Z187,Z187⟩,Z1045,Z1754,(R Z2722 u61 61)⟩,⟨⟨Z424,(R Z3948 u90 90),Z424,Z424⟩,Z1204,(R u6 Z1909 6),Z2856⟩,⟨⟨(R u6 Z650 6),Z4038,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u90 90) u124 124),Z2170,Z3327⟩,⟨Z866,Z1573,(R u112 Z2418 112),Z3602⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3879,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1795,(R u62 Z2761 62)⟩,⟨⟨Z501,Z3970,Z501,Z501⟩,Z1271,(R u70 Z1949 70),Z2900⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1477 u89 89) u125 125),(R u60 (R u44 Z2233 44) 60),Z3385⟩,⟨Z924,(R Z1612 u64 64),(R u112 (R Z2483 u108 108) 112),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z975 u52 52),Z1637,Z2594⟩,⟨⟨(R u71 Z310 71),Z3909,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),Z1848,Z2814⟩,⟨⟨(R Z575 u108 108),Z3996,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1356,(R u71 Z2000 71),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,(R (R Z1530 u90 90) u126 126),(R (R Z2328 u105 105) u125 125),Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,(R u50 Z1696 50),Z2692⟩,⟨⟨(R u1 Z373 1),Z3931,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1181,Z1883,Z2838⟩,⟨⟨Z616,Z4020,Z616,Z616⟩,(R u60 Z1388 60),(R u112 Z2054 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1558,Z2398,Z3566⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3860,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1056 u69 69),Z1769,Z2736⟩,⟨⟨(R u106 Z451 106),Z3952,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1213,(R u6 Z1918 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R u44 Z2177 44),Z3335⟩,⟨(R (R Z896 u90 90) u114 114),Z1579,Z2422,Z3614⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u44 Z1801 44),(R u62 Z2767 62)⟩,⟨⟨Z507,Z3978,Z507,Z507⟩,Z1283,Z1958,Z2904⟩,⟨⟨(R u7 Z701 7),Z4068,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2278,Z3403⟩,⟨Z929,Z1619,(R u112 (R Z2487 u108 108) 112),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3913,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),Z1852,Z2819⟩,⟨⟨(R Z579 u108 108),Z4004,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z3231⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,Z1535,(R (R Z2351 u42 42) u48 48),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1720,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u1 Z383 1),Z3939,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1189,Z1890,Z2843⟩,⟨⟨Z625,Z4027,Z625,Z625⟩,(R u60 Z1393 60),(R u57 Z2080 57),(R u112 Z3310 112)⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,(R u112 Z2409 112),Z3574⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),Z1777,(R Z2750 u125 125)⟩,⟨⟨Z474,Z3956,Z474,Z474⟩,(R u57 Z1225 57),(R u6 Z1925 6),Z2887⟩,⟨⟨(R u70 Z673 70),(R Z4050 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R Z2196 u59 59),Z3372⟩,⟨Z902,Z1586,Z2434,Z3620⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3897,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),Z1812,Z2782⟩,⟨⟨Z519,Z3982,Z519,Z519⟩,(R Z1293 u58 58),(R u7 Z1971 7),Z2908⟩,⟨⟨Z709,Z4076,Z709,Z709⟩,(R u62 Z1488 62),Z2289,Z3417⟩,⟨Z937,Z1623,(R u57 (R u50 Z2497 50) 57),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R u1 Z10 1),(R u1 Z10 1)⟩,Z950,Z1628,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z296 7),Z3902,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),Z1831,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u44 Z531 44),Z3987,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1336,(R u7 Z1978 7),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z723 71),Z4084,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1497 62),(R Z2302 u61 61),Z3467⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z993,(R u1 Z1658 1),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),Z1866,Z2829⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,Z1378,Z2038,Z3246⟩,⟨⟨(R u112 Z781 112),Z4112,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1544,(R u106 Z2362 106),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,Z1746,Z2707⟩,⟨⟨(R u65 Z405 65),Z3945,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R Z1902 u69 69),Z2849⟩,⟨⟨(R u6 Z641 6),Z4034,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,(R u122 (R u106 Z2162 106) 122),Z3320⟩,⟨(R u50 Z858 50),Z1570,(R u112 Z2414 112),Z3593⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),Z1786,(R u62 Z2755 62)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2896⟩,⟨⟨Z682,(R Z4058 u90 90),Z682,Z682⟩,Z1462,(R (R Z2221 u108 108) u123 123),Z3380⟩,⟨Z916,Z1604,(R u112 Z2475 112),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,Z1634,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3906,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),Z1841,Z2811⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,(R Z1347 u59 59),(R u71 Z1994 71),(R u62 Z3178 62)⟩,⟨⟨(R u71 Z730 71),Z4090,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,(R (R Z2325 u105 105) u125 125),Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,(R u65 Z1679 65),Z2679⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3928,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1174,Z1879,Z2835⟩,⟨⟨Z610,Z4017,Z610,Z610⟩,(R u60 Z1384 60),(R u112 Z2045 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4128,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1552,Z2394,Z3560⟩⟩,⟨⟨⟨Z188,Z3854,Z188,Z188⟩,Z1048,Z1760,(R Z2724 u61 61)⟩,⟨⟨Z433,Z3949,Z433,Z433⟩,Z1207,(R u6 Z1912 6),Z2857⟩,⟨⟨(R u6 Z651 6),Z4039,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1425 u90 90) u124 124),(R u44 Z2171 44),Z3328⟩,⟨Z872,Z1575,Z2419,Z3606⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3880,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),Z1798,(R u62 Z2762 62)⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,Z1274,(R u70 Z1950 70),Z2901⟩,⟨⟨(R u7 Z695 7),Z4064,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R u60 (R u44 Z2243 44) 60),Z3386⟩,⟨Z925,(R Z1613 u64 64),(R u112 (R Z2484 u108 108) 112),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z976 u52 52),Z1638,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3910,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R Z1849 u108 108),Z2815⟩,⟨⟨(R Z576 u108 108),Z3997,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1365,(R u71 Z2002 71),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R Z761 u48 48),Z4097,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1532 u90 90) u126 126),Z2329,Z3501⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,Z1004,(R u50 Z1699 50),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u1 Z376 1),Z3932,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1184,Z1884,Z2839⟩,⟨⟨Z618,Z4022,Z618,Z618⟩,Z1389,Z2060,(R u112 Z3298 112)⟩,⟨⟨(R u1 Z806 1),Z4136,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1561,Z2399,Z3568⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3861,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,Z1773,Z2742⟩,⟨⟨(R u106 Z454 106),Z3953,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1214,(R u6 Z1920 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1434,(R u44 Z2179 44),Z3339⟩,⟨(R (R Z897 u90 90) u114 114),Z1581,Z2424,Z3615⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),Z1803,(R u62 Z2768 62)⟩,⟨⟨Z510,Z3979,Z510,Z510⟩,Z1286,(R u7 Z1965 7),Z2905⟩,⟨⟨(R u7 Z703 7),Z4071,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2280,Z3408⟩,⟨Z931,Z1620,(R u57 (R u50 Z2490 50) 57),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z984,(R u1 Z1647 1),Z2626⟩,⟨⟨Z315,Z3914,Z315,Z315⟩,(R u71 Z1150 71),Z1854,Z2820⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,(R Z1373 u123 123),Z2011,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u112 Z772 112),Z4104,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1537,(R u112 (R u106 Z2356 106) 112),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u106 Z1721 106),Z2700⟩,⟨⟨(R u1 Z386 1),Z3940,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1191,Z1892,Z2844⟩,⟨⟨(R Z627 u69 69),Z4028,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1394 60),(R u57 Z2081 57),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u65 Z830 65),Z4157,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1565,(R u112 Z2410 112),Z3575⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),Z1778,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z477,Z3959,Z477,Z477⟩,(R u57 Z1226 57),(R u70 Z1935 70),Z2888⟩,⟨⟨(R u70 Z674 70),(R Z4051 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2214,Z3373⟩,⟨Z903,Z1587,(R u112 Z2464 112),Z3632⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3898,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1105,(R u44 Z1817 44),Z2783⟩,⟨⟨Z521,(R Z3983 u90 90),Z521,Z521⟩,(R Z1294 u58 58),(R u7 Z1973 7),Z2909⟩,⟨⟨(R u71 Z714 71),Z4077,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1490 62),(R Z2297 u61 61),Z3425⟩,⟨Z939,Z1624,(R u57 Z2499 57),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,Z1629,(R u50 Z2548 50)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),Z1832,Z2806⟩,⟨⟨Z554,Z3988,Z554,Z554⟩,(R Z1344 u59 59),(R u71 Z1988 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 Z1499 62),Z2304,Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3789,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,(R u1 Z1659 1),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3921,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,Z1869,Z2832⟩,⟨⟨(R Z601 u5 5),Z4014,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1379 60),(R u112 Z2039 112),Z3247⟩,⟨⟨(R u112 Z784 112),Z4123,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1547,(R u112 (R u106 Z2366 106) 112),Z3547⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,Z1041,Z1749,Z2713⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,(R Z1903 u69 69),Z2850⟩,⟨⟨(R u6 Z642 6),Z4035,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,(R u122 (R u106 Z2163 106) 122),Z3321⟩,⟨(R u50 Z860 50),Z1571,(R u112 Z2415 112),Z3596⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3877,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),Z1789,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,Z1237,(R u70 Z1946 70),Z2897⟩,⟨⟨Z686,(R Z4059 u90 90),Z686,Z686⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨Z919,(R Z1609 u64 64),(R u112 Z2476 112),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,Z963,Z1635,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z308 71),(R Z3907 u90 90),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R Z1846 u108 108),Z2812⟩,⟨⟨Z564,Z3992,Z564,Z564⟩,(R Z1348 u59 59),(R u71 Z1997 71),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4092,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,(R Z2326 u125 125),Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,(R (R Z1687 u105 105) u113 113),Z2680⟩,⟨⟨Z368,Z3929,Z368,Z368⟩,Z1176,Z1880,Z2836⟩,⟨⟨Z612,Z4018,Z612,Z612⟩,(R u60 Z1385 60),(R u112 Z2048 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4131,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1553,Z2395,Z3563⟩⟩,⟨⟨⟨Z189,Z3858,Z189,Z189⟩,(R Z1051 u69 69),Z1763,(R Z2725 u61 61)⟩,⟨⟨(R Z443 u42 42),Z3950,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1210,(R u6 Z1914 6),Z2858⟩,⟨⟨(R u6 Z653 6),Z4042,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1427 u90 90) u124 124),(R u44 Z2172 44),Z3331⟩,⟨(R Z892 u90 90),Z1576,Z2420,Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1799,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z504,Z3972,Z504,Z504⟩,Z1277,(R u70 Z1951 70),Z2902⟩,⟨⟨(R u7 Z697 7),Z4065,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R u44 (R Z2245 u42 42) 44) u48 48),Z3388⟩,⟨Z926,Z1615,(R u112 Z2485 112),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z977 u52 52),Z1639,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3911,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R Z1850 u108 108),Z2817⟩,⟨⟨(R Z577 u108 108),Z3998,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z768,Z4098,Z768,Z768⟩,(R (R Z1533 u90 90) u126 126),(R u62 Z2337 62),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R u50 Z1705 50),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u1 Z377 1),Z3937,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1186,Z1886,Z2840⟩,⟨⟨Z619,Z4023,Z619,Z619⟩,(R u60 Z1390 60),(R u57 Z2076 57),Z3299⟩,⟨⟨(R u1 Z808 1),Z4139,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1562,Z2401,Z3570⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3862,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),Z1774,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u106 Z460 106),Z3954,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 Z1220 57),(R u6 Z1923 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4048 u90 90),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2183,Z3341⟩,⟨Z898,Z1584,Z2425,Z3616⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3886,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u44 Z1804 44),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z513,Z3980,Z513,Z513⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2906⟩,⟨⟨(R u7 Z704 7),Z4072,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 Z1485 62),Z2281,Z3410⟩,⟨Z933,Z1621,(R u57 (R u50 Z2493 50) 57),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,Z987,(R u1 Z1649 1),Z2627⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3915,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),Z1857,Z2821⟩,⟨⟨Z587,Z4006,Z587,Z587⟩,(R (R Z1374 u89 89) u123 123),Z2017,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u112 Z775 112),Z4107,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1538,(R u112 Z2357 112),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u106 Z1724 106),Z2703⟩,⟨⟨Z391,Z3941,Z391,Z391⟩,Z1193,Z1895,Z2845⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1395 60),(R u57 Z2083 57),Z3317⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4158,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1566,(R u112 Z2411 112),Z3579⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3873,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1780,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z484,Z3960,Z484,Z484⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2890⟩,⟨⟨(R u70 Z676 70),(R Z4053 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3375⟩,⟨Z905,Z1589,(R u112 Z2469 112),Z3633⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3899,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1110,(R Z1822 u52 52),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z522,(R Z3984 u90 90),Z522,Z522⟩,(R Z1295 u58 58),(R u7 Z1974 7),Z2910⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 Z1491 62),(R Z2299 u61 61),Z3441⟩,⟨Z942,Z1625,(R u57 Z2502 57),Z3719⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
