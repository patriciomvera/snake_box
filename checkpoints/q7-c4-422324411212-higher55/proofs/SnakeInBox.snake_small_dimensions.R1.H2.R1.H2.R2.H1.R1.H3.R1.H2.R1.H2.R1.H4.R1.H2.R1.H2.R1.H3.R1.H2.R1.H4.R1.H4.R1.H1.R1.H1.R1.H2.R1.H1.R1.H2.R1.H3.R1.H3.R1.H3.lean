import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2422355 : Store4 := (node (node (node (node (node (lf 286739) (lf 34088551858198) (lf 1810525) (lf 3162439)) (node (lf 10256777031044749778962) (lf 3615931174303144902723) (lf 9445746396616225063072) (lf 116560447045686)) (node (lf 1335331) (lf 12175328513094859710530) (lf 110016824881924623630434348) (lf 1335331)) (node (lf 1417261) (lf 6107619411) (lf 1153060608667254972) (lf 1417261))) (node (node (lf 630829) (lf 136351657033880) (lf 68725718556701) (lf 3342687)) (node (lf 50031738724379) (lf 117111478853827) (lf 1892455) (lf 138550948364346)) (node (lf 3557105701) (lf 7315628109) (lf 7449960495) (lf 3557105701)) (node (lf 4228259887) (lf 120960776315076) (lf 3195139) (lf 4228259887))) (node (node (lf 1812127763) (lf 33539064504349) (lf 6510338127) (lf 119856968712216)) (node (lf 6241361941) (lf 118211393167559) (lf 136905372803273) (lf 131954818023496)) (node (lf 56628540137507) (lf 7449731143) (lf 132507192107217) (lf 56628540137507)) (node (lf 1369121227842879528) (lf 122060287959190) (lf 3293455) (lf 1369121227842879528))) (node (node (lf 10182981046451145187346) (lf 4228341807) (lf 1843297) (lf 138549740404776)) (node (lf 6375858207) (lf 119310502125765) (lf 1071986469458493610) (lf 126458467762266)) (node (lf 26940786647049) (lf 12396644407632502292552) (lf 140754200363224) (lf 26940786647049)) (node (lf 33538661834789) (lf 136903762026697) (lf 3309863) (lf 33538661834789)))) (node (node (node (lf 1335443) (lf 104465886920854) (lf 53332555816989) (lf 3162443)) (node (lf 118209782161559) (lf 111063963566275) (lf 811043) (lf 126456051843126)) (node (lf 3422871587) (lf 1053962173398221003) (lf 139104396091565) (lf 3422871587)) (node (lf 4094009381) (lf 6107586579) (lf 770110) (lf 4094009381))) (node (node (lf 1679533) (lf 34638710399019) (lf 139103053766869) (lf 3342703)) (node (lf 10404368998033204142098) (lf 112163609419970) (lf 128108608413863) (lf 1785946)) (node (lf 99517145063587) (lf 14027432133) (lf 132507192090855) (lf 99517145063587)) (node (lf 7449468971) (lf 120960574849172) (lf 3178761) (lf 7449468971))) (node (node (lf 10403094675) (lf 68723570810925) (lf 6376087583) (lf 138548666662936)) (node (lf 10805813397) (lf 127008023044291) (lf 1117024664621465768) (lf 123159530176596)) (node (lf 10847144912193109426215) (lf 13893198023) (lf 132507057660081) (lf 10847144912193109426215)) (node (lf 97318457409704) (lf 123709622509781) (lf 3277077) (lf 97318457409704))) (node (node (lf 117110136316053) (lf 11732412989545260630046) (lf 53332622934048) (lf 109963242962996)) (node (lf 14966595743) (lf 128107132035271) (lf 62129722712141) (lf 128657893703776)) (node (lf 26391030824968) (lf 132505178595529) (lf 1925339) (lf 26391030824968)) (node (lf 32988906012708) (lf 123709622395033) (lf 3178801) (lf 32988906012708)))) (node (node (node (lf 40134926082057) (lf 12282306713) (lf 68725718605901) (lf 3211601)) (node (lf 118209782210711) (lf 46734412128323) (lf 7315677253) (lf 109963645616186)) (node (lf 11208532131) (lf 5167996997) (lf 62129856929895) (lf 11208532131)) (node (lf 15906218155) (lf 46734814781461) (lf 141304224686305) (lf 15906218155))) (node (node (lf 1433759) (lf 279256166205636650) (lf 139103322218653) (lf 92369177608216)) (node (lf 981886983818403986) (lf 47834058006599) (lf 127558852591782) (lf 1966192)) (node (lf 98967590576290) (lf 1695823) (lf 131407411994799) (lf 98967590576290)) (node (lf 16040468655) (lf 47834326425623) (lf 3244301) (lf 16040468655))) (node (node (lf 29138736029715) (lf 103916399665325) (lf 123710025195735) (lf 1376296)) (node (lf 14832607389) (lf 1646665) (lf 1925227) (lf 138552693194836)) (node (lf 127005338443943) (lf 16040845519) (lf 9445818464107209818288) (lf 127005338443943)) (node (lf 3557187603) (lf 123709622509769) (lf 3277083) (lf 3557187603))) (node (node (lf 1237015) (lf 1597507) (lf 123710025179345) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 68726792478797) (lf 131956831289446)) (node (lf 58827831894059) (lf 132506252353737) (lf 2072701) (lf 58827831894059)) (node (lf 12685058213) (lf 52233044189259) (lf 3178813) (lf 12685058213)))) (node (node (node (lf 110512261243017) (lf 16711590041) (lf 53332555767837) (lf 3277149)) (node (lf 17593863946260) (lf 5704851525) (lf 7248560164) (lf 123157785346106)) (node (lf 2751766563) (lf 6241787981) (lf 7584211023) (lf 2751766563)) (node (lf 15906218149) (lf 46734747664404) (lf 141304157569248) (lf 15906218149))) (node (node (lf 1543675923) (lf 279255615845777434) (lf 6510338139) (lf 1245208)) (node (lf 2214830101) (lf 56630687948871) (lf 132506789404841) (lf 119860189937736)) (node (lf 56627600613411) (lf 7449747535) (lf 62129789829200) (lf 56627600613411)) (node (lf 16040452263) (lf 47834259308566) (lf 3162383) (lf 16040452263))) (node (node (lf 46731190542357) (lf 139100905971869) (lf 122610245099679) (lf 119858042454056)) (node (lf 6375612447) (lf 40136872591368) (lf 495455339820105770) (lf 128657222615126)) (node (lf 127005875298467) (lf 53331750395977) (lf 811059) (lf 127005875298467)) (node (lf 3959840803) (lf 119311441666201) (lf 3277089) (lf 3959840803))) (node (node (lf 47832447000599) (lf 5033746499) (lf 8302034753247350751392) (lf 138550545711156)) (node (lf 1297089471455674396) (lf 58829979623499) (lf 68727060930637) (lf 138554572243056)) (node (lf 96218878664867) (lf 5839167571) (lf 8389361724) (lf 96218878664867)) (node (lf 1499191) (lf 423388948615217178) (lf 3350935) (lf 1499191))))) (node (node (node (node (lf 548883) (lf 30239925518358) (lf 53332555817045) (lf 3211591)) (node (lf 10256777044239291965458) (lf 13356277955) (lf 843875) (lf 117659958689846)) (node (lf 2617548835) (lf 120410416455883) (lf 132507057873101) (lf 2617548835)) (node (lf 3020251173) (lf 5839151171) (lf 7449862207) (lf 3020251173))) (node (node (lf 147339658756124) (lf 136351522816152) (lf 105180088500219139439820828) (lf 3244397)) (node (lf 50031738740763) (lf 117111747289283) (lf 60480052543558) (lf 1638472)) (node (lf 3557138469) (lf 14027432139) (lf 7449927759) (lf 3557138469)) (node (lf 7449485359) (lf 990910679573102740) (lf 3219847) (lf 7449485359))) (node (node (lf 5570224147) (lf 68723570860085) (lf 6510338079) (lf 123155503644696)) (node (lf 6241624093) (lf 127007486189767) (lf 136905372803241) (lf 138551887888456)) (node (lf 56628540203047) (lf 7449862223) (lf 141303419363505) (lf 56628540203047)) (node (lf 1369155862660497452) (lf 118761685827734) (lf 3326223) (lf 1369155862660497452))) (node (node (lf 117108257235091) (lf 4228341791) (lf 53332690051153) (lf 100067638165556)) (node (lf 10805829787) (lf 128106595147973) (lf 1941613) (lf 128657491050586)) (node (lf 216195324652584968) (lf 12396716465226540220488) (lf 2072811) (lf 216195324652584968)) (node (lf 33538661834773) (lf 119311307448473) (lf 3162411) (lf 33538661834773)))) (node (node (node (lf 1597587) (lf 12282405033) (lf 51133398294605) (lf 3195211)) (node (lf 100615985488019) (lf 1613893) (lf 7181492323) (lf 128655075131446)) (node (lf 6644097059) (lf 1053962173398212802) (lf 1080994218401956012) (lf 6644097059)) (node (lf 7315234853) (lf 102157552558725185994768402) (lf 7382745150) (lf 7315234853))) (node (node (lf 13691617436) (lf 34638710399003) (lf 123709890928845) (lf 3252619)) (node (lf 87421711769747) (lf 1630279) (lf 130857454854342) (lf 1835104)) (node (lf 99517413499043) (lf 14832771277) (lf 132507192058063) (lf 99517413499043)) (node (lf 4228243495) (lf 1761367) (lf 3211529) (lf 4228243495))) (node (node (lf 10403111059) (lf 68723570810909) (lf 6376054863) (lf 98967321215016)) (node (lf 14832378013) (lf 127008023109831) (lf 1080992019110232232) (lf 126458065109076)) (node (lf 10847144912193109418018) (lf 16040714443) (lf 9445818464107210014928) (lf 10847144912193109418018)) (node (lf 3691421747) (lf 119311441764553) (lf 3227927) (lf 3691421747))) (node (node (lf 117110136348821) (lf 105015911309487) (lf 53332622835744) (lf 116560312827956)) (node (lf 10671579287) (lf 114912455598217) (lf 8389501035) (lf 131956428636256)) (node (lf 11879653543) (lf 132506252353743) (lf 1925307) (lf 11879653543)) (node (lf 32988906012692) (lf 136904298930329) (lf 3211569) (lf 32988906012692)))) (node (node (node (lf 145138219417609) (lf 16711606441) (lf 68725718605853) (lf 3342673)) (node (lf 819742003801809042) (lf 5704818755) (lf 7315677221) (lf 116560715481146)) (node (lf 11476983971) (lf 6241755211) (lf 7584211051) (lf 11476983971)) (node (lf 11879686309) (lf 51132995510293) (lf 141303956250849) (lf 11879686309))) (node (node (lf 1695903) (lf 279256166205636634) (lf 139103053717709) (lf 98966247473176)) (node (lf 2214830107) (lf 56630151028807) (lf 130857387475110) (lf 2064508)) (node (lf 98967590600869) (lf 5436465227) (lf 1080995317913600174) (lf 98967590600869)) (node (lf 11745452199) (lf 52232641372183) (lf 3260685) (lf 11745452199))) (node (node (lf 46730922074131) (lf 103916399665309) (lf 123710025195679) (lf 109962437656616)) (node (lf 1302559) (lf 44535120453701) (lf 61030211084363) (lf 119861129461846)) (node (lf 127005875314855) (lf 1712209) (lf 9445818464106941382832) (lf 127005875314855)) (node (lf 3959873587) (lf 136904298930391) (lf 3178785) (lf 3959873587))) (node (node (lf 47830433718291) (lf 4765294659) (lf 141302345490641) (lf 126455917625396)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 68726792478765) (lf 138553901154406)) (node (lf 58827831861283) (lf 1080978823360118984) (lf 68726792364093) (lf 58827831861283)) (node (lf 12685058197) (lf 51133398278171) (lf 3277117) (lf 12685058197)))) (node (node (node (lf 11275534473) (lf 16711491737) (lf 68725987057741) (lf 3342685)) (node (lf 17593863946248) (lf 5704884293) (lf 6577225764) (lf 126456320278586)) (node (lf 3557072931) (lf 7315529805) (lf 7584210991) (lf 3557072931)) (node (lf 15906349229) (lf 50583239688212) (lf 141303889133792) (lf 15906349229))) (node (node (lf 1812111379) (lf 855787295844155546) (lf 53332690001999) (lf 109961363914776)) (node (lf 4093911069) (lf 12027664488512367419458) (lf 136904835915977) (lf 123158724870216)) (node (lf 30239724216359) (lf 6375989323) (lf 62129789829168) (lf 30239724216359)) (node (lf 16040583343) (lf 51682885550102) (lf 3211535) (lf 16040583343))) (node (node (lf 46732801155093) (lf 851282596235411612) (lf 1008928926708973774) (lf 123156577386536)) (node (lf 4228112411) (lf 43985364631560) (lf 495455339819909162) (lf 131955757547606)) (node (lf 127005875364007) (lf 62127843418185) (lf 679987) (lf 127005875364007)) (node (lf 3959840787) (lf 123709622493385) (lf 3227941) (lf 3959840787))) (node (node (lf 47832446984211) (lf 5570617411) (lf 9445746397716005191840) (lf 102266795671606)) (node (lf 123705863954589) (lf 58829979639883) (lf 68727060930605) (lf 123705863954589)) (node (lf 102815948431523) (lf 6107603027) (lf 68726725247036) (lf 102815948431523)) (node (lf 34638307680295) (lf 423388398255423514) (lf 3178821) (lf 34638307680295))))) (node (node (node (node (lf 548899) (lf 34088551759894) (lf 53332555817037) (lf 3227975)) (node (lf 118207768879251) (lf 13624713411) (lf 876643) (lf 119858981978166)) (node (lf 2885984291) (lf 981897982156300482) (lf 132507057873069) (lf 2885984291)) (node (lf 7315234859) (lf 5839151123) (lf 901214) (lf 7315234859))) (node (node (lf 1417373) (lf 1531963) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 50031738707987) (lf 117111747322053) (lf 60480052543526) (lf 1736788)) (node (lf 10773132750418941878306) (lf 13758980293) (lf 7449927727) (lf 10773132750418941878306)) (node (lf 3154468903) (lf 120960776315028) (lf 3227907) (lf 3154468903))) (node (node (lf 5570256915) (lf 68723570860077) (lf 6376087639) (lf 126454038577176)) (node (lf 10805813403) (lf 127008023060679) (lf 132506789159081) (lf 117661971955796)) (node (lf 10846928735012546469922) (lf 14027448519) (lf 132507191877809) (lf 10846928735012546469922)) (node (lf 1369155862660481064) (lf 999917878962077846) (lf 3195157) (lf 1369155862660481064))) (node (node (lf 117110136283283) (lf 4228309039) (lf 53332690051105) (lf 102266661453876)) (node (lf 10805829783) (lf 110514274869385) (lf 7584194667) (lf 138553095848026)) (node (lf 26391030841380) (lf 12396716473473078771788) (lf 2072795) (lf 26391030841380)) (node (lf 29140480991253) (lf 136903762026649) (lf 3195179) (lf 29140480991253)))) (node (node (node (lf 1597603) (lf 12282405017) (lf 68725718605909) (lf 3293515)) (node (lf 118208171532435) (lf 46734143692867) (lf 6913024035) (lf 138550679928886)) (node (lf 3422904355) (lf 1679437) (lf 1135037413930401964) (lf 3422904355)) (node (lf 7315365933) (lf 1744981) (lf 141304224751857) (lf 7315365933))) (node (node (lf 385055) (lf 34638576115755) (lf 139103322218709) (lf 3187075)) (node (lf 120407194820755) (lf 47833655337027) (lf 130857454854310) (lf 1884262)) (node (lf 99517413531813) (lf 14832738501) (lf 132507192058031) (lf 99517413531813)) (node (lf 7449468967) (lf 52232641470535) (lf 3178765) (lf 7449468967))) (node (node (lf 84672462880915) (lf 11658617006051033448476) (lf 6376054815) (lf 100066832859176)) (node (lf 12684861589) (lf 963883583378350274) (lf 1117020816129196200) (lf 128657088397396)) (node (lf 127004935774371) (lf 14966972615) (lf 9445818464107210014896) (lf 127004935774371)) (node (lf 3959857203) (lf 136903762043093) (lf 3277079) (lf 3959857203))) (node (node (lf 810733705035423890) (lf 105015844192430) (lf 53332488618016) (lf 117659824472116)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 7315742797) (lf 138553498501216)) (node (lf 11342766217) (lf 132505178579145) (lf 1794235) (lf 11342766217)) (node (lf 29140413874196) (lf 9150593986187843141784) (lf 3309873) (lf 29140413874196)))) (node (node (node (lf 145140366901257) (lf 16711606425) (lf 53332555767885) (lf 3162451)) (node (lf 1253401) (lf 46734412161093) (lf 6644342821) (lf 117660227125306)) (node (lf 93469629776035) (lf 7315497035) (lf 62129856929871) (lf 93469629776035)) (node (lf 12685025453) (lf 50583239802948) (lf 141304157634800) (lf 12685025453))) (node (node (lf 1695919) (lf 279256166205571098) (lf 139103053717661) (lf 100065759117336)) (node (lf 4093878299) (lf 56630687899719) (lf 136905372803303) (lf 116561655005256)) (node (lf 1368103) (lf 5436465223) (lf 1076488969238724782) (lf 1368103)) (node (lf 16040452267) (lf 51682885648454) (lf 3293453) (lf 16040452267))) (node (node (lf 46732801122323) (lf 139100906021045) (lf 123710025162959) (lf 116559507521576)) (node (lf 2214846487) (lf 44535120437257) (lf 61030076801099) (lf 123159664394326)) (node (lf 100617059360931) (lf 53331750412361) (lf 9445818463007429755056) (lf 100617059360931)) (node (lf 3691405347) (lf 123709622509721) (lf 3211553) (lf 3691405347))) (node (node (lf 30238650343447) (lf 5033730115) (lf 123709890961617) (lf 128654940913716)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 8389533805) (lf 131957099724906)) (node (lf 10994520702001000833058) (lf 1080987069898670284) (lf 8389492828) (lf 10994520702001000833058)) (node (lf 12148056213) (lf 423388948615282762) (lf 3309885) (lf 12148056213)))) (node (node (node (lf 13423018121) (lf 100067639099544) (lf 68725987057693) (lf 3277151)) (node (lf 17593863929864) (lf 11953868503918762827842) (lf 59380205125668) (lf 128655343566906)) (node (lf 29140078370853) (lf 6241755205) (lf 7449960551) (lf 29140078370853)) (node (lf 8707709976289488486564) (lf 121510599237781) (lf 3162371) (lf 8707709976289488486564))) (node (node (lf 3422724115) (lf 1548349) (lf 6510338135) (lf 116558433779736)) (node (lf 6241394717) (lf 12027736550504854511682) (lf 136904835915945) (lf 126457259802696)) (node (lf 56628003282983) (lf 7449731147) (lf 62129789599792) (lf 56628003282983)) (node (lf 62125695688745) (lf 122609976533143) (lf 3244303) (lf 62125695688745))) (node (node (lf 46732801187861) (lf 1564735) (lf 1008928926708973726) (lf 128654135607336)) (node (lf 4228112407) (lf 43985364615176) (lf 486447590205374506) (lf 138552827412566)) (node (lf 819750800968704162) (lf 62128917192781) (lf 6577340466) (lf 819750800968704162)) (node (lf 92484965266054652776169490) (lf 136904298930389) (lf 3211559) (lf 92484965266054652776169490))) (node (node (lf 47832447049751) (lf 6644359235) (lf 9445746397716005126304) (lf 1490998)) (node (lf 88521290514584) (lf 58829979607107) (lf 8389501005) (lf 88521290514584)) (node (lf 129204227498147) (lf 5704933443) (lf 17249050845) (lf 129204227498147)) (node (lf 34638307680279) (lf 14967087323) (lf 3195205) (lf 34638307680279))))) (node (node (node (node (lf 141841429446674) (lf 12282290327) (lf 68725987057755) (lf 3342663)) (node (lf 118208171548823) (lf 13624729795) (lf 811075) (lf 123157516910646)) (node (lf 2886000675) (lf 1053955576194228418) (lf 139104396091597) (lf 2886000675)) (node (lf 4094042157) (lf 6107586627) (lf 901182) (lf 4094042157))) (node (node (lf 1679517) (lf 34638710399027) (lf 123709890978005) (lf 3309935)) (node (lf 10404224882845128286226) (lf 954875284611965122) (lf 56631426072614) (lf 1753174)) (node (lf 95119098552483) (lf 14832738507) (lf 110620845065368920025317422) (lf 95119098552483)) (node (lf 4228243499) (lf 118761551593620) (lf 3350935) (lf 4228243499))) (node (node (lf 10134659219) (lf 68723570860061) (lf 6376087631) (lf 128653061865496)) (node (lf 10537361557) (lf 118211393151171) (lf 136904835670185) (lf 119860995244116)) (node (lf 10847144907794660253730) (lf 14966989007) (lf 132507057856721) (lf 10847144907794660253730)) (node (lf 132503030833321) (lf 122060220711062) (lf 3227925) (lf 132503030833321))) (node (node (lf 117108525703317) (lf 4228309023) (lf 53332622934096) (lf 1474612)) (node (lf 12819112095) (lf 119311039013063) (lf 68727060930667) (lf 126458870415456)) (node (lf 22542538801160) (lf 123709085573321) (lf 2072763) (lf 22542538801160)) (node (lf 33538661720085) (lf 136904298930377) (lf 3309867) (lf 33538661720085)))) (node (node (node (lf 13020446866) (lf 16711606453) (lf 51133398294557) (lf 3178833)) (node (lf 118209782145171) (lf 4899512387) (lf 7181459523) (lf 1523770)) (node (lf 3615787041520735256611) (lf 5436448843) (lf 1957999) (lf 3615787041520735256611)) (node (lf 11879686315) (lf 51132995625029) (lf 141304224751841) (lf 11879686315))) (node (node (lf 148439304618014) (lf 34638576115739) (lf 123709890928797) (lf 3219847)) (node (lf 837756402579759250) (lf 56629748359235) (lf 1071984270166769830) (lf 1917034)) (node (lf 94569275629730) (lf 15906611405) (lf 131407411994831) (lf 94569275629730)) (node (lf 7449600047) (lf 52232641470487) (lf 3195149) (lf 7449600047))) (node (node (lf 1220629) (lf 11658900734477227884572) (lf 105784551419033653416149022) (lf 102265856147496)) (node (lf 14832345237) (lf 1035941177416278210) (lf 1117024664621220008) (lf 131955623329876)) (node (lf 100617059377319) (lf 16040714439) (lf 8892402629997261095088) (lf 100617059377319)) (node (lf 3557187619) (lf 119311441764505) (lf 3195163) (lf 3557187619))) (node (node (lf 954848893111279762) (lf 105015844192414) (lf 141302345490653) (lf 119858847760436)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 7315742765) (lf 128658296356966)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 138554170359994) (lf 8560081976655523119240)) (node (lf 32988905898004) (lf 1794139) (lf 3195187) (lf 32988905898004)))) (node (node (node (lf 145140367032329) (lf 16711590057) (lf 68725987057749) (lf 3277139)) (node (lf 18143619768341) (lf 5167980613) (lf 7248560196) (lf 119859250413626)) (node (lf 29139809902627) (lf 5436448837) (lf 7584211047) (lf 29139809902627)) (node (lf 15906250925) (lf 50583239802900) (lf 141304157634784) (lf 15906250925))) (node (node (lf 13825851550) (lf 270248416591036442) (lf 1826911) (lf 102264782405656)) (node (lf 6241361947) (lf 56630687883331) (lf 132506789404873) (lf 117661166649416)) (node (lf 30239321546787) (lf 6376005711) (lf 1974385) (lf 30239321546787)) (node (lf 12819226791) (lf 51682885648406) (lf 3326221) (lf 12819226791))) (node (node (lf 29139004497941) (lf 139100905971885) (lf 123710025162911) (lf 117659019165736)) (node (lf 4228128799) (lf 360328107062231048) (lf 495455339820105802) (lf 126458199326806)) (node (lf 127005338427555) (lf 62128917192783) (lf 811091) (lf 127005338427555)) (node (lf 3691405331) (lf 136903762043081) (lf 3244321) (lf 3691405331))) (node (node (lf 47830836387863) (lf 5570601027) (lf 9445746397716005191888) (lf 131953475846196)) (node (lf 1297054836638056472) (lf 8560262142083443753096) (lf 7584194637) (lf 138554169589866)) (node (lf 10994736874783114616866) (lf 1080987069898653896) (lf 8389492796) (lf 10994736874783114616866)) (node (lf 103366241058964) (lf 423388948615282714) (lf 3277119) (lf 103366241058964)))) (node (node (node (lf 630813) (lf 136351657132200) (lf 68725718556749) (lf 3318163)) (node (lf 10268893333) (lf 112713432342723) (lf 7248314404) (lf 131953878499386)) (node (lf 3020234789) (lf 7315497029) (lf 7449960527) (lf 3020234789)) (node (lf 3288719399) (lf 121510330671253) (lf 3187075) (lf 3288719399))) (node (node (lf 5570207763) (lf 33539064504365) (lf 53332690001951) (lf 117657945423896)) (node (lf 4093878293) (lf 127007083520195) (lf 128108608430249) (lf 128656283091016)) (node (lf 56628540153895) (lf 6375989319) (lf 62129655382064) (lf 56628540153895)) (node (lf 62125695672361) (lf 122060287959238) (lf 3260687) (lf 62125695672361))) (node (node (lf 10182836931263069331474) (lf 4228341815) (lf 1008928926708908190) (lf 131952670539816)) (node (lf 6375596055) (lf 114912455614661) (lf 495454789460115498) (lf 123159932829786)) (node (lf 1384489) (lf 62128917192777) (lf 17249018089) (lf 1384489)) (node (lf 1482805) (lf 123709622493337) (lf 3227943) (lf 1482805))) (node (node (lf 10256632915856673923090) (lf 6644392003) (lf 9445746397715736690848) (lf 109963377180726)) (node (lf 123156108116120) (lf 12175256455500821782594) (lf 8389500973) (lf 123156108116120)) (node (lf 129204361715875) (lf 5704933395) (lf 16980484285) (lf 129204361715875)) (node (lf 34088551858214) (lf 999920078253801626) (lf 3227973) (lf 34088551858214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xba37dc0890785 0x18bc2dd46fd8b76 0x1bfe003802f0b42 0x1aea0a1c1410286) (w 0xb141df47018532 0x1c1612f85868e07 0x8c2ce862d0b59 0x1a384c0070e0f)) (q (w 0x1444252459d8b3a 0x1c2e2d185ae8a23 0x1c3e2dd870d8046 0x1c1e00381230e0d) (w 0x1b22388c5a1000d 0x4fc0ff47018e02 0x1c5603c82008e27 0x137a38bc28b0935))) (q (q (w 0x6ec01b4719890a 0x121427584d68e37 0x121427284d88e3b 0x1c6e1a7871a8e3f) (w 0x17ee304862d0bf5 0x1a390c3cd0781 0x1c8e2d185a1090e 0x1262392c37b0ab9)) (q (w 0xa6424d47278906 0x73412181e88e53 0x1cb62c985608e57 0xf2c1e1472f896a) (w 0x1cce245855c8e63 0x12c2302c62b0c09 0xb143984735858a 0xed41a085848e6f)))) (q (q (q (w 0x177e31585de8e73 0x12b239dc4070af1 0x10e42c4473d8a1e 0xa8e15183a08e7f) (w 0x16123a0c3790731 0x10f42c447438a32 0x173e31785ce8e8b 0x1d1e2c483430b0d)) (q (w 0xf123a4c2a50741 0x13042b0474b858a 0x1d3e284802a8e9b 0x11ac19cc3390b09) (w 0x12d42b047518882 0x6de0db80368ea7 0x12b23aac2c50955 0x145c252475782a6))) (q (q (w 0x120c25347598906 0x1d7624184a28eb7 0x141c3a7475f8a2e 0x1d8629185848e9f) (w 0x15d23b1c1cb03d9 0xa0c167476589ea 0x1da62ad83988ecf 0x169e01785a70b85)) (q (w 0xcdc19c45c38c42 0x188627a85768673 0x17da3b5c2b50945 0xbc13485bf0c4a) (w 0x17de09a84ac84d3 0x12aa3b6c1350965 0x143c2c2476f8a56 0x1dce16283c28ee3))))) (q (q (q (q (w 0x2723bac2c30955 0x14b40ae47778022 0xb240aec4ab0962 0xcb41534779801a) (w 0x1dbe165876e854f 0x1dee29681570959 0x7b2304c62d0c11 0x1dfe02d877d8242)) (q (w 0x149c2e0861f0c4d 0xa6424b4627805e 0x1e0e02d81ea8f03 0xed23c2c4eb0ae9) (w 0x167c2ce4787856a 0x167e02d83968b3b 0x12aa2d6c5ad0045 0x14742524789897e))) (q (q (w 0x1d0602d87408f17 0xbfa02bc05703d5 0x1e3626f84d9062a 0xee23c7c35f0a71) (w 0x1c3c017479180f2 0x168c14987108e1f 0x168631785a08b47 0x1c4624284e5092d)) (q (w 0x125a3c9c4eb0aed 0x1e5624284ed0536 0x1e5e1be837f0e11 0x16023ccc13f094d) (w 0x105c2ba479b8b22 0x15ee275857a8f3b 0x125a3cfc3830b39 0x9742c347a1852e)))) (q (q (q (w 0x1e9621e85848f47 0x12623d3c51d0945 0x144c2c247a9890a 0x1eb60ac84b08f57) (w 0x15723d7c1590965 0x3cc23547b186f2 0x1ed61bc83968f67 0x12623dbc3790729)) (q (w 0xa641ca47b989d6 0x1ef603c83b68f77 0x127a0f7c12103dd 0xd7c23347bf8242) (w 0x1f0e09f84a48f83 0xbd23e2c05b03d9 0x1f1e16284bb07ae 0xe9a393c1210e4d))) (q (q (w 0x1a411047c98516 0x13c3e4421f843e 0x1f2e12185788f93 0x15d23e6c0710401) (w 0x97c2c447cf89ce 0x18942ec80f68fa3 0xba3e9c02f0b7e 0x13943d445bd8b7a)) (q (w 0x1f5e1bd87ba8fab 0xf023ecc14d0959 0xa641cd47cd8f9a 0x1f7627a85388fb7) (w 0x1c0a3efc0bb08d1 0xecc16d47e18796 0x1f8e0e681e88767 0x16e23f2c285060d)))))) (q (q (q (q (q (w 0x121437745b98c5a 0xf341d247e78906 0x7340e5867a8fd3 0x1d361eb874c8fd7) (w 0x96a3f6c4830f01 0xaa12dc0270052 0x162221ac4350866 0x15e23f7c267089a)) (q (w 0x9b23efc41d0fbe 0x142a136c26f0062 0x19f2137c027004a 0x158c366450b8e0a) (w 0xa723f9c6d10fe3 0x1fd624c849f090e 0x1292300c62d0c01 0xe0436347f78906))) (q (q (w 0x1fee21c85848ff3 0x10e43fec51d0b09 0x200620385748fff 0x17fa2fec62f0bf9) (w 0x9ec15d45ff8c56 0x120c251855d04f7 0x8c38585ea9007 0x1684003470b8382)) (q (w 0x201620386c68b43 0x201e22283810769 0x16d6011861f0b69 0x1622404c0c103d5) (w 0x2036133880b8886 0x203e0d781ad03fd 0x92c124841b0045 0x15e2408c5770aea)))) (q (q (q (w 0x205620e88138496 0xaa2dcc5b9005d 0x262281c5030a0a 0x13c4011450580a2) (w 0x18bc2d7881109e6 0x205428f802f0b76 0x16be19287e489e3 0x1a2ddc4850e49)) (q (w 0x16cc01140078b4a 0x16c62d880228b4b 0xba011c5b70045 0x170401745b38b7e) (w 0x7762f781dc805f 0xe2a2dbc6150715 0x18b42f1438b8c2e 0x16de31685b68b7f))) (q (q (w 0x17922e0c62f0b89 0x18bc30545c58c5e 0x77631781dc8bc7 0x172a2e3c62b0b8d) (w 0x18ac2ed45cb8c56 0x1e31580068bb7 0x16ca2d2c6250b49 0x187c30645b38c4a)) (q (w 0xbe30f802e8bcb 0x1caa011c5f90045 0x33c1d045ef8242 0x1e434245f9874e) (w 0xa84177460b8c82 0x1174019845a8c1b 0x13d427586f488b7 0x1856242849688bb))))) (q (q (q (q (w 0x1f9c30bc4eb092d 0x18963e8867c8c3f 0x1a3a315c25f0cf9 0x122c3c5462d8c4a) (w 0x1e2e25b84aa8c5f 0x1f960da81b90229 0x1a2a408c01102d1 0x1e41dd481789d6)) (q (w 0xd1c1a682f49033 0xe9c14183c29037 0x207e0e981fe903b 0x208621c843d0da5) (w 0x208436f84450da9 0x1d4420a870e9043 0xccc37f475188d2 0x121c24484670076))) (q (q (w 0x15741cb83f707ea 0x98c13083338806 0x173c37e48238b12 0x3dc05983f6904b) (w 0x11a419c85b30bb2 0x2ce1bd840308ce 0x1572413c5d301ed 0xa6c1ca48298906)) (q (w 0x16742d684151057 0x122402e8055047e 0x15740f687e3090e 0x158c371482d839a) (w 0x3dc2d285d8905f 0x172e2e585bc9063 0x1572053c825014d 0x4844164825839a)))) (q (q (q (w 0x12ec2b0482d8cb2 0x20d602083fa9067 0x1f8a41bc5630d5d 0x1f8a41cc3f70456) (w 0x102420285ad047e 0x16141a085b91072 0x16c241cc0dd04c2 0x158c32e45c78b8e)) (q (w 0x20f605287089077 0x20fe24285630ce9 0x1ba4420c4850ab9 0x73436f83810ac6) (w 0xed441c83b69087 0x4842ab88458b12 0x121441784851076 0x157241dc8431042))) (q (q (w 0x211e0e688438702 0x212613182610e1d 0x147c27684ef0482 0x7a4425c5890b0a) (w 0x4842b186e30932 0x73441d88470cb2 0x9e4003483b9042 0x98411785bd07f6)) (q (w 0xedc2c4834101ba 0x15740ec81db076a 0x19bc1c0883f0ff6 0x9e6410883b0ce2) (w 0x126437e84ed0e19 0x984242851f1077 0x1b64120823f04c6 0x158c0f485890b0a))))))) (q (q (q (q (q (q (w 0x195c3368121039a 0x211213cc82104f2 0x1b7433083810242 0x9e437286ed0cf2) (w 0x6f429e42799042 0x14f612f8200837b 0xe241c380a30dfd 0x211609f862e907f)) (q (w 0x47611f811d03d1 0x1d541a880ef08bd 0x119a423c7e10e6e 0x213e202884d86b2) (w 0x214609e81390dfd 0x214e24783870ab9 0xf3c42ac0890781 0x126c3e481ec90af))) (q (q (w 0x160420083f88f93 0x138c269823d0456 0x1214090849903d2 0xa3c1c54859839a) (w 0x157424d81ed007e 0x1ae424281210b66 0x98c130851f10b2 0xe341d585890b0a)) (q (w 0x4843e4428f839a 0xf2c0e684850717 0x16dc2d6428f851e 0x13b427782770482) (w 0x126c0f481ed007e 0x1214090855d0932 0xe341d5828f0872 0xf342b0403f839a)))) (q (q (q (w 0x126442587e2851f 0x10e42dbc121090a 0xfe13c803f0dca 0x16f4425c2630b11) (w 0x10e43fd85210a3e 0x216e3e8864c90b3 0x1c08d8173021d 0x7342ae88530712)) (q (w 0x177c0a4885d890a 0x7e43fd88590a42 0x196421c87ff10b6 0xc7c386403f807e) (w 0x1c9c3b0849b0dfa 0x1aca0a4c1210906 0x1a01fc03f106e 0xfc33347278712))) (q (q (w 0x21740cf85b8807f 0x1aec2d885ad1022 0xf3c1e584ed0c86 0x1f2424c84470892) (w 0x158c37484850b6e 0x7343f18241047e 0x196c36f86710242 0xfe13c803f0dda)) (q (w 0x196421c837b1045 0x1eea0cfc1cd0caa 0x1f261bd82798806 0x208e1be837f0b39) (w 0x167e201837b0b3d 0x1fc23afc2ab0ebd 0x16de0cf86d10b6e 0x98c059c59f0165))))) (q (q (q (q (w 0x126a3f8c58904c2 0x7b41c8c5570722 0x734090882d10b3 0x67c2db87f1105b) (w 0x4760e6811c8b6f 0x105620c84150e19 0x16dc21c882d0d8d 0x1c120cfc03f033e)) (q (w 0x14a425544198a26 0x1fc6205882a8b6f 0x17402a859d0b5a 0x4740f684870912) (w 0xdec0e681210aba 0x1b2432d882d8dbe 0xcca0cfc03f033e 0x16240518261045e))) (q (q (w 0x100c1bd843907ee 0x67c33586710cde 0x4843f1403f807e 0x1214290883a8147) (w 0x121427684d8833f 0x13dc1ae85388667 0x216e11e80a29077 0xb7242ec5690ded)) (q (w 0x1f84379485f8022 0x192440886c31006 0x181c42b883b0386 0x16e42d3870d0bd2) (w 0x1c14130868d0dfa 0x2172401c6dd0b0e 0x28c1208803033e 0x198408e81cd0242)))) (q (q (q (w 0x10f42208443086e 0x1740f548038da2 0xeda41dc1cd0482 0x48424c485d86f2) (w 0x1b62431c48510c3 0x144c3584865890a 0x145c35648678d5e 0x21ae1eb883290d3)) (q (w 0x119a436c299093d 0x16e420a886f8672 0x202438c5d30baa 0x206100880f0b96) (w 0xa461be82910729 0x172e1bf8055072d 0xf041ac83d90d45 0x18e407b808908da))) (q (q (w 0x1c08b81ed00b6 0x16b420a82910b96 0x16e42de86fd0ba6 0x7342c3850b04c2) (w 0x1a439c11d1076 0x16b420a82910b96 0xa462dc85bd0dfa 0x59243ac1a90e1d)) (q (w 0x58a0d1c1a3035a 0xd7408380150386 0x2a4236823906b2 0x16b42e7841501ee) (w 0x1bf42d485d30bd2 0x11040d182910b72 0x20ec2c385890886 0x7b402d8055023a)))))) (q (q (q (q (q (w 0x3dc3a84015839a 0xa641cc416390e2 0xd6616580368523 0xd7604483d90ee5) (w 0x7b201fc565007d 0xf66090805b039a 0x1682020c0410105 0x1aca20ac37d06fe)) (q (w 0x1474374403f807e 0x174e24487228b9f 0x157424d81d90b45 0x12dc3aa45a38ba6) (w 0x1c8e14c82d88bd3 0x1d4633a85130ced 0x21ba3b9c4850ce9 0x112c39c486f8882))) (q (q (w 0x21c622583b68e73 0x3de19c80f708d5 0x1bf243bc11d0e19 0x1bf422085d501ee) (w 0x984131811d0e1a 0x2a4020850481ef 0x17343868185046e 0x11942d986fd0ba2)) (q (w 0x98c0e68441087a 0x11aa020c26104be 0x21bc19c841b1062 0x61638686fd0882) (w 0x612232c5ef007d 0x15dc3f1841b0316 0x61612187cb102a 0x2a411b811b02ed)))) (q (q (q (w 0x16142e885bf09e2 0x14402085a50b5a 0x1f8c0f5841b0316 0x6143e588150aee) (w 0x98413181cd0486 0xed4021807e8083 0xfbc020407f8776 0xeee20d884c830b)) (q (w 0x1820c2c185007d 0x62c43a45058b8e 0x7343f182310b0e 0x90c3e585770836) (w 0x16242208443102a 0x61601f81850b8f 0x108e21185a50c31 0xfc0c285ef0cb5))) (q (q (w 0x175620387ca830b 0x11a42dc80b9104d 0x175432c40b990de 0xfc232865b0bab) (w 0x105c402403f830a 0x74c12f87cc830b 0x186627f857688cb 0xc6c3874805848a)) (q (w 0x15d4233886f048a 0x162413082630af2 0xfe01f8666904f 0xb6a29ec1d30a79) (w 0x1bf21a0c3390682 0x6f2418c26304c2 0x10dc43941bd8a36 0x1a9c2c184410886))))) (q (q (q (q (w 0x48400a484d887a 0x1df200ac84d07de 0x54352484d809e 0x47441d8162802b) (w 0x1a942c4826104c6 0x56328801502c7 0x15a439c1cd0ef9 0x1a9202bc1cd0482)) (q (w 0x21d632883d987b2 0x5243cc11703d9 0x174c2ae401590ea 0x2026120880890eb) (w 0x58a43dc4390d51 0x2cc32a416387b2 0x98c13081630cb2 0x5600a887b0b12))) (q (q (w 0x1b2432d85651059 0x67a00ac0150dda 0x73440440b38242 0x1a9c42b862a82c7) (w 0x21341d243d98c72 0x20b609f881e9013 0x10e4426c5650d51 0x21f440186e490fb)) (q (w 0x200e21c8015071a 0x9040b180b903d5 0x16241308263039a 0x31c024806c8173) (w 0x21fe04a822290fb 0xed41db81211071 0x21fc1ec86a90702 0x200c2c480150aca)))) (q (q (q (w 0x157413e83b487b3 0x9f603985a10706 0xd0241cc15b0965 0x1cdc35643418022) (w 0x117c07783410d46 0x116c2c283310ec2 0x20fc08b87e28663 0xc3c1fa83f90456)) (q (w 0x20c4386840508ce 0x15c2b286a90662 0xc3e2c48261023a 0x1014234886f0fa5) (w 0x98413180b901ee 0xc3c2b286a90b12 0x194400a880307b2 0x2ce28f80b2802b))) (q (q (w 0x5601f80150b2d 0x2e61fb831307f5 0x20a07bc0a107ed 0x443bb809b00a2) (w 0xd6c27485388107 0x5600a86aa861f 0x5207bc40901ed 0x1042e343318bde)) (q (w 0x5419885d507de 0x104051865a8083 0xc1a00ac0150486 0x9c2b480418692) (w 0x21f4036828307fe 0xc1e1e687e90742 0xcc614182e30551 0x1aca1a0c7ab106d)))))))) (q (q (q (q (q (q (q (w 0xd141ba43d98aca 0x1aa421c834088b7 0xfc00a858d0d62 0xfe27286ae802b) (w 0x1aca274c05710ed 0x1c0a00ac3d9002a 0x1dfc35243d987ae 0x175640f867c8b8f)) (q (w 0x52401c3790769 0x90c31040158bde 0x1fa402383068c43 0xe0c1da43078e42) (w 0x1aac00a8650906f 0x20fe21483a4802b 0xe8243bc4e90df9 0x13c1d4487f8796))) (q (q (w 0x20de15688369103 0x1fd2441c0150ccd 0x22162fe870d023e 0xa1614283250551) (w 0x9142bb43258742 0x222627d8576910f 0x91c2bc488b848a 0x161a447c41d111b)) (q (w 0x155c1da48918a36 0xf4438148938946 0x2256222884c8e07 0x1f841df875f0d59) (w 0x225435385c707a2 0x1a9a2e3c437039a 0x1ac23afc6ad0fc2 0x215435345c78b8e)))) (q (q (q (w 0x18ac31c83e9112a 0x2242ea4897886e 0xb1425983c5026a 0x18e435686a707d2) (w 0x22542c3850f0a2e 0x1ac42e38897086e 0x15740858166878b 0xb6c13e83b1022e)) (q (w 0x3e41ad809b0106 0x734008805709d2 0x42e26784aa8107 0xd6c29c831f10bd) (w 0x26a13ec5831092 0x13a407c835b0766 0x146c2d986fd0bb2 0x1134225827d0b0e))) (q (q (w 0xece02b8011023a 0x13a619c833f05b5 0x26c1ad80d910ed 0xf04155807105b6) (w 0x4421b83c9077e 0x16cc2ec80f88137 0x171e02d877701b2 0x16cc2e685d90105)) (q (w 0x98c13085191062 0x1a8c2c487d10b0a 0xf0422b83588107 0xf54044820902b6) (w 0x42c155807f0d4e 0x146435685b30b9a 0x98c130850f0a2e 0x1f442c2862d04ba))))) (q (q (q (q (w 0x1ac404186390b12 0x9f203fc461044a 0x20e351801109d2 0x1a9c04d85c70d49) (w 0x161c28d86a30766 0x47402b80830e8e 0x2152041c6b108c2 0x2254353809b87aa)) (q (w 0x42e21b862b0c72 0x97642b87cd0cf9 0x1c3414a840b0729 0x1bf430e844f06f6) (w 0x215433e427d8b66 0x20ec13e80df0402 0x1a9c1ea825d0d4a 0x1a8c31c851b112a))) (q (q (w 0x47408587470b0e 0x20c21b81cd08c2 0x202203fc07f0d62 0x13dc3df4083885a) (w 0xd4c240410b8536 0x9f62b286c684bb 0xe921a9c5130b0d 0x13a61ed83b3885a)) (q (w 0xf141a0c3410d61 0x12021e2c8830d66 0x159441744f78192 0x171e14c87108b67) (w 0x1c322e6c2611121 0x42e08e883b0216 0x220c1e2807f0d65 0x115c22a803680ff)))) (q (q (q (w 0x17563078360878b 0x1f5203fc07f0ca1 0xd0435945d98242 0x113e2e1844e8c3b) (w 0xe9207cc0bd01f1 0x21d437e45c3884e 0x1f3614182a88eef 0x1fa41d3842b0661)) (q (w 0x1c8e00887229013 0x20a417c4450d51 0x173437e4083839a 0x112404186a50216) (w 0x1ac42b286a9088e 0x42e41786a68107 0x1acc04183d30aca 0x194403f88830c3a))) (q (q (w 0x1044209884880ff 0x18762f7807e8107 0x5da32fc6210cbd 0x197a417c1050306) (w 0x1b9203fc07f0c3a 0xe8a32fc42d084e 0x9f436847178e2e 0x21562ab871684fb)) (q (w 0x215e0a581c302c9 0x174c24485dd0bd6 0x14dc32f88550aba 0x13c02881e70292) (w 0x98c0e6827d10e6 0x8fc120826104be 0x79c38b87f280a3 0x155c2008873009e)))))) (q (q (q (q (q (w 0x147c19e83fb07f2 0xfe213ec5850456 0x149c17c84dd0642 0x168408b810f10a2) (w 0x2e42ab8389070e 0x20c442485a70c52 0x14dc0e6805104fa 0x8fc120826104c6)) (q (w 0x1462c282290456 0x161428f85b30d65 0x14dc0a48526821f 0x2cc2d386290b0a) (w 0x98413182410b0a 0x1c5a087c10f047e 0x100409081ed009e 0xcf41fd83f90aae))) (q (q (w 0x18443c85a0822f 0x170405c8389070e 0x43c08b88311092 0x8ac11f8241039a) (w 0x14602886a50b0a 0x28a030c3510a69 0x14603f888300a2 0x7b402783b30d65)) (q (w 0x2122087c1cd0242 0x1b1c36684470666 0x45e2c185650ac6 0x1b44120823f0452) (w 0x220c028810f0146 0x43e023806c80a3 0x215a0a4c37b07ed 0x17742f584890906)))) (q (q (q (w 0x1541c885a30aba 0x8ae0e6812103da 0x98412f8537047e 0x14603f80510146) (w 0x13c05983a90d99 0x48424f81ed0516 0x73408e82630b0a 0xa2c44040b380ae)) (q (w 0x48424f811703da 0x4740e682290166 0x160427180a300ae 0xf7c21686390ac6) (w 0x47411585910d4a 0x1acc130825f0a6e 0x2ce223858480af 0x220c028885b00ad))) (q (q (w 0xa2c1d0405180fe 0xf0c1a6876680af 0x1462f78050822f 0x1e0a08ec5290959) (w 0x111c3b04229839a 0x906152887e8457 0xee213ec48b0a21 0x80a1c1c383055a)) (q (w 0x1bf21c8c2010356 0x144619f84dd81c2 0x125a293c1ab0eb1 0x120c27a853905a6) (w 0x1c3428842d38a2e 0x168e1e683be8a6b 0xc5c15d843d06c1 0x181c24b833f04e6))))) (q (q (q (q (w 0x14e42dc85a70c1e 0x149c070848309ea 0x161419f82d30b0e 0x120c28b84a30a2e) (w 0x12240e7855c85a7 0x16ce12486188a4f 0xa722e0c11b0e0d 0x3a407e45eb8622)) (q (w 0x12642ac81e881d3 0xd8444286108c0f 0x18a602b84968c33 0x6960d2810702e9) (w 0xe6221dc43b1031 0x964015465f80b6 0xae437f470784ae 0x9428642b7856e))) (q (q (w 0x48c3d4450d804e 0x1d661e483a48e2f 0x1c223d4c3790f79 0x1743f9c29b0526) (w 0xbcc22d82f690ab 0x116e2ab839885ef 0x215e24384890b39 0x12462ae84910729)) (q (w 0x7b242dc5290bd1 0x12541cc48738726 0x1246248857490eb 0x21de132880f0b0d) (w 0x1d0a43cc2430aed 0x11042c247438896 0x2fc3da48818a32 0xc643db48858186)))) (q (q (q (w 0x98c4054895862e 0x16942f9824c9017 0x225e13a82fe8be7 0x1d613380750401) (w 0x15d2124c2491111 0x13f43df8889863a 0x80406f85889133 0xcf41fd40df84ce)) (q (w 0x99e28f85b88403 0xed244dc5130e3d 0x128a158c44b0562 0xf3c1d3444b867e) (w 0xdec2068396913b 0x1d4e2c68752913f 0x1e02450c40d0af1 0xd8a22dc29908b6))) (q (q (w 0xd92236c46d066e 0xdfc2ae48a3866a 0x3642c448a583ae 0x11142c440d781ae) (w 0x229e22283b681b3 0x1ca2454c51d0b0d 0x22ae090877d0ab2 0x1622453c381114d)) (q (w 0x11143c348ad8892 0x22be1f385608f0f 0x1d5a2fbc50f0bed 0x11143d548b18972) (w 0x217c45182d89167 0x16c45548b58022 0x20ce1f388329157 0x7b245bc4c1115d))))))) (q (q (q (q (q (q (w 0x1c2245cc11b039e 0x129208cc11f0232 0x11341db48bb8a4a 0xa4c2e048bd80ee) (w 0x85c09745c18536 0xcdc26e48bf83ee 0x23060e581e889bb 0x1612461c4390fa1)) (q (w 0x143c3b648c5888a 0x1db612f870503fe 0x1f8439b80ef0125 0xd5405d870e918f) (w 0xd561dd846708d2 0x12b21ddc4fd0f41 0x2dc05347a182a2 0x29e1fd83f501b6))) (q (q (w 0xaa393c3870e4d 0xe82068c32f01a2 0x124c2ae432f879a 0x85c10c801a9193) (w 0x13e412385ac9197 0x224227cc5750af2 0x94c01548918342 0x2c03748cd84a2)) (q (w 0x135a153c0cf054e 0x1a41d248cf89ca 0x234e206857491a3 0x11a246ac4fd0ae9) (w 0x16c3b448d781e6 0xd0c29c47698f06 0x61c29d4337866e 0x161a1a1c4fb0aee)))) (q (q (q (w 0x14fa27dc51b04ca 0xa541ca48d986c2 0x10842bc4295883e 0x162406e83b691b7) (w 0x104c208870c91bb 0x2386005806c91bf 0x1fda471c483092d 0x239629285870356)) (q (w 0x126202bc0570e21 0x80a473c4890206 0xae421d48e98396 0x1fa402387208877) (w 0x23b6220876091d7 0x1b2477c24303d5 0x44425848f18012 0x23ce12f881e8223))) (q (q (w 0x17aa3bac775006d 0xf241d9427584ea 0x1e9e24587a68bd7 0x1fa467c485119d) (w 0x57c028407f83be 0x1c5e277871680a3 0x5230fc4d10c3d 0x57c30e401583be)) (q (w 0x1460ef80508c3b 0xf023b6c1d30ed9 0x6e401b48f58122 0x1b2420686de8373) (w 0x12c0574185830a 0x19940e986628097 0x185e242861691ef 0xfd40d7833d0c4d))))) (q (q (q (q (w 0x5da47cc5890b0a 0x56c256410d821a 0x23f61e983be91f7 0x72247fc2ab0f4d) (w 0xb4c33b4901831e 0x2416046800e9207 0xefa483c51d0ce9 0x32407e49098582)) (q (w 0x12e075804a9217 0x12b2075c4bf0e69 0xa1c1824735897a 0x10bc01543058692) (w 0xf6c154490d8856 0x24a487c3a50752 0x105c3c24911808e 0x1d362c9874c9227))) (q (q (w 0x11ec23f832b06e5 0x1a1c09f86e6922b 0x24660cc81f6922f 0x17ca3dcc4850f71) (w 0x1d1c313491b831a 0x87c0fb491d8b0e 0x5fe0bf8036843f 0x13e248fc4130e1d)) (q (w 0x11242dc86fd11be 0x173444585890e8e 0x20c2dc84f891bf 0x2ca041c2631116) (w 0x237c04180b38a32 0x91438440838b9a 0x8d40ec81db048e 0x3a423b48df8472)))) (q (q (q (w 0xde41dc40e98902 0x99e29082669243 0x12ba491c3450599 0x56c3ba4925897e) (w 0x440b34775895a 0xb6445182dc82cf 0x249e2ed85b09147 0x154c2a581970391)) (q (w 0x14ac2968036832f 0x14c429780368a5b 0xf2c1a3860c8a5f 0xb2425945538fc2) (w 0x24a6164800e8c1b 0x24ae1d385f900d9 0x2492484c3cb1211 0x28441e4925858a))) (q (q (w 0x2276034889c907b 0x15721e7c3cf11a1 0xc8c144492d83b6 0x1b4a14fc29f05e2) (w 0xbc63db839506f6 0xc8e194832d0901 0x24be379840d0dc1 0x1aaa18cc3190845)) (q (w 0x24c62ba86a5082e 0x1bb2499c4850935 0x1aba49ac6dd087a 0x48432e49378c3e) (w 0x1f9c24d861f0cea 0x1a541bc86929273 0x245e48b865a9277 0xaa2252c48b0949)))))) (q (q (q (q (q (w 0x1c4437b493d801a 0xc1c2d1493f8df2 0x2be06380ae860f 0x117437b84e50df1) (w 0x250e441868e9283 0x2ba22ec45d0aed 0x4fc13e40af8092 0x1bdc28e86f284fb)) (q (w 0x218e2758862928b 0xb324a3c64f0cca 0x252e17189498506 0xdc04782c7001d) (w 0xe92163c3c1077e 0x241c339494d815e 0x25364a683fe920f 0x1ab2163c3c9058d))) (q (q (w 0x19e24a7c6af1152 0x187635086610c3a 0x7da025c04b07fd 0x13ac35748cd919a) (w 0x254e287858692a3 0x199a026c04d001d 0x1e431b49558486 0xde436e49578d2a)) (q (w 0x147437a49598da2 0x144c377495b8de2 0x1aba28bc95b0a2e 0x48433c495b8f0a) (w 0x257e4ad86b292bb 0x1aaa3f5c7eb11ed 0x1c4a47bc6a70f4a 0x11c007496184be)))) (q (q (q (w 0x8da4b2c3c312c7 0x145c2c249678486 0x25ae43c867092d3 0x1ac24b6c9550aed) (w 0x25c6359896f85a6 0x5e408a49738d5a 0x25de0c4842292eb 0x19da4bcc451077d)) (q (w 0x45234fc69f0f96 0x1d04324497b824e 0x25f636e86d10cf2 0x25fe1cc80c10729) (w 0x5da493c9270249 0x8ce11b8233034e 0x2582434c8690d61 0x105c349496183a6))) (q (q (w 0x19d24c0c6a10d32 0x11ea4c1c69d00fe 0x10dc316447b9216 0x1a6c43c8672930b) (w 0x26261a682ce930f 0x262e357851d0d59 0x8224c6c3df11a1 0x21a42c2409f813e)) (q (w 0x263e4aa868e90d3 0x23fc1df49918af2 0x7dc10c806e9327 0x1be420b86ea932b) (w 0x12e02583c0932f 0x1a3c4ccc07f0ccd 0x267621e86a69337 0x1aaa4cfc6150d5d))))) (q (q (q (q (w 0x2394387499d933a 0x268e20b86cc9343 0x19824cbc9970d9d 0x5ec08a495d92ba) (w 0x15460e4855082f7 0x1ac23d4c7a90c71 0x16124d2c6af0f56 0x185c35749a79316)) (q (w 0x26a62b4828b0d66 0x26a23b8c7710965 0x121437b49a98aca 0x18543df865c9357) (w 0x1efc30a86748f7f 0x268e4d186e88f7f 0x12ca4d6c3510a65 0x12924d7c1b50366))) (q (q (w 0x1b5c36c8683027e 0x1a41f644a58cae 0x50a1f6c3a10752 0xc5c1b242b38566) (w 0x8c216dc2d905b6 0xb6a18bc243039a 0x16b216dc5a70c26 0x1a3a1b2c421083e)) (q (w 0x15b44a345a78c56 0x28c33346d78d5e 0x1acc36b89550ca2 0x137c27781a48147) (w 0x77400182ff09ae 0x38c06280fc8007 0x28e2b280a2818b 0xe2f185c50005)))) (q (q (q (w 0x38e11387930d65 0x77619f83ad04f5 0xc01081750665 0x18140ee855d01c6) (w 0xcfc28885bd0b8a 0x16140ef83ef01c2 0x1fdc09c813f027a 0x159445487a70a3a)) (q (w 0x14d2001c7e705a2 0x22a40c4831d0186 0x1e143c987a711ca 0x1984010c7b90c3e) (w 0x147400185850aca 0x225a001c0a3099a 0xc35640a38676 0xa6c27e84968007))) (q (q (w 0x1084442857881c7 0x4e622686fd0e1a 0x11aa001c0030d5d 0x106c46a413d81ae) (w 0x89e12588da83bb 0x128c19f8139089d 0x38c472858301c2 0x222447141398906)) (q (w 0xc8424b427b89fa 0xe2b480028667 0x161c0d081ab02c9 0x108444641a18346) (w 0xeb630783628347 0x1c3a227c88f1091 0xd8c3d9446b902a 0xae425143638dfa))))))))) (q (q (q (q (q (q (q (q (w 0x184c1b142b98a46 0x1b421b1c0230e1a 0x133637986c30fda 0xa641cd80bf1235) (w 0x15e427e86910d26 0x1a4c4c0869b0fda 0x79c1cd44df8d22 0x1b3433a87290532)) (q (w 0x79e3c285790d7e 0x16ac30880131145 0xa6421087690e1a 0x13f42b986bf0d9a) (w 0x10544bf460589d6 0x4940ec82308d37 0x1ca42df85db105e 0x16b42d8813911ca))) (q (q (w 0x15cc37786bf0d3a 0x49621080e309d6 0x1e0435e80210d7d 0x843664125824a) (w 0x256c09281398d96 0x176e0ef87e702be 0xcfc29a869b1061 0x1af2081c1ab0206)) (q (w 0x14d627587810042 0x1a6e37380210dd1 0x19d43c085b30c09 0x79c29a84170d7e) (w 0x1e040c585da83cf 0x4e43f386bf0e52 0x624092453588c2 0x14d43dc87930f0a)))) (q (q (q (w 0x4e43f3815f08c2 0x13fc4d0412583be 0x223c489879d0dde 0x137c34d84410886) (w 0x4e407181df024a 0x14dc09c81e70fce 0x40a092c7e702be 0x1ca414c879509de)) (q (w 0x133431787a71152 0x1bdc36186d10d42 0xfbc2b681250de6 0x15a43f38003098a) (w 0x1104221846a8207 0x169c4a741258d36 0x108a0f3c20b0273 0x9ec1c6846102c6))) (q (q (w 0x9ec47281250f96 0x2014377869d0cea 0x844c341258d3a 0x15b40f3812509d6) (w 0x40c2b4800307de 0x13bc0c184988043 0x41c0a2825f034a 0x17142f185df0f1a)) (q (w 0x144415780e10b7a 0x1e9c45481ab067e 0x1bdc36189450c5e 0x57c1f780210de6) (w 0x15a43f38003098a 0xe5402e87968007 0x201422740218736 0x4960f283988207))))) (q (q (q (q (w 0x6961dd85570529 0x40a0d5c2b51031 0x120c3b085890776 0x12640c485768207) (w 0x15a44d341e789fe 0x10f435d40038006 0x1594001433f8d6e 0x113e42c855c8007)) (q (w 0x11ae411892d0b39 0x1b421f1c3e311a1 0x25c2266c6cf05a6 0x1092001c6ad0006) (w 0x1a3a212c0230c36 0x159400144df8a16 0x1a9448986aa8007 0x50a29ac95b1346))) (q (q (w 0x1a7a0a1c385087e 0x13d4358443f8eca 0xc7419945db8aea 0x199c3e286388667) (w 0x147436646058d4a 0x1a6e28e86be8c37 0x1a2a34fc51d0db1 0x147415a865d0f32)) (q (w 0x211433f46d78d36 0x1b5c3b586530d7e 0x2c04946538fce 0x129634f84a48daf) (w 0x129234fc2991271 0x1e9c35744a58ca6 0x129447e86538556 0x129600184c30982)))) (q (q (q (w 0x1a9435782990c3d 0x1a7c351461f8d46 0x129410786a50d66 0x1ab400184c30982) (w 0xf744d483a0894b 0x129600184a5084e 0xcfe34d833f0b09 0x1acc00184c10c3d)) (q (w 0x1a6e14c86148c3f 0x23da329c6530b45 0x129430f86530a3a 0x10f4081469f8006) (w 0x1a7c34e86d90dd2 0x129430f8653067e 0x168a081c0030982 0xad4449433f91fe))) (q (q (w 0x251419f89350dba 0x130408186f70d86 0x1ab430f84a50006 0x40e4b0867c8007) (w 0x1acc4b785690005 0x64c0ca81f68007 0x109c1ee83a0867f 0x159400186ac894b)) (q (w 0x187e24187b08007 0x1aba329c9910d65 0x31c037469f8f72 0x105c35240498092) (w 0x1bbe4168650818f 0x85c347862b0cfa 0x105c3294769841e 0x1aac35987690d4a)))))) (q (q (q (q (q (w 0x1e0c31c46538d5a 0x1ec23b4c1cd12aa 0x40c326476b839a 0x187c3f581d3042e) (w 0x1a3c35686a50d4e 0x1a943b486668207 0x187e081820f042a 0x18dc45588af0d21)) (q (w 0x85430f86650c9e 0xc081820f0426 0x40e32986a50b26 0x40c30fc3d30ac1) (w 0xe32985930006 0x193c31b88ab0d21 0x133626686ca8207 0x1acc356800312dd))) (q (q (w 0xe161c2879e8007 0x1a9435584171321 0xe2b280028c9b 0xa9a068c19b01a1) (w 0xc4444b419b873e 0x28e18880a2854f 0x259a329c3c912f1 0x7344774769839a)) (q (w 0x154e16085528f1b 0x520cfc51f033d 0x222c27c479988c2 0x13c629084f089f3) (w 0x1a9a3cfc05d072d 0x1dae34786a50ed6 0x1dac3d9c4830d59 0x83c21b86248ed7)))) (q (q (q (w 0x1a3c3b580030cce 0x3d607a84688ed7 0x1f1633e853d0d1d 0xbd4179832906e9) (w 0x1fb620b895a8fd7 0x15542a581b10391 0x159432686b28363 0xa326c20f0ada)) (q (w 0x1936326856d130a 0x1b2a099c1330fc9 0x240c33c461b8c36 0x72c3c147f78ce6) (w 0x86c26585609033 0x15b43b5482d87d6 0x21160ca85548ed7 0x1ea635387a90cf9))) (q (q (w 0x1dac228856d0005 0xd2425540038c9a 0x6e425543498696 0x6ec299434b8962) (w 0x6dc38d84ac8377 0xb7c23c41b78696 0x6cc0da84ac8c9b 0x11c423985608367)) (q (w 0xd341a884aa836b 0x11c63bd8036869b 0x158238dc7a90d49 0x14c43d0476b8b1e) (w 0xf8426385608f43 0x216627285388f53 0x1bda442c96b0d31 0x1aba444c6f9119e))))) (q (q (q (q (w 0x198238ec8890e3a 0xa22444c67910c2 0x17ec1534289857e 0x1d7437942a784ea) (w 0x34606889188bf7 0x1ba433885d90cb5 0x223624288248ebb 0x224e34788250ccd)) (q (w 0xcd406a80970fa5 0x200c42e846708d2 0x25e20b87df0f6a 0x1a8a06ac4bd0f41) (w 0x72c3d847d38b8e 0x145628a88588f63 0x16e42ce807b10e1 0x216403d839090b3))) (q (q (w 0x21662d885ad000e 0x13e2438c4850f61 0x1a9a1b2c88b06ca 0x19f431c81d30e2a) (w 0x1c5628988ce89f3 0x108a445c1990055 0x92c2ae85b10e4e 0x1e143c9833303c2)) (q (w 0x1ee408d8717090a 0xa7e15f829e83c3 0x225e1bd83790da5 0x1b42392c1cb0e49) (w 0x61437286ed0806 0x9ce13982ba830b 0x249207ac40901e9 0x117c40d835102da)))) (q (q (q (w 0x1f84023808d107e 0xf0a15dc8c70e6e 0x11c00587211312 0xa3a376c3a71256) (w 0xaa241fc4c30b1a 0x24c1d2800b0866 0x1d9c2d148af9222 0xf34457803301de)) (q (w 0x45e08b8720919f 0x85c10986ed119e 0x1ea4147821b097a 0xf3408b47a9879a) (w 0x233e200832e822f 0x269a468c03f0f1d 0xefc21b88d58ac6 0x1a8c46886aa91b7))) (q (q (w 0x163c2b186b10a2e 0x1ea441f84c7097a 0x23be28b84de91a3 0x84c41f85630ace) (w 0xefc07788ae91ff 0x10dc1a048af8786 0x9c03688eb0683 0x1fa445782830552)) (q (w 0xaec10b883f065e 0xf34109858f11fe 0x15f4468821b0f52 0x15ac35742bb8f52) (w 0x1ea62b686a88afb 0x9941aa483f880e 0x1acc23480f30b12 0x62441f86a30576))))))) (q (q (q (q (q (q (w 0x1aac0e581ed03d6 0x199c35986390cfa 0x3ce15d804f0c5a 0x1b414180270551) (w 0x168c39080471256 0x11e1e680f3086e 0x207404980ef077d 0xcb4154800b0506)) (q (w 0xf3402383a5074e 0x1a1c21c8684808f 0x1c8403887c480db 0x246a079c62d086e) (w 0x15d42bc8315016a 0x101c1c083f707ea 0xf4c1e040b58fa2 0x164c30f426588ae))) (q (q (w 0x94e129823a862b 0x1e4230fc62b103d 0x1f1631b86951276 0x2076359840d0d49) (w 0x65a3fcc8970ff1 0x15dc35948af8a56 0x242868995047a 0x1a6c34e450d89c6)) (q (w 0x18ac2c5469d8d22 0x11f421b86a50d3a 0x159c3a7843101f6 0x83c27185410a1a) (w 0x164c2b083dd07ce 0x160207dc50f096a 0x33e0f9806f019e 0x1c1c218c36f0361)))) (q (q (q (w 0x33e06781f704ae 0x7dc46682510861 0x1b8c34d86b884a3 0xa6436144318d8e) (w 0x143644f839908fb 0x150637284eb0dc5 0x12403787a304a5 0x24067856f04a2)) (q (w 0x15841ee8219042e 0x812024c4b50b26 0x1a32037c81f12ae 0x1bc33e4205902e) (w 0x1242b6806f8b4e 0x6e409a811301f6 0x12ac258850f0a56 0x16dc10783150432))) (q (q (w 0x81434d4049896a 0x3ee340868b0cfe 0x6e63fc88970d89 0x85c107804902b9) (w 0xd44574049896a 0x574102c2cd1246 0x85c18a856107ce 0x44425a8593041e)) (q (w 0x85c18a82050092 0x12d42c9856107ce 0x44627c87c48093 0x1aba102c5a70cfa) (w 0x1eec3514251890a 0xee2258c40d04a7 0x1a9425886d30c16 0x1e4436e43b98372))))) (q (q (q (q (w 0xee4258c6490d1a 0x1604102856d0372 0xcfc0cc855508ea 0xf9c0f881f5025e) (w 0x86418a856107ba 0x85c006815d0556 0x12425a8593041e 0x150408c849c83e3)) (q (w 0xbc4210840d0cb2 0x1a8c14c88a5052a 0x3ec0dc84b10d4a 0x340ae82ab04e2) (w 0x15841f383dd0092 0x86418a820f042e 0x3ee1288593096a 0x169c0ae82ab0221))) (q (q (w 0x3ec2b68219062a 0x83c10b8049001a 0x12d42c9856107ba 0x1ba07dc20f0cfa) (w 0x14a425681350ad6 0xc54107821901f6 0x1114401406f896a 0x1adc432878081f7)) (q (w 0x57415580fa8223 0x1a9427184310222 0x1bc2b28563019e 0x124005800d03e2) (w 0x85c2b083e707ba 0x164c10c8315041e 0x1d143534049896a 0x124355406f8b4e)))) (q (q (q (w 0x1c6a088c06f019f 0x15b40248821012a 0x86431c41118222 0x1c041ca41118222) (w 0x31c359415d8d92 0x15a44af40c7819e 0xb1412940c7818e 0x6e42db87ec8373)) (q (w 0x12d435286a906f6 0x31c3598049030a 0x1a8a063c111019e 0x1a9435481858fae) (w 0x31c3a983d70aca 0x74c2dd41118222 0x158c36f86990dd2 0x1a1c06385650ace))) (q (q (w 0x1aa20dcc0490d92 0x31c2b286a50806 0x24f445f40c78372 0x1d3c283806b0752) (w 0x6e62c685810a12 0x1c1c0d883290751 0x6e412b81f30afe 0x12d43a9858d07c2)) (q (w 0x6e62b6862c8363 0xf3435386a9087a 0x6c435986ab080e 0x7c60248401018e) (w 0x1aa42b684590095 0x231c142876f08e2 0xcbc032806b001e 0x86425a87790fd2)))))) (q (q (q (q (q (w 0x31c0f880cf080e 0x15b426f404b8802 0x1ba0f9c50f03e3 0x1aa4067804b0ada) (w 0x6c435980cf080e 0x1aca025c401018e 0x85c025406f907e 0x31e20386b28097)) (q (w 0x19f2025c20f0095 0x33e1c086390f7a 0x6c6350856d0dc9 0x18b2102c56b0d25) (w 0x124355828590f6 0x15a44ad4295841e 0x256a14ac2950096 0x12c14a83b98ad6))) (q (q (w 0xf862be862c852b 0x157201ec03d0921 0xf402f81e310ae 0xc7c2d685a50b92) (w 0x15d41ca818d017e 0x3f201ec37b1142 0x17e23b847f0196 0x7aa065c7450d29)) (q (w 0x10dc4c941e38ab6 0x83c08844318b0a 0x3bc1e1404b8096 0xd2a088c34d0696) (w 0x3a23ac3bd01de 0x216043808508e2 0x12763a7806b0bd5 0xbd2258c3d10e95)))) (q (q (q (w 0x5ba2a0c371098a 0x22ec2de4555831e 0x73c0e8800710a2 0x4416d457f8ab2) (w 0x16ee27a880085b7 0x1f842e4c81b0fd5 0x182e1e682c50976 0x181231dc2990c75)) (q (w 0x1daa302c1df0242 0x22cc1f0467f87a6 0x12f403f43e1888a 0x6bc2c44687896a) (w 0xf2c35246958b0a 0x1a661c0837b0d4e 0x22e40f480bf0a09 0xaca0f4c11b0002))) (q (q (w 0xe2431787a700ea 0x1d6245855d10a6 0x10c41bd83c90d49 0x122c42186a70e66) (w 0x15b409c42b38a3a 0x28411941398ad2 0x16b42e28141048e 0x1bf40e9861f100a)) (q (w 0x15ac224868f0b72 0x19f44a788a90b12 0x18ba050c6ad0456 0x15ac357807503f6) (w 0x9ec47280a10b4e 0x19f431c81390d52 0x1aaa03ac6b30d5a 0x18bc21c81fb0566))))) (q (q (q (q (w 0x169c2b586af134e 0x1192050c6ad0cfa 0x10dc353868f07aa 0x162406c856b0d56) (w 0x19f4050894f0e7e 0xf7c1d940a180ea 0x1ac074413980d2 0x7ee27b80e88283)) (q (w 0x1d9c005c00b1255 0x642a0422b859e 0x1114316401987d2 0x1c17e80a68567) (w 0x1572053c1d503ae 0x16f405381d784a2 0x1fbc46286950a3e 0x8942b586af01b2))) (q (q (w 0xe0433e84450566 0x74c2b481d6814f 0x75e354856d0d1e 0x14f2128c67d014e) (w 0x1a3c12887d1075e 0x19f405386a90ada 0x1aa42b4894e814f 0x253a128c6990bd2)) (q (w 0xb6203ac0750ac6 0x4dc008800704ee 0x1d425684b90ca2 0x25415582510d46) (w 0x2042de83c70782 0x10dc09a80710086 0x14f406f850f101e 0x142c3e887470c3e)))) (q (q (q (w 0x29c353867d0c56 0x147421840118ab6 0x12dc1a684748087 0x10c356875f0e6e) (w 0xdec35286a70d32 0x16f408087268087 0x161404684471252 0x4d4256850f0a5a)) (q (w 0x156c06f83910406 0x1dbc23a83bf00e2 0x1a8c05086a70cfa 0x29c2b586af0086) (w 0x1a3c2b3856d0d52 0x104c08c40758022 0x13ac2ba84990776 0x932040c4b90ca2))) (q (q (w 0x1e1408d81890186 0x17c439387b90f26 0x148406f82670b7a 0x156c33e85850a3e) (w 0x20403a83c1086e 0xe2402186a30142 0x1acc2b686a9070e 0x1a3c2b586af0ace)) (q (w 0x29c35385570022 0x2034279835480eb 0x101c400857b0d2a 0x1d41e486ab0872) (w 0xdec35280430d46 0x15b435786b30d52 0x44347856b0ace 0x4605386a70cfa)))))))) (q (q (q (q (q (q (q (w 0xf241d0828b0c2d 0x100440e84070d56 0x1e142b880a70d4e 0x74c00888288087) (w 0x10c357856b0d1e 0x216c35640758cfa 0x1abc05386a700ea 0x37c48e40758086)) (q (w 0x12b425c86510276 0x1284294861f026a 0x74c03a86a30142 0x1abc2b5868f0b4e) (w 0x14dc33e85710086 0x12e416d86508087 0xf041ea84ad0c72 0xaac355813500e2))) (q (q (w 0x187c29e8521086e 0x18b43b687470e7e 0x1a9c29b84df01be 0x169c2b186af014e) (w 0x1acc2b3868f03a6 0x1c12038c67d0086 0x159c34780710a1e 0x253c33e80430d66)) (q (w 0x1acc2b385a70ac6 0x254c2f440718086 0x169c03886a3129e 0x10c35985630ace) (w 0x440eb80a70d4e 0x20c35440118cfa 0x1abc2b185690d66 0x18ac00886b106a6)))) (q (q (q (w 0x15dc0c3891e8087 0x111c22484fb0aea 0x1aa4273830f0a76 0x1abc43389a50d66) (w 0x1a3c2b585670ada 0x44358867d0086 0x1aac1ed805680e3 0x1f3c4008401103a)) (q (w 0x1abc35986a909ce 0x1a3c2b585670ada 0x1ac403886a30086 0x1ac01540118022) (w 0xe841d282a50087 0x1c6410862c80af 0xf1a03ac2c30f15 0x12e408e4081878a))) (q (q (w 0x53408a408d82a6 0x29e1a6834a8143 0x26b4299834f077d 0x10bc1d241018fca) (w 0x39423c413b80d6 0x75e01b84570782 0x9461e18475077d 0x9de16483bf08aa)) (q (w 0x55e0ab87e50959 0xace15f82a105d9 0x49e093855512f5 0xb662b4830509c1) (w 0xb6e37887c10d79 0xbb62418489028d 0x39e07380e50411 0xffa182c3dd0e59))))) (q (q (q (q (w 0x1962187c3a10b5e 0x17241df434b8e26 0xe46216879a86ab 0xcc21d7c63b0c79) (w 0x112405143238646 0x5d42f385e5005e 0x171c33541758676 0xd4412843b38cd2)) (q (w 0xf5c25d82c507b2 0x1b41a586e086a3 0x169c0ae862d0872 0x22e045800e80db) (w 0x73434988ab0c6d 0xd2e27c868e82bb 0x18e433388ab0d49 0x193c0e6864a8777))) (q (q (w 0x1a3c0e68604878f 0x1c21ecc6670ca2 0x15841eb80718426 0x159c2b283d9116e) (w 0x169c1a543d98b1a 0xf641f4c20f0697 0x16342b0856707ae 0xeec2b383e887b3)) (q (w 0xfa61ec86a30ca2 0xfa41a5c2130695 0x167c35443e98ace 0x1992218c6ab0d4a) (w 0x10c433786711186 0x19bc1bd866a8863 0x10c6218867c88cb 0xebc1bd84030729)))) (q (q (q (w 0x10c431e86410c86 0x9e435143af8426 0x190c455867084f3 0x9e613c865b0d76) (w 0x19bc320815d0efd 0x1a9413c86b90cb2 0x9e61bd86a482bb 0x1964320877f0d8d)) (q (w 0x5742ad846504f2 0xf642b38565075e 0x16342b083e907a6 0x1a144b086e082bb) (w 0x1b213cc6590d2e 0x207c0e989170806 0x19f4347837b0b4e 0x85c352804b04f2))) (q (q (w 0xfa41e9815d041e 0x15842b3856507b2 0x86c4a1406d8b1a 0x159c03683eb0432) (w 0x250a036c58d0ac2 0x158403683dd0ace 0x33c353415d8b1a 0xf940ae820f0d52)) (q (w 0x1b41e683dd1042 0x1c42b2858d0ac2 0x158403683cd07ba 0x1b62c685650ace) (w 0x187c038c5670d1d 0x130c328867d027e 0x1b425a86ad00da 0x1c4c454865c819f)))))) (q (q (q (q (q (w 0x4fe35685a70ab6 0x4fc34488a90d15 0x130c2b385630b4e 0x1aa209fc06d096a) (w 0x5762b286a70702 0xd1401485070aa1 0x8ac1988035069e 0x83c115c6ed11b6)) (q (w 0x130c25a84c1042a 0x5741e6858d00da 0xdec32a413f827e 0xdec35a415d8cb2) (w 0x4fc352434f8d72 0x155c0908729075f 0x13041a784c302ba 0x5762b2813f00da))) (q (q (w 0x4fc0ae820f08c9 0x159c13c413f8aca 0x1b42b284b50986 0x4fe1d7837b027e) (w 0xeea0aec4450d4d 0x9e61c680cf042a 0x9e4325865f0c61 0x130c06782150532)) (q (w 0x33a13cc06d027e 0x13043518279041e 0x1304351427980da 0x1e1c353434f80da) (w 0x12d4356813f069e 0x4fe2b286a900da 0x130c35283cd0455 0x9e403684c1096a)))) (q (q (q (w 0x1634067813f042a 0x3aa036c0cf041e 0xecc33b40cf829a 0x4fe455866081d7) (w 0x15b4109886709bd 0x9e62b6834a8457 0x159418a85350d65 0xc13c822b097a)) (q (w 0xc561a8875484f3 0x9e20a8c1510e69 0x10044c842798436 0xd341a4856d129a) (w 0x2524005434b806e 0x12ac1a58033059a 0x159410b821b0d66 0xc1a005c279097a))) (q (q (w 0x86c0238451084e 0x2a166c213042e 0x2e13c82cd02a2 0xbd41b383690b31) (w 0x5b616184af02da 0x15b41fe826d01e1 0xe9c2fc896301fe 0x3c600780ad0742)) (q (w 0x169c442896d0195 0xb7c2a784e30ada 0x1594359859901e2 0x114c18740cb8ac2) (w 0x3c05680cb084e 0x12ac0a6816b057e 0x5b401b8315095a 0x158410d800b02a2))))) (q (q (q (q (w 0x84c2b28217097a 0x10dc4d2400b84f2 0x143c10981f0815b 0xf7447b400b8016) (w 0x1fbc27840cb879a 0x19f435786ab0d4e 0xf341ee86b30196 0x9e40a986670aca)) (q (w 0x7cc256400b8016 0x85c25e800b0426 0x32e2cc828e8017 0x8ac078c4c30e59) (w 0x1b9a07fc27907ba 0xaec06541518b9e 0x5ae25d83148197 0x5b60e584830715))) (q (q (w 0x125a04bc695012d 0x7c62ab8575071e 0x161a0f9c3790e71 0x14e42e6858509ba) (w 0x24e00480928457 0x3a004c0090161 0x23c007406380c6 0x2ae055800e811f)) (q (w 0x2d2007c065001d 0x11541df4065887a 0x132058c373068a 0x113a045c08b0156) (w 0x7b2055c5570ab6 0x227a05ac1d100aa 0x110c46b403d807a 0x110c06b846884db)))) (q (q (q (w 0x10dc1de877081af 0xc1e13d89a0859b 0x107c3db831f0ae9 0x108402c8396861f) (w 0xd5423988fc862b 0x21ac3e384bb058a 0xc7e1eb82170036 0x149a1a2c3331055)) (q (w 0x11ea055c11b0156 0xce1b98033068e 0x2c21a5c2c512f1 0xcbc09d80e90652) (w 0x5f408a434d87ba 0x1294486856f0256 0x5f61ee872e822b 0x21521a7c58f1065))) (q (q (w 0xd463da83950b96 0x37a1aac49510e5 0xf5437d43678396 0xb7402d801286e7) (w 0x16b4190831b0736 0x48c08d88230b52 0x155c24d87810242 0x148c22542dd8532)) (q (w 0xcb4154438b8ec2 0xf2416583be871f 0xece22688dc875f 0x21616482cb0109) (w 0xf0c1df8087014d 0xf6206803c810f 0x1f5a1ddc42b0fd1 0x14ac03a43d7881a))))))) (q (q (q (q (q (q (w 0xf662b6868e80eb 0x11a1f2c4131025 0xf62023c2170436 0xcb407443d99106) (w 0x128a196c02706de 0x23d20d6c4a7035a 0x115448443e988ae 0x15d414588ce87d7)) (q (w 0x14c42b43fd892e 0x18cc3c0836508b6 0xf441ea866b0cd2 0x10c627a88830792) (w 0x19bc11585690ea1 0x19ac20f88d30e1a 0x15dc1238765100a 0xb5a115c67709ea))) (q (q (w 0xaac24f853f02c2 0x108c329831d06b6 0x118427a80830cde 0x5863258669071a) (w 0x5841a580830cdd 0x20143fb88830456 0x13d42bb82470eca 0xbc20b0c6770862)) (q (w 0x1b5c167422b8532 0x11fc07283c085af 0x187427a896c81cb 0x1a7a178c6b10d1e) (w 0x199c328856b0242 0x1acc33f821b05e2 0x176435742f18cfe 0x1ac42b586510cce)))) (q (q (q (w 0x187403f81608697 0xd2e1a5835b8d1e 0xd2c218c4bd12e5 0x1a1c347434b85e2) (w 0x163c41685670cce 0x219a178c2f10696 0x864178434b8ad2 0x10042ed86b285e3)) (q (w 0x55c0eb444b8b1e 0xaa40fa800f0652 0xb2c225832f0eb2 0x25cc1e9855f04ee) (w 0x83c48841578b1e 0xf0c22b846f0eb2 0xf4c178815711fa 0x1b5c15483a682af))) (q (q (w 0x23f41e184571222 0x5ec08a41d787a6 0x12a41d3800f03ea 0x132c0eb83310592) (w 0x85c215890d085a 0x55c147834d041e 0x58208ac2f107a6 0x12f410e41578f1a)) (q (w 0xa3c08a82f10dda 0x25043df41f587a6 0x1be444d86f6843b 0x8762b5821c869b) (w 0xcc4013832901d1 0xa3c17881f50336 0xf4c404419b87a6 0x10b40ab86b283eb))))) (q (q (q (q (w 0x112c191832e8897 0xef4104826b0d1e 0xb2c2548915006e 0x84c1f484cb1216) (w 0xbc40fa804f0336 0x66e1e9828f022a 0x7d647088f112c9 0x84c10382cd0995)) (q (w 0x23f41e983c3051e 0x24441dd42078336 0xf0c22b820703ae 0xbc41e9819b11fa) (w 0x1acc0ab868e8337 0x26bc29881bb0476 0x21f402784cb1072 0x9444b941578862))) (q (q (w 0x33401b891102ae 0xf0c0fa845508ae 0x66c2c783d311fa 0x55e17881150eb2) (w 0xd6c197828b0439 0x6ee08a819b0b1e 0xd640dd80d51349 0x1c8408b8265086e)) (q (w 0xaa401388f112c6 0xcbc3ac81570506 0xe9a06ac11505e2 0x1c842d1810f0f9a) (w 0x354237842b085e 0xbc41e981150336 0x45603c88a681ab 0x45e0d989010a9d)))) (q (q (q (w 0x83c0abc34b09bd 0x1cbc355419b8ada 0x1a9c0dc843d0336 0x6e62b589a48367) (w 0x1acc03286ab0e5e 0x1aa4222862d0ace 0x19f435381df0366 0x6ce107867c80cb)) (q (w 0x260a063c0c70d51 0xaac40341bb8ace 0x7d61c783a683af 0x1de03b80730dfd) (w 0x1a3a103c593116d 0x10ac07442098ad6 0xa416c421d86de 0xaac17940298392))) (q (q (w 0x13d449785748477 0x42c2c2425185a6 0x9962b5862c8217 0xc7c10783e700c9) (w 0x18b2032c9730432 0x66c03288210372 0x21ac4b9426b841e 0x196032859904d6)) (q (w 0x9ae05d80bf0139 0x1572165c3570a29 0xb4e24482cd83b2 0x1f8439b80ef0125) (w 0x3be20985788127 0xbc643c856912a1 0x16c328821b0c71 0x73435281eb0bde)))))) (q (q (q (q (q (w 0xbc435442f38486 0xbc635582430e76 0xe0402785c30d51 0x130c14786a703d6) (w 0x19420f5c59307ba 0x120c2ae81eb0bde 0x5f43568243039a 0x1ac20f5c2f105e6)) (q (w 0xc120f5c1eb0c42 0x4143b4428f8986 0xc5a178c3f30e4e 0xbc446442f3905e) (w 0x90c2bc8879039a 0x15e419084130b62 0x1cac43c818b0486 0xb406d82f285e3))) (q (q (w 0x1e4c11980450152 0x179c2d285d1039a 0x90c2bc83210b6a 0xb639588790316) (w 0x8c411b82630151 0xbc40168001020a 0x16942e884930aba 0xc84395818b039a)) (q (w 0x58c43c82430af2 0x50a000c2430af2 0x1e441c181ab0876 0xb615a807911d2) (w 0x1d22022c56901fd 0x11a2054c02b121a 0x25142fd40ff88da 0x58e44881c08287)))) (q (q (q (w 0xe820c5c0910a5d 0x85c3fb41ab8542 0x8c620f882a8383 0x162434a81fd0eed) (w 0x1ee42e807b03e6 0x1dd20fec4550135 0x11541d742438a5a 0xaa619682a8856b)) (q (w 0x15e48683db00ad 0x243a154c2a90741 0xb62021c90d0086 0x19ba178c4e1064e) (w 0x16c2179c66d0702 0xfec1fc87270812 0xc5e0618422860b 0x4be0cc800d025d))) (q (q (w 0x1dbc29688fb006d 0xc7e2dc85d48333 0xe92190c5e30df9 0x18242d64323801e) (w 0x10dc1ff8820864f 0xcbe2fe86fc865b 0x11d21a5c49d0721 0x1f8439b84b70a56)) (q (w 0x15ac4a843578bd2 0xdbe28c86fc86b7 0xbd6161836905e9 0x29a1b4c7110dd5) (w 0x29e3f082c508b2 0x1c221c1c1df07b1 0x1a8202ac05500ba 0x8c309405d8ad6))))) (q (q (q (q (w 0x126a1b0c3610047 0x12ec0da429d853a 0x6d630587e10f8e 0xeb21c7c16b01a9) (w 0x215c24d43ad8b72 0xeb619c83ac875f 0x194213cc56904f1 0x1ac433e86ad04fa)) (q (w 0x131c03685630d5e 0x9f61a783e70ed6 0x6ec10785d90ccd 0x9f4107876b098e) (w 0x1ac4036856307ce 0x1c20ddc6b300da 0x83c0dd864b00fe 0x1dac263806d04fa))) (q (q (w 0x18a2038c6b307ce 0x1e04352842d07ba 0x158c35784e5090a 0x6ee03686b10d46) (w 0x1bf213ec7d30d49 0x8b42d0858b0892 0x5c40b9855d03b6 0x135c26c82fb05fa)) (q (w 0x1b6c2ec8656869f 0x10dc2c543bb8db2 0x1c40dd43bd91fa 0x159c35940718d66) (w 0x7ec19480328377 0x7ee21c89a48067 0x159435483d98d56 0x1acc038806d0ac6)))) (q (q (q (w 0xfce123884887cf 0x256a0f5c1eb0d1d 0x1aa407d82ab0b6e 0x105c353862d0ada) (w 0x1ac42dd86a881f7 0x267407d862d0ada 0x3ee0b584bb0d56 0x1a3c35584170771)) (q (w 0xc35484390c4a 0x3ee355838d01f6 0x15b44c7804b0bb5 0x10261c685790006) (w 0x10220c2c4170309 0x3ec0c286a9082e 0x15ac21f40fb8d56 0x616355841712b6))) (q (q (w 0x9a2204c0fb041e 0xfd41fb80db067a 0x105c2c485850d2a 0x10e41bd80fb03f2) (w 0x12342d040db8d56 0x157426a827f11f2 0xcf4052822f0dfa 0x1a5440583f507ee)) (q (w 0x10e406d85890b0a 0x14dc355841706f6 0x9e444140a58812 0xc2b6804b0d1e) (w 0x10241c680a50d52 0x15b412886b08097 0x12c3a6816b0ae2 0x1a9c22281b8814b)))))))))) (q (q (w 0x294103856d0d52 0x1fc34740a58096 0x86c114863880ff 0x2944c7868f00fe) (w 0x194333857100ca 0x19602582070ae2 0x19a203fc5690d51 0x1f2c10440a58f76)) (w 0x1b7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389091381),(1,136904634491092),(3,218257487577106),(4,981886984288174235),(5,1121524965579645097),(7,959373385405841557),(8,182),(10,123156577083445),(12,8892344063958369771673),(16,27808430139939960274649122),(17,185272809914396),(20,589330793994064302261084176552),(22,31133418915280304348766233),(23,222656339492894),(25,5192891137763879504665255085277333),(30,68725584338968),(31,15704399981),(32,1053954476615459010),(33,8301994212053134778540),(34,136904298946729),(35,75263897380746719300862121),(36,1121528813870391477),(37,136904231067733),(38,873787398487720084),(40,34638576132137),(42,25692477869176789232009237),(43,1013427027637084332),(46,138554236698682),(47,77379554490087314971410584),(48,1076488969238864046),(49,959373384130699413),(50,136902687563861),(54,16980582641),(55,138551015252061),(56,16711950460),(58,132506654990537),(59,26297014565956549695709207),(61,3468379745759724494878),(63,1925210),(64,1013428126947328150),(65,68727060783163),(66,72846340961481333786484887),(67,8560329700476840362137),(69,7158160948402228273300),(70,1085496718316200105),(71,968380584794800279),(73,69823399142073763710132376),(75,563003286044205141),(77,1013431976378949785),(79,855784545655660693),(80,1040424983753687203),(81,1486240109874995269),(82,7379508327999987138612),(83,8560329702126107926729),(84,8302007727800288903324),(85,5704687651),(86,16108044511),(87,102265185853589),(88,72543851184606650820034760),(89,7584047183),(90,46732801245203),(92,423388398255448090),(98,10805797016),(99,138553095626845),(101,75264487753124319992651945),(103,1040449724912836771),(104,1067474619869798548),(106,9187559536327413899464),(107,6510313503),(108,6107619390),(109,129201005625397),(111,3691397151),(113,68726054101069),(114,77379554490087315441582239),(115,100616455331999),(116,77379554481080115716653208),(117,8855392028464830570548),(119,68725584134173),(120,1121528813467664553),(121,1121514519010951350),(122,436900847008587801),(123,3579091738697908314141),(124,1297089475482230814),(127,101553901355201108105560096),(128,72544367774506058138288291),(129,60453153926215184675192885),(133,14631485550),(134,10994736877532027912235),(135,810733705035440277),(136,8560329704325198307526),(138,50033617985561),(139,596759038729728527849284264104),(140,2804202359321729925138),(142,1085496718383702182),(146,3136315825087020687397),(147,8560068465856640999560),(151,130305215496357),(153,8818354411384903893155),(156,1139534415078531225),(157,1013428677709832349),(158,53332622835743),(159,76168525300223492353335321),(160,5192853998051396081279730057412757),(161,1135035764393869382),(164,423388948615307290),(168,1053968771675185248),(171,131956093698230),(174,14362075227),(176,623994323281919228295040688180),(177,1369156412416294952),(179,328785315336847385),(181,136904701567177),(182,7969952763191696465961),(186,235231277369251942769885536290),(189,842268249215500451),(190,1121528813870391509),(191,1058459173606678686),(194,1080987067951849557),(197,8818602140153620652183),(203,77380144857964063808143528),(204,8892375605649576747166),(205,136905305579701),(207,4095659093715321077788),(208,3154452516),(209,68725181472797),(210,68725181620297),(213,990910679573143747),(214,56631426072623),(216,138546787336250),(217,16711589942),(218,75264487748615772428640392),(219,1044962120968954014),(221,1532028),(222,62127776063529),(224,9298280541413661024308),(235,13355409495),(238,8389402701),(240,563008783736537141),(241,45633759518740),(243,8389410861),(244,25390246355724687515082776),(245,136901680930869),(247,32988905938964),(248,68726725189715),(249,5839167567),(250,8154433775210545561748),(253,131957099602011),(254,1013428127551381657),(256,4095600572761775923226),(258,129206844031034),(259,136905372737737),(270,633898146196754209956684857496),(271,74961259975859206752632996),(275,68725181423645),(277,981902372685652041),(280,68725181661261),(281,737844302162181460226912567322),(285,8560262138234817019975),(288,990910129817362633),(289,8892375605648637223070),(292,68727060471853),(297,109957337489490),(301,112712626946228),(302,9445746396616224669777),(306,15772074078),(307,213862461562910),(308,2877975834164675854366),(309,33537051009032),(310,53332488216601),(311,131957302050973),(313,12027664488512367419461),(314,1459212463790161989),(315,8560329705424709935299),(317,8389451853),(318,116561655242859),(322,119859251167329),(324,1040442578087477443),(327,1121528813467639977),(328,46734747705364),(330,1121528813870030973),(334,97926607328967565196673060),(335,8560329694428586860680),(337,990910679573176515),(339,3320792278522405650501),(340,5192893613643958075432951910776984),(344,47834259382345),(345,70126220906305177406480579),(346,1040455223410860239),(347,31133049908326391303356434),(348,56631426211919),(349,1139547609352544425),(355,557140120994469054656531415198),(357,62129588412495),(358,53881573171235),(361,5503410211),(363,569514685130579025731924459671),(364,8781713157804114108586),(365,72544035579927663953559644),(366,382851602958426140),(374,1324112719359836199),(376,8781713157805254959274),(377,981902378591215668),(378,72846340961481884079562888),(379,594281344819634415148780257416),(386,240188780735774452787737542682),(387,4612149932072913584156),(391,68725315903565),(394,562996688168656921),(395,29017651170518961222033452),(396,29017651170518961557438492),(399,29017208394613598349279262),(400,181974409265182),(401,8117540287062723698850),(402,990910679573160136),(403,181974275031068),(406,8265132254601202057311),(407,178675874381854),(408,128106796474565),(409,6577430605),(411,62129655504975),(412,663631),(415,99517682000020),(416,16980508895),(417,68727060938797),(418,53881774686285),(420,127558852665547),(421,76473450434696951258120373),(422,1135039063197188138),(423,33249445018061265873551419),(424,27808503967456348340584482),(425,7584178238),(426,3652874208093711802418),(427,1085494518219448521),(428,1040449724778659998),(429,12550381677),(430,1040449724912951449),(432,29017208394613598349262876),(433,18611159567476680676047782345984671769),(434,1747465382480486459),(435,3691421727),(436,1080987063052664900),(439,1765473183785664542),(441,1013428126947401881),(449,123160000528437),(450,213860850753570),(453,6913015887),(455,9187559539626619887829),(456,9335137998564702724284),(470,4132435505867030642718),(471,213859575300114),(473,5839142943),(476,12550381660),(477,8855491115352408637493),(478,9187491976834303508542),(482,123710025162926),(483,837768498012119080),(487,990910129817165977),(491,68725584339017),(492,131957100642395),(496,100063142174807),(497,990909029500231833),(498,68725584076829),(499,2039932),(500,1013428677844066463),(501,1013428127954231497),(502,614085967448978315447620894901),(505,37781809897340870790176812),(510,9187446939733619212386),(522,216059739791394),(524,62129588101175),(530,37480242601799905119141916),(538,139103053717676),(551,441399496283668516),(557,59379332751380),(558,131957099831356),(565,14352008288843187314722),(568,8892375605648972603550),(574,1135017065582338117),(584,563000536661114930),(594,1121520016971964612),(600,8523409194030191943830),(614,1135039062929473620),(623,12483739758),(628,1139534415078695060),(632,4612185976816408109086),(637,7583752239),(641,132507057873052),(645,12214714427),(646,9298059783108572102676),(648,1765463285496799278),(651,131957100691567),(662,132507192058014),(663,131407411994782),(666,128657894572157),(681,69823399142077063520346248),(702,1532010),(703,31132717844418915826212894),(718,213859441066002),(720,216058464321554),(723,12483739711),(726,213310356422684),(727,128656686538949),(728,217708402933788),(729,8389042221),(730,222656205258780),(731,1085496718383702214),(732,213860246470686),(733,68727060832347),(734,217708537167902),(735,3186987),(736,3136257270044453732370),(738,3219755),(742,7583785007),(745,26374594578),(749,16107151452),(751,3252519),(753,3219787),(757,1139534415213011092),(761,2804179850670448672796),(763,127558851878951),(767,3252549),(768,3187015),(771,59377654865956),(774,1071983719337189542),(778,7248633924),(780,2190737947072354134568794595860508),(781,1053968770869878868),(786,12214583355),(787,33854018603831621241389086),(790,12483739742),(806,557140121178950016089791701152),(842,770095),(845,59380809244745),(847,15704498212),(887,756661366408306743),(893,972895730301067417),(894,215509513912350),(895,2877989338365145890834),(897,1040455223880638665),(898,7382458423),(899,139101912670389),(900,2804202360970796040210),(901,2804125800877313556508),(902,216059135492124),(903,2878034374362090684444),(904,7584178244),(906,7584178250),(907,7181082669),(908,60480320782378),(910,1135039063197073482),(911,62129789820970),(913,382846105198862361),(914,441402796966076469),(915,218259165700130),(916,53881774612516),(920,968391031363518614),(923,1040449725718405270),(924,5839142991),(926,127558852329583),(927,6510305342),(928,391859901389250585),(929,7584014415),(931,647230),(935,139104396091548),(938,1071984270166909129),(939,1071984270166646953),(940,1013430876867567764),(941,6912786470),(942,8634085131779922862176),(943,999916228754325590),(944,6912983119),(945,30240126828564),(946,8389533788),(947,1035941177416278213),(953,128654940856372),(957,1085495069048692899),(958,29140413915156),(960,59380205264969),(961,382838957232504857),(963,463920795237367881),(964,1071983718397690025),(965,1085498367583789254),(967,508967238280945737),(970,7181344845),(971,3136320333084090449948),(972,92365486776373),(974,68726725288021),(975,414377900465627165),(976,1058473471284469929),(978,7382769751),(979,7181492294),(980,1531994),(981,7584178270),(982,1044962120432017571),(983,1071983718196240547),(984,441400597942820917),(985,1884259),(986,50583374045204),(988,8389484580),(989,50583239802953),(990,423386199232012313),(991,1053941280126369860),(993,495452590436704297),(996,53332421550153),(1002,7584178212),(1004,1071984270166532259),(1005,50583239729172),(1006,68727060938832),(1007,68725987065885),(1008,1040453574143418569),(1009,32989308690468),(1011,15705358435),(1016,50033483989069),(1017,3136257265096450080786),(1018,11953976594708134690852),(1019,1135039062929211444),(1021,7382769755),(1022,7181492318),(1023,58830785093723),(1024,68726725288027),(1026,8389091373),(1027,6107619398),(1029,6510043167),(1030,6510010399),(1032,328789163828871193),(1034,68725986730013),(1036,382838957366747161),(1038,138552692940891),(1041,213860716535842),(1042,53881573171253),(1043,4612122919274463846428),(1048,215509514051643),(1050,3468397758508429402131),(1051,51682885574723),(1052,1071983718196240559),(1053,46733204037661),(1054,27505866598602031528951835),(1056,7181320242),(1057,53882177380402),(1058,77380144848956864553525421),(1059,70126220942336723674374345),(1060,2878034383708946268188),(1061,6308716575),(1062,2072666),(1063,436900847008981065),(1067,26106159122),(1068,14457017799935294831572160902160695324),(1069,1085496718316462281),(1070,51682885672982),(1071,360328106927792153),(1072,59380205002793),(1073,68726657818665),(1075,16108044399),(1076,16108011614),(1078,59379332751396),(1079,6510313551),(1080,481932994589155381),(1082,445903097857089556),(1083,3691397167),(1087,990910129817329860),(1088,7584096335),(1089,123157383282747),(1091,68726724976685),(1092,9297969753449839820898),(1093,130305819451548),(1094,58829375496245),(1095,68725986779165),(1097,102266661781586),(1098,47834460725325),(1100,68724644552745),(1102,968391031027835033),(1103,68725584338964),(1104,68725584339004),(1105,101553901350688712183808008),(1106,53881774465043),(1107,6107619350),(1108,7181492286),(1110,6107414559),(1112,1085498367583641769),(1114,831929559864841930209755471897),(1116,3557056532),(1118,47834258989081),(1120,32989040255012),(1122,7382720599),(1125,16711590025),(1129,68726725238869),(1130,16980426846),(1132,831929862539108766377941991472),(1135,37781736065328029788094490),(1136,878300893853974677),(1137,7248601156),(1138,843823),(1139,7248076835),(1142,6913007695),(1143,1080992568865931446),(1145,3959873574),(1147,15034138734),(1148,277330609097704149235897352222),(1149,1071984270166646959),(1150,1121520017173307590),(1154,968380583385489559),(1155,1053968768722395188),(1157,88521290481813),(1158,123709890928812),(1160,819742003801809045),(1165,4021732515179359797276),(1166,4132548110150694977566),(1168,47834460635158),(1171,22971509232241996432949276),(1176,123159530414188),(1177,7181205540),(1179,128658296512580),(1183,1135039063197188164),(1184,138554573144173),(1185,123157786034344),(1189,1049456374747553989),(1192,15704498285),(1196,1135024768069632083),(1197,15704498268),(1198,1135006073419169829),(1204,131957100691550),(1206,98964435992635),(1209,16913400038),(1210,788225053687054499),(1211,237712598388891330330897981468),(1214,76170222797047272945188932),(1215,46734747664413),(1221,15705358447),(1222,1013430876733087897),(1227,9298240000219713241181),(1228,131953476304955),(1229,131953879056552),(1230,15034138719),(1231,15704358980),(1234,16108044382),(1235,15705358430),(1237,138554169589859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422355,get4 s2422355 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422355 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c2b4895112d9 0x19405240fb8ada 0x3ec354840d06f6 0x103406d895a814b) (w 0x29605280fb0d52 0x103406dc22b0d45 0x1941c680030d52 0x12c052804901f7)) (q (w 0x82613289a68373 0x10dc47e82d70781 0x6e41e9820f0412 0x12c024821900ca) (w 0xc60188035014a 0xd601b845500bd 0x36c01a845701c9 0x1aa4206821900ca))) (q (q (w 0x1242c9838d0006 0xd601880a50096 0x1d1c27e85250e1d 0x169c35684df048e) (w 0x256c0c6856b0d1e 0x1aa420688d31142 0x12c024838d0006 0xdac01b80d3014a)) (q (w 0x294025820f006a 0xf4c07d40318062 0xc402580a50092 0xdec03282528063) (w 0x66c3544035881a 0xc601880a5006a 0xd633a805b0c8d 0x25ca024c0310d49)))) (q (q (q (w 0x1241ee857101e2 0x12c0b686508097 0x1ab402483dd0cfa 0x1a7c2b581ea8097) (w 0x12c10986510242 0x11c01686a68097 0xc4352821b0c72 0x1ab433e86ab0d46)) (q (w 0xe0a016c04b0426 0x269a02fc02d0096 0x12c032c6ab0872 0x1a3c02f86a90ad6) (w 0x56016804b002a 0x89444182130c59 0x16cc2d6402d83be 0x20342dc881503ba))) (q (q (w 0x19f421e87610d2a 0x17e02586ad0d56 0x9a42b680c704d9 0x1ab43b086950b12) (w 0x18e40fc868f087a 0x10f4016805f042a 0xb62b8804b0d56 0x1a3c2b5806f12b5)) (q (w 0x1aac0ef82131106 0x1ffc3d4405f8ae2 0x1aac079856b0d5e 0x1a9c01886a500be) (w 0xb602586ad005a 0x17e17c840b07e9 0xf0a017c02f0bd9 0x12dc3d68277011e))))) (q (q (q (q (w 0x246a037c3d1058a 0x15d42bc88270636 0x2a052c7df08ce 0x14a42a740c78ad6) (w 0x1ce4187870e81a7 0x239c0ea81fe81b7 0x120c1c5830681cb 0x17342dc836481f7)) (q (w 0x66e151832282db 0x1cdc3ac84571221 0xc9c17f41b98fc2 0x136c24783130676) (w 0x72c43b41d589b2 0x6ae0d5832283d7 0x202c4768805060d 0x5c40ea4209911e))) (q (q (w 0x756279888682e3 0x2ec1cd829901fd 0x183c126801f017e 0x161205dc18d0be2) (w 0x74400340ff89e2 0x86e2ab8874842b 0x16120cec1c70339 0x12e421c82298e7a)) (q (w 0x20c4347415382a6 0x1cfc2c286ad0a46 0xe1c1c485a10872 0x8ac3d9855c8457) (w 0x9362d3873e8457 0x484328822b02a6 0xbe438441538236 0x124359422b85fa)))) (q (q (q (w 0x5f41c740498ace 0x1a9c43388c484a3 0x9960be825104a7 0x12c2b8820f0fed) (w 0x9a6024856b04ca 0xff433682f30f0d 0x83c10386730cd2 0x1f9c025895104d2)) (q (w 0x15ac02486a904ca 0x99640086aa840f 0x1aa4103826986b6 0x9964a88264840f) (w 0x6ea136c56b0d52 0x1aaa103c56d040e 0x1aca13cc6a50806 0x15ac005856704da))) (q (q (w 0x219c063810a8017 0x2c2b5804902fa 0x12410380468017 0x31e0be80d4808f) (w 0x2c0b58049008e 0xa542b581fa8017 0x1aac3d485670d66 0x1a9c02480c7008f)) (q (w 0x128421b84450ebe 0x11c0be89a50092 0x11e3d4856b0092 0x31e35488c50775) (w 0x1aa406388c50cd9 0x219c023800b04a2 0x15b42b5804902fa 0x7ec3ae86ea818f)))))) (q (q (q (q (q (w 0x15ac06380470016 0x101c355400b8f52 0x2c03686b3008f 0x1b43598575018e) (w 0x6ea005c7a90016 0x2e005856b12a2 0xb448387fb0ce1 0x702016c00b0ad6)) (q (w 0x1acc1e680f10096 0xb43d440c78576 0x31c15d86b3042e 0xff2016c00b0092) (w 0x1acc024c00b0fce 0xc4266856b1282 0x31e2b3800b0d66 0x186c36587c30ca9))) (q (q (w 0x81c01687e70cfa 0x1b435980310016 0x122016c56b018e 0x31c03686b312a2) (w 0x269a016c02d0ad6 0x15ac2b686a9088a 0x2e005802d0d4e 0x1ab400586ef0d1d)) (q (w 0x5f4005868f04be 0x12c3fb402d851e 0x266a024c0710ae2 0x6d44b940c78016) (w 0x31c46580710ae2 0x1abc1f0807e81e3 0x1ac407886a70832 0x2c347820f0cfa)))) (q (q (q (w 0x15a44cf40c7818e 0x13d435484a50516 0x1ef40d940f180e2 0x18e407884450702) (w 0x1ac435389990432 0x31c005868f01aa 0x11406c86a8818f 0x31c00582130b4e)) (q (w 0x1d5428783bc808b 0x169c35380d5058a 0x2c0248213097a 0x1160638045042e) (w 0x1c40be804b0ccd 0xb433e4049808a 0x1a940228049041e 0x250a016c0710062))) (q (q (w 0xb435540458016 0x12e14a86b28093 0x1c600582850091 0x12c038800b02ad) (w 0x15c41f3404b841e 0x10141fc404b8096 0x15a403840c7860a 0x10e44344071841e)) (q (w 0x35602480030d52 0x83c2d388a90d5d 0x12c35680710016 0x11601680450097) (w 0x1c6347899d0c49 0x3cc078c02d0016 0xc435282130016 0xb4441806d0d66))))) (q (q (q (q (w 0xc6005868f0096 0x112036c83d018d 0xc406a40c78426 0x32a079c16b01ab) (w 0x3cc018802d098e 0xb4005868f1106 0x12f406540f38096 0x1acc15d88828197)) (q (w 0x2c34784a1002a 0x3cc0258667005a 0x1ab40658044802b 0x56018802d002a) (w 0x1a3c28585f711e5 0x12f4063867d0016 0x10e416d400b808a 0xc36586a90806))) (q (q (w 0x3cc01880490016 0x128406a4003802a 0x3c2001c0150006 0x25a2001c003018e) (w 0x3d4424400b8872 0xb619284e0802b 0xc600185950065 0xe541cb80590fe5)) (q (w 0x121c24488588067 0x3c0fa8322808b 0x12e00184c88093 0x165a063c003099d) (w 0xc2cd40cb8006 0x3c6001859481ab 0x882079c0030445 0xc10f410b8006)))) (q (q (q (w 0xe00183ec82af 0x1aa20b5c56b0cc9 0x10cc120417d87fe 0x6d625b82f48367) (w 0x17a0ddc3c5058d 0xf6c054405f86f6 0x2c605883768153 0x211a013c0270439)) (q (w 0x9141f940a7814e 0x1162ac80448383 0x1aa20fac3030d51 0x114435441fb884e) (w 0x83e22986a8840f 0xc2a109c4290d51 0xfbc184421787de 0x261f780088433))) (q (q (w 0x15ba10ec3ef08bd 0xdec286421f87de 0x88e2ac83548443 0x7a204bc43d012d) (w 0x58c0e241e9839e 0x1162ab804482c7 0x3dc41b822b00d9 0xe042ae82d303b6)) (q (w 0xf2c1d2406d890a 0xfe01f86b081ef 0x1c1a0e2c2670b0d 0xa1c020422b804e) (w 0x906166846a8083 0xaa4198820d04b5 0x6640ad88390c1a 0xe841f480370a5a))))))) (q (q (q (q (q (q (w 0x20e20adc3c906ae 0x43a0ccc0370a5a 0x16441e183730456 0x8ae2f580cd0792) (w 0x2a41b882e31089 0xe84066822b0ece 0x16442c083c90bd6 0x9462078394819b)) (q (w 0xcdc13a81a7065d 0x139424b87150e3e 0x161c3d580e1090a 0x96e1c682d10a26) (w 0xbbc195834706e9 0x227416287e10036 0x58a136c3cb10fe 0x61c2bb402f805e))) (q (q (w 0x1d9420e841b0e16 0xd7c3c7853f0a36 0x9fe1bd807e84eb 0x127c2448189124d) (w 0xdbc2c24285892e 0xdba143c4fb101a 0x4441df428f8a36 0xa2615082888223)) (q (w 0x4ba14ac3690dd1 0x1ac02181f70416 0xe44284874f0a0e 0x4be0cd802a8087) (w 0x169c39f815109bd 0x1cfc06c86d482a3 0x213402182528337 0x1b434742a38022)))) (q (q (q (w 0x13b435386ab133a 0x1abc351861509de 0x159c15180030516 0xca4058406d909a) (w 0x2b605684788163 0xfa41d080fd0162 0x10c2f583c900d6 0x10e0368011041a)) (q (w 0x1262036c7fb0d55 0x13bc32882bb823e 0x3d442488b1058f 0x143c28f898b109e) (w 0x1fec24284390e7e 0x1abc31c86ab0d1e 0x159c1ec820d0d46 0x158c0088043109a))) (q (q (w 0x7dc096810a8087 0x1a3c4278014859b 0x10e443786a30c72 0x10042b386ab0e7e) (w 0x10b421a81810426 0x3d431c40158086 0x35c3578585033e 0x93435541818872)) (q (w 0x83416bc567049b 0x10c109842d002a 0x10e129884c802b 0x159c2d3819b1099) (w 0xa7c10c419b8546 0xcb41144217842e 0xa24007800902b2 0x1d4105801b042e))))) (q (q (q (q (w 0x269a004c06b096e 0x21340048075933a 0x159c0cd80150086 0x8ec40340098546) (w 0x94c03a86a7096e 0xe7c1ce820b0036 0xa8c0cd80090426 0x6e44774009802a)) (q (w 0x1d61a58015085a 0xfac01b815512e9 0x4ac2b3807507d2 0xac1e5842d0356) (w 0x1ac00a80090366 0x2e005829480eb 0xb942a78061077d 0x44c0bc816f05d6))) (q (q (w 0x1d3c26281c7033a 0x213404981570016 0xf2c0d5812b0516 0x2443f81b30056) (w 0x1860358075002a 0x40400582c50f5d 0x24e1ab80648017 0xa2c09580610016)) (q (w 0xf2c43f81ab109a 0x1ac00481b30056 0x442005c01500ea 0xf2c162826d097e) (w 0xac28b806c8057 0x159c0a84061802a 0x1d4004806106ae 0x2c1cf8213002a)))) (q (q (q (w 0xac02582f680c3 0x82c00d80930796 0x2c109839f00c2 0x5400481b300ea) (w 0x7dc152888a8013 0x3542c0826f0752 0x10e436a400b89d2 0x143c015c8c50b0a)) (q (w 0xea417080650f16 0x2c274884d074a 0x5407b80150012 0x1e2c129400b8012) (w 0x143c40380650556 0x24274802b0d4e 0xae0058213002a 0x13416080ed0439))) (q (q (w 0x4ac04787310782 0xe9c15081f7059a 0x84c21a802b0796 0x5400484e90016) (w 0x241f180148013 0x2c16b82128017 0x24034820d09d2 0x1a9a004c563002a)) (q (w 0x3f4056400b81b2 0x158c1d083e90652 0x10cc00882590792 0x1da00ac0090e0e) (w 0x229c40382d3055a 0x1d0c2e683810057 0x18e4358868f0d4e 0x95400a884d0d46)))))) (q (q (q (q (q (w 0xbec37f40158012 0x76c116871905fa 0xe0439c802a8097 0x18e434786a704c2) (w 0x9c1e4800b0d46 0x95400a8591109a 0x95c05480090e0e 0x2122005c00904b2)) (q (w 0x3d428f820b058e 0x121439f84390ff6 0x1abc31c86ab0d1e 0xc3412a884d0ac6) (w 0x2c00880090e0e 0x18b200ac1390017 0x95400a899d041a 0x1c1c219800b079e))) (q (q (w 0x3241d240098012 0x2e1b880e90902 0x11e200ac5630085 0x10b41d080b10682) (w 0x17ac1e483e91216 0x21a2013c011002a 0xae39b83c1086e 0xb1406781330f5d)) (q (w 0x13632683be8087 0x23c012804310d1 0x13421b802b021e 0x9c1f582a1006e) (w 0x242c004842d0742 0x17ac00883c907d2 0x31c0db4027802a 0x27c108802b0ece)))) (q (q (q (w 0xdc2f5806302aa 0x1bec14183e903fa 0x22421683c90742 0x560088015004e) (w 0x1a5433388b900ed 0x229c39c86a3106e 0x21341c08639088a 0x10b41d486a7009e)) (q (w 0xf1c42140278012 0x22c446a402b8cae 0x121449981210056 0x5742c286af0a1e) (w 0x159c2b180110cce 0x2134015c009002a 0x2a013c0270516 0x2e2c8842d07b6))) (q (q (w 0xaa013c015004e 0x10b41ef83a10516 0x5ba013c027109a 0x151c2a487bf029e) (w 0x941c8813109c6 0x238424081bb0456 0x242c00e800d0506 0x17ac2c885630552)) (q (w 0xa2c00a801107d2 0x10b401383c90742 0x56c1c8400d8012 0x19c14182cf0e9e) (w 0x159c2c886fb03fa 0xf2421683a10bd6 0x9c0088015001a 0x334033874e801b))))) (q (q (q (q (w 0x10b4037800b07d6 0x54013800d0bd6 0x30c0cf400b8022 0x5621c86aa801b) (w 0x1c5c3f1800d0301 0x269435781530422 0x98c3fd8799039a 0x199c34785890ac6)) (q (w 0x2c00a86ab049a 0x2642685670012 0x874047801b0aa5 0xd7404887af0f12) (w 0x2e39b87e1058a 0xa02006c1cf0429 0x5614682fd055a 0x1abc004827d0d61))) (q (q (w 0x1f442e40258ac6 0xdec3f84027889a 0x157409287288057 0xce414d831e806f) (w 0x173413185390e22 0x1a3c168846106a6 0x219c35786b1007e 0xf14381403f8d4a)) (q (w 0x242b3803e8087 0x512012c563004a 0x20e4021403f8212 0x62c2584043858a) (w 0x14c41e2404d8086 0xefa021c043009a 0x22541b0404d840e 0x19f44388666809f)))) (q (q (q (w 0x18635286af0d4e 0x462031c8771239 0xa6400a872904a2 0x143c155878b0d46) (w 0x76c3ca858b076a 0x1114242837b1082 0x194400486a50d1e 0x5601280110416)) (q (w 0xbf420781190931 0x52405c804b09a6 0x7640ed822f07f6 0x984242837b1082) (w 0x1944222801504c6 0x1a94357868f0d4e 0x21342b380090416 0xdec44640158022))) (q (q (w 0x1a9435786670d1e 0x159c004801500cb 0x1640114015909a 0x1a6c1cc88b509de) (w 0x18e41bd802b0532 0x1a9435786a30ca2 0x1184004820b041a 0x54037884d0a6e)) (q (w 0x21340328011004a 0x1e7a00ac0090ace 0x16b2011c37b081e 0x98c02540258e2e) (w 0x1574169858b04c2 0x12e28e84450057 0xabc2078119124d 0x13bc35180330e52)))))))) (q (q (q (q (q (q (q (w 0x18e41df834f07a2 0x76c3d3809b0556 0x157416984370f2a 0x1a9c28e837b0056) (w 0x1a941bd87e70096 0x77c35686af0012 0x1a94347837b1126 0x543f3884d0ace)) (q (w 0x1fca00ac0110012 0x74438b849b0046 0xdec2428841039e 0x49424d402b8242) (w 0x1e5a025c1d10fe6 0x1663ca87171076 0x23da00ac5630029 0x1054420406590ce))) (q (q (w 0x161c11681730dfa 0xb2c38f880b0b9a 0x219c35786b10d1e 0x542b386a50d56) (w 0x92033c5630012 0x5435540258f2a 0xeb2034c84d0872 0x17c3e4846701ae)) (q (w 0x1a9435586af04f2 0x14dc00a80090d2a 0x26426806900ce 0x5624284ef0575) (w 0x1fcc1cc81e51265 0x2ac411855d03a2 0x960128717090a 0x7b2004c5630011)))) (q (q (q (w 0x9202fc0550436 0x185437a40238046 0x19b4222807a80cf 0xde433640698cd6) (w 0x30c212406d8cd6 0x60c116817480eb 0x1c7c4208105034e 0x1c4438a83530f56)) (q (w 0x19a203bc5130faa 0x1ee319864b0e46 0x116a03ec4bf014d 0xa9a01ac6bf006a) (w 0x139444084390f1e 0x1eac28987150e22 0x1612044c65b0cba 0x2092049c4410a3e))) (q (q (w 0x16624280ab00b2 0xc540e781d10fe5 0x9401a409b8aba 0x25442bb824b004b) (w 0x27e00486b2806b 0x1d041bc84850135 0x16cc31c86a70d5e 0x29e33386a5013e)) (q (w 0x29e053808d01e5 0x208c1cc82230135 0x1fa04dc05b1172 0x1b4331802700d2) (w 0x29c030866b0cda 0x1b644f807e80d3 0xc3c01380450f61 0x1b2022c63f0c6a))))) (q (q (q (q (w 0x16cc022806d80b6 0x29c030809f044e 0x229c03f404580d2 0x18f4362868100f2) (w 0x1160538061008a 0x19e44a887730f01 0x9c404740698012 0x1ebc3008081057a)) (q (w 0xaac19a860f1072 0x192c03d885f116a 0x694034808d0a52 0x19ac31986690532) (w 0x128423085370cf2 0x24022806f0756 0x1a8411087a880f3 0x1bdc324805b00b2))) (q (q (w 0x26c2d640818012 0x1bc01a8080811f 0x192409f86c2806b 0x408140818012) (w 0xd4046856b0102 0x814366403580de 0x1b44040c1e10002 0x1142308079006a)) (q (w 0x81c38140358012 0x1a4469866900f3 0x1a6004867912a2 0xdf408f897f0e19) (w 0x180409a82bd02ce 0xcd430786110966 0x1ec42f88b50556 0x18cc1d584a10c96)))) (q (q (q (w 0x199203dc6690532 0x47409a856b11e6 0x19a40d2807b0972 0x198c034852910b6) (w 0x118429b86790cd6 0x1a60048035008a 0x1c5c3ed80751031 0x81c38186c30f2a)) (q (w 0x72c02d855d06f6 0x1a3437b89ab0c92 0x9203ac00908c2 0x92c46982070e06) (w 0x11403a89510aee 0x1fa012c069006a 0x216c324805b0442 0xf403f40358012))) (q (q (w 0x1a401a806d00eb 0x963528045004a 0x10941c980c303dd 0x13bc0e783510936) (w 0xac430884109da 0xd6004866112ba 0x243d882110d19 0x26ac4ac8461006a)) (q (w 0x199c01286dd0dee 0x218c32840358012 0x84403040458d5e 0xd43338025008a) (w 0x16401581b0806b 0xf02015c0090cc2 0x2143928059840e 0x12e410880870d1a)))))) (q (q (q (q (q (w 0xf5437b89ab0056 0xf402c402b8012 0x11425c8087010a 0xd401583d5012a) (w 0x1d2015c0250cce 0x960158025012a 0x14a403f81d70f15 0x96012809e8057)) (q (w 0xeba01ac3b301b5 0x226405a85ad0fe6 0x48405585b3044e 0x9601286a4808b) (w 0x16ac00b80f90139 0x15fc00685a10bae 0x25f415c88bd0526 0x15743da81cf03a2))) (q (q (w 0x1bcc36e805b0906 0x166004864912b2 0x16b4411804b0ab9 0x1862d9822701c6) (w 0x8c4248808f0c89 0x1842ab85590906 0x1a62d982270156 0x8c026405980b2)) (q (w 0x240a186f70556 0x7bc0c685008047 0x1d6c0d6803f10c2 0x188c2ee860304e6) (w 0x744149800d0b42 0x16c2ae83450732 0x134413f80ab0906 0xeac168838b0046)))) (q (q (q (w 0x1bcc24181f907a2 0x2429b86490012 0xccc1cd400d80d2 0x5c13585b10b82) (w 0x48409180070b52 0x22941be81e31046 0x72c2ae844f0156 0x1bcc346805b0906)) (q (w 0xb4403480090c92 0x942308059001a 0x182003c2d10cce 0x64328400d8156) (w 0xd9c0a2875b0556 0xe2c2da83070bc2 0x1ab4241827b11ca 0x2ac2d98227008a))) (q (q (w 0x199c003809f004a 0x30c3c18012800f 0x16a430780211146 0x156c16e8823003e) (w 0x48408d8123006e 0x1bcc24180138e52 0x118429b86c308fa 0x16cc02a40178012)) (q (w 0x12242438291034a 0x1af414c80130aae 0x4c241800c8027 0x943338007002e) (w 0x202003c53708c2 0x19ac00486d108c2 0x12a003c0070027 0x2ac2ae85b3044e))))) (q (q (q (q (w 0x16e444780ba802f 0x216c33988e5060e 0x35c29b80970cda 0x21bc2bc84ff12a2) (w 0x1e740048679082e 0x6600486790ce2 0x1224243823100bd 0x156c00b401f8aae)) (q (w 0x7c00640178ab2 0x3604f85b3002e 0x5e35280070032 0x192c43b808d0cc5) (w 0x1c3408c86730dfa 0xe6c43780bf060e 0x156c1bf837d0e52 0x13fc27e85790aae))) (q (q (w 0xa643dd80d712a2 0x19c433484170f3a 0x5c00680090cf2 0x5aa003c6a5000e) (w 0x19b40f983b302da 0x19e403b86750086 0x19dc27a81f10012 0x5e0048679000e)) (q (w 0x16e40c3860f11b1 0x15dc01381f3006a 0x198c03c866d09f6 0x107c21081f1002e) (w 0x13d42308765081a 0xb4433c80070cee 0x144446f40178012 0x5dc336885d1242)))) (q (q (q (w 0x17340b0803b0072 0x17cc0af81190b7e 0x624142870d0b5a 0x21b42bb8489090e) (w 0x1084075878108b6 0x19a414c8765083e 0x19e433b84f5002e 0x5e00480070fee)) (q (w 0x7cc02781bd0069 0x3400b401986f2 0x27c00381850026 0xce43ee40078d4a) (w 0x189a006c6fd051e 0x23141d982b1035e 0x25da009c38101b2 0x5e06184990666))) (q (q (w 0x7e1b884b7022d 0x14fc0b482d50c31 0x17cc0c481bf093e 0x2cc04185bb0822) (w 0x1d9427a85770186 0x97c06f80628043 0x9603f89508047 0x23cc43b80e5028d)) (q (w 0x17cc2ee81d304be 0x160c41a40278e1a 0xc0417681ff0406 0x16f42f185d30bbe) (w 0x156424380df001a 0x1ee424c853b0aae 0x13ec27a8189030e 0x104401387650822))))))) (q (q (q (q (q (q (w 0x13d42bb80c30166 0x204414e400d8eca 0x52c00281e90912 0x4840d081c302ca) (w 0x1c9c22388f8800b 0xd9c09b85730dfa 0x48400281651182 0x17fc2f0870d09d6)) (q (w 0x16d42f681c30b62 0x7ac27f83e509fa 0x17b42f08651000a 0xf942d885ff0b6a) (w 0x27c25084ff09fa 0x9e3338007071a 0x8e42c381a902ed 0x1674127803b00a2))) (q (q (w 0x16d42d685e70bea 0x8fc02e4035817e 0x216c36e40378012 0xa5c1fa86c3088a) (w 0xe6004831d0622 0x2433080370069 0x121c3be86070072 0x15644d584850912)) (q (w 0x2574444849f0aae 0x9c33386f90cc2 0x8042c240358012 0x1d8c37e803b088e) (w 0x6842ab885706ce 0x1c340908861000a 0x16d42f685e10b5a 0x10442d985b10bfe)))) (q (q (q (w 0x1972002c5750826 0x784002864f0ad6 0xe342ba84070002 0x1c01380350942) (w 0x1a5431340058cce 0x111446287390766 0xd636d80278702 0x1284013c0270d4d)) (q (w 0x1c1c681e1006f 0x24141e0403988c2 0x1e843ec8359078a 0x12e413b85290b6e) (w 0xfe0f086ae8077 0xe3401c83c90076 0x93201cc461000e 0xe4132808d0ad6))) (q (q (w 0x27c00286670d62 0xd242d783a0800b 0x11e4062817d00fe 0x4347403983f6) (w 0x1404f87a90cce 0xee2be868e800b 0x1184003838d03c2 0x11604f86670002)) (q (w 0x11404f80470ec9 0x384190404b800a 0xd4c0d3833b0146 0x24fc1a687150f56) (w 0x1fc00485370dee 0x1efa027c0050096 0x11744ad8317063a 0x14dc003838d1282))))) (q (q (q (q (w 0x118403f80090492 0x13c02580050cce 0xd7c221813c80a3 0x4840d087f50e1e) (w 0x220440a82490112 0x205420d85b10bfe 0xe344a0875d12b6 0x13c1248537000e)) (q (w 0x240288667000a 0x144025807e80a3 0x1c1c6803e80a3 0x1fc230804f0cce) (w 0x146c017403f8096 0x1f7429f87430766 0x5c18c86d50aae 0xe141db402f89ea))) (q (q (w 0xa1c3ab80dd0d06 0x118c287828f0b12 0x1fd429f853b0236 0x16b42f685ff02c6) (w 0x7742da85b10e1a 0xb4425f807d005e 0x92c124815f071a 0x1a8a017c4f50aee)) (q (w 0x1d9401786ab04ea 0x14401f815f09ea 0x199c002804b009e 0x21244564005800e) (w 0x120c1c5827b060e 0x91c0774007900a 0x1ff401d4007800e 0x79c07d80010886)))) (q (q (q (w 0x1aaa000c6ab0906 0x243598001102a 0x1435680450cce 0x1600480ca8003) (w 0x265a017c00901e1 0x2438e403b8012 0x116004881c807f 0x87a018c0090061)) (q (w 0x3fc05240098012 0x1a5406b886f0c4e 0x12e20384390b0a 0x13e447880b01f5) (w 0x2028c44d1095 0x824355405583be 0x202cc6ad0d1e 0x834000405b8416))) (q (q (w 0x16602c809e80bb 0x1fc2d781f50081 0xfa402680af02fa 0x1fc49b4041840e) (w 0xf240fd83a10516 0x1c356404d80b2 0x4ba026c68f009a 0x40968129121a)) (q (w 0xe9402083a080b3 0x27a020c3c903f6 0x13c355404d809a 0x1ab449884ff0d1e) (w 0x902026c09f009a 0xc5c14985ad03e2 0x15d42bb88e3048e 0x9402fc48303ce)))))) (q (q (q (q (q (w 0x14c0194025800e 0xdec206889f05a6 0x9ec012868e8067 0x27c356804d08c2) (w 0xce019803c804b 0xf600083db0355 0x8d425185830769 0x1574169810d056e)) (q (w 0x41c3ad404d8906 0x156c1d88233046e 0x18e404c8073009a 0x2dc05e86ab131a) (w 0x91c2bc84010182 0x14437e80fb0b8a 0x13c02f84eb0d4e 0x9ec012868f000e))) (q (q (w 0x120c1c588e503ce 0x68c35240078002 0x1a3c353805101f6 0x9424181e7000e) (w 0x1a2a003c09f0d5a 0x161c382884903aa 0x1360f385f2804b 0x11c2ed404f80aa)) (q (w 0x13e209804e808f 0x1e942d682670c8d 0x20140ee888f0056 0x18dc321863f00a2) (w 0xe9a015c00706ae 0x65c00782e705be 0x16dc47d8159057e 0x12dc294808d023a)))) (q (q (q (w 0x147c1b140538002 0x267447b841b0d2a 0x30c34782450d56 0x256c4a885770d5e) (w 0xd5c02e802b00a6 0x14003853705a2 0x1c42d85348057 0xdb40c782d880a7)) (q (w 0x23ec2a6854b0392 0x12dc294808d0b6e 0xac49884e30a6a 0x1a002c005000e) (w 0x14c002807106ae 0x34a002c00500e2 0x22c4868503067e 0x90c0ac803d001e))) (q (q (w 0x12dc1ed82b3023a 0x11c2015c00106e2 0x7ec01c803d041e 0x241ed8371096e) (w 0x174015801b036a 0xa200dc05b07b6 0x15d427180d3003e 0x16dc47d807f008a)) (q (w 0x16c1b884b70a52 0x14840b8401f8036 0x1441bc80db0d2a 0x1a3c12286a70d4a) (w 0x1abc014c5770186 0x7c4a8895b008a 0x1c002801b00de 0x12dc3ec803c8037))))) (q (q (q (q (w 0x344050800e803f 0x4b40e3854f0322 0x137c287801f121a 0x12dc1ed82b30036) (w 0x4003800506e2 0xf6c09d8502801f 0x64c0ab401f8002 0x7c0698057032a)) (q (w 0x7e0008371096e 0x40fd898d0215 0x6c007801f0012 0x1fa007c007000a) (w 0x1284268885b004e 0xa200dc0070a6e 0x1c007800500f2 0x2544357895b008a))) (q (q (w 0x1b3a002c00f0036 0x14bc005400f8106 0x2e39b80430122 0x19a007c00f0d25) (w 0x1fc43f825b0516 0xa2c38880668037 0x6c03283db0742 0x100403f89510d5e)) (q (w 0xd200dc0050bb6 0x134400284a109ea 0x7e003801b0016 0x14bc29c80e704b9) (w 0x5041d140278a1e 0x12cc161894b05d2 0x83401a8027095a 0x1284268800b003e)))) (q (q (q (w 0xf40ac83db005e 0x176c200801b008e 0x240008007000a 0x13d401d400b8036) (w 0x1c03c85db1262 0x1ac200dc00b000a 0x9e27a801f800a 0x194435380190d49)) (q (w 0x1184168868f048a 0x15d42bb80c31262 0x6c02d8027003e 0x1142ed40198016) (w 0x4400c800b000a 0x2e0e98022800b 0x1c250800d0cf5 0x82006c08300aa))) (q (q (w 0x12c355401980aa 0x14dc03f80070942 0x5fc178802c8037 0x140c0cc82c90092) (w 0xf2415a813b07d2 0x1c00d80010a52 0x1a4a008c011000a 0x1a9200dc69107ae)) (q (w 0x4400d88050066 0x1a008c07f000a 0x4429b84d1006e 0xc41d0401180fe) (w 0x41e483cf0eb2 0x1b0400986da8037 0x57c105800c8027 0x1034007801b0026))))))))) (q (q (q (q (q (w 0x1fc02385db0802 0x4400284a109a2 0x193a006c001000e 0x4c041800d0032) (w 0x3c00d84d10942 0x11c2ed8401081a 0x14008807f000e 0x2e005868a801b)) (q (w 0x24c2d682670049 0x121400b83331016 0x128400582450186 0x1e0068951000e) (w 0x202c2d681c10389 0x14dc003400b8126 0x344a885770aea 0x41c6820b0d1e))) (q (q (w 0x1aac0ee800a800f 0x30c357868f048a 0x344a885750aee 0x2c020810a8017) (w 0x1c2ba8401079e 0x1e000800d12a2 0x5c14584610005 0x10041c684850c2a)) (q (w 0x15dc357895b0002 0x344a88005000e 0x1a92001c00d0012 0x254435786a30d36) (w 0x340028003000f 0x14e41f883188007 0xe3401f83430f1e 0x1ac435185130f56)))) (q (q (q (w 0x15d406186af000e 0x2544002800308ba 0x1ea4001c09f001a 0x1e2b58002800b) (w 0xc11283330099 0x15424285750186 0x2e20083b88013 0x3600282690005)) (q (w 0x2632004c0090d5d 0x400680030016 0x1402283b88017 0x2e04f800b0006) (w 0x2007c1290001 0x1ac000401183ee 0x5e02a85f28027 0x200cc13b0001))) (q (q (w 0x10343d440018092 0x6e001895b0d4a 0x15dc4ad8411009d 0x1f9c4a88003044a) (w 0x5a00fc005000e 0x4c0544015802a 0x53411e801102f6 0x100401e8577001e)) (q (w 0x11da007c0030aea 0xf1448685430a8a 0x1f643bd812702de 0x640008059029a) (w 0x625c83c904ee 0x18e433e81150d4d 0x74000805b0016 0x2c002800d001e))))) (q (w 0x60038951003e 0x104432880150d5d 0x15d42bb80c3000a 0x254400182250002) (w 0x6003801b000e 0x1c4a8800908b9 0x9f0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h96 h114 h125 h188 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422355 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1345 u28 28) u59 59) u155 155),Z2329,Z3642⟩,⟨(R Z496 u3 3),(R Z1661 u161 161),Z2487,Z4066⟩,⟨Z792,(R Z1875 u5 5),Z2777,Z792⟩,⟨Z1057,(R u57 Z2076 57),(R Z3210 u122 122),Z1057⟩⟩,⟨⟨(R u6 Z263 6),(R (R u92 Z1426 92) u96 96),Z2348,Z3757⟩,⟨Z590,Z1721,Z2594,Z4088⟩,⟨(R u50 Z860 50),(R u6 Z1925 6),(R u63 Z2821 63),(R u50 Z860 50)⟩,⟨(R u7 Z1118 7),(R (R Z2164 u105 105) u122 122),Z3319,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1487,(R u63 Z2390 63),Z4023⟩,⟨(R u6 Z651 6),Z1777,Z2690,Z4109⟩,⟨Z913,(R u7 Z1977 7),Z2888,Z913⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z2219 u105 105) u123 123),Z3388,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R Z443 u2 2),(R u63 Z1549 63),Z2435,Z4046⟩,⟨(R u7 Z706 7),Z1827,(R Z2749 u113 113),Z4134⟩,⟨Z963,(R Z2033 u8 8),(R (R Z3099 u122 122) u123 123),Z963⟩,⟨Z1274,Z2263,Z3505,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1374 u89 89) u123 123),Z2333,Z3661⟩,⟨Z510,(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2497 50) 57),Z4071⟩,⟨(R u1 Z806 1),(R Z1902 u69 69),Z2794,(R u1 Z806 1)⟩,⟨(R u6 Z1074 6),(R u57 Z2083 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1430,Z2361,Z3825⟩,⟨(R Z602 u5 5),(R (R Z1742 u66 66) u114 114),Z2630,(R (R Z4093 u32 32) u96 96)⟩,⟨Z873,(R u70 Z1944 70),Z2833,Z873⟩,⟨(R u7 Z1126 7),(R (R Z2168 u105 105) u122 122),Z3351,(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1499,(R u63 Z2398 63),Z4030⟩,⟨(R u70 Z670 70),Z1786,(R Z2695 u114 114),Z4115⟩,⟨(R Z923 u3 3),(R u71 Z1997 71),Z2901,(R Z923 u3 3)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2250,Z3417,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z463,(R Z1555 u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4051⟩,⟨(R u71 Z721 71),Z1831,Z2756,Z4142⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z2043,(R u125 (R u121 Z3148 121) 125),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1291 u28 28) u58 58) u154 154),Z2267,Z3545,(R (R (R Z1291 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z161,(R u92 Z1409 92),Z2337,Z3690⟩,⟨Z519,Z1698,(R u50 Z2547 50),Z4078⟩,⟨(R u65 Z821 65),(R u6 Z1912 6),Z2807,(R u65 Z821 65)⟩,⟨(R u70 Z1093 70),Z2126,Z3304,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1450 u61 61) u157 157),Z2371,Z4015⟩,⟨(R Z631 u69 69),Z1751,(R (R Z2644 u113 113) u123 123),(R (R Z4098 u32 32) u96 96)⟩,⟨(R (R Z896 u66 66) u114 114),Z1958,Z2845,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1146 71),Z2185,Z3375,(R u71 Z1146 71)⟩⟩,⟨⟨Z424,Z1512,Z2409,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u70 Z679 70),Z1799,Z2700,Z4121⟩,⟨Z931,(R u71 Z2004 71),Z2909,Z931⟩,⟨(R u57 Z1226 57),Z2254,Z3446,(R u57 Z1226 57)⟩⟩,⟨⟨Z474,Z1640,Z2466,Z4055⟩,⟨Z735,Z1848,Z2761,Z4154⟩,⟨Z1019,Z2054,Z3158,Z1019⟩,⟨(R u92 Z1306 92),Z2278,Z3598,(R u92 Z1306 92)⟩⟩⟩,⟨⟨⟨Z187,(R u92 Z1417 92),Z2342,Z3746⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R u50 Z1707 50),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4082⟩,⟨(R u50 Z849 50),(R u6 Z1920 6),(R u63 Z2814 63),(R u50 Z849 50)⟩,⟨(R u70 Z1102 70),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3314 u96 96) u127 127),(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1454 u61 61) u157 157),(R u63 Z2385 63),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u6 Z644 6),Z1763,Z2680,Z4104⟩,⟨Z902,(R u7 Z1968 7),(R (R (R Z2880 u52 52) u64 64) u184 184),Z902⟩,⟨(R u71 Z1155 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3382,(R u71 Z1155 71)⟩⟩,⟨⟨Z434,Z1526,Z2421,Z4039⟩,⟨(R u7 Z695 7),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2722 u61 61) u181 181),Z4127⟩,⟨Z939,Z2022,(R u57 Z2927 57),Z939⟩,⟨(R u57 Z1234 57),Z2258,Z3472,(R u57 Z1234 57)⟩⟩,⟨⟨Z484,(R u1 Z1653 1),Z2483,Z4061⟩,⟨(R (R Z763 u8 8) u32 32),Z1860,Z2767,Z4163⟩,⟨Z1031,(R u57 Z2067 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1031⟩,⟨Z1322,(R (R Z2300 u61 61) u173 173),Z3613,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1346 u28 28) u59 59) u155 155),Z2330,Z3644⟩,⟨(R Z500 u3 3),(R u65 Z1670 65),(R u57 (R u50 Z2490 50) 57),Z4067⟩,⟨(R u1 Z795 1),Z1880,Z2782,(R u1 Z795 1)⟩,⟨(R u6 Z1063 6),(R u57 Z2078 57),(R u63 Z3231 63),(R u6 Z1063 6)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u92 Z1427 92) u96 96),Z2351,Z3813⟩,⟨Z596,Z1724,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4090 u32 32) u96 96)⟩,⟨(R u50 Z863 50),(R u70 Z1935 70),(R u63 Z2823 63),(R u50 Z863 50)⟩,⟨(R u7 Z1120 7),(R Z2165 u105 105),Z3320,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z383 1),Z1488,(R u63 Z2392 63),Z4024⟩,⟨(R u6 Z653 6),Z1778,Z2691,Z4111⟩,⟨Z916,(R u7 Z1978 7),Z2894,Z916⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2220 u105 105) u123 123),Z3390,(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨Z451,(R u63 Z1550 63),Z2437,Z4048⟩,⟨(R u71 Z714 71),Z1828,Z2753,Z4135⟩,⟨(R (R Z972 u28 28) u148 148),(R Z2034 u8 8),(R u125 (R u121 Z3136 121) 125),(R (R Z972 u28 28) u148 148)⟩,⟨Z1275,Z2264,Z3517,Z1275⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1403 92),Z2334,Z3663⟩,⟨Z512,Z1693,(R u57 Z2499 57),Z4072⟩,⟨(R u1 Z808 1),(R Z1904 u69 69),(R Z2802 u114 114),(R u1 Z808 1)⟩,⟨(R u6 Z1076 6),Z2086,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1431,Z2366,Z3854⟩,⟨Z607,Z1746,(R (R Z2641 u113 113) u123 123),(R (R Z4094 u32 32) u96 96)⟩,⟨Z876,(R u70 Z1946 70),Z2838,Z876⟩,⟨(R u7 Z1127 7),Z2170,Z3352,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1500,(R u63 Z2399 63),Z4032⟩,⟨(R u70 Z674 70),Z1789,(R Z2696 u114 114),Z4117⟩,⟨(R Z924 u3 3),(R u71 Z2000 71),Z2906,(R Z924 u3 3)⟩,⟨(R u57 Z1220 57),Z2251,Z3425,(R u57 Z1220 57)⟩⟩,⟨⟨Z466,Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4052⟩,⟨(R u71 Z723 71),Z1838,(R u50 Z2758 50),Z4143⟩,⟨(R u92 Z982 92),Z2045,(R u125 (R u121 Z3149 121) 125),(R u92 Z982 92)⟩,⟨(R (R (R Z1292 u28 28) u58 58) u154 154),Z2268,Z3546,(R (R (R Z1292 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u92 Z1410 92),Z2339,Z3696⟩,⟨(R Z521 u67 67),(R u50 Z1701 50),(R u50 Z2548 50),Z4079⟩,⟨(R u65 Z830 65),(R u6 Z1914 6),(R u63 Z2808 63),(R u65 Z830 65)⟩,⟨(R u70 Z1095 70),Z2135,Z3307,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1451 u61 61) u157 157),Z2372,Z4016⟩,⟨(R u6 Z635 6),Z1752,(R (R Z2646 u113 113) u123 123),(R (R Z4100 u32 32) u96 96)⟩,⟨(R (R Z897 u66 66) u114 114),(R u7 Z1962 7),(R Z2856 u127 127),(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),Z2188,Z3376,(R u71 Z1148 71)⟩⟩,⟨⟨Z425,Z1513,Z2412,Z4036⟩,⟨Z686,Z1800,Z2703,Z4123⟩,⟨Z933,Z2011,Z2910,Z933⟩,⟨(R u57 Z1229 57),Z2255,Z3469,(R u57 Z1229 57)⟩⟩,⟨⟨Z478,(R u1 Z1644 1),Z2469,Z4057⟩,⟨Z746,Z1849,Z2762,Z4156⟩,⟨Z1022,(R Z2060 u72 72),Z3178,Z1022⟩,⟨(R u92 Z1307 92),Z2283,Z3602,(R u92 Z1307 92)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u92 Z1421 92),Z2343,Z3749⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u50 Z1710 50),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4084⟩,⟨(R u50 Z854 50),(R u6 Z1921 6),(R u63 Z2815 63),(R u50 Z854 50)⟩,⟨(R u70 Z1103 70),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u127 127),(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1475 u89 89),Z2387,Z4020⟩,⟨(R u6 Z647 6),(R Z1768 u3 3),Z2681,Z4105⟩,⟨Z903,(R u7 Z1973 7),(R (R (R Z2881 u52 52) u64 64) u184 184),Z903⟩,⟨(R u71 Z1156 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3384,(R u71 Z1156 71)⟩⟩,⟨⟨Z437,(R Z1528 u96 96),(R Z2429 u127 127),Z4040⟩,⟨(R u7 Z700 7),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2724 u61 61) u181 181),Z4128⟩,⟨Z942,Z2023,(R u57 Z2928 57),Z942⟩,⟨(R u57 Z1235 57),Z2260,Z3491,(R u57 Z1235 57)⟩⟩,⟨⟨Z490,(R u1 Z1655 1),Z2484,Z4063⟩,⟨Z769,Z1866,Z2768,Z769⟩,⟨Z1035,(R u57 Z2070 57),(R (R (R Z3183 u58 58) u61 61) u190 190),Z1035⟩,⟨Z1333,(R (R Z2302 u61 61) u173 173),Z3632,Z1333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1347 u28 28) u59 59) u155 155),Z2331,Z3645⟩,⟨Z504,(R u65 Z1673 65),(R u57 (R u50 Z2493 50) 57),Z4068⟩,⟨(R u1 Z798 1),(R Z1900 u69 69),Z2783,(R u1 Z798 1)⟩,⟨(R u6 Z1067 6),(R u57 Z2080 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1428,Z2353,Z3823⟩,⟨Z599,Z1730,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4091 u32 32) u96 96)⟩,⟨(R Z866 u2 2),(R u70 Z1938 70),(R u63 Z2824 63),(R Z866 u2 2)⟩,⟨(R u7 Z1122 7),(R (R Z2166 u105 105) u122 122),Z3321,(R u7 Z1122 7)⟩⟩,⟨⟨(R u1 Z386 1),Z1490,(R u63 Z2394 63),Z4026⟩,⟨(R u70 Z661 70),Z1780,Z2692,Z4113⟩,⟨(R Z919 u3 3),(R u71 Z1991 71),Z2895,(R Z919 u3 3)⟩,⟨(R (R Z1189 u8 8) u32 32),(R Z2221 u123 123),Z3413,(R (R Z1189 u8 8) u32 32)⟩⟩,⟨⟨Z457,(R u63 Z1552 63),Z2439,Z4049⟩,⟨(R u71 Z717 71),Z1829,(R u50 Z2754 50),Z4138⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R Z2035 u8 8),(R u125 (R u121 Z3137 121) 125),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,⟨Z1277,Z2265,Z3519,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1404 92),Z2335,Z3668⟩,⟨Z513,Z1695,(R u57 Z2503 57),Z4075⟩,⟨(R u1 Z809 1),Z1905,(R Z2804 u114 114),(R u1 Z809 1)⟩,⟨(R u6 Z1077 6),Z2117,Z3301,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 Z295 7),Z1439,Z2367,Z3866⟩,⟨Z619,Z1748,(R (R Z2642 u113 113) u123 123),(R (R Z4096 u32 32) u96 96)⟩,⟨Z882,(R u70 Z1949 70),Z2839,Z882⟩,⟨(R u7 Z1129 7),Z2181,Z3372,(R u7 Z1129 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1502 u32 32),(R u63 Z2401 63),Z4033⟩,⟨(R u70 Z676 70),(R Z1794 u67 67),(R Z2697 u114 114),Z4118⟩,⟨Z928,(R u71 Z2002 71),Z2907,Z928⟩,⟨(R u57 Z1223 57),Z2252,Z3427,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1582 u96 96) u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4053⟩,⟨(R u71 Z727 71),Z1846,(R u50 Z2759 50),Z4145⟩,⟨(R u92 Z985 92),Z2049,(R u125 (R u121 Z3150 121) 125),(R u92 Z985 92)⟩,⟨(R (R (R Z1293 u28 28) u58 58) u154 154),Z2274,Z3550,(R (R (R Z1293 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u92 Z1411 92),Z2340,Z3697⟩,⟨Z527,Z1704,(R u50 Z2551 50),Z4080⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1915 6),Z2809,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1097 70),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u127 127),(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1452 u61 61) u157 157),Z2374,Z4017⟩,⟨(R u6 Z641 6),Z1754,Z2678,Z4102⟩,⟨Z898,(R u7 Z1965 7),(R Z2858 u127 127),Z898⟩,⟨(R u71 Z1152 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3378,(R u71 Z1152 71)⟩⟩,⟨⟨Z431,Z1514,Z2413,Z4037⟩,⟨(R u7 Z691 7),Z1812,Z2712,Z4124⟩,⟨Z935,Z2016,Z2911,Z935⟩,⟨(R u57 Z1231 57),Z2256,Z3470,(R u57 Z1231 57)⟩⟩,⟨⟨Z480,(R u1 Z1647 1),Z2472,Z4058⟩,⟨Z752,Z1850,(R u50 Z2764 50),Z4158⟩,⟨(R Z1025 u5 5),(R Z2061 u72 72),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z1025 u5 5)⟩,⟨(R u92 Z1309 92),(R (R Z2297 u61 61) u173 173),Z3603,(R u92 Z1309 92)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R u92 Z1422 92) u96 96),Z2345,Z3754⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z1715 u2 2),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4085⟩,⟨Z856,(R u6 Z1923 6),(R u63 Z2817 63),Z856⟩,⟨Z1105,Z2156,Z3317,Z1105⟩⟩,⟨⟨(R u1 Z376 1),Z1481,(R u63 Z2388 63),Z4021⟩,⟨(R u6 Z648 6),(R Z1772 u3 3),Z2682,Z4107⟩,⟨Z905,(R u7 Z1974 7),(R (R (R Z2884 u52 52) u64 64) u184 184),Z905⟩,⟨Z1170,Z2214,Z3385,Z1170⟩⟩,⟨⟨Z440,Z1534,(R Z2431 u127 127),Z4043⟩,⟨(R u7 Z703 7),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2725 u61 61) u181 181),Z4130⟩,⟨(R Z945 u67 67),Z2025,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z945 u67 67)⟩,⟨Z1237,Z2261,Z3500,Z1237⟩⟩,⟨⟨Z493,(R u1 Z1656 1),Z2485,(R (R Z4064 u32 32) u96 96)⟩,⟨(R (R Z786 u72 72) u96 96),Z1869,(R u50 Z2770 50),(R (R Z786 u72 72) u96 96)⟩,⟨Z1037,(R u57 Z2072 57),(R u125 Z3187 125),Z1037⟩,⟨Z1334,(R u125 Z2305 125),Z3633,Z1334⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u92 Z1356 92),Z2332,Z3651⟩,⟨Z507,(R u65 Z1679 65),(R u57 (R u50 Z2496 50) 57),Z4069⟩,⟨(R u1 Z804 1),(R Z1901 u69 69),Z2793,(R u1 Z804 1)⟩,⟨(R u6 Z1071 6),(R u57 Z2081 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1429,Z2356,Z3824⟩,⟨(R Z601 u5 5),(R Z1741 u66 66),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4092 u32 32) u96 96)⟩,⟨Z872,(R u70 Z1940 70),Z2829,Z872⟩,⟨(R u7 Z1124 7),(R (R Z2167 u105 105) u122 122),Z3328,(R u7 Z1124 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1491,(R u63 Z2396 63),Z4027⟩,⟨(R u70 Z664 70),Z1783,Z2693,Z4114⟩,⟨(R Z921 u3 3),(R u71 Z1993 71),Z2897,(R Z921 u3 3)⟩,⟨Z1202,(R (R Z2222 u105 105) u123 123),Z3415,Z1202⟩⟩,⟨⟨Z460,(R u63 Z1553 63),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u71 Z720 71),Z1830,Z2755,Z4141⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z2042,(R u125 (R u121 Z3138 121) 125),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,⟨Z1286,Z2266,Z3524,Z1286⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u92 Z1405 92),Z2336,Z3689⟩,⟨Z516,(R u50 Z1696 50),(R u57 Z2505 57),(R (R Z4077 u32 32) u96 96)⟩,⟨(R Z814 u145 145),(R u6 Z1909 6),Z2806,(R Z814 u145 145)⟩,⟨(R u70 Z1086 70),Z2122,Z3302,(R u70 Z1086 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1440,Z2368,Z3868⟩,⟨(R Z627 u69 69),Z1749,(R Z2643 u113 113),(R (R Z4097 u32 32) u96 96)⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1951 70),Z2844,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1130 7),Z2183,Z3373,(R u7 Z1130 7)⟩⟩,⟨⟨Z421,(R Z1505 u32 32),Z2404,Z4034⟩,⟨(R u70 Z677 70),(R Z1795 u67 67),(R Z2699 u114 114),Z4119⟩,⟨Z929,(R u71 Z2003 71),Z2908,Z929⟩,⟨(R u57 Z1225 57),Z2253,Z3443,(R u57 Z1225 57)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1583 u96 96) u127 127),Z2464,Z4054⟩,⟨(R u71 Z730 71),Z1847,(R u50 Z2760 50),Z4153⟩,⟨Z1000,Z2051,(R (R u125 Z3155 125) u127 127),Z1000⟩,⟨(R (R (R Z1295 u28 28) u58 58) u154 154),Z2276,Z3555,(R (R (R Z1295 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u92 Z1416 92),Z2341,Z3703⟩,⟨Z528,(R u50 Z1705 50),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4081⟩,⟨Z847,(R u6 Z1918 6),(R u63 Z2811 63),Z847⟩,⟨(R u70 Z1099 70),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3313 u96 96) u127 127),(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1453 u61 61) u157 157),Z2382,Z4018⟩,⟨(R u6 Z642 6),Z1760,Z2679,Z4103⟩,⟨Z900,(R u7 Z1967 7),Z2859,Z900⟩,⟨(R u71 Z1153 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3380,(R u71 Z1153 71)⟩⟩,⟨⟨Z433,Z1525,Z2415,Z4038⟩,⟨(R u7 Z694 7),(R (R Z1822 u52 52) u164 164),(R (R Z2721 u61 61) u181 181),Z4126⟩,⟨Z937,Z2019,(R u57 Z2926 57),Z937⟩,⟨(R u57 Z1232 57),Z2257,Z3471,(R u57 Z1232 57)⟩⟩,⟨⟨Z481,(R u1 Z1649 1),Z2482,Z4059⟩,⟨(R (R Z760 u8 8) u32 32),Z1851,(R u50 Z2765 50),Z4160⟩,⟨(R Z1027 u5 5),(R Z2063 u72 72),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z1027 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2299 u61 61) u173 173),Z3610,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u92 Z1423 92) u96 96),Z2346,Z3756⟩,⟨(R u92 Z556 92),Z1720,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4086⟩,⟨(R u50 Z858 50),(R u6 Z1924 6),(R u63 Z2820 63),(R u50 Z858 50)⟩,⟨(R u7 Z1116 7),Z2161,Z3318,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z377 1),Z1486,Z2389,Z4022⟩,⟨(R u6 Z650 6),Z1775,Z2683,Z4108⟩,⟨Z907,(R u7 Z1976 7),(R (R (R Z2885 u52 52) u64 64) u184 184),Z907⟩,⟨Z1176,(R (R Z2217 u105 105) u123 123),Z3386,Z1176⟩⟩,⟨⟨(R Z442 u2 2),(R u63 Z1547 63),(R Z2432 u127 127),Z4044⟩,⟨(R u7 Z704 7),Z1826,(R (R Z2726 u61 61) u181 181),Z4132⟩,⟨Z951,Z2028,(R u92 Z3096 92),Z951⟩,⟨Z1269,Z2262,Z3501,Z1269⟩⟩,⟨⟨(R Z495 u3 3),(R u1 Z1659 1),Z2486,Z4065⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1874 u5 5),(R u50 Z2771 50),(R (R Z791 u72 72) u96 96)⟩,⟨Z1043,(R u57 Z2074 57),(R u125 Z3193 125),Z1043⟩,⟨(R (R (R Z1344 u28 28) u59 59) u155 155),(R Z2324 u105 105),Z3635,(R (R (R Z1344 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
