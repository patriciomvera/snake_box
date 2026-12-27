import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 105015642742935) (lf 14967087313) (lf 3309935)) (node (lf 1712273) (lf 17114325175) (lf 139104396091597) (lf 15704580202)) (node (lf 2617548835) (lf 1044945627757707400) (lf 2089179) (lf 128655075131446)) (node (lf 1417261) (lf 121510330671253) (lf 3277083) (lf 1417261))) (node (node (lf 565253) (lf 1515703) (lf 195719646969892) (lf 3473785)) (node (lf 117110136283283) (lf 4765294659) (lf 69826438291503) (lf 13422960712)) (node (lf 774711505958748292) (lf 7315628109) (lf 17114718431) (lf 117661166649416)) (node (lf 7449468967) (lf 122060220711062) (lf 3424565) (lf 7449468967))) (node (node (lf 7379454313395251101828) (lf 34638576050203) (lf 132506789404841) (lf 13422862408)) (node (lf 118209782210711) (lf 117111747289283) (lf 9372026984762097385646) (lf 17046683665)) (node (lf 127004935774371) (lf 14027448519) (lf 3195139) (lf 128657222615126)) (node (lf 11879686313) (lf 999920078253801626) (lf 3342661) (lf 11879686313))) (node (node (lf 647215) (lf 16980091061) (lf 13355938164705535475786) (lf 11274616839)) (node (lf 4093878299) (lf 127008023060679) (lf 9445818464107210014896) (lf 109963242962996)) (node (lf 10920724719606218129416) (lf 16174948557) (lf 3260685) (lf 131957099724906)) (node (lf 11363446580124630417428) (lf 69825364451407) (lf 3391845) (lf 11363446580124630417428)))) (node (node (node (lf 1335429) (lf 855785096552431766) (lf 14899970256) (lf 3457393)) (node (lf 1812127763) (lf 140200551833759) (lf 1080994218401956012) (lf 16644104312)) (node (lf 93469629776035) (lf 58829979639883) (lf 1794235) (lf 139650191573046)) (node (lf 11879686315) (lf 14295793812) (lf 3375401) (lf 11879686315))) (node (node (lf 1613957) (lf 12416622761) (lf 1612349146651181094) (lf 3359103)) (node (lf 117110136348821) (lf 13356277955) (lf 132507192058063) (lf 14362484822)) (node (lf 30239321546787) (lf 14832771277) (lf 17249067249) (lf 136352864600136)) (node (lf 16040468655) (lf 8120885321) (lf 3408183) (lf 16040468655))) (node (node (lf 368669) (lf 11584834533905444192282) (lf 136905372803273) (lf 14630469637)) (node (lf 12349259924) (lf 954875284410613892) (lf 1657386792661942320) (lf 102265856147496)) (node (lf 127005338427555) (lf 14966972615) (lf 3350935) (lf 139652339056726)) (node (lf 3691421747) (lf 1567303803253391388) (lf 3178833) (lf 3691421747))) (node (node (lf 1302663) (lf 1564735) (lf 1941613) (lf 12214255623)) (node (lf 10537361557) (lf 7896134315035445444742) (lf 811091) (lf 126455917625396)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 3211535) (lf 136355548954736)) (node (lf 103366442524820) (lf 14967070935) (lf 3359079) (lf 103366442524820)))) (node (node (node (lf 1597575) (lf 66524279136309) (lf 17181671632) (lf 3424627)) (node (lf 10403094675) (lf 17248542905) (lf 69826572574827) (lf 17046757502)) (node (lf 29140078370853) (lf 1053955576194228418) (lf 16980484285) (lf 119859250413626)) (node (lf 12684992677) (lf 5839151175) (lf 3195179) (lf 12684992677))) (node (node (lf 581639) (lf 16711622837) (lf 128108608413863) (lf 3473791)) (node (lf 10671546515) (lf 4899512387) (lf 131407411994831) (lf 15704342545)) (node (lf 56628003266595) (lf 15906611405) (lf 17249050865) (lf 119860995244116)) (node (lf 16040452263) (lf 52232909905947) (lf 3522875) (lf 16040452263))) (node (node (lf 1679505) (lf 33539064504349) (lf 1117024664621465768) (lf 16107044869)) (node (lf 50031738724379) (lf 56630687883331) (lf 141303419363561) (lf 119858042454056)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3547567) (lf 136354072559706)) (node (lf 3959873587) (lf 16980353237) (lf 3359067) (lf 3959873587))) (node (node (lf 1695903) (lf 69823216672815) (lf 7584194637) (lf 13422878792)) (node (lf 2080595991) (lf 4899512329) (lf 25233924152) (lf 16912908340)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 3326223) (lf 139654620758136)) (node (lf 1499191) (lf 14967038159) (lf 3506535) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 101717107974313) (lf 811043) (lf 3375481)) (node (lf 46732801187861) (lf 140750240579768) (lf 69826438324327) (lf 12214255633)) (node (lf 95119098552483) (lf 6241755211) (lf 210015244632158) (lf 136351925076026)) (node (lf 3288719399) (lf 122609976533143) (lf 3244337) (lf 3288719399))) (node (node (lf 1630343) (lf 34638710399019) (lf 1071984270166769830) (lf 12080685108)) (node (lf 14429708439) (lf 5704884293) (lf 9372026984762366017742) (lf 16643981329)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 2105593) (lf 136353669906516)) (node (lf 62125695672361) (lf 12765561280206010400794) (lf 3277119) (lf 62125695672361))) (node (node (lf 918828892453732484) (lf 12685107357) (lf 1925227) (lf 2064389)) (node (lf 10404368998033204142098) (lf 118210990497987) (lf 132507057660081) (lf 16912810024)) (node (lf 10920724719606218145828) (lf 14027448521) (lf 3227913) (lf 131956831289446)) (node (lf 1482805) (lf 139103053717709) (lf 3318163) (lf 1482805))) (node (node (lf 401425) (lf 12819325103) (lf 132507057873101) (lf 14362402902)) (node (lf 12819095707) (lf 128107132035271) (lf 2072811) (lf 116560447045686)) (node (lf 58827831861283) (lf 5704933445) (lf 3211543) (lf 58827831861283)) (node (lf 11437233557518980268054) (lf 17114587295) (lf 3441003) (lf 11437233557518980268054))))) (node (node (node (node (lf 548899) (lf 104465954168998) (lf 17248805085) (lf 3342703)) (node (lf 1543675923) (lf 17114325167) (lf 139104396091565) (lf 16107044871)) (node (lf 2886000675) (lf 1044949476249747592) (lf 2089147) (lf 131953610063926)) (node (lf 4094009387) (lf 14765695172) (lf 3211559) (lf 4094009387))) (node (node (lf 1122437) (lf 16711622839) (lf 195720318058532) (lf 3187075)) (node (lf 12147990677) (lf 5033730115) (lf 110620845065368920025317422) (lf 14227767313)) (node (lf 810742502000967812) (lf 14027432139) (lf 17114587327) (lf 119860189937736)) (node (lf 7449600047) (lf 122060220711062) (lf 3473717) (lf 7449600047))) (node (node (lf 237585) (lf 11584834534455804051498) (lf 136904835915977) (lf 14227767301)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 9372022478413690945710) (lf 17046839422)) (node (lf 100617059377319) (lf 14966989007) (lf 3219847) (lf 131955757547606)) (node (lf 16174686381) (lf 1810525) (lf 3227975) (lf 16174686381))) (node (node (lf 9961593105864873607174) (lf 16980091053) (lf 13355938164705535475754) (lf 11275395112)) (node (lf 4093878293) (lf 118211393151171) (lf 9445818464107209818288) (lf 116560312827956)) (node (lf 97318121824421) (lf 16174948553) (lf 3293453) (lf 136355146301546)) (node (lf 11363464594523139899412) (lf 69825364451359) (lf 3424613) (lf 11363464594523139899412)))) (node (node (node (lf 1597573) (lf 104465886920854) (lf 17181688028) (lf 3482023)) (node (lf 5570224147) (lf 9371806279240076607646) (lf 1135037413930401964) (lf 2064391)) (node (lf 1351717) (lf 58829979607107) (lf 17249050861) (lf 109963645616186)) (node (lf 11879686309) (lf 120960574849172) (lf 3408169) (lf 11879686309))) (node (node (lf 73735) (lf 1515701) (lf 1612345298024710182) (lf 3383707)) (node (lf 7822230220957683957892) (lf 13624713411) (lf 132507192058031) (lf 14630469649)) (node (lf 56627600613411) (lf 15906513101) (lf 2105599) (lf 16913072200)) (node (lf 12819226795) (lf 8120868937) (lf 3473719) (lf 12819226795))) (node (node (lf 630813) (lf 855787295844155546) (lf 132506789159081) (lf 15435874309)) (node (lf 101165137297544) (lf 954875284611965060) (lf 1657386792527724592) (lf 109962437656616)) (node (lf 127005875298467) (lf 16040714439) (lf 3416479) (lf 126458467762266)) (node (lf 3959857203) (lf 14832853205) (lf 3211601) (lf 3959857203))) (node (node (lf 1433735) (lf 69823216705591) (lf 7584194667) (lf 12214919222)) (node (lf 12684861589) (lf 8486466157489704943750) (lf 811059) (lf 128654940913716)) (node (lf 8560118009301034123428) (lf 5704933443) (lf 3244303) (lf 16913399920)) (node (lf 101167217803412) (lf 14967070927) (lf 3408231) (lf 101167217803412)))) (node (node (node (lf 1335443) (lf 66524279136297) (lf 843875) (lf 3473779)) (node (lf 10403111059) (lf 17248526521) (lf 69826572574823) (lf 11274616849)) (node (lf 3020234789) (lf 1053962173398221003) (lf 1153060608667254972) (lf 126456320278586)) (node (lf 15906218149) (lf 6376054855) (lf 3244331) (lf 15906218149))) (node (node (lf 1122439) (lf 1515689) (lf 130857454854342) (lf 1187973)) (node (lf 12282159251) (lf 5704818755) (lf 131407411994799) (lf 15704662122)) (node (lf 56628540137507) (lf 6376005711) (lf 2105597) (lf 126458065109076)) (node (lf 16040583343) (lf 12765570287955625001034) (lf 3178813) (lf 16040583343))) (node (node (lf 1417373) (lf 1423171021246398492) (lf 1080992019110232232) (lf 16107217008)) (node (lf 50031738740763) (lf 56630687948871) (lf 132507191877809) (lf 128654135607336)) (node (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 3383707) (lf 16913219674)) (node (lf 3691405331) (lf 14832803997) (lf 3391835) (lf 3691405331))) (node (node (lf 1695919) (lf 69823216672799) (lf 7584194605) (lf 14227767303)) (node (lf 6375596059) (lf 12101424440460528091144) (lf 17181909224) (lf 139650057355316)) (node (lf 1400875) (lf 6107586627) (lf 3195157) (lf 17047715966)) (node (lf 34638307680295) (lf 17114587351) (lf 3539303) (lf 34638307680295)))) (node (node (node (lf 73733) (lf 12416639157) (lf 7181492323) (lf 3408249)) (node (lf 10182981046450943836164) (lf 140750240579760) (lf 69826438324303) (lf 12215001142)) (node (lf 99517145063587) (lf 7315497035) (lf 210015244632126) (lf 16912957498)) (node (lf 4228243499) (lf 14899929286) (lf 3309873) (lf 4228243499))) (node (node (lf 1122313) (lf 34638710399003) (lf 130857387475110) (lf 12214255621)) (node (lf 14429905047) (lf 97926090784102505085681668) (lf 9372026984762366017710) (lf 16644186232)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 2105585) (lf 16913170516)) (node (lf 11216124826914795126800) (lf 12765570287405265141786) (lf 3309887) (lf 11216124826914795126800))) (node (node (lf 253969) (lf 16980091067) (lf 61030211084331) (lf 2064517)) (node (lf 837756402579759250) (lf 127007083520195) (lf 141303419314385) (lf 139649252048936)) (node (lf 10920688686960707141640) (lf 16174948559) (lf 3178765) (lf 136354877866086)) (node (lf 31339638579237) (lf 9298154428528259072156) (lf 3342687) (lf 31339638579237))) (node (node (lf 663569) (lf 12819325087) (lf 132507057873069) (lf 14630469639)) (node (lf 12819095703) (lf 128107132035269) (lf 2072795) (lf 117659958689846)) (node (lf 10994520702001000833058) (lf 5704933397) (lf 3227927) (lf 10994520702001000833058)) (node (lf 11437260579666835849238) (lf 140202699579599) (lf 3457387) (lf 11437260579666835849238))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465954168982) (lf 17248805073) (lf 3408241)) (node (lf 1812111379) (lf 17114325151) (lf 1135039063399416012) (lf 16107233392)) (node (lf 3422871587) (lf 1044949476249731208) (lf 1925339) (lf 136351656640566)) (node (lf 4094042157) (lf 120960574849172) (lf 3227943) (lf 4094042157))) (node (node (lf 1220741) (lf 12416639145) (lf 1892455) (lf 3219847)) (node (lf 14295474325) (lf 5033746499) (lf 132507192090855) (lf 14228267092)) (node (lf 810742502202318980) (lf 13758980293) (lf 1153061708313116862) (lf 128656283091016)) (node (lf 11879702695) (lf 5839167561) (lf 3522869) (lf 11879702695))) (node (node (lf 368657) (lf 11584834534455804051482) (lf 136904835915945) (lf 14228168788)) (node (lf 12416376981) (lf 918844288368394372) (lf 1974385) (lf 98967321215016)) (node (lf 127005338443943) (lf 16040730831) (lf 3227907) (lf 136353804124246)) (node (lf 16174686377) (lf 51133398294605) (lf 3457353) (lf 16174686377))) (node (node (lf 1302673) (lf 16980091037) (lf 13355929156955920744490) (lf 12080021511)) (node (lf 6241361941) (lf 127008023044291) (lf 9445818464106941382832) (lf 117659824472116)) (node (lf 128105521160359) (lf 8855378520966094717072) (lf 3326221) (lf 16913350762)) (node (lf 11363464596172608667668) (lf 69825364418591) (lf 3457381) (lf 11363464596172608667668)))) (node (node (node (lf 1204359) (lf 1515577) (lf 140752388325584) (lf 3359091)) (node (lf 3422773267) (lf 17248542909) (lf 1957999) (lf 2064519)) (node (lf 29139809902627) (lf 12175256455500821782594) (lf 17249050845) (lf 116560715481146)) (node (lf 12685025453) (lf 1761367) (lf 3424553) (lf 12685025453))) (node (node (lf 188423) (lf 16711622837) (lf 1612349146650951718) (lf 3408255)) (node (lf 1237015) (lf 111063963566275) (lf 140203907735759) (lf 14630920282)) (node (lf 56628003282983) (lf 14832738501) (lf 17249050873) (lf 139651399532616)) (node (lf 16040452267) (lf 1794139) (lf 3522871) (lf 16040452267))) (node (node (lf 9887797121271134814212) (lf 1548349) (lf 136904835670185) (lf 15704342533)) (node (lf 12349259912) (lf 1630279) (lf 132507192107217) (lf 116559507521576)) (node (lf 127005875364007) (lf 16040845519) (lf 3449251) (lf 128657491050586)) (node (lf 3557187619) (lf 16980353243) (lf 3359063) (lf 3557187619))) (node (node (lf 1695879) (lf 69823216705583) (lf 7315742797) (lf 12482723847)) (node (lf 14832345237) (lf 1646665) (lf 679987) (lf 131953475846196)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3260687) (lf 139654083887216)) (node (lf 103366241058964) (lf 17114587355) (lf 3424615) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 66524279119913) (lf 876643) (lf 3539315)) (node (lf 1220629) (lf 17248526513) (lf 69826572574799) (lf 12080021521)) (node (lf 3557105701) (lf 1679437) (lf 2089087) (lf 128655343566906)) (node (lf 15906349229) (lf 52232641470535) (lf 3309867) (lf 15906349229))) (node (node (lf 1237127) (lf 16711622825) (lf 130857454854310) (lf 11275378728)) (node (lf 14429642899) (lf 5167980613) (lf 140203773452495) (lf 16107044881)) (node (lf 56628540203047) (lf 6375989323) (lf 17249018097) (lf 128657088397396)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3277117) (lf 1450033))) (node (node (lf 1679517) (lf 12685107381) (lf 1117020816129196200) (lf 16643981317)) (node (lf 50031738707987) (lf 98530627489893313900199942) (lf 132507057856721) (lf 131952670539816)) (node (lf 1384489) (lf 114912858317001) (lf 3178761) (lf 139652607492186)) (node (lf 3959840803) (lf 16980353229) (lf 3440987) (lf 3959840803))) (node (node (lf 927837191354318982) (lf 11732412989545260630046) (lf 13429734148749316948012) (lf 14228185172)) (node (lf 6375596055) (lf 114912455614661) (lf 17181909176) (lf 102266795671606)) (node (lf 58827831877675) (lf 6107586579) (lf 3227925) (lf 58827831877675)) (node (lf 11437260579666835947558) (lf 14967038111) (lf 3359083) (lf 11437260579666835947558)))) (node (node (node (lf 172037) (lf 136901614297269) (lf 195720318304324) (lf 3424633)) (node (lf 12147925139) (lf 140750240546992) (lf 69826438324271) (lf 12482723857)) (node (lf 99517413499043) (lf 6241755205) (lf 210015244501054) (lf 139650460008506)) (node (lf 7449468971) (lf 14899929238) (lf 3375413) (lf 7449468971))) (node (node (lf 9740205138888510980100) (lf 34638576115755) (lf 136905372803303) (lf 12214902838)) (node (lf 118208171532435) (lf 112713432342723) (lf 8855513644349823500462) (lf 2064401)) (node (lf 96218610196643) (lf 7449862223) (lf 3162371) (lf 139652204838996)) (node (lf 11879702697) (lf 14967087323) (lf 3350935) (lf 11879702697))) (node (node (lf 385041) (lf 12685058221) (lf 61030076801099) (lf 17046741118)) (node (lf 981871590655615122) (lf 118211393167559) (lf 132506789224625) (lf 100067638165556)) (node (lf 10920724715757726105608) (lf 14027432137) (lf 3195149) (lf 16913317990)) (node (lf 11363464596172608782372) (lf 1826911) (lf 3514795) (lf 11363464596172608782372))) (node (node (lf 1187977) (lf 12819292335) (lf 139104127639757) (lf 15435874311)) (node (lf 14966579351) (lf 128106595131529) (lf 2072763) (lf 119858981978166)) (node (lf 10994736874783114616866) (lf 46734814781461) (lf 3162395) (lf 10994736874783114616866)) (node (lf 11437260579116744491030) (lf 140202699579551) (lf 3342701) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204357) (lf 101167352037526) (lf 140752388325584) (lf 3441009)) (node (lf 5570207763) (lf 140200551833775) (lf 1135039063399415980) (lf 16643981319)) (node (lf 11208532131) (lf 58829979623499) (lf 1925307) (lf 16912924726)) (node (lf 7315365933) (lf 14765695124) (lf 3309863) (lf 7315365933))) (node (node (lf 1351813) (lf 16711622839) (lf 1612349146651181126) (lf 3416479)) (node (lf 14295670933) (lf 5570617411) (lf 140203907735783) (lf 14362001425)) (node (lf 1368103) (lf 14027432133) (lf 17249067249) (lf 131954818023496)) (node (lf 12819243183) (lf 8120885333) (lf 3359031) (lf 12819243183))) (node (node (lf 630801) (lf 11584825526706189451290) (lf 128108608430249) (lf 14362386518)) (node (lf 10067542152) (lf 954873085387358340) (lf 1657386792662171728) (lf 100066832859176)) (node (lf 127005875314855) (lf 16040714443) (lf 3326211) (lf 16913186902)) (node (lf 8855234388183685070992) (lf 51133398294557) (lf 3195211) (lf 8855234388183685070992))) (node (node (lf 1695889) (lf 9298010295745849426076) (lf 13355938164155175485482) (lf 12080701492)) (node (lf 6241624093) (lf 127008023109831) (lf 9445818463007429755056) (lf 119858847760436)) (node (lf 128104984289445) (lf 5839167571) (lf 3162383) (lf 139653681234026)) (node (lf 103366442524836) (lf 12913148743045081579550) (lf 3539301) (lf 103366442524836)))) (node (node (node (lf 1335431) (lf 31339772813353) (lf 17181688016) (lf 3391859)) (node (lf 10134659219) (lf 12819308721) (lf 62129856929895) (lf 17046683655)) (node (lf 3557072931) (lf 129206375243971) (lf 16980484317) (lf 117660227125306)) (node (lf 15906250925) (lf 6376054867) (lf 3457321) (lf 15906250925))) (node (node (lf 319495) (lf 12416622761) (lf 131407277777063) (lf 3441023)) (node (lf 10256777031044682629126) (lf 1613893) (lf 140203907735727) (lf 15435874321)) (node (lf 56628540153895) (lf 15906480325) (lf 17249050865) (lf 117661971955796)) (node (lf 12819226791) (lf 52232909905995) (lf 3391803) (lf 12819226791))) (node (node (lf 1286289) (lf 33539064504365) (lf 1117024664621465800) (lf 15704563818)) (node (lf 12349243528) (lf 56630687899719) (lf 132507192107185) (lf 117659019165736)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 3482023) (lf 131956025983066)) (node (lf 3557187603) (lf 14832804045) (lf 3490135) (lf 3557187603))) (node (node (lf 1433759) (lf 69823216705567) (lf 7315742765) (lf 13422362631)) (node (lf 14832607389) (lf 5436416069) (lf 203416228479026) (lf 136351522422836)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3293455) (lf 16913465464)) (node (lf 846777897163456660) (lf 14967070879) (lf 3457383) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 12416639157) (lf 811075) (lf 3252619)) (node (lf 46732801122323) (lf 104466222612656) (lf 69826572574767) (lf 12080783412)) (node (lf 3557138469) (lf 5167996997) (lf 69826438225983) (lf 131953878499386)) (node (lf 8707709976289488486564) (lf 12617996332616565440534) (lf 3211569) (lf 8707709976289488486564))) (node (node (lf 1368199) (lf 2039993) (lf 127558852591782) (lf 12080021509)) (node (lf 12282224791) (lf 5704851525) (lf 140203773452463) (lf 16107315312)) (node (lf 88858040197222780681601030) (lf 7449731147) (lf 17249018097) (lf 131955623329876)) (node (lf 62125695688745) (lf 12765570287955624935450) (lf 3309885) (lf 62125695688745))) (node (node (lf 1679533) (lf 12685107373) (lf 1117024664621220008) (lf 16644087928)) (node (lf 10404224882845128286226) (lf 113812943986883) (lf 141303419347153) (lf 136350717116456)) (node (lf 31338833174565) (lf 14027448525) (lf 3211529) (lf 128658296356966)) (node (lf 3959840787) (lf 16980353181) (lf 3277149) (lf 3959840787))) (node (node (lf 139273) (lf 12819325111) (lf 139104396091627) (lf 14362001415)) (node (lf 6375858207) (lf 128106595147973) (lf 2089213) (lf 109963377180726)) (node (lf 58827831894059) (lf 1744981) (lf 3277077) (lf 58827831894059)) (node (lf 11437260579666835947542) (lf 17114587343) (lf 3391851) (lf 11437260579666835947542)))) (node (node (node (lf 303109) (lf 12416639145) (lf 195720318304292) (lf 3449251)) (node (lf 14295408787) (lf 140750106329264) (lf 69826438291535) (lf 13422362641)) (node (lf 99517413531813) (lf 7315497029) (lf 1720444884026638398) (lf 116561655005256)) (node (lf 4228243495) (lf 14430027926) (lf 3391797) (lf 4228243495))) (node (node (lf 13490266249) (lf 34638576115739) (lf 132506789404873) (lf 12483338298)) (node (lf 118209782145171) (lf 117111478853827) (lf 9372026984762365821102) (lf 2064529)) (node (lf 100616656707747) (lf 14027448523) (lf 3187075) (lf 119861129461846)) (node (lf 16174686383) (lf 14967070875) (lf 3547567) (lf 16174686383))) (node (node (lf 647185) (lf 12685058205) (lf 61030076801067) (lf 1187975)) (node (lf 1946378261) (lf 127007486189767) (lf 9445818464107210014928) (lf 102266661453876)) (node (lf 10920724719606218145800) (lf 132505178579145) (lf 3244301) (lf 139653412798566)) (node (lf 11363464596172608782356) (lf 69825364451415) (lf 3375461) (lf 11363464596172608782356))) (node (node (lf 1450129) (lf 12819292319) (lf 139104127639725) (lf 15704342535)) (node (lf 14966841503) (lf 936859236700815496) (lf 2089195) (lf 126456051843126)) (node (lf 1053944579064430763) (lf 5704818709) (lf 3195163) (lf 1053944579064430763)) (node (lf 101717107859607) (lf 9371950412022486253726) (lf 3285391) (lf 101717107859607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd637b83a90df5 0xe7a3bbc0a70711 0x15a403147798176 0x150431285688ef7) (w 0x4d43bec00500c6 0xb841cd41358266 0x1e06135851a8eff 0x11f623f847d00b1)) (q (w 0xd4c2b386230b91 0x18ac2d3447f80c6 0x17260fa86190b4f 0x13429e86230ab5) (w 0x123c2c0050f07 0x14fc04b853d8a7a 0x1e2624784288f0f 0x157602685430ab9))) (q (q (w 0x45c3c145698ad2 0x15040024783800a 0x17962a785e48f17 0x1e3e310878d883a) (w 0x17ba3c8c09503c1 0x1e4e2d585ef8c16 0x186a3cac1f50852 0x1e662f087978c4e)) (q (w 0x119a3cdc2af0841 0x6cc03a479d882a 0x17d631585f48f3f 0x1e8620a846b08c5) (w 0x121a5c34b0f3d 0x1e7e2a18541082e 0x1623d1c36909dd 0x104c20f47a584ba)))) (q (q (q (w 0x1ea615b84208f4f 0xa7a3d5c62b0bd1 0xda432147ad84c2 0x1e5e3cb859e8f5f) (w 0x14ac3d8c3f3081d 0x170e30b85c28f67 0x18ba3dac2e1086d 0xb841cf47b78c3e)) (q (w 0x1eee11184f48f73 0x1ef600f801d03c1 0x18822c2c6170b09 0x104c21047bf8c16) (w 0x187430f86068f83 0x1f0e3d586188c0f 0x18643e2c62b0c51 0xe0a3e4c51b0f8f))) (q (q (w 0x17942d147cb87a2 0x189c2cf81e08f9b 0x98c02c47cf8c36 0x15462a885a48fa3) (w 0x163a2d2c1c5053d 0xfcc1ce47bf8f7e 0x1f5610b82048fa7 0x163a3ebc54b0bd5)) (q (w 0x17bc21447d98a9e 0x71414e47db8c42 0x15fe312857e8fbb 0x1f7e28e833d0a35) (w 0x1f862a6861d09e1 0x154c3f1c61909e1 0x188c2be47e58c52 0x1f9e3f2851c8afb))))) (q (q (q (q (w 0xe0a30ec54d0c39 0xb841d047e98586 0x13c424987c88fd7 0x1fb624180588f93) (w 0xe723f7c6270bc1 0x1f9428c47f187d2 0x1fd6313859e8fe7 0x13d23e7c7cf09e1)) (q (w 0x87427a422d845a 0x1fde21e84f2843b 0x10ca3fcc1af00e9 0x51c21a47fb85c2) (w 0x1ffe13b82048ffb 0x200620984930851 0x109a401c4130855 0x201e24988058826))) (q (q (w 0x1fb2404c2810fa9 0x7c3e047ed8902 0x177c210480b8042 0x177a406c6290aa6) (w 0x187c2c6480f8f8a 0x204624f85188b1b 0x1f8c2a985e91005 0x204e0e481e08bd3)) (q (w 0x15c240ac80b0c95 0x176c2a4c0630a92 0x176e12a81e68ae3 0x16e240bc2290b49) (w 0x18c13a856d0bfe 0x20663d585de8b73 0x19522e6c62b0b99 0x8dc27a462b8a72)))) (q (q (q (w 0x18ae32a862b1037 0x147a40ec20d09e9 0x177c24985530c52 0x208630d84f0903f) (w 0x49c21a48238a96 0x209e093843a904b 0x10ca2cfc8230b3d 0xb741d048238952)) (q (w 0x182c2e2482987e2 0x20ae09f82068b8b 0x13c2416c13d02d9 0x153e2c7854f0c42) (w 0x7a22c7c2df0865 0x8cc066482f84c2 0x20ce19682c89063 0xcc402c83d70915))) (q (q (w 0x208e1738822906b 0x10d241bc21f0405 0x1f4241cc4ab0292 0x93414f47d184ca) (w 0x20ee0f081e3041a 0x7fe08381ff03d5 0x20f615583250591 0x35418583070f09)) (q (w 0x5e41da83b301a2 0x1764300430b82ea 0x180603184a30ade 0x14f241fc2810539) (w 0x156c026453d8a7e 0x118c18d830c8a7f 0x7240fb446788ce 0x15a62b480628ab7)))))) (q (q (q (q (q (w 0x150e2a182b30f15 0x10722a0c6250a81 0x210620a878b88d6 0x105423682b90839) (w 0x10ae097842a9087 0x10a2422c2b50839 0x126421348478932 0x212e2ef841e9093)) (q (w 0x107a426c6290aa6 0x178420f484f882a 0x14622a5c61b0a96 0x10ea2f0c491109a) (w 0x11ac2f0484d8296 0x124428c45e1882a 0x214e1d386ba90a3 0x214a42ac3a50d41))) (q (q (w 0x197c04780c3043a 0x1aa210ec6a900ca 0x8c40674857874e 0x1f410e88570d76) (w 0x23c11b80ce843b 0x1f4032865f0186 0x89c05580ce80cb 0x13c31980650166)) (q (w 0x1a94201821d00fa 0x19635286a910a6 0x1f0210ec11503c1 0xbac17f4227822a) (w 0xb241d286a10886 0x19c32f80510c66 0x1a94354808100fa 0xb24182885480cf)))) (q (q (q (w 0x20403e80510c66 0x2ac00a80670d4a 0x13c3198231018e 0x33403286a900fa) (w 0x1aa4429807d00ca 0x183427740658d4a 0x4cc21440678aa6 0xfa41ed42318826)) (q (w 0x18ce0328051009e 0x1eb232fc0bb0199 0xa6a350c07f041a 0x18a428e826904c2) (w 0xf7403f87e30aa6 0x100c31986c30d42 0x2ec11080cc8d43 0x10823d6c07d0d53))) (q (q (w 0x13c21bfc1e106fe 0x1a5c3d6869b0422 0x18ca3f1c0650d42 0x117428c463389f2) (w 0xecc27786330d66 0x154c2e8860d0c52 0x1a6c0e487e30c32 0xf0c35086970f5a)) (q (w 0x1ab4352836907ba 0x1176361806507d2 0x4540ee87cd0f51 0x174630f85ec8aa7) (w 0x1f5c307460d8c5e 0x18a609784ef0852 0x206c35d46338392 0x10a2201c40308ba))))) (q (q (q (q (w 0x11a420e445d825e 0x153431785188d43 0xfcc201454d8bda 0x4543d3406580ca) (w 0x25415783888807 0x123c20d84268bdb 0x1961e880648d4b 0x1afa215c4130855)) (q (w 0x88414e406580ca 0x15ae2b580628d5b 0x1822359c46b109d 0x18c426486098c16) (w 0x1eb62a688068d87 0x13bc28c87b70c21 0x1f5e20984930f6f 0x8723f1c7c70a31))) (q (q (w 0xf4435f48538392 0xf6c286840e90ab 0x204027805110aa 0x9a428d404f80ca) (w 0x1436295840e80a3 0x16b242ac0bb0739 0x20420745ad8b7e 0x216629c840e90af)) (q (w 0x107a2f1c61f0bc5 0x72c0ee485b88e6 0x109c40c841c90bb 0xc4615583109033) (w 0x159a3c6c78d0c25 0x10543ab45678c46 0x1e343d146238826 0x72437a478d856e)))) (q (q (q (w 0xa41c447a38396 0xdc3fc485f804a 0x4bc20d87948ff3 0x183e30784ee8f2b) (w 0x218613f80b70409 0x218e1ea83d700b1 0x912432c79703b9 0x1cd2122c1d104d6)) (q (w 0x51c101486789f2 0x121402b848690d3 0x10a62098428890b 0x121e29d836309c9) (w 0x20c2272c3f10735 0xf741cd486b807e 0x21be1ae840890db 0x21c605682cd0741))) (q (q (w 0x13d22a0c5410009 0x1cba11ac539046a 0x17642b144f58752 0x6840fa4563809a) (w 0xfdc29241a38346 0x159e2b3806290e7 0x11e623c847b00b1 0x17da43ac36f0e5d)) (q (w 0x187c2d045f78c4e 0x21de01f80ce8b43 0x5ba2fdc60b0bf5 0x13d438f460b807e) (w 0x21e61a8841089eb 0xbfa43dc2e70875 0xa441e487d86aa 0xc461928310907b))))))) (q (q (q (q (q (q (w 0x48a090c0270241 0xa41654123804e 0xb1601482c48597 0x542164c0290591) (w 0xdc0a94151806e 0x496013812482a7 0x53a061c0350185 0xe41a5414f806e)) (q (w 0x1fe03f81c68697 0xd92055c0250155 0xcc02041c78102 0xb1e01482c68083) (w 0xbaa174c03905d1 0xa441942eb8072 0x6e00d803c86cb 0xaea01ec07b06a5))) (q (q (w 0xc416a42bb8042 0x4ee017813a85ab 0x4e209bc02f026d 0x7404d4139805e) (w 0x6ee03c81ba8137 0x2182057c02d015d 0xbc09a43538442 0x20662098818826b)) (q (w 0x123c6c4150f19 0x151c00245458a8a 0x151e2b0804c800b 0x1322afc55f0099) (w 0x15b4031404d8aca 0x18e2b780628ac3 0x13ba2b2c61309dd 0x1854277456d8c22)))) (q (q (q (w 0x15be2ee85ce89df 0x16ba2d8c5bf0b61 0x189c2e945af8c4e 0x173e313860e8b7f) (w 0x15ca2b6c61f0ad9 0x18942c845738c4a 0x171e31285c68b23 0x15d22acc6170ab1)) (q (w 0x185c2bd45758c2e 0x151630b85448af7 0x15822a3c5ff0a8d 0x176403145618bfe) (w 0x162de800480c7 0x62026c5bd0099 0x1b400c4035806a 0xce019801880db))) (q (q (w 0x6201bc0370031 0x1a400c40398072 0x1ae035801880d3 0x622dec6630031) (w 0x19c400c45d38cce 0x177634080188bb3 0x622ffc6910031 0x1a3400c460f8d12)) (q (w 0x184e33580188c23 0x6230ac6750031 0x1a1400c46178cf2 0x3600680748033) (w 0x1d2007c00f00e9 0xac00d40118022 0x8c020401b80ee 0xce01180328083))))) (q (q (q (q (w 0x174a03ac6350b79 0x19042ec45bd8c72 0x176632785dc8ba7 0x183a2eec65d0bfd) (w 0x196c30845ff8cae 0x184631e86128c1f 0x185a309c6450c29 0x194c00c46158c8e)) (q (w 0x7a40c881208033 0xdc21d412183d6 0x15406d46178072 0x10603e80408c3f) (w 0x1c2203ec2c305fd 0x10ae36d875f0856 0x1072312c26b0a39 0x21443804627882a))) (q (q (w 0x211a31cc6250e06 0xd24175463d8836 0xe401a839e8c83 0x5260a4843a8c8f) (w 0x193e054825f03d1 0x1b1a32dc1d103e9 0x1b72331c6c50422 0x198e3318213042a)) (q (w 0x15ec2b5466789e2 0x19ae0e585ce8af7 0x1e12338c4f90ecd 0x10542e740d581aa) (w 0x19e627c87628ceb 0x15a2340c21509e1 0x1572342c26f04da 0x1a2620f877b08da)))) (q (q (q (w 0x1eda346c4f90e49 0x7da348c41b0932 0x4bc31e478584d6 0x57c080813a8f6f) (w 0x4440ee410182c2 0x2ec1024833849e 0x4b4095877c908f 0x10842f681e08257)) (q (w 0x15a22f6c7ef0fea 0x1892430c6af0cfa 0x198c36384f10f8e 0x220605d87b890ff) (w 0x1d32441c7bb0e0d 0x1342fe488589f2 0x13a41da404d88ea 0x16fc1c385ed0786))) (q (q (w 0x221e3fa81e1012a 0x10843bd831f0ab9 0x45420984031022 0x22261ba85448807) (w 0x222e1ee80ad0739 0x1082446c0bb0191 0x7841bec4e906fa 0x20ce0e58832911f)) (q (w 0x6d42644891842a 0x225624887809127 0xb8421f84a50865 0x225e08a8422894b) (w 0x226608a859f10b9 0x1a2620a849d0d11 0x105444dc46d08c5 0x227e1268898913b)))))) (q (q (q (q (q (w 0xda450c5050ec9 0x77a451c011001a 0x22960e582510132 0x2ba453c4150e81) (w 0x15ee0fb81a30af6 0x582454c4150ec5 0x572455c07700f2 0x228a456c02b005e)) (q (w 0x212a457c14b05ce 0x6d414e484b80ce 0xdac1b685409163 0x1e7e20c879e9167) (w 0x19c21081d50a85 0xb8421d45438f3e 0x22de21f87fa916b 0x78a45cc5ef0ac9))) (q (q (w 0x117c0be48bb8132 0x22f610a889888bf 0x17fa45fc1c309cd 0x3c03a48c1801e) (w 0x3c404480d880eb 0x4400785bc81b3 0x13c2078c697001a 0x1e122e4c12f0b92)) (q (w 0x9b43bd469783a2 0x364122478584de 0x87604a821c9187 0x231631085ef0859) (w 0x922086c10d03c1 0x45434448c782fa 0x87610e83868d13 0xac017811502b9)))) (q (q (q (w 0x232e0a6843a9193 0x19e2344c49b0d11 0xc641dd48cd90a2 0x1a043b74319876a) (w 0x233e42a87468d03 0x1a9a450c4911141 0xc9416248d190aa 0x1b0c28d48d38556)) (q (w 0xa5a0dbc497036e 0x88408081b5113e 0x15642c287d90036 0x1254278856b0c42) (w 0x1dac38382150926 0x14cc34586bd0ede 0x9ac137826905da 0x1a02361c51904da))) (q (q (w 0x227e317861d0a66 0x227c28e46c38d86 0x1dfc3a346c38d86 0x9340da8296913f) (w 0xd4444c88d58992 0xe9c39d83cb0812 0x8541ee83df0ea6 0x1c1c110851704d2)) (q (w 0x9ac38388cf04d6 0x1d4a467c60907ba 0x235e3b283df0a0a 0x49c05d865b0e0d) (w 0x1d1c170843b0742 0x1244249875d11ae 0x1f14467851b091a 0x85431086190b4e))))) (q (q (q (q (w 0x14cc3b7876b0d02 0x1dba361c6c307ba 0x1d1a46cc72b0752 0x1c1c11088d90cbe) (w 0x18643e280410c4a 0x23540ef465f8d02 0x33c204809506a2 0x1c1c39d82210796)) (q (w 0x9a41358517074e 0x1d4c1ee87f50396 0xeac39d48d587be 0x2354450851a91b3) (w 0x8543b583df0ea6 0x165404488c69143 0x68424880630af6 0x1e0409487df01ea))) (q (q (w 0x1c1c13581f70cb6 0x197c45087470d52 0x18242d387c51066 0x188430c87f50b5e) (w 0x1dac34082150c36 0x14cc34586bd0ede 0x68636180410396 0x1042361c4fb0e9d)) (q (w 0x1f4443188c786ba 0x1c0c110829904c6 0x194c35b826904d6 0x1da43b582150fce) (w 0x72c1e8821c8ca7 0x1d441b78674843b 0x210233ac67909f6 0xf441c18679055e)))) (q (q (q (w 0x226412682988d6f 0x1f9e10a86f90442 0x25c45685430f09 0x45445581e106fa) (w 0x9a424a821d0fce 0x1ef428e86250a32 0x1fbc3fa87d90f8a 0x13c430d86210c32)) (q (w 0x2142456c1cb042a 0x19d633c86750c5a 0x235615c8471112d 0x22940f087870a7d) (w 0x22ea3c3c1cb1066 0x132a45dc1cb04a2 0x6e4239886310f2 0xf40db41b98302))) (q (q (w 0xa6409d826900c2 0x78c0da824d02b6 0x14f400d80971076 0x14fc2ab85830b96) (w 0x83c45d81b90aba 0x106446a8787041a 0x72c08a84170826 0x1a1c35d86570caa)) (q (w 0x72c33a403d8d72 0xfa42054061915a 0xf42b6415b879a 0x1ce40ad875106d2) (w 0x18430487450d6e 0x18c42f1858d0b42 0x72c45688cd0c5e 0x22c4080403d85da)))))))) (q (q (q (q (q (q (q (w 0x15642c2801b0442 0x1c1c24984950ad6 0x1464134826f04da 0x1f643e2851d0c4a) (w 0x1a0410a86210c32 0xf434586bd0ede 0xf617681a10ca6 0x1b0a030c3a70e6d)) (q (w 0x89c3ac410187be 0xf441c1877f055e 0x5740cc81ba82b7 0x165c00d819982c2) (w 0x18642a187d90aae 0x13c41be80970c42 0x56c39b811503c2 0x72c3f787f51122))) (q (q (w 0x854328868305da 0x85408087431042 0x4061ee87690ed6 0xe1a0adc4910a35) (w 0x1acc39a41b787a2 0x78404a81b709f2 0x1fd43f781cb022a 0x6e610a84f10c36)) (q (w 0x10640ae802f0f0d 0x155c2e7801b082e 0x22ac0f0855d06fa 0x6e4452811511aa) (w 0x18843ec87ef05da 0x1fd444881cb0f7a 0x6e610a84f10c36 0x124c3ae88d7113d)))) (q (q (q (w 0x6e4467851b0922 0x13c431086190f8a 0x1d420dcc3dd042a 0x131a113c3df09f6) (w 0x11ac3f783510c0a 0x19e435b84070922 0x11ac425449587a2 0xda427c8763082a)) (q (w 0x13ec3a884950e72 0x4040dc876f022a 0x6840e5803d07ba 0x105c20c8786807b) (w 0x6dc1d587368203 0x72c08a81e1012a 0x13c430d87f5042a 0x1da43b58727042a))) (q (q (w 0x20403284108373 0x19141e8838a80cb 0x215a040c0250052 0xea4346406580ca) (w 0x13c430c87c510a2 0x1aa431c438b842a 0x18643e288510e82 0xe2c27c821509e2)) (q (w 0x4542f086790082 0x83c35487048717 0x132e1108298892b 0x21022abc1151155) (w 0x125c28d4559856e 0x1e4264449784da 0x85410e458d80f6 0xdf408085ce843b))))) (q (q (q (q (w 0x1c7c08a88d503c2 0x1fd43de87ef0cde 0x87443341018396 0x854278861b0fea) (w 0x1fd410e81010756 0x18843ec85570c36 0x1e82080c21509e2 0x186c2fb88990472)) (q (w 0x124428d821509e2 0x13c430c87c50202 0xf442054101842a 0x16862f28564843b) (w 0x1f143d082390a35 0x1ea42a985df0bea 0x13e43b18491082a 0x125410e8739022a))) (q (q (w 0x40439482270e8a 0x1040e5838b07ba 0x2b41a083a08203 0xca413581f7038e) (w 0x1aa4205840f0e0e 0x169c3e288a10e8e 0x188430c83dd0c12 0x1a0432f82150c36)) (q (w 0x72c0dc81010ede 0xf601e80410342 0x2142080c3a70d99 0x6e642081a1901e) (w 0xe0c27c82af0da6 0xfc4451422787a2 0xde4420438b87ea 0x18bc31685cf0bc6)))) (q (q (q (w 0x13e43698851082a 0x1b540e582270d9a 0xe86299821c844f 0x131c24b884308fd) (w 0x19c302862d0bbe 0x124420a846b0b9e 0x1b341b484f90da6 0x1b441f083e30742)) (q (w 0xbb411383dd09f6 0x1b5433086930396 0x1b2a113c03d0db2 0x1b3a1d0c6d70752) (w 0x10443f83a10d52 0xeac36643a18dae 0x1b2c1d083dd043a 0x1b5c36c8533044e))) (q (q (w 0x14e440d403d807a 0x89e08a86b2843b 0x1d321d0c21d0079 0xf9a23fc4f909f6) (w 0xf2c1c343e78ae2 0x14b6296881a892b 0x1fa2a9c2211119 0xa640d28571831a)) (q (w 0x178629c87ba8b97 0x178437e46058df2 0x194e29c84068ca3 0x1d4a32ac79703bd) (w 0xe1232fc3d10796 0x1a0627486758f36 0x4ee09d81bb02b1 0x1e7c20c85830b2e)))))) (q (q (q (q (q (w 0x131432f86810b9e 0x18843ec861b0fde 0x1a04041839682b3 0x4540f0809502b2) (w 0x1fd43f782150cbe 0x20e30c85cd0c36 0x20c39d852f0fcd 0x1d1a041c24f0396)) (q (w 0x154c3a341598d52 0x78404a847f0e0e 0x126c19d8083022a 0x9ac13481cb093e) (w 0x1fd428c821504da 0x100c25140838c36 0x186c3f78519098a 0x146434485490c06))) (q (q (w 0x94430d87ef0c5e 0x6ee127826d04de 0x1be419dc52f0995 0x20c0dd44038e76) (w 0x25433a40838c5e 0x13a41e1811503c2 0x85419b83bb076e 0x26c08685408377)) (q (w 0x15cc18c837506e6 0x20c0dd87850d0a 0x72c30d87ef0fea 0x8ec1278251042a) (w 0x100c31785190baa 0x13c4134826b049a 0x13642084083842a 0xf44086c5130536)))) (q (q (q (w 0x6ee34586730a5e 0xc6610a859f0f79 0x6ec18c87e10105 0x85413481cb049a) (w 0x1c1c29d84ca8107 0xe8404188988377 0x221c4104083842a 0x8540e5823b022a)) (q (w 0x1a8c27d86ab1132 0x20e10a80830d7a 0x78404a81b70375 0x454278861b0fea) (w 0x9ac13481cb049a 0x6ee10a8899042a 0x1cd41f0889d0d09 0x145c27d84f90e62))) (q (q (w 0x17dc32186730d46 0x93c11c84f10c36 0x226439d821504a2 0xe8410a80830376) (w 0x436297810c8107 0x1f440ddc3610821 0x14bc1e8810d0477 0x195c35d876f0e72)) (q (w 0x20e13483a10106 0x165c20c84130275 0xdf42a185cf0b06 0x1ef40f088c9012e) (w 0x18643f787f50fb2 0x454278861b0c42 0x131412782150396 0x85444c826d04d6))))) (q (q (q (q (w 0x4ee19d8704821b 0x1f4418cc3d50375 0x1aec3b7852f0276 0xe84041810d0cae) (w 0x1f42041c26b04d2 0xf541e6804f0c8a 0x1354208404f87a2 0x18141e8851309e6)) (q (w 0x9041dc410d8a6a 0x15741e283071136 0x1e1440e8833114a 0xf842ce85d50bf2) (w 0x126434880670ada 0x194438083690836 0x1a6437f84fb09f2 0x72c3dd86690c76))) (q (q (w 0x4ee29a87f704d6 0x8ea086c26b021a 0xe0a11dc53500ca 0x20411d4241855e) (w 0x13e09d810d009e 0x13c29a826b1105 0xd2027c3a10106 0x1e22040c00f0022)) (q (w 0x193c3d240838836 0x7dc0cf81f8821b 0xce407b877a8277 0xcde11585da8477) (w 0xcee20c81cd0b9d 0x10721bac10f0f05 0x13ac0ee437d8b42 0x89a1ddc41f076f)))) (q (q (q (w 0x13c21e2c4150b42 0x11fe26384038c0e 0xbaa251c5cf0b51 0xb4c3be44cb8552) (w 0x29c0f444f385a2 0x150608b884e8a2f 0x14f2116c5390459 0x184a2a1c4170832)) (q (w 0x152c278457390be 0xc122c1c1150a97 0xdec0f0459786c6 0x177c2f380670aa2) (w 0x85408a8415083e 0x16861cc840e8b3f 0x68e13881a30a35 0x9c60a1827d0411))) (q (q (w 0x1736247841b0c51 0x9c0f6c26103d9 0x1f6c2784027804a 0x18622edc12f0426) (w 0x13dc30745f980ce 0x180e0058009000e 0x33a186c2a30619 0x8dc302c0250046)) (q (w 0x1c0058572846f 0x168417f45738012 0x19722d0c5d306c6 0x2400385bd007a) (w 0x168430a403d8016 0x1c1d383ab018e 0x94011800b0012 0x14cc0aa803d0052))))))) (q (q (q (q (q (q (w 0x183c2ff80270ae6 0x8e00380090016 0x8c31a82330c09 0x8e301863f046e) (w 0x9612985470b69 0x35a013c4fd0c1d 0x3d428e4029810a 0x9a01ec27303ee)) (q (w 0x1e0058009000e 0x8a004c49b0acd 0x12443d04007800e 0x8e05680c68017) (w 0x10d2013c339084d 0xdb42e740f58882 0x88414b41d383a6 0x8de0d7815083ef))) (q (q (w 0x1ffa139c0bb0fe1 0x21a224dc2210176 0xf7c28e45738502 0xac420b84208b43) (w 0x16f624c851a8b6b 0x21422e9c0c10415 0xacc1ba45ff87be 0x219427842b38572)) (q (w 0x14621bac2110392 0xcbc162460387be 0x11f6003847c8c0b 0x1f4202cc00700b1) (w 0x1c3f64607800e 0x18d600388348c53 0x218a23cc00708f1 0x1c30b463b800e)))) (q (q (q (w 0xe600380388c2f 0xda31fc0070c8d 0x1c0364037800e 0xd6003803480db) (w 0x1aa034c00700d1 0x1c451406b800e 0x191e00388ae8c8b 0xe2a040c0070101)) (q (w 0x1c086438b800e 0x7d42468826800f 0x2102086c26b0f02 0x1042328c4f10f32) (w 0x139a32bc3630a76 0x184232ec531038a 0x1a6c007800d0022 0x19d60a284348c23))) (q (q (w 0xd3a340c363080d 0xdcc444468987e2 0xcc407780588d1b 0xa2c03884be8d23) (w 0x11ac230469b8366 0x1ade0e284e08d67 0x19603285330d7d 0x1aee0318587026d)) (q (w 0x132e18184cb0609 0x1afe21084eb03c1 0x30a361c0a7070d 0x1bfe06780cd011e) (w 0x59610581650409 0x131e199833d098d 0x8a3bec21f10d1 0x41c0914023812a))))) (q (q (q (q (w 0x14fa3c1c17102de 0x67c214478588e6 0x7e23c3c4a10a36 0x1fd41dd47898392) (w 0x29c43b43bb8fde 0x4c0554797845e 0x1e7e09f82028f37 0x1e9605d821b040d)) (q (w 0x80a3ddc26b0cb5 0x19123dec2170502 0x1943fc4645801e 0x4400786168fa3) (w 0x163c3edc065001a 0xc041a083048b1f 0x9c610f82708fc3 0x212211dc0310475))) (q (q (w 0x105435947e78836 0x192e32588608d67 0x4aa2c1c2150b05 0x7641d0412b805e) (w 0x13ce01884f28fdb 0x13a159c01f0565 0x1cc25d404f82aa 0x11bc2a044b98972)) (q (w 0xe860aa83a08977 0x432027c1d9009d 0x194322410d83a2 0x1916060839c8a83) (w 0xd2a3f8c1b10a81 0xc9c16447f781f6 0xbac3fcc3010606 0x44006860e85d7)))) (q (q (q (w 0x1a92307c065001e 0x2e41ce481d9172 0x20d6209841c9067 0x20ee032800d0101) (w 0x210e36f81d10db9 0xb3e15b82cf1031 0x88e0a682230405 0x147a424c3490fa1)) (q (w 0x9ac427c5cf0c5a 0x217e0a0816c90af 0x20da046c08d01ad 0x7440fe40d78286) (w 0x2f403441fd84d6 0x18ec3038512817b 0x138426f81c306c2 0x70c14f44e180ca))) (q (q (w 0x218e22584e690c3 0xee41d980f30051 0x17e620a85f88053 0x1bfa35bc53b0d6d) (w 0x1b941d486e1007e 0x112c30548658dde 0x219e16e839a8c17 0x135e20584d70811)) (q (w 0x1ed243cc0bf0415 0xf4c02c47b5888e 0x10d243fc065079e 0x19410384370fee) (w 0x19400880748fef 0x28c11581e880eb 0x19400385169107 0x103c19481c6800f)))))) (q (q (q (q (q (w 0xd3442643298816 0x4446048878692 0x644091488980ca 0x13dc27d87548247) (w 0x226616f8438911b 0x45c3d3818703b9 0xdac1b681349137 0x11f6032847c86d7)) (q (w 0xd2a02cc06500b1 0x194303434b80ca 0x18a603286288c0f 0x11e231ac0650c69) (w 0x19431d447980ca 0x4603280108c77 0x3a006c0650019 0x194323400f80ca))) (q (q (w 0x20603280808c8f 0x1a421c5c0650715 0x1f7c300406580ca 0xc1c2b446018a36) (w 0x96412b8058860f 0x96626d840a84af 0x11e226dc35b0821 0x153431e447987a6)) (q (w 0x534101454d8932 0xda44ec2870d23 0x29402c4037827e 0x97c12e8058913f) (w 0xd4c41487d09143 0x228e3d280bb108e 0x1ffa456c4410cb9 0x127400447ff8442)))) (q (q (q (w 0x12760d2807e8013 0x20ea457c0410199 0xe1a458c4b5096e 0x62c03f48b990fe) (w 0x10d40a6858e9177 0x53432383a28b1f 0x150425a88728c8f 0x3c30a4873829a)) (q (w 0xe230ac011001a 0x230617282e7001a 0x20ea466c21910d1 0x20ea467c4a90956) (w 0x230246bc4b30962 0x20ec10348c1801e 0x9fc3e8821704fa 0x5fe0e0817e91b7))) (q (q (w 0x177600680110bb9 0x1df246ec1a709c5 0x87c46fc4410fee 0xb9421d48e1828e) (w 0x9fc13e88c091c7 0xa242e948c185ce 0x22c447180348ba7 0x174e2e9820b10f2)) (q (w 0x3d243cc2e50071 0x2dc10440f5894e 0x12d625a889891c7 0x82244cc1bd02d1) (w 0x89a104c0bb0442 0x522472c61b0fde 0x53410585d30732 0xfec29185210fb6))))) (q (q (q (q (w 0x6bc0a7452187fa 0x34606880d4829f 0xe7417380b91075 0x47c0f740d58736) (w 0x174e19688a08a47 0x217a473c327038d 0xc8c156485f8236 0x23ae13e829c91d3)) (q (w 0x106c40e48ed837a 0xc9c1968410903b 0x6ee29d81ba91df 0x1d222eec00f0bb9) (w 0x13c2478c3a707d2 0x103a214c4290f86 0x10541be47c38a76 0x21043a048f388d6))) (q (q (w 0x6e439b48f58e86 0x1d9247bc73d0e6a 0x23e63b587730372 0x1072117c22f03cd) (w 0x10542c148fb901e 0x23fe115851691fb 0xa3e148828f09c5 0x240606d83eb0781)) (q (w 0x4c00b82c900aa 0x240e2848071107a 0x1c32482c2f70735 0x79a483c70f06ce) (w 0x106c2ed4909842e 0x1c1c3ae890b891e 0x24363b587650db2 0x243e3b588410ec9)))) (q (q (q (w 0xb1402a83251201 0x1c428480170026 0x4240bf8168864b 0x3a607480da82ff) (w 0x213444383470781 0x213629d8680868f 0x87c0bf8119113d 0x2134228417f827e)) (q (w 0xfac1c3817f0bc2 0x4c1c380e9068e 0x1cc145807300e2 0xbdc161850500e2) (w 0x240c280832505fa 0x6ac084417f8a12 0xf02192c00f0fa2 0xc941a3c0ff01f2))) (q (q (w 0x213600b82c6864b 0x4c06d83ed0781 0x1474478873c87db 0xf7421085df0f8a) (w 0x42c44fc76f110f 0x14ec27148f18c46 0x227e311889e9203 0x23c6007814911e1)) (q (w 0x23c4226822d0249 0x3c0d9826909f6 0x2036406851c91e3 0xf0428283ed11e1) (w 0xc9402b801301b6 0xb2441e834700aa 0x213417b8017055e 0xe84377434782fe))))))))) (q (q (q (q (q (q (q (q (w 0x1d94235876a87db 0x18bc2f1890e909b 0xd1a478c7730a3a 0xa3447f43478a12) (w 0x6cc22084e3024a 0x13ec3b94125834e 0x1d940dc876a9207 0xf7427d81251206)) (q (w 0xc9c19280db0782 0xabc162805500ae 0x1bc1a380170026 0x36e0bf83110a02) (w 0x6cc06d82f70291 0x9a4406890281b7 0x49608583dd0c46 0xc961e080e9070d))) (q (q (w 0x1db438482110ca1 0xabc092480d8ece 0xc4419280db0a02 0x6ac084801302fe) (w 0x14141a3806f035e 0xf04282831081b7 0x3a092c0ff01f2 0x36e0bf812501b6)) (q (w 0x5fe39583a90e8d 0xb1a06dc50901b5 0x138a192c2f70552 0x6cc450828d064e) (w 0xc9c165428d834e 0x5430f434785f6 0x1cd2481c2c70596 0x1d1a488c7250756)))) (q (q (q (w 0x245639d8913874e 0x6cc0d383471201 0x9a444f8408922f 0xa461488410913f) (w 0xbf444f810b02d2 0xabc48b844f08a2 0x10ec28081a7068e 0x13ec19281af0366)) (q (w 0xd1c29b84e2913f 0x245e44f81b3034e 0x24663b2878b0ed5 0x23c2329c3470ca5) (w 0x245c157865307ba 0x9a428084fb113e 0x24c07480ce8ca7 0x7441b385cc8127))) (q (q (w 0x24604880e8913f 0x3a63b8880d0de5 0x20363b388410ed9 0x21063a483a70ee1) (w 0xe9c3b1878b0ed1 0x147431785e311ea 0x14c4271478b9082 0x20ec148820691e3)) (q (w 0xa2c1a383eb0fa2 0x20f41e0850101fe 0xa3c10349178ca6 0x482147c83b0986) (w 0x13442034121842e 0x112c11b828f069e 0x8de280828b087e 0x44006861f0591))))) (q (q (q (q (w 0xa440498206851f 0xa2c11b84b9085e 0xd3c1df850101f2 0xefc48182fd051e) (w 0x20f406d891701f2 0x24e3298347064a 0x18bc30e84f10edd 0x1c8207cc7730a3a)) (q (w 0x6211bc3a70756 0x4400685d90372 0x142404940198bba 0x1c6432887168127) (w 0x12643ae428f8e2a 0xaa417442918eca 0xe1a174c43b0593 0xc4417ec3c10122))) (q (q (w 0xd3e049807300de 0xba2092c0710249 0xbdc16442e9887e 0x2fc17180388593) (w 0xe61ce839b1076 0x49434088d305f9 0x183a171c0930a76 0x49413e82e307d6)) (q (w 0xb26164843a85c7 0xa343ba821110c9 0x1dbc07c820d053e 0xf7422a81a704d2) (w 0x14ec27182fb0592 0x6bc1a781a707d2 0xb8c14580730366 0x14ec40d81250a02)))) (q (q (q (w 0xc4419f8408851b 0x62164c12505fa 0x9f416483dd07d6 0x1dc200cc125055e) (w 0xb263a4872d0752 0xabc171c3dd11f1 0xa3400c828b069e 0x24c09280db0a02)) (q (w 0x1d2200cc50909f6 0x1b92049c72d074a 0x1bc206dc70f0fda 0x1cf2092c6d90742) (w 0x49438d40938126 0x1dc41f686d6824b 0x12fc3ed428d8e32 0x1b1444f86e88623))) (q (q (w 0x1b7c36e86eb0dc6 0x173438b434f8dda 0x241c37a87130d92 0xefe3d187ed0e2a) (w 0xd3e1df834f0dc9 0x1dba00cc5050031 0xefe39d8747074e 0xc941a388590736)) (q (w 0x3e40ab888687db 0x112c3ae86d90a9a 0x1dbc47c8415087e 0xf7413487650ee6) (w 0x246440f875c82af 0x110c3b986230ed6 0xf7413481570892 0xb2c157850107da)))))) (q (q (q (q (q (w 0x23c20abc019065a 0x13ec0ab43ed8386 0x134645088fe82af 0x55a0f4c8a103d1) (w 0x237200cc0190796 0x141400c41578366 0x147610d81ea8033 0x1c3439e87ed0dc5)) (q (w 0x172610985c88a9b 0x65a2e6c78f09e1 0xb120cbc1ab034e 0x12643b041ab8892) (w 0x12443ab45d98eb2 0xd922ecc5d90926 0x6fc27145dd8796 0x187e08a86f089c7))) (q (q (w 0x194e16283270811 0x14ec32982fb080d 0x9ac38346538bba 0x53417446818e36) (w 0x150410542e98956 0xba4040c00d0102 0x59406b883a85d3 0xfac1f782e908aa)) (q (w 0x1a0407c42e987d2 0x3e4361866281f3 0x1c8640786268a83 0xb242a0c5410edd) (w 0x21923edc3e907ba 0x8343ba82110d86 0x203e164876f01f2 0x6416382e90fb6)))) (q (q (q (w 0xfa41f785dd07ba 0x812174c5010ca6 0x177432b46539076 0x9ac37c42e985d2) (w 0xba627d82e88fb7 0x3a3d1c7a31085 0x52420483ef07d6 0xbec20446178c2e)) (q (w 0x115c15782e3103f 0x2d401a484386ca 0x36e1d380da90b3 0xa36146854d1082) (w 0x185e17d82f70c2d 0x6b4035811d0211 0x10bc20483eb097e 0x2a405080590c2e))) (q (q (w 0xbec22885dd092a 0x28622b88430586 0x534074c54101d1 0xf741f783eb0622) (w 0x114422b82af103e 0x82c0628202823b 0x47420483dd01d2 0xabc05085dd092a)) (q (w 0x1404421845705f6 0xdf2050c2e90032 0xd1c20440c586ce 0x176447d851881d3) (w 0xfa447b8841023b 0x213415780e907ba 0x140416384470c46 0x20dc0478036835b))))) (q (q (q (q (w 0xb8c204403782ca 0xb141938165855e 0xb1e1f4839a8417 0x2062171c11f03cd) (w 0x74424788f30722 0x1d9c3af87490e12 0x474426871d0eda 0xdc163881f07ba)) (q (w 0xbdc22383870c46 0x140442682af0416 0x6405085dd035a 0x35c040403785d2) (w 0x1bb410881de8103 0x4640b440a18e06 0xde28280368233 0x6b638081b90e05))) (q (q (w 0x9ac38a81b90e2d 0x6e6420878b035a 0x13c2047c08f0069 0x744382420b8caa) (w 0xde27d803685d3 0xe1a10cc21903cd 0x214438b42f7814a 0x1c543f686ea8623)) (q (w 0x1c5c3f686ec885f 0x18e41888714891f 0x12561ee840a8623 0xbf2080c1010d9d) (w 0xbf60e380710686 0x1042216c4930859 0x177417d86178a72 0x8d42294639806e)))) (q (q (q (w 0x104211ac0370c72 0x8d40d58535064e 0x10ba0d5c0370bba 0x8d63b983110e42) (w 0x21341ee822d0bc2 0xc9c28284090a6b 0x110c21e8445058a 0x140415785dd0356)) (q (w 0x14dc40d4037806e 0xde27d80368357 0x23fa162c7750e09 0x142401b443d84aa) (w 0x110e29d8406806f 0x1b6437888fd0ec9 0x177630f86d88a6f 0x138e257852909c5))) (q (q (w 0x187e3f9820d0539 0x18e629d8901091a 0x189a32ac3a90e55 0x11ac3b187690342) (w 0x15020d0c7630ed2 0xfac00884ab1196 0x35c407454187ba 0x150416446cf88aa)) (q (w 0xf7415486cf0882 0xfbc00883e90a02 0x18e43b742a987d6 0x6fc15483470ee6) (w 0x140428483dd0032 0xdc1f583ef0022 0x86c10142a98cae 0x5920a6c14d0593))))))) (q (q (q (q (q (q (w 0x140428282c1038e 0x8dc0d0416587d6 0xabc0b288f71082 0x14041f4850507ba) (w 0x114404081b882cb 0xabc28285010c46 0x3e410981008103 0x23dc42081a1035a)) (q (w 0x204223828d029a 0x440b282bf11ee 0xabc1f583e907de 0xaa4282850107ba) (w 0x13ec28480370032 0x3e612c84088103 0xe1c48141018102 0x239c20440918122))) (q (q (w 0xf04284809100e2 0x1d92048c81f0556 0x404048414d882a 0x6ac040c0370102) (w 0x4060df829a8123 0x24e311811d0125 0x4761f583ef0021 0xafc16081c70c2d)) (q (w 0x8d20b2c11d00e6 0x114c111822d109a 0x68422280928343 0x14d2049c84d055e) (w 0xabc1f48093089a 0x640b2811d07ba 0x24401b85050102 0x102200cc5010a12)))) (q (q (q (w 0x142415f82c105fa 0x6407481ab0556 0x6601b808109f6 0x11241654037877a) (w 0x2461e580188103 0xefa049c3530ca5 0xcb41658037120a 0xd3a074c0910032)) (q (w 0x14143b985e1045a 0x241422680810a12 0x6419682cb01d2 0x13ec28080370122) (w 0xde1e583828033 0x1daa040c00d1111 0xab2048c7650d4a 0xf2c36140e985b2))) (q (q (w 0x3e61e580f8823b 0x59637182110df1 0x68637082110ded 0xd2030c0610e85) (w 0x228c48a41ab8166 0xd8c3e141ad842e 0x3dc02785b88373 0x21b2111c5bd0672)) (q (w 0x170415d422d859a 0x1f1411187e6846b 0x1864096812f0bde 0x13c43f984290c42) (w 0x1b6414886f1042a 0x1a2c35e875d0eca 0xa943ce422389f6 0x4ae0eb823d0256))))) (q (q (q (q (w 0xce41ca82a705a9 0x75c09585ce83af 0x15ac2dd85c304ea 0x4bc096802f00c6) (w 0x1af407b83390bee 0x202c24c84290fe6 0x17bc3f3861b0fde 0x18643e285bd0c42)) (q (w 0x6b2095c4fb09e2 0x13ec1098707023a 0x47631182ed0256 0x115408e84fb0db1) (w 0xcd4186411d8446 0x47427d875c8257 0x47427d8764823b 0xabc3508018823b))) (q (q (w 0x4b6190841c8033 0x1d208ec5050239 0xb4c2134075801a 0x4743b741ad893e) (w 0x8dc27a411d89f6 0x88e46c872a83af 0x88a11bc233053d 0x3e212cc11d0896)) (q (w 0x3e63b7825907ba 0x18bc2f180190705 0x88c12cc5190796 0x3e428286230522) (w 0x3e63b7811d0896 0x47638781cb0dc9 0x1a8a07cc4fb01f1 0x47c0b442238756)))) (q (q (q (w 0x223c2e742758452 0x144a146c7ef0fea 0x19a152c48304c6 0xa342f542a78396) (w 0x104c08a820f0f6e 0x3fc14d42a98392 0x13ec07c87728557 0x21e043809a81f3)) (q (w 0x9d204dc2110ab5 0xd742648059036a 0x33c17f80a306a2 0x4d215dc229007e) (w 0x41435d413583a6 0x4d428d85cf033e 0x1d1c1b383e505a2 0x2004166833910da))) (q (q (w 0x18642f787c5100e 0x11440aa861b0c42 0x1af434586590826 0x3e439d876b0926) (w 0x4d609e8898820b 0x4f63c085090e35 0x200416681270575 0x17443048019100e)) (q (w 0x4f431786310bc6 0x9cc38382110de2 0x41427889150033 0x104c3b7844f08a2) (w 0x41607c876b0926 0xf2c20482fb006d 0x3e422783dd020a 0x1dac24987e2806f)))))) (q (q (q (q (q (w 0x124c2098018820b 0x96448a40198ed6 0xdc08284f10032 0x1144209876b0926) (w 0x1d7407c876f089e 0x1b0c2e988fe8033 0x643b940378eee 0x6440c681688033)) (q (w 0x416126851281f3 0xaca00cc4fb0031 0x140400c413d812e 0x67e119829c8033) (w 0x14920e9c3ab0e55 0xa5a12cc4af0506 0x8a40f442738382 0x1be41d386fa83d3))) (q (q (w 0xaee08f82188567 0x4f2096c31d0259 0x83c377413d8132 0xb063ed870c841f) (w 0x1dca165c39b0e8d 0x1db217ec76b0926 0x654032430d891e 0xc8610b882e80cb)) (q (w 0x35a095c3170255 0x14a412c40d784fa 0xa9629882a484b3 0x23b21a7c3f310a9) (w 0x120c1f64367843e 0x9d60e08274877b 0x228a1e0c53b09c1 0x7641d043cb8436)))) (q (q (q (w 0x97e12f88828743 0xf9623981170f4d 0x54a1f6c5fb0ac9 0xfbe0b8816d034a) (w 0x109e14f81a70531 0x14fc00d811102c1 0x2ec415401b8aaa 0x5861bd81de8223)) (q (w 0x5ba0efc0c11075 0x1ac42b4437b8286 0x103a222c64d0cfe 0x1fc421944498682) (w 0x6c425f444f886e 0xe6a0d8c4370866 0xd2c21a445185ce 0x1b821a5c44f0fa2))) (q (q (w 0x1bb437186eb0ab2 0xd241a6843288a7 0x123e41c800e88ab 0x1b62257c5ef1005) (w 0x7ba25fc6f10b06 0x11a43c741ef814e 0x20143ae44e189e2 0x12d60a384b489eb)) (q (w 0x1ca229ac2a70c31 0xe9c33b4541856e 0x1bec10886e48aab 0x3d60a080f48ab3) (w 0xa6a2adc82503e9 0x1ce20c7c18f032a 0x124435945418a82 0x160e0c980588ad3))))) (q (q (q (q (w 0x16ee1a2834d081d 0x16f643481470fed 0x30c08d813f02d9 0x148c02c45c1806a) (w 0x8cc43b45239142 0x5bc3e882968ba3 0x174e039806f037a 0x5bc14b820102a5)) (q (w 0x6f40b745d38ba6 0x9cc02c4145828a 0xc0419385e19142 0x21dc16d80a30606) (w 0x217c05880fb00d2 0x2c62238233007e 0xd143fe87fb0185 0xb7c2e88303013a))) (q (q (w 0x111c0a280b11076 0x174a058c233007e 0xaf445080590382 0xb743fc42db811e) (w 0x46c416800f0b82 0x6f41bd42df802e 0xb5c16c883b0186 0xb7c04782db0602)) (q (w 0xfc053809d0146 0x8cc43b80b10466 0x47c1ae8058813b 0x2e426580b707de) (w 0xfc05880a300e2 0xb6e04e823310ee 0x1e5c16d801705d5 0xfc04e80710172)))) (q (q (q (w 0x984117409d8162 0x102216dc11b045f 0xb7e1ae82ff06ca 0x3ec2f080fd002e) (w 0xaf41ae82fe85d7 0x3ec2f082eb011e 0xc0607e840885d7 0xbe4180863b077d)) (q (w 0x28c2f0805705d6 0x8cc01f80fb10ee 0xfc37f809d089a 0xcb40f442eb8466) (w 0x7a605383890d86 0xb5c17f42eb85d6 0x236c16b887c8603 0x59c02c8297057a))) (q (q (w 0xb6c484808f023e 0x11341df42d784c2 0x7a42e880a305ae 0xfc119809d05d6) (w 0xbae1fd839a85af 0x4d441d83f105bd 0x178415e808f0236 0x8cc01f88770146)) (q (w 0xdc04e83250172 0x22840f342df85ae 0x20ec16e82ff06aa 0xdee01a811b026a) (w 0x21dc11980a30bc1 0x20c3b143898466 0xe22041c7690eb6 0xdec16c82ff11d2)))))))) (q (q (q (q (q (q (q (w 0x2d4119803f05be 0xc4a16fc2d70172 0xd1c1568323067e 0x8cc0518876855b) (w 0x9d40cb81528147 0xaf44508059023e 0x5c16c82ad05fe 0x2742268019007e)) (q (w 0xb5c05d80370162 0x12e434440178146 0x20f409a883b05d6 0xdec08d8347064a) (w 0xfc2428017006a 0x2e405a844b0466 0x27405882d7006e 0xb74175401785be))) (q (q (w 0xa2a00cc2831076 0xc3c074409d8a0e 0x46c02c8035057a 0x6f40d7816904ea) (w 0x8cc01f8019013a 0x2e405a80a30176 0x5e16f801705ae 0xbfc13a82bd00b1)) (q (w 0x66039834302a6 0x20ec0de8533046d 0x2e405d803f0032 0xb6c01a82d904c2) (w 0xb5c0518017016a 0xd416c839b0162 0xb5c05a801705b6 0xa8416a401790d6)))) (q (q (q (w 0xd60a387b48033 0x16204ec4710f09 0x13fc3b240a385c6 0x1aac28086c08163) (w 0x22dc05c88ce81d3 0x3f41cf411b8f72 0x113a08fc455089e 0x21ba09ac39901fa)) (q (w 0x20ec0664153879e 0x3c008800d0066 0x20ec4184197841a 0x44007800d0066) (w 0x1b0c1e8860e84eb 0x25442986108543 0x33406387f50442 0x13c413a861b00ea))) (q (q (w 0xe9c30982a101e2 0x44019883b0c2a 0x2040cb800f001a 0x3c00680110c7e) (w 0x3e1ae807c801b 0x32008c81b0019 0x121a006c0110a72 0xc0a008c1c50896)) (q (w 0x1eea019c3630896 0x9203ac213025e 0x7840ee80e3030e 0x1ac034800c80fb) (w 0x180c37d406980da 0x8cc3ee406b8e12 0xff41fd800c80db 0xa2425a800c8103))))) (q (q (q (q (w 0x1e4c03a40cd850e 0xcb400340758f6e 0x6da003c6c30eee 0xfc01940f1814e) (w 0x189444586968067 0x14920cbc7c50b4e 0x21e20eec52707e6 0xe7405a80b9091e)) (q (w 0x211a05ac8230736 0x181c14c42758436 0x4bc2f442878a66 0xa261c583a2825f) (w 0xa8625584a90019 0xab612b827b0535 0x203215ec1c5046d 0x18643f787c50622))) (q (q (w 0x228405142d58c36 0xe0a051c2290c9e 0x28c16bc32f0662 0x11040e2816a85b3) (w 0xb7e248876885b7 0xa640b1869b0869 0x98411484fd053e 0x59c11b4163845e)) (q (w 0x58c114826103ce 0x8be0e0823682c7 0x59c14f42e380b2 0x233410c87f702cf) (w 0x98427b8163028e 0x205a0b1c50b0452 0x58a10cc2610a62 0x1d1a0b1c21909f2)))) (q (q (q (w 0x9ec006421987be 0x9ee22a844e8453 0x122208fc11f0735 0x11ac23f42eb8656) (w 0x2a41e983868607 0xe7c09a839a861f 0xc4e172811e826b 0xa0e14282830019)) (q (w 0x9b6250826d0a35 0x21ea142c4930c05 0x128c32d43238962 0x106409c432583a2) (w 0x89447141398826 0xcc60a388de865b 0xcfe1a480fd0019 0x1fa1a3c3f90019))) (q (q (w 0xdee14c829f034e 0xd1a1c4c3df0a3d 0x14cc289434787ee 0x18ec1d1c261073b) (w 0xa7c12f81c30c52 0x97e298822b04c2 0x21821dfc1bf11d5 0x195c45743d384c6)) (q (w 0xefc26d800d016e 0xf4e1e9863a87df 0x1b221f7c3ef0db2 0xa0413b86db0fda) (w 0xfee24e820287f3 0xa641fc818d831a 0x1b141f783f9053a 0x1ffc05980dc87df)))))) (q (q (q (q (q (w 0x624125850906a6 0x2ce14b83fb00a6 0x198c1f785330db1 0x14ec14f40dd841a) (w 0x1c740e586f28313 0xb06160873c8497 0xc1a1f7c3d50c0d 0x6cc00643078612)) (q (w 0xfee172843287f3 0x10dc13d82010c8d 0x4d2100c8c104fe 0x454425413585ca) (w 0xff61b784150392 0x10ce02980a51171 0x22ea21bc0a70a39 0x69e14f8299034e))) (q (q (w 0x30a226c3430815 0x5405540138026 0x27e04f8068802b 0x1392034c0bf00d1) (w 0x16f2055c1c70682 0x4d405e40bf843e 0xb8408f407180e2 0x13a4276828c817b)) (q (w 0x73c04b81e08187 0xfd405c87ea812f 0xaac1fc829a826b 0x120c31a8443069a) (w 0x112c00884e708ee 0xe2a008c1c506c6 0xa363d288550286 0xcea155c3f30735)))) (q (q (q (w 0xb1a061c10f0186 0x14ec03642c785c2 0x8440e4803c80db 0xfe63fb82028683) (w 0x9e408849f004d 0x110e3e184e3068d 0x1492227c52b107d 0x236c13a4455868e)) (q (w 0x9f413f800c88ef 0xb0c43f838484fb 0x81213fc25d1142 0xfd4006447f84fa) (w 0xd84156448787e2 0x20ca156c53b09a6 0x21fc205448f87ea 0x7141b18862893b))) (q (q (w 0x7cc2e7449f8a76 0x27e04f80ca83e7 0x1912065c21b0a2d 0x97403f44a187ea) (w 0x1e3203fc299053a 0x1124194425d8392 0x1d92194c3f30736 0x1d92005c76b0016)) (q (w 0x69c0f344498a0e 0x63414c41e784c2 0x63614082210d5a 0x215413883f10019) (w 0x3e2138c0bb0942 0x9f400682730286 0xade15b862681f3 0x1d72251c0a50709))))) (q (q (q (q (w 0x12443a642fd85fa 0x33446644a98e9e 0x1cc03783fe819b 0x12d60d282968957) (w 0x6460c880eb00b1 0x1c420fbc27d03ed 0x12e636886e70742 0x216c0c285430035)) (q (w 0x6e08a8215004a 0x9620c81d500cd 0x87436d82150ee1 0x15c02983da830b) (w 0xa74032815680a7 0x15e0df853b0312 0x24a0dfc3a90d3d 0xa0412c8525095a))) (q (q (w 0xd1420640938442 0x9a403640ef81de 0x1dcc14884f483ab 0xf6e05386a2868b) (w 0x30446b44ad874e 0x134e27c86bc8997 0x85426dc54f0aad 0x1efc45544e38d72)) (q (w 0x145e10a84e589e2 0xf6a0f6c1ed0d79 0xcdc34e43db8756 0x1aac1b485cf03a2) (w 0x1e943518699058e 0x1a7c25686a7014e 0x1f640af812707b6 0x1054278861b0c42)))) (q (q (q (w 0x111403c807703da 0x174021805b09a6 0x7b6022805f008e 0xf6c35383cb0d3d) (w 0x1a640f582c7895a 0x7ae0f6820d0426 0x7ac0f6c21d0d71 0xcde29686bc83d7)) (q (w 0x7ac34a821d09c5 0x1a64163832083d7 0x7ac08584e50426 0xc8635e821d0d72) (w 0x42c19085170d29 0x7ae10e86b903d6 0x1b02190c5030d81 0xefc1a344e389ee))) (q (q (w 0x1af2049c2170126 0x136c35c44e389c6 0x98448444db866e 0xf741ef88d089cb) (w 0x49c10182690a3e 0x16243e287ab0c7a 0x85c272810b1156 0x1a6424c84fb0d56)) (q (w 0x192c27e869d00ea 0x111419b86b903d6 0x16c26d869509f2 0x17c023805d0086) (w 0x16320f5c4e3008a 0x136e24984038806 0x154a0f5c1eb0d79 0x85434a82c7858e))))))) (q (q (q (q (q (q (w 0x1ae40f582130d32 0xf4c32b44e3866e 0x1a7c13f80ca8a2f 0xe9c1d484ad0d46) (w 0x1a5434c84e30d4e 0x1ae40f582150426 0x4fc08c40cb866e 0xafc02c808f0382)) (q (w 0x70408c41eb8586 0xc1422386408233 0x1640a9835d001e 0x7ac047813f0232) (w 0x2940f58382801f 0x1a4c01f886b019e 0xd64180408f8196 0x3c047887f01f2))) (q (q (w 0x29434c80b703d6 0x21ac34a80cf0422 0x1a8c34f8017007e 0x1a4c1c683a70752) (w 0x1aa2007c20d0196 0x32c34980f9807e 0x1a5208cc00f0d4e 0x46434c8211002e)) (q (w 0x148a08cc0cb0d26 0xf6c361830f079e 0x9c434c82110d2a 0x46434f83ab0d46) (w 0x32c349800f0d4e 0x7a4351400f841a 0x1a4c16386a7074e 0x13e435841198196)))) (q (q (q (w 0x186435e87c502b6 0x1a4c47086b509e2 0x1b04134800f0196 0xdbc35541eb8502) (w 0x1f0c1f883eb0d4e 0x1ad4410835b0cd6 0x7ac32584130f92 0xa0413e869d0d82)) (q (w 0x1a54007826904ee 0x17402f80430232 0x466022804700b6 0x3040a1838b0071) (w 0x1a4c10282030f3e 0xf4404740398196 0xea4351869f0d7a 0x46401c86a7074e))) (q (q (w 0xe60658693043e 0x136a047c00f09e1 0x8cc30540c1801e 0x12740e0819e8233) (w 0x21ac37f80fd01f6 0x420cfc03f0466 0x9ac3e486b50a62 0x32c34984f70d82)) (q (w 0x4601c8699001e 0x1ad4225835f0cb9 0x1444360826b0f92 0x1a4c008860709ee) (w 0xe434c800f0196 0x71408c40118d7a 0x7ae06586930233 0x182426484930641))))) (q (q (q (q (w 0x7ac35a84f10c42 0x1e403d80110d3a 0x111c21a4011801e 0x32c34980110d5e) (w 0x1e600784028023 0x7ac35a8011091a 0xca20dfc1bf0023 0xf3c0dd41eb8a56)) (q (w 0x80c30386bc8407 0x30435a81c50312 0x32c34982330d82 0x2e41ad800c8183) (w 0x1f4c0f5850d04b2 0x6fc35380c107e6 0x17c02180470c96 0x1a8c02d805d008a))) (q (q (w 0x306008869f0756 0x88e00882230d3d 0xbcc15787cb0d79 0x4434f807700f6) (w 0x1a9c08f82cd0446 0x18842e280c1037e 0x134c3584077811e 0x7ac03c86c10922)) (q (w 0x30403b84410d6a 0x32c34981bf0d4e 0xd8445640118022 0x1a743dd86c080ef) (w 0xe434c850709fe 0x18642d38011024e 0x1a9a03cc00f09e2 0x3a4056836f0fa6)))) (q (q (q (w 0x1eec0fc85cf0d82 0x1a64007869d03a2 0x105400881270072 0x17402f8043088a) (w 0x46022804700b6 0x1e400884fd0d79 0x13c430d86190b4e 0x352007c1ed001e)) (q (w 0x50409140118102 0xe614a816f02e2 0x1a2a021c52d0d15 0xc4401404589f6) (w 0x13dc3454047805e 0xe5c1ef805b8d1e 0xc402385f10ade 0x11433d836f005a))) (q (q (w 0x124c46284f0808b 0x10b2023c02f0062 0x1a2a02ec02f0062 0xc4257405f8a66) (w 0xfd42054031805e 0x8240d286ac80f3 0x19dc02f800d04fa 0x215425083f1008a)) (q (w 0x442022c0450cee 0x9542d2407b844a 0x84410986650cc2 0x7f433684f1041a) (w 0xb401885ab0c42 0x114334805f005e 0x10f41d586728063 0x7f400b866d0cde)))))) (q (q (q (q (q (w 0x84c2d686650cc2 0x17402385f30422 0x11433480310d06 0x1a1c02d802f005a) (w 0x24c0c640318086 0xe9c34340438a56 0x2f2022c673043a 0x12dc33a4047888e)) (q (w 0xeac33740118022 0xc433e83f30efe 0x19dc339821d0d0e 0xfcc3bf4045808a) (w 0x954115829680b7 0x7ec336866504d2 0x1a3c01681fd0f12 0x6d430c85a7008a))) (q (q (w 0xbc31087d902be 0x139434540458056 0x18843ec815d0216 0x114334802b005e) (w 0xac46486648057 0x1a1c27886210fb2 0x52c144402b843a 0x11dc3d2807305ce)) (q (w 0x85433486650176 0xc433e802b0426 0x1a1c2aa821d0d0e 0x163a015c673043a) (w 0x1552022c3530542 0x19f41d5866f008e 0x19cc10e86870062 0x2152015c02b0cc2)))) (q (q (q (w 0x23fc015405d8a42 0x17b42c5405f84c2 0x8540e581151192 0x19fc20a805f0cca) (w 0xac27e866d09f2 0xe8a040c21d0d0e 0x904313408f85b2 0x7e42d480938fde)) (q (w 0xac017802d0422 0xaa016c21d0d0e 0x8bc244402f8126 0x51c16d832f0c0e) (w 0x19a410f80310cfa 0x19b40e58469005a 0x17c332853309fa 0xac1e884f90cfe))) (q (q (w 0xaa049c0810cc2 0xcc424440bd8706 0x2f419780930326 0x19f40168669043e) (w 0x198427c867f0062 0x17c33281cb0102 0xac1e884fd0cda 0x1dc33e409388d2)) (q (w 0x181c04086610062 0xf4429980930a26 0x1443be40778056 0xb401786690c5a) (w 0x1dc341846b0922 0x19940e584f70d1e 0x19b4040866100be 0x13e41e8867f09fa))))) (q (q (q (q (w 0x1a2c01580310cfa 0xb61f884508057 0x8ac299851703cd 0x15c243402f802e) (w 0x109a018c3630f86 0xfc41ae800d1142 0x8ac20580790822 0x5c01786d880a3)) (q (w 0x14e029837a80af 0x84c02fc02f0e0d 0x38406c405780ae 0x245203bc2430492) (w 0x102a03cc02f006e 0x60c22f4081868e 0x16542e782450492 0x15ec031808b0112))) (q (q (w 0x1a5c0d1803d067a 0x7443c0862504d6 0x226007802b0b5e 0x22e389812f0d91) (w 0xf419e80010af5 0x1e04312826b0112 0x169c215808b03a2 0x188430c85ef0f8a)) (q (w 0x3c01584f10c36 0xb3417085090003 0xe3402f8057002e 0x1f22045c50100f2) (w 0x1c6c3ae877304d6 0xd74049c7b30ed6 0xbc03c805f00ae 0x1e40178092817b)))) (q (q (q (w 0x142049c05700be 0x142060c401080a 0xdc00b822b00a6 0x21c434b4037805e) (w 0x14ac3b9871b0002 0x18642d380c1006e 0x2f4450809309e2 0xe3402f8057002e)) (q (w 0x195a000c079005e 0x141c48640318062 0xc401780170002 0xe6a000c22b00f2) (w 0x1e400083e90116 0x5240a784b48003 0x15c3f9848d0876 0x1e4170822b002e))) (q (q (w 0xfc400687730002 0xbc09a877f07ba 0x1c6a01bc0790002 0x18643e285a7021a) (w 0x954170877309e2 0xbc02f8057006e 0xaac017c0790002 0x603c800105c2)) (q (w 0xffa01bc2e90e31 0x3c1854051869a 0x3c29f40538056 0x17e007855c80af) (w 0x158a03cc00f0abd 0x3c2a3408b801e 0xac00780628127 0xac007856080c7)))))))))) (q (q (q (w 0xac0078548817b 0x3c01585668183 0xac007856a8197 0xac007877a81ab) (w 0x436015853c81d3 0x12088c02b0a89 0xac34240058056 0xac459411f801e)) (q (w 0x50600784f2825f 0x1a320a4c00f0475 0x3c1b5414f8056 0xac007800882bb) (w 0xac00780d08013 0x3c015860081a3 0x3c01583e682bf 0x3c015813c831b))) (q (w 0x136007804c827b 0x27203ec00f00f9 0x3c2dc409d801e 0xac18341a58056) (w 0xac00d41bf801e 0xf801e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,110513133887609),(2,1842008533760098308),(3,14295695541),(4,1751970081485447198),(5,13356577748428912582698),(6,13825851550),(7,32521712105617414939073024748662582545093570478084),(8,1148545463832207529),(9,963870386755453079),(10,954870335467126933),(11,13490364585),(12,12027664488512367419461),(17,9126993941),(18,227054654545955),(19,14094924830806597451855),(20,7018411948854286449054533474811925),(22,15503909071),(23,1144024818485993593),(24,132505581199544),(25,132504641650857),(26,1040449724912951465),(27,1116994974384062515),(28,636371306413470153340819415176),(30,115463853326510728799469599),(32,13423149193),(33,140200014946472),(34,1085495069048905911),(35,127008023060649),(38,33853944816841030470172676),(39,571991791252185129),(40,9372022472365571752094),(41,7017978670445036409790575547867140),(43,1747438439814627332),(44,13691617436),(45,140203236450505),(46,140203236450487),(47,1769956437951479812),(48,1080981572541161584),(49,222656339492894),(50,15906611389),(51,227055728476210),(52,968380584794800279),(53,115461787683056913834795062),(54,16174792873),(56,8560329699923527458967),(58,38387859366772102945759273),(59,777511577262194832877031866391),(60,1783467236833591300),(61,118209782292643),(62,6247252051825009350696905579200516),(63,77380107748276744184250536),(64,140754602918062),(65,108208011521562439939194918),(67,1243039682212888597),(68,8458710684609197477786517288443938),(69,1823999633479925764),(70,10404224894390134603803),(71,1139531666299461801),(72,13209003795839235973190),(73,1805985234970443780),(75,11363577186163292930067),(77,11437526295343385714710),(78,1747458785141817348),(79,7859186774893921484936),(80,6247576424156337638436999453360148),(81,117111680049321),(85,1080982122096328904),(87,1252047977422446610),(88,17114824810),(89,72542559786405306744365224),(90,1085495069049077975),(94,220457316237342),(95,127558852468905),(96,224855362748446),(97,1878047777616207907),(98,3984938120519206076466),(101,213860246470686),(102,77077581330124838243049641),(104,225328059175747842285173432324),(106,217708537167902),(107,12282355881),(108,1270064574820999191),(109,594275903251331450332806848597),(110,810740300024061992),(116,215509513912350),(119,9445809448109915742365),(120,16980287669),(122,1148550411634155683),(124,118210990366889),(128,1153054008510218415),(130,1153060608667254845),(134,1751936541212688388),(136,1787965338231652356),(140,132504641413286),(141,132506655056073),(142,963872586918969395),(143,314460346836157933512206548996),(144,824258248886730900),(145,103915929772194),(146,9298239979326845288575),(149,1486240109874995269),(150,195719647174733),(151,1769961388371099652),(154,127008023060639),(155,10846928735012546469922),(156,1324112719359836199),(157,11437233557518980341782),(158,382843905034723349),(160,255041944849009797557095907332),(162,8560329682881969725576),(164,1765463285496799278),(166,16913350755),(167,1787979085415464964),(168,1035923583082487970),(169,122060086550729),(171,9445818463005819003055),(172,138550747136086),(173,1720444884228071486),(174,255041340828965974745089818628),(175,945824577541351404649922805790),(176,93090424430650735255265330),(177,1139541013356257449),(178,7822239241349198676025),(179,9445782407818910179493),(191,138552828035193),(194,1144006672785023029),(196,132503769120944),(198,3505286745255513014302),(199,140753394712749),(200,112162870960277),(203,15237978948626922537015),(204,752757008528485587979675664392),(207,9445696853171026444457),(208,7379517383580169338937),(209,115463853326510728799469615),(210,2877975834164675854366),(211,9445813933016301764773),(213,106664910143639),(214,13208440770560141221967),(216,76775645036654204835971270),(219,16980287636),(220,16175055049),(221,16175038669),(223,264946674236686412472698241028),(227,1080978823360118984),(233,138551887863893),(234,16174620735),(235,117661972889721),(238,1148550412104294590),(239,968387181864665239),(243,9445872508398760009896),(244,14295670953),(245,140203840430280),(247,959370087072440484),(249,15385025955321453404199),(251,113262315626672),(255,6752323574330410852500),(256,1044962121572933815),(257,16174981325),(260,118210252169382),(261,4464382312605236477972),(263,9150395774467387613225),(268,1135024762365141083),(270,249),(275,1603343596931948585),(276,113262516986030),(278,14429184071),(280,1612349146650828835),(282,15052921508301967499330),(283,140750106263721),(288,14765695045),(290,11585127268431583174682),(293,1144016572014116915),(299,13691756731),(300,140203907596463),(302,32644945142701061795405877),(303,16980517045),(310,1720444883556589615),(312,14429905065),(313,855787295642853545),(314,118210252169397),(317,1044962122109862046),(318,13825990839),(321,17114448063),(322,14093884491596093415511),(323,139101912678584),(326,968374537346687138),(327,74962256307206961366515768),(328,1135035764393893999),(336,132507192058014),(338,139104395952301),(339,1860040527677186101),(340,38387342839913744695730217),(342,1085498915863093407),(345,963886880704634934),(347,1603340848153141321),(349,846777347407716521),(350,140753663131817),(352,9371900854832250650687),(354,1117010368755318838),(356,104465887043750),(357,138553364889686),(359,4058770141606545367113),(362,933483565266213356186718945348),(363,15906545869),(367,9150665994297548857451),(369,1153033667410731164),(373,1080994218401996972),(379,14765695133),(382,1144052859925217391),(385,4464621033075925188664),(390,9372026955621683495024),(392,115461271264297046370148446),(393,127558852731075),(396,140754468872397),(401,1058472920455176358),(402,29621708125842119395303462),(406,855784545857093791),(413,229253677752355),(415,122608902586519),(416,115463853326546462927396895),(418,13209012809635561521222),(419,17114587310),(421,1044962120968954014),(423,17114521783),(434,121510263562434),(435,140749770711209),(442,544968543952085028),(446,486442641329258546),(447,881506398875245757379910189092),(452,14093884489946020634686),(462,139104060407996),(464,1080933733517140009),(465,139104060407989),(475,11363640238757300838436),(477,15385070979222629425188),(478,1139543212849496237),(479,1153054008107524271),(480,1139543212849725672),(482,4169446090902021226537),(485,118210990366901),(489,1153060609002807480),(498,1603343596663513133),(502,199567937781810),(503,16980353213),(508,1044962119492493478),(509,1071984270166909123),(510,32644945142702160099057705),(532,544996034964029478),(535,72544183090872744565268586),(537,1745053),(539,117110270763172),(542,14295720117),(545,140203907711184),(548,16912965738),(550,140752254017743),(551,140200082071728),(553,107603253436816251594113076),(554,1153061708312854702),(558,13208364209366475661353),(563,7343049350197241128486661276581930),(572,1085497818096574677),(574,139104127639708),(575,113262047191190),(578,138554573168874),(579,14967038126),(583,1761439),(586,17181671519),(587,1720444884227678255),(589,14429937847),(591,132506990485673),(592,14429905055),(593,120960574849181),(594,1085496718316462281),(596,8855491117548680634458),(597,1144036915530088623),(604,72543592795062385859616858),(605,195720250826797),(607,9297969753449638494306),(611,1657386792527847503),(613,8818602140153620652183),(616,14295859381),(619,132507057766620),(624,1067419638717513784),(626,139100503318692),(631,237501088940082),(634,1612427220499677254),(666,1697910941091848245),(667,9298212954429740490860),(672,1117009269243183173),(677,544994935116857380),(678,76775644937549720843518036),(680,3547445),(684,7896026217644036898873),(685,767594764003532456677125578802),(690,233103042428978),(692,1630372891680661578),(694,231453774987314),(696,1080967826297438376),(697,1148544910922014889),(698,3252501),(702,3186971),(703,3219739),(705,130305819451548),(706,3252519),(712,3219755),(715,1085495067035598984),(719,36573991021994346728013865),(720,1720444882751512638),(723,3383607),(727,3416379),(728,3547451),(730,195717969240100),(733,17181827279),(735,3416411),(737,3252551),(739,3219787),(740,4464575970687882510377),(741,77380107748276743915765927),(742,544994935116955704),(743,229254751731762),(744,13490266260),(748,1080992568865448047),(749,4464607518428148195369),(750,138550546071589),(754,3481957),(759,3481959),(762,3383659),(763,3416427),(764,207265123156018),(765,3481963),(767,14093884491596361850967),(769,1720444884026613847),(770,130305551278274),(771,16980213949),(772,3481969),(774,3137895),(782,3449209),(783,77378263010787638337454174),(785,15705358435),(786,1720444882952609847),(788,139104396091548),(789,983045),(793,33249260510079333622521897),(797,16980353196),(798,1612358492768493606),(808,544997684500004920),(810,138551887863895),(811,16175038665),(815,14832803930),(817,819754099503210553),(819,1693453527530406009),(821,1878054926186668085),(824,139654956302442),(828,139104864895082),(832,1135009372893601855),(840,1040435979876753583),(843,11437553315291949621270),(852,14429905032),(854,140750240538800),(859,1085498367919587497),(863,107605761446326966176481300),(865,14765695157),(895,963871487542149256),(955,14295793845),(956,14430027959),(958,127006345191593),(959,127008492937417),(960,1720444884026351671),(961,70124486750212318741995656),(963,1720571878760570927),(966,3984978655114875707442),(968,11363865416539444756516),(970,272379151208766884959312298025),(972,3088741),(973,954862087989067925),(976,1630365194897940522),(977,102266796671027),(978,118209782390950),(979,195720318345252),(980,1603335349118509092),(982,4685981961960171487302),(983,116554340130821),(984,140754602877136),(986,1040449724912836774),(989,11437553315291949621286),(990,140200014946470),(992,195719982514212),(993,16175055056),(994,3383679),(995,3137913),(996,4686017992406457630776),(998,2924853),(999,4464364296557258113044),(1000,113262516822174),(1001,17114521750),(1002,104465887043734),(1003,4685981958111276711986),(1004,3481897),(1007,210015244378174),(1008,1044948926493917320),(1010,25703686200),(1012,120960574922953),(1013,1040453574143320214),(1014,1080956278068961333),(1015,3416421),(1017,572023680512278584),(1018,3416373),(1027,1612358493171146822),(1028,140200014946454),(1033,11363446581224343371796),(1034,23892639749),(1038,4169446102448839639090),(1043,130857387474983),(1044,118211393167510),(1048,11342626952),(1050,195720318345284),(1058,1603340847549096009),(1060,1004412131129745566),(1062,138554573144173),(1063,38387453497865138430525490),(1064,1720444884228071518),(1066,14899929271),(1067,314470019054511214022663528498),(1068,118210520432791),(1070,11363464597822077575204),(1075,122060220784841),(1077,13490266262),(1081,77380661335249838862033054),(1082,963886874597425235),(1083,110513268007060),(1087,14832804012),(1088,127008023060663),(1090,139102851514458),(1094,16979574874),(1096,11363739317399145783337),(1097,1657421977235603536),(1098,14093884491596361588791),(1099,1603340845535633449),(1101,107605761603952953134563373),(1102,1148544910922014895),(1106,11363577187812761837597),(1107,128657222557782),(1108,136355146301539),(1112,1148549312122437783),(1114,1071983719337238694),(1118,544968544220520489),(1119,9445818463007429755053),(1121,6369374852115496924540640952549399),(1123,140752253984969),(1125,1071983718196240559),(1130,13134590733973505613865),(1136,132506654793897),(1138,1697919189106729001),(1143,17181548741),(1146,13135162773048992120900),(1152,1085498367919390896),(1157,4464621031426389106729),(1159,1603420021917040708),(1160,1053958874460004458),(1161,138552827387989),(1162,138552828133497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c36b820f0e09 0x14a414085248037 0x7b616f87628057 0x1d8c37582110e01) (w 0x7b610e81ec83f7 0x1e20fec7c70f01 0x171c074420f8aea 0x8be07f88488447)) (q (w 0x6fa11dc5c301a9 0xe720bac17702ea 0x161409b41bf8c0e 0x13f425c427f81aa) (w 0xa561d587228513 0xa5e16183550609 0x5b60b6818b02dd 0x5b409f81ab013d))) (q (q (w 0xa5c02c87e1057e 0x1f3a04fc03f044a 0x2942e8413f822a 0x13c43cc842282db) (w 0x6ae17b80588317 0x8d209fc215027d 0x7340e78421000a 0xd8c208400589d6)) (q (w 0x6c431185cc846b 0x104417d835905ea 0x13e41c182af046a 0x142c23484f707a2) (w 0xa5e1e8839c8363 0xea439286510e4d 0x186c3f7824111ea 0x29427c862909e2)))) (q (q (q (w 0x2961e882970362 0x3a20d8c22b03dd 0x15c414c41ef8b22 0xa5e27f884c8483) (w 0x1c6a083c10702a1 0x140c38d41518a0e 0x15443c881b68557 0xb0e2bf80e8857f)) (q (w 0x1f0a163c01510b1 0xb66006835b07e2 0xf4410182a50355 0xa961de863a8357) (w 0x4ea16dc3630cae 0x14ec059413b8392 0x86c12a82770532 0x86e3d7814e8167))) (q (q (w 0x1c8a12ac2b10839 0x8743a883ab0002 0x4d609a82a084ef 0x2152158c3cb0001) (w 0xac439142df890e 0x1d441d383ab0e7e 0x80c26842e7843a 0xbce173873085d3)) (q (w 0xb9c17ac3830e61 0x64c12f8489065e 0xbca173c4f90a1e 0x98417385130cbe) (w 0x1cc2173c7530a66 0x139413082770362 0x1cfa0d8c75305ce 0x56c44242778752))))) (q (q (q (q (w 0xb9e27886190f8a 0x1d4a179c21d0ea2 0x132425482f789f2 0x1d3c27886210c12) (w 0x6d60da821d0ea2 0x1cc217dc4f70ea5 0xb9c3a743018756 0xb9e10e875106b6)) (q (w 0x49c21a82f90875 0x13c430c85a703ea 0x1b9c0e4821d0ea2 0x9e411443058362) (w 0x71c182874a8453 0x8743a884c50f92 0x1d441b18294838f 0x144a13cc731043a))) (q (q (w 0x9e214ac3d50656 0xa540e3874f0356 0xb0c06c41c78a66 0x125c3ef809b01be) (w 0x1f142d38245007a 0x13c430d86190b5e 0x181c1b0874f0416 0x8a438881c7049a)) (q (w 0xb9c13e86fd0392 0x8743a881b10dce 0x26e17d875504d2 0x11f43a687e502b5) (w 0x1d4402a83d50a26 0x9a417940d9843a 0x104206fc2fb0eaa 0x37c3a781c7854a)))) (q (q (q (w 0x26e3a985330136 0x18ec1ea826305c5 0x104206fc53307ae 0x14cc13e80df089a) (w 0x8543a986fd0da2 0x6c4373809b0422 0x9da04dc21d0ea2 0x1fb40de800d0942)) (q (w 0xd743aa87110e46 0xa1c27b825b06ae 0x1b9c11086ad0532 0x26c10e87510362) (w 0xa6a122c533098a 0x26c25c825b036a 0x1d4437e82110a66 0x6d60d886e7043a))) (q (q (w 0x1d3427887c71129 0xa6412d871109f2 0x844299809b0466 0x6d40d886e70dfa) (w 0xd44122821d0ea2 0x1d4c27b8755098a 0x9164468752836b 0x152c157813d05e9)) (q (w 0x105423586510416 0x4f63a6821d0ea2 0x944199811f01b1 0xc0c3f9824d049e) (w 0xf5412284a9027a 0x1d443248287062a 0x14cc262809b043a 0x72c17b874d0ea6)))))) (q (q (q (q (q (w 0x8cc0d886e70e22 0x1b4447284f081b3 0x1d440d886e701b2 0x36617b874d043a) (w 0x85436880df0821 0x6c4373821d0ea2 0x3643a98533036a 0xa6a06cc75309fa)) (q (w 0x47e29d83c109ba 0x47e08f84d90535 0x1d3c29d83190c0d 0x14ec0e3413d81b2) (w 0x4f408f80d90e9e 0x26c06c874f0a76 0x7240d1409b8ea6 0x47e0d9848681b3))) (q (q (w 0x8743a883d10601 0x6d60dd81be827b 0xa6a09ec753027a 0xe9c39f81b9023e) (w 0x18ec39882630386 0x1c8c29d809b07a2 0x104410e8751027a 0x4f439183630a76)) (q (w 0xd34006411f8ea6 0x103409ec1b301fe 0x18a430383d70536 0x1334267853b0902) (w 0x26c08f87530367 0x71e0a3832c823f 0xa2406f85330815 0x9143a9811f0362)))) (q (q (q (w 0x82e1b885ce81bf 0x123424381a90c3d 0x1d5406f83dd0136 0x6a610e875105f6) (w 0x85437e81c70da1 0x13c410e87510422 0x130428c862f0c3a 0x1b9c0d484ab00a2)) (q (w 0xd341ee848d0362 0xbec3aa809b01be 0x14608f821d0ea2 0x4f402885330ea5) (w 0x1e02028c09b01be 0x9f43be40098012 0x44204dc1470646 0xc23340df839e))) (q (q (w 0x82a001c1370206 0x1dc2088c141039e 0x87438c411f843a 0x4f62848050826f) (w 0x1d843a183fd0da9 0x7bc0bd41418dda 0x59e0b381a6828f 0x1420d3c623109d)) (q (w 0x13dc08f41a98a0a 0x71e27d80508363 0x5d6231817508c1 0x11fa0e7c50100a1) (w 0x2ec3bc88550692 0x82e120829c83df 0x232120c21d0589 0x2361d983b901e6))))) (q (q (q (q (w 0x1d6a079c21d08ad 0x8743774245843a 0x9de10e873884c7 0x1ca213cc21d0e89) (w 0x8743b74289843a 0xb0e10e8768852b 0x1d8a162c21d0e09 0x87436b42e3843a)) (q (w 0xbce10e867885cf 0x1502147c21d051d 0x87404142f5843a 0xbde10e88a88107) (w 0x6a01bc21d006d 0x8740fd401b843a 0x2ec112820683f7 0xb9a0a1c4870286))) (q (q (w 0x244417140dd81ba 0x5960b28276840f 0xa520d0c1a10511 0x156413c421d922a) (w 0xace15982c4844b 0xa3217dc3d90fd1 0x111c05f407b80f6 0x33622380cc817f)) (q (w 0xa52146c53307a5 0x10fc0224301897e 0x28605082c2808b 0xe203fc06f00fd) (w 0x84406c40398526 0xa4e1e6805081b3 0xffa028c3e900a1 0x13b40464305875a)))) (q (q (q (w 0x201c3068284811b 0x1e940d78274850b 0x52e0a583f8835f 0x8cc14f80eb0191) (w 0x3ae27b86f08193 0x209a13ac06d0035 0x2b405c81f91162 0x7e617783028173)) (q (w 0xa7e171846b0585 0x4da14bc4f7052d 0xdc42b42ef89fa 0xc1e1b481c68607) (w 0x51a185c2a90589 0x4c400141478336 0x106c31e8231035a 0x4c613587948007))) (q (q (w 0x6b614a81ab053d 0x1e02040c87f0101 0x6c42b6862f08b6 0x13dc004811e8463) (w 0x90c07080d300ae 0x11b431582310492 0x18bc27785b108de 0x9ac0d840098ada)) (q (w 0x34c1b4800881a7 0xb1417182f7038e 0xdc09b81ad04ee 0x13f414a4009852a) (w 0x14420540098012 0x38614681b481a7 0x2423482950442 0x1a440ef82048013))))))) (q (q (q (q (q (q (w 0x26004829e835b 0x3760ec821501b9 0x6e4019822f0231 0x103a0dac01b04ea) (w 0x5bc17c87070a66 0xe6400687d1037a 0x20c407d86ff05ba 0x76600d803f041a)) (q (w 0x3b41c0801506c9 0x5601f840905fe 0x644383853302cd 0x1f440b3c16f02d2) (w 0xd741ac800d037a 0x59a0b4c01b041a 0x1f440de853311de 0x541f884870e0e))) (q (q (w 0x1bfc0ec816905fe 0xfc067883101f6 0x1c1a00ac20d0036 0x1042067c29d0a66) (w 0x1c1c0b3c5330c76 0x6c10680cf0382 0x1c1a067c1b5002a 0x6d400a835d050e)) (q (w 0xb1a00ac0cf041a 0x121c20540cf8f36 0x1cc1a541698482 0x14cc477407380de) (w 0xb141d586f90706 0x181c1f780150342 0xeac0b2416f8e0e 0x6d61ee83108323)))) (q (q (q (w 0x7040de863b02d1 0x6c3838533046e 0x8da00ac16f002a 0x65411b416984ca) (w 0x18141c1416f8382 0x5410886f0832b 0x12241958166837b 0x13e40b3c53302de)) (q (w 0x844378801b03b3 0x59c24241df802a 0x59c27c829482cf 0x5c20efc01b03be) (w 0xfc22587830326 0x18a4298816882e3 0x128c02c4169838a 0x6240b7820300ca))) (q (q (w 0x5c415782f50a76 0x83400d81df038a 0x80c21980588327 0xda4209837c8407) (w 0x4c0398051048a 0xa2c3e8816b0246 0xd6c26a80c909fe 0x164245825701fe)) (q (w 0x11a40dd84d70822 0x14ec0b7806d02d2 0x5940e2818900ca 0x83429d816f0406) (w 0x77c00a82630392 0x642009c1930036 0x68429d816f0406 0x77c0e281710026))))) (q (q (q (q (w 0x144a009c01b041a 0x6fa039c5330526 0x21dc06780ed00aa 0x6841d3822510d6) (w 0x8340b286f10756 0x6c00a82110026 0xe0c47781be80ab 0x4c29983d10193)) (q (w 0x9ca02ac055037a 0x54c02c819f0072 0xe637f80fd01f6 0x8dc28981c10c75) (w 0x15414a40598a66 0x5412e8262819f 0x7ec00480550512 0x3b64778382802b))) (q (q (w 0x59427c80550029 0x1641f7860701da 0x71c00985330036 0xd743034015819e) (w 0x14cc02c83ef0822 0x6c009801501db 0x21aa009c055052a 0x11c223803f0072)) (q (w 0xe9413b401582da 0x24c2eb401b8512 0x1561ea81ba8073 0x8ac162863304c5) (w 0xa4c14683690442 0x98a07dc1ab04ee 0xd6c12f81f70616 0x3ec289841109b2)))) (q (q (q (w 0xb9c0d582770932 0x106c02a8607057a 0x215413c40558a5e 0x9e4246838881f7) (w 0x10fc1b1811b09be 0x18bc2ef82b70512 0x2417b856d00ce 0x18ec241852f08b2)) (q (w 0xa4c1e8827706d2 0x9ac01b8055048a 0x3fe27e8137058a 0x10041b1801b01f5) (w 0x14bc45f40fb87a2 0x3fc07d863b0906 0x6c354827881f7 0x3ec220843f0082))) (q (q (w 0xf4402a824501fe 0xb1418181368037 0x5d41e3805280ab 0x17ec2ea826f08c6) (w 0x18ac2b2856d109e 0x9dc1b484590012 0x13b411f83b480a7 0x3fe27b876681f7)) (q (w 0x1e82055c3270155 0x17fc3764123828e 0x51e37286f30dd6 0x21120a9c33b0221) (w 0x73406f416588e2 0x1b2448586f481bf 0x1cba0b5c7130e2a 0x5be39a87370bfe)))))) (q (q (q (q (q (w 0x124426380f70245 0x3ca091c85102b6 0x173c2ad813902aa 0x12ec091413983ea) (w 0x17dc19d86090f8a 0x186c31086190fde 0x5d6243877e8247 0x20d20a9c39502a5)) (q (w 0x32c02f809d0572 0x232c0ba405f81d2 0x132c3f5409d85c2 0x12cc24340cb813a) (w 0xe6a04ec09d0196 0x1fb437440cb80a2 0x14d427841758e26 0x1fd40b085ce8313))) (q (q (w 0x177c2ce837e82c3 0x7c35f86368323 0x7ca00ec021003a 0x44c20f401f82ba) (w 0x10e2010c41508de 0xe7a089c43f05c2 0x4ea05cc2e10172 0x2be2bc80e9015e)) (q (w 0x1aa074c3ed08c5 0x11a4082406b912a 0xb5c2c140a18142 0xf441d184e50152) (w 0x2ac20840a9836e 0x1aa082c3830157 0xda443a406b8922 0x48e23581228277)))) (q (q (q (w 0x56a0aec16701d9 0x1620c9c7350582 0x1ac387416382c6 0x1ae18883df0e82) (w 0x58a0b5c16b0e2d 0x23bc303416384c2 0x1072052c533014a 0x7243f787f50142)) (q (w 0x2aa050c7030dda 0x16a43dd81270f6a 0xabc04a80a50142 0x13f438b8383036e) (w 0x58c009853307a2 0x2863b084150e06 0x1cdc1d580470e4d 0x1aa030c0a100c2))) (q (q (w 0xb52050c0130fca 0xe0c15784f1092a 0x4c29983d109fa 0x5740eb40a582c6) (w 0x1660b380588157 0x1c3427883790245 0x48e36f8715051e 0x1c020aec7e50325)) (q (w 0x1f142d380250112 0x13c430d86190bf2 0x1e8c091815d06d2 0x2ac1c684fd038e) (w 0x58c0098061014a 0x11a40a0402589f2 0x1c9c1ae802f037e 0x1c0c3a183a90822))))) (q (q (q (q (w 0x3c433340618a66 0x184035862f0c3a 0x1861e881c709fa 0x12241ac8229031d) (w 0xa4c03988c70822 0x173a035c25b0a66 0x51c1d381c9114e 0x102a039c13b02de)) (q (w 0x1cc149806b036a 0x199c30d86190f8a 0x1840eb82b30002 0x1f3440940618a66) (w 0x1bb420a81150842 0x4c38187610daa 0x1ac328842e80d7 0x25415780f10026))) (q (q (w 0xf440db84fd0706 0x8ac0f3406b804a 0x642052c53300e7 0x32c1b4813b80ce) (w 0xeac0e4872705c2 0x1cdc3768415022a 0x4c38187610daa 0xa6c1a888928197)) (q (w 0x56c1ee8269081e 0x1b720a0c49110a2 0x48c21787ed112a 0x13c430c87c509fa) (w 0x1ac05280130196 0x9627c802500c2 0x1d0c0cf83a90e4d 0x71c27e80f10142)))) (q (q (q (w 0x13e429980610156 0x1ae1e8808e80c3 0x41417d84e1037d 0x188c299806b0026) (w 0xf441c182af004a 0x4c4362406180c2 0x1e8c21781750dba 0x5ac3f680f10026)) (q (w 0x942ec84fd00c2 0x23e130805880c3 0xeac0b380ed0e4d 0x5840ae40a18e6e) (w 0x93412d84530f46 0x1fbc0b3805901da 0x4c05084f10c36 0x1840128623011e))) (q (q (w 0x1bb2047c0a500b3 0x1d6436a87370552 0x1d5a050c7030ec2 0x32e38086d308ba) (w 0x5041ee83ef0815 0x17bc3e280cb0fe6 0x13c431086190c12 0x16404780130142)) (q (w 0x14cc31185d900c2 0x322012c4f9004a 0x1661e8853302ce 0x82a030c27d050d) (w 0xd0c13e830500de 0x8840f7840b0822 0x14cc1e881c700b2 0xbac203406f804a)))))))) (q (q (q (q (q (q (q (w 0x35c31d84870746 0x23e29982610576 0x87c1ac835d00c1 0xa1c433827c80c3) (w 0x14cc030840707aa 0x2aa050c143043e 0x36c2a640ab84e2 0x14cc11081e709fa)) (q (w 0x1ab42e582088193 0x2ec020882904fa 0x2ac06482210d52 0x13e4012853300de) (w 0x1be27c8058804b 0x89c08a82bf0bcd 0x84c03986f30157 0x19c43b6870903a2))) (q (q (w 0x1b6c29984fd0e3a 0x2aa039c02500de 0x2a4379824b030a 0x13f403786db00e6) (w 0x1be012876d0ce2 0x167a039c1d901d9 0x1db4054c76708d6 0xac437987090392)) (q (w 0x1cc36d83a70e92 0x1bc39e83ab0e5a 0x1b6a055c4f9004a 0x92c01f84f90152) (w 0x1bcc055849b0d52 0xeac3a4872d0562 0x1db4037873d074e 0x41c3d24025804a)))) (q (q (q (w 0x53c0c6406f835e 0x9f40d640a981aa 0x9627b80248157 0xa2205dc78d038d) (w 0xb140e480bb00e6 0x9dc171800904c6 0xa22039c02500b2 0x4dc0e580bb0142)) (q (w 0x16413b807309fa 0x94171800904c6 0x1ec01b407389f2 0x1ee13b82890f1a) (w 0xf8c00c81770475 0xdf4074881d07c2 0xbb4047803700aa 0x13f41b4813700f6))) (q (q (w 0x24161838d04ee 0x47c0e381ed05c6 0x13e417b824509ee 0x1ac0398163004a) (w 0x8cc070401980e6 0x6600c803782d2 0xdbc1ef84fd00a9 0x13e417b81ed038e)) (q (w 0x13dc08f801904f2 0xbd40624055804a 0x2417b805904ee 0x72c00c827909f2) (w 0x58c13184fd026e 0x16602a80bf004a 0x14c0e5801704c5 0x14e00c827907be))))) (q (q (q (q (w 0x1042035c27f0105 0x13f409b80530526 0x154209853300c2 0x24167828905c6) (w 0x164122849309f2 0x6413c82770586 0x9bc0354053804a 0x17ac169817902ee)) (q (w 0x19ac40e80e9109e 0xb0c12284930396 0x98a004c2e30012 0x13f409b800901e2) (w 0x5540e3836f07be 0x914209801904f2 0x14c02a81f100b2 0x940d8802509f2))) (q (q (w 0x105409d4009806e 0x1ba200cc369022a 0x1b7436286df00ea 0x1b8201bc6f30dd6) (w 0x8841d5828d0cae 0xc2029c6dd0dc6 0x72c385811d0442 0x641d583a70f46)) (q (w 0x102c24381d68063 0x8841df828d0cae 0x14cc02980310df2 0xc406e80528063) (w 0x195c10340538012 0x14c3808221051a 0xeac365405389fa 0x1b34110828d0cae)))) (q (q (q (w 0x14e00480530d8e 0x1b8437281350225 0xc941d583a7024e 0x1b7c01b836904d6) (w 0x7c400985150dc6 0x6cc45f4037882a 0xd8c21f82db0c76 0x78202ac5330cae)) (q (w 0x16a42ce86970046 0x21a011c5cf00ce 0x78415a8251041e 0x1fd4010842110ba) (w 0x16608a84150fde 0x8421082f10331 0x25440985a30bca 0x2b410d80c70b32))) (q (q (w 0x16a43dd86970252 0x1c7c01180590b16 0x1d439980550082 0x45400c86430e1a) (w 0x13140048415006e 0x860f887a30026 0x1541ee848d034d 0x9ac10381b905b6)) (q (w 0x8439a871506d2 0x13f402981f10f46 0x130c0ab829a8043 0xa9431481c30b76) (w 0x1541f783d70c76 0xeac36583630cae 0x2428a80210d9a 0x3ac37940218a66)))))) (q (q (q (q (q (w 0xc627e80308047 0x3fa01bc4f70e79 0x2401180dd0062 0x37400c80368063) (w 0xc407f81c90012 0x1b6a00cc0210046 0x24010801909ee 0x195c1444019838e)) (q (w 0x45415385df0f52 0x24173801b05de 0x13dc08f82e306d2 0xbdc0e3827704c6) (w 0xbba00cc4f90032 0xb9c11385df054e 0xb0c17183070012 0x9dc13182f7004a))) (q (q (w 0x6627c8019004a 0x6e00c81ab0049 0xebc0f182390a3d 0x7b42b480950f42) (w 0x17d42a881b1070e 0xf142ef85e70f8a 0x6ac16181c7044e 0xbcc09b81150396)) (q (w 0x13f400d82e704c6 0x2400c83d109f2 0x29200dc25f0033 0x2600d80190012) (w 0x87200cc0510efd 0x46c395401b8012 0x1cec00483ab0036 0x240e940218012)))) (q (q (q (w 0x2401082948047 0x9600486f08043 0xcc08c822f00d9 0x1c1a018c0dd0372) (w 0x72c0e4871b0936 0xd0405740338012 0x4bc02888550e0e 0xcc2e7836906da)) (q (w 0x17bc3e285a7004e 0x186c31086190186 0x19641c6803109e2 0x1dcc3ae80090826) (w 0x84012801b0012 0xd3c38340218046 0x186c2e781c9043a 0x240e7836909e2))) (q (q (w 0x149c3d8801a8063 0x8601183630042 0x84019c0090e75 0xde13880dc8043) (w 0xd6c14140538026 0x714119817080ab 0x1ae004829480c3 0x18424f40218042)) (q (w 0x14ec1df82de80c3 0xd4426853680e7 0x3a01ac009013a 0x235409f80970132) (w 0x1fbc3fa87d9076e 0x19c36c85dd0fda 0x11c30d86210c32 0x1dcc38384f10392))))) (q (q (q (q (w 0x2417686590ed6 0x6c00c8369006a 0x372007c0250042 0x3c00cc013017e) (w 0x692007c023004a 0xce402f801f114a 0x104c1f2878701ee 0x10a428d84f50a32)) (q (w 0xbf43b587730eba 0x1f1431085ef0fea 0x186c3f788150c32 0x244a00fc00909e2) (w 0x9400980dd01f2 0x3c012801f0012 0xdc06740358042 0x9401081d7003e))) (q (q (w 0x3e0048035001e 0x3ac004814d0061 0x37200fc00f09fe 0x7c10680130ae6) (w 0x12f2018c00f01d6 0xd1c22a826701de 0x1ab41b382990382 0x37427f85030502)) (q (w 0xc400f820d0026 0x3c29580eb0042 0xa54004873b0012 0xe41e4400f8012) (w 0x39407381e4803f 0xc621f85968043 0x37c03e805900cd 0xec018872b0b6a)))) (q (q (q (w 0x166c2108199055e 0x1340458079082a 0x1dac3fa87ef06ee 0x22fc43f40318012) (w 0x14ec21f865706c6 0x1041d48158806b 0x1dac23480350e56 0x1a0201ac00f0012)) (q (w 0x11b43b2815f0a0e 0x18843ec84250062 0x169c1a080d90db2 0x38c0c386190f8a) (w 0x186c3fa881306ea 0x1774004870709e2 0x186c3f787f5003a 0x3c01a800909e2))) (q (q (w 0x8400f4031804a 0x5f200fc0090cb2 0x13c124851b033a 0x16dc0868253010a) (w 0x196404580570b2a 0x542010c00901c6 0x1d1a01ac009049e 0xecc39583df094a)) (q (w 0x2418e8317056a 0x1b6401a8020806f 0x18643e2861b0b5e 0xeec01b800909e2) (w 0x105c30d813f0b7e 0x13ac0a684150832 0xc04278818b09d2 0x943b586d90bba))))))) (q (q (q (q (q (q (w 0x1dca018c0090062 0xc601880358012 0xab427881fd0e35 0x1adc273848d0542) (w 0x240e284410a76 0x11a44708707006f 0xe601880090ed6 0xea43a383130329)) (q (w 0x1dac22086570e56 0xc24232403b8012 0x2242c980d502f6 0x173c087836f029e) (w 0x11ec0a68765083e 0xdc01d887f0302 0x1fbc0e4876b0cb2 0x3641a0861b0bee))) (q (q (w 0x2430c85a70f8a 0x1c1c0128039001e 0x243b5803111c2 0x27c006403189e2) (w 0xfc00a8145016e 0x3c119816d10d6 0xc60188034802b 0x2432f865702fd)) (q (w 0x4f41864037801e 0x34c01b40398062 0xc432f80390a76 0x240bf4037801e) (w 0xe402880b48073 0x197c3b584410cae 0xc401b8009001e 0x27410c83b28063)))) (q (q (q (w 0x1421087070546 0x7c27584ed0392 0xbb4238847300fa 0xa200fc0090cb2) (w 0x842d983170afa 0xf0c43f818104a6 0x4fc04a80e3070a 0x13ac20c8417055e)) (q (w 0xc0444b83bb09d2 0x1fb40078377003e 0x16fc2d787f5098a 0x1d942ee86190f8a) (w 0x1fbc01286d9044e 0x2401884f10c36 0x7c2238014803f 0x4941138448802b))) (q (q (w 0x186c3f780250db2 0x2401884c509e2 0x243c24881f8803f 0x186c3f784c50eca) (w 0x65c0a840218012 0xea43a3809b0e0e 0x1cac010801f0c32 0x24018801509e2)) (q (w 0x4ac07b8222802b 0x21440ad819b066a 0x1d94487800b0ad2 0x7e0d48009098a) (w 0x1fbc2fb86190f8a 0xc400a84f10c36 0x4fa00ac0090ee6 0x1c6c0e582a7010e))))) (q (q (q (q (w 0x13c430c800f06ee 0x24c2bb80eb0db2 0x534180846d08de 0x2432c84ff0eca) (w 0x94445e40298a06 0x1b6401482ab0063 0x2400a802981d6 0x1f4c038834a806f)) (q (w 0x129c3a381dd005a 0xdbc0c4403b8012 0x73c281871b0076 0xee00484ff029a) (w 0xfe30c82a70555 0xdc07a84410075 0x2400a80eb0ed6 0x1b6411380b0806f))) (q (q (w 0xfa01dc00901d6 0x10c4084403f8012 0x91c0b9801110b2 0xb940e780d104a2) (w 0x1cac0b280790556 0xfcc3e9805b0736 0xdbc1b9814f0e8e 0x42c087803f09da)) (q (w 0x5343b2841f0976 0x186c2d787ef039e 0xec14b84ff0012 0x74262801501d6) (w 0x13c430d87ef0fea 0x13c0d24011806e 0x1fcc28d845d01ee 0x1dcc01387870522)))) (q (q (q (w 0x56004875d0826 0x196401888910099 0x1bc426281510012 0x1b642ee87c1063e) (w 0x7600484590eba 0x176c3f980f70349 0x1dac1d082fd0f92 0x1e1c0138015003a)) (q (w 0x1fbc3fa85ef0f8a 0xc0430d86210c32 0x1dcc36c86f109e2 0x24008875d0826) (w 0x180c0018110802b 0x9c06a85850bee 0x3dc0a485c70596 0x1fcc28d82cd07ba))) (q (q (w 0x19641488765068a 0x1f1431085ef0c36 0x1d743b984f10c32 0x7542d040038012) (w 0x11d200ec0090e8e 0x195c32a40319136 0x18643e2801d0cbe 0x76004874709e2)) (q (w 0x1f243f980f702a5 0x743b582fd100e 0x1e1c30d86590e8e 0x1f143b986210bde) (w 0x1d7420984f10c32 0x11e424f401d8012 0x37a01bc53b046a 0x53c23a85cf04aa)))))) (q (q (q (q (q (w 0x196406080d50bfa 0x43c3f7875d0826 0x1c1a01dc009022e 0x106004834104e2) (w 0x19ac046831b0839 0x12c15a812d0b9e 0x35401d8581029e 0x19640878041017a)) (q (w 0x16fc3f7875d0826 0xee00484c508b2 0x3542fe80df0061 0x10400486590182) (w 0x1e9c21085b5063e 0x186c3fa87ef0076 0x17bc01387870b4e 0x13c430c87c50c42))) (q (q (w 0x131422c875d0826 0xdc39581a90012 0x8b43f940318012 0xc43b582fd100e) (w 0x17bc3c38003003a 0x18643e287730c42 0x5543ae841309e2 0x1bc400a800f0012)) (q (w 0x1caa001c0090022 0x5600483a900c2 0xa00ec0090eb9 0x103a014c0090052) (w 0x1d1c03683f300aa 0xc2938029002a 0xf0c32b40158012 0x1d1c1b7803e8053)))) (q (q (q (w 0x242788413039e 0xb3427f80908063 0x17bc01883f30736 0x7400a84f10c42) (w 0x24008800301d6 0x46004871a8007 0x1d1a00ac0090db1 0x2439540318012)) (q (w 0xee004876a806f 0x1d9201fc0090e0d 0x2432c40418012 0x12e0048680808f) (w 0x243a026c0091099 0x2427a404f8012 0x156004814c80a3 0x2a02bc00905f9))) (q (q (w 0xc03540098012 0x1661d480368017 0xfcc12c848f05b1 0xd1c141810080b7) (w 0x6e4221806507ee 0x17e29483630cae 0x16ec20880651201 0x1b415e827d06b6)) (q (w 0x14ec0e2800b0026 0x1ac012800b01ba 0x18600980028017 0x182032c0dd0005) (w 0xe3c3d6406184e2 0x201a033c01d0722 0x1f5c33583930bd6 0xec02b803500ce))))) (q (q (q (q (w 0x104c01281cb0016 0x704040406d803a 0x1b4295844f06ce 0x8cc00780030026) (w 0x18600880610062 0x6a400282d10509 0x76c20f804d08e2 0xddc00587ef0b9e)) (q (w 0x161768413001e 0x18b402883930a31 0x7402380050bd6 0x140c02b803500ce) (w 0xc029803100c2 0x164005803b004a 0x9400180530062 0x2aa002c02500ca))) (q (q (w 0xc2005c005005a 0x2c01c400f8752 0xc10680130032 0xe0358005004a) (w 0x16001806f086d 0x341e783570811 0x128406b80a3090e 0xba4001400b8006)) (q (w 0x173c09980a8801b 0x74431287bb007a 0x9b4013800b007e 0x18642f787c50b4e) (w 0xe34278861b0c42 0xd42098011008e 0x7442e4400b803a 0x54002803f0096)))) (q (q (q (w 0x2c00e8011006a 0xc10b8072800b 0x49c13482c88017 0x2c02b84290a36) (w 0x13c430c87c5006a 0x632005c003003a 0x18940d187df007a 0x9ac0e887c50b4e)) (q (w 0x186c30c85cf06d2 0xfc20981d109e2 0x7400880350066 0x160058005071a) (w 0x2e001865f0d85 0x173c02b802901f5 0xdbc1ef85a10c06 0x16fc3e2800b0072))) (q (q (w 0x44278861b0c32 0x104c0028031006a 0x16002801b003a 0x1402d805f03ad) (w 0x7fc090400b801a 0x10a009c003014e 0x560018001002e 0x2c00a81eb0071)) (q (w 0xcfc13d4005800a 0x2024015889d01fa 0x2e00184a7042e 0xc00080450009) (w 0x560f480028003 0x6b403484b107f5 0x85c0a582010faa 0x1fc43940198006))))))))) (q (q (q (q (w 0x14ac10b82810f7a 0x4c3ea401d8006 0x12c3be80138592 0x8a012c00304d2) (w 0x600680330002 0x18643e287ef003d 0x13c430d85f7006a 0x4a006c0010076)) (q (w 0x2fc01885a104d2 0x18643e280351102 0xc002800d09e2 0x56c11e85ce8027) (w 0xec02080550012 0x27400d40098bee 0x4c01983690012 0x186c01a8011000a))) (q (q (w 0x427886190f8a 0x22d40184009801a 0x1eec2d0848d024e 0x2401f804b0f02) (w 0x18643e285a7001a 0xd4008800509e2 0x6404d80f28013 0xeac01280328027)) (q (w 0x1400980310b42 0x18643e2800d0042 0xec004803709e2 0x230a006c0350002) (w 0x40c0be81830092 0x922009c1d100ee 0x4e41d8814f0206 0x16042c385950026)))) (q (q (q (w 0x123405e806301aa 0x1eec34b803d0fbe 0x74444a86250f02 0x125c006803f0096) (w 0x18642d787c50b4e 0x11c00284f10c36 0xec00480350022 0x10fc00540098002)) (q (w 0x2e00180cd003a 0x2c01b805d001d 0xfc0e880b88017 0x4400280090016) (w 0x3627886190b4e 0xdbc2e784ff00a9 0x7440e7800d0062 0x44002800b007e))) (q (q (w 0x1600484f10c36 0x1ddc15784ff009d 0xc01b83ab0066 0x13c430d87ef0012) (w 0x1a000c0050002 0x60018001041a 0x5c00a80230065 0xe9c01940058006)) (q (w 0xc41588022800f 0xc0008033000e 0x2cc01780228003 0x10f400285030066) (w 0x3580030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h62 h64 h76 h96 h112 h114 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1365,(R u112 Z2463 112),Z3824⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1567 96),Z2793,Z3970⟩,⟨(R u1 Z795 1),(R Z1849 u108 108),(R u125 (R u121 Z3143 121) 125),Z4072⟩,⟨Z1057,Z2161,Z3446,Z1057⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 (R u76 Z1407 76) 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3862⟩,⟨Z457,(R u1 Z1644 1),Z2824,Z3992⟩,⟨(R Z894 u114 114),(R u6 Z1925 6),(R u125 Z3251 125),Z4103⟩,⟨(R u7 Z1129 7),(R (R Z2221 u108 108) u123 123),Z3566,(R u7 Z1129 7)⟩⟩,⟨⟨Z190,Z1442,Z2680,Z3916⟩,⟨Z519,Z1724,Z2857,Z4013⟩,⟨Z928,(R u71 Z1991 71),Z3319,Z4127⟩,⟨(R u96 Z1200 96),(R Z2324 u105 105),Z3641,(R u96 Z1200 96)⟩⟩,⟨⟨(R u7 Z297 7),(R u96 Z1520 96),(R Z2721 u61 61),Z3945⟩,⟨(R u6 Z641 6),Z1780,Z2907,Z4051⟩,⟨(R Z977 u52 52),(R u112 Z2051 112),Z3376,Z4158⟩,⟨(R Z1293 u58 58),Z2396,Z3776,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1373 u123 123),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3829⟩,⟨(R u1 Z379 1),Z1579,(R Z2802 u114 114),Z3974⟩,⟨(R (R Z840 u89 89) u113 113),Z1866,(R u125 (R u121 Z3150 121) 125),Z4076⟩,⟨(R u70 Z1086 70),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3508,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z1412 96),(R (R Z2616 u52 52) u59 59),Z3880⟩,⟨Z466,(R u65 Z1670 65),Z2838,Z3996⟩,⟨Z900,(R u70 Z1946 70),(R u96 Z3299 96),Z4110⟩,⟨(R u71 Z1146 71),(R u44 Z2231 44),Z3574,(R u71 Z1146 71)⟩⟩,⟨⟨(R u6 Z261 6),(R Z1454 u61 61),Z2690,Z3921⟩,⟨(R (R (R u76 Z576 76) u80 80) u108 108),(R Z1744 u114 114),(R (R Z2884 u52 52) u64 64),Z4034⟩,⟨Z937,(R u71 Z2002 71),Z3328,Z4131⟩,⟨(R u57 Z1220 57),(R (R Z2355 u48 48) u62 62),Z3689,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z308 71),Z1534,Z2753,Z3949⟩,⟨(R u70 Z664 70),Z1794,(R u57 Z2926 57),Z4057⟩,⟨Z998,(R u57 Z2070 57),Z3384,Z4162⟩,⟨(R (R Z1318 u89 89) u122 122),(R u112 Z2409 112),Z3784,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1379,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3837⟩,⟨(R u65 Z399 65),(R u96 Z1620 96),Z2808,Z3978⟩,⟨Z856,(R Z1901 u69 69),(R u125 Z3193 125),Z4081⟩,⟨(R u70 Z1100 70),(R u44 Z2172 44),Z3519,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u76 Z1417 76),Z2630,Z3884⟩,⟨(R u76 Z501 76),(R u50 Z1696 50),Z2844,Z4005⟩,⟨Z911,(R u70 Z1951 70),(R u96 Z3305 96),Z4114⟩,⟨(R u71 Z1155 71),Z2289,Z3596,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z273 70),Z1487,(R Z2695 u114 114),Z3931⟩,⟨Z590,Z1760,Z2890,Z4039⟩,⟨Z947,Z2011,Z3339,Z4137⟩,⟨(R u57 Z1229 57),(R u112 Z2367 112),Z3733,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1552,(R u50 Z2765 50),Z3956⟩,⟨(R u7 Z697 7),(R u44 Z1814 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4061 u62 62)⟩,⟨Z1003,(R u57 Z2080 57),Z3390,Z4166⟩,⟨Z1322,(R u112 Z2413 112),Z3791,Z1322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1403,(R u57 (R u50 Z2497 50) 57),Z3858⟩,⟨Z440,(R u96 (R Z1636 u80 80) 96),Z2817,Z3985⟩,⟨Z872,(R u6 Z1914 6),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4087⟩,⟨(R u7 Z1116 7),Z2214,Z3547,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1430,(R Z2645 u123 123),Z3908⟩,⟨(R u76 Z507 76),(R u50 Z1710 50),Z2853,Z4009⟩,⟨Z921,(R u7 Z1976 7),(R u112 (R u96 Z3309 96) 112),Z4120⟩,⟨Z1176,(R Z2301 u61 61),Z3610,Z1176⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1510 96),Z2700,(R Z3935 u62 62)⟩,⟨(R Z602 u5 5),Z1774,Z2901,(R Z4046 u62 62)⟩,⟨(R Z973 u52 52),(R u112 Z2042 112),Z3353,Z4154⟩,⟨Z1269,Z2372,Z3756,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1562 96),Z2782,Z3960⟩,⟨(R u71 Z726 71),Z1831,(R u125 (R u121 Z3136 121) 125),Z4066⟩,⟨Z1022,(R u44 Z2119 44),Z3424,Z1022⟩,⟨(R Z1346 u59 59),(R u112 Z2418 112),Z3805,(R Z1346 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1370 u89 89) u123 123),(R u112 Z2464 112),Z3825⟩,⟨(R u1 Z370 1),(R u96 Z1569 96),Z2794,Z3971⟩,⟨(R u1 Z804 1),(R Z1850 u108 108),(R u125 (R u121 Z3144 121) 125),Z4073⟩,⟨(R u6 Z1065 6),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3500,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1408 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3866⟩,⟨(R u76 Z459 76),(R u1 Z1647 1),Z2829,Z3993⟩,⟨(R Z896 u114 114),(R u70 Z1935 70),(R u125 Z3253 125),Z4104⟩,⟨(R u7 Z1130 7),(R (R Z2222 u105 105) u123 123),Z3568,(R u7 Z1130 7)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1450 u61 61),Z2681,Z3917⟩,⟨Z526,Z1730,Z2858,Z4014⟩,⟨Z929,(R u71 Z1993 71),Z3320,Z4128⟩,⟨(R u96 Z1204 96),Z2329,Z3645,(R u96 Z1204 96)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1522 96),(R Z2722 u61 61),Z3946⟩,⟨(R u6 Z650 6),Z1783,Z2909,Z4052⟩,⟨Z978,(R u112 Z2054 112),Z3378,Z4159⟩,⟨(R Z1294 u58 58),Z2398,Z3778,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1374 u89 89) u123 123),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3830⟩,⟨(R u1 Z383 1),Z1586,(R Z2804 u114 114),(R Z3975 u62 62)⟩,⟨Z845,Z1869,(R u125 Z3186 125),Z4078⟩,⟨(R u70 Z1095 70),(R (R Z2169 u108 108) u122 122),Z3509,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u76 Z1413 76) 96),(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨Z472,(R u65 Z1673 65),Z2839,Z3997⟩,⟨Z902,(R u70 Z1947 70),(R u112 (R u96 Z3300 96) 112),(R Z4111 u62 62)⟩,⟨(R u71 Z1150 71),(R u44 Z2237 44),Z3577,(R u71 Z1150 71)⟩⟩,⟨⟨(R u6 Z262 6),(R Z1475 u89 89),Z2692,Z3927⟩,⟨(R (R u76 Z577 76) u108 108),(R Z1745 u114 114),(R (R Z2885 u52 52) u64 64),Z4036⟩,⟨Z939,(R u71 Z2003 71),Z3331,Z4134⟩,⟨(R u57 Z1223 57),(R u112 Z2356 112),Z3690,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z309 71),Z1547,(R u50 Z2754 50),Z3950⟩,⟨(R u70 Z676 70),Z1798,(R u57 Z2927 57),Z4058⟩,⟨Z999,(R u57 Z2072 57),Z3385,(R Z4163 u62 62)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u112 Z2410 112),Z3786,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1384,(R u57 (R u50 Z2490 50) 57),Z3839⟩,⟨(R u65 Z405 65),(R u96 Z1626 96),Z2811,Z3981⟩,⟨(R u50 Z858 50),(R Z1902 u69 69),(R Z3210 u122 122),Z4084⟩,⟨(R u70 Z1102 70),(R u44 Z2175 44),Z3521,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 (R u76 Z1418 76) 96),(R (R Z2641 u113 113) u123 123),Z3902⟩,⟨(R u76 Z503 76),(R u50 Z1701 50),Z2845,Z4006⟩,⟨Z913,(R u7 Z1967 7),(R u112 (R u96 Z3306 96) 112),Z4117⟩,⟨(R u71 Z1156 71),(R Z2297 u61 61),Z3598,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1505 u32 32) u62 62),(R Z2696 u114 114),Z3932⟩,⟨Z596,Z1763,Z2895,Z4043⟩,⟨Z950,(R Z2033 u48 48),Z3341,(R Z4138 u62 62)⟩,⟨(R u57 Z1232 57),(R u112 Z2368 112),Z3735,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1553,(R u50 Z2766 50),Z3957⟩,⟨(R u7 Z701 7),(R Z1822 u52 52),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4062⟩,⟨Z1004,(R u57 Z2081 57),Z3413,(R Z4167 u62 62)⟩,⟨Z1333,(R u112 Z2414 112),Z3792,Z1333⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u76 Z1404 76),(R u57 Z2499 57),Z3859⟩,⟨(R Z443 u12 12),(R u96 (R Z1637 u80 80) 96),Z2820,Z3986⟩,⟨Z873,(R u6 Z1915 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4088 u62 62)⟩,⟨(R u7 Z1124 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3550,(R u7 Z1124 7)⟩⟩,⟨⟨Z141,Z1431,(R (R Z2646 u113 113) u123 123),Z3909⟩,⟨(R u76 Z510 76),Z1715,Z2854,Z4010⟩,⟨Z924,(R u7 Z1977 7),(R u112 (R u96 Z3310 96) 112),(R Z4121 u62 62)⟩,⟨(R Z1187 u32 32),(R Z2302 u61 61),Z3611,(R Z1187 u32 32)⟩⟩,⟨⟨(R u7 Z285 7),(R u96 Z1511 96),Z2704,(R Z3936 u62 62)⟩,⟨(R Z627 u69 69),Z1775,Z2902,Z4047⟩,⟨(R Z974 u52 52),(R u112 Z2045 112),Z3372,Z4155⟩,⟨Z1271,Z2380,Z3757,Z1271⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1563 96),Z2783,Z3961⟩,⟨(R u71 Z729 71),Z1837,(R u125 (R u121 Z3137 121) 125),Z4067⟩,⟨(R Z1025 u5 5),(R u44 Z2121 44),Z3425,(R Z1025 u5 5)⟩,⟨(R Z1347 u59 59),Z2425,Z3806,(R Z1347 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1371 u89 89) u123 123),(R u112 Z2469 112),Z3827⟩,⟨(R u1 Z373 1),(R u96 Z1570 96),(R Z2800 u114 114),Z3972⟩,⟨(R u1 Z806 1),(R Z1851 u108 108),(R u125 (R u121 Z3148 121) 125),Z4074⟩,⟨(R u6 Z1071 6),(R (R Z2165 u105 105) u108 108),Z3501,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u76 Z1409 76),Z2594,Z3868⟩,⟨(R u76 Z460 76),(R u1 Z1653 1),Z2833,Z3994⟩,⟨(R Z897 u114 114),(R u70 Z1938 70),(R Z3262 u123 123),Z4108⟩,⟨(R u71 Z1142 71),(R u44 Z2225 44),Z3570,(R u71 Z1142 71)⟩⟩,⟨⟨(R u6 Z256 6),(R Z1451 u61 61),Z2682,Z3918⟩,⟨(R u76 Z556 76),(R Z1742 u114 114),Z2859,Z4032⟩,⟨Z931,(R u71 Z1994 71),Z3321,Z4129⟩,⟨(R u96 Z1207 96),Z2334,Z3656,(R u96 Z1207 96)⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1523 96),(R Z2725 u61 61),Z3947⟩,⟨(R u6 Z651 6),Z1786,Z2910,Z4053⟩,⟨Z986,Z2060,Z3380,(R Z4160 u62 62)⟩,⟨(R Z1295 u58 58),Z2401,Z3780,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1375,(R u112 (R Z2485 u80 80) 112),Z3833⟩,⟨(R u1 Z385 1),(R u96 Z1617 96),Z2806,(R Z3976 u62 62)⟩,⟨Z847,(R Z1874 u5 5),(R u125 Z3187 125),Z4079⟩,⟨(R u70 Z1097 70),Z2170,Z3510,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1414 96),(R (R Z2619 u52 52) u59 59),Z3882⟩,⟨Z474,(R (R Z1687 u105 105) u113 113),Z2840,Z3998⟩,⟨Z905,(R u70 Z1949 70),(R u112 Z3302 112),Z4112⟩,⟨(R u71 Z1152 71),Z2276,Z3579,(R u71 Z1152 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1481,Z2693,Z3929⟩,⟨(R (R (R u76 Z578 76) u80 80) u108 108),Z1746,Z2888,Z4037⟩,⟨Z942,(R u71 Z2004 71),Z3333,Z4135⟩,⟨(R u57 Z1225 57),(R u112 Z2358 112),Z3716,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z310 71),Z1549,(R u50 Z2759 50),Z3951⟩,⟨(R u70 Z677 70),Z1799,(R u57 Z2928 57),Z4059⟩,⟨Z1001,(R u57 Z2074 57),Z3386,Z4164⟩,⟨(R (R Z1320 u89 89) u122 122),(R u112 Z2411 112),Z3787,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1390,(R u57 (R u50 Z2493 50) 57),Z3841⟩,⟨Z421,(R u96 Z1628 96),Z2814,Z3983⟩,⟨(R u50 Z860 50),Z1905,Z3211,Z4085⟩,⟨(R u70 Z1103 70),Z2181,Z3524,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1419 96),(R (R Z2642 u113 113) u123 123),Z3906⟩,⟨(R u76 Z504 76),(R u50 Z1705 50),Z2849,Z4007⟩,⟨Z916,(R u7 Z1973 7),(R u112 Z3307 112),Z4118⟩,⟨Z1163,(R Z2299 u61 61),Z3602,Z1163⟩⟩,⟨⟨(R u70 Z278 70),(R u96 Z1508 96),(R Z2697 u114 114),Z3933⟩,⟨Z599,Z1768,Z2897,Z4044⟩,⟨Z951,Z2038,Z3351,Z4139⟩,⟨(R u57 Z1234 57),(R u112 Z2369 112),Z3737,(R u57 Z1234 57)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1555 u32 32),(R Z2777 u62 62),Z3958⟩,⟨(R u7 Z704 7),Z1826,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4063⟩,⟨Z1013,(R u57 Z2083 57),Z3415,Z1013⟩,⟨(R Z1344 u59 59),(R u112 Z2415 112),Z3801,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1405,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3860⟩,⟨(R u76 Z450 76),(R u96 (R Z1638 u80 80) 96),Z2821,Z3987⟩,⟨Z876,(R u6 Z1923 6),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4089⟩,⟨(R u7 Z1126 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3563,(R u7 Z1126 7)⟩⟩,⟨⟨(R Z163 u12 12),Z1439,Z2678,Z3910⟩,⟨Z513,Z1720,Z2855,(R Z4011 u62 62)⟩,⟨Z925,(R u7 Z1978 7),Z3317,Z4122⟩,⟨(R u96 Z1194 96),(R u125 Z2305 125),Z3613,(R u96 Z1194 96)⟩⟩,⟨⟨(R u7 Z286 7),(R u96 Z1518 96),Z2712,Z3938⟩,⟨(R Z628 u69 69),Z1777,Z2904,Z4048⟩,⟨(R Z975 u52 52),(R u112 Z2048 112),Z3373,(R Z4156 u62 62)⟩,⟨(R Z1291 u58 58),Z2382,Z3763,(R Z1291 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1565 96),Z2787,Z3967⟩,⟨(R u71 Z730 71),Z1841,(R u125 (R u121 Z3138 121) 125),Z4068⟩,⟨(R Z1027 u5 5),Z2126,Z3441,(R Z1027 u5 5)⟩,⟨(R Z1348 u59 59),Z2427,Z3817,(R Z1348 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1372 u89 89) u123 123),(R u112 (R Z2482 u108 108) 112),Z3828⟩,⟨(R u1 Z377 1),Z1578,(R Z2801 u114 114),Z3973⟩,⟨(R u65 Z821 65),Z1860,(R u125 (R u121 Z3149 121) 125),(R Z4075 u62 62)⟩,⟨(R u6 Z1077 6),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3505,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u76 Z1411 76),(R (R Z2615 u52 52) u59 59),Z3875⟩,⟨(R u76 Z463 76),(R u1 Z1655 1),Z2837,Z3995⟩,⟨Z898,(R u70 Z1944 70),(R u112 Z3298 112),Z4109⟩,⟨(R u71 Z1144 71),(R u44 Z2226 44),Z3572,(R u71 Z1144 71)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1453 u61 61),Z2683,Z3920⟩,⟨(R (R (R u76 Z575 76) u80 80) u108 108),(R Z1743 u114 114),(R (R Z2880 u52 52) u64 64),Z4033⟩,⟨Z933,(R u71 Z2000 71),Z3327,(R Z4130 u62 62)⟩,⟨Z1212,Z2336,Z3663,Z1212⟩⟩,⟨⟨(R u71 Z303 71),Z1532,(R Z2726 u61 61),Z3948⟩,⟨(R u6 Z653 6),Z1789,Z2911,Z4054⟩,⟨Z990,(R u57 Z2067 57),Z3382,Z4161⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2404 u48 48),Z3783,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1377,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3835⟩,⟨(R u65 Z396 65),(R u96 Z1618 96),Z2807,Z3977⟩,⟨(R u50 Z854 50),Z1884,(R u125 Z3192 125),Z4080⟩,⟨(R u70 Z1099 70),(R u44 Z2171 44),Z3512,(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u76 Z1415 76),Z2627,Z3883⟩,⟨(R Z496 u12 12),Z1693,Z2841,Z4003⟩,⟨Z907,(R u70 Z1950 70),(R u112 Z3304 112),Z4113⟩,⟨(R u71 Z1153 71),Z2287,Z3591,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z271 70),Z1486,(R Z2694 u114 114),Z3930⟩,⟨(R (R (R u76 Z579 76) u80 80) u108 108),Z1754,Z2889,Z4038⟩,⟨Z945,Z2005,Z3335,Z4136⟩,⟨(R u57 Z1226 57),(R u112 Z2366 112),Z3722,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1550,(R u50 Z2760 50),Z3955⟩,⟨(R u70 Z679 70),(R u44 Z1810 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4060⟩,⟨Z1002,(R u57 Z2076 57),Z3388,(R Z4165 u62 62)⟩,⟨(R Z1321 u122 122),(R u112 Z2412 112),Z3789,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1402 96),(R u57 (R u50 Z2496 50) 57),Z3854⟩,⟨Z431,(R u96 (R Z1634 u80 80) 96),Z2815,Z3984⟩,⟨(R u50 Z863 50),(R u6 Z1912 6),Z3231,Z4086⟩,⟨Z1105,(R Z2196 u59 59),Z3546,Z1105⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 (R u76 Z1420 76) 96),(R (R Z2644 u113 113) u123 123),Z3907⟩,⟨(R u76 Z506 76),(R u50 Z1707 50),Z2850,Z4008⟩,⟨Z919,(R u7 Z1974 7),(R u96 Z3308 96),Z4119⟩,⟨Z1170,(R Z2300 u61 61),Z3603,Z1170⟩⟩,⟨⟨(R u70 Z279 70),(R u96 Z1509 96),(R Z2699 u114 114),Z3934⟩,⟨(R Z601 u5 5),Z1773,Z2899,Z4045⟩,⟨Z953,(R u112 Z2039 112),Z3352,Z4153⟩,⟨(R u57 Z1235 57),(R u112 Z2371 112),Z3746,(R u57 Z1235 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1561 96),Z2781,Z3959⟩,⟨(R u7 Z706 7),Z1828,(R u125 (R u121 Z3132 121) 125),Z4065⟩,⟨Z1019,Z2117,Z3417,Z1019⟩,⟨(R Z1345 u59 59),(R u112 Z2416 112),Z3803,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z1406 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3861⟩,⟨(R u76 Z451 76),(R u96 (R Z1639 u80 80) 96),Z2823,Z3991⟩,⟨Z882,(R u6 Z1924 6),(R (R Z3237 u59 59) u61 61),Z4102⟩,⟨(R u7 Z1127 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3564,(R u7 Z1127 7)⟩⟩,⟨⟨(R u76 Z187 76),Z1440,Z2679,Z3912⟩,⟨Z516,Z1721,Z2856,(R Z4012 u62 62)⟩,⟨Z926,(R u71 Z1988 71),Z3318,Z4123⟩,⟨(R u96 Z1198 96),(R u125 Z2318 125),Z3620,(R u96 Z1198 96)⟩⟩,⟨⟨(R u7 Z287 7),(R u96 Z1519 96),Z2713,Z3942⟩,⟨(R u6 Z638 6),Z1778,Z2906,Z4049⟩,⟨(R Z976 u52 52),Z2049,Z3375,Z4157⟩,⟨(R Z1292 u58 58),Z2394,Z3775,(R Z1292 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1566 96),Z2788,Z3969⟩,⟨(R u71 Z732 71),(R Z1847 u108 108),(R u125 (R u121 Z3142 121) 125),Z4071⟩,⟨(R Z1054 u69 69),(R u44 Z2132 44),Z3443,(R Z1054 u69 69)⟩,⟨Z1356,Z2434,Z3823,Z1356⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
