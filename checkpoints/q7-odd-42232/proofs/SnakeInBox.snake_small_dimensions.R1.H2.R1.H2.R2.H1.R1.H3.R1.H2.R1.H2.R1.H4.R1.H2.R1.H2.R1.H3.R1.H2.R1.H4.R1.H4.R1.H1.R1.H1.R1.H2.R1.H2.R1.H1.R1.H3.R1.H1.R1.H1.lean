import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14630469639) (lf 286739) (lf 286739)) (lf 7315267629) (lf 110514274869385) (lf 110621361578709332567638062)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 1387141674337476628) (lf 8855446076609906966672) (lf 745531)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 123709890977997) (lf 3326247)) (node (lf 99517413531813) (lf 140200686117039) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 1351813) (lf 12080021521) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 129207314800843) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835849238) (lf 14899929286) (lf 141304358969569)) (node (node (lf 12684894365) (lf 126458199326806) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 123710025195727) (lf 3473719)) (node (lf 100617059377319) (lf 11806208974138999439392) (lf 1117024664621465800) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 15033573472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 8707854109071898132676) (lf 132507192074417)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 6510256201) (lf 3195139)) (node (node (lf 106113677893785) (lf 136354475212896) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 12986944728738600452128) (lf 3227975)) (node (lf 97318121824421) (lf 9445602263833815416992) (lf 1071986469458690250) (lf 12885991488))) (node (node (node (lf 1695879) (lf 116558433779736) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 8781650092566125297862) (lf 25233924152)) (node (node (lf 84122774184073) (lf 109964048269376) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974313) (lf 122060556427466) (lf 3326221)) (node (lf 15235080355) (lf 1564735) (lf 15772442787) (lf 3359079)) (node (lf 96218878664867) (lf 56630687883331) (lf 132507057873101) (lf 1187847)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 114912455598217) (lf 132507192090831)) (node (node (lf 12013756563) (lf 128654135607336) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 5704818709) (lf 1720444884026638398)) (node (node (lf 119857237680274) (lf 139651399532616) (lf 119857237680274) (lf 119857237680274)) (lf 9150449853405433594024) (lf 123709890928845) (lf 3457321)) (node (lf 810742502202318980) (lf 140200551833775) (lf 1071984270166769830) (lf 3473785))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 11879702695) (lf 6241755205) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 105015642841239) (lf 122060220711062) (lf 141304358772929)) (node (node (lf 14832607389) (lf 14362312790) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 140202833862863) (lf 3277119)) (node (lf 127005338427555) (lf 106115691389089) (lf 1117024664621220008) (lf 1105925))) (node (node (node (lf 1679505) (lf 16107315312) (lf 1679505) (lf 1679505)) (lf 91880723694654925561987088) (lf 7449731143) (lf 141303419314385)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 5704851481) (lf 3416479)) (node (node (lf 864779649611399312) (lf 131956831289446) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115557187765) (lf 123710025113761) (lf 3244369)) (node (lf 128104447402121) (lf 5167947843) (lf 1071985919098699946) (lf 14630469637))) (node (node (node (lf 139273) (lf 126454038577176) (lf 139273) (lf 139273)) (lf 12550840499) (lf 62128917192777) (lf 17181909176)) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719513) (lf 122060489179290) (lf 3260687)) (node (lf 1351717) (lf 69823350956091) (lf 23891640356) (lf 3506535)) (node (lf 129204227498147) (lf 127007486189767) (lf 130307833036972) (lf 10201653272)))) (node (node (node (node (lf 89070240841860) (lf 16644104312) (lf 89070240841860) (lf 89070240841860)) (lf 12685025453) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 46732801122323) (lf 139649252048936) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 14765695172) (lf 140203773386943)) (node (node (lf 6241394717) (lf 126458065109076) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 1008927827197264028) (lf 3375413)) (node (lf 56628540153895) (lf 1144019321196298414) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 1368199) (lf 13422362641) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 13758980293) (lf 62129856946225)) (node (node (lf 7822122132367603810436) (lf 105565330604086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 8120885333) (lf 141303419248833)) (node (node (lf 4228112407) (lf 128657491050586) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 140202699579599) (lf 3440961)) (node (lf 8486285992611741450374) (lf 141300197728441) (lf 131407546245323) (lf 1089553))) (node (node (node (lf 1679517) (lf 17046683665) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 963870385950048390) (lf 119859250413626) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339638497305) (lf 8120967193) (lf 3383707)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 1153045214564942032) (lf 3318163)) (node (lf 101716705222793) (lf 5704884293) (lf 8389501035) (lf 15704342533))) (node (node (node (lf 1187977) (lf 10201563160) (lf 1187977) (lf 1187977)) (lf 12282388643) (lf 132505178595529) (lf 1024107)) (node (node (lf 720660063086346376) (lf 136352327729216) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614297241) (lf 68725718605909) (lf 3522835)) (node (lf 29140078370853) (lf 69823350956063) (lf 196819964190790) (lf 3285391)) (node (lf 129205167055019) (lf 1035941177416278150) (lf 69826572574827) (lf 12482723847)))) (node (node (node (node (lf 303109) (lf 17046757502) (lf 303109) (lf 303109)) (lf 15906349229) (lf 1663051) (lf 131407411994831)) (node (node (lf 83418980732527781374738436) (lf 109963242962996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 120960574849172) (lf 1153061708313116862)) (node (node (lf 10537361557) (lf 14228095060) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 53332690034767) (lf 3522869)) (node (lf 88859811084653856798556166) (lf 96716463925156082222497824) (lf 136905372803273) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 14362484822) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 14832771277) (lf 1657386792661942320)) (node (node (lf 30238650343447) (lf 119858981978166) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813353) (lf 6510272537) (lf 1157564758318907584)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 1843297) (lf 3391811)) (node (lf 10920724719606218145828) (lf 9445602264933595545776) (lf 131407411962059) (lf 12080685108))) (node (node (node (lf 9961593105864873607174) (lf 100065759117336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 16040714443) (lf 9445818463007429755056)) (node (node (lf 2214797333) (lf 131953878499386) (lf 2214797333) (lf 2214797333)) (lf 66524816023593) (lf 122610379350219) (lf 3178765)) (node (node (lf 12013838499) (lf 139654083887216) (lf 12013838499) (lf 12013838499)) (lf 864795044787683484) (lf 1153045214564843680) (lf 3391845)) (node (lf 8560081976655523119240) (lf 116561655931012) (lf 68727060930605) (lf 1015813))) (node (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 132506252353741) (lf 1040475)) (node (node (lf 828750302635262088) (lf 117661166649416) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973658265) (lf 68725718556749) (lf 3195173)) (node (lf 88253503491431971867082756) (lf 106115691405487) (lf 131407277777123) (lf 3441009)) (node (lf 1053944579064422562) (lf 40136939708425) (lf 62129856897071) (lf 13422878792))))) (node (node (node (node (node (lf 548899) (lf 14630838362) (lf 548899) (lf 548899)) (lf 4094009381) (lf 128107132035271) (lf 110621361574202983892762670)) (node (node (lf 12013707411) (lf 119858042454056) (lf 12013707411) (lf 12013707411)) (lf 1387139475112755220) (lf 8855446076609906933904) (lf 8389500989)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 123709890977949) (lf 3375401)) (node (lf 774711505958748292) (lf 105015911309487) (lf 1071984270166999238) (lf 3408249))) (node (node (node (lf 1613957) (lf 12080783412) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 119860593524939) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091763) (lf 122060220711062) (lf 141304358969537)) (node (node (lf 14832378013) (lf 128657222615126) (lf 14832378013) (lf 14832378013)) (lf 102816351084699) (lf 140202833862875) (lf 3522871)) (node (lf 127005338443943) (lf 106115691421881) (lf 1117024664621465768) (lf 3441023))) (node (node (node (lf 9887797121271134814212) (lf 15436226662) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737416605737) (lf 1695823) (lf 141303419347177)) (node (node (lf 100615582834835) (lf 136351656640566) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 8120967253) (lf 3219847)) (node (node (lf 123705863938201) (lf 15033401440) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 123710025212113) (lf 3490127)) (node (lf 128104447402149) (lf 4765294659) (lf 1071986469458690218) (lf 13422862408))) (node (node (node (lf 1695919) (lf 117657945423896) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 1712209) (lf 141303956185273)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974297) (lf 122060556427418) (lf 3162383)) (node (lf 12013887651) (lf 35738356244535) (lf 128658297348258) (lf 3408231)) (node (lf 102816082665643) (lf 56630687948871) (lf 132507057873069) (lf 1105937)))) (node (node (node (node (lf 1204359) (lf 15704342535) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 128106595131529) (lf 132507192090799)) (node (node (lf 801725406134829203) (lf 131952670539816) (lf 801725406134829203) (lf 801725406134829203)) (lf 103916265447573) (lf 51132995510293) (lf 141304358887647)) (node (node (lf 119859250954395) (lf 117661971955796) (lf 119859250954395) (lf 119859250954395)) (lf 9150449853405433594008) (lf 123709890928797) (lf 3522857)) (node (lf 1368103) (lf 864796144299327662) (lf 1071983720075411622) (lf 3506553))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 12819243183) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 12080611380) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530086) (lf 122060220711062) (lf 141303956250849)) (node (node (lf 8117414157133615939732) (lf 139652339056726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 122610245099727) (lf 3350935)) (node (lf 127005875298467) (lf 141300197744825) (lf 1925227) (lf 1089543))) (node (node (node (lf 1286277) (lf 16644186232) (lf 1286277) (lf 1286277)) (lf 97318524526761) (lf 100949364644900102929465414) (lf 141303419314353)) (node (node (lf 819738705199775878) (lf 109963645616186) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737953542185) (lf 8120868889) (lf 3449251)) (node (node (lf 1008894837687255184) (lf 15436054630) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 106115557187757) (lf 141302345474257) (lf 3391829)) (node (lf 128104984289445) (lf 5704818755) (lf 1941613) (lf 14630821978))) (node (node (node (lf 270353) (lf 128653061865496) (lf 270353) (lf 270353)) (lf 12148170915) (lf 101553310987325458780586000) (lf 16712007864)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184567) (lf 1810525) (lf 3293455)) (node (lf 2751766563) (lf 35738356211759) (lf 23891312676) (lf 3539303)) (node (lf 129205167038635) (lf 127008023060679) (lf 131957301805228) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 1015815) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 1044945627757707400) (lf 140203907735759)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 120960574849172) (lf 140754603065566)) (node (node (lf 4093878293) (lf 128657088397396) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 995415378645057692) (lf 3391797)) (node (lf 56628003266595) (lf 1581121) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 1630343) (lf 13422960712) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 14832738507) (lf 62129856716849)) (node (node (lf 7822230220957683957892) (lf 109963377180726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 5839167513) (lf 1157564758855909600)) (node (node (lf 6375596055) (lf 131956025983066) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 1008928926708973774) (lf 3473729)) (node (lf 8486322024707362447494) (lf 141300197728417) (lf 130307900334283) (lf 1187973))) (node (node (node (lf 1679533) (lf 17046839422) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 8120770585) (lf 3178761)) (node (node (lf 2617548835) (lf 15704490090) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 1013431976714698912) (lf 3490145)) (node (lf 128105521225897) (lf 97926090784102505085681668) (lf 8389533805) (lf 15704563818))) (node (node (node (lf 1319057) (lf 139648178307096) (lf 1319057) (lf 1319057)) (lf 12282388627) (lf 132506252353743) (lf 1024091)) (node (node (lf 828750302635278484) (lf 12885917760) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288703145) (lf 68725987057749) (lf 3227925)) (node (lf 3020234789) (lf 69823216705591) (lf 196819964190758) (lf 3342703)) (node (lf 129205167022243) (lf 1035945575865442438) (lf 62129856929871) (lf 12483354682)))) (node (node (node (node (lf 565253) (lf 10200743953) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 120410416455883) (lf 131407411994799)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103861798) (lf 120960574849172) (lf 1153061708313116862)) (node (node (lf 12684861595) (lf 139652204838996) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 69825498701915) (lf 3359031)) (node (lf 96218610196643) (lf 11806208975238779568176) (lf 136905372803241) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 14630469649) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 14832738501) (lf 1657386792527724592)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 8120885321) (lf 1157561459784024256)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 6510338129) (lf 3178821)) (node (lf 10920724715757726105608) (lf 9445602264933595545760) (lf 131407411962027) (lf 12214902838))) (node (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 14966972615) (lf 1859763)) (node (node (lf 2214797321) (lf 136351925076026) (lf 2214797321) (lf 2214797321)) (lf 66524816023577) (lf 122610379350171) (lf 3195149)) (node (node (lf 15235063971) (lf 16644014200) (lf 15235063971) (lf 15235063971)) (lf 864795044787617948) (lf 1153045214430625952) (lf 3424613)) (node (lf 8560118005452542083208) (lf 116561924366468) (lf 8389501005) (lf 1089660))) (node (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 33538930286629) (lf 132506252353737) (lf 1040443)) (node (node (lf 1269787) (lf 119860189937736) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 68725718556701) (lf 3227941)) (node (lf 95119098552483) (lf 140200686117051) (lf 128108608643271) (lf 3457393)) (node (lf 1417261) (lf 5436416069) (lf 69826572574799) (lf 14227767303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 128106595147913) (lf 132507192090855)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 1744981) (lf 8389369917)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 121510733455565) (lf 3408169)) (node (lf 810740302977712260) (lf 140200551866551) (lf 1071984270166999206) (lf 3424633))) (node (node (node (lf 1105927) (lf 12214255633) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 128656686547147) (lf 9372026984762366017742)) (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 14899929238) (lf 141304358904033)) (node (node (lf 12684861589) (lf 131955757547606) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 123710025162959) (lf 3178813)) (node (lf 127005875314855) (lf 141300197744829) (lf 1080992019110232232) (lf 3473791))) (node (node (node (lf 1286289) (lf 15704342545) (lf 1286289) (lf 1286289)) (lf 62126769446957) (lf 5436465223) (lf 132507057856721)) (node (node (lf 118207768879251) (lf 12214829110) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 6510256153) (lf 3227907)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 141302345490653) (lf 3178833)) (node (lf 101716168335497) (lf 1450199766641705027) (lf 1071986469458493610) (lf 14228168788))) (node (node (node (lf 113261375783046) (lf 119856968712216) (lf 113261375783046) (lf 113261375783046)) (lf 8855301943827497287824) (lf 62128917192783) (lf 17181909224)) (node (node (lf 88520954929289) (lf 117660629778496) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297269) (lf 999920078253801626) (lf 3211535)) (node (lf 15235113123) (lf 35738356244527) (lf 7315431461) (lf 3424615)) (node (lf 129204361732267) (lf 98530627489893313900199942) (lf 131957302051020) (lf 1187975)))) (node (node (node (node (lf 1335431) (lf 15704580202) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 1044949476249747652) (lf 140203907735783)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 1531274456545656852) (lf 141304358887615)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 1008927827197329612) (lf 3178801)) (node (lf 56627600613411) (lf 1144019871287689390) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 1122439) (lf 12885426193) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 7315628109) (lf 9372026984762097385646)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530070) (lf 6510272597) (lf 141303956250817)) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 140202699612375) (lf 3375425)) (node (lf 127005875364007) (lf 106115691323553) (lf 7449976939) (lf 1106053))) (node (node (node (lf 1417349) (lf 1015825) (lf 1417349) (lf 1417349)) (lf 106114751783085) (lf 14027448523) (lf 132506789224625)) (node (node (lf 963853893275631750) (lf 116560715481146) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737953542169) (lf 8120967241) (lf 3482023)) (node (node (lf 1008911880453062800) (lf 139653412798566) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115557187741) (lf 141302345474209) (lf 3195229)) (node (lf 128105521160357) (lf 5167980613) (lf 7584194667) (lf 15033475168))) (node (node (node (lf 401425) (lf 131951596797976) (lf 401425) (lf 401425)) (lf 12148170899) (lf 114912858317001) (lf 140754200363192)) (node (node (lf 101715094446217) (lf 128655746220096) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 53332555817045) (lf 3326223)) (node (lf 3020202019) (lf 35738356211743) (lf 195720318058532) (lf 3178861)) (node (lf 102816082649251) (lf 127008023109831) (lf 1957999) (lf 12080701492)))) (node (node (node (node (lf 73733) (lf 1106044) (lf 73733) (lf 73733)) (lf 12684992677) (lf 1044949476249747592) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 14765695124) (lf 140754603065534)) (node (node (lf 6241361941) (lf 131955623329876) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 1008927826794610844) (lf 3424565)) (node (lf 56628540137507) (lf 35738356260913) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 1122313) (lf 14227767313) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 15906480331) (lf 1657386792662171728)) (node (node (lf 7822230220957885309060) (lf 116560447045686) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 6510272585) (lf 1157564758855909568)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 1144037465621479630) (lf 3522881)) (node (lf 8486322024707295297670) (lf 141300197630113) (lf 130307900334251) (lf 10201636888))) (node (node (node (lf 918828892453732484) (lf 92369177608216) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607919) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 1677910037) (lf 126456320278586) (lf 1677910037) (lf 1677910037)) (lf 66524279119897) (lf 1794139) (lf 3211529)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 1153045214564941984) (lf 3514795)) (node (lf 6789194545579406164104) (lf 117111747322053) (lf 7584194637) (lf 16107217008))) (node (node (node (lf 1450129) (lf 98967321215016) (lf 1450129) (lf 1450129)) (lf 12550824099) (lf 123709085556937) (lf 1024059)) (node (node (lf 828746454143238280) (lf 139650862661696) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703129) (lf 68725987057741) (lf 3490073)) (node (lf 3557105701) (lf 96114251527134608856825886) (lf 1612349146650951718) (lf 3375473)) (node (lf 837765199746654370) (lf 1646665) (lf 69826572574823) (lf 12886007872)))) (node (node (node (node (lf 1122437) (lf 10201735192) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861782) (lf 1761367) (lf 140203706269886)) (node (node (lf 14832345243) (lf 119861129461846) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 69825498701911) (lf 3408183)) (node (lf 100616656707747) (lf 11806208975238779568160) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 14630920282) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 15906480325) (lf 141303419363561)) (node (node (lf 30238650327059) (lf 126456051843126) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 5839069209) (lf 3162371)) (node (node (lf 53330676293661) (lf 128657893703776) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 6510321745) (lf 3195205)) (node (lf 10920724719606218145800) (lf 9445602264933595480224) (lf 131407411765419) (lf 12482723845))) (node (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (lf 132504104607913) (lf 16040714439) (lf 1851570)) (node (node (lf 84626873552489231146975240) (lf 12483264570) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279021593) (lf 121510733373595) (lf 3244301)) (node (node (lf 11476983971) (lf 139654620758136) (lf 11476983971) (lf 11476983971)) (lf 851282596235411612) (lf 15772475619) (lf 3457381)) (node (lf 8560118009301034123400) (lf 1630279) (lf 8389500973) (lf 17046683653))) (node (node (node (lf 1234000593027235859) (lf 109962437656616) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 33538661720085) (lf 8265082710607389065360) (lf 876635)) (node (node (lf 50029859659795) (lf 123158724870216) (lf 50029859659795) (lf 50029859659795)) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3162407)) (node (lf 99517145063587) (lf 106115691372719) (lf 128108608643239) (lf 3482023)) (node (lf 3288703013) (lf 114912455614661) (lf 69826438324327) (lf 14228185172))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 128107132035269) (lf 140203907735787)) (node (node (lf 12013723795) (lf 126455112319016) (lf 12013723795) (lf 12013723795)) (lf 11363464596172608667668) (lf 6241820741) (lf 1711436585126035516)) (node (node (lf 102265051635858) (lf 13422788680) (lf 102265051635858) (lf 102265051635858)) (lf 7084382990303170461848) (lf 121510733455517) (lf 3424553)) (node (lf 810742502000967812) (lf 140200551866543) (lf 1044962122311188646) (lf 3449251))) (node (node (node (lf 73735) (lf 12215001142) (lf 73735) (lf 73735)) (lf 11879702699) (lf 5436448837) (lf 9372026984762366017710)) (node (node (lf 99516339658901) (lf 131953475846196) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 14430027926) (lf 141304358904001)) (node (node (lf 14832345237) (lf 136353804124246) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 140202833862871) (lf 3277117)) (node (lf 100617059360931) (lf 106115691389105) (lf 1117020816129196200) (lf 3539327))) (node (node (node (lf 1417361) (lf 15704662122) (lf 1417361) (lf 1417361)) (lf 62126769446953) (lf 7449747535) (lf 141303419347121)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 8120868937) (lf 3350935)) (node (node (lf 123708011454617) (lf 128658296356966) (lf 123708011454617) (lf 123708011454617)) (lf 95509714830349899919622172) (lf 141302345490641) (lf 3211601)) (node (lf 128105521160359) (lf 1613893) (lf 1062978719843958954) (lf 14362386518))) (node (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 62128917192781) (lf 140754200363192)) (node (node (lf 101715631349911) (lf 119859653066816) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 120960977551514) (lf 3244303)) (node (lf 8338730055520019054755) (lf 35738356244511) (lf 23891640388) (lf 3457383)) (node (lf 102815948431523) (lf 118211393167559) (lf 131957302050988) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 936859236700815496) (lf 132507192058063)) (node (node (lf 29138736029715) (lf 11275305000) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 121510330671253) (lf 141304358756543)) (node (node (lf 4093911069) (lf 123159530176596) (lf 4093911069) (lf 4093911069)) (lf 9150449853405299277976) (lf 1008927827197329564) (lf 3211569)) (node (lf 56628003282983) (lf 1144019871287656622) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 1237127) (lf 12886089792) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 14027432139) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 102266795671606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828762948696850582) (lf 5839167561) (lf 141303956119745)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 140202699612367) (lf 3408193)) (node (lf 6715398561535624495238) (lf 141300197744801) (lf 131407546245347) (lf 1187845))) (node (node (node (lf 1417373) (lf 1187964) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 14027448519) (lf 9445818464107210014928)) (node (node (lf 963870386017198214) (lf 117660227125306) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023605) (lf 6510157849) (lf 3547567)) (node (node (lf 1008911880453030032) (lf 131957099724906) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 103916399665325) (lf 141302345375905) (lf 3277149)) (node (lf 128104447385737) (lf 5704851525) (lf 68727060930667) (lf 15436128358))) (node (node (node (lf 663569) (lf 136349643374616) (lf 663569) (lf 663569)) (lf 12550856883) (lf 123709085573321) (lf 1040509)) (node (node (lf 101715631349897) (lf 131954281152576) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 68725987057755) (lf 3358995)) (node (lf 3557072931) (lf 69823350956087) (lf 1892455) (lf 3342701)) (node (lf 129204361715875) (lf 963883583378350214) (lf 62129856929895) (lf 12214919222)))) (node (node (node (node (lf 172037) (lf 17046683655) (lf 172037) (lf 172037)) (lf 15906218149) (lf 1044949476249731208) (lf 140203773485287)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 14295793812) (lf 140754602934462)) (node (node (lf 10805813403) (lf 136353669906516) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 1826911) (lf 3473717)) (node (lf 56628540203047) (lf 35738222010417) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 14228267092) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14027432133) (lf 1657386792662171696)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 8120967255) (lf 1157564758855778496)) (node (node (lf 35736342749209) (lf 14630748250) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 1144037465621446862) (lf 3547567)) (node (lf 1384489) (lf 7121298999747529801888) (lf 130307900137643) (lf 11275378728))) (node (node (node (lf 647215) (lf 98966247473176) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 2214797335) (lf 128655343566906) (lf 2214797335) (lf 2214797335)) (lf 35737953443865) (lf 6241869899) (lf 3227913)) (node (node (lf 11476967587) (lf 16107143280) (lf 11476967587) (lf 11476967587)) (lf 864795044787683500) (lf 9445746397716005126304) (lf 3375461)) (node (lf 8560118009301034123428) (lf 112163609419908) (lf 7584194605) (lf 16644087928))) (node (node (node (lf 1712273) (lf 100066832859176) (lf 1712273) (lf 1712273)) (lf 12550824083) (lf 132505178579145) (lf 1040491)) (node (node (lf 828750302635278472) (lf 116561655005256) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184565) (lf 68725987057693) (lf 3178789)) (node (lf 3557138469) (lf 106115691405495) (lf 196819494158374) (lf 3408241)) (node (lf 1053937981860438178) (lf 44535120453701) (lf 62129856897103) (lf 13422362631)))) (node (node (node (node (lf 1220741) (lf 11275477032) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 129207314784459) (lf 140203773485231)) (node (node (lf 117108257235091) (lf 119858847760436) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 122609976533143) (lf 141304358969585)) (node (node (lf 10805813397) (lf 123159664394326) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 123710025195735) (lf 3424567)) (node (lf 127004935774371) (lf 11806208975238511067168) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 15033171985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622121) (lf 15906611405) (lf 132507192074449)) (node (node (lf 47832446984211) (lf 128655075131446) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558569) (lf 8120885273) (lf 3187075)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 53332555735073) (lf 3342661)) (node (lf 10920724719606218129416) (lf 9445602264933327044768) (lf 129207851638955) (lf 12483338298))) (node (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 16040845519) (lf 2039929)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719541) (lf 122610245001371) (lf 3260685)) (node (node (lf 12013854883) (lf 17046683772) (lf 12013854883) (lf 12013854883)) (lf 864795044384964764) (lf 15504007331) (lf 3539301)) (node (lf 8560118009301034107016) (lf 56630687899719) (lf 110016824881924623630434348) (lf 17046741118))) (node (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476644) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 123709890978005) (lf 3309863)) (node (lf 99517413499043) (lf 140200686117047) (lf 131407277777095) (lf 3252619)) (node (lf 4094042157) (lf 128106595147973) (lf 69826438291535) (lf 14362402902))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245c49384ad1281 0x130c258891e92c3 0x242c25b890e92c7 0x25864b0896392c6) (w 0x259615e82c3112d 0x259445882cf1125 0x12dc25d88fc92cf 0x247c26688f892d3)) (q (w 0xb3c458496992d2 0x25b6055829292d7 0x125a4b7c0ab092d 0x31c2534971814a) (w 0x25d61ee857692e7 0x1624bbc6cb0f31 0x1e4437249798dca 0x25ee00280590d82))) (q (q (w 0x25824bec195032e 0xfac250497f8a62 0x9a41a483269303 0x261629784e09307) (w 0x1d842b849878842 0x262e3d0871a9313 0x263e14d898d8f02 0x10c35e878f0db1)) (q (w 0x424c9c0051323 0x1af400249958ac2 0x265e2f785728d7b 0x10c361c6c30db5) (w 0x192372c6e50db7 0x25144ccc61f0c3a 0x267633789429337 0x24b44cfc6731285)))) (q (q (q (w 0x268e4ce89449343 0x201c11c80650c3a 0x8d40b349a59082 0x108402a8065042e) (w 0x10d400889a10206 0xc944d285c30b92 0x1f3440389951082 0x250c337899a934b)) (q (w 0x269413a80109337 0x125a4d2c7cd100e 0x4144d049a7878e 0x10d402a49a5934a) (w 0x26a62e185c90432 0x268408289951336 0x201c3e689a50236 0x9dc008499b9082))) (q (q (w 0xe1c19689a584ea 0x19cc496842100ca 0x17244cd87cd1286 0x21044ce89451332) (w 0x10844d049ab900e 0x26744a2838700ca 0x196c1968841100e 0x13a24d6c99b1356)) (q (w 0x250c339892d0a5e 0x2104403838700ca 0x266c4d5865b065a 0x26424cdc9a3135a) (w 0x26224c8c00502ee 0x167c33249898da2 0x26b61ea89609357 0x1a524d7c55d0cb9))))) (q (q (q (q (w 0x1c4c14049b18b76 0x14bc03249b38d92 0x210440389a3136b 0x26de4cd81f11342) (w 0x26822dac5b50cb9 0x17024d0c9b709d2 0x15427089b7887e 0x40c4da8999132a)) (q (w 0x250c339892d020a 0x7ac42088070f9a 0x268c4d0899b03e2 0x26d60c8829a9343) (w 0x1d724dcc0bb0539 0x1e242b3875d8d9a 0x26f625788fc9377 0x1924dfc10509c5))) (q (q (w 0x201c339892d0842 0x26844cd81f11082 0x1df43b3499b9286 0x25f24e0c7211343) (w 0x1e0a4e1c0c1017e 0x271e3ac89c58f2e 0x15aa4e4c55f0cb9 0xc6427149cb878e)) (q (w 0x1d843d08702939b 0x15cc4e8c1b9139f 0xadc123819102ea 0x275621a84e693a7) (w 0x250a4ebc5ef1275 0x266c4ecc93d0ce2 0x276e0f980109337 0x1a4a4eec55f0021)))) (q (q (q (w 0x8e403249df8d3e 0x278e0f985c893c3 0x2796311845d00c9 0x1524f0c45d13c1) (w 0x1a8433449e786a6 0x27ae1e7856a93d3 0x1c444f6c7a10ec1 0x64414189ef8aee)) (q (w 0xcdc13f49f18572 0x27d61f584a693e7 0x27de13382e5055d 0x15624e2c9c50e25) (w 0x1d024fcc6a90a4e 0x15aa3a0c6e70efe 0xbac33449fb8eb2 0x27fe175866693fb))) (q (q (w 0x280613982710021 0x1e0c4fdc6c913f5 0x281629684aa9407 0x281e3c287870ef1) (w 0x15c4504c9ed0f01 0x1e7e3d0879e9417 0x1c5a506c43f0a21 0x28462b58a0f8eba)) (q (w 0x1d2a509c2fb0cd5 0x1c4c141474b8f2e 0x1b3c38c4a158f2e 0x285e27f84e28e33) (w 0x129250cc25d0781 0x262c3884a1b8a4e 0x287e17b8666943b 0x1e52510c6af0cc9)))))) (q (q (q (q (q (w 0xc043334a238f2e 0x289e21084e8944b 0x1b343844a298a56 0x28ae4d085728e13) (w 0x26842bb4a2d8f12 0x28c613782ac945f 0x284a519c5d30ad1 0x1e143304a358b3e)) (q (w 0x1e043304a378d96 0x1e1251dc6d11473 0x1e8439647858d96 0xf542484a3d8e36) (w 0x29061f584a8947f 0x1bd2521c5990cc9 0x262c38146f58eaa 0x1e5c3ac4a458536))) (q (q (w 0x292628f84a4948f 0x19a2525c7970e25 0x1c941a34a4d85ee 0x293e525872e8e4b) (w 0x15c2528c2e50cd1 0x16343324a5387ba 0x295e397839c94ab 0x160a52cc23500c9)) (q (w 0x18843494a5b87d6 0x1c1252fc53114bb 0xe141934a61948e 0xddc5184a6384de) (w 0x29962fa85729463 0x1c52533c5f50ae1 0x642b54a6992ee 0x1e1c3834a6b8036)))) (q (q (q (w 0x1c2e367870a8e0f 0x28e436887610aed 0x29b629684a49473 0x19aa537c1050659) (w 0x4142744a7185ca 0x29d632d85c294e7 0x1b1e02c86c70dd9 0x1bb61348349051d)) (q (w 0xa5250cc2f31431 0xf7c2b84a77891e 0x1ba43b8872894f3 0x1ca64f687568dd3) (w 0xa1a53dc2150525 0x1e5c3824a7d941e 0x2a0630389de94ff 0x19aa541c2fd0cd1))) (q (q (w 0x1e0c3304a85856a 0x26ba544c6c9150f 0x2a243894a8b84d2 0x2a3630785829513) (w 0xaba547c3e70951 0x66c0ed4a91833a 0x2a563c486609527 0x160a54bca7f0e25)) (q (w 0x51c07b4a9987d2 0xdfc34b4a9b85fe 0x184c2388656953b 0xe0430a869a953f) (w 0x1dc2f486588d37 0xf6a550c0470092 0xfb45464aa38876 0x2a9617382aa951b))))) (q (q (q (q (w 0x1844553c1a90b09 0x2aae0d281dc9553 0xd5a556c0870195 0xf6a1abc359009e) (w 0x283c2b443598862 0x2ac604a8280955f 0xefa559c671108d 0x1af255ac82706fe)) (q (w 0x138441e46bd8d7e 0x2ade1e785668d7f 0x213a55cc37b0779 0x2af64238abb8ce2) (w 0x1afe28b851b0d7d 0x10a55fc17513d5 0x173455b46d98db2 0x2b0e198827e9583))) (q (q (w 0xa02562c3310739 0x2ad44174ac78126 0x1d403982cf057a 0x4e41b6839e956b) (w 0x18d44c487749593 0x2b361ef84691597 0x4f4372c6e500b1 0x1b063c886c0959f)) (q (w 0xa3a568c5cd0acd 0x9b40084ad3865e 0x263414e4ad584d6 0x2b5e0c88576931b) (w 0x2ec56cc3630539 0xf361e6856695b7 0x18d256ec4690c75 0x99c1474adf88d2)))) (q (q (q (w 0x25dc3ad4ae185ca 0x1b2c3ad856892ef 0x1b3e367873495c7 0x13a239ac5630cb9) (w 0x1d642b44ae5884a 0x210a573c7830d92 0x19542c685ed14f2 0x17a403b80751542)) (q (w 0x199a574c049008e 0x17b43494aeb85f6 0x2bbe2f6857095db 0x20ca578c15b0cb9) (w 0x18da574c59915d2 0x12c44254af3848e 0x2bde256884095eb 0x20e257cc1750505))) (q (q (w 0x103a57bc83715ee 0x91c0de4afb87ba 0x164c1f9840e95fb 0x1ecc1ed84af1066) (w 0x1c402e87e50092 0x199441b883900ee 0x213a57bcaf70a8a 0x19bc4294aff8cde)) (q (w 0x20e457b8af49603 0x19d44274af5906e 0x2072581c82b15ef 0x1c415a82db01ee) (w 0x1ecc4ee4b0580e6 0x64440f49dd8fca 0x2c260078562960f 0x144a585c1950ae5))))))) (q (q (q (q (q (q (w 0x12402285150a3e 0x31c07b4af595ea 0x1232587c81d161b 0xb545874b11811a) (w 0x2c4e0398071056a 0x27aa244c4890ad5 0x27ae0ba827f141e 0x1c7a58ac7870ec9)) (q (w 0x6442b9471f8f0e 0x2c662cf881f162f 0x2c6e1f585930829 0x16258ec07700e2) (w 0x172c2b347418e82 0x2c86261884a963f 0x11402485270a21 0x1c8414d4b238a5a))) (q (q (w 0x15a2366c7670d9a 0x2c2432e4b2582ea 0xc24055830c964f 0xb6c58788269653) (w 0x1cc03882b50586 0x2cae0528294961f 0x20ca596c5ed0d29 0x2344d34b2f899e)) (q (w 0x278e2b089e2934f 0x168a598c5ef0ae1 0x5d413f4b3387d6 0x2cde57f8852966b) (w 0x28dc3cc4b239646 0x2ce605580f8946f 0xaf41648823103a 0x2cee0398071056a)))) (q (q (q (w 0x2cf61b0832f076d 0x1dd259fc269064d 0x1c6413f4b418f42 0x32a5a1c1750f3a) (w 0x2d163f280e300fe 0x1a545a3c6071565 0x21025a4c84f06fe 0x2d362918b4b896e)) (q (w 0x19525a7c673107a 0x19c42e588470c0e 0x1dc03a868716a3 0x210c0c8829e96a7) (w 0x207c40e860d0176 0x1c6c18083030d2a 0x1e4c5a786d11096 0xef415a832f16a6))) (q (q (w 0x213c03a8073077e 0x20aa5a4cb49104e 0x2d561bd8b4f8cea 0x207a5a4c84f1692) (w 0xb1c5abc8330b3a 0x1b325acc6610976 0x1a542bb86cd86c2 0x20cc0c882bf07be)) (q (w 0x166c2cc8843103e 0x1dc03a86570b1a 0x2a825adc84f168e 0x2d1c4274aa180ea) (w 0x136c2da832a96bb 0x20ac423883d04d2 0xcd433886731046 0x1e545a9832f067a))))) (q (q (q (q (w 0x19545ac87830d92 0x2d6c4258b5d0cae 0x20bc427807700ea 0x2c8c41c8b371692) (w 0xb645ab45b589d6 0x1a525abc6610976 0xcd44158b59870a 0x1e0c364879516a6)) (q (w 0x1dc03a865716ae 0x208a5abc84f168e 0x2d6e427833d14a2 0x15a4411816915c1) (w 0xe142e5835b164a 0x2ba430386950caa 0x1b4436587610eb6 0x2d6c5a987930f32))) (q (q (w 0x212c332859b103e 0x20bc2da882716ae 0x1d402380451692 0x2c8c41c84eb00ee) (w 0xc9a2dac84f166e 0x211c41585c10cb6 0x1a1c33886750b96 0x210425b884a8f27)) (q (w 0x20e42da85450d3e 0x20f22dacb371646 0x2ba64278ae18ce6 0x2c8c41c8b37169a) (w 0x2d3616786609693 0xefa5a9c4ff15c1 0x1d4039837f05d6 0x174c3434b578d46)))) (q (q (q (w 0x212442784eb16b7 0x2cd25aec32f0b6a 0x2d725afc6cb0e2a 0xcbc411881f1686) (w 0xef415a82f70602 0x1a8c03a8073077e 0x2d5459b8b491096 0x21025a1cb37109e)) (q (w 0x2bd425c8b5596a6 0x2c8c41c8b5d909e 0x6e453f879496c3 0x6442e981750d0e) (w 0x2d5253fc5931086 0x91c53f8833096a 0xc14411881f067a 0xad45b0881d1506))) (q (q (w 0x16d442486650cd2 0x2d244258b43105e 0x2bd45918839109e 0xbf459c45b589d6) (w 0x207a53fc07300e2 0x23407c830502ea 0x1b2c38a827f0502 0xcf415b87930f32)) (q (w 0x207453f882306be 0x14cc26c84db0972 0x1514347868b1082 0x17402380450b6a) (w 0x20e4275807300e2 0x212c4278b371646 0x2d0c4178af51692 0xc944d881f68b6b)))))) (q (q (q (q (q (w 0x151402d80470cba 0x136c0848511001e 0x20ac531826f070a 0x11c022835f15ee) (w 0x209c5a18b370092 0x16ec0fb45b58b6a 0x26c625c88408f27 0x16d453f8b5d1039)) (q (w 0x2c8c41c8b491096 0x2d1c34e45b595ea 0x213c35d85b515eb 0x26543144af78692) (w 0x16c3f287b313ba 0x16f42124b2380ba 0x2c8c08284e9065a 0x2d2634e8b438cba))) (q (q (w 0x1142888af70d3e 0x2bde2da805d0092 0x213a5aac5d30acd 0x2d0c2894b5396a6) (w 0x124022869d16a6 0x2d6a5a1c5b500ba 0x2d0a5aec6c90f2a 0x144257bcaf70d4a)) (q (w 0xd7c35386a91692 0x124023804515ee 0x1ecc4d285b500ba 0x1ecc4d24af78fca) (w 0x2dc14e4b438fca 0x414591865c9693 0x3c3c9865c9647 0xc941938b230212)))) (q (q (q (w 0x11c022869d1686 0x1e4e57b85b500b6 0xa0257bc5cd0ad1 0x1b2e365808d0e2a) (w 0x213a591c6070d39 0x1e4e2da879315ea 0x20ca57ac9a50cb9 0x4145724b61881e)) (q (w 0xb0409f8a5696c7 0x29fc3ca881d0d92 0xcac197835f0d0e 0x41427485d30b7e) (w 0x212435d8ab3132a 0x13ac3f280470f66 0x2104427882f0b6a 0x196c02280490a2a))) (q (q (w 0x2945a4808a8d93 0x13a42df832b06be 0x1143d98995020a 0x196c2da87e5008e) (w 0x2acc3c086d10e36 0xb0c02280490a2a 0xb0c330884f105e 0x16d436489df1096)) (q (w 0xdec417868d06c2 0x2bd43c98385104e 0x2bd2364c7e50f66 0xcaa368c7e50f66) (w 0x174c2df8687065e 0x211c4ca810509d2 0x13ac3f287b30ce2 0x28dc52bc65b0b6a))))) (q (q (q (q (w 0x212c42482c30da2 0x20bc36486a10d4a 0x1e4c1c2882706f6 0x1b264278ae1109e) (w 0x1d4a368cb490949 0x1b9c02c47538eaa 0xa744e1829a8dcf 0x270e136865c8f27)) (q (w 0x209a51bc77d0ef5 0x1052559cb3b1626 0x10525a4c81f0b3e 0x1c43f2805d07e6) (w 0x265432e4b6580ee 0x2da625b883896cf 0x210a5b5c3610539 0x16d42524b6d94ce))) (q (q (w 0x282e1ee8a0a96df 0x145441786a90ab1 0x1140248b3b0586 0x2dc62da807700e6) (w 0x1c6c5b9cb6b0d39 0x1e0450587a10bda 0x19bc4298b710cc2 0x2dc42785b50942)) (q (w 0x2dca505c82716de 0x2dc4138b010c2e 0x20da5b8c671108e 0x2dc45b9cb3b098e) (w 0x209c3c087a10e36 0x2dc625083eb1066 0x20cc5b88b730cc1 0x282c42184a107d6)))) (q (q (q (w 0x213c2da882716de 0x44138865c9417 0x3243d987e513ba 0x277650585b5094a) (w 0x1242f58aef0b85 0x20ac4ca89db008e 0x1d9c3388675108e 0x2c4c33087890efa)) (q (w 0x213c31787b30fca 0x129425083dd0192 0x19c45b388468ecf 0x99c3d987e5132b) (w 0x277442187671046 0x213c50584a50192 0x174c55b47678b6a 0x1e0c3cb875913b7))) (q (q (w 0x1ecc3f28a0093bb 0x282e04481069403 0x15744234ab7808a 0x2bbe2fa85f11086) (w 0x18d2589c5bf0659 0x1b245a74b678ba6 0x2074063882696df 0x213c5b7869296e3)) (q (w 0x2145724b738b6a 0x21245a38b7296eb 0xa723b3c84f0ece 0x1cdc3914b738586) (w 0x28ee51d871a8e47 0x20da3b3c767166d 0x20e25bbc84109fe 0x28044ca47678ece)))))))) (q (q (q (q (q (q (q (w 0x1ecc3f284a50192 0x2de642788390b6a 0x14542ac86a11601 0x1dc03980450092) (w 0x16d43b3884b109e 0x2df62df84e896f7 0xe2a5bfc6ad1499 0x1a7434986a30d92)) (q (w 0x19745ba84e90b72 0x2ab40428aff10a6 0x1740248a7f0196 0x12945bc805b0fca) (w 0x1d9c42585b51072 0x19aa364cae916f6 0xffc0ec86a3060e 0xf5c0c381b50d26))) (q (q (w 0x2dd4274855d0b72 0x21400784a10cba 0x1fc24b8b01094a 0x1f9402e80490196) (w 0x1c402d80470f66 0x295253fc4a500ea 0x3144ca4b818d5a 0x1b243d987e514fe)) (q (w 0x16d441c84a516f6 0x1d9c425884f16f2 0x1a8c33446c995d2 0x1b245a18b4e8ecf) (w 0x5d44f846c9909e 0x29fe3c3875a932b 0x2d3a5a1c26f0cb9 0x1f94427865d134a)))) (q (q (q (w 0x269655e855d0f66 0x2b563d987e515a9 0x1e1c1e3875b0acd 0x17d434988528eb7) (w 0x2dbc4294b798bda 0x295c57a4b6f8bea 0x1ecc3f286751056 0x2d8252bc84f15d2)) (q (w 0x1dc03883dd07be 0x1e5c3ca8a5695eb 0x269442185710ec6 0x20bc5ab88528f2b) (w 0x18dc41382470cde 0x1e5c3b087771632 0x159c3ab87590f42 0x174c3ca8af5078e))) (q (q (w 0x12745b2859f103e 0x1b244d28843109e 0x20cc1ef87948eb3 0x1b244d288430eb2) (w 0x1d645b78b788eb3 0x213c2da89a51086 0x1e56123863a8eb3 0x19bc4298b4713bd)) (q (w 0x1d6442485b5109e 0x26961c282b28eb3 0x5c60b8833904fd 0x1aea52bc49d12c1) (w 0x2bd634e869306f6 0x2d1e00f80230931 0x1ca62b887290acd 0x283c13f4b6187be))))) (q (q (q (q (w 0x2dbe0ba856716cb 0x192371c78f0dc5 0x2d945924b799022 0x19fc4914b6582ea) (w 0x1d7c38c828096f7 0x2e162cd86649707 0x13044694b878d3e 0x8c24b4b899196)) (q (w 0xe1c34a4b8b803e 0x29625c7c615171b 0x1a7c52a4a598062 0x2e4e34089309723) (w 0xa6a5cac69f0cc9 0x2e6615f8b9786c6 0xa4c14781250161 0x17bc2e786349737))) (q (q (w 0xe941554b9d88d2 0x6ac15943a58762 0x2e7e337891a8357 0x2e8e3518ba19232) (w 0x17962f280530bcd 0x26a22f3c349076d 0x2e9619683250236 0x1925d3c66f1231)) (q (w 0x2ea634a869708be 0x1ff43e280c90021 0xd241a680b29757 0x218406180108167) (w 0x1f145d5890b097e 0xaac0ce8a310ffa 0x2ea25d5c2e704de 0x167c3364ba98d46)))) (q (q (q (w 0x1d825d7c6af175b 0x2ec631a8b419682 0x2eac48b8ba91741 0xb9c13782ab0342) (w 0x103a5d4c8370ffa 0x19c448c4bab88c6 0xec54d4bb39226 0x242c4b084bf10c2)) (q (w 0xf745d54bb5922e 0x24325dbc3c71757 0x14b434e4bb98ce6 0x244c48689991777) (w 0x1ff441b86710ce6 0x244a5dec90b1232 0x14b44cc890d0cfa 0x2e824ccc6950d2e))) (q (q (w 0x97448a4bbd977a 0x2f062cf866a977f 0xc925e1c2690649 0x174c48c4bc583e6) (w 0x1643748374978f 0xa7a1bac5f70bf2 0x1aa44b046e98316 0x2f2e2f6869c9793)) (q (w 0x2ef424e86a31791 0x2f3610483249793 0x2e82059c07f0165 0xec07b4bc99792) (w 0x57c0ae8324979f 0x2f4e0ab818697a3 0xeea5eac59f12c1 0x295c0a380f90166)))))) (q (q (q (q (q (w 0x2eb401d8bbd0f8a 0x12745d68bb51792 0x245a059cbc9177a 0x21845e48bad097e) (w 0x1cf2059cbbd0166 0x234140473d8f22 0x2f261978324976b 0x1c3a53aca750649)) (q (w 0x1b0e12480430d86 0xbfc43084bf1779 0x2ce0598301122e 0x1282360c6c10009) (w 0x20dc4cc4bbd8a3e 0x24645cf8ba30ffa 0x1dd41fd86349333 0x1ca42b887610f42))) (q (q (w 0x24642e986950bda 0x244448a8b9f07be 0x2cc47b85950b36 0x2e8c48c89991216) (w 0xfec5d18a2487f7 0x1e1c3b2857087f7 0x13bc486476187be 0x1dd6266890e8ecb)) (q (w 0x245c05988f70d52 0x266648c8b9f07f6 0x2182512c4bb1215 0xa6a5cfc2ff09a6) (w 0x1a5a112c2250446 0x194266890f0a52 0x20dc1a483b904a2 0x266405988f70ffa)))) (q (q (q (w 0x1a525d1c3fb122e 0x133447b4bd78c0e 0x2f661fd89170166 0x7525edc5270d2d) (w 0xfc0b480bb0dd2 0xcbc0a3827f10c2 0x20dc3e283b9077e 0x2f1c31b4bdd8ffa)) (q (w 0x2f7411e8bbf165a 0x2f644878bdb1216 0x1e84389877b0e36 0x1e243c087970efa) (w 0x226c15e86610f06 0xfec48b80b31746 0x2e7c4cc8ba9116a 0xfec48b80b311ee))) (q (q (w 0x1b8c02c40b39236 0x246433780b2847b 0x17842f180548167 0x1b8e33b891287f7) (w 0x9fc389c7870e29 0x1c6e01d80f88e2b 0x2e823bdc2bb1371 0x1182059c0b306f6)) (q (w 0x15742c5477d8842 0x157430c85c08f0f 0x10842e349998842 0x2e7e21084e0965b) (w 0x14545d1c05306bd 0xb341ce4ba98252 0x8c1ac4bbf827e 0x2f1e218842486b3))))) (q (q (q (q (w 0x60a0c2c0210309 0x840c341838042 0xf5e01183d6830f 0x6c21edc02307b5) (w 0xc40da41b18062 0x536039814c836b 0x98a0c4c0210311 0x7c05a426380ea)) (q (w 0x34601780d0816b 0x6ca0d7c031035d 0xbc06741b38062 0x33601780cc819f) (w 0x2782065c02f0195 0x1cc0a549e18066 0xfe016803e8297 0x53a01ec02d0079))) (q (q (w 0x1cc0a4414f80e6 0x99603a82648293 0x98212fc07504bd 0x7c058426180ea) (w 0x2be00f80ae8163 0x120223fc07708fd 0x1dc23e448180ee 0x106016804088fb)) (q (w 0xfc21ecc02307b1 0xcc1f743f18066 0xfce01983f287df 0x2ab2241c0770905) (w 0x8c5514aad805e 0x2f6617b86ec9547 0xe25e9c20917a5 0x1bc2354015802a)))) (q (q (q (w 0xf4e00d83d28073 0x6621f2c02b07c9 0x640bc41998052 0x926036824882f3) (w 0x279200bc0170131 0xad455a40998066 0x27962af8aa888d7 0x6aa34dc6a70d35)) (q (w 0xc145d641ab84e2 0x2ad62f78a789553 0x25f2593c089164d 0x17d41ba497d8052) (w 0x16362800486eb 0x10a362c6df0085 0x1b8402146dd8dba 0x16637580588087))) (q (q (w 0x1f236fc6ef00f9 0x1ce41e2407d8de2 0x1d543a1844a878b 0x1f639b807c8897) (w 0xf1236fc7a10dbd 0x1e3c37e43c58f2e 0x1bae3c886f88dc3 0x1b5a377c7910e99)) (q (w 0x1dfc37946d78efe 0x1bce3bf86fa8de3 0x1b12002c77f0009 0x1d4402c46c58ee2) (w 0x1be6395870080b3 0x42021c72b0085 0x184008402f805e 0x1bee3d4801080c3))))))) (q (q (q (q (q (q (w 0x42012c0250021 0xc4008402d805a 0xce01980108063 0x4202fc05f0021) (w 0x1f9400846fd8fc6 0x1cae40180108e03 0x4239bc7f30021 0x202400847398fd6)) (q (w 0x1d363f480108e87 0x423a8c7ed0021 0x203400847558ff2 0x1dfe40c80108ee3) (w 0x423c7c8110021 0x20540084791900e 0x1e863f780108f2f 0x423d4c7f50021))) (q (q (w 0x1ffc00847e38ffa 0x4640780108fcb 0x192005c00b00c9 0x1eb4032400d801a) (w 0x1a4013801480cb 0x9e00e803e802b 0x10201ec01d0079 0x845e9403f803a)) (q (w 0x1bee00986fa8083 0xb2012c7ab0049 0x1ec437e402d803a 0x1c063d987008dfb) (w 0x1caa032c7b300c9 0x1efc39b472b8f96 0x1ce63db87388e6f 0x1d323a1c7cf0e85)))) (q (q (q (w 0x1ee43a8474d8f6a 0x1d563e187548ea3 0x1dfa3b8c7d30ee1 0x1f5c3c7477f8fbe) (w 0x1e463e687908f1f 0x1e823cbc7db0f2d 0x1f043d447a18f76 0x1eb63e287e28f53)) (q (w 0x423e5c7c70fc9 0x12e400a40118faa 0x1f6e15f8191037a 0xa6c3f1ca3d0735) (w 0x1f961b182bf0322 0x1fa609f82d70741 0x1fae2e0820d0b91 0x19aa3f6c2cb1669))) (q (q (w 0xf5c24847ef8b26 0x1fd620f84d90fe7 0xa4c14882150305 0x1523fec0a50ff3) (w 0x1ffe26c85070fd6 0x17aa401c17513e5 0x162a403c5c10fd6 0x41a404c0330062)) (q (w 0x12dc454480d80a2 0x21ba407c8a1113a 0x20464a089270972 0x1ff6007826d0ff9) (w 0x20563c884b70f95 0x206625b84d110c5 0x19cc5e9c67511a1 0x2f7e06482ac97bb))))) (q (q (q (q (w 0x1ffe2da85050ffd 0x2f8624b81270921 0x17225f1c5610021 0x219a5f2c1630846) (w 0x206640c891f097e 0x2f9e43280bb1171 0x21625f4c8031125 0x21525f5c2d7057e)) (q (w 0x2fae5f588770582 0x60a01fc071007d 0x2fb6148829704d6 0x9ac32e815b051d) (w 0x275e4eb893c97df 0x103a408c8191021 0x133c4824bf187aa 0x217a5f9c94110de))) (q (q (w 0x219a5fac8fd09a2 0x2fcc5fa84cd09a6 0x2fd633788de97e7 0x190c2e04bf78cea) (w 0x18429b4bf98c7a 0x2ff6135865c97f7 0x7c1494bff8ac2 0x2b5c4634c018042)) (q (w 0x253a601c891129a 0x159a602c5d30ba2 0x17444aa4c078ba2 0xda41b988b09813) (w 0x303633889309817 0x116c1f94c0f8ce6 0x304e09f85409823 0x3056019802f094d)))) (q (q (q (w 0x305e33a867111ad 0x30662e487eb03e9 0x162a60dc3fb0b81 0x8dc0b34c1d8352) (w 0xd541484c1f8466 0x19c43b84c21815a 0x309633889229847 0x1b9623384650dc9)) (q (w 0x1052613c1f31749 0x1712614c45108b6 0xcc43f64c2b83ca 0x21d415e88768fdb) (w 0xb1c1698892985b 0x225a616c661185a 0x21d2617c87b05a6 0x30be61782d9059e))) (q (q (w 0x6c2515c1911455 0xc0c3344c3184e2 0x1f9612387e49867 0x20f4005800d0e55) (w 0x30d62c98664907b 0xa7261bc2f10cd1 0x12d447b4c3986e6 0x243a61ec4ad1877)) (q (w 0x24024decc3d137a 0x1fa261ec94f08d2 0x31c1564c3f848e 0x310e123839a9883) (w 0xa0a622c0c70949 0x291c525856b134e 0x1982623c175134f 0x10c3b74c49985e)))))) (q (q (q (q (q (w 0x283c141476f8bbe 0x287650e87ec9897 0x2f1a626c6050b05 0x2a2413f4c4f88ae) (w 0x18d2628c1751513 0xc2629c5d508ce 0x25c1404c558016 0x15840f485c298af)) (q (w 0x316e527828098b3 0x1ed262ec095177e 0x318604a8c5f9866 0x88e10f82230371) (w 0x318e034806d037d 0x319647a8363118d 0x6ea62ec33118b9 0x13144394c67802a))) (q (q (w 0x31ae33d895e98d3 0x296a4ebc9d7127d 0xb4c6284a5b8b1e 0x31ac1888bf698a3) (w 0x31b606380f498d7 0xac413882730061 0xa12637c0c7055a 0x343c7428582ea)) (q (w 0x31ce006873898e3 0x1d3e27e86c50e9d 0x24aa3b2c4f30ec9 0x343a84c75896e) (w 0xe7263bc8230016 0x11f263cc335027e 0x263c3304c7b885e 0x23457c4c7d8322)))) (q (q (q (w 0x46404080ae95f3 0x32060d382aa98ff 0x1972641c1750375 0x321e1388c858ac2) (w 0x2efa644ca3b0539 0x32361b48c8b8662 0x5a647c2730cb9 0x31fc27140178de2)) (q (w 0xffc1eb46f1892a 0x324e08384e69923 0x1ea264ac29d1189 0x317264bc27304e2) (w 0x2341424c5d859a 0x1be03786e4850b 0x18d2372ca690501 0x246a534c4670856))) (q (q (w 0xcdc6284c998986 0x327663f84989937 0x15ca64fc43107ad 0x4fc1cf418d831a) (w 0x175431d4ca185ae 0x328e4bc806f0db6 0x19aa640c2711901 0x26044724ca58b1a)) (q (w 0xcc46214ca791d6 0x5636980149953 0x32ae03980770ab1 0x1cc03b85b50ab5) (w 0x5d463145b59956 0x32ae2928c5498c7 0x125257bc17515ed 0x14246484cad89fe))))) (q (q (q (q (w 0x2ac2657c495092e 0x1abc4fe4ab1859a 0x32ce3578c329963 0x311265ac0910009) (w 0x27141404cb78a3e 0x32e627f8936938b 0x2ba65dc25b0ca9 0xf1c2484cbd80fe)) (q (w 0x134c25e8926997f 0x129c22d83f09983 0x331630285849987 0xba663c14701f1) (w 0x19844ad4cc9801a 0x306632d8c189997 0x279a666c03b0825 0xb3438a49e79842))) (q (q (w 0x23c1404715867a 0x69417781da811f 0xa74110829e999f 0x33462af87708443) (w 0x1bb2669c6a31865 0xb941554cd585ea 0x31362ae8c4c99af 0x1e424c8c16f1321)) (q (w 0x3366420800d0016 0x336e33a899b11a5 0x204266ec3850649 0x139a66fc2e505c6) (w 0x13fc63f84e30fea 0xdb411e4ce1995a 0x1dda671c29d0442 0x339e5798ce5948e)))) (q (q (q (w 0x2b8a65fccbf0acd 0x281c3304ce982ea 0xcd43f24ceb8c6a 0xa6c098837499db) (w 0x27b44c58573053e 0x2d940c88757067a 0x82c1964cef964a 0x26cc38e4cf1864e)) (q (w 0x33ce508827e9367 0x33d63cc8a7f0acd 0x25ea67bc08d0929 0x105a4bdc3e107c6) (w 0x2ac1484cf98b32 0x33f60bb856899f7 0x17762ee833f0d0d 0x1f1267fc4c50f89))) (q (q (w 0x115c2734d01895a 0x9bc33d87be9a07 0x341e33a87be9a0b 0x19bc3ef4d0984d2) (w 0x42686c6a31a17 0x1f7c34f8d0f8ba6 0x1d4419e866f0d0e 0x1c33a873704d2)) (q (w 0xf2c4c94d118012 0x27ac3e14d1387a2 0x1c2cd85990e72 0x12b43e34d158012) (w 0x9bc6834d178f9a 0xdec35186969a33 0x34762c983ee9a37 0x340268fc6170d29))))))))) (q (q (q (q (q (q (q (q (w 0x34063e387cd1716 0x103a690c14d01f1 0x1cc41cd4d239822 0x34960ba824715c6) (w 0x342a68ccd190f41 0x243cb8d0113d2 0x1e5a693c2b5000e 0x342600380091a12)) (q (w 0x342694c6750f2d 0x27a407a87df1a0a 0x3404003801f003a 0xdbc2e98d249a0b) (w 0x1a8435587df0022 0xbc43dd8d011a4e 0x1f0419e83050e72 0x1d443cb8d050606))) (q (q (w 0x340600480071a12 0x91c1d08b5f0e61 0xcf418287391a4e 0x1d443cb83030f82) (w 0x341400480071a12 0x4d406880f096bf 0x199468a801116be 0xbc43e0833d1a02)) (q (w 0x7c00e8d050606 0x2e2c3e28d270f2e 0x240038d090ea2 0x34063508d0a96bf) (w 0x1f145af84b30e99 0x2400387c71716 0x341626087cc96bf 0xa0419e87a91442)))) (q (q (q (w 0x2e2c3e28009000e 0x2cd619e8b349a4f 0xc0c18287c10e72 0x349c04a87b50cd6) (w 0x2e2c3e28009000e 0x1f1455f87c29a4f 0x13243a64abf9716 0x1f140048007060a)) (q (w 0x1edc3358d2b9716 0x349c38b875d157e 0x32c5244abf8f86 0x13c4279872b0f9a) (w 0xa0438987991a22 0xc0417787c1067a 0x1f140048007060a 0x3462688cb5f1716))) (q (q (w 0x344439c817513e2 0x9fa688c009000e 0x5d419e819113de 0xbc439c87c10f76) (w 0x2543da83050606 0xf741f587431a22 0x2afc20986650cd6 0x8c00e8009000e)) (q (w 0x2a145af8b8b0f8a 0xb3468687a893df 0x31b255fc009000e 0x342a686c01f003a) (w 0x1eec15b87a919a6 0x19a455f87b51a1a 0xad45af8009000e 0x27bc69585a4957f))))) (q (q (q (q (w 0x2dbc39c4b5f87ea 0x442e98b5f0b2a 0x27bc00480071a2a 0x2e2c3e283cf157e) (w 0x1ea42648c5e96bf 0x1c3348b5f067a 0x2d7e5c587c50012 0x1f145af8d011a09)) (q (w 0x1a8c6304b5f9716 0xcf438c87a90506 0x15a43ef8b650ebe 0x440ba866f0ba6) (w 0x1d542cf85990e72 0x1c4f78abf16be 0x27be5c587c50012 0x19a255fc2470371))) (q (q (w 0x8a41314b5f860a 0x7401081db03be 0x746904b6f809a 0x1e5a62fc04b003e) (w 0x27be004800713de 0x1e5a630cbf70f2d 0x34463ef8d058cde 0x1abc5264d198d42)) (q (w 0x27bc68487b89a4f 0x3426268878e93df 0x1a4a695cd0d0f95 0x149c2078d2d93c2) (w 0x1f2c3e6847b17b6 0x131c25884c30eaa 0x1e3c3d98023003a 0x1f7c004800713de)))) (q (q (q (w 0x2b9e57386609a5f 0xcf43cb4d3182ea 0x34d623d84169a67 0x34de00480071a09) (w 0x2e2c3d64d2f9a5e 0x1c0048d2f1a73 0x34ee330878e9a5f 0x34f6004800713de)) (q (w 0x1ed269fc36f0535 0x7c00e80d701e2 0x1caa06bc135016e 0x1eb26a0c7970ce6) (w 0x1c27584f3168e 0x7c42e14d438012 0x130c24b87ac9a8b 0x1f346a3c023003e))) (q (q (w 0x27bc3c78d2f0d4a 0x1e3a697c009000e 0x2400389ef1a8e 0x34be6978d0a9a8f) (w 0x1e5a6a3cd470f99 0x343c00480071a5e 0x3502697c009000e 0x8c00f849909fe)) (q (w 0x20526a4c009000e 0xdf41584d4b828e 0x148c34b4d4d8342 0x35461bd86a91a9f) (w 0xa04343848b0acd 0x1cac6a887c1067a 0x1f1433786730fbe 0x288c5238d2f1a92)))))) (q (q (q (q (q (w 0xaf469e87831496 0x9a43a8826f0f76 0x1e3c3cb86750e6e 0x351c004800713de) (w 0x904112863693df 0xe7c087839a9a5f 0x35e06b839c821f 0xc9269ec22d04c1)) (q (w 0x19c43cb4d478692 0x1f4c00480071aa3 0x3556032861d1aa7 0xad415e8c010f71) (w 0x28b43304d5793de 0x35660c882c7145b 0x354e6aa861f1aa5 0x1efa6aac98b053d))) (q (q (w 0x1c34e837b1a52 0xdec68347bf8012 0xf8e1f185709a0f 0x1efa694c3a90aa9) (w 0x1a8c34a47bf9aa6 0x3576391829e9ab7 0x1926afcd530d29 0xcbc297832503e2)) (q (w 0x174c33986870e56 0x1c6a186710ee2 0x1e0c51189ef0012 0x4433a87370cc2) (w 0x357c35487cd0d4e 0x354c6ad878f1aae 0x1c00487970f76 0x1c3cb8d070f7e)))) (q (q (q (w 0x7466347bf8012 0x1b143934cc7803e 0x7469a4347868e 0xbfc66346c58046) (w 0x1efc69b87de8e4f 0x341e22a858a8f7f 0x19b26a9c1af0b15 0x1f0a6abc6ad0b32)) (q (w 0x34542cf801113b6 0x1c3348665060e 0x1eec15b82790012 0x34563df87c1067a) (w 0x2d6c3ea85990d89 0x2400384c90eaa 0x1e5c6808d148d8b 0x2400387170eba))) (q (q (w 0x34065c587c501a6 0x345600480071a65 0xadc68a8d010501 0x2543dd87bf0f82) (w 0xcb2680cb8b0f8a 0x34ce08480650466 0x34043e68b8b19fd 0x34066a187cc99ff)) (q (w 0x240038cff1a11 0x1f4e33e87d29a13 0x34266848d490f99 0x1e3c68484cb0f89) (w 0x33fe003800919fe 0x34d2684c5950cd5 0x8e011801d0b3a 0x8cc032861d03ed))))) (q (q (q (q (w 0xadc1b18ac49a6b 0x350e3528692958b 0x1e3a62bc33b18ad 0x1f1400480070962) (w 0x187c0324d499a92 0x1cac29186930c3a 0x1e5c33886730ee2 0x1f7c3508009000e)) (q (w 0xcb26a4cd491a6e 0x1cdc6adc1f1070e 0x1cac33e86810ee2 0x14a4291810900ca) (w 0x27bc0258009000e 0x14a42918d329abf 0xd8c34b86950e6e 0x12c004800706c2))) (q (q (w 0x1efc3e087bb13de 0x358611c838e9a67 0x34ea6b1c22f0b85 0x359600480070d42) (w 0x359434989e117b5 0x2dc14e87230f1a 0x19cc3958a490942 0x1e5c3dd82b70f66)) (q (w 0x1f7c29387bf0f82 0x246a487cb1a6e 0x34d434e47b3800e 0xd841b18737064a) (w 0x27bc0268009000e 0x34d63df87c10f76 0x35243e585270f66 0x34dc3ef80070012)))) (q (q (q (w 0x12c13c87bf06be 0x310c00847b3809a 0x1dc438f8a810e62 0xc1439c8671053a) (w 0x1eec15b8009000e 0x1f0419e8cff0f6a 0x32243c74c438f7e 0x317c07880b71886)) (q (w 0x7c00e8009000e 0x33fc3da87bb056e 0x34d43df87c10f66 0x24003879706be) (w 0x12c0a68279009a 0xcb2026c7bf0f66 0x356c3e94c4383e2 0x4244f786810e6e))) (q (q (w 0x1cac29880650096 0x1c004804d0a5a 0xce4140404b9a16 0x1c0258796809b) (w 0x181c35d404b8012 0x12c3d98d168fa7 0x1ece25b878e8097 0x1c004804b1a71)) (q (w 0x317e0d185888097 0x9fc644c1fd0735 0x1aac52a43398672 0x91c3e787d519ff) (w 0xcbc39c839b0322 0x84149829505f6 0x27bc00f8009000e 0x1ee43df87c10f76))))))) (q (q (q (q (q (q (w 0xcbc06b4d0b8096 0x27bc00f8021052a 0x12c3dc87bf0f82 0x1f1206bc7bb053a) (w 0x27d45c587c30992 0x64405d87cf0f96 0xbec17e87390e9a 0x2400380210526)) (q (w 0x12c3dc89ef003e 0x1eec14d829d016e 0x35c39887851a76 0x123206bc009000e) (w 0xf442b3842d01b2 0x15cc22489790db6 0x1ec43d580130aee 0x1aac52a87431a72))) (q (q (w 0x4ec3ea87cd1a16 0x91c1218137027e 0x1d341ce839b047e 0xbec17e832f0e72) (w 0x19843eb8293052a 0x1d2c4d087310f1a 0x1c8438f8723148e 0x1c01080d70e3a)) (q (w 0x1f044f7801f0012 0x35e02587b90f7e 0x1ee44f782b51801 0x35e06b80d98096) (w 0xdbc3ef86a11a65 0x4de3dd87bf0f82 0x1f041b78d330fbd 0x4ee06b87bb0f7e)))) (q (q (q (w 0x15c436d844512f1 0x1d0c27d84f9048a 0x185c3e28ceb0c6e 0x1a743b88b470bda) (w 0x1a1c6af867109d6 0xd843d887ab0026 0xdbc3ef836d06d6 0x28dc3dd87bf0f82)) (q (w 0x7c0108295065e 0x268402587b913de 0x19843c18a230f12 0x1c09b878f01b2) (w 0x1e5c00885d30012 0x1c004813b0d4a 0x1eec06b836f0fbe 0x1712009c7bf0f82))) (q (q (w 0x1946ad81f109be 0x1cac303869d0a5e 0x19cc2e587d50ee2 0x1c3438b5b0ce2) (w 0x19619789ef0012 0x1f5c17e84c50e99 0x3643cc87850cc2 0x2e2c3e287cd0526)) (q (w 0x244f7801f0042 0x4c02587b9000e 0xa543cb8d0100ca 0xdbc39b87df0026) (w 0x8406b836106c6 0x27bc00f8009000e 0x1ee43df87c10f76 0xb8415540138096))))) (q (q (q (q (w 0x12fc39387b48043 0x2400387c7102a 0x1a9c1bf86948097 0x35e11b81b080cb) (w 0x156206cc2350361 0xe1434e41378292 0x8fe0638a308277 0x18f434b448d85d2)) (q (w 0x14bc34e47278d3a 0x117c2e047ab8c3a 0x165466747b189c2 0x1efe4f78c008f77) (w 0x1f0e21086090b81 0x34423e7cd0d0025 0x1f5600480070d46 0x1f7e0d882371ac5))) (q (q (w 0x28524f7c3610d2d 0x5cc0dc4a1582ea 0x148c6a142438486 0x30061f884aa968f) (w 0x1fa4667c4470071 0x33ae1238af30f2a 0x34062ae861b1a89 0x342e00480071a71)) (q (w 0x1e6468a86c50f2d 0x15ac24382830e26 0x1d343e080951896 0x2400382f105d6) (w 0x1b160ba8d0b0026 0x240038d190cd1 0x12bc69587b49897 0x4c00480070992)))) (q (q (q (w 0x1b163628c4a8993 0x1ed43e582f10f9d 0x2400384c5095a 0x1f543364c4b8026) (w 0x1d54011859f16de 0x1b143db82ef0992 0x240038c4b0f9a 0x2852362cd0b0026)) (q (w 0x19843c18a470912 0x3434176873902ea 0x1ed400984b10f96 0x1b143c78d0b0996) (w 0x12a244c009000e 0x1ea43db87b518da 0x1c16782d305aa 0x4c00f801d0012))) (q (q (w 0x2ebc3d4401d856a 0xb343aa87cd0f6e 0x1d342648c4b05a2 0x1c5c587cf0f8a) (w 0x743eb82b50012 0x1ea465887cc803f 0x2400382cd0972 0x1f1c00e87d70026)) (q (w 0x167c5b7401f803e 0x1f0416587b70046 0x312c3aa87cd198e 0x1ed45c587c50992) (w 0xad400e87d7003e 0x7600480070912 0x7e00e87bf0f71 0x1e3c3a684cb1a71)))))) (q (q (q (q (q (w 0x1ee400f82e505c6 0x4c0048007003a 0x262cd866c800f 0x15a40b9816b1325) (w 0x63c11185728027 0xf441e58990803b 0x8e19e8686803f 0x60a025c6770ee1)) (q (w 0x5ce148829505f6 0x1d320c7c4d10e99 0x1e42111c2471942 0x162a244c7ad0986) (w 0x2a22264c55d0c2e 0x48c0a5466d857a 0x1ed608f83bc8d8b 0x41a3dbc20903e9))) (q (q (w 0x844131411b8236 0x1efe21884228f73 0xf5a3e0c0071829 0xae467747c5887a) (w 0x4a408e83288f8f 0x1f3e00389a88f9b 0x2e6a02ac00700a9 0x1c1fd47d5800e)) (q (w 0x1f5e0038ba487f7 0xca404c0071011 0x1c0184033800e 0x18600380608063) (w 0x1ffa017c007005d 0x1c60d47ff800e 0x264e0038bfa9323 0x309a02fc00700bd)))) (q (q (q (w 0x1c62a49a9800e 0x2a260038c6e942b 0x32aa5b7c0071991 0x1c4f34b8b800e) (w 0x279e4da8920800f 0x229c44b87e51129 0x2e6e43a88a31126 0xa740c880bb10d1)) (q (w 0x2ba5d2c9e70536 0xadc14d4baf824a 0x34005874c97f7 0x340c2714c15903a) (w 0x19844e38ad09837 0x6c00c856c984f 0x11ec358855a8037 0x23745cb88c49897))) (q (q (w 0x9b43e04b9791e6 0x32c4fa4c5584d6 0x3400587a098df 0xe0434a4cab904e) (w 0xf32664c623198f 0x68c2c243cd8bb6 0x1542681c59119df 0x9a467d4d0b88f6)) (q (w 0x10fc09480549a1b 0x345633788c69a23 0x91c3308a070c6d 0xbec17e803c940f) (w 0x34662ca8a129a2f 0x34ae1c3861f0d39 0x34ce13a82770f41 0x15269ac6c70ee5))))) (q (q (q (q (w 0xa3c69bc34f06a2 0x7cc2e34d3984d2 0xabc06c82ac9a77 0x5ac3698c669a87) (w 0xf7c112897b047a 0x1e244d087090ae6 0x2fc05d829b0262 0x319e3c0898b053e)) (q (w 0x35260ba8aaf0fd9 0x45c0c181c1076d 0xaac192832702ba 0x13c1bb82df052e) (w 0x70408c89828383 0x1cc2f341c186ee 0xfcc20a45e780ea 0x358e05584949abf))) (q (q (w 0x21026b2c6791079 0x1cc28b851d0aa6 0x1fc0684d6780ee 0x3da6b4c0f901ee) (w 0x35ae039807105c6 0x35b603980711ad1 0x148c6b7c6731079 0x35ce2ae8abc9ae3)) (q (w 0xd724d8c5b51361 0x20da6bac3bf06f6 0xae45b24d778922 0x13cc5ae872e9af3) (w 0x125412388371942 0xbf4145881f103a 0xe8c417835f05f6 0x1d64023804506c2)))) (q (q (q (w 0x213c2da88410cd2 0x2d0458c43a3865e 0x207c2d2882715e6 0xbdc17d82e5105e) (w 0x207a58cc8430c5e 0xc0418888270f8e 0x31dc1af835d16ae 0x15e442185d31632)) (q (w 0x1741d186950bda 0x19c02d8047008a 0x213c33486650fc2 0x1d40398ab886bb) (w 0x20bc19e827e8747 0x15a43af87190746 0x174c33a81751056 0x1fce3f988369573))) (q (q (w 0xc142cf881d098a 0x1d640248ab9103e 0x210433482b50cca 0xd761ae884f0b6a) (w 0x3284396898b0535 0x6442f6869506c2 0x2cbc2c988431632 0x207c40e8827048e)) (q (w 0xbec17e82e5105e 0x174c1ae882305ee 0x210433482b50cca 0x211a1aec84f0b6a) (w 0x1d45a84ab98c0e 0x130441b4b5180ee 0x166441983d70922 0x1d64024835d1092)))))))) (q (q (q (q (q (q (q (w 0x2cdc2da88410cca 0x18d4672856686bb 0x208a5abc469079e 0x4142734ad395a6) (w 0x41458984e696bb 0x1a2433c8361107a 0x1c0432d805b00ba 0x174c4274d7b8ac2)) (q (w 0x158404287009afb 0x1afc41e842509c6 0x20e442084a50a36 0x12428b8d670aa6) (w 0x1dc039805b00ba 0x19ec6bd882a8a37 0x1afe5778677108e 0x103c2bd83dd16d9))) (q (q (w 0x2bbe03b8071082e 0x2bbc4d087a50d7d 0x5a456947a58a36 0x288c2b48b250d0e) (w 0x2072577c65b148e 0x1d241a0809d19d6 0x208c00280130ff2 0x159c592816b0796)) (q (w 0x1f8403387af0ad2 0x1603c881f0cb6 0x1e6c343802315a5 0x1c040c180050eba) (w 0x17bc23388470ac2 0x1d8c3bb85710f2a 0x21042798aef0e5e 0x1a8c350882f109e)))) (q (q (q (w 0x207c42187a510a6 0x198c2cf857b07ba 0x11c1fa8417081e 0x1d6432d807700e2) (w 0x12424283db06ba 0x1a8459b40059afa 0x1441984c11082 0x1a7c59b400586ba)) (q (w 0xd7400288490027 0x4e009835c800b 0x159a233c3dd1691 0xb342e9833d1706) (w 0x1d26351882f109e 0x15ac533817508cd 0x1afc3d18a7f162a 0x31dc3a488530a36))) (q (q (w 0x1c0404f80a5103a 0x1744218abd0ac2 0xd7403b807100b6 0x212424a808d078e) (w 0x20dc24883d70026 0x35cc0248759000a 0x4e3678c3e800b 0x1c0434781610555)) (q (w 0x21046b6809f0b6a 0x12dc15a8495103a 0x1d743c48661097e 0xf1c32d85d30ace) (w 0xd76002884b1072 0x21245a586a50b69 0x12441c83db06ba 0x35ba1aec0051096))))) (q (q (q (q (w 0xd7402d805d0a5a 0x20f4277884086bb 0x16c02e852d0a4e 0x13be0028b2088cf) (w 0x146e02d805d1ae1 0x146c42084ef1aed 0xcf4140435d86ba 0xd761ae8b008a37)) (q (w 0x1fca35fc9c7197d 0x144258049098e 0x13bc41b47499066 0x1dc2a98841092a) (w 0x15a2277c35d00e6 0x77c58347a58ba2 0x1c0459d815b1472 0xf741ff80e3104e))) (q (q (w 0x1244622809f1086 0x20744c084a1094a 0x13443a48839106e 0x210427784b70986) (w 0x1cc038835d0aa6 0x14425807700ea 0x12dc2588b7686bb 0xcaa277cae90d92)) (q (w 0x13bc1ae4749820a 0x2efa002c0051096 0x14427435d86c2 0x806100839a800b) (w 0x1f86149807f0fa9 0x2c1416d8b711071 0x147c6b24ad38586 0x2bbe12383a095d3)))) (q (q (q (w 0x22455b82750e01 0x2c166748798956f 0x20e436485270aa5 0x212c258807700e6) (w 0xac2364c5b50d42 0x18da583c2ad1862 0x19aa2ecc5d9048a 0x1b245804b2185e2)) (q (w 0x2d4c41b46c9909e 0x18b42e146c98d92 0x2f9413b87009603 0x1974002805d0092) (w 0x2aec3458523108e 0x1403b80730aa6 0x2bfc42985b50d92 0xa0405588228b6b))) (q (q (w 0x4441ce46c9811a 0x213c2da8b4e8e03 0x211e041865c8b6b 0x2aee2ca81b503a9) (w 0x15cc3b587231a7d 0x198259bc2bf0322 0x5540c14b3b85b2 0x198425b8ad29693)) (q (w 0x335a569c5b51082 0x145a14b4b84ce 0x2db617880cc96a7 0x10ac19d833d0edd) (w 0x5d4698856b050e 0xbb463b804d103e 0x3c407b8d6b011a 0x19c02d87af00ba)))))) (q (q (q (q (q (w 0x292c523807300e2 0x1360638ad30f06 0x290a033c2670cb9 0x293405742878d5a) (w 0x2acc41c47af9866 0x130c33084b7106e 0x2dc642585b51082 0x2dc3648b3d0539)) (q (w 0x1cc03880f701f2 0x134442046c980ea 0x12e441c4b3d8b6a 0x2cf44258b1d16ef) (w 0x212a58ec5b51082 0xf1c20b4b8389a2 0x2a961bf8aa497cb 0x16d44208b1d165d))) (q (q (w 0x2cbe69a8602963b 0x2102618c1530ad1 0x27ea66bc5b5099e 0x159a4fdc78302ea) (w 0xf6c20b4be597ca 0x2cf659e884a99d7 0x1fca69ac1c70cc9 0x7642cf8833079e)) (q (w 0x34d403a80710092 0x2f645a740498cd2 0xbec33447f382d2 0xd843678ca09a6b) (w 0x17b42bb86950ed6 0x105c2078b1907ba 0x209c0c88cd71066 0x207c123866905ca)))) (q (q (q (w 0x1c43f9882f1a6a 0x28cc2da884100ee 0x213c2e98567078e 0x2bfc4298b1d1086) (w 0x2c94024881e8fe7 0x1743ac87f318ee 0x159c519816900b6 0x21045c1884f0ba6)) (q (w 0x1a8c5c140498b6a 0x16d44208aff10a6 0x2b5432e47f38092 0x167c40f81751046) (w 0x20dc2608833082e 0x1403b80710922 0x1d641e385b51082 0x12431787f30d76))) (q (q (w 0x213c2e98a330ace 0x181c55040498b6a 0x214c03b80750cae 0xdec34a47f395fe) (w 0x181c421c6a71047 0x2d4434f8b3c9543 0x212457f8853109e 0x9a45a74b198092)) (q (w 0x14b434f8810963b 0xe741b0869d0d2a 0x181c011879d0d9e 0x210259ec33d0b6a) (w 0x138c23385b516ee 0x2b8459e84eb156e 0x197458e8c77059a 0x1402d805d1632))))) (q (q (q (q (w 0x16d4420813f01a6 0x124424884f157a 0xe8a233caff10a6 0x21243538b4f0692) (w 0x214c233882f0092 0x2fca1d1c84f15fe 0x5d440f859b0b3a 0x1a9c3f983a318ee)) (q (w 0x16c02e8467105e 0x34c57f88530b6a 0x15a21d1c0491092 0x213c57f885316a2) (w 0x1fce134865c88cf 0xe8c233869f1705 0x16d442080491092 0x1972024caff10a6))) (q (q (w 0x20da1d1c005163a 0xcf4262828119ee 0x20bc1d18c77059a 0x134442587590d46) (w 0x210402d805d109e 0x1c6457f88530b6a 0x1f1a024c0490ebe 0x2d4442443a38ba6)) (q (w 0x119e57f88530ba6 0x14b45a28b5317b9 0x19a41ff84a1094e 0x20cc2488665092a) (w 0x26c426788371072 0x13444258759098a 0x2bfc42985b51082 0x1c6a024c049109e)))) (q (q (q (w 0xaaa3acc2f90156 0x119c59247c7833a 0x35d41e049b1948e 0x1d40398047008a) (w 0x207c4d88a86808b 0x12440e804505fe 0x16c63b846b109e 0x26c657f885300ba)) (q (w 0x124a543c75d1529 0x20dc1e38ab7811a 0x13ac27985670502 0x291c5118a4b0046) (w 0x20bc19e8ad30f06 0x17463b846b1362 0x119c57f885300b6 0x11ae2da8841109e))) (q (q (w 0x130c2778d63106d 0x2074277c5b51082 0x11ae425846b0092 0x172c2e88ab90ca5) (w 0x2bfc429807700ea 0x13345f288329363 0x1c45698783148e 0x212c2da884100ee)) (q (w 0x214c23586a7105e 0x170a03bc9b115fe 0x34c440f49b183e6 0x31dc587859d1573) (w 0x133427788391066 0x210402d805d096e 0x212c024881d0b6a 0x214c23586a7105e))))))) (q (q (q (q (q (q (w 0x209a55ec07715fe 0x207c0ba866d009a 0x133441c88330b3a 0x20742da8841096e) (w 0x20bc42582cf0092 0x214c23588490d4e 0x17463b833d15fe 0x1744353882f00b6)) (q (w 0x1dc57f8853157a 0x13bc2358849109e 0x1364258049103a 0xbd45a7837b0bcd) (w 0x12440e8aff10a6 0x13431786bb109e 0x31da03bc46b0b6a 0x17402d807716e2))) (q (q (w 0x209c55986c889df 0x2da4024881d1512 0x262c34384f3106e 0x1e0c3c08a231496) (w 0xdec1db832f09de 0x210403a80731606 0x174c4258aff10a6 0x13431786bb109e)) (q (w 0x1dc63b846b0b6a 0x2ae2039c05d00b6 0x31dc03982b505fe 0x18bc2e986bb00ee) (w 0x16c02e884f009a 0x212c024881d0b6a 0x55c0c1404d88d6 0xc1455d81de80e7)))) (q (q (q (w 0x207403a807100b6 0x207a038c04d0092 0x9d40c3807116ca 0xadc19e86751056) (w 0x31dc5008827008e 0x112023c05d00b6 0x119c023882f0606 0x12440e8aff10a6)) (q (w 0x11a022c84f009a 0x1a8c424882f0ba6 0x214c42780450d3e 0x11656a804d15fe) (w 0x1972023cb050045 0x1daa002c045000a 0x57c0d740459aba 0x1361b78bfa8093))) (q (q (w 0x16e05582f90525 0x17604a82bb0501 0x1f543f0800f1a85 0x3c057407184ce) (w 0x31c17182ae80eb 0xe14155407784ce 0x4e4567446784de 0xdbc0c88bfa8273)) (q (w 0x13be15b827e88d7 0xdcc14d45b5867a 0x1b2625689288bcf 0x29623eac00d1429) (w 0x27c04547e1800a 0x2c0068808903b 0x214066481f800a 0x20ae54c881e904f))))) (q (q (q (q (w 0x14006800b0f51 0x20ce33a88cc905f 0x14006800b0e85 0x104c2278416906f) (w 0x21062ae8cd09073 0x1eda424c0850195 0x11541f847b782ae 0x213e1378cdc9097)) (q (w 0x34ea429c2e71a99 0x157c60e4a018ac2 0x18463088d02942b 0x34c20b8c2cb02e1) (w 0xac4bd4a5985a6 0x6600c801e92f7 0x143a00fc2cb1a49 0x189a286c50d00a2))) (q (q (w 0x152287c62500c6 0x2f7a312c0050232 0xbc159462784e6 0x340058cab0062) (w 0x143ea4a89800a 0x77a54cc2370fab 0xb2c5b24ab38076 0x2494440833d0ba6)) (q (w 0x1a843494ab991ca 0x105421b83da9577 0x2c3cb4abd8826 0x26e2567c005001a) (w 0x19f449b49b39366 0x2b56340893695a7 0x1a4a570c61f0d29 0x2c0e2988aff8c3a)))) (q (q (q (w 0x32a2587c38915c1 0x6c258cc7ed149e 0x2c76177832d02ba 0x3d259ec12506bd) (w 0x5340a7811f0076 0x2d160d082aa829f 0x138408e843b0a29 0x12025a7c35909d2)) (q (w 0x14525a8c44d085e 0x13a4270811d0872 0x7b41924b5396a2 0x243c278892c96d3) (w 0x2c5b744f18eca 0xd8c63c4b71800a 0x215c44a8b778582 0x1a5a5c1c8971126))) (q (q (w 0x41a5efc0051a5a 0x19d44644be5810a 0x32a62e988d8983b 0x19d444a4cd18cea) (w 0x3376027851499af 0x13a4270811d020d 0x225419a8b9a9a07 0x2fa443b4b9b912e)) (q (w 0x34960ba887897d3 0x20a445787f10745 0x34b646c887911aa 0x109269dc2b715b1) (w 0x19c44524d4d8866 0x35961e78b609abb 0xc0401e8aa319f1 0x11ec6ab85510606)))))) (q (q (q (q (q (w 0x19bc4554cf9800a 0x35ae33788ac9acf 0x1ca26b6c1ad0b09 0x35ac4554729879e) (w 0x5141fd86549ad7 0x15422a4c0050a92 0x74401e4d6f88fe 0x167432c41d1800a)) (q (w 0x35c630986928cb3 0x8f26b9c1470ab1 0x1a1a6bac6d91a5e 0x1e0c51183410e02) (w 0xe6a380c78d0d9e 0x22aa19fc33f048a 0x6540bc4d778cea 0xe2463b4d7b8322))) (q (q (w 0x35fe01d8d689afb 0xcaa6c0c3e70941 0x47c0a44d838206 0x361e311869c9b0b) (w 0x362613b82750ea1 0x108a6c5c5950b09 0x1ab40044d8d88aa 0x1a0449940098602)) (q (w 0x8c40fa4d8f91b2 0x1a546c9c5611b23 0x1430389910b8a 0x1e4e16187929b2b) (w 0x364e2e08d930b89 0x14006800b0e6d 0x3666262885a9b2f 0x171c2e0823303e9)))) (q (q (q (w 0x255c33789589b37 0x19bc33c89369b3b 0x257c33989389b3f 0x19bc3bf4da19b3e) (w 0x1a226d2c7971b47 0x14142734da786de 0x11242fc8ca29b53 0x28dc4d085770ae6)) (q (w 0x43c14d83330e42 0x6e2087cac90736 0x9a41478169148a 0x1f640c8810f11ba) (w 0xe6c197884d1026 0x91c650887105fa 0x14242858054821f 0x8f43924333800a))) (q (q (w 0x4c40ff83950226 0x6e413f82830892 0x15dc14d829f003a 0x262c38587190ae6) (w 0x15ac3ab875f13da 0x7fe15c819102ea 0xe1c19282330d39 0x291603f80ca8e4b)) (q (w 0x4745f24ca3894a 0x13a450284e11b57 0x31ca6d7c4591b5b 0x164c2064c73800a) (w 0x86410b82969b63 0x854094835a9b67 0x1467d8293000e 0x34de0028d369b6b))))) (q (q (q (q (w 0xe2a6dbc6ab1485 0x36ee3498db98472 0xa726dec52717b6 0x11fa6dfcb311382) (w 0x11fe2aa85590872 0x23ba6e0c49f019d 0xaca6e1c95906de 0x2de26e2c6951532)) (q (w 0x31c25bcc0050a5e 0x85c14a4c71800a 0x37262af878e9b8f 0x36d26e5c215030d) (w 0x48c24a4db58156 0xba6e7c0ab1b9b 0x374e1498dd182fa 0x14283850500a9))) (q (q (w 0x2c361768b0c9bab 0x2c00680330b11 0x257a6ebc0050faa 0x16226ecc9370cf2) (w 0x81413f4ddb87d2 0x1b726eec1770ad2 0xa0c2b581130856 0x143e74ddf84fe)) (q (w 0x15600280548f9f 0x9a4f0c00513c1 0x1401e4027800a 0x2660028098807b) (w 0x1f5a1fdc00507f5 0x1400547d7800a 0x36002800c8017 0x26a24c8c0051321)))) (q (q (q (w 0x145b749a9800a 0x2e2e0028b8a96df 0x34e2003c005000d 0x1468b4d39800a) (w 0x160028d109a2f 0x2a688c09f0929 0x36426f0c6090c16 0x79c1924de38642)) (q (w 0x32261018c889bcb 0xa52100c2050401 0x2472102c28f1652 0xd2c02a4de78ce6) (w 0x188c34a4de9869a 0x37b609a839c9bd7 0xa3a6f7c1ef0019 0x91c6504df182fa))) (q (q (w 0x37d62cc8b949be7 0x19f633f867d11a1 0x22c26fbc1490ab5 0x21626fcc2db0592) (w 0x37e66fc885d0586 0x167c6fdc2ef0cd5 0xbc4177803c9bfb 0xe6c527827e9bff)) (q (w 0x40c20f80549c03 0x152701c4e309c2 0x86a1aac35506a6 0x86a702c64b0c86) (w 0x108470282650bca 0x381e03180550212 0x2dc2704c0a70521 0x382e5c786950c26)))))))))) (q (q (w 0xa5a706c22904c1 0x1aec3494e0f8306 0x18843118b709c23 0x385619984949c27) (w 0xba70bc20f04c1 0xb845a24e198abe 0x187434e4e1b84ce 0x76c10782629c3b)) (w 0x2a6434e4e1f83ba 0x1a5a710cb710712 0x15ec2554e238d76 0x712cdd7103e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,130306960498860),(3,64382827035359721331007666),(4,136905372475561),(5,13825851539),(6,13825851555),(8,131952268165232),(9,130870389374329168530317337),(10,213310087823369),(11,14647093112288856678418),(12,210470662604424519479910858758),(13,23891640325),(14,108209781791902498289950756),(15,34156139193601260115107881),(16,7010587006259187490982),(17,14020088505352482988085),(18,10872832007),(19,13423018121),(22,10872832137),(23,10872873106),(24,11208507538),(25,13355991186),(28,12396644407632502292552),(30,11275534473),(31,13423149193),(32,12080996517),(33,15089778950057228369924),(34,1616823056242884630),(35,4612172457769041305641),(36,819753550150434983),(37,128653733281919),(38,11437553318590417379366),(42,13691617436),(44,14942214005766452543494),(45,7859128224800700661913),(46,11363577188362450542617),(47,11745378450),(48,13892862098),(50,1148550412104114359),(51,15168102581),(55,2292152470062705267505270049783812),(56,569516497928940579173858312344),(57,94569476980901),(58,810737553594581141),(59,968374537346662553),(62,1950072933779144723),(71,11363464596172608577555),(76,140203773452487),(87,810733705035423890),(88,954848893111279762),(89,954869236425367636),(90,954862087519273109),(101,100065759912082),(102,117657945956498),(103,117659959230615),(104,117659959222418),(107,1076486766054400162),(108,1035932928931324066),(135,3568458183078651660585481173626081272599601193),(141,103916332343442),(155,77379554490082915851141272),(156,16118471665027722502496899308154044420),(157,1148548761762881719),(164,105563922071704),(165,123156108116120),(166,123158188531868),(167,67707262354329159890903190),(184,1387144422915153961),(185,75262569062031781549850772),(188,10773132750418941878306),(193,94569275629730),(194,98967322140834),(195,98967590576290),(196,98967590600869),(198,1612349146650714147),(199,729666712316616801),(204,10847144907794660253730),(213,1040435979809480854),(215,819750800968704162),(216,1035923583082487970),(217,1035927981531660455),(218,1035927981531652258),(224,58337607614451320251367581),(232,101716705083529),(255,2515273827054778924394453972156422),(256,11806407135271785529389),(258,5030565002197725974164590453653668),(272,1396146674501804054),(273,6490772211685831102457708125077545),(274,1396176911138742319),(286,14351918195407746891782),(287,7932969249239876427929),(289,10920765256401179451430),(292,11215908654132681343016),(303,864788446912544936),(304,1080961229026328744),(305,1080969475564880044),(306,1080969475564880040),(322,1387190602873348137),(323,136905372541121),(409,123709890928812),(412,96725429056287803458363437),(415,96718677764131257546375213),(419,2515206977083842388215272709423108),(426,112163139592373),(427,105565801365684),(428,14228742341),(430,96721112662291393035018265),(442,2292187139033561434403867447132166),(465,2535581006037317224051904484605958),(466,9482495752530923241638),(482,1878041731241902147),(486,195721458982985),(489,11953868503918762827842),(491,13691846853),(492,14228717765),(493,14228750533),(497,1612349146651091023),(498,12027664488512367419458),(503,117661570236615),(504,126457663258823),(505,126458200178887),(509,132507057873052),(549,129661352860747545828737094),(563,1148520721666203814),(565,93696436957034982704324649),(574,1008921229322191048),(575,77380107905923623541080224),(576,1080987069898670284),(577,1080987069898670280),(580,1008922875636367481),(582,968380035307593881),(612,1148547113099509926),(631,11363487116369903132708),(632,1008926177526521949),(646,123160135155924),(647,1144046262788374758),(653,11363757335096391540756),(676,5192893617573520432040601749684385),(730,11363757335096324431908),(748,13577366650333440778285),(750,1711436584052072493),(754,16108069098),(755,11437553315291949621286),(776,1085494518957334697),(786,112161730027669),(787,968378385838825619),(812,77380144848943669944123561),(822,544968543952085028),(830,14631256171),(845,1148550411030372527),(862,14351864145614343290884),(863,207272707530860),(864,14499438098204019703812),(865,1541621601013594069809542570573828),(866,123160134688920),(867,15089787958356128956422),(868,117656066465877),(869,1896097360766238773),(870,1616897273345007654),(871,3547457),(872,11437981243018859446327),(875,3252489),(876,14315015698961427202052),(877,14499483139698522718212),(878,14610163604140780027908),(879,1860000941231734803),(880,3186983),(881,128657088569428),(882,1715904447135522836),(883,14610172612439680614406),(884,1396207697464320022),(885,3219749),(886,869297544769216676),(887,3219805),(888,8191345281055881330840),(889,3252517),(890,3514649),(892,3350823),(893,10872832005),(894,10872832017),(896,113945870671121725149085725),(899,3449129),(900,3481897),(901,3547433),(905,3449141),(906,15532721495754548740121),(908,3547445),(909,7416419872882147139732),(911,3449143),(913,3547447),(914,9408839380075791401135),(915,1148550411768807614),(916,4058770141606411051078),(917,119857640259674),(922,128658296946850),(923,102265454215226),(924,92369849565224),(926,3219781),(928,12064521930267762491398),(929,126454710026342),(932,8080520683831013228691),(933,3416405),(934,89070643593240),(935,1947341606001797778061369811271684),(936,98966919331892),(937,3514721),(938,109962035609672),(940,7859218298442515480729),(941,28254445676),(942,3481957),(944,1896075923175432265),(946,981901275388715101),(947,140204444229816),(951,2515296122368746694291070814126084),(952,128653733281898),(954,1008922872884396105),(957,11437373172956055117849),(958,71939757236704607144108230),(959,139648849559678),(962,3449209),(963,1071985919434211494),(967,136350314676344),(968,123156175143008),(969,3456780219553411529659257967432839583640895492),(970,13577312604387119996969),(971,10872832124),(975,3383679),(976,100066430959670),(978,195721459228708),(980,105563989098560),(981,1148547112294277310),(982,116559105376340),(983,9445854468159847964818),(984,71335294344912241560248522),(985,1116981777828421719),(986,77378373754336014173970581),(987,102266259726501),(988,1080969476370210990),(989,9187518980837935972488),(991,119860593516741),(992,14429733010),(993,8892393622247847977167),(994,15906439365),(995,7010591510958326489251),(997,117658617004118),(998,995399983804268701),(999,8781708649255677542556),(1001,77682892866741631346016448),(1002,13825851559),(1003,71939757254703061325463722),(1005,49186790655222219092404538427870412841),(1007,71335294362929935181734050),(1008,13825990823),(1009,11474167581912007639088),(1010,34155954726159423440871465),(1012,96717644530287597978984473),(1013,1071985919098699949),(1014,1387144423317872681),(1015,136904701452472),(1017,15168135349),(1018,8670974137771211972808),(1020,6789217068525479542932),(1022,959367887847751827),(1023,71939757254721205549359317),(1025,11363757331797856657449),(1027,8855509141299683492042),(1028,1071983720075116690),(1030,112712425365650),(1031,1117015867252965428),(1032,136354475983000),(1034,1008923975147995257),(1036,123159664853113),(1038,7859114700806605160595),(1039,1071983720075477166),(1041,1153061708312879291),(1043,117658147291287),(1045,8781695141208057782446),(1047,113262583988288),(1049,116560715817044),(1051,126457663045734),(1052,1044948926493917320),(1054,119860593279066),(1056,127008827916394),(1057,1148550412104114363),(1059,15167824019),(1060,100065961246871),(1061,126457461932231),(1063,1148521271623344298),(1065,869295345141883030),(1200,136354475983060),(1201,123159665344633),(1202,864790092622274615),(1203,864791196093849657),(1204,123159665246329),(1205,7084369445960928378933),(1206,7859141737249454194841),(1207,117111143178393),(1208,117111143178387),(1209,118210789040281),(1210,196825936879654),(1211,3121509),(1212,14462598659850004201478),(1213,2089303612203088261587729672962052),(1214,2089281327771555914135819929124868),(1215,9408956493459728531663),(1216,127008492937417),(1217,869299194237984922),(1218,1148538865957069002),(1219,1148547112361484495),(1220,227056533954630),(1221,3383607),(1222,1697891148137685014),(1223,1697891148137685030),(1224,8892402629447102578844),(1225,9371954918370892333202),(1226,3800344561398210437140),(1227,1612350796187099174),(1228,1062978720179642575),(1229,15033917536),(1230,15033426016),(1231,15033172059),(1232,3481959),(1233,17047486560),(1234,9408681751339450286230),(1235,1878118146360385572),(1236,71939757254703061325463715),(1237,140754200109225),(1238,9150593984537971728581),(1239,15772475570),(1240,8781713157805590405283),(1241,215420307399721715249061240852),(1242,11437445230550160171049),(1243,8781708649257825312970),(1244,11437373172956122243097),(1245,25300926532),(1246,123159531028567),(1247,999920078253678739),(1248,2941239),(1249,15168086163),(1250,1697890048626040852),(1251,3088741),(1252,15503605923),(1253,23892369444),(1254,8191345281054270775475),(1255,2941225),(1256,13245014472893621649444),(1257,34156213151715989725290537),(1258,1067474072664383642),(1259,8855491124152259960928),(1260,15705309280),(1261,1603350194404630601),(1262,1697925786579411017),(1263,1148554810352320734),(1264,16040648895),(1265,1071985917487964323),(1266,1085495069048692899),(1267,767592345487157418819263586345),(1268,140204444491960),(1269,3136275288292529184809),(1270,3383655),(1271,140754602934335),(1272,31132422646974139901181972),(1273,11363757331797856657444),(1274,127008023060630),(1275,1121496924677259414),(1276,9408852905719489896608),(1277,207262505672745),(1278,140754200043703),(1279,1153058409375342775),(1280,1062978718233223331),(1281,25300598820),(1282,1148538315932745878),(1283,36574175502958527894716457),(1284,3088743),(1285,102266595147931),(1286,1067476271821963420),(1287,2924853),(1288,20737196068),(1289,136904768397481),(1290,1071983718196175011),(1291,1013431976647631002),(1292,77380144655277889508679840),(1293,140202833797270),(1294,1400655222199984169),(1295,1153058409375342773),(1296,136904768757953),(1297,3416445),(1298,963886876610691145),(1299,1058467972921286810),(1300,1058466323385409690),(1301,1914090321684652073),(1302,544996034964029478),(1303,233653133688870),(1304,869297544769233046),(1305,195721459277860),(1306,136902688022697),(1307,3481969),(1308,544992184458739750),(1309,20871847992),(1310,2629943),(1311,120960574922953),(1312,1040453574143320214),(1313,140754200436937),(1314,100065759912085),(1315,3416421),(1316,123709756727446),(1317,3416373),(1318,140754200043701),(1319,2629941),(1320,140754199961781),(1321,196825936937063),(1322,140754200436967),(1323,136354475966551),(1324,66527701671977),(1325,8892402627248079429833),(1326,1153061707843354831),(1327,1153061707843297487),(1328,2924841),(1329,1148521271623344282),(1330,1612358493171146790),(1331,1612358493171146822),(1332,13577312605487772573765),(1333,2916357),(1334,140202431144086),(1335,8080529691030267969683),(1336,136904768413877),(1337,999919527357014163),(1338,71939794188723605458084010),(1339,66801010733996155004666020),(1340,1612349146651091017),(1341,6973698021711395790996),(1342,13171245515396144726036),(1343,3449189),(1344,1148554810352296158),(1345,140754199945369),(1346,16712007737),(1347,23958855736),(1348,927845988789764150),(1349,129208119943349),(1350,8892375605650315206863),(1351,999917328669417622),(1352,6789226075724801400982),(1353,70124486727690471777525896),(1354,28455149624),(1355,2531625),(1356,16040706215),(1357,8301904120816382165128),(1358,1153061707239137463),(1359,77380661380308926490812592),(1360,1148550411902787771),(1361,14832795845),(1362,9408708772937214533798),(1363,8781695141208057569443),(1364,1153058407294771353),(1365,70126220762173494508462216),(1366,100067571859607),(1367,20737523748),(1368,11363577191111565156377),(1369,70125113957525223174865049),(1370,13208377722364716834889),(1371,120960574849045),(1372,72543445248124793991643189),(1373,1148554810150887646),(1374,1044951675273003144),(1375,89464679908407982143356964),(1376,1603343596932210761),(1377,11363487115820214427684),(1378,11806208973589176557600),(1379,11363464596172608610329),(1380,96717644530285399425548319),(1381,4169459615997910188102),(1382,34156213174254881401921609),(1383,13825851516),(1384,195720653922372),(1385,14630748267),(1386,14630748219),(1387,1612345296145539113),(1388,11437274092115052650518),(1389,93694961046369001632358425),(1390,13577312604388260913200),(1391,13577312605488510935113),(1392,1153061708111528111),(1393,28253716516),(1394,8634076146023695745178),(1395,66527701696548),(1396,8302039254097527685247),(1397,1153058409375244457),(1398,140754602934383),(1399,96718234826097957221507104),(1400,11946729635),(1401,13577312605488510672937),(1402,77078171666487937311948987),(1403,1603343596931948585),(1404,1387190602604912681),(1405,936859236566106183),(1406,89464679908407982143356936),(1407,1153061708111790287),(1408,5152326321881675633144491138203818),(1409,1153061708111732943),(1410,209464213282857),(1411,69520245219352135603650710),(1412,128658297348243),(1413,1612349146650828835),(1414,7932924203346387214472),(1415,1153061708111470767),(1416,1531305793096949828),(1417,71032767638504118662086810),(1418,3449191),(1419,1612349146650828841),(1420,34154552760098472675680297),(1421,9187518998432739565704),(1422,41376886793488085464959554867162308762),(1423,23892697156),(1424,136904768413849),(1425,1148550411903025342),(1426,195720317935657),(1427,128658296758419),(1428,74961259993875254596665493),(1429,7859159751647963676819),(1430,8707921672962852905130),(1431,2555858464789129534723152861593606),(1432,1612350796187099206),(1433,74962256302719313584382120),(1434,11363757335096391540777),(1435,4685968447310448222249),(1436,7859141737248246145160),(1437,206716306726953),(1438,864795044384964757),(1439,855787295844245658),(1440,3023207),(1441,15168135351),(1442,7010591510958326538409),(1443,1148550412104376539),(1444,94569275646117),(1445,1121500773102297254),(1446,206716306726965),(1447,1008928377020252357),(1448,131956429430987),(1449,8855446083757605028049),(1450,195721459277892),(1451,4169459615997507575881),(1452,1153061708312830135),(1453,1711436585461579836),(1454,990912328102273171),(1455,140754199847065),(1456,4058770141606545268804),(1457,70730351788226115544768659),(1458,486421748863377449),(1459,1657393389933281360),(1460,7010609527555859275939),(1461,1396220891603853334),(1462,9187442420744721719442),(1463,113261375840402),(1464,13825851543),(1465,11437526296993122934806),(1466,70730351788226115544473747),(1467,96718677692073663307112473),(1468,9408956492909703970936),(1469,128657222451259),(1470,8670992153819391287450),(1471,136905372475573),(1472,136905372786881),(1473,6490846498365386159343272775655476),(1474,140754200436905),(1475,140204444623017),(1476,1008916280176713786),(1477,8302039254095380144290),(1478,1153061708312830127),(1479,1153061708514156719),(1480,140204444623079),(1481,128657491050555),(1482,140204444623080),(1483,93698835407627660078546982),(1484,11437274092114985426982),(1485,4868347815329774526725513748127796),(1486,111225787599529900138831945),(1487,1058467972988494031),(1488,17047388244),(1489,923343489412268188),(1490,767592345487454656394670039081),(1491,14228119636),(1492,8265136757100646998196),(1493,905331286368460871),(1494,1153058407294894249),(1495,851279295821291666),(1496,1616854396015837264),(1497,15705210964),(1498,1387190602873372725),(1499,905298297328558149),(1500,119860995530836),(1501,1148548761561784510),(1502,123709756727494),(1503,96717644530288698296016921),(1504,136902688047273),(1505,855787295844245674),(1506,8670825501939333480611),(1507,128656686538949),(1508,855786745484361789),(1509,140202632265839),(1510,7010609527555859259557),(1511,7416419872882147139734),(1512,855787295844130979),(1513,119859250700378),(1514,8597191662327154942121),(1515,1153061708514549950),(1516,1121502422638174372),(1517,1153061707440644286),(1518,14631256189),(1519,140754602934471),(1520,14295793821),(1521,1080993118420090992),(1522,102265051635863),(1523,8043600154838470156311),(1524,762626076966171254961583095862),(1525,819747501359243321),(1526,6936804533563573993620),(1527,103366442524835),(1528,7859249836836194402440),(1529,136354475868312),(1530,139650460000314),(1531,17047175293),(1532,9482711950605160300746),(1533,11437274093764252966950),(1534,15168086179),(1535,15772065955),(1536,8486502191234996043926),(1537,108208232837426736717086790),(1538,131957099831405),(1539,195721459228740),(1540,1144042956669296749),(1541,864791192536604731),(1542,128657491206234),(1543,15705260157),(1544,126458804224199),(1545,106389051217826614904102937),(1546,113261375848472),(1547,15704998013),(1548,71939757146614470708412578),(1549,120960977592474),(1550,105565599539264),(1551,8818561578617231671459),(1552,7859182271295569412253),(1553,128653733281917),(1554,128657222770774),(1555,544997684500004920),(1556,1044957722989633672),(1557,8781713157803979694253),(1558,1693453527530406009),(1559,864790095776915513),(1560,195720317820963),(1561,140754200043673),(1562,140754200355017),(1563,140754199961753),(1564,11437553315291949621270),(1565,954873078675595348),(1566,8855491107651666583633),(1567,96718234970215894344867865),(1568,7932955736791659724953),(1569,8670825501388973662362),(1570,122060220588185),(1571,1878118146360385577),(1572,1693459025088544889),(1573,8892344074403931758752),(1574,1085496718383702214),(1575,128657827389637),(1576,66524480446505),(1577,1657386792662081613),(1578,14429888691),(1579,11363577191111296720925),(1580,1071986469458256035),(1581,1445688469493293076),(1582,29319587364915352709799961),(1583,8781695141206178521257),(1584,139650460303506),(1585,1333096279584350225),(1586,9371810780636921716795),(1587,4203830680715130546740887322179568127218597892),(1588,1143997876692328533),(1589,2080827),(1590,7932928714642126176392),(1591,8523364146486831153298),(1592,1117005968963682424),(1593,927837192025423912),(1594,1144031961552986209),(1595,113261778681908),(1596,792319407653467451461401509913),(1597,1008921229322182856),(1598,4464575970687949660201),(1599,98966449619093),(1600,855785096552505507),(1601,10920724722354997215240),(1602,15772041379),(1603,15772082339),(1604,11806208975238511042597),(1605,96717644530288698228908057),(1606,96718751479049958145302553),(1607,15168102547),(1608,128106796474565),(1609,8117553791813754781842),(1610,11437801049005985562646),(1611,105565398655040),(1612,1144030862041358433),(1613,563016477834649641),(1614,8117526766917053014168),(1615,13624737989),(1616,96717644530288697490612249),(1617,999917326991294613),(1618,136905372786872),(1619,8191259697812104462400),(1620,1080966173539803194),(1621,113261912899638),(1622,123709756711060),(1623,1049462422531268756),(1624,136904298733751),(1625,136904298733721),(1626,982950083301467676342885597188),(1627,1013430327111508121),(1628,1013431426488434778),(1629,77380144857966262831554733),(1630,810733705035440277),(1631,195727835439212),(1632,136353803739161),(1633,1035950524271755414),(1634,8892389116999288766630),(1635,1153061708312879279),(1636,1153061707843117231),(1637,206724830036024),(1638,8560194582591139291289),(1639,12396711969873451384904),(1640,131953878605933),(1641,140204444229785),(1642,869297544567750809),(1643,102266662002740),(1644,123159128162400),(1645,15033409632),(1646,1008927826794610861),(1647,1008923976691802293),(1648,71032693923598063117959320),(1649,7890624882221308542132586534797318),(1650,3023205),(1651,13171484235866900537385),(1652,231454445838377),(1653,8560244127685135638664),(1654,37783101291024319775170601),(1655,8781695141208057569449),(1656,855786745484386458),(1657,306277763768557604),(1658,25569361988),(1659,14765694997),(1660,633900564638729786918658711745),(1661,7859159753297432559769),(1662,195720317935661),(1663,136905372786913),(1664,1062978720179380399),(1665,999919527357005970),(1666,10872832127),(1667,8781690634858376290470),(1668,136904701313193),(1669,9445818456959444811977),(1670,7859159754946901352601),(1671,1080952980809687149),(1672,120960574496915),(1673,1724175665335251888982071854546948),(1674,139650191564854),(1675,136901614280841),(1676,136904701288617),(1677,1148554809076883643),(1678,9187528014428490023111),(1679,1153061708111863998),(1680,67706930276891641863372936),(1681,69521462839582734962688136),(1682,837761893560393765),(1683,136904298733749),(1684,77379554490089512988303545),(1685,1148547112495440047),(1686,594280738954618916048625680437),(1687,911217564834510601242796285999),(1688,544994932298260521),(1689,102816552476726),(1690,140754199945385),(1691,112162871140533),(1692,918837140670292132),(1693,11437274092114985525270),(1694,1080995314088116392),(1695,11437553318590484504614),(1696,14631059602),(1697,69520023853916902279889046),(1698,8781713157805590405295),(1699,7121298999197572677802),(1700,486424497843773481),(1701,64684652522266773322612857),(1702,128657693196491),(1703,1153061707440677054),(1704,10872832107),(1705,589329282504743889796995547298),(1706,1860017436120891414),(1707,1121528811856863416),(1708,544996034964021289),(1709,9408897926320587399322),(1710,128654941069364),(1711,70126184003807081819349128),(1712,1144045709878091958),(1713,120960574726297),(1714,4058770141606545367113),(1715,12080635956),(1716,7896035225945421062280),(1717,17047126068),(1718,8781695141208057634991),(1719,633897843965326331745513603272),(1720,1153061708514443471),(1721,9445746397715199697049),(1722,2256065416017525220485614090073118354050607751473861279748),(1723,12080078900),(1724,486421748796268585),(1725,88255385108873683681992741),(1726,9408767324130752495668),(1727,64684947769262690423537817),(1728,122060220784841),(1729,8080520683831013228701),(1730,105563922038933),(1731,1148544913472209071),(1732,102816418258996),(1733,9187550532427431878822),(1734,119860459299015),(1735,131956026589296),(1736,860289794953273506),(1737,71939794188730202729169068),(1738,5192928280801351725911869157114012),(1739,113262181335098),(1740,837753100084879418),(1741,71335294344902343740719266),(1742,17047617648),(1743,1785983),(1744,2080986),(1745,139648849559677),(1746,17046978706),(1747,14093884489946221781047),(1748,986405430141468826),(1749,121508518387863),(1750,77077212341207866380173498),(1751,631421661544606689548570247354),(1752,9187518994583979081924),(1753,1067454278904684692),(1754,547233880191141913280371900569),(1755,136905372737737),(1756,1076465876877131958),(1757,77380661294718542264352950),(1758,77380661308241985597292726),(1759,279806791444515198704328040470),(1760,1004412130525642903),(1761,9372026958915654115383),(1762,77380661222659848177860758),(1763,8744603467186022228116),(1764,1117019716415799416),(1765,103915929772194),(1766,117108794171540),(1767,959366237238042777),(1768,815244452360806546),(1769,55617266225361277433315474),(1770,121510733455532),(1771,1071984270166835374),(1772,17047437436),(1773,8781695141206782714022),(1774,1603450795893104685),(1775,65804007091776245198062173915598422020),(1776,132507192090771),(1777,860282098304696475),(1778,7010609527555859259555),(1779,119861129748566),(1780,112163139592379),(1781,1153061707843092655),(1782,11806641322452408827960),(1783,129206442090659),(1784,6936804533563976655011),(1785,96718234970215894479085593),(1786,140204444623049),(1787,77379554481075716596400280),(1788,864791194214801465),(1789,136904768413865),(1790,136902688039081),(1791,136901614297225),(1792,19647332235249631598346276),(1793,8670969634721742938284),(1794,77682376290325531360313508),(1795,23477968368230956183476814981278135225273646538898),(1796,6936804533563976556697),(1797,9445881516148173267095),(1798,1080961228892078247),(1799,56826302738952798155849876),(1800,77078171666487937311948992),(1801,140203773452439),(1802,123709353722004),(1803,1080961229026295973),(1804,127008827957394),(1805,855784546662473897),(1806,1148547112495603902),(1807,594281343638898662748470952072),(1808,9408839389971127525527),(1809,77078171666480240596091070),(1810,71939609662749818309951638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389e005800d0f95 0x97a379c6f30db9 0x38a632b864f0426 0xaba70cce190b15) (w 0x99c16f837d16e2 0x8e40064e2b8fc2 0x2c3bf4e2d88be 0x38c622f82391c5f)) (q (w 0xc9a719c22b0ca9 0x2a642c34e3586ee 0x38c67168e309c6f 0x376a71cc33d0739) (w 0x9440ea4ddb8c42 0x38f62a284909c77 0x38fe24b8be1015d 0xaca720c02703a9))) (q (q (w 0x17346734e438062 0x30c1874e4595ee 0x3926062808a9c8f 0x26044fa853116e1) (w 0x39360c082969c97 0x1a72727c65b0525 0x10ec1aa4e518c2e 0x1541aa8e089ca7)) (q (w 0x18243058b709c13 0x306c5e384e69cab 0xf9409887409caf 0x319c14f829b044a) (w 0x15cc22487811316 0x8960c887891342 0x14941f2c00d1c5d 0x22b419b88de8e83)))) (q (q (q (w 0x24aa633c26b04ea 0x130c25889450a3e 0x396650486609c5f 0x6ea72dc6b11ae5) (w 0x12520ddc1750596 0x2140684e5d8a0e 0x360e69b8d829cbf 0x9a42e185e107f6)) (q (w 0x15420f89909cc3 0x398e3378ace9323 0x19bc1f24e6587ca 0x25f64be829a9ccf) (w 0x32aa734c6750e6d 0x39ae15a82bd055e 0x167c32e815b1c0d 0xc8418a81030d6a))) (q (q (w 0x106c13a800f09c6 0x39be338895a9cdb 0x25946134e7192a2 0x39ce44988a7114a) (w 0x19c447686bf1699 0xb3c61346bf980a 0x39d64ab88f312a6 0x2ac7388e730d7e)) (q (w 0xd6465685531b0a 0xe141e38421089a 0x13841bd86bb0a5e 0x74c10d46bf8a5e) (w 0xc840818d3900aa 0x5f45a78c1b07aa 0x39ce73988a89cef 0x14bc27084590d25))))) (q (q (q (q (w 0x2e7445d46bf8d7e 0x22cc46088bf117a 0x39ee33889469cf3 0x39f66f986cf0ebd) (w 0x247c48584c510c5 0x12b425988669cff 0x218425c890e9d03 0x381a73fce7f1d02)) (q (w 0x56c1eb86930b3e 0x138432e841b08b2 0x306c19083150206 0x1afc1bd8275001e) (w 0x19c44a846bf8a5e 0x1b8e371891a9d03 0x257c741c67712a5 0xa5417c80b09d0b))) (q (q (w 0x19bc4ae4e87851e 0x254433b895c9d13 0x251463a895c9d17 0x3a14746c66f18eb) (w 0x138429585211d1f 0x22aa748c6bf1402 0x95c7388e8d1cea 0x168c73b817b0436)) (q (w 0x108413a83c71392 0xf5c08180550942 0x3a4422a84df0836 0x1afc60d8321062a) (w 0x154c1d78e6c9ceb 0x11341eb8e750aa2 0x306c748841b09be 0x12b448d4e6d8d7e)))) (q (q (q (w 0x19c44aa4e75928a 0x24aa746c66f1cef 0x9d432e4e759cea 0x3a4e7468e849d23) (w 0x1afc1ac8e959402 0x3a660d981669d2f 0x3a6e48484bd10e5 0x3a764a483df1205)) (q (w 0x3a7e49484b51285 0x2ba74dce9b1255 0xeb41bb8bd91ad2 0x18c10d8265074e) (w 0x22b41d188c6874f 0x214440b8891129a 0x24a428e8942875b 0x7fc455451d92be))) (q (q (w 0x21344a5888f118a 0x3a8674681ff9026 0x12541d3caf1074d 0x154250840b0b3e) (w 0x138420d845507ae 0xc540818321001e 0x9d47368e971836 0x3a9674f89069d47)) (q (w 0x3a926f8c2fb1be1 0xe9c02a4ea79d1a 0x102c2cf83d5092a 0x115c2908a011d4e) (w 0x1afc0078ea30a56 0x306c18a81030642 0xe9e13a8e6d1d2e 0x2c466a82e3071d)))))) (q (q (q (q (q (w 0x1afe031828f052a 0x22446048a591159 0x1adc32a4c0992ba 0x2bc435f4e6d84be) (w 0x3c73683771d42 0x117c13a831100c6 0x138418a85210a5e 0x257a35fca0109ce)) (q (w 0x19bc4a54af19812 0x39b633b89509813 0x10dc2c7859d0d7d 0xd641ec805100a6) (w 0x1afe1d383c707b6 0xe9c35f859907b1 0x31fc0bf8d388d7f 0x53424a8b291ad2))) (q (q (w 0x2ca61c2805506f6 0x2ca474bc6a50aa1 0xf5c205859d0942 0x261420d8455089a) (w 0x2ca660d81030a5e 0x223a501ca030cc1 0x36047474ea18cde 0x30bc5014ea387ae)) (q (w 0x5a40bf8af11cda 0x3a8c2a886b11c0e 0x11341eb80550b3a 0xf1c270841b0842) (w 0x2ca40818321001e 0xe9c35f8c1b062a 0x39b617a8cfa9c0f 0x3a3a741c66f1d05)))) (q (q (q (w 0x14ac22b85211402 0x1afc1d38b291c0e 0x22940ba88888d7f 0x3a9a594c56b180e) (w 0x29fc5944c078b32 0x14845008c069c0f 0x10c44c284e10a56 0xe9c35f859907ae)) (q (w 0x1afe29784e4874f 0x364c603cbf71d09 0x41c35f84e508be 0xf6c1ac805100a6) (w 0xa3a35fc3a7001e 0x3842751c35505be 0x31744364ea786fe 0x236447788a7127e))) (q (q (w 0x162c0af865c9d53 0x229455a88989d57 0x2e72756c8a3113a 0x2b444a94eaf9682) (w 0x3ac65238b2895a3 0x255a759cc050acd 0x2b465238eb315a2 0x241449384b51281)) (q (w 0x31ac46e490592d2 0x25a608c81069283 0x2b4759c17f00a9 0x2502751c2711d46) (w 0x25a424a4eb597ee 0x1afc0078c1b1d6f 0xe2400643a7874e 0x237433f89528d7f))))) (q (q (q (q (w 0x38bc48d4eb9982e 0x8e411885c29c5f 0x3af633d88dc9d77 0x1446494ebf97ee) (w 0x324e00783db06b2 0x3b064488b3b11e9 0x3b0e00683871d25 0x37e43304ec59402)) (q (w 0x21be259886e9bf3 0x30144a985cd12ad 0xe9c1ac8ec4980b 0xe1c0064c939926) (w 0x3b1e0f681669d8b 0x395a764c275046a 0x324e649800f1d6e 0x324c75bc5611d75))) (q (q (w 0x3b2e15e8c269927 0x24a2766c6b90cd1 0x21c2767c9070976 0x3b464838929097a) (w 0x324e1d38c930019 0x324e64983a71d85 0x2d92761c66317dd 0x3adc6494ed3867a)) (q (w 0xf621d3c3a7001a 0x14c1ad4c9387fe 0x12c44894eb780a2 0x23cc3f6888e9dab) (w 0x24a276bc8dd1156 0x3b6e48c8ed98962 0x3b7648c84c31285 0x3b7e48484c11289)))) (q (q (q (w 0x21470c4ee19236 0x2044b44e19894e 0x3b8e16f87f892d3 0x2036005880d07b5) (w 0x3b9625884c711f1 0x23c24b5c96512d5 0x230e4b588c3056e 0x265a773cc570edd)) (q (w 0x130448f49978322 0x354e2ca8d52923f 0x248a774c7c11325 0x86a775c901096a) (w 0xd5c10d4eed830a 0x192c2ce86a7030a 0x3bc617c82909ddf 0x1382779c33d003d))) (q (q (w 0x19d446c4ef5978e 0x3be61ff83ee9def 0xca77dc0a500bd 0x129477ec4a10192) (w 0x14ac00587c09dff 0x3c0e5b0894c9e03 0x3c1646382bd1159 0x3c1e46d867512b5)) (q (w 0xa4a692cd251129 0x1845e34f0984ce 0x3c366118ace9e17 0x3c2c7498387130a) (w 0x3ae41d38e57020a 0x3c46031838a9e1f 0xa9e07882a701f1 0x2562789cc230f2d))))))) (q (q (q (q (q (q (w 0x24aa78ac9550b9e 0x15278bc909095e 0x29405183570436 0x3c6e1aa82949e33) (w 0x279e45b89e71101 0x23da694c3ab1a51 0x19ec4ae4a25944a 0x18ac40f4f1d91b6)) (q (w 0x3c7e25887ac8c57 0x3c864aa867112bd 0x99c16f8007051d 0x2cae1368b2a800f) (w 0x3c8e4ae8f050cc1 0x3c96005845716b9 0x3c9e4df8f0b09c1 0x364a025c04b0efd))) (q (q (w 0x139a794c2391856 0x364a406c359101a 0x138422f83db00a6 0x364e1ac8f29101a) (w 0x3c640c2859f1021 0x8ac11883810a46 0x257a795c0a51a22 0x3cbe46f8f2d8cea)) (q (w 0x2574798c66f12b5 0x27164e286609e67 0x3cac75a4f35915a 0x25a403f84e3094e) (w 0x107c02f83ff092a 0x3c3c6c98f29193e 0x25a424a4f2b874e 0x205279cc4e31e6f)))) (q (q (q (w 0x19d45674f3b8016 0x3c3c4c38f3d9b2e 0x3cfe1d38c611e56 0x3cfc0058f371835) (w 0x306e7958f0f1b26 0x139a5cfcb9f0015 0x18b26c9c5c50642 0x38c2795c5990b26)) (q (w 0x13846c986911a0a 0x3c3c1d3835916ba 0x38140084d059836 0x32fc2b585d302d2) (w 0x3cfe16186609c63 0x33640a68d690445 0x1a843318be30e72 0x3cfc3c78a810b3e))) (q (q (w 0x1d7c3ae86cf0f12 0x19742dc86931c62 0xe141bd8cab0f52 0xb42708361078e) (w 0xc7c70181eb009e 0x2b3c019802f0952 0x17c03084e3062a 0xe9c7878c1b137e)) (q (w 0x18464f8acf1b46 0xe9c4df84e100be 0x21ca6d1cd051836 0x19bc4958e31897e) (w 0x1ad42ce81ff1d12 0x3d061d689589d13 0x3d160ff8f438cde 0x37dc74485990b3e))))) (q (q (q (q (w 0x291405184a70a6e 0x101c6888d37092a 0x107c64f832b07fe 0x17c6c9865b020a) (w 0x8c41c18ebb1a02 0x18c11c8379070e 0xc4478783a7078e 0x3a266d18d051836)) (q (w 0x1d7c6b186cf0445 0x174c1d1856718ee 0x16642cf80110e72 0xd845678f3b0f1e) (w 0x20dc01286fd19b2 0x3be43f08c9f0992 0x148c655882f1b26 0xdec348852d0a5e))) (q (q (w 0x3c3c1d383c7070a 0x368c7448f250622 0x3692111cd051836 0x368c7448f25074e) (w 0xa52111c2231836 0x12c44ad43a79a6e 0x24a260dc9191252 0x3cea682c943096e)) (q (w 0x3a265bc8da3801a 0x252c4ab87e5111d 0x1f9646e88c511e6 0x38ca787c2df0521) (w 0xd541484e338472 0x3d2664884a09e8f 0x129a7a5c2230876 0x13642958f2916e2)))) (q (q (q (w 0x88c21d8c911e96 0x10ec1eb4f4b9d72 0x3d3e33a8d969e9b 0x236a7a8c3891e79) (w 0x31f44474f538cea 0x3d56462894b12b6 0x235446d8c7d10f1 0xad47aa8675115e)) (q (w 0x158402f8eef0ffa 0x8c41158ebb0caa 0x16742c7860706c2 0x30bc5f588f09eaf) (w 0x3d447ab838a9eb3 0x32ea7a8c60713be 0x1df47a88f578d4e 0x324430383db1baa))) (q (q (w 0x3ae47a684070876 0x1df479e4f518446 0x3d6c30e8f3c9eb7 0x225a7aec3891eb7) (w 0x36ea7afc337066a 0x22a6ddc4ff0d76 0x17c067865b09ba 0xe2c07c8ebb1e52)) (q (w 0x19d46964f61829a 0xcc43f24b9b9736 0x237447988ab1ec7 0x198c7b04b9b9736) (w 0x141c27f8c590d26 0x3d746dd8db91baa 0x36e41c08f5a9b73 0x3d2c21d8c911ea2)))))) (q (q (q (q (q (w 0x2a8c24784070816 0x36e61118eb91e9a 0x2cb26ddc2671dc5 0x2cb60f4800d0ac2) (w 0x3ad2771cbf511b9 0x14bc79e4db99b72 0x13647948eb51e97 0x36e675c82231b72)) (q (w 0x35ca7a8c2e31e11 0xb8c1474d738d52 0x132c25888629ebb 0x3d960b3805e9ec3) (w 0xea61d483ab0ab1 0x229a7b3c2390d25 0x4a414a4ead9d5a 0x140c02a4f69824e))) (q (q (w 0x2514634891a9ed7 0x3dbe1638c7c9edb 0x3dc645f85cf1181 0x170c2e384210c59) (w 0x3dd675d81eb1ee7 0xe9a7bbcaa30445 0x14b425043a784d2 0x3ac675887829ef3)) (q (w 0xc247bdc0f91021 0x26ec3304f7d8b3a 0x39c47c0cc051eff 0x3e1673988c31f07) (w 0x1ece71387b319b1 0x2cb42e1861d0016 0xe1c7be8f8503d6 0x2de27c3c37b070a)))) (q (q (q (w 0x3e457a8f591f02 0x168c18489af0af2 0x2d545f14f818cb6 0x1ee4523832b020a) (w 0xc2c6fc81d50f06 0x18743be47b98cb6 0x1ee43c7477d8a5e 0x2c5b88acf01e2)) (q (w 0x7ac59681b50efa 0x3df47c085971f0a 0xdec1c383a71f0e 0x3c23dcc3851ef2) (w 0xa44195830d1cbe 0x16747be82691f0b 0x9a40c08f849efb 0x6127c2c209042a))) (q (q (w 0x3dea7c0cf811d22 0x3df47c28f81039a 0x3de43dc82150412 0x32441eb840b080e) (w 0x3754247843b078e 0x141c0a68385070e 0x3ddc27f8db906f6 0x1dec43847b98446)) (q (w 0x3dee49488ab118a 0x14b47bc89e10d25 0xe3c77f8cde9efb 0x8240bf832b09b6) (w 0x9a469b8291074e 0x3c0266fc4ff1baa 0x1284780c52b001a 0x395421085c49f03))))) (q (q (q (q (w 0x3641578f8596e2 0xc3c74781eb165a 0x366137814d054e 0xe3a747c2750309) (w 0x38cc66f8f8101b2 0x141c27f8db90d6e 0x1ee47bb8dd5091e 0x163c203840b1922)) (q (w 0x366111843b07ae 0xcac26d88490951 0x9a41d38e6d0412 0x30b266fcdd50696) (w 0x3bb2745ce8b1d62 0x7fc74581eb165a 0x39b44084e8b8622 0x96c745826919be))) (q (q (w 0x3641bc83770696 0xf1c64883d70b1e 0x37542478db90876 0x88c7bb84ff0f72) (w 0x337e2ae8e9281b3 0x3a2e13785a30cba 0xcac082805f071d 0x34dc1d3820902fe)) (q (w 0x34041c74f8784d2 0x36474585a31d26 0x1f02745cdb90f72 0x3e2632e827704ea) (w 0x26044fa852b16e1 0x3a4c4cc8e649f17 0x3a2c1bc80d90b46 0xf5a06cc7b91b72)))) (q (q (q (w 0x13444384e8b8b3a 0x53415388109f1b 0x13fc28383831f02 0x30ac26c84a0854f) (w 0x3e3e6ea8f810472 0x3e464ac8b5512bd 0x262c7c8866f1929 0x32563c18781148e)) (q (w 0x325479186611e61 0x2dc067871b056a 0x17c0a684dd0116 0xd8474982391856) (w 0x158432d8f8f071e 0xa9c7c38e931eea 0xa9e27f8dd50a0e 0x158432d87490f81))) (q (q (w 0xd2c74981eb1eea 0x3d43624c959baa 0x73419583c11cbe 0x7ac7ba821b0cb6) (w 0xd2c12b8c951d26 0x102c2cb82a706ee 0x36e41e38c9107ae 0x3a2c3598dd5091e)) (q (w 0x13fc3dc843b01b2 0x171a06cc2231eee 0x19c44a742a783d6 0x32567bc89608f73) (w 0x3dde118822b0435 0x3a3a7c3c59907ad 0x5fc39a4e8f84d2 0x23b239ac269074e)))))))) (q (q (q (q (q (q (q (w 0x33d46ae86710046 0x3a4c1c2837b03fe 0x167c2c98c050e6a 0xf6c1eb848f1baa) (w 0x36e418884eb078e 0x88c21d80d91f0e 0x159c73e8c148e6b 0x31cc00880f10ba6)) (q (w 0x33645b88acf105e 0x1df40a68b2d0016 0x39f61b0838706f6 0x117c7c7ca7300c1) (w 0x3e4e2e282391e56 0x3d147cac3831cc9 0x108426e832b1a6e 0x3dd432d85611f26))) (q (q (w 0x167c2c981eb1cfa 0x123c6ea840b080e 0xf6c1eb84ff0a0e 0x36e418883c71922) (w 0x88c21d80d91f0e 0x148423040d98e6a 0x25242fe894e8447 0x17d42f8894688c3)) (q (w 0x2e0c450446188c2 0xb1c1b18f548bfb 0x256c44788c511e6 0x13fc551473591ba) (w 0x148c35285511707 0x39f600581069b73 0x19527a2c52f1d11 0x5d44554f5584aa)))) (q (q (q (w 0x23741b488f29eeb 0xf5c21d84e09f27 0x17446a44f97993e 0x22344ad88f11152) (w 0x2512446c8db12a2 0x3e664ae88f1899a 0x3d27cdc4070aa1 0x224a7cec7fd01a2)) (q (w 0xaca7cfc9651186 0x2dbe0058b6f0faa 0x217a0d6c1ad0565 0x22d27d0c8630976) (w 0x69c5b8437386e6 0x3e8e15682ab005e 0x157468f8c9f17f1 0x14b44824fa58b1e))) (q (q (w 0x3e5c7d4c5231f4f 0x28c1878fa29f57 0xf6c24a80a9015a 0x2f94159430f80a2) (w 0x20342e284e7045e 0x334721480d86b2 0x3bba721cd63014a 0x25a42738e430b7e)) (q (w 0x20341ea849500aa 0x261c32e8561061e 0x3eac1ff8f790b3a 0x3ae4303869500ca) (w 0x31443c7430f81b2 0x1e5c39c8737066a 0x9c41398c970ea2 0x194187880d84ce))))) (q (q (q (q (w 0x3ae47d5859d0c0e 0x325e1b18c7c861f 0x1ce439b878f0f42 0x3d64721c7430f52) (w 0x125405480ad0146 0xa52777c05107b6 0x139c0c18f5992d2 0xf6c1ac80531d6e)) (q (w 0x3eb46b188109f5b 0xc246b488109f5b 0x1584777814d1f5a 0xffc7bc840b0cba) (w 0x3e9418784071b72 0x36475c8fab0b3a 0x1e841618c969ddf 0x1ea439c87370f1e))) (q (q (w 0x58c24a80830e86 0x196c5fc85c306b2 0x3e9430386951dde 0xc3c2ce80d91d72) (w 0x200c44b430f9f56 0x2fa414e836310f6 0x225e35386949007 0x3ae430380d9061e)) (q (w 0x13646158b6e861f 0x2036303880d0e4e 0x31c463b8f5f18a1 0x2fa60058c731b2e) (w 0x2fa2628c0d90e4d 0x30ac104820b052a 0x1ffc26c865b0b8a 0x123c406873518a2)))) (q (q (q (w 0x181c5518dd51d16 0x101c3be80d91f4a 0xc3c21d8c9107ae 0xf5c2038f571d72) (w 0xc3c21d8aa31baa 0x139a187ceb90c0e 0x28c02f480d92d2 0x2b3a628c05503ea)) (q (w 0x391c0174be997d2 0x171a64bc2b30556 0x170a723c56103d2 0x1f02777c5611bde) (w 0x3ad27abc4a700fe 0xdbc457430f861e 0x82c14a4f5f9192 0x3eae22c8bc69f4b))) (q (q (w 0x27227d6cf371cad 0x230c7394faf84d6 0x3ec612883b89ce7 0xa3a7d9c66f11e5) (w 0x148c4b04fb58302 0x3ee61ac84e11f6f 0x3eee34e8fab09c1 0x3ef631181a30b15)) (q (w 0xaac15982ed104d 0x366a5b7cb6f0342 0xd6402985c71bde 0x366e2ae899907b6) (w 0x32a42b682d3150d 0x3c7443c8d25112a 0x207a2b6c94118d6 0x1a2c26485c3045e)))))) (q (q (q (q (q (w 0x3c762ae89991a3e 0x15b47d789c318c1 0x39422b6c5a30aba 0xffc2b68c619e3a) (w 0x3641e385a90b46 0x39f22b6ceb9061e 0x17046d480510c36 0x15746cd8c9f07ae)) (q (w 0x23526cdc5971332 0x187c7ad4f1d8cea 0x7942e14f5b8d3a 0x2d5477b4faf8c3e) (w 0x334666886869f7f 0x101c1ff80d91eb5 0x3ae42b68d9b0b42 0xbfc0a64f5b861e))) (q (q (w 0x59a7e0c0f101ea 0x3d6c75a4fc382f6 0x345aa80109eb7 0x3bbc02f4b55959e) (w 0x3f1e05488109f8b 0x59a5aac00b16a9 0x37bc0bd800d0336 0x204468888150ac2)) (q (w 0xf5424a8fc700aa 0x101c3be8f7912c2 0x15b46cd85a107fe 0x30aa7e4c30f1d72) (w 0x158479d8fcb8c3e 0x3f246ea865d09b2 0x101c3be8f7912c2 0x366c2d08f5b07fe)))) (q (q (q (w 0x3f261878eb90ada 0x3ebc7e6c00d1029 0x12547e3808300aa 0x3c1c7e4865b07aa) (w 0x101c3be8f7912c2 0x15b46cd85a107fe 0x3cea7e3c30f1d72 0x375426c8faf1c8e)) (q (w 0x3c1c7e4865b1f8e 0x3d6c203877d12c2 0xc3c2d083ff1ef2 0x15b675c856d1b36) (w 0x1e0c5238ebf1f21 0x3f1e33d88d49b37 0x17d47e4c67b11b1 0x15b475a4fcf9f8e))) (q (q (w 0x138479c83588adb 0x21627e8cb830a46 0x162a7e9c2bd05aa 0x157430d85c3045e) (w 0x147c2908ef91cca 0x3ae42b68fd11eb6 0x170411985c69fab 0x170c0f28c509faf)) (q (w 0x31467eb841f1dde 0x4942ad83b70d69 0x211c02f4fd9823e 0x7547ec805502f6) (w 0x8b46cd8661056a 0x3ccc24a8c51046e 0x211e7328fd7083e 0x314633d866f11b9))))) (q (q (q (q (w 0xf1c7eb884706b1 0x2e9a423ce651706 0x38bc15a80f51ec2 0x20345f28d9b0cc2) (w 0xf6c1ac805109ce 0x12fc42b4fd9878e 0x366c3308fd3113a 0x154125823b0342)) (q (w 0x29405185b90b7e 0xf5424a8d11101a 0x211c2b0805f1fb2 0x3ccc732840b080e) (w 0x147c7ea85a10b46 0x3641e38f5b0a42 0x3ae42b68fd11706 0x19fc4a8430f861e))) (q (q (w 0x211e18687f88adb 0xba44ec52d12c1 0x21bc48b4d9b80fe 0x15846cd486f924e) (w 0x207c50a8808922f 0x15b62b688da924f 0x234a379c6f302f1 0x17c0fa48db8cea)) (q (w 0x1ed27adc04f0202 0x30ec48747b5824a 0x9ac7214c3b9216 0x152721c2b50612) (w 0x19d44674fd19f5e 0x242c25f88609fa7 0x238a437c86f1ec2 0x3d86430887f187e)))) (q (q (q (w 0x138c273852f178d 0x3f6654c82b09fab 0x170c54c8f650c59 0x108429084e09ecb) (w 0x99c170828e9fb7 0x22b416788f49fbb 0x37be6f78f649fbf 0x1ec27f0c24d0435)) (q (w 0xdbc46447b18842 0x23541b488ea9fc7 0x234c27988cc9fcb 0x319446f4fe791ba) (w 0x3fa6042802e98cb 0x12a40a28be509c5 0x101c1ff851f0aa6 0xd54179828e9fd7))) (q (q (w 0x1f545b882b09fdb 0x44608883a09fdf 0x3e8466084bf11f1 0xaac07182b29983) (w 0x3e8628f84e081c7 0x3de45dd845d07e1 0x390e1368e429fe3 0x233a5ccc1911731)) (q (w 0x353a7f9c8cd0962 0x282c2734d4f8d42 0xa3c17e80b09feb 0x1a8c5264ff7852a) (w 0x3d8e7b188f29ff3 0x242e47c891f1215 0x19d44a1491f937a 0x5d450887ec937b))))))) (q (q (q (q (q (q (w 0x284644788f31156 0x26f64de86750d91 0x26f47fdc6751231 0x233425688ce937b) (w 0x26f64de8ffd91a6 0xc3c6498f791a9e 0x12f442d4fff81b2 0x99410d5001919e)) (q (w 0x400680088caa007 0x198c5ff87fd0e6d 0x17b42f7869511ae 0x159c523877715e6) (w 0x235446c8ca91192 0x56c3fc473790f2 0x99c1728f090cba 0xf1c33a8736a00b))) (q (q (w 0x2943cb47378b3e 0x401e7d6849517fe 0xafc38f8731021d 0x23145cc900986c6) (w 0x23cc803848f200a 0x250c4a58957111e 0x353c2cf873711ba 0x3fd440682908e6f)) (q (w 0x14421d8eb705f6 0x1cdc64f83d70b4a 0x14bc30a8e7c8e6f 0x327c0288da90d2a) (w 0x16647c3869f0e4e 0xcf41658a7c9feb 0x236444a88c91466 0x23433a88791a4a)))) (q (q (q (w 0x167c7fa8737092a 0x28cc4bb802294fb 0x236465488951192 0x29f427586751a4a) (w 0x3647ff8ff50e6e 0x23724bbc30f0b3e 0xf1c2cf89771422 0xc3c7ff8ff50e6e)) (q (w 0x203424a473781b2 0xf5c508c43b12ef 0x1972803cc9f14fb 0x34b444a500b8b72) (w 0x12e44384d2d8cea 0x250c807c929201b 0xbdc1758d2d2023 0x1cdc7bc876719a6))) (q (q (w 0x3fd480383ff0b3e 0x3641878d4f1ffe 0xf5c50883d88e6f 0xc3c39b8593193e) (w 0x23d467688c6861f 0x237c4a689591122 0x28464b48e568e6f 0x240c49284bd10d9)) (q (w 0x3ffe1878eb49feb 0x2cda39bc73712bd 0x23cc46290138bea 0x40564a58957111e) (w 0x18b280bc0630a6d 0x2642316c5c11fae 0x148c74b49918c0e 0x40660068f0c9d2f))))) (q (q (q (q (w 0x3e8a763cec70019 0x148c270501b85ca 0x407e74a8da4a03b 0x3ffc1ac8b5d203a) (w 0x36945028da2a03b 0x1e3c017805f00c2 0x408e244878ea043 0x3a4c80e8c931929)) (q (w 0x2d7480e90231402 0x272280ecfff06b2 0x353c80f502384d2 0x12b43e5502596ba) (w 0x244a813c7ad0f22 0x1a1c4cd902989e6 0x55c7fb502b8ce2 0x2bca816c269064a))) (q (q (w 0x255c4a988f30bde 0x1ddc815888f1296 0x159c3ae8a470f36 0x40b41978349180a) (w 0x3de4813502b9402 0x164c812902b1b4a 0x14480e85990b3e 0xf1c1ed83d91926)) (q (w 0x3ffc06c835916ba 0x98e13181d49927 0x3c9a649caa31925 0x7ac0f38da50a46) (w 0xf5469b8055064a 0x29405682690b42 0xc940f58e92a03b 0xf5474b8d3700aa)))) (q (q (q (w 0x40740568269080e 0xa2c0ea4e97892a 0x7b40cd8253064a 0x4096134817d001a) (w 0x1e3c3aa84bb0f95 0x3e5c7d08521204a 0x3a5c64f85a7004e 0x12540528d63203a)) (q (w 0x1d3425f87ca9d2f 0x78c0f38f8b0f1e 0xf5469b8055064a 0x2940568d6304d2) (w 0x3b1a7c5ce97092a 0x9a42af817d033e 0x3e5c29185211b4a 0x12540528f8b0b52))) (q (q (w 0x3647ff8c931d2e 0x408c660878e9f17 0x3e2c2c78c9f1f42 0x358c7ff80d91d2e) (w 0x33066498495014a 0x408469b8de500a9 0x9a42d083ff07aa 0x1e3c0c787909d2f)) (q (w 0x15419281e7031f 0x3a4a7c5c2691a6e 0x3a5c8128a01130a 0x10c41ea80270b4e) (w 0x2b40528cc11f16 0x324c06c8d63092a 0x12ec7134e979ffe 0x18402f87551fe2)))))) (q (q (q (q (q (w 0x358c74b818e9f17 0x33046498495014a 0x37243e08814831f 0x33040c787f30abe) (w 0x3ffc6498495014a 0x9a41a48e6c831f 0x1546f28da49983 0x372613483d51a6e)) (q (w 0x3ffc6e48c9f203d 0x29405680d91a9e 0x3726649818f195a 0x19740f381eb0ac5) (w 0xf5469b8055064a 0x266a74bc0ad04d2 0x280476886711dd6 0x1e44267874c9dd7))) (q (q (w 0x3fc4775901d8eaa 0x3bae24a80a51ac6 0x125474b8c9f1d2a 0x3ffc6498dc901b2) (w 0x406c42484a69d2b 0x264a80dc52b07e2 0x36a4775901b1d2a 0x3a5c64f83d71f2e)) (q (w 0x3ffc0c7826901b2 0x12540528d631b92 0x272480e4e959926 0x358c0528e950b26) (w 0x324c0c78269092a 0xe9a0c7cdc91ffe 0x123c6ea8d37179a 0x9a4649818f0876)))) (q (q (q (w 0xcb20c7cfff01b2 0x30944944bcd83e6 0x370e6e188c09927 0x18ae02f80610c55) (w 0x37264478a591155 0x309a74acf75111d 0x18400887711cd6 0x1d44018802f00be)) (q (w 0x70c11d4c278f1e 0x3a5e13a862a9cd7 0x32775c6770efd 0x3b1e2af8ec70352) (w 0x3b1a7bac4cb10d5 0x17c7a2501b84ea 0x407e291852d203b 0x157c0068623124d))) (q (q (w 0x14b42978ef9203e 0x157c7484ef99f76 0x116c22f858aa047 0x3be4811804aa04b) (w 0x3ffc06c8e57020a 0x22fc0ba866c8097 0x3be64a888a51112 0xfba815cb5d1b49)) (q (w 0x318430b83ff1776 0x1972630c99901b2 0x15746d2902d84ee 0x40be0258c611ffe) (w 0x40ba818cc9f2055 0x12c4cc8d01001a 0xac43d0404b9ffe 0xbc01882b5057a))))) (q (q (q (q (w 0x10c40818054a05f 0x407a819c4e109c6 0x3ffc7938c4f16ba 0x313c5ae87711dd6) (w 0x3e0a775cfff1e4e 0x5ec12581d5056a 0xf1c7dc83d500aa 0x14bc006819b0206)) (q (w 0x1527c1cfd51f76 0x3de47c149ad935a 0x168c2d0840b07fe 0x3ffc775804b01b2) (w 0x3ee606c8fba9f07 0x3d5630a86a71ea9 0x407e0ff86711df1 0xd7c127823b034e))) (q (q (w 0x7b4192832f1eaa 0xc441e38f450c2a 0x36e47ea810304ea 0xffc2038f791f72) (w 0x12c0c780d90b4e 0x36e67c18fff1dd6 0x7b40cd82530475 0x327c4c2800d0c2a)) (q (w 0x3647c18db90b3a 0x59a6dcceeb1ffe 0x3bae0ce82ab039a 0x15aa6dccdb91d25) (w 0x1e0c5238b291d2a 0x2572594ce711892 0x97c32a4f839c5e 0x1ce44fd8c489f73)))) (q (q (q (w 0x324fdc78f0ea2 0x27ec2b089a9183e 0x26fc4e6834b042a 0x3a3c320821a983f) (w 0x168c60f832514ea 0x108402580d9078e 0x3ffc70181eb09c2 0x2d5260fc18f1b72)) (q (w 0x2dbc4b58a87950e 0x34ac7bc8c7118ee 0x3d942b08da492d7 0x27341a5821512d6) (w 0x2a1a4b5c1eb137e 0x1e3c02f8a87a05e 0x25ac19282751b12 0x7ac6488c1f1d16))) (q (q (w 0x138c70184310842 0x3641e389bf09c2 0x36e40258fff031e 0x4146ad8f2492d7) (w 0x9d45e64c1f84ee 0x139c18d85c6979b 0x3f5613b8da49ecb 0x18b4817c4df064e)) (q (w 0xc5c02f8b00a06b 0x3c946d2431784ee 0x1ec418b832d03e2 0x2c067b284df179a) (w 0x27ec02a81451895 0x9dc0f58f571326 0xd641938329092a 0xf1c815843109be))))))))) (q (q (q (q (q (q (q (q (w 0x307c44b89fa9eaf 0x3641e38f570c0e 0x25ac6dc8fff031e 0x225e02585a707fe) (w 0x24125e2c2751789 0x3ea43bf4f578a46 0x10c45ae87970cde 0x2f1444b8e8b0b3a)) (q (w 0x25ac6dc8fff01b2 0xd3479289fa912f 0xcb40f581f100aa 0x40de7b284df1faa) (w 0x27ec0f5834d00a9 0x40dc3038c1f0b86 0x3d961e38f650862 0x2c4e32d84df1625))) (q (q (w 0xacc0ba866d0f41 0x1d44018802f0e72 0x196c5898b5d0f1e 0x2f327b2c32f1eca) (w 0x3d9281bca0109be 0x36e44b59037031e 0x3d9644b80d91ffe 0xc6c2e286071b49)) (q (w 0x3a2c2188b5d09ce 0x25ac81b88971eca 0x225e06c8fff1b72 0x9dc7b2c5232041) (w 0x40dc26f8327206a 0xffc06c8fff12d6 0x1ec402588970b42 0x3d9431650359b72)))) (q (q (q (w 0x40dc3d8903516ba 0x3647ff8db912d6 0x12c44b85a107fe 0x40842918da48c5b) (w 0x40dc3168b1316ba 0x3647ff8db912d6 0x12c44b85a107fe 0x148c60f90208c5b)) (q (w 0x2a1a3d8d0371602 0x1e3c3a8805f00c2 0x18b43d88b1316ba 0x40dc44b85a107fe) (w 0x63c06c83c712d6 0x12e6dc804b1ffe 0x12c7ff85992061 0x1ec634f8bd68c5b))) (q (q (w 0x3ffc5e2804b0c5a 0xc8c32e489781b2 0x40bc815496b8b8e 0x2a1e06c8fff178a) (w 0x34cc580c3a30e71 0x327c1938a630b3e 0x1bf4012831109be 0x1a8c131873897af)) (q (w 0x1e8434a83a30cc6 0xacc02081eb0b76 0x139c4b5865b064a 0x17c016879717ae) (w 0xc401780250dfa 0x307c3a180110ea2 0xc440c78a8718c2 0x3647ff8bc50096))))) (q (q (q (q (w 0x3cac64f4041912e 0x125426287ac84c7 0x198c6b480af0e9a 0x346c34b8791029a) (w 0x9bc25582631a9e 0x40c0f5832514ea 0x17c01680610066 0x13842718e03005e)) (q (w 0x3645e28041137e 0x1060258fff031e 0xc6c2e286070c59 0x3ffc2cc8c9f09ce) (w 0x1972131c0410096 0x2c4c64f8593062e 0x3ffc81b804b08ae 0x3ffc81b902b01b2))) (q (q (w 0xa1439c431b81b2 0x12d43aa859f092a 0x174c2b3875f0e32 0x443a88797204e) (w 0x14b460f87910f96 0x63c1e3831b1a9e 0x98c020832f0096 0x98e06c8fff206e)) (q (w 0x36942b08ec71bdd 0x10c47c384211ffe 0xa14805869c850b 0x138470189cd042a) (w 0x3640208263137e 0x32020c04b1ffe 0x14bc789827516d2 0x98e6278b5d1d26)))) (q (q (q (w 0x3c9c81982751bc9 0x1047ff80d904c6 0x313c5ae8f1284c7 0xc6e5a18e98850b) (w 0x21aa218c0411d25 0x2e3a2ddc9230966 0xc04720462d8d3e 0x14c1af8cd304a2)) (q (w 0x253a44bc3d70b4a 0x251c44488bf0746 0x19c445288451016 0x12545d780e303fe) (w 0x225e1e388970b3e 0xc0c33885bb1225 0x1a8c4fe876703fe 0xf64029859f06be))) (q (q (w 0x56c0b0889707b6 0x14b4006862d0cba 0xa144e484310a5e 0xc440c780d9078e) (w 0xc640818b5d0096 0x98c0208c4f09ce 0x12d4495404b9ffe 0x12c7dd8e9284c7)) (q (w 0x21ea020c0d90082 0x23f2025c2c3058e 0x8ea142c4c3098e 0x78c7f043d98342) (w 0x16ee69b83248863 0x241243dc2290435 0x3ef42d448978b1e 0x8bc119858a91fb)))))) (q (q (q (q (q (w 0x17342f88b56939b 0xedc0e3823a8be3 0x1dd447b41c784a2 0x19342ab4775850a) (w 0x3d62326c21b1c0a 0x1ed43d7411b8236 0x37a421880548f5f 0xc9411383b88863)) (q (w 0x9a41a482f711ef 0x2a1e814893c94eb 0x250c5b4c4c510e1 0x3d147744bd79232) (w 0xcb2630c7c100be 0x31826dcc27503ce 0x13fc6dc8cf104ee 0x10ec1ed84db1baa))) (q (q (w 0x318602080d91ffe 0x3e1a43dc22f10f5 0x31846f2c0410876 0x33c413b89929bdf) (w 0x1024c9cfff1b72 0x3644c94e419706 0x24a24c9c04109b6 0x264c6ea4e99896a)) (q (w 0x10ec1ed8e410082 0x33d434349938082 0x1e5c1d1874299eb 0x9437e87390022) (w 0xf5c2cf8d890f42 0x9a41378db904ee 0x10ec187831119e2 0x375463080d909b6)))) (q (q (q (w 0x264e6f789930082 0x264c6f7c59307ad 0x264e63080410876 0xf6a630c67111d9) (w 0x264e020843b1326 0x255a720cde90651 0x9dc7744ec79dee 0x37547ff8cf11b72)) (q (w 0x147c02084db01b2 0x2e624c9c9930a5a 0x264c1ed4f139382 0x86a4c9c0410876) (w 0x33c2795c25b1bd2 0x171c26e8db91faa 0x1843d94f459baa 0x3a3c13a82770862))) (q (q (w 0x79c40a878e9eb3 0x3d641938325020a 0x3647ff8e8b1bd2 0x13fc6ea85070876) (w 0x4144fd4f598082 0x3d1432d856119e2 0x3c2a4fdcdd503d6 0x13a46dc8cf104ee)) (q (w 0x3a2c4fd8b289e17 0x3641e38fff031e 0x63e7ac80410876 0x27ee019802f0951) (w 0x2ca648084cd1279 0x63a745c2a71d25 0x1044c9843b1e92 0x33c418b8328831f))))) (q (q (q (q (w 0x7ac26e84211b72 0x4146d24317854e 0xc5c32d856119e2 0x66c7e143179baa) (w 0xc5e18b8e929eb3 0x10406c818f1ffe 0x13747208e22831f 0x13fc6ea81eb054e)) (q (w 0x3e1e6d18c709ecb 0x63c06c89930e4d 0x33c408290209f7b 0x37547b2865b0ac2) (w 0x37a47114f6589fe 0x408413a81e7064a 0x3ffc7b28f0b020a 0x3640c78c911f7a))) (q (q (w 0x13fc6ea89930876 0x37966f2818f8082 0xe9c13482090b75 0x379406c83168b77) (w 0xa4a18bcfff0082 0x1bf45804de58302 0x7fc0088743004a 0x362413782771a66)) (q (w 0x2c061888db919e2 0x9437e83a30f41 0x2b3c41b8c7717c6 0x25ac7238fef18e6) (w 0x4141888d2b0efa 0xc8c02f900292d7 0xc6674782750632 0x7fc3438e070f31)))) (q (q (q (w 0x79c192832f055a 0x301418c865d0ac6 0x53407c896b104e 0x167c580810509ba) (w 0x16ec1eb840b080e 0x141c27583c70622 0x1c9c27f8dd5091e 0x36434b86a30cc6)) (q (w 0x10ec64884a1062e 0xc3c0c789930082 0x3b544a8418f862e 0x34dc1348ff6861f) (w 0xc3e1878922862f 0x306c18cc6751fe5 0x25ae6058c648647 0xf6a43dc87b0361))) (q (q (w 0x63e020843b031e 0x102580c1eb1e89 0x13fc44b4c0b9546 0x10421d8c910942) (w 0x225e6058993031e 0x196c2ae855f184d 0x13a408288971d16 0x375424785bb078e)) (q (w 0x264c020843b01b2 0x2c022ddcc0b031e 0x13746788f0b0cb6 0x3646058dd50b76) (w 0x16ee75a80411326 0x2d8c5c184a11f0d 0x361c0208eb90876 0x394434e86210afe))))))) (q (q (q (q (q (q (w 0x3640c789930b76 0x10421d8dee81b3 0x1fe2020c18f01b2 0x3dbc39c40d985ee) (w 0x16ee3d087430f1e 0x31f244bc21506bd 0x32ec02a499385b2 0x302e0298cdc9603)) (q (w 0x21c2613ccf11ba9 0x13fc2484cdd85ba 0x30065b88c009b13 0x35126f7c5011ed5) (w 0x9bc6994d458c16 0x389c25d87549a67 0x31c2703c00d0016 0xbd47044e8b8016))) (q (q (w 0x3c2e6f785549c13 0x37bc09484330a29 0x33c419384e91baa 0x255a7a2c105137e) (w 0x21727b2c9531662 0x366c24b4f6b996e 0x3ef66ea84989f0f 0x323a4c2770e91)) (q (w 0xe0c0064fc38476 0xc9c26d87269fab 0x3ffe2978d709fc3 0x20dc6388f6f18e5) (w 0x31c61b083871956 0xd7a792cf25137d 0x10945ae50038206 0xe1c0058c70a043)))) (q (q (q (w 0x37542714c71870a 0x40a62798944a04f 0x369a71ac26f1c69 0x252c46288f30bea) (w 0x2312815cd9d0cde 0x9d42dd502f857a 0x3904195874906c2 0x16de6f484e70b6e)) (q (w 0x1f7a818c4ff1ac5 0x2b47de503382ba 0x226415e88b29f7b 0x228415e88baa06b) (w 0x13a42818be4a06f 0x12944258bf309c2 0x13a281cc4a1188a 0x69c7b9503b823a))) (q (q (w 0x248a3efc7df2066 0x25bc4084ed59daa 0xba819c9611ee7 0x147c251503d8186) (w 0x24f461e8634a07f 0x2b7c49d4c3d929e 0x2412820c8ff1292 0x12c44725039a072)) (q (w 0x19ec466504391c6 0x411e0528498a08b 0x1e92824ce2b0771 0x37bc2a847a582ea) (w 0x342e27f8d0aa097 0xa0a826c1170291 0x6340b88ddf196a 0x1e244d08a4b14b2))))) (q (q (q (q (w 0x1e0c523856b0796 0x6360ba82d30cc2 0x8f43b68ddd0bbd 0x80477345df85a6) (w 0x6342ff85df06e2 0x743c686cf1496 0x10ac3c489a10e12 0x1e0c523856b14b2)) (q (w 0x6360ba82d30cc2 0x8061e885db0acd 0x63a2edc20900e5 0x11022efc3c7163e) (w 0xb4c631476d883e 0xa42bb48219042 0x41437e40298056 0x20a41978bc5064e))) (q (q (w 0x1ac1b083690742 0x1404220402b80da 0x152414c5e1083e 0x7041928b1f83d6) (w 0x318e1aa826706ee 0x51602a81451e15 0x1ac40a285e31975 0x3dac458414588f6)) (q (w 0x1ac015839e996b 0x1824824402b80da 0xb7c1aa81450c82 0x99c015882d0d62) (w 0x1a40de8191104a 0x10b42b3402b80da 0x60c312829480d3 0xc945e2832703d6)))) (q (q (q (w 0xd847c982691a6e 0x18243058ace885b 0x19bc76e4145828a 0x32477789fa8c83) (w 0x209625084a507ce 0xf9c71586271f45 0x219a416c2df04ce 0x21c265dc8bb188a)) (q (w 0x412a6efc8c5188a 0x395441285e30c86 0x20a2412c47b1492 0x3b62414c5e10082) (w 0x10b463e88c5104a 0x18bc337818d1156 0x29ac23d88290b56 0x26840148783148e))) (q (q (w 0x2e9c33083930f12 0x20a40158820904b 0x40c58f402b88f6 0x38ae1938821864a) (w 0x20a4337814511e5 0xac412814588f6 0x1e243848e930b4e 0xae330878d0d9e)) (q (w 0xc9463e83831189 0x7c469b8269085a 0x19bc0c68acf1156 0x291c53585ab1d7e) (w 0x1e244d080290f06 0x18bc5d383930cc2 0x10b6337884c831b 0x9541bc85490779)))))) (q (q (q (q (q (w 0x2b3c3588de90c16 0xef675f866f11e6 0xd5413488211305 0x20861fd8b008a93) (w 0x1484216818d0779 0x169c23d88290056 0x14841de402b9d26 0x20a401582d9028a)) (q (w 0x190474985a708f6 0x516324840e8057 0x318c1b08c7d1189 0xac750418d8a92) (w 0x107c23b84408057 0x152663588d2877b 0x15c2412c4dd0655 0x10ac3b74829888a))) (q (q (w 0x9fc0b8856b0676 0x2cec3c18a471496 0x31ca535ca5905b2 0xac6044b018016) (w 0x7ac41285c48057 0x128428e48259baa 0x26845294c638a2e 0xf54282844098fb)) (q (w 0x39562f0841f08ee 0x38aa76cc0411b11 0x3e32773c2691a6e 0x3a545354f0b92de) (w 0x223c4798f0b1156 0x19bc4ce87d9109a 0x33740c64a6b8b56 0x44c1a3418d92de)))) (q (q (q (w 0x3774141827f0856 0x1e0c5238a4b0ad6 0x3a541698a590cc2 0x2134447818d1156) (w 0x3afc33d866f0fb2 0x39543178a6b0726 0xac76c80410b4e 0x32b2089cc091d26)) (q (w 0x12520c6c55b023e 0x16da1a3cdd5015a 0x10ae081834d1c6a 0x16de44a8a5910f1) (w 0x29ac62489c70bbd 0x37542e585b70856 0x37540c6834718d6 0x178c321864507f6))) (q (q (w 0xac72a862f0226 0x380a015c5a71d26 0x4143c741139baa 0xf8a215ca01031b) (w 0x9dc7a243e38bfe 0x2f1420f8de88bff 0x9d44d44a6b9402 0x7c400549a98ac2)) (q (w 0x41413b8a29065a 0x1e3e4d4878e99bb 0x86a015c02b1e61 0x28926eec1eb0302) (w 0x9646ee4a259dca 0x131c48c4ddd869e 0xac2ce866f120e 0x9a46c180549c6b))))) (q (q (q (q (w 0x3b9608184e89b07 0x15469b8127052d 0x360c20f85c69e17 0x3dae20f8a009e8b) (w 0x232a7c9cdef1c05 0x3142524fa38cea 0x7a410d504993f6 0x25bc5f941e982f6)) (q (w 0x40d4266903697e7 0x3bba81ac6612072 0x1ea441790378c16 0x3da40e68290a073) (w 0x40dc00641cd824e 0xa3a81bc5610f86 0x412e1a7818104d2 0x138a5f9cd8917e5))) (q (q (w 0x13a2827c49312d2 0x178c6ee442b8856 0x414604f8e489bbb 0x38aa71ace351e61) (w 0x9bc1bb90539bd2 0x415e3378906a0ab 0x2fca82cc02b0b3a 0x2ef282dca7f0bbe)) (q (w 0x12ec4948fa11096 0xac2ce866f09fe 0x250a015d0591c6a 0xac82c866f099a) (w 0x3e8464f8d888057 0x3f4c4944e3589fe 0x1f1e13887c6a0b3 0x2712015c02b1e61)))) (q (q (q (w 0x2c248164f31811a 0xfec3058c2aa0bb 0x41860f18324a0bf 0xc9a220c0410881) (w 0x283c27750638462 0x1d243bf50658ad6 0xcaa833c1eb18b2 0x182c1f2506984ea)) (q (w 0xfec833860920d7 0x1d22833c5031bde 0x40dc1f2877f03e2 0x1dfc2108a72a0db) (w 0x3262837d03720da 0x251483785e30226 0x131c48d506fa0ce 0x16747ef890920b6))) (q (q (w 0x25743c28ec10cc2 0x41bc46f505b8056 0x257c4ae8f210cea 0x41c61fd9036a0df) (w 0x7cc13a832b0206 0x3a34839c9bf0efe 0x2fdc015906f12be 0x2242837c02b12be)) (q (w 0x9fc48481750b3a 0x19843c18a4b098e 0x1dfa83ac8ad1fbe 0x34dc2198a0114e6) (w 0x255409483fb20ea 0x29ce4af832f0ce2 0x1dfa83ac4b11255 0x255483bc9bf206e)))))))) (q (q (q (q (q (q (q (w 0x40a283cc95f0ce2 0x172c10c86871f26 0x257448d8a7320f2 0x257c197867112aa) (w 0x414723877e94e7 0x41ac32a4e4789ba 0x391c274842108fa 0x9fc0ba88910b3a)) (q (w 0x178c02984ff0d6e 0x257c33889550226 0x257433087831496 0xd3c4568fdf20ee) (w 0x29cc08985e30422 0xcbc338895512ba 0x1e648378bf712be 0x29ce015895f20b6))) (q (q (w 0x3a32814c4c31289 0x3d1282dc95f20ce 0x55e0c1815b02ae 0xac4ae905b2051) (w 0xd2c6f790289e8b 0xac539895d1e8a 0x5ec747832a9e8b 0x1d247958e470efe)) (q (w 0x3a341a585e303d6 0x3d1448d8dd50a0a 0x5ee015895f14e6 0x37a43bf85e11ed5) (w 0x5ec74689bf20e6 0x5ee015895f14e6 0x2fda539cdb3031d 0x5ee015895f02f6)))) (q (q (q (w 0x22b2723cd891f05 0x1344439896f166a 0x177c72389451c5e 0xb643c18a471496) (w 0x5ec4ae88f51d82 0x391e015889112be 0x13fc62581471c61 0x257428f892b1c5e)) (q (w 0x391c01585a702f6 0x5ec0158f829c63 0x3b0626888729d1f 0x41b2795c9451982) (w 0x172c6f48c750a56 0x22b45788a591caa 0x391c7188e8f1e56 0xac448817b12ba))) (q (q (w 0xac4af8bf70b4e 0x24ac25d895c95e3 0x5ec2ce89090a3e 0x17120bdcaf10056) (w 0x23c263dc65518f6 0x2bc42ce890902f6 0x3a1a015c02b12ba 0x34dc0c081eb0e92)) (q (w 0x9a428185011bde 0x15847648bc482f7 0x36941a781811cca 0x5ec4df8e031fb6) (w 0x24a2478ce8302f7 0x11d42a84af18cde 0x26fc6d24e318a02 0x391e0c0817d1bde))))) (q (q (q (q (w 0x168a0bdc17b1d25 0x21c2478c02b11e2 0xa42743c85b0cea 0x3afa747c11f0242) (w 0xf7425048f191e2 0x1e244d08d9d14ce 0x32dc16788569e57 0x132c4b28f9f196a)) (q (w 0x25967998f2b0cc2 0x259465ac4b115e1 0x23c45d3802b1e66 0x32d45d348f19812) (w 0x23c679988f10a3e 0x259627f8f9b1b11 0x124405684071bed 0x37de27f9031195a))) (q (q (w 0xe0c1378b6f0659 0x3a0c3cf81f12056 0x2b3c5a68ebf0f02 0x37dc33788f31156) (w 0x259428b851f0a42 0x3ccc2d085a311e2 0x2312478c02b0d6a 0x861b0836f0042)) (q (w 0x259679988f10c81 0x2bc4055803b18d9 0x40ac251851c98db 0x7ac17087490196) (w 0x128e089904b069e 0x128c28b80210d11 0xf740c582691d06 0x299c5328ebd12de)))) (q (q (q (w 0x291c4d0879f0bbe 0x23cc3c187890f02 0x8633789570bea 0xad44628c6d10e1) (w 0x198479f84d1096e 0x19bc4a188f30042 0x15840f98eea8043 0x128e1378cdd0f82)) (q (w 0xd8425184b715e1 0x3a0c631902b0d12 0x1e7c5338ebd07ba 0x2d343c487811342) (w 0x250c2fa80211156 0x3024337895711e6 0x16842d188f112ca 0x59a010c02b1e66))) (q (q (w 0xaf414e44a383e6 0x36247238fea8a3b 0x23c627f8c551fda 0x1bb24b2c3d51b11) (w 0xbcc33d88dd1c8e 0x32d428b84a098db 0x1e244d08a6707ba 0x2e9c33789571e66)) (q (w 0x66c71d4cb58056 0xaf463688aa9c77 0x21c4636ccb7118a 0x32d43308edb0996) (w 0x8479985a3174e 0x2e9e28b802b0cde 0x291c65ac5df1b11 0x12fc5784eeb8f06)))))) (q (q (q (q (q (w 0x259481888f110e2 0x154c2038d889e57 0x22ac16a8871028e 0x13fc77586611e56) (w 0x16842d18517174e 0xac33780211e66 0x12c47758918974f 0x299c1ee8bbd15e2)) (q (w 0x3bae4ab87891342 0x22aa636c51f18d9 0x132c16a89191e56 0x31b628f8c6d10e2) (w 0x2dc4795c1a101c5 0x3afc1b08fdb04de 0x3d1627f86891d06 0x3d143d18a7f1969))) (q (q (w 0x3e407b82bd118a 0x358c0a3803b1156 0x3b6c25f84ff10e2 0x198415a8c6d15e2) (w 0x255c2fa8ba71dd6 0x3ccc2d085a30cde 0x23c25d3c0210056 0x2e9c60448f192ca)) (q (w 0x358c7298e6c92cb 0x3e344a14ba792de 0x31545d34c098cde 0x19063208c09174f) (w 0x268453383dd18c5 0x231415e86610f12 0x3114337894b1156 0x172c5004c638a2e)))) (q (q (q (w 0x118c5a88da50c6a 0x3afc1b0840f19ba 0x299c34483dd1d06 0x28dc4d0879f0bbe) (w 0x1e0c3c48781148e 0x19bc4a585f50076 0x25943208d9d18c6 0x168c2d08f330042)) (q (w 0x214c56744638056 0x231462280c70a56 0x22ac2318661057a 0x844b286410cde) (w 0x302401585a31e66 0x3412010c9651e66 0x29cc6ea44638cde 0x19066b180ab12de))) (q (q (w 0x2594799802108c5 0x37dc0bd88de8043 0x257c2d186b50cea 0xac2d0851f0042) (w 0xbcc3768bf682f7 0x28cc0b485a302f6 0x844af8959148e 0x122c3a7417b8056)) (q (w 0x8c4e28429022a 0x214447a8fdf067a 0x2f22231c8ad0fba 0x271463381f306c2) (w 0x23405b8d9b053a 0x3e407b88c71e0a 0xbfc0a3803b196e 0x327450b448b915a))))) (q (q (q (q (w 0x21cc265891b09fe 0x237c2318e930916 0x5ec456867502ee 0x16842d184d50a3e) (w 0x288c29c85d31e66 0x28cc7c887811316 0x177c4af802b12b2 0x5de0108783148e)) (q (w 0x246a0bdc4b11235 0x5dc49584b11b12 0x3ccc3c18a470bbe 0x32dc83a41778042) (w 0x37dc46388731236 0x1ad47ef8f3f05b6 0x3352231c66111ea 0x40c47178bf71c8e))) (q (q (w 0x5dc231895f0b46 0xac2d08f330042 0x246c28f88f08917 0x21cc25f84cb1256) (w 0x5dc23185a30916 0xac2d08f330042 0x9bc79583e48917 0x3a4c5fb8fdb06ee)) (q (w 0x24ac258891b09fe 0x51c01d8cb701f2 0x22b479182d510e6 0x198415a84630916) (w 0x3ccc2d185a102ee 0x5de010895f0056 0x246a231cdb31ba9 0x168c17c84c30c82)))) (q (q (q (w 0x5dc4a2802b1e66 0x25147998ec10042 0x246a245c02102ee 0x13ac27989c5156e) (w 0x291c51185df0046 0x3f7c5a6833d0f06 0x3ccc47a848b115a 0xac4ac895f0ba6)) (q (w 0x122e0108177128a 0x246c7608cc117ed 0x25144af8f330986 0x41413b90508c83) (w 0xa6c1b087d68d6b 0x15cc4638f050bda 0x9d40b3818b033a 0x1dfa3cfc56103e6))) (q (q (w 0x1fac08947dd8d6a 0x1e7c3ee8c7491e3 0x19d40b488df1d26 0x291c4d0898b1466) (w 0x246c3c187890f02 0x168c24586410986 0x257c4a68177128a 0x840158f3312b2)) (q (w 0x14ac42983e48fbb 0x3c8c63a8c45018e 0x168c24586410fba 0xae010802b02ee) (w 0x3374514837907c9 0x3b02245c77f020a 0x840bb89450056 0x120420740219e66))))))) (q (q (q (w 0x234c26188cc8057 0x15c45d5863482ef 0x1d5c52389ed0eee 0x24f2320c5f50ad2) (w 0x7ac3a447dd8cee 0x1344265890e92cb 0x2184261886694e7 0xb6c3304ab794e6)) (q (w 0x2f2663f84949757 0x1dfa00cc0910031 0x64c2b9409192ca 0x15cc10e86368327) (w 0x8764d08a370bf2 0x2d1a054c0a90929 0x30260108b478c0e 0x1f0404e81051c91))) (q (q (w 0x4122631c2692066 0x378c2744c678a5a 0x15846314c6d8d1e 0x1040108f691322) (w 0x3024605815704d2 0x14b465d4c638b3a 0x198426189610096 0x11dc5c78fb8993b)) (q (w 0x3da460586070a2a 0x27402f4cbb84d2 0x60c2e2829503ea 0xd6c32d8561083e) (w 0x302c30389910a2a 0x1b67 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,130306960498860),(3,7859231815839407055012),(4,136905372475561),(5,13825851539),(6,13825851555),(8,131952268165232),(9,130870389374329168530317337),(10,213310087823369),(11,14647093112288856678418),(12,210470662604424519480112185350),(13,23891640325),(14,108209781791902498289950756),(15,34156139193601260115107881),(16,1144050660432199899),(17,14020088505352482988085),(18,10872832007),(19,13423018121),(20,24025817095),(21,594278926303858354391889772680),(22,10872832137),(23,10872873106),(24,11208507538),(25,13355991186),(28,12396644407632502292552),(30,11275534473),(31,13423149193),(32,129758010237125),(33,15089778950057228369924),(34,1616823056242884630),(35,4612172457769041305641),(36,819753550150434983),(37,864783495552507959),(38,11437553318590417379366),(42,13691617436),(44,14942214005766452543494),(45,7859128224800700661913),(46,11363577188362450542617),(47,11745378450),(48,13892862098),(50,1148550412104114359),(51,15168102581),(52,195719311499332),(55,2292152470062705267505270049783812),(56,569516497928940579173858312344),(57,94569476980901),(58,810737553594581141),(59,968374537346662553),(62,1950072933779144723),(71,11363464596172608577555),(72,628944572429396222943446712446),(76,140203773452487),(84,120960574529689),(87,810733705035423890),(88,954848893111279762),(89,954869236425367636),(90,954862087519273109),(101,100065759912082),(102,117657945956498),(103,117659959230615),(104,117659959222418),(107,1076486766054400162),(108,75262753529472518376931476),(113,7010587004609114611861),(135,3568458183078651660585481173626081272599601193),(136,96717496956335008839499805),(137,8670969634171584471212),(141,6863004044820049256594),(155,77379554490082915851141272),(156,16118471665027722502496899308154044420),(157,1148548761762881719),(162,77682376290332679863828616),(164,105563922071704),(165,123156108116120),(166,123158188531868),(167,67707262354329159890903190),(171,584378731015118026148848926885),(184,1387144422915153961),(185,75262569062031781549850772),(187,1008922877246775354),(188,10773132750418941878306),(189,1144030862041358423),(193,94569275629730),(194,98967322140834),(195,98967590576290),(196,98967590600869),(198,9150571451693541843064),(199,1062977620600905925),(201,1612349146650763299),(204,10847144907794660253730),(213,1040435979809480854),(214,8523251546600273993878),(215,819750800968704162),(216,1035923583082487970),(217,1035927981531660455),(218,1035927981531652258),(221,10920765254751643549704),(224,58337607614451320251367581),(227,4827790424065085954034364730122400),(230,70428083300208976743178397),(232,101716705083529),(244,71335294173751263377039523),(255,69519950053424308047872058),(256,195721459048525),(258,5030565002197725974164590453653668),(270,1914091971288031279),(272,1396146674501804054),(273,71939388288306286689861830),(274,513162924587730232592473645744402760515588),(286,14351918195407746891782),(287,7932969249239876427929),(289,10920765256401179451430),(292,11215908654132681343016),(303,864788446912544936),(304,1080961229026328744),(305,1144031961552789577),(306,1080969475564880040),(322,123158725075029),(323,136905372541121),(339,8707921672961711890605),(391,1117021364811366506),(395,616558220159672806966648078482),(396,963886880973103225),(397,4665513814261491080986081644282019),(401,1117010369560658041),(409,123709890928812),(412,96725429056287803458363437),(415,96718677764131257546375213),(419,986405428530610333),(426,112163139592373),(427,105565801365684),(428,14228742341),(430,96721112662291393035018265),(441,7822239212209657339963),(442,2292187139033561434403867447132166),(465,2535581006037317224051904484605958),(466,9482495752530923241638),(467,918837140468826260),(468,8302034746648737341625),(470,5152301546758361939615233331830842),(478,596758434229871182594478514372),(482,1878041731241902147),(486,195721458982985),(489,11953868503918762827842),(491,13691846853),(492,71938096854073946102120617),(493,14228750533),(497,1612358492499927119),(498,139651802579070),(503,117661570236615),(504,126457663258823),(505,126458200178887),(509,132507057873052),(533,614089594779875513642119553144),(534,1040401),(536,71334150498142738969821340),(544,71335220530913798463791306),(549,129661352860747545828737094),(560,1080992568865448047),(561,71637009259452786955165844),(563,1148520721666203814),(565,93696436957034982704324649),(574,1008921229322191048),(575,77380107905923623541080224),(576,1080987069898670284),(577,1080987069898670280),(580,1008922875636367481),(581,628944572429517823432860123262),(582,968380035307593881),(593,71032730672951778725888163),(612,1148547113099509926),(631,11363487116369903132708),(632,1008926177526521949),(646,123160135155924),(647,1144046262788374758),(653,11363757335096391540756),(654,11437526295343385714710),(676,139653010636896),(694,136355146842232),(730,11363757335096324431908),(731,6862999535719977680954),(733,74961887138128417256521790),(748,13577366650333440778285),(749,11476992165),(750,1711436584052072493),(751,1603409575885365445),(754,16108069098),(755,11437553315291949621286),(760,4685981960310501318729),(766,6490925728341436736077993987776564),(767,999919526551707795),(776,1085494518957334697),(786,112161730027669),(787,968378385838825619),(789,76775645036653654744252562),(790,1148554810351902895),(800,497711138175970394670338203684),(806,328071418664018911568961816552117491761312),(812,77380144848943669944123561),(822,544968543952085028),(830,14631256171),(845,1148550411030372527),(858,8080642295315207233683),(862,14351864145614343290884),(863,1148531167496429731),(864,14499438098204019703812),(865,1541621601013594069809542570573828),(866,123160134688920),(867,15089787958356128956422),(868,117656066465877),(869,1896097360766238773),(870,1616897273345007654),(871,3547457),(872,11437981243018859446327),(875,3252489),(876,14315015698961427202052),(877,14499483139698522718212),(878,14610163604140780027908),(879,1860000941231734803),(880,3186983),(881,139653681938516),(882,1715904447135522836),(883,14610172612439680614406),(884,1396207697464320022),(885,3219749),(886,869297544769216676),(887,3219805),(888,8191345281055881330840),(889,1541591888941272553707278082113540),(890,3514649),(892,3350823),(893,10872832005),(894,10872832017),(896,113945870671121725149085725),(899,3449129),(900,3481897),(901,3547433),(905,3449141),(906,15532721495754548740121),(908,3547445),(909,7416419872882147139732),(911,3449143),(913,3547447),(914,9408839380075791401135),(915,1148550411768807614),(916,4058770141606411051078),(917,119857640259674),(922,74961887183174310477234300),(923,628946083992517124700882927742),(924,92369849565224),(926,3219781),(928,9371959421970586910846),(929,126454710026342),(932,986391685037899923),(933,3416405),(934,89070643593240),(935,1947341606001797778061369811271684),(936,98966919331892),(937,3514721),(938,109962035609672),(940,7859218298442515480729),(941,28254445676),(942,3481957),(944,1896075923175432265),(946,981901275388715101),(947,140204444229816),(950,71335294317890093301997764),(951,2515296122368746694291070814126084),(952,128653733281898),(954,123159531028601),(957,11437373172956055117849),(958,9408897943914786971846),(959,139648849559678),(962,3449209),(963,1071985919434211494),(967,74962182524736473165611128),(968,123156175143008),(969,3456780219553411529659257967432839583640895492),(970,13577312604387119996969),(971,10872832124),(975,3992255382879719201501507852915831866611671143),(976,100066430959670),(978,1603350194001715241),(980,105563989098560),(981,1148547112294277310),(982,116559105376340),(983,77380439803184168037425298),(984,1148554810352296126),(985,74961665921335612344123538),(986,9445602264932790018197),(987,102266259726501),(988,131957099831408),(989,9187518980837935972488),(991,119860593516741),(992,14429733010),(993,8892393622247847977167),(994,15906439365),(995,855785096552456355),(997,117658617004118),(998,995399983804268701),(999,8781708649255677542556),(1001,77682892866741631346016448),(1002,13825851559),(1003,71939757254703061325463722),(1005,49186790655222219092404538427870412841),(1006,128657893875808),(1007,42207857228854686786719678551595221159),(1008,13825990823),(1009,11474167581912007639088),(1010,594280739175997867031117398076),(1012,96717644530287597978984473),(1013,1071985919098699949),(1014,1387144423317872681),(1015,136904701452472),(1017,15168135349),(1018,8670974137771211972808),(1020,6789217068525479542932),(1022,959367887847751827),(1023,71939757254721205549359317),(1025,51513832294247402641476130524245721110),(1027,8855509141299683492042),(1028,1071983720075116690),(1030,990912328102264981),(1031,1117015867252965428),(1032,136354475983000),(1034,1008923975147995257),(1036,123159664853113),(1038,7859114700806605160595),(1039,1071983720075477166),(1040,633898146676455121517207363740),(1041,1153061708312879291),(1042,4827797864400186610034670829002930),(1043,117658147291287),(1044,1612349146651041871),(1045,8781695141208057782446),(1046,7933005284634569138357),(1047,113262583988288),(1049,116560715817044),(1051,126457663045734),(1052,1044948926493917320),(1054,119860593279066),(1056,127008827916394),(1057,1148550412104114363),(1059,5030513005693503166717893411012756),(1060,100065961246871),(1061,126457461932231),(1063,1148521271623344298),(1065,869295345141883030),(1079,136353804877976),(1085,584377218714082317750443999394),(1094,74962034757126900019429496),(1099,864795044384907420),(1102,9408956493459728589012),(1121,9150449851756030926901),(1133,123157785583712),(1144,589330491430671611160809783483),(1147,633883637795520634162293129391),(1150,5172628539734807906794770336891055),(1154,136354475983048),(1157,1008923978503880790),(1163,129207851212949),(1167,123159665344712),(1171,8781690634858309140626),(1184,17047175292),(1200,136354475983060),(1201,123159665344633),(1202,8670956106328527184019),(1203,864791196093849657),(1204,12483518613),(1205,9371810782839703068731),(1206,7859141737249454194841),(1207,117111143178393),(1208,117111143178387),(1209,118210789040281),(1210,196825936879654),(1211,990912328840593594),(1212,14462598659850004201478),(1213,2089303612203088261587729672962052),(1214,421967250374600801396880600072947041959940),(1215,9408956493459728531663),(1216,127008492937417),(1217,869299194237984922),(1218,1148538865957069002),(1219,1148547112361484495),(1220,227056533954630),(1221,3383607),(1222,1697891148137685014),(1223,1697891148137685030),(1224,77077913389546309835653276),(1225,4464575972337619755049),(1226,3800344561398210437140),(1227,13208377722364716572713),(1228,1062978720179642575),(1229,15033917536),(1230,15033426016),(1231,15033172059),(1232,3481959),(1233,17047486560),(1234,9408681751339450286230),(1235,1878118146360385572),(1236,1071985916682657955),(1237,140754200109225),(1238,74961665921332865108639900),(1239,15772475570),(1240,8781713157805590405283),(1241,215420307399721715249061240852),(1242,11437445230550160171049),(1243,8781708649257825312970),(1244,11437373172956122243097),(1245,25300926532),(1246,123159665344698),(1247,999920078253678739),(1248,2941239),(1249,15168086163),(1250,544968544019193876),(1251,3088741),(1252,15503605923),(1253,23892369444),(1254,1040455772025512107),(1255,2941225),(1256,13245014472893621649444),(1257,34156213151715989725290537),(1258,1067474072664383642),(1259,8855491124152259960928),(1260,15705309280),(1261,1603350194404630601),(1262,1697925786579411017),(1263,1148554810352320734),(1264,16040648895),(1265,1071985917487964323),(1266,1085495069048692899),(1267,767592345487589822659620749368),(1268,140204444491960),(1269,3136275288292529184809),(1270,3383655),(1271,140754602934335),(1272,31132422646974139901181972),(1273,11363757331797856657444),(1274,127008023060630),(1275,1121496924677259414),(1276,9408852905719489896608),(1277,122060220416146),(1278,140754200043703),(1279,1153058409375342775),(1280,1062978718233223331),(1281,66525017341988),(1282,1148538315932745878),(1283,36574175502958527894716457),(1284,3088743),(1285,102266595147931),(1286,1067476271821963420),(1287,2924853),(1288,8634067138823836876949),(1289,136904768397481),(1290,1071983718196175011),(1291,1013431976647631002),(1292,77380144655277889508679840),(1293,140202833797270),(1294,1400655222199984169),(1295,1153058409375342773),(1296,136904768757953),(1297,3416445),(1298,117661972889721),(1299,1058467972921286810),(1300,1058466323385409690),(1301,1914090321684652073),(1302,544996034964029478),(1303,233653133688870),(1304,869297544769233046),(1305,195721459277860),(1306,136902688022697),(1307,3481969),(1308,544992184458739750),(1309,20871847992),(1310,2629943),(1311,120960574922953),(1312,1040453574143320214),(1313,140754200436937),(1314,100065759912085),(1315,3416421),(1316,123709756727446),(1317,3416373),(1318,140754200043701),(1319,2629941),(1320,140754199961781),(1321,196825936937063),(1322,140754200436967),(1323,136354475966551),(1324,66527701671977),(1325,8892402627248079429833),(1326,1153061707843354831),(1327,1153061707843297487),(1328,2924841),(1329,1148521271623344282),(1330,1612358493171146790),(1331,1612358493171146822),(1332,13577312605487772573765),(1333,71335294313372198815359139),(1334,140202431144086),(1335,8080529691030267969683),(1336,136904768413877),(1337,123159530381337),(1338,77380439803184168775884975),(1339,66801010733996155004666020),(1340,1612349146651091017),(1341,6973698021711395790996),(1342,8080633282069511315642),(1343,3449189),(1344,1148554810352296158),(1345,140754199945369),(1346,16712007737),(1347,8634085149369223168093),(1348,927845988789764150),(1349,129208119943349),(1350,8892375605650315206863),(1351,999917328669417622),(1352,6789226075724801400982),(1353,70124486727690471777525896),(1354,28455149624),(1355,2531625),(1356,16040706215),(1357,8301904120816382165128),(1358,1153061707239137463),(1359,77380661380308926490812592),(1360,1148550411902787771),(1361,14832795845),(1362,9408708772937214533798),(1363,8781695141208057569443),(1364,1153058407294771353),(1365,70126220762173494508462216),(1366,100067571859607),(1367,20737523748),(1368,11363577191111565156377),(1369,70125113957525223174865049),(1370,13208377722364716834889),(1371,123159530635385),(1372,72543445248124793991643189),(1373,1148554810150887646),(1374,1044951675273003144),(1375,89464679908407982143356964),(1376,1603343596932210761),(1377,11363487115820214427684),(1378,11806208973589176557600),(1379,11363464596172608610329),(1380,96717644530285399425548319),(1381,4169459615997910188102),(1382,34156213174254881401921609),(1383,13825851516),(1384,229264282435652),(1385,14630748267),(1386,14630748219),(1387,1612345296145539113),(1388,11437274092115052650518),(1389,93694961046369001632358425),(1390,13577312604388260913200),(1391,13577312605488510935113),(1392,1153061708111528111),(1393,28253716516),(1394,8634076146023695745178),(1395,66527701696548),(1396,8302039254097527685247),(1397,1153058409375244457),(1398,140754602934383),(1399,96718234826097957221507104),(1400,14362337366),(1401,13577312605488510672937),(1402,77078171666487937311948987),(1403,1603343596931948585),(1404,1387190602604912681),(1405,936859236566106183),(1406,89464679908407982143356936),(1407,1153061708111790287),(1408,113261375979560),(1409,1153061708111732943),(1410,209464213282857),(1411,69520245219352135603650710),(1412,128658297348243),(1413,1612349146650828835),(1414,7932924203346387214472),(1415,1153061708111470767),(1416,1531305793096949828),(1417,71032767728592055201939643),(1418,3449191),(1419,1612349146650828841),(1420,34154552760098472675680297),(1421,9187518998432739565704),(1422,41376886793488085464959554867162308762),(1423,1058458075168858268),(1424,136904768413849),(1425,1148550411903025342),(1426,195720317935657),(1427,128658296758419),(1428,1053965471529771114),(1429,959370086870974611),(1430,8707921669111542030499),(1431,2555858464789129534723152861593606),(1432,1612350796187099206),(1433,74962256302719313584382120),(1434,11363757335096391540777),(1435,4685968447310448222249),(1436,7859141737248246145160),(1437,206716306726953),(1438,864795044384964757),(1439,855787295844245658),(1440,3023207),(1441,15168135351),(1442,7010591510958326538409),(1443,1148550411903049947),(1444,94569275646117),(1445,1121500773102297254),(1446,206716306726965),(1447,1008928377020252357),(1448,131956429430987),(1449,8855446083757605028049),(1450,1603413422565081156),(1451,4169459615997507575881),(1452,1153061708312830135),(1453,1711436585461579836),(1454,990912328102273171),(1455,140754199847065),(1456,4058770141606545268804),(1457,70730351788226115544768659),(1458,486421748863377449),(1459,1657393389933281360),(1460,83571206004821),(1461,1396220891603853334),(1462,9187442420744721719442),(1463,64685132263725575643144347),(1464,13825851543),(1465,11437526296993122934806),(1466,70730351788226115544473747),(1467,96718677692073663307112473),(1468,9408956492909703970936),(1469,128657222451259),(1470,8670992153819391287450),(1471,136905372475573),(1472,136905372786881),(1473,123709890977989),(1474,140754200436905),(1475,140204444623017),(1476,1008916280176713786),(1477,8302039254095380144290),(1478,1153061708312830127),(1479,1153061708514156719),(1480,140204444623079),(1481,128657491050555),(1482,140204444623080),(1483,93698835407627660078546982),(1484,11437445232199628939305),(1485,72544035543945052127920296),(1486,111225787599529900138831945),(1487,8670969634721742831763),(1488,17047388244),(1489,923343489412268188),(1490,767592345487454656394670039081),(1491,968391030826508441),(1492,8265136757100646998196),(1493,206716306726937),(1494,1153058407294894249),(1495,851279295821291666),(1496,1616854396015837264),(1497,15705210964),(1498,1387190602873372725),(1499,905298297328558149),(1500,119860995530836),(1501,1148548761561784510),(1502,123709756727494),(1503,96717644530288698296016921),(1504,136902688047273),(1505,855787295844245674),(1506,1058450378654703779),(1507,128656686538949),(1508,990909028090732696),(1509,140202632265839),(1510,1058450378587398298),(1511,7416419872882147139734),(1512,855787295844130979),(1513,119859250700378),(1514,8597191662327154942121),(1515,123159530635388),(1516,1121502422638174372),(1517,1153061707440644286),(1518,14631256189),(1519,140754602934471),(1520,14295793821),(1521,1080993118420090992),(1522,102265051635863),(1523,8043600154838470156311),(1524,74961001739458772284588200),(1525,819747501359243321),(1526,6936804533563573993620),(1527,103366442524835),(1528,7859249836836194402440),(1529,9150571465989743476917),(1530,139650460000314),(1531,17047175293),(1532,9482711950605160300746),(1533,11437274093764252966950),(1534,15168086179),(1535,15772065955),(1536,8486502191234996043950),(1537,108208232837426736717086790),(1538,16108044397),(1539,17047568570),(1540,74962293205224557809246427),(1541,123160135106733),(1542,128657491206234),(1543,15705260157),(1544,126458804224199),(1545,106389051217826614904102937),(1546,113261375848472),(1547,15704998013),(1548,71939757146614470708412578),(1549,136353804877948),(1550,105565599539264),(1551,77077691974570931257827475),(1552,7859182271295569412253),(1553,128653733281917),(1554,128657222770774),(1555,66801232166983733471494298),(1556,1044957722989633672),(1557,8781713157803979694253),(1558,1693453527530406009),(1559,864790095776915513),(1560,195720317820963),(1561,140754200043673),(1562,140754200355017),(1563,140754199961753),(1564,11437553315291949621270),(1565,1008923978503880788),(1566,911196413097301902847384584298),(1567,96718234970215894344867865),(1568,7932955736791659724953),(1569,8670825501388973662362),(1570,122060220588185),(1571,1878118146360385577),(1572,1693459025088544889),(1573,8892344074403931758752),(1574,1085496718383702214),(1575,128657827389637),(1576,1523839),(1577,1657386792662081613),(1578,14429888691),(1579,11363577191111296720925),(1580,1071986469458256035),(1581,1445688469493293076),(1582,29319587364915352709799961),(1583,8781695141206178521257),(1584,128655746375744),(1585,22655962939691023344358718244489065872557656678553),(1586,9371810782839703584831),(1587,1148538315932450969),(1588,1143997876692328533),(1589,2080827),(1590,636378257294269630332454396066),(1591,8523364146486831153298),(1592,77078171621434346637320360),(1593,927837192025423912),(1594,1144050659828088958),(1595,113261778681908),(1596,792319407653467451461401509913),(1597,42540184515162581979670905412962877610),(1598,233659576467559),(1599,98966449619093),(1600,855785096552505507),(1601,10920724722354997215240),(1602,15772041379),(1603,15772082339),(1604,11806208975238511042597),(1605,96717644530288698228908057),(1606,96718751479049958145302553),(1607,15168102547),(1608,128106796474565),(1609,15705227350),(1610,9408956493459460096198),(1611,5030513008111428601936143814279330),(1612,1144030862041358433),(1613,563016477834649641),(1614,511827054022049338282089242101194670383128),(1615,13624737989),(1616,96717644530288697490612249),(1617,999917326991294613),(1618,136905372786872),(1619,8191259697812104462400),(1620,1080966173539803194),(1621,113261912899638),(1622,123709756711060),(1623,1049462422531268756),(1624,136904298733751),(1625,136904298733721),(1626,13135131245653316559061),(1627,1013430327111508121),(1628,1013431426488434778),(1629,191585237978142130587981887252073130954376315235795108),(1630,810733705035440277),(1631,195727835439212),(1632,959372836052836505),(1633,1035950524271755414),(1634,8892389116999288766630),(1635,1153061708312879279),(1636,1153061707843117231),(1637,206724830036024),(1638,8560194582591139291289),(1639,12396711969873451384904),(1640,14020606462192798892092),(1641,140204444229785),(1642,869297544567750809),(1643,102266662002740),(1644,123159128162400),(1645,15033409632),(1646,8670956121172135600275),(1647,17047544035),(1648,71032693923598063117959320),(1649,7890624882221308542132586534797318),(1650,3023205),(1651,13171484235866900537385),(1652,231454445838377),(1653,8560244127685135638664),(1654,37783101291024319775170601),(1655,8781695141208057569449),(1656,855786745484386458),(1657,306277763768557604),(1658,563009333223784508),(1659,14765694997),(1660,633900564638729786918658711745),(1661,7859159753297432559769),(1662,195720317935661),(1663,136905372786913),(1664,1062978720179380399),(1665,999919527357005970),(1666,123159664623737),(1667,8781690634858376290470),(1668,136904701313193),(1669,77380144799411771832705225),(1670,7859159754946901352601),(1671,1080952980809687149),(1672,120960574496915),(1673,1724175665335251888982071854546948),(1674,139650191564854),(1675,136901614280841),(1676,136904701288617),(1677,1148554809076883643),(1678,9187528014428490023111),(1679,1153061708111863998),(1680,67706930276891641863372936),(1681,69521462839582734962688136),(1682,837768498012176421),(1683,136904298733749),(1684,8302034753245807108281),(1685,1148547112495440047),(1686,72544035516921255206125693),(1687,911217564834510601242796285999),(1688,544994932298260521),(1689,12550823990),(1690,140754199945385),(1691,112162871140533),(1692,918837140670292132),(1693,11437274092114985525270),(1694,1080995314088116392),(1695,11437553318590484504614),(1696,14631059602),(1697,69520023853916902279889046),(1698,8892393622247847714991),(1699,7121298999197572677802),(1700,486424497843773481),(1701,64684652522266773322612857),(1702,128657693196491),(1703,1148554809278423230),(1704,10872832107),(1705,5050909321196418182810300444950690),(1706,1860017436120891414),(1707,1121528811856863416),(1708,544996034964021289),(1709,9408897926320587399322),(1710,128654941069364),(1711,70126184003807081819349128),(1712,1144045709878091958),(1713,120960574726297),(1714,4058770141606545367113),(1715,12080635956),(1716,7896035225945421062280),(1717,17047126068),(1718,8781695141208057634991),(1719,633897843965326331745513603272),(1720,1153061708514443471),(1721,9408852909567780593817),(1722,2256065416017525220485614090073118354050607751473861279748),(1723,12080078900),(1724,486421748796268585),(1725,88255385108873683681992741),(1726,9408767324130752495668),(1727,64684947769262690423537817),(1728,122060220784841),(1729,8080592741425252499626),(1730,105563922038933),(1731,1148544913472209071),(1732,123709756711108),(1733,9187550532427431878822),(1734,119860459299015),(1735,131956026589296),(1736,860289794953273506),(1737,589330793994158900944882360507),(1738,5192928280801351725911869157114012),(1739,113262181335098),(1740,837753100084879418),(1741,10872873109),(1742,17047617648),(1743,1785983),(1744,2080986),(1745,1008923978101014649),(1746,17046978706),(1747,14093884489946221781047),(1748,986405430141468826),(1749,121508518387863),(1750,77077212341207866380173498),(1751,631421661544606689548570247354),(1752,9187518994583979081924),(1753,190835670270142817800264584400969848656673774815641753),(1754,547233880191141913280371900569),(1755,136905372737737),(1756,855786745148760218),(1757,7121267470700773654676),(1758,77380661308241985597292726),(1759,279806791444515198704328040470),(1760,1004412130525642903),(1761,9372026958920352137279),(1762,77380661222659848177860758),(1763,8744603467186022228116),(1764,810740300225912940),(1765,103915929772194),(1766,117108794171540),(1767,959366237238042777),(1768,815244452360806546),(1769,55617266225361277433315474),(1770,121510733455532),(1771,1071984270166835374),(1772,17047437436),(1773,9408884439712907468966),(1774,8892389092256921264297),(1775,999917323098177560),(1776,132507192090771),(1778,6789217068525815144596),(1779,119861129748566),(1780,112163139592379),(1781,1153061707843092655),(1782,11806641322452408827960),(1783,123709890977964),(1784,9187325324955051434147),(1785,96718234970215894479085593),(1786,140204444623049),(1788,1693459025222631545),(1789,136904768413865),(1790,136902688039081),(1791,136901614297225),(1792,19647332235249631598346276),(1793,8670969634721742938284),(1794,77682376290325531360313508),(1795,963883583378145401),(1796,7527140876319328665753),(1797,9445881516148173267095),(1798,1080961228892078247),(1799,56826302738952798155849876),(1800,77078171666487937311948992),(1801,140203773452439),(1802,123709353722004),(1803,1080961229026295973),(1804,8781690628810458054811),(1805,855784546662473897),(1806,1148547112495603902),(1807,594281343638898662748470952072),(1808,9408839389971127525527),(1809,77078171666480240596091070),(1810,71939609662749818309951638),(1811,117661570023510),(1812,633898146676441610717519790248),(1813,71032472495102539003814066),(1814,131406606360739),(1815,9371950412572107194489),(1816,9445746397715937992905),(1817,9445818463005819003055),(1818,1013430327111753928),(1819,8818588629355476926662),(1820,96718677547956825762471968),(1821,58337459986447837324140680),(1822,1157548814259364036),(1823,959374484850278546),(1824,7527140881267734954138),(1825,5030607092158987903628991025012904),(1826,4169459615445604016169),(1829,1148544913002537134),(1830,6936804533563641110676),(1831,1022418282630906004),(1832,1148547113099706558),(1834,8892389109851255054537),(1835,1053963273782206618),(1836,24093073464),(1837,8892344075503913148569),(1838,120410818715796),(1839,117659959255191),(1840,596759038692808011505621967018),(1841,13825851519),(1842,17047339182),(1843,139651802579069),(1844,102265454215293),(1845,589329885639389040764133908645),(1846,7859182273494592667801),(1847,16643981419),(1848,16644915320),(1849,614090803668666511792611557433),(1850,1144037465017450622),(1851,139653681234045),(1852,7464521016093318657190533075542070),(1853,128658296512614),(1854,927843789497925787),(1855,123159665344664),(1856,136355146342520),(1858,17047568508),(1859,12483493912),(1860,631424381701505815357054107822),(1861,136353267695736),(1862,17047568509),(1863,828761849185181853),(1864,15168135331),(1865,2081002),(1866,98967321804837),(1867,628946084140266739666594979986),(1868,117656066465865),(1869,1144031966519296126),(1870,8855473093253559672903),(1871,123159664623689),(1872,11275329576),(1873,64382827035356422594650261),(1874,123159665246332),(1875,631424382291869182459486134455),(1876,4868332960049303093139618782683198),(1877,1071983720075411619),(1878,886437612311621326649788104756),(1879,108505704505396984495743049),(1880,13909898972857128427588),(1881,918833840860192924),(1882,2080954),(1883,112712828297402),(1884,1917114),(1885,1062978719843868847),(1886,12483289212),(1887,17047175295),(1888,1143997876692525153),(1889,9482747978299647369379),(1890,1148531167496462499),(1891,16107651184),(1892,8338788611661627687075),(1893,4464621031424040296501),(1894,9372067517708096766136),(1895,117661166960761),(1896,117661167190140),(1897,4612172442925030350889),(1898,1053959974776938602),(1899,11364059142800201285756),(1900,1062977620265361621),(1901,117661972267129),(1902,123159530406009),(1903,1144037464077221973),(1904,1144037464883134590),(1905,17047175226),(1906,999919527357014173),(1907,8670956115124821647541),(1908,1144037465621020818),(1910,584364524697841972512619298978),(1911,1071986469458526371),(1912,6936791021115222990996),(1913,37783101313542318113333289),(1914,8634076146574323990725),(1915,131953878605936),(1916,74962034712087604405026876),(1917,959366238177607829),(1918,999917327058485399),(1919,122060220588194),(1920,122610245099694),(1921,628943057840675982739585441860),(1922,9371765743541136859193),(1923,16644522104),(1924,828762948898160788),(1925,66800678647564632935727268),(1926,1053955574180626578),(1927,7121289989799294681236),(1928,932350688801276086),(1929,13245226151423164997673),(1930,9372026982006338330733),(1931,1144031966519083093),(1932,39216546534038167387220785825888510099),(1933,7527140876319328600212),(1934,126456320467046),(1935,954852191243280471),(1936,17047568510),(1937,13873095594086592053374),(1938,990912327095533715),(1939,70730351792736861527957666),(1940,8707921659766834151599),(1942,17046683707),(1943,17047175294),(1944,671102868958674997),(1945,17047683192),(1946,76773430940915565561577492),(1947,120960574767259),(1948,999920078253891770),(1949,8265105228603512340601),(1950,13825949870),(1951,206716306726967),(1952,5152326320066331323638861588832314),(1953,628946083992472085405134463034),(1955,7527140877968797483156),(1956,1049460773398085829),(1957,1148540515224338606),(1958,14832697541),(1959,113262181335165),(1960,824258248618221716),(1961,136351925117048),(1962,9408924974858399916207),(1963,9408956492909704298696),(1964,68310876637341842926805155),(1965,8080511667834591617179),(1966,6936800029964349243545),(1967,7084387493899240202298),(1968,6490896017779829669019916712968252),(1969,4868347815329774526718913725030453),(1970,13208949749337790668870),(1971,1153061707239121071),(1972,995395035397914781),(1973,8707921669113622519971),(1974,1144037464882741374),(1975,544992183921860649),(1976,8855491097757337100342),(1977,9150593984538508558517),(1978,1053925883809448021),(1979,8707723493685574607012),(1980,140202431144134),(1981,93699647046351407157313598),(1982,1153061707037991103),(1983,66527701794872),(1984,120410953269422),(1986,72846488553450519318053015),(1987,117111143022743),(1988,15168364731),(1989,631418941350746510050834137209),(1991,8191340770858446053538),(1993,8670983146620136677548),(1994,1144027567869092023),(1995,122060489162949),(1996,1144050659827368009),(1998,4340963073255496175081492915060872),(1999,9150449851756031451193),(2000,1013430877136019658),(2001,109963646050376),(2002,6678523090535762395284),(2003,9408956493459728589000),(2004,1148554259388391624),(2005,131407344656581),(2006,8634067138824910708922),(2007,9408902456311715061933),(2008,77378373754336014710988969),(2009,12885942336),(2010,6936804533563976687785),(2011,9408956492909704298708),(2013,77077655076579184211435710),(2014,8080633278769701159069),(2015,1603413421222502468),(2016,67706081600561812188856456),(2017,71938687181409501863788707),(2018,8781713157804248129682),(2019,126456320483430),(2020,131953878622320),(2021,9408902456310104449197),(2022,8265105228603512209529),(2023,1080990366889402479),(2024,77077728922105571733528732),(2025,117660227444822),(2026,927846539149631651),(2027,1062978719843958959),(2028,8818471513222358163606),(2029,1058469622255935695),(2030,846777347407683748),(2031,9371810779537410564153),(2032,5172611206458194951224564121034930),(2033,7084387463658375430199),(2034,8486367067297953923135),(2035,1008922877246545978),(2036,10872905879),(2039,927845989192491182),(2040,9408875425917119824062),(2041,963886880973070394),(2042,1080981571736109168),(2043,616558219569349973360910762130),(2044,140204444229813),(2045,14227767355),(2046,1008923978503766074),(2047,1153061708514418895),(2048,963880283903557690),(2049,66195773024908397774209179),(2050,1121496924677275796),(2051,986405429805883578),(2052,423352640342439435601632133959858642149417),(2053,131407411765426),(2054,83571206004823),(2055,117657945735265),(2056,123159664853116),(2057,4685981958109330333737),(2058,72544035543942852164706428),(2059,1144037465621446831),(2060,128656686301330),(2061,1040444776170946723),(2062,631424381701505815357053747346),(2063,5030617007163949876531875398778938),(2064,70730278001249820706562195),(2065,15503679651),(2066,1040455773703495846),(2067,999919528095088794),(2068,1144037459111125077),(2070,15168135315),(2071,819723310022991925),(2072,1013430326977274009),(2073,1117015867253096629),(2074,62478746408992877749258183447957373049),(2075,1085497268340744355),(2076,72846488553443373700235328),(2077,999920628009615517),(2078,100616186830999),(2079,1013430327111630998),(2080,911196412949727950257708171366),(2081,963886881375723584),(2082,116560715833428),(2083,990909029164687507),(2084,122060220416153),(2085,842274297536159913),(2086,105563922063512),(2087,8191345281055881461946),(2089,71032472495104188405473458),(2090,8670956115125022974135),(2091,13422813256),(2092,14362820694),(2094,128658297020563),(2095,8892389100502855819420),(2096,7010609527555859275949),(2097,6936818042713390014618),(2098,2509049960989318357028),(2100,846779545692692634),(2104,1085496717510729884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c2b081831ed1 0x1cc72182949bc7 0x2fb41718de30b86 0x181c6d981270252) (w 0x30240108c631816 0x2eec6914bed8b3a 0x107c2e28c6d0e4e 0x181c4c885150ac2)) (q (w 0xf460580410042 0xc32631c6490b3a 0x4740948f0b14c6 0x55c65d8c6300a2) (w 0x36ce2ce8c0b0042 0x318c6cac41f1b29 0x318e60580210a2a 0xc3439386bf1b21))) (q (q (w 0x170403984d9052e 0x4a46f187c30b86 0x2fb46d98c63024e 0x302c01086070b3a) (w 0x31401740739812 0x1eac0058f8a97db 0x33626fbc9910ac2 0x31b47ff8c1509a2)) (q (w 0x107c2e281f11bee 0x181c4c885150ac2 0x196c0e64df79816 0x1cc14241cd8252) (w 0x1eac5b840739812 0x274082808b03e2 0x107c3d685c518da 0x181c4c885150ac2)))) (q (q (q (w 0x1eb2142c2691816 0x3da41424e438016 0x9a40ab8db31976 0x842ce8675119a) (w 0x1cc48c8c091816 0x2e3c7ff8e4282af 0x302c4c882850ac2 0x32ee7628e42850b)) (q (w 0x7347158d5b0f86 0x9a4028811d0252 0x7341428df6839b 0x55c2d38675119a) (w 0x302401080731232 0x1a6426d898280e7 0x365428a415786f6 0x40dc0c141cd9816))) (q (q (w 0xa163538a19052e 0x136434c90371b21 0x28646f185c30b82 0x55c0e681290246) (w 0x181c0398c0b0d4e 0x264a039cc090042 0x1ea439c87a106c2 0x2594715884f0e86)) (q (w 0x14c62c81eb069e 0x15401082690c0e 0x1cc02085a7077a 0x364c324869482af) (w 0x181c02a841f0eda 0x37740ab41cd8082 0x55e0398021039a 0x356c0f98f250911))))) (q (q (q (q (w 0x14402781031b06 0x3024010826902ae 0x39a43cb415780e6 0x264e63389608913) (w 0x12226c1c0211812 0x1f0c7d78d938016 0x15462c8d829b67 0x10403985a7077a)) (q (w 0x12226c1c0210c0e 0x377617c8e4f013a 0x181c62c81811b66 0x107c4068ef09b67) (w 0x264402a835b0cb6 0x1cc0108d831b66 0x30440a2480d82ae 0x8439386951776))) (q (q (w 0x304644e84e2828b 0x2036604880d156d 0x211a4c9c9930041 0x122400580a10712) (w 0x169c4c9803d028a 0x377406741458042 0x1a3c11d8e1b0386 0x16fc005825318f6)) (q (w 0x138c273808b0a5a 0x167424480a10202 0x196c2b08987028a 0x10460480210c0e) (w 0x2860ab880d00e6 0x302481b8f5b1821 0x2842e1815700e6 0x28640680210c0e)))) (q (q (q (w 0x181c41084031929 0xef401086a71812 0x28402080730b4e 0x29c0a08284828b) (w 0x51455b804f05ea 0x1cc2d383bd06aa 0x8460480a10082 0x55e6ca8054828b)) (q (w 0xd4c6d9814b1431 0x70e3538aa102ae 0x70c028898708f9 0x5142ce825d0caa) (w 0x181c03980a10d4e 0x1a4a039cc090042 0x190c4b080a18a5a 0x843038c0900e6))) (q (q (w 0x34dc412849080e7 0x25c4244414584d2 0x13647e58d928387 0x316402081c2850b) (w 0x181c0a280210c0e 0x1cc2d380411caa 0xd1c02a41458042 0x1cc2d38e55028a)) (q (w 0x19d414e88ae828b 0x3ef20e1c7811316 0x16745f94403809e 0x5160398041028a) (w 0x5141fd85e3068d 0x2c4c393407380e6 0xd1e00585ba828b 0x5141b08387070a)))))) (q (q (q (q (q (w 0x7ac2e185c50842 0x16ee010860718b2 0x2fa2406cb9f0911 0x38140f2880d0a5e) (w 0xd5c3038c59030a 0x845a38c0b0b76 0x1a547bb8d92901b 0x6141ab880d1ffe)) (q (w 0x842dd860718b2 0x1c9c5138c70901b 0x196c5fc48258042 0x209434784d91c56) (w 0x211e01080550206 0x171432d8c6d1fc1 0x14420f8f6b1322 0x211e0108607108e))) (q (q (w 0x3ffc4c8cc710d29 0x181c6f78ba9108e 0x227441248478042 0x14bc4c880210d4a) (w 0x211c0e68103104a 0x1cc40680210c0e 0x318c6338322839b 0x73401085a71bde)) (q (w 0x1cd2191c073101a 0x2dc7c283890386 0x36442e1865b0116 0x1224617860706c2) (w 0x200c46641c39892 0x325c05b87350962 0x1714117865b0116 0x136482c800b17f2)))) (q (q (q (w 0x70c3d587271776 0x1224191811d024e 0x1e044c58c2f0c0e 0x31243c18a4b101a) (w 0x200e0108073039a 0x15842e181630cb9 0x49c0e18694904b 0x20941918803023a)) (q (w 0x73440680210c0e 0x40460841c380e6 0xc8c81b84888647 0x1041de80550d4a) (w 0x169c0e681c3101a 0x1a4a0e1c02100e6 0x181c0e180a11f6e 0x2a8401041c38042))) (q (q (w 0xd841c08346839b 0x1947ff86950647 0x70c30386a7206e 0x2df43a440658042) (w 0x1a943ba41c3820a 0xef62918692868f 0x181c1a380a11449 0x196032859d0042)) (q (w 0xd1e4628675115d 0x181c3494803853a 0x96423e8654901b 0x1440298156904b) (w 0x2034297847c908f 0x1ce459a87969323 0x261c81c90370ea2 0x37547018a4b183e))))) (q (q (q (q (w 0x312461785bb0f06 0x16ee03280730042 0x30044c9c4b71c4d 0x7ac2e2842119b2) (w 0x1a9430381131a56 0x1942dd859d1f4e 0x125a50cc0210d4a 0x10421084e90102)) (q (w 0x236c25b89e6944b 0x1224512800a91b7 0x31640c28e0503ca 0x28641ab859d0c0e) (w 0x1946ea802100e6 0x28964b4849893cf 0x286402089e7209d 0x3f2c5f449e780ca))) (q (q (w 0x2cd62978dd509b2 0x124a5a3c1e51c09 0x2df602a84938146 0x2fa472a805f168e) (w 0x14bc81b8185166a 0x194020859d13ce 0x840398a1906ae 0x225433688ae93cf)) (q (w 0x291c2b486750d06 0x237456188aa97e7 0xe247cf8bf311e6 0xd5c5a381691646) (w 0x1a9481a87831496 0x28644f380730042 0x125a561c0651baa 0x2c8e21084e912d2)))) (q (q (q (w 0x375462c8ac31b26 0x8403280410c0e 0x194020904f1432 0xa146ea4ac39432) (w 0x79473542858a5e 0x17c5be864b168e 0x40dc142876d1e7a 0x169c561852f0d1e)) (q (w 0x192450c835713ce 0x10403980210c0e 0x84406828580ca 0x2cd42ce88248c93) (w 0x14bc42386071baa 0x94c79e476d8a46 0x20362d3847d0caa 0xd5c3038f770d29))) (q (q (w 0x20942498156904b 0x2fa481b818500be 0x181c020880d0b3a 0x1db4291852f108e) (w 0x1cc03282850c92 0x3d5c34941578042 0x2840ab85bb0b3a 0x55e0108607050a)) (q (w 0xa1654e83230d31 0xa1426c8fcb1e79 0x20844c8859d08e2 0x40dc27f85071baa) (w 0x8435388470c0e 0x264412e8654850b 0x8435386070b4e 0x31dc64d8c728647))))))) (q (q (q (q (q (q (w 0x331a249c00b1b2e 0x124c56745bb8d4e 0x148c191859d0b76 0x211c14289870d26) (w 0x55c353806500e6 0x55c0e680210c0e 0x1cd45878ace80cb 0x24142ce85b70cea)) (q (w 0x2842e580731ffe 0x19401086070c86 0x190c0108607077a 0x26a402f415780ca) (w 0x34c463941cd870e 0x31dc48282cf0b3a 0x261c60f81cd105e 0x172c03985070226))) (q (q (w 0x181c32180a10bc6 0x1941fd81570042 0x190c30380a112c2 0x3e4a039c02100ca) (w 0x840ab80730a46 0x3cf2039c0650bc6 0x84349852f198e 0x19432180731542)) (q (w 0x22d2032c0210c0e 0x167464e8c450096 0x2adc3ba8a7312c2 0x3ae2025c6a50cc2) (w 0x3df4393407380ca 0xe2434a41578a5a 0xc8e73e8ae4850b 0xf345fd81970271)))) (q (q (q (w 0x24f448088bf1c72 0x211440587d111da 0x4e64a38953114a 0x4e433886d11189) (w 0x1e34523898b0d9e 0x3e7c33087830f02 0x4e6600844303f6 0x25bc0c08ca3074d)) (q (w 0x4ec1b083870272 0x37542d380211776 0x19c476741398a0a 0x19409c8904877b) (w 0x18f401086a500e6 0x306a09cc6430082 0x4e43ba43cd8ce2 0x2ca209cc0210d4a))) (q (q (w 0x212c25083bd0d4a 0x8409c806509c2 0x124e54389528273 0x16de270884b0941) (w 0x1926476833d1df1 0x29623b6c953114a 0x23144478b170b5a 0x2684338894b1156)) (q (w 0x4ec3b68c490f12 0x18f409c859d0b5b 0x1db6010806500e6 0x1f4609d80cb0949) (w 0x1fe4149817f1ba9 0x1f44819480d8932 0x1a944b7830d0ffa 0x18f409d86430082))))) (q (q (q (q (w 0x36045b847d18b3a 0x20865dd84a5070e 0x6442bb83e10449 0x24a4462888f0586) (w 0x204c426894b11e6 0x18f409d86710fb2 0x1e244d0859d07ea 0x12c410830f0042)) (q (w 0x19409c876d0fa2 0x12e010863d00e6 0x4e649e84b71245 0x14b4112c6711a09) (w 0x14b435280650272 0x309a025c0210096 0x55c482430f89b6 0x29e231ec0210096))) (q (q (w 0x19843c489a115da 0x23b44808923059e 0x148c1de8947114a 0x12c0ab80650c7a) (w 0x31c4393463d8042 0x1cc03285ad0c26 0x16b631e859d0042 0x12c0ab86710271)) (q (w 0x2b3a31ec0650042 0x12c039863d171e 0x148c01085ad0a5e 0xe9a2d6c0210b5a) (w 0x63c21e8dd5042e 0x20648198d630156 0x12c03985ad02ae 0x382c6e2418f8042)))) (q (q (q (w 0x604326443d870a 0x1a6469b80550642 0x155c322863f085e 0x138408185a70292) (w 0x13fc50b8d0b1ac6 0x1cc010818f0a46 0x3b52039c5ad0096 0x12c039815700ca)) (q (w 0x55c1e6418f8042 0x63c010804b00e6 0x1a9c0ab81388097 0x1ce03280210096) (w 0x342c09cc4bb1201 0x19449180730a46 0x8402586a702ae 0x1a9c0ab822480e7))) (q (q (w 0x63e025802100e6 0x184c112c671159d 0x413c1bd86990c2a 0x13fc68584e1193e) (w 0x12c353818f0a46 0x10f2039c0730042 0xf3476a418f84de 0x12c353815700ca)) (q (w 0x1f0a025c0730042 0x3d3479c406587f6 0xf3619b8d7880e7 0x10aa21ec04b1e0d) (w 0x256c3218e810842 0x12c21e83871d16 0x1084478442b8042 0x19481d89868b4f)))))) (q (q (q (q (q (w 0x10ac7ff45ad8842 0x8421e83871d16 0x10ae01087270096 0x307c31ec277061d) (w 0x2de430a83870f1e 0x35140a285c48c7f 0x5160f88615070e 0x39c40a28643171d)) (q (w 0x8421e842b16f2 0x10cc274404b8096 0x10ae08b8e7c828b 0xf7c5cc89c115ad) (w 0x19160208496887b 0x85c0ea840b092d 0x3a9c1d581b50c8a 0x1aec00782570d3a))) (q (q (w 0x141c6ea8969020e 0x168c4c384e909fe 0x8430e80630b42 0x12cc49446458842) (w 0x3c4437464d9232 0x153425284050e4f 0x152c5f289690446 0x261c274804f1816)) (q (w 0x17042e2856103ea 0x8430e80630b42 0x7d602586450842 0x15345f289690e4d) (w 0x10844c384e90a06 0x10fc27042238d76 0x1db678e894a8e4f 0x1df420283e70445)))) (q (q (q (w 0x19142d086bb08de 0x302a111c0210096 0x17ac4c382230d52 0x108432281f50e4e) (w 0x285a0fac04b0042 0x2062111c4ff144a 0xec57d46459afe 0x7d60fa8eb88efb)) (q (w 0x2dc23c7c38116e1 0x12943c78bbb0c3e 0xeac1d786448f1f 0x191635d868d1d4e) (w 0x1f0e34e861f1e9d 0x1f0a3e8c257076d 0x7d435d878f0c8a 0x8402585a30b42))) (q (q (w 0x1f0e1c08ace8c8b 0x1aec3c786451a09 0x19160fa804b0042 0x19143c7c4ff1e71) (w 0x2dc425248199d72 0x209620f89b69043 0x343a423c2f31e8d 0x3ae2437c00b001a)) (q (w 0x2dcc45746458c8a 0x1e044c586751192 0x319c0be81d491e3 0x19846fc82b51f3e) (w 0x1014115838911e2 0x3de43f080b716e2 0x16842d18021094a 0x1a7418c83610096))))) (q (q (q (q (w 0x1914354881903ea 0x82c1ad45a18042 0x294c7bc420b8f9e 0x17b418c87891342) (w 0x32ac79f882e86b7 0x22d425888b691e3 0x20847f790431e7e 0x1a341ad8661056a)) (q (w 0x20640fa85a10c3e 0x3ae401086450d52 0x2dcc462435b9e3a 0x1a741b08acf0712) (w 0xf7405b85710bda 0x26844a58f79094a 0x3b6c3c0898b0f12 0x1aa4479881903ea))) (q (q (w 0x7d61ad80210c8a 0x3b6c2658f3f1bbd 0xd6c48c88f303ea 0x8440c86450d52) (w 0x27846d78b7083eb 0x3ae21adc239094a 0x8e47a785a18c3a 0x840fa86970d26)) (q (w 0x1a3621088068c8b 0x201e0fa86930041 0x206634b8239159d 0x7d401088070b42) (w 0xd6c34b41f58c8a 0x1916753869c86b7 0x3de2403c4210fd5 0x10cc271499187ce)))) (q (q (q (w 0x26de0428b7509d2 0x10924f3c45d1b5d 0x10a40344a199d6e 0x10a6262885880d3) (w 0x22fa512c3890d39 0x2632529c8ed0586 0x2e64445498d86c6 0x29ce4a488ef1182)) (q (w 0x3c1a543c4590849 0x25c00c41f583ea 0x13846d584e88033 0x1ca255bca49012f) (w 0x23122e8c3df0ba2 0x241c44788f3087a 0x19c44a5443d91ba 0x212c04b4ac3928e))) (q (q (w 0xdcc4664ae58942 0x40146cd8d4286e7 0x3afa576cbff04ce 0x2bee0fa8eb91502) (w 0x1292576c2e515d9 0x269c3b14ae595ca 0x2ac17e8f9c966b 0x2dce51e8b98968f)) (q (w 0x3ae45408afb1e5d 0x3f1c4a64afb83ea 0x2df63518a9c96eb 0x21fc45a8ced11c5) (w 0x18746cb4b99922a 0x1a8c34b86930702 0x17e41a0806e97d3 0x2bcc3ca8b5b0bba)))))))) (q (q (q (q (q (q (q (w 0x1cc43bc87991592 0x234a5f9c2bf048e 0x19d47fe4bf9895a 0x1a4c30e87c29813) (w 0x250a3e1c6a30d2e 0x304648c86c98d92 0x306e5798b41162d 0x32a443c88c9115e)) (q (w 0x1a4c2f6867511b2 0x2fdc3508d2714a2 0x309e4de8afb03ea 0x19d44678d651195) (w 0x17b477b85d31066 0x2fdc3508693185f 0x7d457d8c270b3e 0x3c4c58b4c27937a))) (q (q (w 0x294447988c518c7 0x241c2cf888f1a4e 0x1a8434985ed095e 0x237448c89291282) (w 0x309e0fa89bd184e 0x319e10782110529 0x3b0a636cd9b0ff1 0x198c63685611432)) (q (w 0xf9c5ef865d0d46 0x12942508c55012e 0x28660fa8afb0b4a 0x7d450c859f15c9) (w 0x31ce6138bf71433 0x309c6398a191281 0x2e665cc88cc984f 0x221445d8ced11d1)))) (q (q (q (w 0x37540c08f0898e7 0x3e5c6d29047014a 0xb945ff8aed0b3e 0x1ae40c08006992b) (w 0x124452885051baa 0x17940208d890b4a 0x20b42504007992a 0x1ae47518d43019a)) (q (w 0x125c52887fd0a0a 0x1c6fe896f0922 0x32542f280411b12 0x27da003c26705ca) (w 0x125c0528d9b0062 0x2ffc576859f1f2e 0x3c2405580cc8ffb 0x158c0b0815b13ee))) (q (q (w 0x286432e87fd1612 0xb946138afb000e 0x3692003c26703ea 0x125c05287fd97fe) (w 0x85c59587fc905b 0x1041ea85eb0432 0x1ff657d85a5105a 0x20b623085ef12a9)) (q (w 0x1ff661387fd1d71 0xae01980610055 0x125c01e8505014a 0x2ffc6c4896f0922) (w 0x6446aa8756992b 0x1e842b382c50176 0x2cac3e587390e9a 0x17ac10c8217168e))))) (q (q (q (q (w 0x1041ea840b0b96 0x3ae45ff8c95078e 0x2bec2d287fd1432 0x1e0038c2703ea) (w 0x9b40528de51ba9 0x2ffc17d8489208e 0x167c7cb8eb903ea 0x1e613800703ea)) (q (w 0x122643d8f290565 0x19064af8e950c81 0x21ca3a6c67511bd 0x1ff648d892b0966) (w 0x17aa1e6c5d30799 0x1934438443f887e 0x241c25789288c9b 0x257a50cc91910f7))) (q (q (w 0x240a613c9570bea 0x32564928915095e 0x232a64bcfc912b1 0x19d45c44c9b8982) (w 0x22525c4cc111066 0x3f9c43c88c9008e 0x167c77b85d30cea 0x3202023cb891822)) (q (w 0x2dc44fd86630712 0x32425083e717be 0x2e260fa8ae5094a 0x2252617cc2f1431) (w 0x19d443c88c91de6 0x3012640cef70ba6 0x23cc40c8d490c3a 0x320446e888f1156)))) (q (q (q (w 0xd843498c2f0b3e 0x2e240238d4f0d42 0x7d40038afb16fa 0x17b455d40479d6a) (w 0x232c1e7891f16c2 0x174c33a88cf119a 0x3ad40fa8afb1dee 0x167c69648199432)) (q (w 0x28745cb4a1983ea 0x64475c87c311e6 0x223c46288ab0572 0x20642cf8a1911ba) (w 0x11c75a8afb03ea 0x3d8c46e4819800e 0x28763518b9a9433 0x2b942cf84a117be))) (q (q (w 0x7d475a80471032 0x250a023c00715f6 0x1d8c25a8a47196a 0x257c49483df14ce) (w 0x2bec5fb8957120e 0x2bec77b4819808e 0x1dec4e08a789577 0x365c0398b2296c3)) (q (w 0x17bc34e88d70712 0x2ec453c40738bda 0x232c469846900e6 0x3f4c2e9878f0cea) (w 0x1ce55d80471032 0x36fa4e0c9c10ef5 0x235c1b080bb0576 0x334c5f4869710b6)))))) (q (q (q (q (q (w 0x1b2c3cc4b238d46 0x13ac7a68b5b092e 0x232415b833d1e72 0x232c44a83df1646) (w 0x1cc7e98675115e 0x7d40238819000e 0x11c3c78ea51576 0x23241658ed280e7)) (q (w 0x2df433a8879112a 0x167c75a8ef70ba6 0x7d457d800700e6 0x7d4039859f1a5a) (w 0x2b3a365cafb000e 0xd843d5869d0c3e 0x91c1988e01180a 0x2df447982cb1a92))) (q (q (w 0x1d8c4cb478f92ae 0xae43e189a712a6 0x3a543c788c51432 0x23744ab888f1156) (w 0x1cc2cf8eb50d96 0x7d4023800715f6 0x2f7c2cf8a1c808f 0x128475a8b8915ca)) (q (w 0x1c57d81f5008e 0x11e3f18bfa800f 0x22647568eaf1149 0x1db2039c8a71142) (w 0x17345794007800e 0x1b2e5fc88ce83eb 0x23245ba9013192d 0x1db66358879115e)))) (q (q (q (w 0x1e3e48a8dc31d51 0x13a23f1c0c91a85 0x3aa448a4819950e 0x2aee5938818943b) (w 0x241a3eec7dd1289 0xc143354afb895e 0x20408c80b09647 0x3ad45408eb88163)) (q (w 0x2e26003866a96eb 0x216a5fcc4c11f45 0x34b2617c4c50cea 0x20cc617830505e2) (w 0x30be5ba8b8919b6 0x2fe25cccb991221 0x1c5a78b53082e 0xb9417d8b991a2e))) (q (q (w 0x2e665ba8c2f1712 0x2e644698c73127d 0x2e2417d82e516ea 0x223a5cccf1d185e) (w 0x292c177872f15de 0x2541b18281118a 0xcc415a813f18ba 0xc1417887e495df)) (q (w 0x23741988aef10e2 0x1f964ab88f31286 0x21c41b18b731be5 0xbec17e88c5111e) (w 0x2e243f288ab05ca 0x24644a188f312ae 0x2dd45cc88dd1296 0x19d45f48eb88fcb))))) (q (q (q (q (w 0x3ae2577ceb50fca 0x3ad43f28aef0f86 0xadc15d885c8f87 0x21761608ada8fcb) (w 0x152e2a58b83082d 0x2fd456dc6a10cc9 0x2bbe3e180070cea 0x2dd625086a117bd)) (q (w 0x25043e1800715b5 0x3a544f847c395de 0x21724f8c8c5111e 0x3c4434e485d947a) (w 0x2e0e182866695df 0x2e263f282c110ad 0x13962ab904d09c9 0x25604a82bb1365))) (q (q (w 0x281215dc6a30ccd 0x2dcc63c455787e2 0x21cc63288c71122 0x1dea4d9c8f5128a) (w 0x19925b9cc8b147a 0x17345ab4b99800e 0x22b462e88f497d3 0xda450e4bf590e6)) (q (w 0x2fa4470436991de 0x105250ec8e911da 0x2fa447f4bf988aa 0x244449d8949128e) (w 0x31ce17e866a985f 0x23ca1b4c36911b1 0x19fc4894c818cea 0x234c25b88ce992f)))) (q (q (q (w 0x32a62fb8978993b 0xe820c9c5f90325 0x2aca035c06b00da 0x64c35e406d85fe) (w 0x64e36d86d912f2 0x1d02002c2190009 0x9e446146bd8a4e 0x230e28f8b748e83)) (q (w 0x25aa559c3931711 0x99c0e0496b8622 0x2dd61358df08383 0x20b25c4cc1f137d) (w 0x187c0e6482d8ade 0x307e027905e839b 0x36b2054c5070151 0x123c5084cb58a5a))) (q (q (w 0x29d61bc8a749423 0x378a2d6c52f0b59 0x14c45444cc7809e 0x33e63568cf89513) (w 0x3aaa687cb711c49 0xde447b4d2b8abe 0x34c632d8e9691ef 0x3fba3f1c2730fc5)) (q (w 0xb40154d4585f2 0x11e15b80468057 0x1242039c56f00e5 0x272418d4d559f5a) (w 0x1f6e25a87da8637 0x25f200dc01b1ae9 0x25f614e80c1017e 0x172475d84351b19))))))) (q (q (q (q (q (q (w 0x1f842c5881f0462 0x157429486951aeb 0x185c35086930a46 0x347c52f8d749af3) (w 0x28630b80a10aba 0x20b20e0c3510381 0x9dc698482d8c5e 0x1f8e00787e294bf)) (q (w 0x3512503c2d9140d 0xec7e04d319c36 0xc6e13a831a9a8b 0x43a5f9c5d317e5) (w 0x175c67e410f857e 0x3d8452787ec99fb 0x35d6471833110fe 0x2b2e2f785cd1595))) (q (q (w 0x21aa6bfc00d0f59 0x1d526c1cc15161e 0x2fa26c6c00b001a 0x30243644d918bde) (w 0x1a7c30a86948d93 0x35fe0058d7e9813 0x355a6cac3811811 0xe045704d578606)) (q (w 0x36ae2e9895895c3 0x36b647a8ab110e5 0x11ec004803d1abd 0x36ce2918c6a9b5f) (w 0x24a26e1c3011759 0xe24604443d887a 0x24aa604c52f1b2e 0x8a40da4af195e2)))) (q (q (q (w 0x2fe2114c1df03b6 0x36cc3e14bf996a2 0x1f0c2918ee29b67 0x19bc4624db39b66) (w 0xf0411583ba9b8b 0x108477280649bbb 0x12bc6fa8d8c9bbf 0x1a7c7ff8d7f1c4e)) (q (w 0x39d2257c9bd0c5a 0x30442578de38cde 0xab458e82b2895f 0x378c6084b1d84de) (w 0x18244f180609bc7 0x302c21f4de58842 0x32ee1c38cba9be3 0x30ec2cf8b231cfd))) (q (q (w 0x10fc19085c49877 0x18744c284e91816 0x261629787ab0842 0x174c6748c3b10fd) (w 0x2e240e68d7e9877 0x30ec3cc8b5b09d6 0xcf43388913130a 0x2e264de88e3122a)) (q (w 0x30ee49284ad127d 0x218c6fbc59f1645 0x1314256890b1102 0x266c2e98a7f164a) (w 0x37e61c3882e9217 0x20bc0f887490399 0x8c19788ed130a 0x336c33884f30d0e))))) (q (q (q (q (w 0x30ec2e9890b0f32 0x13ce2578b89137a 0x73413b81051ab5 0x378c2798c10839b) (w 0x7344c28c7689e7 0x22ac33788ad1aba 0x12be25789bd09e6 0x323a279c2410c6d)) (q (w 0x2ec455a490b9612 0x2c9255ac5ef08d2 0xcec7004b8999ce 0x1cfc11e804306e2) (w 0xf8c1e183d30e76 0x2c542b5801d14ce 0x91c1658a7f0e0e 0x17d45c485d70baa))) (q (q (w 0x1a7c7ff8d7e803b 0xf842b840438c5a 0xf8e13782aa86e3 0x20ba39dc33d187d) (w 0x20ba39fc1cd0f56 0x2ec6316869f1ffe 0x2dc46558d331349 0x1eac41b49a58faa)) (q (w 0x1eac7134c3b839a 0x28f41504ce7839a 0x265c5a08af28543 0x231c4488f15105a) (w 0x23d44af895912aa 0x2d065ae877e905b 0x22fa699cab511c1 0x2ad44a94de38ce2)))) (q (q (q (w 0x2752700c957120e 0x34da4eac5eb087e 0x40544af4e05883e 0x60c10a87489c17) (w 0x12b45d04e258bb6 0x7340064e439346 0x33642568d7e9c8f 0x26f472181cd130a)) (q (w 0x1dfc02f8e629c87 0x7c47304e499bca 0x2cdc4624e4f8c16 0x252c479895f111e) (w 0x12bc3f989bc966f 0x398e2cd866a9ca7 0x12bc7218e6b85f6 0x70c70284e89ceb))) (q (q (w 0x19bc74d41c3820a 0xfc57d8c6d01ee 0x2e840a685990cc6 0x1412f86550ca6) (w 0x33c41938451198e 0x4141c7800b1e4a 0x2bb47248de10386 0x12bc1348e531cea)) (q (w 0x70c80b8e43137a 0x390c4de8e531c92 0x1824006425f895e 0x15840f98e4f1cc2) (w 0x3ffc2568cd88cab 0x734021869f15f7 0x12bc721865504be 0xa34195425f937a)))))) (q (q (q (q (q (w 0x12be416894c851b 0x266a32ac9bf0ee1 0x2eca416c9bd095a 0x306a12fc82d04be) (w 0x254c462888f0bde 0x2c80c4c6d91e6 0x378612f8af0998f 0x18b434f8fff1c4d)) (q (w 0x7344c28e269c93 0x97c6f08c931c92 0xbac233425f937a 0x393e21084e69bc3) (w 0x1f7472184ad0dc5 0xe8c45a46e39c86 0x226c48a891910fe 0x244441a87fb0166))) (q (q (w 0x12b44ec47dd8622 0x14bc54c8de10fba 0x1a8c1bd86970d2a 0x97c4de8e430dc6) (w 0xee40e58e168fbb 0x1a8c1bd82bb14ea 0x2f641a482f70dc6 0x72e12f89bd0fba)) (q (w 0x2bea15dc82d1741 0x26f415d80431b2a 0x72e12f81cb0d5a 0x339c61242bb95e2) (w 0x72c15d837b1252 0x129a0e5c9bd04be 0x31c295825f87e2 0x13044d142bb988a)))) (q (q (q (w 0xc1435c8bad120e 0xbc01882ae8dc7 0x1fee3f082ae8fbb 0x1b8e3718b691345) (w 0x31042958fd51a85 0x9bc62280c705e2 0x268c7058b69105b 0x2a42371c1cb0dc6)) (q (w 0x1ae45af4835818e 0x245610c89d49223 0x31a24dec21906bd 0x2444548c9a30cde) (w 0x85c0c449118dc6 0x2a444168f428313 0x72c48886e30622 0x27542e246e39742))) (q (q (w 0x1d2469b834f083e 0x3e540058d6103e2 0x369466e81051452 0x1b8e0e586e317fe) (w 0x22ea488c84909d1 0x49405a44298852 0x3241c1808b064e 0xa7205ac105105a)) (q (w 0x28744774a91856e 0x23046c888b2943b 0x22f645f88bd1176 0x22c44608e4510ed) (w 0x21d2458c893117e 0x221a57dc2b7057e 0x2d120fac94903ea 0x21aa5a2c26f0706))))) (q (q (q (q (w 0x2eb649e8901099e 0x1f046f0c1610565 0x253c5c488889c87 0x7d44a34e53914a) (w 0x22f645e88b483eb 0x223a50eca1d11c5 0x22ac47989571c8a 0x1b8c7494e4592a6)) (q (w 0x13a46a684e28dc7 0x24f2730c8491a9b 0x31c12f4e758ce2 0x326e33d8c9a84bf) (w 0x21a44518c5d11a9 0x326c4ce4c5d9fca 0x97c7b68c9ba08a 0x72c37187c30a56))) (q (q (w 0x9cc02f838c84bf 0xe3615782b104e2 0xe343f181a70061 0x36621c6c0c705e2) (w 0x3c046fe838d18d6 0x72c12f86e30f86 0x226c6ba88cc8fc7 0x3c041c683690fc6)) (q (w 0x97c6fe87c315da 0x1b8c2a486e30396 0x1b8c60386e31e5e 0x1b8c64d8ee084bf) (w 0xe3662e88ea86d3 0x3f3c33d8f5f0d11 0x226c64588cc8a93 0xdce1b988e310c2)))) (q (q (q (w 0x219c45083311561 0x1a26469890f11d2 0x319448d8bf51289 0x30e47f147e391be) (w 0x129c05b8429053a 0xdcc1c68a6707ba 0x2c543678689150a 0x1e8c3d387130e3e)) (q (w 0x37dc3c787e30a92 0x72c1b4859f146a 0x97c37187c30a2e 0xdce53988d886d3) (w 0xda412f86e30ed9 0x120212fc6e31e5e 0xda620a8413086e 0x24421c6c66f10e1))) (q (q (w 0x10a625084a51096 0x128425283e71cc1 0xbbc5a28f008a93 0x9d46424689894a) (w 0x379402f8c008dc7 0x9a45ff865d0386 0x1e3e5918c688edb 0x26743378b691231)) (q (w 0x97c2cd8b230f4f 0x97c2cd878e90c3 0x1e3e43089451236 0x246448383cf03fd) (w 0x1e3c188882d0cde 0x246a1e7c7a70396 0xcf448482cb13d6 0x23d444888ad12be))))))))) (q (q (q (q (q (q (q (q (w 0xa321e7c78f079e 0x1c480285db0162 0x1c6134882d05ca 0x34dc2f0841f0b89) (w 0x2b3c2f681f10e92 0x1712146cb370f2e 0x19bc77047a79c0a 0x1b8c3b6852b051a)) (q (w 0x1e3c1e7807104be 0x3c02146ce930396 0x1b8c77f8ee9016a 0x105a05ac26f0396) (w 0x13845a78425085e 0xc947218ba9093e 0xf9c0198fd502ca 0x37fc05a8abd20ba))) (q (q (w 0x1e3c1378b4305ca 0xa3412f85990cd6 0x5c43b740b58396 0x291c5258b2518ae) (w 0x6441e88d3f0e3a 0x223c42688c503fe 0x252c3ec88ab11e6 0x16ac188866f1232)) (q (w 0x22b44ca88c6879f 0x2341e7894d1122 0x314253808b07ba 0x1b8c3e08277020a) (w 0x1e3c18382b50c5e 0x97c2cc866b016a 0x23121e7c1cb051a 0x22ac479888f08d6)))) (q (q (q (w 0x418c19543d19296 0xf3e1e78e92885f 0x2c045828b085d 0xcc08281c31b82) (w 0x11ae134865d0dc6 0xbf455e83e71d26 0x19ac05a83cf1a2e 0x97c14685990396)) (q (w 0x97e2cd8dfa816b 0x237a05ac0b51d69 0x1fec620428d9366 0x30021e7c0c705e2) (w 0x337408283791452 0x1b8c0e580b51b4a 0x1dbe0da81dc8edb 0x1e3e4ab8b57120d))) (q (q (w 0x39941bc8cdd1b49 0x72c3b6852b0dc6 0xde4005476d816a 0x20b629587fb99ba) (w 0xf9c37187fb13f5 0x1b8c77447fb8942 0x1db43fd882d10c3 0x2d674981cb016a)) (q (w 0x1db6028804f0bd5 0x10a205ac0b51d69 0x3bf2416c52d2092 0xe1417786890f8e) (w 0x72c05a852d0f86 0x219e1f88f788d13 0x301450e86711ca5 0x1c45eb8867130a))))) (q (q (q (q (w 0x4ec15d85ed0d12 0x72c05a852d0f86 0x19c43c7891880e3 0x2c543bc89d9187a) (w 0x30bc25083dd0ae2 0x7345dd8c050bda 0x14b43e18c01070e 0x254a344c1cb016a)) (q (w 0x250c4ab89071b22 0x240415b8dbe8f1f 0x275a433c90311c2 0x357443387290982) (w 0xd845d98ac30f1e 0x12941ee80b71fe2 0x3fc2394c52d1ef2 0xbf45f784e9062a))) (q (q (w 0x10a441687291096 0x1c445e8c051ef2 0x14b43e18689130a 0x1a5a038c1cb016a) (w 0x55c332468986f6 0x346c038869f02af 0x72c05a852d0f86 0xf4331841680e3)) (q (w 0x1ca61e78dfd08ce 0x124a3c7cc6d12ad 0x288c3c786870ce2 0x37dc56185710ec6) (w 0x301419787290196 0x27ec13a8725169e 0x2eec2ff85ed1532 0x2d4c5b88387039a)))) (q (q (q (w 0xf741f38bdf0d3e 0x346c0388f79094a 0x72c05a852d0f86 0x2d63378f1680e3) (w 0x2e820e5cdc5118d 0x2d65d0887b016a 0x17fc27484211f29 0x124e3718da5020a)) (q (w 0x57458e8b6d07c5 0xf8e137832d03da 0x2d7c392c5a50cc9 0x20b61808fb08e53) (w 0xcaa433c6ab1709 0x199243dc20d137a 0x40c44b489b8d56 0x2a64196832503b2))) (q (q (w 0x241a45ec0630466 0x24a448c894b1aca 0x23946b288e0921f 0x4da470c8e311d6) (w 0xc5a09bc4e50a06 0x209c1964911842e 0x176c7fb49858566 0x2cfc1928103020a)) (q (w 0x9dc537499584d2 0x26f43ef8e92933b 0x30c1f181610206 0xaac15681b117a2) (w 0xf8e6fe826f05e2 0x5540ae81610635 0x17fc06682b30362 0x9bc1f18e650a42)))))) (q (q (q (q (q (w 0x1b8c02f431b9bfa 0x9bc0f8832d020a 0x1c405a831b1d26 0xf8e7a18e0a8637) (w 0xc6c18880b51bee 0x193433787fc8637 0x153c6b4431b8636 0xec5c183051abe)) (q (w 0x2e24447454f8b3e 0x1f7e4ab88f31156 0x118660284610cde 0x399429084931d25) (w 0x1ff6038831b0706 0x153a4d9c00b1845 0x17a2a7c38f00c6 0x275e217874904ea))) (q (q (w 0x21cc4f5c33d0129 0x24ac47a88c7115a 0x28ac3904a1d9236 0x23141e8888f184e) (w 0x2872515c94b12be 0xc6c1b0864d0cde 0xc441f1464d8ffa 0xc6c3fe864d0a9e)) (q (w 0xe3a18dc071016a 0x28d405a43e39d76 0x2bb4749454f8636 0x3692326c54f0636) (w 0x1ff620f8b5d1ed6 0x306c2f689a90efd 0x25344ac88f51122 0x2d743fe85cb0cde)))) (q (q (q (w 0x140470581cb083e 0x1c44ca8d371d26 0x153e326854f0636 0x358411887a7085d) (w 0x4140e185211cca 0x9a41f185611b4a 0x35844f18da487c7 0x1e9e280841f16ba)) (q (w 0x17ac02789651221 0x1c41f187a71a6e 0x1e9e106874887c7 0x19342a783e31d25) (w 0x1c405a8db70636 0x7fc1e386408637 0xf47a1894b12ae 0x37a45e28da487c7))) (q (q (w 0xc6c35785ff1c62 0x36922a7c071016a 0xf8a320c99d14d6 0x32c418886690606) (w 0x7c432085cb07c7 0x370c2a785211cca 0xc6c03886af016a 0x153c60283e28a9f)) (q (w 0x1c405a86af1b86 0x89c19243e38636 0x11bc1d48668844f 0xf8c1bc8e650a42) (w 0x1c418d86af016a 0x51c058832a8753 0x385c1e082910bb6 0x2f641a482f714ea))))) (q (q (q (q (w 0x2d46e183a904d2 0xea6038831b0d5e 0x16646d7852119f1 0x2d418d83a91aae) (w 0x2d60388db300e2 0xc6e08286e31b49 0x1f0c250884b09d2 0x3a4c03880b50a3e)) (q (w 0x1741c68dac8753 0xa74197871d1496 0x2c3f28361085e 0x337413b8105018a) (w 0x1b8c2498da50396 0x844801405d816e 0x9d47e18325065a 0x37dc23084ae8397))) (q (q (w 0x2dc40e583830196 0x9d432e816502c2 0x174287905d0066 0x2e846b583a907ce) (w 0x147c3e184a50942 0x156202ec071016a 0xaec1f8904d08e6 0x36dc42584e90d56)) (q (w 0xfc215dc51f0942 0x10a4073855908e6 0x1aac6db86690576 0x39e28f84a50942) (w 0x19745ff81c31b49 0x39c02e8e9304d2 0x1c405a851f0f86 0x10a43fd854880bb)))) (q (q (q (w 0x1743578c331962 0x1c405a851f0f86 0x14c2808e0280bb 0x39e22a840c816b) (w 0xcf41238191008d 0x20dc5678b010022 0x3b146fc89a50016 0x11e1c3836118ee)) (q (w 0x2b3c71389eb1829 0x31dc65d8df9134a 0x27a215dc38706c2 0x114c09b438d85fa) (w 0x148c34982bb08b2 0x442e98d64826f 0x2c41b8acf1c4e 0xe1c6c68ec51976))) (q (q (w 0x2bcc33888888577 0x5a40c08ae30ef2 0x37bc64a8abb062e 0x238448785010a06) (w 0x11642298c0509ca 0x1ca409b82bb0c3a 0x17b46a78d1b1186 0x148c3e186a10d26)) (q (w 0x1dc209bc07100ba 0x2c41b8acf0ba2 0x2a047248d8d1d8a 0x230c09b80431ffe) (w 0x1a4c2f68d4f070e 0x17429187c30d42 0x174c60d404380e2 0x2b3c09bcb010022))))))) (q (q (q (q (q (q (w 0x37e44d2800b106e 0x103a15dc3871d8a 0x140c020814901de 0x18742a885590bca) (w 0x167c2cc82bb08de 0x346c02186650cd2 0x1a8434989e10bda 0x1c429187c31a9e)) (q (w 0x2d94580404380ba 0xfbc018858680bb 0x116422a858280e3 0x161c54c858281df) (w 0x1eb42f88754862f 0x21043bf80110f22 0x2d4420843a98abe 0x13847938033005a))) (q (q (w 0x6a46eb43e3937e 0x2d446d841a98b0a 0x138479383a90066 0x10c2ae855f137e) (w 0x11860198db087e3 0x249c249c61b1cc9 0x38dc49344af87de 0x26a430d800c89cb)) (q (w 0x12bc2c984e50066 0x1972287c5ff0086 0x143e287804314be 0xea45a78b5308c1) (w 0x17fc28783a98abe 0x26a403044618086 0x118474989bf0c32 0x37c44cc450f8086)))) (q (q (q (w 0x1184021850f1d26 0x197413a89fa88c3 0x14862af89fa8a1f 0x1282287c9bf0a1e) (w 0x344fd454f87da 0x18aa2acc5ff1a02 0x37c42ac85d19d22 0x11842ff85210a1e)) (q (w 0x26642e845598086 0x17fc6f885210ab2 0x118602184610a1e 0x161a1d4c3a90085) (w 0x1634287c0310066 0x322acc5ff0086 0x16342ac858793ca 0x354442045598086))) (q (q (w 0x3a4a2f8c55f0ba3 0x156430780611352 0x11842ff80430be2 0x1f844f0858488c3) (w 0x183e0218559862e 0x27ec257462b88c2 0x37c475d800b095f 0x10c2c9846109c6)) (q (w 0x190408284ae8c83 0x18ac74980430b26 0x406c0c48d00895f 0x12bc02187f3001a) (w 0x3a4c021862b0b2a 0x5160a28b628313 0x15741d483f1020a 0x1820c4c0430312))))) (q (q (q (q (w 0x278a1d4c189205a 0x3a4c1f8c4210c32 0xea60c483a90086 0x14540fb81290e91) (w 0x10cc257cc0b03ef 0x18408289bf09d2 0x18c1d4855f0aba 0x183a0c4c0430312)) (q (w 0x3a4c021858d1bbe 0x2e8a0c4c18908c2 0x5144df43a980a2 0x106c0fb4145820a) (w 0x5142748c0b00c6 0x15742f88105137e 0x62602181890abe 0x34020fbc4931011))) (q (q (w 0x26fc4b2800b000a 0x10c0c48f9303ee 0x9d44e4804283ef 0x170a0fbce9303ee) (w 0x1382230c1eb0bc6 0x108430c88071bde 0x62402181f71d26 0x231c3bd88728313)) (q (w 0x6220fbc92b115a 0x1220c4c04319be 0x160c2ca865d1686 0x18c812845b08be) (w 0xca024c1890086 0x275a249c1f1133a 0x7c42e484df122a 0x3a4c7328d010c36)))) (q (q (q (w 0x12602180490312 0x145622d845f0b05 0x183e455804d11e5 0x124e2ac84931bad) (w 0x18ae479836f1189 0x3a4c30284931899 0x624024858d0a2a 0x163428a85870086)) (q (w 0x337c0c480430092 0x2ea481040498086 0x1ab433241898752 0x161e00286528927) (w 0x26ca320c6ad13fd 0xe1c5678ec51af2 0x10c29186a114ba 0x1202326c0491a9e))) (q (q (w 0x2a8c208877f8872 0x17b45f4875507c6 0xb43d680610b12 0x443c880330062) (w 0x10c287855d1082 0x20ac48f47918c9a 0x124310858307da 0x1e4400680430abe)) (q (w 0xe1c6c347918c9a 0x108420d84ae8f87 0x4144df800b09d2 0x10c02487c3001e) (w 0x185c5f48770895f 0x35fc6c680110bda 0x1f0c0308cd9103e 0x193425780430092)))))) (q (q (q (q (q (w 0x210403082248fcb 0x12bc02487c30fca 0x89602185930c9a 0x8923f2ce8f0299) (w 0x1f0c25787912046 0x89632680490086 0x12be019802d1579 0x143c2f68be91081)) (q (w 0x35fc6eb8d8d0022 0x14bc021805f19b2 0x19340248225095e 0x3431181a8895f) (w 0xbf43f741a98abe 0x16241f78e7f0a1f 0x7344ce822f0312 0x2c2178623070e))) (q (q (w 0x6a42578277020a 0x14bc296864d0086 0x1e52257c049044a 0x1dc42e68ac119ca) (w 0x4401984690992 0x35fc4178d8d1602 0x193402f8cd90faa 0x12bc2c985950a5e)) (q (w 0x173602482250086 0x341f786231429 0x1fee26788708f23 0x210648387fd9286) (w 0x2104470c6711759 0x624149809d121f 0xe1c0e68deb0cc6 0x4140058e25085e)))) (q (q (q (w 0x164c3c885cd04ee 0x14b429784af0b2a 0x124021864d044a 0x8960058f0c8313) (w 0x37ac68f852f198d 0x10c351837b1a36 0x17c4d244af8092 0x62625781888b9b)) (q (w 0x3ffc257c60d1bad 0x19362c6869f0c5a 0x62602480430312 0x1a32488c3ef062d) (w 0x186c677468d8c32 0x247e0068562922b 0x2b5a257c58d095d 0x64416280bb008a))) (q (q (w 0xbac583404587be 0x1143d0496586fe 0x1f2c257883712ca 0x363460a80331f02) (w 0x345808b710016 0x3ffc6fa8d950012 0x1b32257ccd30d46 0x265c34a8191058a)) (q (w 0x18a465580110ee2 0x1b365808c15106e 0x18d23d0cff91c7d 0x228c2348af719ca) (w 0x2c924b2c9471276 0x2c5c0398763148e 0x25964b288fe932b 0x26545928ce51cf1))))) (q (q (q (q (w 0x22024b2c96500e6 0x221c444887d156a 0x3fd46028965110a 0x25962d28a1f1da2) (w 0x334c351805f0d99 0x4840a546cd895e 0xe044168251077e 0x1d9a090c3010d46)) (q (w 0x1b36366814b8602 0x14b434a80cd1fb1 0x1a8c5be837f05d6 0x3fe45928c7685d7) (w 0xa7c38e8a4710de 0x1f2c05d82c50322 0x32ac6698c150f82 0x20b40a58738905b))) (q (q (w 0x1b345708837159e 0x12bc66986a305d6 0x14bc513414b80c2 0x20b6570800b0d9b) (w 0x125c4cac5e50081 0x12bc4d9c665132f 0x1974044882d0106 0x2bfa044c6a30296)) (q (w 0x52e570800d0a5e 0x8b44d987b5015d 0x12bc66983810d2a 0x52c32e826b001e) (w 0x340a057c6a30112 0x14bc0a5c69308b2 0x3c13a80af001a 0x226351865d0112)))) (q (q (q (w 0xda40208cd30f41 0x12bc66c8acd0eaa 0xcc7c08e27005a 0x353c69489e8815f) (w 0x2ba3aac4ff0a46 0x2b843aa85ed0b5e 0x1a8c3cb85d300c2 0x2be2578be30ac2)) (q (w 0x2bc34a837b1cd1 0x1a8c2b087970e86 0x1ebc4cb40af8112 0x8b41f9896506d2) (w 0x1a5401e852d0bda 0x247c1c081210d2e 0x12bc66986a305d6 0x2be05780890eaa))) (q (q (w 0x2bc2978d1b0295 0x2b8458440af8d46 0x2bc04486a30016 0x346c2d086928113) (w 0x22635180890a5e 0x1a8c0448cc9198d 0x4862978a5c815f 0x3405780330991)) (q (w 0x3324090800b0faa 0x2392044c6a30112 0x2be47588e91a66 0x3ae2039c0731145) (w 0x23847684121933a 0x103c3bf84908297 0x17940a583690082 0x3b420a5c3f3007a)))))))) (q (q (q (q (q (q (w 0xbae29690010cea 0x22f45d780410931 0x34da116c22d0472 0x137c1168aeb0882) (w 0xbac1878325065a 0x196c0a580270906 0x179404486970a5a 0x26ac11c82330242)) (q (w 0x8e434b852d0296 0x38fc14484968297 0x199433485e50082 0x8e4090814b0cba) (w 0x1204691414b8466 0x179402084910a0a 0x3b43328b5f0b4a 0x14b40a589b30cd2))) (q (q (w 0x3ae2076c2390d2e 0x3b60768695070e 0x13fc6c485231de9 0x8b63e280408297) (w 0x3ae2175c43d1295 0x3b60a580ed171e 0x2c020a5c38b0d29 0x28f471c443d808a)) (q (w 0x3b46634441853a 0x120e022888a81db 0x21f2257cab51182 0x168648188b31836) (w 0x2b3443684af129d 0x23b2257c5a11cea 0x3092057c8ef015e 0x56c2b144af895e)))) (q (q (q (w 0x16862f282650436 0x26ca2d7c2fb2095 0x16842d78b5f18fe 0xc7c18a83210cba) (w 0x13842748dd51d72 0x3ffc34b869308b2 0x22407680630a5e 0x19d4011889481db)) (q (w 0x37543e28490863f 0x8c41158c7b0bc6 0x1a547ff80890296 0x2a042918df50c0e) (w 0x1c54398414b81da 0x35f41668c7902ea 0x2b3c4178cd91602 0x2bb461b8c091b06))) (q (q (w 0x16ac044814b0712 0xd8454085231ffe 0x52e07686070d2a 0x2c045a380451829) (w 0x2fec51787208b43 0xf7c0c885a118ee 0x26946c688371602 0x18b40c78e491762)) (q (w 0x3ffc044803f0296 0x1a541b081571bea 0x52e5c380ed0c0e 0x55e64f87c50b89) (w 0x29da38ac14b0e49 0xfcc2078005042e 0x1ffc24085c50cb6 0x1c966ea850509b2))))) (q (q (q (q (w 0x8c43928efb0929 0x199400386910716 0x52c0448f110e2a 0x4238ac0ed17fe) (w 0x2c046cb8cab19da 0x2b3c41788370016 0x1c9634a87ab0c3e 0xd6e296835b0d25)) (q (w 0x1c9438a8d170cd1 0x52c1ad80ed17fe 0x52c5cd47158112 0x2e6238ac0890e2a) (w 0xe7a38ac7150a46 0x4412381910542 0x2c045f5813f0176 0x389c41b800b19b2))) (q (q (w 0x14bc6fc89a5182a 0xaea150c3610a5a 0xa8215dc5ed0c3a 0x73415d86930a46) (w 0x2b3c00581368543 0x1cfc61d85ed134a 0x2a0c15086950f56 0x1b8c0e6814b0112)) (q (w 0x11a09bc0ed0e2a 0xaec34940478a5e 0x1c540a58089008e 0x42023c13701da) (w 0x31dc01286fd0746 0x2694567800b1602 0x4dc02387ab1876 0x1c5418881cd0dc6)))) (q (q (q (w 0x340a023c14b01da 0x199c00582a32016 0x3d2c34980070c3a 0x1eac79e4137961e) (w 0x3b40238b0f026e 0x52e3d589a4826f 0xa645878137070a 0x34d4023c0ed008e)) (q (w 0x1b3c28d85fc826f 0xa863cc879d0e26 0x3a94151cc1d063e 0x124424b84eb011a) (w 0xad42e285cb0f8a 0x4dc29186690fea 0x2241c5835b0462 0x24a209bc0ed0d22))) (q (q (w 0x231443888ab16e6 0xaee46e88f31286 0x2d7c02389ab026d 0x1d843984137808e) (w 0x389c6c68cd916ee 0x32ac4178837182a 0x17b430f8d97159e 0x14bc29181370d2a)) (q (w 0x2d7c4d580ed0112 0xc7a09bc35b008e 0x2e6218fcef70ba6 0x12e466c4137826e) (w 0x14bc2918c151c4e 0x2d843e5435b8a5a 0x30546c68c0118ee 0x16bc4d288370016)))))) (q (q (q (q (q (w 0x1a4c08985ed0c3a 0x2d7c4d5836106b6 0x3b437181cd008e 0x30542678d8c86b7) (w 0xd6c6a787ab19b2 0x2d7c4d580ed039a 0x3d2c003435b808e 0x4dc58782ef0cce)) (q (w 0x11e076804706b6 0x23641b98a3d16ed 0x3b643688c1127e 0x4de602878f1295) (w 0x2ba1adc85d16ed 0x2be47788ed0b9e 0x19d446784b910b5 0xe2e808837399b6))) (q (q (w 0xe2a2e7cc811191 0xe2e023852d0d42 0x23047b88ab5117d 0x25bc020866a8bfb) (w 0x2ac17e846305fa 0x27c24b44639ac6 0x233c25a88ca8dfb 0x37dc69647158cea)) (q (w 0x1c562318cdb0e2a 0x92e0f2824b0475 0x53412581c91ad1 0x1fd44bb85071baa) (w 0x11a41ef8acb12a6 0xc146fb866b120e 0x250c4948acf1432 0x118c455894b12ae)))) (q (q (q (w 0x1a3c345838b0e2a 0x1a84044852d0a5e 0x2f220e4c0470d3e 0x38fa1c5d0271baa) (w 0x14c55d8d031f56 0x1a841b947158716 0x11c3509011008e 0xa7438f8bf286e7)) (q (w 0x1fc446a88af10f2 0xd8407686750f7a 0x315432e85b90d3a 0x3b633582b5060e) (w 0x23424b83c71f7d 0xc7c3cc82a114fe 0x129405b80ed146a 0x307466d866b056a))) (q (q (w 0x223c50988aa81db 0x1c7c3988df3158a 0x21c41b1813f053a 0x255c4798943118a) (w 0x138c27580ed11ba 0x212404b8549056a 0x1294572866b016e 0x1a7c350808906e6)) (q (w 0x3b60e48007008e 0x22434f84631735 0x1c3358305008e 0x240a076c0ed0392) (w 0x21b446089250906 0x11444441c99292 0x21ac45f89231202 0xa842f784ae8543))))) (q (q (q (w 0x23fa18fcc050392 0xdce4348921097a 0x11c34f86a1063e 0x389c2d08d8c863f) (w 0x70c0304483934a 0x120c41b41c38a5e 0xc7c0e686e30386 0x9c07682690cba)) (q (w 0x39ec33882a0863f 0x305421e8d8c8543 0x73429789a51c4e 0x33a43bc8794887b) (w 0x224c43b84690ba6 0x339a241c8bb1166 0x262c14d84b906c2 0x64401b81bd0e06))) (q (w 0x1f9c1d18856837b 0xe8c44c44af9036 0x12bc0de87f71062 0x2f2a0dec311048e) (w 0x174c2208acd06c2 0x21f443a813f0176 0x10f40de88551102 0x37b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15906611389),(3,1049465171914481850),(4,136905372475561),(5,13825851539),(6,13825851555),(8,131952268165232),(9,130870389374329168530317337),(10,213310087823369),(11,14647093112288856678418),(12,25692219556204164505796614),(13,2256099855298882340245098690839372538149239665133755695110),(14,315041202859329414375763903804414431039788253496524804),(15,34156139193601260115107881),(16,1144050660432199899),(17,14020088505352482988085),(18,10872832007),(19,13423018121),(20,24025817095),(21,72543814237067610418331794),(22,10872832137),(23,10872873106),(24,11208507538),(25,13355991186),(28,12396644407632502292552),(30,11275534473),(31,13423149193),(32,129758010237125),(33,136904634491092),(34,3800421132487614603289),(35,9445881520548904394965),(36,1144051209248342203),(37,1117025214377279707),(38,11437553318590417379366),(42,13691617436),(44,14942214005766452543494),(45,7859128224800700661913),(46,62266099933755168474464309),(47,11745378450),(48,13892862098),(50,8892389113699948421276),(51,15168102581),(52,23891517517),(53,1441187618913452049),(54,70125113998057619821199513),(55,2292152470062705267505270049783812),(56,574474002033391397288128299154),(57,4868357730336286192782476024193076),(58,810737553594581141),(59,968374537346662553),(62,1950072933779144723),(68,1148554808875720897),(71,11363464596172608577555),(72,628944572429396222943446712446),(74,26297272802366881110859801),(75,999919527357005975),(76,140203773452487),(80,1153061708111864023),(84,120410818715801),(87,4868357730336286192782476829499456),(88,116558635663509),(89,954869236425367636),(90,8670983146620136825019),(101,100065759912082),(102,117657945956498),(103,117659959230615),(104,117659959222418),(107,1076486766054400162),(108,75262753529472518376931476),(113,7010587004609114611861),(115,8560226112736803233988),(118,77078208514929642358390966),(119,1044962122311262411),(135,435602805551593220286313619827402499088425),(136,96717496956335008839499805),(137,8670969634171584471212),(141,6863004044820049256594),(144,1053962722080014483),(155,72544183289037726179197052),(156,1053952272088514647),(157,1148548761762881719),(162,8634076146023695605907),(164,105563922071704),(165,77077691956540037926338614),(166,123158188531868),(167,67707262354329159890903190),(171,1071985917353828522),(184,1387144422915153961),(185,75262569062031781549850772),(187,1008922877246775354),(188,10773132750418941878306),(189,1144030862041358423),(193,94569275629730),(194,98967322140834),(195,98967590576290),(196,136903896236219),(198,9150571451693541843064),(199,9445881516149247008951),(201,32702359267591966461027046038783956510260336836612),(204,10847144907794660253730),(212,1148545463832133795),(213,1040435979809480854),(214,8523251546600273993878),(215,819750800968704162),(216,1035923583082487970),(217,1035927981531660455),(218,1035927981531652258),(221,10920765254751643549704),(222,12806728249892048099119731482979810456748465919572374710583351),(224,869297544702107805),(225,631420452803254511257102229666),(227,4827790424065085954034364730122400),(228,594280739987717656669121085552),(229,39548975232393778570234300057601228963),(230,1148547112294113455),(232,101716705083529),(244,71335294173751263377039523),(250,911196413097328906852962713665),(251,767599599042507517036168462398),(255,69519950053424308047872058),(256,195721459048525),(258,5030565002197725974164590453653668),(261,71939757254704160971374748),(270,1914091971288031279),(272,1396146674501804054),(273,8302034752697393512634),(274,128656686301346),(275,7010609527555859292335),(276,574473698252265855907775398024),(278,128107803115717),(286,14351918195407746891782),(287,7932969249239876427929),(289,10920765256401179451430),(292,11215908654132681343016),(293,71939757092565227463319718),(303,136905372393641),(304,1080961229026328744),(305,1144031961552789577),(306,1080969475564880040),(322,1153061708312797359),(323,136905372541121),(326,345764107070238669131288373699313914404920),(336,579425459516293093370331594877),(337,304924906006038552104914172768616855306260),(339,8707921672961711890605),(349,4543789647590090667773559881826366),(373,569517102982186731993516277884),(391,67405768890801585246396594),(395,1044962122311254214),(396,963886880973103225),(397,1144043512666742939),(399,23295459100834651846063424767865539442285395025985),(401,579423041849148338542677967004),(409,123709890928812),(412,96725429056287803458363437),(415,96718677764131257546375213),(419,12483739702),(426,112163139592373),(427,105565801365684),(428,14228742341),(429,37782510923156367031590937),(430,96721112662291393035018265),(436,72544109475047531433476232),(440,1612349146651091011),(441,1035945575462404198),(442,2292187139033561434403867447132166),(453,8191340774155504418968),(454,1148554809278111897),(465,2535581006037317224051904484605958),(466,9482495752530923241638),(467,918837140468826260),(468,112712828297396),(470,5152301546758361939615233331830842),(478,117661166936171),(482,1878041731241902147),(486,4612194957624565211177),(487,9187446935889221402777),(488,767592344675933090018973704316),(489,11953868503918762827842),(491,13691846853),(492,71938096854073946102120617),(493,14228750533),(497,39881586531866616943653563307264532642),(498,139651802579070),(503,117661570236615),(504,8671010166567828152483),(505,126458200178887),(509,132507057873052),(513,986405429537317021),(532,69521425968616433903911064),(533,927843789497966747),(534,1040401),(535,846779546229661850),(536,71334150498142738969821340),(543,131957301944492),(544,309504657153562303408113975318),(549,129661352860747545828737094),(560,8892402629447102455981),(561,1121516718034165913),(563,1148520721666203814),(565,4766908536862371902757596126683288),(574,1008921229322191048),(575,77380107905923623541080224),(576,1080987069898670284),(577,4543754982246454704079771284283446),(580,176617634212126636273123424154500696775275899987968150),(581,628944572429517823432860123262),(582,968380035307593881),(585,136905372795073),(593,71032730672951778725888163),(612,1148547113099509926),(626,8560329705973794521234),(631,11363487116369903132708),(632,1008926177526521949),(633,13577312605488510672943),(646,123160135155924),(647,1121523314298626201),(650,1044962122311393487),(653,11363757335096391540756),(654,11437526295343385714710),(656,1040456323392266386),(676,70730351788231063145726104),(677,77682044212921552598540424),(679,127008492937423),(683,77077507489113046001451158),(684,1044962122311254207),(694,136355146842232),(707,72846562326917117067632816),(723,589330491430671611160809824443),(726,9408924974309852274895),(727,1121499123700572329),(730,11363757335096324431908),(731,8486502193984647651528),(733,1148550412104114351),(742,9408767321930319675446),(743,12886425664),(744,127008828047506),(748,13577366650333440778285),(749,11476992165),(750,1711436584052072493),(751,1603409575885365445),(754,16108069098),(755,11437553315291949621286),(760,15504007314),(766,4868357715825523402124141707993142),(767,999919526551707795),(775,93698835380575825744551974),(776,1085494518957334697),(786,112161730027669),(787,968378385838825619),(789,864791192537104447),(790,1148554810351902895),(798,67405768890801585246396563),(799,5172628540037113112642078031437944),(800,1121528813937238199),(802,77078171666487937311948983),(804,5030616995679154590192902064652341),(806,9408961006405741666491),(810,70730351792736860856664170),(812,77380144848943669944123561),(822,544968543952085028),(830,14631256171),(836,1153061707239137467),(838,72544220187048167406690508),(845,1148550411030372527),(858,8080642295315207233683),(862,1013432526134689918),(863,1148531167496429731),(864,14499438098204019703812),(865,1541621601013594069809542570573828),(866,123160134688920),(867,15089787958356128956422),(868,1008923978503766101),(869,1008923976758108218),(870,1148547112294277274),(871,3547457),(872,11437981243018859446327),(875,3252489),(876,14315015698961427202052),(877,14499483139698522718212),(878,14610163604140780027908),(879,1860000941231734803),(880,3186983),(881,15772115107),(882,1715904447135522836),(883,14610172612439680614406),(884,1396207697464320022),(885,3219749),(886,869297544769216676),(887,3219805),(888,8191345281055881330840),(889,1541591888941272553707278082113540),(890,3514649),(892,3350823),(893,10872832005),(894,117111142949011),(896,113945870671121725149085725),(899,3449129),(900,3481897),(901,3547433),(905,3449141),(906,4848075320732560757907379300237464),(908,3547445),(909,7416419872882147139732),(911,3449143),(913,3547447),(915,1067475172176011466),(916,9445854494003337691289),(917,119857640259674),(922,74961887183174310477234300),(923,628946083992517124700882927742),(924,92369849565224),(925,792319408243907378657047683097),(926,3219781),(927,77077691956541137639399488),(928,1116998272918429749),(932,986391685037899923),(933,3416405),(934,139650460008573),(935,1947341606001797778061369811271684),(936,98966919331892),(937,3514721),(940,7859218298442515480729),(941,28254445676),(942,3481957),(946,981901275388715101),(947,140204444229816),(950,16108069021),(951,4706088536082561923127191480320136),(952,128653733281898),(954,123159531028601),(957,11437373172956055117849),(958,7674750865951757115463),(962,3449209),(963,1071985919434211494),(968,9408879926767364145315),(969,3456780219553411529659257967432839583640895492),(970,13577312604387119996969),(971,10872832124),(975,3992255382879719201501507852915831866611671143),(978,1603350194001715241),(979,8744743082623365390483),(980,105563989098560),(981,1148547112294277310),(982,116559105376340),(984,1148554810352296126),(985,74961665921335612344123538),(987,102266259726501),(988,131957099831408),(989,9187518980837935972488),(991,119860593516741),(992,14429733010),(993,1148544913472184495),(994,15906439365),(995,855785096552456355),(997,117658617004118),(998,995399983804268701),(999,8781708649255677542556),(1000,58337681405931763935813792),(1001,77682892866741631346016448),(1002,13825851559),(1003,71939757254703061325463722),(1005,6004246906155056041549439420465193),(1006,828762948696817810),(1007,72542633537342355176013932),(1008,13825990823),(1009,5152286700545276965115005691428990),(1010,8265006137317552177313),(1012,96717644530287597978984473),(1013,1071985919098699949),(1014,1387144423317872681),(1015,136904701452472),(1017,15168135349),(1018,8670974137771211972808),(1020,6789217068525479542932),(1021,83571206004809),(1022,123155503874121),(1023,71939757254721205549359317),(1025,11437819095290332250134),(1027,8781708649257691111597),(1028,1071983720075116690),(1030,542282119738843478152698986644),(1031,1117015867252965428),(1032,136354475983000),(1034,1008923975147995257),(1036,8818597631606459564186),(1038,7859114700806605160595),(1039,1071983720075477166),(1040,122060220776622),(1041,1153061708312879291),(1042,8781708649257825427661),(1043,117658147291287),(1044,1612349146651041871),(1045,8781695141208057782446),(1047,113262583988288),(1049,116560715817044),(1050,64986552030362042941857945),(1051,126457663045734),(1052,1044948926493917320),(1054,119860593279066),(1056,123158725329020),(1057,1148550412104114363),(1059,7527140876319328641172),(1060,100065961246871),(1061,126457461932231),(1063,1148521271623344298),(1065,869295345141883030),(1072,9372004458517153407122),(1075,136905372737705),(1079,1080977171944546413),(1085,586841613960504781871015755930),(1094,74962034757126900019429496),(1099,864795044384907420),(1101,136905372795105),(1102,9408956493459728589012),(1112,594281948101799466162270879798),(1121,1148554809278423255),(1133,421988354830632156802484798986768651632696),(1136,1053965471530025085),(1144,13872879390518152642681),(1147,77378373745328265700458671),(1150,5172628539734807906794770336891055),(1154,136354475983048),(1157,128658296987795),(1159,128657894473880),(1160,8560329705974331457736),(1162,8671014676765800259753),(1163,129207851212949),(1171,8781690634858309140626),(1184,17047175292),(1200,136354475983060),(1201,123159665344633),(1203,864791196093849657),(1204,12483518613),(1205,1144019870682701883),(1206,7859141737249454194841),(1207,117111143178393),(1208,117111143178387),(1209,118210789040281),(1210,196825936879654),(1211,990912328840593594),(1212,14462598659850004201478),(1213,2089303612203088261587729672962052),(1214,51509674140279809521464314950674677764),(1215,9408956493459728531663),(1216,127008492937417),(1217,869299194237984922),(1218,529895767690480992709749555352),(1219,1148547112361484495),(1220,227056533954630),(1221,3383607),(1222,13909137797992132567062),(1223,1697891148137685030),(1224,1148538315932819657),(1225,963883581632880737),(1226,1080992569067528389),(1228,1062978720179642575),(1229,15033917536),(1230,986392784549527699),(1231,15033172059),(1232,3481959),(1233,17047486560),(1234,1148531167227920438),(1235,1878118146360385572),(1236,1071985916682657955),(1237,140754200109225),(1238,74961665921332865108639900),(1239,15772475570),(1240,8781713157805590405283),(1242,11437445230550160171049),(1243,8634076146023695310995),(1244,11437373172956122243097),(1245,25300926532),(1246,1067458677488124060),(1247,999920078253678739),(1248,13245154092179591176217),(1249,15168086163),(1250,544968544019193876),(1251,3088741),(1252,15503605923),(1253,23892369444),(1254,1040455772025512107),(1255,2941225),(1256,13245014472893621649444),(1257,34156213151715989725290537),(1258,1080994217395060890),(1259,8080520683830811902106),(1260,15705309280),(1261,1603350194404630601),(1262,1697925786579411017),(1263,1148554810352320734),(1264,16040648895),(1265,1071985917487964323),(1267,77077839544019371282784442),(1268,140204444491960),(1270,3383655),(1271,140754602934335),(1272,450664582160425590125893165076),(1273,11363757331797856657444),(1274,127008023060630),(1275,1121496924677259414),(1276,9408852905719489896608),(1277,122060220416146),(1278,140754200043703),(1279,1153058409375342775),(1280,1062978718233223331),(1281,66525017341988),(1282,1148538315932745878),(1283,4464621033075992174633),(1284,3088743),(1285,102266595147931),(1286,1067476271821963420),(1287,2924853),(1288,8634062631925674623125),(1289,136904768397481),(1291,1013431976647631002),(1292,594280739175997867031117398069),(1293,140202833797270),(1296,136904768757953),(1297,3416445),(1298,1148548761762848943),(1300,1058466323385409690),(1301,628946083992517122501725454460),(1302,544996034964029478),(1304,869297544769233046),(1305,195721459277860),(1306,136902688022697),(1307,3481969),(1308,544992184458739750),(1309,20871847992),(1310,2629943),(1311,120960574922953),(1312,1040453574143320214),(1313,140754200436937),(1314,100065759912085),(1315,3416421),(1316,123709756727446),(1317,3416373),(1318,140754200043701),(1319,2629941),(1320,140754199961781),(1321,8633941017688204460089),(1322,140754200436967),(1323,136354475966551),(1324,66527701671977),(1325,8892402627248079429833),(1328,2924841),(1329,1148521271623344282),(1330,1612358493171146790),(1332,13577312605487772573765),(1334,140202431144086),(1336,136904768413877),(1340,1612349146651091017),(1341,6973698021711395790996),(1342,8080633282069511315642),(1343,3449189),(1344,1148554810352296158),(1345,140754199945369),(1347,131407344664779),(1348,77077249216667869783638070),(1349,129208119943349),(1350,8892375605650315206863),(1351,999917328669417622),(1352,11437274093764252966934),(1353,70124486727690471777525896),(1354,28455149624),(1355,2531625),(1356,16040706215),(1357,8301904120816382165128),(1358,1153061707239137463),(1359,77380661380308926490812592),(1360,1148550411902787771),(1362,9408708772937214533798),(1363,8781695141208057569443),(1364,1153058407294771353),(1365,70126220762173494508462216),(1366,100067571859607),(1367,20737523748),(1368,11363577191111565156377),(1369,810731500172943415),(1370,34156139382774986936344649),(1371,8302034752697527779514),(1372,72543445248124793991643189),(1374,1044951675273003144),(1375,89464679908407982143356964),(1377,15705358438),(1378,11806208973589176557600),(1379,11363464596172608610329),(1380,96717644530285399425548319),(1383,13825851516),(1384,229264282435652),(1385,14630748267),(1386,14630748219),(1387,1612345296145539113),(1388,11437274092115052650518),(1389,140204444549345),(1390,13577312604388260913200),(1391,13577312605488510935113),(1392,1153061708111552687),(1394,8486502193434623279290),(1395,66527701696548),(1396,8302039254097527685247),(1398,9187537021075908370600),(1399,77077802650524625250238646),(1400,17047404630),(1401,13577312605488510672937),(1402,77078171666487937311948987),(1403,1603343596931948585),(1404,1387190602604912681),(1405,810740296265965623),(1406,89464679908407982143356936),(1407,1153061708111790287),(1408,113261375979560),(1409,1153061708111732943),(1410,209464213282857),(1412,128658297348243),(1413,1612349146650828835),(1414,7932924203346387214472),(1415,1153061708111470767),(1416,1531305793096949828),(1417,71032767728592055201939643),(1418,3449191),(1419,1612349146650828841),(1420,34154552760098472675680297),(1421,9187518998432739565704),(1423,1058458075168858268),(1424,136904768413849),(1425,136904768299161),(1426,195720317935657),(1427,128658296758419),(1428,1053965471529771114),(1429,959370086870974611),(1430,8707921669111542030499),(1431,2555858464789129534723152861593606),(1432,1612350796187099206),(1433,74962256302719313584382120),(1434,1616909367972896804),(1436,7859141737248246145160),(1437,206716306726953),(1438,864795044384964757),(1439,855787295844245658),(1440,76774907099320766415782014),(1441,15168135351),(1442,842274297670394025),(1444,94569275646117),(1445,1121500773102297254),(1446,206716306726965),(1450,1603413422565081156),(1452,1153061708312830135),(1453,1711436585461579836),(1454,990912328102273171),(1455,140754199847065),(1458,486421748863377449),(1459,1657393389933281360),(1461,1396220891603853334),(1463,64685132263725575643144347),(1464,13825851543),(1466,1121499673456353443),(1468,9408956492909703970936),(1469,128657222451259),(1471,136905372475573),(1472,136905372786881),(1474,140754200436905),(1477,8302039254095380144290),(1478,1153061708312830127),(1479,1153061708514156719),(1480,140204444623079),(1481,128657491050555),(1482,140204444623080),(1483,93698835407627660078546982),(1486,111225787599529900138831945),(1487,8670969634721742831763),(1488,17047388244),(1490,767592345487454656394670039081),(1491,968391030826508441),(1493,206716306726937),(1497,15705210964),(1498,1387190602873372725),(1499,905298297328558149),(1500,119860995530836),(1501,1148548761561784510),(1502,123709756727494),(1503,96717644530288698296016921),(1504,136902688047273),(1505,855787295844245674),(1506,1058450378654703779),(1507,128656686538949),(1510,1058450378587398298),(1511,7416419872882147139734),(1513,119859250700378),(1514,8597191662327154942121),(1515,123159530635388),(1516,1121502422638174372),(1517,1153061707440644286),(1518,14631256189),(1519,140754602934471),(1520,14295793821),(1521,1080993118420090992),(1522,102265051635863),(1523,8043600154838470156311),(1525,819747501359243321),(1526,118208372875415),(1528,7859249836836194402440),(1529,571695147906778088109560628041891235020804),(1531,17047175293),(1532,72544109475048081323532424),(1534,15168086179),(1535,15772065955),(1536,8486502191234996043950),(1537,108208232837426736717086790),(1538,16108044397),(1542,128657491206234),(1543,15705260157),(1544,123159665344636),(1545,106389051217826614904102937),(1546,113261375848472),(1547,15704998013),(1548,71939757146614470708412578),(1549,34156213174254879254175785),(1550,105565599539264),(1551,1085496716369977517),(1552,7859182271295569412253),(1555,1144046255069847655),(1556,1044957722989633672),(1557,8781713157803979694253),(1558,1693453527530406009),(1560,195720317820963),(1561,140754200043673),(1562,140754200355017),(1563,140754199961753),(1565,77077692006095576947449958),(1567,96718234970215894344867865),(1568,7932955736791659724953),(1569,8670825501388973662362),(1570,122060220588185),(1571,1878118146360385577),(1572,1693459025088544889),(1573,8892344074403931758752),(1575,128657827389637),(1576,1523839),(1577,1657386792662081613),(1578,14429888691),(1580,1071986469458256035),(1581,1445688469493293076),(1583,8781695141206178521257),(1584,128655746375744),(1585,4058747602715808292905),(1586,9371810782839703584831),(1587,815249400968618132),(1589,2080827),(1591,8523364146486831153298),(1592,77078171621434346637320360),(1593,136904768397465),(1594,1144050659828088958),(1595,113261778681908),(1598,233659576467559),(1599,98966449619093),(1601,10920724722354997215240),(1603,15772082339),(1604,11806208975238511042597),(1606,96718751479049958145302553),(1607,15168102547),(1608,128106796474565),(1609,15705227350),(1611,128657088217147),(1612,1144030862041358433),(1614,1008923976758403130),(1615,13624737989),(1616,96717644530288697490612249),(1617,999917326991294613),(1618,136905372786872),(1619,8191259697812104462400),(1620,970579147049783329211019296774),(1621,113261912899638),(1622,123709756711060),(1623,1049462422531268756),(1624,136904298733751),(1625,136904298733721),(1626,9408825884121323061434),(1627,1013430327111508121),(1628,1013431426488434778),(1630,810733705035440277),(1631,195727835439212),(1632,959372836052836505),(1633,1035950524271755414),(1634,8892389116999288766630),(1635,15705161902),(1637,206724830036024),(1638,8560194582591139291289),(1639,12396711969873451384904),(1640,14020606462192798892092),(1641,140204444229785),(1642,869297544567750809),(1643,102266662002740),(1644,123159128162400),(1645,15033409632),(1646,8670956121172135600275),(1648,71032693923598063117959320),(1649,7890624882221308542132586534797318),(1652,231454445838377),(1653,8560244127685135638664),(1656,855786745484386458),(1657,306277763768557604),(1658,563009333223784508),(1659,14765694997),(1661,7859159753297432559769),(1662,195720653479981),(1663,136905372786913),(1664,1062978720179380399),(1665,999919527357005970),(1666,123159664623737),(1667,8781690634858376290470),(1668,136904701313193),(1669,77380144799411771832705225),(1670,7859159754946901352601),(1671,8781690632659889930414),(1672,120960574496915),(1673,1724175665335251888982071854546948),(1674,139650191564854),(1675,136901614280841),(1676,136904701288617),(1678,9187528014428490023111),(1679,1153061708111863998),(1680,67706930276891641863372936),(1682,837768498012176421),(1683,136904298733749),(1685,130857387475107),(1687,911217564834510601242796285999),(1688,7600914342914997690521),(1690,140754199945385),(1691,112162871140533),(1692,918837140670292132),(1693,11437274092114985525270),(1694,1080995314088116392),(1695,11437553318590484504614),(1696,14631059602),(1697,69520023853916902279889046),(1698,67707262250730974224760980),(1699,7121298999197572677802),(1700,486424497843773481),(1701,64684652522266773322612857),(1702,1053964373293908122),(1705,5050909321196418182810300444950690),(1706,1053963273782337722),(1708,544996034964021289),(1709,9408897926320587399322),(1710,128654941069364),(1711,70126184003807081819349128),(1713,120960574726297),(1715,12080635956),(1716,7896035225945421062280),(1718,8781695141208057634991),(1719,633897843965326331745513603272),(1720,1153061708514443471),(1721,9408852909567780593817),(1723,12080078900),(1724,1148554809949610209),(1725,88255385108873683681992741),(1727,116562058395732),(1728,122060220784841),(1730,105563922038933),(1731,1148544913472209071),(1732,123709756711108),(1733,9187550532427431878822),(1734,113263120859208),(1735,131956026589296),(1737,113262181335202),(1739,113262181335098),(1741,10872873109),(1742,17047617648),(1743,1785983),(1744,2080986),(1745,1008923978101014649),(1747,14093884489946221781047),(1748,986405430141468826),(1749,1144046255204180077),(1754,547233880191141913280371900569),(1755,136905372737737),(1756,855786745148760218),(1757,7121267470700773654676),(1758,77380661308241985597292726),(1761,1153058407294967977),(1763,8744603467186022228116),(1764,810740300225912940),(1765,103915929772194),(1766,117108794171540),(1767,959366237238042777),(1768,815244452360806546),(1769,55617266225361277433315474),(1770,121510733455532),(1771,1071984270166835374),(1772,17047437436),(1773,9408884439712907468966),(1774,9445602263833815408800),(1776,8375677594010597482646),(1777,128655075287094),(1779,119861129748566),(1780,112163139592379),(1782,11806641322452408827960),(1783,123709890977964),(1784,1080994217731006676),(1785,96718234970215894479085593),(1786,140204444623049),(1787,136902687924377),(1788,9408767324681045237824),(1790,136902688039081),(1791,136901614297225),(1792,594281948396686122976455434327),(1795,963883583378145401),(1796,7527140876319328665753),(1798,1080961228892078247),(1799,56826302738952798155849876),(1800,77078171666487937311948992),(1801,140203773452439),(1802,123709353722004),(1803,1080961229026295973),(1804,8781690628810458054811),(1805,855784546662473897),(1806,1148547112495603902),(1807,594281343638898662748470952072),(1808,9408839389971127525527),(1809,77078171666480240596091070),(1810,8080516169785152913555),(1811,117661570023510),(1812,633898146676441610717519790248),(1813,71032472495102539003814066),(1814,131406606360739),(1815,9371950412572107194489),(1817,9445818463005819003055),(1818,1013430327111753928),(1820,96718677547956825762471968),(1821,58337459986447837324140680),(1822,1157548814259364036),(1823,959374484850278546),(1824,7527140881267734954138),(1826,72544183117894342329466990),(1827,9408897943914652590243),(1829,1148544913002537134),(1830,6936804533563641110676),(1831,1058466873409659034),(1832,1148547113099706558),(1834,8892389109851255054537),(1835,1053963273782206618),(1836,24093073464),(1837,8892344075503913148569),(1838,120410818715796),(1839,117659959255191),(1841,136905372401833),(1843,139651802579069),(1844,102265454215293),(1845,136905372377257),(1846,7859182273494592667801),(1847,16643981419),(1848,16644915320),(1849,614090803668666511792611557433),(1851,139653681234045),(1853,128658296512614),(1858,17047568508),(1859,12483493912),(1860,631424381701505815357054107822),(1861,136353267695736),(1862,17047568509),(1865,2081002),(1866,98967321804837),(1868,117656066465865),(1870,8855473093253559672903),(1871,123159664623689),(1872,11275329576),(1874,123159665246332),(1880,13909898972857128427588),(1881,918833840860192924),(1882,2080954),(1884,1917114),(1885,1062978719843868847),(1886,12483289212),(1888,1143997876692525153),(1890,1148531167496462499),(1891,16107651184),(1892,8338788611661627687075),(1893,4464621031424040296501),(1894,9372067517708096766136),(1897,4612172442925030350889),(1898,1053959974776938602),(1899,11364059142800201285756),(1900,1062977620265361621),(1901,117661972267129),(1902,123159530406009),(1903,1144037464077221973),(1907,8670956115124821647541),(1910,584364524697841972512619298978),(1911,1071986469458526371),(1912,6936791021115222990996),(1913,37783101313542318113333289),(1915,131953878605936),(1919,122060220588194),(1920,122610245099694),(1921,628943057840675982739585441860),(1922,9371765743541136859193),(1923,16644522104),(1926,1053955574180626578),(1927,7121289989799294681236),(1928,932350688801276086),(1932,39216546534038167387220785825888510099),(1933,7527140876319328600212),(1935,954852191243280471),(1936,17047568510),(1937,13873095594086592053374),(1942,17046683707),(1943,17047175294),(1944,671102868958674997),(1945,17047683192),(1946,76773430940915565561577492),(1947,120960574767259),(1948,999920078253891770),(1949,8265105228603512340601),(1950,13825949870),(1951,206716306726967),(1952,5152326320066331323638861588832314),(1956,1049460773398085829),(1957,1148540515224338606),(1958,14832697541),(1960,824258248618221716),(1961,136351925117048),(1962,9408924974858399916207),(1963,9408956492909704298696),(1964,68310876637341842926805155),(1966,6936800029964349243545),(1967,7084387493899240202298),(1970,13208949749337790668870),(1971,1153061707239121071),(1975,544992183921860649),(1977,9150593984538508558517),(1978,1053925883809448021),(1979,8707723493685574607012),(1980,140202431144134),(1981,93699647046351407157313598),(1982,1153061707037991103),(1983,66527701794872),(1984,120410953269422),(1987,117111143022743),(1988,15168364731),(1991,8191340770858446053538),(1995,122060489162949),(1996,1144050659827368009),(2000,1013430877136019658),(2002,6678523090535762395284),(2004,1148554259388391624),(2005,131407344656581),(2006,8634067138824910708922),(2007,9408902456311715061933),(2009,12885942336),(2010,6936804533563976687785),(2013,77077655076579184211435710),(2018,8781713157804248129682),(2021,9408902456310104449197),(2022,8265105228603512209529),(2024,77077728922105571733528732),(2025,117660227444822),(2026,927846539149631651),(2027,1062978719843958959),(2029,1058469622255935695),(2030,846777347407683748),(2031,9371810779537410564153),(2036,10872905879),(2039,927845989192491182),(2040,9408875425917119824062),(2041,963886880973070394),(2045,14227767355),(2051,986405429805883578),(2052,423352640342439435601632133959858642149417),(2054,83571206004823),(2055,117657945735265),(2056,123159664853116),(2058,72544035543942852164706428),(2060,128656686301330),(2061,1040444776170946723),(2062,631424381701505815357053747346),(2063,5030617007163949876531875398778938),(2065,15503679651),(2068,1144037459111125077),(2071,819723310022991925),(2072,1013430326977274009),(2073,1117015867253096629),(2075,1085497268340744355),(2078,100616186830999),(2079,1013430327111630998),(2080,911196412949727950257708171366),(2083,990909029164687507),(2087,8191345281055881461946),(2089,71032472495104188405473458),(2090,8670956115125022974135),(2091,13422813256),(2092,14362820694),(2094,128658297020563),(2096,7010609527555859275949),(2098,2509049960989318357028),(2100,846779545692692634),(2104,1085496717510729884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc45083a31109 0xc4435081bd100a 0xd8422041bd808e 0x228c61d813f0176) (w 0x6f4434893b1242 0x72418f82a10906 0x11c34f86a117d6 0x17f445b41bd81da)) (q (w 0x23820e4c8bb1166 0x1242150c0470d42 0x375470f831f845a 0x22ca21ec5af05f6) (w 0x1b32257c859099e 0x7343a88c77020a 0x133c25a88628b43 0xd843d58d8c8b5f))) (q (q (w 0x226409f80bb0882 0x2acc2d7885f11f2 0x10f44cd81cd095e 0xa840e686e3036a) (w 0x1a840448027037a 0x6f607680470d3e 0x2d9443e8ab51111 0x8a150cc051572)) (q (w 0x13ac046843d8dca 0x19ac0208491092e 0x179460282a1060a 0x72415b89d9067a) (w 0x39ec23180730f72 0x2b5c0ba8b348393 0x53408f8dcc8543 0x12be005802c823f)))) (q (q (q (w 0x169c274810517c5 0x12bc297861d0842 0xa8444583051ad2 0x249474e88a7056e) (w 0x118c34f89491182 0x3b4371811f039a 0x16be04480470d42 0xf7c15084b51109)) (q (w 0xa845b2887c8543 0x1a840448ab90ba6 0x7a150c33d0d3e 0x30ec44385d306c2) (w 0x19ac24182b50542 0x168419e85af0b4a 0x1a8434f81c90dc6 0x3b40de84630112))) (q (q (w 0x10847c7401f808e 0x12bc2d7c52f0543 0x47c00f83051ad2 0x6f40e481cd0dc6) (w 0x11c34f86a10112 0xa846fc401f81da 0x2bc371873f0d1e 0x1a7c3508089003e)) (q (w 0x32fa00fc0ed008e 0x1c7c5238bf309d6 0x248a0dec29f0e3a 0x2764338886b0972) (w 0x22c42f788be8393 0x3b4c44542a19182 0x22922fecafb114e 0x202c42288890746))))) (q (q (q (q (w 0x39ec15085fd0ce2 0x30140e484631bee 0x6440de41c98622 0x2f8c01286fb0176) (w 0x33647138c151602 0x269441b800b10de 0x28d432e8beb0386 0x1b8c0e6826908c6)) (q (w 0x1a8434f801f0392 0x9602380ed0112 0xda42cf8afb00b9 0x2c43784af0066) (w 0x168419e85af134a 0x7240e686e3004a 0x11c34f86a10112 0x37e200fc01f01da))) (q (q (w 0x3184371873f0b5e 0x7e0768089003e 0xcf401182b70dc9 0x30146308de31aba) (w 0x1b8c2d78b70804b 0x234012405d839a 0x118c2758f97092e 0x17404484290b6e)) (q (w 0x14b425280470d3e 0x329a012c0ed003e 0x2c5451b857103ea 0x13ac34387990f36) (w 0xcbc1d4842509c2 0x9d45dd83250bda 0x30144fd838703da 0x118c6fb86b516e2)))) (q (q (q (w 0x17401285491b02 0x14b425284a107ba 0x1a7c044801f093a 0x380200fc0ed008e) (w 0x1a7c4a58929180a 0x11c350801f1286 0x1b8c2d78ace804b 0x37dc806405d839a)) (q (w 0x944948943026e 0x17434f86a10112 0x9602380ed003e 0x2c543bc8c050c69) (w 0x17bc48384691662 0x2ee4ab894b12a6 0x2ec2a48df7026d 0x9429684a107ba))) (q (q (w 0x3b400f894300ba 0x11c34f86a10112 0x9606689f6803f 0x2c2401281610061) (w 0x9600f82670cba 0x21ac44482cd16c9 0x17619e8c050ce2 0xac415582730199)) (q (w 0x14bc3478fef0342 0x417406682ac8177 0xbbc75c838504de 0x7c012807300ba) (w 0x11c350869f015e 0x1f1c02f40258112 0x176297868f1fde 0x17b40c585732081)))))) (q (q (q (q (q (w 0x174003813b08ce 0x1e643cd8b15146e 0x125c275809f0046 0x1cc2d280410922) (w 0x9423182f10cd6 0x2bc00f8c050bca 0x22402386a10d3e 0xe140e6814a804b)) (q (w 0x92c6ea405d8532 0x1fd47f789770342 0x1c297868f0d16 0x1a7c178866b0b4a) (w 0x1ce023801f00ba 0x19ac2d280bb000d 0x7c023805d0d3e 0x992057c02500e6))) (q (q (w 0x16fc34e821b0712 0x323c27485b90b66 0x1a7c24b8e3f18fe 0x11c00f805d06ae) (w 0x1cc7cb838b0112 0xb9464382ef030a 0x2c1443c40bb803e 0x2262066c6750046)) (q (w 0x3344508857099e 0x1fc24485cb183a 0xf5c73484970016 0x375428287ff0cb6) (w 0x1a2c3fa897709d6 0x6141ab80bb0a5e 0x1cc05782ef05ca 0x11c02e86a10112)))) (q (q (q (w 0x9600f8025190e 0x9402386a11d49 0x119c0b080d6804b 0x1ce003813b1686) (w 0x1a3c75c826f061d 0x19ac020849100e6 0x179400f80251bfa 0xaca057c0470d3e)) (q (w 0x5844c240bb904e 0x2d0c137856302ca 0x352445540d7870a 0x3b6479888f11ba) (w 0x2bc17880d71d71 0x27c01540af803e 0x35e24884970a0a 0x102c02f809f01f1))) (q (q (w 0x1fc156413781ae 0x52e24b8e3f04e6 0x8c3cc8a7f0bbd 0x335c60e80410b96) (w 0x16cc4bb84eb01da 0x10402f85cb191e 0x47c7f781370296 0x19ac039852f0d1e)) (q (w 0x2bb4643805d0112 0x7c0128dfd015e 0x1ce02386a10d3e 0x216a09bc3f306d1) (w 0x19d41ce88d3027e 0xcf4668879d0d9e 0x22aa0a5ccd7183a 0x23cc44788dd1632))))) (q (q (q (q (w 0xd84763814b02cb 0x4dc4c387ab09d6 0xad417886631bfe 0x2bc02e8aed00e6) (w 0x1a8404480251bfa 0x9600f80470d3e 0x7c57283851fe1 0x33d202ec0250a5a)) (q (w 0x1f7c27583c7065e 0x1c543788e3f109e 0x2d2c1198c050bda 0x38845b88c871776) (w 0x360477f8dfd0d7e 0x311425280c900ba 0x1a7c00f80250a5a 0x1a7200fc089008e))) (q (q (w 0x2d0c137830f0af2 0x3b2012c01f070a 0x1042488025182e 0x34243358c050bca) (w 0x7c0448463194a 0x1fc2be82ae804b 0x1f72023c273191e 0x11c71f82671392)) (q (w 0x11e00f866b092e 0x272202ec1f91dd9 0x94023407384e2 0x32944ca866a804b) (w 0x17fa012c01f004a 0x9bc2488e3f061e 0x11e17282f1070a 0x7e413285e51e31)))) (q (q (q (w 0x353440c806313be 0xe240d640af8112 0x1fc057852f0016 0x38fc2828c7f04e6) (w 0x1cc0c28491092e 0xbbc1788047003e 0x2d742e6404785ca 0xf5c7cb85050a5e)) (q (w 0x327c00f80730532 0x940238c9f14fa 0x185c6478808804b 0x7c03980250aba) (w 0xfc08f8d68804b 0x9400f80891a12 0xcf421e404793d2 0x277a076cd5d015f))) (q (q (w 0x27a4487414b8c1a 0x18845774047808e 0xd3c104832a835b 0x375a0dec269074e) (w 0x2bc3a841c3971a 0x1fcc05285d08393 0x31820fad023060e 0x7d417d8ea501da)) (q (w 0x11c15a8025003e 0x2342758089180a 0x3b66c48491092e 0x1dda0e4c1c918c1) (w 0x3a542348795134e 0x250c483888f1156 0x27c0e4895711e6 0x2340768463060a))))))) (q (q (q (q (q (q (w 0x124424b8c0509d6 0x362402382b50112 0x7c326801f2046 0x7266c4890e81db) (w 0x1ea43cb80cd0ea1 0x9940318790819b 0x27240b181590436 0xc1404f8357019a)) (q (w 0x13ac6ea81c908c6 0x124424b8c050bca 0x3b4023801f0112 0xf5a023c01f1722) (w 0xc42c440cd8a0a 0x3345ae86650d16 0x408c64f852f07de 0x3e5c0238995003e))) (q (q (w 0x401c00f8b91008e 0x14bc4884047808e 0x1b8c13b880881db 0x5664d786170aba) (w 0x20c02f41c9803e 0x1ffc3c8881f0932 0x26bc30b855d0a5e 0x354a0fac047003e)) (q (w 0x13242c18d2b046a 0x157472881ad07de 0x1f142e141ad8c2e 0x7d440f83ef139a) (w 0x185c0e481ad0a5e 0x22401280470aba 0x5143e04025803e 0x12841f690230392)))) (q (q (q (w 0x2f92023c01f0a5a 0x25c2128d4d00a2 0x2bec0578cd6835b 0x2be77b8c1d0906) (w 0x23cc4628afb02c9 0x13ac04680af12ae 0x3ce42e5803f01f2 0x47c0658d8b0cc6)) (q (w 0xaa43f085591dde 0x315404387c106c2 0x157430b89af1ca2 0x2f7c34f8047035a) (w 0x14b425284a107da 0x7c04480251186 0xc3c72b8490804b 0x375c02f8277020a))) (q (q (w 0x1994297868f0d16 0x7c81180250b26 0xcc1b440478392 0x22a043c145005a) (w 0x4140678413091e 0xf8c0308df7038a 0x20ac09d81af0cb6 0x21c31083e91bb6)) (q (w 0x408c0e480470f86 0x19943508df50fde 0x3ae4012801f0b26 0x1ffc3f08e50808f) (w 0x57c0188083092a 0x26bc2c1858507d2 0x164c023855d0c2e 0x2602018c025003e))))) (q (q (q (q (w 0x7c01280310a5a 0x70c3118224803f 0x14bc0d485230d76 0x9dc0384025803e) (w 0x14bc0d4830f0cb6 0x96012849106f6 0x93c23e85870651 0x375428284db03c6)) (q (w 0x11e19e89c48063 0x1242038c47d0ca5 0x70c6eb868f0062 0x14bc29180250c1a) (w 0xc60d48f0c804b 0x2bd431081450f86 0x2260128087803e 0x2be077855f00c1))) (q (q (w 0x13fc27089bf0062 0x18844d240318f86 0x3be3e182990276 0xc601280310111) (w 0x96432982190f4d 0x113422a8589035e 0x226030810509d2 0x22208fc6710c91)) (q (w 0x2266eb8dd52046 0x22427089bf015d 0x3bc018860d1bae 0x4072012c0250f86) (w 0x313c0d480cd16ba 0x9400f852f0a46 0x1aea012c0251f2e 0x141426d81e31c82)))) (q (q (q (w 0x7c7ab40319baa 0x5143c88f0c8113 0x2243e18af50c42 0x18478640cd803e) (w 0x67c3108d0681df 0x26fc2f880ef0f22 0x1f0c06684ff09c2 0x9400f85a90112)) (q (w 0x33600f89048113 0x17a012c31f0049 0x894077c3870c7a 0x962978791004a) (w 0x6f208fc11f1ab9 0x1a94482415f814a 0x22430680250d26 0x14bc40f4025803e))) (q (q (w 0x960ac80248113 0x56634a81c70d75 0x67e5258c171dad 0x6a634983810d75) (w 0x1720e1c6231b0e 0x3ae202ec00f06ae 0x23f418b41c5804a 0x185c044801f07de)) (q (w 0x71e29781c50aba 0x8bc68f86430b85 0x15741f784c90fc2 0x2240e380ed0c2e) (w 0x71430b855d0a5e 0x201c0e1881e81db 0x185c2ae801f1baa 0x13220e3d04f0387)))))) (q (q (q (q (q (w 0x16b40e4c3ef0fc2 0x3b47288f97038e 0x960e2855d004a 0x148c4c381c91ca1) (w 0x960e2802509fe 0x14b457a857f0941 0x3b675c801f004a 0xcc0d68ec51775)) (q (w 0x2ef404283ed0132 0x2162968a49142e 0x14b40e2c01f15e9 0x188404c84e48393) (w 0x72431081450a42 0x9404280ed0a5a 0x153c68740859d72 0x94306852d0f86))) (q (q (w 0x343a042ceb9010a 0x157429687c30b4e 0x88c0e340ed8c2e 0x9429680ed1f2e) (w 0x3aec68741c7810a 0x3e5c827850707f6 0x14b472880ed0c2e 0x2140e3855d0b5a)) (q (w 0x17bc4c44025804a 0x7c7d440858f02 0x7b4762832481db 0x1a5a0e3c275001a) (w 0xe1c34e41c9870e 0xe9442741e38c2a 0x1a9c34b41f584de 0x185430989a483f3)))) (q (q (q (w 0x1d22111c2990276 0x113432982070422 0x4140a2881909d2 0x7e61bd81f8844b) (w 0x77e12c818103bd 0x92e4a184cd120d 0x92e12586711651 0x92e125801f1ce1)) (q (w 0x4e61de81391245 0xa8649484bf10e1 0x39c2154c32f038d 0x212c5de801f0272) (w 0x9412584ff09c2 0x81c329413981da 0x187c708424b8b8a 0xaae00f80ed0272))) (q (q (w 0x187c15583810d39 0x712155c0ed0272 0x155c48241c581da 0x7c0e2861d16e2) (w 0x71609c82ab004a 0x940e28ae50199 0x278c2d741c581da 0x1a72155c61d0842)) (q (w 0x11f4329825918e2 0x44c15580530bc6 0x12c09c80ed0c0e 0x1c2194c025003e) (w 0x413c283850507f6 0x413a038c22b1f2e 0x1c4600438b9f2e 0x3b43038bbb004a))))) (q (q (q (q (w 0x113c12540718272 0x141c6ea8cb507f6 0x1c430389870842 0x7c0258139019a) (w 0x960e28329004a 0x306405287b71f49 0x18c21080610b8a 0x734703407198b2)) (q (w 0x38d409c84ff130e 0x9427f838b004a 0x1184089402581da 0x7341558e8a819b) (w 0x3d4c0128139003e 0x9600f802512b6 0x37a45ae81c700bd 0x1a5435d8a3f084a))) (q (q (w 0xe1c2978025003e 0xec41d98d6881db 0x4e62af805e8227 0x14bc29680ed1b45) (w 0x168c01e841081db 0x3b60768d54838b 0x1034207803b0b45 0xe1c01886948653)) (q (w 0x4e45534031803e 0x3b40188eb88273 0x3ae2018c52f2032 0x3c1c5c00b01de) (w 0xc6076852f0062 0x386c34a8dbb0d75 0x2dbc4b340ed8712 0x2b443c186611892)))) (q (q (q (w 0x3ae413a81c71bd2 0xf1c1ea8e5700be 0x1a44297852d0922 0x1a440908031004a) (w 0x252a090c0310466 0x36e402f43b18ae2 0x3ae426d8dd5133a 0x37546dc80ee8767)) (q (w 0xecc09040ef89b6 0x48601882330d22 0x14b41d9c01f1ee5 0xc3a1f1c121077b) (w 0x104675c83ef84d2 0x46c21ecd37038d 0x17c135865d02b6 0x1044273444d964e))) (q (q (w 0xf8c1ea8c4f089a 0x1a4429786230242 0x14bc66380250062 0x254400f8e6e8063) (w 0xaa018c01f0062 0x26ea090c52f001a 0x3eac57a43e38b96 0xc4270801f0922)) (q (w 0x34257840e8823 0x188424087c30132 0x94282801f15ea 0x252c3be8f648133) (w 0x10c2226cc051b92 0xaf472c443182d2 0x113645588c5089a 0x19844b384310ad1)))))))) (q (q (q (q (q (q (q (w 0x1dc2218ca7f0f0a 0x1a1c1978671038e 0x179422684310f32 0x14140318481180a) (w 0x9420884eb0a0e 0x9bc11b80e2889b 0x7c1c3844d0c8a 0xc42088099013e)) (q (w 0x8de3148af481c7 0xca2226c01f0062 0x113457a845d08a6 0x38c00f80250062) (w 0x104401884970132 0x7c4c088108133 0x38fa071c031004a 0x26604c80e320ba))) (q (q (w 0x255c4558ecb1189 0xaa434340e392a6 0x10c40a2879900be 0x26ec61642a980c6) (w 0x397c5fc84e88653 0x3604194803b1a8a 0x13ac07182a9089a 0xf1c60285050a0e)) (q (w 0x104043848f004a 0xc420880990bca 0x1aec0f381f48653 0x197434b856302c2) (w 0x8da218c26f070a 0x36044084237803e 0xca41548237089b 0x104043843101c6)))) (q (q (q (w 0x9400f8099078e 0x375428384eb0062 0x104460285e50a0a 0x1952043c01f1ce2) (w 0x388a04cc7970ce2 0x26476281c70692 0x411c00f86250836 0x26627184e10932)) (q (w 0x14c071ca8715e9 0xc404384e10132 0xe1c8304099803e 0x3c346c09032846f) (w 0x8dc00f8031004a 0x9a404c8dd5069e 0x74c41c42a9810e 0x34e41bd826503a2))) (q (q (w 0x5fc00683250436 0x9a41a7823703ce 0xaa4082815e83a3 0x2646ea850503a2) (w 0x21c012896f0bca 0x7c07184e08133 0x2052071c02507aa 0xe9c082817f13f6)) (q (w 0x38c6ea848f037a 0xc4012809907aa 0x11345e34031810e 0x7c0188e70810f) (w 0x26617f8bce8063 0x3ae2071c4551a99 0x57e6c480318062 0x86c0b48ae71ce1))))) (q (q (q (q (w 0x4ec19083151ce6 0x41a0e8cc050bca 0x9947dd81d100ba 0x52402a90310076) (w 0x154c20a86a9022e 0x18c23784550aa2 0xf547d58bc70082 0x13842f2815f078e)) (q (w 0xc427f8523142e 0x2de2018c025003e 0x7c0e68e471e76 0x176297852d0062) (w 0x14402785eb1f89 0x2c3c55286ba822f 0x9ac7ac415f8342 0x3cf402f81e50ac2))) (q (q (w 0xc4012801f038a 0x158406b41d18a5e 0x27c090861f0ffe 0x14140188025092e) (w 0x1d044b388a881af 0xd841c082bb0546 0x22c046840d02b2 0x17c0e2815f019e)) (q (w 0x196c2ae856107e6 0x3f2c3ff85cb000a 0x1b147a5861f03ca 0x1742968031004a) (w 0x136426d8dd509d6 0x14bc24885050902 0x35e24880d7003e 0x15741f98b2b03a1)))) (q (q (q (w 0x3f2c3ff8005042e 0x3754297852d0c3e 0x4864b7803109b2 0x2c01984c903a1) (w 0x25bc09087d5001a 0x3754282848101ae 0xc4297805d0922 0x35e0e6810680bb)) (q (w 0x105c07084a507e5 0x1c0128497081a 0x187c0d4869c8243 0xc40afc01f02b3) (w 0xaac723802a8353 0x340a015c031004a 0x120409041c58842 0x70c282802b038a))) (q (q (w 0x38fc02e84910062 0x486155800a8057 0x7c01586fd1021 0x7466c088208057) (w 0x1740d480250056 0x27ea0d4c3b30057 0x17401881a917fe 0x146e3405d8056)) (q (w 0xac4b8805c8353 0x20241ff81388057 0x157430b89270112 0x20545bc405d8a5e) (w 0x14bc29681cd1c8e 0x1d7415a8a948113 0x340cd856703aa 0x85c1098f07102a)))))) (q (q (q (q (q (w 0x10420585a30b96 0x174044852f0a5a 0x15400f8031078e 0x9401583d50152) (w 0x3ebc1f18c2c8273 0x15840068c871e0e 0x74e09b802d0076 0xf5405480550272)) (q (w 0x174044852f0a5a 0xc401583c7004a 0x14b4408405d803e 0x249a02ec05d003e) (w 0x185c4c385591922 0xc40e18e510aba 0x1eca044c02507aa 0x74a09cc1cd1c8e))) (q (q (w 0xf1c0188139000e 0x15400f805d0112 0x9401583d50152 0x27ec0ac800c8113) (w 0x174018801f0112 0x22400f88108113 0x129464380ca8273 0xc4044813913f6)) (q (w 0x19d474a408980ba 0x1e0c523856b1a4a 0xaac0e24139985a 0xc402e8089038b) (w 0x203c33a902e80bb 0x3c1c0618c9d1efe 0x3f2c32d85cb103a 0x15426d84d90ffe)))) (q (q (q (w 0xf541e380a91a22 0x2c30f81cd0a5a 0xac018852f00ba 0x7c408801f004a) (w 0x32442c540898a5a 0x185c4c387e10ab2 0xc40e18e510aba 0x4820e1c02507aa)) (q (w 0x56401841d3839a 0x25a0f3c01f0112 0xebc00580f30842 0x1a7434986bb0756) (w 0xc40e9801f013e 0x7c044805d1022 0xec408421383ce 0x84c30e81370272))) (q (q (w 0x1740e98f07000e 0x70c1e380250062 0x1e00f802b0112 0x1c322861d0015) (w 0x174018801f03ce 0x56400540078112 0x9400f80071b02 0x1e044805d0062)) (q (w 0xc40038bff00bd 0x1747e68b7880bb 0x176297852d003e 0x375426c81a91855) (w 0x86410b8b2a8113 0x40402a8c2b026f 0x3444067808b09be 0x2c30f80ed0112))))) (q (q (q (q (w 0x174007826d014a 0xc400f852d0a5e 0x1c012802b07aa 0xa5424784e280bb) (w 0x17ac10c82170236 0x187c02f8eef04d6 0x941ea81c5039a 0x281440a40898062)) (q (w 0x2dc4745800d0066 0x22401881c5003e 0x226015800700ba 0x57a076c1370bd5) (w 0x3752080c03100ba 0x2c5cf861d00e2 0x2240e980ed0202 0xac1ea800700ba))) (q (q (w 0x35a003c031004a 0x20ba015c61f022e 0x3624003405d9536 0x1ce45a6805c80e3) (w 0x1d7452c8c150f12 0xb43e58b55097e 0x2b3c0068a1b10de 0xf1c63b8b711d16)) (q (w 0x261c015801f00e2 0x1c2918a1709fe 0x271c478405d8062 0x3b9c1bd838516aa) (w 0xf1c0158e8b12d2 0x261c02e8d89092a 0x138420f801f142e 0xc4003852309fe)))) (q (q (q (w 0xac0408cac8057 0x1e0038523142e 0x3122015c25307b1 0x3ba018c19f0f06) (w 0x3ca02ec491070e 0x3ae2038cd450612 0x176297901900ba 0x406c0d3819b203d)) (q (w 0x7b419788970396 0xc441c381c70206 0x1c30a83c70a5e 0x17c75c8e57003e) (w 0x1c30a85bb00ba 0xe240d3823a80bb 0x3ae41c38db88113 0x17c02e8dd509b6))) (q (q (w 0x14bc296801f1d12 0xfba06bc3bd00bb 0x13444a140ed870e 0x3be2b68e87182e) (w 0xf5402f843d1f59 0x3ba080c52f004a 0x534068840901e2 0x3c6c04480410ca6)) (q (w 0x93c0bf81e10352 0x284408085071baa 0x185402f826b087a 0x14bc2968007003e) (w 0x9406b83d500ba 0x14bc296801f1d12 0x10d47aa83a880bb 0xe1c193842508ee))))))) (q (q (q (q (q (q (w 0x940828b5d04ee 0x1740058eb9000e 0x14bc1c540898a5e 0x22602e8089001e) (w 0x12a06bc05d12e2 0x305c682404b8b1e 0x14b46b180ed1ce2 0x22400f852f0016)) (q (w 0x2d744bb410180ba 0x3b408080ee822f 0x35c6278089022e 0x7c02e852f0016) (w 0x22600381e300bb 0x2042018c0311119 0xc466680cb140a 0x41c0718a250d36))) (q (q (w 0x1740448d030a0e 0x1c02586150922 0x1c2018c01f004a 0x15240124071829a) (w 0x1c603880d79022 0xc44db8d4d12d2 0x12442838089144a 0x9403186150d36)) (q (w 0xc600f800700ba 0x2fc2044c47101cd 0x109401984af08ee 0x13844df8089001a) (w 0x22ac4f8894a81c7 0x34407940e7823e 0x39c6c08309011a 0x103401d83dd07d2)))) (q (q (q (w 0x53480c8471082e 0xc407182230a0e 0x1c012801f0096 0x224274403180ba) (w 0xc4071c145020a 0x7c01280070096 0x38c012403180ba 0xc471f40e3800e)) (q (w 0x1c025805d01c6 0x1c0fc801f004a 0x376a018ceb900ba 0x3ac433040e3834a) (w 0xec0ff8e7112ce 0x11c46c08811082a 0x26fc5e38455015e 0x7c003804b09c2))) (q (q (w 0xc440128031078e 0x342057c05d0276 0x39e09d85ff1776 0x34413b887b0449) (w 0xe1c5b88d811cbe 0x4ec003802501ce 0x141c6ea848f00e2 0x174025813b015e)) (q (w 0xc41ea801f000e 0x51480c4031804a 0x1c01886150c26 0x3c2018ceb900ba) (w 0x7e400340718076 0x193c12d85e8815f 0x3eac5e38471153e 0x2bc75c40e78d4e))))) (q (q (q (q (w 0x1242018c05d0062 0x358c02e84e1010e 0x21e00f8031004a 0x7c003822301ad) (w 0x3b6018896f00ba 0xc44b7805d01ad 0x22468140ef803e 0x38c152880c8113)) (q (w 0x22448580a51bb6 0x94512869d0646 0x99c2828507000e 0x185430983228113) (w 0x1c02580ef0112 0x1414283805d003e 0x3b40128031010e 0xb401780f08113))) (q (q (w 0x5fc082814d061a 0xe9c0de82910302 0x7c1348d370446 0x102432940e3800e) (w 0xc8c07881a9049e 0x3754283814d1416 0x6b46a6848f0a0a 0x38c00f80070096)) (q (w 0x14140128089091e 0xc404385071baa 0x123c0718aef00ba 0x141c6ea85050112) (w 0x3b602e8031010e 0x10ac3ac8c170e69 0x3eac30a861309d2 0x7c00380ed0c1a)))) (q (q (q (w 0x94044848f01c6 0x21c2838dd50a0a 0x7c06b805d0062 0x11c419140d780ba) (w 0x1c0128a250ca6 0x25c35f8de081db 0x18347d586130ac6 0x19c0d48c6701da)) (q (w 0x123c07180d704ce 0x141c6ea85050112 0x94003804b010e 0xc6018805d003e) (w 0x375412d8a9f0645 0x2bc07384e10a0e 0x1a6c353808907aa 0x7c025805d0062))) (q (q (w 0x2052018c007004a 0x18fc0e68e470242 0x14b400f80070062 0x41c402f405d8a5e) (w 0x7c4088d110152 0x19e003852d0062 0x3d2a043c3fb1fa1 0x136460f405d80ba)) (q (w 0x1740338dd50113 0x194202ec031000e 0x15742ac406784b6 0x3cda04bc0631ca2) (w 0x1742718031039a 0x1e044c58802815f 0x35c3308f0681af 0x207438d80b7056a)))))) (q (q (q (q (q (w 0x3e1a06bc811013e 0x39e25084a507fa 0xd5c10d80d70309 0x1e044c588da81af) (w 0x1cd415a8f530cc2 0x22c06787591b6a 0xd8407380d7014a 0x1374329805f0d3a)) (q (w 0x79412790370cb6 0xfec0a68087183e 0x25c05785071baa 0x181c0e6869b144a) (w 0x1c02580311caa 0x21e02e801f004a 0x2dc40198a051325 0x3a2c5cf800d19b2))) (q (q (w 0x261c00f808700ba 0x225c0ec40af8062 0x1374638832b04b2 0x1f5425785c50d3a) (w 0x3340f58dd70cb6 0xfec62c801f0556 0x375400386070a0e 0x11c4210824a819b)) (q (w 0x33c62c8d92819f 0x181c6ea850707f6 0x17404380af019a 0x7c01280070096) (w 0x123c20940cd8062 0x48407184af0066 0x3164043805d1caa 0x375428383fb019e)))) (q (q (q (w 0x181c00f804b015e 0x33401280070062 0x33c0438f3c80bb 0x2bc6ea850707f6) (w 0xc4303801f0096 0x17602e8025000e 0xfec02e86a700cd 0x12c05785071baa)) (q (w 0xc43038025003e 0x1a94685401f800e 0x94003801f0a46 0x7e2cb8c5e800f) (w 0x2272012cc971199 0x1c4b04031800e 0xc40c480248097 0x19fc3654025800e))) (q (q (w 0x1c01881890a5a 0x12b44914031804a 0x942968031127a 0x15742ca8914804b) (w 0x7347fd88cc8063 0x7343648007004a 0x962968007004a 0x35fc29684ad1c4d)) (q (w 0x14bc66c852f000e 0x1c52b4025804a 0x19e375817880bb 0x943e181cd1585) (w 0x2be0e689d8810f 0x22d40598d5910fd 0x1aec5dd85ed0986 0x7340438c930d2e))))) (q (q (q (q (w 0x941c3800700ba 0x8cc35d81f5015e 0x324c5dd86971532 0x73402e8063004a) (w 0x2eec6494087870e 0x7341c380870c2a 0x2dec467408780ba 0x1292057c08700ba)) (q (w 0x18c04380af035a 0x940ac80af804a 0x23cc16186d08167 0xd8434d8a25118a) (w 0x1e044c5861f1776 0x17401290590cea 0x21c0bb80af0166 0x3cfc45a405d800e))) (q (q (w 0x3cfc474408791c6 0x17404384c31176 0x187c51280b30d36 0x1760128007015e) (w 0x1a5c34e86150d75 0x21c1c38f52810f 0x21e02e895b004a 0xe0434e861f1ce1)) (q (w 0x176012805d010e 0x174043c1891d71 0x347426440af800e 0x8d403180af012e) (w 0x1c02e80431b0e 0x13c5f24097804a 0x10d42f584a509c6 0x157475d85c91be2)))) (q (q (q (w 0x8c44ef8097015e 0x10c0c48d870c46 0x176012800700ba 0x25e03681550369) (w 0x2be30b855d103d 0x1a5a059c15d035d 0x20ca066c69d0fa6 0x1c3ba40cf800e)) (q (w 0x174410804a81af 0x264406b40e3804a 0x128206bc0e30096 0x2eea071c13b08ba) (w 0x39ba073c9e71e22 0x3b606b895101ae 0x108451489e30319 0x1740768e8b0c3a))) (q (q (w 0x256c7a980d70096 0x1c043404b81ae 0x1c9c34640878096 0x157405784211332) (w 0x10c043814b015f 0x1c025805d004a 0x1c2588bb2804b 0x3cfa025ce711926)) (q (w 0x252c4798957010a 0x19c402ec953118a 0x1f0c0258f7907ba 0x9435286a90a46) (w 0x15c45048f3e810b 0x21445f88ed128e 0x2eec2f68f7907ba 0x1aa429183870f86))))))))) (q (q (q (q (q (q (q (q (w 0x21675c804b004a 0x1c48c84cb10e1 0x244a043c025196e 0x21c65b86711eea) (w 0x94003804b010a 0x148c0e4404b9ce2 0x12e75c804b004a 0x3b6a042cf6717b5)) (q (w 0xfb47bc40d7800e 0x3b602580d7159e 0x38c02e83dd1ef1 0x39a02ec0250a46) (w 0x35c567805d010e 0x148c35286a901da 0x389a02ec04b004a 0x3df45ed40878962))) (q (q (w 0x9402e80d701cf 0x1743388ed480bb 0x19c402e40ed800e 0x2c006877081df) (w 0x9429180e28203 0x148c4c88ae481c7 0x27744804107804a 0x3de452983e70cc2)) (q (w 0x1aa4291882101c6 0x1a944a780071226 0x3b40778eb9004a 0x3b2025c05d0096) (w 0x39c4025802501ce 0x1763bb863a8097 0xdc2071cb110525 0x39e4be839b0c62)))) (q (q (q (w 0x2c0198a05010d 0x7347238d7f16e2 0x12c47e94087800e 0x12c0438edb019e) (w 0xc6476d40cf800e 0x23744c6866081db 0x187c6cb40ef8586 0x2dc14e83611776)) (q (w 0x19843c0898b0586 0x21c0768a6d0586 0x2dc0778675000e 0x1c04380ed14da) (w 0x9435480870b9e 0x3be0258087068e 0x208408bc61f1449 0x3bc06780250a46))) (q (q (w 0x148c05740cf8096 0x35a057c063004a 0xaac35280af020e 0x1c7f940af804a) (w 0x19d402580cf0556 0x2be02580cf015e 0x2bc0128523156d 0x12c06784210556)) (q (w 0x21c00380ec815f 0x148c0428820810f 0x12c0578087004a 0x9429180af15fe) (w 0x73474540858096 0x256c7a980850096 0xaac7834087810a 0x12e0258085010e))))) (q (q (q (q (w 0x10c0c48d791d71 0x1e012804b000e 0x1c63a40259c5e 0x4bc096829c8097) (w 0x1c7c3988bbe810b 0x21e45681f710e6 0x34ec05b8a490fc5 0xcc455887111316)) (q (w 0x21cc48d804911be 0x24ac45688c711ea 0x21cc46f8331012a 0x22b4463891b060a) (w 0x12463288f505f6 0x12617783011b42 0x1260248d090085 0xafc0c889d1162d))) (q (q (w 0xbf46e780f8812b 0x6740ed40af815a 0x33e01780d102fa 0x35e0da806307e5) (w 0x10dc1aa8e4d00a9 0x1c6c20a84130282 0x772076c2ff0076 0x152077c1a304a2)) (q (w 0x2af2083c3550fa2 0x2dc41f480ed0156 0xbfc01d859701de 0x33c1f38abc81df) (w 0x46e0be8a93001a 0xec055809d1b36 0x127c4fd411f85fe 0x5f40d080d7018a)))) (q (q (q (w 0xec128806d03ba 0x35e07680ef05fe 0x30c11481811359 0x113c0678417001e) (w 0x28d406b8b7107ce 0x1c6c07681470282 0x3bc17f803b023e 0x33e2588af08187)) (q (w 0x8206bcba11e66 0x379c4944021800e 0x47e0a3896081db 0x167c17f803b1ad2) (w 0x9b442341218186 0x125c6b180d10876 0x358a068c1210156 0x2ac24b88470876))) (q (q (w 0x4be5dc89188243 0x167c17f811f0e35 0x34413381210186 0x4845ea80c2823f) (w 0x34c209bc0d104ce 0x35c6b9837f0a52 0x99c09081370b3e 0x41a06bc0c301a2)) (q (w 0x11bc23a8b7106fa 0x29c06f813701ae 0x34617f80d1023e 0x14c470e8cd51d71) (w 0x5f471d8b711b42 0xbfc01d871b1b36 0x30c2cf80ef0042 0x31546e940d781a2)))))) (q (q (q (q (q (w 0x31417f80d701be 0x50438d40d781a2 0x1282083c2ff014e 0xdec75c411f8a62) (w 0x167c07780211b42 0x47a090c0d70186 0xe045b8811f87ce 0xcac0f9802e826f)) (q (w 0xbe1c8834904d2 0x94411a8dd103a9 0xbfc01d8137005e 0x840838109018e) (w 0x31407780c30b3e 0xbe06b812101a2 0x30e29980070a6d 0x38ec00640d1894e))) (q (q (w 0x2a6c06840d782fa 0x35c019803b005e 0xec17f80f5013a 0x130c4d140d1805e) (w 0x167c4bf8f331742 0x2ac54d80d11852 0xbc01d82ff01ea 0x2ac54d896081a3)) (q (w 0xbc01d82ff01ea 0xed45ba876e81df 0x167c6fe8aa90226 0x26417f803b01de) (w 0x1b204cc063005e 0x11b402a818104ae 0xec2cb83e9082a 0xbc5478099020e)))) (q (q (q (w 0x35c019406d81a2 0xbfc07a809d00da 0x15204cc02f0076 0x104c1b4843703be) (w 0x2af2077cbd51abe 0xbfc07a80ab0b2e 0x3bc04c802f0076 0x1b406b89fb0132)) (q (w 0x41c055809d01a2 0xbfc01d80f51536 0x25c0ee402f805e 0x399a036c2ff0076) (w 0x25e3cb8d41000e 0x7740ed8257030d 0x34633989568133 0x24dc4a184ed1231))) (q (q (w 0x330c25240d789e2 0x125c71f807f01df 0x41e7da805480ff 0x44e1988c5b1589) (w 0x23d4456851b12bd 0x4de19e88408243 0x1c4c09082811f66 0x4846b3808d0e62)) (q (w 0x4e604687310e26 0x24240a2c4cf10e5 0xe720a5c66f128a 0x23cc09f836f026e) (w 0x250c43888c51156 0xad409c814b12be 0x125a09bc66b0602 0x4dc09cc4951e9a))))) (q (q (q (q (w 0x34dc1ea896e826f 0x33c459e83268297 0x5560d08aa4829b 0x56662886e31d25) (w 0x239a0aeca4501dd 0x24720afc8b906de 0x25ac7af417797ce 0x19ec468418598ca)) (q (w 0x66e2c68a70831b 0x19bc3a681891b41 0x67e7128b2a833b 0x10ec0d1c04f0a21) (w 0x67c24b849502e6 0x5ce134800f014a 0x21cc003867310c9 0x12e465282fd0cde))) (q (q (w 0x24740508c0c833f 0x67c003869f0ce6 0x237c54589548143 0x19bc05086750ce2) (w 0x67e26789088143 0x28667f80a119b5 0x14420d2c5d31de5 0x118c4b78d630876)) (q (w 0x1c42841a7815e 0x1ab461941a99076 0x6d63578dc2835b 0xca0dec49f062d) (w 0xec17c80c50236 0x157430284608237 0x70e6d08e931baa 0x19720e2c493060d)))) (q (q (q (w 0x1e5a0e3c1c50512 0x7120e3c1c70abe 0x250a0e2c1c7014a 0x71e52a900f0d56) (w 0x226c4fa8b95026d 0xbec2af8d9b038e 0x31bc09b41c9838a 0x226c5ca865d0106)) (q (w 0x16340e282fb0392 0x12540e18940826f 0x16340e38137172a 0x5ca0e1c66b026f) (w 0x1cc43cb839d065e 0x31440ac829b0e3e 0x4fc160895f06de 0x6444a188f310e2))) (q (q (w 0x5664a588c5111e 0x1c2448380370375 0x28ac33587210b32 0x564455830707a2) (w 0x23cc4af888f0322 0xde4a58871118a 0x21245b88aad085d 0x56625084a70a56)) (q (w 0x1d2466e81f1071d 0x24dc4a986e30f2e 0x2efc33c8677065e 0xdbc307871f0e62) (w 0x403c4a0887112be 0x23cc46288ab1286 0x116c1f3842882e7 0x7c43a487c0838b))))))) (q (q (q (q (q (q (w 0x5640e286e3159e 0x15410881d882b3 0x129c07785df0802 0x23405b84971cba) (w 0x1c4c38f82811522 0x372c1ce873114fe 0xdbc0ac832f0752 0x231445588f3056e)) (q (w 0x368474986e30ade 0x4fc4a081730316 0x250c4af8871201e 0x166c35c415991e6) (w 0xc145af81738cd6 0x1ae20acc159038f 0x16541828665026e 0x4de0ac894b1a12))) (q (q (w 0x4dc17d8e6b1d99 0x1ae461a8840826f 0x5642c681c282b3 0x246201bc137006e) (w 0xdc5eb4137898a 0x56617d8ca4806f 0x2b3a0b9c1730cd1 0x163c20a41c38ce6)) (q (w 0xb4703881508f6 0x726006800b0066 0x105423d84a71029 0x2c019802d16e2) (w 0x1af20e5ce8b001a 0x336470389fb15d2 0x340058d8d099a 0x20f20e5ce8b0396)))) (q (q (q (w 0x72c01081c38386 0x72c25381c88397 0x34005803316e2 0x129c6a541c99d16) (w 0x2dc416e8c1501ee 0x340058033005a 0x2a6c60a41cb856a 0x2dc47138815097e)) (q (w 0x736006800b005a 0x2dc40e58739094e 0x72e006800b0066 0x3d471380ab1e3d) (w 0xb6c63b8c15094e 0xad40e5882f059e 0x2c019802d16e2 0x38e43cb41cb801a))) (q (q (w 0x31dc330878d0d9e 0xac409a80ab06c2 0x2dc43ea80f701ea 0x12c43d681cb005a) (w 0x12fc60a800d0016 0x40207bce8b1c4e 0x1f542d18af70f0e 0x3400580110066)) (q (w 0x21bc56741019602 0x3a2c08085ed140e 0x2c04006800b0022 0x444e584128023) (w 0x19843c18a4702ea 0xbb41718b0118ee 0x724019802d01ee 0x340058e070396))))) (q (q (q (q (w 0x3a2c71384bf182a 0x11c3cb4011905e 0x1c39540f7811a 0x38e41b7867307ca) (w 0x3dc0788135159e 0x2dc4330878d0d9e 0x3400581cb005a 0x3a2c71384bf182a)) (q (w 0x460088cab105e 0x2be207bd0310385 0x1e0c58080f11496 0x4433081cd028e) (w 0x1eb460a80f718ee 0x389c40a84b1097e 0x34005802d16e2 0x2c3e08e8b0396))) (q (q (w 0x1cc41cf4011801a 0x2c04b402d8e3e 0x2b84581800b801a 0x30a41b4400d8d46) (w 0xfac2c98981012f 0x18402f800a81e3 0x10bc1c78b3e80bf 0x2192030c2690212)) (q (w 0xb5c0dc40f78972 0x283c2b34101848e 0x2c2948afe826b 0x1a840e4cae10387) (w 0x736298800a8397 0xec063814f1619 0x74e6ea8d62829f 0x24720eac6a313fd)))) (q (q (q (w 0x19ec340892b000e 0x7762ae8cc483b7 0x26643f58065087d 0x138408e86190aba) (w 0x19651484210a56 0x11cc005855d0c21 0x4762c886050cae 0x77e2f084790c9d)) (q (w 0x12c448d83330ab5 0x78e6f78da083c3 0x12fc0f0814310e5 0x2c54684731256) (w 0x96412981df00aa 0x18142ae895d023a 0x26646d0411d8b22 0x50e32382530016))) (q (q (w 0x2a0efcfdb1b41 0x786302865308e6 0x157430881df0015 0x79652d890883bf) (w 0x7842f181e303bd 0x50c2c8855d0c22 0x1334484411d823a 0x13340f28c748287)) (q (w 0x1574302894512ba 0xd54083411d823a 0x162a083c2f31842 0x60a0efc0330fc2) (w 0x142c24a41e1842e 0x7cc83441e3815a 0x79e0218da083cb 0x17a0fac9bf00bd)))))) (q (q (q (q (q (w 0x141c02140a38146 0x7e65e088fa83ef 0x3422109c4c111f5 0xe3c1924217860a) (w 0x88e3508da08437 0x21cc4a284b91255 0x8a61c18c42844b 0xa2c24a843b092d)) (q (w 0xb9c51842339a6e 0x28cc5308abe8497 0x94e5c7800a849f 0x42425380650389) (w 0x2c04081191092 0xc94195837706f2 0xd2417b85db0522 0x328a0e2c26917b2))) (q (q (w 0x464084852b15da 0x14c425242578102 0x86c424800b04b7 0x96c1c7421b8656) (w 0x366c04083270016 0x176c0f9829500be 0x71413482e50436 0xcac12b800a8437)) (q (w 0x86c14782910bb6 0x147c430421b84d2 0x20408c8061094a 0xc941c18849070e) (w 0x186134842f03e2 0x11ac02984231855 0x1b8c253818303c2 0x10d421141e180c6)))) (q (q (q (w 0xa4212bc5c30b92 0x2124030829503c2 0x10bc19283830472 0x1860e2826903e2) (w 0x9a403089af0435 0x71652c889080c3 0x1b6a0f0c2690655 0x18d210dc6c10792)) (q (w 0x2a12dc5f71052 0x1ae2132c6090c16 0xa2633586690b32 0x58c13bc27700bd) (w 0x9820b1c9d7085e 0xa2e1dd83c10456 0x1a54151c45f0185 0x2a154c697054b))) (q (q (w 0x9b402f42ab8a52 0x25c250426b84d6 0x2c0c587800a84db 0xaee0a3855a8563) (w 0x224216bc2ab1539 0x89c13042e78cde 0x81c192422784de 0x81e13783b7044e)) (q (w 0x89e0a386b10781 0x11fc02881231add 0x98635188228247 0xc2633e8b9311ad) (w 0x3232045c08b00bd 0x15aa186c7ed149e 0x2b5c0ba81bb07f2 0x1c2438e8a470322))))) (q (q (q (q (w 0x24b20ddc7211342 0x2a041844317896a 0xc6625e88648613 0x250a191c6a313f9) (w 0x187c0054137826e 0x131448643298c3a 0xdbe2988d70868f 0x48e23f81230291)) (q (w 0x1a4a0a4c16512ad 0x8d40d9437d8a4e 0x262c1b089b48367 0x6e42f687030d2a) (w 0x1ca211ac17513a6 0xadc11a438b9bee 0x254a11ac2470322 0x3a4a1c8cc0f15a6))) (q (q (w 0x34221cdc391000e 0x83c0c343a785de 0x1cc01387bb1556 0x9e2ca82ef1782) (w 0x1ce33583010d71 0x284c37841878cca 0xeae27f851f1646 0x6aa1d7c0ab1a41)) (q (w 0x77a019c033093e 0xf3c4f0827104e6 0xca0d5c97307da 0x196c1e740338c4e) (w 0x25cc1f680330356 0x129a019c2f1188a 0x3e242f8857b018a 0x69c2a68b38818b)))) (q (q (q (w 0x24ca0d3c2fd1ac6 0x3466ce800701a2 0x90a0d5c37b0775 0x5c61658171152e) (w 0x52e134814b19f5 0x77e0c882b91905 0x1702121c2b9188d 0x3ba15ccc9f0f8a)) (q (w 0x2ac7a843b3818e 0x69e0d38a82876b 0x8ac70b43bd807e 0xabc0b08d428457) (w 0x9d413b41618cb6 0x2f3471689e284ef 0xf0411583ba855f 0xf3e4e1805e8457))) (q (q (w 0x1a5c34a861f0555 0xe1c0e143d18d42 0x21c20e1c6a107a2 0xf664a188f3027e) (w 0x2b84349861d0015 0x7c411d43e38d46 0xfce315895e87df 0xb5e3548b0f05ad)) (q (w 0x45e03180c3022d 0xff630f861d0021 0x422065c00f0195 0x1e402f400f801e) (w 0x426139805e80f3 0x17a040c08100bd 0x41402f40838106 0x27604e805e820b)))))))) (q (q (q (q (q (q (w 0x17a04fc09f00bd 0x32402f409b8136 0x3fe07f805e8193 0x42202fc0a500bd) (w 0x9bc11440a584e2 0x8a613888348213 0x44a024c0070091 0x1c0484113856e)) (q (w 0x9c60038b408123 0x64a139c0070915 0x1ac07340298052 0x159c0b7821a80d7) (w 0xbb40a740e78ad2 0x64e0038bdc829f 0xfac13685470941 0xbb661a8b1b0b26))) (q (q (w 0x2e2a1ffca35007a 0x1de03b8c450342 0x23740d0c1931d69 0x10261f58bbc8803) (w 0x1fba205cbff00bd 0x3c7f4441185e2 0xb7c1bb8a311306 0x183441141c18382)) (q (w 0xaac34c42df8d4e 0x106e292800a882b 0x1a945c782ab0d25 0x10a623d8658884b) (w 0x10a2215c0210c9d 0x1c72214c6b104ba 0x2a4c00844318486 0x46c07a809d02fa)))) (q (q (q (w 0x742008c3e70076 0x184c005411b839a 0x10d62ae8b4283a3 0xe6a21bc59f15b5) (w 0x35e41cd43d187a2 0x1a040e18400887b 0x1a846b841c38736 0x11361c0800b0556)) (q (w 0x113e34982850555 0x1a5434983870555 0x113e350844e88a7 0x1c2e981c3126d) (w 0x2f746a488f288b7 0x114c200800708b6 0x223a0e5c1cb0d42 0x3446bb81cb17ba))) (q (q (w 0x114c20080070736 0x10dc56d85990d42 0xbae5ee82ea8397 0x169417585270611) (w 0x113c21e8453000e 0xc260e586a115b6 0x48e34c8f110245 0x76c00386810631)) (q (w 0x76c0e188fa83b7 0x70c45c41db800e 0x149c0ed84008633 0xc242cd838b0246) (w 0x2b6c227843d08a6 0xf42091c1cb0d42 0x48c18085a5089a 0x1a843348adb087a))))) (q (q (q (q (w 0x114c6de41238396 0x70c44141cb8d42 0x1a8433482fb000e 0x150c20384908387) (w 0xa542b0805e83b7 0x103c3df826b0b92 0x36c1cc832f03b6 0x2bf425981691232)) (q (w 0x24a443882470202 0x1cc42bb83dd11e6 0x1c8438f87091342 0xe6c0e18191174a) (w 0x3c441b08d17000e 0x64c34982ab0462 0x164c1c681cb056a 0x349c5288adb0cd2))) (q (q (w 0x1c6c786a108a6 0x252c35084531486 0x48c56d85930326 0x1c18c86a108a6) (w 0xf44350812314a2 0x64e2b782ea81b7 0x1c0c9843d06e5 0x294433482fb01b6)) (q (w 0x114c0918d27071a 0x36e350837d0d42 0x23144a58c63111d 0x187c1cd412391e6) (w 0x18741cd41938556 0x1a8434b82390016 0x36e06d819301b6 0x32a20c9c6070735)))) (q (q (q (w 0x9dc19241c38bf2 0x16dc27f80428397 0x8c62ae8f8883b7 0x19bc18883ad1e42) (w 0x2c840688b231d6a 0x8c474242eb81b6 0x3ad4175895f202a 0x36c5108b231642)) (q (w 0xbac06285a485d7 0x22b40d28890818b 0x6144a0867b11ea 0x34406d80c50802) (w 0x31617585a50066 0x76a0c2c0db1d69 0x69606d8da10a3e 0xbac65980c50b2a))) (q (q (w 0x1de1148076818b 0x62406282231505 0x14247a44185830a 0x6146b1896f0a8a) (w 0x3160628a8318e6 0x61606d84ff1b41 0x61424a89c900bd 0x125a0c2c1a504d6)) (q (w 0x129c52281db87ae 0x1d4041865c8447 0x1fc5f080838af6 0x8a63328185018a) (w 0x32440ae80510105 0x19940c280c50452 0x100433a81488107 0x127c15983610706)))))) (q (q (q (q (w 0x160423f800b014a 0xbbc2d28d8507da 0x31465780831962 0x19a415a8665030a) (w 0x52606d8da08107 0x3682041c083177a 0x14403a8d9b1492 0x36c248849507ae)) (q (w 0x76a03ac185018a 0x142428584a5197a 0x61404180750a8a 0xe1c0e64075818a) (w 0x139a041c6930d2a 0x87c36140c5820a 0x76e31a863b03fa 0x138c27384570015))) (q (q (w 0x172210fc42f03fb 0x3f545478e2d08ae 0x31046a1816103e6 0x7f20b0c26f018e) (w 0x7f664381050212 0x3ad2114cc271295 0x3b6433542eb800e 0xbf405783ae8613)) (q (w 0xfb42ac869c815f 0xc0c33543198b06 0xdf604e808a86e7 0x1d8a1c5c32f187d) (w 0x62475a438d8486 0x171c22c84228733 0x9e47a043af8b86 0x2abc2da43d192be)))) (q (q (q (w 0x257c44881750ba6 0x30d435788f512b2 0x10021ebcdb7118e 0x15744568f2d0fe6) (w 0x2fda1ebc3d70736 0x15744af83d71686 0xf341e843d78736 0x25641eb889112be)) (q (w 0x19942cc8cb1118e 0x257c2e98ed2879b 0x224447a82cb12b2 0x19942cc83cd07a3) (w 0x7cc3e781e4879b 0x17c14a41e5879e 0xfb613485610466 0x7cc4d481b302cd))) (q (w 0x79c13483ed079e 0x17b439b839b0cd2 0x93c0b485d31836 0x6444ac88f5057e) (w 0x22444a68a51118e 0xf3445683d712be 0x22b452686650b32 0x24f879a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15906611389),(3,2089179),(4,136905372475561),(5,1687726),(6,1148554809949479105),(7,119857707450523),(8,41210773920738736625196903308176203929),(9,130870389374329168530317337),(10,213310087823369),(11,14647093112288856678418),(12,25692219556204164505796614),(13,2256099855298882340245098690839372538149239665133755695110),(14,315041202859329414375763903804414431039788253496524804),(15,8781690621113876734121),(16,136355080093915),(17,14020088505352482988085),(18,1004423127654973561),(19,9187518980838674210968),(20,3991987215282222468387090580906244691193888772),(21,72846562137745039782396073),(22,11474167581911739138080),(23,905329640121639065),(24,1121525515335098537),(25,1121523315238166681),(27,76775977032989541812863100),(28,12396644407632502292552),(30,11275534473),(31,13423149193),(32,129758010237125),(33,136904634491092),(34,3800421132487614603289),(35,4612230989720186167316),(36,1121516717966958718),(37,1117015867588788350),(38,11437553318590417379366),(42,13691617436),(44,14942214005766452543494),(45,7859128224800700661913),(46,1873559574641508400),(47,117110136389781),(48,616565171888968467605315977368),(50,1058472920723677391),(51,14499375053308271304738),(52,23891517517),(53,267916637605721130868342286101538093476978735509331972),(54,4706088541220902511881684694409369),(55,2292152470062705267505270049783812),(56,7416352313939464470676),(57,77682855977757633108770985),(58,9187559536327413899464),(59,68010010282037535082619033),(60,1327123),(62,1950072933779144723),(63,69521167687169557600305304),(64,10872905877),(65,1153061708313059515),(66,1396146674501689375),(67,42207329752490841992305382543248048188),(68,72846451605920278902071469),(69,801729804449792148),(71,11363464596172608577555),(72,71032472423043294691606654),(74,33249260361445702042460196),(75,72544109475056877282312328),(76,574462515688425413388788842632),(77,89070979195029),(78,99516675203221),(79,117108861247637),(80,1121528813870030973),(81,117108861280405),(82,1499315),(84,120410818715801),(87,75263897371727973898723464),(88,116558635663509),(89,819750801170038951),(90,8670983146620136825019),(93,64684541936387269961408664),(97,123160269340878),(98,990912328102273186),(100,118209782235287),(101,100066498117783),(102,77078171643962242459238590),(103,139652339015765),(104,1966192),(107,123159933780061),(108,75262753529472518376931476),(109,17114800353),(113,841854843980283945456098779204),(115,65305546098163960627262069445190795268),(118,14631485526),(119,126458267238550),(120,75264487748620720365183112),(123,981868288160776279),(127,102815210119323),(128,89464679908399735604805657),(130,120409073926299),(131,7859231815839272812713),(132,1058448729051619482),(135,435602805551593220286313619827402499088425),(136,96717496956335008839499805),(137,2398342472200383365140),(139,9408897946663968497839),(141,140202162593966),(142,76775940216086230847529086),(143,140202162643145),(144,93096659921105983862407188),(145,69520318997312981493989435),(151,14631469140),(154,20737523780),(155,123159530405913),(156,14295826580),(157,1148548761762881719),(161,1144024264971591777),(162,1143997876692328521),(164,16711950554),(165,7859218301742057169049),(166,58035449946522308326932629),(167,67707778903700019390783641),(170,9408708772937214582953),(171,1071985917353828522),(172,1121528813870031017),(174,8486470657789656236181),(175,8043645207329901330495),(176,4766935774263393062232304699900057),(177,986391685037940890),(178,475425196777782645268029095992),(184,292763115857453094),(185,9372067508909856194729),(187,8043744286523381202967),(188,10773132750418941878306),(189,1144030862041358423),(193,94569275629730),(194,9187491976835310878901),(195,9372067517708633899177),(196,136903896236219),(198,119859250716762),(199,9445881516149247008951),(201,17114734831),(204,10847144907794660253730),(205,1121528813870047413),(206,139654688571517),(207,1144024264971395097),(208,1523837),(209,1008927827197264045),(210,1121522766153703624),(211,1121513417351569544),(212,8456454161),(213,77380661164111953778901152),(214,136905372475545),(215,819750800968704162),(216,1035923583082487970),(217,1035932929870856359),(218,1121520015763841193),(221,93997782833115113118408745),(222,70126220951346671708127383),(224,981890834189705397),(225,118478899786350502980222982),(226,9371702663459204071477),(227,9372067508909856071833),(228,1153061708111814849),(229,104466222637226),(230,140202699579566),(232,140203907735726),(233,986405428530610329),(234,1148554809747972279),(237,500914421643760210727410191128293347033092),(238,1085496718383702182),(239,10920936392637800587272),(240,846779546430947482),(241,123709353795741),(242,71939757254701411655188634),(243,139654688719060),(244,71335294173751263377039523),(250,999920078253678754),(251,1121522765885300893),(252,9187460434592535363656),(254,1058466873409495223),(255,69519950053424308047872058),(256,195721459048525),(258,5030565002197725974164590453653668),(259,4868256207162478308274349630881952),(261,71939757254704160971374748),(265,981894676439842901),(267,136904701190297),(269,7971157823259966379557825250639876),(270,1914091971288031279),(271,8117553784117240676506),(272,1396146674501804054),(273,64987622036106006844850328),(274,1144037465016959102),(275,72846082535912671599263897),(276,1144046262183493743),(277,633897842784581568847011946656),(278,128107803115717),(280,129208120172731),(281,959370637029613749),(282,633902373304543200516036272169),(283,9408686257138100986029),(286,14351918195407746891782),(287,7932969249239876427929),(289,1878118146293276713),(292,11215908654132681343016),(293,869297544702009494),(295,77380624522845727397052542),(297,1153061708514312379),(299,8781708649257623994538),(301,13578415989046484197455),(303,136905372393641),(304,1148554810150625467),(305,1144031961552789577),(306,16175194347),(309,1482931),(310,72544109475052479235801224),(312,8117553791813821939838),(313,71032472544643784105017470),(315,1532083),(322,1153061708312797359),(323,136905372541121),(324,9372067508910460240056),(325,633897842784581568847280406688),(326,345764107070238669131288373699313914404920),(336,117657945735289),(337,131406673731798),(338,9445881506804539244734),(339,8707921672961711890605),(340,1153061707373527230),(341,140202833862830),(343,8670974128423617978522),(344,1153061708111732919),(348,1071985919098683589),(349,9445746396615688069273),(363,1148547112696815799),(367,1148550411634352315),(371,139649252040744),(373,1794234),(374,9187559539625948684424),(388,9187541521929172852920),(390,38386973733881190879141913),(391,67405768890801585246396594),(395,1008926169338929225),(396,77077802695573817945473239),(397,1144043512666742939),(399,1049459674154967240),(401,140204444229815),(404,17114718443),(409,123709890928812),(412,96725429056287803458363437),(415,96718677764131257546375213),(419,981901273509609497),(426,112163139592373),(427,105565801365684),(428,14228742341),(429,37782510923156367031590937),(430,96721112662291393035018265),(436,72544109475047531433476232),(439,1153061708514386127),(440,1612349146651091011),(441,136904768495769),(442,2292187139033561434403867447132166),(446,6678523084487307501718),(453,96721038947390284756230169),(454,1616909367905787945),(456,1917146),(460,139654688628948),(461,234),(465,2535581006037317224051904484605958),(466,9482495752530923241638),(467,136904701305001),(468,112712828297396),(469,75264192573691194469163177),(470,5152301546758361939615233331830842),(471,8707921672962785771690),(472,1612415118758232134),(473,1035946125218472089),(474,959367338091905177),(478,9187437925391297478809),(482,1878041731241902147),(487,15168086178),(488,9372026958919412727861),(489,11953868503918762827842),(491,76775977064532882421514366),(492,1008911879848820769),(493,14228750533),(497,1148554809949536449),(498,139651802579070),(502,71032767683538465534156964),(503,71939757092571824734462118),(504,8671010166567828152483),(505,1144019870683201599),(509,132507057873052),(510,140204377497835),(511,75264487748615771623170200),(512,1523770),(513,986405429537317021),(516,1040455223679312073),(517,129206911934613),(520,1121523314298642585),(522,9445881514501254660270),(525,123710025162926),(530,1148550412104376507),(532,8892393616748611903657),(533,633900262407333437754310353104),(534,1040401),(535,846779546229661850),(536,1400736585792004137),(538,129208119943351),(543,131957301944492),(544,309504657153562303408113975318),(549,129661352860747545828737094),(553,1153061708313141435),(561,1121516718034165913),(563,1148520721666203814),(576,1080987069898670284),(582,968380035307593881),(593,71032730672951778725888163),(631,11363487116369903132708),(633,13577312605488510672943),(646,123160135155924),(647,1121523314298626201),(650,1044962122311393487),(653,11363757335096391540756),(654,11437526295343385714710),(677,77682044212921552598540424),(730,11363757335096324431908),(748,13577366650333440778285),(749,11476992165),(750,1711436584052072493),(754,16108069098),(755,11437553315291949621286),(790,1148554810351902895),(800,1121528813937238199),(822,544968543952085028),(836,1153061707239137467),(845,1148550411030372527),(864,14499438098204019703812),(865,1541621601013594069809542570573828),(867,15089787958356128956422),(871,3547457),(875,3252489),(876,14315015698961427202052),(877,14499483139698522718212),(878,14610163604140780027908),(879,1860000941231734803),(880,3186983),(881,15772115107),(883,14610172612439680614406),(884,1396207697464320022),(885,3219749),(886,869297544769216676),(887,3219805),(889,1541591888941272553707278082113540),(890,3514649),(892,3350823),(896,113945870671121725149085725),(899,3449129),(900,3481897),(901,3547433),(905,3449141),(908,3547445),(911,3449143),(913,3547447),(925,792319408243907378657047683097),(926,3219781),(933,3416405),(934,139650460008573),(935,1947341606001797778061369811271684),(937,3514721),(941,28254445676),(942,3481957),(946,981901275388715101),(947,140204444229816),(950,16108069021),(957,11437373172956055117849),(962,3449209),(969,3456780219553411529659257967432839583640895492),(970,13577312604387119996969),(975,3992255382879719201501507852915831866611671143),(978,1603350194001715241),(984,1148554810352296126),(991,119860593516741),(995,855785096552456355),(998,995399983804268701),(999,8781708649255677542556),(1003,71939757254703061325463722),(1005,6004246906155056041549439420465193),(1007,72542633537342355176013932),(1008,13825990823),(1010,8265006137317552177313),(1012,96717644530287597978984473),(1014,1387144423317872681),(1015,136904701452472),(1017,15168135349),(1020,6789217068525479542932),(1021,83571206004809),(1022,123155503874121),(1040,122060220776622),(1042,8781708649257825427661),(1054,119860593279066),(1057,1148550412104114363),(1060,100065961246871),(1063,1148521271623344298),(1065,869295345141883030),(1075,136905372737705),(1147,77378373745328265700458671),(1163,129207851212949),(1184,17047175292),(1200,136354475983060),(1201,123159665344633),(1206,7859141737249454194841),(1207,117111143178393),(1209,118210789040281),(1210,196825936879654),(1211,990912328840593594),(1212,14462598659850004201478),(1213,2089303612203088261587729672962052),(1216,127008492937417),(1221,3383607),(1223,1697891148137685030),(1229,15033917536),(1231,15033172059),(1232,3481959),(1233,17047486560),(1234,1148531167227920438),(1236,1071985916682657955),(1237,140754200109225),(1240,8781713157805590405283),(1242,11437445230550160171049),(1244,11437373172956122243097),(1246,1067458677488124060),(1248,13245154092179591176217),(1255,2941225),(1258,1080994217395060890),(1261,1603350194404630601),(1265,1071985917487964323),(1270,3383655),(1271,140754602934335),(1273,11363757331797856657444),(1274,127008023060630),(1276,9408852905719489896608),(1280,1062978718233223331),(1281,66525017341988),(1283,4464621033075992174633),(1286,1067476271821963420),(1289,136904768397481),(1291,1013431976647631002),(1292,594280739175997867031117398069),(1293,140202833797270),(1296,136904768757953),(1297,3416445),(1300,1058466323385409690),(1301,628946083992517122501725454460),(1302,544996034964029478),(1305,195721459277860),(1306,136902688022697),(1307,3481969),(1308,544992184458739750),(1309,20871847992),(1310,2629943),(1312,1040453574143320214),(1314,100065759912085),(1315,3416421),(1317,3416373),(1322,140754200436967),(1324,66527701671977),(1325,8892402627248079429833),(1329,1148521271623344282),(1330,1612358493171146790),(1332,13577312605487772573765),(1340,1612349146651091017),(1341,6973698021711395790996),(1343,3449189),(1344,1148554810352296158),(1345,140754199945369),(1348,77077249216667869783638070),(1352,11437274093764252966934),(1358,1153061707239137463),(1360,1148550411902787771),(1374,1044951675273003144),(1375,89464679908407982143356964),(1378,11806208973589176557600),(1379,11363464596172608610329),(1380,96717644530285399425548319),(1386,14630748219),(1388,11437274092115052650518),(1390,13577312604388260913200),(1391,13577312605488510935113),(1395,66527701696548),(1398,9187537021075908370600),(1400,17047404630),(1401,13577312605488510672937),(1413,1612349146650828835),(1417,71032767728592055201939643),(1418,3449191),(1419,1612349146650828841),(1423,1058458075168858268),(1424,136904768413849),(1425,136904768299161),(1426,195720317935657),(1430,8707921669111542030499),(1431,2555858464789129534723152861593606),(1433,74962256302719313584382120),(1436,7859141737248246145160),(1437,206716306726953),(1442,842274297670394025),(1444,94569275646117),(1452,1153061708312830135),(1453,1711436585461579836),(1455,140754199847065),(1459,1657393389933281360),(1461,1396220891603853334),(1471,136905372475573),(1472,136905372786881),(1474,140754200436905),(1479,1153061708514156719),(1482,140204444623080),(1483,93698835407627660078546982),(1486,111225787599529900138831945),(1488,17047388244),(1491,968391030826508441),(1493,206716306726937),(1498,1387190602873372725),(1499,905298297328558149),(1503,96717644530288698296016921),(1504,136902688047273),(1505,855787295844245674),(1506,1058450378654703779),(1510,1058450378587398298),(1513,119859250700378),(1518,14631256189),(1520,14295793821),(1526,118208372875415),(1529,571695147906778088109560628041891235020804),(1531,17047175293),(1534,15168086179),(1535,15772065955),(1537,108208232837426736717086790),(1542,128657491206234),(1543,15705260157),(1544,123159665344636),(1545,106389051217826614904102937),(1549,34156213174254879254175785),(1556,1044957722989633672),(1560,195720317820963),(1561,140754200043673),(1562,140754200355017),(1563,140754199961753),(1567,96718234970215894344867865),(1573,8892344074403931758752),(1576,1523839),(1577,1657386792662081613),(1578,14429888691),(1589,2080827),(1594,1144050659828088958),(1598,233659576467559),(1599,98966449619093),(1603,15772082339),(1604,11806208975238511042597),(1608,128106796474565),(1612,1144030862041358433),(1615,13624737989),(1616,96717644530288697490612249),(1622,123709756711060),(1627,1013430327111508121),(1628,1013431426488434778),(1632,959372836052836505),(1637,206724830036024),(1639,12396711969873451384904),(1641,140204444229785),(1645,15033409632),(1648,71032693923598063117959320),(1649,7890624882221308542132586534797318),(1652,231454445838377),(1653,8560244127685135638664),(1656,855786745484386458),(1657,306277763768557604),(1659,14765694997),(1661,7859159753297432559769),(1662,195720653479981),(1663,136905372786913),(1664,1062978720179380399),(1666,123159664623737),(1670,7859159754946901352601),(1673,1724175665335251888982071854546948),(1674,139650191564854),(1676,136904701288617),(1679,1153061708111863998),(1687,911217564834510601242796285999),(1690,140754199945385),(1691,112162871140533),(1692,918837140670292132),(1694,1080995314088116392),(1695,11437553318590484504614),(1697,69520023853916902279889046),(1698,67707262250730974224760980),(1699,7121298999197572677802),(1708,544996034964021289),(1709,9408897926320587399322),(1713,120960574726297),(1718,8781695141208057634991),(1725,88255385108873683681992741),(1732,123709756711108),(1741,10872873109),(1743,1785983),(1744,2080986),(1747,14093884489946221781047),(1748,986405430141468826),(1749,1144046255204180077),(1754,547233880191141913280371900569),(1764,810740300225912940),(1770,121510733455532),(1772,17047437436),(1774,9445602263833815408800),(1780,112163139592379),(1782,11806641322452408827960),(1783,123709890977964),(1785,96718234970215894479085593),(1786,140204444623049),(1787,136902687924377),(1790,136902688039081),(1791,136901614297225),(1796,7527140876319328665753),(1798,1080961228892078247),(1799,56826302738952798155849876),(1801,140203773452439),(1802,123709353722004),(1804,8781690628810458054811),(1806,1148547112495603902),(1812,633898146676441610717519790248),(1813,71032472495102539003814066),(1817,9445818463005819003055),(1822,1157548814259364036),(1826,72544183117894342329466990),(1829,1148544913002537134),(1830,6936804533563641110676),(1831,1058466873409659034),(1834,8892389109851255054537),(1837,8892344075503913148569),(1841,136905372401833),(1845,136905372377257),(1846,7859182273494592667801),(1851,139653681234045),(1858,17047568508),(1862,17047568509),(1865,2081002),(1866,98967321804837),(1868,117656066465865),(1871,123159664623689),(1872,11275329576),(1881,918833840860192924),(1882,2080954),(1885,1062978719843868847),(1886,12483289212),(1888,1143997876692525153),(1892,8338788611661627687075),(1901,117661972267129),(1902,123159530406009),(1903,1144037464077221973),(1907,8670956115124821647541),(1912,6936791021115222990996),(1919,122060220588194),(1920,122610245099694),(1921,628943057840675982739585441860),(1922,9371765743541136859193),(1927,7121289989799294681236),(1937,13873095594086592053374),(1943,17047175294),(1944,671102868958674997),(1945,17047683192),(1946,76773430940915565561577492),(1951,206716306726967),(1966,6936800029964349243545),(1975,544992183921860649),(1979,8707723493685574607012),(1981,93699647046351407157313598),(1983,66527701794872),(1984,120410953269422),(1996,1144050659827368009),(2000,1013430877136019658),(2026,927846539149631651),(2027,1062978719843958959),(2029,1058469622255935695),(2030,846777347407683748),(2031,9371810779537410564153),(2036,10872905879),(2052,423352640342439435601632133959858642149417),(2054,83571206004823),(2056,123159664853116),(2058,72544035543942852164706428),(2065,15503679651),(2068,1144037459111125077),(2072,1013430326977274009),(2078,100616186830999),(2079,1013430327111630998),(2089,71032472495104188405473458),(2090,8670956115125022974135),(2091,13422813256),(2098,2509049960989318357028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc2b0817f02cd 0x154773805f03d6 0x78c6c48aed07aa 0x9a46d08043195a) (w 0xf441cd88ad1d6a 0xf5c12786af0d56 0x186c53c894c83c7 0x27b40f881570bda)) (q (w 0x24ac2b387570016 0x3f6c6c48075078e 0x2fdc6d0818909fe 0x3c0a0c4c39b1212) (w 0x7c40ab85ed0c36 0x622127c3c71212 0x257c0f1862f0ba6 0x30cc02288728313))) (q (q (w 0xf5e25e892a879b 0xf3646383cd1211 0x25643558a5503cd 0x78c0d244078312) (w 0x103e0c4895919fe 0x23d43b18a4b0b69 0x30dc46383cd1806 0x24ac1ef83d710e6)) (q (w 0x1aac4568175081e 0x256467f894d12be 0x78c48488910312 0x21cc0d283d6879b) (w 0x101c67f83cd077a 0x78c484818912b2 0x2e045bf807e8313 0x6240a2894483c7)))) (q (q (q (w 0x62476f41459212 0xcf41fc9064879b 0x1d8c47a81df1806 0x5d412181ad0e0a) (w 0x253463583ad01a2 0x22b444888c71212 0x5141e6891b034e 0x8c44aa41a7807e)) (q (w 0x257c79781a70ce2 0x69c01983b2834f 0x25144848263028a 0xa9c6ea40338312) (w 0x624112414584e2 0x2fdc660819c834f 0x2fda0d6c1a712be 0xe6c6d08bff04e6))) (q (q (w 0xa220d6c1ad12be 0x6b4019818905ca 0x2ac53d8cfa8463 0x368417e804303a6) (w 0xbf414441a7834e 0xe6c119806084c7 0x6b40d382630512 0x69e0f381890066)) (q (w 0x98c0d3828d12bd 0x224411888c7057e 0x23d44a680330312 0x8920d3c26b035a) (w 0x69c0c480330a1e 0xffc050895e8313 0xcc0d381890a1e 0x69e13b865c8313))))) (q (q (q (q (w 0x10041cd81ad8aba 0x257a0f3c95f0cea 0x14140fe4225833a 0x10041d68231a0aa) (w 0x79c33989390cea 0x894143839b12b2 0x8ce4af80330312 0x8cc0c483d11159)) (q (w 0xd41ee841284c7 0x1c244d081df1806 0x16d48328717078e 0x25344488175118e) (w 0x42400541df867a 0x105c63f84710513 0xf1c679428d892e 0xcf41658175051a))) (q (q (w 0x2c8445688f512be 0xf41cd8f2f0b32 0x16644af81df1642 0x89411988f504c6) (w 0x22440c488ad03ce 0x1abc61a40338066 0x77e1cc8da08313 0x125a0f3c66f126d)) (q (w 0x36ac4af4233813e 0x8c275849a84c7 0x1e0c0238a23011a 0x25bc4568fdf0cc2) (w 0x3f7c7bf428d91ea 0xad40a58db4854f 0xa9c1358d631efe 0x246c14683c707aa)))) (q (q (q (w 0x251426884c310e6 0x2424131895f12ba 0x107c82942639f32 0x2a146c3791fae) (w 0x25cc44883e710a6 0x22b479182d3018e 0x242448d8873174e 0x133426184d118ea)) (q (w 0x31e4ae89450cc2 0x5a404f879f1d19 0x27d407a894d1466 0x19d446f8a4712ba) (w 0x1e7c04c40f58076 0x15bc519802102d2 0x165c0de409992ba 0x25342ae80651302))) (q (q (w 0xa7c0c58e930132 0x231c78280f5016e 0x21cc01d82ff047e 0x24e4523895d09a2) (w 0x257c33a88df0ce6 0xd1427b868680cb 0x31d403281c48133 0x174c4ae8945115a)) (q (w 0x1e244d0878312be 0x98c06387811316 0x2e9c439406592b2 0x25744a284d118ea) (w 0x25140a1826300ca 0x25744a28c9912ba 0x31e06589f480cb 0xcaa065c5910041)))))) (q (q (q (q (q (w 0x415475a40f5820a 0x141427f86670d72 0x1c019839b05de 0x1c02480328287) (w 0x1d320a1c1430093 0x257c282817320aa 0x50c2ca804309fe 0x1c01982ef0736)) (q (w 0x10e003803304be 0x50e0038e630065 0x33c408285611ced 0x237c1b082770cba) (w 0x231c24e835b010e 0x22b419e894510e6 0xbec00488f512be 0x375427f8143060a))) (q (q (w 0x21e00380330086 0xc3c67888490949 0x22425241bd9baa 0xe3c22080b70736) (w 0x375413b81bd06c2 0x21c4958eb5000e 0xbec43988ad027e 0x23d40a182b5060a)) (q (w 0x10c46380330012 0x1c27f894512be 0x21c0038398810f 0xcc2ca8186810f) (w 0x1c043804909fe 0x324417d807e8113 0x61c4d5822302e6 0xcc35c84b91256)))) (q (q (q (w 0x67a03fc873128a 0xc0443989451782 0x141427f808900fe 0xcc02180870092) (w 0x55c1194043800e 0x1b8c4848adf0bda 0x1de43a681eb1bee 0x13fc4a28dd50736)) (q (w 0x124021895f0ba6 0x1c04389590066 0x8cc3718eb480ff 0x1fc53f8567078e) (w 0x10c4ac895f0ba6 0x1c043839b0092 0x5ea024c04b0087 0x257424e804909fe))) (q (q (w 0x2af2024c0070086 0x4601d82f90022 0x262c3cf82730241 0x5a400c8a4b1342) (w 0x1e243c08bf71d1a 0x3c8c5738f7f0f06 0x32dc00888ad1e0a 0x132c26388731212)) (q (w 0x13fc4af891b0ba6 0x8440b84d50352 0x24ac4ac804312ba 0x194003894d0092) (w 0x144a008c0070086 0x38ca01dc053009e 0x51c11383bf000a 0x2ed2024c2550d62))))) (q (q (q (q (w 0x12e3358495056a 0x13e34a861d0185 0x87a03fc6a90391 0xd74589408784ee) (w 0x48452581a70e5e 0x31fc0fa833d09ce 0x251473586e3115a 0x34c046804312be)) (q (w 0xcc00488f50582 0x10c0fe8495118e 0x2240e388728113 0x7a2044c0330012) (w 0xd5c1fd805504b2 0x2423180a9013e 0x50e17d814282af 0xcc12f8113118d))) (q (q (w 0x5cc0a188ac82e7 0x107c0ab8873027e 0x23404488df12ee 0x23d44a28043092a) (w 0x3a4c6d080330012 0x10c18f408983be 0xcc0c3859f1b42 0x9c2021c1df0112)) (q (w 0x93c2e580899402 0x25dc7d0800b1256 0x13fc1cd8c9f1fb6 0xca09fc0431b12) (w 0x5220a1c04310ce 0x4fe0ef8043027e 0xcc09f8a351159 0xf1c09a81208293)))) (q (q (q (w 0x36846568d89011a 0x37f446382b704f2 0x10c0da88f50292 0x257c0a189590ba6) (w 0xce1128033027e 0x172c2e9842912b1 0xb2481888728087 0xad45a288c71e0a)) (q (w 0x3622090c03312ba 0x1e0c5238567078e 0x3f6c1f281210cc2 0xcc4ae84ff0086) (w 0x10e6d08e8d17ee 0x4d672a82771c55 0x4d41bc806d1d81 0x395408e8de920aa))) (q (q (w 0x2514032859d04ba 0x2fdc019895d0086 0x512021cda11d1a 0x1084005406d9402) (w 0x9dc146806d023b 0x107c6f4832a80db 0x1584082865b0b7e 0x37546f48090826b)) (q (w 0x41409a80891b52 0x192036c06d0ac2 0xf1c6c4840307f6 0x19843c18a470ace) (w 0x22b4660887305ba 0x2574021889114b2 0x368403685cb0066 0x21ca021cbf71d1a))))))) (q (q (q (q (q (q (w 0x22b4660813f89a6 0x2fdc03685cb14b2 0xcc4ae8da11d1a 0x1bb20a1c0431212) (w 0x484140414585e6 0x126c1db808d065e 0xde427f82ff028e 0x514456813f04a2)) (q (w 0x15a42b38169078e 0x172c3c18a471496 0x2424019895d00da 0x2c0a188910086) (w 0x368474684ff1fb6 0x484330404397ee 0x13fc7ed800b0086 0x25746d08e8d17ee))) (q (q (w 0x10e0a188910066 0x21e081834d010d 0x10c03283fb0a0e 0x3a345fb803300da) (w 0x2cb404840439b42 0x4d46f48055051a 0x40a44ae406d883e 0x40e021891b0066)) (q (w 0x21a048c34b0121 0x2752043cda10a06 0x9dc082832b041a 0x4d66ac88908243) (w 0x40c04383fb0241 0x4866d08e8d17ee 0x4841a5810513a9 0x2fdc081808707f6)))) (q (q (q (w 0x2d2090cda11d1a 0x4d2012cde9004a 0x278c4a680110bda 0xf942108fdb07e2) (w 0x2f141bb8379118e 0xcc4ae83fb004a 0x21c6d080430242 0x465fb8e8d0206)) (q (w 0x280404480911bdd 0x21c008827700da 0x2fdc7468da10206 0x961338f0e8023) (w 0x36c021c66f0065 0x21e4ba84a680db 0x2ac02d81811c29 0x246339884c8113))) (q (q (w 0x74205ac0ff00a9 0x40e3528425171e 0x246048842d0351 0x157430b81cd0631) (w 0x336c07b891c8243 0x12e44a140f78ce6 0x3dc09fc929026b 0x2194339887081ef)) (q (w 0xc4090800701ee 0xc610b80db0b2a 0x3de3398571125d 0x4862008bdd15a9) (w 0x82a0a1c66f1025 0x7320a4c7cf03e6 0xd24134868911ee 0x1c339880082af))))) (q (q (q (q (w 0x50e4098143102e 0x223a0b9c69b0015 0xbc66088790cea 0x396c024841a82f7) (w 0xbc750404988f6 0x11d41aa828a8303 0x1c4fc86a90076 0xbd402481811122)) (q (w 0x22140a384b11102 0xbc0bd887f0986 0x1aa429385548303 0x2c1aa8ddc833f) (w 0x155415d852508ea 0xb9a0d4c14705ea 0x51c4478181033e 0x12c42618881110a))) (q (q (w 0x5ee017817b10fe 0x22e201dc03b0515 0xb1c46280070ce6 0xb1c4628d1502f6) (w 0x14042a9417b82f6 0x1c68a418188ea 0x39b20cfc6731172 0x67c46241bd84d6)) (q (w 0x40c40678ba0838b 0x6f2067c9631b42 0x368406781d306a6 0xd541ea8496819f) (w 0x6aa0e3c0ab037a 0x51c35481210692 0x71c4b1800705ea 0x7b408240cf819e)))) (q (q (q (w 0x6ae1bc842f1786 0x9a41a483e70016 0x9a41a481aa838f 0xa420d5c1c71f02) (w 0x72662a84a901be 0x6ae06781ab05d5 0x74e04e8bed01e5 0x1c06781c71d69)) (q (w 0xeec32583b6838f 0x4ac70c85a283d3 0x9347068055014e 0xeec1db81e90d16) (w 0x197c6d081cd0702 0xeda095c50d05ea 0xa3c704820f16d6 0x4ac62a84a9016e))) (q (q (w 0xbd433087811316 0x2e9c0e2817b005e 0x1aca095c1ab019e 0xf047bb83810c86) (w 0x154126817f076e 0x74c07c80a70016 0x197c09583e7080a 0x129a07cc0cf05ea)) (q (w 0x722095c29701be 0x6ac6d041c99666 0x2dc374823a83d3 0xbd409584a70412) (w 0x1e044c58b33049a 0xee4353868b0cc2 0x197c0e6824d0702 0x50402a802f05ea)))))) (q (q (q (q (q (w 0x7241f381728257 0x3e40f4812b0942 0x5ec01782f50cbe 0x1a7207cc0cf038a) (w 0x3941db824d1a7a 0xe041ed8481082e 0x12941f3800b0d36 0x2e9c01782f50942)) (q (w 0x5ce1ed840c8257 0x15405380f3093e 0xedc353824d0902 0x14c45d382f50776) (w 0x25a053c1cd0702 0x22a04bc4a701ca 0x396135829702fe 0x42c07280eb19d5))) (q (q (w 0x25c24f826b046e 0x9341dc86a70902 0xe04053814100aa 0xbd40958531039a) (w 0x9543594097974e 0x2c1bc83bb076e 0x29e32f82f51d6a 0x37c5f6817f052d)) (q (w 0x29c0a08055094a 0x25c17a83e70a6a 0x29e06781ab01f2 0x5a420983c71405) (w 0x12a4148828f01c2 0x3e40bd82f518aa 0x5ca06fc0a7019e 0x25c5d3853508a2)))) (q (q (q (w 0x29c06781ab01f2 0x56c5fe409781be 0x25c029802f0306 0x25c135828e812f) (w 0xd24090409785ea 0x6a204bc1ab012e 0x2e9c01782f50076 0x1aa46d0403b828e)) (q (w 0x124625403b8076 0xd2401d4049828e 0x33c04b80490242 0xd647d0403b85ea) (w 0x38411584130a96 0x71c81f8291051e 0x840c08c5506aa 0xbc32f803b0a3e))) (q (q (w 0x25c0248147174e 0x3682017c2f5019e 0x33c04b802f0812 0x290470986928077) (w 0xbc01d85270d52 0xdd2017c0cf012e 0x1b6201dc1430122 0x24436d40498122)) (q (w 0x29e04886dc812f 0x1660a1809100b1 0x33e0a180910d8d 0x37e04881430479) (w 0x3860a180910dcd 0x3960a1809112f1 0x1ba075c1430d81 0x2443a7406f8286))))) (q (q (q (q (w 0x50c04883a281e7 0x42e048897a81f3 0x4ae048814319c5 0x6e04881430035) (w 0x5060a180910f25 0x6604881430031 0x720adc14317e5 0x1b0a00ec0910286)) (q (w 0x24401441738122 0x5ee04886f28053 0x5fe0a180911a25 0x6060488143165d) (w 0x60e04881430435 0x39e048814301cd 0x50e0a180910385 0x26d2048c09103b5))) (q (q (w 0x42c2b841a99316 0x17e427941ab9616 0x5160be81448387 0xda0bec3890015) (w 0x71633286ab172a 0x298a0e3c05f0929 0x393205dc3850176 0x14c0d141c985f2)) (q (w 0xd843d880328347 0x76e0c889b51a7e 0x7a621d8c910445 0x7b605280c91a85) (w 0x351a0fac0630185 0x149c34e420984d2 0x266c25883fd123a 0xe445ee8da10986)))) (q (q (q (w 0x22e2105c65f0ce6 0x219444f823f057a 0x12dc2688349123a 0x1a5471e8cdb0d76) (w 0xf1c1fe82b50d3a 0x29fc3c285670cc2 0x368419786870f32 0x197c339839117ba)) (q (w 0x83413b8326841b 0x82e5ee820b025e 0xcfc38080e71af5 0x1dcc30085d315ce) (w 0xdc407280cf0dd6 0x50405f80c1032e 0x262c367829d0536 0x1e043c68a471342))) (q (q (w 0xb0c79f87830f12 0x36c1bf804e841b 0x117c0c7404f801a 0x1cb20c7c3850d2a) (w 0x6a61608df30352 0x100431681d10d25 0x83e0f3803283a3 0x88e496821b81b6)) (q (w 0x37dc1094225898a 0x86c496822510ca 0x24cc34f80428427 0x28d418b88fa8087) (w 0x1ae40188c0c844b 0x89448e40318726 0x4a414b421b8436 0x358c0e7843b0a22)))))))) (q (q (q (q (q (q (q (w 0x2194057896f0156 0x19bc01986a3099e 0x6143358937125a 0x28d447d8d350436) (w 0x2be109890d05f6 0x6162488be10a21 0x17040e7c5610465 0x6140d1843f0866)) (q (w 0x24c42f688650922 0x174c5ce8adf099e 0x19bc01980db125a 0x96c07241a39266) (w 0x2efc049818306da 0x219445c851b011e 0x7e46fb8dfd056a 0x5bc1e381a311f6))) (q (q (w 0x33f451985670386 0x1c4c58a8a370d9e 0x1e643cd879d14fe 0x24b4473833d0046) (w 0x19bc01980db0d46 0x227c109890d0f92 0x23e49985d3015e 0x14e40478031125d)) (q (w 0xc0426781f88063 0x85c432803111ce 0x24b2018c08f125e 0xc649b803100da) (w 0xc6018869f041d 0xc4332406d970a 0x26ac26788fa811f 0xc45af88650347)))) (q (q (q (w 0x22e40af89c0841f 0x17d418082ef14f2 0x1d40198669123a 0x24bc107892d01b6) (w 0x1b4499808f0b2a 0x26ac5af88fb10ca 0x2434057889f0062 0xb3428d40318426)) (q (w 0x1d7c351871911ce 0x174c33785670066 0x24dc1e3808d0086 0xc42758491092a) (w 0x7e426782228087 0x10e021889f05f6 0x68a036c15d0929 0x2472021c2230086))) (q (q (w 0x1b5c070408f896a 0x3bc48b82b8815f 0xe6c0478491092a 0x85c6fb84eb0bda) (w 0x2194018830503f2 0x1d6c248408f8086 0x174c0478adf0ef2 0x7e401884eb126e)) (q (w 0x2c8c2cd8933060a 0x10e111804310ca 0x35c06d819d126d 0x24da018c0430062) (w 0x2e546d040438142 0x1145418864811f 0x7340c7891d1172 0x220c1888b8f03a2))))) (q (q (q (q (w 0x24bc6d0869f0062 0x23c2cc88fb0086 0x334c6d040438242 0x17b458b88b8811f) (w 0xb7c130818f125e 0x1c644f9840103a2 0x1e943ab875f13da 0x5d449b8da10d3e)) (q (w 0x220c047886505a2 0x23e021889f0062 0x23c4988aa10341 0x76a047c9371b42) (w 0x1634388892f1316 0x114445c8e290b6a 0x10045c78253070a 0x181c54086950cea))) (q (q (w 0x5d449b8da10d3e 0x227c04788e70596 0xe6c01888830086 0x55c15182608087) (w 0xbdc35180db0d12 0x17c00781e4811f 0xa3c14a83ed015a 0x9a4197856902d2)) (q (w 0x2862b08148801f 0xa4c1478051013a 0x5a413482fd1a72 0x29fc6748569113e) (w 0x24cc2e980311106 0x146090839b0086 0x176c0ad884f1171 0xbf4287828f125e)))) (q (q (q (w 0x1a1c44f832f04d2 0x220c3e487990046 0x368406d892d0062 0x239c02189330ba6) (w 0x35c02880ad8242 0x23ec1948da101b6 0x36c496890d0982 0x25b2028c39b1b42)) (q (w 0x227c0b4826905fa 0x220c53f8ce90ad2 0x10c49985d30062 0x227a028c0510242) (w 0xb2c3f788b915da 0xe6c1d082b5057e 0x23ec056853f0d0a 0x1e54496824715ba))) (q (q (w 0x368406d80510ef2 0x239c02189330ba6 0x14439880311106 0x3c29e868680a3) (w 0x1cbc51181210736 0x1cc453f8ce9113e 0x28dc3ca8af30bda 0x36c49685d30e66)) (q (w 0xc444188e71b42 0x24b41a380431266 0x1444328da101b6 0xa5402f80b0801f) (w 0xc9c1928bc50bb6 0x227c197836104d2 0x3c39d87e91942 0x91c090805110ca)))))) (q (q (q (q (q (w 0x24b4018888311ce 0xe6c02180db1266 0x3e445c400f9b42 0x98430b892f009e) (w 0x24cc01888830622 0x3c1f186a30086 0xc6090839b1b42 0xc444f808f0241)) (q (w 0x3e49b8da1001e 0x3682018c4c31219 0x130c496404388a6 0x3b40038af0809f) (w 0x14425b8cda80a3 0x17646bd40519a0a 0x36c09b408f8ae6 0x2c62608918815b))) (q (q (w 0x38648380db1d3d 0x3f5c30e81cd1041 0x14c219843f0b82 0x36c00381850922) (w 0x14c19482b880a7 0x4e42b0809e80a7 0x2c41cd80e100a6 0x14e48380db1286)) (q (w 0x241c02980db0ff9 0x2c6267894280a7 0x1f342e284330a21 0x386003838703e2) (w 0x1a7c00380830241 0x3a64029819300a6 0x14e06d8943120e 0x3b60038681001d)))) (q (q (q (w 0x3b446e83850551 0xac41cd40ed81b6 0x2edc31c40ed81da 0x27b43bc856b0aea) (w 0x1c143818707148e 0x119c01e818b157e 0x1ba077c24702c2 0x1cbc31c83a1027a)) (q (w 0xd9438b8a4b146e 0x59419887ed06ce 0x1f7c2eb80ef0802 0x252c06d89430fb2) (w 0x16644ab82470b26 0xb2c74a80ed0cc6 0x14c2cf888f1156 0x30fc00a40ef91e6))) (q (q (w 0x1c2439780df037e 0x59438b8a4b06ce 0x91c18883310fda 0x223c45582cb1d2a) (w 0x26a40f6401591e6 0x17e400a88dd070a 0x250c07785ed0bee 0x252c2cf83f501b6)) (q (w 0x14c2cc89570b26 0x26a2077c0ed0cc6 0x2bb40774137870a 0xe6c02985930b3e) (w 0x119c64381b081df 0x167c09080db022e 0x3bc00380ed0cc6 0xc8c1cd80530b26))))) (q (q (q (q (w 0x1d9c181900c81db 0x36c4a1800d1252 0xbf411a88aa81df 0x252c4ab80db2022) (w 0x3bc47985990b26 0x167c44780ed118a 0x20a09cc66300a6 0x3a5450c80950bda)) (q (w 0x91c462894b1156 0x4f6447895711e6 0x20c1b0802d172d 0x27ba0a4c8f30d2a) (w 0x52430f81a9039a 0x4f4541887107b2 0x36c4a186630272 0x91c2c9894b0322))) (q (q (w 0x23cc15f859912ae 0x223c07688c501de 0x18209cc0530b3e 0x237474a86cf0716) (w 0x2c5c09180950ed6 0x23cc12388c51296 0x21a091c871111e 0x1cc43fc8b15148a)) (q (w 0xcbc1a883a10142 0xb2043c06104d2 0x23142008b9706c6 0x90c48c402d91e6) (w 0x3a5408084c50e0a 0x17b401680871156 0x250c43883d90246 0x164c4a5819101b6)))) (q (q (q (w 0xafc2cc8957048e 0x3b446280ef11e6 0x14c09c859f111e 0xf0c03d8028805b) (w 0xa7c56485d50676 0x2c9427782830aee 0x292c4f6898b0e66 0x1c0c38481ff148e)) (q (w 0xc440b885f70e0a 0x3a5450c8095157e 0x6444a187d91156 0xafc4ab82471296) (w 0x21e44788c511e6 0x10743b68eb302cd 0x278c12b85c30366 0x74c2b081f31352))) (q (q (w 0x40600382690fca 0x6442009009172d 0x4f646288f3057e 0x15940b4874b01c5) (w 0x2c5c60d80950ec6 0x40406b89190bda 0x21c09e82690296 0x36c4a18007005a)) (q (w 0x3b446285931296 0x255c07788f3048e 0x14c2cf888f0b32 0x119406f402d8272) (w 0x2b2431c86d306d6 0x1b3c3bc87db021e 0x2c5c3b58b150e16 0x2ba04ac2bf048e))))))) (q (q (q (q (q (q (w 0x1c2c36787db1592 0x3042057c2bf0ed6 0xd844d487f90156 0x4f41348139021e) (w 0x23cc01680870652 0x223c07688c501de 0x255c06d89430b3e 0x14c2c9894b0b32)) (q (w 0x2f407e86de81af 0xa4c07580df011a 0x5a40b586d30daa 0x1cb43838abf0fb6) (w 0x15dc1f080d70e62 0x2542fb85f9015e 0x1f64043813d04d2 0x164c4a581911286))) (q (q (w 0xafc2cc8957048e 0x3b446280ef11e6 0x4e4029859f111e 0x3c016892901b6) (w 0x36c0169011000e 0x30d4029402d8736 0x2be06d9010812b 0x3c4345801f0079)) (q (w 0x1a7c06d84a11c96 0x25402980af07d6 0x95c11780b2803f 0x185c2c2858307d2) (w 0x37dc1cd80070aba 0x14c00f802d0822 0x6e44e78574803f 0x127c05282b30316)))) (q (q (q (w 0x5f41b48eff07ba 0xad406d811f190e 0x3a54123866b1bfe 0x19ac17782e5111e) (w 0x252c4ab839b00a6 0xb400f81d511e6 0x24a4590900c812b 0x36c4a18095014b)) (q (w 0x36c09f4095805a 0x1241ca8ac6815f 0x2a440958c530c72 0x292c391877919fa) (w 0x1d8c3b58b15148e 0x14ec25083dd0762 0x2ce3ec85170a32 0xd438b8c7d04d9))) (q (q (w 0xcec04980dd0502 0x112c26b8c12806b 0x1241b6812b00de 0x1c8c67e82211522) (w 0x1da43b58a470ea6 0x1263ec83b10ec6 0x24e5628a3d15b1 0x129c0e688491ab5)) (q (w 0xd402440bd8942 0x2c543bc86f518a6 0x2f41ee83b10ed2 0x2cc04988dd04ee) (w 0x34c4a589571286 0x144424a4035918a 0xc9404080ff0752 0x26a413b832d0093))))) (q (q (q (q (w 0x1a2c34788dd03e2 0x3542528113039a 0x22ac0568035016e 0xbec33288f307b2) (w 0x19ac0068123056a 0x1c00780d3015e 0xb402980db1286 0x231400f89570736)) (q (w 0xbf4043400d812a 0x37dc332866b0d46 0x2540068871006b 0x7c016805301b6) (w 0x14c06d8034801b 0x1daa01ac01f005a 0x1842bb832f0026 0x644136813d07ba))) (q (q (w 0x223c01e9011060e 0xe6c02980db1286 0x21c44a588c512ae 0x1a8c479866b006a) (w 0x4e00f802d0cca 0xe1c0f880491ab5 0x47c13b86e30016 0x404409080db000e)) (q (w 0x1a8c0098a13015a 0x14c00380db0cca 0xd4438839b005a 0x250c01680a50027) (w 0x108c2e2403581b6 0x213c07f83a9137a 0x2a2461481f11ab6 0xe1413781370276)))) (q (q (q (w 0x37fc172801511ba 0x75401a866b05de 0x17dc2fc80130532 0x1c4ab800d0bda) (w 0x14c1fa80db1286 0xe6c00f894b005a 0x1002006c0531bea 0x6b451540138662)) (q (w 0xfcc31781651d0a 0x34040d74015801a 0x408c1cd81dd07f6 0x237433c89370152) (w 0xad400a895718d6 0xbf4006895f06e6 0x10c44da40158cd6 0xfcc44780151296))) (q (q (w 0x22ac15a800d06e6 0x56462866b05fa 0x257c74281ad1d79 0x6ec483401f801a) (w 0x22ac515804d0b32 0x252c0c8800d12be 0xb6479888f118a 0xb41de85992029)) (q (w 0x7c00a800d12be 0x118c12188aa802b 0x255c53287631b42 0x64400a8c330d5a) (w 0x257c462801f1296 0x24da00ac88f001a 0x257c33c8e930462 0x540068eb5001a)))))) (q (q (q (q (q (w 0xb621a839a803f 0xd6006895f18a2 0x118c6ec4049802a 0x346d0404d801a) (w 0x186006894080a7 0x19dc4a98c870465 0x344af8599045a 0x21e00a80531642)) (q (w 0x8a43ef85cb0611 0x13402980870d72 0xbc461b801f0092 0x237200ac00d002a) (w 0x344af867b04ee 0x197411681ce803f 0x2c8c00f80530736 0x1fec00ac0151bee))) (q (q (w 0x1d425e8928803f 0x21c41fa801f1346 0x369a00fc00d002a 0x3dec28b871f0f46) (w 0xfcc46283ab142e 0x37f42cf8c7f11e6 0x344af8a35036a 0x7fa024ccad002a)) (q (w 0x102c4a0867b03fa 0x36241e384ff195a 0x257c00f90570092 0x3912026c00d0452) (w 0xc24510901505ca 0x12402685e50082 0x7c82b82291b12 0x3a4a020c00d12be)))) (q (q (q (w 0x17c06c4049801a 0x1c8c2f388dd04d2 0xb140c88b170ed6 0x2bb45ff88c5006e) (w 0x8a400a88710092 0x104006895f1296 0xe3458b4049911e 0x1cc400e8928809b)) (q (w 0xcbc0058c3f1452 0x41407a88f30212 0x375428281eb20aa 0x257c3ec86e303fa) (w 0x3400a8871090a 0x23141cd826f1296 0x22ac74a8941009a 0x252c114888f0092))) (q (q (w 0x250c006801f12ae 0x167c039401d8082 0x415c020801d1356 0x3684006895f003e) (w 0x4d4438401d801a 0x4a00fc929002a 0x32e41cd804b035a 0x1dec38e8a4b0cf2)) (q (w 0x22ac46283f311e6 0x165468c83a71442 0x54438800d12be 0x4e00f8929003a) (w 0xc1c020c7f300c1 0x1262ae80150cd6 0x19e449b804119c1 0x3a142ae80490b26))))) (q (q (q (q (w 0x344af801d002a 0x7401a8013003e 0x62425e89068027 0x21c4494801f0026) (w 0x2c2009c01d002a 0x54438890700ea 0x7400a803d05da 0x151424a401f8026)) (q (w 0x31c4c089f51b36 0xe9c0c3866500ea 0x74009801f0b2a 0x2e04009c015001a) (w 0x163400a81c4803b 0xa6400e801f8026 0xc3401688dc803b 0x250c2c6864111e6))) (q (q (w 0x22ac00a887119fe 0x7446280130336 0x7a00ec00d12be 0x540048159004e) (w 0x74447401f8026 0x42408e401d803e 0xfec0f581050b8a 0x7dc6ea8265190e)) (q (w 0xe6c6288d9f03fa 0x74006801312be 0x242cd81c4803f 0x2600f8013002a) (w 0x24a40048045111d 0x744a5801510e2 0x1992004c01f118a 0x9e35681e303d2)))) (q (q (q (w 0x5414385990389 0xda016c01f0026 0x240d2806d004e 0x7400f802d120e) (w 0x77c00680150026 0x4742e24009801a 0x29c03d8016801b 0x262c19c851d177e)) (q (w 0xa043c686cf0f02 0x4e16187831496 0xddc1dd86b1040d 0x560a382e30692) (w 0x10a00bc3410221 0x368460786a50c0e 0xdb4042839c803b 0x1e3436787811316))) (q (q (w 0x18d422280f6803f 0x9e2b7814301ca 0x37c3a289db0071 0x176412285f70c76) (w 0x1d9400f8027012e 0x243427d84f90f92 0x28dc0e189a1148e 0x24d433087830f12)) (q (w 0x2242016c5d3001e 0x94a01ac883000e 0xa9454e403786de 0xf613a84a28073) (w 0x2434020c4b11239 0x2194137808900ee 0xb3c16d88b9113e 0x24d43308f3f056a))))))))) (q (q (q (q (q (q (q (q (w 0x10449a4043801e 0xbe41474045801e 0x12619781691106 0x1245798ccf0f29) (w 0x174c10080970e8e 0x9a41a084c30406 0x291c3e4867511a2 0x3cfc3c48a370f06)) (q (w 0x23ec14c802f11ce 0x24d42658865098e 0x99c7ae4049801e 0x132c43280491172) (w 0xcbc0b4800f126a 0x23ec01788648093 0x24d426384cb005f 0xb5c6d0404b801e))) (q (q (w 0x745ee404d981e 0x13440a78864803b 0x24b4007893500a2 0x3c49a84cd11f6) (w 0x29a40b94053925a 0x4cc2a040618c6e 0x82c07d807d025a 0x1c3c03480df01ce)) (q (w 0x9240b986330e1a 0x1b65238a590c5e 0x3514039c4d110c9 0x82c7f480ff0102) (w 0x1b456e88fb0d0a 0x1842f78931178a 0x268410e875304b6 0x1e243c5878d146e)))) (q (q (q (w 0x9ec13e86610f06 0xd14197862f0f92 0x24b452c88830686 0x23441bd800f126a) (w 0x19bc49c88e7066e 0x219424688b880c3 0x2b9c02884d1057a 0x24d419b88d100c2)) (q (w 0x186473892d001e 0x134448681bd10c9 0x227c00789350986 0x24b419788e700c2) (w 0x24344b7886480c3 0x3c49a804909a2 0xcf444f83c7125a 0x3434432406d80c2))) (q (q (w 0x130c26882b5121a 0x234444f806d15ce 0x24d40308335067a 0x186496832f001e) (w 0x12448680890409 0x23441348393065e 0x1260b4800f0cea 0xa6c1238c310331)) (q (w 0x2141b686f9073e 0x34bc30181810ee6 0x1e0c52382c30ba6 0x1e044c58789146e) (w 0x1b679f878d0d9e 0x1b203acc310535 0x3c49a86710cde 0x2bcc3ca844700db))))) (q (q (q (q (w 0x3cfc3c48a370ba6 0x1aea03dc00f126a 0x347c0f8807d8556 0xd84042c69d0fae) (w 0x1bdc37081990536 0x157413c826902f2 0xd8435d8d1e810f 0x1a407980130a72)) (q (w 0x11c0118019022a 0x159c043889f067a 0xb0c1c9862f0ad2 0x1e0c5118a4711a2) (w 0x1ec49787811316 0x17cc49880570bda 0x1f2433a85fb1272 0x1b4223863b048a))) (q (q (w 0x3cfc3c48a370ba6 0x227a009c00f126a 0x5442b4816f079e 0x17cc498855d0026) (w 0x1e0c52385d300da 0x24bc00789351e7e 0x157430b80848027 0x19c444f893104d2)) (q (w 0x34fc1b0816f1272 0xe4c61880750ad2 0x262c3c18a470586 0x3c49a8f3f0f02) (w 0x368430b808680af 0xb0c1c98569181e 0x1e044c58783148e 0x15c12085d900f6)))) (q (q (q (w 0x1e2451b80130c6e 0x19d4468892f1e7e 0x18bc00789350ba6 0x45403780f280af) (w 0x11c011801f0032 0x15c213889f067a 0x2d9c12085690ace 0x174c00985d90c6e)) (q (w 0x288c52387c90586 0x3cfc3c48a370f06 0x6a009c00f126a 0xb0c67e8047022a) (w 0x1e044c58783148e 0x28dc2e989a104b6 0x13f200ccf3f0f12 0x12141d080170a7e))) (q (q (w 0x64047802d0c66 0x7c01386eb0dde 0x268451b82c30d0a 0x1e2410e878d0d9e) (w 0x4c2b384270ad2 0x24d479f8783148e 0x39200bc5d3001e 0x5ec04b89b506da)) (q (w 0x2d6c2ee80230682 0xb0c3e48427002e 0x8743c0898b1446 0x28dc4d0825b0ace) (w 0x291c00985690f12 0x24d42e98f3f0f06 0xd040bd4017801e 0x15e2e98b5b0046)))))) (q (q (q (q (q (w 0x7c013801900cd 0x288c16180570d0a 0x1e2410e89a1146e 0x3cfc3c18a470ad2) (w 0x2e406f40198ba6 0x12414e86f710ca 0x1841ca889f02f2 0x640348b5b0046)) (q (w 0x5c3ca863b048a 0x288c16182990f92 0x159c10e87811316 0x1e2451b89a104b6) (w 0x1e0c52380130ad2 0x3c49a85d31e7e 0x1d47ee88b8802f 0x1e0c3c08a471316))) (q (q (w 0x24d41cb83950cc2 0x5a419785d3001e 0x18200cc16b1106 0x29fc3c285670086) (w 0x220c00c863b0ef2 0xcd446885d302d6 0x291c1cb805c8033 0x24d400c856915ce)) (q (w 0x16a00cc5d3001e 0x2434432888304d6 0x8045d58b3b02d2 0x1e6453f87850ad2) (w 0x3c49a801916b6 0x5bc57340198ba6 0x219200fc5d3059e 0x1e245d580239ac6)))) (q (q (q (w 0x1a427c875d121a 0x7c44f801909d6 0x14a00cc00f126a 0x22e444188d10086) (w 0x1e2479f8b3b0cea 0x9e1c9800f126a 0x22e4486826700b5 0x2eac79f848710ca)) (q (w 0x1a52021c00f126a 0x4ec1c28b4500fa 0x286c0bb404985c2 0xb427b805b125a) (w 0x2dc09883950052 0x22e4161829f0536 0x19d446882690092 0x1f2402187811316))) (q (q (w 0x19bc49c83930c5e 0x5a44d0825b0ace 0x7c44f80030002 0x1d742b4816d1862) (w 0x1e54441863b0032 0x9c51b86350bda 0x62e9800f126a 0xe5404b84270c75)) (q (w 0xfdc1e940198682 0xb40348001090a 0x50c39e801916b6 0x262c0b6829b06da) (w 0x15a458585771446 0x6543c187810ace 0x1d7451b89a10006 0x9c00980170cc2))))) (q (q (q (q (w 0x24d416187c90ba6 0x2fc0854001801e 0x4e02688b88007 0xab200bc4cd11f5) (w 0xddc13787c7207a 0x220c45c886517ba 0xb4c15e82d511ce 0x3c49a889f059e)) (q (w 0x52c4324019856a 0x3c49a8bdd09a2 0x5c4968019056a 0xc4496800f126a) (w 0x5e0078935125a 0x219447380151171 0x220c16e82d9058e 0x10200ac00f126a))) (q (q (w 0x6400b801500ee 0x560078935056a 0x22e4161804b11cd 0x640078935002a) (w 0xb2400988e6802b 0x24d400a886505b6 0x4e0908017001e 0x22e443282670111)) (q (w 0xb6416182db1106 0x2f7200ac00f126a 0x41c28481c7028a 0x4c486801511ce) (w 0x7e00c8267002e 0x2ac70a83530391 0x7c45c82c910ca 0x54473800f126a)))) (q (q (q (w 0x6400b8013121a 0xe9423a82ba803f 0x2d2401f83550666 0x99c59c8025042a) (w 0x22e40a380ab076a 0x220c16e82c710ca 0x243400a88e7003e 0xad400c80170026)) (q (w 0x24d2009c00f126a 0x24da00ac00f0cc2 0x4c00a4017803a 0x2c20e80b4802b) (w 0x303a00cc1f103d6 0x7e49b8da100fe 0x8e4012c45f0015 0xa658f83ae804f))) (q (q (w 0x24e4155861f0721 0x367c49c402d9b3e 0xfe00089368063 0x24ca018c5270061) (w 0x7c47388b9007e 0x1061428938807f 0x11404084951219 0x23441c881370212)) (q (w 0x1042a289370cea 0x24e41558031005a 0x5e00b803f03ce 0x22e4000801d1265) (w 0x649b801f11ce 0x19d446883290275 0x5c49b866f1272 0x142000c0010722))))))) (q (q (q (q (q (q (w 0x69c0c64017839a 0x95a00ec9390ac2 0x47c08d861f03de 0x24d4266805111f6) (w 0x1584000892d001e 0x7c40e6401d803a 0x283200fc84f0276 0x7340f880e10f9a)) (q (w 0x1ca016c0830d1e 0x24b40078935091a 0x134401740318002 0x24b40078935099a) (w 0x704090402f8002 0x3fc1fd402f805e 0x159a01fc1e10b8a 0x3e444f404180c2))) (q (q (w 0xba405d4043805e 0x45c0d88467074a 0x19bc49c803904de 0x7401883770002) (w 0x220c02188b90ade 0x262018cc0f0622 0xe6000892d0ba6 0x1a1c27a853d0121)) (q (w 0x24b43e4827f0ba6 0x1e2451b8a4b0726 0x288c01881b70072 0x4c00086610f06) (w 0xbc44f800f126a 0x1e0c5238040805f 0x3c49a80010cc2 0xbe01786830026)))) (q (q (q (w 0xbc4998aa10721 0xbe49b8bd31b42 0x24dc46881ad1819 0x24dc33a802f125e) (w 0xc62b089b0805f 0x334140802d19ed 0x1e0c1c3861f1496 0x243447d80150236)) (q (w 0x24d426184cd00a2 0x4c000892d001e 0xcf46d08c0f17ba 0x2f7201cc02f11ce) (w 0x157401c889f0fe6 0x40274041981e 0xfa021c00f126a 0x22c22a83150642))) (q (q (w 0x83405b891d0956 0x387445c8361053a 0x19bc00987c90276 0x262c1348da10ce2) (w 0x303c5ee80150f02 0x1044978039113e 0x3c49a802f11ce 0x24d403180170886)) (q (w 0x17c6d08001001e 0xe444f8c0f003a 0x134401680228027 0x20f41c3869d0186) (w 0x24d4021890d0026 0x303c000892d001e 0x2f7401c889f1b42 0x1aec04180508027))))) (q (q (q (q (w 0x24d4000802f0026 0xca46d08bdd001e 0x649b8da1181e 0xf2007c03312b9) (w 0x19cc00440138ac2 0x76094835e802b 0x1c019866f0011 0x2400a80008013)) (q (w 0x1efc21984988013 0xe0c01540158846 0xfec327402383e2 0x92c04586b7024e) (w 0x368475a826f0196 0x375476e402b8012 0xb6004895b1bde 0x33c411c802509d1))) (q (q (w 0x3c040288f32804b 0x37bc013832d03e2 0x9dc01282af018a 0x13a400480071d6a) (w 0x1c79a800e804b 0xcb475d800a804f 0x10842dc85bd0b62 0x1c75a8277004a)) (q (w 0x256c1978f30804b 0x2a42017c0091156 0x9dc04580b71476 0x244ad80071d6a) (w 0x1584764838e8067 0xe60038eb5179a 0xe601c81690cd9 0xfcc462802f0066)))) (q (q (q (w 0x22ac4ad832f000e 0x3f52017c00911e6 0xce4f18bcd0842 0x256c81e80c90541) (w 0x1c75a80250066 0xc4c006403d8012 0x22c092814d137a 0xbc0848033007a)) (q (w 0x940038eb504ee 0xb601680c4801b 0xd2c6f4841f13c6 0xbe01280071d6a) (w 0xd4420f80a10059 0x3ad4006834f1a6e 0x36003802f004a 0x2314019803d06f9))) (q (q (w 0xb3c16188711156 0xbc479800d05b6 0x1c75a827712b6 0x192006c009004a) (w 0x37bc21c903d0056 0x31401a8873118e 0x28416c82db0586 0x34dc1a888f5083e)) (q (w 0x3ad426a8349069e 0x34337800f004a 0x3f7a015c009000e 0x19bc007802b0022) (w 0x42015c007001a 0x14740cf4011800e 0x1e04005898b0212 0x22c2108661016e)))))) (q (q (q (q (q (w 0x33c404685c506c2 0x74002802703d6 0xac007832f04ee 0x22b475a80250022) (w 0x76003800d0cde 0x23418580e90115 0xd402381d703b2 0x1574010894d1ede)) (q (w 0x8642e183610fc2 0x7ac6788211042a 0x23d4007827709aa 0x393c003866f115a) (w 0x3c8a010c009033e 0xd8454887230f1a 0x2dc00581f1065a 0x8402a81250116))) (q (q (w 0x22b447a8277033e 0x2472780070cde 0xac00e8e4f0512 0x3433780110752) (w 0x760038eb5004a 0x740198039033d 0x44007832f115a 0x3ad4012800d0cde)) (q (w 0x1574215400f800e 0x10e441286b700ca 0x28406280051bde 0xd3c69b8351083e) (w 0x343378011001e 0x2401280071d6a 0x2c5148960800b 0x7ac10f8def1baa)))) (q (q (q (w 0x9dc00281630656 0xc6c00480071d6a 0x4a002c0071d6a 0x15a414d81690316) (w 0x1e0c3c08a471316 0xb0c1b085cb1e7e 0x4339895b11e6 0x146d0812106f6)) (q (w 0x23144d480310012 0x19cc0908da1026e 0x3cfa003c0050002 0x256a006c2c3131e) (w 0x46004800f80a2 0x3e0008673001d 0x1a7432383ef0399 0x28c48c4013806e))) (q (q (w 0x1e407f808b02fe 0x2dc08687d904ee 0x15a42b3829d1912 0x654523898b0d9e) (w 0x343c187810f1a 0x210c47982c31e7e 0x172c00381211b42 0x256c4a588c507f6)) (q (w 0x2400280010ce6 0x62c0098010803b 0xd8408180010ce6 0x4600281211b42) (w 0x112430080cf0ee5 0xdb40088a39145a 0x210c47982c306d6 0x4846d08d9f0b56))))) (q (q (q (q (w 0x4339895b0c5e 0x252c00e8009000a 0x140008673118a 0x341452d89068023) (w 0x40c2ae899b099a 0x256c0908da10022 0x2400280010ce6 0x35b428a89a48023)) (q (w 0x48409d82990aba 0x2ea009c0051b42 0x7c470781b105c6 0x298c427801f0232) (w 0x9bc4ad8dc91a6e 0x2a24028401d8012 0x190c009801d0046 0xe1409d84250d2a))) (q (q (w 0x3684008829904de 0x172c003895b0242 0xfec00280010ce6 0x4600485e30bc2) (w 0x35ec038833b1bd9 0x246400d86f7013e 0xf2c1e480df120e 0x50406084bb10e2)) (q (w 0x159c00687d91372 0x28dc6978783148e 0x1e343678c890f12 0x262c14e80b715ce) (w 0x223c1618f3f0f02 0x4e004895b1ede 0x36840418a1b0d75 0x66200dc0090242)))) (q (q (q (w 0x1640c086ff140e 0x6c49480c10026 0x262c697829d016e 0x1e243c08153146e) (w 0xb0c79f8ae7001a 0xdec00588f30886 0x367c2d58361070e 0x34400381211b42)) (q (w 0x14000867312b6 0x1f434e401b8012 0x368400ec0090d2a 0x172c00888c50036) (w 0x14000867300c6 0x24002800e803f 0x3c3548414801f 0x231400d8da1003e))) (q (q (w 0x4400280010ce6 0x1a72007c0630b96 0x3684031800f039a 0x433988c50036) (w 0x3e2e58011000a 0xa7c14d81310075 0x1e040c5898b145a 0xaf412886610476)) (q (w 0x6b44558dc91296 0x7c435d82090726 0x20c34e800b0a4e 0x256c34081211b42) (w 0x34400280010ce6 0x3b6a00fc0090036 0x8610c835f038e 0x7d435485450396)))))))) (q (q (q (w 0x36840f886950d3a 0x256c3b680070242 0x2314007801f0036 0x433985cb0022) (w 0x3c0058009000a 0x37240aa8016801f 0x19cc4ad82d70382 0x3684090826f0002)) (q (w 0x213a00dc009000a 0x7c429385450042 0x2d6400d801d0d76 0x1db400783850276) (w 0x256c0908da10022 0x1c00280010ce6 0x332a007c0090b96 0x4600480010ce6))) (q (q (w 0x2dc438809b0115 0x1e044c5829d1372 0x6425089290022 0x115418e8361000e) (w 0x256c1bd88f30586 0x4339813b118a 0x3684005841d0052 0x170409085c303e2)) (q (w 0x460048005001e 0x23cc2fb806b0025 0x267c35286a901a2 0x30405f81ab096e) (w 0x368414d829d032e 0x4339895b0fb2 0x138012 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1785946),(1,2089303612203420357026451801956356),(2,1925339),(3,15973834915),(4,249),(5,1687726),(6,544971293200932902),(7,15973851371),(8,1071985919098863807),(9,3992269003479438299292577669164366180555096119),(10,981901830581215380),(11,1148541065248489593),(40,15034138745),(42,13691617436),(60,1327123),(64,10872905877),(69,801729804449792148),(78,99516675203221),(79,117108861247637),(114,215509513912350),(127,102815210119323),(144,1786042),(151,14631469140),(157,1148548761762881719),(160,51510039263269477034498124829424017412),(193,118779507625996565514174468),(230,140202699579566),(315,1532083),(341,140202833862830),(404,17114718443),(461,234),(482,1878041731241902147),(517,129206911934613),(871,3547457),(1221,3383607),(1232,3481959),(1244,11437373172956122243097),(1709,9408897926320587399322),(1744,2080986),(1901,117661972267129),(1902,123159530406009),(1912,6936791021115222990996),(1951,206716306726967),(1975,544992183921860649),(1981,93699647046351407157313598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1846902 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x14008869d1b41 0x21c4265812e8023 0x256c003809d0816 0x2400280010ce6) (w 0x27c258812e8033 0x6425289291ef6 0x2dc32d80070116 0x3cfc3c0898b053a)) (q (w 0x256c1bd88f30586 0x2314008869d06c2 0x19cc6d081210276 0x6600480050002) (w 0x3bc40c1833b1155 0xc1e2887101ca 0x5044dc80130182 0x128402a892903f6))) (q (q (w 0x171420c8455083a 0x3fc18a83210102 0x262c367829d0032 0x1e243c0878d1342) (w 0x3cfc0ca81970f06 0x223c22182c3001a 0xdec7b7800b11e6 0x1e44a58361070e)) (q (w 0x196c2ae869d0d26 0x368409d88c50022 0x1c4ad87d90242 0x140008673001e) (w 0xaac02840038012 0x5476d400b83e2 0x368400585c508ae 0x1c00780810006)))) (q (q (w 0x4339895b0242 0x3b72005c009000a 0x149c0f885c5002a 0x2040058531039a) (w 0x1c4ad81211b42 0x140008673001e 0x5a003c0090006 0x368413b8d5b0556)) (q (w 0x4339895b0242 0x240038003000a 0xe6c0028da10652 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h79 h97 h105 h114 h122 h123 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1829,Z2830⟩,⟨⟨(R u65 Z399 65),Z4038,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1292 u25 25) u58 58),Z2061,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1419,Z2357,Z3506⟩,⟨Z882,Z1569,Z2630,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3983,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),Z1892,Z2849⟩,⟨⟨Z453,Z4055,Z453,Z453⟩,(R Z1347 u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3296⟩,⟨⟨(R u70 Z673 70),Z4126,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2410,Z3577⟩,⟨Z929,(R Z1613 u64 64),(R Z2694 u114 114),Z3881⟩⟩,⟨⟨⟨Z190,Z4000,Z190,Z190⟩,Z1172,Z1952,Z2892⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,Z1381,(R u44 Z2234 44),Z3319⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,Z1497,(R Z2459 u64 64),Z3645⟩,⟨Z978,Z1639,(R Z2747 u125 125),Z3914⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4021,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,Z2005,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1403,(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨(R u65 Z834 65),Z1534,(R u121 Z2532 121),Z3784⟩,⟨Z1031,Z1760,Z2782,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),Z1838,Z2835⟩,⟨⟨(R u65 Z411 65),Z4043,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1298,(R u44 Z2132 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4112,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1423,Z2366,Z3512⟩,⟨(R Z897 u114 114),Z1578,(R Z2645 u123 123),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2855⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,Z1360,(R (R Z2221 u108 108) u123 123),Z3300⟩,⟨⟨(R u70 Z679 70),(R Z4130 u126 126),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2416,Z3610⟩,⟨Z937,Z1619,(R Z2699 u114 114),Z3896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4008,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1184,(R u7 Z1977 7),Z2902⟩,⟨⟨Z516,Z4077,Z516,Z516⟩,Z1385,(R u44 Z2238 44),Z3331⟩,⟨⟨(R Z786 u79 79),Z4154,(R Z786 u79 79),(R Z786 u79 79)⟩,Z1508,Z2470,Z3691⟩,⟨Z987,(R u50 Z1699 50),(R Z2752 u125 125),Z3921⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4026,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1249 121),Z2028,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z561,Z4094,Z561,Z561⟩,Z1407,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨Z845,Z1538,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3791⟩,⟨Z1037,Z1778,(R (R Z2804 u114 114) u126 126),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3974,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u70 Z1097 70),Z1848,Z2839⟩,⟨⟨Z431,Z4047,Z431,Z431⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3257⟩,⟨⟨(R u6 Z648 6),Z4117,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R Z2379 u126 126),Z3563⟩,⟨Z907,(R Z1586 u79 79),Z2680,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),(R u70 Z1938 70),Z2863⟩,⟨⟨Z469,Z4064,Z469,Z469⟩,(R Z1373 u123 123),(R u44 Z2226 44),Z3310⟩,⟨⟨(R u7 Z703 7),Z4135,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2425,Z3616⟩,⟨Z947,Z1626,Z2729,Z3901⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4013,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u71 Z1993 71),Z2907⟩,⟨⟨(R Z526 u79 79),Z4081,(R Z526 u79 79),(R Z526 u79 79)⟩,Z1389,(R u44 Z2242 44),Z3341⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1513,(R Z2482 u108 108),Z3756⟩,⟨Z994,(R u50 Z1710 50),(R u50 Z2758 50),Z3929⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4030 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1257 121),Z2043,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R Z575 u108 108),Z4099,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1411,Z2335,Z3410⟩,⟨Z856,Z1544,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3823⟩,⟨Z1045,(R Z1795 u97 97),Z2808,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3978,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z1852,Z2844⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,Z1322,(R (R Z2168 u105 105) u122 122),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4121 u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2384,Z3570⟩,⟨Z921,Z1608,Z2690,Z3876⟩⟩,⟨⟨⟨Z163,Z3996,Z163,Z163⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,Z1377,(R u44 Z2230 44),(R Z3314 u126 126)⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1492,Z2435,Z3623⟩,⟨(R Z973 u52 52),Z1635,Z2738,Z3908⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4017,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,(R u71 Z2000 71),Z2911⟩,⟨⟨(R u44 Z540 44),Z4086,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1393,Z2304,Z3372⟩,⟨⟨(R u65 Z826 65),Z4164,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u126 126),(R Z2486 u108 108),Z3776⟩,⟨Z1000,(R (R Z1743 u97 97) u114 114),Z2768,(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z368,Z4034,Z368,Z368⟩,Z1269,Z2051,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z579 u108 108),Z4103,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1415,Z2346,Z3489⟩,⟨Z866,Z1562,Z2621,Z3828⟩,⟨(R Z1056 u69 69),Z1803,Z2813,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3962,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),Z1831,Z2832⟩,⟨⟨(R u65 Z402 65),Z4039,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1293 u25 25) u58 58),Z2062,(R u61 Z3167 61)⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,Z1420,Z2359,Z3508⟩,⟨(R Z894 u114 114),Z1571,(R Z2641 u123 123),Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3984,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R (R Z1900 u69 69) u97 97),Z2850⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,Z1349,(R (R Z2218 u105 105) u108 108),Z3297⟩,⟨⟨(R u70 Z674 70),Z4127,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1471,Z2411,Z3579⟩,⟨Z931,Z1614,(R Z2695 u114 114),Z3883⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4004,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1174,Z1958,Z2896⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,Z1382,(R u44 Z2235 44),Z3320⟩,⟨⟨Z778,(R Z4145 u126 126),Z778,Z778⟩,Z1499,Z2463,Z3686⟩,⟨Z981,(R u1 Z1644 1),(R Z2748 u125 125),Z3916⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4022,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,Z2011,Z3096⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1404,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨(R u65 Z835 65),Z1535,(R (R Z2537 u97 97) u114 114),Z3786⟩,⟨Z1032,Z1763,Z2783,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),Z1841,Z2836⟩,⟨⟨(R Z417 u105 105),Z4044,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1307,Z2135,Z3245⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z4113,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,Z1424,Z2368,Z3515⟩,⟨Z898,(R Z1581 u79 79),(R Z2646 u123 123),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2856⟩,⟨⟨Z463,(R Z4061 u126 126),Z463,Z463⟩,(R Z1370 u123 123),(R (R Z2222 u105 105) u123 123),Z3307⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,(R Z1479 u125 125),Z2419,Z3613⟩,⟨Z939,Z1620,Z2700,Z3897⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4010,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1190,Z1979,Z2903⟩,⟨⟨(R Z521 u79 79),Z4078,(R Z521 u79 79),(R Z521 u79 79)⟩,Z1386,(R u44 Z2239 44),Z3333⟩,⟨⟨(R Z787 u79 79),(R Z4156 u126 126),(R Z787 u79 79),(R Z787 u79 79)⟩,Z1509,Z2475,Z3708⟩,⟨Z990,(R u50 Z1701 50),Z2753,Z3922⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4027,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1251 121),Z2033,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,Z1408,Z2329,Z3388⟩,⟨(R u50 Z849 50),Z1539,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3792⟩,⟨Z1039,Z1780,(R (R Z2805 u114 114) u126 126),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3975 u126 126),Z35,Z35⟩,(R u70 Z1099 70),(R Z1849 u108 108),Z2840⟩,⟨⟨Z433,Z4048,Z433,Z433⟩,(R Z1319 u122 122),(R (R Z2165 u105 105) u108 108),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4118,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,(R Z2380 u126 126),Z3564⟩,⟨Z911,Z1587,Z2681,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),(R u70 Z1940 70),Z2869⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,(R Z1374 u123 123),(R u44 Z2227 44),(R Z3311 u126 126)⟩,⟨⟨(R u7 Z704 7),Z4136,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,(R Z2430 u79 79),Z3617⟩,⟨Z949,Z1629,Z2732,Z3902⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4014,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R u71 Z1994 71),Z2908⟩,⟨⟨Z527,Z4082,Z527,Z527⟩,Z1390,(R u44 Z2243 44),Z3351⟩,⟨⟨(R u1 Z795 1),(R Z4160 u126 126),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,(R Z2483 u108 108),Z3762⟩,⟨Z995,Z1715,(R u50 Z2764 50),Z3930⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4031,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1258 121),Z2045,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R Z576 u108 108),(R Z4100 u126 126),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1412,Z2341,Z3415⟩,⟨(R u50 Z858 50),Z1547,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3825⟩,⟨Z1048,(R Z1798 u97 97),Z2809,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3979,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,Z1880,Z2845⟩,⟨⟨Z448,Z4052,Z448,Z448⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2169 u108 108) u122 122),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z667 70),Z4122,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2385,Z3572⟩,⟨Z925,(R Z1609 u64 64),Z2691,Z3877⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,Z1158,(R u70 Z1949 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,Z1378,(R u44 Z2231 44),(R Z3316 u126 126)⟩,⟨⟨Z751,Z4141,Z751,Z751⟩,Z1493,(R u44 Z2440 44),Z3632⟩,⟨(R Z975 u52 52),Z1636,Z2739,Z3910⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4018,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1204,(R u71 Z2002 71),(R u121 Z2943 121)⟩,⟨⟨(R u44 Z545 44),Z4087,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1394,Z2306,Z3373⟩,⟨⟨(R u65 Z828 65),(R Z4165 u126 126),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u126 126),(R Z2487 u108 108),Z3778⟩,⟨Z1001,(R (R Z1744 u97 97) u114 114),(R u50 Z2770 50),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4035,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1280,Z2054,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,Z1416,Z2348,Z3491⟩,⟨Z872,Z1564,Z2623,Z3829⟩,⟨Z1057,(R u44 Z1810 44),Z2814,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),Z1835,Z2833⟩,⟨⟨(R u65 Z405 65),Z4040,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1294 u25 25) u58 58),Z2117,(R u61 Z3168 61)⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,Z1421,Z2360,Z3509⟩,⟨(R Z895 u114 114),Z1573,(R Z2642 u123 123),Z3860⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u7 Z1130 7),(R (R Z1901 u69 69) u97 97),Z2853⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,Z1353,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3298⟩,⟨⟨(R u70 Z676 70),Z4128,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2413,Z3598⟩,⟨Z933,Z1617,(R Z2696 u114 114),Z3884⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4005,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1178,(R u7 Z1965 7),Z2897⟩,⟨⟨Z504,(R Z4075 u126 126),Z504,Z504⟩,Z1383,(R u44 Z2236 44),Z3321⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,Z1500,Z2464,Z3689⟩,⟨Z985,(R (R Z1661 u41 41) u49 49),(R Z2750 u125 125),Z3918⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),Z4023,(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,Z1214,Z2019,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,Z1405,(R Z2326 u125 125),Z3384⟩,⟨(R u65 Z837 65),Z1536,(R u50 Z2560 50),Z3787⟩,⟨Z1034,Z1768,(R (R Z2800 u114 114) u126 126),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),(R Z1846 u108 108),Z2837⟩,⟨⟨Z421,Z4045,Z421,Z421⟩,Z1312,(R (R Z2142 u41 41) u58 58),Z3246⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1426,(R Z2376 u126 126),Z3545⟩,⟨Z902,(R Z1584 u79 79),Z2678,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2857⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,(R Z1371 u123 123),(R u44 Z2224 44),Z3308⟩,⟨⟨(R u7 Z691 7),Z4132,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),Z2420,Z3614⟩,⟨Z942,Z1621,(R u61 Z2702 61),Z3898⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4011 u126 126),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1191,(R u71 Z1988 71),Z2904⟩,⟨⟨(R Z522 u79 79),Z4079,(R Z522 u79 79),(R Z522 u79 79)⟩,Z1387,(R u44 Z2240 44),Z3335⟩,⟨⟨(R Z789 u79 79),Z4157,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1510,Z2477,Z3743⟩,⟨Z992,(R u50 Z1705 50),(R u50 Z2754 50),Z3924⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4028,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1252 121),Z2038,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z567,Z4097,Z567,Z567⟩,Z1409,Z2330,Z3390⟩,⟨(R u50 Z852 50),Z1540,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3810⟩,⟨Z1041,Z1789,Z2806,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3976 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R Z1850 u108 108),Z2841⟩,⟨⟨Z437,Z4049,Z437,Z437⟩,(R Z1320 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4119,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,(R Z2381 u126 126),Z3566⟩,⟨Z913,Z1589,Z2682,Z3874⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,Z1375,(R u44 Z2228 44),(R Z3312 u126 126)⟩,⟨⟨Z739,Z4137,Z739,Z739⟩,Z1485,(R Z2432 u79 79),Z3619⟩,⟨Z950,Z1633,Z2733,Z3904⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4015,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1198,(R u71 Z1997 71),Z2909⟩,⟨⟨(R u44 Z531 44),Z4084,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1391,Z2276,Z3352⟩,⟨⟨(R u65 Z821 65),Z4161,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R Z2484 u108 108),Z3763⟩,⟨Z998,Z1730,(R u50 Z2765 50),Z3932⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4032,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1260 121),Z2048,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z577 u108 108),Z4101,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1413,Z2343,Z3437⟩,⟨(R u50 Z860 50),Z1558,(R (R Z2617 u49 49) u52 52),Z3826⟩,⟨(R Z1051 u69 69),Z1799,Z2811,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3980,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z1881,Z2846⟩,⟨⟨Z450,Z4053,Z450,Z450⟩,(R (R Z1345 u25 25) u59 59),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4123,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2388,Z3574⟩,⟨Z926,(R Z1610 u64 64),Z2692,Z3879⟩⟩,⟨⟨⟨Z188,Z3998,Z188,Z188⟩,Z1163,(R u70 Z1950 70),Z2890⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,Z1379,(R u44 Z2232 44),Z3317⟩,⟨⟨Z755,Z4142,Z755,Z755⟩,Z1494,(R u44 Z2446 44),Z3633⟩,⟨(R Z976 u52 52),Z1637,Z2742,Z3911⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4019,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1207,(R u71 Z2003 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z548,(R Z4088 u126 126),Z548,Z548⟩,Z1395,Z2311,Z3375⟩,⟨⟨(R u65 Z830 65),Z4166,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1532 u126 126),(R u121 Z2525 121),Z3780⟩,⟨Z1002,Z1746,(R u50 Z2771 50),Z3937⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4036,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1286,Z2059,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z593,Z4105,Z593,Z593⟩,Z1417,Z2351,Z3498⟩,⟨Z873,Z1565,Z2624,Z3830⟩,⟨(R u6 Z1069 6),Z1826,Z2817,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),Z1837,Z2834⟩,⟨⟨(R u65 Z408 65),Z4042,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1295 u58 58),(R u44 Z2128 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u79 79),(R Z4111 u126 126),(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1422,Z2362,Z3510⟩,⟨(R Z896 u114 114),Z1575,(R Z2644 u123 123),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2854⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,Z1354,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3299⟩,⟨⟨(R u70 Z677 70),Z4129,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2414,Z3602⟩,⟨Z935,Z1618,(R Z2697 u114 114),Z3886⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4006,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1181,(R u7 Z1968 7),Z2900⟩,⟨⟨Z510,Z4076,Z510,Z510⟩,Z1384,(R u44 Z2237 44),Z3328⟩,⟨⟨Z784,Z4153,Z784,Z784⟩,Z1505,Z2469,Z3690⟩,⟨Z986,Z1693,(R Z2751 u125 125),Z3920⟩⟩,⟨⟨⟨Z315,Z4024,Z315,Z315⟩,(R u121 Z1246 121),Z2025,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z559,Z4093,Z559,Z559⟩,Z1406,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨Z840,Z1537,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z1035,Z1777,(R (R Z2801 u114 114) u126 126),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R Z1847 u108 108),Z2838⟩,⟨⟨Z424,(R Z4046 u126 126),Z424,Z424⟩,(R Z1317 u122 122),Z2161,Z3247⟩,⟨⟨(R u6 Z647 6),Z4115,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1427,(R Z2378 u126 126),Z3546⟩,⟨Z905,(R Z1585 u79 79),Z2679,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2859⟩,⟨⟨Z468,Z4063,Z468,Z468⟩,(R Z1372 u123 123),(R u44 Z2225 44),Z3309⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2422,Z3615⟩,⟨Z945,Z1623,Z2727,Z3900⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4012 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R u71 Z1991 71),Z2906⟩,⟨⟨(R Z525 u79 79),Z4080,(R Z525 u79 79),(R Z525 u79 79)⟩,Z1388,(R u44 Z2241 44),Z3339⟩,⟨⟨(R Z790 u79 79),Z4158,(R Z790 u79 79),(R Z790 u79 79)⟩,Z1512,Z2481,Z3746⟩,⟨Z993,(R u50 Z1707 50),Z2755,Z3928⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4029,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1255 121),Z2042,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z570,Z4098,Z570,Z570⟩,Z1410,Z2332,Z3401⟩,⟨(R u50 Z854 50),Z1541,Z2594,Z3817⟩,⟨Z1043,(R Z1794 u97 97),Z2807,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3977,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R Z1851 u108 108),Z2843⟩,⟨⟨Z440,Z4050,Z440,Z440⟩,(R Z1321 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4120,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,Z2382,Z3568⟩,⟨Z916,Z1598,Z2683,Z3875⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,Z1376,(R u44 Z2229 44),(R Z3313 u126 126)⟩,⟨⟨Z745,(R Z4138 u126 126),Z745,Z745⟩,Z1488,(R Z2433 u79 79),Z3620⟩,⟨Z951,Z1634,Z2736,Z3906⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4016,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1200,(R u71 Z1999 71),Z2910⟩,⟨⟨(R u44 Z534 44),Z4085,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1392,(R u61 Z2284 61),Z3353⟩,⟨⟨(R u65 Z824 65),(R Z4163 u126 126),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u126 126),Z2485,Z3775⟩,⟨Z999,(R (R Z1742 u97 97) u114 114),(R u50 Z2766 50),Z3934⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4033,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1261 121),Z2049,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z578 u108 108),Z4102,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1414,Z2345,Z3488⟩,⟨(R u50 Z863 50),Z1561,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3827⟩,⟨(R Z1053 u69 69),Z1800,Z2812,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3982,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),Z1886,Z2847⟩,⟨⟨Z451,Z4054,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),Z2214,Z3295⟩,⟨⟨(R u70 Z670 70),Z4124,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2409,Z3575⟩,⟨Z928,(R Z1612 u64 64),Z2693,Z3880⟩⟩,⟨⟨⟨Z189,Z3999,Z189,Z189⟩,Z1168,(R u70 Z1951 70),Z2891⟩,⟨⟨Z490,Z4072,Z490,Z490⟩,Z1380,(R u44 Z2233 44),Z3318⟩,⟨⟨Z758,Z4143,Z758,Z758⟩,Z1496,Z2450,Z3641⟩,⟨(R Z977 u52 52),Z1638,Z2745,Z3912⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4020,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R u71 Z2004 71),Z3052⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1402,Z2317,Z3376⟩,⟨⟨(R u65 Z832 65),(R Z4167 u126 126),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u126 126),(R u121 Z2529 121),Z3783⟩,⟨Z1003,Z1754,Z2777,Z3938⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4037,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1291 u25 25) u58 58),Z2060,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,Z1418,Z2356,Z3505⟩,⟨Z876,Z1567,Z2626,Z3854⟩,⟨(R u6 Z1071 6),Z1828,Z2823,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
