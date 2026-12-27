import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 136350717116456) (lf 141841429446674) (lf 141841429446674)) (lf 7449468967) (lf 1695947) (lf 9372026984762366017742)) (node (node (lf 12282159251) (lf 138553901154406) (lf 12282159251) (lf 12282159251)) (lf 855784546461073558) (lf 53332555816989) (lf 25636626542)) (node (lf 10805829783) (lf 4228341815) (lf 7181492323) (lf 3162407)) (node (lf 1384489) (lf 13893165251) (lf 131407546245323) (lf 3391851))) (node (node (node (lf 1417373) (lf 123157785346106) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 132505178595529) (lf 141303419363561)) (node (lf 720660063086346376) (lf 8120639513) (lf 139103322218715) (lf 141303956250849)) (node (lf 88521290514584) (lf 140200551866551) (lf 13208364209916567371846) (lf 3506485)) (node (lf 128104984289417) (lf 128106595131529) (lf 68727060930637) (lf 3539315))) (node (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 417827) (lf 12544200348022960848916) (lf 203416228479026)) (node (lf 120409073868947) (lf 105016045559963) (lf 9298167940976811344028) (lf 3383707)) (node (lf 15235113123) (lf 1441184869865881632) (lf 66528037642343) (lf 3178821)) (node (lf 129205167038635) (lf 129207314800843) (lf 62129856929895) (lf 3506557))) (node (node (node (lf 10182981046451145187346) (lf 1835104) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1499191) (lf 53332287234073) (lf 2072701)) (node (lf 12684861595) (lf 4094124077) (lf 2089167) (lf 3195157)) (node (lf 10847144912193109418018) (lf 1459208065542299714) (lf 136905372803273) (lf 3391835)) (node (lf 11611234469) (lf 14832738507) (lf 132507192090855) (lf 126454038577176)))) (node (node (node (node (lf 13020446866) (lf 109963377180726) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 1958095) (lf 9372026984762097385646)) (node (node (lf 18143619768341) (lf 139653681234026) (lf 18143619768341) (lf 18143619768341)) (lf 8120639543) (lf 68725718605901) (lf 210015244632126)) (node (lf 12819095707) (lf 4228309039) (lf 7181459491) (lf 3522857)) (node (lf 57727649128485) (lf 1646665) (lf 129207851638955) (lf 3285391))) (node (node (node (lf 385055) (lf 131953878499386) (lf 385055) (lf 385055)) (lf 11216124826914795126824) (lf 1080978823360118984) (lf 141303419347153)) (node (lf 828750302635262088) (lf 136901614297241) (lf 121510733455517) (lf 3162371)) (node (lf 2617548835) (lf 140200551833759) (lf 128108608643271) (lf 3473719)) (node (lf 8560118005452542083208) (lf 1044949476249747592) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 12013707411) (lf 1736788) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 14295793812) (lf 66527500640313)) (node (lf 1286173) (lf 105015911276715) (lf 15101288655) (lf 3195149)) (node (lf 3020234789) (lf 6644392003) (lf 66527500754985) (lf 3424585)) (node (lf 129205167022243) (lf 1053962173398221003) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 1794139) (lf 1711436585126035516)) (node (lf 14832378013) (lf 499757) (lf 53332555800609) (lf 3408153)) (node (lf 100617059377319) (lf 112163609419970) (lf 1117024664621465800) (lf 3375457)) (node (lf 12685025453) (lf 15906513101) (lf 140203907735783) (lf 138548666662936)))) (node (node (node (node (lf 145140366901257) (lf 126456051843126) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 62128917192783) (lf 62129856946225)) (node (node (lf 84628054252196339615170568) (lf 139654620758136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136297) (lf 53332555767837) (lf 141304359002361)) (node (lf 1564831) (lf 8523341855) (lf 15772442819) (lf 3309867)) (node (lf 101716168335525) (lf 99135754527527676485861384) (lf 1062978719843958954) (lf 3408241))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 6107586627) (lf 9445818464107210014896)) (node (lf 50031738707987) (lf 136351858475160) (lf 139103322218709) (lf 3227907)) (node (lf 6644097059) (lf 1144019321196232862) (lf 127008828350631) (lf 3277119)) (node (lf 58827831877675) (lf 58829979639883) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 801725406134829203) (lf 136353669906516) (lf 801725406134829203) (lf 801725406134829203)) (lf 12550824083) (lf 1622166) (lf 1693419987324829752)) (node (lf 6241361947) (lf 855787295844221098) (lf 1843359) (lf 3326221)) (node (lf 11544076450) (lf 13624729795) (lf 62129453998121) (lf 3457357)) (node (lf 3020251173) (lf 5436448837) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 1237015) (lf 1917034) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 14832853195) (lf 141304224522429)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 1585320401323032608) (lf 3195163)) (node (lf 127005338427555) (lf 1630279) (lf 1117024664621220008) (lf 3490145)) (node (lf 15906349229) (lf 1695823) (lf 140203907735727) (lf 109962437656616)))) (node (node (node (node (lf 13423018121) (lf 138550679928886) (lf 13423018121) (lf 13423018121)) (lf 16040583343) (lf 62128917192777) (lf 13577312605488510992432)) (node (lf 101715094462613) (lf 8120639529) (lf 68725718556701) (lf 141304358904033)) (node (lf 6509830173) (lf 69823216672799) (lf 57731273482279) (lf 3375413)) (node (lf 128105521160359) (lf 114912455614601) (lf 62129722712141) (lf 3359091))) (node (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 131953275011240) (lf 51132995624981) (lf 9445818463007429755056)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 139103053717709) (lf 3416479)) (node (lf 11476983971) (lf 3825606689) (lf 1044962122311188646) (lf 3440961)) (node (lf 102816082665643) (lf 120410282221763) (lf 1135039063399415980) (lf 3391869))) (node (node (node (lf 1946361877) (lf 1785946) (lf 1946361877) (lf 1946361877)) (lf 1387141674337452052) (lf 66526426865737) (lf 140754200363192)) (node (lf 4093878293) (lf 855786745484361882) (lf 2089179) (lf 3260687)) (node (lf 56628003266595) (lf 1613893) (lf 132506789404841) (lf 3424597)) (node (lf 4094009381) (lf 7315628109) (lf 69826438291535) (lf 109961363914776))) (node (node (node (lf 10671562903) (lf 2080894) (lf 10671562903) (lf 10671562903)) (lf 855785096552530086) (lf 1810525) (lf 140754468700348)) (node (lf 4228128799) (lf 139100906021021) (lf 17248821457) (lf 3178789)) (node (lf 1035923583082487970) (lf 127007083520195) (lf 61030076604459) (lf 3408231)) (node (lf 3288719399) (lf 14027448519) (lf 140203773485263) (lf 1376296))))) (node (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 16040714443) (lf 9372026984762366017710)) (node (node (lf 12282224791) (lf 139653412798566) (lf 12282224791) (lf 12282224791)) (lf 1515577) (lf 51133398294605) (lf 210015244632126)) (node (lf 12819112095) (lf 4228341807) (lf 6913024067) (lf 3211559)) (node (lf 26940786663461) (lf 15503777987) (lf 131407546245291) (lf 3457387))) (node (node (node (lf 1679517) (lf 1523770) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 132506252353741) (lf 141303419363505)) (node (lf 828750302635278484) (lf 66524279021593) (lf 123709890977949) (lf 1157564759124410592)) (node (lf 123156108132508) (lf 140200551866543) (lf 13208364209916567371814) (lf 3359031)) (node (lf 6789194545579406164104) (lf 1044949476249747652) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 3422773267) (lf 139651399532616) (lf 3422773267) (lf 3422773267)) (lf 417811) (lf 121510330671253) (lf 1859763)) (node (lf 837756402579759250) (lf 103916399648939) (lf 9298167940976811278492) (lf 3178761)) (node (lf 8338730055520019054755) (lf 1597507) (lf 62129454243913) (lf 3195205)) (node (lf 102816082649251) (lf 129207314768067) (lf 69826572574827) (lf 3539325))) (node (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579666835947558) (lf 66526963769369) (lf 208915598770268)) (node (lf 14832345243) (lf 4094124061) (lf 2089119) (lf 3227925)) (node (lf 96218610196643) (lf 117111478853827) (lf 136905372803241) (lf 3440987)) (node (lf 12684992683) (lf 15906480331) (lf 140203907735787) (lf 128653061865496)))) (node (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 48929945346069) (lf 138554572243056) (lf 48929945346069) (lf 48929945346069)) (lf 3825655849) (lf 68725718605853) (lf 17249067247)) (node (lf 1302683) (lf 4228309023) (lf 15772475619) (lf 3162411)) (node (lf 89464347826477860678582308) (lf 57729796874309) (lf 1071986469458690250) (lf 3309935))) (node (node (node (lf 647199) (lf 136351925076026) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 1080987069898670284) (lf 141303419347121)) (node (lf 1269787) (lf 136901614182553) (lf 139103053766861) (lf 3187075)) (node (lf 2885984291) (lf 860289795624386718) (lf 128108608643239) (lf 3359035)) (node (lf 8560118009301034123400) (lf 1044949476249731208) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 120960574849172) (lf 206716307046488)) (node (lf 2214830107) (lf 105015911276699) (lf 15101288607) (lf 3244301)) (node (lf 1315075283132653602) (lf 13356277955) (lf 57731273269289) (lf 3457353)) (node (lf 837765199746654370) (lf 1679437) (lf 62129856897103) (lf 3441023))) (node (node (node (lf 85772108734610) (lf 138553498501216) (lf 85772108734610) (lf 85772108734610)) (lf 101717107957911) (lf 51133398278171) (lf 1711436585126035516)) (node (lf 12684861589) (lf 499741) (lf 53332555735073) (lf 3424537)) (node (lf 127005338443943) (lf 116561655931074) (lf 1117024664621465768) (lf 3408225)) (node (lf 15906250925) (lf 14832738501) (lf 132507192058063) (lf 139648178307096)))) (node (node (node (node (lf 145140367032329) (lf 128655075131446) (lf 145140367032329) (lf 145140367032329)) (lf 16040452267) (lf 53331750395977) (lf 62129856716849)) (node (node (lf 84628054252200188107210760) (lf 139654889193596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 466985) (lf 68725987057741) (lf 141304359002353)) (node (lf 1318945) (lf 34638576148527) (lf 15772442787) (lf 3440943)) (node (lf 128104447402149) (lf 114912455614661) (lf 1071985919098699946) (lf 3441009))) (node (node (node (lf 1695919) (lf 119860189937736) (lf 1695919) (lf 1695919)) (lf 97318457409704) (lf 6107586579) (lf 8892402629997261095088)) (node (lf 10404224882845128286226) (lf 136351858360472) (lf 123709890928797) (lf 3260675)) (node (lf 6644129827) (lf 1144019320927797406) (lf 131407143297191) (lf 3350935)) (node (lf 58827831894059) (lf 58829979607107) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 837769598262853778) (lf 53332287332425) (lf 1693419987324829752)) (node (lf 2214830101) (lf 855787295844221082) (lf 17114603727) (lf 3162383)) (node (lf 11544101029) (lf 15235342531) (lf 66527500509225) (lf 3178833)) (node (lf 7315234859) (lf 6241787981) (lf 69826438324327) (lf 92369177608216))) (node (node (node (lf 30238247673875) (lf 1966192) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 14832853147) (lf 139104127525053)) (node (lf 1302559) (lf 8389107757) (lf 1585320401054597152) (lf 3244315)) (node (lf 127005875298467) (lf 56630151028807) (lf 1925227) (lf 3514795)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 140203773485287) (lf 116559507521576)))) (node (node (node (node (lf 13423149193) (lf 139650191573046) (lf 13423149193) (lf 13423149193)) (lf 8781505959783715651750) (lf 12396644407632502292552) (lf 13577312605488242360368)) (node (lf 101715094462601) (lf 8120639513) (lf 105180088500219139439820828) (lf 141304224751857)) (node (lf 6509830169) (lf 96114251522628260181950494) (lf 61029942616103) (lf 3391797)) (node (lf 128104447402121) (lf 128106595147913) (lf 62129722712109) (lf 3391859))) (node (node (node (lf 1812111379) (lf 128656283091016) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 12544200349672429731908) (lf 811091)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 139103053717661) (lf 3449251)) (node (lf 12013854883) (lf 1441185969646010416) (lf 1071984270166769830) (lf 3473729)) (node (lf 129204361732267) (lf 129206375243971) (lf 1080994218401956012) (lf 3416479))) (node (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 1387139474911428628) (lf 48933972287513) (lf 17181909176)) (node (lf 6241361941) (lf 1548349) (lf 1794207) (lf 3293455)) (node (lf 56628540137507) (lf 42336097181763) (lf 136904835915977) (lf 3490133)) (node (lf 7315234853) (lf 100344827939109294114947140) (lf 69826438291503) (lf 116558433779736))) (node (node (node (lf 12282175639) (lf 128658296356966) (lf 12282175639) (lf 12282175639)) (lf 855785096552530070) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 2080595991) (lf 103916332482716) (lf 17248821409) (lf 3195173)) (node (lf 1035927981128999074) (lf 13893181639) (lf 13355938164705535475786) (lf 3424615)) (node (lf 4228259887) (lf 1712335) (lf 140203773485231) (lf 126455112319016))))) (node (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 91277957943850287122169894) (lf 1695943) (lf 8855513644349823500462)) (node (node (lf 819742003801809042) (lf 131957099724906) (lf 819742003801809042) (lf 819742003801809042)) (lf 466999) (lf 68725718605909) (lf 25636626494)) (node (lf 1319071) (lf 4228341791) (lf 6913024035) (lf 3375401)) (node (lf 22542605918217) (lf 15503843527) (lf 130307900334251) (lf 3309933))) (node (node (node (lf 1679533) (lf 126456320278586) (lf 1679533) (lf 1679533)) (lf 7583703085) (lf 132506252353737) (lf 141303419347177)) (node (lf 828746454143238280) (lf 101717107875993) (lf 121510733455565) (lf 1157564759124345056)) (node (lf 123156108132504) (lf 140200551866527) (lf 13208337187768711561254) (lf 3408183)) (node (lf 8560118009301034123428) (lf 936859236700815496) (lf 13429734148749316948012) (lf 3375481))) (node (node (node (lf 10134659219) (lf 119860995244116) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 14765695172) (lf 1851570)) (node (lf 981871590655615122) (lf 103916399648923) (lf 9298167940976408625308) (lf 3227913)) (node (lf 1351717) (lf 5033730115) (lf 62129454243881) (lf 3342661)) (node (lf 129204361715875) (lf 981897982156300482) (lf 62129856929871) (lf 3359103))) (node (node (node (lf 117108257235091) (lf 128657893703776) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835947542) (lf 66526426767385) (lf 208915598770236)) (node (lf 10805813397) (lf 8389107771) (lf 1144037465285836958) (lf 3277077)) (node (lf 100616656707747) (lf 117111747289283) (lf 132506789159081) (lf 3277149)) (node (lf 15906218155) (lf 14027432133) (lf 132507192090831) (lf 131951596797976)))) (node (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 53331750412365) (lf 1974385)) (node (node (lf 48930482233365) (lf 139654083887216) (lf 48930482233365) (lf 48930482233365)) (lf 3825655833) (lf 53332555767885) (lf 17249067199)) (node (lf 12819095703) (lf 8523341879) (lf 15504007363) (lf 3195179)) (node (lf 89464347826477860678582280) (lf 99135754527527676485877828) (lf 1071986469458690218) (lf 3342703))) (node (node (node (lf 148439304618014) (lf 138550948364346) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 6107603027) (lf 141303419314353)) (node (lf 50031738724379) (lf 101717040758936) (lf 139103053766813) (lf 3195139)) (node (lf 6644080675) (lf 1144019321196298414) (lf 131407277777095) (lf 3391803)) (node (lf 8560118009301034107016) (lf 1663051) (lf 132507057873069) (lf 3473785))) (node (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 120960574849172) (lf 206716307046456)) (node (lf 1946378261) (lf 105015911211163) (lf 1843407) (lf 3260685)) (node (lf 95119098552483) (lf 13624713411) (lf 66528037642313) (lf 3195211)) (node (lf 1053937981860438178) (lf 5167996997) (lf 62129856897071) (lf 3473791))) (node (node (node (lf 116558702747794) (lf 139653010145376) (lf 116558702747794) (lf 116558702747794)) (lf 105015777091751) (lf 1558296054712647754) (lf 141304224653533)) (node (lf 14832345237) (lf 1024061) (lf 1585320401323098192) (lf 3490073)) (node (lf 127005875314855) (lf 116561924366530) (lf 1080992019110232232) (lf 3440993)) (node (lf 12684992677) (lf 15906480325) (lf 132507192058031) (lf 100066832859176)))) (node (node (node (node (lf 110512261243017) (lf 131953610063926) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 62127843418185) (lf 62129454063665)) (node (lf 84628054252200188107194376) (lf 466969) (lf 68725987057693) (lf 141304358969585)) (node (lf 6509830175) (lf 34638576148511) (lf 1053968771877191842) (lf 3457327)) (node (lf 101716705222823) (lf 128106595147973) (lf 1941613) (lf 3457393))) (node (node (node (lf 13825851550) (lf 123158724870216) (lf 13825851550) (lf 13825851550)) (lf 131953275027628) (lf 1744981) (lf 9445818464107209818288)) (node (lf 10404368998033204142098) (lf 1531963) (lf 139103322218701) (lf 3326211)) (node (lf 11476967587) (lf 4228358177) (lf 1071984270166999238) (lf 3375425)) (node (lf 58827831861283) (lf 12175328513094859710530) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 1677893651) (lf 139652204838996) (lf 1677893651) (lf 1677893651)) (lf 4094058517) (lf 66526963769429) (lf 141303956185273)) (node (lf 4093911069) (lf 855787295844155546) (lf 17114603679) (lf 3211535)) (node (lf 1368103) (lf 15235375299) (lf 136905372803303) (lf 3211601)) (node (lf 3288703013) (lf 7315529805) (lf 69826438324303) (lf 100065759117336))) (node (node (node (lf 1252017190694215698) (lf 2031736) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 100617327796375) (lf 14698504347) (lf 140754468831452)) (node (lf 2214846491) (lf 8389107741) (lf 12986944727638820388896) (lf 3277083)) (node (lf 127005875364007) (lf 1468216364308684866) (lf 59930565173291) (lf 3539297)) (node (lf 1433647) (lf 7449731147) (lf 131407411994831) (lf 119858042454056)))) (node (node (node (node (lf 368669) (lf 109963645616186) (lf 368669) (lf 368669)) (lf 1450033) (lf 12396716465226540220488) (lf 13577312604388730732592)) (node (lf 101715631349909) (lf 3825541145) (lf 123709890978005) (lf 141304224751841)) (node (lf 10625756950164884652056) (lf 105015911309487) (lf 61029808365607) (lf 3424565)) (node (lf 128104447385737) (lf 128107132035269) (lf 68726792478797) (lf 3424627))) (node (node (node (lf 3422724115) (lf 131954818023496) (lf 3422724115) (lf 3422724115)) (lf 450611) (lf 12544200349672429731860) (lf 811059)) (node (lf 102815008776339) (lf 105016045559987) (lf 9298167940976811344076) (lf 3514795)) (node (lf 15235080355) (lf 1441185969646010400) (lf 1071983720075411622) (lf 3522881)) (node (lf 102815948431523) (lf 129207314784459) (lf 1135039063399170220) (lf 3441021))) (node (node (node (lf 5704458261) (lf 136354072559706) (lf 5704458261) (lf 5704458261)) (lf 1387141673934684180) (lf 66526426865689) (lf 16712007864)) (node (lf 10805813403) (lf 499771) (lf 17114554575) (lf 3326223)) (node (lf 56628540203047) (lf 46734143692867) (lf 136904835915945) (lf 3178841)) (node (lf 7315365933) (lf 14027432139) (lf 110620845065368920025317422) (lf 123155503644696))) (node (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 53332555817037) (lf 139104060407996)) (node (lf 4228112407) (lf 138551150084252) (lf 1153045214430625952) (lf 3227941)) (node (lf 1035927981531660455) (lf 127007486189767) (lf 13355938164705535475754) (lf 3457383)) (node (lf 3154468903) (lf 16040730831) (lf 140203773452495) (lf 128654135607336))))) (node (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 3825655833) (lf 51133398294557) (lf 210015244632126)) (node (lf 10671579287) (lf 8523341883) (lf 7181459523) (lf 3424553)) (node (lf 57727112241189) (lf 1035941177416278210) (lf 131407411962027) (lf 3342701))) (node (node (node (lf 13691617436) (lf 128655343566906) (lf 13691617436) (lf 13691617436)) (lf 7583703081) (lf 1008921229322191048) (lf 132507057856721)) (node (lf 828750302635278472) (lf 136901614297257) (lf 139103053766869) (lf 1157564758855909600)) (node (lf 1335331) (lf 140200551833775) (lf 13208364209916567142438) (lf 3424567)) (node (lf 8560081976655523119240) (lf 1044945627757707400) (lf 13429788191944845393964) (lf 3408249))) (node (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 14765695124) (lf 2039929)) (node (lf 981886983818403986) (lf 103916399583387) (lf 1843419) (lf 3178765)) (node (lf 2751766563) (lf 6644342851) (lf 66527500755017) (lf 3227975)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 62129856929839) (lf 3383707))) (node (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 11437233557518980268054) (lf 12691792317210304249880) (lf 208915598639164)) (node (lf 12684894365) (lf 68723570860077) (lf 1843297) (lf 3211543)) (node (lf 127004935774371) (lf 117111747322053) (lf 136904835670185) (lf 3318163)) (node (lf 11879686309) (lf 14832771277) (lf 132507192090799) (lf 136349643374616)))) (node (node (node (node (lf 145138219417609) (lf 1490998) (lf 145138219417609) (lf 145138219417609)) (lf 11745452199) (lf 53331750412361) (lf 62129856946257)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8120639543) (lf 68725987057749) (lf 140754603065534)) (node (lf 1302679) (lf 8523341871) (lf 15504007331) (lf 3260715)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 1071986469458493610) (lf 3375473))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 5704933395) (lf 9445818464107210014928)) (node (lf 50031738740763) (lf 136351858475176) (lf 123709890928845) (lf 3219847)) (node (lf 3422871587) (lf 1144019321196298398) (lf 131407143526567) (lf 3522875)) (node (lf 1400875) (lf 58829979623499) (lf 139104127639757) (lf 3506553))) (node (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 1630359) (lf 206716306915384)) (node (lf 4093878299) (lf 102816351084699) (lf 2089185) (lf 3293453)) (node (lf 11275640994) (lf 15235326147) (lf 66528037642281) (lf 3375437)) (node (lf 1417261) (lf 7315497035) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 116558702772373) (lf 1884262) (lf 116558702772373) (lf 116558702772373)) (lf 105015777091735) (lf 1558296054712647706) (lf 141304224653501)) (node (lf 14832607389) (lf 8389107757) (lf 1585320401323098144) (lf 3162395)) (node (lf 100617059360931) (lf 116561924391109) (lf 1117020816129196200) (lf 3473761)) (node (lf 15906218149) (lf 15906611405) (lf 140203907735759) (lf 102265856147496)))) (node (node (node (node (lf 11275534473) (lf 136351656640566) (lf 11275534473) (lf 11275534473)) (lf 16040452263) (lf 62128917192781) (lf 13577312605488510992464)) (node (lf 84122774184073) (lf 991289) (lf 68725718556749) (lf 141304358969569)) (node (lf 2214830105) (lf 69823216705591) (lf 1892455) (lf 3211569)) (node (lf 101716168335497) (lf 110514274869385) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 1204243) (lf 1638472) (lf 1204243) (lf 1204243)) (lf 131953275027624) (lf 48933972369429) (lf 9445818464106941382832)) (node (lf 102815008792731) (lf 11584834534455804051498) (lf 139103322218653) (lf 3350935)) (node (lf 15235063971) (lf 4228325409) (lf 1071984270166999206) (lf 3408193)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 1135039063399416012) (lf 3375485))) (node (node (node (lf 5704425491) (lf 123159932829786) (lf 5704425491) (lf 5704425491)) (lf 1387141674337452068) (lf 53332287332377) (lf 17181909224)) (node (lf 6241394717) (lf 846779546229620890) (lf 1794255) (lf 3244303)) (node (lf 56628540153895) (lf 1017924579749298371) (lf 132506789404873) (lf 3391829)) (node (lf 7315267629) (lf 7315497029) (lf 69826438324271) (lf 102264782405656))) (node (node (node (lf 10268893331) (lf 2064508) (lf 10268893331) (lf 10268893331)) (lf 105015642742935) (lf 120960977551514) (lf 140754468831420)) (node (lf 2214846487) (lf 139100906021037) (lf 17248821469) (lf 3277089)) (node (lf 819750800968704162) (lf 13490512067) (lf 61030076801067) (lf 3359079)) (node (lf 3288719403) (lf 14027448523) (lf 131407411994799) (lf 123156577386536)))) (node (node (node (node (lf 147339658756124) (lf 116560715481146) (lf 147339658756124) (lf 147339658756124)) (lf 62125695688745) (lf 123709085573321) (lf 132507192107241)) (node (lf 101715094446217) (lf 8120639529) (lf 123709890977997) (lf 141304224686305)) (node (lf 123705863938201) (lf 105015911309471) (lf 61029808136231) (lf 3473717)) (node (lf 101716705222793) (lf 114912455598217) (lf 68726792478765) (lf 3473779))) (node (node (node (lf 5570207763) (lf 136352864600136) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 12544182333624451366932) (lf 679987)) (node (lf 120409073901723) (lf 105016045559979) (lf 8265136760400524181660) (lf 3547567)) (node (lf 12013887651) (lf 1441185969377509408) (lf 1908841) (lf 3547567)) (node (lf 129204227498147) (lf 129206509461699) (lf 1957999) (lf 3473789))) (node (node (node (lf 5704491029) (lf 139652607492186) (lf 5704491029) (lf 5704491029)) (lf 1387141674337337364) (lf 66526963769417) (lf 140754200363192)) (node (lf 10537361557) (lf 8389107771) (lf 17114554527) (lf 3178773)) (node (lf 10847144907794660253730) (lf 46734412161093) (lf 128108608430249) (lf 3359067)) (node (lf 11879686315) (lf 13758980293) (lf 110621361574202983892762670) (lf 1245208))) (node (node (node (lf 10671546515) (lf 136354877866086) (lf 10671546515) (lf 10671546515)) (lf 855785096552431766) (lf 68725987057755) (lf 2089087)) (node (lf 10805829787) (lf 1564735) (lf 1859683) (lf 3309861)) (node (lf 1035927981531652258) (lf 15503794375) (lf 131407546245347) (lf 3539303)) (node (lf 4228243495) (lf 13893198023) (lf 140203773452463) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ca44ac0df004d 0x225e43a886f0a82 0x14e244cc5310501 0x1504326489b82da) (w 0x227e03d8450913b 0x22861a7834d0b15 0x198c451c6bb0f79 0x229e36a802c914b)) (q (w 0x1a0a454c2ed0cc9 0x190c44d48ab862e 0x16c42d780269137 0x1b4c3d987528b5f) (w 0x22be3e38722915b 0x1b1a458c2630f4a 0x400f86a90f66 0x22d628980089167))) (q (q (w 0xf0c2c848b78a22 0x1aa400048b98a22 0x22f62e085229177 0x1abe00f86af0d91) (w 0x17e401a48bf8daa 0xf8c01348c18bf6 0x230e2c6859303e2 0x93c462c2510011)) (q (w 0x232617b8026918f 0xbe42d748cb85f2 0x233e2558026919b 0x234635c87570879) (w 0xd2469c50b0c89 0x55c13148d589ba 0x236608882d291af 0x1df246dc0ef05a5)))) (q (q (q (w 0x1ca6394877d8f2e 0xd246ec7bb0f4d 0xb5246fc3250646 0xf8c33a48e18372) (w 0x1ddc3e3870491c7 0xf8c23b418b8316 0x239610c80348e0b 0xd2473c5e10b25)) (q (w 0x101c47248e98bd6 0xcf4044826491cb 0x1c6439a872704b2 0x1f143e586c10d76) (w 0xf8447148eb847a 0x23b6216864091c7 0x95a477c7c70eed 0x1c3a478c23f05ca))) (q (q (w 0x1c6a37ac6f50f12 0x1e8c3a3470f91ba 0x23761bf85388e8f 0x1142479c7ab0f95) (w 0xdfc22848f586e2 0x1cae360872a91ef 0x1e4a47cc47f0ccd 0x1f1247dc7a90f56)) (q (w 0x23fe3d288fd8f8e 0x1eec3ab49018d06 0x1d6c3b987209207 0x1af635e875a920b) (w 0xd23adc8ff0c9d 0x242627189078be2 0x1d5c35c87a70c9d 0x1ae635c87789217))))) (q (q (q (q (w 0x1e9c486c7bb0f71 0x1a3a488c667121f 0x1f1c3cc49138bd2 0x199a48ac6410e32) (w 0x1f14342491785be 0x23fc34246c18d82 0x1bc248dc64f1233 0x44419946f18f6a)) (q (w 0x1ea43d58738923b 0x1bbe3d986ee923f 0x1cd2490c6bb0f51 0x1112391c7230f8e) (w 0x158432b492386ce 0x23ce4798682924b 0x240644e85c91201 0x1ebc376c7730dd9))) (q (q (w 0x16d62da8026924f 0x1a0238dc7bb0e35 0x1c6c39b43f387e6 0x24ae2aa86569253) (w 0xd235dc6bb0ed9 0x2424347492d842a 0x24c647e8768925f 0xdfc29a49338d02)) (q (w 0x92419082d2926b 0x24e60b68536926f 0x1c7249dc8a30eb1 0x16cc2da48a39146) (w 0x16d645186668b67 0x1a02383c7ab0e0d 0x1afc384493d8bb2 0x24fe06082d88e13)))) (q (q (q (w 0x1daa4a0c34b070d 0x16323abc7570f76 0x106427949438c86 0x251e17282b8928b) (w 0x1ade01686b70db9 0x1b7636c87890e61 0x1a12398c227031d 0x23f43db4949861a)) (q (w 0x14d24a6c6631297 0xc34341494f8a16 0x13ee27d80a692a3 0x1d2a4a9c5eb0a69) (w 0xa3c327474b8f2e 0x18e4106862e92ab 0x23a62f688e892af 0x18da467c4ad119d))) (q (q (w 0x15443fc49598bda 0xdb24adc873106e 0x17b40bb495d87d6 0xe0c4afc5350a72) (w 0x20c01a4961800e 0x254e1c2895292c7 0x14da4b2c8e30789 0x6aa4b3c5ed02e2)) (q (w 0x12ec2d9496982da 0x25b633c867712d7 0x25be1a683df06d9 0x22ca4b8c3070d0d) (w 0x1e2a4b9c3b3075e 0xb42ee86db0ece 0x1b6e02e82588bbb 0xbb4333478b847e)))))) (q (q (q (q (q (w 0x1aae35588ba92eb 0x1ea245dc05d0879 0xa6c32748a5914a 0x1b1e363801e92ef) (w 0x95a4bcc16d0501 0x25ee14b823f05ba 0x13ca4bec2dd0679 0x16412c497f8236)) (q (w 0x260e2e989509303 0xd024c2c23d04c9 0xb24c3c1d903aa 0x262608c88bf917e) (w 0x1c9a356c7b50d59 0x992479c26311e6 0x174c291498b8602 0x263e20c861c931b))) (q (q (w 0x9924c8c4190c2d 0x174c2904993848a 0x1afe35f873c932b 0x265e3e8873d867a) (w 0x19da4ccc5150c89 0x5cc29c499b8d26 0x267e0b9853c933b 0x18624d0c5c30d01)) (q (w 0x46c27749a3844e 0x269e113818c934b 0x13bc35dc6bb0f51 0x1ea6150811b0c9e) (w 0x26a600180050a29 0x98c3cd87bb0e49 0x26b622e89769357 0x162a4d7c07b014d)))) (q (q (q (w 0x242c21e49b18a16 0x1dee3d5877a9217 0x1eac39349b38f96 0x98c4dac7cb0e4f) (w 0x1e6a4dbc30d1292 0x55c32085230d72 0x114c20c84ec8d73 0x26ee0ab85229373)) (q (w 0x26f61bf855b0751 0x192a4dfc6bb0c95 0x161c16c49c188aa 0x270e4d486448b0f) (w 0x1a3a3d4c4630f51 0x8f412b49c585fe 0x23d603888f4938f 0x272620c845f09d9))) (q (q (w 0x26fe22f854d137e 0x272e2e085010a41 0x1daa4e6c2a9014d 0x13bc33389cf921a) (w 0x2296452864c93a3 0x198c4e9c94b0d01 0x275e4a5866693ab 0x1e3a4ecc6090b15)) (q (w 0x1f163e2878f8f8e 0x23bc3db49db8c2e 0xb0e161859091df 0x1dc24eec5970cc5) (w 0x1aec32947718ee6 0x1dce08d84ef0d77 0xb24dac9b504c9 0x8fc12c46d78dae))))) (q (q (q (q (w 0x1e5c3ca49df85ba 0x278e4d9868093c3 0x191239dc9e10e75 0x279e1a989e584a6) (w 0x192c4f4c8ff0d01 0x27b6463864493d7 0x30a4f7c04b05a5 0x162416c49f1809e)) (q (w 0x1d263d5874893e7 0x1912375c7ab0dd5 0x1eac3ac49f58492 0x27de113861c8eb3) (w 0x16ca4fcc23f04ad 0xd341e349fb81d6 0x1b4e3d986d293fb 0x19d24ffc4e30069))) (q (q (w 0xf9e313842707ce 0x140447682851355 0x203c42c87f902ae 0x23b643788711092) (w 0x26ae11f823d100d 0x27ec22388ed91da 0x82c31a86730b52 0xd2339c2ff0656)) (q (w 0xf9c3398a01864e 0x13642aa85610ac6 0x1a3c27084e3099e 0xf9e34a86570d2a) (w 0x2422339c1e905f5 0x23b21f3c3e70bde 0x25b401a82ff064e 0x1a3c26c84e109c6)))) (q (q (q (w 0x24ac32b85630c3e 0x1a541f3899b0b52 0x8bc2f8863687cf 0x17c4191868e8c3f) (w 0x242634a892a91db 0x24bc27088df07cd 0x27fa1f3c4e10d2a 0x1e6c320492f89c2)) (q (w 0x91418082628f37 0xfa42134a038516 0x150c2cb8616940b 0x195a503c4190b82) (w 0x4140914a098d2a 0x1142506c0e51417 0x28340538a0f8736 0xbea506c2a900f6))) (q (q (w 0x9a508c023004a 0x9a25ac4b5096e 0x2672509c4bb0972 0x276c455499d8a1e) (w 0x199c06a84ee93b7 0x28563de876d092a 0xcb6197802f0659 0xcbe01180210b75)) (q (w 0x9e250bc1730501 0x942dc4a1982da 0x38446145b78b6e 0x1e422dcc2d905a2) (w 0x186433288c3921a 0x28761df83569437 0x27ba3bbc78f0eed 0xddc228478f84a2))))))) (q (q (q (q (q (q (w 0x287e204803493df 0x1a02456c8ad0059 0x14142914a218ba6 0x1ee43324a2382b6) (w 0x541d547b98f76 0x289e23f8662944b 0xb42514c7c50c31 0x542515c13b0272)) (q (w 0x37c0364135826a 0x1ed43a14a2d808e 0x14c12c47438eaa 0x7ec0fc82628eab) (w 0x250e4a182d0945f 0xb2356c6ad0001 0x252c4ee46dd8dba 0x1e5c3b74a319342))) (q (q (w 0x11fc42247958f2a 0x28d62cb86649467 0x1b3a05ec0bd0011 0x1a12367c01f0ece) (w 0x80413147678632 0x124c00f42018406 0x199433182f505e6 0x28e617a8666946f)) (q (w 0x1b4c0164495892a 0x28ee0e082d08da7 0x28f62d585ad004d 0x179c2f2c5e50069) (w 0x290608582d2947f 0x7a3dcc7b90f4d 0x1b2451b859f0b3a 0x175401686d50f6a)))) (q (q (q (w 0x1eec3c046c9892a 0x1c763d5871c8dab 0x2a23c0c8fd1341 0x1ee43274a37802a) (w 0x290e1bf83a28f73 0x13ca3c1c7970f05 0xd2c29c49319262 0x291e00a83a8948b)) (q (w 0xf0428585f50b15 0x18c41fe86389493 0x292e01282fc87fb 0xcf2526c0ef098a) (w 0x8d2527c11b052a 0x1ecc37c4a5183be 0x1414000814b0d52 0xf7c4fe46a98a06))) (q (q (w 0x4d60f0813493fb 0x259a0f0c50b11cd 0x92c50b48e78a1e 0x13e02789c292cf) (w 0x2475c28711d5 0x1acc00046b18d62 0x635a80008d67 0x7a35ac6cd003d)) (q (w 0x1b4400f46cb8d96 0xb636c802c803f 0x812366c7130409 0x1d441ed42058e2a) (w 0xf6e3a783da8da3 0x190236cc79f0c81 0x1e7432047138f32 0x19063d086408e2b))))) (q (q (q (q (w 0x1b42102c7970409 0x1cfc39746d18f2e 0x1cfe3e3875e8e5f 0x1cb2389c7c70e25) (w 0x1eec3b0472d8f76 0x1d463dd879a8e9f 0x1c0238ac7ab0e29 0x1ecc38547018f66)) (q (w 0x1b863da86e08e17 0x1c3237dc7b50df5 0x1ed43a6470d8f6a 0x1b163d186c48e9b) (w 0x1bf2371c7a30dc5 0x1e8c35846fd8f46 0x1ace3c486b28d63 0xb235ac7890d69))) (q (q (w 0x1ccc000402d8f12 0x7e399801e8003 0x2582399c20714a1 0x1c8c19d475f8a1a) (w 0xc04145815704c6 0x9340044761848a 0x46c14e83408f13 0x162c0f285928f2f)) (q (w 0x1e6e1e183568f33 0x1e76180828b0675 0x1f7a3cfc55b0cb9 0x16f23d0c80f0552) (w 0x30a3d1c58b0f32 0xd943d147ab8046 0x77c2c647b3869a 0x1eee17286648f6b)))) (q (q (q (w 0x11123e3c08104f5 0x11124b0c44901da 0xd24e1c9610986 0x11fc42c4a17841e) (w 0x245c529c86114a3 0x218423187de94ab 0x2966061847694af 0x21d252dc59710e1)) (q (w 0x143429a4a5d8a9e 0x1f9c230883e94bf 0x118c3ec483f90d2 0x11943ee4a61906a) (w 0x20fe41f8a6108be 0x1142530c5110c89 0xbc08786090a5a 0x1a12531c40909ca))) (q (q (w 0x296c4394a65862e 0x299e4a4880694b7 0x29a6287850d0011 0x15ea535c10b0185) (w 0x26844094a6d8b82 0x1a12537ca65102a 0x299e5338a71860e 0x13c24c6c5011319)) (q (w 0x143c0044a738236 0x1014200835694eb 0x164c3cc81ca94ef 0x163253cc0330802) (w 0x14f253dc1c9147a 0x85c0a1417182e2 0x42c0624a7d8426 0x105c20888be94ff)))))) (q (q (q (q (q (w 0x2a0e0e485b89503 0x2a1618082df0675 0x2a1e004835308a1 0x2a261fd84050751) (w 0x2a2e224834b08a1 0x98a546c1bb0b1d 0xa243f64a8f848a 0xa643fc4a918532)) (q (w 0x1bde35a86f69527 0xd5c1f683eb0ce9 0x8fc3a84a9591c6 0xd840008744952f) (w 0x1d8611387609533 0x1b2a54dc55b0cad 0xaa432d4a9d8dc6 0x2a862aa8658953f))) (q (q (w 0x186a551c64304f5 0x1f24340421f843e 0x2a9e18b8264954b 0x2d403086e30de5) (w 0xcf4065803b01ea 0x32e12c82b9149e 0x2aa611382930675 0x12fa555c6bf0fa1)) (q (w 0x24cc4dc4aad81de 0x106441d49338b92 0x55c4c64aaf910a 0x2ace11387969563) (w 0x63c0c6812902c1 0xb840a4825682c3 0x2ad603d827a85c3 0x193a55bc2270675)))) (q (q (q (w 0x43c2724ab98532 0x2aee47b89350812 0x13b255ec1890675 0x2afe23e84138826) (w 0x962560c9e90c99 0x10c43a84ac385ba 0x24a563c507158b 0x29c2564c00d0236)) (q (w 0x2b2e32687a511fa 0x2a3a566c553106d 0xcec4fc87a10306 0x1afc18382dd149e) (w 0x1f44141871d0e4e 0x21d4538865b0f96 0x2b3e00f8786951f 0x19dc33c84bb0b5d))) (q (q (w 0x95c55e864c95a3 0x1f4438e89210d7e 0xc1c16e86850f96 0x8fc3fc8a8f0532) (w 0x10cc3584a8f90f2 0x2a3e5478860957b 0x13b2569c4571175 0x1f9256ac41908c2)) (q (w 0x123420947e59372 0xb8611f82e095af 0x111a56cc72f0fa1 0x11c5354adb894e) (w 0x3ac01388e308ee 0x19e433a81f115b6 0x10044fe4add894e 0x2b862d7867695bf))))) (q (q (q (q (w 0x8fc18382dd0195 0x1f2439687cb0e3a 0x111a065c7d10d7e 0x26844394ae380a6) (w 0x1bf40a54ae590e2 0x2ba602f825895cf 0x2bae16e81150679 0x293c576c92904b1)) (q (w 0x170c4384aef80ba 0x1bd40db4af190e6 0x115432746f5816a 0x10bc02b890a95e7) (w 0x2bde1c2803495eb 0x23da57cc4d70069 0x92c3c44afb80f6 0x2bf6180881a8f13))) (q (q (w 0x1a12577c2dd15dd 0x4e40e54aff8f92 0x219c2e188649603 0x2c162e988649607) (w 0x252583c5571269 0x15c21e4b0980b6 0x1b043db442f885e 0x22ca586c9171617)) (q (w 0x27e41708b0f828e 0x1b3c3c285a485c3 0x15d62ba81b69623 0x2250bca170b19) (w 0x92c12684450696 0x2c4e03d827b08a2 0x13ba209c4930825 0x18258ac7c10ee2)))) (q (q (q (w 0x118c4bb4a9d953a 0x2b9e57386ca962f 0x126e24d86b50ec9 0x3f607e80f90125) (w 0x21ba35ac47f1619 0x1f7c407883715f6 0x28ce2478a328ecb 0x2c3616f811b0679)) (q (w 0x193258cc3dd084d 0x22c62a481571162 0x87a553c245154d 0x74c15b421f8ba2) (w 0x2be2173c2e70cca 0x8fc5774b1b89b6 0x8fc171898095df 0x260654084f285c7))) (q (q (w 0x1aa58ec5af0cf9 0x9e258fc0df008e 0x5d429e4b2182de 0x2c9608784509647) (w 0x11da593c10b08ed 0x42c0284b29963e 0x2cb61b180089657 0x2cbe2fa85f70069)) (q (w 0x92c598c5130c89 0x185a59ac0091667 0x29a259bc4150b32 0xa4c0654b3980ca) (w 0x98c0c3897a8197 0x1c7411f8765060e 0x117c2a482990e4e 0x2c5c14c8ab90c9a)))))))) (q (q (q (q (q (q (q (w 0x61e53887cb1242 0x1fe255cc40509c9 0xb745274187830e 0x21d259ec3071677) (w 0x9343224187830e 0x2d0620b84ec967f 0x21825a1c3830011 0x1b8c0304187830e)) (q (w 0xd2c1ca8368968b 0x2d2658f8446968f 0x2aa25a5ca6b08ed 0x2d361838aa985ba) (w 0x1cd24e6c07b1399 0xa4c113833b0d82 0x2d3e439830705ba 0x61c54788770d36))) (q (q (w 0x39409141878ff2 0x2bba547c0a5014e 0x17244374aef852a 0x11e42234b5190e6) (w 0x29525aac05316a7 0x14fc32e4b57921a 0x1ad4065868496b3 0x32e0c38435060e)) (q (w 0x1ad648b848f1091 0x1ad2451c8a304b1 0xc1c34287c9121a 0x1fc2065c1870196) (w 0x32c3fc41878832 0x1c7412c40cb90c2 0x15d609985748d6b 0x21e25adc03900e9)))) (q (q (q (w 0x36c2774b5d8196 0xf5c30b4b5f8232 0x1afc3ba4b61882e 0x2d8e36286ca8eeb) (w 0xda25b2cb15122d 0x2da61a68b6787be 0x225b5c11b067d 0x168c3324b6d8102)) (q (w 0x241258b2096df 0x155432e4b21806a 0x2dce280875096e3 0x19e2008c6c30021) (w 0x12c422346c38962 0x2dde2e8868296eb 0x2de626884cd0069 0x111a20dc7530835))) (q (q (w 0x12bc5a34753893a 0xbea5bdc4470892 0xe742144b7d83e2 0x13f41fd83e50cae) (w 0x2dfe34e84b1089a 0x1fe236dc2950db5 0x2b40304b81969e 0x1cbc3e14b838162)) (q (w 0x4ac0e881b68e5f 0x1c3e3878258836f 0x2e1622e805d12ee 0x19e25c3c1b7056d) (w 0x1e9c3264b898d3e 0x2e36022806a9717 0x19da5c7c42d08dd 0x189c27e4b918b66))))) (q (q (q (q (w 0x2e4e2d986748c4f 0x2e5622884051281 0x21d25cbc5530c99 0x178429b4b998c9a) (w 0x22f628088bc9737 0x9625cec015074d 0x6a25cfc0550486 0x99a0d4c16d054e)) (q (w 0x212133c26503fe 0x241421e4ba1820e 0xb94242890584b2 0x2e9619082d09747) (w 0x2dfe07380eb16fd 0x2e9e27e81050241 0x7c45bf802707d2 0x2dfe25886750cf2))) (q (q (w 0x2ea617881170681 0x153e113854f0c35 0x2eae30b88fb0c99 0x2eb616981e305b1) (w 0xea25d7c1e505ad 0x2ec23b4bb1884a 0x10b423d8ad29767 0x2ede1f68026976b)) (q (w 0x19e433a82f705f2 0x19d256ecadd094e 0xbe4509802707da 0x100423b4bb985ee) (w 0x2ef638987b69777 0x19aa5dfc5670cb9 0x46c17684f5139e 0x1d5e3ab84ee8cd7)))) (q (q (q (w 0x2a405281010245 0x273e113879c8203 0x196a5e0c5c91435 0x42c16a4bc38556) (w 0x17845834bc58222 0x2f261868262978f 0x243e327890f12e9 0x1a025e5c1c70b19)) (q (w 0xa6c5c24bcd8b9e 0x2bae1828aea8537 0x1ae62e085010d71 0x1e925c2c2db0f71) (w 0x1745d14bcf8e26 0x4e00980909747 0x2dba5d1c42d1745 0x17543694b6f85e6))) (q (q (w 0x2f4e0bb853c97a3 0xab2451c8a30cc9 0x1ef44ba4bd58ac6 0x2f6612c871d17af) (w 0x2f6e176805d091e 0x1a0a5eec55d0cb9 0xc044be4bdf8b86 0xbac574497d850a)) (q (w 0x2c3e0a48b0e95d3 0xcea5f0c1cd05ad 0x2f960c18be385da 0x1c9c35f825704c6) (w 0xa143e587d10e3a 0x2f9e176830d047a 0x164a5f4c2190665 0x11643274beb838e)))))) (q (q (q (q (q (w 0x2fbe486897497db 0x2d8c0074bf18e6e 0x2d8e0e382d8801f 0x95c0eac1d50675) (w 0x106430d4bf385d2 0x24aa5fbc22717eb 0x121421e4bf98d42 0x12143334bfb885a)) (q (w 0x2ffe01c88b297fb 0x95a0fcc1f90675 0x7e2097c12f0252 0x11e433141f983fe) (w 0x3006486873683ff 0x286e11382ed1435 0x8d2601c21502f1 0x3e43424c058416))) (q (q (w 0x3026204858a980f 0x22fa0d4c55d0351 0x18fc5694c0b8622 0x23a606c48f17b6) (w 0x174c341408f8236 0x30460418280981f 0xa0218dc6dd0635 0x1a4c34746dd80e2)) (q (w 0x30562f9868e9827 0x2f2e28585f71795 0x30a60bc50b0a79 0xf7c1e24c1981c2) (w 0x30765e7864a9837 0xb5260fc3ed06d1 0x22fa610c0ef01c6 0x3ac0354c23844a)))) (q (q (q (w 0x46424884ee984b 0x8f414282628923 0x30a60878084984f 0x35445f4c2b91ee) (w 0x104c27684ef081e 0x103e0b5853681ab 0x19e433a82f90b65 0x16cc17b8676985b)) (q (w 0x30be61684b7096a 0x30c652f85ed16f1 0x133401a822d12b1 0x23dc013810f09ee) (w 0x30c41f5895d0966 0x155c1bf84251486 0x2402284469867 0x43c266803511ce))) (q (q (w 0xdfc6188c3311ee 0x8243194c338aae 0x30de2f68c358a76 0x2de261cc4d10069) (w 0x30cc1b683ed186e 0x155c1bf8a431862 0x1dc53a4a43884a 0x23dc5838a5f1863)) (q (w 0x10c455e4c3386fe 0xfbc0778026957b 0x2dde0fd8b76986f 0x164235bc6b70f19) (w 0x300c13d478d8392 0x22845b34c0384fa 0x30ee153865896cf 0xda261ec34f183d))))) (q (q (q (q (w 0x24344ee4c3f869e 0x281e503848f0f22 0xdb2620c0c108ed 0x300419e4c43869e) (w 0x311e06082d6988b 0x192a624c353070d 0xa743984c4b8a9a 0x1a0a398c551001a)) (q (w 0x8846114c4d8bb6 0x313e154865c9847 0x199a628cbe71291 0x96224cc2f10932) (w 0x186a629c2ed047a 0x16a433a4c558ba2 0x31661a8838698af 0x30324a6c94d1291))) (q (q (w 0x123c3314c0d852a 0x31764eb868298b7 0x177a62fc00500d5 0x7ec11445df8d6e) (w 0x264a0fdc33d0682 0xc03646b78602 0x31860b282789327 0x5da631c1c90b19)) (q (w 0x23ac4a44c658276 0xa1c12c4c67861a 0xb944514c6980ba 0x31b6001806a98d7) (w 0x31be124832104f1 0x26225bbcb7718a9 0xce42794989822a 0x271e14289c68673)))) (q (q (q (w 0xbfc3414c5585da 0xe9c1fc83aa98e3 0x2e860258ba087f3 0x2c0262cc3ff18b1) (w 0x74c2ba4b01841e 0x15d61248ba483a7 0x1e325d2c5f3182d 0x143c0b8478d8a26)) (q (w 0x2656280899482e3 0x2b5a53cc40914f1 0xa545ed4ad788a6 0x1dce150877297b7) (w 0x2e8a3d9c34f0f65 0x19fc0654ba3847e 0x12f401184c08197 0x18040198602897b))) (q (q (w 0x180612687c68983 0x1ae2301c4630ee5 0x85c01a46b98a8a 0x1f1e00a81aa8ee7) (w 0x2392500c3291401 0x162c52d4c17821a 0x281c4384c738b2a 0xea41f2836c940f)) (q (w 0x17ec3474c75874e 0x4e40bc4c77864e 0xbf263cc2a705b2 0x540524c7b81d6) (w 0x31f6091812501ca 0x23e02e8295011d 0x2b4a63fc16904f1 0x1d5e22b811b0eae))))))) (q (q (q (q (q (q (w 0x28cc423848510ad 0x218c60687e09467 0x12c0614c819096 0x321601084c49907) (w 0x262a5decbbd0cc5 0xfd42ee498b850a 0x1a14340846d0406 0x29c22eec8fd0e7e)) (q (w 0x252c3dd4c879296 0x77c1194c8992e2 0xfde1fb8b189917 0x220cfc19f002d) (w 0x8b431a4c8d80fe 0x32462b28638991f 0x185a380c7010df1 0x15943e34c938822))) (q (q (w 0x325608880348f8f 0x82c3194c978432 0x48607281209933 0x22641c1071905) (w 0x2041404c9b849e 0x23762af88dc993b 0x73264fc55d0a6d 0xf12650c007077e)) (q (w 0x2caa651c3ff06a2 0x1492595c643021e 0x72a652c1570a96 0x1b9a653c5130422) (w 0x329c2c746e18dc2 0x84c0e54ca78b16 0x11da0e5c5910b16 0x12cc0134ca9894a)))) (q (q (q (w 0x85c0bb4cab895e 0x29060888a40995b 0x185a657c0450109 0x305c29b4cb19186) (w 0x163260bc27d0a72 0x13845004cb38b5e 0x1eea65bc68f196b 0x1a844924cb99802)) (q (w 0x32f6186888c9977 0x112a625c4591895 0xa0265fc3ed07de 0x2e7a660c68f0ee6) (w 0xa9455a4b9f852a 0x33160f681509987 0x8fc14b8bcf1139 0x331e0748446979f))) (q (q (w 0x129625484a5004d 0x26ba664c5a90b1d 0x2ec01349af854a 0x332e16882d30382) (w 0x33363fc854910dd 0xb42667c065088d 0x9c08482f7037a 0x7640ea4cd1818a)) (q (w 0x30be34f8c2e83ab 0x284a669c6931859 0xebc45f4cd585ee 0x33662ff868e99af) (w 0xe920e2c1c50069 0x135401a4cdb802e 0x337648688f889ab 0x278e2e989e31319))))) (q (q (q (q (w 0x4bc06d83d917fd 0x25d44548bf304b2 0x243435f826304ca 0x1f243e8871d0e4e) (w 0xa1411e86830f96 0x158450440db85da 0xa8414787d497ff 0x3386153865c99bf)) (q (w 0xbdc51d4ce38ace 0xaa415380169477 0x339e3e5868499cb 0xc3428e850301b5) (w 0x57c380814a81b7 0x95c5f981830e03 0x60e17681f90676 0x111c22280eb176d))) (q (q (w 0x27042638860976f 0x33ae0b6827c99d3 0x1c025e8c5d717a1 0x7f609481fd03a2) (w 0x1c062f3822f0c65 0x17f62fe85ff0069 0x14ea676ccab088d 0x249c0484cef8abe)) (q (w 0x246151800d0ca6 0x1cda151c90d144d 0x249e16f8b0d19ba 0x18dc31781eb0465) (w 0x45e08b8b0883d7 0x18d2584c409192d 0x29dc1e44b0d8416 0x13342144a7786ae)))) (q (q (q (w 0x325e1c1853c8853 0xd266ec77109e5 0x33ce18e8cf1863e 0x33d6152801b0141) (w 0x304267bc2ed0679 0x325c00443298652 0x32742fe8a691823 0x11ec3ab43298652)) (q (w 0x157c1bc889a8bfb 0x33ee0b4827e99f3 0x25840354cfd925e 0x5a41404cff8892) (w 0x1eec39782b89a03 0x17fc4ff4d0385ca 0x341665b85ff89c2 0x93401a81751939))) (q (q (w 0xca42278170993b 0x3042194c1750502 0x5d419486430496 0x27fc27184e1193a) (w 0x1384682868d0d16 0x2b3656687f88653 0x732600cc011551 0x92416c8a4103c6)) (q (w 0x155c6194c118216 0x341610a81769867 0x2ada677c37f19dd 0x46c0074d07853e) (w 0x27f423b400f8232 0xfac27e49fd9776 0x10146244d0987ca 0x229a686c4511a17)))))) (q (q (q (q (q (w 0x111a189c313062a 0x136c01a43158952 0xf4e1e9849a9a1f 0x2182688c8cb0cf9) (w 0x1a9c33a4d13891e 0x345e28786449a2b 0x21ba68cc24f0c89 0x21ba68dc8710a02)) (q (w 0x21ba4f1c87113c6 0x1a0c68ec8710ba6 0x19343d288fd1a3f 0x348643c8875052e) (w 0x2122691ca910c99 0x3940364d139a26 0x1912692c0a5014e 0x251a09dc53d0276))) (q (q (w 0x2d744164947847e 0x30e06f80c29a4f 0x296206fcb5d1045 0x25bc08880230006) (w 0x163252cc00706da 0x20aa694c2190422 0x2ac2695cb5d1a46 0x21c44078c0f1366)) (q (w 0x21e4696c7f910de 0x33a2698c5671a5f 0x21e434287cb1242 0xbfc29f88751092) (w 0x34ce66f864c99d3 0x44401a832319d1 0xc8c18e81711a62 0xe540888b09006a)))) (q (q (q (w 0x14fc4b7836b0f1a 0x296426b800705fe 0x27f4061844682e3 0x5c601781710006) (w 0x5c452cc5131a51 0x33a652d887682e3 0x9bc698c6a50cb5 0x4440b880349a6b)) (q (w 0x93c68b417189ae 0x348269cc1711a6f 0xc8c17f8d390a7e 0x5c426b8111006a) (w 0x1f2448688a89a43 0x296c43c8d398d0a 0x14fc697856310ee 0xbfc6908d171a77))) (q (q (w 0xb0433e824f063a 0x44401a832313fa 0xd452c817109ae 0xdaa0b8c4d70222) (w 0x18d252cc3950696 0x27044304d2187ca 0xe741f2836e9a7b 0xdbc00287aa9a7f)) (q (w 0x270443547ab86d6 0x11544304d4190a6 0x351652d86649a87 0x246a3c34f0c89) (w 0x114402582731a93 0xcb44b7847714b2 0x11c0614d4b89b2 0x352e0b88d4a8187))))) (q (q (q (q (w 0x2e626a6cb5d103d 0x1a145ccc7cb1242 0xa1440b4d4f90f2 0xb2c6a44d51852e) (w 0x5c423b8d498182 0x22f26a5cd4b12de 0x30400448bd82ae 0x2f4a6aac4771aa7)) (q (w 0x30c2234bd38aba 0x352c4fe81091aaf 0xe741f284269ab3 0x35765b684509ab7) (w 0x196a6afc39506c6 0xa244074d61854e 0x359602280089ac7 0x1146014d6788a2))) (q (q (w 0x35244fe4d698012 0xae26a4cd5902e2 0x1fda6acc23f05ba 0x218c432880d117a) (w 0x17244144d6b90ce 0x2d3c4004d6d904a 0x340a400c82b1122 0x2ac44014b4f847e)) (q (w 0x340e44388191102 0x35be223804508a1 0x3102097c12f0305 0x329a0c1c0350802) (w 0x329a6b8c219151a 0x29e42048c43004a 0x25bc0888d71006a 0x241ca8d6e94f3)))) (q (q (q (w 0x8646b888a116ce 0x2d9e0b88d4914f2 0x44401a8d571775 0x2d9c0b88d4914f2) (w 0x247e48f8d0694f3 0x2d9e10c88a10011 0x329e2c782cd08ed 0x341e2b0855b0c11)) (q (w 0x19326abcb09194d 0x32bc2284d6f851e 0xe5466784471ae7 0xc745b38ca716d2) (w 0x29e46a481710432 0x355a5b3cd4b0222 0x35240b88b2d16d2 0x44453c8b670306))) (q (q (w 0x198c43b41719a96 0x347c43c4a79921a 0x2cb633187b711fa 0xbfc5964b6799d2) (w 0x296c3518634994f 0xbfc263853d165a 0x82c10a821908f2 0x198c5858878999f)) (q (w 0x333e66788769a3f 0x329e43b8ce9194d 0x27925b3cb6710ed 0x1c00284dd1402) (w 0x1914139832c9a93 0x310c6a4845104e7 0x5c41f58a5912ba 0x35263c48644865b))))))))) (q (q (q (q (q (q (q (q (w 0x346a53ccce914f1 0x226a5c4ff0a7a 0x8645864d5780a2 0x356c19886a3161b) (w 0x129c24e811109ae 0x35d626c8171065a 0x347e6748d1f10ed 0x129c23c82ff1aea)) (q (w 0x35d626c8171065a 0x13642b08c3f04e5 0xfac5a38d7508a2 0x1c129427382e2) (w 0x30fc1b48645000a 0x35e62b380de9aef 0x11441398d351aee 0x129c24e83eb168e))) (q (q (w 0x35d40b884d9065a 0x135c6b8803484e7 0x9cc0b8811108e2 0xcb648b882284e7) (w 0x14f269ac72f056d 0x86429e4d758b7e 0x44426b892d006a 0x128e25180269aef)) (q (w 0x22c26bdcb5d105d 0x34d448b42918522 0xaf40f948b185ca 0x25740b842bd8592) (w 0x35f66a982d69a6b 0x247648e831f15f1 0x35fe32185131aad 0x24726c0c24f029d)))) (q (q (q (w 0x127413986a3161a 0xe7426c8d35094e 0xe760b883eb06d2 0x360e0198d5b1619) (w 0xbfc48e8bcb1a3d 0x361628589ec9a3f 0x129c1ce8d1f0ad5 0x9cc69a84d908f2)) (q (w 0x15941b4439d82e2 0x361e2388a8c9a3f 0x2d9c252891d0432 0x157c253847905fe) (w 0xe7468f827306d2 0x5c469a84d907d6 0xc8c19288d4873b 0x135c6678034923b))) (q (q (w 0x17944504b678222 0xd3c0888b671a52 0xd2c69f891d02e2 0x34ba2f2c273073a) (w 0xcca667c2ff063a 0x247429f8ccf13ea 0x155c1ce834f0222 0x5c41f5836f0aca)) (q (w 0x7042c84ccf84e6 0x17944678ccf1a6b 0xd3c1a6827302e2 0x360c19945e5873a) (w 0x13641a789f50d46 0x9cc1ce849d0222 0x17960b885e5094e 0x2d9c46ac32311a9))))) (q (q (q (q (w 0x5c469f834f0696 0x2d9e139839d0222 0xbdc25086a70ced 0x9cc5b384d9119e) (w 0x287a5b3c1710bca 0xd3c69488a10222 0xd8c6bb8568943f 0xd3c1a585e516ce)) (q (w 0x2f821cec39d143e 0x7ca2f2c31d0492 0xda25b3c2110416 0x24746534be18ac2) (w 0xdb41b484a70ab6 0xe745f0827308f2 0x341a653c17107d6 0x11c42c782190812))) (q (q (w 0xda425281c1123a 0xfac1ce827306da 0x34ba48ecca702e2 0x9c05d80ef0bca) (w 0x360432245e585fe 0x27d417b833316ce 0x29e43bc8d02994f 0x329c43c8ce9165a)) (q (w 0x179423c82ff13ea 0x156c29f800711aa 0xfac1b785610ace 0x4441a7839d02e2) (w 0x1796139891d143e 0x85429e82ff1a75 0x235457c89f50432 0xe740b885e5094e)))) (q (q (q (w 0x287c088834f0696 0x22120b8c273123a 0x21ea139c87d0ba6 0x9ce13985c90b86) (w 0x20b44358b3b0fd1 0x208c180880e873b 0x23563c482808bcb 0x257248ec49d12b9)) (q (w 0xc1c4134a1f894e 0x329e183882c965b 0x208a667c3071045 0x340e6a7880f062e) (w 0x1e9447e8d1d0d01 0x34be47e8a669a0f 0x115c4284d3b8f4a 0x34fe52b88690fce))) (q (q (w 0x23f46c1cccf0d09 0xe1c2284d898f4a 0x320c06f855909ae 0xda41b580231952) (w 0x320c2284d8b96d2 0xdb44b784770046 0x19326c7c95d1b1b 0x364e1418d919a0e)) (q (w 0x135c26d86011641 0x364e6c988749643 0x34aa590c8791642 0x159459088791a76) (w 0x5c429f8d8b0aae 0x333c6a74b2189b2 0x131c5904d2b852e 0x191429582809643)))))) (q (q (q (q (q (w 0x30e08580c28a57 0xd218bc3171015 0x19c0044d8b8376 0x8c1b684471b2b) (w 0x366602480089b2f 0x2da42b785e11361 0x366e06184769363 0x114432280811169)) (q (w 0x36766ca8026916b 0x362e2c681c51b16 0x22d26cfc4cb01bd 0x26c41ca8da18f12) (w 0x8b410d4da39642 0x365c01a817b004e 0xf046c585130b12 0x36341b384471b36))) (q (q (w 0x155c6d1839502e2 0x2c8451f8b211362 0x26c426c8d9e9363 0x2c866cd84469363) (w 0x347c2b283df06d6 0x6fc2c849b19362 0x7142c64d8b8a26 0x1fc0284d8d8a26)) (q (w 0x247468f80de9b2f 0x26c626c89b107d6 0x340a6cfc30d100d 0x14ac43c88751522) (w 0x11dc5938c8313e2 0x25741b6896f0046 0x111a295c56b0a7e 0x37a4f8c9fd0186)))) (q (q (q (w 0x136429589f1123a 0x21d2295c9b102e2 0x13c5354c839a7a 0x25bc011855f08ee) (w 0x208a027c36d06d6 0x27c40274da385ca 0x9cc53c8aa4809f 0xfac43c83690abe)) (q (w 0x14ac26c804f08f2 0x358c681404f9362 0x72a295c87910ea 0x942c88b27038a) (w 0x29244ae836d12de 0x285c5d241c58a16 0x292460a84df0d16 0x15ac1ca80df0a16))) (q (q (w 0x13c4d881710ae2 0x17dc08580348397 0x2da41b4858b1952 0x157c524850b038a) (w 0x15ae0178608838b 0x9624b7c14d0285 0x96a50bc80f0512 0x337c69987a70e36)) (q (w 0x246c68a7d028a 0x35ca552c8b51356 0xd40048aa50496 0x144c6b34aa580a6) (w 0x1a40338aa4974b 0x21e2033cba5004e 0x194552ccdf1582 0x16fc10b896f0012))))) (q (q (q (q (w 0x2e9445a81bb0b1a 0x2640a681a2916b 0x1242288d6700d6 0x6ec2c68217116a) (w 0x2e9403380210456 0x2a92033c4d7006a 0x16fc321805100ee 0x2a342c880091abe)) (q (w 0x11c423981bb1b16 0x14fc0338447094a 0xe546c783670742 0x2042033c4d7006a) (w 0x20a20a6c82514ca 0x5342e4881514ca 0x136403388748377 0x13c0e581c50ad2))) (q (q (w 0x203a027c4db1362 0x1642033c8231156 0x19120e2c58b0426 0x13a0e5c0090092) (w 0x29bc411404f898e 0x19d426c86a6872b 0x131c0278a1f1362 0x15a62898d64809f)) (q (w 0x205a387c70f0c99 0x89c3fc48b5848a 0x202a4d8c61912df 0x2acc3f94a1f8602) (w 0x75c30b4a6f8fb6 0xf0460441d78c36 0x2ace0348446954b 0x20920ddc1bb0d01)))) (q (q (q (w 0x2bf44174ba5860e 0x3026025800895fb 0x1862681cb811051 0x10141c34d5f8b2e) (w 0x2cb42e98ba4870f 0x2641404b2d8d0a 0x55c5014d7384f2 0x321e64389169407)) (q (w 0x241a6c6c7910c31 0x1a5434784df09ba 0xda41f58b20920f 0x2a944ec4b2196d2) (w 0x29646c749d9838a 0x363e5c0882294b3 0x13c2b38da590f2 0x2da46cd4da789b2))) (q (q (w 0x1d4c48e8da71b53 0x15846d44da794b2 0x29643a9891d1b4e 0x5d413c491d809e) (w 0x13646bc804e9b4f 0x13e52c8b21123a 0x24762c581c50c11 0xd252cc29f1581)) (q (w 0x347452c4b21838a 0x296643c88750ff2 0x36326bccbcb0069 0x344c2e0822714f2) (w 0x21dc43987f910e2 0x27b253ccce910de 0xc344074d8d94d2 0x203c1868d2c9b53))))))) (q (q (q (q (q (q (w 0x36ae0e482d89a5b 0x204251ac2ed1469 0x32f440a4dad861a 0x36be11e880e997b) (w 0x21e26d8c1930435 0x102429e4db39a5a 0x170c5144db5880a 0x3046c64a299342)) (q (w 0x21da6c6c04f13fa 0xc642eb88610d92 0x1e9c560890d101e 0x191218cc64b1522) (w 0x1b2600485d784a2 0x36de6c6804f0a16 0x72401a80bf05b1 0x29245e58db7049e))) (q (q (w 0x292602781711b1a 0x35526c6c30d1025 0x36e60278db795be 0x2b026ddc13d0c89) (w 0x9cc3404dbd9aa2 0x370647e88791b7f 0x70c57c4dc38f6e 0x351416d8dc585a2)) (q (w 0x370e12788771b86 0x2c9c6e184c71a29 0x29246dc84d915be 0x193268ac04f02e2) (w 0x14fc52c4dc3852e 0xbf2524c4d91492 0x13c56f84770176 0x34545248d1f004a)))) (q (q (q (w 0x36e412781711b8a 0x347e0278adf164e 0x2be46e3c1630435 0x2ee416386210c5a) (w 0x29242b2836b0cfa 0x2b7c23b8b271a3e 0x34546dc804f02e2 0x18861278daa86d7)) (q (w 0x292623b82c70b21 0x60a68ac8c705a5 0x9c07580091b2e 0x231416c81c1038e) (w 0x60e52484750c42 0x347e23a88c505a5 0x27ce321847513e5 0x11d43104d979aaa))) (q (q (w 0x13c68f86218f1a 0x18846aa836b02e2 0x1e360b8804f06d6 0x365c52483df0305) (w 0x13c0b886210f1a 0xb3c2c8418386d6 0x18844f986c8859f 0x18846aa8171009e)) (q (w 0x37121b5c171009e 0x2b7c5938d55049e 0x18861b5804f02e2 0x11dc05d8a4b17c1) (w 0x13c0c1862115be 0x351443b46c986d6 0x9cc34087c9121a 0x345c364878d90f2))))) (q (q (q (q (w 0x11dc16282db1b6e 0x13c310836b15be 0x27ce34a88ec8d93 0x1fe2524ca4b06d1) (w 0x21bc5f0c80f1376 0x16fc6a287bd0ef6 0x7a46b9821b10ee 0xd9c2238027184a)) (q (w 0xb6c29f8a490ace 0x292c1b64a499a36 0x191409e89f31492 0x345c36484dd006a) (w 0x31040c181711b6e 0xb1c16280bb164e 0x18841b58adf08ee 0xa1419d46c9809e))) (q (q (w 0x218240ac815197a 0x205430d88370832 0x1f343e889e10d7e 0x159c43c82730d02) (w 0xd410d821d0472 0x4f4260827909ae 0x1a7432280091a2e 0x19d434886550d36)) (q (w 0xb1416386c905ee 0x2b7c6208477164e 0x60c02781710a7e 0x60e31082db06d6) (w 0x8e65938aa51641 0xdae2df8dbd10e9 0x64e29f81930436 0x6e41098d21004d)))) (q (q (q (w 0x1b264a488128c43 0x1e946d685d311fa 0x35443268d4f1582 0x18d2409c87910ea) (w 0x64a40ac3fb0812 0x6e416881f30492 0x64e1188815006a 0xd4117836b0c69)) (q (w 0x9c1f284d713ea 0x2ec1a781710326 0x64e29f88790ade 0xdae1b78b131025) (w 0xd946a08d130ccd 0x24340d1801906d6 0x1f2c3e482831242 0x16fc3b986811582))) (q (q (w 0xd46ad822f0c6a 0xb6c662887509ae 0x14fc2b788790326 0xd3c11c800702e2) (w 0x60c1a68477164e 0x159452c4193898e 0x8e429f819306d7 0x64e0c1834d069e)) (q (w 0xb441248c651b69 0x77e01a881503be 0x77c116862103e5 0x5dc6da41df869e) (w 0x14f2116c007006a 0x17b431a82098412 0xf944fa822d0adf 0xd3c1a581df004e)))))) (q (q (q (q (q (w 0x19120efc007029e 0x5c40ef822d858a 0x11dc05d834f0ab2 0x64c0c1834d164e) (w 0x77e0dc8af88327 0x18860dc8db103e5 0x27d443a8d631b21 0x29261a7853f10f2)) (q (w 0x86a52cc4591069 0x77c0f94aa582d2 0x77e003814f004e 0x212443084530631) (w 0x2a446a78871106e 0x27d443a8879098e 0x77e1a781df06ca 0x23f418cc949101d))) (q (q (w 0xc3440b4a918f4a 0x2ec29f81de9627 0x29242ac85570c5a 0x11dc1628d4683bf) (w 0x11dc0c981df069a 0xd341a78239164e 0x268465e41938306 0x2e620efc6850d92)) (q (w 0x21e44fa81df1aa2 0xd3c11c853f0326 0x64e26c8183069a 0x18b633e83651191) (w 0x64c1a7822d0cf9 0x64e0c1834d08ee 0x8b610782130a79 0x21d2464cb2d0d01)))) (q (q (q (w 0x64c29f88791a56 0x117c423419389b2 0x15bc01a4a499062 0xd2c26b84db1ab6) (w 0x174c364456f869e 0x116c3ef46c98d02 0x11da590c8371092 0x14fc69647ab8f56)) (q (w 0x13744f98034965b 0x21e44fa8b2c9733 0xd3c11c85550ac6 0x60c1a68b271732) (w 0x8c5a54b2d8326 0x2cb44f84b4b86de 0x60c1a6834f0472 0x64c2b080051696))) (q (q (w 0x2cb60c1834d165a 0x36040f9820d0411 0x6e42b68645058a 0x188416d878c8413) (w 0x8242ae822b0982 0xd2c1b18365004e 0x28d44384209869e 0x1f24486887710e6)) (q (w 0x1e360ef88788c43 0x2e664fa8b4b8c42 0x64c0b8820915f1 0x2c9c596834f0472) (w 0x60c1a684770176 0x347e2e188728413 0x21c468985c313a9 0x2034247880a93ab))))) (q (q (q (q (w 0x21cc4ea88769a43 0x8e41048ce910f2 0x60c1a68b2d069e 0xd2104c4d9098e) (w 0xc5453549d58996 0x181a18ac4771b36 0x1418a4a6b8812 0xbc3d54315869a)) (q (w 0x21e43108dbe8f57 0x2c6c1a687ab0ab6 0xd3c11c8193062a 0x8245968183069a) (w 0xb1460c419389b2 0x19f423b8b270c8a 0xd341a781930413 0xb620c1c183000a))) (q (q (w 0x2eb20c9c24f037a 0x12940c9c193118a 0x13c1f5836d08e6 0x2c6a18ac18302e2) (w 0xd3c0c18471038a 0x1a8c2b747ab862a 0x1eac29f84d91026 0x92424e84a7062a)) (q (w 0x60c23984a5175a 0x2534407456f82e2 0x33a426c887910ee 0x5c45d682490ade) (w 0x12943d5847308f2 0x1fa22b7c183094e 0x2434196886b0c06 0x20fc43a864b0f4e)))) (q (q (q (w 0x14fc295845100f6 0xd8c1a5847909b2 0x60c24e84a7062a 0x364c054452b8ade) (w 0xb4c2288249010a 0xe842ab856501be 0x136426d836f10f2 0x1423981710a7e)) (q (w 0x3b43d583150696 0x131c26280ef01d2 0x3b60c183eb0a56 0x23f44e08b030d01) (w 0x198c3de87b71242 0x33a443a887710f2 0x131c07684d91092 0x1eac0c184790a7e))) (q (q (w 0x17c464740ed8a56 0x137c3498d5b006a 0x3b425088cf09ba 0xbdc47044c58306) (w 0xdbc2ab836a89bb 0x60c29583eb0a7e 0x1e921b5c7ab098a 0x13164248c831b82)) (q (w 0xe5434085bf1645 0x34f43d288fd10f2 0x14fc43a84c51092 0x1284295834f0696) (w 0xc5458d84dd06d6 0x60c23980ed119e 0x3b63d584d902e2 0x71406f89f51b65)))))))) (q (q (q (q (q (q (q (w 0x127448384db15f2 0x158c2aa8c3f06de 0xfac0b8853f0ac2 0xc56076818308e2) (w 0x2d2a027c193009d 0x714352865b04d6 0x30fc58d84510c8a 0xc5423883eb168e)) (q (w 0x129c07684d9098e 0xd8c02741938306 0x11cc0b884a50326 0xfac1b7404f8306) (w 0x29e20c9c04f0306 0x1374467436b8a7e 0xd448e80df06d6 0x64c2b3855b1886))) (q (q (w 0x136426b84db009e 0xfac0b88315098e 0x3b40c1847308e2 0x3b60f18590809f) (w 0x202a0b8c55b06dd 0x20c20c1c7f302ae 0x2bf20c9c8470832 0x115452c4315860e)) (q (w 0x94642436b9492 0x13165d684a4872b 0x128a26fc49d0889 0x944623449f893e) (w 0x8f43948bc88947 0x20d2295c1571562 0x31022b7c831091e 0x15bc4204603878e)))) (q (q (q (w 0x1ca658988908adf 0x36b23d5c2730d05 0x1a143408cbd0b92 0x22462e489509027) (w 0xada470c4a31935 0x185a483c2e5047e 0x24764428865155e 0x302a4a6c69f0cf5)) (q (w 0x301c27944998932 0x1e6e288879a92a3 0x22524cb5d1041 0x13c26f4a5980ca) (w 0x1266187849894f3 0x2a0a557cc0709e1 0xd2541c513049e 0xb64558c4db038e))) (q (q (w 0x2c4e060825109ae 0x1e62596c9171039 0x112a3ccc5110786 0x92c6304c1996d2) (w 0x318611f8820988f 0x320e16e82970675 0x70469a864305ad 0x11c42398c8585ee)) (q (w 0x117c3254c8f919e 0x26a64d485d69937 0x2a3651e85e71519 0x27ec07089fd0895) (w 0x25b462b86750b66 0x6e41684cbd894e 0x34f611f87129a57 0x18d26a0c21105a5))))) (q (q (q (q (w 0x93c16b4d47840e 0x35560e384a29a9f 0x2c6631a8b190b1d 0x19d26adc03f00c1) (w 0x245c3f449fb93f6 0xa5c5604d818fae 0x50e0e481429b27 0x232a144c2891309)) (q (w 0xc3c5404d97877a 0x83c09c817e9b37 0x12ac46586769b57 0x36ce17186ae9b63) (w 0x19e26dbcb1f13f9 0x16bc2568db9919a 0x265e4cb8c0e9b7b 0x4726e0c8fd1441))) (q (q (w 0x1dc004411d81ee 0x3726689832c9b8b 0x15be420856f1659 0x8e628883c30471) (w 0x2cb63fc8a03101d 0x13126e5c3270d1d 0x43405344c588e6 0x140453641038206)) (q (w 0xc4017860494db 0x373e290886e9b9b 0xcf40fb80f50de9 0x362c00446f58676) (w 0x190635f86409ba3 0x207a6e9cd1d10f1 0x140424317862e 0x303e6678c0e9bab)))) (q (q (q (w 0x21e2658ccb10cc5 0xfbc2de4dd78b92 0x1fa46538aee9bb3 0x20b4429889310d6) (w 0x15ae018856a9bb7 0x5fa6ebcdd710e5 0x2aac59e417f842a 0x1f7c1838aee9bbb)) (q (w 0x208c43c884910c2 0x377e16e88ea95df 0x1fe26f0c0811805 0x24ec6064de38a96) (w 0x379e5ed87ea9bcb 0x19726f4c23f17b5 0x1ad46734deb8556 0x37b614a805d0d6b))) (q (q (w 0x1f826f7c71519cd 0x209442588631bd2 0x37ce1838dec9be3 0x37d616f823f1bd9) (w 0x31841728df310d9 0x37de15586589be7 0x1faa6fac3071be9 0x224c417886d1bd2)) (q (w 0x1edc47e88c89bd3 0x37e66f4848f065a 0x37e44108df30fb9 0x20f42a287f09be7) (w 0x152c2a187fe9bf3 0x37a442a47ff9bf2 0xc1c08d89969bd3 0x211c3ed884d05ca)))))) (q (q (q (q (q (w 0x37a46f88df3103e 0x37e634886569be3 0x7a431c83fd084d 0x12b446785b30cee) (w 0xc1c4cb4dfb8956 0x25c456c8d589bfb 0x1a7432b4ad9860e 0x20d459e87d89bff)) (q (w 0x31361878c4c9c03 0x148a701c5cb114d 0x148a702c5cd03f2 0x13ba0acc5cd02b2) (w 0x5643554e07822a 0x56635786c7114e 0x306a61bc1f1186d 0xcc6504c1b869a))) (q (q (w 0x382625384449943 0x29ea18ac2b50629 0x5d457b4a7b8a26 0x267e287899e9c17) (w 0x2a325dbc1f1176d 0x12a45594a8d8042 0x262e11e898a8953 0x23a635c23f18d5)) (q (w 0x33d4051408f88ae 0x33d62868d768147 0x242608c02f1821 0x143c09d40918aa6) (w 0x14ae149852a8277 0x37ea6bbc24d1bc1 0x33440634de18942 0x22c611f88b099a3)))) (q (q (q (w 0x328a0efc67f03bd 0x8442c98d2907c6 0x138c496853d006a 0x13642858c1509c2) (w 0x30dc5db4c158be6 0x35fe2888d7e976f 0x33d245ec5451179 0x16c46424cf58706)) (q (w 0x30460888c10990b 0x242065c4e70195 0xc6bb409188ca 0x2dfe34e8b7e9aef) (w 0x37b2668c00319a1 0x17c21e4ded85da 0x291e2128a4680bf 0x30ea6fdc3e90855))) (q (q (w 0x1d843fc4c3b8ace 0x10e412c476185ba 0x383e49d86629c1b 0x18c2708c7c914e1) (w 0x1f7a502c637140a 0x10944ab4e138db6 0x37da4abc6a10ac2 0x36c5e44df78ac6)) (q (w 0x33ee1528cfa81b7 0x37ba70ac11b1629 0x2a0a6f7c23d061a 0x1a1434082ff0b7e) (w 0x9ec63c82809c2f 0x31ec0284c798492 0x38661288a41175a 0x12ac25688cb1721))))) (q (q (q (q (w 0x37625c8c69b185a 0xf0c2c94395872a 0x38762b38dea9c37 0x1ff26d8cdb10ce9) (w 0x387e4fb86170b82 0x388630c873b0681 0x202c0c1823d1791 0x366a0c1c7f30526)) (q (w 0xcfc17482eb0622 0x46c27986150682 0x36c6f74615852a 0x186a06dc23d050a) (w 0x92413c4d9b9846 0x38966f08c2c9c47 0xcfa6cdc4191b35 0x732713c3090442))) (q (q (w 0x1dd427a4e29975a 0x2fd62a18bf48eeb 0x2762715c2271451 0x376438249d98786) (w 0xb6c4eb47058b7a 0x38be3d588789c5b 0x21e43fc85451a59 0x20da718c86f10e6)) (q (w 0x21bc4308877140e 0xc846234a0790e6 0x38ce4f089a2988f 0x27d426b8c4908a1) (w 0x323c11c4e3580f6 0x16bc3368bb2991f 0x94400483c3191e 0x24b413e4c8f849e)))) (q (q (q (w 0x20418f84d71c6f 0x298428980090c02 0x38e612489f5054e 0x310271dcc8f0c89) (w 0x38f633888cb077a 0x38ec6decdbd1b61 0x135c55882d69c77 0x190c45b80c11c7a)) (q (w 0x33ca45bce3b1b7a 0xaa455a8ab189ae 0x22dc43b4e3b8492 0xdbe1f6836e916f) (w 0x316c3db88fd1025 0x1c1271ec87918b7 0x34a4251870583e2 0x135c26d8035038e))) (q (q (w 0xbf271fcb130182 0x316c6f34e4183e2 0x3904168823b0492 0x2ec0e385930432) (w 0x16541ca84771636 0x198443083c313b2 0x39064eb881298b7 0x38f2721c5670cad)) (q (w 0x276462d85951c76 0x54a4ecc8b710c2 0x346400441ed83da 0x22dc3308e3f13b2) (w 0xd416d8d5493b3 0x21e426b84db1c82 0x2458984d719e6 0x123c4ec85110a26))))))) (q (q (q (q (q (q (w 0x22de42488b710c2 0x82433e83b91195 0x1eac5108d8c8413 0x1ba3d5c7ab1b5a) (w 0xc7402882d301d6 0x27660608e3b0102 0x1b544f0857b1239 0x9cc3d587c90f9a)) (q (w 0xaf40ce80a88af7 0x1b409184dd0456 0x82425688cf08e6 0xb2c10d419d8556) (w 0x11dc0d781a10336 0x282c1d6857d0152 0x19b42bd891d00da 0x27840ce8595065e))) (q (q (w 0x1eac3e487cd0daa 0x93c00484db1636 0x14fc5e18d1b0c8a 0xaac32e85671c6a) (w 0xa144c2406d84e6 0x8ae40782ff033b 0x1f2c393847505b2 0x8ac6e342bd8f56)) (q (w 0x2ec09180a90342 0x2eb2115c477145a 0x11cc338866d16ce 0x1c415e822b119e) (w 0x31243e584510e4e 0x135c26d87ab006a 0x130428a81370282 0x672115c64310f2)))) (q (q (q (w 0x1c9c40782bd861a 0x1c41d6c7ab0f96 0x1b41158007150e 0x21e471a8bc30982) (w 0x22dc155865d0ace 0x1b471d8e3080db 0x26cc341406d916e 0x8ae4378871132a)) (q (w 0x1306124831d18fd 0x2fda2bdc2a71636 0x20dc3fc89a10f8a 0x256c430887310e2) (w 0x278a4d0c273130b 0x1974711853f02aa 0x1b7404749b3863a 0x1f2c4f186eb02aa))) (q (q (w 0x1fe43ef8a210a8a 0x21bc430887310e2 0xe9c1a78c74811f 0x2a1c09e82808dbb) (w 0xe941f68c4293c7 0x1b7432a8db11bf6 0x5c4fa89a11366 0x113c43c8b1b09ae)) (q (w 0x15ec58d831d13c6 0x1b445b824913ea 0x346c29f8dce874b 0x148422b86148af7) (w 0x21bc43088730fbe 0x1afc42482731a36 0x1f3c3e8877b0ee2 0xdc443c87ab0f96))))) (q (q (q (q (w 0xe9426d808508a2 0x8aa036c8b700da 0x203c41b830d0a86 0x8ae139886f10e6) (w 0x1b645b89a900d9 0x21e21d2ca071091 0x38ec26b8cf3011e 0x92442483a51876)) (q (w 0x23e45b806d0d4a 0x390a30ac23d1bcd 0x22dc03683a50d4a 0x1b645b808f1c62) (w 0x2204401852b1031 0x154441c408f910e 0x1fee3ff887d0ff6 0x86462c8c490b25))) (q (q (w 0x1ec67d84510422 0x1b426b8b1b15de 0x86470d80088fff 0x92c12683310422) (w 0xcc613e827f0c86 0x1ffc2b68c4f15dd 0x5bc00447ff80da 0x11441988d7706ee)) (q (w 0x2c6c577807b0552 0x1ffc671806d09b6 0x114403d8aee8663 0x1f2c3bd852106e2) (w 0x14fc139886f1b7e 0xcc432e8d1b10f2 0x3492198c2a700da 0x1ec15485219aee)))) (q (q (q (w 0x221e2b6865c8fff 0xaa432e8a0f0ffd 0xb746fe48b780f6 0xcc406f49a18236) (w 0x75437a433180da 0x288c14281190082 0x203c4be898b138e 0x172416e8ad9056e)) (q (w 0x1dec39686bf060e 0x1f243e8871d0e4e 0x26ac4118a710f96 0x169a37ac86f10e6) (w 0x12444ed81d7159e 0x20dc229841915ae 0x1f3c4f08771101e 0x17244118a710f9a))) (q (q (w 0x212443985730a7e 0x198443c886110de 0x106419c8bf49367 0x208c553883708a6) (w 0x1dc43e689e10e4e 0x9cc3d587cb0f9e 0x1c4424886110e6 0x1dec2bd837108a2)) (q (w 0x203c13987cb10de 0x19744d988790f56 0xce603683310556 0x19c08d84191261) (w 0x1f7c22b857b906e 0x33723d5c8730b92 0x46c3e784530832 0x53443e88390fc2)))))) (q (q (q (q (q (w 0x1184498414d8f56 0x20c440f811b14ca 0x213c3ed880b0326 0xce41988879029a) (w 0x202a0a6c86100da 0x1f7a146c7db051a 0x21bc6eb88730af6 0x15cc37a88788673)) (q (w 0x197c43083a50a7e 0xce21d2c6a50556 0x1f24486856f08a6 0xe9442488611026) (w 0x534234806d0662 0x1be40a5414d90f2 0x1f6c59d881e8663 0xb7436d4317862e))) (q (q (w 0xce641088470fba 0x2bba1d2c30d04c9 0x1b40a6856f9c3a 0x53403680de829b) (w 0x536596882280db 0xea41d383e50855 0x202c60687d4874f 0x8f45ed442b9032)) (q (w 0x46c4ba87e88af7 0xc3411e8dec8db7 0x211c435880d0fba 0x114c23087da8deb) (w 0x20c422b87d88df3 0xbb447546f98df2 0x13ba3d5c7db10a6 0x17404a46db8db6)))) (q (q (q (w 0x1b6a04ac7e90236 0xc343d58095091e 0x1f2c37587590856 0x1f3c3b887c9121a) (w 0x1b246d68684812b 0x1b6e6f289748857 0x24c643b848f0fbe 0x26ce15385630cb9)) (q (w 0x24c443049db80da 0x281e34d8e249263 0x15ee407857b0fbd 0x21da507c24f1661) (w 0x281c511c6f50af6 0x281e42485631bd6 0x1c6c3a88e0d0ccd 0xc341428aff121a))) (q (q (w 0x1b2516c23d05da 0x10aa4edc9db140e 0x185440d4a0791fa 0x276e4ed88788c2b) (w 0x27be004808513dd 0x199c24787ab1a41 0x1a1416d87c9121a 0xd417f821105ae)) (q (w 0x27bc58982510182 0x1bd443b84d709b6 0x38e450789250d36 0x1b42b189db1bd6) (w 0x1b2422b8094950f 0x25642988810fd2 0x202c364830d0f55 0x2c04a857b1096))))) (q (q (q (q (w 0x19141178137034e 0x27bc127803502c6 0xa0c37a84d709b6 0x338c32e89a90d36) (w 0x158c4ed8deb124a 0x224a005ca8700da 0x2494671869b0c2a 0x215443685631bd6)) (q (w 0x2e03689db0016 0x1f2204ac69b1b79 0x18564a4813797de 0x276e24787ab901e) (w 0x2a1e4068c510fed 0x202a553c07708a1 0x2a1c4ed87f318a2 0x2540058e3b10ee))) (q (q (w 0x276400449db80da 0x136c26b8249006a 0x1b6e24786da93b3 0x9245308a0f13b1) (w 0x212404a8a2313b3 0x23a04ac06d13b6 0x220440188410a96 0x123c09b842a811f)) (q (w 0x2e4404a8e3b011e 0x28b209bc00b00da 0x218c40688650a02 0x25471d808f026e) (w 0x23e005806d1722 0x202c418854b0a55 0x23c425884d0fe6 0x23e04a800b1c76)))) (q (q (q (w 0x1b45c889311091 0x278a047c879011e 0x26a41bd8cf3089e 0x27d467289d90dba) (w 0x1b42b0865d0492 0x38b4251408f811e 0xd417f81c70d0a 0x179c5f540959626)) (q (w 0x4de28883c31636 0x34843428be70fe5 0x21dc5438095091e 0x2443c8b1305fe) (w 0x283c26b84db026e 0x1b4047800b1722 0x2566a082d68017 0x212409bc48f12e9))) (q (q (w 0x21e421587c9121a 0x2e44005887710c2 0x1f8a005c08f00da 0x28844268865181a) (w 0x1edc3ac88fd1902 0xa543ed408f8f7a 0x6c3ff8df31be2 0xa02251c00b1a4e)) (q (w 0x2a3401a452b8c86 0x1a6c62b88cf08e2 0x6c3ff8aee88e3 0x1b6c3eb454b8016) (w 0x22dc5248d4d16ba 0x11c44d98d270a96 0x2c26d84d700da 0x1a6c54f8aee8a97)))))))))) (q (q (q (q (q (q (w 0x37a22f3c00b00da 0x128c6e488b7011e 0x152c2f389b31a4e 0x1b2047c00b00da) (w 0x11c626d84d708e2 0x1afc196848f062d 0x299c3e487d1121a 0xc5e6f48ddb0dea)) (q (w 0x299a251c5631bd5 0x2d743f7880717ce 0xc5c2518d271af6 0x1c1aa89e4862f) (w 0x38423b83c7000a 0x19e433a8a110b66 0x37842b180de86ab 0x1a6c238892506aa))) (q (q (w 0x135c036808f062e 0x280c3fb400b8016 0x6aa036c821101a 0x2ad2047c22f02d2) (w 0x6ae03d82a91c6e 0x2a18bc15314f9 0xa145ec400b89b2 0x8f46344355847a)) (q (w 0x152e34e8dbc88e3 0x2f0c2f3c56d0cad 0x1bd610586368db7 0x158c3f1c6a10cad) (w 0x200e6f1886e8fff 0x86a163c2c708ed 0x200c41b4881835e 0x946128893e9007)))) (q (q (q (w 0xb1e24f83c7058d 0x268a1e3c8e10129 0x14042be449f8a8a 0x2fa437a83328a03) (w 0xd4e1a980088deb 0x163a45bc4710fbd 0x131c00548e1947a 0x24c615384c08017)) (q (w 0x101c29c493f806a 0x1dcc29a49a98a6e 0x347c43c47738a72 0x2c0c43649b390e2) (w 0x14d410b860693b3 0x85429e49db8a72 0x181e10c860693c7 0x1dcc49688e50a6d))) (q (q (w 0x201655b880493cb 0x292a511c1bd05ad 0x16b42c64a498046 0x27d46324a4b8382) (w 0x102429a855d0c8a 0x2c0198db5080a 0x2a1e27b865694fb 0x2a3610782130a6d)) (q (w 0x1e363db88fd0f19 0x2c9a55ac4f90cad 0x33a41a8887703fe 0x2b3e71482d883ff) (w 0x24340ff8ad7918e 0x44443c81df0f92 0x29f401a80bf1822 0x27941288b4283ff))))) (q (q (q (q (w 0x276c0ff802f151a 0x38620ffca7d0016 0x2d0a4edc10f0222 0x136c3b989e51626) (w 0x7fe53e800b03fe 0x1992581cb430ee5 0x2c4e43b878d8f1a 0xf1a4f1c60713c5)) (q (w 0x164c23a83c30e0a 0x1c165e585f7038e 0x2c53e8b9913aa 0xb6c124878c93ab) (w 0xd5c23a82d505b2 0x8b44f182510012 0x27b23c6c00b14fa 0x29f401a878d0706))) (q (q (w 0x30445a5478d8016 0x16dc02788770f1a 0x1e6a3c6c1ff19d2 0xe542c5804f0a5a) (w 0x276c00483c3164e 0x1e343828035017e 0x2c53e81ff13aa 0x11da0ffc00b1a6e)) (q (w 0xfb40b843958772 0x11d4104835702e3 0x82600585d708e6 0xb5446783951195) (w 0x33d4116820909ba 0x2c0c00480351686 0x29f426d800b0bae 0x14d20ffcd1903fe)))) (q (q (q (w 0x2c0a104c4050812 0xe562aa8209000a 0x2401a8a8d04a1 0x155410489e5072a) (w 0xe5600581ff09b6 0x8241ca88e71a1d 0x7fe00581ff0aaa 0x1a021cac78110e1)) (q (w 0x239c01a43b993ae 0x13760178ad688eb 0x29ac10982510011 0x2410782508a5b) (w 0x14b629680350a76 0x14b449686070a75 0x142c287850d09ae 0x2612296c00b03fe))) (q (q (w 0xaac2ebc8791366 0x14432e80eb00de 0x3041bf844f012a 0x14b42028009006a) (w 0x143c2868643098e 0x14600581ff0a16 0x128446588e31881 0x33a4589452d8d3a)) (q (w 0x7fc28582db0a5a 0x30401a80950016 0x2c0ff864314d2 0x2eb416347058992) (w 0x14b418e8a4904a2 0xd404a80c1006a 0x13243828a690182 0x7fc285850d0c86)))))) (q (q (w 0xccc56742c78016 0x157428585d68a5b 0x175e005855b03fe 0x175a382c7270339) (w 0x7fa028c051058e 0x2562163c00b14d2 0xb1c01a8251040e 0x2ad435084c90dea)) (q (w 0x94600580510aaa 0x114432e809b002d 0x180a04dc37f0dba 0xcc04a8a49149a) (w 0x190c53480c10a5a 0x7fc285850f0a1a 0x9440288b910016 0xa3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224854557343762),(5,136904634491092),(7,3579010648063273607177),(8,213310087823369),(9,5679728347962235014382404159848468),(15,224855228514332),(22,220457316237342),(39,129758010237125),(40,76775977010482539128078494),(47,12544200349672429731869),(51,1720477324451766382),(54,93700015999248380443025504),(71,72846340749794557503545480),(72,4464440851152175808532),(74,846779546229661850),(77,75264192600717190078472360),(81,7379521876186828554388),(94,873801142920011931),(97,12483518613),(101,92367500353595),(106,58488567355924931028741167144065400862),(109,11437553351578987675703),(111,139653010636968),(118,8707921672961711906989),(126,84628054283738580041015304),(128,8264970093125491130504),(129,860288694569083016),(139,84628054382817771708948488),(142,10625756950164750401559),(144,88521290481813),(151,6491133682015429607916822734454823),(154,1400997),(155,208915598680149),(157,130857387475107),(161,71032730672951778725888163),(166,1396218151281426535),(172,3991987215448883082573286043549154338991734802),(176,49187399129987718734583328971937882120),(184,9187546029927652032709),(191,1035932929870848162),(193,93699573259368513571446868),(195,7379454296350136082472),(197,108504929485408270180204580),(201,8265096218101628436561),(206,170428463505430),(207,101716705083529),(212,9187518980837935972488),(213,9187406390847855640729),(219,1342130966160039973),(221,14094393462680987287679),(226,1062978719843958959),(229,124257834385557),(233,1342132618984276011),(234,1441185969377484837),(235,13577312605488242360365),(239,1720507014755827839),(240,1085496718316355754),(245,77380144857964063808143528),(246,12684951717),(252,1441184869865873447),(253,792373507637275007030577659936),(254,459390804176461861),(255,9372067510011179991227),(256,11437481256048577101871),(258,128452426897000134244384806),(260,127558852821199),(271,111225861386504544165683241),(277,72544183289042124225372230),(278,1040455772025512107),(284,1062978719441445059),(307,11437233557518980341782),(313,1080992568865448047),(324,1396182409099534358),(326,954863186761908281),(328,4464575970687882510377),(333,544982288182951961),(337,1878069771338784859),(350,170432825581590),(353,71335294344902343942168755),(359,71335294344902343807885467),(368,6247170344760175767050931683950610),(369,1387141124581466137),(371,114859537981652103437107245),(393,1765453939111059511),(394,139650191056955),(395,72241656452032362389504163),(396,25637077119),(397,38084041293694983679098910),(404,17114652855),(406,208919692550236),(407,131957302050973),(408,1747420847360221218),(412,93095553206536854116761650),(425,124807925743762),(426,563000534983172116),(437,1008922878186299481),(439,130306356609221),(451,126457260597442),(458,227064855650417),(462,96723363737092064904446014),(466,11437553313642615029782),(467,72544109475047531433476232),(470,8855491124149441519638),(476,572025879535517756),(483,66195846807381092649484442),(489,29017651170518961557438492),(493,124523344331401877609070660),(499,140204713124081),(505,210015244394575),(507,123159329726664),(508,1044948926493917320),(510,9445818463007429746864),(519,8781695141208057569449),(521,12987070831177165807689),(525,14315105791298295660616),(532,1080987619654467784),(533,1720503715952509055),(535,1531274456747122707),(568,1387155418501275673),(570,8892375605648972603550),(584,1585320401054638109),(586,208915598680093),(588,940872817863730640681400000556),(589,29017651170518961221894172),(591,13577312605488510984233),(593,136905372278937),(594,121510733455532),(596,120410818715801),(602,139103322218668),(606,1135030266232520916),(608,842274297670394025),(610,8154447286008756527282),(618,140202833723566),(622,70729318639943150436868250),(623,123709756711108),(637,9482639864968206532744),(640,13355938164705535516714),(656,569516497928940572026025984136),(661,1022421581300023446),(662,5152311451789907329214400867582106),(677,9335174026811965923515),(679,13577348635934931419177),(692,1058470720022175893),(693,1144046262788341919),(695,76775977033000538204487849),(698,1148521271623344298),(701,819738703454543957),(707,72241988714110318246510746),(727,139104127639708),(729,139104396091548),(730,169882935853116),(731,138554573168874),(732,71939757254703061325463722),(750,8376949636931952490051028109639710),(751,38085258972482823352860702),(754,12483739711),(755,9445854494003337691304),(766,436899197338927129),(767,17114718439),(768,104465954168979),(771,9372026984762365821119),(778,69827377725495),(783,77380661380308926557708457),(784,210573390119146),(787,77380144853461015077814432),(790,626468994619286449688080244892),(800,176478193598514),(821,37782916796576830268768281),(825,103916332523676),(852,3800475159739217780754),(853,213859441066002),(854,216058464321554),(855,216059135492124),(856,218257487577106),(857,220456510832658),(858,4685752250888230420500),(859,1396148323836420118),(860,34156102471260893316792361),(861,1589837195895308344),(862,3514709),(863,3547457),(864,27717001278),(865,1153060607929000124),(866,3252489),(867,213310356422684),(868,1720503712730832999),(869,217708402933788),(870,126941269622481847776002086),(871,222656205258780),(872,128452353245149422426865732),(873,213860246470686),(874,3416427),(875,217708537167902),(876,233103042428978),(877,9445854494003337691289),(880,2285845),(881,3252501),(885,3449113),(886,3514649),(887,3186971),(888,3219739),(891,158884530847772),(892,954873082366664793),(893,3219749),(894,3252517),(896,72846488553457668425375913),(898,231451358846998),(899,3449129),(900,3547433),(901,3186987),(902,3219755),(903,4464580473188065361940),(905,227055728476210),(906,231453774987314),(909,3416373),(910,3449141),(913,2629943),(915,3449143),(916,1144050657008746559),(917,3383611),(918,3416379),(919,3121467),(920,10920981438528873594905),(921,16107577515),(925,3023169),(926,1950092727538876448),(927,3383643),(929,2761029),(931,3252551),(932,3449161),(933,3481929),(934,3219787),(935,3416411),(936,229254751731762),(937,123709756711060),(938,1387190602873372722),(939,436899747094741017),(940,3449173),(941,210564597612600),(943,8892375605648234561704),(944,756666866717909047),(946,56079925297176),(947,210015244181535),(952,3514721),(953,8560329705973794521246),(954,11843246595068828188704),(955,3023207),(957,3449191),(958,3481959),(960,227057674887275),(961,3481963),(964,13020618931),(965,11363577188362719002649),(967,855787295843999891),(970,3023201),(971,11806353089326538367001),(972,1071985918628880557),(973,1058466322244468931),(974,11806186455591039664169),(975,136904701452472),(976,136901613240344),(977,76171182144862937689981130),(980,66526963793945),(981,100064081977436),(985,76171182144862936817508547),(986,8781713157805590323373),(988,4612231013361833705528),(989,208915598770235),(994,3137905),(995,72845197051658138817970329),(1009,136905372795105),(1010,871582328814331689434264182808),(1021,1080990367829262441),(1023,136905372737705),(1024,9372063014105919062136),(1025,126457260343401),(1026,792358398130862429334059581496),(1033,14094456518576281403519),(1034,1153054011597381808),(1055,1117015866313211993),(1088,8781505959783715618859),(1091,9187559539075186098344),(1096,1720444884228038711),(1098,112161730027669),(1099,136355549855849),(1100,69823841800875090709463190),(1101,8560329690579088072873),(1102,1693419987928932408),(1103,13289054361),(1104,1071986469458452675),(1105,4612172440176251256852),(1106,4612231013362907709496),(1107,215509513912350),(1108,25502392428),(1109,1720444884026351671),(1110,185272944148510),(1111,3383607),(1112,563000535117422634),(1113,2804202360970796040210),(1114,1116992771199557683),(1115,1387192253818568759),(1116,1062978719374139562),(1117,12544200349672429731865),(1118,13208377722364716572713),(1119,2878034374362090684444),(1120,140203773485214),(1121,3121521),(1122,106665178718370),(1123,13020651699),(1124,1720503715952541823),(1125,139101912670395),(1126,1139541013624758459),(1128,15384998937023700680724),(1129,15772475570),(1130,873802793596797078),(1131,93695551328666912121307177),(1132,846779546229530778),(1133,8154316667325106069658),(1134,1040455772226789542),(1135,140201558532283),(1136,8892402629445491703964),(1138,131404995747998),(1140,132507192058014),(1141,1724912746170343449),(1142,1153061708514156719),(1143,3121511),(1144,1387177408666730532),(1145,38387453335714659312222246),(1146,581655),(1147,15503794326),(1148,1711436584387829820),(1149,3088753),(1150,3383679),(1151,3137913),(1152,4686017992406457630776),(1153,3416405),(1154,227807566732857313112457887764),(1155,1414199006632304682),(1156,140204444623079),(1157,36573400640615597048528916),(1158,3416445),(1159,563016480049528888),(1160,207266331197500),(1161,1153061708514517182),(1162,169881123831858),(1163,208915598639163),(1164,25301082174),(1165,572023679035621432),(1166,7464521016093097188125774514569320),(1167,13909390029258481958953),(1168,3449209),(1169,120960574922953),(1170,140754200436937),(1171,37782510941169116273639449),(1172,2629941),(1173,140754200436967),(1174,113262516822174),(1175,2089134),(1176,1121499123834806441),(1177,38387564200849228763406409),(1178,1071984270166999241),(1179,1148521271623344282),(1180,8781695141208057634985),(1181,3121493),(1182,210015244574799),(1183,9187406393047214530718),(1184,1035941177416278213),(1185,71939794188723605458084010),(1186,12987016787981637328928),(1187,1414199006632304666),(1188,25636626487),(1189,3137917),(1190,9335137998564702781628),(1191,1071985919501590726),(1192,115465402853035462605013023),(1193,1085495069049110735),(1194,206716306915383),(1195,9187564045975026213039),(1197,131954818482281),(1198,121510263562434),(1199,596757225156504625426975752354),(1200,14295793821),(1201,113261980008599),(1202,9445872496305608679618),(1203,1040435979809480854),(1204,70126220762173494508462216),(1205,1139543212782493909),(1206,1153060609002741948),(1207,11275214897),(1208,210015244632123),(1209,32342123319906909152313362),(1210,25502392412),(1211,206716306915353),(1212,8523251546600273944726),(1213,169332911333412),(1214,175925820317728),(1215,1585320401054597145),(1216,7139687984253964444973064285044764),(1217,1720444883825385527),(1219,1441182670104338464),(1220,3579019672855117135905),(1221,170428262178838),(1222,13208440772759567261734),(1223,111225344855152483302449200),(1224,111225344864161882050404425),(1225,116559172567189),(1226,13208440772759567261766),(1227,38387342839901100647579680),(1228,1053968769662468258),(1229,1148557009375559868),(1230,1044962120432017571),(1231,1071983718196240547),(1232,38387342839920342033956889),(1233,13577312605488510992425),(1234,1585320401323098137),(1235,89464680084048367610806280),(1236,1044962122311262374),(1237,12483739699),(1238,206716306890777),(1239,824251651280019592),(1240,13577560305117418061928),(1241,139654084771951),(1242,14130485214428430483478),(1243,571987942693027878),(1244,12987016787981905862729),(1245,108202919607636519910039593),(1246,1121523314768552072),(1247,544997683829112905),(1248,1693419987324903509),(1249,9298167939327208292548),(1250,140754603065407),(1251,169328817659940),(1252,12987052825575353450569),(1253,13208377722364784074822),(1254,1121496923267866760),(1255,11806425146921314607145),(1256,4612122918174683791392),(1257,25569517678),(1260,9372026982012914884704),(1262,1711436585461702748),(1263,169328750559252),(1264,3481969),(1266,8560329705973794463902),(1267,7342682445530535313554),(1268,25301082222),(1269,572023680512360536),(1270,15168192699),(1271,7416410861834467475602),(1272,8634067138824910708922),(1273,1148554810351902895),(1274,15168135351),(1275,13577312604388730732585),(1276,1387141674538827812),(1277,9445872508950931808405),(1278,1053963273782206618),(1279,17114448046),(1280,140201558532279),(1281,1396172513293557801),(1282,633898146676441619514552549552),(1283,1860115304400994431),(1284,140204444623080),(1285,15033704604),(1286,75264229462665844508270741),(1287,15772115107),(1288,13758865594),(1289,139103053717676),(1290,1891580569482625053),(1291,11364014071061745647636),(1292,8523251547150365376681),(1293,4612194985665668907049),(1294,8670987641972017627331),(1295,954863182198333499),(1296,210015244607591),(1297,6936818042713255731354),(1298,8560226109437798326425),(1299,1711436585126076507),(1300,4685981960860928376880),(1301,855787295844130979),(1302,572025878730154039),(1303,11437233557518980358191),(1304,572025879736967260),(1305,1008926177526521949),(1306,208915598811243),(1307,7416419872882147139732),(1308,208915598639133),(1309,9335110951675620638893),(1310,132507057873052),(1311,132507192090782),(1312,103366643826847),(1313,132506655137993),(1314,8560329705973190516902),(1315,72846340934452039373889689),(1316,16913113277),(1317,8892402629447102455981),(1319,1441205211233746969),(1320,119855156830301),(1321,123159933067357),(1322,1711491018333855803),(1323,123155503849561),(1324,959373384130699413),(1325,131957099831405),(1326,136347026006057),(1327,1071984270166769859),(1328,15772180658),(1329,9372026984762298859738),(1330,210015244214327),(1331,210019204644991),(1332,15504007314),(1334,13355951675504417628234),(1335,792345704409873569320385806396),(1336,25636626491),(1337,1585320401323032601),(1338,127008828309650),(1339,70730499357674005679603907),(1340,1062977620265361621),(1341,8892402629444485013660),(1343,119857237680274),(1344,34155733437280435375947804),(1345,1071985916682657955),(1346,11806479189566885912624),(1347,136904768757981),(1348,127557242003592),(1349,117111075815572),(1350,1044962122311000235),(1351,8264970094225002774664),(1352,25301532799),(1353,11275280441),(1354,9445872500703588040899),(1355,229254751731771),(1356,2804229396314603143186),(1357,140754200355017),(1358,25390246315180194898550802),(1359,140754199961753),(1360,1153058409979633848),(1361,1022421581367271574),(1362,71938096854073946102120617),(1363,13288808595),(1364,1441214007326761001),(1365,3137857),(1366,8265136760400524181693),(1367,115465402853035462873448479),(1368,120409342566583),(1369,120960574529689),(1371,11806425148020893351977),(1372,1144037465285779614),(1373,76775349875234927596486857),(1374,218259165700130),(1375,12986944727089064550473),(1376,572023680512360504),(1377,1387141124581638164),(1378,1878054926790713394),(1379,1878059874593038386),(1380,693275741697894359235752566806),(1381,572023680109338680),(1382,109962438058089),(1383,70729171052474814881349786),(1384,1153060608600088764),(1385,12544222869869589839897),(1386,12987016787981905764377),(1388,69826370822170),(1389,139102919499924),(1390,1153060607526346949),(1391,15705137349),(1392,1153060608599883932),(1393,14765694997),(1394,210022828949631),(1395,2804103279580172009500),(1396,1387155418232799261),(1397,1441205211032387615),(1398,1445688469493268500),(1399,1144037464883019928),(1400,131957099847791),(1401,1693419986855043128),(1402,4464526445387645911059),(1403,127006949097630),(1404,14698266782),(1405,127007083389081),(1406,1144016572148334655),(1407,27918327870),(1408,102266125508775),(1410,8634085102639039438944),(1411,1085498367583994057),(1412,1958079),(1413,25569517630),(1414,9445818463005819003055),(1415,2804202359321729925138),(1416,4132561623149539852316),(1418,1715924790516842528),(1419,206716306989081),(1420,42540184515162581979670905412962877610),(1421,1794222),(1422,1139539913106489500),(1423,10403119253),(1424,116561655562329),(1425,8781690634857772146863),(1426,1622175),(1428,990912328101986453),(1429,124805241274515),(1431,131407411994782),(1433,15772082339),(1434,129205636882578),(1435,111225344864161332294426697),(1436,1040456322787778709),(1437,1441205211233738777),(1438,1441221706256965657),(1439,15168102547),(1440,12987016787981905887309),(1441,127006948999314),(1442,14647093112288856678418),(1443,128106796474565),(1444,120960574513304),(1446,1441221707330707497),(1447,563009331210444826),(1448,131956831412335),(1449,14295400541),(1450,14294949909),(1451,1878124204546564155),(1452,16711614569),(1453,1252017190694215701),(1454,139653010489403),(1455,1585320401054179349),(1456,111225344864159682557222981),(1457,8670825501388973662362),(1458,4612122918174683783200),(1459,8707723493685574607012),(1460,13624737989),(1461,11806353090426586923033),(1462,106664910143639),(1463,208915598811181),(1464,136905372786872),(1465,1878059875398467634),(1466,139103322153108),(1467,115465993148854618477428783),(1468,1843374),(1469,1049462422531268756),(1470,130304812990620),(1471,9335174029560744943768),(1472,131952670662715),(1473,83419239239165634297397269),(1474,6973432276343333781560),(1475,6369414459848860486064506487029797),(1476,1139543211977179324),(1477,228706539601976),(1478,85772108750997),(1479,1558296054712672282),(1481,1153060609002799260),(1482,126457260581014),(1483,1693419985244192809),(1485,8892389116999288766630),(1486,8560194582591139291289),(1487,169328817414163),(1488,100065961246871),(1489,37782289566742077260627993),(1490,1035930177400258623),(1491,9445746396615687766168),(1492,11806479187917081387033),(1493,36574175502958530512158776),(1494,855786745484386458),(1495,8744603470484557111450),(1496,8892375602350102462600),(1497,990912328102273181),(1498,1531277205727518745),(1499,15906545853),(1500,9445872493556225515707),(1501,120960977592474),(1502,4612172461069388365874),(1503,136902688047273),(1504,314474553079800153585719148592),(1505,140754199847065),(1506,103366643761311),(1507,1085496718316552393),(1508,11437553313642615029798),(1509,1062978720179380399),(1510,210015244656719),(1511,4464621029227030528059),(1512,1751970081485447198),(1513,5050909321196418182810300444950690),(1514,9187564044323074261144),(1515,28186746972),(1516,4612100382582213328916),(1517,563003285439922201),(1518,136904701313193),(1519,1720444884228071486),(1520,108205576227017358930927714),(1521,1441220604396503088),(1522,96718677534442727338729509),(1523,1724948484660322345),(1524,1144045709810909342),(1526,1693419986049638456),(1527,27985420380),(1528,21542969436),(1529,11807303349947962114093),(1530,111225344864159132801376304),(1531,111225344864159682557190185),(1532,136905372786913),(1533,12544348970109601751060),(1534,1711436583985127484),(1535,140204444623049),(1536,1715933584596361257),(1537,69520023853916902279889046),(1538,131954214576300),(1539,210015244001311),(1540,106663500800151),(1541,38386272807148184370774044),(1543,1720477320760615015),(1544,1053945129424142495),(1545,1148557009375576254),(1546,140754603040999),(1547,574474002033287802400930152614),(1548,990909029634605204),(1549,119860593516741),(1550,4464580494080934035506),(1551,130305551278274),(1552,995399983804268701),(1553,4169315483214023999516),(1554,103914050592914),(1555,170428463505446),(1556,100065759912082),(1557,1040442027056234642),(1558,1153060609002799291),(1559,139104395993275),(1560,1040456321512710295),(1561,1085498367583789209),(1562,596759038729728527849284485295),(1563,15906611389),(1564,15101182126),(1566,130307363242181),(1567,124808261599429),(1569,124808798503109),(1570,1715905546915610656),(1571,9408681751889541669027),(1572,1035952722691031239),(1573,1693419987928784969),(1574,210015244574767),(1575,136904768413849),(1577,1387177408465395732),(1578,169333179736100),(1579,1153060609002922204),(1580,126457461932231),(1582,4686036005154961473596),(1583,107212853936277),(1584,123157785346099),(1585,8781713157805590405283),(1586,819753550150434983),(1587,69823015346201),(1589,563009331009093652),(1590,89620667891861),(1591,1148520721666203814),(1592,210019539738734),(1593,8855509136350269907053),(1595,1153061708111470767),(1596,616563659809352239834249511062),(1597,138551150084245),(1598,67707262318292115997835414),(1601,1441218405373272112),(1602,9335110958272690364570),(1603,69827377725499),(1604,572025879535648827),(1605,97318457401512),(1606,106663500832919),(1607,9482765993799748903091),(1608,77380144848943669944123561),(1609,111225344864161882050404431),(1610,13825990830),(1611,1071983720075387046),(1612,72846562344937562891083951),(1613,1693419987324903497),(1614,8523323608042938024083),(1615,9187550532427431878822),(1616,932356736383549611),(1617,119860459299015),(1618,108202661326181395658629161),(1619,1135009369202589759),(1620,986405430141468826),(1621,123709890928812),(1622,1076460377775333538),(1623,819742003801809045),(1624,37783101322573159686963280),(1625,9335124487216131555484),(1626,17114325175),(1627,140754603065527),(1628,176480005750843),(1629,136905372737737),(1630,1153060609002791125),(1631,130306423758996),(1632,633902376736029476273035395222),(1633,855784546461098137),(1634,12684927138),(1635,117108794171540),(1636,9335137999664885350570),(1637,71032472495102539003814066),(1638,126455112474729),(1639,12483289151),(1640,76472601789873624123146395),(1641,1148557009375428795),(1642,1139532216055341243),(1643,264946674347497482404600463388),(1644,1153061707843092655),(1645,7674750867053080805528),(1647,100065759666233),(1648,136904768413865),(1649,136902688039081),(1650,136901614297225),(1651,28186763326),(1652,138554573144173),(1653,8523224525002509721750),(1654,123709353722004),(1655,1071983718397452454),(1656,927846539149631662),(1657,113262516986039),(1659,1441220604396503072),(1660,8523301092793580413097),(1661,7010587002960048496790),(1662,9408695262688423780502),(1663,117111142940818),(1664,7010587004609718722710),(1665,1080966176425631856),(1666,860287595661549730),(1667,207273647194239),(1668,1153045213423902880),(1669,126459072544967),(1670,126459072544918),(1671,14698528942),(1672,1139540462862434491),(1673,123159530414173),(1674,873802793932513434),(1675,15503605923),(1677,15705358435),(1678,128658296529007),(1681,1693453526724714600),(1682,7822248233706993107080),(1684,1062978719843868847),(1685,7010609527555859275949),(1686,8634112154477198827624),(1687,227061634875519),(1688,9372081033455855206584),(1689,1693453525650972776),(1690,8707921672961711890605),(1691,15503679651),(1692,69827377856574),(1693,207270425575551),(1694,227055728476219),(1695,1117015867118518361),(1697,123153423212629),(1698,1711499815500619836),(1699,77380144857966262831407275),(1700,15168192695),(1701,1071985367463542883),(1703,846779545692692634),(1704,16644489273),(1705,986394983572717723),(1707,7158138430403755819156),(1708,172627486793754),(1709,10182981076687983411221),(1710,108864671768738),(1711,111225787599531549674766384),(1712,140754199961769),(1713,12214804537),(1714,106663500767381),(1715,108864671596693),(1716,569511057762752311693304676501),(1717,7261696920056801952941164018335840),(1718,8855473085557985108026),(1719,206716307046455),(1720,8707921659766834151599),(1721,7010587004609114611861),(1722,1040455772025438319),(1724,8707921675710759395486),(1725,1144037463138041982),(1726,66195846807381092850811042),(1727,1058470717337813140),(1728,14020660505390139277336),(1729,25637109887),(1730,129208120000699),(1731,71939794188740649968591021),(1732,25301565567),(1733,1062978718233108643),(1735,131953878958207),(1736,8634112124237474758712),(1737,69827109437544),(1738,959373384130732181),(1739,9335110967619613073595),(1740,106664641708181),(1741,61146779990769587085446344505569820700),(1742,7859231816388424515733),(1743,837769594772381754),(1744,129205905408183),(1745,12483272765),(1746,139654084378792),(1747,8523251547150365376687),(1748,12214853695),(1749,126456052408487),(1751,1490995),(1753,118788325313792732530311193),(1755,8634067138823836598421),(1756,9445872506752915439803),(1757,11946746019),(1759,1720507014756221055),(1760,227057674838119),(1761,25233924200),(1762,106663500783767),(1765,1153061708312797359),(1766,1080995317913796767),(1768,8707921659767035371666),(1769,139653682085999),(1770,878301993499820183),(1771,139654083764327),(1772,1135039063399309484),(1774,1724948482781306905),(1775,1724912746103234585),(1781,136904768299161),(1783,69825565704247),(1786,572025877857525785),(1787,1153058409979125913),(1788,140204713124072),(1791,139104932921569),(1792,96722330611318852736843835),(1793,14462756321575989264414),(1794,7261894953888432445954298887995439),(1795,1585320401323098143),(1796,139102919499972),(1797,1040440927611838622),(1799,187475122028636),(1800,27918327867),(1801,1387192253818568754),(1802,1715924790516842521),(1803,1720504262822486143),(1805,8781708649257691013290),(1806,136902687924377),(1807,911194597273102313037386014800),(1808,279807698323500471701123498016),(1811,11806425144722022850592),(1813,4685981960860928376873),(1815,14094456518576550232126),(1816,9372026982013318119592),(1817,15680241429891399876649),(1825,140754200109225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a401a831d1939 0x14400581ff09ae 0x2fc08884dc80a3 0x1434287850b00a2) (w 0x1364028c00b03fe 0x9462fb859283ff 0x5c60058171009d 0x5b41538c171431)) (q (w 0x103e2fb840e858f 0x13a2ebcadd1c11 0x1ddc5fb4603987a 0x2da461e85928dbb) (w 0x237a37acb690b1e 0x2da423b45f98bf2 0x233e03284488f1b 0x83401a48e38012))) (q (q (w 0x1c1298a6091cf 0x3946634253800a 0x1ddc24f49598246 0xd5617683548eef) (w 0x1f4a4c2c64306ad 0x31ac41149d58526 0x276e12484c493af 0x2a824f1c24b1a2d)) (q (w 0x46c3ef4a198d2a 0x29ae08c833c949b 0x16da53ec16b0a75 0x2a8632a804f15ba) (w 0x285e43b82ed142d 0x20da55ac2970e1d 0x2cec4164ad78a9a 0x2ee433c482d90d6)))) (q (q (q (w 0x2c0e1978b7c95bb 0x8c40d681ef0c65 0x7be08a8c22835b 0x20da589c5c110dd) (w 0x170430b45478a8e 0x284433e4b278832 0x2cc61bc8356965b 0x69a5a5c1410c89)) (q (w 0xc8c6954397872e 0x69615881a496fb 0x1f7c3fc896f0f2d 0x14f2158c87310c2) (w 0x1e5e49689e5168e 0x31aa552c22f1549 0x36bc50b4b91852a 0x25fe4bf87de9733))) (q (q (w 0x23e1528015011d 0xc9c0b7824b0501 0x17a42ab853a9773 0x303600a81a697d7) (w 0x1f7a61dc1cd0ae9 0x54050497792ee 0x3106666864c987b 0x314631582070b19)) (q (w 0x2c0e33c8b030ce9 0x2ad262dc193109d 0x157c53e4ab59b5e 0x31a669e87a494fb) (w 0x243a63ac54710dd 0x1574207490f852e 0x350c4244c7f8a16 0x2b5e56b88749903))))) (q (q (q (q (w 0x29743fc4c9d90e6 0x1f62663c87314bb 0x88c30c4cdd8236 0x166c30c42238b36) (w 0x4e40bb459b844a 0x1b6036886299eb 0x26ea68cc19d1015 0xa1c5ec46dd8dba)) (q (w 0x34862f88dca9a3f 0x1b2a693c1b5056d 0x20426a0c59d0b3e 0x1ed43184d4d8a8e) (w 0x248457947b58b5a 0x21e26aac7cb051e 0xe543d24d7789b2 0x3dc13243958c9a))) (q (q (w 0x1eec40340f781f2 0x95c5f28bc89b1b 0x1f0c38e87270d7e 0xbb4186897519ce) (w 0x89c5f8833a97cb 0x252c1964bf185da 0x62c4dd494b94ce 0x13f20c5c28b02ae)) (q (w 0x126a145c67507d2 0x21da1f4c6cb157a 0x28cc333449b9466 0x12fe1f784be9377) (w 0x21826d6c42d10b1 0x15741634db189de 0x157432c4db58a16 0x371e17686b49b7b)))) (q (q (q (w 0x16946e4c5090ea1 0x141c2d24dcb8482 0x19d417b84b48a0f 0x376e34e8dcf8cee) (w 0x17f26f0c39b0035 0x216443085fd885a 0x33f63468cfc9bc7 0x1be441a845b0fb9)) (q (w 0x216423d88609bcb 0x38743f54de79092 0x201616e8b3b100a 0x12d26f4c16d11b9) (w 0x33ba6f6c6790b62 0x13945448409032e 0x23dc022807f15b6 0xe1c228407f9856))) (q (q (w 0x112467f8045000a 0x30ae34d8656808b 0x12e41b44df18ac6 0x21422380051be7) (w 0x2e546fdc10f195e 0x15741538dfd808a 0x390c32b865b1786 0x2b6c2538b289c1b)) (q (w 0x1a1c5558b3a9653 0x1a1e5d28863104a 0x5440d182750c89 0xda461f8235000e) (w 0x6403580230042 0x2b544144aab8102 0x2b0a59dc821103a 0x388e59d8e19852a)))))) (q (q (q (q (q (w 0x1f2c3e7871d0ee2 0x2cdc0ac4e259192 0x215c4338865015e 0x2cf456c805500b2) (w 0x1dc435f8b3b1c02 0x1f3c3e8877b13c2 0x389446487cb0f9a 0x1f7c1398d1b0d0e)) (q (w 0xd0c4fa823b10f2 0x30fc0e786451142 0x12e4509866d06d2 0xfc4555844708f2) (w 0x37c453184e50066 0x195429f869d0d22 0x2e546fd80831c1a 0x159c5b48b290aba))) (q (q (w 0x1562ae8567008a 0x2202cc2531ba1 0x1c1c3415993ce 0x93c511415982b2) (w 0x362c1a98d34839f 0xd0c11588788687 0x233c222866d02b2 0x1a441b88c59168e)) (q (w 0x321402c4159804a 0x16bc53f84e50802 0x13c70440598042 0x16601085af00b2) (w 0x21e2115c2bd1019 0x1e402c82bd875a 0x564228807100ee 0x2cb202cc6910d3a)))) (q (q (q (w 0xd9400482bd141e 0x194038802707da 0x11142238b9500d2 0x16634880591426) (w 0x2734088819b04fd 0x25847048a0b09ca 0x1ec44f8b95080a 0x19542ae805500b2)) (q (w 0x1a743488df10ace 0x1c8c40240559c1a 0x206c4178afd1316 0x201a02cc88d10da) (w 0x8ac1d287d5167a 0x1f2c3e887270d7e 0x26ac02c81bb00cb 0xcc33883330f1e))) (q (q (w 0x32bc04284e5088e 0x1c4348869d021e 0x9cc032806682b3 0x56202cc9ab00b2) (w 0x37f41418e0d1be2 0x1546f5865d054e 0x5660878cae80cb 0xa9c6f5806515b6)) (q (w 0xcca032c0550cba 0x323c4658ccb012a 0x1c744d58e18857b 0x208c3ef81bb0f96) (w 0xb7457688048377 0x2234436882f15fa 0x2b7c15e89ab0376 0x2ca426d8053163e))))) (q (q (q (q (w 0xd9c34e869115b6 0x19b42c542bd9bfa 0x21e21a1c4471afe 0x232c68a43538376) (w 0xd0c0298353074b 0x4441b38ca306c6 0x139401786090216 0xdec348869d057a)) (q (w 0x36c21a1cdfd08a2 0x22c3b8844708f2 0x6ec3e780530112 0x16443c8a670fbe) (w 0x4440858343074a 0x11441bd82bd09ca 0x37c41b1836700ca 0x383434882830d3a))) (q (q (w 0x37ac32e82a71bfa 0x2bb44be405980aa 0x20bc08d806585ba 0x6ec43687eb1036) (w 0x328c28a8c851356 0x140248d670c8a 0x284c0298b1f0006 0x11247048cff0972)) (q (w 0x1a446f88059088a 0xa0c6f58e0d0d3a 0x16602a865d054e 0x542044c0950a59) (w 0x8c012806b0006 0xda461f8a448117 0x11420c8c1910116 0x14c432241bb9bf6)))) (q (q (q (w 0x13940178235034e 0x8c012806b0092 0x6ec1a5838506d2 0x111c5b48b290322) (w 0x1fc00c8df1088a 0x1974153869d00b2 0x1546f58e0d0d22 0x10643ba897c80d7)) (q (w 0x206c417811b08c2 0x223443688430fd6 0x8d669787348323 0xda4224804919fd) (w 0x139408784510706 0x1f5a024c6450412 0x1c743b88e231586 0x6440ef87cb0f9e))) (q (q (w 0xe142728a411356 0x30fc22480531ace 0x190c285850d0a1e 0x12e425386710092) (w 0x16403f806b08f2 0x19746f58283054e 0x3834348869d00aa 0x368c12c40499be2)) (q (w 0x329c1ce40559356 0x299c3e5871d00aa 0x314c4494055846a 0x252440c40599036) (w 0x23f412c806b85da 0x1ce438e80590e6a 0x96203fcdaf00a6 0x1f2c03541919b5e))))))) (q (q (q (q (q (q (w 0x69c0aa8bc90e4e 0x96c19f8145043a 0x206408d823d061a 0x644176886b0fd2) (w 0x14c03f80590032 0x166024865d0506 0x23f4035c31910f1 0x2a2a02cc0590e32)) (q (w 0xfac1b480051852 0x16403fc4470892 0x111c23c894a80b3 0x1f2a02ac05500a6) (w 0x6464a4830d0e0a 0x8d607380ff0245 0xb4a15ec4b115b9 0x19219fcbad18f6))) (q (q (w 0xc46574065847a 0x19a21a1cb951282 0x2fec43b435385be 0x2bf418a8d9e873b) (w 0x19e2df8066862b 0xeb6286834b12bd 0xfc63ef8e150659 0xada304c1730a6d)) (q (w 0x8426146698366 0x1c1626c88588d0f 0x147c5fa472390f2 0x1d244f089a7071e) (w 0x13d43b6876f0e0e 0x150c20c800d0236 0x33c1a044f5844e 0x372c355451f8232)))) (q (q (q (w 0x240c21d83d7085e 0x10bc2838750885f 0x1b1c00f878704aa 0x10ec0ee80d907ae) (w 0x240c2168bfd0cc6 0x3b4013401f921a 0x3bc28883eb069a 0x244432640d9986e)) (q (w 0x2dd4612867a81db 0x101c1d443d78962 0x2c1c03c88e8885f 0x32b429c450791ee) (w 0x19ee65c8a848a73 0x1dca25fc32f097d 0x43c3b94749964a 0xa3c579476f889e))) (q (q (w 0x4d439981a28eeb 0x1ac42828750826b 0x11241f584468f1f 0x19742b186a48fd7) (w 0x15845d848058cb6 0xa1411e8dc6900f 0x23346f6481b861a 0x10942b283a8905f)) (q (w 0x20be4178dce90af 0x232624b859d0cc5 0x156c1d3ca89074d 0x1a4443c48cf86fe) (w 0x111c1f688949223 0xfb4222494b888a 0x269e360876892bf 0x5324f3c0330665))))) (q (q (q (q (w 0x384c424414d8e4e 0x12dc5704a2385ba 0x1a5c32b44b78cf2 0x106423f8cb08d2f) (w 0x15542ae8b809483 0x1a041018684948b 0x298e03c88f68407 0x1ec4d7810518f9)) (q (w 0x5d449749af802a 0x29fc65a828094ff 0x130a53fc0810c86 0x10b45de4aab81de) (w 0x215e00a885695b3 0xd20d2cc0d0349 0x1384271837f14fa 0x21841f8887695bb))) (q (q (w 0x143453f8a7487e3 0x24e449a895a94eb 0x29d629f8a751273 0x156453fc50b1735) (w 0x160429a4ae182da 0x295c66f864e95fb 0x2ca6088892c964b 0x192a596cb430a7a)) (q (w 0x121442c4b37993a 0x2cf662d84ec9677 0x142c1f18ca315f9 0x826104877295fb) (w 0x1d225cdc96f0c35 0x14341c18bb1899a 0x2fd61b183a2977b 0x140c562437986f2)))) (q (q (q (w 0x30360e48d4e958b 0x22612c93b17f5 0x24ba614c60114c2 0x33644ff45fb8bf6) (w 0x1f7a62dc4e111be 0x31f64248c7b9bc6 0xcca647c1ff1786 0x329e16b82d10212)) (q (w 0x1dc4656c9b9106d 0x32d643987cf1963 0xbfc70b82491851 0x32d43428dbf1026) (w 0xaac70e8bdd10f2 0x323c348869b08f2 0x31ec42481ff097a 0x30a643081ff1092))) (q (q (w 0x33aa59ecb3d108d 0x12e4616489b9136 0x2d8a616c8cb0d36 0x23b464a4b63863a) (w 0xf8c1e24c7b8d1e 0x16421f1c58d0b26 0x692201c58d0806 0xc44f341a58aca)) (q (w 0x323e59d8c5c93cf 0x1a9265ac377113d 0x32e632e865b0ac2 0xf1c04a813f1189) (w 0x23162ae8dea878f 0x2fdc665c7c512e1 0x2fde2a88bf699b3 0x194a269c4d309a9)))))) (q (q (q (q (q (w 0x2ab433b44d5923e 0x31dc4ff46538cea 0x1e545fb491f89c2 0x14e629c85348f2b) (w 0x286a4a6c4b11299 0x19844398ce91366 0x52420a8c0a955b 0x63c30e8ba917c6)) (q (w 0x1f0c38389e10d7e 0x22a42e787bd0f7e 0xa7400682271436 0x5846d987028293) (w 0x1c1c38e88fd14ca 0xb7c19d87390e6a 0x16845e58823199e 0x7d40a485950b46))) (q (q (w 0x13442288405006a 0xa7400682270a2e 0x1f7c4398879155a 0x1ce438e8a228293) (w 0x27d44118b4d047e 0x34245a34161855a 0x2dd42588121088a 0x21cc29484d102c2)) (q (w 0x21dc34e865b10f2 0x15b441b84cf0292 0x526228857112b6 0x58654d868b0d49) (w 0x156c1bf84090e91 0x5360a6886e831f 0x37a03ec07d0011 0x444347461d87ce)))) (q (q (q (w 0x2ab65958a688e93 0x2cae018802f0c15 0x21645d4c42d1091 0x1a6c616896c9817) (w 0x12c44fd8b74985b 0x32f400549fb92da 0x32f661585550d36 0x1c9c66fc7cb1291)) (q (w 0x34561868cff984e 0x203c437887902ae 0x15542b183e70ff2 0x32bc22443e79856) (w 0x6ee22881bb021e 0x25b43228a11187d 0x158c616861c9a5f 0x484313461d9856))) (q (q (w 0x18742588b7507ae 0x1145ca80810106 0x2a7c61585610aaa 0x1fca040c69b07ce) (w 0x212a1ebc7f5085a 0x302a30ec85b085a 0x288a040ccbd0102 0x11e462b4627847e)) (q (w 0x1c4c35e8d1b087a 0x8fc31387190e42 0x1f7c617805d1046 0xf9c54f8c7d1642) (w 0x30ac2b085550d36 0x20621a8081197a 0x189e33b8a110ca5 0x194e0408c2d1091))))) (q (q (q (q (w 0x1f7c43089a110f1 0x34ba35ec8711046 0x196c0228b9504d6 0x30ac2b085551092) (w 0x1a6c1f38a9f0102 0xf9e5bf80818ca6 0x316a329c3b119ad 0x59c46e469b8d22)) (q (w 0x1c4e4888e4282cf 0x27ba36cc9e10db1 0xddc1538451021e 0x1c860038005177e) (w 0x216e58184bf0c4d 0x1fa44358ad51081 0x2f5432d48419116 0x12fc581488b8cae))) (q (q (w 0x127c0c38e1e897f 0x244614a89d4830f 0xbbe2d182ef1781 0x45c24388d10dd1) (w 0x5260a487f8822f 0x1f7a2d1cdd30d01 0x30944ba48d195a6 0x30524eaca331343)) (q (w 0xa4c5f249ef8d22 0x85610a817c9447 0xb6417c804b0189 0x181466082130aea) (w 0xc8434784091b9a 0xaac6de404b8492 0x28ce2eb81fe8c0b 0x38ac569c1910fd9)))) (q (q (q (w 0x157400d80a700e2 0x1654104853f0caa 0xd8c316834b13ea 0x35dc69b80090a1a) (w 0x48c56d8b1f0182 0x2ec05f8a330d3a 0x306253844513fa 0x1fe2569c04915a5)) (q (w 0x27d432e86030ace 0x2640388d7715a6 0x129c22289fd163e 0x27347184ad395b6) (w 0x20404b8ad30302 0x2c7c05d81230182 0x11144fe80bf15b6 0x1364519869d094e))) (q (q (w 0x29c1d08602812f 0xe8615489f50cba 0x25c1d080491c61 0x2fc58f81230182) (w 0x111456d89fd0176 0x1a74253808109b2 0x21c404088731466 0x25e70484a713e2)) (q (w 0x2c0a060c38314bd 0x20404b84d900a2 0x25c0288aee8743 0xe8434e89f189b2) (w 0x297e1538bdc8743 0x21844d98cd90ff1 0x208c43c883712b6 0x387406f4ad390e6)))))))) (q (q (q (q (q (q (q (w 0x2b5604b84d900a2 0x170c5ef87c517ed 0x208441487ef103a 0x2b5456947c5904e) (w 0xe84040800b118a 0xe8626c809700a2 0x6c6928529167d 0x231403d889f0cba)) (q (w 0x2c0a3f7c2a90016 0x136402883a10d3a 0x2821d0c081012e 0x1f146bd48299416) (w 0x1cec5fb47c596ba 0x1f1618a87c49417 0xb744e381fd056d 0x309c3e4872d0e3a))) (q (q (w 0x203c5ef87cb0e4e 0x21cc4d58823062a 0x60443c84d910e2 0x145c26c80510f8a) (w 0x2b5404080970016 0x25c3f783a10942 0x27c41d084a115aa 0x208a04bc3a10942)) (q (w 0x21dc43c89b31912 0x25c67484d900a2 0x25a40f3815083fb 0x1f8c57741a98352) (w 0x14400581fd0aba 0x63c49a405189b2 0x144462800a831f 0x1364263805880a3)))) (q (q (q (w 0x2f7415388c50aba 0x5ac67741e780a2 0x108435241fd83ce 0x14ec0cb83a9083e) (w 0x79c0fe8d0f06fa 0x25c2ae865709b2 0x17ac687419797ba 0x12746db41e78bda)) (q (w 0x1a940fec75309be 0x136432b819703ce 0x144462855d012e 0xa1414a87d4832f) (w 0x157415381a883cf 0xdf6474853a8353 0x195a1d0c09710ed 0xc3469c441f8d4a))) (q (q (w 0x25c26c841e8943 0x14432e82ab03fa 0x2644510887c8bdb 0x33a41398837123a) (w 0x220c59388428f8b 0x23f43e28889111a 0x198c3df87b713c2 0x33a41d0844508f2)) (q (w 0x136404b84df10c2 0x17b429f8567009e 0x65c02880970b6e 0x137e25180448743) (w 0x7f22f6cb0510d9 0x1a8432f80510556 0x218a0fec3a10ac6 0xd9c44a45ed8bda))))) (q (q (q (q (w 0x1294222844713fa 0x107e024841e8f8b 0x27923f7c09b031d 0x113c4b348438222) (w 0x934596486d9686 0x4440d588e50496 0x21b2126c89f070a 0x190c0d546018c02)) (q (w 0xe143008111049a 0x582126c2a9113e 0x2a6c49a86970d22 0x2d5440d41618ab6) (w 0x14a4553460192ea 0x16d412b486d94d2 0x1de03b8a688b6b 0x21f62ad88f7031e))) (q (q (w 0x29408180690245 0x1972081c27b014e 0x92444f81031bc2 0x162a081c07b0552) (w 0x220e5b487b3183e 0x1482444c07b1729 0x148603d82a90036 0x18fe31f84550879)) (q (w 0x223614b8da30f71 0x22564318b170fc1 0x211a4b4cb3f1669 0x211440f87db124e) (w 0x286c3fb481f90a6 0x21ac08d87e8908b 0x271e461898e8fd3 0x27c637c8de5108d)))) (q (q (q (w 0x1f763ec87e50fb9 0x1f963408a711ad9 0x13d24fec47b1c0d 0xc04244f5853a) (w 0x286e00180c4810b 0x312001c003018d 0xdc0044005800a 0x11e0238008806f)) (q (w 0x22026c04d0011 0x2e4004406380c6 0x2e667c87888013 0x25a062c24916c5) (w 0x2f426e40c78a96 0x152e1068c5089bb 0xce24a2c45f1289 0x1c1d6433998c2))) (q (q (w 0x1961428064875b 0x2cda534c29317e1 0x19fc4094aa78c8e 0x16e02d811695a7) (w 0x1482025c4d90095 0x1a443474117849a 0x2b560878b2e8a43 0x1ab436b83130cd1)) (q (w 0x241a189c2450d62 0x3122334c7bb0e5e 0x143c6b2472f8a52 0xa944d74adb8a1a) (w 0x240c00f8bfa960b 0x2c9e60384ee803f 0x2cb62278d750d01 0x2cd62e8830f0d05)))))) (q (q (q (q (q (w 0x1d0e1b087430839 0x156c1bf84f9074d 0x23ca27cca9b137a 0xa4c11e830d02ae) (w 0x79c3f1805491e7 0x15604084a30ac6 0x23ca4dec2a71009 0x2db45ca48f38b92)) (q (w 0x2cfe05c8db4966f 0x27da0c7c55b031d 0xf9421449f78aa2 0x2d5670582809687) (w 0x2f224b4c50b12d1 0x640d44b6382aa 0xb1c59f8c4f0496 0x1744ea41a98aba))) (q (q (w 0xb1e34e8a9a8497 0x1a1259fc2ed17f9 0x305c13c4b7f8622 0x13bc1ea89889783) (w 0x41c002498989da 0x41c50d4bc99812 0xa4c3fc41079792 0x21c42cf88be9793)) (q (w 0x2f962ea887097ab 0x226c67583830f11 0x23146a8489b80f6 0x1e403b820897e3) (w 0xac06a407788a2 0x11fc0fa89890cce 0x138c42c8861006a 0xc6443c84d9099e)))) (q (q (q (w 0x1ebc48688fd0ee2 0x167c32787a70f4a 0x13dc223402b90e2 0x8bc52c863101ab) (w 0x1344474803508ea 0x116422f884910c2 0xe0c1c285950056 0x1f7c03b837f106e)) (q (w 0xac6f588748057 0xa9444d402b8fbe 0x226c5f8802a9137 0x91c6e4402b8fbe) (w 0x20c23a8b6c848f 0x2db223ac383070a 0x208a44dc8e90182 0x34b45ae89898206))) (q (q (w 0x1a8429f856310f2 0x2dc432d865d0d2a 0x1a5432d4b7194b6 0x121400f4bf194b6) (w 0x309c34a89c4803f 0x200c5f085bf1ba6 0x296c15582a90f42 0x1c944378d1b010e)) (q (w 0x2fc443c49c58ef2 0x21d44388803131a 0x288443c498d90de 0x296c4c68df70d2a) (w 0x1de443a886f10e2 0x263643a89c50f92 0x273405280e51325 0x1ec251801b1806))))) (q (q (q (q (w 0x8ec6d78b7114b6 0x2dc40058c0b16e6 0x263443a886f10e2 0xfac26784c29327) (w 0x350422484470192 0x136442c8c0b157a 0x2dcc0a3805310f2 0x36bc62a82591a5a)) (q (w 0x1e8417687f91006 0x264c14182ab0552 0x21c438898d0e36 0x200e330887510de) (w 0x26364078da919fd 0x26344c9cbff10f1 0x296c40781571006 0x200e3fc887510de))) (q (q (w 0x271643c8dd30771 0x27125f0c2a917e1 0x21642428be105da 0xaa45b888490016) (w 0x302c6f78878938b 0x37dc5b886950016 0x271440788030556 0x200e3238a5b1a36)) (q (w 0x2d724e2c4af088d 0x296c4958b718d2a 0x338c02a887897c3 0x1f7a5f8ca5b17fe) (w 0x212402e8c039c3a 0x8fc15a8bd917e2 0x296a5ecc47f05ca 0xa9c02a4bf18946)))) (q (q (q (w 0x2124504865d10f2 0x2fc43ef84611746 0x158c15a8bd9106e 0xa543ef4bd994b6) (w 0x21645eccbf117b2 0x338402a4bf189b2 0x21e45ec885900a2 0x296c15a856317e2)) (q (w 0x139c26c8b5c97b3 0x11845b24bf197b2 0x20dc40187df0236 0x11fc52d85610aaa) (w 0x1af25b2cbf110b2 0xad443788031412 0x2d945f08bc914b6 0x182a35ec4e717b2))) (q (q (w 0xa021fec63107fa 0x20c44d4b658222 0x155c1bf899d11ee 0x326401a489b94b6) (w 0x226c41b4bd991d2 0x14ec0ba8b789137 0xa042688bd897c3 0x16545b68be10a62)) (q (w 0x1434287864314b6 0x2d92311ca5b0c46 0x18cc474852f00fa 0x190c287850d0c46) (w 0x114203eca5b0b2a 0x92418f82810a66 0x134443086bd1046 0x14be52d88e90106))))))) (q (q (q (q (q (q (w 0x11fc299c4db10b1 0x117c52d88e9121e 0x14be44d852f10ea 0x2182015c02b0ff1) (w 0x296c474852f09a2 0x5d42958b228a5f 0x1ec56487de8a57 0x2f945ea462380e2)) (q (w 0x80c20986850622 0x23f43b88a150d02 0x2e5c3d287af1242 0x226c22f87f91792) (w 0x15640b6853a8827 0x188c295892e942b 0x193443c87af0dda 0x226c22f84130aa6))) (q (q (w 0x14bc50a8bc90ff2 0x3046ae441394b6 0x267c20988750aaa 0x2de2209ca5b0a5e) (w 0x2db428685539646 0x14bc2098861133e 0x28542958b78942b 0x104e297841310c2)) (q (w 0x2db413b850d0a79 0x14bc2098451133e 0x104e22f891a84ef 0x21d4295c6bd1045) (w 0xaa209c89b0826 0x19345cb84650a7e 0x1a143e589210c9e 0x104c4308bf910ea)))) (q (q (q (w 0x296c227827d0506 0xbfc1c187891136 0xc9c43c831d02ea 0x9dc1c28c9504ee) (w 0x14be48c8b968827 0x1fe444d827b0506 0x104c041828102da 0x21d413b83830f12)) (q (w 0x1af44fa88229237 0x14c448d84d110c2 0x1e2420980830502 0x2f5235ec2770706) (w 0x14bc3fc40d381a6 0xa0c2aa855910ea 0x382c140827908ea 0x1e2444d8a5b0d7a))) (q (q (w 0x14be20982770706 0x3f41ea83f301a5 0x23f4376838f0126 0x1eb43d287af0e96) (w 0x11940068b970122 0x15643ef88750ff2 0x1ec141853f0aaa 0x9e40fa807108ea)) (q (w 0x296c70580350502 0x1e241c283711136 0x14bc20982770706 0xc1c26e88228123) (w 0x24404189670a5e 0x24613b83830826 0x246048832910f1 0x23da069c59d10e1))))) (q (q (q (q (w 0x30cc41b40fd80e2 0x296c231845f0fbe 0x104e0178b1a84ef 0x1f7c41b8a6311d1) (w 0x296c231845f04ee 0x11d64a4887884ef 0x216426ec47f121d 0x23f423a84d904ee)) (q (w 0x203c13b89550f4a 0x24418c42778122 0x23a461a803488eb 0x14be212837f09a2) (w 0x296c2328b970055 0x35bc29f8955051e 0x14ba015c091101e 0x14fc0158837099a))) (q (q (w 0x11d43e589211ade 0x21844078a5b0b2a 0x1cf2015c09104ee 0x1a0c62e87d101ae) (w 0x133c43040d785e2 0xae13b802b10f2 0xac43a85550d2d 0xfec63d427794b6)) (q (w 0x218429584758d2a 0x165434a862f04ee 0x296c01588750aaa 0xac495887484ef) (w 0x2f9c342452b94b6 0x36a440788c50ff2 0x21d413b88790122 0x65c156452f8056)))) (q (q (q (w 0x1554048852f0cba 0x14be52d802b10ea 0x14bc42c847f0c29 0x21e429586a110c2) (w 0x2444078a5b04ee 0x1f7a13bc02b10ea 0x2f9c47587f9118a 0x21d4186868305da)) (q (w 0x17a443c85bf0056 0x2444078a5b04ee 0x8f448a84708057 0x9de015886e8123) (w 0x3242295c48b1471 0x2884438452f884a 0x18563d2859d91fa 0x1a5e1bb83631739))) (q (q (w 0x16235ec02b1005 0x9a202cc5630946 0x2f240ab8ca511ea 0x9dc0158d1b0ff2) (w 0x36a4407877b0e4e 0x162134c4d910f2 0xe2452d826903fa 0x7f6015800b09b2)) (q (w 0x2434222847912e9 0x9a6015800b0f92 0x2e543ef84610c45 0x1fe45e482691112) (w 0xe243308861137a 0x7f4375802b09b2 0x29e43f141fd8f96 0x29240a082d084d3)))))) (q (q (q (q (q (w 0x27d41a78c3f16da 0x9ac1378b5d1046 0x9a433084d9137a 0x13c32e8b9514b6) (w 0xc64015800b0b2a 0x136443c81fd0712 0x296c015800b04d2 0x1b2413b404f8b2a)) (q (w 0x9a40fe84d910f2 0xac0058a5b0b2a 0x188e154804483fb 0x137c5ae89890089) (w 0x13c0fe802b14b6 0x165426c800b04d2 0x13e1c4802b14b6 0x174242845b1341))) (q (q (w 0xac3ef80451092 0x7f602788590712 0x39409186a10cb5 0x6c05380a5020a) (w 0x7f425182a900f6 0x25d2053c38914b6 0x11fc08d8461162a 0x2e9a072c04f10b2)) (q (w 0x48e011842307d6 0x196c0fec26b0c89 0x1a840918c3f172a 0x296c3ef80e510c2) (w 0x22241c480a70056 0x29e1c4802b014e 0x2e52072c9f3125d 0x566223844502b2)))) (q (q (q (w 0x9ae015826988f2 0x199a211cc450ccd 0x25d226fcda91616 0x1c5442487bd04d6) (w 0x1f7c0158d1b0122 0x1b26407823d05da 0x222c26f869510f1 0x1b24216884904d6)) (q (w 0x216405386bd05da 0x13e1c48a5b009e 0x31d4176829701d9 0xe24015804f10ea) (w 0x13c14b8874814f 0xac63a8d9084d7 0x13e02788750712 0x137e26c84cf14a5))) (q (q (w 0x29c26f804f10f1 0xfac61f404f84d6 0x23c203860a814f 0x265c0138da9035a) (w 0xac51b8113023e 0x54212867f04ee 0x296c0278837148e 0x35c0ad83e8835b)) (q (w 0x36a44c68def18ba 0x9dc68d80d3101e 0x21c42cf802b1a3a 0x8c43e3415b85da) (w 0x1a452c802702ca 0xbb40ad82a5035a 0x541d5836306ce 0x10942738871086a))))) (q (q (q (q (w 0x596027883714b6 0x97c37e82410295 0x1c7404686cb04b2 0x6b6673899701ae) (w 0x286a118c37717e9 0xb6458f80e10ea6 0x9241408b6d05a2 0x86410981ad199e)) (q (w 0xd411781690c66 0xbb40ad84d1099a 0x10d413b80d30b2a 0x21c42cf802b1a3a) (w 0x5943ef823109ce 0x13c41b8a5b084a 0x15240158ccd0a7e 0x239a0adc64904ee))) (q (q (w 0x18e41d48b2b080e 0x8a45f141658c5e 0x6b652d860d03ea 0x6b41fe821d17c5) (w 0x1f4435786bf0e2e 0x203c6d4898301ae 0xac0698a5b0b2a 0x2c142cf867f04ee)) (q (w 0x19840ad86a314ae 0x19fc323804f106e 0x21c42a48ccd0a7e 0x192401582771a3a) (w 0xa5c32740d79b86 0x203a06bc0d702b7 0xac68d807b145a 0x35c42489ad0fbe)))) (q (q (q (w 0xac33f816509f6 0x26b43ef80150b2a 0x56c22a8861084a 0x13c41b8a5b1092) (w 0x10dc40d416581ae 0xa944078def035b 0x1f7c0158d1b02ca 0x35c424815b135a)) (q (w 0x5965e48c4081af 0x296c0b2856501ad 0x185402788370056 0x14c5cc40d784ee) (w 0x7d600a8101135e 0x14c0938dc51051 0x203c62a83550296 0x1c5c37d81f5054a))) (q (q (w 0x5442481fb0d2e 0x218452b8af30232 0x1c74064801d0c1a 0x15940c087c30d7e) (w 0x13c41b802b02ca 0x248414b864f14b6 0x216424586670f7a 0x35c43c84d905e2)) (q (w 0x187c269401d8cc2 0x740fac4250d32 0x1ef449081650aca 0x296c178848b0cce) (w 0x216402788370056 0x7606b887909b2 0x13c41b856503e9 0x7d606b887914b6))))))))) (q (q (q (q (q (q (q (q (w 0x21640fa84dd10c1 0x7ee06b887909b2 0x16d401f81db1539 0xa3c11e83550e2a) (w 0xfe4ba87bd05da 0x24bc01f808f101d 0x7ec23184550fbe 0x15940fa886108fe)) (q (w 0xac68d80d314b6 0x136442c804f106e 0x7600e80d710f2 0x216401fc47f12e9) (w 0x243406b887909b2 0xac00e81650f4e 0x17c4586868e803b 0x20dc212859509a6))) (q (q (w 0x744308699009e 0x7606b887914b6 0x20da06bc4cf10f1 0x1a540fac04f124a) (w 0x7ee00e887514b6 0x10d4005824b10b1 0x8a600e88750056 0x18bc0cf842f0c15)) (q (w 0x10944ab865f0c72 0x16540fd82290d42 0x7443a85610056 0x21c027883714b6) (w 0x21d40fa8a5a833f 0x12545ea41f5803a 0x23f41018b7f127a 0x34c3b58769121a)))) (q (q (q (w 0x36dc42c41fb84ee 0x11fc2238229888a 0x21e40fd84ef08f2 0x21d452d886117fe) (w 0x46c0278837003a 0x21240fa86a110c2 0x296c00e8875033e 0x276c5a4419f810e)) (q (w 0x2c6c18e81b905b2 0x22b20dcc2490f8a 0x29cc47e841d16fe 0x7ec3db85db0bb2) (w 0x216423f89750772 0x21845ae88230372 0x18340fa8ce30d42 0x9dc33f808701a6))) (q (q (w 0x296c00e887505da 0x201a069c04f106e 0x18bc672860b080e 0x1a8421289570cbe) (w 0x34c424845710c2 0x21d42b0802b0b2a 0x13c41b8a5b003a 0x10aa069c67f033e)) (q (w 0x36a401582ed11d6 0x21d44c980d3101e 0x13c41b8a5b003a 0xac35e87de8057) (w 0x2db200ec01d10ea 0x142c4fa402b8a1a 0x34e2428916809f 0xa2a0cfc90d0f75))))) (q (q (q (q (w 0x300451a41b9813a 0x7ee2e68e0283eb 0x21ba118cbbd1b09 0x21e4125c7f911e6) (w 0x8c66748231101e 0x21e43d084a110ed 0x37ac6d2823104d7 0x37fc32e8c4f10e6)) (q (w 0x26da118c4cf010e 0x2cbc29e827782aa 0x19141c1823b09a2 0x9aa145c28313da) (w 0x21b4043828b19d2 0x203c26782310ada 0x8c42b6824d01ae 0x14f411d827684d7))) (q (q (w 0x27b459786450706 0x9dc67484a084ef 0x13ec03c880f050a 0x21dc06b826b0cb6) (w 0x15b4126886d0036 0x9ae2678da50462 0x375c0058c8f1091 0x2bfc486886f0c02)) (q (w 0x9de130831510f2 0x164c0cf87c91c5d 0xbfc472821118e6 0x66c397803504fe) (w 0x227c27d8c59099a 0x9dc40784d100f6 0x15741558bc31b46 0x208c267823104d6)))) (q (q (q (w 0x10e4424419f90ee 0x25d406d86011036 0x1344266893e84ef 0x21dc13b886e8517) (w 0x243440987cb0e4e 0x67c14584cf101e 0x2bfc118826b0aba 0x67c145880f061a)) (q (w 0x67e267887904d6 0x27427e8b430889 0x27634e8b750962 0x2a541ab84cd0791) (w 0xdbc41789ed0706 0x31e34e8dcf018e 0x35c0638a451045 0x196c36d886d013a))) (q (q (w 0x276118819f0d3a 0x32bc6ea83690891 0x35e22884d1018f 0xe0c0cfcc6d0395) (w 0x27402289610a52 0x14a40cf41cb8cae 0xd2c5a383430046 0x67e32b809d0396)) (q (w 0x67c153844f0291 0x196c32b809d16f6 0x13f468484288293 0x27422284470242) (w 0x317c6368d668243 0x18845968878833f 0x112461f8b230bee 0x12bc25984b1033e)))))) (q (q (q (q (q (w 0xa9c138856d0242 0x195c32d809d099e 0x1344266803508a2 0x32bc4e241218292) (w 0x1144268812101ae 0x275a06bc09d0292 0x181c16a887719d2 0x15b4591822d0bee)) (q (w 0x48658f80531222 0xa5412c89290675 0x52611f82dd060e 0x33a40a48b911125) (w 0x4d410e820d0b1e 0x5a40d187df1046 0x6432a81210982 0x7f432e412180a6))) (q (q (w 0x30fc00381510242 0xd465785bd06d2 0x1344011802101d6 0x133c228819f099a) (w 0x11145b480d70d3a 0x31aa003c09d088e 0x21dc411858f00fa 0xc7447282111086)) (q (w 0x382c13e82810caa 0x363a03ec4cd0d3a 0xab432e852913da 0xd2c223805300fa) (w 0x21e448884d1088a 0x36641f28c1f16d2 0x134457b80d7099e 0x8c6368d65172a)))) (q (q (q (w 0xd2c223809d06d2 0x224a03ec445000e 0x1c74561412198d6 0x48409ac1df0f96) (w 0x1ccc16a88231356 0x79c67481a7180a 0x157452f8c7f02d6 0x2e542688af700fa)) (q (w 0x22c5248c6d1aca 0xd2c1b48023004a 0x111c0298b1f000e 0x27400c84cf088a) (w 0x35c27b80d70d3a 0x66191892e800f 0x1034276407d8d1e 0x322c319408b88fa))) (q (q (w 0x173c56040d7951a 0x52658f833e8243 0x23620a8cbd10d01 0x100401a41a3817e) (w 0x68e0d1809508ee 0x5c44b483830f35 0x11442688dd482e3 0x7f634e882e8397)) (q (w 0x2c4a106c4d91365 0x8b643988710ab6 0x21cc43785c110e1 0x106446189f68463) (w 0x20dc4e389dc84d7 0x21da138c22710ee 0x9de3fc827114a2 0x8b429f887310c2))))) (q (q (q (q (w 0x21c41188ce90aba 0x8b426789b2845b 0x1a4465b420d841a 0x8b62df89b3041a) (w 0xa2e4ac8a590141 0x1a44267809710b5 0x263c39d879c85e3 0x18443fc896f05ba)) (q (w 0x218416e8aed0676 0x148417f84cf0a7e 0x203c10688230b7e 0x21b43cb844900a6) (w 0x12e432d8283055a 0x26ac581887305e2 0x13842ae822d0e92 0x26cc290869100fa))) (q (q (w 0x156c41b820d0b7e 0x6e4465420d8462 0xaf436183e7089a 0x6e634e865b0962) (w 0x13c2116cddd14e1 0xbb408d83410c26 0x1f043e187710d7e 0x21cc23f8975052a)) (q (w 0x16fc06089ec857b 0x26e442642f1841a 0x256c41b828b04ee 0x33a43ef88c50036) (w 0xdfc22782f10a1e 0x1dc415e84d910e6 0x133c23f89750f82 0x16fc10684e30182)))) (q (q (q (w 0xb6460484508517 0x24bc4638323041e 0xa2c29d8535027a 0x4f62df820d0182) (w 0x1fb46c6826b1011 0x9c2135c8230602 0x20cc3fa855114a2 0xaac118887d027a)) (q (w 0x21c4439859709b2 0xc4c1ad86d0827b 0x2c40568c230e56 0x1edc2bc81b501ea) (w 0x2d3c211867b0f7e 0x11fc20c8a351162 0x7d43fa87f10fda 0x4f44118da304d6))) (q (q (w 0x21f412685c50506 0x165c26c82ab0462 0x133c430887110e6 0x3d6578887910ee) (w 0x2bc407a8df910f1 0x37e44d940f5841a 0x2b6c06a413d841a 0xab206ac93511ee)) (q (w 0x138c4978e0b02d6 0x8c42df85350a6e 0x6d610689b301ea 0xfac00b88cf06d1) (w 0x24bc223844902d6 0x143c26785311ace 0x111c053844883eb 0x9ae6748c6a814f))))))) (q (q (q (q (q (q (w 0x9ac3f480651031 0x1a34194833f1046 0xdfc0538053008e 0x190c28781f50a76) (w 0x16fc0608657036a 0x3d41418231041a 0x19609e89b3099e 0x218413b837f074d)) (q (w 0x16fc00b82ad14ea 0x21c41188873041a 0x26cc26c84cf19d2 0x19aa0dac0f5027a) (w 0x27c442987db0326 0x1ef4331884083eb 0x9ae48187590ed6 0x21840fa8dad11a1))) (q (q (w 0x33a40da8add04d6 0x3d411888730b7e 0x4f426c80650936 0x83432e89b3099e) (w 0x3d62cb8a2680cb 0x2a09eccf305a1 0x32ec6c741b58bae 0x8360848a1a83eb)) (q (w 0x31a135ca59088d 0x24a063c451021e 0x2e52049c11b053a 0x16bc31642718132) (w 0x9de223844500d2 0x108419f80c519e1 0x92422483ab163e 0x11dc6cb81a28517)))) (q (q (q (w 0x5d461c429d9aa6 0x19d215ec07b0502 0x335456842f19b72 0x6cc366434385e2) (w 0x8840fc83030b8e 0x7e63d886bf1242 0xed2110c54d1935 0x43c0424357868a)) (q (w 0x1044276408591ee 0x95612a863e86b7 0xdbe1b18c5f0891 0x6a2170c2e305c1) (w 0x4ac57341a98a16 0x97612c825d0526 0x1cd42e888fd12e1 0x340c51a8aa9036e))) (q (q (w 0x52c18382b50302 0x74c3a8414b8256 0x34c21c80b50052 0x52c4fc829500c2) (w 0x1bfc38886e30dde 0xec36786cb0d8e 0xb9c38d82e504ba 0x22a41ec8907047e)) (q (w 0x1cb4183894701a2 0x7205ac90d12ea 0x1b3c3c285a50ae6 0x22a41ec823f05ce) (w 0x1cb4183894701a2 0x2d4306890d12ea 0x111c1418754816b 0x126c48b40d18cba))))) (q (q (q (q (w 0x52e05a887881a7 0x34a0e9c0b51aed 0x74c4868661099e 0x217c5fe885481a7) (w 0x2d448682e501a6 0x133c52a40b583a6 0x34e0a5890d03a6 0x21220a5c4d916ad)) (q (w 0xf0c46341d39676 0xb8e34e865884bb 0x2e2a172c50b178d 0x114214cc0d30532) (w 0x142c1c1853d15aa 0xe9e0f184b485cf 0x18c43da82070465 0x17842d482078b1a))) (q (q (w 0xd8c22242338a16 0x273408289588753 0xed61d48788820b 0x9a0f2c1e51295) (w 0x31fc49743e58012 0xfa60e9897487cf 0x329a1fecca30f45 0xc60178031027a)) (q (w 0x2f405b83bb004d 0x6d205bc1c90382 0x348449741b58d3a 0x157c1bf80768393) (w 0x10362a68990880f 0x10b423d84551215 0x1d7c61884508823 0x114220ec50706fe)))) (q (q (q (w 0x143c6464421820e 0x10041f144298a1a 0x15941d1442f8b26 0x10de45a882a8747) (w 0x21da21cc459106d 0x203c6d787f91446 0x20ea23ec47908af 0x122e48e887b0a86)) (q (w 0x21da0e9c1d308ad 0x29aa257c8730102 0x235c35444b385d6 0x130600e8662896b) (w 0x2b3a269c0990891 0x13761248035063e 0x191c3fc8a5d09a9 0x1f7c52b89a489ab))) (q (q (w 0x117c35d44df90c2 0x1b4c20d44f19392 0x141e6e280a089f7 0x34aa298c50d1661) (w 0x31944d4453796ce 0x16ba29ec0330c8a 0x19722a4c66d1566 0x273a2a8c049055a)) (q (w 0x1a1a2bcc8371416 0x2f14272459f804a 0xfac5a380c68b4b 0x16f60878b948b6b) (w 0x2bc0d981b10ca5 0x17ac3b740af815a 0x6c658388f70aae 0x31e20d9c985118d)))))) (q (q (q (q (q (w 0x1ecc2b445c18216 0x11142238b951106 0x17162e788a68ad3 0x1394017831f0b81) (w 0x3684599837b16da 0x17061248a6105ca 0x153a2e3c0e10189 0x3746ab45cd83f6)) (q (w 0x294c33340a18142 0x232c66881ce81bb 0x175e25c8a13094e 0x8222ecc4bb11c6) (w 0x2872104c37f09b6 0x9740d143818702 0x129c58e80bb1766 0x268c4c887f08347))) (q (q (w 0x1fdc3bb8d6a84bb 0x41a2edc86310ce 0xc9456745eb81c2 0x9744224601805e) (w 0x24ba303c0d30f22 0x941f08dd9038a 0x133c26c89c3088a 0x220c2de88c08c17)) (q (w 0x144c52c45bd8c16 0x16f62de80a70a22 0x182e4e18c3f1105 0x133c03285bf09b2) (w 0x184e1f580448c23 0x1942df85690c22 0x15a4309860a8c23 0x17ec67484cf09b2)))) (q (q (q (w 0x1a54489456999d2 0x24e00680928c17 0x233c3458a7d002d 0xdfc34a84cf125e) (w 0x26e04d81608c27 0x163a0b0c20f19e9 0x6a40284615878a 0x80c45341a98016)) (q (w 0x1b644d1462196fe 0x376c0dc85951816 0x346c2e1853f036a 0x21e46ff82c70ae6) (w 0x159c0408d8f099e 0x6d626788791bfe 0x376c2ca896f1451 0x21e40da823f1046))) (q (q (w 0x37fc2b3853f099e 0x21e40fe81f4836b 0x7d66ff8567099e 0x21cc0fa81b510e1) (w 0x159c3fc88770102 0x2720dac8771bfe 0xebc1ed41f58102 0xb1e241835f082a)) (q (w 0x114403889b50d11 0xb8a1d7c4cf10f2 0x20429f895b054e 0xd7c01b8b0e85c7) (w 0x10fc398850d06ba 0x1c1c2b689f513c6 0x16c3c98dff0eb2 0x35843fc800d1346))))) (q (q (q (q (w 0x12bc590829500ba 0x1940dc81f50fbe 0x376c2ca81fd0102 0x216421681b505c6) (w 0x3643b869d1466 0x20dc00681b91091 0x22ca006c877036a 0x1f7c41b8073058e)) (q (w 0x10b457487510a12 0x1f24424823d158e 0x1afc38e8bf311fa 0x1c9c0ce823d0fa2) (w 0x1a0c438830d0f96 0x203c0f38873061a 0x1942ca8859001a 0x7f46ed8a330372))) (q (q (w 0x133c43c869d0102 0x3643b81b503ea 0x2d343fc8d610631 0x1c6438d88fd0e6e) (w 0x7d434e88491c26 0x21e441182dd047e 0x2042578007099e 0x360068877036a)) (q (w 0xce43fb8e330e3d 0x1746f38904806f 0x26ac4f88849085a 0x1f7c16e81e7056a) (w 0x1942cb85da80b7 0x219c3fb854510ca 0x299c43c407390c6 0x208c05a87c9036b)))) (q (q (q (w 0x2ed460141b9886a 0x216403587cb0eb2 0x218421a81b903fe 0x198424784568373) (w 0x6e60dc886110f2 0x33c41b89b91621 0x10b4236846f079e 0x7743e787710e9e)) (q (w 0x13042b986670cc6 0x33e24787c9121a 0x77621a81ff0659 0x24340ee80cf10b1) (w 0x2184035848f0f92 0x274c26040cf8372 0x33405941b980ca 0x2ed43ee403b8076))) (q (q (w 0x24cc43740cd90b2 0x1743ec41dd906e 0xd141e6836083eb 0xec4ea844108a6) (w 0x1b4c45387410de2 0x2dfc236846f07ea 0x1d6447e873f0406 0xbb43de87b70772)) (q (w 0x10b4247843512ea 0x208c0d48b5c83fb 0x33e067843503fe 0x33c42c8c8703f9) (w 0x33e430848f10f2 0x28340528de108a1 0xaa432e807b1c3a 0x29467e8116814b)))))))) (q (q (q (q (q (q (q (w 0x1ec1548435153e 0x24ec59f40a5819e 0x10b4430848f11a2 0x33c05284d910b2) (w 0x1944ad8606814b 0x21cc4118c15003a 0x181454d80cf18b6 0x1fe20fec0cf1212)) (q (w 0x7f2163c83717ee 0x1f020fec0cf0d1a 0x218424781371962 0x4dc3058872826f) (w 0x26a09bc1fd019e 0x4dc2ad8a09080e 0x218204dc0cf086a 0x26e04d80a50af6))) (q (q (w 0x4de03a898b0075 0x4dc07b830b19ed 0x1ac437386f308de 0x1afc28185050d5a) (w 0x15c39387150e7e 0x2f6c3de87b70f86 0x36bc4ba828506aa 0x10b4247886f101e)) (q (w 0x136442c80a50136 0xb5a02bc861019e 0x168420d409b841a 0x127c49e86d30c36) (w 0x375c188830f0a8a 0x1fe41138a6910de 0x1edc47e87bf13c2 0x21e4273887312ea)))) (q (q (q (w 0x21642428389099e 0x29621a805703fe 0x10d4052855b0fdd 0x85410b8a82814b) (w 0x203a067c17b02fa 0x4de6718e1d116e 0x4da0bec30d15fd 0x25d417687bd0e3a)) (q (w 0x7fc42c8485014a 0x29602b8cbb086a 0x15c2678df510f1 0x208c6d28e1d0fbe) (w 0x32ec02b84cf014a 0x1a8444540a580ae 0x24340be880e826f 0x133c3d5887883fb))) (q (q (w 0x1446c7420d80ae 0x834242885903fe 0x133c43c8435026e 0x2c0e9405180ae) (w 0x21e43508bf91bee 0x4de3308435099e 0x15c04e805700a2 0x327a028c051014a)) (q (w 0xfa20e9c5bf02aa 0x15c267887903fa 0x74c5c041fd886a 0x1f2440782631156) (w 0x26ac18a80b50e4a 0x2c0ff850b1046 0x10d443c81e703fa 0x15c04e8057099e))))) (q (q (q (q (w 0x4dc028c051014a 0x144350888b00ae 0x2fe4005405180ae 0x27205ac43500ae) (w 0x29402b8a9f0d42 0x1d645eb409d80a2 0x17422d8137873a 0x21643ef8837090a)) (q (w 0x14421a86610352 0x22ea028c0a5013a 0xfa43de87df0eb2 0x1214216809d086a) (w 0x29421a8b2110b2 0x7fc6c741a9813a 0x21e421a80510352 0x14605a8057099e))) (q (q (w 0x1f7c590805d026d 0x2740288859090a 0x14605284350cc2 0x15e2c68c8b0c69) (w 0xbba04ec03904c9 0x14442440a5844a 0x2dfc49e86d2816b 0x6a6571881a826f)) (q (w 0x74454859d0f6d 0x74e43784cf10f2 0x7f605a87ff000d 0xc344758dd70d05) (w 0x338c70e880f0fbe 0x21e417687ff03fa 0x11e45f741fd899e 0x203c18681a915fe)))) (q (q (q (w 0x111c5bd8a86841b 0x6ac6d080c5163e 0x9242688a61006a 0x2e0441184cd041a) (w 0x74c05a84cf10f2 0x6a443c41ab83fa 0x1984407847d099e 0x2d40fe84cf10f2)) (q (w 0x208c0698e108353 0x48c61f89f503a7 0x32ec2678879008a 0x1a8405a81a9153e) (w 0x236a091c86f0356 0x6a61f584c301c6 0x5242238449098a 0x7f66be85a48357))) (q (q (w 0xe641cf8d670891 0x33145db81a70c66 0x8bc0e381fd0ace 0x279c0888035147e) (w 0x26f450781ab02fe 0x231c2b386570d4a 0x1284407417f8e42 0x1540bf801d034f)) (q (w 0x195c35289bd10f2 0x15633081230ace 0x6ae3ed8c671015 0x111442c8b1f0f19) (w 0x274423c847f088e 0x20243ea811b08c2 0x21e40d58949101a 0x7f6091805105da)))))) (q (q (q (q (q (w 0x1f24486826912e9 0xbb443c81ab03fa 0x26f40d5805500a2 0x48c33082ed00a2) (w 0x6a4224405590f2 0x2c9a0d4c149088e 0x1ebc3b887a511fa 0x83611e826683fb)) (q (w 0x117c3f08b051071 0xcf210ac86308c6 0x248435f864f09d2 0x252410bc7cb0fa2) (w 0x2d12132c28f061a 0xa2452786cb0072 0x1afc3d288af17e6 0x1e9c38d82590f62))) (q (q (w 0x2e8a133c28f047a 0x20ac428885d050e 0x3572134c8170fce 0xdfc2ab899d177a) (w 0xcec07c8340850f 0xc2c07b833c81f3 0x1ec435f87a5115e 0x574184826285c7)) (q (w 0xbbe1bf8bea82bb 0xc3e27088ed13fd 0x19da1aec6f10075 0x16a4200858f057e) (w 0xc9419180350bde 0xd7e66a8cd2864b 0x129c0d1866f0471 0x8e61af896c8347)))) (q (q (q (w 0x129c0d188c70539 0xd9c6ce41a38686 0x50a14ec445088e 0x744544143849e) (w 0xe7e5af898086bf 0xd41db8ca107c9 0x2de0e381c1016e 0xbb467f823d025d)) (q (w 0xee62f582d8825f 0x29621e6c249027a 0x2964159427784ee 0xa761d4829c879f) (w 0x180208ec6f70239 0x15ac27243a98216 0x12ec2eb43db8812 0x15d40e3892e87cb))) (q (q (w 0xfae1c2837c87d3 0xfd623c84450935 0x148c293850306e9 0x90e12186b086eb) (w 0x178c34983250d1d 0x250c0e08a12864b 0x100220ac67d0803 0x1b1a200c3430cda)) (q (w 0x14743558617082e 0x1a4c11c44178a06 0xc1c10b8a708473 0xf601e809c842f) (w 0x324a04ec51318c5 0x173220dc5410b96 0xd0407c81191502 0x10fe11385411c0a))))) (q (q (q (q (w 0x2562175c2eb04b1 0x371461e8d5701fe 0x3fe34b88c714b2 0xa7213bc277088d) (w 0x2dac03a44419426 0x1c0c0af8029145e 0x98c35b86ad0dce 0x1d4445786bf0866)) (q (w 0x1e9c3d287b1158e 0xba445f4029848a 0x308c14283411c4e 0x278412e886082bf) (w 0x1a4402542638f9a 0x26c168404b8102 0x122c67187fc8137 0x15f4442887b093e))) (q (q (w 0x19f42ca809b035e 0x25c1248661001a 0xcf204dc08100ca 0x2182229c1150622) (w 0x379c028800d0eae 0x2164216800d086a 0x116e12687df00a2 0x120e2ad8a5f0fdd)) (q (w 0x26e4247cce3106d 0x1a043e7877110e6 0x2164040806508f6 0x34430884910f2) (w 0x2d443b449f8cc2 0x142649e862089d3 0x147634882f10095 0x27d428883871b41)))) (q (q (q (w 0x7fc24f8ce30a47 0x346148a5f0a3a 0x212224fc4e90cc2 0x98c439445b88b6) (w 0x924469852284c7 0x116e0ff845a8a4f 0x3364f880cd1679 0x1dc4066847b1091)) (q (w 0x36fc3e587cf0eb2 0x116c025887910c2 0x45c04081ff10b2 0x149c24f8661001a) (w 0x161400482d6819b 0x1a4463b445b8a22 0x1984006803509ca 0xc7c05e8c788a4f))) (q (q (w 0x36841bd8527005e 0x27d4507851116da 0x2f6066848303fe 0xd3c44f83fb19b5) (w 0x304428a837709ca 0x3424f81ff13ea 0x120c05e804b0cc2 0x147c4b943fb819a)) (q (w 0x25bc14985450446 0x11b402188710ff2 0x278435f8873171e 0x1f343e887150e9e) (w 0x10b434087cb0f92 0x49c424847b10de 0x12c43c886107f6 0x120c05e80651a36))))))) (w 0x127c0ff8859019a 0x10e330800d0102 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224854557343762),(1,981886984288174235),(2,981891931754954907),(3,1121528263711826120),(4,873801142919995547),(5,136904634491092),(6,16711950460),(7,3579010648063273607177),(8,213310087823369),(9,5679728347962235014382404159848468),(12,17114325179),(14,15704498285),(15,15385147569005946142805),(20,4203836127725709486428553433373298242043052066),(21,1040456320774586519),(22,220457316237342),(24,9371792768990681841823),(27,37222684213378093702340916838918848608),(29,1270046982769172501),(30,11437260579666835709971),(31,208915598680155),(33,1139547609151004855),(34,1035945025706950808),(35,106663500800149),(36,139104932765865),(38,106664641708183),(39,129208119943351),(40,16711131221),(42,9372067512206847311997),(43,5192893617573557370566395716550824),(44,628948804481583757270827057321),(45,554663031879339667688912543803),(47,12544200349672429731869),(49,873787398689071253),(50,136905305702511),(51,1720506461778788479),(53,25637666998),(54,93700237531316250761035872),(57,5050914273258769876730913628332128),(59,127558852591769),(62,140754603065531),(63,959376684007751828),(64,16980582641),(66,1040442027056324760),(68,5152311452092323269575392789512346),(69,12986944727089064566861),(71,72846340826355751168843929),(72,3615944689499402330137),(73,84628386437731244017131542),(74,846779546229661850),(75,139104932937947),(77,33618574437898833453485265819380143501396057227362),(78,1071986469458370723),(80,480374538419152626805233582216),(81,7379521876186828554388),(82,4686036006805034557485),(83,124808865579156),(87,3948013100575580577819),(90,16711843965),(91,8670884048183659610267),(92,1040442027123564713),(96,130857454854339),(97,12483518613),(98,1058448729051619482),(99,7859231819688704393368),(101,92367500353595),(103,8671005645374336860327),(104,93096475633831227932770354),(105,27985420347),(106,77682265605381132465643721),(107,4888650045273936100151234779242664),(108,1058467421688979645),(109,11437553351578987675703),(110,1711491018333855804),(111,139653010636968),(114,140204444623035),(118,4612231011163078885432),(122,14020088508102268952667),(123,11437233557518980227103),(124,1441184869865881631),(126,15503794199),(127,574471885933533168528027566233),(128,8264970093125491130504),(129,75263897371725225253994649),(130,9187487472134158229640),(131,119857237680279),(139,9187433421791804326041),(142,29017023774026831470198807),(144,4686017992406524878904),(145,136904634540157),(151,792374717116789703136793526327),(154,594281947732616820180604305428),(155,1752110270291697710),(157,130857387475107),(158,7600905337914900496554),(161,8670987630974753603747),(164,9298014799895098228885),(165,1878141247379447867),(166,1896141899443912872),(168,1752110270291730462),(172,8486493182935826874520),(173,25233924184),(174,11437445227251558137903),(175,792315780175081868518712655900),(176,100067035119783),(178,206723622436985),(179,1040455772226789539),(184,75264303290191031083630775),(190,27918327863),(191,345768760524442596378014863928577016275096),(193,93699573259368513571446868),(195,61149234385180179412489868812661612641),(197,272378244514564303023790956580),(199,136904701657289),(200,8523276310),(201,8265096218101628436561),(203,1121524965579645097),(206,170428463505430),(207,108862121377941),(209,9335110967620284145826),(210,614091104682591267289528844452),(211,100064081977452),(212,623989487689469865107092029592),(213,7822239225956438540348),(214,4686035993609619791927),(216,132506655146185),(217,909835989534859443),(218,210023768080566),(219,1342130966160039973),(220,9187559541269309923420),(221,9335011877982114857112),(226,1062978719843958959),(228,140754603090103),(229,1013418780897231000),(231,846779545894019226),(233,12483289213),(234,1441185969377484837),(235,13577312605488242360365),(238,69520613897489942959587413),(239,1720507014755827839),(240,1085496718316355754),(242,1067474072261451931),(243,12215058489),(245,77380144857964063808143528),(246,12684951717),(247,34155733423786129503821852),(250,900803494062653461),(252,113945427944757607512080431),(253,1765473183786131486),(254,13909417042062166655007),(255,136903896236219),(256,11437481256048577101871),(257,25636626479),(258,128452426897000134244384806),(259,633898146676459639962121027752),(260,1044962122311360713),(262,1396146674501804054),(266,69521499593437848087085145),(267,38387859321730609181057080),(271,111225861386504544165683241),(272,1693419987928883273),(276,8634067135522281791578),(277,11437990232080534732822),(278,69825498406937),(280,131957100691567),(281,77380587593334282598015144),(282,123157987205275),(284,1148557009375371451),(289,218257487716386),(291,1878059873988960291),(293,1035920281795698743),(294,136904701304985),(296,8671010170415783207082),(297,129205704016054),(298,102763159216209064656085043),(302,911184321403635589789181083745),(305,948334613906820325636924342376),(306,4686017983609693503543),(307,7646768031385737332821440581787676),(308,5030577387642674139048244004454488),(309,990909029030314137),(312,8486403102146179571861),(313,1080992568865448047),(315,76473229051248967349977241),(323,1085494518890438839),(324,1396182409099534358),(325,343044673616619717180840165959048925216904),(326,954863186761908281),(328,4464575970687882510377),(332,563016480854597673),(333,544982288182951961),(334,990909029500158114),(337,1878069771338784859),(344,11806997194241259798588),(350,69823768045423993262850201),(353,71335294344902343942168755),(355,13577704450542265024609),(359,71335294344902343807885467),(368,6247170344760175767050931683926034),(369,13909115278344661123103),(370,132506923622601),(371,129208120008870),(373,1387139474911371284),(375,1148550411634417830),(376,1153060608600146107),(391,140754603090107),(393,52174369245524134358627785199549923346),(394,139650460467263),(395,72241656452032362389504163),(396,25637077119),(397,38084041293694983679098910),(402,1148557009375551675),(404,17114652855),(406,208919692550236),(407,131957302050973),(408,1747420847360221218),(412,11364203272282330824800),(415,9298014799895098245269),(417,1153060608600088763),(425,1711436585126035515),(426,68725651202068),(427,12175328513094859710533),(429,12987016787981905887311),(430,1769946541407297557),(431,25503285373),(437,1008922878186299481),(439,959377234636013720),(442,886463599641382996312943296550),(444,8560329698827103183043),(446,8892375605648435757214),(448,1058470171139145923),(451,126457260597442),(458,8633648250176783843384),(459,574464934093543529900582158500),(462,12544920927262277804052),(463,7139687984253964444973064285044757),(464,1121528264315855017),(465,8892267502764704694441),(466,9334971342286396809370),(467,1139534415615467691),(468,9408893422720959922335),(470,72846340961471437913637032),(471,68009382759406127689424946),(474,990909029500248243),(476,65893467783028445508092055),(483,8080547705979137286298),(486,65894058083342404176658583),(487,74961260002882452911833237),(489,29017651170518961557438492),(491,981901278274281512),(493,9372026984762097533146),(497,71939757254718455763452074),(498,9335047913925221171363),(499,1148554809949610153),(500,1148547110213738679),(501,8892375605649039736990),(504,9298167921730927689816),(505,210015244394575),(506,1135030266031013981),(507,123159329726664),(508,1044948926493917320),(510,623994324130717185557264957639),(512,626469599635634616806730596539),(513,1062978719843999914),(515,127007083274393),(518,111225640025578960065405001),(519,8671014676765800259753),(520,4464548965035050205204),(521,1794207),(522,626469599672591155348932886715),(523,4103490942106170490968774251105672331559927826),(525,111225640025577860218232911),(526,72846340961473636064362649),(527,76775977105069128902418601),(528,119860056260763),(529,4612100383681993441312),(532,127008828022935),(533,1720503715952509055),(535,8781708649257623896234),(539,1116994974384062515),(540,109959283679317),(543,35810893939061172135714964912366162441836630999081),(544,1139527817203384482),(553,11806488217657130024991),(555,1135007172930822236),(557,586854611388841198776564859037),(568,1387155418501275673),(570,9408961006406211346619),(574,1135028614347423871),(577,1121523315036987575),(581,61149356163836466439704809020683288682),(583,136901479964744),(584,1585320401054638109),(586,208915598680093),(588,940872817863730640681400000556),(589,1135030266031145053),(592,69827377856567),(593,136905372278937),(594,121510733455532),(596,120410818715801),(599,16711123056),(601,1441205211233714205),(602,51509674169985534392068573060699299858),(603,1153060608600187068),(606,1135030266232520916),(607,5192923328739000018483756834390202),(608,208922913775708),(610,8154447286008756527282),(617,959374485185831063),(618,50779349044835403614879800),(622,70729761348287922366070938),(623,1585390224338264156),(628,16913473748),(632,36574175475930884628619320),(634,279805582297433748677232762905),(636,1121528264114380936),(637,29017208394613598349279262),(640,13355938164705535516714),(643,7158066371710139138184),(644,215529915670631),(654,77078356174456672738566327),(656,1148557009912447166),(657,1058472369692565687),(661,208915598630941),(662,5152311451789907329214400867582106),(663,77380144848953015792959657),(664,1040442578087477443),(665,1302618),(667,71333560175305834697695396),(668,70126220951332925597876386),(670,8560329705973861499048),(675,109959283810407),(676,9482765994900334485657),(677,9482711950604690137263),(679,13577348635934931419177),(680,9335174025161892872344),(681,8781690634859584209079),(692,631425591217652762242851209325),(695,76775977033000538204487849),(698,1148521271623344298),(700,495210171927276801603100139561),(707,72241988714110318246510746),(717,13577312605488443883565),(719,1135030266232520877),(721,1720514711337615487),(722,76775054668771955555393706),(727,139104127639708),(729,139104396091548),(730,70428083412809414063079576),(731,138554573168874),(732,71939757254703061325463722),(734,631425591217675289587709706393),(736,5152348606313540017481729644650679),(738,14462819373070820950046),(739,8670820997789681836189),(748,626464460889131914953271689369),(750,8376949636931952490051028109639710),(751,38085258972482823352860702),(754,12483739711),(755,9445854494003337691304),(758,9371999958216127406176),(764,1148549312391143611),(765,17114718443),(766,53332421550105),(767,17114718439),(769,1049463522445557957),(772,8781695141208057634979),(776,5172638445975463533876170653368431),(777,9482775008696390459544),(778,589330793994149886598936281258),(782,1035947775290556499),(783,77380661380308926557708457),(784,215529915670606),(785,75264118732661257466749111),(787,77380587570810236207530170),(800,176478193598514),(820,563009331210444842),(825,103916332523676),(843,8560248627435868070041),(845,1148557009912389819),(852,3800475159739217780754),(853,213859441066002),(854,216058464321554),(855,216059135492124),(856,218257487577106),(857,220456510832658),(858,4685752250888230420500),(859,1396148323836420118),(860,34156102471260893316792361),(863,3547457),(864,27717001278),(866,3252489),(867,213310356422684),(873,213860246470686),(874,3416427),(875,217708537167902),(878,2292184663457153322232154608295977),(880,2285845),(886,3514649),(888,3219739),(890,1071985917353828522),(892,954873082366664793),(896,72846488553457668425375913),(898,2089050),(900,3547433),(901,3186987),(902,3219755),(903,4464580473188065361940),(905,1139547608412659838),(906,231453774987314),(909,3416373),(910,3449141),(912,1121506821221458072),(913,1032282),(915,3449143),(916,1144050657008746559),(917,3383611),(918,3416379),(925,3023169),(929,33852911673072115048292418),(931,3252551),(932,140754603065503),(933,3481929),(934,3219787),(935,3416411),(936,229254751731762),(939,436899747094741017),(940,3449173),(941,210564597612600),(944,756666866717909047),(946,56079925297176),(947,210015244181535),(952,3514721),(953,8560329705973794521246),(954,1693419986855043127),(958,3481959),(960,227057674887275),(961,3481963),(964,13020618931),(965,11363577188362719002649),(967,126045163873535462872596498),(970,13023910283276485992489),(972,1071985918628880557),(975,136904701452472),(980,66526963793945),(985,76171182144862936817508547),(988,4612231013361833705528),(989,208915598770235),(994,1053962723623772332),(1010,1720507014487425151),(1013,14295867540),(1021,1080990367829262441),(1024,9372063014105919062136),(1026,9372081033454781137065),(1034,1153054011597381808),(1039,5111721883152100223435504215375928),(1046,96723363737092063024889881),(1055,1117015866313211993),(1067,8892344063958369771673),(1069,633901773527696446896975020218),(1086,136904701452441),(1088,8781505959783715618859),(1089,623994324130717185556929380549),(1091,9187559539075186098344),(1094,837738258288705624),(1096,1720444884228038711),(1098,13872987494499381878886),(1099,136355549855849),(1100,69823841800875090709463190),(1102,1693419987928932408),(1103,13289054361),(1104,1071986469458452675),(1105,4612172440176251256852),(1106,4612231013362907709496),(1107,215509513912350),(1108,25502392428),(1111,3383607),(1116,1062978719374139562),(1118,13208377722364716572713),(1119,2878034374362090684444),(1120,140203773485214),(1122,136904701190297),(1123,13020651699),(1124,1711436585058869325),(1125,139101912670395),(1126,1139541013624758459),(1128,12544470570598344073298),(1129,15772475570),(1130,873802793596797078),(1134,1040455772226789542),(1135,140201558532283),(1136,8892402629445491703964),(1137,959374485789884569),(1140,132507192058014),(1141,1724912746170343449),(1143,3121511),(1144,1387177408666730532),(1147,15503794326),(1148,1711436584387829820),(1149,3088753),(1150,3383679),(1151,3137913),(1152,4686017992406457630776),(1153,3416405),(1154,227807566732857313112457887764),(1156,140204444623079),(1158,3416445),(1159,68727597662296),(1160,11275534393),(1161,1153061708514517182),(1164,25301082174),(1167,140754603040951),(1168,3449209),(1169,120960574922953),(1171,37782510941169116273639449),(1174,113262516822174),(1175,2089134),(1176,1121499123834806441),(1177,38387564200849228763406409),(1179,1148521271623344282),(1180,72544330872018958540005481),(1182,210015244574799),(1184,1035941177416278213),(1185,71939794188723605458084010),(1186,12987052825575353294880),(1188,25636626487),(1189,1067474072261460123),(1190,9335137998564702724284),(1191,1071985919501590726),(1192,115465402853035462605013023),(1193,1085495069049110735),(1194,206716306915383),(1197,131954818482281),(1198,121510263562434),(1199,130306893586637),(1200,14295793821),(1201,113261980008599),(1202,9445872496305608679618),(1204,129208120000695),(1205,1139543212782493909),(1206,1153060609002741948),(1207,11275214897),(1208,210015244632123),(1210,25502392412),(1211,206718387560536),(1212,8523251546600273944726),(1213,169332911333412),(1214,175925820317728),(1215,1585350638228406352),(1219,1441182670104338464),(1221,170428262178838),(1224,111225344864161882050404425),(1226,13208440772759567261766),(1228,1053968769662468258),(1229,1148557009375559868),(1231,1071983718196240547),(1235,23690469438),(1237,12483739699),(1238,206716306890777),(1240,13577560305117418061928),(1241,139654084771951),(1243,571987942693027878),(1244,12987016787981905862729),(1245,14020534422196785750076),(1246,9372081033454781128873),(1247,544997683829112905),(1248,1693419987324903509),(1249,9298167939327208292548),(1253,13208377722364784074822),(1260,9372026982012914884704),(1261,8154447286008756527287),(1263,169328750559252),(1264,3481969),(1266,8560329705973794463902),(1267,139651869827254),(1268,25301082222),(1269,572023680512360536),(1270,15168192699),(1271,1148557009912422631),(1272,1008922878186553433),(1273,1148554810351902895),(1274,15168135351),(1277,1153060609002840277),(1278,12986944727089064615967),(1280,140201558532279),(1281,1396172513293557801),(1282,633898146676441619514552549552),(1283,1860115304400994431),(1284,140204444623080),(1287,15772115107),(1288,13758865594),(1289,139103053717676),(1291,11364329356574859870228),(1292,1148554810352263352),(1293,981874339568910491),(1295,954863182198333499),(1298,8560226109437798326425),(1299,1711436585126076507),(1301,855787295844130979),(1304,572025879736967260),(1309,9335110951675620638893),(1310,132507057873052),(1311,132507192090782),(1312,309519166034519324155938824265),(1313,132506655137993),(1316,16913113277),(1317,8892402629447102455981),(1318,10201341985),(1319,1441205211233746969),(1321,123159933067357),(1323,123155503849561),(1324,959373384130699413),(1326,136350717059177),(1327,136904701305001),(1328,15772180658),(1330,210015244214327),(1331,210019204644991),(1332,563012082002804777),(1334,13355951675504417628234),(1335,792345704409873569320385806396),(1336,25636626491),(1339,70730499357674005679603907),(1340,1062977620265361621),(1341,8892402629444485013660),(1342,8781690621113876734121),(1343,1085496718383702182),(1345,1071985916682657955),(1346,11806479189566885912624),(1348,127557242003592),(1349,117111075815572),(1351,8264970094225002774664),(1352,25301532799),(1353,11275280441),(1355,229254751731771),(1356,2804229396314603143186),(1357,140754200355017),(1359,140754199961753),(1360,616566683747421940270312759481),(1361,1022421581367271574),(1362,72846562137745039782396073),(1363,1693485414709403736),(1364,1441214007326761001),(1365,9298167940976811278525),(1366,127008828022932),(1367,115465402853035462873448479),(1368,120409342566583),(1370,819721659614724116),(1371,11806425148020893351977),(1372,1144037465285779614),(1373,76775349875234927596486857),(1374,218259165700130),(1375,12986944727089064550473),(1376,572023680512360504),(1378,1878057675569782834),(1379,1878059874593038386),(1381,572023680109338680),(1382,109962438058089),(1383,70729171052474814881349786),(1385,1720507014487392383),(1387,136352864542825),(1388,37782916801080430097506354),(1389,127008827957397),(1390,1148548762366976169),(1391,15705137349),(1392,1085496718316200105),(1393,14765694997),(1394,210022828949631),(1397,1441205211032387615),(1399,1144037464883019928),(1401,1693419986855043128),(1402,4464526445387645911059),(1404,14698266782),(1405,127007083389081),(1406,8744815164409612288203),(1407,27918327870),(1408,102266125508775),(1410,1008916829731889305),(1412,1958079),(1414,9445818463005819003055),(1416,4132561623149539852316),(1419,206716306989081),(1420,42540184515162581979670905412962877610),(1422,1139539913106489500),(1423,10403119253),(1424,116561655562329),(1426,1693476617408675961),(1428,13825990823),(1433,15772082339),(1434,210015244656687),(1435,8486403102146783797410),(1436,1040456322787778709),(1439,208915598630997),(1440,12987016787981905887309),(1445,11946778787),(1448,131956831412335),(1449,14295400541),(1450,69822808742670717701832854),(1452,16711614569),(1453,1252017190694215701),(1454,139653010489403),(1456,111225344864159682557222981),(1457,11437733496660439785522),(1460,13624737989),(1462,106664910143639),(1463,208915598811181),(1464,9482747982700109692987),(1465,1878059875398467634),(1466,139103322153108),(1467,115465993148854618477428783),(1468,1843374),(1470,9408686257138100986029),(1471,25636626463),(1472,131952670662715),(1473,83419239239165634297397269),(1474,6973432276343333781560),(1475,6369414459848860486064506487029797),(1476,1139543211977179324),(1478,85772108750997),(1479,1558296054712672282),(1481,1153060609002799260),(1482,126457260581014),(1485,13577560305117418029136),(1487,169328817414163),(1488,100065961246871),(1490,1035930177400258623),(1491,9445746396615687766168),(1492,14227824723),(1493,36574175502958530512158776),(1494,855786745484386458),(1495,8744603470484557111450),(1496,1044962122311409862),(1498,1531277205727518745),(1499,15906545853),(1500,1148518522038804630),(1501,120960977592474),(1502,127558852812995),(1503,136902688047273),(1504,70126220951325229083672742),(1505,140754199847065),(1509,1062978720179380399),(1510,210015244656719),(1511,4464621029227030528059),(1513,5050909321196418182810300444950690),(1518,136904701313193),(1519,1720444884228071486),(1524,1144045709810909342),(1526,1693419986049638456),(1529,11807303349947962114093),(1532,136905372786913),(1533,12544348970109601751060),(1535,140204444623049),(1540,106663500800151),(1542,1058449279075770522),(1543,1720477320760615015),(1544,1053945129424142495),(1545,1148557009375576254),(1546,140754603040999),(1548,990909029634605204),(1549,119860593516741),(1550,4464580494080934035506),(1551,130305551278274),(1552,995399983804268701),(1553,4169315483214023999516),(1555,170428463505446),(1556,9187487476534151176361),(1559,139104395993275),(1561,1085498367583789209),(1563,15906611389),(1565,631420149132809441467375648930),(1566,7416352313939464470676),(1567,124808261599429),(1568,1693479915003781176),(1569,124808798503109),(1571,9408681751889541669027),(1572,1035952722691031239),(1573,1693419987928784969),(1574,210015244574767),(1575,136904768413849),(1577,1387177408465395732),(1579,1153060609002922204),(1581,140754603008187),(1583,107212853936277),(1588,207264519176251),(1590,89620667891861),(1591,1148520721666203814),(1592,210019539738734),(1594,126457259958377),(1596,616563659809352239834249511062),(1597,9445881516151394648251),(1600,123159530381401),(1601,1441218405373272112),(1602,9335110958272690364570),(1605,97318457401512),(1606,106663500832919),(1611,1071983720075387046),(1614,136355549610089),(1617,119860459299015),(1620,986405430141468826),(1621,123709890928812),(1622,12987408609945915719765),(1625,9335124487216131555484),(1626,110514006319257),(1628,9372081033454781276344),(1631,130306423758996),(1633,855784546461098137),(1635,136355549347945),(1636,9335137999664885350570),(1637,202868419051579),(1638,126455112474729),(1639,12483289151),(1646,900803494867959841),(1647,28186763319),(1649,136902688039081),(1650,136901614297225),(1651,28186763326),(1652,138554573144173),(1653,8523224525002509721750),(1654,123709353722004),(1657,113262516986039),(1659,1441220604396503072),(1661,7010587002960048496790),(1662,9482774972959041069206),(1664,7010587004609718722710),(1666,860287595661549730),(1667,207273647194239),(1669,126459072544967),(1670,126459072544918),(1672,1139540462862434491),(1673,123159530414173),(1674,8523276326),(1675,15503605923),(1676,11437936188882120327190),(1677,15705358435),(1679,37782326334112941834706964),(1681,1693453526724714600),(1683,94904624722236330264117283),(1684,1062978719843868847),(1688,9372081033455855206584),(1689,1693453525650972776),(1690,8707921672961711890605),(1691,15503679651),(1693,207270425575551),(1694,227055728476219),(1695,1117015867118518361),(1697,123153423212629),(1698,1711499815500619836),(1699,77380144857966262831407275),(1700,15168192695),(1701,1071985367463542883),(1702,8486403093895547002934),(1704,16644489273),(1705,986394983572717723),(1706,1724945184246636599),(1707,7158138430403755819156),(1708,172627486793754),(1709,10182981076687983411221),(1711,111225787599531549674766384),(1713,12214804537),(1715,108864671596693),(1716,569511057762752311693304676501),(1720,8707921659766834151599),(1721,7010587004609114611861),(1724,8707921675710759395486),(1727,1058470717337813140),(1728,14020660505390139277336),(1729,25637109887),(1730,129208120000699),(1731,71939794188740649968591021),(1732,25301565567),(1737,69827109437544),(1738,959373384130732181),(1740,106664641708181),(1741,61146779990769587085446344505569820700),(1744,129205905408183),(1745,12483272765),(1746,139654084378792),(1747,8523251547150365376687),(1749,126456052408487),(1751,1490995),(1757,11946746019),(1759,1720507014756221055),(1760,227057674838119),(1761,25233924200),(1762,106663500783767),(1763,4686035978764266389524),(1769,139653682085999),(1771,139654083764327),(1775,1724912746103234585),(1779,123159933780061),(1780,1040455772226904233),(1781,136904768299161),(1783,69825565704247),(1785,9335047913926093742274),(1788,140204713124072),(1794,7261894953888432445954298887995439),(1799,187475122028636),(1803,1720504262822486143),(1805,8781708649257691013290),(1806,136902687924377),(1808,279807698323500471701123498016),(1816,9372026982013318119592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2304538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b449987570fb1 0x20c427a87da8097 0x2f63f9884f108e 0x72021c04309d1) (w 0x13e44ad40cd809e 0x89c43880651abe 0x2d62093c8730ff2 0x1940938d5f19ca)) (q (w 0x1efc4f0804f10e2 0x1fe411380cd1152 0x48c5fc887314be 0x218423f81b8819b) (w 0x33443c8859009e 0x9b41f58034824f 0x155432e831f063a 0x155462782490352))) (q (q (w 0x33433081270086 0x24e2308092824f 0x19842e08b371385 0x9245308127019a) (w 0x339414541b98086 0x10c65c85610552 0x27d428981b88447 0x88c47180448373)) (q (w 0x9245308127019a 0x10c33089f50a26 0x88c1b38b368447 0x29844fa85130372) (w 0x6e609380430492 0x7415187c90b45 0x2184111c85910f2 0x6e606681270372)))) (q (q (q (w 0xdec0d4831f09c9 0x195c6d089bd0ada 0x1a9454f822314c2 0x49c33081b910c2) (w 0x3360218249019a 0x9245308a0f16d9 0x21bc2a287f8824f 0x9246dd41b9895e)) (q (w 0x19f4197809a8447 0x10c12483e50102 0x9245a5409b9a36 0xa4c55b887284db) (w 0xb6c13682d905fe 0x1b544f086bf0136 0x36fc3e487cd0fa2 0x21dc04088790492))) (q (q (w 0x7b40a1426d819a 0x88c1368513181a 0x9b670b8dbe83db 0xbe416081070501) (w 0x54c0a1428b8492 0x19f404d85b10a26 0x1b54021824907ca 0x26e3e689e10f92)) (q (w 0x26c14581ed0ff1 0x21dc43c808104da 0x21dc0248223019a 0x26e69b8043019a) (w 0x7040f98537046d 0xdba0a1c2f70b62 0x840a185150206 0x204671814f0882))))) (q (q (q (q (w 0x40e02182490c8a 0x191428a834f0089 0x313c29180430492 0x26c08180810ada) (w 0x1240668877001a 0x40e06688770086 0x2db42288c111571 0x40c286804f001a)) (q (w 0x334124809b0c8a 0x14842ff851c8137 0x92468b40cd8642 0x4e41dc8a2a8207) (w 0xaa40a484468273 0x92409c8c6f0287 0x26c06683210086 0x3840858a1a8273))) (q (q (w 0xa045dc8a2b18f2 0xc8412481030272 0x50c13d41038136 0x10c12480cd0642) (w 0xd3c22240cd8136 0x40c32280cd16da 0xbf2066c0430492 0x38c50d410381de)) (q (w 0x167c08189370216 0x133c021824907ca 0x73209cc0cd0136 0xa04107817911a6) (w 0x15d449b80e3020e 0x167c08183210492 0x4e4066809b099e 0xbdc5be80348207)))) (q (q (q (w 0x284c1a184090752 0x4e408186910a42 0xc840218249019a 0x49c13d40cd8136) (w 0xc8412480cd054e 0x38461d41038136 0x40c56781070042 0xa9c4988c4704f6)) (q (w 0x92404d8321019a 0x2be418e89da8137 0x1114021809b0826 0x10c322865d0c06) (w 0x32e2066c2490136 0x19742b085b714f2 0x25c02184d9019a 0x110c1fc40cd8136))) (q (q (w 0x9bc01a8d571776 0x354c2ad8bad063a 0x92432284130a2a 0x1f14010836f19ca) (w 0x33415480430136 0x33945448cf28207 0x13142234139819a 0x840818c6d0492)) (q (w 0x33402182a90f8a 0x158455041438136 0x31b422481430272 0x8406682a90206) (w 0x40e021809b0f8a 0x29a09ccab10135 0x33415481390292 0x92402186450206)))))) (q (q (q (q (q (w 0x2be2021c09b012e 0x29845998d53018a 0x92404d84130086 0x5fc1568cb88087) (w 0xf1c61b8d868137 0x562066c4a50f32 0x68c26c80430136 0x9ac2858123141e)) (q (w 0x33423b83c313da 0x1364021833317d2 0x283c0d188770826 0x3364608be88137) (w 0x21da081c0430222 0x44427241398246 0x27b4285809b0272 0x163a0a1c04313ce))) (q (q (w 0x5261088095119a 0x16bc58e82bf0b1d 0xd40868d7f1b2a 0x50c6428a130292) (w 0x27b4463804313ce 0x1a441a1410d8206 0x434081807c8293 0x50a081c10d0d1a)) (q (w 0xf7c22240198032 0x641a188cb0ce2 0x27b4081858905ae 0x26432d4019918e) (w 0x67c46f84e509ee 0x11144b0844908a2 0x164c1a68351077e 0x14441648111019a)))) (q (q (q (w 0x26c021801914c2 0xf842254019941e 0x128204dc3c51836 0x21e404d858f0b2a) (w 0x33443b880f11be 0x283c6a980470212 0x6416682cb14c2 0x32fc2c7409b8086)) (q (w 0x279c26784c3076e 0x111c0048d530136 0x11c0218109019a 0xb3450782cb14c2) (w 0x279c30a409b8032 0x26c0a485af0972 0x11c00480cd088e 0x4245308a0f1aa6))) (q (q (w 0x10c00c82cb059a 0x26e09c84c28033 0x190c2858a3b088e 0x1122066c019004e) (w 0x27b46598a4b0f66 0x111c6108027019a 0xf842c740cd8032 0x111c066810387de)) (q (w 0x1444023833e819b 0x250c2c688cb0c86 0xff422841099506 0xb4416a8643020e) (w 0x4240f885af147a 0x646108103004e 0xd342224103819a 0x40c32188c70b26))))) (q (q (q (q (w 0x298402382d88207 0x2a0c0668103020f 0x354c16c40cd8032 0x386c463410394c2) (w 0x2a0c06681030c86 0x1fac01340cd8032 0x29840e08009008e 0x42606680191506)) (q (w 0x29643ef823d1a3d 0x10c40787eb00a6 0x9c23c82db14c2 0x21dc08482d301de) (w 0x2a0c06681c11426 0xa740ac41098032 0x1914285810904d6 0x3340e0804314c2))) (q (q (w 0x162a084c0191506 0x11144e183ef07c2 0xeec4b08026821b 0x257a088c58b1142) (w 0x128c22b414387de 0x11e450988830293 0x31c43c8069088e 0x25841b1834b125e)) (q (w 0x231c0888143004e 0x7040e381090c86 0x252a066c043019a 0x34c2084c0211842) (w 0x1c22880990bf6 0x111c1b1834b163e 0x11cc2cf4099888a 0x53e1b18111800e)))) (q (q (q (w 0x53c0d983770221 0x9c2d78a3d0132 0x19144f682d50212 0x50c2c18581176e) (w 0x26606680190afe 0x34d445c83510841 0xb4416a8643118e 0x361404d41098382)) (q (w 0x283c1628a610206 0x42417b81c1004a 0x196a04dc0190132 0x11440e584d309ee) (w 0x22e406c83510986 0x2eb432188c71a6a 0x70401280430136 0x6404c810905ee))) (q (q (w 0x231c1a68d34804b 0x111422381070c86 0x283c00c81c1004a 0xeec16740258132) (w 0x11e0238a610a22 0x17ec43c814907b5 0x11e45098cab0706 0x11140d98ca918be)) (q (w 0x10c53083650776 0x9c3f58047019a 0x26e5078099004a 0x366463858713d9) (w 0x9c3f580470136 0x283c0668019004a 0x102427240258132 0x1a4676892f00f2))))))) (q (q (q (q (q (q (w 0x31c0e284510952 0x14441b1834d0696 0x11e4b080210046 0x94023800901b1) (w 0x640218a0f0132 0x2f4c29a4019819a 0x1a4446685a4804b 0x105a023c01903fe)) (q (w 0x11bc5f980410a32 0xc340c88285136e 0x216428288611bce 0x2164216871510de) (w 0x1afc42488730e3a 0x1f343e8874f13c2 0x203c56987cb0f92 0xe0c012407990f2))) (q (q (w 0x10c322823b00f2 0x96348808103fe 0x6402381c713da 0x16bc0648595141e) (w 0x266321845a808f 0x283c46685af0c8a 0x160c20485a48137 0x640ff8691119a)) (q (w 0x11c0198024818f 0x6404d88c7018e 0x16bc04c80c90b2a 0x1e2012ca0f119a) (w 0x8ec2d780c90b2a 0x20400c81ff0086 0x58468282d4808f 0x1f464b804680f3)))) (q (q (q (w 0x16bc07180790132 0x6401282f11852 0x231c0218a0f119a 0x640ff85a4808f) (w 0xb542fc84090b06 0x38c46680470b06 0x19142d7802505e2 0x283c46685af0132)) (q (w 0xec17580b2804b 0x3ec1a486b10de6 0x1d3c237846d0082 0x1f2c3e481310e3a) (w 0x25240c88def136e 0x2d6a020c23d050a 0x96422986af0dce 0x8f41428bf311d6))) (q (q (w 0xc34240847b1a32 0x1afc3e587270e3a 0x47419e40478fa2 0x121c11e828517e6) (w 0x11c423822b08e2 0x1f4438e87270d7e 0xc34342830d0f96 0x232c34883cb10f2)) (q (w 0x11e433e82f105b6 0x7fc42c8043101e 0xb9a023c0250032 0x17ec03e407982ee) (w 0xf5c020407d8d22 0xc34142833b044e 0x1f4435f887310b2 0x7fc021880f056a))))) (q (q (q (q (w 0x27b40bb8c968133 0x1a042858bcb0b7e 0x20404c809b95a6 0x10c0238a0f004a) (w 0xb6c00c807d10f2 0xeec16186448133 0x203a059c8cb0a22 0x355c03880430322)) (q (w 0x3432037c8c700de 0x2e3c0d540c79c3a 0x2164021806f0156 0x1be3e4874f03fe) (w 0x2b4a063cdc5018d 0x27b428580c700de 0xb6c17c80990166 0x11c50780250102))) (q (q (w 0x6403e88790086 0x10b40c1861c808f 0x13fc285823d0e2a 0x203a037c72710b2) (w 0x21cc43c80430496 0x1e2059c0810133 0x1bc4f680b31796 0x19f4614809b0f96)) (q (w 0x283c0128081008e 0x1f443c8043101e 0x13a2012c01903fe 0x2122012c0250032) (w 0x108a00cc0510032 0x1d2023c0f70616 0xf452780610dc2 0x1861428d190966)))) (q (q (q (w 0x71c5e58afd04a1 0x64006406f8a16 0x65429d4019804a 0x7ac50c8637080a) (w 0x1a544f98c7b08ea 0x2182012c5550bd2 0x1d64248051001a 0xad403a847b0081)) (q (w 0x21e40ff8859085a 0x2124020c043101e 0x212402888770d36 0x337203cc04900eb) (w 0x1f627684ef0832 0x1c7403f805318a5 0x184c00e88a90f7a 0x10c0f38019101e))) (q (q (w 0x195c03c8877118a 0x1a9204dc0750aba 0x157432b804300b2 0x2fe4003405980ea) (w 0x2aaa02cc07500b2 0x14b4223809509ee 0x65c56d8c090fd6 0x23dc39086430852)) (q (w 0x26c02c818f010a 0x6402180790cae 0x1662ae8075118a 0xab203cc01d0545) (w 0x1c042c79f10fa 0x10c03a805917f2 0x256c1318680812b 0x64032809500b2)))))) (q (q (q (q (q (w 0x164021808510f2 0x256c12e8872810b 0x21f4309409b90c2 0x1efc4f0809b0167) (w 0x1a6c62d88771152 0x19404a8059010a 0x25452940858032 0x11a4042808110ee)) (q (w 0x282422b8878812b 0x2542aa80590086 0x14b204ac0850102 0x14f4321850d1aa6) (w 0x30cc61f409b8066 0xf1c47186451492 0x23a404088c71aa6 0x9469b809b006a))) (q (q (w 0x1d420980190aaa 0x26e0218059055a 0x26c1d6847d0889 0x9443c80810aaa) (w 0x10c03a8059010a 0x155404a88590cba 0x8f40684025810a 0x1f2c38e82db101e)) (q (w 0x21e404080650d02 0x12e433a80430d22 0x21dc2ca80751196 0x21600c8025003a) (w 0x2566b3852913d9 0x11143f58d3706ca 0x21dc46584b9010a 0x9403a8019003a)))) (q (q (q (w 0x14341c18a76810b 0x176404a85508137 0x10c221809b118e 0x19f425c8019012e) (w 0x34dc04280250b2a 0xd2c29c409580ea 0x154443e80a706d2 0x6c080409b8892)) (q (w 0x26c2ad86550b6a 0x10c69b80950892 0x12ec33b800d00b2 0x2142ca867d0972) (w 0x64012801d10ee 0x69c43c402580ea 0x23bc45e40598086 0x2f4425407581ea))) (q (q (w 0x27c443b849b00a2 0x10b404887de810b 0x2f0c33c82db10b2 0x10c40780410d22) (w 0x7fc01280191a36 0x14443b800d1852 0x12409c40419092 0x237c46381a88123)) (q (w 0x1242708e1d06c6 0x25601280410122 0x15f4345868d1101 0x122c497819b0342) (w 0x2f0c15588730152 0x3a404a807f1bd6 0x1fac22484470986 0x228c4f0878300a6))))) (q (q (q (q (w 0xa1417687bf00b2 0x24400e8d1b1152 0x10c407823d004a 0x194020804910ee) (w 0x15202cc0190742 0x9402c84a301ca 0x106020804910ee 0x38c202cc0250132)) (q (w 0x9400c8043099e 0x10c03940918082 0x21ba039c0250032 0x21c443987f900ea) (w 0x16426c885900e6 0x1040128043101e 0x4202cc0910032 0x10cc355818d010e))) (q (q (w 0x51c5638709055a 0x1de43bf865b0d72 0x22f436e86910316 0x38c44b7828502ae) (w 0x21cc6d787f910de 0x346c021880f10e2 0x25c42c80250372 0x10402c887710c2)) (q (w 0x46048801900ca 0x21dc43c801d0941 0x203c008808101ca 0x1c92008c0190086) (w 0x136442c8a0300f2 0x1c9200cc0111046 0x208c00c806d01a6 0x60426782610022)))) (q (q (q (w 0x9634885e68033 0x6443b81810102 0x2c644b08a3c8033 0x24bc108820b0dea) (w 0x1a542f184e10d1e 0x16f41564041899e 0x1042b68df90cba 0x60413080190087)) (q (w 0x28242b187f88033 0x27844c8887280b3 0x4441183530f7e 0x1b42a1887280db) (w 0x11fc43b806519d2 0x136442c886110ee 0x562036c059099e 0x1ce223844504e2))) (q (q (w 0x16403680490049 0x1cc2da804480db 0x1ce32d86571786 0x29b428080af0571) (w 0x1efc3db87830e56 0x165c18082df06a6 0x20f4024887708fe 0x1b43f8883b106a)) (q (w 0x133c122805900ca 0x4441184d910b2 0x1242de40198032 0x1fc221804480b3) (w 0x104021805902b2 0x3200cc2610032 0x446d240418246 0x16fc1d74043899e)))))))) (q (q (q (q (q (q (q (w 0x195c003837f01aa 0x203c18a89ab0506 0x10452f8bdd0aba 0x1e0218011099e) (w 0x340038bf90245 0x1c05a800c800f 0x1f7c0498836800f 0x2e5403888610ff2)) (q (w 0x1ba400382a90c46 0x208c040887701a6 0x64437400d8022 0x344078a6510f2) (w 0x20443b80d30f92 0x196a006c0111046 0x44411800d16e2 0x21dc0288849000e))) (q (q (w 0x1e543e9400d8102 0x241402e81f500fa 0xb74537842d08f6 0x21640088823047e) (w 0x1a4448f806509b2 0x340038117010a 0x342f3404189b2 0x184416388608087)) (q (w 0x3400380d30f22 0x116008882310ee 0x16600380110c4d 0xdc0c3873b0081) (w 0x247c03280590b2a 0x45c04289f10d22 0x343fd80070022 0x11201bc4d910de)))) (q (q (q (w 0xdc08280430d22 0x221a01bc01b000e 0x21ca020c00d0506 0x1c4304043806e) (w 0x1b600880de808b 0x1d600380491009 0x13cc277847b0325 0x208c50f881e80f3)) (q (w 0x21dc02880070022 0x20dc20c8b9a810b 0x11ec4dc408792b6 0x212423d8cac8123) (w 0x25608c81ee8127 0x1f3c3b8807d10e5 0x21e437c80110fca 0x269c03c407d808a))) (q (q (w 0x1f6c42783070236 0x21e403e86f908f6 0x11400380111046 0xa3203cc00b10b2) (w 0x1f643b808500a2 0x20c203cc07500f1 0x21dc67480511482 0x158c006408580ca)) (q (w 0x1b4006cbff1412 0x128c02a406d800e 0x20443b800d00da 0x21dc00881d2801b) (w 0x3448488790102 0x1560038b5c801b 0x21ba036c0111046 0x16641704081918a))))) (q (q (q (q (w 0x293439c8e210e3a 0x89c3ef82b110e2 0x2444219843105ba 0x190416e82b08133) (w 0x145c68d8099047e 0x208c02280070ff2 0x26600680650022 0x26404dc00d10e5)) (q (w 0x21643488a9f123e 0x12428b81b909b2 0x266024806d0cc2 0x3441e8041006d) (w 0x4141cd889e814f 0x29c1588007189e 0x216447c87c30d7e 0x11400380df09b2))) (q (q (w 0x4443b8da3001a 0x212424780990a2e 0x10400680428133 0x2d7404c83890a2e) (w 0x10e00380111046 0x10c15380751091 0x1ec67e865a80eb 0x247c25f40a7854e)) (q (w 0x1844520405980b2 0x11402488770ad2 0x29c26c8859001a 0x145c2a188490712) (w 0x21cc03a80430132 0x9d42284043801a 0x234c6a4838305ce 0x332c04340758a16)))) (q (q (q (w 0x44411807500ca 0x5c27c8879008a 0x21bc006824d14be 0x21ba03ac09b0086) (w 0x10e03a83290086 0x1d602185fd0089 0x135c1c184db0ee5 0x216404b850b12d2)) (q (w 0x10c028887700ea 0x21e0b8809680eb 0x10b423d82dd1209 0x17403a808710b2) (w 0x11437c805110ee 0x120c1268a5f1222 0x208c11f8043086a 0x1d612687df0022))) (q (q (w 0x1e402cc69100b1 0x2c00680070022 0x21dc153843500ea 0x21e203cc04300a2) (w 0x1e443980a703ba 0x2c42c847b001a 0x10c022843500ea 0x12c01b887880f3)) (q (w 0x21bc08b80410136 0x2c42c847b00f2 0x10c022843500ea 0x1c0088058806f) (w 0x2c0288877001a 0x2d74021843500ea 0x44411803719c6 0x15bc5ae4037800e)))))) (q (q (q (q (q (w 0x10600880071046 0x340038567083d 0x444118b5d0082 0xe5c2284041800e) (w 0x554038821d0892 0x309c4c58a8500a6 0x23c412c81450602 0x203c4118bbf0506)) (q (w 0x1c742b380371356 0x1f0c35f87bd0e4e 0x368c26c885911f2 0x10433f871310ee) (w 0x182021c0450022 0x287c1428259008e 0x1c7439386bf0086 0x11fc47c87bd0f86))) (q (q (w 0x1c4c43b80511b46 0xdc4d5880f008a 0x10426c88590cfe 0x1fca021c0111046) (w 0x14423f884f14d2 0x208c180800d008a 0x11e01b880f0022 0x208a025c0b31535)) (q (w 0x3443980110ec2 0x21bc01b880f0086 0x192020c0410096 0x29942bc887913de) (w 0x1cd406988fd10ee 0x340228aa90e6e 0x208c16e83010082 0x21cc01b880f0022)))) (q (q (q (w 0x1fa021c00d10de 0x11fc1aa80530102 0x2bfc43c84d910b2 0x104024887701a6) (w 0x203c00888230602 0x10c3fc8045006e 0x145c00c80548087 0xdc40780430082)) (q (w 0x1ca025c0111046 0x6402580490d4a 0x3400380430a2e 0x660208037101e) (w 0x44021c69110b5 0x136400c800d000e 0x124462807c8093 0x6401b84d907ce))) (q (q (w 0x1244628aee8093 0x12600c8011000e 0x1c00880430109 0x64020800d008a) (w 0x21da021c4d910b2 0x10c60a8691008e 0x256c00c84d910b2 0x1b40248041001a)) (q (w 0x21bc006804910e6 0x1f3c3b880928087 0x11443c887314ce 0x216401b8041001a) (w 0x6402185170016 0x1a445e140478022 0x1afc57580608093 0x1f0c14283550e4e))))) (q (q (q (q (w 0x368c4dd8a1f0f7a 0x1c43b849b00a2 0x2c01b880f008a 0x208c00c80430a2e) (w 0x10402d40458022 0x10c28b800b10b2 0x4401b88230032 0x1140238049000e)) (q (w 0x340238045004a 0x1e02185170082 0x1afc196882d1b01 0x2e3d387b1121a) (w 0x360e3831d1549 0x462c680b70b15 0x193a00cc00710e9 0x13043de892114ae))) (q (q (w 0xd3c00c83f510ee 0x2db403d89f5099e 0x83c0e18c6f0506 0xcc19084d9079a) (w 0x3840024025925e 0x5d416882d91332 0x941408bb9041e 0x92426c892f005e)) (q (w 0x9a444740058642 0x25946644025800e 0x78c40a8cb30a22 0x136407782fb03d2) (w 0x315c2d483250bc6 0xbe2d4899b0d26 0xde1f485c7125d 0x10603789530069)))) (q (q (q (w 0x21da021c955101d 0xbc43b4045970a 0x24345298662808f 0x102024c0430f4e) (w 0x4341b540418a16 0x33c1a8834d0746 0x71c10d842f0b26 0x133c26c88df006a)) (q (w 0x12e2f184e3005e 0x190c288800905b1 0xd40258a83038e 0x10402484e111be) (w 0x18943158629008e 0x64271830f006e 0x165426785e309b2 0x371452b4009947a))) (q (q (w 0x14443218d951aae 0x289469f40378a26 0x1060038c4306d6 0x365401b80e3088d) (w 0x144c10d817b0082 0xd434685850a22 0x1eec5138820806f 0x248401b80428083)) (q (w 0x21642ca80410f7a 0xde003887509b2 0x2a8c1418c4110e9 0xdc1938b6d154a) (w 0x216402087bd1242 0x165426785e309b2 0x144c00485ab147a 0x18ac31285850a22))))))) (q (q (q (q (q (q (w 0x21dc00380350c52 0xde27184e1005e 0x31241cc839b0c6d 0x82c27084510142) (w 0x178c01b868f125e 0x28f432185110a26 0x1c5432784368087 0x10b45c787631242)) (q (w 0x79c24d8d3f103e 0x38c0218447000e 0x136442c8d570156 0x2451e802f099e) (w 0x1444289864309fe 0x247c2f1868f05fe 0x249c3f34043806e 0x1c434888f1056))) (q (q (w 0x11e452b83f0808f 0x1140784049888e 0x11c02484bd1a7e 0x371460481e7024a) (w 0x165426c88590086 0x24289851109c6 0x247c267802f147a 0x178c01b868f05fe)) (q (w 0x2c4bb4043800e 0x18c24d8d3f004a 0x247c17f80431b2a 0x144c28880370d1e) (w 0xbc26785e309b2 0x2e0038009147a 0x1f7a012c4df0031 0x1ef44908875162e)))) (q (q (q (w 0x165400488610082 0x1c26c8859099e 0x21da01bc02f10ee 0x6bc1f14043911a) (w 0x138434b85e50cd2 0x21bc29f84d90a8e 0x24846a8814d0c9a 0x1043de8823000e)) (q (w 0x320426c885910ee 0xddc50088d48083 0x3a4226404586f6 0x1a427080a31282) (w 0x164c580804506d6 0x10403d84511946 0xdc43a84d90086 0xbc26785e30016))) (q (q (w 0x28f42d685ab0b2a 0x782005c0070012 0x189457e8a7f1602 0x16b4004800b182a) (w 0x294c196400989b2 0x21dc6e187a7121a 0x29fc29f887509b2 0x2e003802f099e)) (q (w 0x368c47c814b1041 0xde48684d910b2 0x1634005820f125d 0x2e00485e30a16) (w 0x2c020cbcb125d 0x1a34586400b8012 0x35c428883c507ba 0x2426c83231a52))))) (q (q (q (q (w 0xa62021c92f0066 0x21ac41087f7199a 0x21da022c00710d2 0xbc005804508fe) (w 0x11626c8859099e 0x1ef4490816510e9 0x1140038877065a 0xf12022c00b005e)) (q (w 0x16342c785111492 0x10c02281c71286 0x178c26c892f0066 0x24ba021c009005e) (w 0x3602185e3001a 0xa5c582854701d9 0x218458b886f0fbe 0x368c01b87a714a6))) (q (q (w 0x30f2022c87709b2 0x11e02980710226 0x2c9450b86b70846 0x151c41185e5101e) (w 0x35446d180ed1356 0x11c4be4049800e 0x225441c86b706aa 0x117c02488251022)) (q (w 0x1e9c3de864f0e3a 0x11fc47c87250e6e 0x136442c8da3006e 0x21dc0038d5110c2) (w 0x2c01784cf008a 0x37201bc0190086 0x11626c890d05da 0x225422f80ff1071)))) (q (q (q (w 0x14fc004809d10c6 0x35443278c810c9a 0x3443b80450f4e 0x178c0218019006e) (w 0x1c267802f0016 0x151c07f8b248017 0x193c29f8c810016 0x21dc02287a70c9a)) (q (w 0x10c01784cf1aa2 0xdc04e800d0032 0x2600385e30012 0x2e5bf82030da5) (w 0x15c2006c007112d 0x1c43f402f800e 0x10e00387e6806f 0x205a022c0070d45))) (q (q (w 0x1c1574047800e 0x14600386a68097 0x20fa02ac0070565 0x1c4004059800e) (w 0x186003872880b7 0x2b5a031c00714b9 0x1c0d24065800e 0x1be0038c9c80db)) (q (w 0xf3a039c007198d 0x2db41404007800e 0x1e61b58aa680eb 0x143c0ba850d00e9) (w 0xa9413e40758c86 0xd442c9407d80f6 0x84410c86430f12 0x2de40b48cfb00fa)))))) (q (q (q (q (q (w 0x325a03fc07b113e 0x9fc32187891612 0x1f2040c16d19d6 0x20203eccc31652) (w 0x295c00c408180f6 0x21e6b18018810b 0x59a01bc297006d 0xe2463a40938a1e)) (q (w 0x26612783e4812f 0x20204dc4b91245 0x142c2074081854a 0x23e2b2808e8143) (w 0x325a051c2490279 0x14441c040a78a1a 0x2ae2a684f08153 0x27ea057c3d10e85))) (q (q (w 0x101c20e40b38d3e 0x2de1048aba816b 0x216205ec63d0969 0xf0c42c40c7877a) (w 0x33626b88588193 0x2162067c3c110b1 0x131c42c40d1893a 0x366264885881ab)) (q (w 0x216206ec4cb10b1 0x129c42c40df8956 0x2fe05f885881c7 0x216205dc0bb10b1) (w 0x354c42c40e5895a 0x3be23b885881d3 0xf22078c4690789 0x11a450d40f588d2)))) (q (q (q (w 0xe234800281ef 0x4207dc46909c9 0x2bec05a4011813a 0x15640b683ea816b) (w 0x40e0b5837c8203 0x41630c83d50c35 0x41e28781731781 0x348a086c5570169)) (q (w 0x252088c40700e6 0x25620c84f3157e 0xe345b0800f1289 0x75c2a7845f071e) (w 0xdcc04a41138832 0x106422f861b0226 0x44e34981c8812b 0x232c22085b10829))) (q (q (w 0x138404d8a0f11be 0x11b43a68356822f 0xf4408a84eb114e 0x4662f48c12822b) (w 0x227c03d889913e9 0x3a426e411d8492 0x143c03a850d019a 0x143c4f6412393ea)) (q (w 0x30e06180ee824b 0x33629980cd0069 0x35a209cc387113d 0x9ea003c789000e) (w 0x1e9209ecda712c6 0x2ec07741438f02 0x526067858a828f 0x52e11088fb0819))))) (q (q (q (q (w 0x52628585f50291 0x162a0a6c5d10b89 0x3a20a7c0c90a22 0x53e05d814f14f6) (w 0xe720a9c48515b1 0x14c20abc4851c1e 0x25ac318415986c6 0x19f20b0c5f10d26)) (q (w 0x9c509844701d6 0x22bc35b41678b76 0x12cc13341698f4a 0x5ae14b87b10d7e) (w 0x24ba0b8ca3f1991 0xd2c0dd417396fa 0x5d6222867d183e 0x25120bbcacb1045))) (q (q (w 0x5e641b8873149a 0x5ee3d288fd03bd 0x30e0618adf0889 0x19e20bfc5b30cf9) (w 0x3da0bfc17f00a2 0xc60de81cf0062 0x111a07bcadf01dd 0xb6c55a40c38186)) (q (w 0x2dd4029806f02ea 0x5d605980190962 0x2c7460680210881 0xbdc63684408307) (w 0x3ae58f818301d6 0x2ebc33e4183888e 0x61e46588c702ce 0x61c4d581351045)))) (q (q (q (w 0xd8c04d808710f2 0x3f41444135888a 0x2484699880f001a 0x1f2c0da40fd8e4e) (w 0x4d4075831501fa 0x12c45ba8053163e 0x377c41140fd82ea 0xd8c04d818703be)) (q (w 0x23ac533418b888a 0x62c075882305ba 0x21e40218b75163e 0x12c407e804700c2) (w 0x39c5c4404782ea 0x1a7c2128ba709fa 0x11e2588175008e 0x1862588a0f04ed))) (q (q (w 0x21e4037817b0c99 0x30fc2c840e7810e 0xbec0f180fd96d2 0x2c742d780611422) (w 0x111c222806901ce 0x18600c80470962 0x1c6431888fd00cd 0x19cc38782590a7e)) (q (w 0x1a42d9894d05b6 0x26ac34f808700a6 0x21e42588447185e 0x18600c8061008e) (w 0xd0c49185491a21 0x232c01880d480cf 0x4d2073c027118e 0x26c07380c30006))))))))) (q (q (q (q (q (q (q (q (w 0xd8c52c806900a6 0x12c42238061088a 0x3c406a4003808e 0x144c0df85910806) (w 0x1a404d80270b5e 0x111c222836314b2 0x18402380030962 0x13f408f8b928007)) (q (w 0x184001869f084a 0xe26784b1008e 0x11e33e81e50145 0xd9c0758b1f030d) (w 0x362030c44506c6 0x61c0b380470062 0x184033806914b2 0xd9c5ba83b51196))) (q (q (w 0xc6258844506c6 0xc740628b550a29 0x2de46368b8d033e 0x27d41a78c3f0046) (w 0x111426882490062 0xc65ba8b1f0962 0x1bc43c829702ed 0xb7418386b4808f)) (q (w 0x10c4118295047e 0x14c023804390f2 0x11e0018b750062 0x3432688ff0fc9) (w 0x267a033c8f700c3 0xdfc049850f062e 0x2e345b6802100c2 0x10c43c829700ce)))) (q (q (q (w 0x13341da8363006a 0x11140298031008e 0x2dd400184d10962 0xbc59c89e48063) (w 0x19c43c402f9282 0xc7403e802f00b6 0x5bc13e82831ae6 0x133401a8b7514b2)) (q (w 0x227c1a5878909a2 0xc403d84b1088a 0xe26780b30006 0x28fa017ca910c9d) (w 0x3bc018c14f017e 0xeec2c54043818e 0x252440640478a22 0x16c03a89f480b7))) (q (q (w 0x38c11440618bda 0x49409c842a80cf 0x5fc465836514b2 0x23f4033844500d2) (w 0x38c14b864f0f4a 0x19e07184470006 0x964326823d1a99 0x10ac3e5871d1242)) (q (w 0xd9452c81250272 0x14c0bf82db1196 0x164223844500d2 0xc14b80e300ce) (w 0x16a40638d1080cf 0xd0c0e3805102e2 0x19c00c407581c6 0xc29980cd00ea))))) (q (q (q (q (w 0x40402a406790f2 0x42c604803504f6 0x27d42878acf0a1a 0x17b44ec80610492) (w 0x164017405b80b6 0xcc07d4061852e 0xb640a08c11159e 0x2d4c3d440338492)) (q (w 0x27d40198b1f0fbe 0x1a0417f805b00c2 0x193c3d288fd0d0a 0xc14b806700b2) (w 0x227c08e8d0a8067 0x1a1417f831913ea 0x2ce4556405b8066 0xe0c1c289ed01f6))) (q (q (w 0x14fc2a3883900ee 0x2484327864d08be 0xcc430805b0f96 0x640338003052e) (w 0x18cc205897e8067 0x9ec02a8199032a 0x218403081270502 0x10544658047118e)) (q (w 0x1a1434082ff0b7e 0x1e943d788fd0ee2 0x1442d480590c9e 0xc14b80330686) (w 0xbfc3388400808f 0x23f404e868504ee 0x193456087a50b7e 0x3046c240598686)))) (q (q (q (w 0x14fc2a3886f0bc2 0x16a414b804700b2 0xcc001834300a2 0x20da019c8790032) (w 0x1f2c490864f08be 0x11e14b886114ce 0x218422f8d890c9d 0x1460018033052e)) (q (w 0x248410a85470c99 0x1f643e5875b0102 0x2074065822d14e2 0x11c14b886100a2) (w 0x21e400c80030066 0x11e00188608067 0x111c465806902fd 0x2e841d240519246))) (q (q (w 0x6c447b8c330a1a 0x16604d842b03be 0xdba015c02b11ed 0x840158515196a) (w 0x27d416881410882 0x26c46580590492 0x100402881828043 0x1a0417f85bf0042)) (q (w 0x26c46580030d0a 0x2e8404440218066 0x143c321810f1b8a 0x16605b88f70a1a) (w 0x1f7c028809901fd 0x193429f80331882 0x162028c003052e 0x2dc287802b0a16)))))) (q (q (q (q (q (w 0x1934231853f00a2 0x843e589210c9e 0xa5c04d88cb008e 0x21e400c80330006) (w 0xae06481588043 0x1a023c8d30f12 0x11c599844f1a02 0x299c17f8da1076a)) (q (w 0xd8c22380c30d0a 0x1e06680e3088a 0x14c01089df1045 0x1c3e5871d052e) (w 0xcc07184470042 0xce0108d82800f 0x1c2c3558ac7036d 0x2c40fb8b830dbe))) (q (q (w 0x320c12c82b70256 0xc1c16e897b1ab2 0x1afc58b8823047e 0x1f4438e89210e5a) (w 0x218401987cb0f92 0x840038297086a 0x1e43c80190006 0x309a010c17910c1)) (q (w 0x76419a800f030a 0xd6412d870f0722 0x11e4223844500a6 0x117c4df8945157e) (w 0x20dc43088730832 0x1c14194880f1b5e 0x1eb43a587a70e36 0x1ebc3b887a5115e)))) (q (q (q (w 0x1c11c806f0c9a 0x238a007c003052e 0x42407e88df0152 0x12ec25c86710382) (w 0x283c2a482771426 0x25411880210686 0x20dc430886f10e6 0x1eb43a589e10e0a)) (q (w 0x193400787af0ee2 0x8e40378003052e 0xddc0d9400f800e 0x3d40b988c706c6) (w 0x138411c870502ce 0x45a010c09b1196 0x3c01083430d16 0x2c32007c019000e))) (q (q (w 0xda4213844512d6 0x284449682ef014e 0x25b427087490656 0xc34989130bd2) (w 0x8600780070652 0x9640ce80390625 0x2b1c45787710116 0x5ac38d872d048e)) (q (w 0x1e9c3d287af05c6 0x5a2019c2dd0c9e 0x20dc47b811100e2 0x218414b808508be) (w 0x349c0144039901e 0x1e9c0c0863b0e5a 0xe432784d50066 0x21c4407887305ba))))) (q (q (q (q (w 0x8443088230bca 0x1c1421a83291356 0xc14b800f000e 0xffc07840218a2e) (w 0x4ec65985930046 0x142c2f98705027e 0x37cc223402391a6 0x1346cc88f70892)) (q (w 0x142c12986450046 0xca4003800f0042 0x1b946ad4021800e 0x11ac09587a90d66) (w 0x356415b8433015a 0x2b143a8897b04b2 0xb7411f871b0e5a 0x187c1c984448047))) (q (q (w 0x24bc22881610d26 0x87429f800d0a8e 0x1adc19d864d00e2 0x8c39287370f4e) (w 0x179440782910ff2 0xb7411f886f10c2 0xa5c0108d1b1046 0x10d40018705001e)) (q (w 0x29341cf4029800e 0x272c1b8889f010a 0x1df43b883050b36 0x1ebc0fc802313c2) (w 0x193438787a70f5a 0x44c00688730462 0x10d468d88710052 0xc43082970e0a)))) (q (q (q (w 0xb7411f802110de 0xa6003800f1046 0x8c5f9803d0179 0x25ec11f85e5101e) (w 0xcc2011c8230e36 0xce35686ab087e 0xdc4235889f0049 0x4a409585250576)) (q (w 0x1b5c0ed841a804b 0x10cc0128abd0066 0xb7411f8bcf1c0a 0x169a012c86115d6) (w 0x1e1c0fd8619020a 0x1aa400086ad044e 0x1ec5454033825a 0x1e240198b9f0fbe))) (q (q (w 0x25ec02982dd0c8a 0x1b945c1403389fe 0x46c20d82bb005a 0x261c0ed81d10606) (w 0x8c012803303aa 0x1dc435f897b15d6 0x2b144f0877d115e 0x1ebc3d8871b0e5a)) (q (w 0x1c3c3d387ad0f4a 0x2400688730c9a 0x8fc16e80290ae6 0x84430882310de) (w 0xc21a8661052e 0xe00780070e0a 0x24bc56e822f1409 0x1a4c2f4855909c2))))))) (q (q (q (q (q (q (w 0xe0018018800f 0x2122007c2410485 0x50c62540218006 0x21cc0018849106e) (w 0x8e00c887110f2 0x312a012c07f0fbd 0xc42488371232 0x1fc407402990e6)) (q (w 0xa8414787f90fbe 0x37401a402d853e 0x203c027886e8067 0x21cc014830d0b92) (w 0xa418388230046 0x15404189788047 0x17d409e8035057a 0x27a455340298bee))) (q (q (w 0x21e401180210872 0x2fa416c40238032 0x231c6048b6d0426 0x2de45de845114fa) (w 0xdfc049855f09a2 0x21c42e189b08073 0x646e187ad13c2 0x13ea01ec07310e6)) (q (w 0x25bc188861b07e6 0x170c2cc8bdf166a 0x278447e887310e2 0x646e187ad0f4a) (w 0x139c01c8073007a 0x346c940398712 0x8c01c801904e6 0x29f45bc403990f2)))) (q (q (q (w 0x1f7c203886e807b 0xa5c5c0829b1202 0x333c411823f05ba 0xf2023c8731092) (w 0x11c43c403d86fe 0x8c00180390032 0x5b405c8bc08073 0x253a023c50b0abe)) (q (w 0x14fc006804d86fe 0xdfc2858bb080a3 0x16e29f800d00b3 0x8c02d8a910c99) (w 0xdfc2a940618072 0x16fc638802880cf 0x142c030824900ce 0x16c32687a511fa))) (q (q (w 0x21ba014c0390046 0x1e9447e880f1122 0x60400940618c9a 0x1f7c02a845d00ba) (w 0x9e4140807100f6 0x24041ba82ff02aa 0x924424886f1bae 0x1b143a3802900c2)) (q (w 0x4845bf8b350dae 0x1eb43be88730712 0x1ebc37687a511fa 0x8c02d80030c9a) (w 0x1932009c8790072 0x19a014c05b1a76 0x24042df886f0a16 0x21cc0148ccf0d06))))) (q (q (q (q (w 0x16c32687a511fa 0x21e400980230072 0x4c01680388027 0x5428340138032) (w 0xa661780128047 0x20dc1bf84d10ee5 0x2fb43a884ff12a6 0x193429f8849085a)) (q (w 0x26ac0438d3b15fe 0x4c43c80d50006 0x37ba016c029062a 0xc68d8849085a) (w 0x21e4407802d01aa 0x315c1d384b68073 0x1784285858d0d3e 0x151c41c40558b52))) (q (q (w 0x208c641821d0a5e 0x2124620864d17da 0x1b0404387350f4a 0x1a7c0018c2f062a) (w 0x4c01680390b52 0x1e2a016c01910f2 0x1c6c41187df05ba 0xa5c590864f0f4e)) (q (w 0x15dc15b40398102 0x25c416e823f152e 0x23f44388823199e 0x370c3d387a50e5a) (w 0x21242168039159a 0xc61780d5050e 0x17a01cc02d0026 0x303a02fc42d090e)))) (q (q (q (w 0x18632587a511fa 0x21bc030823f104d 0x1862168d1b183a 0xdc4128c690c99) (w 0xdc444f87d6806f 0x1df447e899512e2 0x19e2e987ad0f4a 0x1e9c0338a97104d)) (q (w 0x18422e80371b86 0x208a01bc42d1a36 0x346c0ad87a7152e 0x23c5bc4061885a) (w 0x18422e87df00cf 0x212401b8ccd18ea 0xe401680130006 0xde43c802901aa))) (q (q (w 0x1a1201cc01300aa 0x2e1c4bd4055974a 0x208c183823f05ba 0x313449e88a70e1a) (w 0x1cb447e8b7f00aa 0x1563d387a50e36 0xe4617857302b6 0x20da01cc013006e)) (q (w 0x1a7c57082330aae 0x4e0098037005a 0x4c014857300a9 0xdc01c802108b2) (w 0xa401281648053 0xe422c801308ba 0x21e401680370042 0x23f457240138032)))))) (q (q (q (q (q (w 0x21244308af30f4a 0x4c43c8003052e 0x203c04087de804b 0x9601280188053) (w 0x1244363848d1681 0xde0098860805b 0x203a01cc53f1271 0xd7431040558eea)) (q (w 0x173c0054061971e 0x1d9404880cc8017 0xbfc08d85b9038e 0x894174833b0682) (w 0x208c124800b005a 0x1dc435f829714e2 0xe44e087af0f62 0x21e42df806b04c2))) (q (q (w 0x21cc012850b0a2e 0x2e01b802108aa 0x2d8a016c45513d5 0x37a446e880f1b5e) (w 0x22bc016806500e6 0x2c14b8af30f4a 0x9428588790042 0x11a005c873006e)) (q (w 0x2bcc02a80730506 0x248403c88491382 0x4c001800b0f96 0x2d44005c037004a) (w 0x21e414b8ac110f2 0x2e00c800b001a 0x1f7c6668b0518e9 0x203a012cb171382)))) (q (q (q (w 0x48a016c3191aaa 0x29c4342882305fe 0x8401687a511fa 0xa5c579402d806e) (w 0xb601b8021005a 0x218201cca070f49 0xe6424803900aa 0x2182023c02d1a0d)) (q (w 0x212401c8047004a 0x9601680130006 0x10b42ea80610879 0x2124438847b08aa) (w 0xc5bf8a7110c2 0x1a043d3874f1206 0x9400987a511fa 0x10f401d8b8e805b))) (q (q (w 0x1dac3ac80398e9e 0x188427786f10eda 0x2dfc53885d5066e 0x11ec21686810d0a) (w 0xec41c580ae8077 0x10ec23684ed068a 0x1f3c3ac874f0ee2 0x10b401d87cb0f92)) (q (w 0x11ec22a8af31382 0xc430884910e2 0x94005860d0026 0x9600c8879005a) (w 0xb621689030071 0x1e9c27783370c9d 0x2dfc378802d0ed6 0xe623d86850a12))))) (q (q (q (q (w 0xb41d9800f0de5 0x3e3a7842d08da 0xb643c8297005d 0xb4017cd430041) (w 0x1154406402d8026 0x3940a3403b9016 0x70401a8027019e 0x232c16982d7063e)) (q (w 0x10a013c0c50492 0x16a4018802701be 0x115448c815a804f 0x9c6678021006e) (w 0x21e40058025005a 0x1dd443040278032 0xe42ee402d9092 0x10b43d281fd11fa))) (q (q (w 0x1834538884908f6 0x193c3d288fd0ae6 0x2c012829710c2 0x21e40018013004e) (w 0x6400980031902 0xc3a009c4cf0017 0x2d6c10640258d26 0x1ac435686d70dce)) (q (w 0x2b1c123835b15ea 0x11ec2088bb513fa 0x2184438880f10e6 0x22bc3d38903085a) (w 0x193c3d787710f4a 0x2342013c2971b5e 0x113c547833908f6 0x240c38d87511a96)))) (q (q (q (w 0x2b3400d86510f4e 0x26ac025892d05de 0x9400384e10e92 0x9c34981190bd2) (w 0x10b400982970006 0xbc00587050042 0x944d540078026 0x1e9c68d8751004e)) (q (w 0x8421682970c9e 0x2c3828013000e 0x1d443d3802c8037 0xec11e80071a36) (w 0x2ea400180130036 0x1e00587050006 0x81200dc2010bbd 0x45409881330612))) (q (q (w 0x366c0af861b1532 0xd1c4f08b611846 0x940288064804b 0x2bd421d835b0036) (w 0x21cc23d89fd0ea2 0x15cc4308daf101e 0x1e94457874f0f5a 0x1ec435f87af0ee2)) (q (w 0x193c3d3890300be 0x19fc42482970a2e 0x2ea42f980090e0a 0x2b143c7401b8e0a) (w 0xd6c0ae8af50dae 0x21cc437847b13fa 0x10b44308daf101e 0x22bc3b8801b1092)))))))) (q (q (q (q (q (w 0x193c3d387a50f5e 0x320400482970e0a 0x4c0058003000e 0x1c194800a800f) (w 0xc6c66184d48037 0x9544118e050642 0x19fc3a88bcf0476 0x1f7c23d842d04c2)) (q (w 0x963828903176a 0x1d145b08d9b06c1 0x1414356800103f6 0x1df401240018a06) (w 0xd6c00087b10d7e 0x10b421d8873001a 0x1dc44fe847b15ea 0x17c430886f0f5e))) (q (q (w 0x278438287a71206 0x2dca000c64f0f5a 0x21c468d8d3d001e 0x11ec4fe80010012) (w 0x1e94003886110de 0x8421687af0ee2 0xa5c00d864f0f4e 0x320400587050026)) (q (w 0x600c80130006 0xe3ef8407106d 0x1e2af850b016d 0x21da005c55f0099) (w 0xd7c43b400f8002 0x55c06a40138002 0x21dc3ef801d00ba 0x34c43b401b8002)))) (q (q (q (w 0x1e9c02780011046 0x2b845498acd0ca2 0x2c8442482870036 0x544363401b850e) (w 0x243447e88c90ece 0x1e9c3d282f305ea 0x7422e864f0f72 0x21c443c87df101e)) (q (w 0x400d808710ee 0x240c5fd80d48043 0x17432780258f4e 0xb9459088770fbe) (w 0x400d80870042 0x6e26780191092 0x352010c01f0f4d 0x3c32787a7003e))) (q (q (w 0x20da013c2970c1a 0x6c0138459021a 0x15640508b788037 0x6400d8848804f) (w 0x354010864a8037 0x21dc59f80d48043 0x19343d3890d0002 0x174012402d852e)) (q (w 0x443b87df12ee 0x208c0218012804b 0x2434069801f07da 0xddc3d3895d06da) (w 0x5442b864f0756 0x21dc3068025052e 0xb4666853f084a 0x33200fc0010036))))) (q (w 0x24340098b3f0e02 0x36a012c00110ee 0x1c94033880f035a 0xddc1b683ed004a) (w 0x1f7c00a88570756 0x14fc666801f08ba 0x6c4378425005a 0x56000887710f2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,253),(1,127004934995992),(2,1148556459149582519),(3,9372004462365511327913),(4,17114734827),(5,1071985919434236073),(6,16108011625),(7,124),(8,8781713157805590405275),(9,3113194),(10,76775681889598958478499925),(12,120),(13,132506655138004),(14,15704498285),(16,68006689584338453008154709),(17,60755680533533123541147796),(19,1085496718316544169),(20,127004934848536),(21,8671010163268890681434),(24,8892393622245230207066),(25,123708883976282),(30,1071983720008327337),(31,208915598680155),(32,1148547663124029627),(34,141304291885280),(36,4192962098639128673896150313352977190155509852),(39,129208119943351),(43,5192893617573557370566395716550824),(44,1058473471284879561),(45,1080993118286323817),(49,11275214953),(50,13422698601),(54,72845197042650939563229348),(55,16107765865),(57,16107503721),(66,15033630809),(73,127007083274403),(75,126451958227017),(82,4686036006805034557485),(85,4464621025928092917816),(90,1085495069048905881),(91,9371990951566763622601),(93,102814874558554),(95,102815008776282),(98,1058448729051619482),(102,1425498),(104,123709890928730),(105,27985420347),(106,1843290),(107,4888650045273936100151234779242664),(110,15100797018),(116,873801142919979098),(118,4612231011163078885432),(120,927853687049044059),(123,1053963272305459290),(124,1441184869865881631),(129,72846340961471986327167134),(131,8560329682882506670243),(144,4686017992406524878904),(151,792374717116789703136793526327),(155,1752110270291697710),(164,1062978720179544154),(165,4464621033075992436809),(166,1765480880501809182),(169,4612172461069321281586),(178,206723622436985),(190,27918327863),(216,132506655146185),(257,25636626479),(259,633898146676459639962121027752),(267,38387859321730609181057080),(271,111225861386504544165683241),(282,123157987205275),(306,4686017983609693503543),(332,563016480854597673),(337,1878069771338784859),(370,132506923622601),(396,25637077119),(415,9298014799895098245269),(444,8560329698827103183043),(458,8633648250176783843384),(489,29017651170518961557438492),(507,123159329726664),(532,127008828022935),(586,208915598680093),(588,940872817863730640681400000556),(608,208922913775708),(661,208915598630941),(675,109959283810407),(677,9482711950604690137263),(772,8781695141208057634979),(843,8560248627435868070041),(855,216059135492124),(863,3547457),(867,213310356422684),(873,213860246470686),(898,2089050),(909,3416373),(910,3449141),(913,1032282),(915,3449143),(952,3514721),(980,66526963793945),(988,4612231013361833705528),(1102,1693419987928932408),(1105,4612172440176251256852),(1106,4612231013362907709496),(1108,25502392428),(1119,2878034374362090684444),(1123,13020651699),(1135,140201558532283),(1136,8892402629445491703964),(1140,132507192058014),(1147,15503794326),(1150,3383679),(1158,3416445),(1159,68727597662296),(1168,3449209),(1175,2089134),(1182,210015244574799),(1192,115465402853035462605013023),(1207,11275214897),(1210,25502392412),(1213,169332911333412),(1238,206716306890777),(1241,139654084771951),(1264,3481969),(1304,572025879736967260),(1310,132507057873052),(1311,132507192090782),(1313,132506655137993),(1316,16913113277),(1324,959373384130699413),(1328,15772180658),(1367,115465402853035462873448479),(1376,572023680512360504),(1382,109962438058089),(1389,127008827957397),(1393,14765694997),(1405,127007083389081),(1410,1008916829731889305),(1416,4132561623149539852316),(1419,206716306989081),(1434,210015244656687),(1449,14295400541),(1463,208915598811181),(1467,115465993148854618477428783),(1471,25636626463),(1472,131952670662715),(1493,36574175502958530512158776),(1502,127558852812995),(1509,1062978720179380399),(1510,210015244656719),(1548,990909029634605204),(1574,210015244574767),(1594,126457259958377),(1601,1441218405373272112),(1605,97318457401512),(1606,106663500832919),(1638,126455112474729),(1639,12483289151),(1647,28186763319),(1651,28186763326),(1652,138554573144173),(1659,1441220604396503072),(1673,123159530414173),(1674,8523276326),(1677,15705358435),(1698,1711499815500619836),(1699,77380144857966262831407275),(1715,108864671596693),(1724,8707921675710759395486),(1749,126456052408487),(1751,1490995),(1760,227057674838119),(1763,4686035978764266389524),(1769,139653682085999),(1771,139654083764327),(1803,1720504262822486143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2304538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x7e05d8a3d0061 0x31d441b84590041 0x6c3068877002a 0x1441140158002) (w 0x160008daf047e 0x346c43b801d02a6 0x6c00a87050012 0x14ac06a40158002)) (q (w 0x6400a88488037 0x218422a890e802b 0x54010c8771a26 0x5600c88490002) (w 0x203a012cdd70d01 0x337c0098823009e 0x1e9c490890d01a6 0xb600088770c9a))) (q (q (w 0x1e9c486805b0025 0x26b4001402f80de 0xb4039854d005e 0x1174001402d90e6) (w 0x3b448780730a9a 0x21dc0168723090a 0x1262016c00110e6 0x23f467380a5127a)) (q (w 0x1e944908723121a 0x193424b84850f4e 0xb4006886f01da 0x21dc43982ed052e) (w 0x844248001002a 0x3600c88490002 0x5621285570c5d 0x86212855701ad)))) (q (q (q (w 0xb659a8b7f0da5 0xbe47b8c8d11d1 0xc62ab84250755 0x924010833f1831) (w 0x11fc17f880f10c2 0x25d46738cdf08f2 0x2434008858d0b16 0xa643d389211046)) (q (w 0x16543fc800d0c9a 0x21dc00e85e10a16 0x2b32008c00110e6 0x21dc00e801105ca) (w 0x21ca008c00110e6 0x2d404240219486 0x193429f8acd0042 0x22a43dc87bd1242))) (q (q (w 0x21cc43c801105da 0xf2008c00110ee 0x10941bc8093005e 0x2b6c5a940218ab2) (w 0x11940be8028805f 0x7400987b9121a 0x340108027106e 0x443b82ed10e6)) (q (w 0x1ea422f80028043 0x84430847f121e 0x4008887710f2 0x10a408180cc8023) (w 0x15640d8837f11ee 0x27c0838a588043 0xde4018844d002e 0xca00bc557084a))))) (q (q (q (q (w 0x322a013c1491796 0x109400a86330a96 0x142c2f0858d0aae 0x23a42878608802b) (w 0xa607b80bf01d2 0x15a018cbcb0199 0x81c2ab83f71a8e 0x142c2f0858d0b16)) (q (w 0x208a019c595003a 0x540138acd0532 0x21dc00e85950ff2 0x11401940158002) (w 0x560008877002a 0x333c641818912f5 0xa400b40279046 0x4ba00bc8c701a2))) (q (q (w 0x13c00b4029861a 0x21200bc42506f2 0xa4407801715f6 0x193429f8acd004e) (w 0x1f0c38e89210d7e 0x5445487b90f7a 0x21dc43987f905da 0x40088517001a)) (q (w 0x5e0a48d78802b 0x7410b80311045 0x117c3dc890f0b2a 0x3544308021106e) (w 0x5443b887305da 0x4643c80010022 0x3e42448b35117d 0x2dbc4b7897505da)))) (q (q (q (w 0x23f435f800f0a56 0x1e9c3d287b1121a 0x44031864d0242 0x359c5a98a30802b) (w 0x21c41bf8bbd0126 0x542af80590abe 0x560068011001e 0x862d084891149)) (q (w 0x2dbc010802d0d8d 0x243447e800f0a56 0x193409087a70f4a 0x44306801500de) (w 0x5343078aae802b 0x1abc23f8ac10546 0x23f43d3802110c2 0x19343d787710f4a))) (q (q (w 0x1e9c486852b16de 0x21c2010c0630c9a 0x2ac5188837000e 0x3c010886108fe) (w 0x2eaa003c011002a 0x130417a83d31366 0x3421a8ce91a8a 0x1e9c4868b6f0c1a)) (q (w 0x5600080630c9a 0x37400b85951151 0x24343068b811046 0x54031864d0f4e) (w 0x3c003801109ce 0x106422f8950802b 0x4403183948043 0x22fc0798016804f)))))) (q (q (q (q (q (w 0x19942498595002f 0x3a416982db01da 0x80c3428e1705fe 0x1e9c486802b118e) (w 0x218432687a511fa 0x16542d080168053 0x124c01088be802f 0x106410f80170cc6)) (q (w 0x12545e68029106e 0x9c3fc88611046 0x23f43b88b6f002a 0x1e943d7890d13c2) (w 0x2e0432687a70f5a 0x44306800d00c6 0x35200ac00f000e 0xbc5184021800e))) (q (q (w 0x20dc2af88f7016e 0x218443889b30296 0x9e000860d19d2 0x10645bb80171151) (w 0x208c5e68029106e 0x278447e8b6f092a 0x1eb43d2890d01a6 0x5e430864d0f4e)) (q (w 0x5c29f80b700c9 0x5401080270a16 0x440068007001e 0x3e267800790f2) (w 0xc41b80b500e5 0x193c58b808508be 0x22943de853f1242 0x218423f801d0982)))) (q (q (q (w 0x1c3828877001e 0x10441140038002 0x1fe445282990b2a 0x3c430847f00c6) (w 0x24439870510ee 0x4600080070006 0x218423f82ed01d9 0x1c3828877001e)) (q (w 0x2c037400f8002 0x242f98011001e 0x2382001c0070006 0x292407080d501e2) (w 0xc740e382d114c2 0x133451f8035018a 0x1e000824909a2 0x2e066801f0189))) (q (q (w 0x3e43c8dd31581 0x994411800b101d 0x3b400782170017 0x3e000887710f2) (w 0x2434069800b12e9 0xc62005c00110ee 0x1f243278085160a 0x2c00940118f4e)) (q (w 0x33342a38011121a 0x218443c886f001e 0x443b82ed0006 0x333400885468017) (w 0x11fc4ba80ed121a 0x21bc43082ed0016 0x443b88790006 0x76c571825e8017))))) (q (q (q (q (w 0xbb4306801b1622 0x1c6c2b9800d0016 0x25d445483d908f2 0x3e0008877121a) (w 0x8fc6e3808d19ed 0x443b8823199e 0x345428d86828023 0x44003880f061a)) (q (w 0x25c09b875d08ce 0x1f24326864f189a 0x10d400787370f4e 0x139c43c800310de) (w 0x1eda003c00d0016 0x1c43880131b82 0x1e43c800310de 0xb6416882350045))) (q (q (w 0x237c4638dab02c6 0x2c14117804900da 0x21423f892f0d2e 0x1c9c38e886f10c2) (w 0x34270892102ca 0x21dc00e88a90f7a 0x133c00087050012 0x19340a2853f0a8e)) (q (w 0x14c38e892104ae 0x22a445187b90f7a 0x24002801d05da 0xc4378877000e) (w 0x9443c40058002 0x21cc44e87a511fa 0x1e001886f000a 0x1e9c486803f10c1)))) (q (w 0x1c382886f113a 0x21dc00288730006 0xa5c00384cf0002 0x32) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h90 h96 h105 h107 h108 h111 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u32 := (R (R (R Z4095 u50 50) u96 96) u114 114)
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4045,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1129 7),(R u111 (R u71 Z1999 71) 111),Z2853⟩,⟨⟨(R u107 Z516 107),Z4156,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1374 u123 123),Z2333,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R u32 Z1535 32),(R u57 Z2499 57),Z3498⟩,⟨Z951,(R u107 Z1783 107),Z2729,Z3803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4082,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),Z2043,Z2890⟩,⟨(R Z575 u108 108),(R u32 Z1394 32),Z2358,Z3307⟩,⟨(R (R Z786 u72 72) u96 96),Z1573,(R Z2615 u59 59),Z3569⟩,⟨Z996,Z1841,Z2767,Z3841⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4111,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u26 Z1225 26) 57),(R Z2142 u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z625,Z1457,Z2378,Z3341⟩,⟨(R u65 Z837 65),(R (R u32 Z1613 32) u64 64),Z2652,Z3632⟩,⟨Z1039,Z1892,Z2807,Z3878⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4140 u50 50) u114 114),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1322,Z2241,Z3158⟩,⟨(R u70 Z667 70),(R u26 Z1486 26),(R u111 (R u107 Z2425 107) 111),Z3413⟩,⟨(R Z924 u3 3),(R (R Z1716 u2 2) u50 50),Z2690,Z3735⟩,⟨(R u70 Z1089 70),(R u70 Z1940 70),Z2833,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4065,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R u111 (R u71 Z2004 71) 111),Z2857⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,(R u26 Z1379 26),Z2337,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u71 Z726 71),(R u32 Z1539 32),(R u57 Z2506 57),Z3515⟩,⟨Z964,Z1799,Z2745,Z3823⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4086,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1186 u8 8),(R Z2060 u72 72),Z2899⟩,⟨(R Z579 u108 108),Z1411,Z2362,Z3317⟩,⟨(R u1 Z795 1),Z1579,Z2623,Z3577⟩,⟨Z1001,(R Z1850 u108 108),Z2781,Z3860⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4116 u50 50) u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1255 121),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3072⟩,⟨Z633,Z1465,(R u111 Z2410 111),Z3373⟩,⟨(R u26 Z856 26),(R u1 Z1659 1),Z2656,Z3654⟩,⟨Z1048,(R Z1902 u69 69),Z2811,Z3882⟩⟩,⟨⟨⟨Z460,Z4144,Z460,Z460⟩,(R Z1347 u59 59),Z2276,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z674 70),(R u32 (R u26 Z1492 26) 32),Z2448,Z3433⟩,⟨Z929,(R (R Z1742 u66 66) u114 114),(R Z2694 u114 114),Z3758⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),Z2837,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4071,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),Z2019,Z2863⟩,⟨⟨Z551,Z4166,Z551,Z551⟩,Z1384,Z2342,Z3291⟩,⟨(R u111 (R u71 Z732 71) 111),(R u32 Z1544 32),(R u121 Z2531 121),Z3524⟩,⟨Z979,Z1825,(R Z2751 u125 125),Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4102,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,(R u57 Z2081 57),Z2907⟩,⟨Z599,(R (R Z1424 u90 90) u96 96),Z2367,Z3321⟩,⟨(R u1 Z808 1),(R Z1584 u96 96),Z2636,Z3610⟩,⟨Z1013,Z1866,Z2788,Z3864⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4120,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1261 121),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3076 u58 58) u59 59)⟩,⟨(R u6 Z642 6),(R Z1476 u125 125),(R u111 (R u107 Z2415 107) 111),Z3380⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1679 65),Z2666,Z3675⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),Z2815,Z3886⟩⟩,⟨⟨⟨Z474,(R (R Z4148 u50 50) u114 114),Z474,Z474⟩,Z1356,(R u111 Z2304 111),Z3200⟩,⟨Z682,(R u32 Z1497 32),(R (R Z2459 u47 47) u64 64),Z3443⟩,⟨Z937,Z1746,(R Z2699 u114 114),Z3762⟩,⟨(R u70 Z1103 70),Z1958,Z2841,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4075,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z2028,(R Z2881 u64 64)⟩,⟨Z556,(R u26 Z1390 26),Z2348,Z3298⟩,⟨(R u32 Z755 32),Z1553,Z2598,Z3563⟩,⟨Z986,Z1832,Z2756,Z3833⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4107,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1215 u72 72) u96 96),Z2124,Z2911⟩,⟨Z612,(R Z1451 u61 61),Z2372,Z3331⟩,⟨(R u65 Z830 65),(R u32 Z1604 32),(R Z2644 u123 123),Z3616⟩,⟨Z1032,Z1883,(R Z2801 u114 114),Z3874⟩⟩,⟨⟨⟨(R u26 Z433 26),(R (R Z4133 u50 50) u114 114),(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R u26 Z1292 26) u58 58),Z2237,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z650 6),(R Z1480 u125 125),(R u111 (R u107 Z2420 107) 111),Z3386⟩,⟨Z911,Z1693,Z2680,Z3710⟩,⟨(R u6 Z1074 6),(R u6 Z1925 6),Z2823,Z4020⟩⟩,⟨⟨⟨(R u107 Z507 107),(R (R Z4152 u50 50) u114 114),(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1370 u123 123),Z2329,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1517,(R u111 Z2469 111),Z3488⟩,⟨(R Z947 u67 67),Z1775,Z2716,Z3786⟩,⟨(R u7 Z1116 7),(R u71 Z1991 71),Z2846,(R (R Z4041 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2854⟩,⟨⟨(R u107 Z519 107),Z4157,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1375,Z2334,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R u32 Z1536 32),(R u57 Z2502 57),Z3500⟩,⟨Z952,(R u107 Z1786 107),Z2730,Z3806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4083 u50 50) u114 114),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,Z2051,Z2894⟩,⟨(R Z576 u108 108),Z1395,Z2359,(R Z3313 u96 96)⟩,⟨(R (R Z789 u72 72) u96 96),Z1575,(R Z2616 u59 59),Z3572⟩,⟨Z998,(R Z1846 u108 108),Z2768,Z3854⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4112,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1226 26) 57),Z2161,(R u121 Z2943 121)⟩,⟨(R Z627 u69 69),Z1459,Z2379,Z3351⟩,⟨Z840,Z1640,Z2653,Z3633⟩,⟨Z1041,Z1895,Z2808,Z3879⟩⟩,⟨⟨⟨Z448,Z4141,Z448,Z448⟩,(R Z1344 u59 59),Z2242,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R u26 Z1487 26),(R u111 (R u107 Z2427 107) 111),Z3415⟩,⟨Z925,Z1721,Z2691,Z3737⟩,⟨(R u70 Z1091 70),(R u70 Z1941 70),Z2834,Z4027⟩⟩⟩,⟨⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u71 Z1144 71),Z2011,Z2858⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,(R u32 Z1380 32),Z2339,(R u111 Z3245 111)⟩,⟨(R u111 (R u71 Z727 71) 111),(R u32 Z1540 32),(R u121 Z2525 121),Z3517⟩,⟨Z973,Z1811,(R Z2747 u125 125),Z3824⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4087,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1190,(R Z2061 u72 72),Z2900⟩,⟨Z580,Z1421,Z2363,Z3318⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),Z2624,Z3589⟩,⟨Z1002,(R Z1851 u108 108),Z2782,Z3861⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4117,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),(R (R Z2168 u105 105) u122 122),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨(R u6 Z635 6),Z1466,(R u111 Z2412 111),Z3375⟩,⟨(R (R Z868 u2 2) u50 50),(R u65 Z1670 65),Z2657,Z3656⟩,⟨(R Z1051 u69 69),Z1905,Z2812,Z3883⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4145,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1351,Z2283,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u70 Z676 70),(R u32 (R u26 Z1493 26) 32),Z2450,Z3434⟩,⟨Z931,(R (R Z1743 u66 66) u114 114),(R Z2695 u114 114),Z3759⟩,⟨(R u70 Z1099 70),(R u70 Z1949 70),Z2838,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4072,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1152 71),Z2022,Z2869⟩,⟨⟨Z552,Z4167,Z552,Z552⟩,(R u32 (R u26 Z1386 26) 32),Z2343,Z3292⟩,⟨Z739,Z1545,(R u121 Z2532 121),Z3539⟩,⟨Z981,Z1826,(R Z2752 u125 125),Z3828⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4104,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2083 57),Z2908⟩,⟨(R Z601 u5 5),(R (R Z1427 u90 90) u96 96),Z2368,Z3323⟩,⟨(R u1 Z811 1),(R Z1585 u96 96),Z2639,Z3613⟩,⟨Z1019,Z1869,Z2793,Z3866⟩⟩,⟨⟨⟨Z421,Z4121,Z421,Z421⟩,(R Z1263 u90 90),Z2234,(R (R Z3078 u58 58) u64 64)⟩,⟨(R u6 Z644 6),(R Z1477 u125 125),(R u111 Z2416 111),Z3382⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u65 Z1682 65),Z2667,Z3689⟩,⟨(R u6 Z1067 6),(R u6 Z1920 6),Z2817,Z4015⟩⟩,⟨⟨⟨Z477,(R (R Z4149 u50 50) u114 114),Z477,Z477⟩,Z1360,(R u111 Z2306 111),Z3204⟩,⟨Z686,(R u26 Z1499 26),(R (R Z2460 u47 47) u64 64),Z3445⟩,⟨Z939,Z1752,Z2700,Z3763⟩,⟨Z1105,(R u7 Z1968 7),Z2843,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4076,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1158,(R Z2033 u8 8),(R Z2884 u64 64)⟩,⟨Z561,(R u26 Z1391 26),Z2351,Z3301⟩,⟨(R u32 Z758 32),Z1560,Z2601,Z3564⟩,⟨Z987,Z1835,Z2757,Z3835⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4108,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R Z2138 u58 58),(R u57 Z2926 57)⟩,⟨Z616,(R Z1453 u61 61),Z2374,Z3333⟩,⟨(R u65 Z832 65),(R (R u32 Z1609 32) u64 64),(R Z2645 u123 123),Z3617⟩,⟨Z1034,Z1884,(R Z2802 u114 114),Z3875⟩⟩,⟨⟨⟨Z434,Z4134,Z434,Z434⟩,(R (R u26 Z1293 26) u58 58),Z2238,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z651 6),Z1481,(R u111 (R u107 Z2421 107) 111),Z3388⟩,⟨Z913,Z1694,Z2681,Z3713⟩,⟨(R u6 Z1076 6),Z1926,Z2824,Z4021⟩⟩,⟨⟨⟨(R u107 Z510 107),Z4153,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1371 u123 123),Z2330,(R Z3208 u125 125)⟩,⟨(R u7 Z697 7),(R (R Z1528 u90 90) u96 96),(R u111 Z2471 111),Z3489⟩,⟨(R Z948 u67 67),(R u107 Z1777 107),(R Z2721 u61 61),Z3787⟩,⟨(R u7 Z1118 7),(R u111 (R u71 Z1993 71) 111),Z2847,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1132,(R u111 (R u71 Z2002 71) 111),Z2855⟩,⟨⟨(R Z521 u67 67),Z4158,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u32 (R u26 Z1376 26) 32),Z2335,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u111 (R u71 Z721 71) 111),(R u32 Z1537 32),(R u57 Z2503 57),Z3508⟩,⟨Z954,(R u107 Z1789 107),Z2733,Z3816⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4084,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1178 32),Z2054,Z2896⟩,⟨(R Z577 u108 108),Z1409,Z2360,(R Z3314 u96 96)⟩,⟨(R (R Z790 u72 72) u96 96),Z1576,(R Z2618 u59 59),Z3574⟩,⟨Z999,(R Z1847 u108 108),(R Z2776 u50 50),Z3858⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4114,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z628 u69 69),Z1460,Z2381,Z3353⟩,⟨Z845,(R u1 Z1647 1),Z2654,Z3641⟩,⟨Z1043,(R Z1900 u69 69),Z2809,Z3880⟩⟩,⟨⟨⟨Z451,Z4142,Z451,Z451⟩,(R Z1345 u59 59),Z2243,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z670 70),(R u26 Z1488 26),(R u111 Z2432 111),Z3417⟩,⟨Z926,Z1724,Z2692,Z3746⟩,⟨(R u70 Z1093 70),(R u70 Z1944 70),Z2835,Z4028⟩⟩⟩,⟨⟨⟨⟨Z161,Z4069,Z161,Z161⟩,(R u71 Z1146 71),Z2013,Z2859⟩,⟨⟨Z540,Z4164,Z540,Z540⟩,(R u32 Z1381 32),Z2340,(R u111 Z3247 111)⟩,⟨(R u71 Z729 71),(R u32 Z1541 32),(R u121 Z2528 121),Z3519⟩,⟨Z976,Z1820,(R Z2748 u125 125),Z3825⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4088,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R u57 Z2070 57),Z2903⟩,⟨Z590,(R (R Z1422 u90 90) u96 96),Z2365,Z3319⟩,⟨(R u1 Z802 1),(R Z1582 u96 96),Z2626,Z3591⟩,⟨Z1003,Z1852,Z2783,Z3862⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4118,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),(R (R Z2169 u108 108) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u6 Z638 6),Z1468,(R u111 (R u107 Z2413 107) 111),Z3376⟩,⟨Z872,(R u65 Z1673 65),Z2664,Z3663⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),Z2813,Z3884⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4146,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,Z1353,(R (R Z2297 u47 47) u61 61),Z3198⟩,⟨(R u70 Z677 70),(R u32 (R u26 Z1494 26) 32),(R (R Z2456 u47 47) u64 64),Z3437⟩,⟨Z933,(R (R Z1744 u66 66) u114 114),(R Z2696 u114 114),Z3760⟩,⟨(R u70 Z1100 70),(R u70 Z1950 70),Z2839,Z4033⟩⟩⟩,⟨⟨⟨⟨Z187,Z4073,Z187,Z187⟩,(R u71 Z1153 71),Z2023,Z2878⟩,⟨Z553,(R u32 (R u26 Z1387 26) 32),Z2345,Z3295⟩,⟨(R u32 Z749 32),Z1546,(R Z2537 u114 114),Z3540⟩,⟨Z982,Z1828,Z2753,Z3829⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4105,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1213 u72 72) u96 96),Z2117,Z2909⟩,⟨(R Z602 u5 5),Z1428,Z2369,Z3327⟩,⟨(R u65 Z824 65),(R u32 Z1590 32),(R Z2641 u123 123),Z3614⟩,⟨Z1022,(R Z1875 u5 5),Z2794,Z3868⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4122,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1275 26),Z2235,Z3096⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),(R u111 Z2418 111),Z3384⟩,⟨Z898,(R u65 Z1685 65),Z2678,Z3690⟩,⟨(R u6 Z1069 6),(R u6 Z1921 6),Z2820,Z4017⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4150 u50 50) u114 114),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1362,(R u111 Z2317 111),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z688 7),(R u26 Z1500 26),(R Z2461 u64 64),Z3446⟩,⟨Z942,(R (R Z1768 u3 3) u43 43),Z2707,Z3764⟩,⟨Z1110,(R u7 Z1974 7),Z2844,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4078,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,(R Z2034 u8 8),(R Z2885 u64 64)⟩,⟨Z565,(R u32 Z1392 32),Z2356,Z3302⟩,⟨(R Z761 u8 8),Z1571,Z2607,Z3566⟩,⟨Z993,Z1837,Z2761,Z3837⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4109,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2140 u58 58),(R u57 Z2927 57)⟩,⟨Z618,Z1455,Z2376,Z3337⟩,⟨(R u65 Z834 65),(R (R u32 Z1610 32) u64 64),(R Z2646 u123 123),Z3619⟩,⟨Z1035,Z1886,(R Z2805 u114 114),Z3876⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4137,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u26 Z1294 26) u58 58),Z2239,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z661 70),(R u32 (R u26 Z1482 26) 32),(R u111 Z2422 111),Z3390⟩,⟨Z916,Z1695,Z2682,Z3725⟩,⟨(R u6 Z1077 6),(R u70 Z1935 70),Z2829,Z4024⟩⟩,⟨⟨⟨Z512,Z4154,Z512,Z512⟩,(R Z1372 u123 123),Z2331,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z703 7),(R (R Z1533 u90 90) u96 96),(R Z2487 u108 108),Z3491⟩,⟨(R Z949 u67 67),Z1778,(R Z2722 u61 61),Z3789⟩,⟨(R u7 Z1122 7),(R u71 Z1994 71),Z2849,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4063,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z2856⟩,⟨⟨Z527,Z4160,Z527,Z527⟩,(R u26 Z1378 26),Z2336,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R u32 Z1538 32),(R u57 Z2505 57),Z3510⟩,⟨Z955,(R Z1795 u67 67),Z2739,Z3817⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4085,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u32 Z1181 32),(R Z2059 u72 72),Z2897⟩,⟨(R Z578 u108 108),Z1410,Z2361,(R Z3315 u96 96)⟩,⟨Z792,Z1578,(R Z2619 u59 59),Z3575⟩,⟨Z1000,(R Z1849 u108 108),(R Z2778 u50 50),Z3859⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4115,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3052⟩,⟨(R Z631 u69 69),Z1462,(R u111 (R u107 Z2409 107) 111),Z3372⟩,⟨(R u26 Z847 26),(R u1 Z1650 1),Z2655,Z3645⟩,⟨Z1045,(R Z1901 u69 69),Z2810,Z3881⟩⟩,⟨⟨⟨Z454,Z4143,Z454,Z454⟩,(R Z1346 u59 59),(R Z2245 u43 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1490,Z2435,Z3424⟩,⟨Z928,Z1730,Z2693,Z3756⟩,⟨(R u70 Z1095 70),(R u70 Z1946 70),Z2836,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4070 u50 50) u114 114),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),Z2016,Z2862⟩,⟨⟨Z550,Z4165,Z550,Z550⟩,(R u32 Z1382 32),Z2341,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u111 (R u71 Z730 71) 111),(R u32 Z1543 32),(R u121 Z2529 121),Z3522⟩,⟨Z977,Z1824,(R Z2750 u125 125),Z3826⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4089,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,(R u57 Z2074 57),Z2906⟩,⟨Z596,(R (R Z1423 u90 90) u96 96),Z2366,Z3320⟩,⟨(R u1 Z806 1),(R Z1583 u96 96),Z2633,Z3596⟩,⟨Z1004,Z1860,Z2787,Z3863⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4119,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R u111 (R u107 Z2214 107) 111),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u6 Z641 6),Z1471,(R u111 (R u107 Z2414 107) 111),Z3378⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u65 Z1676 65),Z2665,Z3671⟩,⟨Z1057,(R u6 Z1915 6),Z2814,Z3885⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),(R (R Z4147 u50 50) u114 114),(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,Z1354,(R (R Z2299 u47 47) u61 61),Z3199⟩,⟨(R u70 Z679 70),(R u32 Z1496 32),(R (R Z2458 u47 47) u64 64),Z3441⟩,⟨Z935,(R (R Z1745 u66 66) u114 114),(R Z2697 u114 114),Z3761⟩,⟨(R u70 Z1102 70),(R u70 Z1951 70),Z2840,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4074,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),Z2025,(R Z2880 u64 64)⟩,⟨Z555,(R u32 (R u26 Z1388 26) 32),Z2346,Z3296⟩,⟨(R u32 Z751 32),Z1547,Z2594,Z3546⟩,⟨Z985,Z1829,Z2755,Z3830⟩⟩,⟨⟨⟨Z368,(R (R Z4106 u50 50) u114 114),Z368,Z368⟩,(R (R Z1214 u72 72) u96 96),Z2121,Z2910⟩,⟨Z609,(R Z1450 u61 61),Z2371,Z3328⟩,⟨(R u65 Z828 65),(R u32 Z1593 32),(R Z2642 u123 123),Z3615⟩,⟨(R Z1027 u5 5),Z1881,(R Z2800 u114 114),Z3873⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4132,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R u26 Z1291 26) u58 58),Z2236,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z648 6),(R Z1479 u125 125),(R u111 (R u107 Z2419 107) 111),Z3385⟩,⟨Z907,(R Z1687 u105 105),Z2679,Z3708⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),Z2821,Z4018⟩⟩,⟨⟨⟨(R u107 Z504 107),(R (R Z4151 u50 50) u114 114),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1365,(R (R Z2327 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z691 7),Z1516,(R u111 Z2464 111),Z3472⟩,⟨(R Z945 u67 67),(R u107 Z1774 107),Z2713,Z3784⟩,⟨(R u7 Z1113 7),(R u71 Z1988 71),Z2845,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4079,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1170,Z2042,Z2886⟩,⟨Z567,(R u32 Z1393 32),Z2357,Z3304⟩,⟨Z778,Z1572,Z2613,Z3568⟩,⟨Z994,Z1838,Z2762,Z3839⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4110,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2141 u58 58),(R u57 Z2928 57)⟩,⟨Z622,Z1456,Z2377,Z3339⟩,⟨(R u65 Z835 65),(R (R u32 Z1612 32) u64 64),Z2647,Z3620⟩,⟨Z1037,Z1890,Z2806,Z3877⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4139,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R u26 Z1295 26) u58 58),Z2240,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u70 Z664 70),(R u32 Z1485 32),(R u111 Z2424 111),Z3412⟩,⟨(R Z921 u3 3),Z1704,Z2683,Z3733⟩,⟨(R u70 Z1086 70),(R u70 Z1938 70),Z2832,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u107 Z513 107),Z4155,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1373 u123 123),Z2332,Z3211⟩,⟨(R u71 Z714 71),Z1534,Z2488,Z3495⟩,⟨(R Z950 u67 67),(R u107 Z1780 107),Z2727,Z3792⟩,⟨(R u7 Z1127 7),(R u71 Z1997 71),Z2850,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
