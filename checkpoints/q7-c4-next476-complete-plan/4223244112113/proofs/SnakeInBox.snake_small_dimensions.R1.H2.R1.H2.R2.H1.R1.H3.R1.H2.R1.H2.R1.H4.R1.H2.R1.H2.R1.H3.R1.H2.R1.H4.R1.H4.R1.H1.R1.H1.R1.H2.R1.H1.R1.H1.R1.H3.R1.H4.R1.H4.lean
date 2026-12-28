import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2472828 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1105925) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 6912811079) (lf 13503521126143666995246)) (node (node (lf 663569) (lf 11274616849) (lf 663569) (lf 663569)) (lf 91882494649641645356941328) (lf 16040714443) (lf 141304224522429)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 68725718556701) (lf 3277083)) (node (lf 3422871587) (lf 4362592303) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 565253) (lf 13422862408) (lf 565253) (lf 565253)) (lf 7315234859) (lf 1477224663142137864) (lf 1657386792527724592)) (node (node (lf 84672462880915) (lf 15704342545) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 8855378520966094717072) (lf 141303956250817)) (node (node (lf 981871590655615122) (lf 15034024008) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 139103322218653) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 59930565173291) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 16912523388) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707709976289488486564) (lf 181426532745291) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 128653061865496) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 10805813397) (lf 16107913328) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 1153045214430625952) (lf 3506487)) (node (lf 88859811084653856798556166) (lf 5033730115) (lf 8389501035) (lf 3441003))) (node (node (node (lf 1417373) (lf 1785863) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 6241755205) (lf 16712016057)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (lf 4362543157) (lf 136903762026649) (lf 3293455)) (node (node (lf 1297071879269613584) (lf 138554572243056) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 106115557138605) (lf 195719646969892) (lf 3391811)) (node (lf 10920724719606218145800) (lf 46734412161093) (lf 139104396091597) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1187973) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 127007083520195) (lf 132507192058063)) (node (node (lf 1712273) (lf 12482723857) (lf 1712273) (lf 1712273)) (lf 106114751783081) (lf 62127843418185) (lf 140754468700348)) (node (node (lf 7969822190145161560200) (lf 138550948364346) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120665752) (lf 123709890977997) (lf 3178789)) (node (lf 11208532131) (lf 106115691405487) (lf 136904835915945) (lf 3473749))) (node (node (node (lf 1613957) (lf 1785989) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 128107668906181) (lf 141303419363561)) (node (node (lf 29139004465171) (lf 2031761) (lf 29139004465171) (lf 29139004465171)) (lf 417827) (lf 5704933395) (lf 1157563658807279808)) (node (node (lf 4093878299) (lf 16644636744) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 9298167940976811344028) (lf 3211569)) (node (lf 99517413531813) (lf 141300197728441) (lf 13355929156955920744490) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 10201653272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 120410416439491) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 98967321215016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366442524820) (lf 120960776315028) (lf 3178761)) (node (node (lf 14832345237) (lf 15705309290) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 876643) (lf 3440955)) (node (lf 127005338427555) (lf 5570617411) (lf 8389533805) (lf 3342703))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 16040583343) (lf 14832738507) (lf 141303956054201)) (node (node (lf 10330428900450345598996) (lf 14631206964) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4362543129) (lf 136903761928345) (lf 3178773)) (node (lf 123708011454623) (lf 139101174472861) (lf 61029808365607) (lf 3375433)) (node (lf 101716168335497) (lf 112713432342723) (lf 1080994218401956012) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 11275378728) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1035941177416278150) (lf 1080995317913796814)) (node (node (lf 3422724115) (lf 14227767313) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 123709085573321) (lf 25636487230)) (node (node (lf 120407194837147) (lf 15033958464) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051498) (lf 139103053766869) (lf 3227943)) (node (lf 1351717) (lf 1581121) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 319495) (lf 15436128358) (lf 319495) (lf 319495)) (lf 12684992683) (lf 8560262142083443769540) (lf 141303419347177)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 51132995625029) (lf 3195139)) (node (node (lf 6241394717) (lf 126458065109076) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 141302345474265) (lf 3424565)) (node (lf 810742502000967812) (lf 141300197630113) (lf 130857723322570) (lf 3359079))) (node (node (node (lf 630801) (lf 12080701492) (lf 630801) (lf 630801)) (lf 7449468971) (lf 1053955576194228418) (lf 679987)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 3825524759) (lf 680007) (lf 3244301)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 6913024067) (lf 3309885)) (node (lf 1384489) (lf 13356277955) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 1695879) (lf 16107044871) (lf 1695879) (lf 1695879)) (lf 62125695688745) (lf 15906513101) (lf 68726792364093)) (node (node (lf 84122774184073) (lf 131953475846196) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 121510733373595) (lf 3408153)) (node (lf 123708011454617) (lf 9298023808194401632412) (lf 1612345298024710182) (lf 3539273)) (node (lf 8560118009301034123428) (lf 7822338331541218279556) (lf 62129856929895) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 1477224663142154308) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 1835025) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 132505178579145) (lf 141304224686305)) (node (node (lf 120407194820755) (lf 16644571200) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 123709890928845) (lf 3424553)) (node (lf 29140078370853) (lf 11806208975238779568176) (lf 1080992019110232232) (lf 3539287))) (node (node (node (lf 1368199) (lf 16107217008) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 8560262142083443769480) (lf 141303419314385)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 10805813403) (lf 138552693194836) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 141302345375905) (lf 3359031)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 1941613) (lf 3506535))) (node (node (node (lf 9887797121271134814212) (lf 12886007872) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 7315497035) (lf 17249018089)) (node (node (lf 87421443301523) (lf 128654135607336) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674166186006) (lf 136904298930389) (lf 3162383)) (node (node (lf 855771900802187414) (lf 131957099724906) (lf 855771900802187414) (lf 855771900802187414)) (lf 103916399665309) (lf 6644342821) (lf 3440961)) (node (lf 31338833174537) (lf 1613893) (lf 132507057873101) (lf 3424627))) (node (node (node (lf 927837191354318982) (lf 16912449543) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 8707854109071898132676) (lf 1711436585126035516)) (node (node (lf 88520954912905) (lf 109963645616186) (lf 88520954912905) (lf 88520954912905)) (lf 101716973658265) (lf 120960977551514) (lf 3522841)) (node (lf 1335331) (lf 4362592315) (lf 15638257863) (lf 3293515)) (node (lf 8560118009301034107016) (lf 954875284611965060) (lf 7584210991) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1089543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 6912794691) (lf 132507192090855)) (node (node (lf 1187977) (lf 11275477032) (lf 1187977) (lf 1187977)) (lf 97318524526761) (lf 16040714439) (lf 139104127525053)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 1567303803253391388) (lf 3178785)) (node (lf 6644097059) (lf 516155) (lf 132506789404873) (lf 3375445))) (node (node (node (lf 1122437) (lf 14227767301) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 128106595147973) (lf 132507192107241)) (node (node (lf 1220629) (lf 16107044881) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 8855446076609906966672) (lf 141303956119745)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 104466222637226) (lf 139103053717709) (lf 3260715)) (node (lf 95119098552483) (lf 106115691389089) (lf 61030076801067) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 1105937) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 120410416455883) (lf 9445818464107210014896)) (node (node (lf 117108525703317) (lf 131951596797976) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 121510330671253) (lf 3514795)) (node (node (lf 12684894365) (lf 2031834) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 1153045214162190496) (lf 3522871)) (node (lf 96218610196643) (lf 5570601027) (lf 7315742797) (lf 3457387))) (node (node (node (lf 1679517) (lf 1785991) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 7315628109) (lf 16711884985)) (node (node (lf 13745439023113) (lf 105565196386356) (lf 13745439023113) (lf 13745439023113)) (lf 3825639465) (lf 136904298930377) (lf 3326223)) (node (node (lf 123705863954589) (lf 16913465468) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 1603340847549022244) (lf 3424579)) (node (lf 10920724719606218129416) (lf 5167980613) (lf 139104396091565) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 10200743941) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 127007486189767) (lf 132507192058031)) (node (node (lf 1204243) (lf 12885426193) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 1513254010118275088) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 139103322218715) (lf 3195173)) (node (lf 11476967587) (lf 106115691405471) (lf 128108608430249) (lf 3490133))) (node (node (node (lf 1105927) (lf 1835013) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 128106595131529) (lf 132507192074449)) (node (node (lf 46732801122323) (lf 16912449553) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 680003) (lf 1157561459784024256)) (node (node (lf 6241361947) (lf 138551887888456) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 9298154428528259072156) (lf 3309873)) (node (lf 6641602578041397330052) (lf 141300197728433) (lf 131407546245323) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 11274616839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 129207314800843) (lf 9445818463007429755056)) (node (node (lf 7822122132367603810436) (lf 102265856147496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101167217803412) (lf 118761551593620) (lf 3211529)) (node (node (lf 14832607389) (lf 16107962480) (lf 14832607389) (lf 14832607389)) (lf 95507501207548606221221916) (lf 811075) (lf 3522875)) (node (lf 1035920284480454790) (lf 6644359235) (lf 7584194637) (lf 3375473))) (node (node (node (lf 148437156888582) (lf 15436144742) (lf 148437156888582) (lf 148437156888582)) (lf 8781505959783715651750) (lf 15906480331) (lf 136904835801273)) (node (node (lf 10330428896601853558792) (lf 15033860148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825541145) (lf 1008925627771322520) (lf 3227925)) (node (lf 106113677893785) (lf 139100905971885) (lf 61029808136231) (lf 3408201)) (node (lf 128105521160359) (lf 117111478853827) (lf 1135037413930401964) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 12080021509) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 1035941177349128326) (lf 1080995317913796782)) (node (node (lf 5570207763) (lf 14228267092) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 132505178595529) (lf 141304224751857)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 121510733455517) (lf 3309863)) (node (lf 29139809902627) (lf 35738356260913) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 581639) (lf 15704342533) (lf 581639) (lf 581639)) (lf 15906218155) (lf 7969930299079227113608) (lf 132507057856721)) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 51132995624981) (lf 3219847)) (node (node (lf 4093878293) (lf 128657088397396) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 141302345474257) (lf 3473717)) (node (lf 1368103) (lf 7121298999747529801888) (lf 130857723322538) (lf 3408231))) (node (node (node (lf 630789) (lf 12482723847) (lf 630789) (lf 630789)) (lf 4228243495) (lf 1679437) (lf 203416228479026)) (node (node (lf 1677910035) (lf 14631108648) (lf 1677910035) (lf 1677910035)) (lf 4228276263) (lf 679959) (lf 3260685)) (node (node (lf 10671579287) (lf 131956831289446) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 7181459523) (lf 3350935)) (node (lf 26940786663461) (lf 13624713411) (lf 8389501005) (lf 3482023))) (node (node (node (lf 1433759) (lf 16107233392) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 14832738501) (lf 208915598770268)) (node (node (lf 101715094462613) (lf 16644472884) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 14765744330) (lf 3424537)) (node (lf 7084274890716363292816) (lf 9298010295745849426076) (lf 1612349146650951718) (lf 3162443)) (node (lf 8560081976655523119240) (lf 918844288368394372) (lf 7584211051) (lf 3539325)))) (node (node (node (node (lf 73733) (lf 12885426181) (lf 73733) (lf 73733)) (lf 1417261) (lf 12101424440460528091144) (lf 1657386792662171728)) (node (node (lf 10134659219) (lf 1835153) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 132506252353741) (lf 141304224686273)) (node (node (lf 120409073901723) (lf 138551351017536) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 139103322218709) (lf 3457321)) (node (lf 3020234789) (lf 11806208975238779568160) (lf 1117020816129196200) (lf 3195229))) (node (node (node (lf 1630343) (lf 2031621) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 8560262142083443753096) (lf 141303419314353)) (node (node (lf 99516339626131) (lf 14630977560) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 10537361557) (lf 1835226) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 1153045214430691536) (lf 3408183)) (node (lf 6912548903) (lf 9445602264933327044768) (lf 7584194667) (lf 3539303))) (node (node (node (lf 1286289) (lf 13422878792) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 5436448837) (lf 17249018073)) (node (node (lf 83573018345606) (lf 131952670539816) (lf 83573018345606) (lf 83573018345606)) (lf 1396149973103722518) (lf 123709622493337) (lf 3211535)) (node (node (lf 1318945) (lf 16644915306) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 7315431461) (lf 3522881)) (node (lf 31338833158153) (lf 4899512387) (lf 132507057873069) (lf 3473779))) (node (node (node (lf 139273) (lf 16912539772) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 14027448523) (lf 1711436585126035516)) (node (node (lf 119307817394325) (lf 116560715481146) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 14698496154) (lf 3162395)) (node (lf 2617548835) (lf 4362592315) (lf 15638257831) (lf 3342667)) (node (lf 1400875) (lf 1630279) (lf 7449960551) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 1187845) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 12027736542807803314182) (lf 132507192090831)) (node (node (lf 1319057) (lf 12080021521) (lf 1319057) (lf 1319057)) (lf 106114751783085) (lf 1071971074416656582) (lf 140754468831452)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 1567320846287601692) (lf 3211553)) (node (lf 3422904355) (lf 4228341807) (lf 132506789404841) (lf 3391829))) (node (node (node (lf 1220741) (lf 14228168788) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 128107132035271) (lf 141303419363565)) (node (node (lf 29138736029715) (lf 16107315312) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 696403) (lf 141303419248833)) (node (node (lf 2214830107) (lf 128656283091016) (lf 2214830107) (lf 2214830107)) (lf 104466222637210) (lf 139103053717661) (lf 3309867)) (node (lf 99517145063587) (lf 141300197744825) (lf 13355938164705535475786) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 1187975) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 120410282221763) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 16644243480) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 120960776315076) (lf 3547567)) (node (node (lf 14832378013) (lf 16913219708) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 9445746396616225063072) (lf 3359035)) (node (lf 127004935774371) (lf 6644342851) (lf 7315742765) (lf 3539307))) (node (node (node (lf 1679533) (lf 1835015) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 14027432139) (lf 141303956185305)) (node (node (lf 18143619751945) (lf 109963242962996) (lf 18143619751945) (lf 18143619751945)) (lf 3825639449) (lf 123709622395033) (lf 3358995)) (node (lf 106113677910169) (lf 139101174472885) (lf 195720318058532) (lf 3162439)) (node (lf 128104447402149) (lf 5704851525) (lf 1135039063399416012) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 10201636888) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 927851487757353094) (lf 131407411994831)) (node (node (lf 1543675923) (lf 13422362641) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 1513271052884082704) (lf 139104060407996)) (node (node (lf 155033018785810) (lf 116561118134336) (lf 155033018785810) (lf 155033018785810)) (lf 34638710399019) (lf 123709890977949) (lf 3227941)) (node (lf 11476983971) (lf 105565935485086) (lf 136905372803273) (lf 3539285))) (node (node (node (lf 73735) (lf 1835141) (lf 73735) (lf 73735)) (lf 11879686315) (lf 128107668971721) (lf 132507192074417)) (node (node (lf 29139004497941) (lf 16912621692) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 679955) (lf 3162371)) (node (node (lf 2214830101) (lf 14631469140) (lf 2214830101) (lf 2214830101)) (lf 35738222026805) (lf 9298167940976408625308) (lf 3375413)) (node (lf 774711505958748292) (lf 141300197728417) (lf 130307900137643) (lf 3506533))) (node (node (node (lf 237585) (lf 11275395112) (lf 237585) (lf 237585)) (lf 3154468903) (lf 129207314768067) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 105564391079976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 120960574849172) (lf 3178765)) (node (node (lf 10805829787) (lf 2031840) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899919622172) (lf 811043) (lf 3178813)) (node (lf 1035923583082487942) (lf 5570650179) (lf 7584194605) (lf 3408241))) (node (node (node (lf 1302663) (lf 15704342535) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 14027432133) (lf 1153058409375531192)) (node (node (lf 10330428900450345598984) (lf 126455917625396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542185) (lf 1117012018828214424) (lf 3277077)) (node (lf 123705863938201) (lf 139100905971869) (lf 1612349146651181126) (lf 3457353)) (node (lf 101716705222793) (lf 117111747289283) (lf 1135039063399170220) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 12080685108) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1646665) (lf 1080995317645164718)) (node (node (lf 1812127763) (lf 1785873) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 132506252353743) (lf 141304224751841)) (node (node (lf 120409073885339) (lf 128655746220096) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 139103053766861) (lf 3375401)) (node (lf 2751766563) (lf 35738356162593) (lf 1117024664621465800) (lf 3473751))) (node (node (node (lf 1122439) (lf 15704563818) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 8560226109437932765320) (lf 132507057856689)) (node (node (lf 83418980732527781374738436) (lf 105563317338136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 46734814781461) (lf 3227907)) (node (node (lf 6241361941) (lf 131955623329876) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 123709890896033) (lf 3506485)) (node (lf 2751782947) (lf 9445602264933595545776) (lf 129758144315562) (lf 3424615))) (node (node (node (lf 368669) (lf 12483354682) (lf 368669) (lf 368669)) (lf 7449468967) (lf 5167996997) (lf 2040039)) (node (node (lf 204823) (lf 15033761832) (lf 204823) (lf 204823)) (lf 1396149973103820838) (lf 188021991850006) (lf 3293453)) (node (node (lf 12819095707) (lf 16644882534) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 7181459491) (lf 3375425)) (node (lf 31338833174565) (lf 13624729795) (lf 8389500973) (lf 3359091))) (node (node (node (lf 1695903) (lf 2031623) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 15906480325) (lf 208915598770236)) (node (node (lf 119307280507029) (lf 138550545711156) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 14765744282) (lf 3473689)) (node (lf 8264866511433774596240) (lf 9298023808193998979228) (lf 13208364209366475784230) (lf 3195211)) (node (lf 8560118005452542083208) (lf 954873085387358340) (lf 7584211047) (lf 3359103)))) (node (node (node (node (lf 172037) (lf 12885991488) (lf 172037) (lf 172037)) (lf 3020251173) (lf 1477220814650114056) (lf 1657386792662171696)) (node (node (lf 10403094675) (lf 15435874321) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 132506252353737) (lf 141304224555201)) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 123709890928797) (lf 3522857)) (node (lf 3557105701) (lf 11806208975238511067168) (lf 1117024664621220008) (lf 3277149))) (node (node (node (lf 1122313) (lf 2031749) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1663051) (lf 132506789224625)) (node (node (lf 117108525670547) (lf 15033630744) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 12684861595) (lf 15436824678) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 1013430876934635680) (lf 3424567)) (node (lf 6912532515) (lf 9445602263833815416992) (lf 68727060930667) (lf 3359083))) (node (node (node (lf 1679505) (lf 14227767303) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 6241787981) (lf 17249018041)) (node (node (lf 86871620378758) (lf 16644374568) (lf 86871620378758) (lf 86871620378758)) (lf 1396149972701069334) (lf 136903762026697) (lf 3244303)) (node (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 195720318304324) (lf 3547567)) (node (lf 10920724719606218145828) (lf 5167947843) (lf 139104127639757) (lf 3506547))) (node (node (node (lf 270353) (lf 10200743953) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 16040730831) (lf 141304224653533)) (node (node (lf 101715094446217) (lf 14631256122) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 1810525) (lf 3195163)) (node (lf 2885984291) (lf 4362592303) (lf 131407143297191) (lf 3178833)) (node (lf 58827831894059) (lf 4899528771) (lf 7449960495) (lf 3473791))))) (node (node (node (node (node (lf 1335429) (lf 1089553) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 113812943986883) (lf 132507192090799)) (node (node (lf 1450129) (lf 12080783412) (lf 1450129) (lf 1450129)) (lf 132503030849709) (lf 1712209) (lf 140754468831420)) (node (node (lf 7969822190145161576584) (lf 16644522042) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845361676440) (lf 123709890978005) (lf 3277089)) (node (lf 6644129827) (lf 516143) (lf 136904835915977) (lf 3424597))) (node (node (node (lf 1351813) (lf 1785861) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 128107132035269) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 2031633) (lf 46730922074131) (lf 46730922074131)) (lf 483379) (lf 5704933443) (lf 1157563659344150720)) (node (node (lf 1946378261) (lf 131954818023496) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 9298167940976811344076) (lf 3178801)) (node (lf 99517413499043) (lf 106115691323553) (lf 13355938164705535475754) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 10200743943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 129207314784459) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 138548666662936) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 990910679573102740) (lf 3383707)) (node (node (lf 12684861589) (lf 15436873830) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 843875) (lf 3391803)) (node (lf 127005338443943) (lf 5033746499) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 1835143) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 13758980293) (lf 141303956185273)) (node (node (lf 10330320810210796666888) (lf 116560312827956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362543145) (lf 136904298930329) (lf 3391763)) (node (lf 123705863954585) (lf 139101174472877) (lf 1892455) (lf 3342663)) (node (lf 128104984289447) (lf 5704884293) (lf 1135039063399415980) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 11274616837) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1035937878814244998) (lf 131407411994799)) (node (node (lf 1812111379) (lf 13422960712) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 114912858317001) (lf 909375)) (node (node (lf 155035032059931) (lf 14631305280) (lf 155035032059931) (lf 155035032059931)) (lf 33539064487979) (lf 121510733455565) (lf 3309861)) (node (lf 93469629776035) (lf 105015844126878) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 188423) (lf 15435874309) (lf 188423) (lf 188423)) (lf 11611234469) (lf 119311039013001) (lf 141303419363537)) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 1744981) (lf 3187075)) (node (node (lf 4093911069) (lf 15034122324) (lf 4093911069) (lf 4093911069)) (lf 35738222026797) (lf 123709890961617) (lf 3391797)) (node (lf 810740302977712260) (lf 106115288670369) (lf 131407411765419) (lf 3539301))) (node (node (node (lf 368657) (lf 12080021511) (lf 368657) (lf 368657)) (lf 4228243499) (lf 981897982156300482) (lf 811059)) (node (node (lf 7822230220957885309060) (lf 109962437656616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163456660) (lf 990910679573102740) (lf 3195149)) (node (node (lf 10805829783) (lf 16913268860) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 7181492323) (lf 3277117)) (node (lf 1035923583015338118) (lf 97322144410151951708749891) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (lf 35737416622121) (lf 14832771277) (lf 2072701)) (node (node (lf 10330428900450345582600) (lf 128654940913716) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953542169) (lf 1117015867454455960) (lf 3375385)) (node (lf 123708011454621) (lf 7084401006900703232156) (lf 1612349146651181094) (lf 3490121)) (node (lf 6789194545579406164104) (lf 117111747322053) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 12482723845) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 40136939708425) (lf 1076488969238724782)) (node (node (lf 5570256915) (lf 1786001) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 123709085556937) (lf 141304224751809)) (node (node (lf 102815008776339) (lf 131954281152576) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 139103053766813) (lf 3408169)) (node (lf 3557072931) (lf 96716463925156082222497824) (lf 1117024664621465768) (lf 3490135))) (node (node (node (lf 1237127) (lf 16107044869) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 8560262138234951729288) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 51132995510293) (lf 3293443)) (node (node (lf 6241624093) (lf 16644735060) (lf 6241624093) (lf 6241624093)) (lf 68723570860085) (lf 123709622460577) (lf 3522869)) (node (lf 3154452519) (lf 9445602264933595545760) (lf 130857655943338) (lf 3457383))) (node (node (node (lf 630829) (lf 12885426183) (lf 630829) (lf 630829)) (lf 11879702699) (lf 6241755211) (lf 2031846)) (node (node (lf 188435) (lf 126455112319016) (lf 188435) (lf 188435)) (lf 1396149973103820822) (lf 123709622493385) (lf 3326221)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 7315677221) (lf 3408193)) (node (lf 31339370061863) (lf 111063963566275) (lf 139104396091627) (lf 3391859))) (node (node (node (lf 1695919) (lf 2031751) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 15906611405) (lf 208915598639164)) (node (node (lf 101715094462601) (lf 105565599039546) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184565) (lf 120960977551514) (lf 3490073)) (node (lf 8265006124671624773776) (lf 1564735) (lf 16040927463) (lf 3244363)) (node (lf 8560118009301034123400) (lf 954875284410613892) (lf 62129856897071) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 13422362629) (lf 303109) (lf 303109)) (lf 4094009387) (lf 1477224663142154248) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 15436226662) (lf 10403111059) (lf 10403111059)) (lf 434227) (lf 8265082710607389065360) (lf 141303956250849)) (node (node (lf 837756402579759250) (lf 14631370824) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 139103322218701) (lf 3162411)) (node (lf 3557138469) (lf 11806208974138999439392) (lf 1925227) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 16912449541) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 181424519471170) (lf 141303419117745)) (node (node (lf 117110136283283) (lf 126454038577176) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 14832345243) (lf 15705260138) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 1153045214430691488) (lf 3473719)) (node (lf 6912598055) (lf 1597507) (lf 62129722712141) (lf 3391851))) (node (node (node (lf 1286277) (lf 14228185172) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 7315529805) (lf 16712016089)) (node (node (lf 86871553228934) (lf 138549740404776) (lf 86871553228934) (lf 86871553228934)) (lf 1515577) (lf 119311307448473) (lf 3260687)) (node (node (lf 1297054836503805968) (lf 16644964464) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 139100906021021) (lf 195720318304292) (lf 3359043)) (node (lf 10920724715757726105608) (lf 5704818755) (lf 139104127639725) (lf 3539315))) (node (node (node (lf 401425) (lf 10201735192) (lf 401425) (lf 401425)) (lf 91882494649641645491191824) (lf 13893198023) (lf 141304224653501)) (node (node (lf 101715631349897) (lf 15033909306) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 68725718556749) (lf 3244315)) (node (lf 2886000675) (lf 532543) (lf 1071984270166769830) (lf 3244369)) (node (lf 10994520702001000833058) (lf 56629748359235) (lf 7449927727) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a4b2c0c50995 0x2fc2654967834a 0x25ae1e985b092d3 0x19cc35fc6bf0fdd) (w 0x25be36d806a92db 0x1ac35887e70db5 0x6f40df89718006 0x25ce1a08674837f)) (q (w 0xe0c34849758b92 0x177c2ee806692ef 0x1b643f2877c92f3 0x25f63fb873892f7) (w 0x16435687e50d99 0x2c44c0c00312ff 0x261622685b49307 0x15ba356c6ad0005))) (q (q (w 0x1acc36749878be2 0x1b6c4c4c0590d9f 0x2636132818e9317 0x16dc11f846b00cd) (w 0xd7c4bc498f8b66 0x264e28a80669323 0x25fe001819f12fd 0x265635e872f0575)) (q (w 0xb5a4cbc1bb05a9 0x1b043d5499981aa 0x267608e84f49337 0x1eda4cfc0a30975) (w 0x268639f87b78fa6 0x1c524d1c46b0d09 0x11ac27c49a58fee 0x26a62f88946934f)))) (q (q (q (w 0x26ae235823300cd 0x16923dec7f70f79 0x169a4d6c5490b82 0xa4d7c5490b76) (w 0x1ace35986b10a96 0x157a4d1c4691345 0xf942b049b18a8e 0x26d623980669367)) (q (w 0x132426582c90296 0x26e63fb87b0936f 0x26ee15083370571 0x1c8e38087c70e45) (w 0x1dba4dec7e30ff5 0x7415e49bf8d86 0x1b1c3a249c1803e 0x1c424e1c3110e8b))) (q (q (w 0x151c2b047118fc2 0x271e3fb87f4938b 0x1e124e4c99b0e65 0x1e8c39a49cb8fda) (w 0xaf44e7c78b139b 0x1eac3e9878893a3 0x1e2a4eac4bd13a7 0xd9c03346c38d86)) (q (w 0x276614a81f693af 0x1b1439b49db8602 0x277628384f48e6f 0x277e36387f50d21) (w 0x1eca4f0c2950779 0x25f439649e38d7a 0x1b1c38a81de93cb 0x17d441b49e78e72))))) (q (q (q (q (w 0x27ae34f89e98d22 0x1ccc36087ab1389 0x19da4f6c021003e 0x1faa4f7c6bd0fd6) (w 0x148c34249f18fda 0x1cb43fb87d493e7 0x1b0438d49f58ca6 0x27de19886768e37)) (q (w 0x744fcc4a50979 0x1f2c30e49fb8042 0xc924fec7f50d8e 0xa541dd49ff86b6) (w 0x1bf63f386fc9403 0x1b6e035810d0db6 0x131237dc7e50df5 0x281628c8a0387de))) (q (q (w 0x1a42503c5f50d21 0x1e8c37b49bd937a 0x28262f180668def 0x1dac3d3c7ed0f4d) (w 0x1cbe3f6872e9417 0x1d5a1a6c74d0699 0xfec2b6474d8e5e 0x283e1328078941b)) (q (w 0x151c508c5f50add 0x27ae4f5882a9427 0x100450ac5470ae1 0x28662a3856c942f) (w 0x1afc3c34a1b8bea 0x287e35f8730943b 0x2712504c5e11411 0xb1a510c021003e)))) (q (q (q (w 0x27544d94a2386ca 0x1b1c3d28560944b 0x287c33b4a278fea 0x28ae4e387a49453) (w 0x1c7238cc7e30e31 0xd94344471d8d8a 0x28be2e48672945b 0x2882518ca21105d)) (q (w 0xcdc1894a338f56 0x1ac35d86e2946b 0x1b8e1a782c68d77 0x19d24f0c2f313c1) (w 0x28e61988a378b92 0x153c51dc4010ad9 0x28c62c08a30947b 0xb2a51fc9b90f49))) (q (q (w 0x26dc1648a418476 0x20164028019018a 0x27aa4dbc4e71055 0x27ec3c186c70fea) (w 0x1954402882f1046 0x202c17e837f136e 0x26dc33649eb81aa 0x1eac51889e89487)) (q (w 0x1e2436386c10fea 0x20bc41189fb0f06 0x20ac2738655100a 0x202c17e8a4306fe) (w 0x20aa4f4c9eb01aa 0x27a440dc81b0d46 0x27ae3fb878e93d3 0x291606a89b71015)))))) (q (q (q (q (q (w 0x28ce3c486c11465 0x2014417882313f6 0x202c17e8a450caa 0x1f8c3c94a4581aa) (w 0x291e3fb87a48f27 0xaf2524ca2b0ac5 0x1954417829f13da 0x2914409801f003a)) (q (w 0x1b1c3d8857093db 0x27b64f6883a948b 0x10045108a3f0ae1 0x204a525c81f0a8e) (w 0x1fa24f4c83b13d2 0x293e3398a4d938e 0x20ec4f482e11035 0x290c405481b93da))) (q (q (w 0x12f24f4c2df01aa 0x201441184a51466 0x202c4db8021003a 0x201632a882f01aa) (w 0xb8c40785931495 0x20bc16888051026 0x206c16f89e90caa 0x1582402c83b13da)) (q (w 0x1b063c486c10f56 0x20ca40dc37f0d21 0x1f4c3b649b78b82 0x27a61b282c88edb) (w 0x41a4f6c4e50a85 0x264a519c2ff02e2 0xfc07749938a2e 0xd9c4c940ef85e2)))) (q (q (q (w 0x1a22521c6850d0e 0x264c0338a4b86d2 0x294652185e30bc2 0xfc2529c47307ed) (w 0x14842f543f188e6 0x14fa52ac47700ce 0x275a52bc16f0a42 0x1fd44bb49d786d2)) (q (w 0x19dc52cc7e90d8e 0x2554301895a94b7 0x282252ec5470a92 0x297e34486870a4a) (w 0x297c4eb85e113e5 0x119c1fb49f38d36 0x1f943b94a6187a6 0x15744e984b88ee7))) (q (q (w 0x25b43d44a6387ca 0xf94533c55d14cb 0x29ae05782ba94d3 0x19ca536c3410ced) (w 0x1abc3564a6f8b82 0x1abe4ea855c8d5b 0x1572538c3770645 0x2bc25d4a7387ca)) (q (w 0x16253bc4a514eb 0xcb41cd46cd8d9a 0x27e605789f894f3 0xb5a53dc0ad0575) (w 0x35426a4a7d853e 0x262e4c5806a94ff 0x3aa358c7e70d61 0x1572540c4d5082e))))) (q (q (q (q (w 0x2a162a48a838b76 0x2a1e16a89bd0e79 0xb5a544c2a70ca5 0x170433a4a8b86fe) (w 0x1ce43fb86ee951b 0x1572548c0ed151f 0x170e2a485c307ce 0xb5a549c1bb0ae1)) (q (w 0x1ab254ac0d506f2 0xff420e4a978956 0xf8c2ae4a9987b6 0x2a762fd856e9537) (w 0x187235fc6bf0f51 0x1afc5464a9f83a6 0x1b1c3ea8a889543 0x2a8e2fd856c9513))) (q (q (w 0x1b1c552c7a50abd 0x1b143ad4aa78fea 0x29cc1f289d48d8b 0x2aa622884fa8eb7) (w 0x1a22555c5490abd 0x195444f4aad8a16 0x2ac625284ba955f 0x12e2559c9e505ad)) (q (w 0x9e430e4ab5894a 0x2ae61958676956f 0x2aee36387d50ca5 0x1e5c55ec7a30e81) (w 0x2b061968312957f 0x2b0e2a381bd0add 0x67415c89c91365 0x2b1e3f187b4958b)))) (q (q (q (w 0x1f8c39e4ac98ff6 0xb54565c7fb0e7b 0x278e4f187d6959b 0x2b3e0dd86530ade) (w 0x151c568c1bb0add 0x2b562dc855c95a7 0x26c239cca470e71 0xf642654a47833a)) (q (w 0xa7c15c4ad78146 0x2b6e0ce82b895b3 0x19da56ec71d03c5 0x18542d84adf949a) (w 0x2b8e3fb87ca95c3 0x2b9630d87f58fea 0x194c0ef89a50fa9 0x1af43f586728fab))) (q (q (w 0x1b1c3f486728d7b 0xcdc33b46c78f62 0x132c1ec855c934b 0x4c08e8aa895cf) (w 0x2bae0c8856095d3 0x1aa576c5ef0c8d 0x16ec55546dd8dba 0x28662008a1895df)) (q (w 0xaea578c37b0d21 0x16d23c5c78b139a 0x1f4c3e849cd889e 0x2bce3fe861f0fa3) (w 0x130257ac7b70f29 0x17bc2d94af787ca 0x151c2e48a7295f3 0x1d0e3ae874294e7))))))) (q (q (q (q (q (q (w 0x1fbc57dc73d05ad 0x17243638a1a95fb 0x29b41708afc8d8f 0x1dba57fc37f053e) (w 0x1f8c379476f957a 0x2af63f187a88de7 0x1af630d86bd0f99 0x12e44b6c96d0f0d)) (q (w 0x1f8c3c34b0187ca 0x2c062e48b008f0f 0x1e3e3fb878f09a9 0x229427e84010d8d) (w 0x1572581c655113e 0x10cc3f183d90f52 0x1b1c33983fb0fde 0x2c0c44785470b92))) (q (q (w 0x13f4298869f114a 0x195444f80890106 0x220c2c786488f53 0x29cc2f7803f114a) (w 0x1dac3d5856d083a 0x1fdc3f687d30f62 0x12e43c187850f12 0x224043854707ca)) (q (w 0x138c43f888f0802 0x12943d4854309ce 0x17427e88930a5a 0x227c044808500b6) (w 0x226a02dc8ad0caa 0x16e02d88970a0e 0x226a02ec2790c41 0x16e44b805b0a16)))) (q (q (q (w 0xae2360c6c10971 0x16c45447858542 0x9401484cc80b7 0x940a38a088f13) (w 0x15b451f855c8f53 0x223e1e984508f57 0x1b62449c9c90571 0x278c2b646d98fca)) (q (w 0x254244fc4010ca6 0x1b024e4c5470a92 0x132a4f1c19d07ca 0x283a581c0250052) (w 0x282c20e4a0f8072 0x1f5e3eb86529417 0xb9c153837905a9 0x298e2a38a62960b))) (q (q (w 0x2452583c471093d 0x32a584c9030662 0x2c2e16582c7028e 0x2c36031806506dd) (w 0x2c3e28f852100cd 0x2c46292852300cd 0x23fc13c837b0731 0x1ed2589c8d51296)) (q (w 0x15ce2b989bd937a 0x19a572cae512ed 0x13cc11f813d1346 0x14443448b1589ea) (w 0x18c03085e8962f 0xa9c1c183129633 0x1f8c3da856e9637 0x1d963f287648f6b))))) (q (q (q (q (w 0x17962f280650bcd 0x263a2f3c5b90b65 0x2c761948323027a 0x2c7e33a89f10f99) (w 0x151c2b74b218c3a 0x2c962ec85b09647 0x2c9e352849d0c91 0x2c823d8cae30f61)) (q (w 0x121c2194ae38b92 0x2cae0fd89ae9653 0x2cb60b4811b02b1 0x7ba594c3fb1651) (w 0x15bc0c8826d0366 0xc8a597c55f0c3a 0x25ec0354b318426 0x2cce117832292f7))) (q (q (w 0x2cd63f687eb0ce9 0x41a59bc0d51171 0xc8a59cc04509d2 0x1140804b3b831a) (w 0x2cfe0c581b0967b 0x2d062c984e90cd9 0xc8a5a1c3550d0d 0x8441914b458656)) (q (w 0x1643678728968f 0x1ac400146cf84f6 0x2c7e58f861a8d63 0x2d2632184710c91) (w 0x19d25a5c5370c95 0x1fac51b4b4d8b7a 0x19342ae47eb8fda 0x1643d086d4969f)))) (q (q (q (w 0x2d4609a82ba8dab 0x2b605683490575 0x1aa5a9c233042d 0x82c19146d98db2) (w 0x2d5e4bc868696ab 0x2d662ec85db00cd 0x1efa5adc49b0a81 0x1f8c39847bf8fda)) (q (w 0x13e25aec2b90e63 0x1140844b5f8b5a 0x1f0e3e987c296c3 0x16d23e9c2e51331) (w 0x112c2424b638416 0x112c30685b096cb 0x190c23e864a96cf 0x2dae0b583bc96d3))) (q (q (w 0x13b25b6c7f50d21 0x2dbe2a0853b02e2 0x13ca5b8c3551559 0x1140834b738896) (w 0x2dde116829a96eb 0x2de60d281a9042d 0x223a530c02914c1 0x9c0d5488f88ce)) (q (w 0x6be01381ae8357 0x6c20d6c0270359 0xa41fc41b1804e 0xfce01483f287f3) (w 0x73a1fbc02907ed 0xe40e541cf8072 0x5de04281768397 0x33a14dc0870535)))))) (q (q (q (q (q (w 0xdc06f40cf804a 0x73601c81cc81bf 0x37206dc03701b5 0x2140ba40dd806e) (w 0x12601a804882eb 0x5ca023c035008d 0x21c14e4173810a 0xa5e0438296853b)) (q (w 0x33214cc0870531 0x9406540cd804a 0x32601280c88197 0x128a250c0890941) (w 0x22424f44a38112 0x12e01a804a893f 0x10421fac02907e9 0xec20744118076))) (q (q (w 0x103601d840c881f 0x294a209c03b0825 0xa41f84a538052 0x2c1e0448b0687e3) (w 0x1b8a043c08716ed 0x1a5c5a14b7785ee 0x2cfe1178b3e9687 0x1232059c01d0165)) (q (w 0x6c020448d8102 0x10e00d80428083 0x1012245c0810915 0xc40e044058066) (w 0x68600f81a08383 0x2d213dc07f04f5 0x1f40af40b5803a 0x58603e816082bf)))) (q (q (q (w 0x9f2140c07f0501 0x1fc13f427d80fe 0x295e34e8a5684ff 0x2d0259cc3051671) (w 0x17c451e4b41860a 0x294634d8a5096f7 0x1eaa0dfc031037d 0x1ad400147ab8a8e)) (q (w 0x1ade35b80028d6b 0x162001c6b90005 0x1b4402c46b98da6 0x16636b80588da3) (w 0x1aa369c6df00d5 0x1b9404c406b8dc2 0x26637380988daf 0xf3a36fc75f079d))) (q (q (w 0x1d841e746e18ec6 0x1b963ed8652879f 0x194a373c7d90ca5 0x1f7c329475f8fba) (w 0x1d863d187968ca7 0x1d2a37cc75d0df1 0x1fdc36b474b8eba 0x1b7e3fb86de8daf)) (q (w 0x2623a3c7ed0e8d 0x1fb41e740998fda 0x1d763f687d6879f 0x1b9a370c7e30dc1) (w 0x1f9438f46e78fc6 0x1c2e3f3870a8e3f 0x1dd2390c7e70e41 0x1f9c3cd47638fce))))) (q (q (q (q (w 0x1bae3f086ea8eeb 0x1ad2386c7e10e19 0x1f1c35c46b58fc2 0x1b4e3e386d28d73) (w 0x1ada3bcc7a10ef1 0x1e8403546b78f42 0xe3a9800280d7 0x5a02cc75300b1)) (q (w 0x1c400b4037806e 0x1d4e400801680e3 0x5a015c02b002d 0xe400b4035806a) (w 0xee01d80168073 0x5a036c06d002d 0x210c00b406f80de 0x1e6e42280168f2f))) (q (q (w 0x5a3d0c863002d 0x213400b47a390aa 0x1f5e43580168f8f 0x5a3ecc849002d) (w 0x216c00b47db90a2 0x1f7e43780168fbb 0x5a3f0c877002d 0x21ec00b47e390ce)) (q (w 0x1f9e42c80168fcb 0x5a3f6c85f002d 0x2c03c401790e6 0x3600680788017) (w 0x102007c00f00f1 0xb40214041805a 0x10603d80408087 0x122021c07b0085)))) (q (q (q (w 0x8c02340498046 0x12e011804a808f 0x2cfa03cc257010d 0x643a94087804e) (w 0xae401802a8ea7 0x1e5a01ac0230069 0x20243cd4797900e 0x1e8641487a08f37)) (q (w 0x1f1a3d1c8190f45 0x20c43eb47c79022 0x1f6640687d88faf 0x1f723edc8150fb5) (w 0x20d43ef47dd9042 0x1f8641e87e08fbf 0x1f923f1c82d0fc5 0x20743f347e59082))) (q (q (w 0x1fb641287ec8fcf 0x26c200bc839002d 0x8bc0d547f78336 0x16c411985b68357) (w 0x202622683d69003 0x20d61bc82e70731 0x210615082ed15b5 0xb2c164823b0359)) (q (w 0x26ea422c0bf1087 0x62c0d54849833a 0x16c440085ec8357 0x214650f8674909b) (w 0x215619b85c91092 0x2132422c0111089 0x16ca42cc3d307da 0x35445d485b845a)))))))) (q (q (q (q (q (q (q (w 0xb9c17488ae90bf 0x12e041804a90c7 0x16c2041c9a91291 0xb2a433c6290c62) (w 0x2562435c027004a 0x1572437c5c90b82 0x17042ae48738a92 0x2a7243dc9c910ef)) (q (w 0x2d642d849a98a9e 0x84c5ac85b2953b 0x98c133818e95b7 0x31c1b182c8967f) (w 0x2dfe1098b1c96fb 0x2e061bc83310731 0x21025c1c2a705a9 0x151c3ae4841865a))) (q (q (w 0x2e1e1f384b8970b 0xcc20280030ecd 0x1d9e3ae87f88007 0x25e25c4c65511ad) (w 0x2e2e342868906d2 0x21025c6c2a10eb9 0x343d04b8f8e5a 0x2e4644b800f0016)) (q (w 0x2e4e4bc89d70d0d 0x2e565c585250a46 0x2e5e3fd82a70dcd 0xb5a5ccc3851315) (w 0xc0c3364b9b8706 0x9e41768398973b 0x2e860dd89a8973f 0xccc5d1c1990571)))) (q (q (q (w 0x2e9613c83988667 0x2e7e46e8b9f12bd 0x1cbc2b08ad70579 0x2e9e0ce8ad78f4e) (w 0x2ea644e88691315 0x2eae25384a90d59 0x274605789d114e9 0x1bd253ac9e51081)) (q (w 0x12d42b046f58eda 0xcca25ac2bd0c9a 0x17cc4bb43338542 0x2ebe1f288e4975b) (w 0x14443428789162d 0x145428b8b928f13 0x2c543424b179716 0x6743c24b158d12))) (q (q (w 0x2ec60ce85649727 0xe25d9c03f0841 0xaea5dac00f0016 0xa8419a8bb78162) (w 0x2eee25286e69773 0xaea5dec2090b65 0x154c3734bbf8e9a 0xcac5c94553894e)) (q (w 0x292e28b8a4a9727 0x1c8e08687230401 0x15925e0c5f51225 0x19544184bc387ca) (w 0x2f1608584f49063 0x2f261958bc78626 0x8025e5c0ab0979 0xdec48c45538aa6))))) (q (q (q (q (w 0x2f265e4868a979b 0x2f3e125825503b9 0x78a5e8c54912b5 0x12f25e9c07b00fe) (w 0x2aec5524bd587ca 0x2f5e0c68214954b 0x2f6625384a90d61 0x1e945edc4a51575)) (q (w 0x16e44a485490abe 0xa840ce8a43162e 0x12f25eec89b105a 0x2bc2568ab108c2) (w 0x1b3437e815f021a 0x9d436c896f0e06 0xe6c1cc8251024a 0x1d5c18983110d22))) (q (q (w 0x1cbc3a289c70d86 0xdec150872d0e6a 0x2104092c2ed065a 0x21945ee891117bf) (w 0x2f7646a88991056 0x226c5ee8789125d 0x1aca5eec93b129e 0x1d8c4b746b38a9a)) (q (w 0x2f8e2a389b297c3 0x23b25f2c3e50839 0x23ba5f3c8f10bea 0x144458a4be98a92) (w 0x2f765ee88ea97d7 0x1fbc5f6c7311091 0x2fc60cb8bd897df 0x1b925f9c5471589)))) (q (q (q (w 0x2ac25d4bf58f6e 0x2ac0864bf78952 0xa845dc82bb17f3 0x2ff605882be97f7) (w 0xccc11089c30e59 0x2fec37d86cc9387 0xccc4d2831309fe 0x1cc44f887471772)) (q (w 0xafa5fdc7fb0ff2 0x1540cc810d0156 0xc440c385a30402 0x1cc437387450626) (w 0x66615087ef0fd2 0x13fc28085d50d99 0x1c940cc89a50cea 0x1b4c03586d90e02))) (q (q (w 0x20ac44c83370d22 0x1c94100419990ca 0x16840c382210daa 0x19d418884ff0a02) (w 0x1b9c4f88747134a 0x12940cc87fb0ff2 0x226441582a1066e 0x2fb43a4418791aa)) (q (w 0xa8419b82510622 0x6645fd86908333 0x226441582a1066e 0xe0c46a818705c6) (w 0x1c04086418797ba 0x168e0c989808b43 0x2fb639a86f701d5 0x192a5fdc5fb12a9)))))) (q (q (q (q (q (w 0x1afc33a4bff8526 0x270e15089c29803 0x2ace4028ab31381 0x1f1a601c00d0fc1) (w 0xb944574c05801a 0x140c35c879c980f 0xaec39887488a07 0x140c09581350626)) (q (w 0x269433a84631386 0x1b6a3cec2a1066e 0x1a44093808f0332 0x1d144e382bb0626) (w 0x1e743f787e90e62 0x20ac43282a1066e 0xe0c17181279132 0x61e0c38bdd11aa))) (q (q (w 0x1f6a0ccc0950219 0x221c005800f001a 0x221e232849e8db7 0xce45eec5d50ce9) (w 0x2e6e1538b9a9813 0x25ba605c5d50fed 0x8841884c0d870a 0x23aa110c3390cea)) (q (w 0xcd453d4187830e 0x1c841004a7b8542 0x303e23189888e43 0x2d46150833516a1) (w 0x322608c7470ead 0x77a609c13b013a 0xb40188c15833a 0x12242df861a982f)))) (q (q (q (w 0x30661c189988b7f 0x306e1e8842307e5 0xbc453d83331311 0xf2e1e58404983b) (w 0x1da2202c337146d 0x287c15d4c1f93d6 0x308e1788a6a9843 0x1fe250fca1f1349)) (q (w 0x1c823f5c3370fd6 0x64c128896f0be6 0xccc3c283110d22 0x1d543988747138e) (w 0x2c4c390c7590eae 0x252c1bd832d05da 0xc2c34b86931222 0x235444c88650542))) (q (q (w 0x309639882ba9627 0x252c42ac2e310a9 0x2534589894f11aa 0x12bc0934c27830e) (w 0x2f7a093c2ed06f6 0x24bc415889910ca 0x309c3508911024e 0x253446a8b13129e)) (q (w 0x14442644127830e 0x2c4e60f8418830f 0x13325efc4fd0991 0x119c1f94c1f9826) (w 0x1a42614c3d3184f 0x2a7c4d84af395e6 0x19d254fca130b92 0x19da615c3390ba2))))) (q (q (q (q (w 0x9c45794c2d8676 0x49c4754af38bf2 0x30c634e8962985f 0x2e7e48c832d173d) (w 0x24625d2c32d1749 0xbb448c4c339082 0x1cbc3ab8b9e986b 0x30c45cfcbcd1866)) (q (w 0x2fac4a04bcd985e 0x20e445284a5126a 0x30ce0b483b89863 0x30de1f385cb1761) (w 0xcd6150833517f9 0x1d725fec0590f01 0x1b240214c398a9e 0x17cc3484c3b8db2))) (q (q (w 0xcc01784d4987b 0x310628d8688987f 0x310e04280890a85 0x2e2c5ab8367161d) (w 0x256c2a48aba988b 0x1a2c15e89790e5a 0x23144eb82f1015e 0x14fc29d8171092e)) (q (w 0x674454883d14ae 0x152458b895a94af 0x2bc15e872d1576 0x295c27288c505e2) (w 0x2fac49b819d094a 0x22a441e89430a16 0x2f341508c2f12c6 0x146c2644a57973e)))) (q (q (q (w 0x209428d84ce988f 0x1502624c0250052 0x21404488970a16 0x312e1f28a84912f) (w 0xe14626c5f90d21 0x20403f861e870b 0x1b943e8861a989f 0x256c2f985490b76)) (q (w 0x12945b784871716 0x250c2858beb126e 0x1b925f5c8a9107a 0x30dc3598c519336) (w 0x2ee415e89890156 0x314e0ce82a10666 0x30ba62ac4870a85 0x257c4b182a117d6))) (q (q (w 0x2e9252bca57179a 0x295c5cf47218e42 0x2e7e05184bc94af 0x2e965c585211889) (w 0x12f252bca5711b9 0x67457749cf939e 0xf5423f840c95df 0xf1406985a2881b)) (q (w 0xaf453d833307c2 0x1cc437384bd01d6 0xbc415087870de6 0xf1601f84a5015e) (w 0x17ec61887670d21 0xe0c2a4865512a6 0x22945d289590542 0x20a22d1c6a31072))))))) (q (q (q (q (q (q (w 0x29ee34488298a16 0x2ab449f4bcd974a 0x1acc55d4bcd979a 0x2fae4b784d301ae) (w 0x25f45e98c1705ae 0x1e14399872d0e36 0x17cc0ce8bcd0656 0xe0c150838512ee)) (q (w 0x2e4e5c98bcc97a7 0xb5c26986e70a92 0x2f4c3fd87310e7a 0x310c15083831566) (w 0x2f52559c2e30d46 0x24945e6c4a5015e 0x2f344104bd39266 0x2f365e98ba5104a))) (q (q (w 0x2f34460880d1749 0x2e4e5c987350d86 0x1e9418687bd135d 0x1a440ce8aef0f0a) (w 0x2af4577430d8be6 0x2bba186c30d0ff6 0x2e4c18687331336 0x139c351889705c6)) (q (w 0x168c55984e309b2 0x3bc37a8bb2861b 0x30740b0848907c2 0x168e05782f11772) (w 0x29dc077813102c1 0x168c39a86c30dee 0xe144b786d30e0e 0x24ac1e280af0ff6)))) (q (q (q (w 0x136427188c71272 0x20fc455887909ce 0xf1628384c881df 0x25bc0b88c5515e5) (w 0x12940578c53118e 0xaf405183c51272 0x20fc45588790542 0xe145f545a3833a)) (q (w 0x1cb44be89c705ae 0xa841c182e30b46 0x3bc41f88ab10f2 0x3be4a286a30722) (w 0x25822d1c03f17c9 0xdba077c30d01de 0x1a240a1830d847e 0x1bd6285853f0d0a))) (q (q (w 0x1c1e34a830b1282 0x230c49a81251845 0xcb438384e709b2 0x21c441b88a3122e) (w 0xbb439041258542 0x2254383c37b065a 0x1c86150890f10c2 0x49434a830b0dea)) (q (w 0x2bce23d84a09567 0x4f40a184f70a82 0x1a24586823f06de 0x1c845c9c50b0d0a) (w 0x1a540928ab309c6 0x1c1c48d41258616 0x49443c88ab12c2 0x295c1508c2f01de))))) (q (q (q (q (w 0x49625288d081df 0x14fa383c2ef14d5 0x234c457850b02e2 0x29ae34a80d50e43) (w 0x29ac16b82e50e41 0xe0c34887fb0e7a 0xa845d288d90be6 0x1c8634a88111106)) (q (w 0xc2c39086f511a5 0x1b0c3af46f58d2a 0xf942a484bd0e43 0x142c5c98b8b11b2) (w 0x233c05784a511a6 0x136427188af11a2 0x236c34a86f509ce 0x3bc46f88831022))) (q (q (w 0xa84617830b14ae 0x1bd63a587f281df 0x202a441c17f03b9 0x6c40289c117da) (w 0x20dc3ce401b803a 0x1e761718bef1146 0xc44348825112dd 0x21243968745138e)) (q (w 0x13fc28089c31312 0xcdc15089a50cea 0x1ad43928552900b 0x2ac12886dd00d6) (w 0xccc18886910326 0x1d144e389bb0576 0x20143f787e90e62 0x1e7417183370542)))) (q (q (q (w 0xe0c451883710e2 0x154e3c984d48327 0x173c3cec12b0a05 0x269433a8c2b0626) (w 0xcdc15089f10e8e 0x270e4ef87e8900b 0x64e07788550325 0x21560be821d0401)) (q (w 0x1fe434885f51711 0x203c44088dd100a 0xafc19a8bf8900b 0x1ac380872510aa) (w 0x1d1418883130da6 0x10143f787e90e62 0x1fac1c286910be6 0x220419b82a1100a))) (q (q (w 0x64c46d83831096 0x1a6434440ef81de 0x201614986468fd7 0x133a407c49b0a89) (w 0x422425c0250052 0x3c01b49df82e2 0x153c4c34a57801a 0x29415282ba930f)) (q (w 0x12ac1fe84d494d7 0xb5c12982d887fb 0x284c3d8861c9567 0x17d42e482530492) (w 0x9ec4b981a08f63 0x262436a87290e1e 0x5ec2308247026e 0x19d4627861d0452)))))) (q (q (q (q (q (w 0x28845098a9f0ce6 0x27c43e889b10aba 0x1fe43fe8abd158e 0x17d42a385c90ff6) (w 0x2a7e22d848a8e53 0x1fc4339845d0915 0x1df454f855d1336 0x1724627861b0db2)) (q (w 0xcc34887b10a8e 0x2a7e2fa87290802 0x1b9a5c4c0331315 0x2b1c50984d105a6) (w 0x1a442a38a9f0f9e 0xd2a169c5f50e52 0x1d4413d8a470706 0x8a436a83930e56))) (q (q (w 0x19d4627861d026e 0x1e9c4f887cf1362 0x1ecc563802108c2 0xb4c2b687ab0d8e) (w 0x17d439486910f62 0x1d72169c5c90a8e 0x2f72363c54d0546 0x65c4bf4729868e)) (q (w 0x153415186e68ea3 0x3400587e28f63 0x31442ae497f9136 0x2e4e60984f4953f) (w 0x2f4e1e28bcd8a0e 0x157c5eac64f0571 0x1f325eecabd0e62 0x15745f2cab70f4e)))) (q (q (q (w 0x25ca5f5c5490be6 0x2bf61bf829f15fa 0xc94193826116a5 0x2fbe0a6853c97db) (w 0x6ec3d289b91421 0xca2508c547148e 0xdd260bc3250462 0x30c619283290462)) (q (w 0xb5c4cac9950e75 0x31163ae873a9887 0x31463f78abd0ab9 0x104a629c49d0a89) (w 0x127421c4c5587a2 0x31663c584bc98af 0x1a1262dc4a5015e 0xd7c588806708ea))) (q (q (w 0xdb44da4c5d86ba 0x26d6343868506d6 0x317e1b5836d00cd 0x10ea630c40312e1) (w 0xe5416d4c638b1a 0x1be43a181e101da 0x29fc3ca87990e36 0x6ec06a8401007e)) (q (w 0x135457a8570872b 0x18c03085ea8f2b 0x319606282c895eb 0x1fa2555c19f1555) (w 0xf7c4c04c679576 0x2fcc4104c6987ce 0x163c2c687d70f8e 0x2400380050b02))))) (q (q (q (q (w 0x31ae0ce87c697e7 0x16262c482d30fad 0x31b63af876114fd 0x9e441a4c6f8802) (w 0x16262c480ee98e3 0xaea639c7ef0ce9 0x199429e485190a2 0x15344c04c758a82)) (q (w 0x224c5d84c778a96 0xaf432689ce9127 0x273e0ce83e51366 0x31e62a5854d0d59) (w 0x16e4136848715d9 0x15740f084210ade 0x1e9c38d876d0f6e 0x6ec5c1873b0e7e))) (q (q (w 0x1c240d04aed8a8e 0xa540fc47099756 0xaf263dc023004e 0xdfc16a4c7d896e) (w 0x320628884cc98ff 0x1a22641c2110b65 0x13945794c858d3a 0x2bce0b8853f0a82)) (q (w 0x321e0e3828904d5 0x322609b81331561 0xe6c098812d1561 0x117455a4c8b9912) (w 0x4bc1cc4c8d88b6 0x153c567412f873a 0xd3c1914acf8be2 0x324617b82ca991f)))) (q (q (q (w 0x9401383650599 0x940138c909927 0x325608d84f49923 0xd2e35c874f0695) (w 0x10fa3a7c74305b1 0x32443f043c18782 0x32460048007000a 0x203441e84e713bd)) (q (w 0x9401182df05ca 0x9401189de992f 0x142c4801693bf 0x16261588009000e) (w 0x2fcc64cc4cb0fd9 0x1c002866d0b12 0xcdc01480250012 0x1cec39788488b13))) (q (q (w 0x325c15380d505ae 0x2400380050f8e 0x1418083030fb2 0xa9c2c48009000e) (w 0x16263518c970706 0x1f6406a80af1885 0x162426c84e7104a 0xa9c0048007000a)) (q (w 0x1f8464b83370706 0x16260048007000a 0x20525f9c4ff0ce5 0x206441685891922) (w 0x1fb426c8c488b13 0x32460048007000a 0xc0c4ef4c9b894a 0x32762a3883093bf))))))))) (q (q (q (q (q (q (q (q (w 0x1cb415d832b14f5 0x1f640578c9d1576 0x324464b869713be 0x140048c930fb6) (w 0xcac4ca4a7b800e 0x3540578aad05ae 0x29ec27387d90f42 0xa9c64b8c911936)) (q (w 0x1f6c34b88190706 0x1c00280091926 0x242c487e5105a 0x31222c4c005000e) (w 0x2400387ed09b6 0x16243f04819800a 0x16260048007000a 0x67415e8bdb0e59))) (q (q (w 0x151c05782e5053e 0xc042c78c7a94f7 0xb4c41c8a7b1022 0x20f45bb87db1062) (w 0x1400480270b12 0x163433647db800e 0x139c4ef48398d42 0x20f43ed880d105a)) (q (w 0x3ac54782d88fb7 0x9426c84ca93bf 0x1f6c3f6882d0052 0x1c0028009107a) (w 0x20b455687a08fb7 0x1f6c3f283550d2e 0x1c0028589107a 0x1a5434445898012)))) (q (q (q (w 0x1419583410fca 0x2a2a3edc009000e 0x2bc15d872d12fa 0xa401284cf104a) (w 0xd0406a829f05c2 0x29da267c589103a 0x32643c5c0af0f16 0xa401284cf09fa)) (q (w 0x1f941a0829f05c2 0x207400280070012 0x1bdc54040298b12 0xaec396873513d6) (w 0x133e05784a518b6 0x136427188251042 0x143f283410052 0x20741708009000e))) (q (q (w 0xa606a829f0b12 0x162440e88290fb5 0x56c29f47db8052 0x1f7437b84e301d2) (w 0xaec26784fd0e6a 0x324405787db0f16 0x1406a80290d2a 0x20741708009000e)) (q (w 0x1f84416829f0b12 0xa60048007000a 0x37a267c3df0d69 0x414084814f829e) (w 0x8e0128023000a 0x28a415c830518d5 0x240038005107a 0x20741a0829f05c2))))) (q (q (q (q (w 0x8c42584fd0b12 0x20643f28029101a 0x1c00284af09b6 0x1cd6014880d0012) (w 0x1e2e170837914f1 0x1f823edc33f176d 0x20660048007000a 0x20c2414c3410731)) (q (w 0x2e1439d48318376 0x1f5c0dd82d51097 0x129414f82e10caa 0xc143e38735104a) (w 0x203440c84e70046 0x2400380050052 0x8e2c4881d06fe 0xae416a81d31051))) (q (q (w 0xa6398873d0d8a 0xa7c17087fb0ffe 0xe320e9c34106fe 0x1c440e0473584d2) (w 0x206610e8980901b 0xae4412c2230731 0xcf45d14a29867a 0x29ee58187ec94f3)) (q (w 0x1f1a011c0231059 0x9c16582fb1062 0x940048007000a 0x20f4418c023102a) (w 0x2f6425c4a8185aa 0x27142ae819508c6 0x644b7898907ce 0x151c53d88071006)))) (q (q (q (w 0x9d40ae86550fae 0x1f641cd839904de 0xbec17e832b0f8e 0x1d6441e82cb059a) (w 0x1cec39e87a71396 0x1c00280271502 0x162440e80250012 0x21aa3e3c023102a)) (q (w 0x21ae011881505be 0xdfc40e47c78f8e 0x13f429d4a7b8b12 0x1f1e53d87c69503) (w 0x94013835b0599 0x14fc64a817294f7 0xa9c3d1858900be 0x1a7c0048005000e))) (q (q (w 0x13f43d0883d05fa 0x1400380090f8e 0x205401280270596 0xffc410405f8046) (w 0x1f5c358849d0ae2 0x1954418896f0a86 0x20f4125815b0d3e 0x1b14348839b0732)) (q (w 0x1fa43f98ac7138e 0x6402f86770fde 0x193c43588071006 0x29ec3f282a90556) (w 0x243e382a70f46 0x20741bf8005000e 0x9c166832b0b12 0x660118815004a)))))) (q (q (q (q (q (w 0x20f413c82fb1021 0x20543f986c50732 0x20741bf886b0046 0x6400b8a370b12) (w 0x9c16582cd0656 0x1e8c53d87e5004a 0x8c40a87c7054e 0x20b400280070012)) (q (w 0x17e0ad85408033 0x2ecc07684fd090e 0x272c3b686f7156a 0xfc39d873f0e82) (w 0x9c33182ca82b7 0x640118815004a 0x8e04689808033 0x9615584a90eb9))) (q (q (w 0x1c00280190fc1 0x91c1cc40058012 0x6040bd82b8800f 0x1e12980068013) (w 0x19d400cc9f10ead 0x129426a40278732 0x112c30285b08303 0x1e8e36480408b13)) (q (w 0x1a423e3c4950c81 0x193c4d948038bf6 0x5a403c19d139e 0x10042d1401785a6) (w 0xcf40cf82c08b47 0xf944ea88069023 0x189e3138540900f 0x20562ea83430ce9)))) (q (q (q (w 0x320a40ec48d1765 0x287c4dd48218c1e 0x20c62c7866c905b 0x201a41ec4e31071) (w 0x273e252886b815e 0x287e0cb82a30579 0x66c0cac1951301 0x28de34e8ba49303)) (q (w 0x15ba02fc05f01d1 0x652074c1b9179e 0x15fa0cac9b10fee 0x5cc2a047f78c06) (w 0xf9c1ef875094f7 0x28de0028a368ea3 0x1a24545c1490591 0x1a2434a87e29607))) (q (q (w 0x6b41668b858292 0xb225d1c36d05f6 0xdb42ef8ba3170a 0x2e16002879b12f2) (w 0xb2416682fb0359 0x1f825d2c1491747 0x2c0c5044b85970a 0x1a6c1b28687000a)) (q (w 0x4fc0904b038f36 0x5240d682cc9767 0x1a6c1b286871412 0x1458182f30f36) (w 0x2c0e34d83650d12 0x2c0c5dbc5e30d0d 0x1a22581c3650d36 0xbdc3f04bcf828a))))) (q (q (q (q (w 0x2f3e1b28bce97b3 0xd945e78bd90779 0x17a411e82c6979f 0x2c0c343847717b7) (w 0x2f643cd8bcf16ae 0xd94344800506ca 0x2f3e23b85e88f37 0x28b43438b850472)) (q (w 0x1e6e3cd8b0306ca 0x852581c22f0599 0x1a5c3f04bd9845e 0x119c227479b8f36) (w 0x312623a83f2889f 0x25e24c8c0051321 0x144c74979800a 0x19e0028066931f))) (q (q (w 0x264a4d5c0051355 0x145284993800a 0x275e00289d694a3 0x28224f9c00513e5) (w 0x1452a4a09800a 0x297e0028a5e94ab 0x2d62585c0051615 0x1458e4b59800a)) (q (w 0x2c3e0028b0e963b 0xea588c0051621 0x1401c403b800a 0x1c600280708073) (w 0x1b201bc005006d 0x1454e406d800a 0x1be002806e953b 0x2b6a5bfc00516fd)))) (q (q (q (w 0x145c54adb800a 0x2ed60028bb49717 0x2c5a521c0051485 0x1458a4b17800a) (w 0x2e560028b94962b 0x295a5abc00516ad 0x1462f4a57800a 0x31760028c5c98bf)) (q (w 0x262a002c0051369 0x35445f427784ee 0x26d616a82d70376 0xb52635c1470191) (w 0x1f6263dc29f05c2 0x21fc006800f0016 0x2fc06381208fb3 0x9415486b490ff))) (q (q (w 0x8400f85649923 0x127435285449927 0x1a44125896e992f 0x2a6e2e98a9a9933) (w 0x326e24e84d70a75 0x2af43988bd50ac1 0x25e41b6868897ab 0x1a141af8a08993b)) (q (w 0xd743434c9f8d12 0x14845878a091943 0x52c0334ca3993e 0x8c40334ca588ee) (w 0x329e19283290296 0x19dc2e7833b0d99 0x9246264ca98ce6 0x8f44c68b1c8493))))))) (q (q (q (q (q (q (w 0x8fc033498d8b56 0xd5c1ac8066989b 0x3132656c2c71957 0x313616582c7028e) (w 0xc42657c2130b69 0xde415388351822 0xfc400980ca906b 0x2e8448143f18292)) (q (w 0x309e4b58c269823 0xc8a658c5bb0b49 0xda44bc4cb386b6 0x32de14a8642996b) (w 0x32e621c8c550875 0x37a65dc0c50991 0x32f608481070136 0x32fe3ae873b1331))) (q (q (w 0x13e2660c2a717e9 0x641cd4cc3823a 0x331e2e48a66998b 0xc9a664c5c10abd) (w 0xbc462d4ccb823a 0x333e22684f2999b 0x22a2668c37f1331 0xe6244bc8970d2a)) (q (w 0xcc433a43438686 0x19d4112861c99a7 0xe1c34845d18ba2 0x334266bc5f919ab) (w 0x2bc1a0829f132a 0x16c2a04cd985d2 0x9da02dc089010a 0xf8425c408584e6)))) (q (q (q (w 0x140433b408989fe 0xaea66dc34507c3 0x337e1a08cdd853e 0x1a7c45282d3155d) (w 0x225c456805b1152 0x175c342405b9136 0x1ed60dd87b4912f 0x2db455b489b8a8e)) (q (w 0x26f42b748a58be6 0x22a61bf85470376 0xb1a456c5cd0d99 0x2a342af832b0322) (w 0x10e2557c5c10a92 0xfda5b6cc6318aa 0x2b7c3484ce187a2 0x2d3e5a784b895bf))) (q (q (w 0x1f4a671c0130191 0x279c16c47d3853e 0x339617a8c6493cf 0x17fc34882531645) (w 0x15340bd855e99cf 0x1cb44be8b8299d3 0x33b614f82d899d7 0x2d82508c5c91421)) (q (w 0x33be17c84df018a 0x2d3e4e587a7169d 0x10ca678c2130b65 0xd6c3464a0d941a) (w 0x33d60c581ac99e7 0xcc4669801918e1 0x33de2528b008033 0x1eea67cc6a11739))))) (q (q (q (q (w 0xdfc63d4cfb8e9e 0x33fe19b867499fb 0x340606282f90595 0xaea638c33118e1) (w 0x322681c0af05ca 0xb8456c4d058022 0x341e1c18b8295b3 0x1e32684c3550d11)) (q (w 0x345da478d8df2 0x283e02d8a0e976b 0x34005800f0fcd 0x3c3eb47e780b6) (w 0x342e02d800d0016 0x2f5a5ecc18b17b1 0x2044b74bd784be 0x2a8e2a78aa29a1b))) (q (q (w 0x29e2001c3c70005 0x15246584a7985da 0x2ea64178ba89963 0x3ba57ec2e115f9) (w 0xcc63040ef8562 0xe5617383949a1f 0x26023a8c01f0ea1 0x151c5344981803e)) (q (w 0x32463278c9094d3 0x149e29380630a51 0x14a630880770c25 0x184602d813b00cd) (w 0x21ea2e2c5c51555 0xba466846138b3e 0x49e158812690f7 0x64a555c5bb17d5)))) (q (q (q (w 0x16c5da419383a2 0x7da5f5c267176b 0x1140fc4cd1808a 0x10e423683f69a23) (w 0x34562098d13886e 0x34007800b0fc9 0x26544cc4d1780b6 0x12ec27e805e932b)) (q (w 0x1cec3a089cb0dee 0x35405782e51332 0xdd202fc29f094a 0x11cc2964741828e) (w 0x298427d84f3027e 0x11ec23284a29a33 0x3476237852c9a37 0x260e25381971305))) (q (q (w 0x295a68fc5470ab9 0x239252bc05b0016 0x23c447388ed14e6 0x3486030852c94e7) (w 0x2402691c19d1195 0x284648288cb1422 0x1142692cc670ce5 0xa9c4704d2788d2)) (q (w 0x298e2528a629a53 0xf94695c4010f55 0x10e41e88a529a5b 0xc0c180804718c6) (w 0x127427188390a76 0x21da697c05b0b1a 0x17ec45448778a92 0x19c4c6806e9a63)))))) (q (q (q (q (q (w 0x11342238115023a 0x17ec3d54d3380b6 0x34de21e89ac9a6b 0x7d269cc3e50f55) (w 0x29346694d3b838a 0x7ec2d34d3d95e2 0x350616988ec9a7f 0x190c6a1c22d052d)) (q (w 0x351e16988f09a8b 0x1b26a4c4a10a75 0xa9c16e4d4b81b2 0x11ec4434d4d8706) (w 0x353e1828b60910f 0x7b602d81ed008d 0x121c3204b6d96da 0x55c0504d518b72))) (q (q (w 0x35562c8864a9aa7 0x13d26abc6a5196d 0x16446684d5982aa 0x356e2fd88ee99a3) (w 0x262a6aec115064d 0x157c54d81370452 0x2a342e08a6f0bfa 0x44427a4d5f8a92)) (q (w 0x111c033850d1ac3 0x1a844184d6380b6 0x1a5c58b48318602 0x32743424b1780b6) (w 0x317c5ab4c9d80b6 0x359602d85150a2e 0x8526b3c2610429 0x35a62da85b104c6)))) (q (q (q (w 0x16c28c851d00cd 0x133426b83f29ad7 0x2c4c26a4d6d8992 0x4cc36c834c9627) (w 0xae415e82250726 0x1cdc16a80e903ba 0x1ebc4dc897d0e3a 0x151c0ce85610f4a)) (q (w 0x3012074c2e30376 0x189a099c05b001e 0x1114279434d8c4a 0xe4e02d80671326) (w 0x189602d89790b65 0x189e06082f50591 0x301611f823d059d 0x1282655c05b1955))) (q (q (w 0x35be29f854308de 0x245a6b8c1bb128d 0xa8c53c4d7386fe 0x300a53cc6b11312) (w 0xb32601c05b001e 0x317c3438d75847a 0xbbc5354d7780b6 0x35ee11d81b09af3)) (q (w 0x19a664c5491991 0x35f602d85130a1e 0xc9c19181551765 0x264602d89909767) (w 0x263a4bcc05b12f1 0x16c033498f80b6 0x12602d804880cf 0x26aa023c05b008d))))) (q (q (q (q (w 0x16c4c949ab80b6 0x294602d8a509327 0x27ca4ebc05b13ad 0x16c50449f380b6) (w 0x295602d8a549413 0x1ea252fc05b14bd 0x16c5ac47a980b6 0x2c7602d8b1c96b3)) (q (w 0x2c42587c05b161d 0x16c0074b1180b6 0x2e02d800a801f 0x2a72006c05b0019) (w 0x16c5bf4a9d80b6 0x2b6e02d8ada96ff 0x290a5c5c05b1715 0x16c3c44a4380b6))) (q (q (w 0x2c5602d8b148f13 0x2d5a5cac05b1729 0x16c62f4b5780b6 0x317602d8c5c98bf) (w 0x28da002c05b0009 0x16c64f4a3780b6 0x328e02d8ca2993f 0x3132656c05b1959)) (q (w 0x16c6534c4d80b6 0x329602d8ca4994f 0x32d24c6c05b1319 0x181c005405b80b6) (w 0x81c1914cb58c0a 0xaa40da8c7e9aff 0x8a441241b585ce 0x3606200891e904b)))) (q (q (q (w 0x19a651c6991945 0x19a6c1c35f06ba 0x4826c2c35306a2 0x14fa6c3c32702aa) (w 0x83c00646398c72 0x1b9c18785a69b13 0xc3e3fd87f90f7e 0x27d6420854713e9)) (q (w 0x1a142f0c5e118bd 0x6941634d8b8d12 0x28b411e8bce9b1b 0x2f3e1b282c70d0e) (w 0x2409a84630045 0x29b44b98a290576 0x27c436282d505ae 0x1fe43ff87310e7a))) (q (q (w 0xb8414f86910ff6 0x148c62f40238682 0x1784514c6870d0a 0xd745aa4d8f94be) (w 0x32640988c0e9b23 0xe6c4b98a6d044e 0x1d643f787fb1052 0x154401141318682)) (q (w 0x19a011c37f0ad2 0x13d42798115088e 0xd8c1b08066844f 0x18ec31882408ad3) (w 0x303e06082c88c77 0x19a64cc5fd0db1 0xed41db828f028a 0x4fc1924d938602)))))))) (q (q (q (q (q (q (q (w 0x365623b823900ce 0x19c6cbc2330645 0x1a5c6ca83b9028a 0xa2c3224d9588ee) (w 0x136c6b584c89b33 0x367611a82989b37 0x7dc0fa82350535 0x367e0a480ca8537)) (q (w 0x27dc18984fd1789 0x36860a18172978b 0xc8a6d1c2791641 0x11346b44d3f9a7e) (w 0x1c3638686d09b4b 0x19243208239052d 0x1a142f087ea9b4f 0x1fae12d86468bc3))) (q (q (w 0xe6a6d4c4a10a89 0xa240f74dab8682 0x36be37a83129b5b 0x2f926d8c33719fe) (w 0x10d26d9caef0b76 0x6a41674db594c2 0x27b624e89ec9b6f 0x303a69dc1a51a75)) (q (w 0x309a607c0670ad2 0x2eda613ca9d16b2 0x260c25c4bb786d6 0x13064d98bf70982) (w 0x260e14a858503ed 0x2fde23684730a89 0x77a407c6a5101d 0xdca6dcc19d05da)))) (q (q (q (w 0x1d7a6ddc06300ca 0x10042528419137e 0x54c04f80de9b7b 0x36fe132838c813f) (w 0x2d646aeccab1ab9 0x2a726e0c5b30bb2 0x16c254ec067088e 0x6fc16a4dc388ee)) (q (w 0x4540a383269b8b 0x372622e85029b8f 0x68c12081e7031d 0x372e6c1868c83cf) (w 0xb1c16682f90195 0x373e53084f29b9b 0x1e944e38c3d12b5 0x15ec0c781910aca))) (q (q (w 0x258c437895f06ee 0x15ec0f385968af7 0x19c225868d07b2 0xc742798443022a) (w 0x12120f3c4f50642 0x63a2bdccaf0a52 0x161c2bd4dd1839a 0x29841fa846d0846)) (q (w 0x108e0f3801507ee 0x15ee4a98401124d 0xe9c5bb8cbd0191 0x1d4120829d0742) (w 0xb4c4a343a180ee 0x3a26e9c94b129e 0x255c46f88f5053e 0x374a074c8791156))))) (q (q (q (q (w 0x32432c838d15e6 0x164c26483a1034e 0xfcc03384290856 0x5400884f30886) (w 0x454190807700ea 0x195427a831d0d1a 0x34d20f3c1e70846 0x21bc4a989590af6)) (q (w 0x108e17d82c68743 0x256a215c2fb1b19 0x160c32b4af38c26 0x2fee5fd895a9a6b) (w 0x258c4018a2b0c25 0xddc6eac95b12aa 0xfcc2c183d90d1a 0x5427984430896))) (q (q (w 0x375e0f384f5063a 0x184c477819d11b1 0x2af46ecc9c90ac2 0xfcc23384f29bb7) (w 0x79c00a8dd70b1a 0x18c08f84f883cf 0x2984008801507ee 0x23ea6ebc1e700ea)) (q (w 0x35c446a4ddd894a 0x377e25289349ae3 0x23b44778b7b11c9 0x28d61508a349bc3) (w 0x13d26f1c4290991 0x441f98063023e 0x379603a81e7002a 0x47a6f3cc2f1211)))) (q (q (q (w 0xb4c4824de98276 0x30bc6f6c9011bd7 0x37a42644def9bce 0x10a403a801109ea) (w 0x79e0f38dd71bca 0x23ca6ebc6a50c8d 0x9842d94de58326 0x17d44a34df184d2)) (q (w 0x22a26f9c6911296 0x24d449888d10be6 0x244a6fac933121a 0x235c4a989511556) (w 0x37e65648ba09bef 0x23744ad8aab1231 0x16ec4b04aab92be 0x63a6fdc86f12ba))) (q (q (w 0x37fe1328dfd841a 0x13ca700c1a70481 0x37c40f38e03911e 0x79e0f38d59001a) (w 0x3816031806506e1 0x381e213846d07f1 0x19d2704c2d312bd 0x2a0c4b04e0b90de)) (q (w 0x12945674a8392ba 0x1d2c3294e0d854e 0x37a604e8de89c1f 0x29f2708cc2f11f5) (w 0xb8448c4e138e7a 0x261e0dd89869c2b 0x127a70bc00b1805 0xb2270cc42708da)))))) (q (q (q (q (q (w 0x17ec4ab4e1b85f2 0x30bc4834e1d92ba 0x380e03b8e029c3f 0x23b2710cc2909e5) (w 0x348c4704d5b9ab6 0x3564701838e9a47 0x223c1e980709c07 0x388e27a811d09e6)) (q (w 0x244a701c1e71c06 0x200a712c9151006 0x2b023b3c54f0ece 0x2dec48b4ac18542) (w 0x2a8a713c90b1226 0x38a640184011592 0x38ae4ad892912aa 0x241c47982a10625))) (q (q (w 0x38be3908ab49c5b 0x23d2718c5690599 0x38ce48488df0326 0x37964838de511b9) (w 0x30464808c111195 0x239c4648e0d11d9 0x383647888e111de 0x24044658acf1209)) (q (w 0xa7c07789031bba 0x2e8446f4e0d9c1a 0x200a71ac95d12ae 0x38244aa4e379592) (w 0x37c47014e0992c6 0x30a46f48de29c73 0xe3a71dc4f309ea 0x2a71cce391ab2)))) (q (q (q (w 0x161c30a4e3d96e6 0x1c46018e3f8b1a 0x82c61485b300de 0x333c4ce822709e6) (w 0x356471c8e0303ce 0x245c0e988f083cf 0x32ac16641d391b6 0x38e62bb86149c07)) (q (w 0x390609f8155023d 0x1e9c4f886731505 0x299e4e48a669507 0x390427d4e439bf6) (w 0x29845298e458026 0x253a724c1e71c8f 0x2ad449b4e439c86 0xe3a725c7ad0d86))) (q (q (w 0x331c4af4e4d80ee 0x223c27d4e4f92c6 0x2a0a728c07502aa 0x21146f74a839bf6) (w 0x161c33084fb023e 0xfcc4a6858d0b26 0x1cc23985130a22 0x39242838077111e)) (q (w 0x1a844024e4983ce 0x3956533894e9ca7 0x1dc4478e451c91 0x39141f94e4983ce) (w 0xe3a722c4731852 0xb22724ce491ca2 0x9a43f54e578ad2 0x39666f8838e8fd7))))) (q (q (q (q (w 0x396e0aa80a100d9 0x397619b833111c5 0x34d272dc1571cb5 0x38e45de4e5f8b1a) (w 0x396403a80731cb6 0x130c1f58e5f1afa 0x39240f38e451c8e 0x2b3e1538ace9c73)) (q (w 0x150a722c18f00dd 0x23c21d2c3a3074a 0x1d47264de19bc2 0x5240a582cc9c8f) (w 0x393633b89629c93 0xa8439049c39386 0x23cc2528ab50a9e 0x24dc483895b12aa))) (q (q (w 0x396628680668e43 0x185272dc0710c29 0x16cc2da8e5f8896 0x79a730cdf10416) (w 0x34d41f94e6394a6 0x38643f54d3588e6 0x141c4a64e6580ee 0x398e0f38e631ccf)) (q (w 0xfca727cbd11c9d 0x12140074e698b22 0x9043f5862d1cd7 0x26146ea4e6d8c76) (w 0xddc1ec84fb0642 0x160c71c8e6307a6 0x39be0f3847307f2 0x23744aa8d311231)))) (q (q (q (w 0x16442c18a5112b6 0x39bc0f3847307f2 0x79c737899316c6 0x399c73183d31c72) (w 0x392c2ae4e6f83ce 0x29bc4ac4e719bf6 0x1fc43e6861d12c2 0x39ce2ae899b0f4e)) (q (w 0x392c4ad8a8512bd 0x39bc27e83d9150b 0xc8427d4e7583ce 0x393a73bc3d30b6a) (w 0xf647378e750a22 0x398c73b81e709fa 0x18f47364e639c72 0x13ec190831d0482))) (q (q (w 0x98412d82408643 0x39be2c683f29cdb 0xb2273aca6701d1 0x37ec73a8cab0cc2) (w 0x130c28885930b0e 0x13f41ec83f707e6 0x398c7378e390616 0x398273ac1e708e6)) (q (w 0xfdc1f98d7d0b0e 0x11cc7318e6f1c72 0x13ea73ace7503ce 0x1a1a73cc067022a) (w 0x38d273dc35d0cb2 0x27245338a830f66 0x39e427e8e7b1bf6 0xfe42c685930b0e))))))) (q (q (q (q (q (q (w 0x398c0f3847307b2 0x38e473a8e7707a6 0x399632c8e6494cf 0x39441e983d10641) (w 0x35f471c8e751cee 0xb22190c1e714ce 0xc840d78e7985ee 0x163c732838d06a2)) (q (w 0x141c73b8e51002a 0x79c5338d7d0986 0xc8671c8e631cea 0xc846fd86551ca9) (w 0xf6453385070a22 0x39dc73181e709fa 0x25620f3ce391cea 0x2542190c9530bf6))) (q (q (w 0xc8619085f50be6 0x299e33b8a6f1611 0x13cc71d8075111d 0x38e62838a529613) (w 0x23d2728c51114a5 0xe0c6ea4e55833a 0xdec6ea4e63920e 0x2bc26eac9071232)) (q (w 0x11cc2794e658bf6 0x39de61483f31ceb 0x39f62798b0914c1 0x25da43bc8771205) (w 0x24244ab895d0bf6 0x10a4213853a9cff 0x21140a781049d03 0xf6473141098212)))) (q (q (q (w 0x21da0a7ce770b06 0xe0c48448458706 0x53c7288e7c90ef 0x34a614f8d28829f) (w 0x274731cbbd00d9 0x39f627a8e3b0c22 0x30a42cd86030b61 0x85405e806e9d07)) (q (w 0x81470b4e8580ce 0x3a162d98d891d0a 0x3a143038cb51805 0x1324279844b07de) (w 0x53c74184291b9e 0x2c8c5648af09d0b 0x6cc48389551232 0x1b470f81a7031e))) (q (q (w 0x13d47408611013a 0x17bc2d7862907de 0x13242798e851cfa 0x160c2148dcf07de) (w 0x16c2740c14f1d06 0x398c0334e8794c2 0x39da731c1110232 0x3a067408e898b22)) (q (w 0x1f82745c85b0c8d 0x181c65a8605001a 0x3a2a746c6a71d16 0x8242da46a78d4e) (w 0x1b408c84fa9d17 0x69c6e84e8f9d16 0x210c06c83089d23 0x387c748806d0142))))) (q (q (q (q (w 0x1a9c74784f10b5e 0x109c2c18e8d00e6 0x35f471c83f31cd2 0x3a042398a530986) (w 0x36242d946a7829e 0x3a3619b83169d03 0x13d2742ce891d09 0x3a1427984471cc6)) (q (w 0x38040364e8f829e 0x31c05f856900ce 0x3a460b48c969c03 0x3a4470f8e010991) (w 0x10a4747862d0b5e 0x111c5308c291cd2 0x1a9c0a78e8509e6 0xdfc47b46a79a6a))) (q (q (w 0xdbc11886249a6b 0xfbc0c38c5f028e 0x294434686291d0e 0x10a43538e51112e) (w 0x53e744814f1d06 0xb32353ca531b9d 0x13f47274e018462 0x53c1ec86a71612)) (q (w 0x24d416989309613 0x393e2528a9e9c3f 0x245a734ce1511e5 0x244c48d8e8385a6) (w 0x3a1e0d482c69d0b 0xfbc26485771cf9 0x16742cb84290d4e 0x2c0a744cb09029e)))) (q (q (q (w 0x37942bb85b30462 0x3a242618d7d0b2e 0x2c0e584814f0d4e 0x1b2584c58b1ced) (w 0x8142d94e898232 0x39f403986149d1f 0x13cc22584c91c76 0x23d44fc88c69cfb)) (q (w 0x70c0c74e939272 0x5a74ac20500de 0x2c68b8d0b001a 0x2c0c5848e08802f) (w 0x98c2da4b03829e 0x387c49c4e978b62 0x394471d86a69c3f 0xde44864e999606))) (q (q (w 0xde04d80369d37 0x1a143558bef09e9 0x1a344eb8429084e 0x13cc44784471852) (w 0x39440a78e9900ea 0xa9c3ae409b9606 0x2c0e1bc8916829f 0x25ba386c70d0341)) (q (w 0x27044094a7994f2 0x270608880669027 0xc5c189824f0401 0x23ac4fc88bc8403) (w 0x28ec4904317925e 0x391430a4bef928e 0xdca722c5b317d6 0x2f0448b4e99846e)))))) (q (q (q (q (q (w 0x36266c48e449783 0x814142c2850481 0x3a7606184c89c8b 0x534314862b0a81) (w 0x23fa731c4f51cc6 0x13da74fc91115e2 0xdec489415382a6 0x3bc4774ea19202)) (q (w 0x3bc4784ea39206 0x136c65d4ea5920a 0x3aa631e83ba9d4f 0x251c47f8e651221) (w 0x3aae56489769ccb 0x38d671a8ac91cfd 0x39744708a6d11ed 0x6ec5824e7f8cee))) (q (q (w 0x3ab62fa8af0960b 0x3abe4fb8a4d15e1 0xb3416382fd0195 0x244c42088ec9d63) (w 0x28444704eb391ae 0x3a5c5b98ae09423 0x223c03a8de895c3 0xb2a75ac4f309ea)) (q (w 0x2b344bb4eb78cc2 0x6ec2fa82eb0706 0x23c447688c91162 0xb8c5664eb981de) (w 0x21dc0dd85f512ee 0x255c4b088df11ea 0x3042566cd291212 0x1fa456389c712ee)))) (q (q (q (w 0x3ae45084c118fde 0x39f2508cd29159a 0x1a9c1f784d91c72 0xf1471c8eb50136) (w 0x388404d86a709b2 0x16347104eb99c72 0x3ae604d8e391d72 0x388275dcabd10e5)) (q (w 0x26c71c8eb90b0e 0xfbc2148e7c8b0f 0x184c4a44e7d8d4e 0x3ae671a87fb157a) (w 0x1a9c2648e7d1d69 0x8ec1644e7d8852 0x22a275bc6611d6e 0x237c48d8ebd8bea))) (q (q (w 0x35f275fc95712c2 0x39f42618ec19d6e 0x161c6f7809b0d4e 0x5a2c3c09b0b26) (w 0x1a9e037807100da 0x251a2c3c5871ced 0x3a7c73ec9490bf6 0x23fa75cceb91d87)) (q (w 0x30a473a4ec5985e 0x26c2c3858d1cde 0x23dc2f98db28b0f 0x3a8c75288cb11c2) (w 0x19542c34db3985e 0x196434245878136 0x26e04d85871ca2 0x161e2d88e970c29))))) (q (q (q (q (w 0x38ae48c837f1c55 0x13da6fecdfd0019 0x2a843094e758236 0x3a8e2f88ab69543) (w 0x2462763c5831ced 0x170448a4ec986fe 0x3b361a78ce49d97 0x2cce6558b331c05)) (q (w 0x2d32767c2130651 0x3b4648989530682 0x2dba769c37f1225 0x395446f4b6f8d4a) (w 0x7960f2826a9cab 0x3276ac207031d 0x2aaa0e4cdfd0392 0x19c103832306a2))) (q (q (w 0x4541ec859d07de 0x373c7118b0909ea 0x279a2cec09b03ce 0x279e171803f01aa) (w 0x1f822cecec70b39 0x1a32555c09b133a 0x46c1944b0986ba 0x20845558213001a)) (q (w 0x26c0f3859d16ce 0x2aae1bf89148b3b 0x13d4233811500cd 0x167432b4b6789e6) (w 0x373e0e1826a8b3b 0x37f627c831f0b69 0x30a2763c6550d4d 0x2d541134e3f9c7e)))) (q (q (q (w 0x16ca5aac09b03ce 0x38fe225806f1c7e 0x26c71f81c91b11 0x8ec2338e6f0896) (w 0x13d4113811b063e 0x26c5aa899d09e6 0x35fc5b344678b3a 0x119c04d81e71c46)) (q (w 0x39dc2c98dd096ab 0xc7c32a823b00ee 0x13d47118b67111e 0x26c2338b5509e6) (w 0x2b1c51d431f8b3a 0x1676101832288cf 0x79610181e50481 0xd44142c2030509))) (q (q (w 0x35fe1a08ac496ab 0x3626473819d11a1 0x14f271fc4a5126d 0xf4c27946398c72) (w 0x3614191431f863e 0x3b6614683b89daf 0xa166c2828500cd 0x23bc49989cf1181)) (q (w 0xed24e7c92511b2 0x35ca76dc32304ae 0xbdc76d4edd85a6 0xfa41424edb869e) (w 0xa1600a81af0b32 0xb1a713ce271229 0x32c4214edf85ee 0x3b8e26c86389dc3)))))))))) (q (q (q (q (q (q (w 0x242a772c8670d0d 0x23e44678923160a 0xee433383b29dcf 0x290e34b8a428ccf) (w 0x36ce6d986590009 0x902774c58d07f1 0x305a775c2931b0a 0x3bb66be85b509e2)) (q (w 0x82c59881af1dd5 0x82c7764eef9b0a 0x399c18f4eed9afa 0x39ae1018e6a9de3) (w 0x379c73f8a4d1d3d 0x3c0a68667059a 0x18143168231045e 0x261474b8b630bde))) (q (q (w 0x130c27e81e712d6 0x39bc28385111afa 0x13ec18f84730b1e 0x199e778858d1852) (w 0x376c3f78a6f1291 0x29361858b3301d2 0x386430b8e531d71 0x293408f807500e6)) (q (w 0x79c1ec84fb0cce 0x35f4261851309fa 0x163c61485070a22 0x11cc73780130b1a) (w 0x390a333cef1063e 0x13f40f383d91dda 0xc7c28386670a22 0x1d42c38e42949b)))) (q (q (q (w 0x4c1e984fb023e 0x13f41ec8a4d0136 0x141c33385110a26 0x6a41654667863e) (w 0x379e24a8484949b 0x38664778a6d1229 0x3ac2721c1bb11a1 0x8b41da4e6f9956)) (q (w 0x197c32c8d6e9d73 0x24641a088f29adf 0x258c7258af29ddb 0x19c5b184fd07b2) (w 0x199c5308d190a1a 0x3752579c31f08e6 0x37564e48e710d4a 0x150c6ea88670b0d))) (q (q (w 0x2bcc08f8075029a 0x10a470384fd07b2 0x298427d801307f2 0x199c1fb8d190a1a) (w 0x39ca433c31f08e6 0x15bc0d9826b04da 0x2a0c1908df70f66 0x2a0e2948dfb1392)) (q (w 0x2a0c3518edb0509 0x14a4242800f0406 0x143408d806716c6 0x79c1ec8d1909f6) (w 0x381c5308c1b09fa 0x219c2c98ee907ee 0x199c18f847307f2 0xc846088a66850b))))) (q (q (q (q (w 0x161c2a186a31c6a 0x143408f8075029a 0x298427e8d1909f6 0xfdc00984291c0e) (w 0xfe443385931dd2 0xa14333831f08e6 0x18a47358322850b 0x381c60d81e70d0e)) (q (w 0x13ec08d899306ba 0xc7c23983f7050a 0x792214c66714c2 0x14a4242800f0506) (w 0x2d8c08d84290b2e 0x381c60d81e706ba 0xfdc14284fb1326 0x199c530831f08e6))) (q (q (w 0x317c575863a83cb 0x8647258721000a 0xfdc00a83d91392 0x26141188ee4800b) (w 0x1cc4c984fd000a 0x4c28b81e5023e 0x11cc1fb828509f6 0x163338a61063e)) (q (w 0x1d400285871509 0x13f41ec81e5023e 0xa1427d85170026 0x298418f847307ee) (w 0x39ec4c940058cce 0x79618f8005050a 0x47c03a85871b65 0x142c28b801303ca)))) (q (q (q (w 0x164c7748a6109f6 0xc7c23983f907ee 0xa140028a430cce 0x19cc75d87ee800b) (w 0x19c5b1895b1bf6 0x160c68c89630a1a 0x13f41ec8a6107f2 0x3bc418f8473000a)) (q (w 0x79e2c18a8483cb 0x13f473383d907f2 0x15dc4b5421988e6 0x79404d82190507) (w 0x79a0f2c005063e 0xf6453083f916c6 0x264c002847309fa 0x79e18f81e50a22))) (q (q (w 0x13f41ec82831509 0xfe42c181e70136 0xc7c0f2851108e6 0x46c27d409b800a) (w 0x195404d41e5801e 0xbdc421409b800a 0x2554551895a83cf 0xa0e11d83748433)) (q (w 0xc941938261042d 0xc7e0328d20850b 0x35f2214c449001d 0x1c9c13f45778476) (w 0x141c262427f8db2 0x199e1c48ed88c77 0x2d1a390c5091cb1 0x181c64148439be2)))))) (q (q (w 0x1504216853e90cf 0xd4459d8ed4885b 0x299e4f88b4c92d7 0x14b2541c7210859) (w 0x35f4390814b08d2 0x267460b832509f6 0x11140334aeb823a 0x2bce27a84f3022a)) (q (w 0x1a425a3cd7d0999 0x99c30a4b4d949e 0x84c0c7844b0b66 0x120c2c34c11995e) (w 0x306e22683d70b62 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,1062977620600905925),(3,11806208974138999431207),(4,11363464596172608692259),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,76171182108818195604684958),(12,4612194984563271229481),(13,684577933243072517),(17,2535556246027863942233911747198980),(18,229254751756307),(19,37782916652445147639250992),(20,71953004475806366127747357286844481577),(21,106663500726279),(26,106663500726409),(27,106663500767381),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(44,15089778950057228369924),(45,1139541013624791229),(46,13577312604387119996969),(47,77379554426964892377849881),(51,13691617436),(53,222654191763462),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,131954281685163),(65,1053968771675201647),(66,279797420867366041439740936196),(67,12080996517),(68,12544348966810664149065),(76,126033542186047456325828627),(77,129758010237125),(79,1269911),(86,93091900048575593386844185),(89,10182836931263069331474),(90,10182981046451145187346),(100,810733705035423890),(101,954848893111279762),(102,954862087519248530),(103,954862087519273109),(109,10201784466),(110,10604445847),(111,10604437650),(116,76170812948735844625711162),(119,131952670105653),(132,534854479060395820786889425032),(146,116559507513384),(147,123156577083445),(151,11806208975238511067165),(152,8518921538190855140360151659233284),(153,7600842277073078861864),(167,229254751731771),(169,990912328102043799),(173,51678931190095849432382874864628998166),(175,158331889221656),(176,158333969637404),(185,864779649745649816),(186,1008894837821505688),(187,1008911880453079196),(192,188022193176598),(195,1139531116745236628),(201,1080962870575276073),(202,484580037162635844347011856612615077806084),(204,155033018785815),(208,10773132750418941878306),(213,98967523492005),(214,94569275629730),(215,98967322140834),(216,98967590576290),(218,170428664717347),(223,3800326538201258917892),(224,10847144907794660253730),(228,8523323606392395554974),(229,126455112851618),(230,126455515512999),(231,126455515504802),(233,115763502530046219839840368),(242,8080601756871784095918),(243,9187347842952517140628),(246,101716705083529),(256,6369414459848786694579663816376346),(268,1612425021745840198),(272,114859537981652103437107245),(275,1058466873409495212),(292,210014304608303),(315,2292100471745462692545748782858244),(317,11215908654132681343016),(318,11216124826914795126824),(319,33852284353152725175894022),(320,11216124835161333661736),(321,9298023808193998921884),(322,8633923006041897058458),(331,864788446912544936),(332,1080961229026328744),(333,594281343638898662748470952072),(334,1080969475564880040),(361,8389533799),(390,8744621485983115149468),(391,948295319537619351837998555195),(395,12544794892999339475012),(399,1135030266232471725),(400,131957100691567),(409,11363460092572981370921),(410,11363577187812560371741),(417,96718677547956825762431021),(421,1541621604640814286542195166150660),(422,8892407134146174615712),(450,210014304690223),(457,1139531115335614620),(458,3800398614490148839449),(464,72544183289042120400044100),(466,8302007725050973118649),(480,181424519471173),(482,1013430327178862740),(485,1468229560260165703),(487,126034132625999394608021571),(496,1711436583582269469),(504,8154415753665008828565),(505,112163609419970),(506,116561655931074),(507,116561924366530),(508,116561924391109),(510,188021387845654),(514,1711436585461309493),(518,13624737991),(519,126457260597442),(520,126457663258823),(521,126457663250626),(529,1121499673456353444),(532,986399931912011934),(533,1121499673456353443),(534,9445782428162291474592),(551,981897982089142466),(563,1896075923175522377),(581,184723389907016),(582,184725470322764),(591,1008921229322191048),(592,1080978823360118984),(593,1080987069898670284),(602,881506398395621404264207106084),(608,32522202690702315815118458071993455016525422444548),(615,119989023854011543407607812),(641,28110624701342274331738116),(659,1135030266232520916),(660,131957436268774),(681,231452701147158),(692,112163139592373),(697,495452588557713446),(699,995415928467857573),(701,1080990367828803655),(707,8855500134100697202890),(708,1085497268340744399),(718,855787295844196525),(720,219904204824594),(721,12101528029849228484633),(735,13577312605488443662409),(737,195720251088973),(738,195720250826797),(744,14021182889409192509485),(752,9445872508951267606709),(754,138554573168874),(755,130857655681133),(776,112161730027669),(777,1603407919570575428),(786,1139541563380416668),(787,869298094323507353),(796,8892380105951005048992),(797,1013430327178862788),(809,237501088940082),(819,77380144655277889911382176),(851,9298240003517040574610),(854,14351864145614343290884),(855,3984938119419493122068),(856,14499438098204019703812),(857,1769969080590188548),(858,14647012050793696116740),(859,14942159955973048942596),(860,14794631044877875544068),(861,224853215019014),(862,4612194985665668808784),(863,3121509),(864,3615976216347537866788),(865,3514709),(866,3547457),(867,229253677752355),(870,14315015698961427202052),(871,1541621601013594069809542570573828),(872,14610163604140780027908),(873,220455168507910),(874,14942204997467551956996),(875,124824616366432827151122451),(876,213858098741254),(877,927840490963058740),(878,217706389438470),(879,124825206806384765433315395),(880,127243058445614023782727747),(881,869297544769216676),(882,233103042428978),(883,231453774987314),(885,3252501),(889,3449113),(890,3121467),(891,3514649),(892,3547417),(893,3186971),(894,3219739),(899,93090424349585941761245209),(900,1724210330074572507794143667339268),(901,3219749),(902,1541591888941272553707278082113540),(904,3252519),(908,3449129),(909,3481897),(910,3547433),(911,3186987),(912,123709890977964),(913,262457192598933338478117871634),(916,208915598319661),(919,3416373),(920,3449141),(922,131404525985950),(923,3547445),(924,2924855),(926,3449143),(928,9298023808193998979221),(929,3547447),(930,3383611),(931,3416379),(933,3547451),(934,2629941),(935,1950089428332757014),(936,210470662604424519479910858758),(937,106663500726277),(941,3984938119419493163028),(942,229254751731762),(943,235302065684530),(944,3514711),(945,3219787),(946,3187015),(947,481941790480908338),(950,3481929),(951,2695479),(953,3187019),(954,3219805),(956,3318091),(962,11363464597822077575204),(963,3449173),(964,140754468692181),(965,1441187618846318624),(966,2793753),(967,227054654636054),(969,3449175),(970,3800470677032324612118),(971,106663500726289),(973,9334926305739763105938),(974,28110624701342274264629252),(976,119859787874450),(977,213307940339721),(979,3416421),(980,1139543212782231701),(981,495455339551440964),(984,231452701007907),(986,1896075923175522345),(987,3481959),(990,3383659),(991,3416427),(993,3481963),(995,77380144857966264442429647),(1000,3481969),(1001,170428463489049),(1002,242661032745497172557686931464),(1003,1035934577795940454),(1004,927837191354384408),(1005,93090424349583742737989661),(1006,900826588974825544),(1007,1053948976305422442),(1008,136352462291090),(1009,123158322757778),(1010,1135013769598091388),(1011,927847088032825408),(1013,9445818463005819003055),(1014,954869784503271508),(1018,3137905),(1019,8892389116999288537254),(1024,130857655943341),(1025,210013902397502),(1026,77380144857966262831554733),(1027,25692699261632521009700884),(1028,1058466322244468931),(1030,14647174186978827886626),(1031,72846082657525256110481568),(1032,11363487114170745593876),(1033,1387207645035118597),(1034,208915598417965),(1036,12629004705464568999712994250933190660),(1037,25636487233),(1038,831994842449396930543895257113),(1040,1062978720179380399),(1042,11806208975238511042597),(1044,96718677547956825762471984),(1046,4612100382032457539620),(1048,1121528812863496361),(1050,2398346977998698528809),(1052,9187564034978299257016),(1054,9187564039926101582008),(1056,1387144423317872681),(1057,1062978717293699247),(1058,13135135725056975994943),(1060,11363757331797856657449),(1061,170980971003954),(1062,9298240007917838893258),(1064,37782916629923850497703956),(1066,1342130966160039973),(1068,76171182144862936817508547),(1069,1071986469458288813),(1071,14630977559),(1073,92369177813049),(1075,1085497268340482223),(1077,25692699261632521009700889),(1079,131957099831405),(1081,195720318378052),(1083,138550948364351),(1085,170428664791065),(1087,8043739782374401204373),(1089,89462576903015238763577379),(1091,123159329726664),(1095,128656686538949),(1097,267415602438437107638873694244),(1099,1153060609002922204),(1101,231454580465705),(1103,4058747620859293802546),(1106,4169450608246349348905),(1108,60480052273193),(1110,117269973957713831009583108),(1202,972894630655205529),(1203,828761848581218452),(1204,972894630655205523),(1205,7121298999197035692195),(1206,187475122028636),(1207,215507366182918),(1208,19948973277228446670438404),(1209,1711436585125814325),(1210,1711436585461358645),(1211,25636487227),(1212,139104127639708),(1213,185270796419078),(1214,3383607),(1215,1008919579249197214),(1216,188186834760201105790816354310),(1217,72846303896839356083912840),(1218,1062978719374139562),(1219,1612350796187099177),(1220,14499483139698522718212),(1221,22971287871306513439047684),(1222,586854610503392973041473765539),(1223,1071985916615409820),(1224,1139541013624758459),(1225,139103053766828),(1226,18740564065546316900671508),(1227,11437445230550160130089),(1228,1396149973103820825),(1229,3481957),(1230,120960977428627),(1231,1531305793096949842),(1232,2941239),(1233,140754468577483),(1234,1711436584052023349),(1235,1067474072664383642),(1236,196819762864166),(1237,130305752391836),(1238,1630371791967707210),(1239,1630365194897940522),(1240,195720318345252),(1241,1603335349118509092),(1242,93700237206988899412754473),(1243,128651249950725),(1244,3383655),(1245,11363757331797856657444),(1246,24092983358),(1247,3514697),(1248,986400480124199067),(1249,9298275966336515948604),(1250,195719982514212),(1251,3383679),(1252,15705358435),(1253,3416405),(1254,71335294308875746953150634),(1255,579420018833505913784975048760),(1256,227806659927695040259314450457),(1257,2924885),(1258,1607831801718931476),(1259,139101912703165),(1260,72846340790327503503016072),(1261,75264524646595421894131848),(1262,123709756711066),(1263,16926806320162710613032968),(1264,77380144655277889508679840),(1265,29622077164319030540410921),(1266,2548021),(1267,22064851788041319558184985),(1268,1139516820946329748),(1269,3383639),(1270,9445818456958035034265),(1271,229256563753020),(1272,3416445),(1273,139104395894977),(1274,31132865413871204544430121),(1275,1711436584052072507),(1276,1531270607113986073),(1277,22817710085),(1278,1724940787072729136),(1279,1139515171880214682),(1280,77380144655278989221634208),(1281,990910679573176521),(1282,1013428677710029001),(1283,210014305050686),(1284,139104396091548),(1285,1607825203843858440),(1286,7261637491075828389910521844654178),(1287,113262516822174),(1288,76171182108807199548833944),(1289,196820165517350),(1290,196819494158374),(1291,196819494182950),(1292,196819964190793),(1293,196820165517382),(1294,3121493),(1295,1387139475112747028),(1296,23891599365),(1297,1139516820946329764),(1298,29621818896386251586568212),(1299,210563053944868),(1300,1153060608667197621),(1301,3137893),(1302,1153060607593291957),(1303,208915598811228),(1304,1603418372716699653),(1305,68010047216050380687458440),(1306,11585118262331840045082),(1307,139103993340097),(1308,1711436585461358651),(1309,1612349146651181129),(1310,1612349146919657545),(1311,2941285),(1312,851281496790900884),(1313,1139547610761879745),(1314,1860043277530087462),(1315,1603340847884443689),(1316,1724938037488025636),(1317,1153060607526183069),(1318,828761848849703060),(1319,210564866211932),(1320,139104395944129),(1321,121510263562434),(1322,1067481769648562348),(1323,113261375897751),(1324,25569378363),(1325,563010432735346747),(1326,136355617038435),(1327,1153060609002741948),(1328,14228742341),(1329,486445390779555913),(1330,196271215050844),(1331,1878069771674411068),(1332,4612172463818167459913),(1333,11363464596172608577555),(1334,1711436584052072501),(1335,208915598762076),(1336,103366643761215),(1337,881485852006824780469298503732),(1338,1400655222199984169),(1339,1531274456545533977),(1340,3434418217380709382174735113837473853348036612),(1341,633893310308972270357845344408),(1342,1396149973103845398),(1343,188021991850009),(1344,1153045214162190429),(1345,77379849651504942004142240),(1346,9150666053127594803268),(1347,495430047629721638),(1348,227055728476219),(1349,995398884091404445),(1350,208915598762044),(1351,2547993),(1352,11474127033020337799176),(1353,1612345298024710185),(1354,11437274092115052609561),(1355,14351940706808008589316),(1356,180324806451208),(1357,1603350193397932105),(1358,8892402629446632571036),(1359,486442641329258546),(1360,1035896640953155644),(1361,196819762864198),(1362,486442641329111076),(1363,210563725279268),(1364,8634062628077853753498),(1365,128655746220095),(1366,1153060607929049276),(1367,14021128878653820608619),(1368,186923151433748),(1369,1396146674166259734),(1370,186923151433796),(1371,13577312605488510672937),(1372,208919893876828),(1373,227055728476210),(1374,3449189),(1375,2810167),(1376,11584848046354197815322),(1377,196819964190755),(1378,242661940067096226279310377001),(1379,3449191),(1380,3137895),(1381,3137847),(1382,76171182108807199548833916),(1383,4169446102448839548969),(1384,1612349146651181097),(1385,196819964190761),(1386,195728975347780),(1387,1032507282617020698194937790500),(1388,1387144423384981540),(1389,8892402629444485013660),(1390,15975132595802635272200),(1391,563010432735363132),(1392,72544257098552912425738442),(1393,563012083210747952),(1394,508967238280806459),(1395,13135054675108634132578),(1396,8634062628077853696147),(1397,1135027515372822675),(1398,42540184180869501483526750468936376328),(1399,1603343596931948585),(1400,210014103412795),(1401,990912327632511148),(1402,138554371817629),(1403,1531274456545697812),(1404,129758144053359),(1405,1896049531741945878),(1406,563009331411722262),(1407,563000535318700054),(1408,4612194975768520573001),(1409,1080969471201894459),(1410,1396172513696243753),(1411,1067476271016558792),(1412,1139540462862295213),(1413,7822248249101095469202),(1414,923343489412317364),(1415,139103322218668),(1416,139103053717676),(1417,3025626356195428696086),(1418,140754468700379),(1419,1139547610694770881),(1420,131957302050973),(1421,172627352576026),(1422,1071985916682657962),(1423,4612194985665668710460),(1424,4612194985665668546608),(1425,196819964190758),(1426,1085498367852257482),(1427,72846562326919315621159088),(1428,7969898771128894758983),(1429,1630397080936497259),(1430,68010157896526370098634902),(1431,500955134281426225119985460445264598589538),(1432,1058450378654703779),(1433,7527127368819182772372),(1434,229256563884092),(1435,116558433779735),(1436,9187383865151929393302),(1437,855787295844130979),(1438,60755311598650549368701076),(1439,131403384914083),(1440,1153058407294771353),(1441,1139547610761666747),(1442,104466155388989),(1443,986405429537243284),(1444,9445818464106941358256),(1445,633898146602654643770208157857),(1446,563010433809350718),(1447,1878060424416108612),(1448,11363613216609780801565),(1449,1067481766225600674),(1450,8707732500335073534116),(1451,1153060608599883932),(1452,132507057873052),(1453,9445818456959310471328),(1454,15532428756830967447588),(1455,8744815157811736830106),(1456,65289410679062857581273236),(1457,1062978718233223341),(1458,8781708645408662216902),(1459,990912327766728876),(1460,9445818463007429746864),(1461,77378373745326615895974041),(1462,338961285152716275955120182048623160598680),(1463,614091105568206139407254225089),(1464,9445872500154771710139),(1465,129207382008015),(1466,65289410679062857581273238),(1467,1121502422638174372),(1468,8633891473697612832933),(1469,1612350796187099209),(1470,959372835851509917),(1471,1071985916682657955),(1472,11806479192865622130736),(1473,1396149973305196582),(1474,76473302905768810835624082),(1475,1531274456545771597),(1476,22972210217526195069779972),(1477,1153060608600146113),(1478,1878054926186668085),(1479,1855518784564404265),(1480,119860593279134),(1481,990912326625591445),(1482,1153060608600088769),(1483,210563054059579),(1484,188185928729950706669736476676),(1485,170428262187030),(1486,9445854489604351598745),(1487,1531305792627163204),(1488,196819762864169),(1489,9187325324954648723604),(1490,75263786578667493039292573),(1491,1032507282617020698194937790505),(1492,8485961682852914757660),(1493,14351949740946371952644),(1494,210014305083451),(1495,900818887225417780),(1496,1603340845535633449),(1497,8154442768665032343698),(1498,113261375971486),(1499,1153060609002479789),(1500,11363577187812761837597),(1501,231453775011890),(1502,1071986469458256035),(1503,11843079942089057124372),(1504,1080990367291924544),(1505,1603340846676647972),(1506,7708093141925606582600031508324402),(1507,94908794393463229698760754),(1508,6369310517320004572560590169923634),(1509,12544168821175362166803),(1510,8302021238597761564821),(1511,77380587588830130597200053),(1512,16644915299),(1513,8302021240249243828376),(1514,15532464787827211018276),(1515,102266125508775),(1516,102266259726501),(1517,72544293987523164418539701),(1518,15532644931812305838116),(1519,118761551200349),(1520,181972261535750),(1521,1603338097897578532),(1522,13171484235866900537385),(1523,1080990366486618164),(1524,128654940856372),(1525,131405465313438),(1526,8744810636617775857818),(1527,13208904707849059156066),(1528,118780098097457755651620868),(1529,1711436585125978189),(1530,197368914526258),(1531,9445746394416463519904),(1532,10404346492679451009045),(1533,136355147202671),(1534,12433447803443052937220),(1535,77380144848956864553558189),(1536,196271215050812),(1537,1117005968963780754),(1538,1067454278904684692),(1539,756688304107593768),(1540,208915598368813),(1541,1603350193733214249),(1542,1765445692505063430),(1543,7527140877968797434009),(1544,594282554151345458039745708195),(1545,98966449619093),(1546,10920724722354997215240),(1547,104466155413658),(1548,1396148323836379161),(1549,72544257098552912358441155),(1550,7971749568271073798052581579292676),(1551,8117526766917053014168),(1552,14056689230934203318292),(1553,93090424327064095132295193),(1554,15532428756830967447572),(1555,8892402629445357707420),(1556,13624737989),(1557,1711436585461309485),(1558,1711436584052023325),(1559,123157383282747),(1560,76169411041232688092774554),(1561,77379554359468630784475295),(1562,1116998264529788969),(1563,13134590733973505613865),(1564,1878059875398467634),(1565,2656538325392247824390),(1566,210014305083454),(1567,22951903239),(1568,1153060607929000124),(1569,18740564065546316900646932),(1570,170980635459634),(1571,1139534415280119956),(1572,130305551278274),(1573,1603343596932210761),(1574,1067465274222354596),(1575,202317723713553),(1576,209464213651524),(1577,77380144799410672119652512),(1578,126457663250629),(1579,72846340934460285912662152),(1580,210474592166844187422956601364),(1581,25692182694251661986512921),(1582,9445872493556225515707),(1583,139101912670389),(1584,255037108223340083362358411268),(1585,75264524574546076341141640),(1586,959370087072440473),(1587,209463542431794),(1588,1724175665335251888982071854546948),(1589,851279295821291666),(1590,441397848157077529),(1591,3800470677032526037017),(1592,11806479219254303875113),(1593,230905831325756),(1594,9187528011130357809312),(1595,245135098992517561557031370756),(1596,1751954682080706564),(1597,1396151622773940262),(1598,762599174861357561160967536676),(1599,1396151622371262502),(1600,1139531116543770772),(1602,1139534415548391612),(1603,71939609532131683140452521),(1604,186922681475101),(1605,102770500966292360578662429),(1606,186922681638989),(1607,869299194237984938),(1608,126045163792461872479911940),(1609,23891640325),(1610,120960977428639),(1611,72846082657525255842046112),(1612,1751961285123244038),(1613,9445818456959310536905),(1614,1153060608600146101),(1615,1153060609002799291),(1616,1153060608666984621),(1617,139104395993275),(1618,130306960498860),(1619,995407680587128986),(1620,7870515798429806254981881165643780),(1621,112162871140533),(1622,918837140670292132),(1623,1062978718233223331),(1624,1630365194897940554),(1625,1139515171880214698),(1626,1085498917607686291),(1627,77380144857966264442167465),(1628,70126184012814281074090120),(1629,990910679572979865),(1630,7969822190145497145480),(1631,3615931167705135464473),(1632,197368914526267),(1633,990912328102273171),(1634,14056711752231344865312),(1635,563012082405703748),(1636,195721459228708),(1637,986391685037899923),(1638,25692182694250012517670937),(1639,129207382008003),(1640,72845197051658138817970329),(1641,1711436585125814331),(1642,25636487215),(1643,25636511791),(1644,562996687028002841),(1645,1711436583582310429),(1646,1387141674337476628),(1647,11363757335096391540756),(1648,116561924382917),(1649,878300893853974677),(1650,959372836119945369),(1651,210030746722351),(1652,195720317820963),(1653,1391646373677826086),(1654,1396146674367512598),(1655,7859218298442515480729),(1656,1071986469458370723),(1657,1139540462862295221),(1658,94569476980901),(1659,563012082002993225),(1660,9187564043775398912153),(1661,1616823055907340310),(1662,170428664815654),(1663,1711436585125765173),(1664,959366237774971033),(1665,11363577188362316300313),(1666,810737553594581141),(1667,170428262187046),(1668,1153060607593291963),(1669,1035941175671111782),(1670,215509715238918),(1671,31132459499919443769819140),(1672,70125113957525223174865049),(1673,70125667485961969869537416),(1674,574473699432992604957456220296),(1675,1135020367473262716),(1676,1135030266098254021),(1677,131956429430987),(1678,9298167940976408666268),(1679,195720318345284),(1681,837768498012176421),(1682,4612172461069388365874),(1683,1053963822665654466),(1684,12483723315),(1685,495455339551465540),(1686,495455339551563849),(1687,77380440019376194021040321),(1688,58830784831529),(1689,586854611093760847591421329563),(1690,105565599031354),(1691,1630414673927848043),(1692,4058770141606411051078),(1693,70126220762172394527023240),(1694,563010433809129531),(1695,896326019355865019238262333538),(1696,1035926878731247668),(1697,864788446912536744),(1698,5192893617573557357036902855041192),(1699,1080962875004870708),(1700,633897843965317322347235606728),(1701,873787398823288983),(1702,170428262039574),(1703,75263602169766953224446100),(1704,9445818464106940571729),(1705,860274950338150547),(1706,77380144848943669944123561),(1707,72846562344937564031951017),(1708,120960977461407),(1709,1053968768722395188),(1710,8080592741425252483229),(1711,7708197100478633473922502272008196),(1712,120960977199261),(1713,8670983144969795371167),(1714,9445872505652464279733),(1715,860289794953273506),(1716,8707921659766498492578),(1717,123709890928812),(1718,8302025742198999892116),(1719,75264487757628468771750048),(1720,126458870956071),(1721,131954281152575),(1722,1067456477927940244),(1723,9445872488607349317780),(1724,11363487116369768685587),(1725,103915929772194),(1726,121510733455532),(1727,2535543862396525921737683857981481),(1728,119860190044231),(1729,139101912670395),(1730,112163139592379),(1731,65893504672012992762839186),(1732,954862088324022309),(1733,1153060609002799285),(1734,846777897163497635),(1735,1153060609002741941),(1736,1139539911093215405),(1737,633900563900765432433706762409),(1738,626472924255425522336682967227),(1739,1067457577909444781),(1740,72846562344937562890952873),(1741,1013427025690697876),(1742,1080961229026295973),(1743,995412076083191954),(1744,864795043109781656),(1745,37783101322573157069455401),(1746,71335294313373298058428578),(1747,633898146676441610717519790248),(1748,5192891137763879504668554090315936),(1749,96718677547956825762471968),(1750,58337459986447837458366600),(1751,14056698240332883968026),(1752,37782916638932699019886618),(1754,70125519893996081396629640),(1755,6936804533563641110676),(1756,10920765254751643549704),(1757,1135019818724311220),(1758,31133455799765102011908146),(1759,105565935427742),(1760,72846562340426815028764842),(1761,1071985918763180234),(1762,6287802012729674291895866616840196),(1763,986391134141128853),(1764,28110624723860272468590596),(1765,1139540462862434491),(1766,64080005230591513344573586),(1767,71938096822548198619160739),(1768,8486285993711320203427),(1769,138554573111520),(1771,72846562344933714600403120),(1772,107603032057855374236033092),(1773,127248076626593098325008452),(1774,116560715472954),(1775,131955623329875),(1776,108207716346633461786116148),(1777,8597173647378151415956),(1778,1117024661466939560),(1779,8892402623948269371590),(1780,102265185853589),(1781,1080966173539754042),(1782,1080990366889386042),(1783,76171182108828090672513192),(1784,129758144225455),(1785,1720507014487736382),(1786,72544183289048721966563412),(1787,72544183289037725239132228),(1788,210563658211369),(1789,138554573144173),(1790,71335294317890092899213499),(1791,860290344910356643),(1792,815246651786821780),(1793,918837140468826260),(1794,1135019818925662394),(1795,128107333427397),(1796,138555110064358),(1797,1711499815500619836),(1798,72544183289048721564008616),(1799,173179658715186),(1800,8265096210409544024148),(1801,1896049531741970454),(1802,136352327213109),(1803,136353267695774),(1804,114856586804406360558354524),(1805,846776247090618516),(1806,1135035764393869423),(1807,1135039062929473620),(1808,120960977535173),(1809,8634067138823836885154),(1810,14094366441083624751166),(1811,108207716346633461786214464),(1812,58830784897086),(1813,1117021365885010112),(1814,94909827262577441050689562),(1815,3615976216347537866802),(1816,918840439003709588),(1817,9298239979326845288572),(1819,197369518678078),(1820,1013431426891686082),(1821,70428046546350011233812638),(1822,8670960626969712246931),(1823,16644735059),(1824,995400533492850834),(1825,954855486892179495),(1826,71335294196275858717909156),(1827,13893099706),(1828,121508182917277),(1830,1711506413509640252),(1831,486442641530585138),(1832,1139532216458059970),(1833,75264524673640661775818925),(1834,1135006073419169829),(1835,918840439205175444),(1837,72544367756479562249420946),(1838,864790092890742843),(1839,72544367779017354615808174),(1840,594282554151345458040014332077),(1841,40047780603589299160594266091798675615),(1842,14094348423386581385323),(1844,136352328220729),(1846,8707723493685574607012),(1847,616558220159672806966648078482),(1850,990912328102273183),(1851,120409946628290),(1852,1121502422705283220),(1854,128658297323631),(1855,14020390289414376366172),(1856,8781713157804248031390),(1857,1080969472074637376),(1858,1135039062929309760),(1859,846777897163530409),(1860,986394981894971547),(1861,1062978718233108643),(1862,94905288791508336031121434),(1863,1071986469458272429),(1864,72846082657525255842046111),(1865,102767992781118716714647620),(1866,71031550027285117208395922),(1867,129758144315567),(1868,9298010295745849467036),(1869,954868679756472379),(1870,990910679572783257),(1871,1720498215844266094),(1872,1035933479894564927),(1873,111225344855154132972478505),(1874,1080966177231274096),(1875,1013430876733087897),(1876,633898146491870578942523408544),(1877,24092983355),(1878,1720437186975244347),(1879,563010432735387707),(1880,75263454537274165730443410),(1881,93095774477390448622878779),(1882,8634067138823836876949),(1883,1121524412468011156),(1884,77378373754336014710972587),(1886,62129319714857),(1887,9298240003516906406012),(1888,75264229449164943244304532),(1889,14094366441085773283514),(1890,123157786034344),(1891,9298280541411245047954),(1892,16644571199),(1893,1053947874310463552),(1894,959372836052836505),(1895,1058450378587398298),(1896,940906973892432920435323879477),(1897,126456722931775),(1898,842268249215500451),(1899,918840439607877802),(1900,77380144655278989490118816),(1901,77380439803184168775884975),(1902,1080969472074637375),(1903,1121502422705283236),(1904,524942193923181557990433161362),(1905,75264524651116617130483872),(1907,93700237423233158507462728),(1909,596758433086051435240213528740),(1910,1116998272784769085),(1911,40047780603580533267675313730252808360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472828,get4 s2472828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8414f89a118fd 0x12941ca4c838376 0x36ce6be84f49a43 0x1a426eac3511b2d) (w 0x141c7534e358642 0x107c22d848c9c97 0xa841884e59883a 0x7ec57c4e67866e)) (q (w 0x1d243fd83110d22 0x1aec3c08e5895f3 0x396608984f48f03 0x307a5a3c0c7168d) (w 0x2be260fcdb31afa 0x15442b64e6b8b72 0x39c606082ce8aa3 0x368a4b2c4df12c9))) (q (q (w 0x13fc3664da38662 0x1f0c3fe4e738a02 0x3aee4bb89049cf7 0x240a772c0bf0999) (w 0x19a481c9010bf6 0xc3c5334ee98936 0x34dc279430f8ff2 0x131a533ca6f09fa)) (q (w 0x26c0b9843301f2 0x18e4318814d0272 0x127426b85071936 0x27c453340f993ba) (w 0x6746644a678f7e 0x3bc62838c9a9a6f 0x3bce0a6813902e5 0x3bd6352817113d9)))) (q (q (q (w 0x2abe3d389f1155d 0x178628586990bc1 0x3bde1f385d30ab9 0x32262808c890ced) (w 0x33d277cccdb1315 0x2b540024efb845e 0x135c31d4ad587b2 0xf861a483e08c77)) (q (w 0x11e213ac2750685 0x1a6444b4343888e 0x1c841134efd8a16 0xcc01885709dff) (w 0x3c0e28484789e03 0x19a782c5d9088e 0x5bc5414f078416 0x176c4024a8380ce))) (q (q (w 0x201624e86a51506 0x2c8a784c4630ab9 0x3c120dcc1b90bfe 0x3c1a785c5d90136) (w 0x3c361928323022a 0x14046164f0f9956 0x3c4662f868c985b 0xea099c00b0265)) (q (w 0x5cc74084c70172 0x4e40a6809b01f2 0x333c31886290d4a 0x277464d863916e6) (w 0x16ca07cc4d70a0e 0x1fc1ce4f138416 0x36147864f1580fa 0x3c665a380669e2f))))) (q (q (q (q (w 0x35f45a380c71bc5 0x3c6e6be82269bc7 0xc9c3f084f1195d 0x1c8410589851996) (w 0xc9c08d8c029e3b 0x1f84225821310ce 0x3c744ce8ccf09e6 0xf7c3704c039956)) (q (w 0xab422086b11a1e 0x25bc55d8763055e 0x17fc55e8ef7094a 0x19dc75787ef0fd2) (w 0x151c45388751076 0x1b8648383310b3e 0x3c763d38c0b1315 0x3c7e60586bf1029))) (q (q (w 0x21d434885ff12dd 0x3c72790c37b114e 0x1fec3fc8ac70372 0x140427f89891e42) (w 0x20ec60189070dc2 0x253478f88a710ea 0x2532791c963126e 0x3c8e79184991e16)) (q (w 0x300e24e8f0b1805 0x3c8e46e8f231231 0x20142f78eab15a1 0x300c483849d1e16) (w 0xe241c58e169807 0x3c8c601894c9d57 0x255446e859b0a8e 0x300c31d894c9807)))) (q (q (q (w 0x4c2601c09b0b36 0xe0477c4f238e62 0x29e277cc7ef0262 0x6e41ef82a50162) (w 0x2b1c5ea86e70582 0x6742a38ef90e62 0x1afc72642c19e3e 0x129416084ff1dee)) (q (w 0x20ec48c8eed186a 0x258c2a388a710ea 0x3bba160c93711e6 0x13f44e146bf9d56) (w 0x5a419b8383085a 0x181c35f8e17120e 0x201454185ef0c0a 0x127478582c10d4a))) (q (q (w 0x2534479896311ba 0xb0660189550b36 0x1b9a35fc0f91299 0x1afc16049c3853e) (w 0xfec10c42c18b36 0xf7c28081948d7f 0x943098ef714de 0x2e843d987a713e2)) (q (w 0x25544ad85c10a8e 0x237441d8875114e 0x2e820cac93712c6 0x256c2fd8a670f66) (w 0x258c160861392aa 0x3bf44a642c191ba 0x2532601c2c114f3 0x328c4a64c358bc2)))))) (q (q (q (q (q (w 0x30d44794e4d8582 0x2bc43fd87311082 0x30d64aa895b0bf6 0x30d4755ca511231) (w 0x393461ac90711ba 0x2532160c2c11806 0xb042ed8c039dfe 0x184e4b188dd0c26)) (q (w 0x13fc4e389891e41 0x3c7c66986e10fd2 0x229c41d88051232 0x258c49b894d120e) (w 0x378c07c8c2e8dc3 0x48c48388dd0dc2 0x166c2ed8b590bb2 0xb0431185b912aa))) (q (q (w 0x3bc44a640f98c26 0x18c42cd80f9032a 0x327c61a40f98582 0x178c4c985d70c62) (w 0x90207cc0f90582 0xd5c148820b0352 0xb0624d8f04832b 0x16d22cdcd5d00cd)) (q (w 0x19a309c59b088e 0x219c0f246e19516 0x2a402c44d0b12 0x32ba433caeb1aa6) (w 0x50c2a04c35888e 0x1a940b489e09aa7 0x24044fb89129abb 0xbfc0b883bc9bc7)))) (q (q (q (w 0x14d465a8dd69c9b 0x1042104eef82d2 0x2c65a8e8e9dfb 0x32d627a8b730232) (w 0x39141678e3d0195 0x1a942b48d5d1c9a 0xa44030806505e6 0x8241204d5d8352)) (q (w 0x37a46b64e3d8346 0x141c4ee8ccf1cc6 0x26944754e6380ca 0x3bbc0654e8f91fe) (w 0x1a944f08e4d059e 0x1a944f042cf85e6 0x3a063038e809ddf 0x326d2c0151b49))) (q (q (w 0x3584740c5891d02 0x3c1639486cc9ac3 0xc4436981290b41 0x2c8c34785ff0632) (w 0x12a4384817b02fa 0x4e427a43198ca2 0x373209cc7210a82 0x357c49146d38352)) (q (w 0x324c2fd889d10d2 0x27c43d385c114ce 0x357e1ab8e8694cf 0x2ae44fb82cf1231) (w 0x110436f42cf89fa 0x2aec15286ad07fe 0x65c3668bab0ee6 0x1b7e1f2854707c2))))) (q (q (q (q (w 0x19c6b08e590fc1 0x38f43f04d618582 0x65272cc20b1996 0x3e460181958bb6) (w 0x15040a88c169807 0x3a04314862b0236 0x26744a687e1177a 0x1302314c80509fa)) (q (w 0x1fbc55e87871536 0xd4448c862914da 0x20ec10d82911cb2 0x25542a388a710ea) (w 0x3e42c8892907ca 0x130677f880511e6 0x18cc2ed813916b1 0x253426081398c62))) (q (q (w 0x130649b89631806 0x17bc0d08a2715e1 0x1b540bc8bbd0e1e 0x334c66d87e10ba6) (w 0x333c6ae8919196a 0x229c41d81d1059e 0x1644494893707ca 0x18410d82b1120e)) (q (w 0x1c320bcc1a90522 0x12e43738501055a 0x1d1454d89b30632 0x1fa455e8787158e) (w 0x20ec0e881790fde 0x25542a388a710ea 0x1644494893707ca 0x86c158890701f2)))) (q (q (q (w 0x5e62608963129a 0x369404d87211ac1 0x4e4260894d02f2 0x2f2c0864139929a) (w 0x2eac37387490402 0x21d436f81970f06 0xcdc1f2859f0a8e 0x1b3438f86fb0542)) (q (w 0x5e645383e11076 0x2aec39b84b3057d 0x5e42b087a50f5e 0xf942a3867709fe) (w 0x5e648382a1066e 0x1b4428080b115ed 0x12a425381970d6a 0x1e1c3738a9b1366))) (q (q (w 0x151c0bc87ef157a 0x21d445389070542 0x175462841799076 0x4e447981790e52) (w 0x24a449b83e50982 0x25542a380f90b22 0x65478d413992c6 0x176c731894c82f3)) (q (w 0x3e409c8179059f 0x39dc2238f1882f3 0x5e46be8ccf09e6 0x5e609c80f90b22) (w 0x384c18cc4d30dcd 0x24647648e150262 0x201472c8351053e 0x20ec78d85db0522))))))) (q (q (q (q (q (q (w 0x23cc4b188a710ea 0xddc2dc8db086a3 0xa2c1078dcf1d02 0x44c70b87e10c0e) (w 0x111c22580670222 0x36cc66784f30216 0x241c15082cf1afa 0x4e40bc88f306a2)) (q (w 0x258c4aa854701f2 0x4e63d98a3c8227 0x17ec4b1892914ce 0x2abc09c417992aa) (w 0x44c0bc895a8273 0x3c2a089c0f90b22 0x15a41da41798936 0x83e14a82f30d4a))) (q (q (w 0x22215ac2b50979 0xf3a167ca9b0c9a 0x1d7415286b507fe 0x1b443b98bab0882) (w 0x1ca41f081970d9a 0x1e9c4f889b31dee 0x107a1a8c3e50a8e 0xffe040807b0802)) (q (w 0x107e47f82a111d5 0x1e9c3ae8bf10ac1 0x130653c8112894f 0x2532314c6cb1df9) (w 0x328c08946318a16 0x2bc475546df929a 0x30345e446fb8bf6 0x1d1c25388730b72)))) (q (q (q (w 0x1bec3fd87f9157a 0x1a642f088f30542 0x255445388751076 0x24a449b83e512b6) (w 0x272436f8907129a 0x164408984c10c62 0x119c3fd44a781f2 0x3e42c88e2a88cf)) (q (w 0x44c25389f30982 0xbcc0d481ee81f3 0x7be00880ca8227 0x1e9c39784b50eb9) (w 0x36141c483b8894f 0x1306007897e896b 0x13d22f0c7bd0f49 0x1a145048631827a))) (q (q (w 0x1bee2888a5f0dbf 0x1c7e3dd874305b5 0x12123b9c0a31561 0x25fe22184790c46) (w 0xc92513c2a11575 0x129c3d94a3d84c2 0x151c0ce82e31742 0x354c5044a67853e)) (q (w 0x82c1934a798c66 0x6b40c5861295ef 0x2f262ec8c349757 0x32ea002cc050009) (w 0x5ac5044bcb89be 0x2fc634d868b077a 0x24e2601c0930169 0x14ea628c93505a6))))) (q (q (q (q (w 0x354e2848cb5892e 0x258448d8ead1211 0x3586109818e9abb 0x1e7e02c879f0a09) (w 0x252a6d6c1c31b59 0x3a1c0334db185a6 0x25940028d7c9b9f 0x3822002cbcb018a)) (q (w 0x6a40334e1381f2 0x35966b28c9c9c57 0x14544c98c5f1d0d 0x28c6bb4e5985f2) (w 0x386c06089789cc7 0x125c1a14e818d1a 0x327462f867f0687 0x5b45b04eab8a16))) (q (q (w 0x3ab627282f90182 0x25e404d8eab0d19 0x1841134eab8a16 0x16b40c74efd8a16) (w 0x2ec09d8b8509ee 0xdb416382cd03d6 0x7ae66780631e22 0x44c7228e3d039d)) (q (w 0x264c33e81a9051e 0x1147408d6506ca 0x3a1c4c94b8586ca 0x166a71ec2f306ca) (w 0x1e6a5afc11516be 0x25e405d84f3089a 0x6944f483650d1a 0x3aaa511c2f31446)))) (q (q (q (w 0x39166b286ab1d5a 0x3e42cb8e591c25 0x26e435f84329cb3 0x19c3d2849708ea) (w 0x151c0c881a90abe 0x2c6427282c712aa 0xbe4344868d0d56 0x257c4ad85bb008a)) (q (w 0x2b1c3e88b2e8d7f 0x2bc43fd87fd157a 0x396435f835b120e 0x2464722895b0b76) (w 0x257c2fa85471c26 0x165c02282f912aa 0x13ca35fc0f90b2a 0x6a40338b2f88d6))) (q (q (w 0x1a34722cb19058e 0x1afc1b28b851c7a 0x384c2ca859705f2 0x6440f546bf81f2) (w 0x2bc43fd8abd0abe 0x3bf478889070b72 0x1aac2858eab00c6 0x384c2ca85971aca)) (q (w 0x3e44af85f50a8e 0x1c3a0f5c91912aa 0x20940d083c10ef2 0x2b0c2d2861b08b6) (w 0x1f44362855d0abe 0x1ffc55e8ac70f7e 0x200c3fd87f90ffa 0x17d42a38ec905d2)))))) (q (q (q (q (q (w 0x256c2dd891912aa 0xac42cb81d103d6 0x1afc46280f912be 0x1a345118e4483d7) (w 0x7ac1b282f31c7a 0x7ae70980f90b2e 0xdec19682a115f1 0x116e4bc868c8783)) (q (w 0x1f342b68b290c35 0x26c43d287a71372 0x23da35fc5470bea 0x2832387c9771036) (w 0x121c2a385f515aa 0x142c34647798c36 0x1f443bc49b19c26 0x1fec3fe8abd158e))) (q (q (w 0x89c4838af10ef3 0x13944d885b90bbe 0x165c0228e130a16 0x257c4aa85f50b2a) (w 0x1a1c70949b181f2 0x25e428b8688941b 0x384c4d886ab141a 0x1fea4d8c0f91232)) (q (w 0xa845788a0d9776 0x18ec6c18937120e 0x17d42a3809b0686 0x121c5724a238a16) (w 0x26440b689070a8a 0x288c2dc867f12f2 0x288e2fa850b09ca 0x2b0e6c185150d09)))) (q (q (q (w 0x1adc392885515b1 0xc4404b817f049a 0x284c50d83c91c5a 0x1cc456386e70e8e) (w 0xa8457887fb0ff2 0x21d441d890706f6 0x9362fa854711e6 0x1aac12689911585)) (q (w 0x24644d8832b1446 0x167c4aa895f11e6 0x7ac70980f90b2a 0x1de476488028793) (w 0x16542cb804509ca 0x256c2dd89550642 0x253407c895f0792 0x1a740b8842c8793))) (q (q (w 0x384c1e4894d0a16 0x73a1e4c0f90b2a 0xed20c6c25f031a 0x165e4c9867d051e) (w 0x1de628a8d830d0d 0x16c242ac20b1995 0x11f668d84a308fa 0xf12129c2531a1d)) (q (w 0x13224d8c4d71726 0x93448c4a239726 0x1a3451b832b1b06 0x165404d83430b3e) (w 0x255407c895f03d6 0x1e7a126ce130a16 0x272c3978a771022 0x9da1a1c2ef015e))))) (q (q (q (q (w 0x1f34509861d048e 0xf9c2fa83430f66 0x2bc2a384a50d5e 0x9dc51b891884ef) (w 0x21d441d866f126e 0x48c2dc88c5114e 0x135c5e9434392f2 0x384c2ca824d0686)) (q (w 0x257c0f588f30792 0x1a22126c95501f2 0xd0e4bc85171322 0x284a126c24d1299) (w 0x322c6bc821904a6 0x1cc456387b10d8a 0x32c43e087c50f0e 0x229c41d84f3087a))) (q (q (w 0xbbc4ad89550bea 0x246413b833f094a 0x229c43a883b0cde 0x257c4ad85bb12aa) (w 0x384c28580f9049a 0x23140f588f3126e 0x142c58a42198792 0x384c10c869d049b)) (q (w 0x3e42ca850b1362 0x25341e481eb1c26 0x1a145978c5e81f3 0x866055875083d7) (w 0x17dc59182470c39 0x23fa123c7b70fa2 0x386a129c91113ee 0x1845a342778182)))) (q (q (q (w 0x13d46f484cc8793 0x397433a45959c76 0x1abe0b785408bef 0xc4a3e2c4b70ac1) (w 0x286448e4811854e 0x129451349b19262 0x2202509c91d11ca 0xffc4464a27833a)) (q (w 0x12945444ac3913a 0x1622591c7e91513 0x178c6504b2996b2 0xcc44084b479326) (w 0x37a2408c9131202 0x26845494b85829a 0x328620089a1960a 0x35e649c8a7711e9))) (q (q (w 0x2a264848a891271 0x370a709c28f0765 0x377c0a74dc3888e 0x38ee1798e569c5b) (w 0x38f60a88157020d 0xdc64c7823106e1 0x2002722c44b1099 0x358c2794e578896)) (q (w 0xf5c0384d638e42 0x3c2272cc4830902 0x9143914e8188c2 0x4f403347238732) (w 0x13ea77ec23b1d57 0x1d40098449023e 0x3c2e58c868c9e13 0x3c6648b8b0511b5)))))))) (q (q (q (q (q (q (q (w 0xde46d74f2192a6 0x36be153833119a6 0x310e06b80ab1885 0x2a4a10cc0b10431) (w 0x23ca792c2a717ea 0x126c2b44f2785c6 0xf941538e4e9e53 0x3cae49889230b82)) (q (w 0x2342796c1350f3d 0x3cbe486891d1942 0x255a798ca3b1dcd 0x272448089511e56) (w 0x237c650891a9e57 0x3cc2650c9091256 0x24ca798c73d158e 0x17ec4924f338bf6))) (q (q (w 0x26f64de8a3a9e6b 0x3c9446c4f379392 0x240c2fd84a50802 0x1b92481cf331e6a) (w 0x390c15382dd09a6 0x33045d04f3991f6 0x249448e88f9094a 0x240c4de8ba1919e)) (q (w 0x3cb425e4cc19392 0x3cee1c188fa9e5b 0x1ecc3d3884507ca 0x240c5d088771476) (w 0x1322422c9c91982 0x277426c8ee3170a 0x211479548778a0e 0x3e42c7858d10ee)))) (q (q (q (w 0x2e161f28dd89207 0x2e864e58f2d1569 0xfc1c182eb15d9 0x30bc17b813895db) (w 0x163c48188ff0bf6 0x119c74f413981f2 0x272449085fb0272 0x252407c858d1206)) (q (w 0x2abc3d941399206 0x4e44a744679476 0x4e648189471206 0x24bc20084a51e49) (w 0x151c2c7890391aa 0x3e447f858d1242 0x37662528f2e9983 0x289274fc1890071))) (q (q (w 0xb2416380a30322 0x3c944684a2587ca 0x3ce2771c547144a 0x2a4c3dd87b70e86) (w 0x3b8c09284a51e76 0xeda092c5470802 0x139c0838cbd02ae 0x31146a647bb82e2)) (q (w 0x35425282a70376 0x49445b88cf123a 0x12c17b85690f76 0x26ca771c5470d3e) (w 0x674792cabb0f4a 0x3cb645888af0542 0x22140dc85011e39 0x28c454d8ab5109e))))) (q (q (q (q (w 0x1e9c4e58b8d1372 0x151c2d1876b0ed2 0x3aa22d1c4a507ca 0x41c2a18cbd02ae) (w 0x12c181817109ce 0x41e34f858d0b1e 0x239c6c489e71171 0x23224f3c8d11c86)) (q (w 0x2aec2d1878313f2 0x279c1f284a51e5a 0x41c2d1c5470b1e 0x1f1415f4a319a52) (w 0xa8419b819d134a 0x23943d287e90e5a 0x28c4467891d1426 0x16340bc858f1dc6))) (q (q (w 0x28923e2c54701f2 0x2a4a4d2c2f70ad2 0x269447083510f66 0x377442988f90802) (w 0x205c44488cb11f6 0x5e42cf858f0f8a 0xd462a380f90b1a 0xdc4286816d0a7d)) (q (w 0x49617e84e7024a 0x151c57689a11169 0x31b23e2c3e50802 0x4943e288af054e) (w 0x3cbc6ec89bd0bde 0xe0c2a3869f0802 0x12940a7873a824b 0x151c092891d1dce)))) (q (q (q (w 0x4e4660858d06a2 0x2e7a092c0f90b1e 0xbf427381051396 0x15c445980d10f66) (w 0xe5420083e50f2a 0x377447c88f70376 0x12c09288cb11f6 0xd442a3858d0b1e)) (q (w 0x49609c80f91982 0x2104176837b1e45 0x217446888e7121a 0x39fa3e2c8231122) (w 0x139c3f784871502 0x34a42d186e71b7a 0x151c34f83e5094a 0x23922d1c58f0f8a))) (q (q (w 0x233c4858a13171e 0x151c2c7858d0b46 0x2f5427f8ef88b47 0x3c7c17683410d82) (w 0x23dc4708d2307ca 0x23ec6ee885311f2 0x168c40b88891196 0x163c2a38351024a)) (q (w 0x3e42c681391982 0x13847608cba824b 0xbac38f4351818a 0xe0c0dd8a9301aa) (w 0x23542008547117a 0x21dc2c78c2f06a2 0x1eca2d1c0f9024a 0x168c47f46c195ae)))))) (q (q (q (q (q (w 0x248407c812510ee 0x3e42c6812510ee 0xbf42708108824b 0x4944a74109818a) (w 0x39541508f248b47 0x3b8c650471f91ea 0x168c0bc84a50e3e 0x24ac48481390b1e)) (q (w 0x24e407c85470b1a 0x21dc4a74139824a 0x49607c81250272 0x4e617580d50e9d) (w 0x26d22d1c125128d 0x22fc17580d502b6 0x39aa0adc901054e 0x378a38fca9f0dce))) (q (q (w 0x4123a7cab5143a 0x14fc04f81671bd2 0x41c3a784fd09ea 0xe0c0ad82fd09ce) (w 0x240402585a30d3e 0xf944ab858f11ae 0x4942c689231262 0xbb479145a381f2)) (q (w 0x24044898ea11d66 0x2274434882f11ae 0x22fc083881791da 0x163c46b8c2f199a) (w 0x1634491893107ca 0x23b419b82a101f2 0x4944ab85a31202 0x168c43b89468b47)))) (q (q (q (w 0x36c4092c0f9024a 0x245c39d8b048b47 0x253a429c8db1c5a 0x5a400545a38b46) (w 0xef435382690896 0x26142d985b5076a 0x69c117823d046a 0x354c5418569058e)) (q (w 0x21de27186a305ee 0x151c444c2d310a5 0x166443b8deb1343 0x26d607c85a3024a) (w 0x13ca35ec5c90d79 0x25ea4dec4470a12 0x28642e9848d0bfe 0xa9c3d98a9f1b7a))) (q (q (w 0x377c49383e51c5a 0xb4c43888a3126a 0x164c2a381251bd6 0x1e424bdc0f9136a) (w 0x15ec4618a7f1c5a 0x2aa24dac9051bbe 0x5a40658de90026 0xed41de8e4702e2)) (q (w 0x18475b82c7046a 0xbdc6a98a830ad2 0x222450ec4e30d46 0x27242d180f90b32) (w 0x28c60928deb12f6 0x314449383e50741 0x28c42c98a8185a6 0x25ee4bd812501f2))))) (q (q (q (q (w 0x3e42cc88771d7d 0x172c5d04a31824a 0x286469587b30b9a 0x2572541c4a507ca) (w 0x164c46f8a31159e 0x3e42fa8a831256 0x2584455883f1212 0x25ec49c84a5024a)) (q (w 0x8dc166497b8b46 0x37e475d4a31846a 0x1312554c95911b6 0x2b5e2838acf89b2) (w 0x8f40d38c1b0d4d 0x10cc225841295db 0x8c423e8c1b0b6a 0x198457682c7189a))) (q (q (w 0x11c2878d7d017e 0x2b5c4b284c50996 0x49407c859909ba 0x8f43308c4c88fb) (w 0x11f404d83ef0bda 0x11f6092859901f2 0xc8475f82d31551 0xef40a8817495db)) (q (w 0x19641638235076a 0x35f457682f70ad2 0x2b5c4b284c50a1e 0x11f42f2809b0792) (w 0x3e4092859909ba 0x3c24208447d92f6 0x29346be49659012 0xdc2526cee5017e)))) (q (q (q (w 0x313474a8e8b1cbe 0x13142878d7d0ad2 0x1a9c0d2842b0cbe 0x4941e48965149a) (w 0x293607c859305f6 0xfb42f684c31809 0x30a473b809b09e6 0xbec2c98125149a)) (q (w 0x119c4904a4d81f2 0x27244a4894f0642 0x29342f2809b15ae 0xbec2c9897b024a) (w 0x3ae2233c0f908fa 0x161c2da8e470462 0xed4134838e88fb 0x46423e8239047e))) (q (q (w 0x2b3208cc4fb109a 0x4942338ea505a6 0x161e72a86be871f 0x1afe7208c33023d) (w 0x17b24bdcdb1129d 0x35e44634a4d88ee 0x1b9c5038dde959b 0x2af44e38a730542)) (q (w 0x37ac73f87ef0fd2 0x24ac2fa8a82940f 0x20fc45589611272 0x24e4541892a94e7) (w 0x2bb641f88ab12c2 0x46423e823f0d7d 0x1434284872109f6 0x1a9c0d18e948233))))))) (q (q (q (q (q (q (w 0x5c06e80cf0142 0x13c46b7816902e2 0x1a8c14781190896 0x3e42c98721024a) (w 0x296473f40dd8a1a 0x258208ccaed1bd6 0x35cc503447d8bea 0x4642a3847d05a6)) (q (w 0x1afe13281ce8233 0x464286896501b9 0x119c27e80f90b26 0xc041c785a3024a) (w 0x3e41c785930232 0x37627e8467024a 0x2584495847d1505 0x383208cc83f1156))) (q (q (w 0x377a2d1c467024a 0x2724692896585a6 0x34a42d1859314e6 0x3e427e80dd1bf6) (w 0x38ca06ec467024a 0x12322d1cea505a6 0x175422f850117fa 0xa8454f8a071b7a)) (q (w 0x23c42a383e506f6 0x24d46ef8927122e 0xb4c6f588371146 0x5c42438c7488bf) (w 0x151c1f289b51b7a 0x2a7a246c935124e 0x123422f4a0787ca 0x25ec5398d2905a6)))) (q (q (q (w 0x117e233812501f2 0x6e419a8c371315 0x2aec3d987370f4a 0x151c2528b8d0ca6) (w 0x24e446f8e550542 0x20fc43c88ab12c2 0xfe406e43359212 0x249c2bd8d3881bb)) (q (w 0x372246c2d318a2 0x4944bd845f0a12 0x37607c838f0b26 0xe3e2838e2115ad) (w 0x49406e80f91b62 0x253c56a8ad688bf 0x100450d87b30f4e 0x117c4b0892b0a8e))) (q (q (w 0x117e07c80dd024a 0x31d44ee814d0b29 0x536283863b084e 0x37422f85931bde) (w 0x37607c812508ce 0x644894427928e 0x17242cc88d710ee 0x352200cc95712a6)) (q (w 0x1a8c32f89bd16e6 0x117e07c8593024a 0x1e1c35a808f0979 0x334c2fc87ef0dba) (w 0x117c4898d3d1b5e 0x2a7c27e854b0a9a 0x21a441784a519ee 0x254c2e482a7113a))))) (q (q (q (q (w 0x642c9892307ca 0x4944808957084e 0x6606e893101f2 0x235c6d18a1d1225) (w 0xc844a385bd0b32 0x254c4ab801912a2 0x3e406e8901024a 0xce45cc8690884f)) (q (w 0x2a8466385bf026e 0x2abc1f287cd0ff2 0x109c2c982fb1246 0x2274434882f1392) (w 0x644a883211262 0x2404092895312ae 0x31da00cc0f901ba 0x22425e85010156))) (q (q (w 0x15740cf84a519ee 0x164c49183e51786 0x1fbc55e878701de 0x20bc07c85c919fe) (w 0x4944a9889d10d2 0x23b406e89571202 0x6606e89310032 0x141c56b814d1c41)) (q (w 0x37400c80f9128e 0x2edc4c98d8a8033 0x151c42940dd8d26 0x3af44884125920a) (w 0x1a54092814d91aa 0x6406e8d65162e 0x16ec452412581f2 0x109e2dd8ab68673)))) (q (q (q (w 0x2f3a22fc3211551 0x119e06e869705ee 0x138c5568d5318bd 0x117c233814d0d2a) (w 0x6406e8599024a 0x1a54126412581f2 0x252c34a8d64849b 0xa9c6ef889f0642)) (q (w 0x249c2a3845f81ba 0x1b9a2bdc0dd120a 0x8ac0bd82a70e12 0x2af41f289b30aba) (w 0x26c42b78a211242 0x1fec55e8ac71e02 0x23fc2fa854712ee 0xac46b2869502f7))) (q (q (w 0x7ac556456f8af6 0x249a0f5c6950a16 0x4942a3859308be 0x6406e890512a6) (w 0x4944a3445f81f2 0x49607c801903d6 0x5ee0e882b102f5 0x117c0928593128e)) (q (w 0x49600c80f903d6 0x30bc480445f9d8a 0x226454189208af7 0x19bc2fa892f1056) (w 0x164c2c789471296 0x117e00c80f908be 0x142c4eb89a309e5 0x10b42504595955a)))))) (q (q (q (q (q (w 0x50c27b85410896 0x2c341b785e9027a 0x1a1453c823f0b2a 0x117c34a850b155a) (w 0x49607c8019024a 0x153c79887fb1cc9 0x1a1a216c3211292 0x14544c98c5f047a)) (q (w 0x232455b88e288bf 0x245c53a8f188943 0x236c482895311e2 0x239c53188e48b7f) (w 0x25e475a463b91da 0x13d4262813b0136 0x1e2428886650992 0x6607c8019024a))) (q (q (w 0x23fc49085471205 0x240452d8956824b 0x33d4758832b024a 0x35a42da85ef0022) (w 0x18c2ec84691b86 0xc7c27e84eb181e 0xd8c545412585ee 0x126420984348e13)) (q (w 0x2d642968b291b4a 0x49427480470e12 0xc7c17b866d1a32 0x2742092cec50032) (w 0x238469188b305c6 0x38446178ddd1196 0xc7e33684e91a52 0x238469189d11165)))) (q (q (q (w 0x34a47088c2f1bba 0x11bc32548538606 0x22965ac852d10ef 0x240e0a581450779) (w 0x49414a8301114a 0x440f341258032 0x185c03a8de9023e 0x13ec320864b04ba)) (q (w 0x14b423b846908de 0x47e00c81250e12 0x47c2bd831f1089 0x47e00c812509fa) (w 0x14b2092c47710ed 0xa540f3c1251206 0x252208fc019023e 0x24bc47588d514ce))) (q (q (w 0xbdc1808852863f 0x47e27e811f05be 0x23fc12985471645 0x2522234c94f125e) (w 0x14b646a89111a62 0x38ba234c469128d 0x11a22bdc3e5094a 0xb2208fc4fd023e)) (q (w 0x11a2429c651133e 0x47e08f86a109fa 0x3ec6f48155076d 0x4ec06540fb8592) (w 0x97430b413b813a 0x11a622186410c96 0x15a4223846b0932 0x13ae275813b0592))))) (q (q (q (q (w 0x111c235846508d1 0x13cc27580fb0ad2 0x6417b866d09ea 0x17bc6a840fb8d42) (w 0xf9450c8dbd0aba 0x12942a386e51336 0x1c140b080e688cb 0x7e44c480d3007a)) (q (w 0x6440cf8751052a 0x2bc61182bf11aa 0x248427488bd062e 0x3a3c28084ff08ca) (w 0x1ecc3f787830e5a 0x2e343738abb0de2 0x107c19b8547094a 0x24bc47f894711d6))) (q (q (w 0x253c41588651132 0x1a841c880190cda 0x33aa20fc11f01f6 0x23546b888490706) (w 0xc044a788ff11d6 0x47c07d841f05be 0xb2c7028efc81f7 0x133a20fc13b0592)) (q (w 0x1b7425c82ad055e 0x1fbc2ff87870dce 0x12942a389f71d5e 0x1d7439d887a855f) (w 0x383c58d4469854e 0x129427a810b054e 0x3ec4888331125e 0x23fc4a789470a8e)))) (q (q (q (w 0x309409840fb823e 0x13ae3738130823f 0x251c4a780fb1b61 0x1d460c889b281f7) (w 0x27dc110879d0625 0x1e9c4f887471536 0xa9c17489990e76 0x3a6c48e85470662)) (q (w 0x208c448890d1172 0x2b1c232479d9262 0x21f445b83830262 0x284a43bc8b5108e) (w 0x1ccc39687b708ca 0x6c43b80af0576 0x22d200dce5d0a8e 0x6c399c2e105ca))) (q (q (w 0x22c425284688037 0x138c694801b11c6 0x151c34f866d09ce 0x211c43e82ae8037) (w 0x2e02157c8b51016 0x17bc362864904da 0x202e4fb8eaf0fe6 0x202c2bdc57b1215)) (q (w 0xba42bd480b854e 0x14bc15782a71016 0x6c20f84f509fa 0x19b427384e30a8e) (w 0x29c391401b8d3e 0x204411083110a9a 0x1d6428084bd151a 0x272c4f887470eba))))))))) (q (q (q (q (q (q (q (q (w 0xf9439d873d0e9e 0xba415384a51332 0x22fc491833106f2 0x139c3ce801b1226) (w 0x6434f866d09c6 0x2fd4232401b81f6 0x151c45b84a5055f 0x12b40df8a148af7)) (q (w 0x1cfc3ae87b70956 0x390a0dfc5470e76 0x6fc16e81b313b2 0x3cec153840101aa) (w 0x208c44888b9123a 0xa9c2bd41bf8092 0xb742b584d48e47 0x1fe41c180d512ee))) (q (q (w 0x1d7c3ae87430ec2 0x15ae2a384a50ca6 0x99432485370775 0x7e40c481cf04ce) (w 0x3b8a29bc29503ee 0x1c8c2b58d29137a 0x12429b8845037e 0x1a7c33684e709c6)) (q (w 0x56a0dfc01901f6 0x24c4491838307ca 0x12429b81bf11ae 0x1a7c33684e709c6) (w 0x2d2a0dfc0fb0032 0x35ec0d883bd047a 0xa540fb81f90312 0x6e0df801a8ad7)))) (q (q (q (w 0x12940dfc2f110d5 0x1e9c3a881f48e9f 0x1e543c888cb0366 0x151c06a8a7f072a) (w 0x139c45980490802 0x1a7c33684e311f2 0x3540dd87948ea3 0x23dc48085371196)) (q (w 0x23e42a384010ea2 0x240447d88b31bba 0x138c27380490036 0x3ec34f80190cda) (w 0x138c273879c8037 0x26644f7873a8ea3 0xc143e2480b9172 0x202a3e2c8fb05fa))) (q (q (w 0x1e7424e853b09fa 0x1a7c74d82a70f8a 0x1d44486833105be 0x279c48e475191f6) (w 0xc041818d290f3b 0x24c43a88d2f05ee 0x151c65f47518d3e 0xe0c15387c5894a)) (q (w 0x139c39182df1017 0x1d4400c869f09c6 0x185a408c0fb0036 0x208e32586490bb6) (w 0x5cc03a807316da 0x150c29d81450e42 0x1c8a422c69f093a 0x1a7c00c88451016))))) (q (q (q (q (w 0xf4471c472385be 0x3fc631880b8872 0x1a7c24e89ed0a76 0x21ac2328ee690d7) (w 0x34a43ae873b0f66 0x129439182fd060a 0x151c3a8869f0032 0x1c8e07d801b1022)) (q (w 0x1d744e48e6b0ce9 0xcc439d873d13e2 0xbf418288169023 0x12944088999117e) (w 0x1c8c4898379054e 0x3ec00d875105be 0x272c4fc88e08e47 0x29fc465879105f6))) (q (q (w 0x20461f28401072a 0x204447c84e31089 0x23dc48080191166 0x232c6bf88f89023) (w 0xc1443588e11a52 0x151c40884e705fa 0x1c8c4808ddd11ee 0x6c3a882df0032)) (q (w 0x1d3c491472381f6 0x204647688d7117e 0x30344678c1d11c9 0x28845618c3f08ca) (w 0x1e443d987c51dee 0x15ec3d2872d0ed2 0x151c2528abb0eba 0x22cc0df88f888cb)))) (q (q (q (w 0x11946ee88e11196 0xc041818d291022 0x1d443918d2f05ee 0x6434f801b05be) (w 0x6fe70f801b81f6 0x245c4618cd911e1 0x1b9c3f785f70b92 0x104a232c4a51a52)) (q (w 0x298421883d508fe 0x13d427d85330af7 0x19b42328019083e 0x138c0df801b0032) (w 0xbec444441f81f6 0x151c0df801b08ca 0x2a5220fc547083e 0x1cf4232c2a705d2))) (q (q (w 0x172419886750fde 0x107c4a98913117e 0xbf42d1441f8036 0x6c00c866d060a) (w 0x168e20f80fb09c6 0x11459c85390875 0x13d4530809f09c6 0x202c21d45f789e6)) (q (w 0x1d462fb87238a66 0x642d189a1008a 0x107c07d84e30036 0x1143a8866c8b47) (w 0x138c63888d7060a 0x172466987f30d8a 0x107c2d189531226 0x107e00d80fb0032)))))) (q (q (q (q (q (w 0xe822d1c2d31369 0xcc415383e50e3e 0x259448b8b03124e 0x107c0df801b05a6) (w 0x23c40c43a18a8e 0xcc41bc8daf0622 0x153466987e90e8a 0x157425e864f0a96)) (q (w 0x1fbc55e87871786 0x33dc669850109fe 0x248c2e484a507ca 0x21a444e89531226) (w 0x6c20f83a1105e 0x6fe00d8ded037e 0xbdc18083031421 0xde600c84e30cda))) (q (q (w 0x3ec0df86a30036 0x151c27385a28743 0x19b418185a2883f 0x6c00c83a1083e) (w 0x151c07d81bf0d46 0xde635183788743 0xa9c19b82e518b5 0x13d409d8e3a883f)) (q (w 0x235c20f88ed137a 0x24c435188bf02b6 0x139c5ce415b8706 0x13f458045a38d46) (w 0x642d18f2b02b6 0x248c1f28953094a 0x3ec00d81bf06f2 0x6c6f683a11262)))) (q (q (q (w 0x19b443588448037 0xaba0adc69f09c6 0xa9c0dfc4a50a8e 0x1a7c0ad892b055f) (w 0x2e5c6ae437992ae 0x242407d801906f2 0x24e425289570a8e 0x1cb419943798036)) (q (w 0x2a2447a833511be 0x19b416f82f70602 0x151c4848d2f09c6 0xabc08c43338d46) (w 0xde435183331256 0x255c48480fb0032 0x22f200dc01b1272 0x2f642da40fb88ca))) (q (q (w 0xba445842af9d2e 0xc1433643338e66 0x139c17e866c866b 0xe86273833486f3) (w 0x265238fc4e91a9d 0x1e7a3a8c0af05ca 0x12b454b47c588c2 0x17bc50686909017)) (q (w 0x264c50482910c86 0x2c5240bc9c90a2e 0x205c49748198d26 0x3743498819185e) (w 0x34a400c88ff0706 0x127a40bc01b01ba 0x251a40cc64b16d2 0x8dc40c431f863e))))) (q (q (q (q (w 0x145c4c98a090d0e 0x1b7c55648198a2a 0x6c34988170a16 0x19b421781f88dbf) (w 0x34457d8af8885f 0x7a40c780350142 0x10bc16f8663086e 0x13c4617864b130a)) (q (w 0x33c47f83830b6a 0x104c11d832b0a2e 0x142c40c823716d2 0x261472880dd1a52) (w 0x175c34389930462 0xd2067c693112e 0x16d40c784f10142 0x19b421b80f701fa))) (q (q (w 0x33c5a084e9039a 0x190c303823b1ca2 0x206411b8b690826 0x264c11889850a16) (w 0x175c3498687112e 0x28600d80190dbe 0x12943ae87f91be5 0x34a447f892f0706)) (q (w 0x12ea067c9c90142 0x25dc3fd87871cc6 0x23fc6fa8321094a 0x117c62f842308ce) (w 0x145427e80a1019e 0x6a07bc01b1326 0xdba07bc0f7162a 0x1a1411f85950c62)))) (q (q (q (w 0x3dc28581eb155a 0x1a5406740f78036 0x2442067c01b01ee 0x25dc3fd873d01f6) (w 0x1a5c47f832101f7 0x3dc00d80a10d2a 0x7ae23f843883d3 0xb220bdc17b0859)) (q (w 0x1fec49787870ee6 0x23fc17e832112ee 0x13f434080cf03d2 0x6c07b86950142) (w 0x10be23585e8885b 0x117e48684651171 0x3aec2a78e2d0ff1 0x15ea28bc90512b2))) (q (q (w 0x15ee27484f31a36 0xc8428b842d02f6 0x1a5c34a81e9019e 0x6400d80a101ee) (w 0x3de4e4875c819f 0x12940bdc2a70ff2 0x33c480893112ee 0x251a067c0a10642)) (q (w 0x1fec25286e70a8e 0x23fc1c1892f1be6 0x10b605081e99a52 0x23fc4a385f501f5) (w 0x33c58b80a11296 0x1bc72d40fb8036 0x8bc0d389850b66 0x19f416482c7016e))))))) (q (q (q (q (q (q (w 0xbf42bd89930d02 0x642168d6501f6 0x3ee06780a10036 0x1fec5638ad30add) (w 0x252c47f85f512ee 0x6c06780fb03d2 0x6c12689470142 0x28604782008037)) (q (w 0xe7a067c01b1299 0x344207dc07d00fe 0x8fc65241e985fe 0xe7e1e9844e849b) (w 0x13121e9c4c307e1 0xe4419943f18a22 0x10b61508e8c8667 0x3ad2089c28f0225))) (q (q (w 0x194599444f8986 0x15be0328eea8a2f 0x64a2bdc3891db5 0x84c4c641938562) (w 0x18c60328d768b2b 0x34ca340c6a11a5d 0x1a0c6ca45ad8b5a 0x5e00780168d07)) (q (w 0x9fa36fc2ed1905 0x9342cb427f80fe 0x41e08385a28b2f 0x3bfa298c5310e45) (w 0xc4011472380c2 0x1dce08e88668047 0x15aa40bcb5f00cd 0x35c6e2456b8d4a)))) (q (q (q (w 0x2c3c6c5481985ae 0x189a422c699176e 0x1a0c5a1436386c6 0x1a0e14f87508c4f) (w 0xc3a3a8cc2b1951 0x1f0c372430f8b7a 0x219e2c786428b7b 0x1fb2435c4710945)) (q (w 0x343ee4877801a 0x21da444c00b001e 0x20e243bc00b001e 0x29da481c30309d2) (w 0x2c1c321496592da 0x1dbc210496d8c92 0x219e14588668edf 0x15ae180856b1061))) (q (q (w 0x240c2c7804b1979 0x168c0b8830309ce 0x26362718c5292f7 0xcd2183c3070cd9) (w 0x8c63f43358b1e 0xc042c9866c8047 0x32c42e1843e932b 0x1d7455c88528b87)) (q (w 0x119a429c9cb13e2 0x2f842e14467962e 0x17c44cd87c3048e 0x9640e742478b76) (w 0x32f24cfc1f903ea 0xdfc79b49a189ce 0x24c44868f33123a 0xdfc17084ea936b))))) (q (q (q (q (w 0x17bc5bf44eb853e 0x22642758910937b 0x12942a3882b10ca 0x23ac4a7892f128e) (w 0x1a4c5a38c9e93a3 0x7924e8c0cf13a2 0x351c47a49d9889a 0x1de434249dd91da)) (q (w 0xdfc17088188ef3 0x2f9452349e7853e 0x151c25289c293db 0x1fec1bf8df293df) (w 0x251c49789d113de 0x13aa4e8c8eb1222 0x8e14f82e10046 0x15424f7c1150651))) (q (q (w 0x9cc1ce45518806 0x454142437d86fa 0x205a142ccab00ce 0x6a44c98cf30bba) (w 0x8f47308d90873b 0xb1a1cec39d035a 0x35941ce88178cba 0x346460d439d86b6)) (q (w 0x27e45268cce93f3 0xc6c22386e093f3 0x4741138aeb09f6 0x17b452689a68637) (w 0x1b8418d86128dc3 0x6a44fc86a7023a 0xc8a309c0cf05f6 0x3bec11e823b1cc2)))) (q (q (q (w 0x184e0678613035a 0x27e4353811d09f5 0x28366558357088e 0x185405d8dc300cd) (w 0x27e403a806d1ab2 0xc941058211071a 0xb3417e813b064e 0xe743098a0d058e)) (q (w 0x2eaa1cec0cf13a2 0x4544bc8eb11cc2 0xd6c659842b064e 0xe746e982130022) (w 0x332a1cec0cf13a2 0x184e77d81ad0476 0x474655844709f5 0x2ca40318f0e93f3))) (q (q (w 0x253a506c00f071a 0x1d40f24a118cee 0x27441ce80cf141a 0x8446e04a0d889a) (w 0x28343f14a138c0e 0x33c4e8839d1426 0xb1418d8cca941b 0x162218dc0750ee6)) (q (w 0x2c4ce8325049a 0x28422c4c11d071a 0x284655887870fde 0x111c6fe84fd125e) (w 0x32b4051832b0bb2 0x1d418d87730846 0xbec0ca8a0d0b12 0x27441ce8a1301ba)))))) (q (q (q (q (q (w 0x22a44684195819e 0x13f45088931121a 0xcac54e8cc30bde 0x32b41638065088e) (w 0x1d43b980bb0146 0x356218dca130b12 0x21541928297114a 0xc6c32e89f90cc2)) (q (w 0x184c03a87730176 0x654506811d0b12 0xe7406e80cf1426 0x2f24655419593a2) (w 0x1814006811b064e 0xc6e1098a131b82 0x33c4e8839d032a 0xa145978cf2832b))) (q (q (w 0xd6c21181a91326 0x5344a5439d819e 0x6541ce814d928e 0x5321cecdd313a2) (w 0x2744067835b0856 0x1ad20a6cdd3073a 0x32443bb439d8556 0x1ad41df87e28b13)) (q (w 0x1b4421e8cc30856 0x169427e84ff0656 0x19cc33a8cdb102a 0xaac15489f10f7e) (w 0x170434887670ff2 0x25244a7837f0bf6 0x20ac43288991222 0x65425289c9019e)))) (q (q (q (w 0x251c4e8814d01ba 0x14b44a340dd925e 0x37606e8195029b 0x12e415582a9099d) (w 0x374a0cac7870dce 0x5d225cc0dd162e 0x24841de838b1682 0xc7c54183010b2e)) (q (w 0x20ac44c894b0106 0x264c11c8947125e 0x290c1aa8d091496 0x374067866f0d2e) (w 0x3422041cdd30972 0x119c6e941758c4e 0x1fea041c0dd0106 0x176c2b7431f9386))) (q (q (w 0x1f8c11382130346 0xc040f3899d199e 0x294435082950b1e 0x302c13f81dc83cf) (w 0x35c40ce82e30372 0x1ecc3d281e711aa 0xa7c3ae8abb0e2e 0x23ac432894f0a8e)) (q (w 0x18641c880cf094a 0x24bc04180dd14a2 0xd1c5c44355928e 0x340c0568ab309aa) (w 0x22f422a82e501aa 0x1e0c48189ad062e 0x1cec3c887c30e6e 0x1b943298abb1242))))) (q (q (q (q (w 0x170414f8d2d1872 0x22644a4894f0bf6 0x272425288eb1056 0x3740418a51125e) (w 0x289218bc94706aa 0x79c77d43558a8e 0x2ddc481813b064e 0x115617b834f0592)) (q (w 0x2692233cb791df5 0x11540d6892100ca 0x2ddc041831b03ce 0x33c25280dd062e) (w 0x34b4481892083cf 0xc9c2fd85c10276 0x151c0f384671292 0x15ec5bb8a51129e))) (q (q (w 0xd3c16480830d42 0xc5c06e82f7019e 0xc8a041c947125e 0x308433b40cf9df6) (w 0x79e1a1877881bb 0x7da18bc23f06e9 0xb8453e434384ba 0x2334533891488ab)) (q (w 0x2322233c91311c6 0x236225cc2e105ce 0x235a267c9511152 0x2a8a213c953084e) (w 0x349c27a452d9c6e 0x2ed414d456f89f6 0xb5c5cd8d348b2f 0x189e79089048c27)))) (q (q (q (w 0x10e421b846d0945 0x200c70c8e1c8947 0x170470c46618d22 0x28fc4d447678ce6) (w 0x24ac4ae89b30ee7 0x6c60d8899e8eef 0x23ba3f1c28b03ed 0xf9407448038b82)) (q (w 0x233a452c9391256 0x24be4918f351152 0x192c320825d052d 0x26a651e8326934b) (w 0x237a4d6cbe312ad 0x270e484891b160a 0x7da0bac69702e9 0x139c0b949d1839e))) (q (q (w 0x268c2a0853b1cea 0x34241af8d8308e2 0x1a542858aad0ef2 0x1cc03a89d886bf) (w 0x2bac767806c8ef3 0x255a4ecc7790236 0xb8406e41198232 0xc8440d49f9853e)) (q (w 0x2b1c4e38e271037 0xc9a506c7ef0fd2 0x2846730820b049a 0x28446fd8a0d0ce5) (w 0x1c846538e1f0232 0x46c27a84fd0a12 0x244a50dc08306be 0x39642084a1d9d06)))))))) (q (q (q (q (q (q (w 0x14241fc884d1012 0xfe6353844d199e 0x2d8a51ecedd1da5 0x11346678721049a) (w 0x210c11d8c10947f 0x89c1fc800d0b2a 0x290e4ce84f316e6 0x329c12684f10b69)) (q (w 0x16b442644f19e1a 0x1cd41c68e611422 0x1424390820b09e2 0xb4c4ac4a4b9486) (w 0x13cc21e85a512a2 0x1fe433987bf09fa 0xc8451e8e35141a 0x4645258dfb1392))) (q (q (w 0x20c1af8a1b1c3e 0x22fc16988c2941b 0x286e14f8d02917f 0x1c8442a8b3107f1) (w 0x16e42f78b4c87f3 0x5c1bb8e611c8a 0x36141fc838b0712 0x46427e85090e42)) (q (w 0x46c52143f99c3e 0x20c1af83f909ea 0x1240fc43f9941a 0x248c14f8a069487) (w 0x27246fd8a8111da 0x139c29f4a07894a 0x39e2525c6a302e2 0x292c09d8a07069e)))) (q (q (q (w 0x4641fc8a0d09ea 0x281e041835f1c3e 0x168c5bb848d1021 0x364c19185991df6) (w 0x1fa44e38e3506ee 0x13f42848d850ce6 0x37ec08c8321140e 0x283435183f91c3e)) (q (w 0x79a08cc08306be 0xc0c3dd41e78d2a 0x5041de43f98d46 0xc0c0b889a0891b) (w 0x46608c801a8f77 0x21dc3ec8cd90db5 0x4ca4d0c7e71a2e 0x21dc68587d91a42))) (q (q (w 0x29ea503c7e71112 0x283665583590936 0x8341018af300dd 0x3bcc27a420d933a) (w 0x58c6184a598a82 0x2bac0acc0db02b2 0x163c1d08ca302c7 0x231a52dc11b0d3e)) (q (w 0x298e49c88f50d06 0x35420083e51625 0x29ce45888e511da 0x1294539829f150d) (w 0x239c59b8afe94e7 0x6cc5318a73121a 0x8ec33681f305be 0x121c29785ef0656))))) (q (q (q (q (w 0x82c4118643064e 0x13d46b184fd0522 0x163c1d080491946 0xddc08d80750d3e) (w 0x2436041811914b6 0x46448685db1ac5 0xc5c193490d8106 0x1c8414886430466)) (q (w 0x328c34f8c950a1a 0x243430b811b0b1e 0x243608c808300ea 0x2da411983170645) (w 0x296428687210522 0x24341c689a1092a 0x1a7c2c783a11946 0x208a486c0830232))) (q (q (w 0x13d4390852f0522 0x28924d0c0750236 0x1f5c5068547094a 0x1c8457987ed0fba) (w 0x2bac58581a9034a 0xbec33689a1071a 0x163c1d08ca3121a 0x1f5e04181190d3e)) (q (w 0xc8c0f981150505 0x1dc1318beb0652 0x329c27a47dd80e6 0x19c18b859c8fdb) (w 0x219c5a487ed022a 0x328c145858f0fba 0x1a7c2c783a10092 0x167608c87d70106)))) (q (q (q (w 0x1f7639082270bd5 0x219c5a481f3047a 0x328c2ce87351b7e 0x1a7c2c783a10092) (w 0x1f5c14580730106 0x1c84579459d8232 0x70c0d48aeb00de 0xbec0fb81f91b7e)) (q (w 0x1f5c039828b0b3a 0x163c1d080491946 0x70e04181190d3e 0x1b6c5ac86df0fbd) (w 0x1f9c007800d1a16 0x1fb408d81150266 0x369c5a48643092a 0x1d44ec86168b3b))) (q (q (w 0x1f9c4548d0a8faf 0x9346cb48678266 0x2da429d890d8e42 0x17bc3eb8867092a) (w 0xc8a4d0caeb0b3a 0x283614b822d046e 0x17bc56f49a19342 0x2d6419582370c86)) (q (w 0x1c840668ae910aa 0x40c27e85090a1a 0x46c0b3815709ea 0x26841bb838d00ea) (w 0xc2c34f84e7114a 0x12c08c80831946 0x1d3c36d49a18386 0x1f64099888910ee)))))) (q (q (q (q (w 0x237c3a788c6944b 0x296e49c892b11ea 0x12545b4890d14b1 0x16742f787d710ce) (w 0xc9a2cecaeb141a 0x208c30b85af046e 0x13ec390852f1b4e 0xe3403a811b09ea)) (q (w 0x1a7c4d083070b3a 0x70c08c80831946 0x2bd411e8eb08b3b 0x190c6558f0f0bd6) (w 0x32c28b48239692 0x181452c8af50e42 0x1f5c503849516d2 0x328c5758a0d1046))) (q (q (w 0x1a7c2ce83790386 0x1f7228bc0830232 0x32ac1938d450466 0x21523eecda70936) (w 0x1b416087211956 0x1de418d83f51ab2 0x1d408d87dd0c2e 0x1a7c2ce8517071a)) (q (w 0x70c08c80831946 0xfd6497890a8583 0x59c31c8509194d 0x564041811b09ce) (w 0x328c57582c10236 0x2d620acc1190106 0x103c6f345178e46 0x26ac00a800d0b3b)))) (q (q (w 0x139c29d463996a6 0x18e4191472394b2 0x191c28b8af5062e 0x36f23bcc0830d3e) (w 0x1b6c2a383e5053e 0x125444488771a16 0x1de60418779090e 0x1de23eec5c11555)) (q (w 0x328c0e18159141a 0x2ad20acc0830232 0x2e143bcc7ad0d86 0x18141fa89b507ca) (w 0x1c8c27e88a510ce 0x5642f7862b0fae 0x70c160830b0d3e 0x56604181191946)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,576949579622248330799219122329),(3,11806208974138999431207),(4,11363464596172608692259),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,9298240003517845979294),(12,128108541468858),(13,1121522765751025850),(17,6287856493274704590360276205879300),(18,229254751756307),(19,37782916652445147639250992),(20,71953004475806366127747357286844481577),(21,106663500726279),(26,106663500726409),(27,106663500767381),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(44,15089778950057228369924),(45,1139541013624791229),(46,13577312604387119996969),(47,77379554426964892377849881),(51,13691617436),(53,222654191763462),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,131954281685163),(65,1121522766086627540),(66,279797420867366041439740936196),(67,12080996517),(68,12544348966810664149065),(76,126033542186047456325828627),(77,129758010237125),(79,1269911),(80,52178243255081260601996605983754985491),(86,93091900048575593386844185),(89,10182836931263069331474),(90,10182981046451145187346),(100,810733705035423890),(101,954848893111279762),(102,954862087519248530),(103,855787295844139173),(109,10201784466),(110,37782326334113491792052244),(111,10604437650),(116,76170812948735844625711162),(119,131952670105653),(123,1878129702909657138),(124,136355080093915),(125,1441187618913452049),(131,1121528813467476121),(132,9187437914945064476808),(137,7121258459103539544200),(140,9187559539076461396168),(143,170151984695592949331189513733565575118852),(146,9445818460807668277424),(147,123156577083445),(151,11806208975238511067165),(152,8518921538190855140360151659233284),(153,927837192025522216),(156,1950086129193893913),(157,116558635663509),(166,1053968771675848872),(167,229254751731771),(169,990912328102043799),(172,41376886865296164083327063449528598702),(173,616566985905076360132823687360),(175,158331889221656),(176,158333969637404),(177,41875245951661444279258393243238482072),(185,864779649745649816),(186,1139547607875961019),(187,1008911880453079196),(188,8892389117548641870029),(189,1725007315579060283),(192,188022193176598),(195,1139531116745236628),(198,15436439719),(201,131945355190313),(202,1042465502581863159758189543428),(204,155033018785815),(208,10773132750418941878306),(213,98967523492005),(214,94569275629730),(215,98967322140834),(216,574473698252256850358123643016),(218,170428664717347),(220,196819493969961),(223,77380144830871539288711218),(224,10847144907794660253730),(225,616563660879375995447144833193),(228,8523323606392395554974),(229,126455112851618),(230,126455515512999),(231,126455515504802),(233,115763502530046219839840368),(242,8080601756871784095918),(243,9335174026811965923515),(244,70125113998057619821199513),(245,70125667467950870230540424),(246,101716705083529),(247,954852741670437013),(256,6369414459848786694579663816376346),(262,990912327095541931),(263,72846082585455016682102953),(268,25692219556204164505796614),(272,114859537981652103437107245),(275,1058466873409495212),(291,1052283189495044496207577743366),(292,210014304608303),(294,15906611389),(297,14020534407901389758556),(314,96718677547956825762406441),(315,846776247090651289),(317,11215908654132681343016),(318,11216124826914795126824),(319,4132358929828213522438),(320,11216124835161333661736),(321,9298023808193998921884),(322,70730241040197231972810914),(331,864788446912544936),(332,1080961229026328744),(333,594281343638898662748470952072),(334,1080969475564880040),(343,1062978718233215141),(346,102761830983068566870712357),(352,5050894465008809608628966144827566),(359,13135613073079688339529),(361,8389533799),(387,633900564306647844700418277528),(390,8744621485983115149468),(391,948299853193923863182257569851),(395,9298226471827102138524),(396,231453774725143),(397,8892389109849510027427),(399,210563054059573),(400,131957100691567),(409,98966247579705),(410,9445854494552153727129),(412,508965586127536169),(417,72241877839982844467003528),(421,1541621604640814286542195166150660),(422,8892407134146174615712),(424,9187528007831352942745),(426,56826302738914859434000457),(431,1139547610023682235),(433,106115020071065),(440,76171108344352201986490524),(444,9445854489604955480217),(446,11806425149669892284448),(450,210014304690223),(455,1121520016971964616),(457,1139531115335614620),(458,3800398614490148839449),(462,14647012060140618694660),(463,119860593516741),(464,9445854489604955381913),(466,8302007725050973118649),(480,15496328000625061617717),(482,1013430327178862740),(484,986405429537317021),(485,1468229560260165703),(487,126034132625999394608021571),(489,995405482033348757),(496,1711436583582212125),(504,1139531116745236676),(505,112163609419970),(506,8634112164374414426184),(507,116561924366530),(508,9187491964739004866696),(510,188021387845654),(511,180326819766289),(514,1711436585461309493),(518,13624737991),(519,126457260597442),(520,126457663258823),(521,126457663250626),(527,4612068861783069597721),(529,1121499673456353444),(531,911196412949475699200350797889),(532,986399931912011934),(533,1121499673456353443),(534,11585118260682169860122),(535,1080994218401947820),(551,8634062631925674623125),(554,1396151622773940246),(557,1139539913106489500),(559,11437936194384242049083),(562,170428664864793),(563,70730646814519808890675264),(564,441397847821606937),(574,1135039055815106663),(581,184723389907016),(582,77378373745326615895974037),(591,1008921229322191048),(592,911181903994965917928767979572),(593,594281344819634416248291901576),(595,126034132639500296744484900),(602,77378779596215884910551200),(604,98967321321529),(608,123159128162462),(615,8634112146776724947009),(629,309514631529484418341838831620),(632,71032546349640524968190122),(641,28110624701342274331738116),(651,8892398125847408238779),(659,1135030266232520916),(660,131957436268774),(662,58830784872510),(664,77682044212921552598540424),(667,42540184500305487750550506350929322120),(680,196819964190787),(681,231452701147158),(692,112163139592373),(693,616566985905053824539883282568),(695,1053962723153952922),(697,495452588557713446),(699,995415928467857573),(701,9445854468161928601775),(707,343040519089441821136896232587813790253159),(708,126042728822244142819098628),(714,71637525696214962529476771),(715,4868352771321393406830600757952648),(717,8080592741425252499626),(718,596759038508336060572836102338),(720,219904204824594),(721,1121523865665151129),(726,71637525768281353465749659),(734,199567937781810),(735,72544035543945051993604208),(737,896376195015921076910032592962),(738,195720250826797),(744,14021182889409192509485),(752,2974053),(754,138554573168874),(755,130857655681133),(763,42706500259053920106293932433666810009),(776,112161730027669),(777,11437846119086717026326),(786,1139541563380416668),(787,93700606493222621519609968),(788,118486831746674119514849304),(792,1153060604975882388),(796,328071751052169781551280021758360547475612),(797,69521056948147319164600372),(809,237501088940082),(816,63478344738371631012564065437562404926),(819,77380144655277889911382176),(832,9187564039926839845057),(833,382840057213919257),(851,9298240003517040574610),(854,14351864145614343290884),(855,9445746396615688069277),(856,14499438098204019703812),(857,1769969080590188548),(858,14647012050793696116740),(859,14942159955973048942596),(860,14794631044877875544068),(861,224853215019014),(862,563012083211010128),(863,126456656355490),(864,888906238059916586306639380516),(865,3514709),(866,3547457),(867,229253677752355),(870,14315015698961427202052),(871,1541621601013594069809542570573828),(872,14610163604140780027908),(873,64080005230593712703373458),(874,14942204997467551956996),(875,124824616366432827151122451),(876,213858098741254),(877,927840490963058740),(878,217706389438470),(879,481941789339983913),(880,9298240007367009075354),(881,869297544769216676),(882,233103042428978),(883,231453774987314),(885,3252501),(889,3449113),(890,3121467),(891,3514649),(892,3547417),(893,1153060609002791125),(894,3219739),(899,93090424349585941761245209),(900,995401632870473885),(901,3219749),(902,1541591888941272553707278082113540),(903,210019607330926),(904,3252519),(908,3449129),(909,3481897),(910,3547433),(911,9187383865151929393300),(912,123709890977964),(913,77380439947315851673862336),(916,208915598319661),(919,3416373),(920,3449141),(921,105563317280821),(922,131404525985950),(923,3547445),(924,2924855),(926,3449143),(928,9298023808193998979221),(929,3547447),(930,3383611),(931,3416379),(933,3547451),(934,2629941),(935,382846104058011673),(936,960756323050513458860092686340),(937,106663500726277),(941,3984938119419493163028),(942,229254751731762),(943,235302065684530),(944,3514711),(945,3219787),(946,3187015),(947,14020579443897260810332),(950,3481929),(951,1400663469476839432),(953,196270007050278),(954,3219805),(955,5111746636509472741989742211809316),(956,196269000269892),(960,812122518387698581976068980742),(962,11363464597822077575204),(963,3449173),(964,140754468692181),(965,1441187618846318624),(966,2793753),(967,227054654636054),(969,3449175),(970,3800470677032324612118),(971,106663500726289),(973,9334926305739763105938),(974,524947029589566522858597417010),(975,37480131844748977207640068),(976,119859787874450),(977,213307940339721),(979,3416421),(980,1139543212782231701),(981,495455339551440964),(984,231452701007907),(986,1896075923175522345),(987,3481959),(989,9187491964736991600776),(990,3383659),(991,3416427),(993,3481963),(994,37480131813223779816046596),(995,77380144857966264442429647),(1000,3481969),(1001,170428463489049),(1002,242661032745497172557686931464),(1003,623994021604042299333290606751),(1004,927837191354384408),(1005,93090424349583742737989661),(1006,1053947874310463551),(1007,1053948976305422442),(1008,136352462291090),(1009,72846340749790159054356616),(1010,1135013769598091388),(1011,927847088032825408),(1013,9445818463005819003055),(1014,986400481332387994),(1018,3137905),(1019,8892389116999288537254),(1024,130857655943341),(1025,1053941277240696884),(1026,8892393622247378018491),(1027,25692699261632521009700884),(1028,1058466322244468931),(1029,1751945887061426180),(1030,14647174186978827886626),(1031,72846082657525256110481568),(1032,69520614136210963471056981),(1033,1387207645035118597),(1034,208915598417965),(1035,1157562006049824932),(1036,767553956632040318834944638980),(1037,1720507014756220993),(1038,831994842449396930543895257113),(1040,1062978720179380399),(1042,11806208975238511042597),(1044,96718677547956825762471984),(1046,4612100382032457539620),(1048,1121528812863496361),(1050,2398346977998698528809),(1052,9187564034978299257016),(1054,9187564039926101582008),(1056,1387144423317872681),(1057,1062978717293699247),(1058,139104395993269),(1060,11363757331797856657449),(1061,170980971003954),(1062,9298240007917838893258),(1064,37782916629923850497703956),(1065,1032497610029993780726429556818),(1066,8670956106328527184019),(1068,76171182144862936817508547),(1069,1071986469458288813),(1071,14630977559),(1073,92369177813049),(1077,1080994217730908366),(1079,131957099831405),(1081,195720318378052),(1085,170428664791065),(1087,8043739782374401204373),(1089,89462576903015238763577379),(1091,123159329726664),(1092,927851486079336520),(1095,128656686538949),(1097,267415602438437107638873694244),(1099,1153060609002922204),(1101,231454580465705),(1103,4058747620859293802546),(1106,623991300856779805872350003258),(1108,60480052273193),(1110,117269973957713831009583108),(1119,1080990364607684632),(1153,1121528811856863385),(1202,4612172457770383482905),(1203,828761848581218452),(1204,972894630655205523),(1205,7121298999197035692195),(1206,633898146676441619514552549552),(1207,215507366182918),(1208,19948973277228446670438404),(1209,1711436585125814325),(1210,1711436585461358645),(1211,25636487227),(1212,139104127639708),(1213,9187564039925564424345),(1214,3383607),(1215,4888637661037360248950815649743044),(1216,188186834760201105790816354310),(1217,72846303896839356083912840),(1218,1062978719374139562),(1219,1612350796187099177),(1220,14499483139698522718212),(1221,22971287871306513439047684),(1222,77380440019376194557911200),(1223,1071985916615409820),(1224,1139541013624758459),(1225,139103053766828),(1226,9445854480807251943593),(1227,11437445230550160130089),(1228,1396149973103820825),(1229,3481957),(1230,120960977428627),(1231,70126183868677649702600840),(1233,140754468577483),(1234,633898146602654634422681567400),(1235,1067474072664383642),(1236,103366643802266),(1237,130305752391836),(1238,107603696140611235883851812),(1239,1630365194897940522),(1240,13208904701251989389396),(1241,1603335349118509092),(1242,8634112170972021260372),(1243,128651249950725),(1244,3383655),(1245,11363757331797856657444),(1246,1058450378587398255),(1247,3514697),(1248,986400480124199067),(1249,93701049043940304965566567),(1250,195719982514212),(1251,3383679),(1252,15705358435),(1253,3416405),(1254,71335294308875746953150634),(1255,579420018833505913784975048760),(1256,574473698252238837059125788808),(1257,2924885),(1258,1607831801718931476),(1259,139101912703165),(1260,9298217479471321538719),(1261,75264524646595421894131848),(1262,1135039062929211444),(1263,16926806320162710613032968),(1264,77380144655277889508679840),(1265,29622077164319030540410921),(1266,2548021),(1267,93695551346686258298617860),(1268,1139516820946329748),(1269,3383639),(1270,34156213174254879254159401),(1271,986392784549527709),(1272,3416445),(1273,139104395894977),(1274,31132865413871204544430121),(1275,1711436584052072507),(1276,4612100385331260858388),(1277,22817710085),(1278,1724940787072729136),(1279,1139515171880214682),(1280,77380144655278989221634208),(1281,990910679573176521),(1282,1013428677710029001),(1284,139104396091548),(1285,1607825203843858440),(1286,7084405511049885106344),(1287,113262516822174),(1288,4868360206216254105591634369814682),(1289,8892389109849510027439),(1290,196819494158374),(1291,196819494182950),(1292,196819964190793),(1293,1387155418501259289),(1294,1080990367292039232),(1295,1387139475112747028),(1296,23891599365),(1297,8117553799512148312216),(1298,524948843716219763045260574872),(1299,92362533806097),(1300,1153060608667197621),(1301,3137893),(1302,1153060607593291957),(1303,208915598811228),(1304,99517682000020),(1305,68010047216050380687458440),(1306,11585118262331840045082),(1307,139103993340097),(1308,1711436585461358651),(1309,1612349146651181129),(1310,1080990367292039231),(1311,8670983144969258639547),(1312,851281496790900884),(1313,70125077064037075755761816),(1314,1860043277530087462),(1315,1603340847884443689),(1316,1724938037488025636),(1317,1121520017038909593),(1318,1135039063399309484),(1319,210564866211932),(1320,139104395944129),(1321,121510263562434),(1322,1067481769648562348),(1323,113261375897751),(1325,76170148956027783652507772),(1326,136355617038435),(1327,1153060609002741948),(1328,14228742341),(1329,76170148865940394988781628),(1330,196271215050844),(1331,481941790682161193),(1332,4612172463818167459913),(1333,11363464596172608577555),(1334,1711436584052072501),(1335,208915598762076),(1336,103366643761215),(1339,1531274456545533977),(1343,188021991850009),(1345,307043285955926035161032032260),(1346,9150666053127594803268),(1347,495430047629721638),(1350,208915598762044),(1351,2547993),(1352,11474127033020337799176),(1353,1612345298024710185),(1356,180324806451208),(1358,8892402629446632571036),(1359,486442641329258546),(1362,486442641329111076),(1363,210563725279268),(1367,1878102211830980715),(1370,186923151433796),(1371,13577312605488510672937),(1373,227055728476210),(1374,3449189),(1375,2810167),(1376,11584848046354197815322),(1377,180335343632401),(1378,242661940067096226279310377001),(1379,3449191),(1380,3137895),(1381,3137847),(1382,102767992781118716714647644),(1383,1121520017039073476),(1384,1612349146651181097),(1386,13135131245652913725538),(1387,1121520016971964612),(1388,1387144423384981540),(1389,8892402629444485013660),(1390,15975132595802635272200),(1391,563010432735363132),(1392,72544257098552912425738442),(1393,563012083210747952),(1394,508967238280806459),(1395,13135054675108634132578),(1396,8634062628077853696147),(1397,1135027515372822675),(1399,1603343596931948585),(1400,210014103412795),(1401,990912327632511148),(1402,138554371817629),(1403,1058449279075852442),(1406,563009331411722262),(1407,563000535318700054),(1412,1139540462862295213),(1415,139103322218668),(1416,139103053717676),(1419,1139547610694770881),(1420,131957302050973),(1421,172627352576026),(1422,1071985916682657962),(1423,4612194985665668710460),(1424,4612194985665668546608),(1426,1085498367852257482),(1427,72846562326919315621159088),(1428,1085496717511090332),(1429,1630397080936497259),(1430,68010157896526370098634902),(1432,1058450378654703779),(1434,229256563884092),(1436,9187383865151929393302),(1437,855787295844130979),(1438,60755311598650549368701076),(1439,131403384914083),(1440,1153058407294771353),(1442,104466155388989),(1444,9445818464106941358256),(1446,563010433809350718),(1447,1878060424416108612),(1448,11363613216609780801565),(1450,8707732500335073534116),(1451,1153060608599883932),(1452,132507057873052),(1453,9445818456959310471328),(1454,15532428756830967447588),(1456,65289410679062857581273236),(1457,1062978718233223341),(1458,8781708645408662216902),(1459,990912327766728876),(1460,9445818463007429746864),(1461,77378373745326615895974041),(1463,614091105568206139407254225089),(1464,9445872500154771710139),(1465,129207382008015),(1466,65289410679062857581273238),(1467,1121502422638174372),(1469,1612350796187099209),(1470,959372835851509917),(1471,1071985916682657955),(1473,1396149973305196582),(1474,881484038617951225741583229001),(1475,1531274456545771597),(1477,1153060608600146113),(1480,119860593279134),(1481,990912326625591445),(1482,1153060608600088769),(1485,170428262187030),(1489,9187325324954648723604),(1490,75263786578667493039292573),(1491,1032507282617020698194937790505),(1492,8485961682852914757660),(1494,210014305083451),(1495,900818887225417780),(1496,1603340845535633449),(1497,8154442768665032343698),(1498,113261375971486),(1500,11363577187812761837597),(1501,231453775011890),(1502,1071986469458256035),(1503,11843079942089057124372),(1504,1080990367291924544),(1505,1603340846676647972),(1506,7708093141925606582600031508324402),(1507,94908794393463229698760754),(1509,990909029500231833),(1510,8302021238597761564821),(1511,77380587588830130597200053),(1512,16644915299),(1513,8302021240249243828376),(1515,102266125508775),(1516,102266259726501),(1517,72544293987523164418539701),(1518,15532644931812305838116),(1519,118761551200349),(1523,1080990366486618164),(1524,128654940856372),(1525,131405465313438),(1526,8744810636617775857818),(1527,13208904707849059156066),(1528,626470505776470891033460605081),(1529,1711436585125978189),(1531,9445746394416463519904),(1532,10404346492679451009045),(1533,136355147202671),(1535,77380144848956864553558189),(1536,196271215050812),(1537,10182981076687983411221),(1539,756688304107593768),(1540,208915598368813),(1545,98966449619093),(1546,10920724722354997215240),(1547,104466155413658),(1548,1396148323836379161),(1551,8080633278769634050200),(1554,15532428756830967447572),(1555,8892402629445357707420),(1556,13624737989),(1557,1711436585461309485),(1558,1711436583582261277),(1559,123157383282747),(1562,8707921669113622519971),(1565,2656538325392247824390),(1566,210014305083454),(1567,22951903239),(1568,1153060607929000124),(1569,25691961333322777471893523),(1570,170980635459634),(1571,1139534415280119956),(1572,130305551278274),(1573,1603343596932210761),(1574,1067465274222354596),(1575,202317723713553),(1578,126457663250629),(1579,72846340934460285912662152),(1580,210474592166844187422956601364),(1582,9445872493556225515707),(1583,139101912670389),(1584,255037108223340083362358411268),(1585,75264524574546076341141640),(1586,959370087072440473),(1587,209463542431794),(1588,1724175665335251888982071854546948),(1589,851279295821291666),(1591,3800470677032526037017),(1593,230905831325756),(1594,9187528011130357809312),(1596,1751954682080706564),(1597,1396151622773940262),(1598,762599174861357561160967536676),(1599,1396151622371262502),(1600,1139531116543770772),(1602,1139534415548391612),(1603,71939609532131683140452521),(1604,1711554783766814749),(1605,102770500966292360578662429),(1606,186922681638989),(1607,869299194237984938),(1609,23891640325),(1610,120960977428639),(1611,72846082657525255842046112),(1612,1751961285123244038),(1613,9445818456959310536905),(1614,1153060608600146101),(1615,1153060609002799291),(1617,139104395993275),(1621,112162871140533),(1622,918837140670292132),(1623,1062978718233223331),(1624,1630365194897940554),(1625,1139515171880214698),(1626,9445746396616225038537),(1627,77380144857966264442167465),(1628,70126184012814281074090120),(1629,990910679572979865),(1630,7969822190145497145480),(1631,3615931167705135464473),(1633,990912328102273171),(1634,14056711752231344865312),(1636,195721459228708),(1637,986391685037899923),(1639,129207382008003),(1640,72845197051658138817970329),(1641,1711436585125814331),(1642,25636487215),(1643,25636511791),(1644,562996687028002841),(1645,1711436583582310429),(1646,1387141674337476628),(1647,11363757335096391540756),(1648,116561924382917),(1649,878300893853974677),(1650,959372836119945369),(1651,210030746722351),(1652,195720317820963),(1654,1396146674367512598),(1655,7859218298442515480729),(1656,1071986469458370723),(1657,1139540462862295221),(1659,563012082002993225),(1660,9187564043775398912153),(1661,1616823055907340310),(1662,170428664815654),(1663,1711436585125765173),(1664,959366237774971033),(1666,810737553594581141),(1667,170428262187046),(1668,1153060607593291963),(1669,1035941175671111782),(1670,215509715238918),(1671,31132459499919443769819140),(1673,70125667485961969869537416),(1674,574473699432992604957456220296),(1677,131956429430987),(1678,9298167940976408666268),(1679,195720318345284),(1682,4612172461069388365874),(1684,12483723315),(1685,495455339551465540),(1686,495455339551563849),(1690,105565599031354),(1691,1603350194001715241),(1693,70126220762172394527023240),(1694,563010433809129531),(1695,896326019355865019238262333538),(1696,1035926878731247668),(1697,864788446912536744),(1701,873787398823288983),(1702,170428262039574),(1705,9445746396066469224649),(1706,77380144848943669944123561),(1707,72846562344937564031951017),(1708,120960977461407),(1709,1053968768722395188),(1710,115461714013179711966904423),(1711,842274297536159913),(1712,1058448727910678691),(1713,1058469622188441759),(1715,860289794953273506),(1717,123709890928812),(1718,8302025742198999892116),(1719,75264487757628468771750048),(1720,126458870956071),(1721,131954281152575),(1722,1067456477927940244),(1725,103915929772194),(1726,121510733455532),(1728,119860190044231),(1729,139101912670395),(1730,112163139592379),(1731,65893504672012992762839186),(1732,954862088324022309),(1733,1153060609002799285),(1734,846777897163497635),(1735,1153060609002741941),(1740,72846562344937562890952873),(1741,1013427025690697876),(1742,1080961229026295973),(1743,995412076083191954),(1744,864795043109781656),(1747,633898146676441610717519790248),(1748,5192891137763879504668554090315936),(1749,96718677547956825762471968),(1750,58337459986447837324140680),(1751,563009331411771418),(1753,120410818838682),(1754,70125519893996081396629640),(1755,6936804533563641110676),(1756,10920765254751643549704),(1757,1135019818724311220),(1759,105565935427742),(1763,986391134141128853),(1764,28110624723860272468590596),(1765,1139540462862434491),(1766,64080005230591513344573586),(1767,7527118359970660556956),(1768,8486285993711320203427),(1769,138554573111520),(1770,1067459227311104173),(1771,72846562344933714600403120),(1773,127248076626593098325008452),(1775,131955623329875),(1776,108207716346633461786116148),(1778,1117024661466939560),(1781,1080966173539754042),(1784,129758144225455),(1785,1720507014487736382),(1787,72544183289037725239132228),(1789,138554573144173),(1791,860290344910356643),(1792,815246651786821780),(1793,918837140468826260),(1795,128107333427397),(1796,138555110064358),(1797,1711499815500619836),(1801,58337681405931763935813792),(1802,136352327213109),(1803,136353267695774),(1805,846776247090618516),(1806,1135035764393869423),(1807,1135039062929473620),(1808,120960977535173),(1809,8634067138823836885154),(1810,14094366441083624751166),(1811,108207716346633461786214464),(1812,58830784897086),(1813,918833841128644764),(1814,15385665537940084506683),(1815,3615976216347537866802),(1816,918840439003709588),(1818,1720507014756220990),(1821,918840439003750548),(1822,7969853728537095381128),(1823,16644735059),(1825,954855486892179495),(1827,13893099706),(1828,121508182917277),(1829,1013430326977274009),(1830,77379554359467530467483801),(1831,486442641530585138),(1833,75264524673640661775818925),(1835,1071985918628978861),(1840,594282554151345458040014332077),(1843,11585118262331840045098),(1844,136352328220729),(1846,8707723493685574607012),(1847,616558220159672806966648078482),(1848,6936804533563037032601),(1849,117270416607518954876960772),(1850,990912328102273183),(1852,1121502422705283220),(1853,3137899),(1854,128658297323631),(1855,14020390289414376366172),(1856,195719647174733),(1858,1135039062929309760),(1859,846777897163530409),(1860,986394981894971547),(1861,1062978718233108643),(1864,72846082657525255842046111),(1865,102767992781118716714647620),(1867,129758144315567),(1868,9298010295745849467036),(1870,990910679572783257),(1871,106663836426386),(1873,111225344855154132972478505),(1875,1013430876733087897),(1877,112162871017627),(1878,8301940156211544694937),(1880,75263454537274165730443410),(1881,93095774477390448622878779),(1883,1121524412468011156),(1887,9298240003516906406012),(1889,14094366441085773283514),(1891,9298280541411245047954),(1892,16644571199),(1893,1053947874310463552),(1894,959372836052836505),(1895,1058450378587398298),(1896,940906973892432920435323879477),(1897,126456722931775),(1898,842268249215500451),(1899,918840439607877802),(1900,77380144655278989490118816),(1903,1121502422705283236),(1904,524942193923181557990433161362),(1907,93700237423233158507462728),(1908,1085491219281576092),(1910,1116998272784769085),(1911,72846082535912671397879968),(1912,9445818456959243428041),(1913,105563922063512),(1914,1085491218744877209),(1915,1603350193397997645),(1916,571695147338803760772457669096938640818180),(1917,11476992165),(1919,1058469622188564652),(1921,71334925378498971968291012),(1922,960756323050346804231322861572),(1923,1058458075168858268),(1925,9335133493865227976861),(1926,8670956115124821655739),(1927,8670956115124821647541),(1928,1139540462862434485),(1929,1071986469458370733),(1930,1441187619047669777),(1931,8670956115125022998715),(1933,1058466323251028140),(1935,563006582632587305),(1939,136351521906729),(1940,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd44da8a691021 0x13f427385b90a2e 0x1a7c63a85430c8e 0x1fec33048238106) (w 0x40c6ed88110fde 0xfd44da80cd07ca 0x1c842978f1315d2 0x18cc64a84fd0a1a)) (q (w 0x1d41bb804b0936 0x5641c6815102ae 0x20c65182c1114a 0x198618581c30232) (w 0x1c8411b822d064d 0x5443308c751046 0xc2c452838d0236 0x46465181c30582))) (q (q (w 0x150a330c1590106 0x18ac1c681510cbe 0xb0434f81590cc2 0x1b20acc0830232) (w 0x20141c6829710aa 0x145c6558f0f0c8e 0x39d214bc31b02f2 0x191c1ac87211356)) (q (w 0x28341928c170652 0x69c77043598236 0x139c3358ae91cde 0x150c284850d0e42) (w 0x1d41ac815118ea 0x8f473743598d3e 0x142428687210cc3 0x2bac50687230c8e)))) (q (q (q (w 0x1a7c14b8359071a 0x2ba475842979946 0x14343908efb0416 0x32ac08d8c95064e) (w 0xdfc71487de86b3 0x344448d0b1e1e 0xe3400587e7001e 0xa5c24d849506b2)) (q (w 0x4640e181590582 0x215439042978106 0x202463a8cab00da 0x185c0a8831b02f2) (w 0x18ac03a87d70822 0x39ba1acc6230136 0x14242868cab019e 0xd641c68aeb0e46))) (q (q (w 0xb040ac82970c56 0x4640418ca30d3e 0x45418b40cf8386 0xa1c390872282b3) (w 0x1ba14bc69f0c92 0x72a160cb7f1012 0x190c13583171676 0x13d408a8067050e)) (q (w 0x40c1834317841a 0x143429a852f019a 0x1a7c57580df062e 0xa5c24d80731946) (w 0x356c34840cd8106 0x119c3fd87ef12e6 0x26d414bc3e51bb6 0xc1e2dc851707ea))))) (q (q (q (q (w 0x3341bb825b0c86 0x328c185869f114a 0x70c02581190106 0x93419140cd819e) (w 0x1c8410182870c8e 0x2e12143c69f0e46 0x11442794317957a 0x83413581cb002a)) (q (w 0x13f43b341cb80ee 0x26d418b87ef0396 0x381c16088a507ea 0x2bac143863d0936) (w 0x4640418ca30616 0x33c03b84110386 0xc1c3f541cb819a 0x3be447742c186ee))) (q (q (w 0x12e478a883310da 0x1d642ea85c10ba6 0x26d418b829708ce 0xb0431985b307ea) (w 0x72c1bb8261114a 0x328c185869f019a 0x33c0e181190106 0x16cc4f78b58819b)) (q (w 0x84458e41cb8422 0x3b4c3ee8d2c852f 0x26d418b87fb0d22 0x17bc30388a507ea) (w 0x20c651830b019a 0x33606781c30232 0x45408e8efb1d61 0xa1a160c3250646)))) (q (q (q (w 0x20c1608cab0936 0x332c0308660850f 0x2d243218cab0b36 0xc7412689a6860f) (w 0x139c77943599956 0x8f4390853b0a82 0xd6466589a91d62 0x284c3f58af504c2)) (q (w 0x3340e1869f050e 0x4640418ca3019e 0x237c0dd877686b3 0x11464e4893912ae) (w 0x27ec56180891315 0x38942528cdb187e 0x27ac36189bf0fe2 0x1e943d6899b138e))) (q (q (w 0x27241fa89b51366 0x86c736819108a2 0x126c3198cab0b36 0x9841838a1306b2) (w 0x328c143837704b6 0x70c06680cf0486 0x22604181190d3e 0x32ac24d85090e45)) (q (w 0x22413182690646 0x20c34f80cf019a 0x14dc41840898232 0x122066c69f0602) (w 0x1a7c2c7856b0742 0x125428b8640819f 0x16720e1c9d9144a 0x17ac131caf30886)))))) (q (q (q (q (q (w 0x192432082930e42 0x36c5968a25092a 0x1a7c2d18aeb0386 0x70e04180cf1946) (w 0x19a0bcc1791e2d 0x1504207816f12fe 0x394c04d872115e6 0x98a143c4950d3e)) (q (w 0x233a131c0650a12 0xc1e491892514ce 0x3b5a1acc79d1261 0xa1c57a863904c6) (w 0x2bac06d8b2d144a 0x33c0e18179020e 0x4640418ca30112 0xa4c39084f281b7))) (q (q (w 0x70e12684f282f3 0xc5c131c30711c9 0xc5e56389b1060f 0x273c18b87c11a7d) (w 0x16e40e183b505be 0x22942f7817916d2 0x18144e484810616 0x33c08387d7144a)) (q (w 0x328c06d80890d3e 0x169a0bcc1190106 0x272418387c10b82 0x239c14f83588387) (w 0xc8c0fd81c3062f 0x36141da82df139e 0x188c316809b1e06 0x1254240860502f2)))) (q (q (q (w 0x229408387d7144a 0x1a7c06d85ef019e 0x20c65180890616 0x83419140db8232) (w 0x126c6c284b50a6a 0x25420bcc28d1bae 0xc1c639420d9a5a 0x20443b98b84860f)) (q (w 0xc1a106c263041a 0x2042183c5b90656 0x7ec13543598bf6 0xd6410681c30366) (w 0xc1c1da82df139e 0x1a7c0e581790b72 0x328c18b8a5b051a 0x20c067807312f6))) (q (q (w 0x5e608c808901b6 0x2e143d289b91475 0x70e4e482631022 0xc5c0bc85ef0c0e) (w 0x1cc4bd80cf14b6 0x20c651808901b6 0x1c842a040db8232 0x12543248293074e)) (q (w 0xd6402f88c082f3 0x5e202fc1c31ab6 0x17c3028517050e 0x41c5128317092a) (w 0xe2c1c480cf114a 0xc2c34f80db06ee 0x22408c80831946 0xfe42c7804a80bf))))) (q (q (q (q (w 0x163c06640db8b46 0x12409d83271df6 0xd3c17b82c901b6 0x464044805f16ee) (w 0xa0a02fc01b0106 0x2542044c1ab13de 0x360a066c8ed1da2 0x1a542858689196a)) (q (w 0x14c42fb40db89c6 0x20c2c980450742 0x1a442dc8a4e8233 0x1c842f7820b0482) (w 0x333c5b28a3f09fa 0x124435381af080e 0x84c044818e82f3 0x5c57581791662))) (q (q (w 0x12820bcc29d13b2 0x74c37387d1053e 0xc8471a87fb0ffa 0x5e40d5c9c91bf6) (w 0x73475f8a3d094a 0x20c1af8e1f0232 0x1424786411980be 0x5e60418ccf147e)) (q (w 0x2cc47678159195d 0x112c57581790d4e 0x17c06d89d9002e 0x46c0b141598106) (w 0x10a4242416381b6 0x298a0bcc491080e 0x2b7a0d7c91b06fe 0x13f419081af147a)))) (q (q (q (w 0x70e1958da10a7a 0x3bcc10387210a79 0x1a9c0e183250646 0x5c2488aeb02f2) (w 0x138c0ac852902c6 0x20c02f811901b6 0x5661af80828233 0xc1465c85391979)) (q (w 0x138c2c980450742 0x22459f8b7e82c7 0x2265758ccf00de 0x844044850909e1) (w 0x12940d582110646 0x387c0b18ebf147a 0x1dc02f808302b2 0x23c2044c11900e6))) (q (q (w 0x28f434181599a82 0x6ae70f81af117e 0x36c08c8211168a 0x70e041805f0112) (w 0x246c47a831f1035 0x3344428c608397 0x1f4c26a8c3f0552 0x1b9c4f8802513f6)) (q (w 0x1fe43c3873d0f26 0x28f406a8e350ff6 0x70c4e481cb117e 0x387c08c8243094a) (w 0x20c02f808901b6 0x23d44f688de8113 0x3364ab89611236 0x28741a084a111e1))))))) (q (q (q (q (q (q (w 0x1ff44f887d10cea 0x33408cc6910ff2 0x58a066cdfb0642 0xc1471e838d00ee) (w 0x3a4a0b1c4e3008a 0x1cec4e58acd0f8a 0x6bc3e9833f067a 0x22ac48d88f5118e)) (q (w 0x6ec54341af907e 0x11f425c829f0387 0x255c48d88f511be 0x28741a081588397) (w 0x20c06d81af0356 0x36e044837700be 0xbc55a8f150431 0x1cc436288510572))) (q (q (w 0x2bfc25c83410f0e 0x2f043f787f3053e 0x179c08c867317ce 0x325427e87210416) (w 0xddc1c680750c2a 0x6ae2dc8df082b3 0x2b642a3819d11ad 0xd043f787310dce)) (q (w 0x2f9c5e08973053e 0x12940ac81ab0232 0xddc0f38e1f0396 0x17c04480db02c6) (w 0xc744d341198106 0x142c34486851b06 0x58c08c80cd0d2a 0x20c044837701b6)))) (q (q (q (w 0x1424113408980be 0x170a066cf0f00ca 0x2af437387bf0b12 0x14b43fd87f90806) (w 0xdfc066895d1c6a 0x246c252847d0a8e 0x255c41f887912c2 0x164c17d866d0d2a)) (q (w 0x33404140db89c6 0x125c2228478819b 0x474353828507d2 0x108c192842b0352) (w 0x382c339832b09fa 0x28f471a87f913e2 0x19b434a85e51bf6 0x3342c984e305f6))) (q (q (w 0x19b434a8e1f01b6 0x17c271859305f6 0x3bfa066c0890106 0x28446b140db9cc2) (w 0x4661c6811b192a 0x16dc0d484470bd9 0x96c132826103e2 0x46606d811904d2)) (q (w 0x14b43fe8403048d 0x21e44b0895d1c6a 0xb220acc9571156 0x13f419584f50276) (w 0x1fe44f888531c16 0x5644e48e35094a 0x3341bb81630232 0xbec33686951c3e))))) (q (q (q (q (w 0x20c02f84e30b26 0xce44ae40cd8112 0x4664b0891b11be 0x257440d8ac9130d) (w 0x255c4b0891b11be 0x30d466786a682b3 0x1a420b1c4471986 0x2bcc4e386a7137a)) (q (w 0x16e451e86750fd2 0x3afc2238cc302c6 0x206c50e41638a12 0x58c70587e9138e) (w 0xd6c65583571d7e 0x22404182c10656 0x9842db4163819a 0x111c73a8735071a))) (q (q (w 0x215433041ab8a12 0x6ac65585ed00c2 0x36e04181e701b6 0x1a54285835b0d11) (w 0xb4c45488da8357 0x1ff426787d1084e 0x5641908e35143a 0x58c1bb80db0356)) (q (w 0x2260418089019a 0x17c044858d02b5 0xf642c340898106 0x3364ab896101d2) (w 0x11c0668965117d 0x354c78b40cd9c3e 0x17c04484e30d46 0x22fc46340db8106)))) (q (q (q (w 0x1a9c0bc801681d3 0x21c033896b16aa 0x1fb4191811b022a 0x14a45758d531b0a) (w 0x138c0ba80db0bca 0x22404186a300be 0x33606689dc810f 0x3342dc8e611bf5)) (q (w 0x150c27e872102e2 0xe2400b84910a76 0x265418580870716 0x1a8c5b8805f09c6) (w 0xc9a00bc0830112 0xb2477d81710276 0xbdc2bd8d9d077a 0x265400b8b77069e))) (q (q (w 0x224351805f09c6 0x17c04486810106 0xe8200bc01b0106 0x342200dc69f0b1e) (w 0x39ec348405f8d2e 0x16ec2a480878b4a 0xdfc08c40898be6 0x176c2d940cd9236)) (q (w 0x29dc45b40db8416 0x195400b411987ca 0x35467d8a9282b3 0x56e20081bb05d6) (w 0x56c200864d14fd 0x5d6759890082c7 0x22d4485815b1199 0x19441ca41799226)))))) (q (q (q (q (q (w 0xbec6af41ab82b6 0x72e61485b6835f 0x74e1988b350e75 0xd0a0f3c0b90995) (w 0x6aa106c59717d6 0x67436041ab8a8e 0x8662a3829f1526 0x5dc0a081450991)) (q (w 0x9060518bde8283 0x32f2123c34113f1 0x8bc19341418282 0x258a131ce0306ae) (w 0x1a22135c95b0b82 0x2c64186428798ba 0xedc74c83ba853b 0xb0602481f28573))) (q (q (w 0xc1e14881a903f1 0xc3628885df1611 0x3c6a18bc80b0eb9 0x2f64700431d81b6) (w 0xcf650b892a863f 0xcfe1d483ad1979 0xf5a1a1c0470869 0x317c6ba43598812)) (q (w 0xbfc5ba435f9e22 0x11fc1ea856e872b 0xeee2098430874f 0x36ca1ebc24d1ae9) (w 0xe9c27d43f59382 0x18dc12b85b2874f 0x24745bd893084af 0xa7434243f9926a)))) (q (q (q (w 0xcbc1cc429d8d12 0xcbe78a80851312 0x2f12201cd1b1b69 0xf9449444078662) (w 0xcc0178180881f 0x186c64680848303 0x108e62789fb0c3a 0x73a213c22f042d)) (q (w 0x6ec0f044298312 0x30ac739875083c3 0x119e3b084d488a3 0x24544cc85491889) (w 0x11f67248eb088f3 0x2fca23fc4e50a75 0x286c47044a18b9e 0x216c32144b59166))) (q (q (w 0xba446244cf8bb6 0x22d4153847885d3 0x13c60ce88cc88f3 0x15fa28bc40f126d) (w 0x17cc65845298366 0x14c639e81308a5f 0x14d6177837f10f6 0x29b409880290fe5)) (q (w 0x19a014c34106fe 0xb2465680c7047a 0x1a1428f8c5e8a6f 0x140a29cc6950d0e) (w 0x29bc5468e810692 0x1e9c2e289f10a92 0x2d84272894c8ad7 0x25322bdc2ff0e3e))))) (q (q (q (q (w 0x5c416483ad1682 0x19a1d6c57b05fe 0x5ac23685691b6e 0x1145b08439086e) (w 0x283c1d9457b85fe 0x1dc039828903ee 0x3d41d6458793a2 0x102c247843481eb)) (q (w 0x71c14481f68b13 0x15a470980668513 0x10e421b846d0b2f 0x1b45b084090182) (w 0x3d406c815702ca 0x162c17f80451a76 0x37e05b80de81b3 0x36452b840b0af6))) (q (q (w 0xbfc022858b0512 0xa3c2c340d981ea 0xdc1f4856900ce 0x37e06f83ac8af7) (w 0x125c23781531275 0x10dc0d483d500ce 0x32e401b857b133e 0x30406c804500ea)) (q (w 0xbfc06f816516c2 0x5468a415381ea 0x1d40b28cef02a6 0x36407a804501be) (w 0x6941b28dcc81bf 0x10cc529853c82a7 0x164c00a894d092e 0x25322bdc1570b2e)))) (q (q (q (w 0xdc1f48433092e 0x55c2cb85930af6 0x15ee29e894c806f 0x149a00cc0191275) (w 0x6600c81e513fe 0x15ec00c8b0f1c11 0xdc212841307aa 0x2d84060859700ca)) (q (w 0x1d4039815702ca 0x36407a82ff008a 0x37c2c9809f0b22 0x32f40b8894c8033) (w 0x3d417f80450032 0x38ea00cc0df0b26 0x3142658bcb08e6 0x19a00cc0f50032))) (q (q (w 0x5ac5b040378226 0x1a3206cc2ff0182 0x1644247886b08de 0x37e1f484370866) (w 0x28cc06f86d300cd 0x3640a9879b06ca 0x6408280b7018a 0x24ea06fc04505fe)) (q (w 0x3d600c80451466 0xe4c07c81a9133d 0x37c20480f50106 0x3640a9879b1466) (w 0x6408280b7018a 0x3206fc04505fe 0x250207ac1a51b5a 0x28cc4a6411385a6)))))))) (q (q (q (q (q (q (q (w 0x27420a9c019008a 0x2d0419f83b10856 0xbfc02281530b26 0x1dc00c839502ca) (w 0x6a414781e882a7 0x10e4247806703cb 0x364022858b0816 0x347465c415382a6)) (q (w 0x24ec04180f909e6 0x3d401d840907aa 0x31406f815302ca 0x41405b8a3301b2) (w 0x641ca804505fe 0x3d62c9894c81bf 0x128c236830700cd 0x3d607a8cb9086e))) (q (q (w 0x162c144800f1a25 0x11417f8105018a 0x54c00c839502ca 0x54c06f80f501be) (w 0xbfc0228a3301b2 0xfa401c40d98032 0xa5424c8cd1086a 0xc1c03382ff008a)) (q (w 0x2cf201cc2ff008a 0x6417f80c102d6 0x364274865681bf 0x3d42c581e481eb) (w 0x1394201835881f3 0x11407a858b09be 0x36427487e101b2 0xbfc022858b1a76)))) (q (q (q (w 0xfa43f0410581ea 0x41420487e082a7 0x34ec06c84e902a6 0x3d417f80450b16) (w 0x36606f80f900ce 0x36606c80b70759 0x162430484750c89 0x102474f41058932)) (q (w 0x59408080b70072 0x260c0f48105176a 0x3e403380d9052a 0x3d42c582891a76) (w 0xbfc022801901be 0x2adc3fa89768033 0x3661268a288073 0x47a06fcc651976))) (q (q (w 0x15543ae40f58682 0x77c07182bc81f3 0x25f438e873719da 0x38e14f87a50f5e) (w 0x4160ce85c917b9 0x79a08fc5cb1159 0x2efc3c5415389c2 0x1d041924165865a)) (q (w 0xa7c0b2416b982e 0x77e252892c82cb 0x24aa0f2c37f121d 0x170449f41e787ca) (w 0xe0c69a41e9928a 0xaf62f7870e8513 0xcfe1bb83230511 0xc9c19181550e69))))) (q (q (q (q (w 0xeb626c83c48727 0x275a1d8cbdd18e5 0xbcc6af43d588ea 0x1a8c27189948807) (w 0x150c0a281728827 0x5ce65c80750a76 0x41c3dd80751add 0x7e2212c5a302e2)) (q (w 0x18fc66884298852 0x50403a80731972 0x13840228b41060a 0x184105862480eb) (w 0x304c17b866c8283 0x315a219c5a30d46 0x2fdc6d4446f8b1a 0xb8414f80f4891f))) (q (q (w 0x146c44b449986fe 0x11be271846e8947 0x3540b18abf19d9 0x58e0dd82e3053e) (w 0x58c3ec84e10431 0x27120b1c2e30802 0x1f641ec819d01c6 0x163448184dd086e)) (q (w 0x342c0dd81631112 0x2c01d80350caa 0x4cc171800d001e 0x58e32a8d0a81c7) (w 0x38c293c1591721 0x15562c789da81c7 0x1e8400b84d90981 0xbdc350866d0caa)))) (q (q (q (w 0xd42aa80e30db6 0x2ed4007800d0016 0x56c3288a7e8af7 0x1e8400b83510fb2) (w 0x100450a87b90ec2 0x6ec007800d0016 0x16344448d0b0a8e 0x38c36d86550af6)) (q (w 0x2c01a85550266 0x38e5da800f001a 0x2e421a8c69f0981 0x86436d457b802e) (w 0xcd4099810905ce 0xd432a8d0b0802 0x149c27080e30fce 0xd44005800d001e))) (q (q (w 0xd4614f8534866b 0x136433682fb0db6 0x1d4c01584c10d3e 0x3c006800b0f2e) (w 0x163c29380e30fce 0x1a4c37d8b908057 0x34005802b0fca 0x58a015c527001e)) (q (w 0x1f6401581330356 0xae07187e7066a 0x38e2c6865500e9 0xac444846f0981) (w 0x3c005803b006a 0x1e24353402b801a 0x3c015857b0f42 0x27d201ac00d0016)))))) (q (q (q (q (q (w 0xac763403b8542 0x19bc006800b001e 0x1fec32787b48057 0x4ce0dd8691150e) (w 0xac3f286950069 0x3c006800b0982 0x1fda005ce170caa 0x1644593400d8b0a)) (q (w 0x164421c400f852a 0x171c339402b893a 0x361c659403589fe 0x6ae06384c882c7) (w 0x58a19ac6951221 0x1a5449d416386b6 0xd6c17e8c6502b2 0x1a1c23b86888983))) (q (q (w 0x58c11780670982 0xb240ac80c1016e 0xd6c17e8c65058e 0x5240c58ba282c7) (w 0x8cc588806708fa 0x1a1c34484771766 0x1845d2414986b6 0x2fb404e86308983)) (q (w 0x442608b5700ce 0xd6c343868908ee 0x14d628881588a4f 0xd6c34485270292) (w 0x13040658ba28293 0x32e23e818b045e 0x32c588822f102d 0x58c1ad85351766)))) (q (q (q (w 0x197429b40cb8292 0x33cc0a4835b00ca 0x11d4308422f8196 0xfc223ec4c50992) (w 0x14dc43f84750cb6 0xc9c0aa865d0592 0x32c679835b1966 0x97c0fb44c18292)) (q (w 0x62c77d85dd042e 0x137416385370092 0x58c1ad86690cca 0x524349869700f2) (w 0x97e0638978842f 0x13120d5c1ab12f1 0x1a4c0d585e908ea 0x130410b814919e6))) (q (q (w 0x32e11780cb19e6 0x32c0d5c1591275 0x2672065c1490d2a 0x24ec065c0cb0a6a) (w 0x234a0a4c1490d2a 0x2d5a10bc90f1082 0x236a117c6890a42 0x130649388c31682)) (q (w 0x3a9c0628eb71ad5 0x1a8c336452186f2 0xbfc500452785ee 0xbc0188cec8a6f) (w 0x161e6be8bca8af7 0x3142c8c4db188d 0x1394022802a8b2f 0x25f42698b9a8057))))) (q (q (q (q (w 0x166e063806689a7 0x167634e89d7076d 0x150429f849d09d9 0x182c304800a89db) (w 0x12421481f68b87 0xe52214c58f09c2 0x19021cac17109ca 0x9da2e3c5d90936)) (q (w 0x2a031c06318be 0x373a037c07100de 0x1c61798b7d0ad2 0x250a0b0c70302c1) (w 0x1c4235847709e6 0x1b403742778caa 0x161414a81f080db 0x173e2f9895e80df))) (q (q (w 0x179e34e86551299 0x19c2fbc4771459 0x27a416380bb047a 0x17de2fb8bda8177) (w 0x179c13b8d9f1459 0x2ec1b282f30592 0x2ee1b282f30bce 0x179e17983650bed)) (q (w 0x8f421784f31275 0x1a741798365058e 0x2fc22f3c5e70cfa 0x1a6c50489e1028a) (w 0x5161b282f3052a 0x5142f3806312f1 0xe2c00540638176 0x5166b382610177)))) (q (q (q (w 0x986306860f0015 0x1476063851d0991 0xfce1f9896900d9 0x179e20483eb0861) (w 0x83614d80730419 0xc9a14dc6a50d5d 0x361419245f78426 0x2f605e806c8c13)) (q (w 0xc946ea813f00cd 0x182e2898016827f 0xc9c19181550719 0x25e46148ae0871b) (w 0x1a4c2918c9e8c47 0x52c26445239b06 0x12042da462d8186 0x31145c146318b66))) (q (q (w 0x1ce44cb4633854e 0x262231bc29f148e 0x18da1eec6b107ba 0x15340e0463785c6) (w 0x181c00546398a8e 0x12042d9463d8c0a 0x119c3af463f873e 0x198617b870888cf)) (q (w 0xedc1de825b0531 0x18d424682c884b7 0xe8214cc3651412 0x93429c43a18d2a) (w 0x2d5a246cc9d045e 0x1a5c1b28b8b0cc2 0x1206240839e8c6b 0x39c2330c69d0d15))))))) (q (q (q (q (q (q (w 0x13942a2466585f2 0x93409f466982e2 0x170446c413f88ee 0x5c435283bc88ef) (w 0x7fc03587248cd7 0x99c12c86428d03 0x1a4c37d808284b3 0x2732041c93b0caa)) (q (w 0x9640e78617002a 0xb0600d82c084b3 0x1d0c3d98a191dcd 0x24f42a386530eba) (w 0x12740ef82590582 0x17bc041851b0a16 0x34a4325864316d2 0x360c118823b046e))) (q (q (w 0x52c0338c5f13ae 0x195434986850d0e 0x145428f893a8297 0x1a4c342814b04b3) (w 0x175c52a893a8297 0x14560a585e31326 0x23da294c3fb0a51 0x12d447d447988f2)) (q (w 0x158c3c28bae896b 0x230438389328c2f 0x1a5e5f48549122a 0xe5c03e8c69153d) (w 0x6cc04a82c104da 0x1d642dc863305ae 0x1d2418986530e86 0x6440be821d0dce)))) (q (q (q (w 0xc4422f81810c2e 0x1d243a187611336 0x1b9c329875f0dca 0x16e440984b50d2e) (w 0x25614484791a52 0x12462480150361 0x1374266866309c2 0x22d20d8c6550992)) (q (w 0x25447483331436 0x12d422f893b03be 0x28241b4832b0246 0x77c32987430e6e) (w 0x6c432a89c9002e 0x34a42f186890f52 0x1a4c28a8c9f1b16 0x24ea04ac14b0bae))) (q (q (w 0x195400b80950742 0x178c34487a90362 0x52c34985151b16 0x2544c6893a812b) (w 0x178c32a81b1002e 0x1a240a187a91b16 0x52c50486930a2a 0x157c0df8d88812b)) (q (w 0x5d449d898d1dce 0x1b9439b87431336 0x272400b81df0ca6 0x24ea0d8cd290caa) (w 0x6c437d84c909b2 0x362c64f85d70b72 0x1a240a187a906d2 0x52c50486930a2a))))) (q (q (q (q (w 0x1d3c4964095812a 0x247c46988e91176 0x1a4c2918a5e8287 0x1a4c37d80168297) (w 0x248a0d8c0950b02 0x23e4467890b0076 0x105c4e241bf91ca 0x6ec549819d1b72)) (q (w 0x1c6c39d87a70a8e 0x24f2160c73f0f6e 0x247c46988bb02b6 0x6c41cbc6510c9a) (w 0x2542c685810b1e 0x86617182188743 0x234c474893d09a2 0x16041d084e10212))) (q (q (w 0x2542c6858f0096 0xe860d881df0362 0xbdc1b282990d0d 0xb9c1608c7e8533) (w 0x243c474829f0376 0x16042c788d3127a 0x24ea160c1b1012a 0xb060d882c1108a)) (q (w 0x6c404a858d123e 0x117e28f89d6882f 0x25420b86930531 0x20c08384168533) (w 0x163c25782990286 0x20e0d880950b1a 0x6ec083c03f0fa9 0xec4f981788287)))) (q (q (q (w 0x67417181431166 0x151c69483a10b1e 0xee04a85810b1a 0x34a401d815b1161) (w 0x311416c403b8a8e 0x239445b80d505c6 0x34a41d081bb0076 0xee04a858d0a8e)) (q (w 0xec4678c6f115d 0x151c69483a10b1e 0x41a01dc0950b1a 0x239c6c48e4305e2) (w 0xec48e88d11172 0x2542c6858f0a8e 0x24f469480830742 0xee0d880950b02))) (q (q (w 0xbc401f829f0fa9 0x239c6c48e430a8e 0x247446889311172 0x16042c7803b0296) (w 0x20c1d080950b1a 0x151c153815a8077 0x247446888b911f6 0x20c04a858d0b1e)) (q (w 0x1a4c6c7803b0292 0x363c49841078076 0x1604349803b020e 0x24b201dc083012a) (w 0x41e04181b113e6 0x20e04181b11259 0x4240df81070581 0xec08380830296)))))) (q (q (q (q (q (w 0x16342c7804b0b02 0x232a01dc3a1012a 0x1ccc4714083985e 0x35744ab40958666) (w 0xd0408287ee820f 0xa2082c2ed12ea 0x4ca014c29f05da 0x238c4648be706fe)) (q (w 0x9940e641338ace 0x52e3c481588287 0x17c08a81771979 0x3cc0a586950236) (w 0x144427a8c1301e2 0x38d2078c1870196 0x37dc1bf8d1f1456 0x2ce471040f38b76))) (q (q (w 0x5dc32a80f101e6 0x13d408a811b1826 0xec262818707b2 0x1a54288805f0196) (w 0x144471040f18296 0x3c2a079c0f109ba 0x2672064c0c918d6 0x3cc64080c90a22)) (q (w 0x144401d80f109c2 0x1a544a540c98196 0x32401d814b0197 0x3260a586951292) (w 0x17c06483350295 0x196c0c340c98a22 0x3260648789089e 0x51c11d82c506dd)))) (q (q (q (w 0xfc432d878881e3 0x259a064c1590192 0x2f341d640f385f6 0x5de2e1857e8297) (w 0x15920bcc2e51179 0x19546e941b19802 0x389a132c0c9037f 0x7e456382e1008a)) (q (w 0xc1411b87ef10a2 0xa0c1ba8675053e 0x10cc0a389dd1826 0x37ec19580a309ea) (w 0x26c1d685070caa 0x136406485e515ae 0x2d9a141c15904ca 0xa0c17d82999abe))) (q (q (w 0x2b5c1d68507089e 0x113a141c15904ca 0x141c1d682fb0532 0xa660ac826515ae) (w 0x1eac268829f153d 0x38744ab829913ba 0xf646fd89c90506 0x19540ac826515ae)) (q (w 0x1140f542838192 0x13cc614888f08f6 0x13d41d684d91826 0x7ae0ac8ad70a0e) (w 0x10ac14283ed00d9 0x13d404e81eb1d0e 0xeb456b8507089e 0x7e20f5c28302b2))))) (q (q (q (q (w 0x3246e941a38346 0x3a120f5c65503d6 0x37ec4a780d515fa 0x277418280e90602) (w 0x32432a81eb05f6 0x7ac18282fb0296 0x2b5c6e940e982b2 0x1794074809b0192)) (q (w 0x3a632a81590192 0x2fbc475856b0f65 0xb2a0f5c82b1132 0x31465d8e1b0aee) (w 0x25b2141c2fb09c2 0xa5426e842900ee 0x163c18088310d42 0xc1417d814a850b))) (q (q (w 0x136434f866d02b2 0x52e074858f02b2 0x132427a83ef0c21 0x166214ccd7d098a) (w 0xd045ae40e981d2 0x67455242c18262 0x274c5d842c5853e 0xbc60ce82c085b3)) (q (w 0x14440c380c308b5 0x2d5a199c4e10192 0x1a1219ac6890a4a 0xcd41ae89911622) (w 0xdd436f895886eb 0x32c5a084c10b7e 0x105432a895301c2 0x38b21d0c2b1122e)))) (q (q (q (w 0x2d04313873b01be 0x58c48282fd09d2 0x32c32a89530a8e 0xa7c4258c7e81bf) (w 0x130417081bb11e2 0x23c41d08ddf0196 0x19544a980e101be 0x32e4b08917082a)) (q (w 0xbc2002c005002d 0x5a06fc2e7053e 0x19b435489411c96 0x37c478865509d2) (w 0x32c46d8d730cde 0x20dc43888a3122e 0x58c002894082c7 0x20dc06f88f105fa))) (q (q (w 0x195448b88a310e2 0x166b980cb11b6 0x12620b1c53118f5 0x392c1e288f10146) (w 0x21c441b80170d52 0x245c27486551146 0x145a080cb0cde 0x18d45e740059282)) (q (w 0x6ec1718c148197 0x7740dc827e85e3 0xe860dd87170f66 0x1c5c17881b91875) (w 0x104c4a541b98f66 0x21c40dc82f191b6 0x10544a980e11146 0xb220dcc0050caa))))))))) (q (q (q (q (q (q (q (q (w 0xc0c2c380c506c2 0x105c0dc88f0882f 0x144a08655002e 0x151c1718ba68373) (w 0x6e41788479853e 0x105c478895309d2 0x144a08655002e 0x216462485b0800b)) (q (w 0x2b5c5b9848e8373 0x5c44a080e90a0e 0x1427086591296 0x30a40dc42f18caa) (w 0xbc42d1894a8373 0x105e025810885e3 0x54c65d847307e5 0x4627080110026))) (q (q (w 0x1b41f6862d00cd 0x340463280f30352 0x4406282fd09c2 0x3142658005082e) (w 0x91c48b401189c2 0x3ce00888f105e2 0x25820a9c51b1295 0x13f4051815301e6)) (q (w 0x3ce27084c50996 0x54e06185130991 0x12644b086950f11 0x21c441b83c50146) (w 0x144431142479146 0x3cc00286550192 0xfb6270894102a6 0x19b40dd830511b5)))) (q (q (q (w 0xfb44b086a902c6 0xb844518871106e 0x245c4a082471ae6 0x254c00888f105e2) (w 0x25821f6c4e10caa 0x2b544bc8abd0262 0xfb404d80e90a8e 0xb844a081531ae6)) (q (w 0x23c407982f1122e 0x21c441b84e10022 0x1432a89531146 0x1400b8940800b) (w 0x18c34340058caa 0x12c42ae401186ca 0x27f2031c64d0ce6 0x41a074c38504e2))) (q (q (w 0x3ce4ab89c31596 0x218c45a82eb1199 0x9c60b7853e820f 0x482178c0051185) (w 0x22c03640138026 0x27604e806c8117 0x1b208ec11d00d9 0x2e403640b7816e)) (q (w 0x45e08b806c8173 0x322036c0bf00d9 0x97412b40bf962e 0x95e1538c188243) (w 0x59212ec29f1885 0x6c071416585c2 0x32e01d80ca81c7 0x58a03ac90300e9))))) (q (q (q (q (w 0x1bd4733416385c2 0x65c1ee43ed99fe 0xf76359855f0aba 0x129a1f9c7130381) (w 0x1a42239c64d0ca2 0x23f21c0c5f90702 0x1224210448f9de2 0x129e12586d88843)) (q (w 0x1b1a258c14712f1 0x70a239c19708e6 0x70e176829f06fe 0x8dc0fc80451851) (w 0x25e4078836f0136 0x14441f8818709e6 0x54c18280c90666 0x5c47e40f189c2))) (q (q (w 0x1a241ea868485db 0x1a5428d84d9098a 0x1e2434a88fe8667 0x37ac48488fd05da) (w 0x123c176436f9202 0xdbe1b788ff0d3e 0xdbc176838f11f9 0x12c21242ed91fe)) (q (w 0xdbe26c88311206 0x36619a80d91939 0x70a19ac4e119f1 0x193c56841c38bea) (w 0x1e3407543d5932e 0x29e06980a7097a 0xbb2069cadd0f5d 0x156463e42ed8caa)))) (q (q (q (w 0x5c43528536891f 0x19143528886896b 0x13062c28295196e 0x18a228ac2ed120d) (w 0x118c22e83dd1762 0x1a64251445d80ae 0x47c0cf85648947 0xbac46345238d9a)) (q (w 0x1704460452591be 0x149423b82eb0a63 0x170417389148a4b 0xb9c48d453788ee) (w 0x107229bc53711be 0x1e9c4df89c503b6 0x26b20edc7b30f72 0xcf40ea81d91416))) (q (q (w 0x24ac20081e703b6 0x105c32a893912ae 0x14946fd826b1206 0x23d20ecc8df0a6e) (w 0x76646f81d905c6 0x200a0edc5c11249 0x7660ec847705c6 0x105c0f3c01703d1)) (q (w 0x14946fd89030caa 0x325a0ecc1d90a6e 0x17044a4433d89ca 0x7660ec826a882f) (w 0x190a07cc2a901f1 0x1f1c2e1800b051a 0x1e5220ec6a50b86 0x76c0ad84010ca2)))))) (q (q (q (q (q (w 0x17044a8415b81aa 0xe2c08d83248a4b 0x19bc32a826a8a6f 0xbdc41e815a8aef) (w 0x15dc292415b9006 0xa5424e8d548a4b 0x11e41d045818d4a 0x7640dd815b033a)) (q (w 0x20c4436853108ee 0x13642e085d506de 0x15dc4e48619082e 0x21bc13583910a4a) (w 0x9ac2bb81e70cde 0x15dc0f3415b8cde 0x1cea0ecc66f04d6 0x79e0dd8ced08f2))) (q (q (w 0x15dc00b838f082d 0x7a620a866f03d2 0x19da04dc09b15ad 0x7a4135438f998a) (w 0x9542b641e98cde 0x7b40b942558ae2 0x1274271864b0cda 0x15dc2dc84170b1a)) (q (w 0x7a40ed80e102b6 0x7b6337826b10de 0x7b41d0c69f082d 0x7b6337826b10de) (w 0x163417e83a10cd9 0x7a40ed84e910de 0x19bc13581ed0a62 0x37c07184768743)))) (q (q (q (w 0x21bc1bf83a11006 0x76c0ad8ecb136e 0x1704450886d03d2 0x9ac0ec81ed0a62) (w 0x136433640e38cde 0xbac458415b8d3e 0xfe449941d985c6 0x7a6153899883b7)) (q (w 0x22ba0f6c1690015 0x189c1cc827903d2 0x1fbc3f9873d0d8a 0x11b426241e98662) (w 0xe860338d6b0a76 0x238c47684b90265 0xf5617383d48267 0x416169810511ad))) (q (q (w 0x605a80010141 0x5644a584d9048d 0x180c2d940a1922e 0xfe61f28872848f) (w 0x22744178ed301bd 0xc8220bc91310d2 0x17cc49f43218caa 0x11d462f446d9282)) (q (w 0x1a545678c410a72 0xa1c14e44778a36 0x146c34a8333159e 0x11c32a8172850f) (w 0x127434f858d09c6 0x1dc2418da682e7 0x3fc2a1407798aa 0x127403b846f053b))))) (q (q (q (q (w 0x19540b984e30cda 0x318a03bc69f0b1a 0x127403b84cb01fa 0x138c2c6869f0cda) (w 0xa74631407782e6 0x138c2c6866d02e6 0x150a07ec69f093a 0x195400b852b02da)) (q (w 0x1a7c0b9849d0076 0x11ba14ec07709c6 0xa744c680ff19c2 0x138c2c6869f0cda) (w 0x1de07e807702e6 0x1dc03284751349 0x163434f849d01fa 0x138c32a8cb880ef))) (q (q (w 0x3a140f48cd281fb 0x4a079c2ed01e6 0x2004039809d0b5a 0xe4c1c683271bfe) (w 0xb3419f80f30646 0x18411e8233047e 0x4e2dc85e50bda 0x1852039c789002d)) (q (w 0x214c3d940f3967e 0x193c09c40ff9526 0x6ec53f87950f32 0x319209cc0d50802) (w 0x5c2c380c51482 0x18fc2da40c585fa 0x7a6271852682e7 0xa7649e81131289)))) (q (q (q (w 0x1a8c32a80170196 0x2512065c2f70356 0x6ae00b893d05a6 0xcce2e98a651ded) (w 0x6ae00b81ab1281 0x6aa19fc1e50d21 0x81454e41ab8caa 0x19a102c6070b66)) (q (w 0x325211dc23b028e 0xab455d44b98a0e 0x111c78b42ad8a9a 0xc1a274c3891d2e) (w 0xa0e2c782830092 0x132a292ca9119d9 0x2e52295c3eb19c6 0x56445345318d3a))) (q (q (w 0x15b62578539912a 0x21f22bbc585196d 0x16661b7858785ca 0x49c41884e10b0d) (w 0x27c420241278b32 0x290a2ccc8a30b0f 0xc0414a84e109ba 0x289c270c8310b1e)) (q (w 0x166409389bb0322 0x15b444888a70e5e 0x22641d68894824f 0x166405181648b33) (w 0x15b444888a700fa 0xbc2093c1271116 0x59615d82ef12ea 0x155c2e48871062d))))))) (q (q (q (q (q (q (w 0x2d417789bb02fa 0x1bac366808f095e 0x399c0b2801d0da2 0x88409383370e5e) (w 0xdec51a812b0542 0x25cc53684630e8e 0x1c1c178408f93e2 0xcdc0478975126a)) (q (w 0x23e4f882a10e5e 0x85c49d801b1175 0x91c00b41658e5e 0xa84257870702ca) (w 0x5961c8872f066e 0x133405182e10575 0x16cc2da8605073e 0x38c27e872f066e))) (q (q (w 0xdec73381fb011e 0x29b44b985b90e8e 0x101a10bc2a113e2 0x1d1c4f882170542) (w 0x5c496421786f6 0x38c0b28247042e 0x16e473381fb011e 0x1d1c4f8897306f6)) (q (w 0x151c0ef875c811f 0x56432a893d0542 0x27c4202894a82cb 0x67427088d4842f) (w 0xcd40bc42218322 0x1e1417188d50b1e 0xcdc10b89110442 0x5e60b2808f0e5e)))) (q (q (q (w 0x76615881d9180d 0x28c1e2884911a5 0x20c41b781d90576 0x136439783370542) (w 0x243a10bc17902ca 0x25415d80a3078a 0x25626c82b10036 0x25446682e31091)) (q (w 0x85c39783370542 0x2560bc8165011e 0x23c4f88405122d 0x26c240408f812a) (w 0x16e42da85b3159e 0x28bc67f8e0b09fa 0xb9473382f103f6 0xcdc16f866d0706))) (q (q (w 0x25426c874713e2 0x5e404786a302ca 0x38c0fd8172811f 0xe0c33d8e670b72) (w 0x27c426484cb09fa 0xaec05183c50e8e 0x1cbc19b82a1011e 0x23e0bc816509b2)) (q (w 0x25643a883b12e1 0x8044f883e117f1 0x1c0437687250002 0x1ca436386b90daa) (w 0x7409387470542 0x19dc09a8cff08c6 0xcdc15f89f1066e 0x33fc071859f0e5e))))) (q (q (q (q (w 0x3c12000c2a113e2 0x4052887518f2 0x7404781270eba 0x19dc09a8cff08c6) (w 0xa8419b82bf13e2 0x1ca435c40018e5e 0x33fc23181270dda 0x2964f883370cee)) (q (w 0x24c05282e50169 0x743c280010966 0xafc4f88677026a 0x639782a1066e) (w 0x2da4324824d0699 0x24e0b8866b092a 0x174c00f86b90b41 0x1ad41df8d6c814b))) (q (q (w 0x43205ac875003e 0x28c22980b50dfe 0x874052867b09fa 0x2c6c1c18e6702fa) (w 0xaec05789370e8e 0x1cbc46280ad14d6 0xa84093808f0002 0x19ec28189f1066e)) (q (w 0xe0c733821d014a 0x49c3a389f11636 0x29ac0568001003e 0xcdc15082bb015e) (w 0xb9404788c50e5e 0x23c4a6808f118a 0x80404b810c814b 0x1c043a382a1151a)))) (q (q (q (w 0x7c36a87250d72 0xcdc33b8463024e 0x44f88cff0456 0x5c41bb82b8812f) (w 0x253418982df0d4a 0xc2c091812b16a2 0xcdc33782a10562 0x161c4af87470e5e)) (q (w 0x25c3ae40ad811e 0x415080978aae 0x399c0be89f119fe 0xcdc33b80ad0706) (w 0x294000874713e2 0x2b626d8e3e814b 0x28d40be812b012d 0xa8448c837b1cce))) (q (q (w 0xcdc33b80010e8e 0x27c404780a519fe 0x2e40d180668003 0x164c1828153008a) (w 0x25e08a84f4811f 0x2960338d6b1405 0x19a05ac4d71409 0xbcc37140b9851e)) (q (w 0x49e57b86e0821b 0x9ea0b2c2f50cd5 0x195445341738492 0x68e34a822e82f3) (w 0x1312100c3651dbd 0x1ec0f0421787d6 0x1440bc8ba900fe 0x1c64034804f009a)))))) (q (q (q (q (q (w 0xdfc78a421d8eb2 0x1da210ec2e7043a 0x22341ff8401148a 0x5e45d485470376) (w 0x1a4027804d00a2 0x16340f488988443 0x7a610e888b0442 0xb8c06a81bb0a49)) (q (w 0x1ec03e890310fa 0x13402881791752 0x782110c069009e 0x2ea403f807b05c6) (w 0x13c026805102f2 0x22143b8871d00d2 0x22141108ac303d2 0x874445817903d2))) (q (q (w 0x5e41698ba880ff 0x1a4027804d00a2 0x1f3a03fc07f1146 0x228c2fa8c4f1136) (w 0x2ea403f88ab0076 0x13c026805102f2 0x203a03fc8a700d2 0x125400541e18a32)) (q (w 0x1a941dc864902d2 0x87616988a283d3 0x14e43c486951131 0x337a110c8a7112a) (w 0xd0417080fb0e9a 0xe3a07dc2211156 0xb841bf80fb0482 0x884455834100fa)))) (q (q (q (w 0x6c10e40fb910a 0x1fc440887d1132 0x1440bc8ba9114e 0x22ac034804f009a) (w 0xbec07d422f8442 0x2204418815b1116 0x3ee10e88a700fe 0x1dc437c80d501cd)) (q (w 0x1f404084010836 0x1340288ba900f6 0x28c1178069009e 0x226456b83d9075a) (w 0x22544538179002e 0x22342c980fa80f7 0x5c44c84d900f6 0x2ea411088ab112a))) (q (q (w 0x1fc44088a702f2 0x13c026805100d2 0x13e27f8b86809b 0xcfa028c57d0419) (w 0x7146bd406982b2 0xeac03dc1f703f2 0x250401d894280fb 0x20630c8a5100ff)) (q (w 0x2192073c2a90739 0x21744308ad515ae 0x1ee43d387610302 0x21d42a38a150f66) (w 0x3ee2b380310066 0x14ea0acc2d310f1 0x1e3c3774179893a 0x211c4ef80eb0ca2))))) (q (q (q (q (w 0xc4016802f0066 0x56c16f83ad0146 0x279466f402d802e 0x168c42788570af6) (w 0x21e416f802d1d4e 0x28c283803b02b6 0x1ca016c017075a 0x21c40ac802f8d2a)) (q (w 0x3ec2b38865005a 0x21a2016c86110ea 0xb643a802d0caa 0x25da018c1710679) (w 0x8e412d40338bde 0xa9c4834073877a 0x35ac2cd8d6c81f7 0x606272834282b3))) (q (q (w 0x139c1bc862b0a85 0xcfa106c1670d3e 0x87650c87b70ffa 0x23b446b841712ad) (w 0x242a10ec21d0443 0x24ac40f88cf0052 0xa6026802d11ca 0x13f401485ef0439)) (q (w 0x87601d869f0a7e 0x874117c507002d 0x1a7c0b3820d0a7e 0x836273804b084a) (w 0x87600d890300ed 0x9061c68dff0645 0x83632a820d0c79 0x133426484dd1851)))) (q (q (q (w 0x181c26e8428848f 0xa144188301052a 0xa16186806684b7 0x11f204bc535012d) (w 0x30a457084f90bbe 0x14443c4865b07e2 0x195400b803b0192 0xe2c5b9800a8573)) (q (w 0x89a171cf170712 0x6fa113c2e300ca 0xbdc48841bf8572 0x7ac3d9837f155e) (w 0x25242008a190a5a 0x253c4a389211cfa 0x195400b84af1392 0xc7400b41eb8572))) (q (q (w 0x196432242e38caa 0x16cc443822d0c8e 0x307a177c5db1002 0x30a412383c90186) (w 0x2a7432a80171afa 0x13cc0f581bf05de 0x195400b82ef1afa 0xfd2123c1eb037e)) (q (w 0x5c6be84f3088e 0x7ac123863d0caa 0xb1c61742ef837e 0x192c1488235046e) (w 0x8de32d865f0cc6 0x63c0e682fb0505 0x195400b806d034e 0x96c73f894e839b)))))))) (q (q (q (q (q (q (w 0x132c27e81cd185e 0x1fe44f88237098a 0x195400b82ed12ee 0x176c30385ef0572) (w 0x18141778065093e 0x16bc614844d037e 0x253a0e6c1eb048e 0x13d427e823795be)) (q (w 0xca419383770656 0xae42d781cd0236 0x7ac123863d0bde 0x19740f841cd837e) (w 0x1b20f8c58f0c96 0x42416683d31012 0x8b40f8804b185e 0xbb4157818d0462))) (q (q (w 0x13cc5b185b51d16 0x1942ed849f039a 0x91c302841105de 0x195400b81bf03d6) (w 0x63617b88388213 0x288a064c0c9129d 0x10c20dfc67309fa 0x15bc1d384c308f6)) (q (w 0x14ac60984f509f6 0x2af4573829900c2 0x272426e81bf0fde 0x32407182650b1a) (w 0x6fe32a80170212 0x6fc03a89030299 0x5c08482650b1a 0x69c12041bf8caa)))) (q (q (q (w 0x113c04e8cab040e 0x131426484f507d6 0x5c26e829900ca 0x271c76141cd8caa) (w 0x3a1c19586790fd2 0x13f40a682fb035e 0x38c26e8299039a 0x19540df80170192)) (q (w 0x9940df818d0212 0x195400b810909ba 0xbdc41c8dd28193 0x195400b810909ba) (w 0x143c501414d817e 0x32412d8dd2831b 0x6fe05f8655002e 0x2d344ab863711bd))) (q (q (w 0x2d8c4ee85ef0b72 0x182c6be8b291cae 0x2c225837709fa 0x361429b8f0d0712) (w 0x2fc0df8c2f05da 0x42426e818d029a 0x89c0648655002e 0x5340df8c2f05da)) (q (w 0x35640b540bf8192 0xbb4171863d0236 0x2fc064803b185e 0x5c08484dd0992) (w 0x25c142414d8caa 0x20a04bc655002e 0x1fe4398817508f2 0x37cc09986550ff6))))) (q (q (q (q (w 0x5346e980970512 0x42426e818d0192 0x20e05f8655002e 0xcac4ec8377046d) (w 0x36c2f7863d0726 0xbb410584fd017e 0x35f40648511185e 0x53632a80170106)) (q (w 0x2774050c1050141 0x14440a68ebf1d0a 0x2fc32a80170106 0x20ac1a888bc8107) (w 0x253c488802d009a 0x20c475859300ea 0x195400b8109017e 0x2e4a03ac6551ba6))) (q (q (w 0x14440c3809701e2 0x634064808300ea 0x195400b810909ba 0x97c0c34075817e) (w 0x2f1a041c5111e22 0xa9c4bb87f90e8e 0xbb4144832b0bde 0x2d6418d842b177a)) (q (w 0xfac063806d00ce 0x20c35484c50992 0x19b405f80c9031a 0x13742c9807505f6) (w 0x25e32a80170212 0x18bc4c284c30775 0x6a41b882310596 0x2ca45ac81af1d0e)))) (q (q (q (w 0x1aa404b860b1afa 0x2fc2c982fb0cda 0x3240c680750106 0x195400b810909ba) (w 0xb8c4f88252812f 0x22a416d85ef0e76 0xdfc4a388d51ae2 0x374c04b8107129e)) (q (w 0x1374064818d0106 0x42405f8075018a 0x22f406a8655002e 0x2fc03a8911018a) (w 0x374205fc6550212 0x2d6410481a7040a 0xfac063806d00ce 0x2fc27e84c50992))) (q (q (w 0x1d404180971ba6 0x42426e80c9031a 0x388203ac655002e 0x2dcc62a804708de) (w 0x195400b8ad7045e 0x8741068c268107 0x136456b808302a6 0x2f4a041c655002e)) (q (w 0x6c2c7815b05f6 0x195400b84d90106 0x8ec079809c8107 0x13a42d9844702d6) (w 0x333c5708df11086 0x84404183ad005e 0x2dcc00b84b90016 0x213204bc655045e)))))) (q (q (q (q (w 0x49c78685ad04d2 0x25c23a8067047e 0x12e400582111b8e 0xbc4ee80ef05da) (w 0x2dcc00b8ad7075a 0x1d40418655045e 0xb7c17b8012813b 0x19c11f823d058e)) (q (w 0x2ef2009c65508ea 0x111c03381a701e6 0x4c6678ae100da 0xbc04e851d1c96) (w 0x5c26c8ad7075a 0x20c32a822f16e6 0x3cc1b8401380ea 0x111c0d2842b195a))) (q (q (w 0x333c570852700da 0x2dcc1d6802f0136 0x136428e8083045e 0x27617d8655002e) (w 0x27423a8e2b1899 0x136456b851d05f6 0x2f3204ec655002e 0x13640dc8859011e)) (q (w 0x8e4009809d075a 0x5c56b84750bda 0x1d40418655005e 0x23c2d584f2811f) (w 0x23e03a8655045e 0xb841e0832d1849 0x30a417684131d0a 0xa7c0478ae1012e)))) (w 0x20c009809d13ba 0x28c56b822f005e 0x195400b8075075a 0x27)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,30830375736082308503060484),(2,136905305038960),(3,11806208974138999431207),(4,11363464596172608692259),(5,13825851550),(6,8892389116447317893286),(7,8892402623947866644649),(8,9445872503451561664681),(9,16712032475),(11,136904634491092),(12,905329640121639065),(13,1121528813467279513),(17,6287856493274704590360276205879300),(18,229254751756307),(19,37782916652445147639250992),(20,76169706198141217603813448),(21,8892344063958369771673),(22,7),(23,1139547610359275739),(24,8892344074403931758745),(25,25637543995),(26,1711436585058869325),(27,61662338058802992224895112),(28,4169459615995359879209),(29,16980582641),(32,145138219417609),(33,145140366901257),(35,11275534473),(36,13423018121),(37,13423149193),(38,17),(39,1531292598487629901),(40,39881687943916750231799607849148293256),(44,15089778950057228369924),(45,1139541013624791229),(46,13577312604387119996969),(47,1139547609687924923),(49,14021128846213328314451),(51,13691617436),(52,1720511961081839726),(53,222654191763462),(54,959373385405841557),(55,72846303896839356083912868),(56,959378883769442473),(57,633897844407917567531686363296),(58,16711942363),(59,9187564039926101573800),(60,131954281685163),(61,574474000668197213549538648200),(62,5213153742139295092640780224110728),(63,16980328560),(64,16980517057),(66,279797420867366041439740936196),(67,4058770143806306730046),(68,62129588224062),(69,13020446739),(73,5192893615759762686655897225527449),(74,9149882323426393341968),(76,126033542186047456325828627),(77,9187541526327622066389),(79,1269911),(80,5050914272049438084623775300067381),(82,8302007727800288903324),(83,25692699239114520993619976),(86,1117016417209884755),(89,10182836931263069331474),(90,123709353992393),(91,873797844385079445),(92,918840438735315100),(93,927847638929727662),(94,959373384130732181),(101,1121528262839247029),(102,9298240005715929661564),(103,75264524615074074403963049),(105,13171227496598783426568),(108,1153060608600088757),(109,1085498367852109997),(110,37782326334113491792052244),(111,309504657153548784910167228420),(113,15704498285),(115,1787965339372404740),(116,4169459615994957127721),(122,20770505944285039661141363574922330116),(123,1878129702909657138),(124,229255355711523),(125,16644522035),(126,75264192573685146551132296),(127,30575915328707469306310658612498317353),(134,869297544567791780),(137,131956026089575),(139,873801142920011931),(140,102766074049470690270683189),(142,986394983572717723),(143,14315182367881767813124),(144,1157557611157397679),(146,9445818460807668277424),(151,11806208975238511067165),(152,8518921538190855140360151659233284),(153,8855473088860077228084),(156,463915846495182873),(157,116558635663509),(159,1067474620675244219),(160,1139541563380555949),(161,126456656363687),(162,7600927858111322349730),(164,139104932552885),(165,1121524965176991913),(167,229254751731771),(172,8301994212053134778540),(173,9187564043776003055800),(175,158331889221656),(176,213309551026204),(177,309504657153548783260899786756),(178,72846082535912671397937305),(185,115463631902535847145472040),(187,8892375605648435757214),(188,9445818456959310561481),(189,1725007315579060283),(192,574472188312593557670917079208),(201,131945355190313),(202,1042465502581863159758189543428),(204,155033018785815),(208,10773132750418941878306),(209,1139547610694820028),(213,138555177173204),(214,94569275629730),(216,563009331613106212),(218,170428664717347),(220,76171182144862936817533125),(224,10847144907794660253730),(225,508963387104206889),(228,8523323606392395554974),(229,1071985917353828522),(230,75264266338149490230821045),(231,126455515504802),(233,1400688210837250107),(236,92369177747509),(237,108207716346633462591586388),(239,14631469139),(240,72846082639509208333557920),(242,14631305279),(243,65289853036066927204966422),(244,4888650044064751854962995279298734),(246,1013423178809458849),(247,954852741670437013),(256,1139547607875887268),(263,72846082585455016682102953),(267,990910679573143747),(268,7969952763192703098921),(270,1121528813467541657),(272,9298194946629106466918),(279,1121522766153752795),(292,210014304608303),(294,15906611389),(298,1612345298024710191),(299,170428262187033),(300,16980353229),(302,3136225748696628109331),(304,131407411994782),(305,7527113854721228750996),(309,138555110015085),(312,9445746396616224940189),(314,96718677547956825762406441),(315,8744797139563191902377),(317,11215908654132681343016),(318,11216124826914795126824),(319,4132358929828213522438),(320,11216124835161333661736),(323,76473745650166571187478708),(331,1071985916682657967),(333,8892344074404401520797),(334,138554573111514),(342,227054654545955),(346,102761830983068566870712357),(350,210022761496762),(352,20770505944285039661141372371015352324),(354,486442641329135657),(359,13135613073079688339529),(361,8389533799),(364,1535786851125076009),(372,136349642924089),(374,16711630906),(387,72846340749793457857699976),(391,948299853193923863182257569851),(396,231453774725143),(399,6863004042621630111892),(400,136905305702511),(407,534977052211647132945283401619005197303812),(409,563003835665784909),(412,508965586127536169),(421,1541621604640814286542195166150660),(424,37781330178391269171052548),(426,56826302738914859434000457),(428,1040442578087477443),(431,9335043405377388781716),(433,106115020071065),(439,9187564039926906888345),(442,1153060608600088763),(446,11806425149669892284448),(448,210014304739375),(450,210014304690223),(454,864794495098929322),(458,8301940162808614428822),(459,8486484168587598823507),(464,9445746394417000186012),(466,8302007725050973118649),(470,1121520016971964564),(472,4612172440176251281444),(485,1468229560260165703),(487,126034132625999394608021571),(490,108210298332287599280373801),(491,1067474619869798548),(494,65305546098163960627262069445190795268),(496,1711436583582212125),(502,4612172441275964235818),(505,14905428604010761609250),(507,116561924366530),(508,1603340848153141321),(510,188021387845654),(513,869297544567824553),(514,1711436585461309493),(518,13624737991),(519,136352864313413),(521,1121520015763841193),(526,72846488539946320928448670),(527,4612068861783069597721),(528,12101573061447455899656),(529,7464768567526741948844503527030790),(530,9187491968587631108232),(531,1053937981793280162),(534,11585118260682169860122),(535,1080994218401947820),(537,75264192573689543724851349),(551,8634062631925674623125),(552,960756323050513455011801989124),(554,1396151622773940246),(557,1139539913106489500),(558,32522068879422984747060014540601052949992112701444),(559,1139534415615500477),(562,170428664864793),(563,441397848157077526),(564,441397847821606937),(566,131957100593263),(567,9187564039926101622920),(569,1878047777616207907),(571,1139547610023633077),(574,8744747601617900372123),(575,9445746396615688134809),(581,184723389907016),(582,9445872513349985247413),(583,762600988545306953025147281458),(588,37781330178388520391983108),(592,1711436585461522509),(593,1139543212648308949),(595,1751961281230929926),(600,1139541013624758421),(602,8892344059559786389657),(608,596759038729724008855957414057),(615,9445818464107142906029),(617,227054721654840),(629,309514631529484418341838831620),(630,633900262407274882161853071512),(632,864783491727269925),(641,28110624701342274331738116),(650,1523770),(651,136353670561861),(654,1013428677709832349),(656,9445854485755859476633),(657,7870456373679777930733653311225860),(659,9187523507530461880501),(660,1071984270165729319),(663,199019188805706),(664,1139539913442238657),(680,196819964190787),(681,231452701147158),(682,9187564022331767832712),(692,112163139592373),(693,126035128862774862024933380),(697,495452588557713446),(699,77380144857966264375058601),(704,8892393616748611903657),(708,70126220865768382243831944),(712,1139534415078301844),(714,71637525696214962529476771),(715,1139534415078531225),(718,76472860044298904206246048),(734,199567937781810),(737,132507192058014),(738,195720250826797),(739,77380144857965714686615757),(743,136355548881003),(744,14021182889409192509485),(752,2974053),(754,138554573168874),(755,70126220906305177406480579),(763,1058449279075770522),(772,918840439607877786),(776,112161730027669),(777,11437846119086717026326),(786,1139541563380416668),(792,129758144356522),(793,3615931167705336840230),(796,1324112719359836199),(797,69521056948147319164600372),(798,132507192090782),(809,237501088940082),(816,9335115474518916210876),(818,6936791016167085154457),(819,77380144655277889911382176),(820,77379554481075717200683161),(821,72846082535912671599263897),(832,17531121683048929698119686),(833,382840057213919257),(854,14351864145614343290884),(856,14499438098204019703812),(857,1769969080590188548),(858,14647012050793696116740),(859,14942159955973048942596),(861,224853215019014),(862,563012083211010128),(863,126456656355490),(865,3514709),(866,3547457),(867,229253677752355),(870,14315015698961427202052),(871,1541621601013594069809542570573828),(872,14610163604140780027908),(874,14942204997467551956996),(875,124824616366432827151122451),(876,213858098741254),(878,217706389438470),(881,869297544769216676),(882,233103042428978),(883,231453774987314),(885,3252501),(889,3449113),(891,3514649),(894,3219739),(901,3219749),(902,1541591888941272553707278082113540),(903,210019607330926),(904,3252519),(908,3449129),(916,208915598319661),(919,3416373),(920,3449141),(923,3547445),(926,3449143),(930,3383611),(931,3416379),(933,3547451),(935,382846104058011673),(941,3984938119419493163028),(942,229254751731762),(943,235302065684530),(944,3514711),(945,3219787),(946,3187015),(950,3481929),(951,1400663469476839432),(954,3219805),(956,196269000269892),(960,812122518387698581976068980742),(963,3449173),(969,3449175),(970,3800470677032324612118),(975,37480131844748977207640068),(977,213307940339721),(979,3416421),(984,231452701007907),(987,3481959),(990,3383659),(991,3416427),(993,3481963),(1000,3481969),(1001,170428463489049),(1005,93090424349583742737989661),(1009,72846340749790159054356616),(1024,130857655943341),(1027,25692699261632521009700884),(1030,14647174186978827886626),(1034,208915598417965),(1036,767553956632040318834944638980),(1038,831994842449396930543895257113),(1040,1062978720179380399),(1042,11806208975238511042597),(1044,96718677547956825762471984),(1046,4612100382032457539620),(1048,1121528812863496361),(1050,2398346977998698528809),(1054,9187564039926101582008),(1056,1387144423317872681),(1058,139104395993269),(1060,11363757331797856657449),(1071,14630977559),(1081,195720318378052),(1085,170428664791065),(1087,8043739782374401204373),(1089,89462576903015238763577379),(1097,267415602438437107638873694244),(1099,1153060609002922204),(1103,4058747620859293802546),(1153,1121528811856863385),(1205,7121298999197035692195),(1207,215507366182918),(1210,1711436585461358645),(1211,25636487227),(1212,139104127639708),(1214,3383607),(1216,188186834760201105790816354310),(1220,14499483139698522718212),(1223,1071985916615409820),(1228,1396149973103820825),(1229,3481957),(1233,140754468577483),(1236,103366643802266),(1239,1630365194897940522),(1241,1603335349118509092),(1247,3514697),(1251,3383679),(1252,15705358435),(1253,3416405),(1258,1607831801718931476),(1259,139101912703165),(1262,1135039062929211444),(1264,77380144655277889508679840),(1265,29622077164319030540410921),(1267,93695551346686258298617860),(1269,3383639),(1272,3416445),(1273,139104395894977),(1275,1711436584052072507),(1281,990910679573176521),(1284,139104396091548),(1287,113262516822174),(1292,196819964190793),(1293,1387155418501259289),(1295,1387139475112747028),(1296,23891599365),(1302,1153060607593291957),(1304,99517682000020),(1307,139103993340097),(1308,1711436585461358651),(1316,1724938037488025636),(1317,1121520017038909593),(1318,1135039063399309484),(1322,1067481769648562348),(1326,136355617038435),(1328,14228742341),(1335,208915598762076),(1336,103366643761215),(1343,188021991850009),(1345,307043285955926035161032032260),(1346,9150666053127594803268),(1347,495430047629721638),(1350,208915598762044),(1351,2547993),(1353,1612345298024710185),(1356,180324806451208),(1359,486442641329258546),(1363,210563725279268),(1367,1878102211830980715),(1370,186923151433796),(1371,13577312605488510672937),(1373,227055728476210),(1374,3449189),(1376,11584848046354197815322),(1378,242661940067096226279310377001),(1379,3449191),(1384,1612349146651181097),(1387,1121520016971964612),(1389,8892402629444485013660),(1393,563012083210747952),(1394,508967238280806459),(1399,1603343596931948585),(1400,210014103412795),(1402,138554371817629),(1407,563000535318700054),(1415,139103322218668),(1416,139103053717676),(1420,131957302050973),(1421,172627352576026),(1422,1071985916682657962),(1423,4612194985665668710460),(1424,4612194985665668546608),(1426,1085498367852257482),(1427,72846562326919315621159088),(1429,1630397080936497259),(1440,1153058407294771353),(1444,9445818464106941358256),(1446,563010433809350718),(1447,1878060424416108612),(1448,11363613216609780801565),(1452,132507057873052),(1453,9445818456959310471328),(1456,65289410679062857581273236),(1461,77378373745326615895974041),(1463,614091105568206139407254225089),(1485,170428262187030),(1494,210014305083451),(1500,11363577187812761837597),(1501,231453775011890),(1505,1603340846676647972),(1512,16644915299),(1515,102266125508775),(1518,15532644931812305838116),(1526,8744810636617775857818),(1533,136355147202671),(1535,77380144848956864553558189),(1537,10182981076687983411221),(1540,208915598368813),(1545,98966449619093),(1547,104466155413658),(1556,13624737989),(1558,1711436583582261277),(1566,210014305083454),(1568,1153060607929000124),(1571,1139534415280119956),(1572,130305551278274),(1573,1603343596932210761),(1580,210474592166844187422956601364),(1583,139101912670389),(1587,209463542431794),(1588,1724175665335251888982071854546948),(1596,1751954682080706564),(1602,1139534415548391612),(1603,71939609532131683140452521),(1604,1711554783766814749),(1605,102770500966292360578662429),(1606,186922681638989),(1607,869299194237984938),(1609,23891640325),(1612,1751961285123244038),(1613,9445818456959310536905),(1614,1153060608600146101),(1617,139104395993275),(1621,112162871140533),(1625,1139515171880214698),(1630,7969822190145497145480),(1631,3615931167705135464473),(1636,195721459228708),(1641,1711436585125814331),(1642,25636487215),(1643,25636511791),(1644,562996687028002841),(1645,1711436583582310429),(1646,1387141674337476628),(1650,959372836119945369),(1651,210030746722351),(1652,195720317820963),(1656,1071986469458370723),(1657,1139540462862295221),(1659,563012082002993225),(1662,170428664815654),(1663,1711436585125765173),(1666,810737553594581141),(1667,170428262187046),(1670,215509715238918),(1671,31132459499919443769819140),(1682,4612172461069388365874),(1684,12483723315),(1685,495455339551465540),(1686,495455339551563849),(1691,1603350194001715241),(1693,70126220762172394527023240),(1694,563010433809129531),(1697,864788446912536744),(1701,873787398823288983),(1702,170428262039574),(1707,72846562344937564031951017),(1712,1058448727910678691),(1717,123709890928812),(1718,8302025742198999892116),(1728,119860190044231),(1729,139101912670395),(1730,112163139592379),(1734,846777897163497635),(1740,72846562344937562890952873),(1741,1013427025690697876),(1749,96718677547956825762471968),(1751,563009331411771418),(1755,6936804533563641110676),(1757,1135019818724311220),(1759,105565935427742),(1764,28110624723860272468590596),(1765,1139540462862434491),(1771,72846562344933714600403120),(1776,108207716346633461786116148),(1778,1117024661466939560),(1787,72544183289037725239132228),(1789,138554573144173),(1796,138555110064358),(1797,1711499815500619836),(1801,58337681405931763935813792),(1802,136352327213109),(1805,846776247090618516),(1808,120960977535173),(1809,8634067138823836885154),(1815,3615976216347537866802),(1816,918840439003709588),(1822,7969853728537095381128),(1827,13893099706),(1830,77379554359467530467483801),(1831,486442641530585138),(1843,11585118262331840045098),(1844,136352328220729),(1852,1121502422705283220),(1856,195719647174733),(1858,1135039062929309760),(1860,986394981894971547),(1864,72846082657525255842046111),(1870,990910679572783257),(1873,111225344855154132972478505),(1875,1013430876733087897),(1877,112162871017627),(1878,8301940156211544694937),(1892,16644571199),(1894,959372836052836505),(1898,842268249215500451),(1900,77380144655278989490118816),(1908,1085491219281576092),(1910,1116998272784769085),(1911,72846082535912671397879968),(1913,105563922063512),(1914,1085491218744877209),(1915,1603350193397997645),(1917,11476992165),(1923,1058458075168858268),(1928,1139540462862434485),(1935,563006582632587305),(1939,136351521906729),(1940,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c69581cd124d 0x3340508df713ba 0xbc0a58dfb1d0a 0x1d456b83d9045e) (w 0x4c1908655002e 0xbc03b8e20805f 0xeb404d84330296 0x8bc00984f509b2)) (q (w 0x195400b807515ae 0x50c76a8e22805f 0x8cc1918ad70296 0xbc23e823f047a) (w 0x136400984f5089e 0x1d411783ad15ae 0x1b32009c655002e 0x1344c44017809a))) (q (q (w 0x1d602686d0805f 0x1b5202cc04d00b1 0x1340354083809a 0x13435d406b805a) (w 0xb436c408f805a 0x13436e4097809a 0x1344b7409b805a 0xb4356409d805a)) (q (w 0x2fe01686b48143 0x1ada062c02d0d61 0x13428140c9805a 0x3be01686b2819b) (w 0x3432078c04d1a1d 0x1344c040f3805a 0x13464c4105805a 0xb463c4107805a)))) (q (q (q (w 0x13401681308213 0x1340168780824f 0x50e016827e8263 0x1e7a0a5c04d0695) (w 0x134541414d809a 0xb4026808482a7 0xb40268022810b 0x13401684ea8047)) (q (w 0x5d6016819482d7 0x1b3a0c3c04d13cd 0x13440c418d809a 0x6be0268450832b) (w 0xcba0dfc02d0845 0x13438641cd805a 0x134016835083d7 0x816026856a83e3))) (q (q (w 0x3d6016804d01e9 0x81e016804d0931 0x836016804d18d1 0x1a0208fc04d023d) (w 0xb02113c02d009a 0x58a116c04d005a 0x37a0b1c02d009a 0x129a06fc04d005a)) (q (w 0xf72117c04d005a 0x148a11bc04d005a 0x1346e4423b809a 0xb4026845c8483) (w 0x1360268094848f 0xb6a016c02d01cd 0xa1a04ac0d505d6 0x146c34286890962))))) (q (q (q (q (w 0x1364623869508ee 0x39e0098655053a 0x2514413820711d1 0x79c46942538076) (w 0xdbc41881d910be 0x195449e890f11d2 0x76607384d90026 0x136426480a304a6)) (q (w 0x25120f3c01301ce 0xec474885f15fe 0x13f4073801303b2 0x120c07e41d983ce) (w 0x163424e846f164e 0x4c10c88d281fb 0xa411088e90802 0x76400d836f043a))) (q (q (w 0x136432a81e709fa 0xa600980e70076 0x1ee43b08a7f1175 0x151c1cb84011526) (w 0x1484009891f03b3 0x39c03b869f0052 0x79e00988d30caa 0x56e2c782fb02b5)) (q (w 0x56c10cc01311a5 0x22ea10ec0e70052 0x19540ec41398272 0xd841d041d98026) (w 0x136428e80e70d3e 0x1a7c29081d884a7 0x87426c85270b1a 0x39c014815b03ce)))) (q (q (q (w 0xbb4538809483b3 0x1c5c38a814f12fa 0x21fc19382ec812b 0xef41bb81510c66) (w 0x2540ee826d076a 0x22dc1cb854705d6 0xb1c0c88efb03b2 0x8740dd82531cf2)) (q (w 0x79c29382f70b1a 0x148400984d90caa 0x39c014815b0d3e 0xa60098655127a) (w 0x24b40b584f11365 0x151c55d87a51442 0x256474829f03be 0x242c472881f02d5))) (q (q (w 0x25141108547012a 0xa40ef86550076 0x70c46940958026 0x14099893d121e) (w 0x2560098655012a 0x17d40dd8d810ae5 0x24f4487837f11a6 0xf5446940e7800a)) (q (w 0x1a443fd873d158e 0x13fc04b80168267 0x3c7c20080ff0a02 0x209c48f892d0a8e) (w 0x234c09985ff03be 0xec4a2890f0026 0x24f400981e50026 0x195404a82fd01ce)))))) (q (q (q (q (q (w 0x24f204ac0290026 0x54a073c0130caa 0xa7433780ff904e 0x142fa80130caa) (w 0x247c04a80e70036 0x4c014892d0026 0x157411581ea800b 0x114c64483e51366)) (q (w 0x1e9c4e589f1128a 0x1e440de81491956 0x11a453f879505da 0x151c20082fb06aa) (w 0x77c413891f11d2 0x6e06a81d10026 0x250423680ff123d 0x2514195803b0346))) (q (q (w 0xa400d8cd90d06 0x4c45d837f0026 0x4c014890f125a 0x1409c401b800a) (w 0x247c014801303be 0x24f4009801b0432 0x5a002c0130caa 0xbec336401b8142)) (q (w 0x138c34f858d00ee 0x49c39e802280ef 0x1dc089402385c2 0x77c4a2802311d2) (w 0x209c07380050052 0x1de00981e5121e 0x1234176817b0e1d 0xa40ef86550292)))) (q (q (q (w 0x1fc07385f50d2a 0x1a204ac01300ee 0x22ec43d873d0ff6 0xa7c0e188d31682) (w 0x1fc2fa809511d2 0x4c48780770d2a 0x1607380050052 0x1a617b883d0355)) (q (w 0x73c10782671691 0x15540fc81890d7e 0xa7417b86a3052a 0x195432f84e70092) (w 0xa400280690026 0x1dc418829c80ef 0x1de00280130caa 0x247a03fc4250009))) (q (q (w 0x24f404ac8d30272 0x1fc00981df0caa 0x1403480770096 0x33c08940698052) (w 0x4c4a288d30826 0x1a60738069000a 0x20f407e83af0a85 0xa7427186a3093a)) (q (w 0x140098655008e 0xa7203bc06903a2 0x1432a80771206 0x77c04a40778026) (w 0x12c03f802903a2 0x39c034807703a2 0x286c45d40698026 0x1cdc4968de11496))))) (q (q (q (q (w 0x34a407b86530f66 0x321402f8a2d0656 0x1a8c009802903be 0x1a451b89c90076) (w 0x1ca02fc655000a 0x1a8c18181711c9a 0x46405784be80e7 0x1edc0ed80731176)) (q (w 0xa7c3af86e50d86 0x8f411c82010c76 0x2c3c1b386870b72 0xa40ef805f09fa) (w 0x272401d86a30026 0x19540028069146e 0x4c14f88e880bf 0xec01480050196))) (q (q (w 0x2b44469407380d2 0x1cc37287b7127a 0xc844e4805f0826 0x14034803b146e) (w 0x4c32a802903be 0xa61048066800b 0x1600980051275 0x26a009cf2711b9)) (q (w 0x2a344b1403b8e22 0x1a62e7895a80bf 0x332039c0e30ce5 0x32ac4d44077826e) (w 0x2560d2810c80ff 0x3212034c32100d1 0x3a744bc40cb86ca 0x1b426440cf8cfa)))) (q (q (q (w 0x3de17c8db681cf 0x40a07ec9d70cc1 0x9a07fc1671a96 0x3a2013c5c904f2) (w 0x8d40fb40e98bf2 0x124c21c410383ea 0x3241f941138816 0x2ac058801a8193)) (q (w 0xf944ea8bc28037 0x4ce6b584c68233 0x3aa08bc1170649 0x26a09cc2d7151e) (w 0x23416b414982ea 0x53e016877e811b 0x58a0a9c383197d 0xa54726415b86fe))) (q (q (w 0x59e17f8b6a82c7 0x25520bac06b0e55 0x283c01b417b800a 0x15a44f0815102de) (w 0x125424d86a5041e 0x5464b58066806f 0x13241f780bd00cd 0x180c32240bd898a)) (q (w 0x68e393827c8313 0x6ae67482a905a9 0x19aa0ddc80d0135 0xadc33a41bd852a) (w 0xe1404b81ae8387 0x7842b48ce4835f 0x2ea0e7c17109b6 0x5bc05c40bb8712))))))) (q (q (q (q (q (q (w 0x1a744eb859d076a 0x1a945ad80fc8173 0x766256875c81fb 0x39a0edc0e319a5) (w 0x85c05e40e7842e 0x25c3d18130817b 0xb2417981ac8263 0x2fa0d6c34f059a)) (q (w 0x24404641dd854a 0x3c415281d8811b 0x3c600289428123 0x109a05ecb110179) (w 0x23c3e4418b8316 0x76624b8434811f 0x77e00282e91231 0x1220f2c0051299))) (q (q (w 0x195a0f3c1f305fe 0x1446241f5800a 0x85e00288f28403 0x13ba10cc005126d) (w 0x14494421d800a 0x8ae00289628443 0x256a11ac00512bd 0x143554253800a)) (q (w 0x97e002891884b7 0x2372132c0051075 0x141844267800a 0x9fe0028a5c84fb) (w 0x3822141c0051bc9 0x145424285800a 0xa260028e14850f 0x3bb214cc00516dd)))) (q (q (q (w 0x14764429d800a 0x9ae002826a854f 0x145a157c005081d 0x1427642b9800a) (w 0xb2e0028bd08583 0x132056c0050159 0x1407d404d800a 0x17e002805e81f7)) (q (w 0x39a2009c0050025 0x145fd42e1800a 0xb8e27b80f0800b 0x44a174c4f301e1) (w 0x19413141138b06 0x7e00f81ea84c7 0x10c2010c0210419 0x7400d41818302))) (q (q (w 0x7626b80a48037 0x24a052c4a9014d 0x324c11b40938d4a 0x1f61d4807c814f) (w 0x91a011c37f0045 0x111c07841eb88c2 0x8de22680f0841b 0x3c2123c44301e1)) (q (w 0x141c07842ed8896 0xbc628480f085df 0x3c217bc50b01e1 0x111407842fb8a1a) (w 0x46e08d80f085fb 0x3c208ac11501e1 0x144c07841118222 0xc0e28780f08603))))) (q (q (q (q (w 0x3c2182c44901e1 0x3a24078411d823a 0x3c627a80f08613 0x123a185c06506bd) (w 0x5cc140430d8c9e 0x14e02981ea82e7 0x7ae0b68a090d09 0x5b60b682fb0a79)) (q (w 0x8d2140c2e704cd 0x280a173c2530b76 0xb8466e431389be 0x9644eb4317842e) (w 0x62a12cc6870d0a 0xba20c5c3271352 0x93c113431b887a 0xc760fd8c8e849f))) (q (q (w 0x1be14a81e700dd 0x1a120f3c32d0a29 0x7942dc869905ee 0x802135c2e704d6) (w 0x199c00542e585ca 0xc8617b8cf285cf 0x1502194c11b0649 0x46c078432f892a)) (q (w 0x275c28f8684866b 0xcfe0b485c2867b 0xd0617882fb00cd 0x3c21a1c1350299) (w 0xbdc174434b823a 0x1a745878544869b 0x282422f80fc86a3 0x83417440fd86d2)))) (q (q (q (w 0xd7e17682e886ab 0x14521b2c2ed0b61 0xddc1c183b31b0a 0x59e1b4816686cf) (w 0xda6147823f1c99 0x19a088c11101e1 0x1a741a8827108e2 0x11c41a84271961e)) (q (w 0xd4634e83690bd2 0x1f424b8e130bd9 0x1f62c5853f0a7a 0x1f41268e131499) (w 0x5c42728cbd1c7a 0x42c04c407d808a 0x9240cb82268133 0x25dc2af85c50b4e))) (q (q (w 0x1fe43d287c30c3a 0x1d7455d86e50f9a 0xd442f24227853e 0x1f4142435182e2) (w 0x7942728351146e 0x1f600982e105be 0xdbe5e183e300ed 0x19cc33a82b70aca)) (q (w 0xdc63d287e90e52 0x29342f6846b05d1 0x2a400b43798436 0x15341328097009a) (w 0x2af4398855f057e 0x5c1a486750fde 0xf6c1bc809704ca 0x8ac11085b907c6)))))) (q (q (q (q (q (w 0x1f3424486208153 0xd243d38173005e 0x2a40d88565068e 0x8ac11082650b72) (w 0x8d404b8727013a 0x35c34782dc8153 0x12b4026437981de 0x2c841bc86e70956)) (q (w 0x19d40e081730fde 0x2a415b8197033e 0x26c04e87270e22 0x271c4be8cd7012e) (w 0x16e411582d306e2 0x88414f823504ca 0x4640cf802e8153 0x3bc4bc80ab0246))) (q (q (w 0x86415c8a9f0596 0xda413884db015a 0x12240f281710d3a 0x8d413285b90026) (w 0x1f41108217053e 0x1dbc16e411985c2 0x14c405c82b906ee 0x18e42ee80d703ca)) (q (w 0x88413282cb01de 0x10404d8711013a 0x3840e880970d92 0x18840cf81728083) (w 0x266c3e887fb0abe 0xafa05cc6e50dce 0x5cc11280551806 0x271c39b87cd0c42)))) (q (q (q (w 0x157c3d287af0f4e 0x12ac25680c5032e 0x46402080b9094a 0x25c04e86e90e4e) (w 0x99407085b905be 0x1f4054829f046a 0xe4400981d1042e 0x16c129404185c2)) (q (w 0x91434e89af1c9a 0x1f4430e81e504da 0x335c3fc87fd0f7e 0x8d402085b90bf2) (w 0x74410b807d0152 0x10617083910026 0x159202dc0d70099 0x2af403ec9f10386))) (q (q (w 0x1f2054c7fb0ff2 0xb9410b407d8f4e 0x282434d81668173 0x4f407840c5852a) (w 0x10414a866b049a 0x2e416f82e10026 0x4f619780ba8233 0xda4126811906e6)) (q (w 0x1a940b884b50cd6 0x10406282df052a 0x79417080130172 0x1534114801e8083) (w 0x19a062c55d0aca 0xa3c5874119841a 0x59e34e8e4d0d16 0xd9208cc1190b61))))) (q (q (q (q (w 0x17e404e41c18c1a 0x2c6c281168387 0xbb411b820d0176 0x45e4108cf10b62) (w 0x89611586bd0469 0xae405184db0265 0x88c11d82bf07b2 0x9ec02a821b068e)) (q (w 0x1ac04b861d0e56 0xe1c55e87310fa2 0x19cc5a687ef0fe2 0xe4411284890b92) (w 0x2e400981d105c2 0x8d410b829f04ca 0x1560f2822b0442 0x6c415c84db0a79))) (q (q (w 0x8ac2e48347033e 0x335c0ba81728267 0x19d459087e9138e 0x3ce66b80f282eb) (w 0x3cc05482af0481 0x4cc0ba8349005e 0x88413284870912 0x2a611585c909fa)) (q (w 0x1f3455e836f00f9 0x186c15b83470f9e 0xe442e480a9163e 0x85c132801303a2) (w 0x5c41158221046a 0x15405c82e103ca 0x14541c183ec80ab 0x17242d981fb022e)))) (q (q (q (w 0x17d40bd822b046a 0xb8402a85ef00d2 0x15611a82170082 0x59a03ec2ed0175) (w 0xb8434e8013067a 0x1540f280b90082 0x19a424b89d680ab 0x2a634e816708be)) (q (w 0x2e4020805503ca 0x43a099c2e10026 0x1b5c6a682bf0252 0x12fc07786390ab2) (w 0x1fa414f84a51a4a 0x1fbc39e87310f0e 0x3c2087c6fd0ce6 0x1c44087821905de))) (q (q (w 0x335c051809d0136 0x271c5b080d1013e 0x1fa40b884e5072a 0xb7c2e4867303ca) (w 0x2e400981d105c2 0x8d402a821704ca 0x3c2068c1330456 0xb840f28395013e)) (q (w 0x13f405c801300aa 0x8dc2d8405581a2 0xbc409e8dba813f 0xb442ba40d18d4a) (w 0x1692087c40108ce 0x5ec301825304d6 0xa7c37387c1021e 0x1ecc02085810442)))))))) (q (q (q (q (q (q (q (w 0x3446c285150002 0x12d407e822b042e 0x4c05c81bd02e2 0x17bc170805505be) (w 0xb8c056843d04fe 0x9a400581550a7e 0x3446c28e470d4a 0x6f40b884b501fa)) (q (w 0x15416f80130172 0x95409840ad85c2 0x15dc0bd84010a8e 0x186407081d1015a) (w 0x1042c082210d4a 0x145400087b30ed6 0x8ac10b80d11b0a 0x6f40b884b501fa))) (q (q (w 0x15416f80130172 0x9fc4c740ad85c2 0x1e1c3f7867b04d6 0x129415c8ab51c5e) (w 0xbec17782310432 0x8ac05684fd0682 0x16040de832b01fa 0x4c17082df02e2)) (q (w 0x85c14f80410172 0x13042d8401380aa 0x4e00981e48083 0x45404f8adb0239) (w 0x2ec194800a80ab 0x2b61a781c11042 0x1b205cc20d0b69 0x1de41fc40fd9b1a)))) (q (q (q (w 0x94c11082190572 0x268c755410f84d6 0x1a2411f82e901e2 0xfac1ac41298d0a) (w 0x17ec2a7889e8263 0x57404241338442 0x5c426d81e0827b 0x1450c817a82ab)) (q (w 0x576140825e800b 0x21ca0b3c21d0991 0x7920bac4cd07b2 0x146c18d41b1908a) (w 0x6c411a808903ca 0x6c6129825f06fe 0x7860d884a303c9 0x7840d8825b01b1))) (q (q (w 0x78661482e881b3 0x317a10dc51b099a 0x86c063845b06aa 0x8760d880d90a36) (w 0xb3416481a504f9 0x72111c45b018e 0x39c111836b06da 0x36428d821d09ae)) (q (w 0x36606c85970362 0xddc3df8b2b1965 0xc1417441b18f9a 0xe6409e839a843b) (w 0x88e08a80f0827b 0x1454051832d062d 0x146c22d82230436 0x86e06c821704be))))) (q (q (q (q (w 0x4f407283e30841 0x86c195839b0576 0x88412f82650026 0x36410b829f046a) (w 0x1d643fd8c3d04a6 0x1cfc39e872f0eda 0x8d410087d30e76 0x39615380d9042e)) (q (w 0x146c07286990251 0x17dc03080bc81cb 0x341405e406188b6 0x304c030814706ba) (w 0x1840f382ba80c3 0x30f41298c470146 0x1cec39e872f0ff6 0x80426b851b10f6))) (q (q (w 0xa9c11a8217053e 0x39406c801304be 0x18434c817880c3 0x18628d80e509ae) (w 0x136c28d81e10989 0x271c15e40bd80c2 0xc4c0678dca81cb 0xb2c18c40cf86ea)) (q (w 0x11541298c3d0ff6 0x94c61e87fb0e7a 0xa7c11a82a704be 0x1cb2094c0d9042e) (w 0x8c418b862501ca 0x145422d801d065a 0x164406780a30186 0x2f403084db0a36)))) (q (q (q (w 0x4a406c821704be 0x12740f585448187 0x136c05e80c30d32 0x15fa030c51b00c2) (w 0x18f205ec585038a 0xb8c02ac0550236 0x1840f240c3841a 0x33e11b813080c3)) (q (w 0x772003c0070191 0x4ec5f640d98546 0x1f340df40e583de 0x1e9c3ad81350d86) (w 0x1a425282870f5a 0x8d410c82b91896 0x9ac12982210596 0x1a32094c06104be))) (q (q (w 0x23c300413185ee 0xd2c08a85f6811f 0x83411b8d8300ce 0x46209ac2f7069a) (w 0x214310411992f2 0x2a042c11f0916 0x183c306813d866a 0x51c0a08134828f)) (q (w 0x47c0df414185ee 0x12242318620828f 0x1c2c0e18ae482f3 0xac400f81a10912) (w 0x35320dfc1d10246 0x26c02d87110c72 0x14544e3897d0702 0x20920eec54b0a9a)))))) (q (q (q (q (q (w 0x6440df866503be 0x7743d287551786 0x97c07d8a9f0a9a 0x6fe0e884a50a2a) (w 0x2d3c3e881790a09 0x70c39d873f0eea 0x15342a5805b1736 0x3ec0ae8039153e)) (q (w 0x3a412f8279094a 0x48c0df851504ce 0x19bc098845b0b72 0x8d410c82af0282) (w 0xe617b80610442 0xb8c3a3810b0629 0x7ec2f78af10ff2 0xdac10680b90232))) (q (q (w 0xcac33f8c5f06da 0x145412f8c9d0072 0x8ea01cc2f70282 0x1da40508ab500a6) (w 0x77412e87a50f06 0xcb413280130d06 0x152c2a68515042e 0xa842528c590162)) (q (w 0x145412f8217065a 0x18411082190282 0x129454f828900a7 0x50428a82170542) (w 0x38ba0bcc0610432 0x316402980b1029a 0xa8425282650cde 0x145412f8217065a)))) (q (q (q (w 0x173403082190282 0x64c14481790b96 0x50428a8039042e 0x4a411a8219055e) (w 0xd0c25e403980c2 0x17342e589cb156a 0x17d450c8d2d0f66 0x994337803902f6)) (q (w 0x88425282af046a 0xe615380610432 0xcac05c81fb1069 0x145417b81311e22) (w 0x10241f481d880a7 0x62c11e80b70c22 0x386c02282c71a76 0x21205cc58b05f2))) (q (q (w 0xc26a40858efa 0x8040c280d5004a 0x1b9c3df80b9135e 0x1fec3fc82670f26) (w 0x105461e83390112 0x94c132856706b6 0xb2c1538219094a 0x18412f823500d2)) (q (w 0x392001c3210072 0x8f418582c705f2 0x10bc1a640b986b6 0x3a8a05ccb190172) (w 0x2e2072c3390362 0x394133832105ee 0x94c11a806902f6 0x184001825f04d6))))) (q (q (q (q (w 0x129411382348007 0x1a416582170432 0xc030826b04a6 0x1fec07d86e68007) (w 0xb2c28a84a515e2 0x18412f821900d2 0x177c09a40038006 0x5040bd40b98642)) (q (w 0x39611a80030bea 0x110205cc0b90005 0xf7c1e7855d08b2 0x1b1c3ae809101b2) (w 0x26c2a384a50f4e 0x51a048c09d0ec6 0x2aec3c1872d0fb6 0x1ecc3e6855101b2))) (q (q (w 0xe0404b809b0122 0x9942cf8547094a 0xc144814102f6 0x18410c823504be) (w 0x5040014091842e 0x5ec2a8818681b3 0x1fec39e8ac701b2 0x39405c82170122)) (q (w 0x3c42048c26504be 0x1964bc811900ca 0x2e607d81dd1575 0x153407780ab0341) (w 0xf9c2ae84bd0aca 0x322c08f81cd00ae 0x1e0c3aa870b094a 0x129413280b90f4a)))) (q (q (q (w 0x16a02bc51506f6 0x2aec30980b98a96 0x3ec28a897d055a 0x214646805c81b3) (w 0x16e406c87830f96 0xa0c03280530246 0x105402b81d104f2 0x86425282650072)) (q (w 0xbdc0e185ef00c2 0x8d42fc825f012e 0x3ab414040538006 0x85c032805783be) (w 0xe417b80530512 0x14e00185ef04be 0x1b9c309854d0171 0x14a02ec73d01f6))) (q (q (w 0x4bc0af40538122 0x78a032c27306fa 0x32413c8ab70aae 0x1b2c382804300ca) (w 0x151c2a580d701de 0x1b9c309887b0306 0xdec13280fb150e 0x1f443fd873d0e32)) (q (w 0x2bc43ff86c50ffa 0xe420a825f0a2a 0x14c0308219094a 0x2f5a021c2350122) (w 0x1e40fb81f90352 0x10dc318805080cb 0x1942d985b514c2 0x151c4bc817b0b16))))))) (q (q (q (q (q (q (w 0x1b9c02b84e5008a 0x3ec00981df0502 0x10c16f825f00c2 0x12940298af10ff6) (w 0x24412f82190a2a 0xe001803900c2 0x3bcc07840399946 0x1a6417b88968087)) (q (w 0x7f440686fe80a3 0x2b0418880090332 0x115467e8bb91082 0x211410b8013065a) (w 0x194c39d872d0e96 0x1454252875d1576 0xc2b3803901f6 0xa9c030821904be))) (q (q (w 0x11fa004c2cb04a6 0x11a40998201093a 0x145417b8699094a 0x240bd803901f6) (w 0x86412f80030596 0xc028825300c2 0x8415a85608007 0xa9c3484009854a)) (q (w 0xe00181e48073 0x169a028c0d30abd 0x10bc17440538b7a 0x14c412c8c41047e) (w 0x15e001869d0a36 0x14ba030ca370005 0xbdc06540658636 0x2ac08440798006)))) (q (q (q (w 0x1a12042c4bd0476 0x146c001869d06a2 0x2a451b83508123 0x33a440640a98006) (w 0xd7c09e40ab8136 0xddc18e89ae8173 0x42064cc3d0be6 0x1ba008c0030d3a)) (q (w 0x266c0d985630322 0x32e2c286e50c66 0x93a069c0bb0771 0xe0c50f82bb043e) (w 0x194c65f80530e6e 0xa7c10c80af094a 0x1a402b80538402 0x18413582530596))) (q (q (w 0x2be0088013042e 0x36610c82b91c9d 0xb2c06c84db0121 0x85c14f806104d6) (w 0x2a2008c0af0022 0x2bc008809189ca 0x1840f2401183ca 0x85c009805280c3)) (q (w 0x244129826b00f2 0x86469682210a8e 0x440bd82530be2 0x794030826b046a) (w 0x4402b81e48023 0x1864f980028023 0x4600880810005 0x2a9c2af85e10191))))) (q (q (q (q (w 0x4416282668103 0x85c165826b094a 0xc0f28a370432 0xc03080568007) (w 0xe0f2807903ca 0x46c19a8c170681 0x15e28080208023 0x133c03383410535)) (q (w 0x180c2c1849d0b8e 0x1a3c65f40618d4a 0x9ac12982cb00a6 0xa7c10c84a50402) (w 0x1d3c030822080a7 0x2461a980d280f3 0x5bc048841f0a29 0x19245ac82b9092a))) (q (q (w 0xa542c28577001e 0x14c301807904ce 0x80466c825f0d4a 0x4c11582170432) (w 0x8dc1a540538006 0x2c941fb407985d2 0xac21d840914c2 0x13942c18603008a)) (q (w 0x5ac77a825e8123 0xc252822b04ca 0x36415983b08153 0x1294115819d100e) (w 0x884165826b0432 0x32c28a40af8006 0x58c06883671b0a 0x5c414a82ff096a)))) (q (q (q (w 0xa7c0b5825f0d4a 0x2a415c80af04ce 0x85c115826500a6 0xb2c1358219094a) (w 0x97a054c0130006 0x3bd4057c2a701be 0x32e001822b04ca 0x99a048c49d0121)) (q (w 0x85c02980910196 0x19c406c40918152 0x129411589e3158a 0x32e00182210432) (w 0x6742ea83471125 0x174c16c804e81a3 0x15342a580d10036 0x129411588070196))) (q (q (w 0xc15c82210432 0x6cc1fd800c8197 0x1cec3b582d50836 0x121c28a803d0002) (w 0xd9c32480bb00f6 0x12d40b185c70126 0x1a940b8829505fe 0x85c14f86030456)) (q (w 0x6a01ec0030b0a 0x1ec42a5819f009e 0x49c0b5822d0f0e 0xf4153825f01ea) (w 0x4c14f80cb04ce 0x2a404882210572 0x85c115826500a6 0x6e0018219094a)))))) (q (q (q (q (q (w 0xc1158265015d 0x4545ac8054807b 0x1ca41f0800880a7 0x272c4f884730eba) (w 0x3bdc00b40098f4e 0x1fbc3d2872907c2 0x25c14f8bbb1576 0x243d987f919ce)) (q (w 0x5ec2a3822b04ca 0xec202ac003094a 0x37203dc347033e 0x2461a485010162) (w 0x85a049c4ff0665 0x6e00d821900aa 0x1e1c2b180570975 0x4c00d4055957a))) (q (q (w 0x15e30181168037 0x187200dc01b03c9 0xc3404240a98386 0x18c39789cb0012) (w 0x172433983e10f4e 0x85c13289f10942 0x8ac00d82350432 0x128401740098006)) (q (w 0x67c5ee40638e52 0x12a40274085868e 0x1e1c042802f014e 0x27403187ef157a) (w 0x99414f8cd70122 0xc11585c9042e 0x6c11a80090ff2 0xe0404e40098432)))) (q (q (q (w 0x2600980088037 0x18e24e85830c81 0x44c593828d0015 0xc474880470b86) (w 0x332018c58309ae 0x4dc2af8e810452 0x12745ff8d6a810b 0x24635285830062)) (q (w 0x16e407186031aad 0x15c07140af8b0a 0x8dc2db40578b72 0x341c0d581ba8163) (w 0x4846a140cb8706 0x160c24e80630c8a 0x14f2031c6030b66 0x150a021c2ef0086))) (q (q (w 0x8e432485c302d2 0x127401880911ad6 0x3612018c4d70b06 0x246352816302aa) (w 0x182418185d90185 0x1f417140c380a6 0x17b203ec0530186 0xc2f540c38006)) (q (w 0x34e001822a81a3 0xa1206ec00315e9 0xc0dc40df8006 0xe001805e81cb) (w 0x25a02fc1b31a0d 0x13207ac10719aa 0x10b425584ad02fe 0x4ac39687451576))))) (q (q (q (q (w 0xa8413280cd16a2 0x45e06982170a2a 0x45c416855b0831 0x17bc2b88dd7090e) (w 0x16041108a190802 0x17542dc84af052a 0x339c2a3876b0ba6 0x145400087b30ff2)) (q (w 0x240f282ef00fa 0x15c208cc0d3042e 0x1cb408b8abb09a2 0x99c0ce8849105a) (w 0x1ecc3fc8ce70232 0x1f428a82a10002 0x85c00484af05de 0x174c2ea854703ca))) (q (q (w 0x26a08bc17b01a6 0x1b9c25584ad017e 0xec43f78ce7032e 0xcdc67f87b30ff2) (w 0x151c13282a10002 0xbbc03e40bf81a6 0x45c05f851500fb 0x79410b800902f6)) (q (w 0x1cb43a28e66817f 0x99c0fd88490706 0x34c2dc80af0b66 0x17c03740af8c06) (w 0x6440ce82670b0a 0xcdc39d80af0762 0x18403e85150002 0x79410b80d30012)))) (q (q (q (w 0xe14065405f817e 0x1fbc39d87f9157a 0x145420280010326 0x17c11a85c905a6) (w 0xa5a037c0d3042e 0xd7c130800b0176 0x1bc03ec2ef066a 0x794004805f01be)) (q (w 0x1464d822080bf 0x1fa426986e6800b 0x34c1508cff0fde 0x321c0f4406f842e) (w 0x1f4c6c2823306ee 0x15dc1008b4901a2 0x2404882950b0a 0x2460f286a5042e))) (q (q (w 0x12b40a188830099 0x16a42fe82c50956 0x29bc03b84570b4a 0x1e944cd87bd0fe2) (w 0x99c0ce8d370762 0x145419a85c30122 0xe44177800500de 0x1c5c135807b0596)) (q (w 0x94c10287b30e76 0x12bc10b826501a6 0x79435286190012 0x1e943de8064800b) (w 0x25c393817315de 0x1a430e82ef0492 0x1f343fc8005046a 0x9ac129807b040a))))))))) (q (q (q (q (q (q (q (w 0x99400484af00be 0xe440f2821701a6 0x6740cf81a2800b 0x1a44116822f0496) (w 0xdec3ab87f91052 0x652000c2a10002 0x8c09384ab0e7a 0x9940bd82a7053e)) (q (w 0x1412f821701a6 0x366c0f882008047 0x81c051860301b6 0x1a02fc26501a6) (w 0x8140b587570786 0x9ac12982cb0aba 0x1cf40cb808d00be 0x81c093822d157a))) (q (q (w 0xa9c01e829f02b6 0x428a80230ace 0x99400484af0c32 0xa7412f81e5042e) (w 0x29a000c00501a6 0xc5c0468dab025a 0x271c362801b054e 0x1fcc55e87310e7a)) (q (w 0x25d403d87ef0fd2 0xa7400082350b92 0x85c069800504be 0xc0418180668003) (w 0xd4c19782e6800b 0x1f8a003c6a505f6 0x3cc30f4009838e 0xd0200dc02f031a)))) (q (q (q (w 0x174400d40238416 0xbc0e1401b99ae 0x60098000807b 0x135c07340138562) (w 0x9dc2c0405f8002 0x3bba018c0010062 0x196000800f067e 0x1be35281690581)) (q (w 0x19c00584750b11 0x2c9c06e828d0526 0x1de2c185c3083a 0x2d40c7820902b1) (w 0x1ee00081c5034a 0x35ac51883d70311 0x179c03d805f00da 0x424e858309ae))) (q (q (w 0x170c6cc800a80f7 0x14745ac80628123 0x10a053c00109ae 0x127426b82ef1d4e) (w 0x44403340438002 0x7042d88091041a 0xd040c482910c06 0x24405b80fe815f)) (q (w 0xac69d81130812 0x160c27282f9008a 0x342015c001093a 0x114183843b08ea) (w 0x424e84e505f2 0x2fe18183548123 0x430182770081 0x31c014806c8083))))) (q (q (q (q (w 0x16cc04f8efb1c62 0x3b62014c001017e 0x72c00a8215028a 0x13343528d6d02de) (w 0xc041b1816706be 0x2d642ed8569018e 0x180c02080290bb2 0xc7c5eb40158002)) (q (w 0x2f4006806d038e 0x16c42d9809f081a 0x32020c0010c06 0x31240e583d117ae) (w 0x176c0638301099a 0x4301804116b2 0x62429980f08083 0x2c14884cf0612))) (q (q (w 0x2f400681c717ae 0x16c42d9809f081a 0x3630185850382 0x3ba204fc0bf00e1) (w 0x55c08082990182 0xa4c19783b70016 0xbd40b28171051a 0x21205fc0010d4a)) (q (w 0x2060c4af0a92 0x1a94018407180e2 0x1ee03d80a68063 0x3bbc723826903d9) (w 0x29e0008569041e 0xd0405f8f290531 0x2fe00081cf0526 0x15a424d81250531)))) (q (q (q (w 0x161400c81cf037a 0x32e00086a5052a 0x3ab40158b590121 0x2015c0010b0a) (w 0xbb44004091813e 0x83403f409f8c1a 0xc9a03fc2e30172 0x14c03f40238046)) (q (w 0x16e403180e280ff 0x1fe03f800081a3 0x3a9a011c0530046 0x1fa029c00105de) (w 0xbd4000407f8682 0x37617c800081b7 0x206fc2f30001 0x69c00040e3834a))) (q (q (w 0x3ce161800081cf 0x207fc3610001 0xd5c0004101869e 0x2ce00980b28223) (w 0x2089c2c90001 0xb1c0004117859a 0x31e06380008233 0x208dc6e30001)) (q (w 0x15a4000411f9956 0x48e69d80008243 0x2092cecd0001 0x4c0a54127955e) (w 0x4b675680008253 0x2097c3070001 0x4c00f413184c6 0x6600c8000803f)))))) (q (q (q (q (q (w 0x2099c4030001 0x2dc000413584ee 0x1b60368000816f 0x2086c10d0001) (w 0x323c000413d82ca 0x3de07b80008283 0x204ac0950001 0xdc0004143835a)) (q (w 0x3f607e8000806f 0x312056c0ad0001 0x32400040138026 0x60408000818b) (w 0x502040c1330285 0x44a064c3890422 0x4d405641138276 0x4ee17e82e88267))) (q (q (w 0x1c4040830301fa 0x1c608080df012a 0x20607181c51ac1 0x2ea008c38b0021) (w 0x2e409f8341013e 0x8a04ac0c9015a 0x3c1a011c07f0222 0x1fe1928323022a)) (q (w 0x1fa04fc3030275 0x5bc003407f823e 0x2b60518116800f 0x14a2064c2a907e5) (w 0x302400b40e38bde 0x3f60698265185a 0x99427f8501005d 0x180c014411181a6)))) (q (q (q (w 0xa60fa85b904d6 0x29a08ac05303c9 0x1a946ab864b0936 0x7d42c28295026a) (w 0x76c03d8040814f 0x97c232873b13e2 0x45410081f5014e 0x10606981e50a2a)) (q (w 0x28c3d3817504a5 0x1cec01482ef002a 0xbac06a89990272 0x88401f80fb0706) (w 0x45410081f50062 0x10413381e50a2a 0x174c09580cc802b 0x334c40a89f71636))) (q (q (w 0x119439d89f10e8e 0x145400a825f0662 0x99408a8201095e 0x3d40b0401581a6) (w 0x1eb44e386f701da 0xc09b80c10f4a 0x99406a825300e6 0x644056400381a6)) (q (w 0x2af43798cc901d6 0x27c033402981a6 0x2ec00583230406 0x404078811d043a) (w 0x1061778335000e 0xba41d1824702a1 0x7d408d81c9065e 0x1ee19a80070d4a))))) (q (q (q (q (w 0x2d2412385790909 0x19c13680bb0936 0x3bec07380510282 0xfc020807b0322) (w 0x99c2e1800705d6 0x15c03882cb066a 0x454100807d05de 0xc411080150d4a)) (q (w 0x1e06981e503ea 0x5dc07983d10999 0xa2c0e3800903e6 0x1614177821d0016) (w 0x1034174400983ea 0x170c004834b017a 0x7d402182ef066a 0x2340db804c8013))) (q (q (w 0x3ac16d81b51532 0x49c378873b0ed6 0x24133827d007e 0x35402182210092) (w 0x8c12981df054e 0x79400a81150402 0x1e069800704be 0x48424d82f10531)) (q (w 0x3bd402580bf027a 0x1c0fa80db0196 0x2954037400983ca 0x3c2c080ff0b86) (w 0x184004800700ca 0x54a007c1e503ea 0x1dc008851501f6 0x3c133804705d6)))) (q (q (q (w 0x7940fa80610596 0x8040038219094a 0x1bc2e1400f8012 0xdc09786490682) (w 0x7d42c280df052a 0x2072008c6a5000e 0x272c3b6877d059e 0x1cec39f81090f4e)) (q (w 0x3ec1c18257197e 0x29425286190a2a 0x1c10c82eb007e 0x207200ac26501a6) (w 0x27ac4df83fd029e 0x36427f87a50f5a 0x94c165810f07f2 0x99c00a802300ae))) (q (q (w 0x88415c80490022 0x2410080d5001e 0x8640fa861903ca 0x260698265000e) (w 0x1274031816d16b1 0x3e0fa802b09ca 0x145407d8c6703b5 0x272008c0d30596)) (q (w 0xe413a85fd0222 0x1e943d789c70d8a 0xc606982a704be 0x157201bc1070071) (w 0x22a020c2190062 0x10e0c881050392 0x5c0168c671029 0x34c12f80370136))))))) (q (q (q (q (q (q (w 0x205402a402d84ca 0x1fe44f8802501f2 0x90c021802d0ff6 0x60420584090016) (w 0x12dc19a83d907be 0x13f427f85010082 0x1c10c84a504be 0x99c24e81f50b06)) (q (w 0x522005c0d302ba 0x1cc5a687ef0bfa 0xb2c1298219094a 0x2c016c0d304ca) (w 0x3c12982cb0022 0x7d401580d1054e 0x12940f2800904be 0x2e06980070432))) (q (q (w 0x36011800d03e9 0x23c3a282510621 0x16e46698d3d0fd2 0x145407d8331001a) (w 0x159c30c859f0046 0x12f2006c0d303ea 0x1fe43c380250166 0x5c37580370ff6)) (q (w 0x99410c84a500ea 0xdc37480b2801f 0x1b9c4e384bd0556 0x20543f787e90f0e) (w 0xb427f8501001e 0x97c129826b0596 0x34c1538219094a 0x9bc02e8748801f)))) (q (q (q (w 0xcc407d88350622 0x46069825f0a2a 0x16e469e8251011d 0x57400881fb0b66) (w 0x8c006851504ce 0xa9c007859f0c06 0x384252800b0572 0x8640fa85670c32)) (q (w 0x794004825f000e 0xd400b400b81a6 0x34c132881519b6 0x62414880ae801f) (w 0x242dc826b01a2 0x79424e81f50b06 0x74c12b401181a6 0x292401b401781a6))) (q (q (w 0x2054007801f0042 0x7e069825f0432 0xb6c26a80e30071 0x1fa439e8793138e) (w 0x154a010c2a70fde 0x2843fd8087078e 0x840078037020e 0xb2c65f82ab0552)) (q (w 0x5c28a802304a6 0x12940f285830022 0x97c00381f50432 0x35400481df054e) (w 0x3e132800b0402 0x8c006801504cd 0x8400f400d8442 0x12940fa81d10b0a))))) (q (q (q (q (w 0xfe2008c0070432 0xaa400882670062 0x32fc27f85010556 0x94c13582cb005a) (w 0x3c11082b9001a 0x129415381df01aa 0x97c0f2800b0402 0x34c00382190012)) (q (w 0x7d2004c235000f 0x1724069400b8ace 0x1fec0d7400d8012 0x2406982650fde) (w 0x353401d8638801f 0x17e4007873d0dce 0x864252820101aa 0x13c07e40118012))) (q (q (w 0x27c426a83cb0eca 0x1fe43c387930dce 0x129400889770ff6 0x145404880fb0432) (w 0x80406a841503a2 0x4600580d30032 0x4400ac09503c9 0x3dc061401183ea)) (q (w 0x16cc091820d016e 0x4b42db80b1131e 0x8040fd804501ba 0x1cf43a2887b0622) (w 0x1fbc3f485ef03ca 0x3ec51c83311a7a 0x97c2c5800d0a2a 0x34c0fa80070022)))) (q (q (q (w 0x4c400240178012 0x33c036811d0696 0x128401e400583ea 0x243f78cdb102a) (w 0x36fa00fc0d304ca 0xd0403f81031c7a 0x794272807905e2 0x2042c5804501ba)) (q (w 0x32416d402183ea 0x77c03580d510f6 0x7c39e80210402 0x86412f81d10bf2) (w 0xa9c00b8081000a 0x7d4004800b0022 0x7e27e8078800b 0x5c0408005169a))) (q (q (w 0x7d40068011054e 0xbbc0f2400581a6 0x97c6d7810b01e2 0x34c28a800d0122) (w 0x16c0558d4c8023 0x152c2a68abd0e7a 0x340e880d9001e 0x2400585f90432)) (q (w 0x27c400986748017 0x14043fd87f9157a 0x7445a6897709fe 0x2c0698383001a) (w 0x3ec00882190572 0x2c2005c0050a2a 0xbbc1a580b90422 0x7d4005808103ca)))))) (q (q (q (q (q (w 0x2d3427e80b88023 0xa9c00885ef0c1e 0x34c005800d0266 0x7c67b401183ea) (w 0x7d400480d30102 0x88400580110432 0x2640784005800a 0x70c051864d01de)) (q (w 0x19d44bb8d6d010a 0x1fec17780b50ce6 0x1cf40f287a713e2 0x3541758b9b0e76) (w 0x12bc2e4800504ce 0x34c0048265019e 0x454100400b83ea 0x2e28a80fb0016))) (q (q (w 0x13343fd803301c9 0x4e412b80a30e7a 0x80401f80d505d6 0x88413382ef00a6) (w 0x79400380050706 0x2e005851501f6 0x18842b283e70915 0x353416b81d703aa)) (q (w 0x1f44156854b00b6 0x1fa455e873d0dce 0x6bc007877d0fe2 0x99c07484a5012e) (w 0x241c180050b92 0x2a2008c0d304ca 0x35c6a682d703ae 0x30b460480a1005e)))) (q (q (q (w 0x152c2a684a101fa 0x1cf437389f10fa2 0x443fd87f90ffa 0x99c25280fb0706) (w 0x86428a85c9000a 0x99400484150016 0x75416b401181a6 0x15345e1805b1a9a)) (q (w 0x36455e873d0a96 0x86407d8383001e 0x172413380e90442 0x34c0048515000a) (w 0x54005c00b0022 0x84405c400f83ea 0x4603f82f1163a 0x984571832b0651))) (q (q (w 0x99c13c80110bde 0x7d400480d3000a 0x8342ca80c28023 0x26a405885b7023a) (w 0x7d400388210422 0x1e2009c1f50c1e 0xe3410582130682 0x574013832b0026)) (q (w 0x97c0f2801106ee 0x2c0028267001e 0x94c002c00901a6 0x1643bd843e8017) (w 0x115c7058c090676 0x2d3404489f1079a 0x2eb41c187f9061e 0x2c00382cb00d2))))) (q (q (q (q (w 0x34c132800d0012 0x12441d2400f800a 0x7402f81c912d6 0x45c063811909ae) (w 0x7d417783350202 0xc01487ee8023 0x7940088221007e 0x99c17580010322)) (q (w 0x494100807101aa 0x145408083910596 0x34002800b001e 0x44c0c540038012) (w 0x37c0808019021a 0x1f3400d4011800a 0x1e9c28089c70fe2 0x33dc04987a51336))) (q (q (w 0x74400882211896 0xb2c00182190722 0x24007851500d2 0x1c00580d304ca) (w 0x14040944011800a 0x34c1328a6f1c16 0x4e0058005000e 0x1fa43e189c70189)) (q (w 0x40cd80130fe2 0x86400882670126 0x145416583910006 0x340058009001e) (w 0x2a9a000c00501a6 0x1c9412181ff02fa 0xd140fd8083071a 0x205470589af0656)))) (q (w 0x1fe422b89f10f7e 0xa9c01c8b4d0112 0x3c28a800104be 0x3400480690596) (w 0x1c06982650016 0xa 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h27 h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u43 Z2388 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2394 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2399 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2401 43) 47) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472828 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R u43 Z1754 43),(R Z2829 u39 39)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3981,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1189,(R u71 Z2000 71),Z3200⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,Z1419,Z2348,Z3446⟩,⟨(R u1 Z806 1),(R u63 Z1543 63),Z2678,Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3916,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),(R (R Z1825 u44 44) u52 52),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4005,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),Z2060,Z3308⟩,⟨⟨(R Z628 u69 69),(R Z4105 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2371,Z3519⟩,⟨Z866,Z1618,Z2707,Z3756⟩⟩,⟨⟨⟨Z162,Z3936,Z162,Z162⟩,Z1105,(R (R (R Z1876 u5 5) u39 39) u45 45),Z2906⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,(R Z1295 u58 58),(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨⟨(R u70 Z670 70),(R Z4136 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,(R Z2485 u111 111),Z3578⟩,⟨Z921,(R u1 Z1647 1),(R u50 Z2758 50),Z3805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3961 u45 45),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u6 Z1923 6),(R u123 Z3087 123)⟩,⟨⟨Z527,Z4049,Z527,Z527⟩,(R u27 Z1376 27),Z2265,Z3388⟩,⟨⟨(R (R Z763 u15 15) u48 48),Z4163,(R (R Z763 u15 15) u48 48),(R (R Z763 u15 15) u48 48)⟩,Z1518,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3623⟩,⟨(R Z976 u52 52),Z1704,Z2793,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1775,Z2838⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3987,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1194,Z2023,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,(R Z1426 u91 91),Z2357,Z3488⟩,⟨(R u65 Z821 65),Z1562,Z2682,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3922 u45 45),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),Z1839,Z2890⟩,⟨⟨Z427,(R Z4010 u60 60),Z427,Z427⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2074 57),(R Z3314 u127 127)⟩,⟨⟨(R u6 Z641 6),(R Z4110 u60 60),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),Z2378,Z3546⟩,⟨Z882,Z1626,(R Z2725 u61 61),Z3778⟩⟩,⟨⟨⟨Z189,Z3944,Z189,Z189⟩,(R u7 Z1118 7),Z1889,Z2910⟩,⟨⟨Z468,Z4032,Z468,Z468⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z3351⟩,⟨⟨(R u70 Z677 70),(R Z4142 u48 48),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R u57 (R u50 Z2493 50) 57),Z3593⟩,⟨Z937,(R u1 Z1655 1),(R u50 Z2764 50),Z3825⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3967,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z3097⟩,⟨⟨(R Z550 u44 44),(R Z4054 u45 45),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1381 27),Z2269,Z3412⟩,⟨Z775,Z1523,Z2607,Z3652⟩,⟨Z985,Z1720,(R Z2802 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R Z1797 u107 107),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z376 1),Z3993,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,Z2042,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z610,(R Z4094 u48 48),Z610,Z610⟩,(R Z1450 u61 61),Z2361,Z3501⟩,⟨Z845,Z1587,Z2692,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),Z1846,Z2896⟩,⟨⟨Z440,Z4016,Z440,Z440⟩,Z1269,Z2122,Z3319⟩,⟨⟨(R u6 Z648 6),Z4117,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,Z2473,Z3566⟩,⟨(R Z896 u114 114),Z1633,(R (R Z2747 u113 113) u125 125),Z3784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3948,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1126 7),(R Z1901 u69 69),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,(R u27 Z1330 27),(R u47 (R u43 Z2181 43) 47),Z3375⟩,⟨⟨(R u71 Z720 71),Z4153,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R u57 Z2502 57),Z3603⟩,⟨Z951,(R u65 Z1670 65),Z2768,Z3829⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3971,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1170,(R u70 Z1947 70),Z3178⟩,⟨⟨Z555,Z4059,Z555,Z555⟩,Z1389,Z2311,Z3433⟩,⟨Z784,Z1531,(R (R Z2618 u52 52) u59 59),Z3660⟩,⟨Z999,Z1741,Z2807,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3912,Z35,Z35⟩,(R Z1056 u69 69),(R (R Z1820 u44 44) u52 52),Z2859⟩,⟨⟨Z391,(R Z3999 u48 48),Z391,Z391⟩,Z1212,Z2049,Z3304⟩,⟨⟨Z619,(R Z4099 u60 60),Z619,Z619⟩,(R Z1454 u61 61),Z2366,Z3510⟩,⟨Z856,(R Z1609 u64 64),(R Z2696 u114 114),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),Z1850,Z2902⟩,⟨⟨Z451,Z4021,Z451,Z451⟩,(R Z1291 u58 58),(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨(R u70 Z661 70),Z4121,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2481,Z3572⟩,⟨Z905,Z1637,Z2753,Z3791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3954,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R u6 Z1915 6),(R u123 Z3083 123)⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,(R (R u27 Z1346 27) u59 59),Z2261,Z3382⟩,⟨⟨(R Z735 u111 111),Z4158,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1513,(R u50 Z2551 50),Z3616⟩,⟨Z959,Z1693,Z2782,Z3837⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3975,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,Z1952,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,Z1415,(R (R Z2327 u105 105) u125 125),Z3439⟩,⟨Z792,(R u27 Z1535 27),(R u123 Z2628 123),Z3668⟩,⟨Z1003,(R Z1745 u114 114),(R u63 Z2815 63),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u43 Z1760 43),Z2833⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3982,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1190,(R u71 Z2003 71),Z3204⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1420,(R (R Z2351 u45 45) u48 48),Z3469⟩,⟨(R u1 Z808 1),(R u63 (R u27 Z1547 27) 63),Z2679,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3917,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),Z1828,Z2886⟩,⟨⟨Z421,Z4007,Z421,Z421⟩,(R u57 Z1225 57),Z2061,Z3309⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,(R (R Z1476 u89 89) u125 125),Z2372,Z3522⟩,⟨Z872,Z1619,Z2713,Z3763⟩⟩,⟨⟨⟨Z163,Z3941,Z163,Z163⟩,Z1110,Z1880,Z2907⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1309,Z2161,Z3337⟩,⟨⟨(R u70 Z673 70),(R (R Z4137 u45 45) u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,(R Z2486 u111 111),Z3579⟩,⟨Z925,(R u1 Z1649 1),(R u50 Z2759 50),Z3806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3962 u45 45),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u6 Z1925 6),(R u123 Z3088 123)⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,(R u27 Z1377 27),Z2266,Z3390⟩,⟨⟨Z769,(R Z4165 u60 60),Z769,Z769⟩,Z1519,(R (R u50 Z2566 50) u58 58),Z3625⟩,⟨(R Z977 u52 52),(R u50 Z1705 50),Z2794,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1778,Z2839⟩,⟨⟨Z368,Z3989,Z368,Z368⟩,Z1196,(R (R Z2033 u39 39) u48 48),(R Z3208 u125 125)⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,Z1428,Z2358,Z3489⟩,⟨(R u65 Z824 65),Z1563,Z2683,Z3713⟩⟩,⟨⟨⟨Z88,(R Z3923 u48 48),Z88,Z88⟩,(R u6 Z1076 6),Z1841,Z2891⟩,⟨⟨Z431,Z4011,Z431,Z431⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2078 43) 57),(R Z3315 u127 127)⟩,⟨⟨(R u6 Z642 6),Z4111,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2380,Z3550⟩,⟨Z892,Z1628,Z2729,Z3780⟩⟩,⟨⟨⟨Z190,Z3945,Z190,Z190⟩,(R u7 Z1120 7),Z1892,Z2911⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z3352⟩,⟨⟨(R u70 Z679 70),(R Z4143 u48 48),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1502,(R u57 (R u50 Z2496 50) 57),Z3596⟩,⟨(R Z948 u91 91),(R u1 Z1656 1),(R u50 Z2765 50),Z3826⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z3968,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,Z1158,(R u70 Z1941 70),Z3098⟩,⟨⟨(R Z551 u44 44),(R Z4055 u48 48),(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1383 27),(R Z2271 u107 107),Z3415⟩,⟨Z777,Z1525,Z2613,Z3653⟩,⟨Z986,Z1721,(R Z2804 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R Z1798 u107 107),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z377 1),Z3994,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1204,Z2043,Z3301⟩,⟨⟨Z613,Z4096,Z613,Z613⟩,(R Z1451 u61 61),Z2362,Z3505⟩,⟨Z847,Z1589,Z2693,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),Z1847,Z2897⟩,⟨⟨Z442,Z4018,Z442,Z442⟩,Z1275,Z2124,Z3320⟩,⟨⟨(R u6 Z650 6),Z4118,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,Z2475,Z3568⟩,⟨Z898,Z1634,(R (R Z2748 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3951,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1127 7),Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u43 Z478 43),(R Z4039 u45 45),(R u43 Z478 43),(R u43 Z478 43)⟩,(R u27 Z1333 27),(R u47 (R u43 Z2183 43) 47),Z3376⟩,⟨⟨(R u71 Z723 71),Z4154,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R u57 Z2505 57),Z3613⟩,⟨Z952,(R u65 Z1673 65),(R u50 Z2770 50),Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3972,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1172,(R u70 Z1949 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,(R Z4060 u60 60),Z556,Z556⟩,Z1412,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3434⟩,⟨Z786,Z1532,(R (R Z2619 u52 52) u59 59),Z3661⟩,⟨Z1000,(R Z1742 u114 114),(R u63 Z2808 63),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3913,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R Z1821 u44 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),(R Z4000 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1213,Z2051,Z3305⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1456,Z2367,Z3512⟩,⟨(R u50 Z858 50),(R Z1610 u64 64),(R Z2697 u114 114),Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),Z1851,Z2903⟩,⟨⟨Z453,(R Z4023 u45 45),Z453,Z453⟩,(R Z1292 u58 58),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨(R u70 Z664 70),(R (R Z4132 u45 45) u48 48),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,(R Z2482 u111 111),Z3574⟩,⟨(R u27 Z907 27),Z1638,(R u50 Z2754 50),Z3792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3956,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R u123 Z3084 123)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4044,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R u27 Z1347 27) u59 59),Z2262,Z3384⟩,⟨⟨Z739,(R Z4159 u60 60),Z739,Z739⟩,Z1514,(R u50 Z2560 50),Z3619⟩,⟨Z965,(R u50 Z1696 50),Z2783,Z3839⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3976,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1184,(R u71 Z1988 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z566,Z4079,Z566,Z566⟩,Z1416,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3441⟩,⟨(R u1 Z795 1),(R u63 Z1538 63),(R u123 Z2629 123),Z3670⟩,⟨Z1004,Z1746,(R u63 Z2817 63),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R Z1769 u39 39),Z2835⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3983,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1191,(R Z2005 u111 111),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z577,Z4086,Z577,Z577⟩,Z1421,(R (R Z2353 u45 45) u48 48),Z3470⟩,⟨(R u1 Z809 1),(R u63 Z1549 63),Z2680,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3918,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),Z1831,Z2887⟩,⟨⟨Z424,Z4008,Z424,Z424⟩,(R u57 Z1226 57),(R u57 (R u43 Z2067 43) 57),Z3310⟩,⟨⟨(R u6 Z635 6),Z4108,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1477 u89 89) u125 125),Z2374,Z3524⟩,⟨Z873,Z1620,(R Z2721 u61 61),Z3775⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,(R u7 Z1113 7),Z1883,Z2908⟩,⟨⟨Z463,(R Z4029 u60 60),Z463,Z463⟩,Z1312,(R (R Z2164 u105 105) u122 122),Z3339⟩,⟨⟨(R u70 Z674 70),(R Z4138 u45 45),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,Z2487,Z3589⟩,⟨Z928,(R u1 Z1650 1),(R u50 Z2760 50),Z3809⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3963 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z3095⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R u27 Z1378 27),Z2267,Z3401⟩,⟨Z771,Z1520,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3642⟩,⟨Z981,(R u50 Z1707 50),(R Z2800 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1794 u107 107),Z2844⟩,⟨⟨(R u1 Z370 1),Z3991,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1198,(R (R Z2035 u39 39) u48 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z4091,(R (R (R Z602 u5 5) u15 15) u45 45),(R (R (R Z602 u5 5) u15 15) u45 45)⟩,Z1430,Z2359,Z3491⟩,⟨(R u65 Z830 65),(R (R Z1585 u91 91) u127 127),Z2690,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3924 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),Z1842,Z2892⟩,⟨⟨Z433,Z4012,Z433,Z433⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),Z3317⟩,⟨⟨(R u6 Z644 6),(R Z4114 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1482,Z2381,Z3563⟩,⟨(R Z894 u114 114),Z1629,Z2736,Z3782⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3946,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),Z1895,(R u57 Z2926 57)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z3372⟩,⟨⟨(R u71 Z714 71),(R (R Z4144 u48 48) u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1505,(R u57 (R u50 Z2497 50) 57),Z3598⟩,⟨(R Z949 u91 91),(R u1 Z1658 1),(R u50 Z2766 50),Z3827⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3969,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u70 Z1944 70),(R Z3104 u122 122)⟩,⟨⟨(R Z552 u44 44),Z4057,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1386,(R Z2273 u107 107),Z3417⟩,⟨Z778,Z1526,(R (R Z2615 u52 52) u59 59),Z3656⟩,⟨Z994,Z1724,(R Z2805 u114 114),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3908,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1799,(R Z2857 u127 127)⟩,⟨⟨(R u1 Z379 1),(R Z3997 u45 45),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,Z2045,Z3302⟩,⟨⟨Z616,Z4097,Z616,Z616⟩,(R Z1452 u61 61),Z2363,Z3508⟩,⟨(R u50 Z849 50),Z1595,(R Z2694 u114 114),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),Z1848,Z2898⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,Z1277,Z2126,Z3321⟩,⟨⟨(R u6 Z651 6),Z4119,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,Z2476,Z3569⟩,⟨(R u27 Z900 27),Z1635,(R (R Z2751 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3952,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R Z4040 u48 48),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R u27 Z1344 27) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3378⟩,⟨⟨(R u71 Z726 71),(R Z4155 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R u57 Z2506 57),Z3614⟩,⟨Z953,(R u65 Z1679 65),(R u50 Z2771 50),Z3833⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3973 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1174,(R u70 Z1950 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z557,Z4061,Z557,Z557⟩,Z1413,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3436⟩,⟨Z787,Z1533,(R Z2620 u59 59),Z3663⟩,⟨Z1001,(R Z1743 u114 114),(R u63 Z2811 63),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3914,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),(R (R Z1823 u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4003,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1214,Z2054,Z3306⟩,⟨⟨Z625,Z4102,Z625,Z625⟩,Z1457,Z2368,Z3515⟩,⟨(R u50 Z860 50),(R Z1612 u64 64),(R Z2699 u114 114),Z3746⟩⟩,⟨⟨⟨Z141,(R Z3934 u60 60),Z141,Z141⟩,(R u70 Z1102 70),Z1852,Z2904⟩,⟨⟨Z454,(R Z4024 u48 48),Z454,Z454⟩,(R Z1293 u58 58),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨(R u70 Z667 70),(R Z4134 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,(R Z2483 u111 111),Z3575⟩,⟨(R u27 Z913 27),Z1639,Z2755,Z3801⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3957,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),(R u6 Z1920 6),(R u123 Z3085 123)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4045 u60 60),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R u27 Z1348 27) u59 59),Z2263,Z3385⟩,⟨⟨Z751,Z4160,Z751,Z751⟩,Z1516,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3620⟩,⟨(R Z973 u52 52),(R u50 Z1699 50),Z2787,Z3840⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3979,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,(R u71 Z1994 71),Z3198⟩,⟨⟨Z567,(R Z4081 u45 45),Z567,Z567⟩,Z1417,Z2329,Z3443⟩,⟨(R u1 Z798 1),(R u27 Z1539 27),Z2639,Z3689⟩,⟨Z1019,(R u43 Z1748 43),(R u63 Z2821 63),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1773,Z2836⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3984,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1193,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z578,(R Z4087 u60 60),Z578,Z578⟩,(R Z1422 u91 91),Z2356,Z3472⟩,⟨(R u1 Z811 1),(R u63 (R u27 Z1552 27) 63),Z2681,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3921 u45 45),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),Z1837,Z2888⟩,⟨⟨Z425,(R Z4009 u60 60),Z425,Z425⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2072 57),(R Z3313 u127 127)⟩,⟨⟨(R u6 Z638 6),Z4109,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),Z2376,Z3545⟩,⟨Z876,Z1621,(R Z2722 u61 61),Z3776⟩⟩,⟨⟨⟨Z188,Z3943,Z188,Z188⟩,(R u7 Z1116 7),Z1886,Z2909⟩,⟨⟨Z466,Z4030,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),(R Z2165 u105 105),Z3341⟩,⟨⟨(R u70 Z676 70),(R Z4141 u48 48),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u57 (R u50 Z2490 50) 57),Z3591⟩,⟨Z931,(R u1 Z1653 1),Z2761,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3964 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z3096⟩,⟨⟨(R Z549 u44 44),Z4052,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u27 Z1380 27),Z2268,Z3403⟩,⟨Z772,Z1522,Z2594,Z3651⟩,⟨Z984,(R u50 Z1710 50),(R Z2801 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R Z1796 u107 107),Z2845⟩,⟨⟨(R u1 Z373 1),Z3992,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1200,Z2038,(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u45 45),(R Z4093 u45 45),(R (R (R Z604 u5 5) u15 15) u45 45),(R (R (R Z604 u5 5) u15 15) u45 45)⟩,Z1433,Z2360,Z3495⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1586 u91 91) u127 127),Z2691,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),Z1843,Z2893⟩,⟨⟨Z437,Z4015,Z437,Z437⟩,(R u57 Z1235 57),Z2117,Z3318⟩,⟨⟨(R u6 Z647 6),(R Z4115 u48 48),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1483,Z2472,Z3564⟩,⟨(R Z895 u114 114),Z1630,Z2742,Z3783⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3947,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R Z1321 u122 122),(R Z2169 u122 122),Z3373⟩,⟨⟨(R u71 Z717 71),(R Z4145 u48 48),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R u57 Z2499 57),Z3602⟩,⟨(R Z950 u91 91),Z1661,Z2767,Z3828⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3970,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1168,(R u70 Z1946 70),Z3158⟩,⟨⟨(R Z553 u44 44),Z4058,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1387,(R Z2274 u107 107),Z3432⟩,⟨Z781,Z1528,(R (R Z2616 u52 52) u59 59),Z3658⟩,⟨Z998,Z1730,Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1803,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z386 1),(R Z3998 u45 45),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1210,Z2048,Z3303⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,(R Z1453 u61 61),Z2365,Z3509⟩,⟨(R u50 Z854 50),Z1608,(R Z2695 u114 114),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),Z1849,Z2900⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,Z1280,Z2135,Z3325⟩,⟨⟨(R u6 Z653 6),(R Z4120 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1488,Z2479,Z3570⟩,⟨(R u27 Z903 27),Z1636,(R (R Z2752 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3953,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),(R u6 Z1914 6),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4042,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R u27 Z1345 27) u59 59),Z2260,Z3380⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,(R u50 Z2548 50),Z3615⟩,⟨Z956,(R (R Z1687 u105 105) u113 113),Z2781,Z3835⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3974 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u70 Z1951 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z561,Z4077,Z561,Z561⟩,Z1414,(R (R Z2326 u111 111) u125 125),Z3437⟩,⟨Z789,Z1534,(R u123 Z2625 123),Z3665⟩,⟨Z1002,(R Z1744 u114 114),Z2813,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3915,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1065 6),(R (R Z1824 u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4004,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 (R u27 Z1220 27) 57),Z2059,Z3307⟩,⟨⟨(R Z627 u69 69),(R Z4104 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2369,Z3517⟩,⟨(R u50 Z863 50),(R Z1613 u64 64),Z2700,Z3749⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,(R u70 Z1103 70),(R (R (R Z1874 u5 5) u39 39) u45 45),Z2905⟩,⟨⟨Z457,Z4026,Z457,Z457⟩,(R Z1294 u58 58),(R Z2142 u58 58),Z3333⟩,⟨⟨(R u70 Z668 70),(R Z4135 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,(R Z2484 u111 111),Z3577⟩,⟨(R u27 Z916 27),Z1640,Z2756,Z3803⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3958,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R u123 Z3086 123)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4046,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1375,Z2264,Z3386⟩,⟨⟨(R (R Z761 u15 15) u48 48),(R Z4162 u60 60),(R (R Z761 u15 15) u48 48),(R (R Z761 u15 15) u48 48)⟩,Z1517,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3621⟩,⟨(R Z975 u52 52),(R u50 Z1701 50),Z2788,Z3841⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3980,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1187,(R u71 Z1997 71),Z3199⟩,⟨⟨Z570,(R Z4082 u48 48),Z570,Z570⟩,Z1418,Z2346,Z3445⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1541 27) 63),(R Z2643 u113 113),Z3691⟩,⟨(R Z1025 u5 5),Z1749,(R u63 Z2824 63),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
