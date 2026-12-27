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
private def s2467373 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 128105521160329) (lf 13624713411) (lf 15503777959)) (node (node (lf 3422740499) (lf 3375473) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 129206509478091) (lf 132507192090831)) (node (node (lf 32437539397651) (lf 11274616849) (lf 32437539397651) (lf 32437539397651)) (lf 4362543145) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 123705863954585) (lf 138551351017536) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 16980287693) (lf 3391763))) (node (node (node (lf 1220741) (lf 3244363) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 954873085387358340) (lf 1925227)) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849705) (lf 13758980293) (lf 62129856946257)) (node (node (lf 981871590655615122) (lf 109961363914776) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 14564368581) (lf 141304359002305)) (node (node (lf 11208532131) (lf 17047388244) (lf 11208532131) (lf 11208532131)) (lf 4362592303) (lf 123710025195727) (lf 3277089))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 1035941177416278150) (lf 62129722712141)) (node (node (lf 2080563219) (lf 14228168788) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 6375989319) (lf 141303419314353)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 119311307448473) (lf 9482770506746634698944)) (node (node (lf 99517413531813) (lf 17047568490) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260913) (lf 1585320401457250336) (lf 3244331))) (node (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 128107668971721) (lf 139104127639725)) (node (node (lf 101715094462601) (lf 13422362631) (lf 101715094462601) (lf 101715094462601)) (lf 101167217803412) (lf 53331750395977) (lf 17047683302)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 14698504347) (lf 3383707)) (node (lf 127005338443943) (lf 106115557105825) (lf 7181492323) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 4899512387) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 129206509461699) (lf 140203907735759)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 5704933395) (lf 140754468831420)) (node (node (lf 123708011454617) (lf 123158724870216) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472861) (lf 1135030266031145116) (lf 3227925))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 4899528771) (lf 109411845445267746617638954)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 1712333) (lf 1657386792662171696)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 1116994424494424216) (lf 118761551593620) (lf 141304358772929)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 11732417495893935505438) (lf 140202833862815) (lf 3178789))) (node (node (node (lf 9887797121271134814212) (lf 3359067) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 1477224663142154248) (lf 7315742765)) (node (node (lf 83573018345606) (lf 16107217008) (lf 83573018345606) (lf 83573018345606)) (lf 29140480991253) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 136904298930329) (lf 3195139)) (node (node (lf 1368103) (lf 16913465468) (lf 1368103) (lf 1368103)) (lf 96716463925156082222497824) (lf 123710025179345) (lf 3440943))) (node (node (node (lf 401425) (lf 3359079) (lf 401425) (lf 401425)) (lf 7449485359) (lf 8560226109437932765320) (lf 1135039063399415980)) (node (node (lf 119309428007061) (lf 15033491552) (lf 119309428007061) (lf 119309428007061)) (lf 4228325399) (lf 101553901283135817486237712) (lf 16712016089)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 16980386011) (lf 3178765)) (node (lf 10920724719606218145828) (lf 7121298999747529801888) (lf 195720318304324) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 5704851525) (lf 136905372803273)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 1053955576194228418) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 2031761) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 6107586627) (lf 141304358756543)) (node (node (lf 8265006124671624741008) (lf 138551887888456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401697964) (lf 1826911) (lf 3424537))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 56630151012419) (lf 130857723322570)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 1941709) (lf 132507192107185)) (node (node (lf 10478020867438799962132) (lf 17046896664) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 33539064487963) (lf 188022797254678) (lf 141304224686305)) (node (node (lf 29140078370853) (lf 128658296356966) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 1008928926708908190) (lf 3326245))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 119311039013063) (lf 68727060930637)) (node (node (lf 18143619768341) (lf 2080773) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782372) (lf 16040714443) (lf 9445818463007429755056)) (node (node (lf 6375596059) (lf 119858847760436) (lf 6375596059) (lf 6375596059)) (lf 35738222026781) (lf 1117012018828214424) (lf 3293443)) (node (lf 3154452519) (lf 11806208974138999439392) (lf 17248821457) (lf 3309873))) (node (node (node (lf 1450129) (lf 3506535) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 1663051) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 2031623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973103820838) (lf 132505178595529) (lf 136904835801273)) (node (node (lf 53328528793629) (lf 17047175226) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187757) (lf 14698586269) (lf 3293453)) (node (lf 97318121824421) (lf 9445602264933327044768) (lf 1892455) (lf 3522875)))) (node (node (node (node (lf 172037) (lf 3457353) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 117111478853827) (lf 1117024664621465800)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 5167996997) (lf 8855513644349823500462)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 186922681647172) (lf 1153061708313116862)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 6510338127) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 113812943986883) (lf 130857655943338)) (node (node (lf 1237015) (lf 12080685108) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 7449747535) (lf 141303419347177)) (node (node (lf 1286299) (lf 109962437656616) (lf 1286299) (lf 1286299)) (lf 105016045559979) (lf 123709622493385) (lf 141303956250817)) (node (node (lf 88253503491431971867082756) (lf 17047535718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299262110) (lf 53332689952801) (lf 3457321))) (node (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 128107132035269) (lf 139104396091627)) (node (node (lf 10330428900450345582600) (lf 10201653272) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447573) (lf 8781650092566125297862) (lf 203416228479026)) (node (node (lf 10805829783) (lf 16644472884) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 1558295504352788506) (lf 3449251)) (node (lf 6912532515) (lf 106115691389089) (lf 843875) (lf 3473717))) (node (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 12175256455500821782594) (lf 62129856897071)) (node (node (lf 7969822190145161560200) (lf 2080775) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 132506252353741) (lf 208915598770236)) (node (node (lf 53330676293657) (lf 126456722931776) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 16980386005) (lf 3244303)) (node (lf 128104984289445) (lf 5570601027) (lf 1612345298024710182) (lf 3375425))))) (node (node (node (node (node (lf 548883) (lf 3424579) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 13624729795) (lf 1071984270166769830)) (node (node (lf 3422773267) (lf 3408241) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 129206375243971) (lf 132507192090799)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 4362543129) (lf 696403) (lf 17249050861)) (node (node (lf 123708011454623) (lf 17047224384) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 16980287645) (lf 3522835))) (node (node (node (lf 1351813) (lf 3260747) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 954875284410613892) (lf 61030211084331)) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 1679563) (lf 62129856946225)) (node (node (lf 981886983952629915) (lf 116558433779736) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845361676440) (lf 14564368533) (lf 141304358969569)) (node (node (lf 11476967587) (lf 126458467762266) (lf 11476967587) (lf 11476967587)) (lf 4362592287) (lf 140202833862875) (lf 3391779))) (node (node (node (lf 6198790635083801870468) (lf 3473751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 1035941177349128326) (lf 62129722712109)) (node (node (lf 188435) (lf 15033475168) (lf 188435) (lf 188435)) (lf 3959840787) (lf 7449731143) (lf 132506789224625)) (node (node (lf 1286293) (lf 16644374568) (lf 1286293) (lf 1286293)) (lf 104466222637210) (lf 136903762026649) (lf 9482770504547611443392)) (node (node (lf 774711505958748292) (lf 16644964464) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356260897) (lf 193520556703776) (lf 3260715))) (node (node (node (lf 927837191354318982) (lf 3457381) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 119311039013001) (lf 139104396091597)) (node (node (lf 101715631349909) (lf 13422878792) (lf 101715631349909) (lf 101715631349909)) (lf 103366241058964) (lf 62128917192781) (lf 17249018089)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 122060489179290) (lf 3178761)) (node (lf 1035923583082487942) (lf 141300197728433) (lf 6913024067) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 46734412128323) (lf 136904835915977)) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 129207314800843) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 15033573472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 745555) (lf 17249067247)) (node (node (lf 7084274890716363292816) (lf 126457259802696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971885) (lf 1135030266031079580) (lf 3277077))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 56629748359235) (lf 13355938164705535279146)) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 1116998273120665752) (lf 6376022087) (lf 141304224751857)) (node (node (lf 2751766563) (lf 131956428636256) (lf 2751766563) (lf 2751766563)) (lf 106115691405487) (lf 140202699612367) (lf 3195173))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 1477224663142137864) (lf 8389533805)) (node (node (lf 86871620378758) (lf 2031621) (lf 86871620378758) (lf 86871620378758)) (lf 33538930286629) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 136903761928345) (lf 3219847)) (node (node (lf 25841275035683) (lf 2081016) (lf 25841275035683) (lf 25841275035683)) (lf 11806208975238779568176) (lf 123710025113761) (lf 3178801))) (node (node (node (lf 663569) (lf 3408231) (lf 663569) (lf 663569)) (lf 3154468903) (lf 8560262138234951729288) (lf 1080994218401956012)) (node (node (lf 101715631349897) (lf 15435874311) (lf 101715631349897) (lf 101715631349897)) (lf 3825524759) (lf 101553901350691461298487312) (lf 16712016057)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 15101288605) (lf 3195149)) (node (lf 10920724715757726105608) (lf 9445602264933595545776) (lf 195720318304292) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3375433) (lf 1597603) (lf 1597603)) (lf 58827831894059) (lf 5704884293) (lf 136905372803241)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 1053962173263995074) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 16912449553) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 6107586579) (lf 17114718399)) (node (node (lf 8265006124671490523280) (lf 17047289928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298023808194401697948) (lf 6510338139) (lf 3490073))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 6912794691) (lf 130857723322538)) (node (node (lf 6641530511650192507012) (lf 10200743941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434227) (lf 1695823) (lf 141303419363561)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 94902964506261946789871642) (lf 188021991850006) (lf 141304224686273)) (node (node (lf 3020234789) (lf 131956831289446) (lf 3020234789) (lf 3020234789)) (lf 140200686117023) (lf 1144037465621479582) (lf 3375401))) (node (node (node (lf 647199) (lf 3375457) (lf 647199) (lf 647199)) (lf 11879686309) (lf 128107132035271) (lf 68727060930605)) (node (node (lf 10330428900450345598996) (lf 2080901) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 14966972615) (lf 811091)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 1794139) (lf 3326211)) (node (lf 56628003282983) (lf 106115691421873) (lf 123709622460577) (lf 3375413))) (node (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (lf 91277957943850287122169894) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 7969822190145161576596) (lf 2031751) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973103820822) (lf 132506252353743) (lf 1153058409375531192)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 16980336845) (lf 3326221)) (node (lf 101716168335525) (lf 9445602263833815416992) (lf 61029808136231) (lf 3178813)))) (node (node (node (node (lf 303109) (lf 3490121) (lf 303109) (lf 303109)) (lf 10994736881380318609451) (lf 117111747289283) (lf 1117024664621465768)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 5436448837) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 98966247473176) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 186922681647124) (lf 141304359002361)) (node (node (lf 3422855203) (lf 131955623329876) (lf 3422855203) (lf 3422855203)) (lf 4362592315) (lf 6510338079) (lf 3277083))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 127007083520195) (lf 1941613)) (node (node (lf 2080579607) (lf 12885991488) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 5302214727) (lf 132507057856689)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 136904298930389) (lf 141303956119745)) (node (node (lf 95119098552483) (lf 131957099724906) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287591070) (lf 193520556818512) (lf 3522857))) (node (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 114912455598217) (lf 132507057873101)) (node (node (lf 119307280507029) (lf 11275395112) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 1712209) (lf 2089209)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 12765570287405265141786) (lf 3482023)) (node (lf 6912598055) (lf 141300197744825) (lf 876643) (lf 3506485))) (node (node (node (lf 3422724115) (lf 3457387) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 12175328513094859710530) (lf 61030076833871)) (node (node (lf 1269787) (lf 2080903) (lf 1269787) (lf 1269787)) (lf 4362543157) (lf 132506252353737) (lf 25502392380)) (node (node (lf 87045020344130017658339344) (lf 128655746220096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 15101239453) (lf 3260687)) (node (lf 128104447385737) (lf 5033746499) (lf 16040927463) (lf 3408193))))) (node (node (node (node (node (lf 548899) (lf 3457347) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 111063963566275) (lf 136905372803303)) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 129207314784459) (lf 140203907735783)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 6107603027) (lf 17249050813)) (node (node (lf 106113677893785) (lf 116561655005256) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 1135030266031145164) (lf 3178773))) (node (node (node (lf 1613957) (lf 3293515) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 954875284611965060) (lf 13355938164705535475786)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 15906480331) (lf 62129722499121)) (node (node (lf 1286173) (lf 119856968712216) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 119311307415701) (lf 141304358904033)) (node (node (lf 11476983971) (lf 16644784218) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 123710025195679) (lf 3457315))) (node (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234853) (lf 1646665) (lf 8389501035)) (node (node (lf 253975) (lf 15435874309) (lf 253975) (lf 253975)) (lf 1482805) (lf 7449862223) (lf 141303419117745)) (node (node (lf 1548445) (lf 138549740404776) (lf 1548445) (lf 1548445)) (lf 855787295844155546) (lf 136904298930377) (lf 3162371)) (node (node (lf 810740302977712260) (lf 138554572243056) (lf 810740302977712260) (lf 810740302977712260)) (lf 35738356162593) (lf 15101321425) (lf 3309867))) (node (node (node (lf 139273) (lf 3506533) (lf 139273) (lf 139273)) (lf 3288719399) (lf 8560262142083443769540) (lf 139104396091565)) (node (node (lf 119307817394325) (lf 14228185172) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 62128917192777) (lf 17249018073)) (node (node (lf 12819095703) (lf 119859250413626) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 15101288661) (lf 3211529)) (node (lf 1035923583015338118) (lf 141300197728417) (lf 7315677253) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 5704818755) (lf 136904835915945)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 129207314768067) (lf 140203773485287)) (node (node (lf 10404369013426501156891) (lf 15435874321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953443865) (lf 680003) (lf 17249067231)) (node (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971869) (lf 1135026967093543068) (lf 3375385))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 56630151028807) (lf 131407546245323)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 1679557) (lf 1657386792527724592)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 5570617367) (lf 141304224751841)) (node (node (lf 3020202019) (lf 16644833376) (lf 3020202019) (lf 3020202019)) (lf 106115691405471) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 128106595147973) (lf 7584194637)) (node (node (lf 86871553228934) (lf 2031749) (lf 86871553228934) (lf 86871553228934)) (lf 33538930286613) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 1008925627771322520) (lf 3227907)) (node (node (lf 2751782947) (lf 17047715964) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568160) (lf 141302345490593) (lf 3211569))) (node (node (node (lf 1187977) (lf 3424615) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 8560262142083443769480) (lf 1135037413930401964)) (node (node (lf 119309428072601) (lf 15436144742) (lf 119309428072601) (lf 119309428072601)) (lf 4228276263) (lf 114912858317001) (lf 16711884985)) (node (node (lf 1318945) (lf 16644522042) (lf 1318945) (lf 1318945)) (lf 95509714830349899919622172) (lf 14698586317) (lf 3244301)) (node (lf 10920724719606218145800) (lf 9445602264933595545760) (lf 195719646969892) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3408201) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831861283) (lf 97926090784102505085681668) (lf 132506789159081)) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446953) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 120409073885339) (lf 2080785) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 1744981) (lf 17114587327)) (node (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 53332690034767) (lf 3522841))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 6912860231) (lf 1071986469458493610)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 5436465227) (lf 132507192074417)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 188022797156374) (lf 141304224555201)) (node (node (lf 3557105701) (lf 16644882534) (lf 3557105701) (lf 3557105701)) (lf 140200551866543) (lf 1144037465621381278) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3408225) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 119310502125705) (lf 8389501005)) (node (node (lf 10330428896601853558792) (lf 1187975) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 16040714439) (lf 811059)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 1558297154224275530) (lf 3350935)) (node (lf 6912548903) (lf 106115691421857) (lf 141302345375905) (lf 3391797))) (node (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 7969822186296669536392) (lf 16912449543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674166186006) (lf 123709085556937) (lf 2072701)) (node (node (lf 35736342732825) (lf 116561118134336) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 16980336797) (lf 3162383)) (node (lf 128104447402149) (lf 4765294659) (lf 1612349146651181126) (lf 3277119)))) (node (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (lf 96218878664867) (lf 117111747322053) (lf 1080992019110232232)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 1531270608053633044) (lf 141304359002353)) (node (node (lf 2886000675) (lf 16644735060) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 6376087631) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 127007486189767) (lf 7584194667)) (node (node (lf 204823) (lf 13422362629) (lf 204823) (lf 204823)) (lf 417827) (lf 6375989323) (lf 132507057660081)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 123709622493337) (lf 141303419248833)) (node (node (lf 99517145063587) (lf 16644915306) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 193520556818464) (lf 3162411))) (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 128107668906181) (lf 132507057873069)) (node (node (lf 101715631349911) (lf 12080701492) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524836) (lf 53331750412361) (lf 2040039)) (node (node (lf 14966595743) (lf 17047126068) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 14967070923) (lf 3514795)) (node (lf 96218610196643) (lf 106115557171377) (lf 811075) (lf 3522869))) (node (node (node (lf 5570207763) (lf 3506539) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 12175328519692063703115) (lf 61030076833839)) (node (node (lf 17044376608787) (lf 10200743953) (lf 17044376608787) (lf 17044376608787)) (lf 3825639465) (lf 8265082710607389065360) (lf 208915598770236)) (node (node (lf 87046200935750735069642768) (lf 131954281152576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 16980385997) (lf 3293455)) (node (lf 101716705222793) (lf 97322144410151951708749891) (lf 16040911015) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490115) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 1613893) (lf 132506789404873)) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 120410416439491) (lf 132507192058063)) (node (node (lf 50031738707987) (lf 13422362641) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 5704933443) (lf 16980484285)) (node (node (lf 123708011454621) (lf 119860189937736) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 1008926177527169180) (lf 3195157))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1630279) (lf 13355938164705535475754)) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 2214830107) (lf 123155503644696) (lf 2214830107) (lf 2214830107)) (lf 1116998273120764056) (lf 14295802005) (lf 141304358904001)) (node (node (lf 93469629776035) (lf 17047437402) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 140202833862863) (lf 3522851))) (node (node (node (lf 7379454313395251101828) (lf 3539287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 1477224663142154308) (lf 7315742797)) (node (node (lf 87421443301523) (lf 15436128358) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834773) (lf 14027448523) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 17047027752) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 123709622395033) (lf 3187075)) (node (node (lf 810742502000967812) (lf 17047617648) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738222010401) (lf 15101321377) (lf 3457325))) (node (node (node (lf 270353) (lf 3539301) (lf 270353) (lf 270353)) (lf 4228259887) (lf 7969930299079227113608) (lf 1135039063399416012)) (node (node (lf 101715094446217) (lf 14630469639) (lf 101715094446217) (lf 101715094446217)) (lf 3825623063) (lf 101553310987325458780586000) (lf 17249018041)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 15101288653) (lf 3227913)) (node (lf 1384489) (lf 141300197630113) (lf 7315431461) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 5167980613) (lf 128108608430249)) (node (node (lf 84672462880915) (lf 3391859) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446959) (lf 981897982156300482) (lf 131407411994831)) (node (node (lf 102815008792731) (lf 2031633) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 679955) (lf 17249067199)) (node (node (lf 8265006124671624773776) (lf 16644636744) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 1135030265628426396) (lf 3408153))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 6912811079) (lf 130307900137643)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 15906480325) (lf 132507192107241)) (node (node (lf 4093878293) (lf 16644243480) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 188022797254726) (lf 141304224751809)) (node (node (lf 3557072931) (lf 17047486560) (lf 3557072931) (lf 3557072931)) (lf 140200686117051) (lf 1144037465621479630) (lf 3309861))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 110514274869385) (lf 7584194605)) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 1117015867454554264) (lf 3260675)) (node (lf 56627600613411) (lf 11806208975238511067168) (lf 15101272273) (lf 3244337))) (node (node (node (lf 1319057) (lf 3457383) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 8560262142083443753096) (lf 1135039063399170220)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3422871575) (lf 123709085573321) (lf 141303956185273)) (node (node (lf 35736342749213) (lf 138550948364346) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 16980336853) (lf 3260685)) (node (lf 10920724719606218129416) (lf 9445602264933595480224) (lf 195720318058532) (lf 3440955)))) (node (node (node (node (lf 73733) (lf 3424585) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 112713432342723) (lf 136904835670185)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 91880723694654925561987088) (lf 5436448843) (lf 9372026984762366017710)) (node (node (lf 102815008776339) (lf 2080913) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 46734814781461) (lf 140203773386943)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 53332690034719) (lf 3162395))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 98531217785703672605851654) (lf 129758144315562)) (node (node (lf 7822230220957683957892) (lf 11275378728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 5436465223) (lf 141303419363537)) (node (node (lf 12684861595) (lf 105564391079976) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 1540282755110715414) (lf 141303956250849)) (node (node (lf 3557138469) (lf 138553901154406) (lf 3557138469) (lf 3557138469)) (lf 140200551866527) (lf 1843297) (lf 3424553))) (node (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 119311039013061) (lf 8389500973)) (node (node (lf 10330428900450345598984) (lf 10200743943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608667668) (lf 16040845519) (lf 679987)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 1558297154224275482) (lf 3416479)) (node (lf 56628003266595) (lf 106115691389105) (lf 9445746397715736690848) (lf 3424565))) (node (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 58829979607107) (lf 62129856897103)) (node (node (lf 7969822190145161576584) (lf 16912539772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103722518) (lf 132505178579145) (lf 25502392428)) (node (node (lf 53330676293661) (lf 119859653066816) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 15101239501) (lf 3211535)) (node (lf 101716168335497) (lf 5033730115) (lf 1612349146651181094) (lf 3350935)))) (node (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 918844288368394372) (lf 1117020816129196200)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 14027432139) (lf 1974385)) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 186922681532436) (lf 141304359002337)) (node (node (lf 87650737709102135901454371) (lf 138552693194836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244511) (lf 6376087583) (lf 3178785))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 1035937878814244998) (lf 68727060930667)) (node (node (lf 2080563219) (lf 13422862408) (lf 2080563219) (lf 2080563219)) (lf 417811) (lf 7449731147) (lf 141303419314385)) (node (node (lf 1319069) (lf 126455112319016) (lf 1319069) (lf 1319069)) (lf 855787295844155546) (lf 136903762026697) (lf 9482770506747171700960)) (node (node (lf 99517413499043) (lf 138554169589866) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 1585320401457250336) (lf 3195179))) (node (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 128106595131529) (lf 139104127639757)) (node (node (lf 119307817394327) (lf 12886007872) (lf 119307817394327) (lf 119307817394327)) (lf 103366442524820) (lf 62128917192783) (lf 2089191)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 14967070875) (lf 3547567)) (node (lf 127004935774371) (lf 141300197728441) (lf 811043) (lf 3359031))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 120410416455883) (lf 140203907735787)) (node (node (lf 32437673631771) (lf 10201735192) (lf 32437673631771) (lf 32437673631771)) (lf 3825639449) (lf 8855378520966094717072) (lf 208915598770236)) (node (node (lf 106113677910169) (lf 16644571200) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021021) (lf 16980385949) (lf 3326223)) (node (lf 128105521225897) (lf 13356277955) (lf 131407143297191) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18c24e7c0af0a51 0x1d6445349d18802 0x1524eac6f713a7 0x227c3bb49d78eee) (w 0x276600380550e92 0x10124edc1d903b6 0x1be24eec439090e 0x278632589df86c6)) (q (w 0x1424f1c36f0685 0x20a232fc6610cbe 0x17aa4f2c775113a 0x22bc3ef49e78352) (w 0x1d1444e876893d3 0x27b600389eb8092 0x1a4f7c48d0c6d 0x19cc2fb47458e8a))) (q (q (w 0x1d2e3a5876a93e3 0x1dde3bb876b8092 0x1424f9c283034d 0x18cc31c825d094a) (w 0x27de2b9805093eb 0x27ae00381b713d5 0xb4a4fcc7611061 0x1c224fdc7570faa)) (q (w 0x27e441e49fd8e16 0x27fe0ea82f093f3 0x218a500c0bd05e5 0x28162f48a038eb6) (w 0x21ba503c0910a35 0x282e3f28a099112 0x283606280c313b5 0x1eca507c21f0689)))) (q (q (q (w 0x28460f48869115e 0x1296252825100a1 0x228443ac8af10e9 0x176c32286249427) (w 0x176c31e8626942b 0x28661178638942f 0x286e40e889d1011 0x1b6250ec263042d)) (q (w 0xe040284a1f8a0a 0x288e2ec85ea9443 0x142512c4110bd9 0x22bc4344a27895a) (w 0xb542fc87d31453 0x28ae15982fd03aa 0x28b615a835905a1 0x1f0e3cd887f0f85))) (q (q (w 0x10d42f0867b0be9 0x1c841c28708945f 0x28ce282851c9463 0x142c2ce84350a5d) (w 0x14bc26285f4946b 0x1d7440d4a37886a 0x28e642f85ec9037 0x17b23f5c7610fd5)) (q (w 0x280c3ec4a3b8bb2 0x20ca51fc5ed147b 0x290e40a8a41914a 0x20e4522c85b0fb5) (w 0x20da524c2d5148f 0x1474525c8631112 0x28e63ab8a38949b 0x1423aec75d1071))))) (q (q (q (q (w 0xaac1054a4f870e 0x1d7c3ee4a51863a 0x294e15583f28fbb 0x17dc52ac75710d5) (w 0xebc4f14a5790be 0x29664f487d293c7 0x1f7c3b087b303d5 0x7400c8a3294b7)) (q (w 0x297645288a29467 0x1b643e988af1119 0x1ee63ad87b894bf 0x1472530c3530df5) (w 0x13cc3664a638a06 0x7400c8a6294cb 0x29a61bd834294cf 0x288a535c2ab07e1))) (q (q (w 0x22743cb4a6d8c96 0x1f7c45787f88f2f 0x1e4e42d879294df 0x217a538c66500a1) (w 0x22943ea485f914a 0xdb63f9836c8fab 0x1ed23f9c28300c5 0x17642fc4a7390be)) (q (w 0x29de2ec85f494eb 0x29c253cc9d30fad 0x198c3684a718cc6 0x7400d8a3a94f7) (w 0x29fe5268a2494fb 0x1eda540ca790df5 0x1d7c3dd47b79136 0x2a0e32586f68f77)))) (q (q (q (w 0x20ce41988a510a9 0x155a462ca7d1189 0x1702542c50b0b26 0x1d543bf4a8789ca) (w 0xdbc16e475580aa 0x294e1878a528eff 0xb8a544c30f14d5 0x192c37c4a8b8a4e)) (q (w 0x17d2547c353151b 0x2a4e2f08a91885e 0x1fd63bd887f0fe9 0x217254ac6051189) (w 0xa540f74a979452 0x2a6e12c82e09533 0x20f254ec6db11a1 0x27e42974a9f915e))) (q (q (w 0x210644d88409543 0x2782551c8af10b9 0x1d663eb8759114e 0x231254eca9d1195) (w 0x218c2f648c58c16 0x20623adc8370eb6 0x4fc53848199112 0x2a961c282de90c7)) (q (w 0x3da553c5470bad 0x1b3a554c31b0312 0x27da555c68909e2 0x1c241c389f78aea) (w 0x2ab433289f6955b 0x2ac62568422955f 0x12c4028857f0cd9 0x293e1c48a4e9567)))))) (q (q (q (q (q (w 0x2ad6384858314e1 0x1ccc55a8581149d 0xe4c0258390956f 0x100425084228723) (w 0x207644e881c8727 0x41c23b847313d9 0x8542ab85550206 0x292c28c4ab98422)) (q (w 0x2af620885e91577 0x17a455fc9d510c1 0x1bea561c4111583 0x1d7428d4ac586c6) (w 0x191437b4ac79156 0x2b2e217852e9593 0x17a23a2c7470e89 0xae43a24747949a))) (q (q (w 0x2b3e20885e8959b 0x140c568c09d0a35 0x1da63b4804895a7 0x298a56ac52305c5) (w 0x2641694a63813a 0x5cc1d183ce95af 0x2b6e05e853295b3 0x1d223bbc77700a9)) (q (w 0x2640694749913e 0x18f42f44add82ea 0xaec36c4adf8bb6 0x2b8e32286f895c3) (w 0x35c3ef88af0f19 0x191c20985e88f1b 0x7542fc4ae58bb6 0x2ba61cd82f295cf)))) (q (q (q (w 0x103c2f44aeb817a 0x2bb605782e2881f 0x1ab2577c42f0bf1 0x274c4304af189ca) (w 0x2b82579cae313a7 0x17aa57ac761111a 0x1d7c3ff4af790ba 0x1ffe38e87088ebf)) (q (w 0x17aa57cc4910ac5 0x140c28d4afb8bb6 0x2bfe54f87d295fb 0x1394580c5930b75) (w 0x2c1628185189607 0x1aa2583c0bd0a61 0x2bfc1694b09852a 0x1d8441e853095ff))) (q (q (w 0x16f2585c831017a 0x214c2de4b0d82f2 0x14c441ec83d0ec2 0x7b2587c0bd02f2) (w 0x1b6c48b4b11852a 0x2c560da8a3a9627 0x2c2e04e8b0b15f9 0x2a8457e4b178a06)) (q (w 0x2c661a586fa9543 0x1462589cb131221 0x10bc208852f13f2 0x22944474b1b8a06) (w 0x223436c4b1d907e 0x223615987618ec2 0x2c7e422885b0fcd 0x17da590c34d066d))))) (q (q (q (q (w 0x2892591c5d903b2 0x2c960da82d1147a 0x1f8a436c89b10d9 0x295444747e39136) (w 0x75436c85f714ab 0x2ca627285ba964f 0x20c2595c1d50bed 0x18c2596c5191452)) (q (w 0x2a8c3ef4b2f8c76 0x2a8e0da8a228fbf 0xcaa598c4070a51 0xb8a599c325015e) (w 0x1edc42b4b358156 0x2cc60488b30966f 0x17d259cc2b305a1 0xb4259dc6730bc2))) (q (q (w 0x228c5414b3d836a 0x297442a4b3f8eae 0x2d0e2de86fb1683 0x22025a2c7bb03dd) (w 0x1f741684b47915e 0x2d2637d81b5115a 0x1bda5a5c5d915cd 0x214a3abc7571146)) (q (w 0x2c641a148a3953e 0x2d3e1ac86fa969b 0x17a2540ca8105a1 0x284c3134b518c96) (w 0x4408e8af896a7 0x2d5e31f86f696ab 0x21625acc1a90bd9 0x21bc2fa485990b6)))) (q (q (q (w 0x21be29788431112 0x1de402a4b5b885e 0xbcc50682f08ef3 0x2d7e1a5870896bb) (w 0x29da5b0c63d15f5 0x29141694b63885e 0x222444348399072 0x29165048842910f)) (q (w 0x2d962728411088d 0x2b3a59fcb3f10d5 0x1fa2567c5d90c96 0x1f8c17947e99002) (w 0x4b42de4b67914e 0x205e44d881696d3 0xacc56282fb16cd 0x1e4644d879096d7))) (q (q (w 0x17a2430c89b10c1 0x1d5c4414b6d9496 0x20d25b8c6a716df 0x2dce28c89d593aa) (w 0x226c41a4b758822 0x2dd63258b74906b 0x1ab25bbc34b0dfd 0x7242fc4b79852a)) (q (w 0x2df632785ea96f7 0x14625bfc1a91445 0x10bc20884471486 0x1d6c28c4a4389ca) (w 0x2e0615a82d08eb7 0x2e0e36c8b1d0a5d 0x2e162fa8a970bd1 0xb425c3c4010921))))))) (q (q (q (q (q (q (w 0x28144494b89947a 0x1dd644e8774940b 0x10bc36c8a550be9 0x2b8458e8b0694ab) (w 0x17642ed89b095c3 0x2c7647980629363 0x2e260da8b891545 0x28162088a05143d)) (q (w 0x287e0da84110eb5 0x2e2e150868b0d9d 0x1b623f9c0330fe5 0xe6c178488f911e) (w 0x2af25c6c3010576 0x12ac27e4abd8bb2 0x25a41a9897a971f 0xb740a080b492f7))) (q (q (w 0x18fc3534b9185c2 0xe3a5c9c4e50ce6 0x1425cac04d009e 0x1425cbc57d0afe) (w 0x1bea5ccc5830b02 0x2da6453885716d2 0x2e6e026804b0cd5 0x199e333804f0cd1)) (q (w 0xd241a0813713e9 0x1be452e88828cd3 0x17642fb4b9d8d52 0x1cf427d86ce973f) (w 0x2e8e36985329743 0x21a25d2c50b1329 0x2d1e3538869968e 0x17d25d3c64b1739)))) (q (q (q (w 0x46c0b54ba39746 0x4cc0c64ba98306 0x8bc1a04bab82ae 0x13a44f28054975b) (w 0x1543fa83a893cb 0xd021d4c6770cf2 0x72410247f5849a 0x3da5d7c2f50352)) (q (w 0x26825d8c0410a96 0x2ed64ce8bb38db6 0x71a5dbc04101dd 0x152c3794bb98346) (w 0xdd43844bbb8c2e 0x202e44f880a977b 0x20325dfc22d0681 0x1d2c3e6480d9132))) (q (q (w 0x1a3a5c2970092 0x297441f47498e92 0xfc25e1c6fb1783 0x12ac3674bc582ba) (w 0x174c3684bc78d92 0x2f2e31f86f89793 0x14ba5e6c6d30bd1 0x21443b84bcf8a16)) (q (w 0x9bc17847718092 0x10bc5d1427184e2 0x2f4612882329747 0xd023bac77500a9) (w 0x197c3844bd3844e 0x196c32e805097ab 0x218e431870897af 0xfb20b1c1630685))))) (q (q (q (q (w 0x229443b4bd98266 0x1f5e44d87d690ef 0x21ea5edc04101f1 0xbfc500487b9112) (w 0x2f7e113863697bb 0x1b425f0c48b09b1 0x1b3a5f1c6c90996 0xfca5f2c4d70992)) (q (w 0x122c3184be7830a 0xdd443183f297d3 0x2fb6245863697d7 0x2faa5f7c04101ed) (w 0xc241e64beb8e66 0x92c1584bf182f2 0xaf40dc85ea8563 0x7041194bf38daa))) (q (q (w 0x941c94bf5837a 0x2e1e2508b868727 0x7125d5c06f1755 0x8c0e141c58046) (w 0x71e01181c68387 0x107a212c0250849 0x94211441f804a 0x79601981e48847)) (q (w 0x3320c7c06f031d 0xcc0f140cd8062 0x32601880c883c7 0x632065c0310195) (w 0x8ec50e418d80de 0x1160178044943b 0x10a0c9c06f0325 0x1bc0c84043805e)))) (q (q (q (w 0x62e037818a8323 0xaba156c0710559 0x8405b42af80e2 0x2d601080b4816f) (w 0x13fa010c0210165 0x1cc28040b380e6 0x13f603984fc89ff 0x1082023c02f008d)) (q (w 0xd42204421804a 0x10fe01a843e8883 0x2ac2221c0350885 0x1cc5c74025804a) (w 0x1c603882b080e7 0x2ef2158c3130efd 0x9345dc45018e5e 0x28600c80a09563))) (q (q (w 0x13a201fc017007d 0x1ac27544e980d6 0xee00b803a89d7 0x139a00bc0170079) (w 0x7420a403d80d6 0x10de0168436882b 0xa5a0dcc01b0371 0x64051429780d2)) (q (w 0x5f6033817c8147 0xa620bdc06702f5 0xc845d8429980d2 0x2e3e1908bba89cf) (w 0x2b725d8c6731525 0x1ccc5574add8612 0x1be0378862955f 0x2832431c02b13b5)))))) (q (q (q (q (q (w 0x17645c249db8052 0x2e162ed8a04941b 0x1a3a6c74d000d 0x1d44003474f8e9e) (w 0x1e3a980068ea3 0x1223a9c76f0091 0x1dcc024476d8eda 0x1dbe3bd80548093)) (q (w 0x21a02ac77d00a9 0x1e0404347738f06 0x4c63ce8130810f 0x67a3bdc7a7033d) (w 0x1e940cf477d8f46 0x9263e38248833f 0xff2139c7c904e5 0x200c1fe4781900e))) (q (q (w 0xff640283fc8f07 0x1b623cec8930db1 0x225436c47a39122 0x1b6644b86d88f4b) (w 0x9220cfc889033d 0x22241fe42499112 0x1e9e42d884487fb 0x4c23e3c85b109d)) (q (w 0x216c3c0413190b6 0x1e5640087948f03 0x1dca3e4c8010fe1 0x20043bd47739002) (w 0x1fc645788488ef7 0x212a3f6c8a50fd9 0x22940434801914a 0x1df6452877c810f)))) (q (q (q (w 0x1e0a401c8a5111d 0x226c3d147839136 0x1ef644e87bc8f47 0x1eaa3c3c89f0f0d) (w 0x227c3df47ab913e 0x201644f881e8f7f 0x1e223b3c8990ecd 0x22643d647899132)) (q (w 0x1d3644c874c8f5b 0x1d3a403c87f1045 0x21fc3a9474f90fe 0x1dbe43f876e8ea7) (w 0x1d4240fc8511049 0x214402a475190a2 0x1ec63fb87b080ab 0x122003c7f7000d))) (q (q (w 0xc400a40498fee 0x16e02d80148063 0x52017c02f0029 0xd400a40338066) (w 0x15e02b8014806b 0x5202cc0590029 0x236c00a47f791aa 0x209647680149047)) (q (w 0x52422c8d90029 0x238c00a484991ba 0x213e47d80149097 0x52428c8f30029) (w 0x23dc00a485b91d2 0x222646f801490ff 0x52447c8e50029 0x24031401591de))))) (q (q (q (q (w 0x2e00580628013 0xfa006c00d00c5 0x9c01d403f804e 0x5e01380168077) (w 0xea013c065007d 0x19400b403b80ca 0xfe00f8044802f 0x11a021c01f0085)) (q (w 0x9d40384045803e 0x8e0118ab0808f 0x1fda00fc01f005d 0x22dc411402f9162) (w 0x1c6463882480c7 0x21223fbc8b51089 0x22fc42548239172 0x2116469884e904b))) (q (q (w 0x216a424c8cd10a1 0x233c43f484b9186 0x214645d8888909f 0x5242dc8c1111d) (w 0xacc5f940159192 0x22260d98a2290ff 0x7540f68b07002d 0x29bc1e5488f8602)) (q (w 0xe6c18081d505e2 0x94431c48918576 0x123420248938c62 0xe6c18083ca912b) (w 0xad41838b3c912f 0xb7c12c81c29133 0x2276055889b85c2 0x15742b8889300a1)))) (q (q (q (w 0x22960da8a2c913f 0x22be31888930cdd 0x1be2296c52d05e9 0x192c45288b194f2) (w 0x3c44e48b586b2 0x22de05780f2913b 0x227a45cc24b0c65 0x14a244fcb130ada)) (q (w 0xc0c48c48bb8286 0x1b402248bf8602 0x1b60b380cc808b 0x18c2460c41d08cd) (w 0x16d2461c6b30d72 0x16ba463c05b00ae 0x16d22d7c5b300be 0x135c34d85b380ba))) (q (q (w 0x251c5a589b89193 0x192c32289ba919f 0x23662ed85e891ab 0x236e4d886450bd1) (w 0x189246ec8d91381 0x271c4dc88df8ce6 0x19144e048e39382 0x110a474c8dd11cb)) (q (w 0x59c06548ed89a6 0x18e4449823091df 0x18c2267c061099e 0x5740c648f397ae) (w 0x23ee05e853491ef 0x26ee058838305bd 0x28b622b845d0d95 0x2ac627184df0eed)))))))) (q (q (q (q (q (q (q (w 0x11b259ec22f0cd1 0x18d25a5c4c909a6 0xaec1784bb98442 0x26bc2c989a69777) (w 0x22661a68898977b 0x27b25f9c50b0a61 0x17644014bf786aa 0x2fee3a6882097f3)) (q (w 0x20425fec4130a31 0x12ec21bc437000e 0x201c3d04811805a 0x16f425a817b08f6) (w 0x14bc54f88530b76 0x27404b81051022 0x176c2088413013e 0x15542ec85dd0bbe))) (q (q (w 0x146457e88990aae 0x1f5440088031466 0x204628282b51482 0x5ec519c7530f41) (w 0x40c24b809d06aa 0x155457e88991702 0x21343ae87dd0aae 0xad43d187a50db2)) (q (w 0x2ffe03581b50a0a 0x2bf42088097086d 0x17742ec802d0a32 0x125c5fb44378bbe) (w 0x15545c08103020e 0x20ec3f887dd0aae 0x17742ef84371062 0xb40da850517fe)))) (q (q (q (w 0x52c17e806b096e 0x14c42dd85bd153a 0x204441f88550a5e 0x2ef44d784378a0a) (w 0x176436e893e9023 0x269c408894697ef 0x922408c95d1342 0x20444b842498c92)) (q (w 0x21d455c86269023 0xad440148758fe2 0x224614a889097ff 0x25644d284371285) (w 0x10de36d899d135a 0x1b6c4d285931359 0x1b6c4b64437886e 0x10de40884371803))) (q (q (w 0x204632f8a4f0e11 0x1702601c5830b02 0x260a602c06b00ce 0x1fc2ab4c078736) (w 0x1f4c4eb87f10e92 0x300c4c18899073a 0x12dc46989171382 0x2a740a98c050b76)) (q (w 0x21542978531005a 0x177c2ee850b107e 0x300c4c14c098bb6 0x302e46989171382) (w 0x176c60487d51132 0x302436e89b69813 0xbf45c04c098bb2 0x6d42858557065e))))) (q (q (q (q (w 0x1d843d287d30f8e 0xcbe15a850b1812 0x30262aa84710c6d 0x1f4c38487f1049e) (w 0x27045cc88990cbe 0x160c58988d31816 0x9ca606c50b0bb6 0x1dd43a282710396)) (q (w 0xfbc3b482f90516 0xcd41a5835507da 0x41c1fd8c0b1572 0x52c4c18a9d0206) (w 0x155425b849702da 0x16f444c85310aae 0x1fbc0168c050b76 0x1f4c3d387c70fc2))) (q (q (w 0x200c3d18b8310a6 0x142c60687610f4a 0x251c19789cd056a 0xcbe08389ec84e7) (w 0x862139c27312b9 0xa34148874d0f82 0xcdc19a83cb020e 0x1f4c3ea87eb0ff6)) (q (w 0x302c44c8307069a 0xad41cc88d111f2 0x2fdc2ed85df0bba 0x275c0e5819e851b) (w 0x41c3b5876d0e9a 0xfec239814b0206 0x155c55c823908ea 0x302c5cc85550b7a)))) (q (q (q (w 0x245c4a381b51132 0x30142988a9d11a6 0x1f4c3d387c7005a 0x1e943ce8b8310a6) (w 0x142c15a828d0ec2 0xa441088248833f 0x25720e5c1b3069e 0x26bc13989cd033e)) (q (w 0x28c3a7878a833f 0x67e0cf89a68493 0x67a068c0d10b79 0x300c4de419f977a) (w 0x272a139c8cd1222 0x67e1968437033e 0x1bca146c6430ed5 0x228c59443fb863e))) (q (q (w 0x24460a28586886f 0x1fbc4268ab90669 0x2fde41985189573 0x144c288810513b1) (w 0x6c60d882d09817 0x13842dd435586aa 0x74c0e789d889c3 0x17b459882d4981b)) (q (w 0x6d4598c85f0faa 0x3046289874c981f 0x292604e8a4915a1 0x17b252cca591131) (w 0x145e16a86d30a2e 0x20421aac2b506a9 0x2682408c5730aea 0x304e0cf89cd0ade)))))) (q (q (q (q (q (w 0x1a9a60ac1b50bdd 0xca60bc64d09c6 0xfba60cc00d0012 0x27c1694c1b82ba) (w 0x307e15a8357183b 0x1764610c5030f45 0xd340b983cc9847 0x309e2818530984b)) (q (w 0x862614c2250c65 0x17ba3e1c10b0f86 0x102c28c4c2b8822 0x104c28f440b8a0e) (w 0x7a228fc7750ed2 0x26f2616c26904de 0x1a40f74c2f8bb6 0x102c3a94c3180ca))) (q (q (w 0x1e663cc879b0e9a 0x176c57bc76115ed 0x18ec32f81b51382 0x245c4698575155a) (w 0x20e457e4c33928e 0xad46198c06986b 0x140c6194c078a06 0xa443cc810a9867)) (q (w 0xf2c06181cd024e 0xbc419b8c25079a 0x1fac3ae87fb05e6 0x1f4c3ed87d513d2) (w 0x260c44c834d056a 0x234415a85531866 0x301c4a3891511f2 0xc1c61989828f33)))) (q (q (q (w 0x1e6615a89470f32 0x1d9c0e7801703d5 0x1da43b68745180f 0x67a619c09f012e) (w 0x7a20cfcc130f32 0x69411847998f6a 0x1d3420587689827 0x1d22205c7750ef2)) (q (w 0x2b44283c5070a12 0x26bc0cf89cc986f 0x1f5c452419f92ba 0x2c9261ccb4f114e) (w 0x28243ce4c3b8bb2 0x142404b851a987b 0x30fe3cb87688a13 0x67c4a382fd1871))) (q (q (w 0x143c03f8530833f 0x22ac42c85bc9883 0x311600588489887 0x42a031c00b00c5) (w 0x3e203fc14f00fe 0x30e44a3410b827e 0x2c4114c3985fa 0x208e4828009001a)) (q (w 0x24161a981790799 0x2572623c6571111 0x83c319419f833e 0x312e01d84489893) (w 0xd5e15a835715ad 0x2b5e09a808b0041 0x7aa626c4710c61 0x1dbc3d04c4f836a))))) (q (q (q (q (w 0x40c2ab476f82f6 0x2fc61a68bf08f43 0x52c0bd84e31465 0x16ea0bdc5bd0b76) (w 0x27c57e4a3389c6 0xffc226841e98a3 0xd5c1aa876a889b 0x1fc442943558616)) (q (w 0x3156381863098a7 0x2ac262bc5030a5d 0x14342974ab180d6 0x29e653c82d298b3) (w 0x26e245ac2fd1169 0x10a462c4c5b8bb2 0x16ec0a685c298bb 0x31863b3876c98bf))) (q (q (w 0x22643ea87fb112d 0x1cac4e38295069a 0x272c4a3872f1306 0x26e20cfc19f139a) (w 0x30e40cf4c638dba 0x128420f419f928e 0x7545dd4c398802 0xc340bc83ce98cb)) (q (w 0x31a65a086f698cf 0x216457e80d1184d 0x1be2068c8351082 0x13843b44c6b8ca6) (w 0x1bea636c85716d2 0x194437b4c6f86ba 0x17d4369852e8ca3 0x67e0cf895c98e3)))) (q (q (q (w 0x31ce209864d1829 0x175a63ac049105d 0x17844014c7789de 0x1dd43b1801698f3) (w 0xb4014853298f7 0x2f541c38b9698fb 0x30c60da8c3098ff 0x1aaa640c41115bd)) (q (w 0x1e72641c06b00d2 0x176c3d14c859406 0x31fe2bf8c7e990f 0x2d82644ca470a39) (w 0x1d743d24b61836a 0x32363e488ac9917 0x323e45087f10aa9 0x211a03fc79700fd))) (q (q (w 0x8f410c4c918f2a 0x6241f64c938332 0x325e15486cc992b 0xc264cc5050aad) (w 0x27c264dc00b001a 0x10423549f18bc2 0x28864dd8a20993b 0x10a628684290a65)) (q (w 0x327e179826d05e9 0x291e1698a470a35 0x32862ef82b71005 0x1e8a4f5c1af13d5) (w 0x212a651c5df056e 0x212e485800b0012 0x1052485cc850bd1 0x1b541684ca58932))))))) (q (q (q (q (q (q (w 0x21843eb85eb194f 0x327c1d187749953 0x5d41e84cab85e6 0x217c4414cad86ce) (w 0x32a2658cb09195f 0x32ce1b18307036a 0xd0c1a3827f17a1 0x9ac0ce8216996b)) (q (w 0x9ae0ea8a56833b 0xc844ae894716c2 0x295e33985db0632 0xe6c4f080bd16cd) (w 0xc7419089831262 0xbe41ac8b89128e 0x2d9e15d86dd1372 0x260c4a383531121))) (q (q (w 0x25741898317196f 0x2d9e36e89b916ce 0xbd417881530751 0xd8c51489e90bee) (w 0x2a8c5c481d510ba 0x1c021d4c2b30bb2 0x268265cca031152 0x32ee048809d0a52)) (q (w 0x101c65d875905a5 0x24c41b18cb90bd2 0x251c18e83211306 0x245447c8b670752) (w 0x26e42ec86ed05f2 0xd223acc2b30dba 0x2e645b3c343049e 0x264a65cc52915ae)))) (q (q (q (w 0x10bc01b8cbd88d6 0x14cc06a8cbf884e 0x1f4c3ed8a9f0f26 0x6d44a34cc18a06) (w 0xb4c1b18983063a 0x330e15982f905aa 0xd0c1a4824f072d 0x260c1cd8970998b)) (q (w 0x251c18e8cc5198f 0x22ec0ea839915ae 0x268417a82f30a52 0x330c3e98cc113d2) (w 0x26e437582f9139a 0x2f415982c50dba 0x330e37689311976 0xbcc4fdc9fb0fc1))) (q (q (w 0xacc1cd834d1993 0x2b5c12883469997 0x2682666c5291732 0xd2c3848ccd15a6) (w 0x234c52087d505a6 0x24c465d82c5122e 0x34c1e182d2999f 0xe6465c89a11982)) (q (w 0x333c3c787e105e6 0x2f465d8ccb12e2 0xb1448b88d31262 0x4e41a34cb98566) (w 0x17646428aa29977 0x140c15989b9128e 0x32e44c14cc18c76 0x1bb417c831d0642))))) (q (q (q (q (w 0x1b744dc86eb0dce 0x271c52b89c09973 0x22ec55a8ccd17aa 0x245c4698cc11342) (w 0xb1436e89b90dce 0x2e2252bccb90dda 0xbe431d8a570696 0x251c15986dd1372)) (q (w 0xa446194a579972 0x2c6c0f48afd081a 0x12543dc875d160a 0x1f643ed8bbd1342) (w 0x2e5c5cc8051019e 0x260c19182d113ee 0x14041a5837d06fe 0x234c4688a570e12))) (q (q (w 0xbe448b891511f2 0x75415982c50dce 0x251c0da86dd1372 0x10bc65e42919972) (w 0x32fc4674a57884e 0x1f643dc8a0903d6 0xacc384834b05a2 0x251c0da89b903aa)) (q (w 0xbd405e89309867 0x21744c189e9063e 0x18ec5c48aa3069a 0x75414889711866) (w 0x1bb417c8cb9128e 0x1b744dc86eb0dce 0x19c436442918566 0x7a42fb89c70516)))) (q (q (q (w 0x17645c4863b0c96 0xb443ec87b91412 0x260c0ea81b506c6 0x330c190831f128e) (w 0x1b9c17c8291139a 0xacc36e89b90dd6 0x31405e8c7a8523 0x7ac217843504e2)) (q (w 0x1eec46785f705ea 0x21744338a2913d2 0x251c0ea81b51476 0x1764159891511f2) (w 0xa641e841eb9372 0x1d9c3b587cf02ea 0x3520bac3630eca 0x28fc1684c3385f2))) (q (q (w 0x176420382b305f2 0x27344c183631372 0x31ee40187e0947f 0x14dc3c084bd1956) (w 0x1da43a6850d0866 0x1e9c2ec86550eda 0x32f62cc88fa9973 0x17a265fc50b0f45)) (q (w 0x32e438088a710c2 0x176448a88f911a2 0x210c29b4cc1817a 0x17d425f84c507fa) (w 0x1d344eb850d0866 0x19541d1876d0ed6 0x21c43808c9f05e6 0x24c66088ab0fce)))))) (q (q (q (q (q (w 0x245447c88d10132 0x2f41b185d90566 0x30ca049c1b7035e 0xd8c16987db0f26) (w 0xc8449880bd0566 0x101c0f5831d1306 0xff617c86dd0522 0x1d6225fc3ff0885)) (q (w 0x9c1fe47598c96 0x101c0f581e7088a 0xff617c86dd0522 0x2b6c56e850f1971) (w 0x5d41fe8993085e 0x245447c88d10caa 0x2a7c0db81af03ce 0x1f543fd87db0f26))) (q (q (w 0xb4c3e989e9193e 0xd8c4dc8a3f0126 0xc8449880bd0566 0x101c0f5831d1306) (w 0x1d6417c86dd0522 0x13ec2364175939a 0x280c0ba85e887fb 0x28fc04982d30fb2)) (q (w 0xc844c1893106c6 0xbe42ec81eb063a 0x101c15986dd1372 0x1472049c9cd0522) (w 0x5d6281809d1072 0x7aa3acc50515a1 0x101c36e82f9063a 0x31ec1794a3f8522)))) (q (q (q (w 0xdf45cc4add8736 0x198464288dc9867 0x30cc384863b1732 0x269c2858add12e2) (w 0x101c48b88d30ade 0xf0c06948dd8bb2 0x20ec4f4879505e6 0x2740ba851d1062)) (q (w 0xacc46e89a10a06 0x28fc4c180bd080e 0x1b744dc86e705f2 0x7aa049c0930522) (w 0x24c4988321080e 0x24e36e82f90522 0x1c241c5838d144d 0xe2c1c6805082eb))) (q (q (w 0x10cc21a89d883d7 0x2376308846e8523 0x7b406b83c505ed 0x211c3dc87950fd2) (w 0x10bc01c8adb1086 0x17e20f6c1d5017a 0x245e29983c5948a 0x289e026804b0cd9)) (q (w 0xc6451fc0af05bd 0x2bee0db8afa948b 0x30ce32b83650e01 0x2282642c15d031d) (w 0x10344f64cb98ec2 0x330e04f8cc18826 0x1c02594cc691651 0x31a61b185c31682))))) (q (q (q (q (w 0x20cc2de4ccb82f2 0x140c21b8aca999b 0x3d40ac818e886f 0x2bfc5834ccf81f2) (w 0x2b6a57fc503013a 0x225a668c7a50f4e 0x22c41694897852a 0x17742ef89ec9163)) (q (w 0x335614a81e899a7 0x289416a86d31911 0x1d12644c1b50822 0x146266bc5dd0bbe) (w 0x179652088030bca 0x18ca66cca5d0dee 0x9c43544cdb845a 0x4bc57e4271851e))) (q (q (w 0xf340958afc99bb 0x126c5824cdf99ba 0x30961cf8c2499c3 0x2c9a671c27b055d) (w 0xd02593c6730bc2 0x1b6c4664ce586de 0x339e0628530919b 0x11e2674c7e905e9)) (q (w 0x1f544524ceb87ee 0x17645c14ced8fc2 0x31aa678c42f19df 0x18443794c6b86d2) (w 0x23344694cf38e72 0x27441c8ad2919b 0x234e2c98b069073 0x33267ac40d0e99)))) (q (q (q (w 0xd8460e415982b2 0xe8c06282f2983b 0x1f8267bc2b305f6 0xed41a44bf997f2) (w 0xa1c1dd4cf9845a 0x1dec1af821a99f7 0x6c61af81b08ef7 0xb8a67ec5050a35)) (q (w 0x2f46134cff86f6 0x170c35283d09a03 0x112e352844a9a07 0x9b613682650795) (w 0x1fea352c6730d51 0x135c3184d0594ba 0x342628185329a0f 0x342e24586810c61))) (q (q (w 0x14c2686c4d50e31 0x34a687c50b0b26 0x17742f64d1182f2 0x1b5451245dd8812) (w 0x2e22644c1b51912 0x309a689c34d056a 0x14ba68ac0bb0b3e 0x10bc68bc50b0b26)) (q (w 0x10445268c889a33 0x322630986f2949b 0x34a68dc09d1499 0xadc16a4d1d817a) (w 0x91c3b64d1f835e 0xae466e85eb0e9a 0x103416a82d70daa 0x140c28e81b51a3e))))))))) (q (q (q (q (q (q (q (q (w 0x34860d589ec99bb 0x1cd463f4d238366 0x14c40a680d298ff 0x30b42fb40d38176) (w 0x90c3b54c2d83a6 0x90e60689d703d2 0x222651188891a41 0x130629984c10a61)) (q (w 0x348c4448c2d0485 0x10344f542438bb2 0x233463f49eb8826 0x31fe0a182de981b) (w 0xb7c17183170385 0x1984692c1431a43 0x2334017865f071a 0x31fc5384d279092))) (q (q (w 0x1ccc1c28709119a 0x4e40904d29805e 0x34b609f818c9a57 0x29c40a181c305c5) (w 0xbc39983850e12 0x34a64668d29061e 0x34a4697c6650e11 0x2122694c3850e66)) (q (w 0x4fc1f98d318626 0x96c16e4d33870a 0x34d638484b10cd6 0xbc6998bd51a52) (w 0xbe46683851a62 0x349c12b84b10cd5 0xbc69483850e12 0x349e1268230805f)))) (q (q (q (w 0xbe017872f1091 0x3c2250c4a1091d 0xbf41d44d298a82 0x30dc3b280268753) (w 0x2740bc8d1f01b2 0x197e466865e986f 0x1424fac8cd13e9 0x23342524051919a)) (q (w 0x27de46689f6894b 0x293a557c8cd155d 0x233455b4a4f919a 0x29c64668a70956f) (w 0x2ad2559c8cd1565 0x23345c84ab5919a 0x2f5e4668bd69723 0x2e5a334c8cd0cd1))) (q (q (w 0x23345cc4b97919a 0x2fae4668bea9733 0xd2037c8cd00dd 0x23340194035919a) (w 0x16e466805a8067 0x15a018c8cd0061 0x233444f4057919a 0x23ce46688f2913f)) (q (w 0x162463c8cd118d 0x233459e4059919a 0x30664668c18967b 0x2042556c8cd1559) (w 0x23346014811919a 0x2f564668bd49807 0x7aa64dc8cd1935 0x233451041eb919a))))) (q (q (q (q (w 0x5d646681749443 0x1dda1fac3f518b1 0x117421048cd8526 0x347e0bb85bc98b3) (w 0x34c615982fb05e1 0x1fda677c2b319dd 0x23fc005800d0012 0x11ec403879a8fef)) (q (w 0x347c4198afc900f 0x2c409048ff813e 0x6c2f74d338156 0x4b43bb4d37803a) (w 0x13842dd85bd09ba 0x103e32a840e825b 0x21843eb8ca70bd9 0x329e1be870889c3))) (q (q (w 0x34e62bf8b9714e2 0x304269dc1330241 0x5140284c118a22 0x10c2344d3d8962) (w 0xc640214d3f8a9a 0x2a7c6384d41862e 0x93c0284c719452 0x350e1a18349028a)) (q (w 0x351611686930c65 0x18b412d89f30cd1 0x27ce12e80508c5b 0xde61bb837900a1) (w 0x5044f94d4785ba 0x18da4f9c2e105ba 0x4405a4d49845e 0x14b636b852c9a97)))) (q (q (q (w 0xd026a6c63d0c49 0xe2432f4d4f86f6 0x354e15586c89aa3 0x355622184030c61) (w 0x355e23684bf08dd 0x3e407b80890199 0x200c3f08a009ab3 0x357615d8c3c9ab7)) (q (w 0x17a26afc85f107d 0x139420886a7195e 0x358e43685f49ac3 0x2b025b9c63f16e5) (w 0x20ac2744d658c96 0x4ac63a84e89acf 0x31d632285ea8257 0x1be26b4c11d068d))) (q (q (w 0xc3454c4d6b86a6 0x32cc453430d8072 0x11c45974a9993be 0x1aa2597c5550dee) (w 0x2332329c6530526 0xd9c37d48cd851e 0x9be13789d69967 0x35b61b182b305a5)) (q (w 0x1da26b7c1e50405 0x6a416e4d718c9e 0x2b8c2f5834b1ae7 0x5a6bac6450bb6) (w 0x12fc2364d778eca 0x2f3428c4d7991ba 0x2f761598bdc979b 0xbd25bdc86d16f5)))))) (q (q (q (q (q (w 0xc4451f4a5b94b6 0x35f6401883e9af7 0x65e2ef81970bd5 0xacc45387e305e9) (w 0x35fe15982f48bbf 0xa626c0c61708dd 0x99e1e683d104ce 0x2f6a14cc64b0751)) (q (w 0xea618a8541015e 0x2f36520885f1799 0x70a6c1c22f0c65 0x28f45c04d858346) (w 0xbf40da8c151b0f 0x2dd62818b749b13 0xfea561c5d91585 0x33a44394d8b8e72))) (q (q (w 0x2c1a6c7c2b31b1b 0xd6437c4d918a5a 0x365618a82e09b27 0xd4c44b4d97815e) (w 0x229c06888aa912f 0x36665208b0481a3 0xd8c59cc2fb1671 0x367615d82f49b37)) (q (w 0x30626cfc5990a5d 0x2c4c3f94c198016 0x3686053808e8fe7 0x2c004800d10a1) (w 0x3403848519626 0x1c6589800b0012 0x304a693c1a31a4d 0x1b6c0494c1384fa)))) (q (q (q (w 0x32961fb8ca48127 0x6c2267c4d7099d 0xc1c68941b1860e 0x35362ed8d4c9a27) (w 0x2bfa3b7c0670edd 0xb41484aff85fe 0x7b618081ec8523 0x348a4f5c01b13d5)) (q (w 0x30140bd4d238036 0x1614026858882f7 0x1a5403086968b0b 0x1a563248afa8b13) (w 0x2bfa34bc62111b5 0x2c4c60c48db8566 0x82a57fc28515f7 0x1041064c198082))) (q (q (w 0x3696203846a9b47 0x108a6d3c1b51491 0x36a6235846d094e 0x244274dab8886) (w 0x213e589800b001a 0x2d724fdc9fb1401 0x1b6421a84330fd2 0xb426d6c5031706)) (q (w 0x2e7c0d786730ef6 0x30c4ed874d0f8a 0xe8c613877900aa 0x282441f839b0742) (w 0x36b421a84330fba 0x33bc36c879d1006 0xbec15985030bb2 0x4ec02080f480ab))))) (q (q (q (q (w 0x34420c8c18f0322 0x2b423bdc09d0612 0x2cea688c179199a 0x10345ae4daf987a) (w 0x4e4256858e9b63 0x13fa6d9c3930ac6 0x163a6dac4c7093e 0x36d42b181390952)) (q (w 0x36e62ec8d649b6f 0x326a6ddc5d90bd1 0x241264dcb130012 0x47a6dec3030736) (w 0x12c2c74dbf811a 0x158c09c811e9b83 0x37160b283b89b87 0x1bda6e3c1b51269))) (q (q (w 0x372e2818dc99972 0xbec5744dcd8c96 0x373e251849095d3 0x2af26e8c2bb1291) (w 0x10bc5064dd38a06 0xffc0124dd58822 0x10c46e846d1baf 0x1514679831f063a)) (q (w 0x3766589861109f6 0x474028862d00b1 0x2c4c2468485022a 0xd742dc81308c5b) (w 0x11e408380950f42 0x20142838749143a 0x98c55889d70f7e 0x10340cc823d09be)))) (q (q (q (w 0x2b942f586a70d52 0x22ac32285db1aca 0x1fc444388a710c2 0x21ec50b8a151142) (w 0x822283cac91152 0x83c3134ddb83be 0x61c5eb86cc9bbb 0xab22e5cb130b96)) (q (w 0x37863648ddf8496 0x10a6f1c32117b5 0x7f66bc8b1303fa 0x35e631d84db0d8d) (w 0xfca6f2c165011d 0xa743664de78552 0x37ae30a86d09bd3 0x175a6f6c0410a9d))) (q (q (w 0x1d443d74def8312 0x1eb443f82709be3 0x9c63b4876d0eea 0x37ce1b282930795) (w 0x37d60ea81d90371 0x2d726fbccdf1a45 0x185460c4df9946e 0x37ee08a83469833)) (q (w 0x1dca6dfc15f1b7d 0x1dac3a480950202 0x4c2448232812b 0xc7439c8c888203) (w 0x2c4c39788108ee7 0x15d40f58bd49913 0x18c26fecb130ae6 0xa041184dff8e26))))))) (q (q (q (q (q (q (w 0x142700c6370c62 0x380e58985770af6 0x3c211804f038d 0x1dd41b64e058022) (w 0x54c12083c1025e 0x7a416882d50986 0x17e417882f5185a 0x27a43dd87dd173e)) (q (w 0x17b442e88671452 0xbf40ea85d9036a 0x10b426e844882a7 0x58e0b481628483) (w 0x18a1b6c1391b7d 0x18ca031cb13001a 0xb7a1e0cb130cbe 0xb92216c0ad0622))) (q (q (w 0xe5226ec25d04b6 0xb845108259028a 0xde2510cb13147e 0x12a405943799626) (w 0x1b5417a40b38bae 0x381e51489e915ce 0x2c4c2d585ad1639 0x2c4c0068c44963b)) (q (w 0x382612d82e2988b 0x382e58981eb0e12 0x31d2706c259038d 0x2bc5104c758bb6) (w 0x15c42b680509443 0x5846954e0f9626 0x197a695c3470682 0x2c4c4fa465f9626)))) (q (q (q (w 0x146589805093eb 0x10a01fcb13007d 0x2c4c25240439626 0x27de58989f6894b) (w 0x293a557cb13155d 0x2c4c55b4a4f9626 0x29c65898a70956f 0x2ad2559cb131565)) (q (w 0x2c4c5eb4ab59626 0x19a6589866897af 0x2e625cbcb13172d 0x2c4c5f54b999626) (w 0x36589800c97d7 0x2a004cb130011 0x2c4c479400b9626 0x2cf65898b3c91e7))) (q (q (w 0x2042556cb131559 0x2c4c60148119626 0x2f565898bd49807 0x5d20f5cb1303d5) (w 0x2c4c60641759626 0x34e65898d38981b 0x351a69fcb131a7d 0x2c4c4f94d479626)) (q (w 0x350e5898d4293e7 0x34f26a0cb131a81 0x2c4c6a84d3d9626 0x35462178b829627) (w 0x176c571864516a5 0x34e63988d389c23 0x2cce16e8b3305c5 0x1dda709c37d1731))))) (q (q (q (q (w 0xdf40284e1588e6 0xdc40284e1786fe 0x5840904e1986e6 0x8ac0054e1b868e) (w 0x22642ec8a5e9c3b 0x388633181ea9c3f 0x319a711c1bd05b9 0x15ec5eb4c67852a)) (q (w 0x389e3978c029c4b 0x34d2714cad91561 0x93c11a4d35870a 0x10445fb8b00846b) (w 0x1c242c081ea97ef 0x388655a8e211c57 0x142716c37d17a5 0x97a717c3830702))) (q (q (w 0x29c2360c6c10d72 0xb7a718c2df015a 0x1c1c7184e33815a 0xa9409f80508e0f) (w 0x38c618e83eb07da 0xb9271ac2510681 0x94c1574e378386 0x38ee3ca88ac9c73)) (q (w 0x38f63ba8763004d 0x1c6271fc48d1c01 0x1db2720c6850e4e 0x95c1564e438f5a) (w 0x2112722c6cf0d8e 0x1b32723c009001a 0xd8c1e64e4984f2 0x393624686309c97)))) (q (q (q (w 0x82727c29f0405 0xcda010c5291176 0xd646c988bb991a 0x394638e8e20991b) (w 0xcba729c39308d1 0x1f2c14b432f8206 0x112401b82029cab 0xee3b2803a8407)) (q (w 0x2a9a72bc1c105c9 0x6f46ed4aa789f6 0x1447178e329bb7 0x11a424f84049cb3) (w 0x1f846c8449f882e 0xe2c6974d91907e 0xaac304820a9a5f 0x36be2f08dae9cb7))) (q (q (w 0x17da723c00b1c8d 0x275a0e9c1d30cfa 0x37ba1d2c3a5074e 0x206c3d24e5d8e7a) (w 0x206e2178503088e 0x397e31e85db1215 0x2360af808d0199 0x37ea0afc2830775)) (q (w 0x196c5eb8dfb86f2 0x12c43184e618c66 0x399643182f09cc7 0x399e08a8141068d) (w 0x39a63f08bdd125d 0x39ae633875f10cd 0xb7417183150169 0x26f45b9899c9cdb)))))) (q (q (q (q (q (w 0x39be58289a096e7 0x69a5b9cb731385 0x10bc4c64e7183c6 0xa644ae4e739366) (w 0x245447c89471372 0x39d64e389cd0533 0x256c0a9c2b302a5 0x23d448989b7128a)) (q (w 0x244e14c89c691eb 0x26e44748caf1725 0x2e4e4d789931382 0x271a657c31705b9) (w 0xc5c7114b939726 0x2e4e5c989cc9c47 0x218473bc6971379 0x28e651c8e689cf3))) (q (q (w 0x2f41828e0710b9 0x24c4217869703aa 0x251c4e089cd1372 0x140c4b14e079326) (w 0x39ee281899a9cd3 0x2da73ec5e10bed 0x39fe07a80f70276 0x2bbe4dc8aef1325)) (q (w 0x47a740c19f12dd 0x67c4b84e83826a 0x19cc1a98ba69d0b 0x27044c189c7052a) (w 0x251c4e689b912e2 0xa1c13f86329d0f 0x217451489f09d13 0x27044e388e903aa)))) (q (q (q (w 0x3a2e4a389cd1372 0x23544df863d1389 0xed41db800a937f 0x13402783949d1b) (w 0x116425384249d1f 0x260444c89449d23 0x27324a2c96f12b6 0x239456148e991d2)) (q (w 0x26844c989cd1372 0x25be4e98d6a92b7 0x2dca4c0c6111395 0x2dce4ce89c90a06) (w 0x258a741c08b1d05 0x22fc4bf4e93833e 0x21745148bb09d2b 0x271c47489b91326))) (q (q (w 0xbec4bf4e979382 0x3a6e0ea89f09d33 0x13f274ec0091889 0xb7a74fc459094e) (w 0x35ac4bf4ea1862a 0x1842da4ea39152 0x371e6e389489d4b 0x2e4a753cea50779)) (q (w 0x14436e86e3192e 0x135c26484190836 0x231e20385b5118e 0x2c82754c0610771) (w 0x18fc4e34b21856a 0x322c5824eab9382 0x3abe71782e29d5b 0x2cd2758c2b51919))))) (q (q (q (q (w 0xa1c3184eb39c5e 0x28e651c89589d6b 0xb8a75bc0091091 0x17ec34d4eb986f2) (w 0x4e40b0811e8bf7 0x3aec38a85629d77 0x26c45604ebd8022 0x158a75fc9bf1583)) (q (w 0x3b0e0088ec19d76 0x2732762c393004a 0x18443058ebf9d7e 0xe4c2038ebd1396) (w 0x3af62568425004a 0x21943ae8b051339 0x15a40b48ea49d8f 0x3a9638a8169077a))) (q (q (w 0x158a764c0610779 0x4475d8ebd1d4a 0x270a752c393004a 0x26c475ec9c91aca) (w 0x1b7c36d86cd1d97 0x101c14382790e1e 0x3b3675284590ade 0x17c0b08b870ac5)) (q (w 0x2e1c0048ec09d9f 0x1a2464b4ed19d9e 0x1b7c4d84ed38e4e 0x1b6c1dc8ed31d7a) (w 0x107c22c8ecd1da2 0x383c2b784ad080e 0x3b02766cea51d9e 0x1c5476680110802)))) (q (q (q (w 0x47c44e8e849d83 0x272c30b86eb0ac6 0x12b42b88ec1083e 0x15940308b8700ba) (w 0x1ce464b4ecd9d4a 0x3b4e56089cc9da3 0x1845c38ec31d99 0x30e4761841e9d9b)) (q (w 0x3b3c1de4ec3895a 0xb7a766cec11d9a 0xa1c7244ed59c5e 0x3b340b48ea69c93) (w 0x3a9675285651d82 0x26d2753ce890779 0x1f8c4b6894318ca 0x3b06530897e98cb))) (q (q (w 0x319663288a712da 0x584766c08f00ad 0x3a241dc8dc51daf 0x325e3938c969db3) (w 0x149c7078c291db2 0x12b433f89d10846 0x3b667528ec308b2 0x240388db90029)) (q (w 0x2f846148edb909e 0xee46e28ecc9dbb 0x30a46ff8e890ac2 0xd641a9894a9b8b) (w 0x383c3898dc49bff 0x2f846148eb69b8b 0x1a440058eb69d9b 0x2c76d4ecd9d9a)))))))) (q (q (q (q (q (q (q (w 0x3b343058edd0d22 0x3b646e283b30762 0x1164256844d080e 0x1064707856f0a4e) (w 0x37167528ec31d8a 0x2a766c1651dad 0x18da5f6c22517da 0x17ec6144ed7849e)) (q (w 0x17ee02f805d1d9a 0x3b364da85d91d79 0x260470785fb1d4d 0x3b1429384191b8a) (w 0x322fdcea51d86 0x133e0128013099e 0x133c1de8717113d 0x17ec2ae8eb502d2))) (q (q (w 0x135c00644cf9d4a 0x1c5e15d8b268bf7 0x175a4c0c7291bdd 0x3b221ecc3d907b6) (w 0x51417143db80be 0xad46454dc58286 0x25642818b050bc2 0x26744b689bd136a)) (q (w 0x37be2b580509917 0x25744c18d111261 0x2562688c9af1342 0x3162752c96d169e) (w 0x135c34d4c598a42 0x1a6a753c55d0c62 0x18cc31b8eb58916 0x2daa761ce89044e)))) (q (q (q (w 0x2564762c92f017a 0x19fc3194ec992fe 0xc9407c8ec89db3 0xcb4303861511ea) (w 0x3b6e36f861a9d93 0x2fb431986911d6d 0x3b6c3078ecb044e 0xebc1da83991d92)) (q (w 0x1a445f04edd876e 0x3ae476e4be18b56 0xcac0468d289dbb 0x185476482df068e) (w 0x3b2c5f08eb69d93 0x3b2476d860f0376 0x116476e8259049a 0x101c226841f08be))) (q (q (w 0x149c62c84ad0732 0x63c1da8e0f0ade 0x133c1d78571076e 0x392262cc0250aca) (w 0x272a75bc0611d3e 0x5a47674c5998b2 0x3af66178ebc9d93 0x2732767c615083d)) (q (w 0x13625a8c9c716a2 0xedc00685ab0d12 0x3a444e58edd876a 0x133c62c840107fe) (w 0x3b8626c800c9dbf 0x1b0412f8e490d6a 0x7040788a389dc7 0xcec12f81a903f6))))) (q (q (q (q (w 0x158c30f89b1067a 0x33436184c90dbe 0xebc76e800d031e 0x272c0088399076a) (w 0x148470784191d92 0xffc2b285710a4e 0x101c2678c590802 0x3b7c7078bdf1dbe)) (q (w 0x7ee62c8401099e 0x270a51cc71309b1 0x2b7e76389bd15be 0x3b7e0fd8edd880e) (w 0xcf42b181690bf5 0x100431b8e8913a2 0x3b7c2b78ebc8bf7 0x31642fd840703f6))) (q (q (w 0x1b0c77141fb899e 0x158c19e833b04be 0xcf6308841e8677 0xb7a560cac111e9) (w 0x26fc56083790dd6 0x149c2b786170c16 0xcb42038423083e 0x12b40fd833d099e)) (q (w 0x17a473587f69583 0x54694864b0bb2 0x326c427885100c6 0x2fb403880091096) (w 0xebc1db8be1031e 0x182c7618399076a 0x383c22f84590c2e 0x15942b885270ade)))) (q (q (q (w 0x101c2268423083e 0x12b40fd833d099e 0x27dc74540159582 0xdf437187089097) (w 0x2b062d084d8909f 0x1b6c425884f1d15 0x109430886170c16 0x17ec0fd84ad080e)) (q (w 0x3ada425c4cf002a 0x231c19d4bed8dc6 0x15bc2b880130022 0x1b6c2b28bed0776) (w 0x17ec764840107fe 0x383c26781fb002a 0xc4c16f433b9096 0xdc419d81c5118f))) (q (q (w 0x184c36d8bed0776 0x15942fd8ec90026 0x544258e0f0a4e 0x3b4a19dc4cf03f6) (w 0xcec4df86db0dba 0x7ec203884b0ade 0x5626780150bf6 0x7ee37d8ac912f5)) (q (w 0x107a19dc70d0d99 0x3a8c4b644cf895a 0x26f432286971406 0x17ee36f89c9080e) (w 0xfba386c5650049 0x212e7178d7b1756 0xca24bdc009023d 0x25ec0ab83f11a52)))))) (q (q (q (q (q (w 0x149c2b1808d1096 0x1a2435a8b870ae2 0x36cc38c841d0d16 0xca6393861508be) (w 0x1a2c425c2a30d99 0x17ec3938329163a 0x133c22c870d002a 0x17ee2b780248653)) (q (w 0x2b22194c9cb0652 0x27044e688e913a6 0x22740ac80f491d3 0x14b42fc415981f2) (w 0x2fb6219852e913b 0x15a62cc2b31ba1 0xe6c4bf4dd19852 0x31c74a8c6512da))) (q (q (w 0x88474e8057011e 0x1c6446186330ac2 0x383c6148ecf0a4e 0x5436f867f004a) (w 0x113420f845917c2 0x272444f8329095a 0x325c194867f004a 0x94707841f08b2)) (q (w 0x272c194867f095a 0x4646e880508653 0x2c42441118222 0x2f86112863688b3) (w 0x18ca632c1bf1ce1 0x93c1e04c979c3a 0xca2735c38f1ba3 0x3a8e76d83298bf6)))) (q (q (q (w 0x2e1a75bc24f05c5 0x3a8c4e54ecf89a2 0x3b4e74c89589d47 0x364a76dc1c105b9) (w 0x1b7c4e54edf93a6 0x3b9630784ce9dc7 0x3b9e34982210c65 0x3a8c77284071d99)) (q (w 0xc6c0c743298652 0x69a751cd2901ea 0x7740d34ee58376 0x2d42774c22100b2) (w 0xa0431b4b5198b6 0x2240184eeb8c62 0xca62fd83288113 0x6e2776c2bb1005))) (q (q (w 0xc6c5d54e439c86 0x2612777c3eb07de 0x2e0a778c9991596 0x4dc5ec4ef38576) (w 0x3bd633f871897b3 0x341a77bcee700a1 0x140c4d04d078916 0x25fc31f8d6a9df3)) (q (w 0x3bf65048aee9df7 0x3bfe717830f05b9 0xf7617083dd05c5 0xfc2780c63f0d51) (w 0x3bf43ce46c38d86 0x3be415d81d50bc2 0x25c44e089b9128e 0x2524562895e9dfb))))) (q (q (q (q (w 0x2e32781c6fb1bfe 0xc6405a4b8d83aa 0x344a782c2e305ba 0x140c3ad4f078c96) (w 0x3c2e1cd89789e13 0x24fc4bc889912a9 0x3c3e36d83289e1b 0x25c44dc8cb7138d)) (q (w 0x3c4637582e0996f 0x271c4a388911305 0x242a789c9711372 0x176432582bb1df2) (w 0x25c44e689b9138e 0x182c3088f0f080e 0x260a210c3290842 0x3c1e4a3895d1e0e))) (q (q (w 0x236278ac5650841 0x32dc4e64f1790c2 0x3c4412c82de996f 0x149c7078f198dd6) (w 0x3c5474283290842 0x133c19486171e1e 0x108603085b28653 0x1a6a194c5fb0651)) (q (w 0x1a5a2d9c6311dd6 0x3a416e4af395e6 0xdbc6bd40e985c6 0xde43fa8eb89e1f) (w 0x3c5611783488feb 0x2f2a0fac1f50511 0x2c9a5a9c63f16a6 0x3c6e4e389470566)))) (q (q (q (w 0x264c4c181ed1261 0x69a78ec9b9128e 0x2f452d4f1f8446 0x14252dc2fd0072) (w 0x2bcc4e44f21822a 0x1c9c4254f23937a 0xd2c791484b8d16 0x270457989cc9e4b)) (q (w 0x3ca60ee82889e4f 0x3c941a04f2b853e 0x132426b86cc9e5b 0x3cc610f83409e5f) (w 0x7d610f81f504bd 0x247a799c5031595 0xa7419d4f359a02 0x3cde1b18b248677))) (q (q (w 0x3ce64a781b51275 0x273479383531305 0x38641a04f2792e2 0x2e261598b889e77) (w 0xfba4b4caf312d1 0x9d41f54f3d8546 0x1b747454f3f8682 0xc4c79f4e8b880e)) (q (w 0x16940064f4186de 0x2d444d4f438b42 0x157c6a183289e8b 0xd227a3c4ad002a) (w 0x157c6a14f498446 0x342d689ca9e97 0x3d1c2ae8eeb1a0e 0x3d3e46187089e9b))))))) (q (q (q (q (q (q (w 0x27244b683591e45 0x1a2c19d4f5192b2 0x272c2d58b1d1d3e 0x186219dc5651c1e) (w 0x3d1c20c833b1dc6 0x3b1c3038e768677 0x3d3420389c9084a 0x101c5b984ad0676)) (q (w 0x37a27a9c33b1e9a 0x1c7474f800d0d16 0x27dc7a385ab0b5a 0x37a64e58f530ad2) (w 0x275a507c37d141d 0x3d3476e4f4782e6 0x25ca19dc33b1bd2 0x258449c898b171a))) (q (q (w 0x9347888e849bd3 0x184c19e89ef044e 0x10942b28e0f0a4e 0x3b7619d84ad0c22) (w 0x97c740834b12d1 0x3c9c0e2819f0552 0x3b746a182371e32 0x157c00a84070842)) (q (w 0xcf400986130c0a 0x15942b78e0f0a4e 0xcec2568611084a 0xca20e2c33b0db6) (w 0x3bac474496996ce 0x1574203870d1e86 0x18d411383289d03 0x25a276ec55d13a2)))) (q (q (q (w 0x2e4a4b4c55f002a 0x71420388c91dba 0x3a0470789690832 0x3a2a464c33b0dba) (w 0x109430b860b1d4e 0x12b474084211192 0x2ab20e2c1c50676 0x1b8c0ba48c98e5e)) (q (w 0x185c5b389699d0a 0x27dc2b4856f084a 0x157c2568015038a 0x71619d86db0676) (w 0x25c474d8a0b1719 0x26e44a389c11306 0x2e4e30884248677 0x383c31b856116cd))) (q (q (w 0x3cb2740ce0f044e 0x2d9c08e88490446 0x5420383291d02 0x3b82111c56f1c1e) (w 0x7747724e8b843e 0x2f7c2b08d429dbb 0x1afc26c4ee19c1e 0x7d235fc6890e32)) (q (w 0x46c006868b1e4a 0x158c2b7840717be 0x383c20c861f054e 0x113411184010d7e) (w 0x540e289cb095a 0x3b9633f89d08d7f 0xb8a796c4071ea1 0x3b9479681c11e4a))))) (q (q (q (q (w 0x88c20c861f0d7e 0x15bc7078527080e 0x3b8476542239396 0x88c30c84190652) (w 0x15bc2568015080e 0x9341718e848447 0x149c4f78bdf049e 0x184c19e85651c1e)) (q (w 0x88c3088c39095a 0xfac18f8baa8d7f 0x1ce41548e1907de 0x63c0788e069757) (w 0x11408d808d1756 0x1a747688f269757 0x47c02f805d1d3e 0x101c2b186bf1756))) (q (q (w 0x149c2b88521002a 0x30e42b2856f1c1e 0xcf400886110c26 0xcf611181c5095a) (w 0x542038e8111d1 0x16cc75f46bf8ade 0x158c5d5c11f00be 0x1afc19480110802)) (q (w 0xcf42b78571080e 0x7041704329838a 0x88c36d8328867b 0xca62798ac08447) (w 0x3c1235fc1d51275 0x3be478e4c3986f2 0x3a060f580e89c0f 0x2ce37486e30165)))) (q (q (q (w 0x1ba64bf836312b1 0x101c4e48ec71ced 0x36cc2b5805117be 0x12b41118393038a) (w 0x23a446185b29cef 0x47c02f81570bae 0x117474884071cee 0xe4c2b18011084a)) (q (w 0x108c0e28db30ad6 0x3b32461c4ad0446 0x47c0ab85d70e4a 0x158c2b588c31cee) (w 0xe4c0e284071b66 0x44212845d1d22 0x117611184ad0846 0x15ac0288bdf11d1))) (q (q (w 0xe4c0e284071b66 0x2eaa461c223095a 0x101c6d985630ad6 0x108c0088393038a) (w 0x88c256845d1726 0x117622e86db1186 0x230e3598e8b0681 0x26d44a18b1512b1)) (q (w 0x230c38448e99d8e 0xdf4748844d002a 0x11742b1811b13ee 0xe4c2568423038a) (w 0xa6c0fa48c38446 0x186c2c484d9001a 0xdf45ef811b1186 0x27dc748844d002a)))))) (q (q (q (q (q (w 0x108c0e2845d0ac6 0x561118393095a 0x5d40f58b590d81 0x26c411b8ec71916) (w 0x7d62118013080e 0x7d44f7824f1e9d 0x5408f805d13ee 0x11742b180110aea)) (q (w 0xe4c2568423038a 0x16cc56f41f58446 0x5408f805f03ea 0x158c2ba8011080e) (w 0x12b421181c508ba 0x23a200ac2230726 0x101c38e861502ea 0x93c4fe4175884a))) (q (q (w 0x5d456f89d113de 0x11744fb8407002a 0x5611184ad0846 0x5422e884f13ed) (w 0x109430b856912d2 0x117400a8223095a 0x158a00ac0150db6 0x520bac00d0236)) (q (w 0x5600a86dd1dc6 0xe5a0e2c3131135 0x1d343e041f584b2 0xd1c13f82328447) (w 0x13c6e042378686 0x1176243800c889b 0x383a3e0c2591c1d 0x159c6f7484f96ce)))) (q (q (q (w 0x23a67448bbe9187 0x16a4b4c68319b5 0x128c2c749d193ba 0x158c70788c3028a) (w 0x277608e8b670686 0x122c31982850d35 0x2c566a4822f034e 0x101431884d50b65)) (q (w 0x1a243664b59891a 0x2eae28181ec9727 0x38d25dfcbc11589 0x53406b4cdb86e2) (w 0xd6415a8334829b 0x5360aa814c9b83 0x158a625c7671895 0x178c2fa4def8272))) (q (q (w 0x273e2a089ce9c6b 0x62a73bca5d1591 0x2a9a744c1570266 0x3a4639e8e8b8312) (w 0x35d642f8a5d1ae9 0x170a74fc4bd19d5 0x19542f44ebf82ee 0x9346c24ecb8826)) (q (w 0xb401585f89b0b 0x45411380509dc3 0xde4772c3430682 0xeac2e583ee9e4b) (w 0xd1a793c6830546 0x8e40954f2d8ac2 0x27dc28d85bd0b76 0x3d0e25b85f48257))))) (q (q (q (q (w 0xf3a031c00900c5 0xa42033c06700d2 0x386477240698586 0x13a40b985be9e9b) (w 0xeb474e45bf93ae 0x39344244f4f8756 0x46c4274e4d967a 0xacc3d14f519d3a)) (q (w 0x3d5676f8aa29ea7 0x97a2dfc82b0b7d 0xddc15382270382 0x37ee6fd80509eaf) (w 0x37ee6fd84850c6d 0x5d27accc7f00a1 0x3d6e2468d0b12d2 0x37964ee8de50011))) (q (q (w 0x224a7aec4851a91 0x6241f94f5f891a 0x89412f4f618636 0x4c71f4f638376) (w 0x3d961bb8eda9c7f 0x24ba7abc65d1ead 0x10bc2244f67862a 0x200a032c06b00ca)) (q (w 0x112642f87d50a2e 0x2a8a28bc7e105e1 0x24457e4f699496 0x14423f84d89ed7) (w 0x1ad415182a91d3a 0xa8c34185ca8d6b 0x3db612789f48b97 0xd0a7b7c2b50ec1)))) (q (q (q (w 0x11244354f7184fe 0x3d3e7a783429ee7 0x2ce260dc1691835 0x37ea2f6c5ed147a) (w 0x3d727bac1c30346 0x3be47564f5d8cb6 0x3bbc1a14f779342 0x39b473382e29ef3)) (q (w 0x4ec09e82de9ccf 0x393e0ee8e4e827b 0x383a7bdcedb00a1 0x13fc2334f7d9126) (w 0x3e061cc8d4e9eff 0x1a6a7c1cedb13ed 0xa6c1e0863709a2 0x16a14dc661008e))) (q (q (w 0x6940f24f85823a 0x385c38441a584fa 0x89c6b44f878ae6 0x13fc26586309f13) (w 0x27ac2f444cb9b6a 0x15d432f4f8b9446 0x3e2e2ec8f8a9f1b 0x14244f586d71839)) (q (w 0x1f545e68a2315a2 0x2f36184885f1482 0x1f46675881f0fa1 0x27aa40fc14b02f9) (w 0x27bc4224f8f812e 0x3e4e1138f891f23 0x19e43508c5f13ad 0x5ee0bd8c2698bf)))))))))) (q (q (q (q (q (q (w 0x19e45cf82650d51 0x119a132ca09110e 0x16b438c454f8a9e 0x12c7074f958766) (w 0xf0412787fe9f2f 0x3e664fb804b0cfe 0x1626ffcdff0df1 0xfc27cdc3b5167a)) (q (w 0x5e468e4f9d8636 0x25ec0068af89f3f 0x1a241dc871895f3 0x218a1dcc05f00c2) (w 0xbbc3b04fa18a1e 0x218c2fc42ef8bf2 0x213e2af884e9f47 0x27dc332837d0ffd))) (q (q (w 0x243403289069f4b 0x25fc52e8a6080cb 0x1d12486c96d1392 0x29d432b876903b2) (w 0x14342878d6b18de 0x1e8c456842f081e 0x1fbc3e4898f10c2 0xaec4a183350c2a)) (q (w 0x3b641078b8d0736 0x176448788f11196 0x27244bf8353136a 0x21ac3f086b912da) (w 0x24364e589bd121a 0xcd43e488ad0df5 0x2f5c319820f0576 0xd4c38c85710732)))) (q (q (q (w 0x19fc4b689c912fe 0xcd431d8c488f93 0xd4c52e87ed1ad6 0x1d2401d82408fdb) (w 0x23ec28781d913b6 0x2b2c62e8a750a6a 0x250c30a898f085e 0x205441f886b171a)) (q (w 0xe6c15d87ed0fc2 0x19fc48687c90b22 0x23c446589cb137a 0x27244b689b5121e) (w 0x6e201dc9ad12fe 0x1b043d78391058a 0x8f410a87511c1e 0xcd4286850f041e))) (q (q (w 0xe6c15d8b8d0f46 0x25fc1a988f11196 0x6a43f1896d1392 0xe4633d89da8483) (w 0x2a4c2048a750a6a 0x232c30a898f085e 0x176412046c1921e 0x31d445087eb136a)) (q (w 0xd4c57188a710c2 0xec4e4896d12fe 0xcdc0a88fa08483 0x19ec15d86c10f46) (w 0x10bc549840914ea 0x243c4658615131e 0x27244b683530bb2 0x250c1cc886d1082))))) (q (q (q (q (w 0x1f263f1896d171a 0x263c0ea86151285 0x1c643388a910bee 0x1b045c689428fdb) (w 0x9043e487ed0b22 0x1f8c420886d0fd6 0x2bcc57188a71142 0x26d42ec89cb0076)) (q (w 0x25b44e4897f06a6 0x22842818af48077 0x176401d899d0df6 0x27244bf8353136a) (w 0x298201dc56512da 0xaec120c7a3114e 0x21ac73b89bc8f93 0x243638c87ed0cfe))) (q (q (w 0x1f264ce85030f91 0x26d42ec897f0076 0x342a01dc9c912da 0x166c4314af597ae) (w 0x21043d185350a1e 0x2b8c20488a713b6 0x176448788cb1e46 0x26d421789bd1392)) (q (w 0x39e42cd86c098bb 0x143428788a710c6 0x21ac6e48ac914ea 0x263c2178e77107e) (w 0x176448788cb0c2a 0x12cc4b682bb136a 0x15c457a89bd0c8a 0x272c1d983b11d3a)))) (q (q (q (w 0x1b064d689c90076 0x96c7388eb300b5 0x11fc366866d094a 0x2c7426c86b508ba) (w 0x272c3938af50d12 0x11fe74e861f09e2 0x109c2fc8e7710d5 0x7547aa895908fe)) (q (w 0x25b44da85d91286 0x15c457a89bd0c8a 0x272c1d983b11d3a 0x1b0223fc9c90076) (w 0x243223fc47f0aca 0x1a2c44f46b58bb2 0x210463646c19396 0x276c3a2835b0a6a))) (q (q (w 0x29d433d81d918ba 0x243c47888cb1526 0x2e0c287850d137a 0x26d42ec89c9085e) (w 0xd6e4d6898f0576 0x1e8c49783050a59 0x2b8c20388a7139e 0x26f44e485d91e46)) (q (w 0x24ba486c9b503aa 0xfac6bd82f91b22 0x17e44ac890d0696 0x18544a181d51eaa) (w 0x39dc3f0886b06b6 0x176436089bd0c8a 0x2c7415d82a30b22 0x2724393847f0d6a)))))) (q (q (q (w 0x25b44e5803b136a 0x26d423f86b50b46 0x272c01d87271392 0x26f431d8be886b7) (w 0x1e8c4538ac91b92 0x3a7415d86891392 0x11fe4b683b30762 0x309c583814b0edd)) (q (w 0x2e0c5b484350b7a 0x1e8c42b88f1135a 0x26742818803107e 0x2c7413082bb0b46) (w 0x140c23f86b50b22 0xefc393835b133a 0x17644e589c90076 0x3e6201dc96d136a))) (q (w 0x28dc6d8435b8cb2 0x243c47888cb1916 0x200c435883f0fc2 0x2674281896d0576) (w 0x3a6423fc9b50bb2 0xd6c4fb8d2f12b2 0x272c38e83990ade 0xd83)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,129758010237125),(11,145140366901257),(15,106663500726409),(16,7969952814327376576658),(17,12080996517),(18,14228693186),(19,145140367032329),(23,9334926305739763105938),(24,106663500767378),(25,106663836401810),(26,109414427410578),(29,76171477306277816681849018),(30,12396644407632502292552),(31,13423018121),(33,11275534473),(34,13423149193),(35,131954281685163),(36,15089778950057228369924),(40,13691617436),(42,2292167329273624546442098755289092),(43,106663500832914),(44,106664373272722),(45,113812473921682),(49,927837192025522216),(50,180335343632401),(51,1441187619047669777),(52,2089263994495238192061177829392388),(54,14966513810),(55,1153060609002537121),(56,1035941175671111782),(57,1067476271016558792),(63,1751949734949642263),(67,126033542186047456325828627),(68,106663500767381),(70,1269911),(73,16711622709),(74,324044966071572089839918787096436322206920767369691140),(80,10182836931263069331474),(81,10182981046451145187346),(89,616566683710492424974672396448),(90,954848893111279762),(91,954862087519248530),(100,10201784466),(101,10604445847),(102,10604437650),(104,1715924790651035673),(105,103373488123058029636821012),(116,977384485380456601),(128,7637866384454172639403),(133,7969822188495894118536),(136,589330793994154389098380648603),(149,263428730817460302796058860571213407214841358524219396),(150,479133691420857509088199139048465979457540),(152,15827576648814569930772),(158,101167217778845),(166,10330604554030355259400),(169,307040262091647816818927730694),(172,534854479060395820786889425032),(175,1144019871287533726),(177,122608164495519),(186,67103463590368790980288686),(189,479174399413653635703151202386009968017412),(190,10625756950164884652056),(197,864779649745649816),(198,1008894837821505688),(199,1008911880453079196),(200,4543794602070552273357612181078166),(201,1008911880453062808),(203,195720317820963),(206,1342104577746755623),(207,1144037462735388731),(210,15436439719),(216,11363487112521276825641),(220,10773132750418941878306),(225,94569275629730),(226,9187347842952517140628),(227,98967590576290),(229,15680214383551335211049),(233,13208350698567593484329),(241,126455515512999),(242,126455515504802),(245,139101912670389),(246,3800398614490148839449),(250,9298023808193998921884),(253,1711496514147663997),(254,338961285152716275955120182048623160598680),(257,6653085965131176729224162281332806),(273,11031450212346624000004),(282,1053946229137195179),(283,8633923006041897058458),(288,4612127416275209510962),(289,2194800032385321308686015562851482927395126465505192361988),(292,1703885825068828578298268649308164),(306,1914091971288031279),(307,6491123774564741343056225133461536),(309,1607845547023810601),(310,11806208974138999431207),(311,118478825850720236066701318),(312,18481970014608444131287848475356139829193877758882906747486212),(313,9445872512798752776298),(326,973055027054585144357029019652),(328,255037108223340089959562477572),(331,11215908654132681343016),(332,76775275858543159280541754),(333,42208120910083054572565086587309072540),(342,864788446912544936),(343,1080961229026328744),(344,1121502422638174372),(375,124834799207891881519792151),(390,89464679944441726964629529),(404,72846562295390820097409222),(407,15121510078609214046209153087049875460),(413,76775423657688928559104113),(414,828761848849703060),(426,7971749568271073798052581579292676),(427,11363460092572981239833),(429,1148557009375551707),(438,12483518615),(444,112162871140533),(456,274855031287355650559623430148),(457,14228742341),(466,14462598669197799194630),(468,7859218298442515480729),(476,77380661380303428932599994),(480,1139541563380416668),(482,1544791303614152742),(492,68010268680583499793031353),(493,139651869827258),(494,869294245764432020),(506,188022797148227),(509,9445854489604351598745),(510,72846340934460285912662152),(517,3791242392715865111832347824879312316426928132),(519,1603350193397932105),(522,11953868503918762827842),(527,112163609419970),(528,139653010940079),(529,116561924366530),(530,116561924391109),(532,188021387845654),(534,869298094323507353),(539,4169428084752600703049),(543,126457260597442),(544,126457663258823),(545,126457663250626),(548,126034132639500296744484900),(549,99136086663492746806173704),(550,138553499222189),(556,9150512908747482054802),(558,986399931912011934),(575,614088990132453211450743701560),(591,8560212598639050645640),(592,981897982089142466),(594,130305752391836),(607,126457663250629),(608,188021991923734),(613,8855500134100294574284),(615,13423386818),(622,1067454278904684692),(624,15532464787827211018276),(627,9187383865151929393302),(628,12396716465226540220488),(629,12396716473473078771788),(638,1008921229322191048),(639,1080987069898670284),(640,1139547610761666747),(643,20771479618803674140389415926234136580),(644,186922681409555),(651,1873531533605093414),(655,462798143642073377909074563627525817286660),(662,1396161518982594598),(679,5030592242923957305944472466686088),(706,138553499271380),(708,1144046262788374758),(727,139653010940122),(729,76775645045663053291045066),(735,4371425195095786384574237888934135576293146630),(741,633898146565729629324275212449),(750,195717969240100),(751,1715902247910817814),(754,1878060973702135858),(758,3615868118959888179236),(765,139102919368898),(790,586854611093760847591421329563),(808,208915598811213),(809,13577366650333440778285),(815,139104127639708),(819,138554573168874),(820,1071985916682657962),(842,195720250826797),(843,1603407919570575428),(850,13577312604388932247600),(858,5192928282917156368682003437953127),(863,954855486892179495),(864,626472622171585117959497441466),(865,633898146491870578942523408544),(876,237501088940082),(884,1116998272784769085),(899,9335137999111706812569),(902,123709756580034),(907,4169446102448839548969),(930,14351864145614343290884),(931,3984938119419493122068),(932,14499438098204019703812),(933,1541621601013594069809542570573828),(934,14647012050793696116740),(935,14794586003383372529668),(936,14942159955973048942596),(937,14794631044877875544068),(938,15089787958356128956422),(939,27985420396),(940,1531273906789720089),(941,441399498229973028),(942,3514709),(943,3547457),(944,227055728476210),(947,3252489),(948,14315015698961427202052),(949,14499483139698522718212),(950,14610163604140780027908),(952,14942204997467551956996),(953,1121528812863496361),(954,14351918195407746891782),(955,1582216129875072045039775274549252),(956,14610172612439680614406),(957,84628386424216047893815318),(958,126034132481866612198375459),(959,869297544769216676),(960,129660910084843282132140099),(961,127243058445614023782727747),(963,3219733),(964,3252501),(966,11474127033020337799176),(968,3449113),(969,3514649),(970,3547417),(971,3186971),(972,15347943297296510533668),(974,233103042428978),(976,12765570287405265018909),(977,231453774987314),(978,235302065684530),(979,3514711),(981,3219749),(982,3252517),(984,3350821),(987,3449129),(988,3481897),(989,3547433),(990,3186987),(991,3219755),(992,120410818977957),(993,17614096474918247351157474233877225490),(995,3514715),(996,9150539892406994083899),(1000,11252919251815344201797),(1002,3416373),(1003,3449141),(1006,3547445),(1007,2924855),(1009,3449143),(1012,3547447),(1013,3383611),(1014,59488145739657902468814047950983192674),(1016,3383643),(1017,113262516822174),(1018,7527127368819182772372),(1019,927837191354384408),(1023,1148557009375559868),(1024,3416411),(1025,229254751731762),(1026,3219787),(1027,10441334570166161858626),(1029,3219781),(1030,3252549),(1032,1153060608600137921),(1035,3449161),(1036,3481929),(1037,31133455799765102011908146),(1038,3187019),(1039,10625756950164750401559),(1041,927840490963058740),(1042,900826588974825544),(1049,2892117),(1050,3449173),(1052,3136216739298148761625),(1054,188572754493472),(1056,3449175),(1058,139650997174418),(1060,136352462291090),(1061,9408924974858399916207),(1063,1004423127722606779),(1064,927847088032825408),(1068,3514721),(1069,954869784503271508),(1071,3416421),(1072,3449189),(1073,255039224581416696507137130500),(1076,3023207),(1078,3449191),(1079,4058747620860099182662),(1082,4605253625684767295239665535438140985753780228),(1083,3416427),(1085,3481963),(1087,107605171330657843182632964),(1091,3481969),(1092,484580037162635844347011856612615077806084),(1094,227055728476213),(1095,56830501066711308511976322674972819497),(1096,4169428067158132744233),(1097,130857655943341),(1098,1058466322244468931),(1099,11806479219254303875113),(1100,1387144423317872681),(1101,828761848514101396),(1102,108210298300759654317621286),(1103,1071985918897512661),(1105,2892119),(1106,11363757331797856657449),(1111,9298240007917838893258),(1112,37782916629923850497703956),(1114,563012079788138537),(1115,65289853400927223680278678),(1116,1071986469458288813),(1117,14056698240332883968026),(1119,92369177813049),(1120,65289853509026811628535944),(1121,15101288620),(1122,1603418372179566597),(1123,1121502422705283220),(1124,1139547610761879745),(1126,18776927656597554358921924727409786884),(1127,1612428320011780166),(1129,1540284404982235161),(1130,131957099831405),(1132,195720318378052),(1133,423385098243973145),(1134,75264524574546076341141640),(1135,109411956125732189210689610),(1137,896345364087651972124035006538),(1138,139653681225837),(1140,1062978717293699247),(1142,126458804101314),(1143,14966522007),(1145,1085498367852232860),(1146,76170812948735844625711162),(1147,1008928922883293336),(1149,188022797156377),(1151,3579091735398232530973),(1154,792319407653467451461401509913),(1157,486442641329258546),(1160,1008926177527169213),(1161,76775645018611214795644986),(1163,3800470677032324612118),(1186,93096586134132991183880316),(1197,9372081025208846811336),(1204,1085497268340482223),(1207,1607853793696292923),(1213,7600896323567142273179),(1216,77077323035183657678020761),(1240,15705358435),(1245,959372835851509917),(1247,138554573144173),(1255,959377234703327385),(1256,8080606259921722556562),(1257,3121509),(1258,22885146732),(1259,14462598659850004201478),(1260,1582191371073917402547305542893572),(1261,31132717844411217365565444),(1262,9298158932676165722259),(1263,1711436585125814325),(1264,1711436585461358645),(1265,1148524020402397338),(1266,2271830445472209030955562512285702),(1267,195724143591522),(1268,3383607),(1269,210470662604424519479910858758),(1270,1541626551262151142884897198227460),(1271,1062978719374139562),(1272,1612350796187099174),(1273,1067465274222354596),(1274,1071985916615409820),(1275,16980336812),(1276,2810197),(1277,18740564065546316900671508),(1278,1148557009241342140),(1279,11437445230550160130089),(1280,1396149973103820825),(1281,3481957),(1282,3984938122718229372978),(1283,186926976639058),(1284,3481959),(1285,2941239),(1286,495455339551440964),(1287,9334908288042316177562),(1288,13245014472893621649444),(1289,3121515),(1290,1630371791967707210),(1291,1630365194897940522),(1292,1071985917487964323),(1293,2711877),(1294,1342104578082299938),(1295,3615944689500274729001),(1296,76170185867533629189955737),(1297,195720318345252),(1298,1603335349118509092),(1299,138554371817629),(1300,3383655),(1301,31133455732196262046629908),(1302,72846562344929316084162736),(1303,196819762864207),(1304,1148557009039663285),(1305,1585329197751713869),(1306,188023401308239),(1307,13209409044480025837647),(1308,77077212291663872432586943),(1309,195719982514212),(1310,2924853),(1311,959370087072440473),(1312,3416405),(1313,4169428084751996698697),(1314,1121513417821560985),(1315,25692699203085725853958164),(1316,25692699185069677875593241),(1317,2924885),(1318,25692699261632521009700884),(1319,139101912703165),(1320,75264524646595421894131848),(1321,77380144655277889508679840),(1322,4058747620859293802546),(1323,76775349807664434604990535),(1324,1400655222199984169),(1325,22064851788041319558184985),(1326,3416445),(1327,169881123831858),(1328,208915598417979),(1329,1531270607113986073),(1330,77380144857966263972520112),(1331,22817710085),(1332,1139515171880214682),(1333,77380144655278989221634208),(1334,1603350194404778020),(1335,2629943),(1336,139104396091548),(1337,2924841),(1338,196819494158374),(1339,196819964190790),(1340,14056689230934203318292),(1341,77380587593332631719747760),(1342,23891599365),(1343,29621818896386251586568212),(1344,4611956265194912890916),(1345,25502392433),(1346,190222021910554),(1347,12987016787982039982112),(1348,77380144655278989020307616),(1349,959375035143200932),(1350,208915598811196),(1351,1711436585461358651),(1352,1612349146651181129),(1354,1603418372716699653),(1355,2941285),(1356,563009331411722281),(1357,851281496790900884),(1358,5),(1359,3383639),(1360,423385099720507412),(1361,1603340847884443689),(1362,1139516820946329748),(1363,77380144799411770624311449),(1364,68010047216050380687458440),(1365,77380661380308926490812592),(1366,1153060608667246785),(1367,139104395944129),(1368,2292152470062705267505270049783812),(1369,130307833209004),(1370,1153060609002741948),(1371,139104395894977),(1372,4683302148164747874172463977097869418901323780),(1373,196268530483268),(1374,486445390309769289),(1375,23958888556),(1376,71939388288306286689861830),(1377,563009333962121289),(1378,208915598417973),(1379,209462670016532),(1380,25502392427),(1381,1540287703718445129),(1382,117570471166459236979884036),(1383,13134644792563941941321),(1384,1531270608053510169),(1385,186922681409561),(1386,977398229745705124),(1387,98966449619093),(1388,11806353092075854364703),(1389,188021991850009),(1390,29621708139352918277373974),(1391,1117024664688427076),(1392,441404446032224281),(1394,195720251088973),(1395,1612345298024710185),(1396,11437274092114851282966),(1397,11437274092115052609561),(1398,959370086870974617),(1399,13209012797538650832934),(1400,13577312604388260913200),(1401,1035896640953155644),(1402,1085496717511090332),(1403,486442641329111076),(1404,4746633558828223189341617905713308),(1405,113261375971486),(1406,22817710100),(1407,131405465313438),(1408,193520556793936),(1409,1585329197751689289),(1410,22817710148),(1411,188022797254681),(1412,13577312605488510672937),(1413,423385099720368153),(1414,1585320401457127449),(1415,436900846404902937),(1416,89464679908407982143356936),(1417,1139541013624791229),(1418,5152326321881675633140641572356259),(1419,51682751193113),(1420,25502916733),(1421,56631157760073),(1422,1148554259388391598),(1423,2810167),(1424,11584848046354197815322),(1425,196819964190755),(1426,242661940067096226279310377001),(1427,4169446102448839475241),(1428,4612194984565418999881),(1429,1612349146651181097),(1430,197368042111044),(1431,940939010721994268070910845010),(1432,1032507282617020698194937790500),(1433,74961259993876903796998308),(1434,959370086870974611),(1435,2892073),(1436,1387144423384981540),(1437,1612350796187099206),(1438,1071985916682657955),(1439,24093106289),(1440,3121505),(1441,563003286043983904),(1442,15975132595802635272200),(1443,1616854396015837264),(1444,4611956265194912890921),(1445,8560293671679284551816),(1446,1711472324556046461),(1447,208915598368821),(1448,13135225833341125967940),(1449,37783101322572609528234026),(1450,70730351788226115544768659),(1451,208915598811243),(1452,628946084214071732561113546947),(1453,4058747620860099182665),(1454,51509674117993261889267648626373476356),(1455,140754468831293),(1456,1603343596931948585),(1457,196819964190793),(1458,12101573072443377524806),(1459,104466155413658),(1460,1891580569482674205),(1461,562985691710398486),(1462,187473981096004),(1463,24764194924),(1464,563012083211141200),(1465,9298276037814302441540),(1466,68727060734025),(1467,208919893876844),(1468,13577312604387119996969),(1469,1896107259256913990),(1470,1603343596327903268),(1471,195724143591527),(1472,11363464597822077575204),(1473,441404446032314418),(1474,3984978655114875707442),(1475,128656686538949),(1476,3984960623671989674025),(1477,77380661380308926557708457),(1478,1396172513696243753),(1479,1153058407294771353),(1480,7822248249101095469202),(1481,77380661380311125581226160),(1482,923343489412317364),(1483,16980385964),(1484,16980287660),(1485,131957302050973),(1486,4612194985665668546608),(1487,196819964190758),(1488,72846562326919315621159088),(1489,13209409048328652005398),(1490,119860995194963),(1491,563012083210747952),(1492,557140121141952939102823506070),(1493,3800412125289030950937),(1494,1058450378654703779),(1495,6288121436927327965197215597895702),(1496,1612350796187099209),(1497,16711843924),(1498,1736788),(1499,60755311598650549368701076),(1500,8781713157803979694253),(1501,1396149973305196582),(1502,139653010899039),(1503,188574633304117),(1504,3121495),(1505,23019364412),(1506,77379480572492335677833375),(1507,9445818464106941358256),(1508,633898146602654643770208157857),(1509,1711436585461702716),(1510,8458032230904208303257728384630790),(1511,188022797328454),(1512,1067481766225600674),(1513,1058450378654703789),(1514,1153060608599883932),(1515,132507057873052),(1516,9445602264933326889115),(1517,65289410679062857581273236),(1518,170428463489049),(1519,1062978718233223341),(1520,1062978718233108643),(1521,9445818463007429746864),(1522,9445818460807802511536),(1523,77378373745326615895974041),(1525,9335137974922652352688),(1526,1540287703718445123),(1527,65289410679062857581273238),(1528,96717644530288698228908057),(1529,188022797328406),(1530,8633891473697612832933),(1531,3579078224600491491401),(1532,170980971003954),(1533,12212041833064035303428),(1534,186922681647181),(1535,1878054926186668085),(1536,17114284090),(1537,1153060608600088769),(1538,193520556818449),(1539,8052849504285466541877236003528728),(1540,104580791318307591749853266),(1541,15121652085187000624538223610226065412),(1542,139103993340097),(1543,1032507282617020698194937790505),(1544,14647124667723489001476),(1545,102266125508775),(1546,1603340845535633449),(1547,1657386792662081613),(1548,72845197051658138817970329),(1549,9445737374571684036767),(1550,93090424349583742737989661),(1551,11363577187812761837597),(1552,231453775011890),(1553,231454110556210),(1554,96717644530287048760139807),(1555,188022797279254),(1556,1071986469458256035),(1557,1603340846676647972),(1558,886454532439454422123831173156),(1559,16644915299),(1560,1333096279584350225),(1561,208915598417965),(1562,3136216739298148761620),(1563,31060344489174630292875169702933444581400336449540),(1564,616558220159672806966648078482),(1565,255041340459950029028301619241),(1566,197368914526258),(1567,10441199443482421362692),(1568,188022796804115),(1569,209463475421216),(1570,1117005968963780754),(1571,1603350193733214249),(1572,130857723322411),(1573,119997989021192406117449752),(1574,130857723322443),(1575,10920724722354997215240),(1576,186922681409565),(1577,2892123),(1578,1157564208428966090),(1579,188022797279302),(1580,12483723315),(1581,17047535715),(1583,65139311481449363752120155634839715846),(1584,9777116656828877504516),(1585,17047691366),(1586,69519913132917314731442339),(1587,96718234970215894479085593),(1588,37782916796570231655276576),(1589,1711436585461260333),(1592,1860047126156525638),(1593,13134590733973505613865),(1594,195721459228708),(1595,77379554490087314904653984),(1596,1878059875398467634),(1597,170980635459634),(1598,22951903239),(1599,103366442524829),(1600,1603343596932210761),(1601,202317723713553),(1602,1008928924963709084),(1603,231454378967090),(1604,1139547610694770881),(1605,74962034928277979913420868),(1606,37782916638932699019886618),(1607,1715923141182242890),(1608,2810137),(1609,1342130966160039973),(1610,77379554359468630784540825),(1611,8781713157804248031390),(1612,1558297154224300058),(1613,113261375897751),(1614,70125667436420724566597785),(1615,1396146674166259734),(1616,229253677752355),(1617,231452701007907),(1618,1459212463790161989),(1619,1153060608666984621),(1620,15532644931812305838116),(1621,7890624882221308542129837755727878),(1622,96718677547953526690521113),(1623,1121499673456353444),(1624,13171484235866900537385),(1625,208915598417949),(1626,8744810636617775857818),(1627,76776087785532469500395688),(1628,209463542431794),(1629,103366643761309),(1630,1540284404176830489),(1631,231453775061042),(1632,1724175665335251888982071854546948),(1633,14124447072712326717601454937149063172),(1634,76169411041232688092774554),(1635,139650863153215),(1636,18740564065546316900646932),(1637,37782916796570231655276569),(1638,187473242865696),(1639,554662426678488025538321612936),(1640,441397848157077529),(1641,245135098992517561557031370756),(1642,89464679908407982143356964),(1643,1751954682080706564),(1644,1878069769795158066),(1645,1067459227311104173),(1646,3969995480534465426223052429172059877222170628),(1647,102770500966292360578662429),(1648,186922681638989),(1649,1080995314088116392),(1650,869299194237984938),(1651,188022797254687),(1652,1950089428332757014),(1653,12175256455500821782597),(1654,11474437796240113967145),(1655,463922444169166901),(1656,463922444169191474),(1657,9187564034978299257016),(1658,119989023854011543407607812),(1659,170428664815647),(1660,1148547110146531482),(1661,1144045709878091934),(1662,186923084324884),(1663,1139513522209980564),(1664,188022797279257),(1665,7140200496266706863811612769714208),(1666,3121473),(1667,1062978719642771663),(1668,188022193176598),(1669,1085497268340744399),(1670,9445881505703953752254),(1671,188022998654998),(1672,628941247625155876230091489362),(1673,3984960626420970070057),(1674,1540281106044280857),(1675,188022998655046),(1676,1540287703919845449),(1677,25692699261632521009700889),(1678,1261038684137005076),(1679,1585320401457127453),(1680,9187325324954648723604),(1681,188186834760201105790816354310),(1682,9187325324954648723613),(1683,102266259726501),(1684,64382716206256697879199880),(1685,981888085410529426),(1686,123156108132504),(1687,1153060609002479789),(1688,1396151622773940262),(1689,8043739782374401204373),(1690,77380587588830130597200053),(1691,23891640325),(1692,139104395993275),(1693,981873240057274514),(1694,15906349228),(1695,4706073690776835459157389982630040),(1696,136901614280841),(1697,112162938249370),(1698,1148547663123669167),(1699,918837140670292132),(1700,1062978718233223331),(1701,954870333856481429),(1702,1630365194897940554),(1703,1139515171880214698),(1704,3800470683630199971890),(1705,77380144857966264442167465),(1706,8781713157805858996423),(1707,70126184012814281074090120),(1708,7969822190145497145480),(1709,3615931167705135464473),(1710,197368914526267),(1711,2924887),(1712,34156213174252132622835785),(1713,1896075923175522374),(1714,68727060840516),(1715,14462751801482010001480),(1716,986391685037899923),(1717,1711436585125814331),(1718,11363757335096391540756),(1719,569508035153014832596297990280),(1720,117269973957713831009583108),(1721,103366442524709),(1722,1878102211830980715),(1723,215509111078921),(1724,9445818464106940571729),(1725,959372836119945369),(1726,188572821504050),(1727,1396146674367512598),(1728,75263602201309745218134152),(1729,1071986469458370723),(1730,11476992165),(1731,13171245517045613633572),(1732,3984802997685233033257),(1733,9187564043775398912153),(1734,1616823055907340310),(1735,1616823056108666902),(1736,15348114446727740964889),(1737,1711436585125765173),(1738,815244452293714068),(1739,959366237774971033),(1740,27985092676),(1741,1387177409069359140),(1742,1396148323836280854),(1743,1540284404378230854),(1744,959351393294139539),(1745,70125113957525223174865049),(1746,8560262138234951237701),(1747,25692699185069677875634201),(1748,70125667485961969869537416),(1749,574473699432992604957456220296),(1750,17115798354630369074304859490714959876),(1751,4169446102448839639090),(1753,9298167941526634266821),(1754,131956429430987),(1755,76171182081805395611517137),(1756,68727060881476),(1757,195720318345284),(1758,11806479210458210852889),(1759,102265051635863),(1760,11585118262331840045098),(1761,8191340768108593004690),(1762,12148048029),(1763,837768498012176421),(1764,563009333626552370),(1765,563009333626576946),(1766,563012082405646386),(1767,128656686538946),(1768,9335124487213648552092),(1769,59380540809289),(1770,495455339551563849),(1771,14228709573),(1772,9187564039926839845057),(1773,70126220762172394527023240),(1774,13356212885382383886434),(1775,864788446912536744),(1776,5192893617573557357036902855041192),(1777,75263602169766953224446100),(1778,5111716931693953180404876351537299),(1779,77380144655277889710039200),(1780,93700237423233158507462728),(1781,77380144848943669944123561),(1782,74961665934849711573115017),(1783,122060489179293),(1784,10810089283462109380612),(1785,96718677764131257546375213),(1786,10773362438398252736549),(1787,31060478028222085669409967475018362046593422721030),(1788,32704912984675152311653259500169781213416151629828),(1789,71335294313368899676373162),(1790,1153060608600137909),(1791,14020390286112150356027),(1792,8707921659766498492578),(1793,15101239468),(1794,954871434978828435),(1795,76775276002675944039186584),(1796,1067456477927940244),(1797,9445872488607349317780),(1798,103915929772194),(1799,14698586284),(1800,563010433741979690),(1801,139102516650171),(1802,145655974592827369775372087065332959723524),(1803,139101912670395),(1804,112163139592379),(1805,65893504672012992762839186),(1806,1058459173606678686),(1807,31132865413871204544430121),(1808,1153060609002741941),(1809,1121499673456353443),(1810,1085497818096607445),(1811,1139547610694721729),(1812,3568273055513280451850332952877958728884731908),(1813,1153060608667197621),(1814,1139539911093215405),(1815,112163139592373),(1816,77380439852725414145786025),(1817,846777897163399321),(1818,1612349146650951747),(1819,56826302738952798155849876),(1820,1080961229026295973),(1821,3121433),(1822,193140408490553001469529890822),(1823,8707921669112951423148),(1824,9408924972110560370878),(1825,1541591888941272553707278082113540),(1826,633898146676441610717519790248),(1827,139651802579102),(1828,9445818463005819003055),(1829,96718677547956825762471968),(1830,614090199279737355898476519570),(1831,58337459986447837324140680),(1832,1148557009375371445),(1833,70125519893996081396629640),(1834,14314961658515886014504),(1835,6936804533563641110676),(1836,7527140877968797434009),(1837,72846303896839356083912840),(1838,72846082666532455566549145),(1839,508965587268436018),(1840,72846562340426815028764842),(1841,130857655967946),(1842,421967250374600801396880577554948905107460),(1843,4442372646602786243497146228965522),(1844,116560715472954),(1845,626469599635503999223128817820),(1846,64080005230591513344573586),(1847,186934024110148),(1848,8486285993711320203427),(1849,1080990367828803655),(1850,76776087785532468694941754),(1851,27985420395),(1852,15533275531429326856260),(1853,131955623329875),(1854,1612349146919657510),(1855,534854176828936405283429826696),(1856,9335029894578506596505),(1857,102265185853589),(1858,1144037463138140328),(1859,628949711139100025436874686632),(1860,105563922063512),(1861,77380144799411770624581785),(1862,1148531167496462499),(1863,1135019818925662394),(1864,8892344075503443386521),(1865,76775054641739362137866324),(1866,1116998271979683897),(1867,76776087785534671073902660),(1868,136352327213109),(1869,1612350796187099177),(1870,136353267695774),(1871,12175278980096028401733),(1872,846776247090618516),(1873,304928894237698004548296326711805285138568),(1874,1711504210326356093),(1875,628946084214071732561382170798),(1876,932350688801276062),(1877,1144046262451937389),(1878,441399498229973042),(1879,918840439003709588),(1880,4612172441275964235802),(1882,628946084324752197003370913966),(1883,815246651786821780),(1884,918837140468826260),(1885,105015843971218),(1886,1135043461647253572),(1887,1585320400517603357),(1888,1711504210728558651),(1889,5152326321881675633140641840980141),(1890,9150269676427137237045),(1891,196279470293060),(1892,1053962722549948575),(1893,1603350193397997645),(1894,1135043461647220804),(1895,131407344656581),(1896,75264524673640661775818925),(1897,136352328220729),(1898,918840439205175444),(1899,1062978718233239725),(1901,846777897163530409),(1902,788225053955530915),(1903,1607853793696243765),(1904,196819494387719),(1905,2031847),(1906,8670956115124821655739),(1907,1148547663123570861),(1908,71031550027285117208395922),(1909,129758144315567),(1910,229254751731771),(1911,633893007081312119729128022171),(1912,103371644034197779305365586),(1913,441404446032314427),(1914,9445881516151193452734),(1915,9408902456310238666908),(1916,17047388243),(1917,114857103313210187050737723),(1918,76775423657699924615053480),(1919,918840439003750564),(1920,13577366650333441122352),(1921,1711473424000778365),(1922,75263454537274165730443410),(1923,628931575037899221849038708795),(1924,53881774571556),(1925,1035933474257100859),(1926,93095774477390448622878779),(1927,959372836052836505),(1928,1121524412467937428),(1929,76775645018617813073723452),(1930,1058450378587398298),(1931,231454446280772),(1932,1121524412468011156),(1933,76775644739347901361831989),(1934,76775275948628348853485650),(1935,842268249215500451),(1936,986400481130938523),(1937,9298276034515497943100),(1938,8670956115124821647541),(1939,5192893616666457123424463413010607),(1940,71938096822548198619160739),(1941,71938207566063035659657379),(1942,986399931442356394),(1943,9445818463006825767088),(1944,855787295844196525),(1945,1540287703718469705),(1946,12618437721114981081152),(1947,2535543862396525921737683857981481),(1948,954862088324022309),(1949,918840439607877802),(1950,77380144655278989490118816),(1951,77378373754336014912389295),(1952,77380439803184168775884975),(1953,13208364209366475874383),(1954,524942193923181557990433161362),(1955,970574310128848625043851313158),(1956,855786745148760218),(1957,1004423127118627003),(1958,8670956115125022998715),(1959,9150512908198666002586),(1960,74961481449391276695183534),(1961,231453774987317),(1962,4612172463815952605225),(1963,8892389092256921264297),(1964,918837690426106028),(1965,72846488553452171605598395),(1966,8892389109850718036131),(1967,1071985918628880557),(1968,77379554359467530467483801),(1969,71335294173751263377039523),(1970,842274297536159913),(1971,1116994424561541144),(1972,1535786853473886249),(1973,22818234453),(1974,1071985916615434396),(1975,1860040527677186101),(1976,846779546028302490),(1977,108504708255088173711245348),(1978,584378731015118026148848926885),(1979,1144030860161876018),(1980,633893007081312119729866277033),(1981,7527118359970660556956),(1982,1071985918629028042),(1983,4868332967303595988703677077029000),(1984,1139513522210029631),(1985,9335038892981869781161),(1986,8080606256072827879579),(1987,1153060608667246779),(1988,8670956106328527184019),(1989,7220805245081456353340006162628614),(1990,139104127639771),(1991,210470662604424519480112185350),(1992,76775497467198063867347090),(1993,628944875251286549098589954210),(1994,9445881514500852031647),(1995,14698586269),(1997,77077802709064273244840082),(1998,77378373754329416634466457),(1999,10330613566179090046996),(2001,59485042142223985770757476052189184004),(2002,1148557009375420603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467373,get4 s2467373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc21a8ae50255 0x2e0c42b885d1062 0x4ae4de87a30ec2 0x1fb2360c6c10075) (w 0x15bc4ce85031aba 0xd6c095476f8e3a 0x16442d189ad0576 0x232c34f86c10ede)) (q (w 0x25b44da85d9121e 0xec2b7899d0a06 0xee01d8aaf1396 0xb4c03b814b10c5) (w 0x3a645b58d31079a 0x243c46589590dd2 0x6a46a3407792fe 0x2d7403b8c7505f2))) (q (q (w 0x21843eb87e30ebe 0x372445388ad0a1a 0x23c4465856d1592 0x1de32285d9121e) (w 0x26d2095c48b1ef9 0x12cc1cc89c900ee 0x272c1da83b71d3a 0x3e7c49746c1937a)) (q (w 0xb7404880af05f2 0x1e4463a81a905c6 0x26b41bb88a710c2 0x1dbe2b28e0f1592) (w 0x1b043f6c2b312b2 0x25fc4e4812b137a 0x272c1da83b71d3a 0x122c6f78af48d83)))) (q (q (q (w 0x26f43228dc8921b 0x10341808df69527 0x3b2c63a86971286 0x218441a875f0c2a) (w 0x374c45388ad131e 0x176448788f11592 0xafc34bc645136a 0x140c48689bd1526)) (q (w 0x3a7434486c1133a 0x17641cc83b5076e 0x272c01d89c9136a 0x21b444e46c192fe) (w 0x143c4318e990fc6 0xe8c4ac88a70a1a 0x1dc3b78ac91b92 0x26d42ec890f1196))) (q (q (w 0x229a03bc64512fe 0x10d433d876f9ac6 0x26d42ec80771592 0x1fb44de89c90076) (w 0x26f44bf89c90076 0xe841d189d880ef 0xafc73c8697081a 0x28dc6e488a7057a)) (q (w 0x1dc4ce85031592 0x191473b883f10d6 0x1ae43598e4d137a 0x25fc36089dd0d6a) (w 0x176448788f11196 0x272c01d89c9136a 0x1c9c1d786b480ef 0xec4da89cb00ee))))) (q (q (q (q (w 0xed442740779392 0x2f5c08a8cf88d2f 0x6ac4a146b392d2 0x218430a829118ea) (w 0x229c4c780810296 0x309c29785bd1b92 0x26742818ac91636 0x26b42ec890f1196)) (q (w 0x213c42a883f0c8a 0xed435989bd1cee 0x16442d18b1d04c2 0x26d44e589c900ee) (w 0x199465340778076 0x157c5b3414b93ee 0x1da359c3b513ee 0xee4e5803b1f4a))) (q (q (w 0x25ea03bc4a30ac5 0x15a35ac1570266 0x1c6235cc3b713ba 0x26d2360c68b0762) (w 0xa941f447ed971a 0x22760638da0909f 0x3bb24b4c4851cc5 0xc3c76a4a939cf6)) (q (w 0x56c0b280f695c7 0x27d4127839496bb 0x2fa624588ae872b 0x237a62ec48b1125) (w 0x17434c48df8bc2 0x101402d469980be 0x2f52636c4d509a2 0x31be4fb85751ba2)))) (q (q (q (w 0x3b9c62e80091cd9 0x8042a74ca78382 0x15c17182dd014a 0x17c27f8d55112a) (w 0x70400a8c29194e 0x15cc2ba87030e0a 0x8066fe89cb13ee 0x1f0a2a7c7211021)) (q (w 0xf2c1e682630292 0xf2e3858dfc8293 0x4de12c813700a1 0x44243811f0ac5) (w 0x17c754448780be 0x1c841878d348f87 0x4ce099818e994f 0x84c3e8c7d1052d))) (q (q (w 0x13442484213896a 0x5dc042814889a3 0xe6c1e68b211b82 0x22843f5897f1d32) (w 0x25641ac88ad0ebe 0x105427186ac9a63 0x1c3e7880f052e 0xefc281850f0e9a)) (q (w 0x9943d183f91a62 0x23c44658553135a 0x1864222861b03ce 0x22a444386210bb2) (w 0x25640d781b7056a 0x1bdc453886114da 0x26d401d89c30c96 0x19e45d34d319392)))))) (q (q (q (q (q (w 0x30844ce4d5d851e 0x256415a8d310aca 0x192c37b88a70bb2 0x27244da803b1386) (w 0xfe404282229a63 0xcd43d181991926 0x232c15d839b066e 0xd4c6ae808591e2)) (q (w 0x25b431085d912fe 0x26d44e1886114da 0x38bc16e43f99392 0x34c41fc830f12d2) (w 0x21843f58a6d0352 0x1bdc76688a71142 0x192c4b6861b136a 0xfe601d89c31392))) (q (q (w 0xd4c6b5839b1175 0xecc74e48bb8576 0x2a7c6fc4d318762 0x1f4c2068a0913d2) (w 0x358e59c8f090fb2 0x15a430c82010c35 0x1fc19942018ade 0x27a43f5876915d2)) (q (w 0x2c142f488310c9a 0xd341cd82bb1d8e 0x1fc4f58d6280ff 0x140c1a68c35013e) (w 0xaec1cd89591d32 0x83c42480750402 0x31bc62a83c1091a 0x243c47888cb0aa6)))) (q (q (q (w 0x17644b6803b1386 0x25fc2b7899d136a 0x198461482390aea 0x3e2a03fc3f913ee) (w 0x1fbc19b42019d8e 0x30c04b8cc898ab 0xfe42a7807e98df 0xae4646407f9396)) (q (w 0x1c0dc839f01fe 0x209c3d880490eaa 0x126c1fb84b519d6 0x85453686a711be) (w 0xa4c430888710f6 0x22a47918b531aba 0x35ac1a98ba7114e 0x243c47888cb1392))) (q (q (w 0x18f44da86730bb2 0xe6c23f40ff937a 0x3fc2b7839f9d32 0x186c0f3807f12fe) (w 0x154c01d89c312da 0x1ec40dc43f992b2 0x33ac10a8a23104e 0x285c353885d096e)) (q (w 0x22143b08daf11be 0x3084281841310f2 0x8e416282bb15be 0x15bc4fb83f9133a) (w 0x18f44da86730bb2 0x1fc4bf80ff137a 0x270c4b6861b03ce 0x3e3a1fcc5530076))))) (q (q (q (q (w 0x1d5628d84b7813e 0x237c50b823f0425 0x22a4430887b14da 0x3af45ab849b114e) (w 0x18f435486a71392 0x220c4e189bd0ce6 0x25b40f385531cee 0x84e4e483bf137a)) (q (w 0xb3c57e4b53936a 0x11fc42e88311446 0x140c653876112b2 0x1c644ce83990576) (w 0xfe45a987210ade 0x272c03f89bd0c7a 0xec30d896d1386 0x17a203fc9b50bb2))) (q (q (w 0x21843f58a6d010a 0xd4c45388a11aba 0x270c4e4864b1ad6 0x26d42ec803b12da) (w 0x2b4a042c62112fe 0x2c8c0a443f99482 0x2c8419a8c6f013e 0x30d43f787fd10d6)) (q (w 0x308428185e50736 0x154c2b7899d1d32 0x193c31086710bb2 0x270c4b6834d056a) (w 0x2144ac89b50076 0x272c1e5897f00fe 0x9c20a4c08500fe 0x104c74c8c1f146e)))) (q (q (q (w 0x1f743f4886b10ba 0x1d8448588850f4e 0x30843d286d91006 0x27dc4ce82390a06) (w 0x232c4ac82b50ade 0x25b44e1890f11e2 0x176401d861b03ce 0x3a740a3897f136a)) (q (w 0x1fc4e586930d22 0x272c1e58149010a 0x2562042c08500fe 0x21407f856f073e) (w 0x25b430d81e712fe 0x5262a9803b1386 0x288c41387b11be9 0x21ac5018ceb0bee))) (q (q (w 0x200c3ce88df086a 0x140c43c84131b5e 0xb1415d8c2115be 0x27dc4ce82390292) (w 0x19c44da85d90ade 0x3fc4de863d00fe 0x25b430d81e712fe 0xec04285531386)) (q (w 0x17d42878290810b 0x243c4658dc904ca 0x21b445489b50bb2 0x6bc32586f7114e) (w 0x21845368147056a 0x192c37b89b5114e 0x3bfa07fc03b1386 0x218453681a90ada))))))) (q (q (q (q (q (q (w 0x270c32586f7114e 0x1a20a4c9b50076 0x308413285f50582 0x3fc4ac8149133a) (w 0x1bdc45388a910da 0x176430d890f1196 0x51c0428671136a 0x272c34886931d3a)) (q (w 0x2724325896d00fe 0x272c2a7803b1386 0x8fc3e84069810a 0x104c51186a911be) (w 0x220443c843504ca 0x36bc3ce890b10ba 0xaec28187610f46 0x79c2a9856f133a))) (q (q (w 0x19c44da85d90c36 0x25b404283bf00fe 0x270c03489bd0c7a 0x21403482130076) (w 0x1a64da803b0c36 0x1fe05e830505e9 0xdb42b14085925e 0x52617e895881ff)) (q (w 0x275a109c6991f29 0x10d40ed89db012a 0x10342fa85f71646 0x1b644858a090826) (w 0xaec2ec85030f3a 0x8fe36d8068812b 0x21aa1b6c4cd01fd 0xca1cfca911aea)))) (q (q (q (w 0x6a453f43cb8342 0x104416f82dd0122 0x35640b283ec88ff 0x153e0c4854901ee) (w 0x175c6ac81650d85 0xc7c0c4854901ee 0x1cdc3088613008a 0x3ce452d89228bcb)) (q (w 0x1afe49d86bf129e 0x21aa361c2bb19a1 0x150c0ac47b19662 0x3dda0acc0af0632) (w 0x10442ec89710576 0x1b6c4d086111326 0x2f467447d180d2 0x24c44398a5b860a))) (q (q (w 0x56446782bb03aa 0x15942178e85128e 0x1144c989710fa2 0x1a436d86110c26) (w 0x1f4603486db1372 0x268432582bb1b95 0x1b6c53fc5d9138e 0x2e32590c0690fa2)) (q (w 0x2504549897d0fc2 0x2e9e36d897096a7 0x2b3a590c0691642 0x1b6c4e6496f92de) (w 0x2c865908069159f 0x307e58488691655 0x26844c9896f1305 0x20fa4b7c9c70c96))))) (q (q (q (q (w 0x39cc4968adb1526 0x3a5a549c96b1cf6 0x31be4d089930822 0x3236129825505c5) (w 0x329e4d084111325 0xfb2664c0cb011d 0x2d64422413d827a 0x110a668c25b037e)) (q (w 0x2d6431b84670916 0xb744f9824f0996 0x383c05586eb19a2 0x273c29480430ada) (w 0x1a430e853f0aca 0x1bac4f94cd18fa2 0x5420e866f04b6 0x1f4430e806919a2))) (q (q (w 0x33a633989c099a3 0xfac1f9815b0319 0x38bc37182dd04a6 0x15b47078e870626) (w 0x547cb8565139e 0x1f4430e8cd10cce 0x3dfa668cb2100d2 0x33426b1c03500b6)) (q (w 0x1102668c0690db6 0x383a6d0c895090e 0xe5219ec0ab067a 0x27cc7748be11d6a) (w 0x388c2b68e0f1c5e 0x368419e8845037a 0x185c18b87d11f2e 0x149c26e433d80d2)))) (q (q (q (w 0x133c00a841b0cde 0xc5c30b87d1067a 0x33a41cf433d80d2 0x27044e689c71326) (w 0x2c843e8833d1362 0x1a466883170c2e 0x24c219ec0690db6 0x3d521cfc9a11072)) (q (w 0x274515441b8c96 0x12c433744cf836a 0x8840238d6e93e7 0x3c1c4b840238046) (w 0x2572023c9c7139a 0x242a515c947116a 0x26844c98ef90822 0x25c25f0c5d90c96))) (q (q (w 0x166c29a4a2b9456 0x143c33b89db10c6 0x1e8c5488aef0a1a 0x10bc453884110da) (w 0x25744c989af1b26 0x271c32588d1122a 0x2c842b28c590bb2 0x1f4619e87d112e2)) (q (w 0x2732668cb631325 0x3a123e8c23f0fa2 0x1f4430b85650db6 0x26e4034833d1642) (w 0x34bc4fb423f847e 0x2d4a3e8c72b067b 0x317a590c96b0bb2 0x2cac033876b0986)))))) (q (q (q (q (q (w 0x1ff44628ee1119e 0xd4442f8a0910b2 0x1f843f287e70fc6 0x2e3444883010736) (w 0x19e2ec864f0c9a 0x9943fe8e2916f1 0xd443f287e3110e 0x3c4c5c68301069e)) (q (w 0xd4614a88d111f2 0x18744c1894700ce 0x2c84033c971135e 0x1f446fe8c890e5a) (w 0x34d2261c069047e 0x1f44397861d8626 0x22442b480669123 0x8fc3e884c3138e))) (q (q (w 0x1f444e3406780d2 0x268452189ae8987 0x8fa462c9931df2 0x26e2261c0690986) (w 0x23144dc406780ce 0x15a426180670c2e 0x287a033c23f00d2 0x25744c989471df2)) (q (w 0x19e0338e848987 0x287e4dc88c5138d 0x1a403386170c26 0x1c22033c23f0ad2) (w 0x15cc4fb81eb04b6 0x1a436d80669487 0x44268856280cf 0x253c6e9894c80d3)))) (q (q (q (w 0x104475644d192aa 0x8fc2b780669643 0x20c45148cd0847f 0x2444dc89a115fa) (w 0x3fc33886b501de 0x25a457a8eeb0ac6 0x3964026865b0946 0xc4c22680450a9a)) (q (w 0x317e1c18c7e8cb7 0x38fc27b844308d1 0x317c5eb858f15ea 0x36cc32d854b0086) (w 0x8fc22683130de6 0xbf4524465b9d0a 0x24d44a48dc7123a 0x3164749819f1cd2))) (q (q (w 0x247263fc6f30a96 0x39a44a48dc71492 0xc7c62c8e93033e 0x34d625486d099a3) (w 0xfca6b7cbd70b1e 0x35bc6d0c145027e 0x8fc32d82ab063a 0x47c00781c48cb7)) (q (w 0x9ec34e805f1d06 0x12a42b186c70da2 0x317c2c784b10946 0x3bf20e2c23f0cb6) (w 0x8fc32d81c518fe 0x196e2588d34838b 0x31fe32d8da10b1d 0x8fc0e28d358556))))) (q (q (q (q (w 0xc4c18e8cd0838b 0x32e20e2c1c505f2 0x3be453085d90576 0x26e4668c9cd1306) (w 0x17645904da192e2 0x36826d8c9931643 0x176426741c5838a 0x71439c8da0899f)) (q (w 0x1b5c50382de838b 0x22c09a80b49b43 0x17a43388d789b83 0x280c2088b631036) (w 0x35e628185d90f3a 0x4da416c82d09d1 0x370416f82e11d1e 0x2bce2088af2826f))) (q (q (w 0x27340e28a7f12e1 0x31ec5c641c59372 0x152c4944dc78576 0x1d7c6de4dd19316) (w 0xd3c6304def915a 0x6a4512434f804e 0x71636d81c4944b 0x318617d82ff123d)) (q (w 0x140c61ecc3d1af1 0x1b0a6fbc5d91242 0x3be44c98931085e 0x1b3c2e983f08d87) (w 0x6840f282850506 0x174e155820b041a 0x37e636d85d90d85 0x1bcc71fc5490a8a)))) (q (q (q (w 0x26e411f81c50e6e 0x96c5e44e4d8db6 0x68470681c707e6 0x2f26155820b041a) (w 0x140c68dc30b1a35 0x217c51282089c1b 0x20fc49a8a258392 0x2f456d81ed122e)) (q (w 0x247401f842f0bb2 0x1bcc2a289610a92 0x75448b4e598e6e 0x259c2e98935017a) (w 0x17642178e5912be 0x258c48e8e6912c2 0x152401f8e4d12ce 0x1cdc11f86f30a8a))) (q (q (w 0x1afc4c24e4d838a 0x39662ec8d5a8d7f 0x15246fc4e638a06 0x38fe71f81c49ce7) (w 0x1b44367865d0d39 0x17c02e81fd1cf3 0x175c09f88c30316 0x1b0c0fec73709f6)) (q (w 0x1b0e2ec823f0db6 0x39ee23683ff0e19 0x13ec55380eb11ba 0x35e46f440eb8e6e) (w 0x200c3f0886b01d6 0x1b0c18c832118b2 0x2ecc39b823f0a06 0x1b6c0fe46c38bb2)))))))) (q (q (q (q (q (q (q (w 0x393471f86c29d07 0x1b6c4dc46c3838a 0x2522361c6c31c7f 0x20fc18b8a4114c6) (w 0x10bc0f68adb126a 0x15147414a638822 0x8fc48e8a6312c2 0x2582531c95f12ce)) (q (w 0x252462c89351e6e 0x152418c832101d6 0x39a44af85d914c6 0xbe411f86c312ce) (w 0x1b0e0e28e4d1766 0x24fc4948e0d1315 0xd544a6495f92aa 0x28dc6bc83a51272))) (q (q (w 0x3b2c53e806518fa 0x204c41f886b1cc6 0x200c6fb885d0fa6 0xd562ec85030ec2) (w 0x24d448e8d1b12c1 0x257c1aa8e691292 0xc4c18e831f18b2 0xbe45d986c31bb2)) (q (w 0x71411f87371c9a 0x37fc32589c686ab 0x140c62c87a3114e 0x100c26684428d87) (w 0x158c2e8839308ca 0x1c8c361823f026e 0x2ecc1aa823f0de6 0x1b0a09bc1c50a8a)))) (q (q (q (w 0x1b6c65b46c38db6 0x2ecc1aa86c3062e 0x4de2ec81370bb2 0x1b0e15d830315d5) (w 0x1be448ec8a70fc6 0x25e4494864b06a6 0x4de1aa81371366 0xc8418c86db008d)) (q (w 0xd5411f80478de6 0x24d609b81c50a8a 0x17462e88e7b08dd 0x24d43918cb70082) (w 0x7142a28355047e 0x17443794935826e 0x225c49f83210082 0x35ac456875f0a8a))) (q (q (w 0x24d44d989790c96 0xd540e2823f026e 0x37e42a48046826f 0x4dc1aa81c5047e) (w 0x11c391896e808f 0x11e09b8355038a 0x11c4d98b751315 0x2e9c5d98355026e)) (q (w 0x1f744528940808f 0x3be44ae86d91456 0xc4c18e8c590db6 0x8fc2a286f305f2) (w 0x714023873b06aa 0x1b6c5f041378bb2 0xc4c18f8c591526 0x8fc09b8e730de6))))) (q (q (q (q (w 0x714023873b06aa 0x15241fd40478bb2 0x11c71f41378e76 0x3ac0fe4047974e) (w 0x3ae39b85450de6 0x71628185d91879 0x1b0a023c047159d 0xc2461a41fd94de)) (q (w 0xd561a682b5013a 0xfee63083031235 0x1bca2e8c3210de5 0x1742391c5490632) (w 0x152c6f145d18a92 0x27417f89fa912f 0xb4c7b787d2914b 0xbe41cf895c926b))) (q (q (w 0x1a741428205073f 0x1b245f1834b04b2 0x27dc53882a70e12 0x1f44395819f0aea) (w 0x316436d823f12e2 0x13f24a0c0470fa2 0x67a4a4c6d117c6 0x9544a4495f971e)) (q (w 0x15d44fb8a710e12 0x257c4b8496f8ae6 0x1b6c11f894112de 0x15a402387d10e56) (w 0x118c1064941808e 0x67c368839f0de6 0x95412c834b12e2 0x1f4462c856912de)))) (q (q (q (w 0x1cac32c870913ee 0x1584047801e873f 0x3840738637034e 0x152c0f186f308d6) (w 0x9642fd839f171e 0x2f8c22186c90d06 0x27bc2b4896f04aa 0x1cac38489f7049e)) (q (w 0x11c11f89410cb2 0x2744ae40e18db6 0x1d84418851b1262 0x39e62c89a10a06) (w 0x39a1cfc63d1ac1 0x2d4a073c9b10db6 0x26e44b889b10676 0x290c0f58caf1122))) (q (q (w 0x15cc07086db01ce 0x2e3c50f40e7808e 0x3a0437944639d0a 0x39c23183191486) (w 0x15cc07086db047e 0x39e0238569008e 0x24c44ae83551305 0x1b0a1aac9a112e2)) (q (w 0x260c77c82bb18f6 0x1cbc231c9711262 0x11c07386db1362 0x152c0208a568bf7) (w 0x242c4628daf080e 0x178477c833b0c7a 0x25c415d89b91382 0x26c44014941938e)))))) (q (q (q (q (q (w 0x38411f894092bf 0x11c073872d0e5e 0x18da073c6db0bf6 0x132c011846f0726) (w 0x1c14381829b1ec6 0x32242b9857513ee 0xc842a58041171e 0x3a141aa8a1f0047)) (q (w 0x8fc02380e71912 0xd3a14dc6db01c2 0x35c66f83cd18ce 0x29043c987fd17fa) (w 0x2f43f087e70fc6 0x25c466386c30606 0x260c0bc891511a2 0x26bc4d08c8901af))) (q (q (w 0x39c07089c71df2 0xd3e36d8931008e 0x29412681bf1f21 0x1c1438182df05ba) (w 0x11141a7831913ee 0x39c14d8dfd0db6 0x1b6c0708a1f008e 0x3c0a023c0470ad2)) (q (w 0x308c45340e19972 0xad44da89c9169e 0x25b4023899d12b2 0x11c4ce40e7808e) (w 0x243c47889ea8537 0x2e0460e80971916 0x3dbc3e9834d05a6 0x17844ac82b50a06)))) (q (q (q (w 0x256474c89b5137a 0xa6c023897f008e 0x19f40ed8e7c8537 0x11c14d896c869f) (w 0xa6c1ad89ca8537 0x3e2a073c04701ce 0x26d448788f10c7a 0x2174284829b9386)) (q (w 0x26d42f08f6f1062 0x3dbc4188c510a06 0x140c4da89bd0bc2 0xd56023899d12b2) (w 0x21b43c18a3708f9 0x11f2265c4331082 0x1e9c3c0852f0b32 0x17ee33b89d688fb))) (q (q (w 0x21c42fc85f504da 0x132c3fe8c2508fa 0x1dac40e87450866 0x80223ec34d0ed2) (w 0x6bc7c7847d0c9a 0x140c1698b81036e 0x17da100c34d056a 0x1dd4136c67904da)) (q (w 0x2ff4612864f0ed2 0x1d743fd8f8b146e 0x1f545018a09153e 0x8043ec87d30fb6) (w 0x147a100c34d0a06 0x11f60db85e704ca 0x288c327826d0a3d 0x28dc28e8c2508fa))))) (q (q (q (q (w 0x282454f875d0ff6 0x1f4c3ed87d51406 0x80404b82d30fb2 0x26d448788f11196) (w 0xd3415a899d0a06 0x80631085531386 0x75e33c81d70bed 0x166c136c1730b79)) (q (w 0x132e04f8c3488fb 0x3b4c26585d90401 0x25fc15a834d06aa 0x26d44ce89ad12b2) (w 0x368a073c0e7008e 0x32e45a742018636 0x270a265c2b506ab 0x140c26589c9155e))) (q (q (w 0x166c0628c268a3b 0x75c3a2451f907e 0x75e3b5876913ae 0x12823c0c25d1a79) (w 0x55c69d44a18802 0x1e4e24c8cea8f07 0x3a7a080c0610201 0x1c9c36047db8932)) (q (w 0xfee1df83fa8d83 0x2ba24a0c6931f35 0x17840e9496f8566 0x1fd602787f483a7) (w 0xee24fdc3ab1e81 0x16ac4864a2b8e3a 0x172e2e685ca921b 0x18b22e6c04f1c15)))) (q (q (q (w 0xeac79f462d8c5e 0x17962f281369487 0x230a43fcd3710fd 0x7c6b14a638096) (w 0x2b3e2818bf69527 0x3792574c5411d45 0x1cf45e44aeb823a 0x2dd636e8e7096a7)) (q (w 0x2222447cacb111d 0x301409648899a6e 0x2f265338cdc825b 0x9c25f0c309186d) (w 0x30c73242719a6e 0x2e5a5fbc2f3018a 0x1562398c7311a5e 0xe0c21645598a0a))) (q (q (w 0x229615988a4885b 0x39a574c04115d1 0x39e023896d058a 0x301633c81db0bed) (w 0x308e32781b71445 0x147c51b8c0513ad 0x140c478890f107e 0x309604f851a980b)) (q (w 0x30de5fe8c230ed6 0x14745ff886b180a 0x232c7b7885d1062 0x26b428189b5121e) (w 0x29ee27b8a7a8a3b 0x26744b6851d01cd 0x11c4da85d9008e 0x11c3e4896c81cf))))))) (q (q (q (q (q (q (w 0x11ba28ec0471392 0x25fa3e4c46d1bae 0x26d42ec80470a3a 0x14760738569008e) (w 0x263c7458ad3125d 0x1d84418873d038a 0x270a5ffc99d0a06 0x1d844508bff151a)) (q (w 0x140c4da89c906b2 0x1e72546c2b5133a 0x15a45464bff90f6 0x39c023896d00ce) (w 0x11c4da85d90a3a 0x14342198b8280cf 0x147630986c881cf 0x922546c5091f15))) (q (q (w 0xbec59c82d3035e 0x216e005885a8493 0x24006800b1049 0xe7e339839e904b) (w 0x16d40b3815d09cd 0x152c02086171696 0x24006885a980b 0x30f6583893090b7)) (q (w 0x33ca628cad31261 0x30f2630c31f0a96 0xad42818803107e 0x67c602899298cf) (w 0x319c401883f1e66 0x1b6c2c882c5056a 0x1b6c4b88bb30a06 0x1b220cfce3f00ce)))) (q (q (q (w 0x2f12039c6cf00e6 0xaac5f285b502d2 0x38fa5e2c739063a 0x14720cfc19f0bb2) (w 0x24c379451d8542 0xc745a9877298cf 0x184c0228d5896a7 0xad428183549917)) (q (w 0x15246308c8a86ab 0x322e09b8189063e 0x264a1aac3551341 0xd5266ecb83085e) (w 0x67c2d189cd0b46 0x2e344a3435580ce 0xc8e19186f299bf 0x25c40cf856906a9))) (q (q (w 0xd56033819f0b46 0x1bca62dc5a318b5 0xd52675c31d0c2e 0x67e033819f18b6) (w 0x164474c839b1b59 0xad4478890f1196 0x25b403389b512fe 0x27221aac19f133a)) (q (w 0x275a265c5030996 0x10d46138c37018a 0x2e0c3ae87a710ba 0x243c46587a50ec2) (w 0x98428189b511e2 0x2c742658aaf1386 0xd544e582b50b22 0x67c4b6899d00ce))))) (q (q (q (q (w 0x19e0cf89b50bb2 0x1b6c66887d112b9 0x5e43c280a086ab 0xb0468f85bd0e8a) (w 0x2bf463e83f50586 0x1e8c42c8a67160a 0x229c45588351082 0x3682265c50314c2)) (q (w 0x290452e88031632 0x2c1c58f86c28f0b 0x301406b89309633 0x271c4628503088a) (w 0x11c5d983550db6 0x35e36d89af00ce 0xcec1a8863b1d4d 0x10844e38983128e))) (q (q (w 0x19c02383550db6 0x2e9c36d89af01ae 0x1b6c4ae40d79c7e 0xd5615d8d5086a3) (w 0x30f2448cc891121 0x140c37d88a71082 0x1bec0488ac6918b 0x2314630804501de)) (q (w 0xaac02385910a06 0xfb41f8834b139a 0x11c0b4816702ba 0x1ce436d88910626) (w 0x4f4028415d9766 0x34fc46284af0696 0x10b457a8efc827b 0x1b1c154813d18c2)))) (q (q (q (w 0x16445e286f317ca 0x132426987390626 0x10841de85b509ae 0x2ecc0ae80470db6) (w 0x184415d8cdc827b 0x1b6c0238591027a 0x1b6c4e68bb30a06 0x29fc36d89711122)) (q (w 0x224436d89cd0db6 0x38fc1a886db12e2 0x38fc06b80670bb2 0x5e40bb80a081af) (w 0x1e2c6ae84e90b86 0x1d243a7882b13ae 0xb0c1608411081a 0x21645828bfd15fa))) (q (q (w 0x229c45588351842 0x132c53085990b36 0x23c448788cb06a6 0x25fc28189ad136a) (w 0x19c06b899d12da 0x57638e833c827b 0x19e451181ad0521 0x276c0eb8b9f0c9e)) (q (w 0x309c68f80c50186 0x280c504843517fa 0x2e0c3ae87a710b2 0xaec3d2879d01ce) (w 0x23c448788cb0a06 0x270c4bf89ad136a 0x25b409e89c902ba 0x35c0338959133a)))))) (q (q (q (q (q (w 0x285c108809482d3 0xb7a0d6c6730c7a 0x26f45038dfd0e0a 0x250c4978315035a) (w 0x1fa443d87ed0d86 0x1e9436c879d0eba 0x23c448788cb0576 0x166c281896d136a)) (q (w 0x270c4bf89ad02d2 0x267409e89c902ba 0x4f606b806712b2 0x834104827703c9) (w 0x26d42ec813c82d3 0x4f606b89cb01ae 0x6b64e48dcd1385 0x9de18786151a69))) (q (q (w 0x361463a89f51379 0x10b417082df0352 0x17dc33880850622 0x1c9c13b894303aa) (w 0x146c4c78091035a 0x21ac42e88310822 0x200c3b08ead0fc2 0x17644ce85031392)) (q (w 0x200c28f40858576 0x18ec11c8673012a 0x2ab44e189f7137a 0x2143908aaf1022) (w 0x23c448788cb0576 0x17644ce8503135a 0x19c4ac896d136a 0x35c4e5813d01ae)))) (q (q (q (w 0x11c2d1895c810b 0x11c2d189a081af 0x184c3f08cde827b 0x118c15d87231006) (w 0x168c28187371306 0x1be20d6c13d008e 0x192c15d82779972 0x271c4c189cd06a6)) (q (w 0x140c02385a3035a 0x35c2b485d9027a 0x4f602385a31372 0x13ec3798d411aad) (w 0x6b630887370a8a 0x4f402385a312e1 0xb0e2a48d58827b 0x264c19ec5d906a9))) (q (q (w 0x168c2c8850306ab 0x268402385a1035a 0x168c4dc80470b46 0x8ac42241ad808e) (w 0x3c4416e89f5014a 0x19c40d48895085a 0x29b44e08931084e 0x2c9c58388cf1656)) (q (w 0x20fc435885d080e 0x1d8448586f3128e 0x192c2a28ceb1006 0x271c1aa85d90576) (w 0xc4c39d8ef9139a 0x6b472389b91122 0x16942d085a30b22 0xacc6e44047808e))))) (q (q (q (q (w 0x3be44e688e5035b 0xb2616485ea8457 0x3be45628f53114d 0x108625b82d086ab) (w 0x26e44c185d906a9 0x118e3eb824886ab 0x257436d83551399 0x1cac0a543558db6)) (q (w 0x1de20a5c08506aa 0xa443a685f50cee 0x33dc3d1850d0a1e 0xd5643687e30566) (w 0x20d45a8875514d9 0x192c38088a710c2 0x3be44c189c706c6 0x26e44d088f9122a))) (q (q (w 0x250424686388993 0x5d2269c693045a 0x16b435c84d7891a 0x13a608d8f1500ba) (w 0x134e269811d19f1 0x27c228fc3b709d1 0x20c43148a29033a 0x23fc61287470fb6)) (q (w 0x2ac43df8805013e 0x19cc2ec850313ae 0x2a5c7c5474f89be 0x85c0ce80010bee) (w 0x1f1441384790c52 0x21bc3b880490866 0x137c3a7859b11fe 0x1aa43538293051e)))) (q (q (q (w 0x1b6c26489cc833b 0x245a23cc3510296 0x132601680290056 0x2f82314c28f0d51) (w 0x1e4641a87910fae 0x1dec06c81551c79 0x2745e685bd0f1e 0x2d1c5d847bf82f2)) (q (w 0x2a8a3edc67309ca 0x185c01148119962 0x231636d89c68047 0x152c6d249418296) (w 0x18f449885e90082 0x79c2ec89c10f22 0x218453e8617088a 0x132467485f5084e))) (q (q (w 0x281e43685d90a06 0x281c01187911261 0x140c264886114fa 0x1e4622281e70bb2) (w 0x23444e0863d0339 0x21e42ec85030992 0x22146748c83182e 0x1dec6488c26833b)) (q (w 0x1efa3bdc931017a 0xa3e18486a9051e 0x9c06c83f90f1d 0xc2404e876b0eca) (w 0xd8468143f982f2 0x305c147864f07f2 0xc242ec85030992 0x30da147c59902f2))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c1fcc85f1482 0x1dd43b1802701b2 0x166c147867913ae 0xc240bc877b0b32) (w 0x234448a8931013a 0x79c2ec85030992 0x215c442819d0046 0x154c22287910ffa)) (q (w 0x1b6c23c8085065a 0x8e5d989410296 0x2d8a013c42f16c9 0x28a461b8aef04de) (w 0x2054409885f1482 0x10dc01385990b36 0x132446889151326 0x8c013c5d90a06))) (q (q (w 0x8e5d989410db6 0x30dc0f7809d1aed 0x1edc3eb8c731792 0x140c2648861106a) (w 0x2b3206cc1b50bb2 0x5a0a5c8031942 0x7bc61389d70176 0x1ed441f886b185a)) (q (w 0x1dac3b487650296 0x21bc32784df0866 0x13244088c170d56 0x22140da85d90a06) (w 0x23fc183829501b2 0x14bc2f981e88177 0x21744338a9f0f76 0x1dac7a385c08297)))) (q (q (q (w 0x2a8c6398c230d42 0x2ec33c86770296 0x176428184c911fe 0xa5406c8857036a) (w 0x3e4c4fb40bb860e 0xf3c1a58399175a 0x1aac31d85b907a2 0x52e14a83071022)) (q (w 0x1d741e882c715f9 0x217443285b90ec2 0x17642818aa316f2 0x1daa137c295060e) (w 0x193432786a11d7e 0x52c33c89d704de 0x67405d85990b36 0x3643fe8857110a))) (q (q (w 0x24544a38307052a 0x1324196855311a2 0x9c22285d90a06 0x1b6c23c80850046) (w 0x1b6c4d789411766 0x1f22011c6db1372 0x9e30b80410a96 0x257401186db1305)) (q (w 0x88c10b40238db6 0x36608a83488177 0x4320a5c4331c69 0x2d9c119410d8f36) (w 0x20646258778833b 0x3a6c4348b088447 0x27044a38eab19d2 0x9be4c189cd138e))))) (q (q (q (q (w 0x38b2147c1c113ed 0xa3c0e1825b1d86 0xf3e37382dc8613 0xc261bd8dfd0612) (w 0x2d647758ea71b65 0x3d6223cc9f3091a 0x27742b18339090a 0x12141bc4339823a)) (q (w 0x341c2da85b302c6 0x21144f98dfb0672 0x21418b81c108f2 0x96476183408993) (w 0x13240e18d8504b6 0x341c2d944c9810a 0x211408e89f30ac6 0xde41bb848508f2))) (q (q (w 0x16d64b480508b67 0x17c02b869b0152 0x89c11683bb08f2 0xc646e083470686) (w 0x13242d982dd05c6 0xc2604280230612 0x197c7828ec31ee9 0x353c7118347022a)) (q (w 0x11e6117800f06f6 0x6f40df89f31ee9 0x214011830908f2 0x13263c08cae88f3) (w 0x78c14182850cd1 0x11e458a81a70992 0x2140118309045e 0x70c12c8d688613)))) (q (q (q (w 0x23bc2b144799b0a 0xde416c8485011e 0x3a3427442d9823a 0xc22264c4d30016) (w 0x13479243098db6 0x13a600683bb15ea 0x29742d9c6fb1399 0x2254213852f107e)) (q (w 0x58c1a58379095a 0x13a402f81750b22 0x8c18487d1010a 0x8b473044e9891a) (w 0x3be427445b98d06 0x8c18485b9108a 0x31c04744e9810a 0x23bc57545c1814a))) (q (q (w 0xce22f9c11d011e 0x17cc16d8d6902c6 0x58e08e805f0b82 0x241a187811a15) (w 0x16ca19cc11d0776 0x268457e8835114e 0x32bc04885b38696 0x17c2e081630be6)) (q (w 0x3d5c274811d0672 0xc242dc87d1062e 0x2a820b1c0850046 0x16cc16e46ab8a06) (w 0x4742e085f30122 0x16ce2dc833900be 0x1bac7c482ad1add 0x2a42d986e705b2)))))) (q (q (q (q (q (w 0x11e402f85c10be6 0x58c274811d0672 0xc243e880850b72 0x3d741bc40a98046) (w 0x1a04005811b068e 0x58e11785b91cc2 0xc240b186db0151 0x32ba054c0850046)) (q (w 0xa3e042837b051e 0x13c0258d851871 0x3a6a16cc237068e 0x26e44e089471452) (w 0x24457e89c71062 0x96c38486e71136 0xb6408a8f050386 0xdec054828f1342))) (q (q (w 0x1c22147c0850046 0x8dc65a824d079e 0x2a4147811d1ad2 0x8de042802306f6) (w 0x24c4283859b161d 0x27344e08b8f19d2 0x234447c8915138e 0x1d044dc898312b6)) (q (w 0xa3e4d08503135e 0xa3c137c26f1371 0x8de0548237051f 0x15d44fb81bf1e09) (w 0x214011837b001e 0x1b6c054828f046e 0xa3e47289cc846f 0x2bf404889e705c1)))) (q (q (q (w 0x1bdc4538861106a 0xb664d8828f139a 0x8dc3e880a9062e 0xc2636d89a10046) (w 0x251c498809b1111 0x31f4206807b122a 0x21045828bfd15fa 0x1bdc4538861106a)) (q (w 0xb6418c88e51b96 0x26e44e685031362 0x8c11b87d10152 0x8e5d986db0612) (w 0x146415f82bd19e9 0x1bda054c8350f46 0x20d445382379d56 0x36dc01342d995fa))) (q (q (w 0x9943bb4027980a 0x20dc209836b06d2 0x1d1c61a85990b36 0x27417f8b1715a6) (w 0x176432580271262 0x24544e38a1f0566 0x26e448988d111f2 0x140c042832d12ba)) (q (w 0x32244d789a1139a 0x2742013c6db0046 0x1bcc73f8b7508be 0x34b4723854b171e) (w 0xfcc1d683ab019a 0x9446b4825b07d6 0x23244fb825706ea 0x369c49843098e5e))))) (q (q (q (q (w 0xbe418e831f128e 0x257450f82b30612 0x268401180850a06 0x2184164895c8613) (w 0x372c16c86f7114e 0xc244df89a1139a 0x9e36d80271362 0x8c01388911399)) (q (w 0x280c53689c68593 0x6a41648afd106e 0xdbc16f80910562 0x9c4d08313010a) (w 0x275457e42c98046 0x26cc4db82d98c96 0x24444882c91342 0xc4c042836f05be))) (q (q (w 0x9e36d80270046 0xaac309831d18fd 0x24c2164caaf0e72 0xacc2618a4918c2) (w 0x25744a381b505fa 0x9c01182c90bb2 0x1b6c4dc89a10a06 0xce62ec847e8613)) (q (w 0xb240e1865d1f25 0xb261b782b102c6 0x264a1b4cbf51b09 0xd1c6e08c610672) (w 0x27ec15882c906d2 0xdbc16f80270e72 0xc240118313010a 0x8e4dc89a10a06)))) (q (q (q (w 0x8a013cd850681 0x29e437d40238db6 0xc267c68f868593 0xe5a1b4c4af0849) (w 0xe7c4e0439784ba 0x26e44d789c71326 0xc04499439f9362 0x373c2b1445f85f6)) (q (w 0x11ac25384fe88ff 0xd2c2f644e988da 0x264420888f48a0f 0x15d453845b3933e) (w 0x1d1e1598c3a8be7 0x1b44363827b0559 0x1dde7b8834684f7 0x3dca3bdc1e50415))) (q (q (w 0x233c17e81b50566 0x2cfc4674791928e 0x17c26b47bf938e 0x3c5402b44d780ba) (w 0x1f2626b811b13ba 0xb2615982fb0591 0x3b0c1138781068d 0x230c6a18c6f0fa3)) (q (w 0x8c2b4811b0ace 0x26e46ea89929023 0x22546368440902b 0x12342b38425115e) (w 0x1e045ef4425908a 0x18da432c48d1186 0x3b946a187810ac2 0x1f4431688ae8c6f))))))) (q (q (q (q (q (q (w 0x18dc67d83bb1d86 0x31bc2b388c3044e 0x18b601185691022 0x230c7c48bad0849) (w 0x18ec3388814884b 0x391c4d08ec317d2 0x386421283ad0756 0x8c2b485671186)) (q (w 0x3c6c4ae44258c5a 0x1094637462d9382 0xc22212c0230ad2 0xc7c2a746378e5a) (w 0x4ec1f9454f8e76 0xc7c0c482c28277 0x35c02389708587 0x1094023c19f027a))) (q (q (w 0x2eac03140d78046 0x209442d80710fee 0x236c498407190a2 0x1b3a09ec9a112ba) (w 0x24c4ae419f84f2 0x173c408c6f3084b 0x230c1538e7910a3 0x35c02f87370c26)) (q (w 0xe5c1a348698046 0xe5c1a0489184a2 0x230c1538be304a2 0x21a41dd8e470ad6) (w 0x35c39b86131a72 0xa9c73c48698046 0x173e02f88c30b9e 0x2e4444dc1c11185)))) (q (q (q (w 0x1bcc2e783bb13ba 0x174469c8869062e 0x8c06b87370c26 0x81c08a81f48b9f) (w 0xa0457f83490682 0x3cc20fac05d00c2 0x350c08a8051072e 0x184c0fa851d178e)) (q (w 0x239440a41f58542 0xfc69c81f490d3 0x8c39b86130ba2 0x230a464c0d70b9e) (w 0x57c28e820704b6 0x174401f88c919f6 0x17401187370c26 0x232606b85cf0542))) (q (q (w 0x232418b889b0419 0x174401f85cf0542 0x8c06b87370c26 0x34e439b81f48b9f) (w 0xd1c1a5813c83eb 0x81c12d8051022a 0x57c13f851d178e 0xa8401f81f519f6)) (q (w 0x16442d085a51c8e 0x1cdc30985d10b9e 0x1b3a0afc0d70046 0x1bcc10585c9050a) (w 0x391c150815f062e 0xfc2e785a10b4a 0x8c39b86130ba2 0x1f2434e415f81ae))))) (q (q (q (q (w 0x9541a041f580be 0x2042150c2ad0496 0x35c01187370a92 0x216c70688228a3b) (w 0x18e3fb8063104a 0x14760af851d1c0d 0x19b4513825b1e09 0x2f1c36483791e4a)) (q (w 0x230c05a87f48b93 0x1c45f18681144e 0x277415085c903ea 0x1474391815f1a72) (w 0x1c601180d70e6e 0xd1c6f082511185 0x2d672284f906f2 0x159c46183791f11))) (q (q (w 0x1a7426b816300ae 0xeec02f811b016a 0x8c39b851d00e2 0x391a038c15f01ae) (w 0x2f5a05ac5a10b4a 0x10fc19444d794c6 0x2f4425280130016 0xd8c22f87468653)) (q (w 0x264c4c1895d128e 0xcb42d989b91342 0x8c06b8d3902be 0xab47c48056887f) (w 0x3c943668f5b0776 0x58c2b384d706f2 0x46c5b388c2894b 0x30e40df8f448a3b)))) (q (q (q (w 0x230c2a486f116aa 0x56c2eb85670ad6 0x172639b805f0a3a 0x230c2e7c25b1871) (w 0xa8436685670ad6 0x12942e483bb13ba 0x3c12252cd390e6e 0x230c6c2822716aa)) (q (w 0xde408d83470ad6 0x129427c84f31c8e 0x57c21f80b500e2 0x230a252c02301ae) (w 0x22541bc80571f12 0x110434e81630ace 0x58e357801500be 0x15ac1bc80271871))) (q (q (w 0x58c1dd89dd0ace 0x2d4038843f094a 0x57c06b80231a72 0x1c608a8396804f) (w 0x8b431980d917ad 0x3661168668816b 0x45408e8d851e09 0x27020b1c3430682)) (q (w 0x11064d0899315e6 0x264c70383190671 0xd2c4dc89a11df2 0x57c2dc89cd0882) (w 0x8c69c8027087e 0x174c3b9402781ae 0xfa0afc737063a 0x1cdc3098b530ba2)))))) (q (q (q (q (q (w 0x16842d280628673 0x1b3c15488c2887f 0x159c7a6444189e6 0x17942d282c2894b) (w 0x13cc76888c289f3 0x16e635f89988ad7 0xca42e4c5671e75 0x2ea4031856b144e)) (q (w 0x13e421f89dd0192 0x9c19c8045094a 0x129606b80231a72 0x16e64a782b30b71) (w 0x7d4031868110d2 0x1142d984f9087e 0xcb425286710672 0x35c0118d39004e))) (q (q (w 0x2574217879083eb 0xa2221fc9b91326 0x26c421f44a5841e 0x322c2dc80b5087f) (w 0x7d4011833900ba 0x10fa05ac0d7004e 0xce42dc80b50d06 0x9c0fa805d1916)) (q (w 0x15aa05ac0d70046 0x16e421f868109ae 0xce402284f900c6 0x8c05a83ad0756) (w 0x112031c02701ae 0x2d609b854f0c26 0xd1c6c2861302bd 0xb7c05a803f1b82)))) (q (q (q (w 0x18c158836f0626 0x11c01180d7004e 0x16943e440278046 0x2d62ec8b6c80c7) (w 0x8c43285671dc9 0x3c540388d4881af 0x277406b8845175a 0x18c72385a10916)) (q (w 0x2b02031c0230ad2 0x1c6277843908ba 0x3be44e681ad12b9 0x15a403189bf1362) (w 0x15a401140638046 0x355c2ea8d5881af 0x185c02085d10642 0x35c73a815f8a8a))) (q (q (w 0x18419680270046 0x20e2031c06300ba 0x24c41fd83630566 0x26844c189cd12ba) (w 0x18e01180630ad2 0x2d741dd806102bd 0x35e2a280410642 0x257449883631149)) (q (w 0x15a44e689a11306 0x57e03183990046 0x57c06b85691ce9 0xcb4013802300c6) (w 0x1bcc39689cc80c7 0x57e2a28617062e 0x7d601185671e49 0x119445384071e2d))))) (q (q (q (q (w 0x1a9c21384db0dee 0x35d443588831676 0x26e44e389c119d2 0x1cb40af81f5137e) (w 0x151430b83170de6 0x57e0318023004e 0x230a0facec31185 0xce61dd811b0fa2)) (q (w 0x18e40e084850cdd 0x9e4141827f040a 0x9fe0fa8339050e 0x218c10580370299) (w 0x3c0415f81c90516 0x280417b84c10296 0x20fc4358883187a 0x35d405e878f0fc2))) (q (q (w 0x27044988ce90606 0x234448a89c71306 0x9fc4e689b91df2 0x1cb40af839901ae) (w 0x151430b83170de6 0x35e0318023004e 0xde20a6c5e10c4d 0x8c0b1815f8ace)) (q (w 0x173a0b1c0d700c6 0xde4337804b1f12 0x8c31b81f50ace 0x7d42b4826e83eb) (w 0x8c03180d702c6 0x3ac2b38f4a80c7 0x8c01380630c22 0x33ec0cf83ba81af)))) (q (q (q (w 0x13ec06b80eb0b4a 0x9c03186110e6e 0xcb473a40638046 0x15a4013854519d6) (w 0x35e01180630e76 0x36140c48dc1068d 0x27ec71c83f305be 0x35c158836f0626)) (q (w 0x1cec013854519d6 0x18c6ec802300c6 0x8c0238023004e 0x11e2668464804f) (w 0x18e39b86130ba1 0x9a06bc42f19dd 0x346c49840278db6 0x3ae4c9895d128e))) (q (q (w 0x64c0b541639342 0x1dc5aa40c98192 0x27042ed822a80ef 0x47403b419392ba) (w 0x89c32e863280ef 0x7d662889a0833f 0x8ae4e38b09128d 0x9be4ae8bdd1261)) (q (w 0xd2213fc6dd004d 0x36141a3419d833a 0xa1e02e819c8507 0x13fa19cc7810d95) (w 0xedc14343498952 0x158c09c8486850f 0x10fe79a89748757 0x2b9a22ec48d1b85)))))))) (q (q (q (q (q (q (w 0x75418280bd1b1a 0x2d1c5484485885e 0x12367868966890f 0x13065008a6f1209) (w 0x7b624286d703d9 0x135e1798a6f1c95 0x29d227cc3171ec9 0x96c545454f9412)) (q (w 0x7f46de456b8f02 0x24b44d5896b03fb 0x21046c888fa8b43 0x118a2d2c8a714ba) (w 0x22c445d88a70252 0x118e17d83531b26 0x277a2d9c0a70a51 0x6d43d845b994f2))) (q (q (w 0x173e2ec82b315ce 0x7a2e9c13f031d 0x4aa2eac009001a 0x2184536412b8d22) (w 0x32f44318d7e8c6f 0x1a061488669817a 0x277c15982fb14f1 0xd8c164468386c6)) (q (w 0x12fe25f84e88d7f 0x16e22e9c5d31ab1 0x3222dcc2b306c6 0x23a378c3b70236) (w 0x1ae406587478a46 0x25f235cc011023a 0xd1a2d0c9c50b42 0x1e3e75c8377049a)))) (q (q (q (w 0x36fa1e6c1770799 0x3fc248847f009a 0x12461af8752809b 0xa7427e83390689) (w 0x383c2b6855f043e 0x26f432289c88673 0x191627e86ca868b 0x250c4b688b512b1)) (q (w 0x7ec4a247919392 0x2bc23d8c7d514ba 0x22a43e58887052e 0x97a3e4c6f70eea) (w 0x7ce15283e903e6 0x11fa3e8c8bb12fd 0x1f6c4da47f78232 0x263c4de89ad1386))) (q (q (w 0x208a412c9bf1047 0x168c4de89c30c7a 0xd02411c6db0dbe 0x8a600582291d1a) (w 0xa9c106825b0d95 0x14d41c885f89073 0x1024420886d18e2 0x277c79188a71142)) (q (w 0x243c46589590dd2 0x10bc4de85e11392 0xe464bf89b5068a 0x1a2c39382a300e5) (w 0x1a2c1da833890b7 0x229a19cc5a30b56 0x94437e828916f6 0x25b41a987110c76))))) (q (q (q (q (w 0x17844bf80730d96 0x216c14e8339085e 0x26f44e489b50d16 0x16b401d8e9d131e) (w 0x208c2b786db0dbe 0x16ac2b684fd1c1e 0xa7432242898b46 0x191602280ee8673)) (q (w 0x1b2c12582551ad1 0x1dc0348563098e 0x7041064069823a 0x19ec43144c7854e) (w 0x1bf62178b6314ea 0x1f8c436850d19ee 0xb2445387a300fa 0x25643748ac50566))) (q (q (w 0x27242f0890f1196 0x275a03ec97f137a 0x19f433d8df50f56 0x31d45b18a7508fa) (w 0x22ac430886d10b2 0xb142178ac9114e 0x23c4707823900fa 0x26b44de898f121e)) (q (w 0x1b7c2b789c9136a 0x250a03ec6db12fe 0xb263f686c31ece 0xebc38c86891ea1) (w 0x1c4636d87270d82 0x1bf42cd80c50a69 0x21b43d1850d0a1e 0xacc75288a71082)))) (q (q (q (w 0x26b448788cb12b2 0x10bc4de89c90bc2 0x1f4388898f136a 0x1b6c36f856f104a) (w 0x12144a145358512 0x35ec12d892f1dfe 0x15b415483811292 0x25b429a82bb1c1e)) (q (w 0xec03e87270e22 0x17844c78289104a 0x1b6c4de86df136a 0xe8c431407d8ade) (w 0x143c33b85f91402 0x10a45d186d30dae 0xa2621780bd15b6 0x227a03ec56500f9))) (q (q (w 0x14d658e84298d26 0x1b2a37ec6db00fa 0x300a3d5c6350496 0x178c07348238e42) (w 0x2ac6938eb681cf 0x122c1d5805b0c6a 0x15a1d5cc2900c2 0x95412989ef166a)) (q (w 0x30a427e86cb0496 0x15c4707856d17ae 0x147c74e45e380be 0x216e095856f104b) (w 0x1f4432c6db09a6 0x21b42878fa290d3 0x19dc2cd88a71b92 0x2ca437b82bb0812)))))) (q (w 0x27243258d65090e 0x243c465842f0ade 0x26b4272886912da 0x26d42ec898f1386) (w 0x226e2b286df0db6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,129758010237125),(11,145140366901257),(15,106663500726409),(16,7969952814327376576658),(17,1121522766086627540),(18,14228693186),(19,136904634491092),(23,9334926305739763105938),(24,106663500767378),(25,106663836401810),(26,109414427410578),(29,1117025214377279707),(30,12396644407632502292552),(31,13423018121),(33,11275534473),(34,13423149193),(35,70125667467950870230540484),(36,15089778950057228369924),(38,70730351788226114873671831),(40,13691617436),(42,2292167329273624546442098755289092),(43,106663500832914),(44,106664373272722),(45,113812473921682),(49,1121528813467279513),(50,180335343632401),(51,1035948325047058485),(52,40047780601113116739883625595343839379),(54,14966513810),(55,1153060609002537121),(56,589327468857800593664715899038),(57,633898146676441619514552549552),(59,8634076146023695605907),(62,1148546562538512584),(63,1396143375027322905),(66,1035951074296103098),(67,126033542186047456325828627),(68,106663500767381),(70,1269911),(73,16711622709),(74,18279075697321127576202256456255324164),(80,10182836931263069331474),(81,10182981046451145187346),(84,127254089670633744251273220),(89,616566683710492424974672396448),(90,187473981136964),(91,954862087519248530),(93,1338782648789837784812605715562500),(100,4543809454630866704214562509619346),(101,10604445847),(102,10604437650),(104,1715924790651035673),(105,103373488123058029636821012),(107,463922444169191477),(108,1071985916682657967),(112,58035302341014279319863346),(115,56631157612594),(116,977384485380456601),(117,76774169053898738519154770),(127,999919527357005975),(128,932356736383549611),(133,7969822188495894118536),(134,14757800614821955338267),(136,589330793994154389098380648603),(149,1148547112294326479),(150,58487999441022645152368058965877112836),(152,15827576648814569930772),(153,1008911880453079195),(155,1121523865665151129),(157,77378373745326615895974037),(158,9371900851531702583356),(164,136351521906729),(165,196819964190787),(166,13355938164705535516714),(169,307040262091647816818927730694),(172,9187437914945064476808),(174,1148557009375420597),(175,1013430325366710453),(177,76774611865835098239860818),(180,70126183868677649702600840),(186,67103463590368790980288686),(189,479174399413653635703151202386009968017412),(190,10625756950164884652056),(197,864779649745649816),(198,1008894837821505688),(199,1008911880453079196),(200,4543794602070552273357612181078166),(201,1144052859522416820),(203,195720317820963),(206,8633932013241286017178),(207,1085498367852109997),(210,15436439719),(214,563009333626552373),(216,11363487112521276825641),(220,10773132750418941878306),(225,94569275629730),(226,77380144830871539288711218),(227,98967590576290),(229,15680214383551335211049),(233,1612347497383321641),(235,267897727120140612170597113742653769388235147372969988),(241,126455515512999),(242,126455515504802),(245,139101912670389),(246,3800470672084186767385),(249,4787126568747871563520468321624224),(250,1531363525511020597),(253,1711496514147663997),(254,563003284097818649),(256,70125113998057619821199513),(257,6653085965131176729224162281332806),(265,633902377990606257510164209823),(273,578493317627761946534930953163900851453958),(276,9408767322481753350302),(277,111230547431491605453701185),(282,1053946229137195179),(283,1711507512485560445),(287,1049465171914481850),(288,4612127416275209510962),(289,2194800032385321308686015562851482927395126465505192361988),(292,3434429106416450869538842444045957745015308292),(306,1914091971288031279),(307,6491123774564741343056225133461536),(309,1607845547023810601),(310,1585320401457127455),(311,1396255534542422078),(312,2256099855298882340245098690839372537743393281113636077574),(313,9445872512798752776298),(315,4612172461068717097010),(317,633898146602654634422681567400),(319,16711901396),(321,846779545558491290),(323,9408893422719886155930),(324,487341180215430467546548775436120790007812),(326,973055027054585144357029019652),(327,139654890078317),(328,255037108223340089959562477572),(331,11215908654132681343016),(332,76775275858543159280541754),(333,7221151909703515380625121229373458),(336,7084405511049885106344),(342,864788446912544936),(343,1080961229026328744),(344,1121502422638174372),(353,9187491964736991600776),(356,93700901641123952245350459),(364,68727060733972),(375,124834799207891881519792151),(388,1153060608600137915),(390,89464679944441726964629529),(401,633900564306647844700418277528),(404,2687563784619374850468086639337859646334681244),(407,15121510078609214046209153087049875460),(412,40047821170884084274094424089997729965),(413,76775423657688928559104113),(414,463922444169191483),(418,138555110015085),(420,131956429430990),(423,196819762864175),(424,16711581748),(426,573054283329631679479849724184084170719236),(427,11363460092572981239833),(429,1148557009375551707),(436,130306356609221),(438,8191340770858244718743),(444,112162871140533),(456,623996741834759925533552394313),(457,14228742341),(458,76171108344352201986490524),(459,9298226471827102138524),(463,76775645036653104854532181),(466,14462598669197799194630),(468,7859218298442515480729),(469,39549320105166630940858937533779058861),(476,77380661380303428932599994),(480,1139541563380416668),(482,1544791303614152742),(485,106663836426386),(486,96717644530288698296041501),(487,1157562006049824932),(492,68010268680583499793031353),(493,139651869827258),(494,869294245764432020),(506,188022797148227),(508,8458737859749579691925584711122948),(509,98966247579705),(510,72846340934460285912662152),(517,3791242392715865111832347824879312316426928132),(519,1603350193397932105),(522,11953868503918762827842),(525,4612194981814089457705),(527,112163609419970),(528,51177002013389432873733359235772841990),(529,116561924366530),(530,139654688350388),(532,9408897946114548474031),(534,106115020071065),(539,4169428084752600703049),(543,12618527815101653434432),(544,633898146676441620065180836033),(545,126457663250626),(548,126034132639500296744484900),(549,99136086663492746806173704),(550,138553499222189),(556,9150512908747482054802),(558,71032583243123724316295314),(559,98967321321529),(561,1393943590848906547487694964127704276661223428),(572,8080516169785152913555),(574,193520556580895),(575,8634076146023695663258),(578,3800470672083180134425),(579,34156213174254881468973129),(582,93095774477393747963609190),(584,992850883495799136721865670660),(591,8560212598639050645640),(592,119860593516741),(594,8781505959783715618859),(603,25692219556204164505796614),(607,4868352778576129060271875627196552),(608,309514328670826708680757887001),(609,76774611865835098239418453),(611,72846340749793457857699976),(612,77078319217912082282799267),(613,309514632083017362537793937460),(615,3800412123638958202905),(616,8486457146990639546420),(617,1148547112294113455),(619,309504657153562302308401020950),(622,1067454278904684692),(624,15532464787827211018276),(627,9187383865151929393302),(628,594281344819634416248291901576),(629,12396716473473078771788),(636,1121499123700572329),(638,1008921229322191048),(639,1080987069898670284),(640,1139547610761666747),(643,6973310650013450674212),(644,186922681409555),(651,1873531533605093414),(654,1013430325433819295),(655,77078319217912082282799263),(662,1396161518982594598),(666,9408956499507042541781),(679,233653133688870),(684,1558295504554115098),(693,1067470222897094829),(706,138553499271380),(708,1144046262788374758),(720,76171182081788900722016368),(722,1715923138833072153),(727,139653010940122),(729,972894630654976147),(730,1071985918628692124),(732,4612172442925030350868),(735,4371425195095786384574237888934135576293146630),(736,815238954064486547),(740,8302021227603316662442),(741,72846451614928575923609761),(742,1153060604975882388),(743,65289853036074623987785769),(744,9445854489604955381913),(745,67707815756651370439188616),(746,927837191622869129),(750,195717969240100),(751,1715902247910817814),(753,40047821168408204195582215283157672095),(754,9187564039927510868121),(758,3615868118959888179236),(761,139104396091611),(765,970579147049783329211019296774),(782,77380587629365828529954997),(788,13577312605488510672943),(790,76775645036625613304946770),(795,1896084170183860260),(802,60453080139243292447654036),(808,208915598811213),(809,13577366650333440778285),(813,1153054011328929968),(815,139104127639708),(819,138554573168874),(820,31243054253666275603998337655231671434623244697604),(832,255943100446034129083137552653407690936157803697537028),(833,563009331411722260),(842,195720250826797),(843,9408843900719593906351),(844,1080995317913796767),(850,13577312604388932247600),(853,51682751332372),(857,9408979010907840929967),(858,927843789497966747),(860,42374254082575887807934725282071773331),(863,68723839246356),(864,1148550411030372527),(865,170428664864793),(876,237501088940082),(884,1116998272784769085),(888,42373686175106984638708542089681109138),(894,1148540515224559816),(899,9335137999111706812569),(902,123709756580034),(904,77077913330995665986658491),(907,4169446102448839548969),(913,9445854489604955480217),(920,139104395993269),(930,14351864145614343290884),(931,977398227463749779),(932,14499438098204019703812),(933,1541621601013594069809542570573828),(934,14647012050793696116740),(935,1219984077616382659327567794560603259027141850935395645085730167898116),(936,14942159955973048942596),(937,14794631044877875544068),(938,841824919413302203403563302918),(939,27985420396),(940,1531273906789720089),(941,441399498229973028),(942,3514709),(943,3547457),(944,227055728476210),(947,3252489),(948,14315015698961427202052),(949,14499483139698522718212),(950,14610163604140780027908),(951,1715931938080702534),(952,14942204997467551956996),(953,1121528812863496361),(954,14351918195407746891782),(955,103366643802266),(956,14610172612439680614406),(957,574473698252238837059125788808),(958,126034132481866612198375459),(959,869297544769216676),(960,1941693),(961,119857573224594),(962,126037305911864475186274386),(963,3219733),(964,3252501),(966,11474127033020337799176),(967,7527113854721228750996),(968,9298276008123864252529),(969,1486237360290619461),(970,3547417),(971,3186971),(972,15347943297296510533668),(974,233103042428978),(976,12765570287405265018909),(977,231453774987314),(978,235302065684530),(979,3514711),(981,596759038729742039197922443437),(982,3252517),(984,126039814907786119481819304),(987,3449129),(988,3481897),(989,3547433),(990,3186987),(991,9372026979810133647430),(992,120410818977957),(993,113812339941562),(995,3514715),(996,11419241680769497010176800519891525851861624160262),(1000,9150449820415117713434),(1002,3416373),(1003,3449141),(1005,4169450608248899772489),(1006,3547445),(1007,2924855),(1009,3449143),(1012,3547447),(1013,3383611),(1014,11438098344855709638697),(1016,3383643),(1017,113262516822174),(1018,855786745685713044),(1019,70730351788226114873450643),(1023,1148557009375559868),(1024,3416411),(1025,229254751731762),(1026,3219787),(1027,10441334570166161858626),(1029,3219781),(1030,3252549),(1032,9445877016949411217588),(1034,9371981927317293072469),(1035,3449161),(1036,3481929),(1037,31133455799765102011908146),(1038,3187019),(1039,10625756950164750401559),(1041,1148557008972718273),(1042,631425591512823188719278710958),(1046,14610325754071686414408),(1049,2892117),(1050,3449173),(1052,596759038582046463027678879880),(1054,188572754493472),(1056,3449175),(1058,139650997174418),(1060,136352462291090),(1061,9408924974858399916207),(1063,58337681405931763935813792),(1064,77380624522849577298698420),(1068,3514721),(1069,77078171643959493076148398),(1071,3416421),(1072,3449189),(1073,255039224581416696507137130500),(1074,1148547112294326459),(1076,1148538315798544571),(1078,3449191),(1079,4058747620860099182662),(1082,4605253625684767295239665535438140985753780228),(1083,3416427),(1085,3481963),(1087,13135396890949443747880),(1091,3481969),(1092,59152836567704570843141095777907113990),(1094,227055728476213),(1095,6937317024745032777340859231633449),(1096,623993415739035821730203664538),(1097,130857655943341),(1098,1058466322244468931),(1099,9187383865151929393300),(1100,1387144423317872681),(1101,1148549861073395912),(1102,959354142140342419),(1103,1071985918897512661),(1105,2892119),(1111,9298240007917838893258),(1112,37782916629923850497703956),(1115,65289853400927223680278678),(1116,1071986469458288813),(1117,563009331411771418),(1119,92369177813049),(1120,65289853509026811628535944),(1121,15101288620),(1122,16712073328),(1123,1121502422705283220),(1126,18776927656597554358921924727409786884),(1127,1612428320011780166),(1129,1540284404982235161),(1130,131957099831405),(1132,195720318378052),(1134,75264524574546076341141640),(1135,13355951675504417628234),(1137,896345364087651972124035006538),(1140,1062978717293699247),(1142,126458804101314),(1145,1085498367852232860),(1147,1008928922883293336),(1157,486442641329258546),(1158,1148550411903000783),(1160,1008926177527169213),(1161,76775645018611214795644986),(1163,3800470677032324612118),(1166,209461327650841),(1178,242661032893111665791353634836),(1188,633898146602654643219580125360),(1199,1878129702909657138),(1207,1396151622572613654),(1213,7600896323567142273179),(1216,77077323035183657678020761),(1240,15705358435),(1245,959372835851509917),(1247,138554573144173),(1255,959377234703327385),(1257,3121509),(1259,14462598659850004201478),(1260,1582191371073917402547305542893572),(1261,31132717844411217365565444),(1262,9298158932676165722259),(1263,1711436585125814325),(1264,1711436585461358645),(1265,1148524020402397338),(1266,2271830445472209030955562512285702),(1268,3383607),(1269,210470662604424519479910858758),(1270,1541626551262151142884897198227460),(1271,1062978719374139562),(1272,1612350796187099174),(1273,138554573168812),(1274,1071985916615409820),(1275,16980336812),(1276,2810197),(1277,9445854468161928601775),(1278,1148557009241342140),(1279,11437445230550160130089),(1281,3481957),(1282,3984938122718229372978),(1284,3481959),(1285,2941239),(1286,495455339551440964),(1287,9334908288042316177562),(1288,13245014472893621649444),(1289,3121515),(1290,1630371791967707210),(1291,1630365194897940522),(1292,1071985917487964323),(1293,2711877),(1294,1342104578082299938),(1295,9372026979813892456648),(1296,76170185867533629189955737),(1297,195720318345252),(1298,8458339264517798297546843941838887),(1300,3383655),(1301,77078356138423476800716986),(1302,72846562344929316084162736),(1303,196819762864207),(1304,1148557009039663285),(1305,1585329197751713869),(1306,188023401308239),(1307,13209409044480025837647),(1308,77077212291663872432586943),(1309,195719982514212),(1310,2924853),(1311,959370087072440473),(1312,3416405),(1313,9445602263834016809135),(1314,1121513417821560985),(1315,25692699203085725853958164),(1316,25692699185069677875593241),(1317,2924885),(1318,25692699261632521009700884),(1319,139101912703165),(1320,75264524646595421894131848),(1321,77380144655277889508679840),(1322,4058747620859293802546),(1323,76775349807664434604990535),(1324,1400655222199984169),(1325,1950086129193893913),(1326,3416445),(1327,169881123831858),(1328,208915598417979),(1330,77380144857966263972520112),(1331,22817710085),(1332,1139515171880214682),(1333,77380144655278989221634208),(1334,1603350194404778020),(1336,139104396091548),(1337,2924841),(1338,196819494158374),(1339,196819964190790),(1341,77380587593332631518388400),(1344,4611956265194912890916),(1345,25502392433),(1346,190222021910554),(1347,12987016787982039982112),(1348,77380144655278989020307616),(1350,7221379650771506271221432010801158),(1351,1711436585461358651),(1352,1612349146651181129),(1353,4868332967303522188213834308927634),(1354,1603418372716699653),(1356,563009331411722281),(1357,851281496790900884),(1358,5),(1359,3383639),(1361,1603340847884443689),(1362,1139516820946329748),(1363,77380144799411770624311449),(1364,68010047216050380687458440),(1365,77380661380308926490812592),(1368,2292152470062705267505270049783812),(1369,130307833209004),(1370,1153060609002741948),(1371,139104395894977),(1372,4683302148164747874172463977097869418901323780),(1373,196268530483268),(1374,486445390309769289),(1375,23958888556),(1377,563009333962121289),(1378,208915598417973),(1380,25502392427),(1381,1540287703718445129),(1383,436899197338910793),(1384,1531270608053510169),(1385,186922681409561),(1386,977398229745705124),(1387,98966449619093),(1388,11806353092075854364703),(1389,188021991850009),(1390,29621708139352918277373974),(1391,1117024664688427076),(1392,441404446032224281),(1393,918840439003750548),(1394,195720251088973),(1395,1612345298024710185),(1396,4543787174429467893747834472808596),(1397,623988883263422019092392083603),(1398,959370086870974617),(1399,13209012797538650832934),(1400,13577312604388260913200),(1403,486442641329111076),(1404,4746633558828223189341617905713308),(1405,113261375971486),(1406,22817710100),(1407,131405465313438),(1408,193520556793936),(1409,1585329197751689289),(1410,22817710148),(1411,188022797254681),(1412,13577312605488510672937),(1413,423385099720368153),(1414,1585320401457127449),(1415,436900846404902937),(1416,89464679908407982143356936),(1417,1139541013624791229),(1419,51682751193113),(1420,423383449312124953),(1421,56631157760073),(1422,1148554259388391598),(1424,463917496366866482),(1425,196819964190755),(1426,242661940067096226279310377001),(1427,4169446102448839475241),(1428,4612194984565418999881),(1429,1612349146651181097),(1430,197368042111044),(1431,940939010721994268070910845010),(1432,1032507282617020698194937790500),(1433,74961259993876903796998308),(1434,959370086870974611),(1435,2892073),(1436,1387144423384981540),(1437,1612350796187099206),(1438,1071985916682657955),(1440,3121505),(1441,563003286043983904),(1442,15975132595802635272200),(1444,4611956265194912890921),(1445,8560293671679284551816),(1446,1711472324556046461),(1447,208915598368821),(1451,208915598811243),(1453,4058747620860099182665),(1454,7969853728537095381128),(1455,140754468831293),(1456,1603343596931948585),(1459,104466155413658),(1460,1891580569482674205),(1461,562985691710398486),(1463,24764194924),(1464,563012083211141200),(1465,9298276037814302441540),(1467,208919893876844),(1468,13577312604387119996969),(1470,1603343596327903268),(1471,195724143591527),(1472,11363464597822077575204),(1473,441404446032314418),(1474,3984978655114875707442),(1475,128656686538949),(1476,3984960623671989674025),(1477,77380661380308926557708457),(1478,1396172513696243753),(1479,1153058407294771353),(1481,77380661380311125581226160),(1482,923343489412317364),(1483,16980385964),(1484,16980287660),(1485,131957302050973),(1486,4612194985665668546608),(1487,196819964190758),(1488,72846562326919315621159088),(1490,119860995194963),(1491,16711630906),(1494,1058450378654703779),(1495,6288121436927327965197215597895702),(1496,1612350796187099209),(1497,16711843924),(1498,1736788),(1499,60755311598650549368701076),(1500,8781713157803979694253),(1501,1396149973305196582),(1502,139653010899039),(1503,188574633304117),(1504,3121495),(1505,23019364412),(1507,9445818464106941358256),(1509,1711436585461702716),(1511,188022797328454),(1513,1058450378654703789),(1514,1153060608599883932),(1515,132507057873052),(1516,9445602264933326889115),(1517,65289410679062857581273236),(1521,9445818463007429746864),(1523,77378373745326615895974041),(1525,9335137974922652352688),(1526,1540287703718445123),(1527,65289410679062857581273238),(1528,96717644530288698228908057),(1529,188022797328406),(1530,8633891473697612832933),(1531,6287802016356599351717242263961604),(1532,170980971003954),(1533,12212041833064035303428),(1534,186922681647181),(1535,199567937781810),(1536,17114284090),(1537,1153060608600088769),(1539,8052849504285466541877236003528728),(1540,104580791318307591749853266),(1541,15121652085187000624538223610226065412),(1542,139103993340097),(1543,1032507282617020698194937790505),(1544,14647124667723489001476),(1545,102266125508775),(1546,1603340845535633449),(1547,1657386792662081613),(1548,72845197051658138817970329),(1549,9445737374571684036767),(1550,93090424349583742737989661),(1551,34156213174254881468850217),(1552,231453775011890),(1553,1603343596663513133),(1554,1531270608053510173),(1555,188022797279254),(1556,1071986469458256035),(1557,1603340846676647972),(1559,16644915299),(1560,1333096279584350225),(1561,208915598417965),(1566,1540370720738754642),(1567,10441199443482421362692),(1568,188022796804115),(1569,209463475421216),(1570,1117005968963780754),(1571,1603350193733214249),(1572,130857723322411),(1574,130857723322443),(1575,10920724722354997215240),(1577,2892123),(1578,15495544278082228994074),(1579,188022797279302),(1580,12483723315),(1582,1071985918628978861),(1583,106115221594269),(1584,1121528811856863385),(1585,17047691366),(1586,69519913132917314731442339),(1587,1153058409375531061),(1588,37782916796570231655276576),(1589,1711436585461260333),(1595,77379554490087314904653984),(1596,1878059875398467634),(1597,170980635459634),(1600,1603343596932210761),(1601,202317723713553),(1602,1008928924963709084),(1603,231454378967090),(1606,99517682000020),(1607,1715923141182242890),(1609,1342130966160039973),(1610,77379554359468630784540825),(1611,8781713157804248031390),(1612,1558297154224300058),(1613,113261375897751),(1614,70125667436420724566597785),(1615,1396146674166259734),(1617,231452701007907),(1618,1459212463790161989),(1619,139652205445189),(1620,15532644931812305838116),(1621,7890624882221308542129837755727878),(1622,96718677547953526690521113),(1623,1121499673456353444),(1625,208915598417949),(1626,8744810636617775857818),(1627,76776087785532469500395688),(1628,209463542431794),(1629,103366643761309),(1631,231453775061042),(1632,1724175665335251888982071854546948),(1633,14124447072712326717601454937149063172),(1634,76169411041232688092774554),(1635,139650863153215),(1636,711653413721637011),(1637,37782916796570231655276569),(1638,187473242865696),(1639,554662426678488025538321612936),(1641,245135098992517561557031370756),(1642,89464679908407982143356964),(1643,1751954682080706564),(1644,1878069769795158066),(1645,1067459227311104173),(1648,186922681638989),(1649,1080995314088116392),(1650,869299194237984938),(1651,188022797254687),(1652,1144042955796766823),(1653,9445854480807251943593),(1654,11474437796240113967145),(1655,463922444169166901),(1656,463922444169191474),(1657,9187564034978299257016),(1659,170428664815647),(1661,1144045709878091934),(1662,186923084324884),(1663,1139513522209980564),(1664,188022797279257),(1666,3121473),(1668,188022193176598),(1670,9445881505703953752254),(1671,188022998654998),(1672,628941247625155876230091489362),(1673,3984960626420970070057),(1674,1540281106044280857),(1675,188022998655046),(1676,1540287703919845449),(1678,1261038684137005076),(1679,1585320401457127453),(1680,9187325324954648723604),(1681,188186834760201105790816354310),(1682,9187325324954648723613),(1683,102266259726501),(1684,64382716206256697879199880),(1685,981888085410529426),(1686,123156108132504),(1688,1148554258247327935),(1689,8043739782374401204373),(1692,139104395993275),(1696,136901614280841),(1697,112162938249370),(1698,1148547663123669167),(1699,918837140670292132),(1701,954870333856481429),(1702,1630365194897940554),(1703,1139515171880214698),(1705,77380144857966264442167465),(1706,8781713157805858996423),(1707,70126184012814281074090120),(1708,7969822190145497145480),(1709,3615931167705135464473),(1710,4612194981814492168239),(1711,2924887),(1714,68727060840516),(1715,14462751801482010001480),(1716,986391685037899923),(1717,1711436585125814331),(1718,11363757335096391540756),(1720,117269973957713831009583108),(1721,103366442524709),(1725,959372836119945369),(1726,188572821504050),(1727,1396146674367512598),(1728,75263602201309745218134152),(1729,1071986469458370723),(1730,11476992165),(1731,13171245517045613633572),(1732,3984802997685233033257),(1733,9187564043775398912153),(1735,1616823056108666902),(1736,15348114446727740964889),(1737,1711436585125765173),(1738,815244452293714068),(1739,959366237774971033),(1740,27985092676),(1741,1387177409069359140),(1742,1396148323836280854),(1743,1540284404378230854),(1744,12544632748019657908275),(1748,70125667485961969869537416),(1749,574473699432992604957456220296),(1750,17115798354630369074304859490714959876),(1751,4169446102448839639090),(1752,9371846766000480075826),(1754,131956429430987),(1756,68727060881476),(1757,195720318345284),(1760,116558635663509),(1761,8191340768108593004690),(1762,12148048029),(1763,3800470677031989239849),(1764,563009333626552370),(1765,563009333626576946),(1768,9187514495925509226520),(1769,59380540809289),(1770,495455339551563849),(1773,70126220762172394527023240),(1774,13356212885382383886434),(1775,864788446912536744),(1779,77380144655277889710039200),(1780,93700237423233158507462728),(1781,77380144848943669944123561),(1782,74961665934849711573115017),(1783,14056981987450776150041),(1784,10810089283462109380612),(1785,96718677764131257546375213),(1792,8707921659766498492578),(1793,15101239468),(1794,954871434978828435),(1796,1067456477927940244),(1799,14698586284),(1800,563010433741979690),(1801,139102516650171),(1802,145655974592827369775372087065332959723524),(1803,139101912670395),(1804,112163139592379),(1805,65893504672012992762839186),(1806,1058459173606678686),(1807,31132865413871204544430121),(1808,1153060609002741941),(1809,1121499673456353443),(1810,1085497818096607445),(1811,1139547610694721729),(1812,3568273055513280451850332952877958728884731908),(1813,1153060608667197621),(1814,1139539911093215405),(1815,112163139592373),(1816,77380439852725414145786025),(1817,846777897163399321),(1819,56826302738952798155849876),(1820,1080961229026295973),(1821,3121433),(1823,16711991398),(1824,9408924972110560370878),(1825,1541591888941272553707278082113540),(1826,633898146676441610717519790248),(1827,139651802579102),(1828,9445818463005819003055),(1831,58337459986447837324140680),(1832,1148557009375371445),(1833,70125519893996081396629640),(1834,14314961658515886014504),(1835,6936804533563641110676),(1836,3800398608442230980633),(1837,72846303896839356083912840),(1838,72846082666532455566549145),(1839,508965587268436018),(1843,4442372646602786243497146228965522),(1845,626469599635503999223128817820),(1846,64080005230591513344573586),(1847,186934024110148),(1848,8486285993711320203427),(1851,27985420395),(1854,1612349146919657510),(1855,534854176828936405283429826696),(1858,1144037463138140328),(1860,105563922063512),(1864,8892344075503443386521),(1866,1116998271979683897),(1868,136352327213109),(1869,1612350796187099177),(1870,136353267695774),(1872,846776247090618516),(1874,1711504210326356093),(1878,441399498229973042),(1879,918840439003709588),(1880,4612172441275964235802),(1884,918837140468826260),(1885,105015843971218),(1888,1711504210728558651),(1890,9150269676427137237045),(1892,1053962722549948575),(1895,131407344656581),(1897,136352328220729),(1899,1062978718233239725),(1901,846777897163530409),(1902,788225053955530915),(1903,1607853793696243765),(1904,196819494387719),(1905,2031847),(1907,1148547663123570861),(1911,633893007081312119729128022171),(1912,103371644034197779305365586),(1913,441404446032314427),(1914,9445881516151193452734),(1915,9408902456310238666908),(1916,17047388243),(1917,114857103313210187050737723),(1918,76775423657699924615053480),(1919,918840439003750564),(1920,13577366650333441122352),(1922,75263454537274165730443410),(1925,1035933474257100859),(1927,959372836052836505),(1928,1121524412467937428),(1929,76775645018617813073723452),(1932,1121524412468011156),(1934,76775275948628348853485650),(1935,842268249215500451),(1936,986400481130938523),(1939,5192893616666457123424463413010607),(1940,71938096822548198619160739),(1941,71938207566063035659657379),(1942,986399931442356394),(1943,9445818463006825767088),(1944,855787295844196525),(1945,1540287703718469705),(1948,954862088324022309),(1950,77380144655278989490118816),(1953,13208364209366475874383),(1956,855786745148760218),(1958,8670956115125022998715),(1959,9150512908198666002586),(1962,4612172463815952605225),(1967,1071985918628880557),(1968,77379554359467530467483801),(1970,842274297536159913),(1972,1535786853473886249),(1973,22818234453),(1974,1071985916615434396),(1979,1144030860161876018),(1980,633893007081312119729866277033),(1981,7527118359970660556956),(1984,1139513522210029631),(1985,9335038892981869781161),(1986,8080606256072827879579),(1989,7220805245081456353340006162628614),(1994,9445881514500852031647),(1995,14698586269),(1998,77378373754329416634466457),(2002,1148557009375420603)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22961d886930e31 0x2f5c48683391d39 0x8fc2b88e0f0ada 0x226c33f88690dbe) (w 0xce636d807d0dfa 0xa9c4bf88991285 0x1b1c36587d70e4e 0x3a945eb84fd114e)) (q (w 0x15c4707856d12b2 0x8fc19c805f0bc6 0x19fc434896d0dbe 0x1bf444d835b1392) (w 0x1f62b286db00fa 0xce61ef83e51ab1 0xd6e30d804308d1 0x16ea1efc43b0809))) (q (q (w 0x12ec3c945e38936 0x186e1bc82288977 0x1bf66528a1b0f25 0x21a60bc83031a39) (w 0x226e1db811b16cd 0x22a443d86fd1429 0x137c2ed8b571aca 0x19cc73b88830d4e)) (q (w 0x15bc4e486df136a 0x26f44e189ad0c7a 0x111436d85150aa6 0x3c35c48b580fa) (w 0x2a4a35cc07d0a82 0xed479848c9801a 0x239618d8bee91b7 0x1336266840308fd)))) (q (q (q (w 0x3b7245ac5651169 0x22d2477c0590442 0x110a29ac6db0a6a 0x14a423280a708ba) (w 0x29e11f807d0a82 0xec447ac3270409 0x95c1ad8f2903ba 0x16464b844304b6)) (q (w 0x1a4c03e86db08ba 0x134c053823f0442 0x88645a806100ba 0x110c2b0874708c9) (w 0x88400888930196 0x1a4c27f823f014e 0x1f4030805d09a6 0x22d436f856d1c1e))) (q (q (w 0x132428f88c8814f 0x88645a807d0256 0x355c02087911385 0x370a264c23f09fe) (w 0x13243a3c05f0916 0x1f436d85410442 0x22d436f856f0ada 0x2092110c535014e)) (q (w 0x29c42d44c98256 0x1e4636d88b50a6a 0x177a42dc7e31afd 0x24bc75282ff017a) (w 0x69c0e489591392 0x15c1ad82250376 0x383c03e8f5f0886 0x3a7436f856d09fe))))) (q (q (q (q (w 0x29c3c888b50e8e 0x177e36d856f0a6a 0x26d475285d90edd 0x126c3a548c99392) (w 0x9943eb835506ae 0xbfc6b28b71173a 0x176432588a71152 0x26d44978ea506b2)) (q (w 0x270c4ac896d1392 0x79c0ca88cb121e 0x109c44a835b00ae 0x177c33888c9005a) (w 0x15bc70782391d3a 0x13fc36d86df014e 0x88403e87910e8e 0x8862b688b50a6a))) (q (q (w 0x221aac5410b65 0x221abc12b0a3e 0x1a022efc8b518ba 0x2104654850d035e) (w 0xbfc3b082650fc6 0x192c45388a91142 0x24bc75283590bb2 0x25644b689c9136a)) (q (w 0x232c48789c3135a 0x383c62c85df028e 0x15bc053835700ea 0x1b7c03e822106aa) (w 0x177e36d88b50a6a 0xbfc05e886310b5 0x3a942198435114e 0x25644e489b5125e)))) (q (q (q (w 0x240a388cb121e 0x1d433886911192 0xd542b780a706ae 0x14d436f807d0442) (w 0x29e2ef86db116a 0x22d436d84d30991 0x23bc1ad42218ade 0x117602e845d0886)) (q (w 0x89423289f515a9 0x3d7c02b8443037e 0x69a264ce0f0ae2 0x70411282e103ee) (w 0x2254234835b00ae 0x17643b786f68bbf 0x270c4e489b50c96 0x148c2ef4681884e))) (q (q (w 0x1324338868108ca 0x1d1c27f845d1d3a 0x383c36d8221047e 0x14d436f856f0ada) (w 0x1f405389cf116a 0x134c0958aea8443 0x13263c08e0888bb 0x24bc4bf8def0df5)) (q (w 0xd2c4d6896d1392 0x2ac0e08ae3166a 0x13fc221835a8bbf 0xd6c34883aa86b7) (w 0x2ac22e84c90bbe 0x29c4e782210022 0x383c2b6856f0dbe 0x22d403e86db0a6a)))))) (q (q (q (q (q (w 0x26d476f8dba814f 0x8864ac896d1392 0x10a4005435b8c76 0x3a72214c5ad0b56) (w 0xd6c319445d89a6 0x21240058e1d0d26 0x106420388b508ba 0x1b6c03e80a70dbe)) (q (w 0x192c110435b8ade 0x147c110c9c31392 0x101c45a856f06b6 0x4ac36d80a70dbe) (w 0x134c1ab435b916a 0x14d67738e0e88bb 0x22d41ad845d0441 0x29c203856f0dbe))) (q (q (w 0x10a402c42218db6 0x22d403e80a70832 0x2ee21adc6db163a 0x10a6707855d0992) (w 0x157612e825b1669 0x2ac00486930851 0x22d42d585ad06b6 0x15ac337435b8442)) (q (w 0x1743498059192e 0x106420e856f0256 0x12fa214c8b500fa 0x69c738852503ee) (w 0x6fc4fa82dd05c6 0x383c11f804b044a 0x1b6c74e851f00ae 0x10642b7812b0dbe)))) (q (q (q (w 0xd6c21488b500fa 0x3a720fbc0a70442 0x10a436d88b50256 0x22ea292c0a70442) (w 0x25b44e4897f0c96 0x365c06485a101f6 0x6fc3898e711dfe 0x15c707804b044a)) (q (w 0x10a40fb85250a3e 0x106445a812b0ade 0xd6c36f8221083a 0x32636d807d014e) (w 0x14d4095c55d0cdd 0x88406488b50ade 0x7de03e80a7083a 0x2434883ab1c1d))) (q (q (w 0x12fc2ef8042844b 0x46470785c10a42 0x4ac0fb822500be 0x3242b7845d047e) (w 0x1074110835b0dbe 0x22d403e86db014e 0x30c448040a78aca 0x1b0c49740c99206)) (q (w 0x27241a288b08257 0xc9407941f792b2 0x1b0c231422195d2 0x143c45387e3056a) (w 0x2b2415a80e10a1a 0x25b44e4834512fe 0x232c47889bd12b2 0x1b6c2b785150d2e))))) (q (q (q (q (w 0x14a2070c6df1362 0xfbc47b80ed01c6 0xec4364878107d6 0x1b7c01d80e10e4e) (w 0x1b6c2b88e0f053a 0x1b6c58e80a70d16 0x34a4020832481c3 0x38e2a0806d01e6)) (q (w 0x25b44e483450fa1 0xd6e1da8f48844b 0x18540ee81bb0409 0x4ac4bf41dd853a) (w 0x7743d887e112da 0x38e64280e3064e 0x27244a18f551369 0x1b2431d895912da))) (q (q (w 0x1c9c1d88f2b0076 0x8741ad80e30dbe 0x383c2af8527053a 0x15bc34580590ae2) (w 0x38420c86db014e 0x38636d8b1d00fa 0x25fc497891d03f5 0x7ea071c96d1392)) (q (w 0x26b44e485bb1682 0xe041f7412b89b6 0x1a5c07187270762 0x29c2b78e0f053a) (w 0x1f44e7818d0db6 0x8760708f970b5a 0x87610e86db1639 0x1b422d8d2901c5)))) (q (q (q (w 0x3abc00a86cb190a 0x383c14e81bf0992 0x16430d85270ae2 0x29c2b786db0d16) (w 0x106407085ad0b56 0x2c7403e821d083a 0xd5407140158db6 0x1a5c2b7807d0db6)) (q (w 0x16ac2d680150012 0xfbc1aa88f680db 0xec401d86c90f02 0xa7403686df0e4e) (w 0x1f436d85711c1e 0x16b400a80090d16 0x250a036c0a70b56 0x25b44bf89b51a26))) (q (q (w 0x181c01d40e192b2 0x81e0208206843b 0x27244bf839b16d5 0x88405c895912da) (w 0x149c290807d0db6 0x16b4004869700da 0x32142b780150b56 0x94436543558ae2)) (q (w 0x15bc1aa80e286b7 0x16ac2d680090d2e 0x23da1aac6db002a 0xfbc1f5808f01ba) (w 0x1c9c1d886c90f02 0x157c293829d06aa 0x1f410e85711c1e 0x54004868b0db6))))))) (q (q (q (q (q (q (w 0x1b405385ab0b5a 0x132409586ca80db 0x8747078697053a 0x16b4004868b0b22) (w 0x29c2b7807d0b56 0x5403680ab0db6 0x132439386c881bb 0x2ac70780dd053a)) (q (w 0x54004868b00da 0x29c10e85ab0b5a 0x38200ac6db00fa 0x3a642dc406d868a) (w 0x25644e4834512fe 0x386294809101bb 0x332c497412b8a82 0x25644e4834512fe))) (q (q (w 0x1b2c26d812b135a 0x8742b788db0f02 0x1b0434586db00fa 0x29c707829d002a) (w 0x38c2a08c9c8257 0x1b7c360856f00da 0x370c2b8811f099a 0x87402e80150256)) (q (w 0x47e36d807d014e 0x8860c785410441 0x4423f80fb0449 0x184360812b023e) (w 0x1b6c053856f002a 0x11e2788046823f 0xc9404880cd01e5 0x13c4237804101ba)))) (q (q (q (w 0x3762a0818f188a 0x4ae08d83b71a85 0x47c2b8856f01b9 0x29c03e86db043a) (w 0x474023856281bb 0x4ac06e404780ee 0x8742a0856d008e 0x5436d807d014e)) (q (w 0x2724762897e81bb 0x94479684d8844b 0x20e43658455072e 0x250a192c4f1054e) (w 0xd1437489b51712 0xd5674a89591392 0xe5e0218469087a 0x13c41cb83250041))) (q (q (w 0x383c2b8821d188a 0x1ae40234021864e 0x11e053856f00fa 0x47c2b7812b0041) (w 0x5402380dd0ada 0x1b6c03e80a7043a 0x1a243788c448043 0x3742b880470042)) (q (w 0x1b6c03e80a7043a 0x11aa010c11f002a 0x17540c6803501da 0xfbc11483eb001a) (w 0x383c15483711136 0x11c38c86890ae2 0x8740108727075e 0x5436d807d014e))))) (q (q (q (q (w 0x15bc0704021823e 0x11e03e85410db6 0x3762b786db01c5 0x24bc7528d0517e1) (w 0x25644b689c912fe 0x8406e40e1935a 0x1fdc57c4047808e 0xaa45558af881db)) (q (w 0x3e542b88e0f0ada 0x8a6053872700fa 0x24417c834b03ed 0x5fc29483f107de) (w 0xa420fbcc590a82 0x143c64f8669042a 0x1f8441f8e110a1a 0xd646e480bd05fe))) (q (q (w 0xd1449789b51cee 0x26b44ac896d1392 0x7dc465890f137a 0xecc0a38c591362) (w 0x383c2b682a915f2 0x19c434286890ae2 0x8402387270452 0x29c10e856f023e)) (q (w 0x8600a86db00fa 0x234066889100d1 0xd52023c0a70ade 0x1a6193805903ba) (w 0x1364227883906a9 0x1b7c0348c4509e2 0x15bc4ee8b670ac2 0x383c20c80a7043a)))) (q (q (q (w 0xc9c03e841d0256 0x8944ac40698db6 0x11c11080690732 0x15c470785270256) (w 0x29c2b78015043a 0x1f4010841d0db6 0x1dc08d8458808f 0x3b3c34586890ac6)) (q (w 0x5405386db008e 0x11e03e80210832 0x13411081571a51 0xdb4236406988fe) (w 0x1a402f84f10442 0x15bc36f806d0082 0x5436d80a7043a 0x11c293807d0832))) (q (q (w 0x37401085210ae2 0x1c440534047808e 0x1b1c154866c80d3 0x3b3c5c384f11556) (w 0x1f846bf406d8e4e 0x27244978e77017a 0xc6c0e489bd12b2 0x8d412c8e71034e)) (q (w 0xfc472083ef05f2 0x1ad40768ec900ae 0x383c1548aab12f6 0x1a403685630ae2) (w 0x107402386c10e4e 0x8742b780210832 0x5436d807d014e 0x2b2471d88688043)))))) (q (q (q (q (q (w 0x26b44e4897f125e 0x1b2a023c091137a 0x11c75c84c904a6 0xde446d8e9d09e2) (w 0x226c46d8e9d0d12 0x29c10e856f06f2 0x273c2b68e0f0db6 0x38a023c07d0042)) (q (w 0x11c03e8021139e 0x34a2023c6db0ade 0x63c195801f0062 0xb7c0e081bf023a) (w 0xde475c878f1136 0x1b2a00fc07d0db6 0x34a4264829d08b6 0x383c2b8818f15f2))) (q (q (w 0x106402685270ada 0x319411a82e2809b 0x55c02b83a9037e 0x13402e86df0232) (w 0x1b6c053821d08fe 0x11c20c8527003e 0x15c4707856d00fa 0x1b2a026c0150042)) (q (w 0x13427884c9191a 0x149c36d80a7043a 0x84707807d008e 0x25b4164897e809b) (w 0x27240fd88a70fc6 0x158c07f86b5116e 0x1a14767868b0d12 0x29c2b78521009a)))) (q (q (q (w 0x1064293801f0db6 0x383c2b6807d008e 0x38c00a80210ae2 0x149c00f86db0ade) (w 0x15b403e80470832 0x11e01085711c1e 0xebc44d8d2d07dd 0x39dc42a404d8702)) (q (w 0x26f44d689c90b86 0x10c266846909b6 0x5b40ab830f0ac6 0x2be41d983ef07d6) (w 0xaa41c08aab009a 0x3e5c4e78e0f0ada 0x1b6c03e821d0ade 0x11c39386c10042))) (q (q (w 0xfba026c015014e 0x2aac07686b51d76 0x158c2b88e0f0552 0x10740348e2f00da) (w 0x1b04393804d0832 0x87400a8021008e 0x29c2b7807d0db6 0x865eb8ef6802b)) (q (w 0x82023c2a90d91 0x29c00a856d0ae2 0x13c424587aa8043 0x15c45eb8e9d009b) (w 0x874010867f1c1e 0x5436d807d014e 0x22741cd80e080d3 0x15c088897f12da))))) (q (q (q (q (w 0x15b42b7886500d2 0x2f5c6148f5f0db6 0x29c00a867f0ae2 0x148c235406d9c1e) (w 0x7c2ea80350a4e 0x15b42b7851f06ae 0x1346148f5f0042 0x874707857117ae)) (q (w 0x29c00a867f0db6 0x2cd200fc06d00fa 0x15c1ca86331a4e 0x15bc036801f00d2) (w 0x2f5c6148f5f0042 0x29c00a867f0ae2 0x1c9c023401f9c1e 0x15c47078bd7003e))) (q (q (w 0x19fc03e86db043a 0x562b280a7002a 0x7e4fb855f141d 0x8631584bb11b1) (w 0x1aa4313828b0949 0x1f1410b8020808f 0x40248771104e 0x21dc14d869515ca)) (q (w 0x19cc48788cb10be 0x64e1863d136a 0x21ac61389db13e1 0x10d448788cb107e) (w 0x140c2f0886f0866 0x7c4e440218ce6 0xed40108a5d1592 0x26744e189bd010a)))) (q (q (q (w 0x1b7c2c889b5002a 0x1b7c013404d8db6 0x1b6570892e80d3 0x1b7c2c88391131d) (w 0x1b7c00a80850d66 0x1f600a899c80ef 0x1bec23e83650259 0x20fc4208a5d10ae)) (q (w 0x26d44c789c91e66 0x232c47889ad12fe 0x1b7c130859100fa 0x1de026807702ba) (w 0x16ec23e843513c9 0x210442c8bfd18ae 0x2b2445388ab106a 0x26d44ce89c90a06))) (q (q (w 0x243c4de89ad12fe 0x9842c886b311e2 0x1b7c02680150d3e 0x1b7c0428077088a) (w 0x7a026c6db002a 0x2974010401f8762 0x27244ce89c316ae 0x3c847a74077937a)) (q (w 0x2f1c3648e1919b6 0x1a2c39382a30076 0x26d4042801f00ee 0x16ac2c880150dbe) (w 0x54034804d0762 0x13636f8084803f 0x2c7400f84d3002a 0x1c7438c401f8db6)))))))) (q (q (q (q (q (q (q (w 0x236c4fb40698d16 0x29e6da8e5280ef 0x1a413c85f30d91 0x309400040698e3a) (w 0xdec03b40019482 0x21bc000802081bb 0x270c339832d0a06 0x21f2000c9b50bc2)) (q (w 0x23343a78c250eba 0x305c35386a90526 0x16644eb83f91106 0x140c31e80010b36) (w 0x243c47888cb065a 0x25644da89c30ce6 0x134c4d689bd01ba 0x1f436f82610aa6))) (q (q (w 0x636f8015010a 0x86345803b00d1 0x44bf837500ed 0x21400f86df0042) (w 0x339a000c6df002a 0xa446cf40218b36 0x210405480210ef2 0x372c45382bf057a)) (q (w 0x23c446583451592 0x26f42f08503121e 0x2674269803b9392 0x1b7c4d689b5010a) (w 0x613080150002 0x36d40538ded08c9 0x1b6c00040698726 0x1de208898e8003)))) (q (q (q (w 0x315a03ec0a50655 0xa468440dd8b32 0x76c5cf40e1805a 0xedc2b98d4281c7) (w 0x338446640ed8236 0x320c53386a90d4e 0x3fc320828c81ff 0x140c01083a113ae)) (q (w 0x1aa207fcc8314ce 0x372088c2930c86 0x3b474e40dd886a 0x1d4c086808681db) (w 0x308c57280c3012e 0x26d448788cb0536 0xacc42f869f0a06 0x21419685530042))) (q (q (w 0x140c52089ad184a 0xa42043c015133a 0xd3c5918cf70a12 0x211c50487e91676) (w 0x243c46580871086 0x19cc4bf8015133a 0x33fa043ca41136a 0x18f42f581a91ed6)) (q (w 0x2214088410d8bc2 0x52c0ed840b10da 0x2fdc1788003000a 0x4344ce40058ce6) (w 0x21c4da8959002a 0x54042885f1482 0x19cc07f8004810f 0x140c61282b30042))))) (q (q (q (q (w 0x19043b540058966 0xd3c55889d70d4e 0x307407fc6730222 0xacc002883b0fba) (w 0x25fc48788f11196 0x8400080ed0966 0x26b400a899d0a06 0x3e02002c9bd136a)) (q (w 0xafc7368bf717ea 0x3fc148812500ea 0x2cec1a78b230296 0x144ac837b0ce6) (w 0x220c0108e9b1286 0x21c3f0883f10d6 0x26b448788f11196 0x140c4da897f137a))) (q (q (w 0x21407684b3133a 0x1600086df002a 0x25644a1837b1f05 0x1417c8e990602) (w 0x1b7c00a808512fe 0x147d289c2800b 0x1636f8015010a 0x27da043c24d0465)) (q (w 0xebc1ba870919b6 0x1b7c00280850e42 0x4c23f4005802a 0x29741a286f6810b) (w 0x1e4c50a40ed9392 0x2a443d8b051042 0x19f445388a9106a 0x23c4465803b1592)))) (q (q (q (w 0x26f42f089c90a06 0x20fc4da80dd0aa6 0x267400289ad01da 0x792002c0150dbe) (w 0x3b610080dd8342 0xc244fb870f1c59 0x113408a85b481ff 0x2094348848b0ac6)) (q (w 0x400f801501fe 0x1c9c77a4001800a 0x7e33c80e2800b 0x8c2071c091176d) (w 0x317431c8747001e 0x108428c40ff8916 0x132086ca410faa 0xcca000c0150002))) (q (q (w 0x14ca026c2b5069a 0x371478241158f4e 0x636d80008233 0x3e72042c0850339) (w 0x724023411f82fe 0x220c4548e7d10f6 0x178473b8b5710d6 0x19cc38f89c90c7e)) (q (w 0x26f400087251386 0x1c2c1da86df136a 0xaec65c8d6a808f 0x178431f804712da) (w 0x27244e1897f0a06 0x1c944ce89bd136a 0x54000871f0e52 0x15a400040478dbe)))))) (q (q (q (q (q (w 0x2562096c9c90257 0x22843b082b302be 0x26d42818bcb0bc2 0xd2c4ce89bd1386) (w 0x1c6434582810682 0x168c02386df076a 0x51e00a812d0002 0xa7c18783b107d5)) (q (w 0x35ac4a1834b12fe 0xaec31f8b271796 0x270c3608ec082af 0xaec3b088a102ae) (w 0x25b428185e112b2 0x26744de89b500ce 0x1b7c00a812d028e 0x11e00085a3008e))) (q (q (w 0x1472096c5c90001 0x20a3c001076e 0x168c04241579186 0x3a741db811b0002) (w 0xaec6434085808e 0x35ac453899d0a06 0x1c944e1863f002a 0x25fc38f89c9137a)) (q (w 0x2144b680010e52 0x270c1098efa810b 0x17843d188a71392 0x140c4de86df136a) (w 0xaec0958015133a 0x3a74042814712da 0x7144c7415d808e 0x1b0c4978181154e)))) (q (q (q (w 0x1f8400085a3047e 0x26f436f89b518f2 0xaec00a899d0a06 0x3a74042814712da) (w 0x250a0afc15d008e 0x3e5454486711656 0x57c4bf8d310306 0x31e44ac886b02ba)) (q (w 0x1b7c4da80670bc2 0x26f44ce80010a06 0x51c4b682bb002a 0x2160238e9d010a) (w 0x1784281863f1b91 0x53450e8f00828f 0x21ac4368877110a 0x10cc339863f1676))) (q (q (w 0xd943b487bd0e8a 0x5765e586511966 0xaec15e82bf11e2 0x272436f89b5028e) (w 0x270c394897f0e3e 0x26744de80010e4a 0x57e465890f002a 0x36ec0a58bfb0f25)) (q (w 0xd3c32980ba8303 0x221c453886d0296 0x19cc454887b029a 0x35a473340bb8c7e) (w 0x60446f414b802a 0x22a4430886d10f6 0x23c42a9815f114e 0xafc339863f0966))))) (q (q (q (q (w 0x1b7c4da8147057a 0x1c944e1871f1392 0x26744de80850002 0x5320afc8cb002a) (w 0x232c0ae4181841e 0xcb44da890f11e2 0x4ac4de89c90dbe 0xafc19688f10176)) (q (w 0x1b7c4da8147057a 0x26744de812b1392 0x53205dc8cb002a 0x4b41078b571426) (w 0x19cc05d897f075e 0x4ac4e4863f136a 0x372205dc6df137a 0x2ec096c96d0576))) (q (q (w 0x272431f89b50bc2 0x140c36f89bd0256 0x256205dc015133a 0x1dc0a5890b0566) (w 0x1854194825b04ba 0x11c15386cf0d9a 0x1b7c4da85e100be 0x26f400a899d0a06)) (q (w 0x55c09583450096 0x214344800109e6 0x1de0af80bb1386 0x21220a3cc790a2d) (w 0x3c7c75c8d4700fa 0x11e4424407d809e 0xacc4ac807d037e 0x7541808071028e)))) (q (q (q (w 0x78c4a18e450c3e 0xebc0ab897f00ee 0x26d402f89bd008e 0x267428184f30dbe) (w 0x1a2438c8399002a 0x168c04280bb1386 0x1f0a023c15f0002 0x1c64023823f0882)) (q (w 0x1b7c05d89c30d12 0x42d1808502be 0x158c7af8f84808f 0x42d18a191186) (w 0x1d12038c48b0d22 0x37040b54077857e 0xc4473889ef0112 0x94c125825707ba))) (q (q (w 0x38bc1f783ed054a 0x60c45286df002a 0x1f600085a31186 0x21612b825d07dd) (w 0x2ee32e88b90d91 0x184348807101fd 0x11c269882480e3 0x51e41a8afc81ff)) (q (w 0x9da0a5c303125d 0x140c15d85d90c96 0x25b41a986df136a 0x270c4bf89c901fe) (w 0x439287290e3e 0x9020abc015133a 0x140c4da897f0bb2 0x25b415d89c9133a))))))) (q (q (q (q (q (q (w 0x1b7c00a812b01fe 0x229403e8e9c82bb 0x19c4ac85671a62 0x1b7c00a812b01fe) (w 0x42d1804702ae 0x168c023807102ba 0x272c000c6db0002 0x11e6f8887e802b)) (q (w 0x234a033cef90041 0x15bc01140718a16 0x3fe4e585b700fb 0xaf429980210521) (w 0x1092095c6d7057e 0x27c6694157862e 0x6d43ad8a4d012e 0x57e2be81ea82bb))) (q (q (w 0x63e396816b8e12 0x6761c2872f0e11 0x10da0d0c505134d 0x2caa0d3c5b7177a) (w 0x71618081d51422 0xab413a82790681 0x3c7436981ec83bb 0x24c44a386dd1372)) (q (w 0x127a0f1c9931306 0x5fc5db41ed8876 0x101c5b941f7818e 0x2edc1f0820a83f7) (w 0xc6c02080310796 0x12bc7008b728427 0x151c2348069080e 0x2e3c1d48bdb09da)))) (q (q (q (w 0xa7c1f183e10012 0xdbc55280410556 0xc6c0fb82df0702 0x26d401d89ac8013) (w 0x98414289f5133a 0xea45ed854703ca 0x304c1c18aa5112e 0xc6c16f838106de)) (q (w 0x110c00880cc8077 0x1841428bc709d2 0x13b4236406983ca 0x1a40f0860115f6) (w 0x11a2034c04101be 0x27d45e384ed03f6 0x7842fe860115f6 0x2e3c1c0836f1826))) (q (q (w 0x1a41c18ae9154a 0x6240bf82df07ca 0x2b8c17081bd03e2 0x1c62034c0410636) (w 0x1b8406fc0010b62 0x1a40f28061050a 0x5fc1ea83e5171e 0xb840de82df0312)) (q (w 0x6f401d40698636 0x28b201dc31b05c2 0x13b439f8469095e 0x7dc1de8afb07e2) (w 0x17f4300849f0426 0x151c01d86df03c2 0x7c4034889717b6 0xdbc5718aa50082))))) (q (q (q (q (w 0xc6c17081bd05be 0x11a434781fa8077 0x1a621e84ed0c06 0x326c06381ed0061) (w 0x6f45718aa500d2 0x2e3c14f82ab05c2 0xf8407783a907c6 0xb7c020803b0416)) (q (w 0x19c434040698636 0x1b840188719093e 0x3432018c0c702ce 0x334008800911da) (w 0x2e3c03480311936 0x6f415583d307c6 0xa7c5528ae305c2 0xec10583e101de))) (q (q (w 0x1b84020831b05be 0x82c1f18b8f00d2 0xc6c02082df0076 0x38bc72b80508013) (w 0x11b42358185094e 0xc618d804117b6 0xa7c10587f307d1 0x2a9201dc06100ba)) (q (w 0x36c00440698636 0xaec2ec8dca83db 0x270c32589c883e3 0x26744e4896d03e2) (w 0x152c0f68615136a 0x7c61b783850a82 0xb7a0fbc72714a5 0x36e06d831b03e2)))) (q (q (q (w 0x36e06d860f03d9 0x10f40f6c4ed08d1 0x78414f820a83e3 0x38bc427805083c3) (w 0x11b423584a703f7 0x15c5ed843b015a 0x36c063816502fe 0x183c18d80411bb6)) (q (w 0x84e05280cc818f 0x31c64d843d0062 0xc6c020860f03c2 0x84c004403181b6) (w 0x7042548050818f 0x10402f8d5702d2 0x5fc5ed80ad0062 0x84e06d831b018e))) (q (q (w 0xea410980131b55 0x104063805f02fe 0x39b2063c03101b6 0x92109c1bd070a) (w 0x12a4233421d8026 0x5940fd821d0443 0x88620b8220843b 0x5940fd821d0112)) (q (w 0x7ee39089ca8113 0x8fc2c2838507da 0x5d45348584843b 0x26044e54175843a) (w 0x114c221840302ea 0x59c5ed80ad0112 0x17c02e816502fe 0xc406d831b0082)))))) (q (q (q (q (q (w 0xc60638617011a 0x26942c9883d1a1d 0x35640b68189135a 0x2e418d80410062) (w 0x31c30b801501b6 0x14a42568ae28063 0xc606d8031015e 0x270c4da89f11379)) (q (w 0x2b40c28bda8113 0x12c42c3408d8636 0x401189ca818f 0x6f4727800a8047) (w 0x2bf42c98ccc8017 0x36e4d6899d134a 0x3d405780911552 0x23940b680410636))) (q (q (w 0x388c3bd41758062 0x185c5c7833907ce 0x5fc18d804102ea 0x5d6030803111ca) (w 0x8760e082a50401 0x10f423684ed00a2 0x89604680410c1e 0xc6c07a80af0045)) (q (w 0x89401880411552 0x25c20bac22502ea 0x2ef44d085031de6 0x18d406d89b10db6) (w 0x9f4028833f0956 0x70416d87f315fe 0x2446ab81690416 0x3414f842702da)))) (q (q (q (w 0x10ec20180230f06 0x5d40bf800b006a 0x294554808d015e 0x2394020831b01ea) (w 0x185c06d41698062 0x10ec0118169044b 0x2bc0488aa9006a 0x5fc0ba800b02da)) (q (w 0xc6c07a80a511ca 0x142005c0310082 0x11ac27484a7098e 0x36a201ac2251aae) (w 0x2bc30781e1001a 0x5fc020831b01ea 0x2c0ba803111ca 0x5a4011803482d3))) (q (q (w 0x2bc0b681750016 0x2aa404688e50122 0xc418d804101ea 0x11a420b80328017) (w 0x10415584f71832 0x152c00a40238636 0x15042a3854b01b6 0x8c02840338016)) (q (w 0x8e18d8041098e 0xa7c01d82db0401 0xc4020831b01de 0x104076820a806b) (w 0x6145db408d8636 0x36e018831b015a 0x267201ac0350119 0x3b64e489c305b2))))) (q (q (q (q (w 0x3b415586150069 0x5b400585410a96 0x10e40f640338066 0x1bda006c417001a) (w 0x272432585931886 0x544d689c3134a 0x2edc0b680090c2a 0xc418d80330122)) (q (w 0x56005854b0a8e 0x2c072803b03c9 0x1041058015070a 0x2a9410081bd0636) (w 0xfb2019c0150636 0x3437087210766 0x2940728213005e 0xa9414f805100d2))) (q (q (w 0x152c18d80410066 0xe1406d800b0a82 0x7ec1f9400d802a 0x3a41c2831b03f2) (w 0x18c2017c0e5070a 0xbc55240338906 0x152c00a800d0636 0x183c10e400d8016)) (q (w 0x29c1ef4015801a 0x3430785410a8e 0x152c424800b0082 0x1043078ddb0016) (w 0x2122017c00d0636 0x10ec4244035882e 0x2c2a58035005e 0xc6c020860f1bb6)))) (q (q (q (w 0x36c00a8051001a 0x2c05280088017 0x1b2a004c00d0c1e 0x13dc0f88687095e) (w 0x8c21d83ca8017 0x2bec0bf80ef014a 0xaac72d82010016 0x376c00a80510012)) (q (w 0x36c006860f03c2 0x2618d80410062 0x396c10081df038d 0x10400482ab0636) (w 0x1adc31981928017 0x114441c400d88d2 0x2dc702800d0bfe 0xecc399854101de))) (q (q (w 0x7cc1f98b5d02ca 0x12c12d824d04b2 0x80457d817f0016 0x78400482ab1cb6) (w 0x2672005c0410636 0x1e04715400d95fa 0x1c241be8b96802b 0x6d43258ca88047)) (q (w 0x21043f18288805f 0x20d428c403190da 0xee3308b96806b 0x9fc4d385050069) (w 0x272c2228ca7006b 0x9fc4d340699342 0x2de4d08505014f 0xd665380351341))))))))) (q (q (q (q (q (q (q (q (w 0x269a06dc64d1ae1 0x3c7c42240e5997e 0x227c7078f5f047e 0x7244e0867101ca) (w 0x319c5778bb11522 0x6a42ec844510da 0x150c36e89b914da 0x3a64e6886100d2)) (q (w 0x1dd407e81710261 0xa5c3a587cb0e8a 0x221c35386ad0cee 0x26bc45488ab09ca) (w 0x23e4468873b0e02 0x3a2076c983122a 0x102407680e98b66 0x6bc16782cb080e))) (q (q (w 0x308c6dd801f081e 0x1b744dc85d914da 0x150c436886105fa 0x273432582b300d2) (w 0x1a42a180e881db 0x1d2c5b786ac81d3 0x14a404882d306d6 0x3a439d89af09ca)) (q (w 0x36ec00f840f080e 0x26e42ec8aa31846 0x245446880ed0dba 0x150c43687d710c2) (w 0x192c4c182b300d2 0x10bc46740e9939a 0x271c36e87731372 0x150c436898301d2)))) (q (q (q (w 0xa9c70740e980d2 0x2bbc07281c9040a 0x6a40da89470c26 0xd8c4dc82d10bb2) (w 0x24c07486dd05f6 0x2734222886d0fae 0x2732049c9cb0566 0x3a64c1895d1ada)) (q (w 0x25c2076c5031749 0x58467d40ef9632 0x3b207ac3470682 0xa0a07ecef90002) (w 0x1c245388dc50272 0x1302098c72b06f6 0x27344988971117e 0x5a666389af1306))) (q (q (w 0x5a20b8cd99107d 0x3da0b4c9710576 0x12f423d40f782ce 0xc03c85591932) (w 0x1e603d8cd88007 0x2841638cd71005 0x1da43a9878b00f2 0x1464123812f093a)) (q (w 0x290428286fb0dee 0x448a407994ba 0x10bc2e7412f9212 0x1dcc4c989b9128e) (w 0x59e2a18c610dba 0x12b42008ed700a1 0x33aa0bac781028a 0x18920c9c73b0a8a))))) (q (q (q (q (w 0x26820e3c4750cf6 0x77e04880af0a36 0x62e2eb813f0315 0x7866ab805f1696) (w 0x3be49880ef1305 0x1794161805f0165 0x832059c1370312 0x1b1460c80dd81ba)) (q (w 0x174c02f805d1aae 0x150c0208b8f0642 0x151430883fc83cb 0x7c63098a5083db) (w 0x2c3a0f9c6db1c8d 0xad470f41fb8b26 0x8160f98e9c8403 0x84e15586151741))) (q (q (w 0x87627d861508d9 0x5aa011c03b0045 0x2c64490403b8e3e 0x1b6c077416b92c2) (w 0x30aa077c9750a06 0x25cc0f784110896 0x894098897c844b 0x2440778cff0352)) (q (w 0x1ee440c879501aa 0x210c42380bd10be 0xe417c843f107e 0x247c4ba8317126e) (w 0x353a01cc31312e6 0x1cbc4c140d59c36 0x1046c040ef8e36 0xb746c28d2a8263)))) (q (q (q (w 0xb7c0528a3f04fe 0x882112c37b0632 0x287c3558041084e 0x211402886dd0dca) (w 0x2ef41128e230382 0x294056809105ba 0x9fc4d0872b05be 0x1c6c18c837b147e)) (q (w 0xdec06a42218e5a 0x16402b81f281ab 0x12c438441f380b6 0x35412680510442) (w 0xb7c13f80ad014a 0xdec18c8a3f05ba 0x50c0d18d2081ab 0x9445cc80510232))) (q (q (w 0xdec38484b11a56 0x12e0258d248233 0x14465a808b0b99 0x12c4007804b17aa) (w 0x9fa110c37b0e12 0x88408c82258ade 0x8862858b0e8233 0x3bc4d789a71262)) (q (w 0x1c6c1128bbd01aa 0x146a06ac1190e5a 0x1841dd40ef9066 0x17c0918cc88233) (w 0x6fc37781f3097e 0x2e642c184190b9a 0xb8c2b785291a82 0x48e52280d505be)))))) (q (q (q (q (q (w 0x2f54114c33b138d 0xc5c6a0846b0dde 0x10642f880d50626 0x1c24371846a8463) (w 0xb7476d825b0086 0x106421c8b990462 0x17c409180b1148a 0x17c433082288163)) (q (w 0x8c437387088463 0x388c0df82dd0626 0x2ac06a80b103e6 0x2ae2f881231732) (w 0x13fc6a086eb1aad 0x2c62f88b99009e 0x10c38486e31aad 0x2c416e8edb04b6))) (q (q (w 0x2e640278a4509fe 0x2ae36d80ab0be2 0x2c64bb88991279 0x380a091c57f17a9) (w 0x6fe39180af1e32 0x7ce189873b0de5 0x29aa118c50b14a9 0xac6bf42358636)) (q (w 0x1fc4450423f8052 0x91e2828dc88483 0x8762a380410439 0x23d2129c24b055d) (w 0x27e461e4207840e 0x82a130c0fd03ea 0x184c2a1803f01ba 0x6242a388e481bb)))) (q (q (q (w 0x9e66cb893084ef 0x273213ecca71cdd 0xfc10442818dee 0x16c02c82048507) (w 0x26ec7178f7a80b3 0x1b74771405b861e 0x15e02b80588513 0x70a02cc3ad0681)) (q (w 0xec4102428d84b6 0x323c37b42938766 0xa7611783468537 0x25c214fca231331) (w 0x26e44c18947171a 0x336c09c8050858f 0x2c6c4c942c98686 0xebc4dc8b8f177a))) (q (q (w 0x140425883751c62 0x9fc2c2872f0dba 0x38c41d78931176a 0x1cbc28084b106ea) (w 0x2572167c27f0b0a 0x38c41d782d984c2 0x1cbc28084b106ea 0x33c13f858501aa)) (q (w 0x38c41d78bbd059e 0x1cbc28084b106ea 0x2ef2167c27f0b0a 0xc2636d82db84fe) (w 0x2e3c49180ed161d 0x228c5654325932e 0x26544cb80ed1606 0xc944cd8999130a))))) (q (q (q (q (w 0x9fc18482cf12ea 0xed410243258dba 0x14146884327876e 0x2c2c4934329934e) (w 0x2c3c4a5432b92a6 0x2e6c3844333962e 0x255458b89288673 0x217c5208a8c867f)) (q (w 0x20fc5f68bf686ab 0x2d7c08643578fc2 0x235c02a43598c76 0x24b448f88b311fa) (w 0xcac19f83331236 0x9fc2c280d501da 0x1b741928309059e 0xcfe1598b208667))) (q (q (w 0xdb64d48b1b1311 0x26ca1bec1a7138d 0x215456589a31606 0x2c144188a41153e) (w 0xd6457e43838822 0x25ca1acca4106aa 0x22f44c5898d00aa 0xdb41c1890711c2)) (q (w 0x10dc4a64055971e 0xdb402a895512ae 0x1b741998b8f01da 0xb3c13f858501aa) (w 0x26a202ac3250612 0xc964c486dd1636 0x1b6c4c98b1b1371 0x2ecc1848b8f0dba)))) (q (q (q (w 0x252c58b891e8667 0x1b1c27b8e1686db 0xe0e32c867f0e12 0x42416884910f35) (w 0x146c6128c99096e 0x1d743e384130fa6 0x176c3d28ead0ec2 0x1d743d385090042)) (q (w 0xe0c49585db0f4a 0x235c1308c670a9a 0x2c5c54e892511fa 0xfec076832d0566) (w 0xd4413f858501aa 0xdb413f858501aa 0xccc13f858501aa 0xb3c18480550c26))) (q (q (w 0x2e3c19240559766 0x3b45d980550656 0x9fc2c280d50612 0x42425a880680ab) (w 0x432168c47d0b76 0xbec520851b0566 0x355a184c91511f2 0x4cc1a143258692)) (q (w 0x17c03083bb1ab2 0x185c020854b064a 0x5841dd41338642 0x26e20b0c3470682) (w 0x26bc099899306fa 0x1c6c39582cf1342 0x9fc2c280550e0a 0x2ef40768d110dba))))))) (q (q (q (q (q (q (w 0x15438d82cf01aa 0x30f202ac27f0b0a 0x4ce30b846b0082 0x26c0d48b7d0ed9) (w 0x152c498832905c2 0x154c29784270266 0x101c00e884110c2 0x146c04889150826)) (q (w 0x26e41a85050a2a 0xb044ae80d512e1 0x1e8c03d874d1946 0x103400e809b11f2) (w 0x55c41a85050a36 0x1c6c397872d1326 0x1cac38d89c70bb2 0x1514633409b8822))) (q (q (w 0x145419441338e5a 0x17c22184e8859f 0x39fc27380110322 0x6462a580410c2e) (w 0xbcc2de83c30611 0x211c42087e910ae 0x64405c8531107e 0x2e3c39582b305f6)) (q (w 0x257409989af059e 0xefc36e80270c2e 0x101c52b41918a2a 0xaec2ec8f771706) (w 0x140c30b80410a96 0x1462167c5151372 0x16f442b88350136 0x269c167893102f2)))) (q (q (q (w 0x25c436e80271372 0x1454397898301aa 0xb6c39689af0a06 0x2aa04dc72d0a2a) (w 0x1b7429f89b90e0a 0x1cb4395809b1342 0x2ef42ec8ae08137 0x14fc2a280fd004e)) (q (w 0x2e3c37989b91262 0x3544b8809b0dba 0x98204dc617062e 0x6444c1872f171e) (w 0x26c4ae8133177a 0x9fc28a80fd0c2e 0x8820c8c1570a2a 0x9864d789a7177a))) (q (q (w 0x982167c09b0849 0x4cc4d7893101fe 0x2574633872f1306 0x14fc30b86dd0136) (w 0xc9207fc1911342 0x3fc02085d300be 0x1cac39782cf0dba 0x6444d0853f18ce)) (q (w 0x185c04d895d0266 0x3fe01381a68137 0x33520c8c4ad0a51 0x3920d3ca6d14e6) (w 0x31ec5dd42cf8566 0x24c03442db8576 0x2a8c3ef89fe80d3 0x185410340938566))))) (q (q (q (q (w 0x251c17e8092840f 0x17c08c40939372 0x251c25c8b788233 0x1a9a115c69f0456) (w 0x3302179c6771e86 0x2c0a184c76d180e 0x26bc4d386f71682 0x1cdc6334329939a)) (q (w 0x4543d2432b8a76 0xcce2d48204822b 0x38ca1a4c31318bd 0x169c19943518632) (w 0xdb648887088667 0x29c435d813b05bd 0x2b4085413b870a 0xdf639685d08217))) (q (q (w 0xe0e0918781031d 0x1cbc1c2834917a9 0xce61c683388693 0x379a063c0c70e11) (w 0xb221c3cb97070e 0x1f2164c4b10f02 0x14fc408407d8dba 0x1b6c4a4807d0b0e)) (q (w 0x95436888510e56 0x1c240a2805103d6 0xe3a03ec6db0e56 0xe460a2827b00aa) (w 0x130a1c9c6450a99 0x26e409e85d918c2 0xd2c1c882ab1342 0x1cac36d8bbd0dba)))) (q (q (q (w 0x26e415d8db0827b 0xe464b8809b1342 0x4f40ce80d504f6 0x15cc2c084a901da) (w 0x1f4027865b0afa 0x1b7436d872b0e12 0x1bcc025842480fb 0xda401284570026)) (q (w 0xb7a09ec6db0f02 0x3184163419d862e 0x316436c87e905b2 0x24c4ae427b9362) (w 0x1b7413d83430732 0x24e07686db177a 0x10c376844308d5 0x12c1a882df0026))) (q (q (w 0x18ec278809b0126 0x29c40a181390f02 0x196455986db0dba 0x1f43328b9913ee) (w 0x26e455e816a858f 0xd4416f89a10072 0x1b6c212403981aa 0x4646a18efc82d7)) (q (w 0x1b7436d816b07e6 0xda602a839085b3 0xb1c27e803905b2 0x198c31d872b027a) (w 0x50c09f81390f02 0x1b6c5de86dd14e2 0x27dc07686591566 0x4f603e86651732)))))) (q (q (q (q (q (w 0x3bf2163c0ed06d1 0x1b6c16c869d0eee 0x18ec16380930dba 0x4fc09c87810cc6) (w 0x2acc36d86dd14e2 0x19945cc89f70cb2 0x1cac09e86cf00fa 0x1bb421188dc8127)) (q (w 0x67401c80130086 0x24c025835105be 0x1b745de80ed027a 0x1e04331863b0db6) (w 0x2e644fb86591566 0x1f453881430cca 0x4f60d089a08127 0x6764b882b512b9))) (q (q (w 0x251c4dc8f6903e9 0xecc1f741a192ba 0xe4c2a581a083eb 0x8cc379800f019a) (w 0xd0c1a383d7075a 0x33662c81dd0eee 0x124c26c84271705 0xeb411982050026)) (q (w 0x350c0ee8777068e 0x26c42d78bbd01da 0x24642a589388343 0x7745518dd083bb) (w 0x280c5698ead0822 0x7763d2875d0f3a 0x280c0ee8f39053d 0x26c4076895d0f3a)))) (q (q (q (w 0x3243aa8ef083bb 0x1d7411f890b0bd6 0x1ed43f0883f1406 0x200c3ce87a509a2) (w 0x1bcc0d082f904f6 0x2ef407680cd03ba 0x355c01c40c99362 0xc4c37682ad00c2)) (q (w 0x1b7406482df1a82 0x1e04331863b0e56 0x29c40a1813f0272 0x3b404986bd0d62) (w 0x2acc4fb8bbd1732 0xe603e86590cca 0x15407686dd0721 0x27dc32c8ab30072))) (q (q (w 0x1b6c03e86651732 0x15604780568073 0x1cac03ece131569 0x184436d81e2811f) (w 0x9a049c0390c26 0xe430280c98ade 0x253c1008974819b 0x6864b1893b1332)) (q (w 0x24e44b982011315 0x26e20eec94d12c2 0x25c44c189470402 0x8ce07681e392ba) (w 0xe43098605019a 0xcd433f8c48847f 0x36243f589b10c76 0x117c1a687d3164a))))) (q (q (q (q (w 0x25e449f848d1e16 0x33c42088c5912aa 0x6840ee80ed18b2 0x33c44b341a181da) (w 0x316411f81a112c2 0xe430286110c26 0xdb20d0c0cd01da 0x117c31d815d092a)) (q (w 0x24fc1598c150362 0x184c395895512f2 0x2a5420880cd0c0a 0x3840328acb0072) (w 0x2a7c50188190fba 0x2c1441888371076 0x33407686050822 0x68401c86111a72))) (q (q (w 0x25c3da830880cb 0x6c460e82d506b2 0x176452f8413036a 0x262c15982fd02a6) (w 0x253449c890712e6 0x1bd403288e1117a 0x24c06786050c26 0x184419680cd01da)) (q (w 0x19639581a10072 0x754217854f1085 0x261449d89991de2 0x184430980ed00ca) (w 0x19601c8605019a 0x28242ec8c590f39 0x254405889648127 0x21ac3ea80930a16)))) (q (q (q (w 0x24cc28580d68127 0x10bc2ec8ae7127a 0x334032808f0126 0x3022049c0390c26) (w 0xcd44d8820f0cb2 0x1f4c3f587f10ec2 0x1234785850b069a 0x25544b389a312f2)) (q (w 0x181406686130126 0x1940478c590072 0x37a42858bf88127 0x316404989871316) (w 0x18143098065011e 0x19606680390c22 0x1b6c4c98cf11371 0xe430286110566))) (q (q (w 0x24e28589a6811f 0x24f449284851345 0x1b5c369850b130e 0x18443028613019a) (w 0xbf42e740b18072 0x24f44a889a30a56 0x150c0ac850b00ca 0x1143028ab70162)) (q (w 0x33401c86110c26 0x1c22058c0cd01da 0x35e18983850276 0x1945de8d3903c5) (w 0x33401c86050c26 0xcf44b840658162 0x18143988bbd1372 0x35405880cd0072)))))))) (q (q (q (q (q (w 0xe4308899300ca 0x3861cd82da80cb 0xfca032c6db00c9 0x198c35d8a4f00de) (w 0x54e2be8a4e8277 0xe4032872b01ad 0x35c36d80ea81af 0xe430986110162)) (q (w 0x2554590894c81d7 0x4ec2808c59011e 0x1cac075831f177a 0x19405880cd0c22) (w 0x35c36d80390c0a 0x62418f8386811f 0x58c04780650e56 0x184c28a86db01ae))) (q (q (w 0x23e05880390c22 0x35e01c86051c7d 0x30343988c5912bd 0x1e9c68c89971a72) (w 0x10bc573886b10e2 0x26144ca893b0bb2 0x18443028613156e 0x23c05880cd0072)) (q (w 0x2b2a01cc06501ae 0x3852032c42f078a 0x1a4c102408f88ea 0xbc45340b18d22) (w 0xbe18389e106c6 0x3364c987db1371 0x35e4e38ca71cbd 0xfcc1f5815b1a59)))) (q (q (q (w 0x89400089cc81d7 0x36ec17986fc8277 0x58e2b2827e82bb 0x26fc4e080cd138d) (w 0x3360008225135e 0x271c4dc815d11c5 0x2184436888710f6 0x111437b88a71152)) (q (w 0x26c428a8553019a 0x89409d8001137e 0x33613f86dd02c6 0x2bc75087c105c1) (w 0x184039415d862e 0x1ce4155853f01ba 0x1ce309831d0ee6 0x1e820b1c0af199d))) (q (q (w 0x12450e85970a26 0x203c3de87750e8a 0xd9461f41a19012 0x155c37d84970212) (w 0x20d43f888a70aaa 0xacc5a441b19062 0xebc1f641dd86c6 0xacc0da8af683c7)) (q (w 0x8fe1c682de841f 0x384c13dc58317a9 0x4a41fb89ec853f 0xb5a094c5570aaa) (w 0xc040ee42ad9986 0x99e3e7826683bb 0x1dfc4fd8e3907e5 0xbf462742c786de))))) (q (q (w 0xe0416f42d783aa 0xb6618f8e0f015e 0xacc2ec82fd181d 0x566022815885c3) (w 0x62416180f70165 0x13745cc40b3863e 0x3de05783111c56 0xfac09f825700a1)) (q (w 0x7ea161c4b107da 0x3c09041fb8a16 0x460088120801f 0x15a03ac07500ad) (w 0x47402b408b8116 0x23b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,856754247476720975063967506451),(2,9408924974309583626430),(3,15089733908562725355524),(4,905329640121639065),(5,596757225156414555084433989785),(6,186933621456916),(7,981874339568910491),(8,981891931754954907),(10,1153060607123497141),(11,145140366901257),(15,196820165517359),(16,188022998581279),(17,1153060608600187067),(18,14228693186),(19,136904634491092),(23,563012080190791721),(24,8539174248718765116900146619219972),(25,1071986469458518211),(26,1896155097811550408),(28,16980582641),(29,1148557009039925429),(30,12396644407632502292552),(31,13423018121),(33,11275534473),(34,13423149193),(35,59152836476089451337989124458717167620),(36,15089778950057228369924),(37,1121499673456296093),(38,94903075195733588503248922),(40,13691617436),(42,873787398487720084),(43,13020446866),(44,869298094726267039),(45,959378883769442473),(49,1121528813467279513),(50,3800470683630199971878),(51,1540370724765311007),(52,127248814595468772606812213),(54,9150269661585676582971),(55,1153060609002537121),(56,188022998655001),(57,616566986126437288467179774121),(58,13020446739),(59,14351864154961265868804),(60,8458074317238766362678009918439428),(62,1153060609002741947),(63,1396143375027322905),(66,9445800424966601416864),(67,1053937981793280162),(68,13208985781440727531558),(69,106663500800149),(70,574473698879504697858763071641),(71,17780270328602092265278209970992627716),(73,17047437395),(74,18279075697321127576202256456255324164),(77,1144053410284773545),(80,10182836931263069331474),(81,10182981046451145187346),(83,139654688571482),(84,127254089670633744251273220),(85,42041886280968200419352229408992043111),(88,140203773485214),(89,75263934278731319051755656),(90,187473981136964),(91,139654688571475),(93,9445818464107142906029),(99,77380587516763741741351068),(100,139104932905179),(101,10604445847),(102,136905305702619),(104,1715924790651035673),(105,103373488123058029636821012),(106,139104932552885),(107,76775644937557412525260850),(108,1071985916682657967),(109,14315182367881767813124),(110,41377109999037996752905982617736036521),(111,77380661366793729494991006),(112,3615931169354604281894),(113,60755311598650549368700949),(114,1896155095730241586),(115,56631157612594),(116,93096660191328562198282260),(117,77379517465979383585308824),(118,14631469139),(119,194069507227668),(122,9372022455321128034474),(123,9445872493555957014681),(126,1736787),(127,5152348602988144963351321237954633),(128,932356736383549611),(133,7969822201690302128264),(134,69287733488145352663467617579469766662),(136,13577312605488443564077),(138,441397848157077526),(140,139651869835455),(142,986394983572717723),(143,77378373754329416634458265),(145,1153060608600187068),(148,31606021166181514233254711677000879541931026202628),(149,846782120289953243903142526980),(150,9150422798817353810002),(151,737297),(152,75263602201309745218134169),(153,9335174025162698334261),(155,1121523865665151129),(157,16711901308),(158,139652608196691),(163,28253528084),(164,136351521906729),(165,136349642924089),(166,13355938164705535516714),(169,139103321989309),(171,139654688350377),(172,9187437925391297478809),(174,9187464954135887290521),(175,139103321956533),(176,9371810783939551150250),(177,4543794605697329732208096439378056),(179,628948804481534206676654555189),(180,76776087713453984338739352),(181,16711622836),(184,23019036740),(186,129205838307517),(189,479174399413653635703151202386009968017412),(190,10625756950164884652056),(192,13356212885382383886439),(197,633893310382795284248077254808),(198,1008894837821505688),(199,1139547610761928885),(200,118761551667348),(201,1121520015763841193),(203,195720317820963),(206,139650460450867),(207,1085498367852109997),(208,2121217031292210508619400947748094243642788652831612125188),(210,15436439719),(211,309519165776071225947990573092),(214,563009333626552373),(216,31149647570151068202245448092926688120532575059972),(220,10773132750418941878306),(223,9445854485755859476633),(225,94569275629730),(226,33249260510069987303825444),(227,109411771653785653128945743),(229,15680214383551335211049),(233,1612347497383321641),(235,267897727120140612170597113742653769388235147372969988),(238,68723839246377),(239,12544929983943918395474),(240,42540001953665783239018730114767847560),(241,77380661164111953778901152),(242,41377110003993686324848177025838817433),(245,139101912670389),(246,9187564039926101622920),(248,9187564022331767832712),(249,9187523507530461880501),(250,77380661164111953040507039),(251,77077913200374232215003296),(253,53332421386265),(254,563003284097818649),(256,3800398610091699773481),(257,6653085965131176729224162281332806),(258,13825851550),(259,5030634329560156614535541486305444),(263,486442641329135657),(265,8892402623947866644649),(270,8892344063958369771673),(272,436900847008882713),(273,578493317627761946534930953163900851453958),(274,16980582619),(276,76775645036653102706933928),(277,111230547107202195578806337),(280,4058747620859897782322),(281,628943061235336305650267750568),(282,77380144655278988214927513),(283,1711507512485560445),(287,1139511872942481556),(288,3121499),(289,2194800032385321308686015562851482927395126465505192361988),(291,4612172461069321281586),(292,3434429106416450869538842444045957745015308292),(297,1080961229026320552),(304,1144037465284681753),(306,1914091971288031279),(307,8032626518523525427445013003173920),(309,1607845547023810601),(310,1585320401457127455),(311,1396255534542422078),(312,2256099855298882340245098690839372537743393281113636077574),(313,9445872512798752776298),(315,8301940162808614428822),(316,9371905355682227191832),(317,1153060608600088764),(318,186934024110280),(319,16711901396),(320,208924256993388),(321,70125077064033227263738008),(323,9408893422719886155930),(324,231),(326,130303403532450),(327,139654890078317),(328,255037108223340089959562477572),(329,140201558548671),(331,11215908654132681343016),(332,76775275858543159280541754),(333,4612172458870298001482),(334,1058449279075770522),(335,1153060608600088763),(336,7084405511049885106344),(342,28134854394218722342998023830923334404558232272900),(343,1080961229026328744),(344,1121502422638174372),(353,9445800424966601539768),(355,5192913425217062210271895998496928),(356,130305081458875),(359,1896155095730241589),(360,3925075450783760334403198868556734017143267346),(363,1333122118107602952),(364,9187464954136692695193),(365,3615931167705336840230),(368,15385557452098179080233),(375,124834799207891881519792151),(377,111234383782268798545707087),(390,89464679944441726964629529),(401,633900564306647844700418277528),(402,594281345041031379427719192712),(403,140201558532283),(404,76776087713468273090461769),(405,9187564043776003055669),(407,15121510078609214046209153087049875460),(409,140202833862830),(412,9445872508402115453085),(413,76775423657688928559104113),(415,463917496366866485),(418,138555110015085),(420,1139547610694557877),(423,196819762864175),(426,1032474637561548858545018109958),(427,69121945101762314755976554745845383172),(429,72846562326909968094437547),(444,112162871140533),(446,9335174025162698072217),(449,9445872513349985247413),(463,76775645036653104854532181),(466,14462598669197799194630),(476,77380661380303428932599994),(480,1139541563380416668),(486,96717644530288698296041501),(487,1157562006049824932),(492,68010268680583499793031353),(493,139651869827258),(506,188022797148227),(519,1603350193397932105),(522,11953868503918762827842),(525,4612194981814089457705),(527,112163609419970),(529,116561924366530),(530,139654688350388),(534,106115020071065),(539,4169428084752600703049),(545,126457663250626),(548,126034132639500296744484900),(574,193520556580895),(578,3800470672083180134425),(579,34156213174254881468973129),(592,119860593516741),(603,25692219556204164505796614),(611,72846340749793457857699976),(612,130304276013204),(613,309514632083017362537793937460),(615,3800412123638958202905),(619,309504657153562302308401020950),(624,15532464787827211018276),(629,12396716473473078771788),(636,1121499123700572329),(638,1008921229322191048),(639,1080987069898670284),(643,6973310650013450674212),(644,186922681409555),(662,1396161518982594598),(684,1558295504554115098),(693,1067470222897094829),(708,1144046262788374758),(722,1715923138833072153),(735,4371425195095786384574237888934135576293146630),(741,72846451614928575923609761),(750,195717969240100),(753,1585320401457225797),(758,3615868118959888179236),(765,970579147049783329211019296774),(782,77380587629365828529954997),(788,13577312605488510672943),(790,76775645036625613304946770),(795,1896084170183860260),(815,139104127639708),(819,138554573168874),(833,563009331411722260),(842,195720250826797),(844,1080995317913796767),(850,13577312604388932247600),(853,51682751332372),(863,68723839246356),(865,170428664864793),(876,237501088940082),(884,1116998272784769085),(899,9335137999111706812569),(902,123709756580034),(907,4169446102448839548969),(913,9445854489604955480217),(920,139104395993269),(930,14351864145614343290884),(932,14499438098204019703812),(934,14647012050793696116740),(936,14942159955973048942596),(939,27985420396),(940,1531273906789720089),(941,441399498229973028),(943,3547457),(944,227055728476210),(947,3252489),(948,14315015698961427202052),(949,14499483139698522718212),(950,14610163604140780027908),(952,14942204997467551956996),(953,1121528812863496361),(954,14351918195407746891782),(956,14610172612439680614406),(958,126034132481866612198375459),(960,1941693),(962,126037305911864475186274386),(963,3219733),(964,3252501),(966,11474127033020337799176),(970,3547417),(971,3186971),(972,15347943297296510533668),(974,233103042428978),(976,12765570287405265018909),(977,231453774987314),(978,235302065684530),(979,3514711),(982,3252517),(987,3449129),(988,3481897),(989,3547433),(990,3186987),(991,9372026979810133647430),(995,3514715),(996,11419241680769497010176800519891525851861624160262),(1002,3416373),(1003,3449141),(1006,3547445),(1009,3449143),(1013,3383611),(1014,11438098344855709638697),(1016,3383643),(1018,855786745685713044),(1023,1148557009375559868),(1024,3416411),(1025,229254751731762),(1026,3219787),(1029,3219781),(1030,3252549),(1034,9371981927317293072469),(1035,3449161),(1037,31133455799765102011908146),(1038,3187019),(1039,10625756950164750401559),(1041,1148557008972718273),(1046,14610325754071686414408),(1050,3449173),(1054,188572754493472),(1056,3449175),(1061,9408924974858399916207),(1068,3514721),(1071,3416421),(1072,3449189),(1073,255039224581416696507137130500),(1078,3449191),(1079,4058747620860099182662),(1082,4605253625684767295239665535438140985753780228),(1083,3416427),(1085,3481963),(1087,13135396890949443747880),(1091,3481969),(1092,59152836567704570843141095777907113990),(1094,227055728476213),(1095,6937317024745032777340859231633449),(1097,130857655943341),(1100,1387144423317872681),(1105,2892119),(1111,9298240007917838893258),(1117,563009331411771418),(1120,65289853509026811628535944),(1122,16712073328),(1123,1121502422705283220),(1127,1612428320011780166),(1130,131957099831405),(1132,195720318378052),(1133,1148521271623278765),(1134,75264524574546076341141640),(1135,13355951675504417628234),(1138,65289410719595254227607702),(1140,1062978717293699247),(1145,1085498367852232860),(1157,486442641329258546),(1161,76775645018611214795644986),(1163,3800470677032324612118),(1178,242661032893111665791353634836),(1207,1396151622572613654),(1216,77077323035183657678020761),(1240,15705358435),(1247,138554573144173),(1257,3121509),(1259,14462598659850004201478),(1260,1582191371073917402547305542893572),(1261,31132717844411217365565444),(1263,1711436585125814325),(1264,1711436585461358645),(1265,1148524020402397338),(1268,3383607),(1269,210470662604424519479910858758),(1272,1612350796187099174),(1273,138554573168812),(1274,1071985916615409820),(1278,1148557009241342140),(1279,11437445230550160130089),(1281,3481957),(1282,3984938122718229372978),(1284,3481959),(1285,2941239),(1286,495455339551440964),(1290,1630371791967707210),(1291,1630365194897940522),(1296,76170185867533629189955737),(1297,195720318345252),(1298,8458339264517798297546843941838887),(1300,3383655),(1301,77078356138423476800716986),(1303,196819762864207),(1304,1148557009039663285),(1305,1585329197751713869),(1306,188023401308239),(1307,13209409044480025837647),(1308,77077212291663872432586943),(1309,195719982514212),(1310,2924853),(1311,959370087072440473),(1312,3416405),(1313,9445602263834016809135),(1315,25692699203085725853958164),(1316,25692699185069677875593241),(1317,2924885),(1319,139101912703165),(1321,77380144655277889508679840),(1322,4058747620859293802546),(1324,1400655222199984169),(1325,1950086129193893913),(1326,3416445),(1328,208915598417979),(1330,77380144857966263972520112),(1334,1603350194404778020),(1336,139104396091548),(1337,2924841),(1338,196819494158374),(1339,196819964190790),(1341,77380587593332631518388400),(1344,4611956265194912890916),(1345,25502392433),(1346,190222021910554),(1347,12987016787982039982112),(1351,1711436585461358651),(1352,1612349146651181129),(1356,563009331411722281),(1357,851281496790900884),(1358,5),(1359,3383639),(1361,1603340847884443689),(1363,77380144799411770624311449),(1369,130307833209004),(1370,1153060609002741948),(1371,139104395894977),(1372,4683302148164747874172463977097869418901323780),(1373,196268530483268),(1374,486445390309769289),(1375,23958888556),(1377,563009333962121289),(1378,208915598417973),(1380,25502392427),(1383,436899197338910793),(1384,1531270608053510169),(1387,98966449619093),(1388,11806353092075854364703),(1389,188021991850009),(1390,29621708139352918277373974),(1391,1117024664688427076),(1392,441404446032224281),(1393,918840439003750548),(1398,959370086870974617),(1399,13209012797538650832934),(1400,13577312604388260913200),(1403,486442641329111076),(1406,22817710100),(1408,193520556793936),(1409,1585329197751689289),(1410,22817710148),(1411,188022797254681),(1412,13577312605488510672937),(1414,1585320401457127449),(1415,436900846404902937),(1416,89464679908407982143356936),(1417,1139541013624791229),(1421,56631157760073),(1425,196819964190755),(1427,4169446102448839475241),(1428,4612194984565418999881),(1429,1612349146651181097),(1430,197368042111044),(1431,940939010721994268070910845010),(1432,1032507282617020698194937790500),(1433,74961259993876903796998308),(1435,2892073),(1436,1387144423384981540),(1437,1612350796187099206),(1438,1071985916682657955),(1441,563003286043983904),(1442,15975132595802635272200),(1446,1711472324556046461),(1447,208915598368821),(1451,208915598811243),(1453,4058747620860099182665),(1456,1603343596931948585),(1459,104466155413658),(1460,1891580569482674205),(1467,208919893876844),(1468,13577312604387119996969),(1471,195724143591527),(1472,11363464597822077575204),(1473,441404446032314418),(1474,3984978655114875707442),(1477,77380661380308926557708457),(1481,77380661380311125581226160),(1482,923343489412317364),(1483,16980385964),(1484,16980287660),(1485,131957302050973),(1486,4612194985665668546608),(1487,196819964190758),(1491,16711630906),(1494,1058450378654703779),(1495,6288121436927327965197215597895702),(1496,1612350796187099209),(1498,1736788),(1501,1396149973305196582),(1502,139653010899039),(1503,188574633304117),(1504,3121495),(1505,23019364412),(1511,188022797328454),(1513,1058450378654703789),(1514,1153060608599883932),(1515,132507057873052),(1516,9445602264933326889115),(1517,65289410679062857581273236),(1521,9445818463007429746864),(1523,77378373745326615895974041),(1525,9335137974922652352688),(1529,188022797328406),(1531,6287802016356599351717242263961604),(1535,199567937781810),(1536,17114284090),(1537,1153060608600088769),(1541,15121652085187000624538223610226065412),(1542,139103993340097),(1543,1032507282617020698194937790505),(1544,14647124667723489001476),(1547,1657386792662081613),(1548,72845197051658138817970329),(1549,9445737374571684036767),(1550,93090424349583742737989661),(1551,34156213174254881468850217),(1552,231453775011890),(1553,1603343596663513133),(1554,1531270608053510173),(1555,188022797279254),(1559,16644915299),(1561,208915598417965),(1568,188022796804115),(1571,1603350193733214249),(1574,130857723322443),(1577,2892123),(1578,15495544278082228994074),(1579,188022797279302),(1580,12483723315),(1584,1121528811856863385),(1585,17047691366),(1587,1153058409375531061),(1588,37782916796570231655276576),(1589,1711436585461260333),(1595,77379554490087314904653984),(1596,1878059875398467634),(1597,170980635459634),(1600,1603343596932210761),(1606,99517682000020),(1609,1342130966160039973),(1610,77379554359468630784540825),(1612,1558297154224300058),(1618,1459212463790161989),(1619,139652205445189),(1621,7890624882221308542129837755727878),(1622,96718677547953526690521113),(1623,1121499673456353444),(1627,76776087785532469500395688),(1628,209463542431794),(1629,103366643761309),(1632,1724175665335251888982071854546948),(1634,76169411041232688092774554),(1635,139650863153215),(1639,554662426678488025538321612936),(1642,89464679908407982143356964),(1649,1080995314088116392),(1650,869299194237984938),(1652,1144042955796766823),(1654,11474437796240113967145),(1655,463922444169166901),(1657,9187564034978299257016),(1662,186923084324884),(1663,1139513522209980564),(1664,188022797279257),(1674,1540281106044280857),(1675,188022998655046),(1676,1540287703919845449),(1679,1585320401457127453),(1681,188186834760201105790816354310),(1689,8043739782374401204373),(1692,139104395993275),(1696,136901614280841),(1698,1148547663123669167),(1699,918837140670292132),(1701,954870333856481429),(1702,1630365194897940554),(1703,1139515171880214698),(1705,77380144857966264442167465),(1706,8781713157805858996423),(1707,70126184012814281074090120),(1708,7969822190145497145480),(1709,3615931167705135464473),(1710,4612194981814492168239),(1711,2924887),(1714,68727060840516),(1715,14462751801482010001480),(1717,1711436585125814331),(1721,103366442524709),(1725,959372836119945369),(1726,188572821504050),(1727,1396146674367512598),(1729,1071986469458370723),(1730,11476992165),(1731,13171245517045613633572),(1733,9187564043775398912153),(1735,1616823056108666902),(1736,15348114446727740964889),(1737,1711436585125765173),(1738,815244452293714068),(1739,959366237774971033),(1741,1387177409069359140),(1742,1396148323836280854),(1744,12544632748019657908275),(1750,17115798354630369074304859490714959876),(1751,4169446102448839639090),(1754,131956429430987),(1756,68727060881476),(1757,195720318345284),(1760,116558635663509),(1762,12148048029),(1763,3800470677031989239849),(1764,563009333626552370),(1765,563009333626576946),(1769,59380540809289),(1770,495455339551563849),(1774,13356212885382383886434),(1775,864788446912536744),(1781,77380144848943669944123561),(1785,96718677764131257546375213),(1793,15101239468),(1799,14698586284),(1801,139102516650171),(1803,139101912670395),(1808,1153060609002741941),(1810,1085497818096607445),(1811,1139547610694721729),(1812,3568273055513280451850332952877958728884731908),(1815,112163139592373),(1819,56826302738952798155849876),(1823,16711991398),(1825,1541591888941272553707278082113540),(1828,9445818463005819003055),(1832,1148557009375371445),(1834,14314961658515886014504),(1835,6936804533563641110676),(1836,3800398608442230980633),(1838,72846082666532455566549145),(1845,626469599635503999223128817820),(1847,186934024110148),(1858,1144037463138140328),(1860,105563922063512),(1864,8892344075503443386521),(1869,1612350796187099177),(1872,846776247090618516),(1878,441399498229973042),(1879,918840439003709588),(1880,4612172441275964235802),(1897,136352328220729),(1904,196819494387719),(1911,633893007081312119729128022171),(1913,441404446032314427),(1927,959372836052836505),(1928,1121524412467937428),(1929,76775645018617813073723452),(1935,842268249215500451),(1939,5192893616666457123424463413010607),(1943,9445818463006825767088),(1950,77380144655278989490118816),(1958,8670956115125022998715),(1968,77379554359467530467483801),(1970,842274297536159913),(1973,22818234453),(1974,1071985916615434396),(1980,633893007081312119729866277033),(1989,7220805245081456353340006162628614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a052c0a500ad 0x44c02b4117822e 0x44e346863080af 0x307a090c5e1038d) (w 0x176417941c78bb2 0xc2615984d685e7 0x792018c3030061 0x6409441e598c2)) (q (w 0x75e77081d68253 0x192035c06b0361 0x142c57040658bb2 0xae404b82d48363) (w 0x290403c8cfc85ab 0x19643328ab280f3 0xaac27d86150da2 0x424029847a863f))) (q (q (w 0x14142ab85550006 0x2de46568e288007 0x1314134877480a7 0x2e5c7b6812284d3) (w 0x2e2a19ec67f0afe 0x2a0a1a8c4fb0c2a 0x1872068c59301a2 0x4ac17a43598e5a)) (q (w 0x5600a827a85eb 0x9ee2c9883d1a31 0x362a1b4c8a31a31 0x2d14433436d8a86) (w 0xe362138d16870f 0x8d60c4873d0469 0xcca1c8cba712d9 0x7d21c9ce5d1096)))) (q (q (q (w 0xccc38c41f58306 0xe5e25484fc872b 0x16c57181430b1d 0xeae3938b928753) (w 0xeb62858bbf0a5d 0x37aa1dac4f30755 0xeee39e82ab09f6 0xa3c37a86db0689)) (q (w 0x1b6c14743c38dea 0xb843f0428f868a 0x58e18a8162868b 0x17ea1e2c1d501c1) (w 0xbc4a343cb8cf2 0x26e46538db8805f 0xbc4e343d5939a 0x1de2017c9cd1306))) (q (q (w 0x8a1ebc59d0b3e 0x1b6c67443dd8e5a 0xf7e36e88c51c7e 0x14da0b8c17118ad) (w 0xacc06b43e1884e 0x7cc107895c81af 0x176c0c98545128e 0x83c1ac895c87c7)) (q (w 0x176c4e3863d128e 0x185c40a43599382 0xf7c31e83590c1a 0x26e21acc9c1138e) (w 0xf964c986dd1baa 0xf7c1ac863d07c6 0xf921acc9c1138e 0x27044e3863d07be))))) (q (q (q (q (w 0x257406a822887c7 0xf8c36e81330136 0x4ce28a813d06b2 0xf8e64084111575) (w 0x264c30586170675 0xcee4e080d507c6 0x182c30b862d1371 0x35c4e383590676)) (q (w 0x27044e3833b12ba 0x4f409983590a2a 0x145411b813b139a 0x1c5c06a8ba681af) (w 0x2d5c09d41338c5a 0x273209dc9c1138e 0xe7a19dc9c716ae 0x35431643598dba))) (q (q (w 0x8a609e89b90452 0x8a4397861d0c59 0x1b744dc83590136 0x251a114c515027a) (w 0x4ce4e089c70266 0x35c09d82290675 0x2ef45ad40d79382 0x4ee04d89930126)) (q (w 0x89404981e70265 0x4ec4a341339372 0x1b744dc85e10266 0x4ce4e083df044a) (w 0x4cc4e68a83138d 0x4ee36e89128267 0x4cc06b85791341 0x35c11b89cc81af)))) (q (q (q (w 0x16c0278e0281af 0x66415f8046809f 0x269c0728477047a 0x33450a814d14da) (w 0x251c04d89cd137e 0x17845d88e9b1326 0x271c1ef86dd1372 0x218446888f91382)) (q (w 0x22a443d88a710da 0x2c244c1404781ae 0x1b740f0405b938e 0x18442a280d78086) (w 0x5aa099c4fb0e6e 0x184437981330e46 0x1092099c7370a8a 0x1b6c2a286f30e46))) (q (q (w 0x35e2a280d702d7 0x27cc386848f1125 0x78627784f50cce 0x7860f085790049) (w 0x12c1468d4b05c5 0x8963c080130832 0x48c211856b13e5 0x1b6c11281e10b12)) (q (w 0x78636e878109ea 0x199c44980f5196d 0xb8c1288d4b0af2 0x1b6c025828d00a2) (w 0x110c20180130f02 0x1b7419181e108d6 0x13bc27a85450266 0x12e0b5804301ae)))))) (q (q (q (q (q (w 0x355431884a108d5 0xde46a088e90d36 0x1b6c0238cb7084a 0x13bc27a86f30266) (w 0x151436e804b01ae 0x35c2b2802681af 0x63c21240d78dba 0x1b6c379804b01ae)) (q (w 0x24c100404b8a8a 0xbc396829f174e 0x26e44a38983008e 0x1b6c4ae80d78db6) (w 0x33b403f41338266 0x754162819d174e 0x8ca0b5c94705fa 0x3240238c0d01ae))) (q (q (w 0xb140b589cd0072 0xf7402340d78be2 0xb14489416b8072 0x109c26741e1939a) (w 0x184419581ed1342 0x35c196816b03c2 0x24c402189470be2 0x12c0f9813712ba)) (q (w 0x12e36e89b90a8a 0x251c4e6841b03c1 0x30344e386dd1372 0x35e0258611008e) (w 0x3241ee81330465 0x1b7416280d7005e 0x3260258611008e 0x21843af8cad1111)))) (q (q (q (w 0x22b4209840d057e 0xa046b28dc9114e 0x176448a88f9027a 0xc0414a89cd0c96) (w 0x120c20240d79342 0x1efc0528407084e 0x9c06b89311aca 0x271c4dc89470bb2)) (q (w 0x8bc2bb89cd008e 0x351c16e814113ea 0x19c40d486eb1e22 0x32dc18081c7034e) (w 0x1b744dc81d51306 0xe0c4e6864b128e 0x271c064895d008e 0x34ca06bc04b0c22))) (q (q (w 0x1640c48dc10aca 0xb1c6c288c7068e 0x16618982b106de 0x1f8440185650125) (w 0x1fe0df893100fe 0x21741a58d7314d9 0x3943b088a70dfe 0xaec03f8027027a)) (q (w 0x35c1898059174e 0x7541c189cd0c96 0x271c02380c912ba 0x251c2ec804b0c22) (w 0xf42025c6dd1372 0x1dac0b783670602 0xf4414882b0eea 0x1ab411586790936))))) (q (q (q (q (w 0x22b4443875f00b6 0x245446888f91152 0xa544e6864b1372 0xf64a389c71306) (w 0xf437c834b079d 0x29b462385e90352 0x27344e3864b0bb2 0x25744a385b7088a)) (q (w 0x1cdc396873b005e 0x2afc36e89b90096 0x271c39689cd0c96 0x1efa017c04b0e6e) (w 0x264c36e89b9085e 0x13201ec69f005e 0x207c11c81270432 0x5043cf87c5071e))) (q (q (w 0x5b407887450ea2 0x7441e480b90186 0x1524663896f039a 0x177418681e91262) (w 0x1ee44f487eb0ff6 0x1f643e987d51406 0xa540da83071132 0x2e9c4c1834b12ba)) (q (w 0xf7460681230706 0x23e401e89cd0e5a 0x251c02285b711a2 0x11c310802f1326) (w 0x1b5452d403d8d3e 0x75456d8917108e 0x1212025c0bd085e 0x13602586d30dae)))) (q (q (q (w 0x26e202cc53b0165 0x24c402dc6dd009a 0x329c59688ce80ff 0xbc4c989b9085e) (w 0x1b744d08027027a 0x21ac3ea8d9a8167 0x24c402c88cf1306 0x25740da842f00b6)) (q (w 0x26e401c89cd008a 0xf44e380b30dba 0xf60178993128e 0xf40ac804d1261) (w 0x264c05986dd1372 0x2572017c947005e 0x2a1c4e3403d969e 0xb843cc404d935e))) (q (q (w 0x1660ea82fd036a 0x269c68c8079107d 0x234447c89b9004e 0xe44e689a1122a) (w 0xbc4d7805b8dba 0x3fc4dc40b39326 0x2b3c05340c99342 0x264c05989c709ca)) (q (w 0x2684067802f135e 0x3a14196813a814f 0x29c0ac8e27139a 0x26e2059c047005e) (w 0x260c14a86dd00b2 0x251c2a189c70166 0x2ce053815912ba 0x27340b381dd1305))))))) (q (q (q (q (q (q (w 0x257417e80b30072 0x1fc4a380a702b2 0x318a03fc9471326 0xdbc5d340a7885e) (w 0x29044018ae11b42 0x9c48b8bbd1b22 0xc4c4dc89a101fa 0x169454140b3817a)) (q (w 0x7c17a40d7977a 0x3c651489e9153e 0x6a416e856d1c5d 0x35c078885d14da) (w 0x271c0238349139a 0x754059853f19e6 0x23444988305017a 0x1fc01789af122a))) (q (q (w 0xc4c4dc85d9128e 0x192c45086f68167 0xa4415e876081af 0x176407880210186) (w 0x23444f4852d153e 0x24a07fc9af122a 0x372c3b089a105b2 0x3fc173812a8247)) (q (w 0x48c54f891511a2 0x273463089c70c96 0x2e7c33c89af0bb2 0x271c06b8a290bf2) (w 0x31840238349139a 0x1fc4dc85d90166 0x26e44a381d5005e 0x35e31b88a68167)))) (q (q (q (w 0x3fe49882611305 0x354055834b1e25 0x2cc4dc802f0072 0x14a055c07f0a7e) (w 0x22043fc81b30cf2 0x192c07881a7038e 0x2f418081d5052a 0x5841ad8e0e80a7)) (q (w 0x46426a83790542 0x355c236841d00c2 0x1844013853f11ba 0x87c08d820481e3) (w 0x4661a083431c1e 0xbdc3f388590b85 0x13c41bc81190732 0x271c07884db09ee))) (q (q (w 0x2ac4e6816900a6 0x5e405e80ff004e 0x234447c80431262 0x1fc01789af122a) (w 0x251c18089b903aa 0x28fa029c0b31306 0x9c70780af1536 0x10741bc40ab8632)) (q (w 0x3c60578a3f0a52 0x1ac0b681df01e5 0x347c2de80b90186 0x21540338c271602) (w 0x19e4d088d1107e 0x2e9c07889a10f0a 0x17644d789cd078a 0xc642a589830602))))) (q (q (q (q (w 0x1ae0498bbd134e 0x1ac06a80e1174d 0xbc02980ab0126 0x26e40ea85d900fe) (w 0x2cc4c189470602 0x3444d340538dba 0x1f5c15684e080d7 0x229c32b82b9056e)) (q (w 0xd8c5628a991502 0x90a055c1b5060e 0x280c3dc879501a6 0x2da421a8a29153e) (w 0x20ec41a8413081a 0xae43558831106e 0x2743ac875b177a 0x3184498830b1492))) (q (q (w 0x4f44d385d9036a 0x26bc01380ab1306 0x234448a89b91342 0x35c541409d91f2) (w 0x2cc04e89c68167 0x2caa04ec9b9036a 0x1ecc0f4886b0d46 0xacc0ea8449041e)) (q (w 0x26e42ec81b5111a 0x2744e68039138e 0x9c09e802f00fe 0x14c4ae86dd1342) (w 0x14c4ae82fd128e 0x1ce4633402f928e 0x364c14c409d8c22 0x192c5368a031152)))) (q (q (q (w 0x1b744dc8947036a 0xbc29f809d138e 0x34603f805312ba 0x11c0688e271399) (w 0x14fc029895d013a 0x16204ec07f005e 0x14c4ae89c7052a 0x14fc36e89b9128e)) (q (w 0x2744c1807f005e 0xdc213846a80b3 0x1ee450482d7119e 0x366c2f687d9080e) (w 0x26e42ec8947036a 0xe430889cd06c6 0x14fc04e898300b2 0x14c4ae86dd005e))) (q (q (w 0xf44b8402f80fe 0x14a40ba841e807b 0x1662cb826c80a7 0x16ea03fc36b0e01) (w 0xba04ec4df0b2a 0xfc26340d182ae 0x2bba069c61302ba 0x2f410581c91b1e)) (q (w 0x356498803f05fe 0x21ac04887d501d1 0x19c407a8a9100a6 0xf44e0819f044e) (w 0x260c45382fb1592 0x3542a1836d00d2 0x264c06880d312ba 0x15b401c89cd0c26)))))) (q (q (q (q (q (w 0x17640178e0f054e 0x35fa029c0011372 0x8340e480370f1a 0x106408e81bb1e3e) (w 0xe646628ad70a52 0x25c427c895d0612 0x2f418181fd02f2 0x273430981e51262)) (q (w 0x1dcc4c189af054e 0x401c802f0a7e 0x4707856501a2 0x9fc36e857100a6) (w 0x1f8c4438270806f 0x137c27183a310c2 0xc2445388a90132 0x25744ef868318d2))) (q (q (w 0x2f40fe897109f2 0x8e401781e711f2 0x260c0bc83030c96 0x271c49889af139a) (w 0x2ca42cd87c880a7 0x139424386790cee 0x1f8c5d78a6c80d3 0x9a472a409990c2)) (q (w 0x1a9c356859b0cf2 0xa5c35440d38b76 0x1f943e6867104ca 0x1584137876b115e) (w 0x34c1a3839909c6 0x1fc1a582271e9a 0x22144538701007a 0xacc17f809910ae)))) (q (q (q (w 0x264c30b83a912ba 0xc7415280bd00d2 0x26e42ec8053077e 0x154c09789310dba) (w 0x3340f388d111f2 0x383c11c856d005e 0x27343258565135e 0xdc4e3827f0ade)) (q (w 0x184192403d8002 0x14e30b8041011a 0x14c4c984e501a5 0x271c01781e711f2) (w 0xa944c189b9135e 0x221445389df1306 0x8e42a9812f10ae 0x273432585651c1e))) (q (q (w 0x5744ae85430ade 0xbc13f803d0dba 0x1a60008037138e 0x724272842f0405) (w 0xa940298aef1326 0x14a404886831306 0x36ec53684070352 0x1a4430881710da)) (q (w 0x1b744ae89b90bb2 0xf40ae85430642 0x15944e689af0c96 0x271c13f856f1c1e) (w 0xde000802f006e 0x2d3a01ec6db1229 0x17406f405394ba 0xfbc1578ce300c2))))) (q (q (q (q (w 0x23c446589d880bb 0x2c0c02d88c480d3 0x1534067827f134e 0x215a02dc993135e) (w 0x1aa01ac05b006a 0x368202dc9a1004e 0x25c4520880306de 0x2ef40388ae1107e)) (q (w 0x26e401385d9134e 0x3f44d089af0dba 0x1ae017831d1262 0x1fe4dc85d91119) (w 0x2b4441886dd01fa 0x3f44d0806b12ba 0x1ae01a854b1262 0x1ac36e802701fd))) (q (q (w 0x269a01ac0350a96 0x14fc4c9827b006e 0x24c44c181791372 0x1ae4d780350a86) (w 0x2ef468c88a30099 0xca2026c9af134e 0x389c4e6864b006e 0x14fc4c989c7008e)) (q (w 0x37204cc06b006a 0xaac0f88073050a 0xbc035831d0132 0xd429f8543007e) (w 0x1dcc07f40358dba 0x2572035c02f006a 0x24403580af0d7e 0xd43b98983139a)))) (q (q (q (w 0x2572039c039005e 0x29c0a283ad05be 0x79425689930b16 0x1b741908bbd0a52) (w 0x1dcc4c189cd0c26 0xe44d3802f006a 0xdc035803700e6 0x136c098827c80d7)) (q (w 0x26bc7378b01080e 0xbc035827f134e 0x21644538835006a 0x273456280739156) (w 0xbc01c87731306 0x29840334099806a 0x25745de807300f2 0x23e448a80cf0132))) (q (q (w 0x260c4e689af11a2 0xe40ab89a10ee6 0xbc13f813d134e 0x9fc07f806b006a) (w 0xd4017877300d6 0x264c21b89b880cf 0x26bc01786170c1a 0x2732035c067138e)) (q (w 0x3244c9809b00b6 0xbc4d78067138e 0x51a02dc6dd1262 0x2cc6b288a7096e) (w 0x244ae85d91506 0x264c04d89cd0e82 0x2ef403586f30192 0x19c4e388f9122a)))))))) (q (q (q (q (q (q (q (w 0x26bc01a827f1342 0x26e4017805b0642 0x1dc40440358dba 0x35941fb8ca50336) (w 0x2ef4059829b1b92 0xdc4d380930652 0x234447c89cd0c96 0x26e42ec80350a2a)) (q (w 0x88a02dc067138e 0x5e442186790cee 0x13468c886f02e6 0x24544d38093177a) (w 0x26bc272898311f2 0x264c01b842f138e 0x176402d809b1c4e 0x19c023802f03ce))) (q (q (w 0xd636e89b9006a 0xb3c45340378aca 0x1cec4e6898313be 0x1362ec80350e5a) (w 0x16e4f08f611305 0x1e0449889cd04ae 0x1e9c56d85791c06 0x223415988a10f4a)) (q (w 0x18ec01a802f009a 0x19e4dc85d9085e 0x17ac56d81a904f1 0x1d843d2885d0f4e) (w 0x5ac27c89f280d7 0xbc03582bb12e2 0x1764217863b006a 0x6a41a58cae80e7)))) (q (q (q (w 0x217445085eb0df2 0x257403989b880ef 0xdc4e3809300ce 0x1bca033c6dd1326) (w 0xbc39b861301a2 0x380a039c0350a76 0x1ac15d897109f2 0xbc0c789cd0c96)) (q (w 0xdc049803500ce 0x1cc4e38993085e 0x1ae36e89b90bb2 0x2734127824b00b5) (w 0x2b6c49885791c06 0x1e9433887a70c66 0x223415988a114aa 0x10bc2ec806b12ba))) (q (q (w 0xbc36e80931372 0x11c03389c71326 0x16e01b803500e6 0x1ac325804d12b9) (w 0x1cb44e686dd1372 0xdc03989c700b6 0x289441f4037806a 0xfc05e8adb122e)) (q (w 0x17644c9842f1262 0xdf41ea89c6809b 0xd4017804d00c6 0xdc07e80d11342) (w 0x374a026c6dd1372 0x1a84502405b8c96 0xe0c0ce881b14aa 0x11c02d89cd07ba))))) (q (q (q (q (w 0x13430986e3138e 0x26e401385d9134e 0xd401786dd01fa 0xdc65389a11326) (w 0xbcc23d829a804f 0x1d34443882107ae 0xaf4209840d1152 0x359437b801f057e)) (q (w 0x269c03b8a290ec2 0x24544d0827f016e 0x192c2ec88d111f2 0x26e44e3809b139a) (w 0x1cdc02386210dba 0x15144ae83170de6 0xd401780270c2e 0x24c44f486c2806f))) (q (q (w 0x7044b88d9700ee 0x192c01b8e031eca 0x26e439b85d9138e 0x257418b86dd0de6) (w 0x64c4c186170a8a 0x9c04d89cd006a 0x15940724037805e 0xdc15989df114e)) (q (w 0x192c01a81931306 0x176404d89cd138e 0xbc03986dd1372 0x1b7403f4047804e) (w 0x11c05b86fb1142 0x260c4e6803706c6 0xd401381930136 0x19543b84027805e)))) (q (q (q (w 0xbe37d86f706ce 0x243a01ac4a30c61 0x7047014037807a 0x7da023cd97007b) (w 0x136393838500de 0x142031c31b1929 0xb24384405780ae 0xc6c60c406786ea)) (q (w 0x380c152811e80d7 0x62413b8d5902ca 0x1aa037c0410636 0x1e040fa406b8556) (w 0xeec1558689040a 0x185427d8b8b0426 0x1de413847a80e7 0xd203fc6151aa5))) (q (q (w 0x272c52786590cfe 0x196439987090072 0x43c24180508073 0x24e1178227022e) (w 0x24c32f89fd0c61 0xedc1a08343021e 0xb42ec89168133 0x239c285802b0052)) (q (w 0xa400088f88053 0xa436e88ea8053 0xdbc0f1402991e2 0xb613a82528057) (w 0x4400780a51c6d 0x2f641f5817f0552 0xdbc4f183af0056 0xae39380010622)))))) (q (q (q (q (q (w 0x31a04dc2bb12d9 0x250a053c37b1976 0x26d44b6897f1b8e 0x3264308a3a816f) (w 0x276a066c03710c5 0xdc3b440d1806e 0x35601b876a81a7 0x12206bc0370ed9)) (q (w 0xa43ba4049806e 0xdc3bc40dd806e 0xdc4eb40df8052 0xa43a240e58052) (w 0x3c6014874c81d3 0x3ce01480371815 0x3d601b80291571 0x1a07fc0290e91))) (q (q (w 0xa43a840078052 0x45e01b8290821f 0x46601b80291955 0x46e01b80290485) (w 0x476014803713d5 0x48e01480371a45 0x21d2093c0291821 0x36b2095c029006e)) (q (w 0xcba097c0370052 0xe92098c029006e 0x16fa099c0370052 0x25209bc029006e) (w 0x3e2a04ac0370052 0x2a209dc0370052 0xdc0eb40a98052 0x5060148248827b)))) (q (q (q (w 0x4320a3c03717ed 0x390a086c0370052 0xdc0184157806e 0xa401b8cc08063) (w 0x57601b835682b3 0x586014803706a9 0x4a206dc03701b5 0x23a094c029006e)) (q (w 0x682047c0370052 0xf2a0b2c029006e 0x2aa0b3c029006e 0x1e2055c0370052) (w 0xf5a03cc029006e 0x1a2014c029006e 0xdc0174069806e 0xde06e80d2805f))) (q (q (w 0xf320b4c0e901a5 0x12403b416b86c2 0x2bc0c88a2080ef 0x1b6c013416f9e1e) (w 0x63e177853282eb 0x19e39083af00cd 0x26920a4c1491285 0x26b44e585930002)) (q (w 0x64e04d87608323 0x293a060c0c101d1 0x3920cdc7090b02 0x97c5cc419d900a) (w 0x69e18a8e568343 0x6ee0578b990e0a 0x11ea0dfc39d011d 0xda4581419d833a))))) (q (q (q (q (w 0x75e400883e8383 0x1b5c5148a9f031d 0x57e0af8bd4831f 0x263a0efc143047d) (w 0x7864a1892f0096 0x6442ec8399025d 0x2b8c4da82f900ba 0x12c446586df05be)) (q (w 0x300c4ce87090cc2 0x278c04d813f181a 0x1c845ea81430272 0x20c4284813a80bb) (w 0x2674282819310ba 0x26d42ec8001134a 0x78c1d7834283c7 0x4e402e89590dbe))) (q (q (w 0x18ec6018bd5024a 0x1c6202ec7210e12 0x2a8a0f1c6991836 0x63418d894304d6) (w 0x19ac12b808503c6 0x19cc2f0863b1736 0x12c44de89c3136a 0x1c20c6c7210586)) (q (w 0x250c59588710f4e 0x2564188830f125e 0x44d289ad031a 0x270c4da86730bc2) (w 0x63639082c3137a 0x24bc04a859f15c1 0x3b403381891802 0x15e411c8085133a)))) (q (q (q (w 0x1c84465818d172e 0x178400089a50c76 0x26f44e189b50ce6 0x237c2388a38810b) (w 0x1e74277842710f6 0x2814282898f1b5e 0x26942bc8333133a 0x26f44e185e10002)) (q (w 0x26c4da82930762 0x6440d84095875e 0x178400089a5125e 0xebc4b689bd136a) (w 0x18ec02e8085012a 0x51a076c7210e12 0x10cc3f080f50596 0x36bc63c87a31446))) (q (q (w 0x2e6c06380f712b2 0xa4c259809b0732 0x142c095885d01da 0x270c3398001134a) (w 0x26d42f083af12da 0x21404a8191137a 0x1c84384863b00ba 0x37a02ec6df1196)) (q (w 0x3641ca40858ece 0x1aa40b28ca4812b 0x19cc46f814d182e 0x37e003880e81b3) (w 0x10418a810b02c5 0x3de2c18a7081db 0x42e4118e271395 0x29d208fc3b3023d))))))) (q (q (q (q (q (q (w 0x4ae08a886b05d6 0x58e04b809f02d1 0x1d7c4478ad90109 0x21c443987a70f76) (w 0xd144ff418d8602 0x104c58241b18566 0xb54612811a83c7 0x1f7441884130042)) (q (w 0x1ed441f886b1406 0x1b643b08ead086a 0x33bc0da88030f3a 0x8615980e70bb2) (w 0x229c5b48c6b02f5 0x8617e802082f7 0x7963198ddf0d99 0x3d820f6c1771685))) (q (q (w 0xc6c5f341f18556 0x60c1da820483e7 0xccc70185d70552 0x60e27d85391096) (w 0x8141e987810755 0x26d20fac3b10766 0x5d44da41f78db6 0x76c1d082f083fb)) (q (w 0x26742828c788403 0x371418a8d848407 0x1ffc0638707014e 0xf02053c00106f6) (w 0x6c44a140c78cfe 0x1b3427e84610c2a 0x29643f641b18d92 0x72428580e08417)))) (q (q (q (w 0x25fc1058943040e 0x3b4c00089a512b2 0x81c118898e840f 0x44d281b10ce2) (w 0x1b7c4da8959056a 0x25fc1cd8e211da6 0x81e7978a2a8363 0x3d43d081bf0aa9)) (q (w 0x6fe3d287a30f8e 0x26f42f082070361 0x96436f89b5018e 0x3dc5cc8255049e) (w 0x384c4b68b950b06 0x1e8c07a40c79c42 0x29744008b2e81eb 0xe8c07240f78da6))) (q (q (w 0x81e06181168363 0x82e2f582cb0df1 0x24076c54101d9 0x15dc7178d7a841b) (w 0xaac18783ea8427 0x120408080568433 0x8b41138093040a 0x1c64793839480af)) (q (w 0x15c31840938e7a 0xb7c18781c280af 0x23ca080c36f05c6 0x385c1bf81c38946) (w 0x87e33f86590ffe 0x88e1a082271731 0x105203ec71d00f9 0x2bc75042258bc6))))) (q (q (q (q (w 0x29e38e80a68453 0x359a115c1751349 0x19d4314422d81aa 0x11dc2398168845f) (w 0x9e01389ca82d3 0xad408287a318a9 0x8c60658054820b 0x8ce2858d7d0a61)) (q (w 0x8de1fb849905a1 0x2a3a043c1a3010d 0x8aa0d1c5d91972 0x142c5c1423d8002) (w 0x6742aa423f885e 0x1f1c209801f13e2 0x3ab406282eb10d6 0x8cc40187a5025e))) (q (q (w 0x2b72073c0e70bb2 0x40c0b4419d8576 0x232c4b689bd020e 0x1a2c102410782ea) (w 0xaac0498f788487 0x24e39383af06e6 0xe5204ac7250129 0x15c31942498e52)) (q (w 0x142c0c8855480af 0x92e0ba80010456 0xfbc3c085c51095 0xe5400285cb0546) (w 0x1542002c7250cfe 0x175c0fa8e0303e2 0xed45eb865d030e 0x1c9438a80730556)))) (q (q (q (w 0x5d4002829309e6 0x263c6e9899c830f 0x18ec70181f182ea 0x1c9430f86c70176) (w 0x7dc14984f30cfe 0x5d40c380050dbe 0x24bc1828e588177 0x3f40ba809b1286)) (q (w 0x3a440c383af0732 0x1c5436f81f70176 0x38940c14005800a 0x1639280bb000a) (w 0x19fc00081c30b19 0x267419f89588177 0x18540fc8d95131e 0x1b3436381e50196))) (q (q (w 0x17c244862f00aa 0xa740a180fd00c2 0x2ec09c8145068e 0x34e433f819f1c06) (w 0x169c39280050772 0x8c202ac17509e6 0x18ec0f88aa70872 0xa7402a863109b2)) (q (w 0x50c09f8139028a 0x13cc02f8e030176 0x169c1dc819f1a72 0x15633f80050e4a) (w 0x17e0ba806d12d9 0x176404d8d5b125d 0x25fa030c50b02ea 0x184036c1750296)))))) (q (q (q (q (q (w 0x1764401812a80c3 0x26c4c7850b085e 0x2ee0ba80010456 0x1ef40748c930bb9) (w 0x5f411d83c88197 0x40c065879f01a6 0x1fbc2078335066e 0x31406187fb10ba)) (q (w 0x1d843d181db03b2 0x176416d819d1006 0x25b44e4850b06a6 0x232c04d898f12fe) (w 0x18406785b70176 0x18840ba80010456 0x1042a38d5680c3 0x1f84361892f0c2a))) (q (q (w 0x142c2ec8803016e 0x13ec04d897f12da 0x154193833d00c2 0x1c94000822b0be2) (w 0x1560ba8399000a 0x15405dc6df1369 0x1c9419e405582ea 0x1841a880b68197)) (q (w 0x25b4285839b0bb2 0x7f41ca80010456 0x32c02a80950dbe 0x5d433f8725000a) (w 0x160ba800512fe 0x3dc37d83311005 0x156400855714ba 0x40402b813517ad)))) (q (q (q (w 0x67c1d78b3d13c6 0x8b42dd40618cfe 0x1c2401a81ea812b 0x2de32c871d0cfe) (w 0x87c33f81451cd5 0xd452740b7816e 0x19fc32c87ff016e 0x1f1c626824a806b)) (q (w 0x19fc002809b0f4a 0x1764000822b0a16 0x2de0ba86df136a 0x11c43d287c70aa9) (w 0x1844ac86310566 0x142c00281910cfe 0x26d42ec80010456 0x2dc0ba897f0dbe))) (q (q (w 0x32e0ba812c816f 0x24c4ac820f1285 0x18ec5eb80cb00c2 0x26d428585d9016e) (w 0x8ac4bf89c90dbe 0x5d401a867f0002 0x64411b85e880c3 0x4943108175135a)) (q (w 0x229c430832d17ae 0x20c12588ab10b2 0x22843f881910aae 0x46e4822b0dee) (w 0x272431d800500c2 0x99a041c175006a 0x6bc0db8179024e 0x3b4c0ee8d9b0282))))) (q (q (q (q (w 0x232c1df86e912b2 0x144428985050dae 0x142c115409382ea 0x176405d40b78002) (w 0x20e0ba80b70106 0x372205bc1751359 0x26c2ec80bb8a16 0x20c0ba89c9136a)) (q (w 0x411580350c76 0x90453040838dbe 0x5d44e4896d0496 0x49c0bb82668197) (w 0x1e8c0d781b70126 0x232c76982b31672 0x1f5c4ac89b50bb2 0xefc37486fb114e))) (q (q (w 0x1f1c2ab409382ea 0x142c0408c410f4a 0x274c623408197e6 0x32442b40f79866) (w 0x8b440685bb082a 0x16ea064c12301ae 0x1d5c14d8855092e 0xd9c0f641038caa)) (q (w 0x28ec6af8a34824b 0x73c03284150192 0x2034285812301e2 0x11f4084406581ae) (w 0x200442b8a610aae 0x345c41f884114ba 0x34c3cb80650866 0x142c08180f7024a)))) (q (q (q (w 0x20fc02a896c80cb 0x19403a80811b06 0x5d428585d91196 0x26b44e481911286) (w 0x411581fd0a2a 0x2f0c68c405582ea 0x834114898f0696 0x24ba032c175135a)) (q (w 0x26b44e4806503f6 0xe8417b406582ea 0x19402a4081819a 0x7f4041867f0d3e) (w 0x1401a80610dbe 0x24a02ac0010456 0x1ba437d88ad0ebe 0xefc34f89ad1392))) (q (q (w 0x1401a80610dbe 0x79c02a80010456 0x7744ac406582ea 0x15403289c91286) (w 0x1560ba803500c2 0x15c19388ab1699 0x272412580cb0f8e 0x18c424484710026)) (q (w 0x19fc02a801382ea 0x20c01a800500c2 0x2c34629800280ab 0x3458280a1081a) (w 0x5d44ce8191135a 0x215451b80948007 0x20c45208a29153e 0xe446c180750006))))))))) (q (q (q (q (q (q (q (q (w 0x132c3cb881d0f12 0x2ac07b80d301ae 0x40c2ec81251636 0x644009899d1286) (w 0x232c4d689c9136a 0x3f4000822b0c42 0x30cc116400382ea 0x21544538a350b76)) (q (w 0x20c45208835153e 0x20fc1c68468801b 0x136c49780790082 0x5d446585bb161a) (w 0x30cc03b824a8027 0x210452e8801146a 0x1034009885710aa 0x263c30a800d160a))) (q (q (w 0x267408181251636 0x26b44e489b50322 0x4115869f1196 0x2c12009c17501fa) (w 0x4940818407001a 0x6444ce80131636 0x232c4d689c9136a 0x1b7c02a80fd0006)) (q (w 0x1401a80610106 0x1a7c000822b0cfe 0x9c000c1750c42 0x160ba86188007) (w 0x24ba006c1750dc1 0x5d44ac401382ea 0x1560ba898e806b 0x270a02bc1751391)))) (q (q (q (w 0x5d44de406182ea 0x1d60ba874280cb 0x250a03bc17512fd 0x5d4139407982ea) (w 0x24e0ba8b328107 0x22204ac17515bd 0x5d4617408982ea 0x1a60ba80688143)) (q (w 0x78204dc1750135 0x5d40c940ab82ea 0x1760ba805c8193 0x522065c1750321) (w 0x5d476940cd82ea 0x3de0ba820281af 0x16f2063c175018d 0x1cd418f40fd878e))) (q (q (w 0x1ce39380728207 0x56200dc01b02ad 0x183c005401d803a 0x6600c81628017) (w 0x81a084c31102dd 0x15040374123818a 0x4360868a4680df 0x9a092c23b02c9)) (q (w 0x15a41154127847a 0x4b62b9822a8257 0x4209ac5750455 0x154c00740118aa6) (w 0x4e62a98586801f 0x66a0a0c5530b19 0x1b540c741498e42 0x49613181248297))))) (q (q (q (q (w 0x1e20abc2b51269 0x66409241598602 0x305c3548477194a 0x17ac3128a170242) (w 0x217c4008877110a 0x2cec506886b10da 0x14c41fa80c0824b 0x1ea43d680dd0052)) (q (w 0x2cdc58840c18a16 0x19431e806082c7 0x3264160813082cb 0x5c20b7c8011006) (w 0x15520b8c433081a 0x5be400816f08ee 0x215402c809b037d 0xd2c1bd839102de))) (q (q (w 0x28c43848bb500ee 0x2dc54e863b1ca2 0x192432385db0196 0x5d611e850b0e3a) (w 0x176c54e80d10bed 0x14c451a886b0ce2 0x20fc5e784330a16 0x1a140fe823d0196)) (q (w 0xa1a068c16500ca 0x1ec09480fb032a 0x2bf428c8c990722 0x2904400880302de) (w 0x8f42858065153a 0x1a2c344820501a2 0x192432385db0196 0xd203dc06502ca)))) (q (q (q (w 0x18540ba80790042 0x4e402a84a90d8e 0x1ffc0fe81451636 0x1c7454e863b0dbe) (w 0x2dc11e85050a2a 0xa3c0b2807b0196 0x31c55a407b80ca 0x1ec5da8ab7018f)) (q (w 0x1ee0b2828f0e3a 0xde0bb8173006d 0x293a03dc07b004d 0x292068c709025a) (w 0x142094c011001e 0x15209ac135025a 0x34620a2c0cb047e 0x8f405b824b03ae))) (q (q (w 0x1ec2bc828e82df 0x1784217811482e7 0xa3c398816482eb 0x10c406e417780f6) (w 0x191c00c80d30bea 0x2ce419a82450c46 0x27c3f781db03b2 0x1e8c16d886b0fa6)) (q (w 0x3dc064810502ae 0x141414481fd0bc2 0x5cc5da8065153a 0xd3406b839b0136) (w 0xe4403b8177006a 0x4ae147807b0256 0x18ec01381530ffd 0x4ae095807b02ca)))))) (q (q (q (q (q (w 0xa3a0abc2ff0025 0x34e403d412b8256 0x59409583c300ae 0x46008808a8257) (w 0x2a045c7250e31 0xaac142808d0d0e 0xf02005c06b0c2a 0x2f8c121406b8ce2)) (q (w 0x23639382ab1aa6 0x3d820b2c38903e5 0x2e5c0b9c2a504ba 0x297410541778e6a) (w 0x5dc333417990be 0x5dc60689f282ef 0x7f20bbc72902e6 0x142c3b086df0bb2))) (q (q (w 0x15c54188a1047a 0x9c01a82b300c2 0x12cc06580e682fb 0x14140fe83990526) (w 0x2ed436f818507da 0x208c390865f1626 0xacc0308a9d02fa 0x9c0bb823d006a)) (q (w 0x5f617c80d7019a 0x309c28d80b901c5 0xf8446040e38a16 0x239452780b90956) (w 0x38c5da854100ba 0x2e611e850b0082 0x20fc05c816d0b79 0x1d8440188571062)))) (q (q (q (w 0xacc065850b0f46 0x3340bb80b7006a 0x28433382f901ae 0x2e6013823d02fa) (w 0x1720bbca4f00b9 0x2ed45c280651626 0x15401a82b30c76 0x5f606b823d0172)) (q (w 0x2ec40c2c6df03f9 0x2843ce8a09030f 0x1c840be88230106 0xd4159806101ae) (w 0x8f428580b900aa 0x2dc0658b2882fb 0x63e02b805500c2 0x380c0fe805b1769))) (q (q (w 0x63c39481730dbe 0x33406b817d00ae 0x2e402a80610c76 0x30c03440b9804e) (w 0x55c01a4173818a 0x29c4399816482af 0x28405d41658556 0x18ec013823d0002)) (q (w 0x59402b80350566 0x3340ab80b901ae 0x2e005807e8173 0x1cd47b082a5172d) (w 0x1a41d38eb080ff 0x6bc204851301e6 0x17645118dbb0192 0xa240fe801f05e6))))) (q (q (q (q (w 0x364c45388a110c2 0x1540308a9d0c96 0x220c4358027047a 0x15c01a839100a6) (w 0x11c4124816e80a7 0x5be6a283af0c62 0x2840bc886b030d 0x9c02a803500ca)) (q (w 0x5e602b80610c96 0xd2c0b786711739 0xfc41f681fd0516 0x63c0c487290dbe) (w 0x14c1d7864b02f2 0x2e40ab80d705f2 0x9c02b805500c2 0x1fe0a9807e80a7))) (q (q (w 0x154282833f0069 0x2e406b8149176a 0x1b7c0fe823d00a6 0x10d40734053804e) (w 0x8cc67782e901cf 0x2a740fe80cb0bb2 0x1fc03080350566 0x141406b80cd02ae)) (q (w 0xa242c08bb5025a 0x35c0bb802680ff 0x44c0fe407f80fe 0x92c05085d908e2) (w 0x1fc411e80570176 0x2e43258a831142 0x15c03080350566 0x1ba089c02700fe)))) (q (q (q (w 0x33406b81130e52 0x1be013805302ae 0x5042d484f51301 0x151c5ed8d590286) (w 0x44e11e80410312 0x20d454f885502f5 0x38a096c8311482 0x2d0c52e816d107e)) (q (w 0x4b467e82cd0df6 0x2a7406783bf0196 0x15c5da8061006a 0x1bc08980b7047a) (w 0x3340ab8053004e 0x14e03f82f901ae 0xf6c1de83971c91 0xa4c11a406f8e66))) (q (q (w 0x2840fe8145076a 0x47c04686150c12 0x1fe15580010e4e 0xacc05c8157004e) (w 0x33406b8053006a 0x492046c12700a7 0x19409581fd0ce6 0x2e64d88a9d016e)) (q (w 0x1da066c3a10361 0xe2c0d340d782b2 0x35c0578b9901c7 0x7ec009411380da) (w 0x9c11e811f80ee 0x21645814125816e 0x8f402a8af11116 0x49e0308079052a))))))) (q (q (q (q (q (q (w 0x8bc00b84df0109 0x220c0f78ad916f2 0x219c42f87bb0ebe 0x14a40d484070bde) (w 0x49c222854115da 0x2bc0718079052a 0x2e641c58125019e 0x19403b8113016e)) (q (w 0x9c72880610256 0x394401340858af2 0x8f408f80b6819f 0x33c042801500ea) (w 0x176403581c481c7 0x1b7c0d4824d03fa 0x6ec03c829515da 0x38c5cc85830e0a))) (q (q (w 0x21400a807700ea 0x9a035c0cf00c2 0x21400a806b0e3e 0x36d43488634802b) (w 0x14c11e406b89fe 0x1840e0818480a7 0x8f42bc8055016e 0xda03ac02700fa)) (q (w 0x16f42dd809d09c6 0x4440cb80d8810b 0x21ec132884d0112 0x242c43588831406) (w 0xacc63c879d0f46 0x2e433984350866 0x2dc54e812b00ca 0x176411e850b00c2)))) (q (q (q (w 0x149c667408983fa 0x684236846703fe 0x6a4020822700d6 0x2e642c185810e0a) (w 0x1c0c6078b3100f2 0x109c11080130a82 0x176405b8077047a 0x5401a807d053e)) (q (w 0x19e442b808480d7 0x1ac68b886f1082 0x176411e850b153a 0x1dc2bc80b70566) (w 0x1f4030885f1846 0x7f40658015006a 0x111403b86df0112 0x9c01a807d00ea))) (q (q (w 0x1ae28a8579002a 0x202c11285070445 0x48c1cc80cd035e 0x111428a815d0402) (w 0x21543f085d9153a 0x14bc2198a3517e6 0xacc035850b107e 0x145436f81fd0112)) (q (w 0x111400a8035047a 0x1f405b807700ea 0x14c2bc80cb004e 0x802029c027002a) (w 0x170a00fc01f1416 0x1c740634037806e 0x28c3c3816680d7 0x30c0b582d314ee))))) (q (q (q (q (w 0x1f4c0ec886b0246 0x200c0ce81050ff2 0x142c6ad80c905b6 0xe6c2ec834d153a) (w 0x7f41c882b5003e 0x1454046806b00c2 0x14c2bc80b7047a 0x54013803500ee)) (q (w 0x104c6dd40158512 0x39406e80d501b6 0x1ae2828c2480a7 0x3c409880291931) (w 0x28cc0694075881a 0x6cc2f5407d9a3e 0x42044c5db0c92 0x353c1a383b7001e))) (q (q (w 0xdec5cb82510992 0x57a007c03b047a 0x5405340118afe 0x1c7c00840a3804e) (w 0x30410881b88023 0x2c8c6dd814d0bd6 0x7f451a834f0ce6 0x2a7416281e70512)) (q (w 0x21ac41f803b0c76 0xe4440187a310f2 0x3c04d876110ba 0x8f4282871f0672) (w 0x19439880610142 0x545da80270022 0x242c0618074814f 0x6740e681d10396)))) (q (q (q (w 0x29c06b80791776 0x1f8441887c703c6 0x200c3b087a50f3a 0x3c1c8809b0736) (w 0xce431d80650142 0x1c7c398803b0022 0x2ed42828077153a 0x3e013823d002a)) (q (w 0x2ed40658b1b0309 0x288a008c027002a 0x2440d4851b1496 0x14141bd8ea105ba) (w 0x9c11e8015176a 0x4ba01dc1fd062a 0xe6c07a885301fa 0xec1c8809b0192))) (q (q (w 0x4c54e812b00ca 0x2ed42828077161e 0x2dc013823d002a 0x29e0fe85d9001e) (w 0x4e40de80330149 0xb7431d80b103be 0xdec01d80991d42 0xc54013823d002a)) (q (w 0xe6c0738ef28067 0x18401983910136 0x7f42ec80a70002 0x2c3c0098a9d0512) (w 0x2ed428280770196 0x2dc013823d002a 0xe1c2f54033801e 0x1f404880ee8077)))))) (q (q (q (q (q (w 0xec0d481b319fe 0x3fc0748765002e 0xee14a82bf057a 0x8bc044808f0aa9) (w 0x21743e380c51a3e 0x1e9411988551106 0x103401d88030ec2 0x2a740518061012a)) (q (w 0x1dc0658b0f0026 0x2dc00a8bb50a0a 0x1e406b800f0022 0x194050812b0066) (w 0x1d2044c027047a 0x30c3e381cb0826 0x1e7475681cd03a2 0x26c070819d0f4a))) (q (q (w 0x19405080890722 0x2ed42828077153a 0x35c013823d002a 0x58a03ac03300f2) (w 0x193c3b1807d002e 0xafc15e803b01d2 0x104c68f811a802f 0xe8c3da885d0186)) (q (w 0x1d841198ead10ae 0x2a74610812f1006 0x7f40b885d90a0a 0x14140e38677031a) (w 0xee0fe801f052a 0x1edc28c85e719a9 0x193c0428857106a 0x141454e801f0076)))) (q (q (q (w 0x26a01dc1fd03aa 0x7540b8803b002e 0x18414481fd0bb2 0x35c03c80750002) (w 0x2c3c54e80110066 0x2ed428280770196 0x2dc013823d002a 0x1c7c011400f801e)) (q (w 0x6dc1af8b388023 0x156c0ec8168802f 0x53c05f815505e2 0x35408c80dd019a) (w 0x78c090801701a6 0x1f1c43d820100d6 0x1e743f088310fa6 0x7f407b87610f4a))) (q (q (w 0x141403b8a9d0512 0xacc0468015176a 0x284095800f006a 0x8e013823d00ca) (w 0x324c09d87bd01b5 0x2e0419a8c1d012e 0x21743e987ef05a6 0x1d843d1839b069a)) (q (w 0x7f41c8801f0bb2 0x436f801100c2 0x23415980230c42 0x1dc54e800f006a) (w 0x8f400a8bb50a0a 0xd845234011804e 0x86c3be4023813e 0x7408e87bd03b2))))) (q (q (q (q (w 0x142428c834d01b6 0x3dc08681611846 0x176454e885f1482 0x14141598023003e) (w 0x28f400b401d976a 0x292c0f140339846 0x37401980d300a6 0x7442a8059013a)) (q (w 0x234159801f0046 0x7f45da8505153a 0x4405b828900c2 0x8f4007803500ee) (w 0x19200ec027002a 0x78a00fc12b0d4a 0xce3268413016a 0xee0fe82b301ed))) (q (q (w 0x3c01a823d002a 0x7400080650512 0x8b401b4053804e 0x1f742098121002e) (w 0x1b640118ead10f6 0x2a7415982010f3a 0x7f42828abd0bb2 0x14c3f08855011a)) (q (w 0x1a7c000807b00ca 0xd411e8289003a 0x2ed403b8027001e 0x3e00880b7002a) (w 0x3a008cbff0c4d 0x199409a4015981a 0xe4007401781a2 0x2dc0658436803b)))) (q (q (q (w 0x1540858bb5002a 0x8e0fe8061001e 0xd4611806b0279 0x20c443580c50186) (w 0x8cc21a800910ba 0x5c402f80c91006 0xe4404d80331de6 0x19c28580cb176a)) (q (w 0x9c11e80151046 0x2a74030800f0046 0x5614481fd0bb2 0x8e007838500b9) (w 0x64169834b00b9 0x1f742098b230d2a 0x242c43584331406 0xec6d7879d0db2))) (q (q (w 0x19cc2ec800f176a 0x8f4285806103fa 0x8c01a82b3011a 0x4cc4058ca48033) (w 0x21ec1c881471a9a 0x19c21a84330fc2 0x200c3ce890b0a2a 0xacc00c8daf14aa)) (q (w 0x142c0118035011a 0x1943398027047a 0x18400780150256 0xa240fe85d9153a) (w 0x3c3998016802b 0x2c52780ea802f 0xaac399861514f6 0x5c00a400b801e)))))))) (q (q (q (q (q (w 0x29c4005806e802f 0x86409f8beb02b6 0x1ccc1c2830f14a6 0x1fa005c00f0556) (w 0x19c159805f02ca 0x9c06580a1006a 0x5c001850b001e 0x1340054003802a)) (q (w 0xe00a8003001e 0x19402a8b851769 0x19c55b8c590256 0x40c00b801d004e) (w 0x1cc400a800f0006 0x82001c0150006 0x141436f81fd0196 0x1e454e8027047a))) (q (q (w 0x2ed401a80b70006 0x56033800e8017 0x6d45b0834b1b0d 0x20c030805d0722) (w 0x9c3908ab7002a 0x23403c80350016 0x17a005c003001e 0x141453880cb085a)) (q (w 0x8f40118a31002a 0x2c00780a1004e 0x1740134015976a 0x3c00a8039070a) (w 0x2adc01140158016 0x2c00a8027001e 0xc10780788017 0xd4050812b0a06)))) (q (q (q (w 0x3c0058c0d176a 0x1cc4001c00b0af2 0x8c013400b8016 0x111a001c00b0006) (w 0x3a427584090856 0x2e02480d3105e 0x15a007c0030ccd 0xc08440158006)) (q (w 0xe001818e802f 0xd411e850b0359 0x284000812b002a 0x155200cc0270002) (w 0xa4c79e401d82a2 0xe4c3c085a70666 0x1c9c27d85471d22 0x192c6e440218312))) (q (q (w 0x8f428582b3002a 0x18401380350bb2 0x2f4a00cc1fd0032 0x1b7c00c402386e2) (w 0x2c8c10b4019804e 0x19cc31f814d069e 0xd616280188067 0x1bfa01bc03d0031)) (q (w 0x1abc045403986ba 0xfbc27d846f0b8e 0xe04393818304ae 0xb7201dc0191c06) (w 0xec1d8833307b2 0x1c9c0c1825b09f6 0xee00c8e030702 0xffc2638e030049))))) (q (q (q (q (w 0x151c10e804108de 0x6418a84fb0c2a 0x3e40238044804b 0x14f405783110312) (w 0x13c00c403d8032 0x11602380188083 0x6a44188f6b05c9 0x11e00c8af70ec2)) (q (w 0x278c1d787271ddd 0x12600c82ab06de 0xfa4056817f0251 0x33946c2802d05ca) (w 0xdbc11e89e3075e 0x2992016c0190622 0x1fd464683270e26 0x1c940578e030992))) (q (q (w 0xc4400c404d8032 0x14e1878018809f 0x6202bc36f0031 0xb7c00c405986ee) (w 0x19e171801880bb 0x62035c2dd0031 0x24c00c406f86f2 0x1ee757801880eb)) (q (w 0x6a03ecda10031 0x2400c401b806a 0xd64f180188013 0x62015c02b0031) (w 0x339400c407f81da 0x5e00b80188107 0x62042c2130031 0x83400c40898202)))) (q (q (w 0x6610c80188117 0x222035c34b00d5 0xebc6e08023175a 0x19a044c057006a) (w 0x19e6e080831b0a 0x377202ecdc100b9 0x91c5da408d90f6 0x17c0048144811f)) (w 0x1942f080490136 0x8f428581fd0002 0x24c0cb001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114734827),(1,131956429357164),(2,131957033582792),(3,1842008533760098308),(4,110513871986841),(5,3657474676175160525837850225050488233730916356),(6,2080998),(7,16108069098),(8,33249445018061265269309482),(9,1245208),(10,124),(11,118761551569049),(12,9445818439365111021737),(13,2804103279580172009500),(14,12765556771658043482139),(15,1657453313316937776),(16,9408924968810616201369),(17,1058452028056363181),(18,1085491218744680601),(19,254),(20,217709678387246),(21,9408924951217490428057),(22,9408920447617863057561),(23,14943574136286976770052),(24,127243611942511277152346116),(25,7343118731659618782019622319636524),(26,140200686084250),(27,123709353697445),(28,1711436585125765149),(29,5172611204040158817539018762756232),(30,1013427027570073753),(31,13423018121),(32,123709353894057),(33,11275534473),(34,123709353697433),(35,56826302410149337856884786),(36,1085493969067450537),(37,463915846495182873),(38,9408924968811421458585),(39,12953526425),(40,13691617436),(41,12953526441),(42,1638472),(43,12953559227),(44,12685107373),(45,563012082741190729),(46,954866487444856984),(48,1966192),(49,77379554359468630784417945),(50,1917034),(51,524944914338407169970096267416),(52,2877989338365145890834),(53,12349374525),(54,12886147129),(55,13691756731),(56,188022998655001),(57,9408924968810616201385),(58,959372286364024996),(59,1572928),(60,1376296),(61,112163139387540),(62,1531327239747706931),(63,8265100722256313917593),(64,421967250374600802303574928755122172477444),(65,106115624296618),(66,123709353894041),(67,128654538793125),(68,9408897940065489477784),(69,1008923428009615513),(70,15680502638669787390050),(71,7821982496586476511282),(77,1523763),(84,15533946492997283233796),(85,900812294652223570),(89,68727060881444),(91,1835104),(93,563009333626626098),(100,227061634187346),(101,1835103),(107,12886278201),(111,1463706165060976644),(121,225330175238654026754770034692),(127,1769950939722170372),(131,70729023046120027403337755),(135,1823994135250616324),(136,13577312605488443564077),(138,441397848157077526),(139,31132459499919444575141892),(144,13355929156956256428111),(149,1917037),(155,65139311478969251879665820135684841518),(165,227056063922227),(185,351317057905901591),(186,3948067147620339302422),(192,13356212885382383886439),(193,633902378027508750107656396993),(197,633893310382795284248077254808),(206,3615931169354604281878),(209,37783101291033666026692658),(210,15436439719),(224,508963389252001865),(227,4169459615997910065193),(233,1612347497383321641),(235,2842967),(241,22817710157),(248,116561655201895),(253,53332421386265),(254,1884262),(286,2089050),(291,4612172461069321281586),(293,190232626200650),(306,1914091971288031279),(321,70125077064033227263738008),(324,231),(333,4612172458870298001482),(377,13578415989046484197455),(403,140201558532283),(409,140202833862830),(423,196819762864175),(456,1523770),(519,1603350193397932105),(684,1558295504554115098),(977,231453774987314),(1009,3449143),(1013,3383611),(1016,3383643),(1025,229254751731762),(1046,14610325754071686414408),(1050,3449173),(1056,3449175),(1068,3514721),(1071,3416421),(1072,3449189),(1078,3449191),(1083,3416427),(1085,3481963),(1087,13135396890949443747880),(1091,3481969),(1117,563009331411771418),(1130,131957099831405),(1132,195720318378052),(1133,1148521271623278765),(1135,13355951675504417628234),(1163,3800470677032324612118),(1297,195720318345252),(1303,196819762864207),(1306,188023401308239),(1313,9445602263834016809135),(1326,3416445),(1337,2924841),(1345,25502392433),(1346,190222021910554),(1351,1711436585461358651),(1358,5),(1377,563009333962121289),(1389,188021991850009),(1403,486442641329111076),(1408,193520556793936),(1411,188022797254681),(1415,436900846404902937),(1427,4169446102448839475241),(1429,1612349146651181097),(1459,104466155413658),(1467,208919893876844),(1471,195724143591527),(1498,1736788),(1504,3121495),(1595,77379554490087314904653984),(1597,170980635459634),(1618,1459212463790161989),(1664,188022797279257),(1674,1540281106044280857),(1676,1540287703919845449),(1710,4612194981814492168239),(1714,68727060840516),(1717,1711436585125814331),(1742,1396148323836280854),(1785,96718677764131257546375213),(1793,15101239468),(1860,105563922063512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2467373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6ac54281070495 0x1e8c57b884d0366 0x2dc285812b0136 0x75c542405f847a) (w 0xd400980fb160e 0x12403c805f0056 0x7f400080650bc2 0x8f405b80cb0a16)) (q (w 0xebc00c402b801a 0x1540ba809b00ae 0x403281fd00e6 0x2f411e850b0e4e) (w 0x66006802b0026 0x380c12d852700f5 0x14e40c1803b0962 0x1e4021804b00aa))) (q (q (w 0x7f404280130032 0xac11e850b0e4e 0x31ec6ce4019801a 0x19a01dc3910136) (w 0xec02b8035075e 0x1e405e81d5060a 0x7c401080730026 0x8f4285802b0032)) (q (w 0x403285e10256 0x1e200cc1fd001a 0x3fc03f813703a6 0xaf415f801300aa) (w 0x7ec68c847308ee 0x1a7c065824b0176 0x21b442080770bc2 0x216445087f1114e)))) (q (q (q (w 0x22a443d81211156 0x19405b80190dee 0x4095823d03fa 0x8600a8a9d001a) (w 0x78c58080a91059 0x845da85051586 0x20d443d88590242 0x1bdc45388a91156)) (q (w 0x1942f0812b0d3e 0x8f405b81fd0002 0x8600a8a9d001a 0x3241c888a11ad5) (w 0x1942f0812b009a 0x6403b81fd0002 0x3411e850b0042 0x3a245b3402b802a))) (q (q (w 0xccc0c585d7076e 0x15dc701806f11b6 0x1c9400c84fb0a72 0x2a021c021001a) (w 0x1bfc090836506ce 0x22844098877081e 0x52c15e883f10ba 0x10bc0ba8adb057e)) (q (w 0x6741c8804300aa 0xac009806d017a 0x1942f0812b0d3e 0x6403b81fd0002) (w 0x8f428580210b6e 0x2e00a8a9d001a 0xbda015c6f70029 0x10340b981170746))))) (q (q (q (q (w 0x28bc2fc82bf057a 0x21b43d188d9069e 0xac45388610fc6 0x4ac03c80d703aa) (w 0x1dc0fe80650bc2 0x2a7411e8bb50a16 0x12604780148087 0x28d4014840d0101)) (q (w 0x2a428c8d011a2a 0x229c41a87e31082 0x2f402482bf0056 0x10c012801300da) (w 0x4ac0058bb503e2 0x7f400080650bc2 0x142c010801900ee 0x1b7c54e800d047a))) (q (q (w 0x2e0308001804e 0x545418bc100e1 0x20d403e40198016 0x1bdc04d88a700ae) (w 0x2dc0208bb5048e 0x8f400480130032 0x2c00a864b00a6 0x217c5bf82088043)) (q (w 0x2b6c48b883f0392 0x114009803f017a 0xc02d842f176a 0x142c0108055000a) (w 0x192c029800d047a 0x2c00a81fd0bb2 0x22845bb40218002 0x192c04d80c9008e)))) (q (q (q (w 0x2c00a81fd0bb2 0x15c02e8034804b 0x240208bb5004a 0x3411e850b00a6) (w 0x4c016809a804b 0x8f405b80190176 0x2c00a80010c96 0xec1d780228053)) (q (w 0x1440098305017a 0x14e42bb857b002e 0x2aa00bc23d0a16 0x1e40ea8017007a) (w 0x1bfa00bc23d0a16 0x2bdc45081a900d6 0xb4027809b0192 0x842ec850b0c96))) (q (q (w 0x54006823d03fa 0xea011c00b0002 0x4c18280bd0112 0x142c01480170046) (w 0x754006823d0bb2 0x5e0fe802100f2 0x8600581c1016d 0xa400c80090025)) (q (w 0x411e80b70006 0x237c239801a8013 0x21e410a82110072 0x1e8c0088af71142) (w 0x23541c8809b0192 0x5c03286730bc2 0x3411e850b03fa 0x4600080150016)))))) (q (q (q (q (q (w 0x1942f080250011 0x3400b88d503fa 0x60200cc0150002 0x21ac1d7808310ee) (w 0x17845938b2b0136 0xa0a00dc00b0ce6 0x1403181a5010e 0x15c1d780831486)) (q (w 0x1e400880530032 0x142c00487290036 0x178446a800d047a 0x40fe801700ca) (w 0x6640794005802a 0x1fac51182f3066a 0x3574430886d110e 0x68c45388a91142))) (q (q (w 0x2a3c1a9839b1176 0x1dc0fe83910136 0x9c11e864b000a 0x2600a800b153a) (w 0x32c0458b0f0025 0x1403b80b70006 0x9c11e850b0c96 0xe0058001002a)) (q (w 0x3a24193870f18ed 0x236c1a383410666 0x114701822700b2 0x2401380050a72) (w 0x1ebc43f400d8006 0xbb46f9802f10ba 0x245c3fe88a70296 0x1542178031022a)))) (q (q (q (w 0x4c03680bd001a 0x1dc0f38003008a 0x7f42ec864b000a 0x2a74013823d0a16) (w 0x37a006c00b002a 0x359465283f7057e 0x2cc14d81ab0176 0x176432580210196)) (q (w 0x9c11e850b03fa 0x4600a800b153a 0x192c2f58a7303d1 0x1ba009c0150016) (w 0x4c0d480750aee 0x35c14a81d50022 0x1403b800d00f2 0x145400481fd0bb2))) (q (q (w 0x234454400d8016 0x7c14586f704be 0x19cc00785d91106 0x192c0fe800d00ca) (w 0x2c00a800900b2 0xbc3d740018002 0x217c52e880310fe 0xdc70182390002)) (q (w 0x9c11e850b0bb2 0x19cc0e380790006 0x1dc0fe800d00ca 0x5454e864b000a) (w 0x742ac40018016 0x44401940038a0a 0x1a4001847b0ce6 0x1fc43e2882705e6))))) (q (w 0x21b4443887b04ca 0x22a4450810f000e 0xaf42068413114e 0x91c6b286f7057e) (w 0x241968001176a 0x9c32585d9047a 0x2c002807703fa 0x1448a9d002a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467373 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,Z997,(R u65 Z1673 65),(R u123 Z2640 123)⟩,⟨⟨(R u1 Z382 1),Z3826,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),Z1881,Z2835⟩,⟨⟨Z586,Z3981,Z586,Z586⟩,(R u27 Z1380 27),Z2061,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,Z1518,(R u110 Z2372 110),Z3403⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3665,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,(R Z1743 u114 114),Z2700⟩,⟨⟨Z442,Z3873,Z442,Z442⟩,Z1196,(R u70 Z1938 70),Z2862⟩,⟨⟨(R Z628 u69 69),Z4020,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R u110 Z2154 110),Z3294⟩,⟨⟨(R u65 Z821 65),(R Z4122 u63 63),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1539 27),Z2410,Z3472⟩⟩,⟨⟨⟨Z187,Z3719,Z187,Z187⟩,(R u6 Z1071 6),(R Z1797 u107 107),Z2756⟩,⟨⟨(R u43 Z487 43),Z3918,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2903⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2264,Z3314⟩,⟨⟨Z882,(R Z4161 u63 63),Z882,Z882⟩,Z1589,(R (R Z2460 u44 44) u64 64),Z3521⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1842,Z2788⟩,⟨⟨Z561,Z3955,Z561,Z561⟩,(R (R Z1319 u89 89) u122 122),Z2022,(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R u110 Z2311 110),Z3341⟩,⟨Z931,Z1627,(R u57 Z2499 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u50 Z1696 50),Z2680⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1890,Z2840⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R u57 Z2074 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z784,Z4105,Z784,Z784⟩,Z1523,(R u110 Z2378 110),Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,(R u43 Z1748 43),Z2723⟩,⟨⟨Z453,Z3877,Z453,Z453⟩,Z1204,(R u110 (R u70 Z1946 70) 110),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1425 u91 91),(R (R Z2167 u105 105) u122 122),Z3300⟩,⟨⟨Z845,Z4141,Z845,Z845⟩,(R Z1558 u63 63),Z2418,Z3488⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3733,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R (R Z1824 u44 44) u52 52),(R u50 Z2760 50)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3932,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1277,(R u71 Z1993 71),Z2907⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),Z2268,Z3319⟩,⟨⟨Z898,(R Z4165 u60 60),Z898,Z898⟩,Z1608,Z2466,Z3539⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3784,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),Z1848,(R Z2801 u114 114)⟩,⟨⟨Z569,Z3964,Z569,Z569⟩,(R u27 Z1328 27),Z2034,(R u123 Z3086 123)⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u110 Z2358 110),Z3372⟩,⟨(R Z973 u52 52),Z1634,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1013,(R u50 Z1707 50),Z2690⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,Z1174,(R Z1901 u69 69),Z2846⟩,⟨⟨Z610,(R Z4010 u60 60),Z610,Z610⟩,Z1413,(R u57 Z2081 57),Z3247⟩,⟨⟨Z790,Z4111,Z790,Z790⟩,Z1529,Z2382,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),Z1758,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,Z1213,(R u110 (R u70 Z1951 70) 110),Z2889⟩,⟨⟨(R Z656 u46 46),(R Z4031 u63 63),(R Z656 u46 46),(R Z656 u46 46)⟩,Z1434,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3304⟩,⟨⟨Z856,Z4153,Z856,Z856⟩,Z1569,(R Z2430 u107 107),Z3496⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),Z1830,Z2767⟩,⟨⟨Z528,(R Z3937 u63 63),Z528,Z528⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2911⟩,⟨⟨(R u7 Z701 7),Z4054,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1484,(R Z2273 u107 107),Z3325⟩,⟨(R u27 Z903 27),(R Z1613 u64 64),(R u110 Z2475 110),Z3550⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3791,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1852,Z2806⟩,⟨⟨Z575,(R Z3973 u60 60),Z575,Z575⟩,(R (R u27 Z1344 27) u59 59),Z2043,Z3098⟩,⟨⟨Z743,(R Z4089 u63 63),Z743,Z743⟩,Z1509,(R u110 Z2362 110),Z3378⟩,⟨Z978,Z1638,Z2594,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3656,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),Z1721,(R Z2694 u114 114)⟩,⟨⟨Z433,Z3854,Z433,Z433⟩,Z1186,(R u6 Z1912 6),Z2855⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1417,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3261 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4117,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u43 Z2387 43),Z3445⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,Z1057,Z1773,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z474,Z3908,Z474,Z474⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2896⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4036,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1456,Z2260,Z3308⟩,⟨⟨Z866,(R Z4157 u63 63),Z866,Z866⟩,(R Z1581 u91 91),Z2444,Z3512⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3762,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),Z1837,Z2781⟩,⟨⟨(R Z553 u44 44),Z3944,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1307,Z2005,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z717 71),(R Z4060 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R (R Z2301 u46 46) u61 61),Z3333⟩,⟨(R u27 Z913 27),Z1619,(R u57 (R u50 Z2490 50) 57),Z3568⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3805,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R Z1874 u5 5),Z2813⟩,⟨⟨Z579,(R Z3977 u63 63),Z579,Z579⟩,Z1375,Z2051,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z758,Z4096,Z758,Z758⟩,Z1513,(R u110 Z2367 110),Z3385⟩,⟨Z990,(R u1 Z1649 1),(R (R Z2618 u52 52) u59 59),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3625,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R u65 Z1679 65),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z385 1),Z3827,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1153 71),Z1884,Z2836⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,(R u27 Z1381 27),(R u57 (R u43 Z2067 43) 57),(R u110 Z3198 110)⟩,⟨⟨Z775,(R Z4101 u63 63),Z775,Z775⟩,Z1519,(R u110 Z2374 110),Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3666,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,(R Z1744 u114 114),Z2704⟩,⟨⟨Z443,Z3874,Z443,Z443⟩,Z1198,(R u110 (R u70 Z1940 70) 110),Z2863⟩,⟨⟨(R Z630 u69 69),Z4021,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1422 u91 91),(R u110 Z2156 110),Z3296⟩,⟨⟨(R u65 Z824 65),Z4134,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1540 27),Z2411,Z3479⟩⟩,⟨⟨⟨Z188,Z3721,Z188,Z188⟩,(R u6 Z1073 6),(R Z1798 u107 107),Z2757⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3924,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2904⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4045 u60 60),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R Z1477 u89 89) u125 125),Z2265,Z3315⟩,⟨⟨(R Z894 u114 114),(R Z4162 u60 60),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1590,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3522⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3780,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),Z1843,Z2793⟩,⟨⟨Z565,Z3956,Z565,Z565⟩,(R (R Z1320 u89 89) u122 122),Z2025,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨(R Z949 u91 91),Z1628,(R u57 Z2502 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1698,Z2681⟩,⟨⟨(R u65 Z399 65),Z3831,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1892,Z2841⟩,⟨⟨(R Z602 u5 5),Z4000,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u57 (R u43 Z2076 43) 57),(R u123 Z3242 123)⟩,⟨⟨Z786,Z4107,Z786,Z786⟩,Z1525,(R u110 Z2379 110),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1749,(R Z2724 u61 61)⟩,⟨⟨Z457,Z3878,Z457,Z457⟩,Z1207,(R u70 Z1947 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u91 91),(R u43 Z2181 43),Z3301⟩,⟨⟨(R u50 Z849 50),Z4143,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1562,Z2422,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),(R u50 Z2764 50)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z3933 u60 60),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1280,(R u71 Z1994 71),Z2908⟩,⟨⟨(R u7 Z691 7),Z4050,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2269,Z3320⟩,⟨⟨Z899,(R (R Z4166 u60 60) u63 63),Z899,Z899⟩,(R Z1609 u64 64),Z2470,Z3545⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3786,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),Z1849,(R Z2802 u114 114)⟩,⟨⟨Z570,Z3967,Z570,Z570⟩,(R u27 Z1330 27),Z2035,(R u123 Z3087 123)⟩,⟨⟨Z735,Z4086,Z735,Z735⟩,Z1500,(R u110 Z2359 110),Z3373⟩,⟨(R Z975 u52 52),Z1635,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3652,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,(R u50 Z1710 50),Z2691⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,Z1178,(R Z1903 u69 69),Z2847⟩,⟨⟨Z612,Z4011,Z612,Z612⟩,Z1414,(R u57 Z2083 57),(R u123 Z3255 123)⟩,⟨⟨Z791,(R Z4112 u63 63),Z791,Z791⟩,Z1530,(R u43 Z2383 43),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R u43 Z1760 43),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z468,Z3903,Z468,Z468⟩,(R u57 (R u27 Z1220 27) 57),Z1958,Z2890⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1449,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3305⟩,⟨⟨(R u50 Z858 50),Z4154,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1570,(R Z2431 u107 107),Z3508⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3758,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),Z1831,Z2768⟩,⟨⟨(R Z550 u44 44),(R Z3938 u63 63),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),(R u71 Z2002 71),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z703 7),Z4055,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,Z2276,Z3327⟩,⟨Z905,Z1615,Z2479,Z3563⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3792,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1132,Z1860,Z2807⟩,⟨⟨Z576,(R Z3974 u60 60),Z576,Z576⟩,(R (R u27 Z1345 27) u59 59),Z2045,(R Z3104 u122 122)⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,Z1510,(R u110 Z2363 110),Z3380⟩,⟨Z979,Z1639,Z2613,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3658,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1028 u5 5),Z1724,(R Z2695 u114 114)⟩,⟨⟨Z434,Z3861,Z434,Z434⟩,Z1190,(R u6 Z1918 6),Z2857⟩,⟨⟨Z622,Z4016,Z622,Z622⟩,Z1418,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3291⟩,⟨⟨(R u1 Z800 1),Z4119,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1535 27),(R u43 Z2389 43),Z3446⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,(R u6 Z1060 6),Z1775,Z2753⟩,⟨⟨(R u43 Z481 43),Z3914,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1971 7),Z2898⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2261,Z3309⟩,⟨⟨Z872,Z4158,Z872,Z872⟩,(R Z1585 u91 91),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3515⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3763,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),Z1838,Z2782⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,Z1312,Z2011,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2302 u61 61),Z3335⟩,⟨(R u27 Z916 27),Z1620,(R u57 (R u50 Z2493 50) 57),Z3569⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3806,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R Z1875 u5 5),Z2818⟩,⟨⟨Z580,(R Z3978 u63 63),Z580,Z580⟩,(R u27 Z1376 27),Z2054,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z760,Z4097,Z760,Z760⟩,Z1514,(R u110 Z2368 110),Z3386⟩,⟨Z993,(R u1 Z1653 1),(R u123 Z2625 123),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3627,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R (R Z1687 u105 105) u113 113),Z2678⟩,⟨⟨(R u1 Z386 1),Z3828,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),Z1886,Z2837⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,(R u27 Z1383 27),(R u57 Z2070 57),(R u110 Z3200 110)⟩,⟨⟨Z777,Z4102,Z777,Z777⟩,Z1520,(R u110 Z2376 110),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3668,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,(R Z1745 u114 114),(R Z2721 u61 61)⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,Z1200,(R u70 Z1941 70),Z2875⟩,⟨⟨Z633,Z4023,Z633,Z633⟩,(R Z1423 u91 91),Z2158,Z3298⟩,⟨⟨(R u65 Z830 65),(R Z4137 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),Z2412,Z3483⟩⟩,⟨⟨⟨Z189,Z3722,Z189,Z189⟩,(R u6 Z1076 6),Z1799,(R u50 Z2758 50)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3927,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1269,(R u7 Z1978 7),Z2905⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4046,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1478 u125 125),Z2266,Z3317⟩,⟨⟨(R Z895 u114 114),Z4163,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1595,(R u110 Z2463 110),Z3524⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3782,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1846,Z2794⟩,⟨⟨Z566,Z3958,Z566,Z566⟩,(R Z1321 u122 122),Z2028,(R u123 Z3084 123)⟩,⟨⟨(R u71 Z729 71),Z4081,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R u110 Z2356 110),Z3352⟩,⟨(R Z950 u91 91),Z1629,(R u50 Z2547 50),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,(R u50 Z1701 50),Z2682⟩,⟨⟨(R u65 Z405 65),Z3833,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1168,Z1895,Z2843⟩,⟨⟨(R Z604 u5 5),Z4003,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1392,(R u57 (R u43 Z2078 43) 57),(R u123 Z3243 123)⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,Z1526,(R u110 Z2380 110),Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1752,Z2729⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,Z1210,(R u110 (R u70 Z1949 70) 110),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u43 Z2185 43),Z3302⟩,⟨⟨(R u50 Z852 50),(R Z4144 u60 60),(R u50 Z852 50),(R u50 Z852 50)⟩,Z1563,Z2424,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1828,(R u50 Z2765 50)⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z3934 u60 60),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1281,(R u71 Z1997 71),Z2909⟩,⟨⟨(R u7 Z695 7),Z4051,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,(R Z2271 u107 107),Z3321⟩,⟨⟨(R u27 Z900 27),(R Z4167 u63 63),(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1610 u64 64),Z2471,Z3546⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3787,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),Z1850,(R Z2804 u114 114)⟩,⟨⟨Z572,Z3968,Z572,Z572⟩,(R u27 Z1333 27),Z2038,(R u123 Z3088 123)⟩,⟨⟨Z739,(R Z4087 u60 60),Z739,Z739⟩,Z1505,(R u110 Z2360 110),Z3375⟩,⟨(R Z976 u52 52),Z1636,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3653,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,Z1715,Z2692⟩,⟨⟨Z428,Z3840,Z428,Z428⟩,Z1181,Z1905,Z2853⟩,⟨⟨Z616,(R Z4013 u63 63),Z616,Z616⟩,Z1415,Z2117,(R u123 Z3256 123)⟩,⟨⟨Z792,Z4114,Z792,Z792⟩,Z1531,Z2384,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),(R u43 Z1763 43),(R Z2750 u125 125)⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z2892⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3306⟩,⟨⟨(R u50 Z860 50),(R Z4155 u60 60),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1575,(R Z2433 u107 107),Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3759,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),Z1834,(R u50 Z2770 50)⟩,⟨⟨(R Z551 u44 44),Z3942,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),(R u71 Z2003 71),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z704 7),Z4057,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,(R (R Z2297 u46 46) u61 61),Z3328⟩,⟨(R u27 Z907 27),Z1616,Z2481,Z3564⟩⟩,⟨⟨⟨Z368,Z3801,Z368,Z368⟩,(R u71 Z1139 71),Z1866,Z2810⟩,⟨⟨Z577,Z3975,Z577,Z577⟩,(R (R u27 Z1346 27) u59 59),Z2048,Z3158⟩,⟨⟨Z751,Z4091,Z751,Z751⟩,Z1511,(R u110 Z2365 110),Z3382⟩,⟨Z981,(R u1 Z1644 1),(R (R Z2615 u52 52) u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3661,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1031,Z1730,(R Z2696 u114 114)⟩,⟨⟨Z437,Z3866,Z437,Z437⟩,Z1193,(R u6 Z1924 6),Z2858⟩,⟨⟨Z625,Z4018,Z625,Z625⟩,Z1419,(R (R Z2141 u44 44) u58 58),Z3292⟩,⟨⟨(R u1 Z804 1),(R Z4120 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,(R u43 Z2393 43),Z3456⟩⟩,⟨⟨⟨Z163,Z3716,Z163,Z163⟩,(R u6 Z1063 6),Z1778,(R u50 Z2754 50)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3915,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1973 7),Z2901⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2262,Z3310⟩,⟨⟨Z873,(R Z4159 u60 60),Z873,Z873⟩,(R Z1586 u91 91),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1839,Z2783⟩,⟨⟨Z559,Z3948,Z559,Z559⟩,(R (R Z1317 u89 89) u122 122),Z2016,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z721 71),(R Z4062 u63 63),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R u110 Z2304 110),Z3337⟩,⟨Z925,Z1624,(R u57 (R u50 Z2496 50) 57),Z3570⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3808,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R Z1876 u5 5),Z2819⟩,⟨⟨Z581,Z3979,Z581,Z581⟩,(R u27 Z1377 27),Z2059,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z761,Z4098,Z761,Z761⟩,Z1516,(R u110 Z2369 110),Z3388⟩,⟨Z994,Z1661,(R u123 Z2638 123),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3629,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z1693,Z2679⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,(R u71 Z1156 71),Z1889,Z2838⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,Z1386,(R u57 Z2072 57),(R u110 Z3204 110)⟩,⟨⟨Z781,Z4104,Z781,Z781⟩,Z1522,(R u110 Z2377 110),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1746,(R Z2722 u61 61)⟩,⟨⟨Z451,Z3876,Z451,Z451⟩,Z1202,(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4024,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1424 u91 91),(R u110 Z2161 110),Z3299⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4139 u63 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1546 27),Z2416,Z3486⟩⟩,⟨⟨⟨Z190,Z3724,Z190,Z190⟩,(R u6 Z1077 6),(R (R Z1820 u44 44) u52 52),(R u50 Z2759 50)⟩,⟨⟨Z501,Z3928,Z501,Z501⟩,Z1275,(R u71 Z1988 71),Z2906⟩,⟨⟨Z686,(R Z4047 u63 63),Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2267,Z3318⟩,⟨⟨(R Z896 u114 114),(R Z4164 u63 63),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1599,(R u110 Z2465 110),Z3531⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3783,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1847,(R Z2800 u114 114)⟩,⟨⟨Z567,Z3961,Z567,Z567⟩,(R u27 Z1325 27),Z2033,(R u123 Z3085 123)⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R u110 Z2357 110),Z3353⟩,⟨Z951,Z1633,(R u50 Z2560 50),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R u50 Z1705 50),Z2683⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3835,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1172,(R Z1900 u69 69),Z2844⟩,⟨⟨Z609,(R Z4009 u60 60),Z609,Z609⟩,Z1412,(R u57 (R u43 Z2080 43) 57),(R u123 Z3244 123)⟩,⟨⟨Z789,(R Z4110 u60 60),Z789,Z789⟩,Z1528,(R u110 Z2381 110),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,(R u43 Z1754 43),Z2736⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,Z1212,(R u70 Z1950 70),Z2886⟩,⟨⟨(R u6 Z650 6),(R Z4029 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3303⟩,⟨⟨(R u50 Z854 50),(R Z4146 u63 63),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1564,(R Z2429 u107 107),Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1829,(R u50 Z2766 50)⟩,⟨⟨Z527,Z3936,Z527,Z527⟩,Z1283,(R u71 Z1999 71),Z2910⟩,⟨⟨(R u7 Z697 7),Z4052,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,(R Z2272 u107 107),Z3323⟩,⟨Z902,(R Z1612 u64 64),(R u110 Z2472 110),Z3547⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3789,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),Z1851,(R Z2805 u114 114)⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,(R u27 Z1336 27),Z2042,Z3096⟩,⟨⟨Z742,Z4088,Z742,Z742⟩,Z1508,(R u110 Z2361 110),Z3376⟩,⟨(R Z977 u52 52),Z1637,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3654,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),Z1720,Z2693⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,Z1184,(R u6 Z1909 6),Z2854⟩,⟨⟨Z618,(R Z4014 u63 63),Z618,Z618⟩,Z1416,Z2126,Z3257⟩,⟨⟨(R u1 Z795 1),Z4115,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2386,Z3441⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,(R Z1056 u69 69),Z1769,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z2893⟩,⟨⟨(R u70 Z667 70),Z4035,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R (R u43 Z2196 43) u59 59),Z3307⟩,⟨⟨(R u50 Z863 50),Z4156,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1576,Z2435,Z3510⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3760,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z1836,(R u50 Z2771 50)⟩,⟨⟨(R Z552 u44 44),Z3943,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1295 u58 58),(R u71 Z2004 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z714 71),Z4059,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,(R (R Z2299 u46 46) u61 61),Z3331⟩,⟨Z911,Z1618,Z2486,Z3566⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),Z1869,Z2812⟩,⟨⟨Z578,Z3976,Z578,Z578⟩,(R (R u27 Z1347 27) u59 59),Z2049,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z755,Z4093,Z755,Z755⟩,Z1512,(R u110 Z2366 110),Z3384⟩,⟨Z985,(R u1 Z1647 1),(R (R Z2616 u52 52) u59 59),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,(R Z1742 u114 114),(R Z2697 u114 114)⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,Z1194,(R u70 Z1935 70),Z2859⟩,⟨⟨(R Z627 u69 69),Z4019,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3293⟩,⟨⟨Z814,Z4121,Z814,Z814⟩,Z1537,(R u43 Z2395 43),Z3469⟩⟩,⟨⟨⟨Z164,Z3718,Z164,Z164⟩,(R u6 Z1069 6),(R Z1796 u107 107),Z2755⟩,⟨⟨(R u27 Z486 27),Z3916,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1974 7),Z2902⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4042,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1475 u89 89),Z2263,Z3311⟩,⟨⟨Z876,Z4160,Z876,Z876⟩,Z1587,(R (R Z2459 u46 46) u64 64),Z3519⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1841,Z2787⟩,⟨⟨Z560,Z3954,Z560,Z560⟩,(R (R Z1318 u89 89) u122 122),Z2019,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4077,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R u110 Z2306 110),Z3339⟩,⟨Z928,Z1626,(R u57 (R u50 Z2497 50) 57),Z3572⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),Z1880,Z2834⟩,⟨⟨Z583,Z3980,Z583,Z583⟩,(R u27 Z1378 27),Z2060,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z771,(R Z4099 u60 60),Z771,Z771⟩,Z1517,(R u110 Z2371 110),Z3390⟩,⟨Z995,(R u65 Z1670 65),Z2639,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
