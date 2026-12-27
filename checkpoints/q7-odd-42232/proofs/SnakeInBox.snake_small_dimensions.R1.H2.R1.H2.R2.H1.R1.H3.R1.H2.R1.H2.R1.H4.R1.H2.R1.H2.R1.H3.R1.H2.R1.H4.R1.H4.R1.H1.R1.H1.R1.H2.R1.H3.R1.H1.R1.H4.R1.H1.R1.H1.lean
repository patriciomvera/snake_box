import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139653681234026) (lf 548883) (lf 548883)) (lf 3959840787) (lf 14027432137) (lf 203416228479026)) (node (lf 10330573028833030750228) (lf 136901614297269) (lf 48934106603593) (lf 3449251)) (node (lf 11476967587) (lf 69823216672799) (lf 69825364418591) (lf 3391835)) (node (lf 129204361732267) (lf 119310502125765) (lf 131407411962027) (lf 1474612))) (node (node (lf 385055) (lf 103916265447603) (lf 14430134467) (lf 206716306915384)) (node (lf 120409073901723) (lf 105016045559979) (lf 136354006221000) (lf 3326223)) (node (lf 99517145063587) (lf 1597507) (lf 876643) (lf 3309935)) (node (lf 7315267629) (lf 58829979639883) (lf 16980484331) (lf 139650191573046))) (node (node (lf 12013756563) (lf 11437260579666835947542) (lf 121510599237781) (lf 1153060609204256988)) (node (lf 10805813397) (lf 8389107771) (lf 999920078253867210) (lf 3522869)) (node (lf 127005338443943) (lf 5704851525) (lf 892965) (lf 3375485)) (node (lf 4228243499) (lf 5167996997) (lf 17114718443) (lf 139651399532616))) (node (node (lf 116558702747794) (lf 66524279136309) (lf 12617996333166656897046) (lf 140754603065534)) (node (lf 10671579287) (lf 139100905971885) (lf 139103053766869) (lf 3490115)) (node (lf 101716168335497) (lf 118210990497987) (lf 8121016361) (lf 102265856147496)) (node (lf 3288719401) (lf 7449731143) (lf 17248936173) (lf 1785946)))) (node (node (node (lf 1597603) (lf 12148170899) (lf 6107603027) (lf 1859795)) (node (lf 50031738724379) (lf 136351858475188) (lf 5973401673) (lf 3227913)) (node (lf 12013854883) (lf 140200551866543) (lf 122610245099679) (lf 3277149)) (node (lf 102816082649251) (lf 119310502125705) (lf 1071986469458690218) (lf 138550545711156))) (node (node (lf 1695919) (lf 99517816152213) (lf 8043744303020015894674) (lf 136905573990584)) (node (lf 981886983818403986) (lf 105015911276699) (lf 52233044189259) (lf 3195163)) (node (lf 98967590576290) (lf 97322144410151951708749891) (lf 6913024067) (lf 3424627)) (node (lf 12684992683) (lf 129206509478091) (lf 139104127639725) (lf 1523770))) (node (node (lf 3556941843) (lf 105015777091751) (lf 134705007206549) (lf 2089087)) (node (lf 14832345237) (lf 4094074925) (lf 999919527894007962) (lf 3506487)) (node (lf 127005875298467) (lf 117111478853827) (lf 61029808365639) (lf 3473789)) (node (lf 11879702699) (lf 13758980293) (lf 16040911055) (lf 126458065109076))) (node (node (lf 3691241495) (lf 3825655849) (lf 119311441748167) (lf 17249067261)) (node (lf 14966579351) (lf 1135011022429913244) (lf 139103053717709) (lf 3162443)) (node (lf 6789194545579406164104) (lf 127008023060679) (lf 598057) (lf 119858042454056)) (node (lf 11879702697) (lf 14966989007) (lf 17248936113) (lf 139652607492186)))) (node (node (node (lf 145140367032329) (lf 12550824099) (lf 5839151123) (lf 16980582645)) (node (lf 10404368998033204142098) (lf 33539064487963) (lf 8120901717) (lf 3260685)) (node (lf 8338730055520019054755) (lf 860289795624386718) (lf 140202699579551) (lf 3375461)) (node (lf 837765199746654370) (lf 119311039013001) (lf 1941613) (lf 116560447045686))) (node (node (lf 3422740499) (lf 6936804533563976614036) (lf 12544200349672429731908) (lf 208915598770236)) (node (lf 2214830101) (lf 855787295844221082) (lf 12765570287955625000986) (lf 3227941)) (node (lf 56628540153895) (lf 13624729795) (lf 15504007363) (lf 3375481)) (node (lf 15906250925) (lf 120410416439491) (lf 1957999) (lf 138550948364346))) (node (node (lf 5704491029) (lf 105015642742935) (lf 9003002018649834406036) (lf 210015244501054)) (node (lf 4228128799) (lf 8389107741) (lf 51133398294557) (lf 3440955)) (node (lf 1035927981531652258) (lf 116561924366530) (lf 130857387704518) (lf 3383707)) (node (lf 11745452199) (lf 14832771277) (lf 140203773485287) (lf 139652204838996))) (node (node (lf 118208171532435) (lf 8120639541) (lf 118211661586583) (lf 3162371)) (node (lf 270365) (lf 4228341815) (lf 1135028616763703452) (lf 3490133)) (node (lf 828759099802173576) (lf 127008023109831) (lf 13355938164705535475754) (lf 136350717116456)) (node (lf 3691421747) (lf 16040714443) (lf 140753462198448) (lf 2064508)))) (node (node (node (lf 1417373) (lf 11363464596172608782372) (lf 14698586323) (lf 16980549813)) (node (lf 120407060603027) (lf 11584834534455804051482) (lf 136903762043081) (lf 3211535)) (node (lf 3557105701) (lf 1144019320927797406) (lf 1144036915530023070) (lf 3391851)) (node (lf 1053944579064422562) (lf 972891882211819656) (lf 68726792478797) (lf 126456051843126))) (node (node (lf 12013707411) (lf 9002857884217955877012) (lf 119311307530389) (lf 141304224653533)) (node (lf 6241624093) (lf 1548349) (lf 122610379350171) (lf 3375413)) (node (lf 96218610196643) (lf 15235375299) (lf 1053968771877191842) (lf 3506553)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 69826438291535) (lf 126457259802696))) (node (node (lf 117108525670547) (lf 855784546461073558) (lf 1761367) (lf 141304358887615)) (node (lf 4228112407) (lf 103916399665309) (lf 68725718556701) (lf 3408193)) (node (lf 101716168335525) (lf 56630687948871) (lf 1071983720075411622) (lf 3506559)) (node (lf 16040452263) (lf 15906611405) (lf 140203773485231) (lf 128657222615126))) (node (node (lf 117658348609682) (lf 466985) (lf 972895731106496662) (lf 3227907)) (node (lf 2885984291) (lf 8523341871) (lf 69825364451415) (lf 3424599)) (node (lf 58827831861283) (lf 1035945575865450695) (lf 131407546245291) (lf 102266661453876)) (node (lf 3959873587) (lf 8781650092566125297862) (lf 140753327751344) (lf 138553901154406))))) (node (node (node (node (node (lf 141841429446674) (lf 138555109113976) (lf 141841429446674) (lf 141841429446674)) (lf 12282405043) (lf 114912791199944) (lf 2007267)) (node (lf 10330573028832359645192) (lf 136901614297257) (lf 66526426882133) (lf 3514795)) (node (lf 12013838499) (lf 105015911309487) (lf 12913148743045081579550) (lf 3440987)) (node (lf 102815948431523) (lf 110514274869385) (lf 131407411765419) (lf 126455917625396))) (node (node (lf 148439304618014) (lf 101716973740181) (lf 14430134419) (lf 141303956054201)) (node (lf 120409073868947) (lf 105016045559963) (lf 136354006204616) (lf 3375385)) (node (lf 99517413499043) (lf 5033730115) (lf 811075) (lf 3482023)) (node (lf 7315234853) (lf 58829979607107) (lf 15906726093) (lf 109963645616186))) (node (node (lf 14161240211) (lf 11437233557518980268054) (lf 119311307415701) (lf 1153060609204256956)) (node (lf 12684894365) (lf 33539064504365) (lf 999920078253867162) (lf 3359031)) (node (lf 127005875314855) (lf 5704884293) (lf 1603340847549022244) (lf 3391869)) (node (lf 7449468971) (lf 6241755205) (lf 16040943823) (lf 117661971955796))) (node (node (lf 116560313417877) (lf 3825655849) (lf 12617969311018801217558) (lf 140754602934462)) (node (lf 12819095707) (lf 139100905971869) (lf 121510733455517) (lf 3178821)) (node (lf 101716705222821) (lf 127007083520195) (lf 6912811049) (lf 109962437656616)) (node (lf 3288703017) (lf 7449862223) (lf 16040960209) (lf 126458467762266)))) (node (node (node (lf 13020446866) (lf 12550856883) (lf 5704933443) (lf 1859763)) (node (lf 50031738740763) (lf 136351858475176) (lf 8120901719) (lf 3178765)) (node (lf 15235080355) (lf 140200551866527) (lf 140202699612367) (lf 3318163)) (node (lf 129204361715875) (lf 119311039013061) (lf 1071986469458493610) (lf 139650057355316))) (node (node (lf 13825851550) (lf 103916265447573) (lf 1744981) (lf 2072701)) (node (lf 2214830107) (lf 105015911211163) (lf 52233044189211) (lf 3244315)) (node (lf 98967590600869) (lf 13356277955) (lf 6913024035) (lf 3506547)) (node (lf 15906218155) (lf 120410282221763) (lf 16980484301) (lf 126456320278586))) (node (node (lf 5704425491) (lf 105015777091735) (lf 134704470204565) (lf 69826438225983)) (node (lf 14832607389) (lf 4094074909) (lf 1810525) (lf 3522871)) (node (lf 127005875364007) (lf 117111747289283) (lf 131407143526599) (lf 3506557)) (node (lf 11879702695) (lf 14832738507) (lf 16040911023) (lf 128657088397396))) (node (node (lf 5838921751) (lf 8120639543) (lf 122610110881991) (lf 17249067257)) (node (lf 14966841503) (lf 1135011022429847708) (lf 139103053717661) (lf 3375445)) (node (lf 828759099802173604) (lf 118211393151171) (lf 1925227) (lf 1376296)) (node (lf 11879686313) (lf 16040730831) (lf 16040730801) (lf 1884262)))) (node (node (node (lf 1376393) (lf 12550824083) (lf 6107586627) (lf 16712114389)) (node (lf 102815008792731) (lf 34638576115739) (lf 8120901705) (lf 3293453)) (node (lf 1351717) (lf 1144019321196298414) (lf 1144036915530088654) (lf 3391845)) (node (lf 1053937981860438178) (lf 972891882211819716) (lf 8389501035) (lf 117659958689846))) (node (node (lf 5570256915) (lf 9002857885867424759972) (lf 12544200349672429731860) (lf 208915598639164)) (node (lf 6241394717) (lf 855787295844155546) (lf 12765570287955624935450) (lf 3309863)) (node (lf 56628540137507) (lf 14161600707) (lf 15504007331) (lf 3408249)) (node (lf 12684992677) (lf 129206509461699) (lf 69826438324327) (lf 139650460008506))) (node (node (lf 5704687637) (lf 855785096552530086) (lf 9002984002601856041108) (lf 1720444884026638398)) (node (lf 6375612447) (lf 68723570810925) (lf 68725718605901) (lf 3522875)) (node (lf 1384489) (lf 1630279) (lf 130857387704486) (lf 3408255)) (node (lf 12819226795) (lf 15906513101) (lf 131407411994831) (lf 119861129461846))) (node (node (lf 118209782145171) (lf 3825639465) (lf 122609976533143) (lf 3187075)) (node (lf 1319070) (lf 8523341883) (lf 1135028616763637916) (lf 3539285)) (node (lf 828759099802157192) (lf 963883583378350274) (lf 13355929156955920744490) (lf 138549740404776)) (node (lf 3959857203) (lf 14966972615) (lf 130857723101360) (lf 2080894)))) (node (node (node (lf 1679517) (lf 11363464596172608782356) (lf 14295916739) (lf 16443416757)) (node (lf 120409073885339) (lf 11584834534455803985946) (lf 136903762026697) (lf 3244303)) (node (lf 3557138469) (lf 1441185969646010416) (lf 1144036915261587614) (lf 3441003)) (node (lf 3288703019) (lf 972891882211803272) (lf 68726792478765) (lf 128655075131446))) (node (node (lf 10403111059) (lf 9002857885867424645268) (lf 121510330785941) (lf 141304224653501)) (node (lf 10537361557) (lf 4094124085) (lf 121510733439179) (lf 3391797)) (node (lf 100616656707747) (lf 8338874188302428700867) (lf 811045) (lf 3539321)) (node (lf 1433647) (lf 1053955576194228418) (lf 69826438291503) (lf 128656283091016))) (node (node (lf 117110136283283) (lf 1515577) (lf 52232641470487) (lf 141304358756543)) (node (lf 6375596055) (lf 139100906021045) (lf 12839352759550854397980) (lf 3440961)) (node (lf 92919941079177) (lf 12027736546106405347394) (lf 991335) (lf 3539327)) (node (lf 16040583343) (lf 8707854109071898132676) (lf 140203773452495) (lf 136353804124246))) (node (node (lf 117659959222418) (lf 8120639529) (lf 999917878962077846) (lf 3260675)) (node (lf 2886000675) (lf 8523341855) (lf 69825364451407) (lf 3490135)) (node (lf 10994736874783114616866) (lf 1035945575865442498) (lf 130307900334283) (lf 116560312827956)) (node (lf 3691405347) (lf 114912858317001) (lf 811091) (lf 139653412798566))))) (node (node (node (node (node (lf 1335443) (lf 139654620758136) (lf 1335443) (lf 1335443)) (lf 12550840499) (lf 1728595) (lf 2007251)) (node (lf 10330573028833030750216) (lf 136901614280873) (lf 5973401685) (lf 3547567)) (node (lf 15235063971) (lf 105015911309471) (lf 122610245099727) (lf 3490139)) (node (lf 129204227498147) (lf 119311039013063) (lf 129207851638955) (lf 128654940913716))) (node (node (lf 1433759) (lf 103915996995749) (lf 14698569923) (lf 140754200461528)) (node (lf 837756402579759250) (lf 103916399648923) (lf 1794139) (lf 3490073)) (node (lf 99517413531813) (lf 5033746499) (lf 811043) (lf 3359091)) (node (lf 11879686315) (lf 12175256455500821782594) (lf 15906726061) (lf 116560715481146))) (node (node (lf 7748434236364146507923) (lf 11437260579666835849238) (lf 134705007206597) (lf 1153060609204125884)) (node (lf 14832378013) (lf 33539064504349) (lf 999920078253801626) (lf 3408183)) (node (lf 100617059360931) (lf 11953868503918762827842) (lf 1892455) (lf 3416479)) (node (lf 7449468967) (lf 7315628109) (lf 16040943791) (lf 119860995244116))) (node (node (lf 1237015) (lf 466999) (lf 12617996333166656798742) (lf 140203706269886)) (node (lf 14966579355) (lf 851282596235411612) (lf 139103053766861) (lf 3227975)) (node (lf 97318121808009) (lf 118211393167559) (lf 991305) (lf 116559507521576)) (node (lf 1369121227842879528) (lf 14027448523) (lf 16040960177) (lf 136354072559706)))) (node (node (node (lf 1122313) (lf 12282388643) (lf 5704933395) (lf 1728691)) (node (lf 50031738707987) (lf 136351858458792) (lf 66526426865737) (lf 3195149)) (node (lf 12013887651) (lf 140200551833775) (lf 140202699612319) (lf 3342687)) (node (lf 129205167055019) (lf 114912455598217) (lf 1062978719843958954) (lf 102266795671606))) (node (node (lf 1204243) (lf 134702859493557) (lf 51132995624981) (lf 68726792364093)) (node (lf 1946378261) (lf 102816351084699) (lf 51133398278171) (lf 3277083)) (node (lf 1368103) (lf 13624713411) (lf 7181459491) (lf 3539315)) (node (lf 11879686309) (lf 129206375243971) (lf 16980484269) (lf 128655343566906))) (node (node (lf 46732801122323) (lf 101717107859607) (lf 9003002018649834406084) (lf 210015244632158)) (node (lf 8117414157133615939732) (lf 8389107765) (lf 51133398294605) (lf 3359035)) (node (lf 819750800968704162) (lf 117111747322053) (lf 131407143526567) (lf 3539325)) (node (lf 12819243183) (lf 15906480331) (lf 17114718415) (lf 136353669906516))) (node (node (lf 47832447049751) (lf 3825639465) (lf 122610110881943) (lf 17249050873)) (node (lf 8191210140627843104918) (lf 1135011022027194524) (lf 1135028616763703500) (lf 3391829)) (node (lf 792726454291169416) (lf 127007486173379) (lf 61030211084331) (lf 126455112319016)) (node (lf 97318457409704) (lf 13893198023) (lf 17248919729) (lf 1917034)))) (node (node (node (lf 1638537) (lf 6863008549520194945170) (lf 6107586579) (lf 16712114357)) (node (lf 120407194837147) (lf 94902964506261946789871642) (lf 119311441764553) (lf 3326221)) (node (lf 3557072931) (lf 1144019321196298398) (lf 1004422578034032798) (lf 3424613)) (node (lf 1053944579064430763) (lf 936859236700815496) (lf 7315742797) (lf 119858981978166))) (node (node (lf 10134659219) (lf 9002857885867424759956) (lf 12544182333624451366932) (lf 1711436585126035516)) (node (lf 4093878293) (lf 846779546229620890) (lf 12765570287405265141786) (lf 3309867)) (node (lf 56628540203047) (lf 15235342531) (lf 15772442819) (lf 3424633)) (node (lf 15906218149) (lf 129207314800843) (lf 69826438324303) (lf 116561655005256))) (node (node (lf 46732801187861) (lf 855785096552530070) (lf 9003002017000365523092) (lf 1720444884026638398)) (node (lf 4228112411) (lf 68723570810909) (lf 68725718605853) (lf 3350935)) (node (lf 2751782949) (lf 56630687899719) (lf 127008761233574) (lf 3441023)) (node (lf 16040452267) (lf 14832738501) (lf 131407411994799) (lf 1753174))) (node (node (lf 118209782210711) (lf 66524279119913) (lf 999917878962176198) (lf 3195139)) (node (lf 1319068) (lf 4228309023) (lf 1135028616360984732) (lf 3359063)) (node (lf 1400875) (lf 1035941177416278210) (lf 13355938164155175485482) (lf 139649252048936)) (node (lf 3557187619) (lf 16040714439) (lf 1153052362329948336) (lf 128658296356966)))) (node (node (node (lf 1679533) (lf 11363446580124630417428) (lf 14295916691) (lf 1135043461982617780)) (node (lf 102815008776339) (lf 11584825526706189451290) (lf 119311374647496) (lf 3260687)) (node (lf 10773132750418941878306) (lf 1441185969646010400) (lf 1859683) (lf 3457387)) (node (lf 3020251173) (lf 1663051) (lf 8389501005) (lf 136351656640566))) (node (node (lf 12013723795) (lf 1499191) (lf 121510599237829) (lf 141304224522429)) (node (lf 12684861595) (lf 4094124077) (lf 121510733373595) (lf 3424565)) (node (lf 127004935774371) (lf 1613893) (lf 7315677253) (lf 3187075)) (node (lf 4228259887) (lf 1053962173398221003) (lf 13503516619794991923246) (lf 136352864600136))) (node (node (lf 117110136348821) (lf 3825655861) (lf 47834326425623) (lf 140203773386943)) (node (lf 10805829783) (lf 139100906021037) (lf 12839492372788972978204) (lf 3522881)) (node (lf 101716705222823) (lf 12027736550504854519879) (lf 843849) (lf 98967321215016)) (node (lf 8781505959783715651750) (lf 1695823) (lf 140203773452463) (lf 138552827412566))) (node (node (lf 117659959279767) (lf 991289) (lf 999917328870719638) (lf 3350935)) (node (lf 6644097059) (lf 69823216705591) (lf 69825364451359) (lf 3539287)) (node (lf 96218878664867) (lf 1646665) (lf 130307900334251) (lf 117659824472116)) (node (lf 3691405331) (lf 14027448525) (lf 811059) (lf 136355146301546))))) (node (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 12148170915) (lf 5839167571) (lf 2007219)) (node (lf 1269787) (lf 101717040857256) (lf 66526426882121) (lf 3383707)) (node (lf 11476983971) (lf 140200551866551) (lf 140202699612375) (lf 3178845)) (node (lf 129205167038635) (lf 114912455614601) (lf 1071986469458690250) (lf 136351522422836))) (node (node (lf 1695903) (lf 103915996995733) (lf 14698569875) (lf 140754200461496)) (node (lf 981871590655615122) (lf 105015911276715) (lf 52233044189267) (lf 3162395)) (node (lf 94569275629730) (lf 6644392003) (lf 7181492323) (lf 3391859)) (node (lf 11611234469) (lf 120410416455883) (lf 139104127639757) (lf 117660227125306))) (node (node (lf 1220629) (lf 101717107957927) (lf 121510330671253) (lf 1139544861982818492)) (node (lf 12684861589) (lf 68723570860085) (lf 990912328639266970) (lf 3424567)) (node (lf 127005338427555) (lf 112713432342723) (lf 7449927751) (lf 3441021)) (node (lf 7449600047) (lf 14027432139) (lf 17114718439) (lf 1736788))) (node (node (lf 3691175955) (lf 8120639543) (lf 12617996332616565440534) (lf 141304359002361)) (node (lf 12819095703) (lf 1135011022429913260) (lf 139103053766813) (lf 3342663)) (node (lf 101716705222793) (lf 127007486189767) (lf 991273) (lf 117659019165736)) (node (lf 11879702701) (lf 14027448519) (lf 17248936145) (lf 138553095848026)))) (node (node (node (lf 4899282953) (lf 12282388627) (lf 6107619411) (lf 134155586912434)) (node (lf 10404224882845128286226) (lf 1531963) (lf 5973385289) (lf 3244301)) (node (lf 15235113123) (lf 140200551833759) (lf 140202699579599) (lf 3514795)) (node (lf 129205167022243) (lf 119310502109321) (lf 1071985919098699946) (lf 109963377180726))) (node (node (lf 1812111379) (lf 103915996881045) (lf 51132995510293) (lf 208915598770268)) (node (lf 6241361947) (lf 855787295844221098) (lf 12765570287955625001034) (lf 3178789)) (node (lf 30239321546787) (lf 15235326147) (lf 15772475619) (lf 3252619)) (node (lf 12685025453) (lf 129207314784459) (lf 1135037413930401964) (lf 136351925076026))) (node (node (lf 3557007381) (lf 105015642841239) (lf 8117540287063797563540) (lf 210015244632126)) (node (lf 2214846491) (lf 8389107757) (lf 68725718605909) (lf 3391803)) (node (lf 1035923583082487970) (lf 112163609419970) (lf 131407143297191) (lf 3359103)) (node (lf 16040468655) (lf 14027432133) (lf 17114718383) (lf 138552693194836))) (node (node (lf 100615985488019) (lf 466997) (lf 122609976631447) (lf 141304291885304)) (node (lf 270367) (lf 1564735) (lf 995415378645057692) (lf 3424597)) (node (lf 828755251310133384) (lf 127008023044291) (lf 13355938164705535475786) (lf 128654135607336)) (node (lf 1466419) (lf 14966972619) (lf 140753462198480) (lf 2031736)))) (node (node (node (lf 147339658756124) (lf 1482805) (lf 14430150867) (lf 16980549845)) (node (lf 102814874558611) (lf 11584834534455804051498) (lf 136903762043093) (lf 3162383)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 1144036915530088606) (lf 3359083)) (node (lf 1053944578930204834) (lf 972888033719779464) (lf 7315742765) (lf 1490998))) (node (node (lf 10403094675) (lf 9002839869819446395028) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (lf 6241361941) (lf 855786745484361882) (lf 122610379350219) (lf 3178801)) (node (lf 10847144907794660253730) (lf 14161633475) (lf 15772442787) (lf 3449251)) (node (lf 15906349229) (lf 129207314768067) (lf 69826438324271) (lf 1638472))) (node (node (lf 99516339626131) (lf 828762948696850582) (lf 9003002018649834291348) (lf 141304358887647)) (node (lf 6375596059) (lf 103916399665325) (lf 68725718556749) (lf 3375425)) (node (lf 97318121824421) (lf 56630687883331) (lf 130857387475110) (lf 3473791)) (node (lf 12819226791) (lf 15906480325) (lf 140203773485263) (lf 126458199326806))) (node (node (lf 100066162565266) (lf 8120639541) (lf 999917878962176150) (lf 3219847)) (node (lf 1335331) (lf 8523341879) (lf 1826911) (lf 3408215)) (node (lf 58827831877675) (lf 1035945575462789314) (lf 131407546245323) (lf 100067638165556)) (node (lf 3557187603) (lf 16040845519) (lf 140753461969072) (lf 136354877866086)))) (node (node (node (lf 13691617436) (lf 11363464596172608667668) (lf 14698602707) (lf 2039929)) (node (lf 120407194820755) (lf 11584834533905444192282) (lf 136354006221012) (lf 3293455)) (node (lf 95119098552483) (lf 1441184869865881632) (lf 843875) (lf 3285391)) (node (lf 7315234859) (lf 58829979623499) (lf 8389500973) (lf 138550679928886))) (node (node (lf 14161207443) (lf 11437260579666835947558) (lf 134705007239381) (lf 139104664395965)) (node (lf 14832345243) (lf 4094124061) (lf 122610245001371) (lf 3506485)) (node (lf 100617059377319) (lf 5704818755) (lf 7315677221) (lf 3219847)) (node (lf 7449485359) (lf 1679437) (lf 16040943847) (lf 138551887888456))) (node (node (lf 98966516703378) (lf 3825655861) (lf 12617996333166656897094) (lf 140754603065566)) (node (lf 12819112095) (lf 139100906021021) (lf 121510733455565) (lf 3547567)) (node (lf 97318121824393) (lf 113812943986883) (lf 843817) (lf 100066832859176)) (node (lf 1450033) (lf 7449731147) (lf 9372022478413690945710) (lf 139652339056726))) (node (node (lf 5972959253) (lf 101717107974313) (lf 1777753) (lf 3416479)) (node (lf 11208532131) (lf 69823216672815) (lf 69825364418639) (lf 3359067)) (node (lf 102816082665643) (lf 114912455614661) (lf 130307900137643) (lf 119858847760436)) (node (lf 3959840803) (lf 14027448521) (lf 679987) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbc3e384830fa9 0x99c13887769013 0x1f5424387b69017 0x203613d875e890f) (w 0x1882407c121046d 0x50c2aa48119012 0x155240ac3691027 0xcb42c34817827a)) (q (w 0x1a043a34819865e 0x207634c80229037 0x8c33a873f0d31 0x4cc09a881f8006) (w 0x4d61d8833a8267 0xd7e302860306be 0x11d2410c3410f6d 0xb34318482386d2))) (q (q (w 0x209e17e864e904b 0x191a409c60b1025 0x142c26048298c2e 0x169c00f482b876a) (w 0x199c33045a78b52 0x20be333865e905b 0x1b0a418c5ad003d 0x1cf434548338ea2)) (q (w 0xc41ac0170ce2 0x14d41db858c906f 0x19c633880029073 0x1a3600b86770d19) (w 0x19a4320483b8d32 0x20fe3348642907b 0x163c0db83cd003d 0xb7c2d348418b12)))) (q (q (q (w 0x2116272801e9087 0x20d6001811b1069 0x1982423c6870dd5 0x14bc30748498b82) (w 0x19fc35d821a9097 0x213e2d08586909b 0x1bd2410c8210f8d 0x1ac1204847908e)) (q (w 0x214e05184c290a3 0x215615880eb0985 0x198242bc0cb0561 0x19a432f48598cd2) (w 0x217620e860e90b7 0x217e18585110cc9 0x1e02430c0470865 0x1d14399486380a6))) (q (q (w 0x219e2e6865e90cb 0x19a433148698cd2 0x21b6184802a90d7 0xf34320486f8616) (w 0x21ce335865e90e3 0x1c5a43ac1db0055 0x21de3a087178ea2 0x14842c988250ade)) (q (w 0x14842c9856e90f3 0x21f630a860e90f7 0x163a43fc5bf0b1d 0xfd443a4881831e) (w 0x1ba439e86e290eb 0x105c24b84768dc7 0x19d429180028dd3 0xf2c43846778cee))))) (q (q (q (q (w 0x7cc163821890e3 0x155430484789107 0x95a442c3690932 0x1aea443c2030502) (w 0x125423c486590ca 0x1cbc3724889882e 0x222e1b485548dcb 0x1be4446c7370ea9)) (q (w 0x224622f8655111f 0x1b32449c3691111 0x225614b86cd8d0e 0x11f244bc2bb052d) (w 0x1d443a748998a0e 0x18a244ec7311137 0x1bb244fc615050a 0x1c3c35f48a18e8a))) (q (q (w 0x1a0e34186f09147 0x2296101827f04ad 0x188244ec89d0c41 0x1bb433f88a78e66) (w 0x1b0634286c08cff 0x193a376c3b70991 0x154a454c6870e9e 0x142423e48ab8b62)) (q (w 0x22be27b8476915b 0x1892458c8330d71 0x125c31248b38932 0x18a245bc613116b) (w 0x18a245cc6150502 0x1d0a45dc613092e 0x22fe39988bd8e8a 0x1322460c5c70cc1)))) (q (q (q (w 0x1c92461c505076a 0x231630086b90ea2 0x952463c2c10c65 0x10d2464c2030502) (w 0x185431348cb880e 0xb6c15848cd8502 0x1a1c3a78650919f 0x117c1f0864c91a3)) (q (w 0x234e46886b887c3 0x1aa246ac49b0c51 0x24434c86a98e7e 0x81415846998046) (w 0x19441f1864e91af 0x236e075831891b3 0x1a9a46ec6110c49 0x1a0439a46a78e7a))) (q (q (w 0x1b0c3a886d68d03 0x2236446864e8e6b 0x1a9246fc497113d 0x1d1438946a58e1e) (w 0x1aee3a286ba8e27 0xaa470c7390c41 0x50c45248e383ae 0x23961b48550914b)) (q (w 0x143c473c5db0cbd 0x82c18382b091d3 0x23b60a1855291d7 0x1bba477c61311a9) (w 0x206c35e48f19036 0x20c62d588309037 0x1892479c81b0c65 0xa0c31448f588fe)))))) (q (q (q (q (q (w 0x23e62dc864c91ef 0xdd247dc0a3056d 0x182c2c448fd8656 0x2406163829891ff) (w 0x19f6011867d0d41 0x1d4437a46a18e1a 0x2416423845e9207 0x117a37cc7370df1)) (q (w 0xbdc3284907911e 0x242e2e088729213 0x18bc486c89b0e81 0x244617b864e921f) (w 0x8fa489c8a10e65 0x171c2a94915825a 0x2466102884a922f 0x154248dc13902e1))) (q (q (w 0x99c310491d8b92 0x24861b38550923f 0x248e2e683ff0bed 0x24961f883e50bed) (w 0x1d8a422c4e71089 0x1db2493c55d0abe 0x249e49387b90ad2 0x24a63ef84970fa1)) (q (w 0xd42495c5cb0bed 0x12643ea492d87aa 0x532498c7b7125f 0x24ce2a885550b96) (w 0xaa49ac00906de 0x172c2e4893780ea 0xdbc49a855108fa 0xdc448e49358842)))) (q (q (q (w 0x24e643883b8923b 0x172c49dc1470aa5 0x24fe0a18170927b 0x20c24a0c03d00ed) (w 0x1914321894389d6 0x106426149458c2e 0xba400c82e6928f 0xcb41e4835085cf)) (q (w 0x1a7c385872085d3 0x230a2dec0230b7a 0x14c10d4721883e 0x252616686329187) (w 0x117a4a5c5930c5d 0x19cc338494d86aa 0x101c02984328ce3 0x253e13b86208ce7))) (q (q (w 0x862345c68b002d 0x254613881f30576 0x2442465c0531195 0x164c41249118b66) (w 0x25560f8824092a7 0x8a4abc35308c5 0x1cfc33a483b9076 0x8fc44686c68ceb)) (q (w 0x22360fc86008e7f 0x1a8a4acc5930c61 0x189a4adc6c30ea2 0xbc4120495d8cda) (w 0x7e4120495f80d6 0x1a1634286dc92c3 0x132236ec5390c1d 0x9f431049638776))))) (q (q (q (q (w 0x259e0a4855492cb 0x10ca4b4c1490ab1 0xa14313496b880e 0x25be141825692db) (w 0x11824b8c4070861 0x240c398497380d6 0x2416482896a92eb 0x10c24bbc2b90c65)) (q (w 0xd541a0845f108e 0x1d143934979880e 0x1c29c497b8dee 0x1c3c364497d800a) (w 0x12444b246c98df6 0x1a1c3a7890892ff 0x1d3e29785868d0f 0x1b1a33fc67f0865))) (q (q (w 0x26063aa86c78e6e 0x18a24c1c0530439 0x160415b49858932 0x26264be860e930f) (w 0x8e245ac6171169 0x7c410c498b80b6 0x263e08c8218931b 0x18ca4c8c90d0c99)) (q (w 0xb1c3194993921a 0x265e2c885f2932b 0xedc41c82ad0991 0x21dc2b849998c1a) (w 0x1c051896290ef 0x266e20b882292c7 0x10a234dc69b0045 0x193a214c0050012)))) (q (q (q (w 0x228c10d499d85e6 0x105c23a46f18de2 0x244e48984309147 0x197a4cfc2150c1d) (w 0x268e33489a18b8e 0x1c1b7807708f9 0x269e02080a4934b 0x1b2a4d4c585056d)) (q (w 0x16c11a46cb8dbe 0x1d1c36382409357 0x266e24a899a935b 0x7c44a4825d1359) (w 0x26c62c284c8935f 0x193246ec66711b9 0x26ce37d870f0eb2 0x189238ac7370e29))) (q (q (w 0x183a4dac6110cda 0x1cdc37749b78416 0x26e62df85508ddf 0x8624ddc7470c69) (w 0x25ec22f49bd83e6 0x31c41849bf8c02 0x270e19683ba9383 0x1eda34bc73d0d2d)) (q (w 0x25ec4b9473d8aba 0x2f4263488d911a 0x147c29087f492f7 0x131419b83ba938b) (w 0x244cf43378986 0x157449849c7800e 0x19a430886251393 0x21bc28886629397))))))) (q (q (q (q (q (q (w 0x125c22849cd8056 0x7c43c649cf882e 0xc3401549d183e6 0x275610b828713a7) (w 0x17c42fb85ab0805 0x27541418311039a 0x144431386250932 0x19ac32f86610a1e)) (q (w 0x272c3f549d58c22 0x272e4ea84590b8e 0x5324eac66b0c49 0x155c29981d70492) (w 0x198423586270aa2 0x22cc49385c71346 0x237646e86110cd6 0x275e0f485cf0bed))) (q (q (w 0x19824ecc50f10d1 0x27762e789db8612 0x276433589cb139a 0x276647185569397) (w 0x1e024efc8b3124d 0x272c46e8627050a 0x180246ec66b0c22 0xbc411f47278e4e)) (q (w 0x278613189cb83f2 0x1eb21e9c3d30805 0x31c03049e38582 0xc5a4f2c2370466) (w 0x7417249e781d6 0x13a400f49e98036 0xfd42f949eb89d6 0x1eda4f6c37307ce)))) (q (q (q (w 0x27be041876b001e 0x27c6035848908c5 0x19424b3c53312cd 0x27d618089f38a02) (w 0xc4e18a80250625 0xc5607380eb0dd1 0x6dc05e8871003d 0x19144a389f78982)) (q (w 0x9624fcc41909c2 0xbf414c49fb8292 0x50c12949fd83f2 0x2626021898893ff) (w 0xadc15780bd1081 0x280e2ad87c89403 0x183a502c40f0f89 0x141c3324a07883e))) (q (q (w 0x282e1b084749413 0xaba506c36108f1 0x16cc3264a0f831e 0x1d143a186309423) (w 0x284e1b185508e87 0x28560848107055d 0x25ca50bc1010251 0x11c10d4a198bfe)) (q (w 0x28760c682ae9437 0xa47fc8ff055d 0x22f437b46758cea 0x2886207845e943f) (w 0x1c2c3494a2389f2 0x2dc10d4693802e 0x71c0e2823e944b 0x28a60d58192944f))))) (q (q (q (q (w 0x190a34bc6970045 0x61c1574a2b8c32 0x168c2d2801e945b 0x28c607282b0945f) (w 0x1ed2519c7430e65 0x1d1438c47b58aca 0x28d627c87c48e33 0x86435ec7370d79)) (q (w 0x28ce5198620946f 0x214238ec7230e39 0x107c23a472384be 0x28ee29785589473) (w 0xfae2f883eb0bf1 0x28f61fb83e90bed 0x156251fc3b50b0d 0x741764a4186e2))) (q (q (w 0x291606584f51487 0x291e09081250325 0x4b42ff89570aad 0x1bd44abc2450482) (w 0x188439887510d86 0x270a361c48b00d6 0x184c4e746f58792 0x273e0d38a169387)) (q (w 0x21fa50bc533102d 0x14cc49e487f8a5e 0x292630a896c927b 0x27ea467c205119d) (w 0x109c4b149fb841a 0x106020898892c7 0x1b0a408c8110fdd 0x14dc44046c384d6)))) (q (q (q (w 0x19e633c80029103 0x5a001c67b0005 0x1a3c00b467b8d22 0x5e34a80168d1f) (w 0x8a348c69d0045 0x1b8419440238d3e 0x1a5639286008653 0x180234ec7290c01)) (q (w 0x1cb4300469f8e56 0x1b8638786fa8c03 0xca237dc70f0e09 0x1b7c36943298e1e) (w 0x1b7e3a886fe8da7 0x1b3a34ac7510d29 0x1d1438046cf8e8a 0x1c063a287268dff))) (q (q (w 0x1a2234ec7370d39 0x1cbc35846898e5e 0x19e639786788d63 0x19ea001c71f0005) (w 0x1c7c348467b8e3e 0x8e38580228d23 0x25e200bc6d5002d 0x10844d246d58902)) (q (w 0x1c2e29889348e0b 0x4c411f87350635 0x1c3e0fc82f104c6 0x1c7e2c381ab0b1d) (w 0x263a392c3b70675 0x49a393c1f304da 0x1ca611b82350366 0x1c7c00f472b80b6)))))) (q (q (q (q (q (w 0x220a396c4b709c6 0x1174121472f8232 0x14104872a88bb 0x6942c4472b8c36) (w 0x1cb626f872c8e6b 0x113239bc20910b9 0x11323a2c4530192 0x1f523a8c74509e6)) (q (w 0x1ac3ca485d8916 0x9e4132875e926b 0x25e629885508ebf 0x1eda4c4c85d0fdd) (w 0x1e2249c7ef0926 0x14d4307498f81d2 0x9c28949a58836 0x81c30745138a2e))) (q (q (w 0x9428d45178a6e 0x293617e86509497 0x2562527c9090f19 0x3940524a518582) (w 0x29562c9880094a7 0x293c52bc2f30ca1 0x29661f9837a949f 0x64252dc0e900f9)) (q (w 0x161a52ec58f0e3e 0x28bc2c44a5f945e 0x51c2ac4a61831e 0x29962b3877494c7) (w 0x1192533c26b1019 0xe2c2f94a6980d6 0x29b62ad87d694d7 0x29be3d682f10531)))) (q (q (q (w 0xc6a538c18f1401 0x14440154a738582 0xcac23c4a758a1e 0x6042c54a7788a6) (w 0x29ee0fc823e94f3 0x1fcc3f084f90fa9 0x1c9e15d872694fb 0x29fe13d82710eb9)) (q (w 0x2072540c40f08c1 0x159c3b04a838d52 0xbcc46987268ec3 0x2a162b3876691a7) (w 0x10c2543c55f0fed 0x234c3f94a898686 0x1c043a94a8b94fa 0x2a3e3a98a56951b))) (q (q (w 0x2a2e3c08a8b0ed5 0x1fca541ca83011d 0x159c3f74a918ca2 0x1c0254ac76b1527) (w 0x2a143ed4a9783e6 0x1d942b387cc950b 0x2a6e2b3876c9533 0x190254ec49b0c49)) (q (w 0x23441b4a9f8b42 0x2a861fa8372811b 0x1eda551c2fd0481 0x13ba240c7c70902) (w 0x45c10c44ef8196 0x1462161c2c3022f 0x224c47283f701d2 0x105433c4aa59336))))) (q (q (q (q (w 0x13dc03286e8882b 0x1dac45a8a92954f 0x19c245aca8b0fe2 0xb0a205c40b081a) (w 0x7cc4c142c383e6 0x10ca545c11904e6 0x2a7c265805311ea 0x1a5434185210fda)) (q (w 0x7cc54586b90d7e 0x1d6a47ac76b0c22 0x23d43f84a8b8da6 0x22d43e387e10812) (w 0x14a4295881e916b 0x1dac45a8a928a57 0xcb44bd48b58f02 0x126c1eb834f003e))) (q (q (w 0x1844270845108aa 0x294a47ac1b70832 0x7c43884c7006e 0x10644fc88f5018e) (w 0x13843228641036e 0xfbc37a48718c22 0x25ee2d3864291eb 0x130a4fcc6bd0e4d)) (q (w 0x27de322864113ee 0x1142529c1c30d31 0x86c310804708fe 0x15c2549c6bd0d02) (w 0x15410d45958b2a 0x2aae0f982c51553 0x1622556c40708c1 0x1f62557c537030a)))) (q (q (q (w 0x14bc2c44ab18a42 0x1034026867e9567 0x2ade04384c2956b 0xaa55cc3710055) (w 0x2ae423e8abb8a0a 0x15943b14abd883e 0x834107800a8ec7 0x2b0617887a0957f)) (q (w 0x22ba561c4070fbd 0x1d4c120865100ca 0x41c0c848af8d8a 0x25ac1e18434958b) (w 0x140c02984850822 0x1a2c354870d0122 0x78c34b881d0cfa 0x35c0e183e30156))) (q (q (w 0x193c328831d0636 0x1a0c36c8299052e 0x1afc35d86cd1136 0xaec17981f30d72) (w 0x16cc3f640ab84da 0x129405587268d7f 0x1d52055c7f30ed6 0x13dc13a8a571526)) (q (w 0x19144fb87ef0572 0x1064270861710e2 0x1fc43b580ab0f8e 0x22d414781f30fe6) (w 0x9d629286768157 0x1e0233bc5210f09 0x1af439740ab8156 0xf8627f83e08db3)))))))) (q (q (q (q (q (q (q (w 0x2aac10d804d0121 0x1b3414c887183e6 0x7cc3a387410d7a 0x67c44a86b8916b) (w 0x1364345819f8586 0x22d44ca863109ae 0xb1c34886970d5a 0x1a9c345489583e6)) (q (w 0x265414c84d710e2 0x22f43678aab0586 0x1a9e3aa87530d7a 0x7cc163889511b2) (w 0x21c63b584a504e6 0xa5c45ac6d90da1 0x2a4e0f982c70386 0xb1c54986a70c9d))) (q (q (w 0x1294438827303e6 0x22d414c46a78ed6 0x21c60f982c701ae 0x21c432886d90ea9) (w 0xbcc3b586a704e6 0x242353c7f30156 0x86c33d802f0d5a 0x67a161c1f30586)) (q (w 0x19ec384419f83e6 0x1af436844db89b6 0x2dc14c86d98436 0xf140cf84db015e) (w 0x7cc16389950c62 0x2a4c06b8698816f 0x194446c80ad005e 0x226c10d82990c9e)))) (q (q (q (w 0x1d1c3a086bd0d9a 0x2de0f982c7016e 0x2ac3b582f304e6 0x67e3f986a7094a) (w 0xc9e1ef8327103d 0x265234cc90d0ca1 0x1d3414c86510956 0x1ae436086cd1136)) (q (w 0xb1c3f082f30e5e 0x1dac0cf81f30156 0x2ae3f9876b04da 0x67e40e859d0d19) (w 0x18c2353c3c70805 0x164066472f8b3e 0x22d60fc8aa290e3 0x1a32055c0ab0f01))) (q (q (w 0xb145124aa3878a 0x13406b8a52858b 0x7cc10d8299052e 0x294e2b3876a944b) (w 0x1fe2162c1f30589 0xaec14c4ac78ac2 0x2b2e05d84549593 0x2b3605d803700bd)) (q (w 0x154a567c14b0ab1 0x3942634ad18296 0x2b56072804495a7 0x12d256bc5670ee5) (w 0x14dc3074ad98dfe 0x183a56ec20d15b7 0x188256fc427041e 0x2b4c2604ae194fe))))) (q (q (q (q (w 0x208e24c882295a7 0x22ba571c40708bd 0x106453e48af917a 0x206c10d4ae5882e) (w 0x2ba613988c295cf 0x1b12575c81b1329 0x1af410d4aed917a 0xa6402386d895df)) (q (w 0x7cc26584ab1386 0x35c26788948db3 0x1b343a68299132a 0x9cc57486b90d82) (w 0x1d1a139c2c703e6 0x29f436c899513f2 0x10ac46980b7094a 0x2de13682f3058e))) (q (q (w 0x133c26b80cf0585 0x2aac4ca8299063a 0x1af445e86cf0d0a 0x7cc3aa87530eb6) (w 0x9ca067c26d058e 0x194446c864f1526 0x9b405b87c7019e 0x1dac33687f105e6)) (q (w 0x1132055c0ab152a 0x10c205bc417092a 0x1a2434740cf8812 0xb0e05587f284e7) (w 0xd3a344cacd08a9 0x113436cc32d0792 0x234e0988a7a912b 0x10c2161c2c30f01)))) (q (q (q (w 0xf0c41b44cd899a 0x2a5629387009527 0x193a574c60508e9 0x1a842814a8d951a) (w 0x2bc613788c28d43 0x1d32579c6830d3d 0x22a43a046d38da6 0x3e40ce817a9153)) (q (w 0x253c432821a833b 0x253e20484b090cb 0x24c257ac4fb0c99 0xfcc47e49318ad2) (w 0x16fc2a94af788f2 0x2bee1a680b695f3 0x86a52ec60b14b9 0x5ba024c04903ee))) (q (q (w 0x1da57ec1430506 0x176c3324aff81c2 0x1a40994b018a1e 0x90411f852900ce) (w 0x94a099c8330d2a 0x7d438045298502 0xb4c3974b038a4a 0x1cbe29789b885a7)) (q (w 0x7a41ac1151069 0x130c26480cb0796 0xf041a249b98c0a 0x2c161408988868b) (w 0x862583c30500f1 0x26b441245fd8bfa 0x28a24d6c2f703e2 0x2c2646b82b503a6)))))) (q (q (q (q (q (w 0x2c2e15881a9056d 0x19ca426c84d0d89 0x1c043624b0d890a 0x2c4604d84c6961f) (w 0x7a589cb0f0481 0x207a58ac2e105c6 0xdea1abc35706b2 0x16ba1acc33307ce)) (q (w 0xc4240fc01b0032 0xfbc2634b1781c6 0x2c6e34a87409633 0x2c761a1833f106d) (w 0x182c58fc2470aa9 0x2c8e166821a9643 0x102e20586af0239 0x1abe07580e50565))) (q (q (w 0x2284380853d0861 0x2c962df88e48a7b 0x14f645e853d0c5d 0x1622593c2f7047d) (w 0x289c3274b29831a 0xb2410c4b2b85fe 0xb1c5194b2d8236 0x2e405a896a965f)) (q (w 0x2cc058896a816b 0x25aa058c0b5063a 0x1a5439840b58906 0x2cce41982429663) (w 0x28ca1d2c3230749 0x1a744dd4b358b26 0xc9e03383269377 0x115259bc4830c41)))) (q (q (q (w 0x14ec10e4b398832 0x18844ba8462843b 0xc04034824088c7 0x14ee2da86968603) (w 0x90a4bacae70c61 0x19ca4adc08312b6 0x19ce02984850de2 0x86c35e87471291)) (q (w 0xb2e1658aa88de3 0x97417a806d0481 0x64c15a406d83e2 0x2b9e166831a9553) (w 0x2cee0c68309056d 0xada59ec1db0631 0xbc45894b3f831a 0x2d0e0a085569683))) (q (q (w 0x10ca08bc2c9022d 0x18ca5a2c409099e 0x12144b94b47899e 0x2d2e03582449693) (w 0x255a5a6c2db0471 0x1c024abc6c70df2 0x53a5a7c1fd081a 0x34c3284b5183ae)) (q (w 0x142c33240d181a2 0xfdc2c34b538bae 0x170c2c34b558982 0x13e43284b57876a) (w 0x2d6e17d883a96b3 0x11825aec3070cc1 0x77c18d4b5f89f2 0x2d8e2d9864e96c3))))) (q (q (q (q (w 0x23e25afc40f16bd 0x13c10f48f989fe 0x1d412c404f85aa 0x2d9e032825896cb) (w 0x46e164811b043d 0x1e2164c7471049 0x17545944b6981c2 0x2bac4414b298a5e)) (q (w 0xd0c19f88349107 0x18de1668636906b 0x8d411c8285024d 0x2dae05f80a695d7) (w 0x6e25b6c1a70321 0x2f40524b6f8332 0x2dce1e483b896e3 0x19325bac3cd0775))) (q (q (w 0xf5c1a74b7789f2 0x32c05f82b296f3 0x1f5c46987a696f7 0x2df6063805e91a7) (w 0xd661cd8359072d 0x94c12b80e700f1 0x97411f4b7f8c1a 0x263a5c1c1f11703)) (q (w 0x2c644a34b85807e 0x14fc2fe4b198832 0xd8c0a4800a8bfb 0x16fc3978553170f) (w 0x154c5c385509713 0x8ec3038230970f 0x3440df881c8463 0x1da11dc64f11b2)))) (q (q (q (w 0x2e2e4cd889301d2 0x19125c6c1410aa5 0x20c25c7c5a705c6 0x2e46322864105be) (w 0x12bc06a80af1505 0x7fc3804a83896a 0x1ab433c8275011e 0x71c348869b103a)) (q (w 0xf7c06a802f015a 0x1bfc257894f0ca2 0x104e209841484eb 0x10561ec80cb003d) (w 0x105c30984970899 0x1d6637d87589727 0x4a5cac0130729 0x84c0054b97850a))) (q (q (w 0x7a5cdc2111733 0x8cc5cec2d705b2 0x63c2c64b9f840a 0x95c5a882549743) (w 0x1d6c342831a96a3 0x11762ff845c9747 0x2e9616d8205055d 0x1e325d3c2830c4d)) (q (w 0xf43074ba98582 0x1b14428403d807e 0xcbc5bc403f8e02 0x2eb6197834e9757) (w 0xd425d7c0a3098d 0x126c0314bb1865e 0x2ece163821a80c7 0xdea5dac0a30569))))))) (q (q (q (q (q (q (w 0xd44f24bb7866a 0x18443204bb9846e 0x2ef61db84c09777 0xc6a5dfc2f710a1) (w 0x18411c4bc1859e 0x2f1616086309787 0xf82429c42710a5 0x87a1f0c9031136)) (q (w 0x10943074bc780a6 0x2f2e08382b69793 0x235a5e6c2670489 0x13643194bcf810e) (w 0x1182168c2d109b3 0x183a06cc65101b2 0xcc41ba4bd18072 0x5c407f812897a7))) (q (q (w 0x3fc0934bd582e6 0x14a6101852897af 0x17a5ecc9930c9d 0x7c43914bdb800e) (w 0x1a603480848e47 0x792042c1f10485 0x6f618e831f037a 0x94a0f2c2f112c1)) (q (w 0x107c44c431f8276 0x25860c785889133 0x2f7630c82db0c8d 0x25ca5efc101024d) (w 0xbdc5c1445d88ba 0x2f8e163863097c3 0x86a40bc373102d 0x25d25f2c05304be)))) (q (q (q (w 0x10a43074be7858e 0x2fae002805e97d3 0x2fb6105830704a5 0x26325f7c4170c1d) (w 0x2fc6166898d84ba 0x2da25f9c2fd14f5 0x24840154b698076 0xe5c1f3839a97eb)) (q (w 0x2bfe01d8afe97ef 0x2f4a5b6c10116d9 0x7445624bd387da 0xd161918344958b) (w 0x2e8251dc5d11475 0x186c39b4ba18a6e 0x298e2998a628e6f 0x2e225c6c5cb1719))) (q (q (w 0x9b408b4b898a5e 0x9b620d8a76822f 0x2baa4d6c25d1359 0x19240554a778c2a) (w 0x13b400d84f08157 0x13c605d801e89db 0x2aa575c265177d 0x1d423b40ab842e)) (q (w 0x2fe60ec802a977f 0x5c25fdc0e710e9 0xf3c1a84bfd839a 0x1dca5ffc3970732) (w 0x21344284c018abe 0x300e1b28ae8909b 0x301618685d90cc1 0xa0c15b8107029d))))) (q (q (q (q (w 0x302630887f0980f 0x2802605c0c705d9 0x28063038603031a 0x13d2606c13f04a5) (w 0x132426080bf07aa 0x133c3f042e985d2 0xec0524c0f8f8e 0x304e00c84f49823)) (q (w 0x132426080bf0149 0x2c6e58d862e982b 0xeea574c36915d1 0x7e43bb4c178796) (w 0x22f45e24c198ef2 0x30764868a569837 0x295c3bc4c1f978a 0x15441f988e29843))) (q (q (w 0x308e07586030aa6 0x252a612c39d10f5 0x18543c049919322 0x1c043a98654984f) (w 0x30ae44d899c9853 0x2f12616c13d02dd 0x30c64ce8c2f921a 0x1d02619c49917a5)) (q (w 0x1a9a61ac62f0d0e 0x59c00946a787ca 0x30de073804482cf 0x274a61cc0710015) (w 0x99c3bb49d3861e 0xd9423a4c3b8f0e 0x30fe04d82b4987b 0xfb42a84c418c0e)))) (q (q (q (w 0x30460708c109887 0x1e2622c5dd0cc9 0x8440054c47800e 0x312e03982589893) (w 0x313600483b30325 0x313e1f683310771 0x182c30480e915a9 0x2e3e5c7864095ab)) (q (w 0x162c29b81d30321 0x137c26341918b0e 0x28c60758a3098a3 0x3042629c03500ed) (w 0x22642608c55817e 0xfc462bc41f0992 0x15545fd855298b3 0x169c2c44bfb84ae))) (q (q (w 0x6dc0da823098b7 0x317e06582ea98bb 0x31863cb81310fd5 0x180c1eb83d908a9) (w 0x7d408b4c638c12 0xaa08bc6750d1a 0x3196285868d8a1a 0x190c633c1b50471)) (q (w 0x9bc0244c69962a 0x31b60d9812898d7 0x31be27184df003d 0x238a638c5a10b15) (w 0x171c48b855106ce 0x1f9c5ac880698e7 0x31de1b3855698eb 0x2cc459b4c798b92)))))) (q (q (q (q (q (w 0x38c5b54b31880e 0x2a6a5b5c2b5055e 0x17140154a9b8ab6 0xaba63ec5c318f7) (w 0x7c07182dd0306 0x4bc5934c7f814e 0x16f2097c26303f6 0x1562640c64f11b2)) (q (w 0x18242ed866507e6 0x25642c988769907 0x262431048778a42 0x321e1458232990b) (w 0x1f52644c6691721 0xb744f54c8b882e 0xb7c16e801e991b 0x181402e823885bf))) (q (q (w 0x38c0534c8f8c1a 0x17743304c91856a 0x48c17082389927 0xaa64ac60d0c0a) (w 0x30ac3a0418b8316 0x154c55085549857 0x1c9c28f88c49543 0x325e2d58b14918b)) (q (w 0x8ca64cc6450c82 0x13a458a4c9b8242 0x275264ec6430c82 0x325c64e4c9f8936) (w 0x2a650c9450c2e 0x23da651cb7f0276 0x28b2652c6130936 0x125c4514a2d85ba)))) (q (q (q (w 0x32a61418012994f 0x68411d80b31545 0x2b9c18e88251292 0xb3436d87470eaa) (w 0x26c1d7801e8167 0x10644a381a18982 0x6860d084c28477 0x2e4c06383d7003d)) (q (w 0x50c12b4aa39386 0x19842e6802a9957 0x16dc29d4cad93ba 0x424081816c8a77) (w 0x17140f485f28207 0x32c61838664995f 0x32ce53a842108f9 0x32d62ed85dd0055))) (q (q (w 0x32de0a5830d04a5 0x2a1f3c3e706e5 0x32ee2998cb98a62 0x32f6101827f1819) (w 0x231c14c84cb156d 0x2ae655c847c956f 0x9fc4ff4cbf8296 0x108c0054cc18406)) (q (w 0x27ec2a78cb308fa 0x144403a830f004a 0x1ac6358868e9967 0x17dc2f781b103d9) (w 0x17242e5802a8363 0x1cc211847c9987 0x331e0e685f4998b 0x332644980731975))))) (q (q (q (q (w 0x1562665c36f0ab1 0x2d92666c5331986 0x332c0054b65861e 0x312c65a8cbb199f) (w 0x143c0154cd196ca 0x1d465a4cd3998a 0x33561b7800a996b 0x334a63bc5db18ed)) (q (w 0x204a669ccc50a22 0x1d1402f481386c6 0xc3c0154cd788a6 0x336e09f825899b3) (w 0x216261ec4951879 0x1b4c14c48598b9e 0x33761638be30da7 0x83c015814b1895))) (q (q (w 0x33442398a629897 0x333a531c14b04b2 0x52c531860b041a 0x298e288850f1896) (w 0x64a3b1c5670ec5 0x82c15b8a310352 0x19a46504ccf81ca 0x337e53a899a9943)) (q (w 0x232670c3690aad 0x182c11b40898112 0x1744332408d8c06 0x30b60908c2c99c7) (w 0x1134023847f10c9 0x1bd4263486588aa 0x1172672c4191632 0x2d3222ec6f70d8a)))) (q (q (q (w 0x28aa5a6c619040a 0x2ef2673c2e10b5a 0x75c18c4bbd884a 0x39c07082b699d3) (w 0x30fe5ce8c3e99d7 0x8142c485a3145e 0x7c1d78a5e99db 0x1a5417f852a99df)) (q (w 0x12143e341338266 0x14cc30742ff8faa 0x300660087f88a57 0x326a678c2850465) (w 0x186c1194c9b850a 0x33d628584c499e7 0x1dca630cc610ed5 0x183a563c803158e))) (q (q (w 0x7cc4804cf78212 0x121e24387ee9203 0x131267cc0bb0149 0x162267dc0eb01c6) (w 0xaa67ec1db03a6 0x6240884cff8616 0x340e23583729a03 0xbaa682c2cd1465)) (q (w 0x1dca683c01b003a 0x34263d887890e4e 0x342e21284270015 0x130267cc03719f1) (w 0x1e72686c50b1a16 0x1e2687c27104ba 0xcac1b94d118076 0xdae1b5800a9a27))))))))) (q (q (q (q (q (q (q (q (w 0x8da68ac4190981 0xcb40054d178406 0x346e2d986549a33 0x2b2268ec0290621) (w 0x234c3b34ac983e6 0x2bfc23e47678f26 0x33760f98cdc91a7 0x2eba4c5c2091315)) (q (w 0xac1f78baf884e 0x214c68c84c09a3f 0x2c21384c29a43 0x2e7411c4d2381c6) (w 0x2fc07180a49a4b 0x18fc58a899e9a4f 0x38c37a84c88c7f 0x349c2644d29804e))) (q (q (w 0x14742ac89c49a4f 0x331e0ed8cc69a57 0x1e9a696c0450015 0x9fc68b4d2f80d6) (w 0x32406582389a63 0x81c104800a9a67 0x1c1db8d269a6b 0x8146924d27884a)) (q (w 0x28e62838a389a4b 0x1e7a69bc06b135d 0x34e63ee87890e46 0x141c51c88750cbd) (w 0x31f41da858a9473 0x14dc6964d3b8056 0x2d8c3f54d3d8c16 0x1fd42b0876e9a7f)))) (q (q (q (w 0x34a60758d288ac3 0x2aa26a0c1870b19 0x6e2554c3030416 0x329a6a1c1d3039a) (w 0x252c4f14abb9576 0x2d8c3f649e38c66 0xd3c1ea84c09a8b 0x15a43b84d478db2)) (q (w 0x52c12c4d498f7a 0x35360728cf89a97 0x8e260cc9d11831 0x2abc0054d4f99f2) (w 0x13046a684c69aa3 0x1cc29b800a9aa7 0x94a6aac4790c1e 0x354400f4d57851a))) (q (q (w 0x16326a8c095013e 0x16226acc537030a 0x2a6adc5370316 0x357e23c8d5d806a) (w 0x1bd23c6c2f70f19 0x2f8c3c04d6187e2 0x33ce0928cf29ac7 0x35963328d610981)) (q (w 0xac09f8d1104b1 0x359e2ad87f89a23 0x16226b4c09f0015 0x4426b5c5d90302) (w 0x7542c64d6d823e 0xa2c3944d6f8b0e 0x35ce035877c9ae3 0x1e6208ec6b10239))))) (q (q (q (q (w 0x1d9a358c78f129a 0x1d9e3d3879305e2 0x2646bacd6b003d 0x7040bd4d778056) (w 0x1e020bdc29d0532 0x7063e387d51196 0x5a214ec9730fad 0x8ca0b4c0150512)) (q (w 0x1e2a465c20304fe 0xbcc3d44d7984e2 0x2d561da8b549af7 0x1f426bec99d0f51) (w 0x107c4564ac39586 0x2b0656087b2915b 0xdd26bfc03b0015 0xb343bc437587e6))) (q (q (w 0x25243bc4d818582 0x27826c1c6330582 0x30ac46341318262 0x307660e88c693c3) (w 0x1f52615c8a112e1 0x41439444818902 0x80c1408d170c1e 0x1db439387829b0b)) (q (w 0x1bd40138cf88edb 0x361e20c8d5319ca 0x292a6c4c14b04a5 0x34040154a4b8052) (w 0x1ff42b3876e9a03 0x36360c782b69b17 0x1e626c7c7190ae1 0x51c0154d9185ee)))) (q (q (q (w 0x364e10885331a02 0x36561f983f70ab1 0x7726cbc0a1056d 0x8446c64d998272) (w 0x283e1088a0e9b1b 0x26a630584bf1351 0x27726cdc2ad0b19 0x35bc0154d9d8cd6)) (q (w 0x2d562128ad316aa 0x17d26cfc9090f35 0x1fda6d0c3e907ee 0x1eda6d1c7bd0aba) (w 0x4fc0ee448d891a 0x369e17b879c9b4b 0x1d926d4c06b0109 0x9526d5c77b0232))) (q (q (w 0x2dc46a74dad851a 0x36be29087fe9a9f 0x36c632685b31b3d 0xaa6d9c2050c1d) (w 0xada6dac5050a12 0x183a6dbc2110306 0x30743d44db98406 0x1e126dec7f11b77)) (q (w 0xbcc5604dbf9292 0x370e16687869b83 0x371601580a10991 0x6cc1764dc7884a) (w 0x1ffe05987fe9b93 0x235c15a81d30325 0x13241e58b9d1b97 0x123624687c69b9b)))))) (q (q (q (q (q (w 0xaa609c01d1825 0xec40054dcf8762 0x374e5858c6e9ba3 0x28026eac4a10899) (w 0x2f4c23e4a018b8a 0x280667e8a009baf 0x2a50eccfd1439 0x26e4158435f86be)) (q (w 0x26e63038b0b0c0e 0x31bc06583cb09e9 0x214c58582b10992 0xeac00f4dd98146) (w 0x109426184c10136 0x37766ae84529bb7 0x8140518dcd10a5 0x377e63784549b9b))) (q (q (w 0x2ed2487c90f0c9d 0x2840154bb58426 0x84415b81dd1bc3 0x226c6a287ea9bc7) (w 0xc14181802a9a8b 0x379e28588669bcb 0xbb26e8cdd11a19 0xeec5d74de98136)) (q (w 0x37b663789469bd7 0x2c626d3cda71009 0x15fc15a4def98de 0x20ee078883a9be3) (w 0x37ce16381f3052d 0x377e20c805d1bbd 0x1a266f68c6f0d11 0x1d5a6fac0bf0991)))) (q (q (q (w 0x16c59c47578e3a 0x1cc1b0800a9bef 0x132c61284c09bf3 0x254c3c14c259296) (w 0x1c6445e8c2492a7 0x37ee5668b38984b 0x2f7a5adc2d116b5 0xb5426c4bdf834e)) (q (w 0x13660f18bc085ab 0x7a5e0c3af07b5 0x14d43924dfd830e 0x167c16786308e4b) (w 0xabc04d8dfc9bff 0x2c543234dfd8562 0xb0c3d44e018c32 0xd3426f83da9c07))) (q (q (w 0x38162d183af0802 0x37f61028b9d1bf9 0x2d6a11dcc6f0475 0x84c6ec4b5b85f2) (w 0x14dc1088a709c0f 0x2845858dec94e3 0x2de30b80b69c13 0x7ac0c381250371)) (q (w 0x30fc00f4e0b85ae 0x26c2644c3f840a 0x376461b802a9c1b 0x32400f4c378426) (w 0x383e1d78ba09bb3 0x384629a83b70e3d 0x2d5c01585c51ab5 0xb1c3d64e138a6e))))) (q (q (q (q (w 0x81411947858f0a 0x8ce30d82d7024a 0x3752705c5a51c15 0x83418f4e158c36) (w 0x1ea40f98780863f 0x38660438ac89c2f 0x61c6a0860b0569 0x171453c4e1b85ba)) (q (w 0x101c3c84e1d945e 0x38866728b389c3f 0x190441889c1017a 0x138430b8945153e) (w 0x38960bf82ae9c47 0xac2713c6cb0489 0x310404d8e2983a6 0x84415a4c418c0e))) (q (q (w 0x383e2d18e0e9c57 0x34d2500c6031401 0x9844aa4a0b9416 0x10942138ca284c3) (w 0x38b638f823a9947 0x1e0a651c41f1945 0xebc16f4e2f84e2 0x38ce051800a9c63)) (q (w 0x38d60e8810702a1 0x20d2248c4910f8d 0x231c3d44e37809a 0x1c962128724918f) (w 0x377e30d80191bbd 0x182405189b11769 0x14d41db8b549363 0xc24538800a96ab)))) (q (q (q (w 0x1ea452887ec9c73 0x38f618686609c77 0x1ca411b812318dd 0x374a71fc61b1672) (w 0x6d46924dd38972 0x32b61838cac9c83 0x114a6fbc61b1bed 0x170432f4e438942)) (q (w 0x391e5178b569c8b 0x2a7a722c6691c89 0x31c467e84b70c06 0x38b2724c1d30b42) (w 0x37d44154e2d876a 0x374a6fac3b51c8e 0x33e459c4e4b8426 0x38c67c4e4d928e))) (q (q (w 0x1322727c9471672 0x2f41754e518796 0x381e2138e069ca7 0x1a5272ac30b0016) (w 0x1f743cf840703f2 0x336272bc7b10f9e 0x1c7a72cc66303b6 0x35dc005471f876a)) (q (w 0xfd462c4d5b9ab6 0x28fe2eb8a3e98b3 0x35de0d980bd003d 0x1c1d880a50991) (w 0x9c68e43b1804e 0x396e42887d89a3b 0x1fd43cd81310edd 0x39761f883ba8edf))))))) (q (q (q (q (q (q (w 0xb045e282f10da5 0x15471b46d383f2 0x12ec2d48d589c6f 0x31542644d59908a) (w 0x21a40154c558982 0x1f2c2d987d09cbf 0x1eec2d987c09cc3 0x11d45e98c549cc7)) (q (w 0x399e00380769ccb 0x183c5a885351ab9 0x185428b82031b0a 0x399423b4e698502) (w 0x3fc0054e65883e 0x9a471386fc9cd7 0x8e2713c9f100d6 0x1ca2736c1ad035e))) (q (q (w 0x1f40224e6f9aba 0x1f4433987de9ce3 0x39d60eb81509ce7 0x191273bc12113c9) (w 0x21145dd8c97992e 0x39e6308866d19ce 0x10c273dc55f0ed5 0x39742644af395e6)) (q (w 0x10473ec007084e 0x1b5636a87be9cff 0x7bc2ff88610469 0x35c20386a090c3) (w 0x2182740c2990d3a 0xa0430a862908fe 0x3a0470b81f90f2e 0x1d042dd86ef0d9a)))) (q (q (q (w 0xbcc4f083e30e8e 0x36f4463851f0582 0x1fc43e387a90fe6 0x317c26584a50fd6) (w 0x2ec0304dbd9826 0x39ac4f24061806e 0x80c213842516fe 0x36140928e5296ff)) (q (w 0x183c030808d046a 0x2dfc10186150986 0x8dc6838d769b0b 0x2baa6bbc061046a) (w 0x394e0fc87010d8a 0x1ea47298d850f2d 0x18543e387d5080e 0x36f43f987eb0a3e))) (q (q (w 0x16ec280819e9b0b 0x295c41282d11bfe 0x1d4c3a38d7d11f2 0x1e0470b8a970d3a) (w 0x1f1c3ea84071b0a 0x1fcc28f87f10f52 0x2724314419f8fd6 0x16ee22c87eb0c2a)) (q (w 0x14c47ccaef0165 0x1e0470b89c984de 0xbcc0cf85bb152f 0x1f1c3d487f30582) (w 0x1a74059419f8fe2 0x2a5c1428e7a8b77 0x1ea43f982f30582 0x67c3f587f10f8e))))) (q (q (q (q (w 0x2a5e43d87ca833f 0x2a5c203887b0fb1 0x1d1c3a4869d0e3a 0x397419888991c76) (w 0x130c60c839d0796 0x38c073830f0992 0x181430a8c090056 0x27143358de70cc6)) (q (w 0x21cc2e785b11216 0x375c264487b833e 0x126401580e301ce 0x10bc10d4a97883e) (w 0x1d0435c81c10c6a 0x164c20386950dd6 0x385c3ea87810582 0x27143e387a90fda))) (q (q (w 0x11fc313825b1216 0x173c43d89d5152e 0x19ac3318de710e6 0x2c3c09841c1833e) (w 0x1e5c3b5840703f2 0x1f1c3d487eb0faa 0x27140e08281050a 0x275454b86271216)) (q (w 0x379c43985cf10f6 0x7060cf866b0cc6 0x1e7c20381f9007d 0x1ec43e78e590fba) (w 0xbbc48589c50382 0x275454b862704b6 0x379c43985cf10f6 0x67e0cf866b0cc6)))) (q (q (q (w 0x257a0e0c2f31391 0x2722217c1f904ca 0x3ca31ac2c103e6 0x199243dc0cd01be) (w 0x7043f9495f9a3a 0x70670b82c10f02 0x1b1c34e85270edd 0x18d617986348edf)) (q (w 0x16cc54a87530c9d 0x14c12f884c952b 0x7060e087a8909b 0x198c6f385cf152d) (w 0x7043e34a978cbe 0xce431f883e8383 0x39fc1dd88310012 0x27dc26484e509ce))) (q (q (w 0x1f0a31fcde71c8a 0x21343ea4aef80d6 0x2c4c5778d730576 0x30644e287a90f2e) (w 0xc44071863f080a 0x20bc33181db05de 0x2374333862704b6 0x67c3088e791c8a)) (q (w 0x199c3318de713a6 0x1af4461463f833e 0x1e04739864f0eaa 0x177c0ec816b04b6) (w 0xfac15c81b30b62 0x20c40f586430be2 0x20be26584e7108a 0xfb41f281670729)))))) (q (q (q (q (q (w 0x131419b849d124a 0x2f4313862506a2 0x191441885ab084a 0x19b43088bbb13ee) (w 0xb0c41787c682cf 0x184473c866d02ce 0x306431f87a91b82 0x100a1a8c19f1cf2)) (q (w 0x20c4417c5f907d6 0x1394273884503d6 0x22cc31389f7050e 0x39e43368351083e) (w 0x1faa1a8c19f0c22 0x6bc417484d9cf6 0x139c42288310c86 0x19cc3bc48c389ca))) (q (q (w 0x7bc16187a50f4e 0x76c0ec807904b2 0xfac2ef8e7f004a 0x190c15c81af0be2) (w 0x139427388451062 0x2e9c73c81670996 0x18441a8862704b6 0x59e31f819f0cda)) (q (w 0x107c45988c313ed 0x67c336861102ce 0x356429b8cf682cf 0xa1c1c8816d02a2) (w 0x6cc30886270c4a 0x6bc2f885c50bf2 0x190c4228e791186 0x18443368a9f0b42)))) (q (q (q (w 0x7645d38e0283b3 0x18443368e7902ce 0x11d20b3c63f033e 0x67e24c84771bf2) (w 0x11f214ec29d0f31 0x1c021a8c4771866 0x2a2c56445df938a 0x1fd231fc2f3133a)) (q (w 0x156c3fd49258ab6 0x10560db841493ef 0x2e12545c32d16e5 0xf041d2446f88de) (w 0xf060148c4c874b 0x340a589c613193d 0x186c4c54b7387e6 0x2e161478dc09317))) (q (q (w 0x2e3a530c53714c1 0x10646284b8f8c32 0x30ce30c8c9c9813 0x25a2626c61519e1) (w 0x6dc55149698a66 0x31461038c9a9547 0x214a64dcd271779 0x176471c4c9d9a3e)) (q (w 0x33c600c8e1c993f 0x2af2505c60d1415 0x7cc5f34abd8296 0x315e2838c5697cf) (w 0x34f267bc2111a01 0x3ac6914d018c12 0x347e2238d869a07 0x2c22691c50b1be9))))) (q (q (q (q (w 0x746344b09840a 0x333e0128cce98d3 0x2f0a531c5dd14c5 0x8146e54bc38c2a) (w 0x2dfe3028b7e9a4f 0x321a63fcc7f0151 0x28c61b4c878c36 0x28961f18a24986f)) (q (w 0x3142551c4151545 0x14d46804c518c2a 0x16a62d48e1a9a03 0x333a634c61918d1) (w 0xc345314ccf81d6 0x2dfe20f8b7e94c7 0x272263fc00518fd 0x102413a49c9859a))) (q (q (w 0x34f602a843284eb 0x101c34a86b915e1 0x1f526acc2bb03e6 0x17d26b9c7c7080e) (w 0x7cc57845f5835e 0x1f526c3c2bb1b0b 0x35663d487c71ab2 0x36f633585cf0cc1)) (q (w 0x17dc1e9c3d30be1 0x356428f87ea9b83 0x372e72488589ab3 0x1e5a6ebccbd1cd1) (w 0x101c3b78df583f2 0x38ec3a386c70ece 0x37d434e476f8fe2 0x101c3b34df98e8e)))) (q (q (q (w 0x2f143a38df90d8e 0x7342f885910fe2 0x1dbc2e086610622 0x1d9e335862704b6) (w 0xac3b7c30d1b79 0x309c3c08a490ece 0x19ac0b3850d0a16 0x1d9c73c87808ecf)) (q (w 0x101c44687968ecf 0x223627b82ff0faa 0x53c5e28157132d 0x2ee437b80ff117a) (w 0x194314847f08c2 0x80c14087d5080e 0xfdc3f888c90a52 0x2324074802b07d2))) (q (q (w 0x13dc6138781111a 0x1a72230ca4b13ce 0xb0c3aa8ba71832 0x1e2c3be8c21080e) (w 0x1d9c2308e790cda 0x11860b384f7184e 0x22f4380897710c1 0x1b2421747679142)) (q (w 0xc3465e46c992e6 0x356423087c690c3 0x1fac28f87eb0f52 0x325c41e44618fde) (w 0x19a46738845107b 0x5bc0e58150911b 0x33fc331497782e6 0x379c346866b1b3a)))))))) (q (q (q (q (q (q (q (w 0x187c2308d9d0cd6 0xedc0c7800a932f 0xeec00481929773 0x32461b8bb99772) (w 0x291460984f5056a 0x28426184c90796 0x164c3f64c21804a 0x1d0465ec825192f)) (q (w 0x31026acc9c50d2a 0x169451781a1148a 0x1e5a500c6051402 0x101c6ac8c4183e2) (w 0x28043f887c70faa 0x18446108c270056 0x187c23086050c0e 0x356661287529403))) (q (q (w 0xc0c4dc8d111099 0x11846108a010056 0x184430386050c3e 0x31c0228bb89403) (w 0x2c2c26382ed0036 0x3a40758a45056e 0x146c5258a3101ca 0x181430f84611402)) (q (w 0x28064cb86110c0e 0x391a5dcc1f11635 0x2c326fcc3b51c1a 0x38364a487470dde) (w 0x21e270dcc270f8e 0x1fb426085b3073a 0x181470d8e1d8996 0x1fcc3f887eb184e)))) (q (q (q (w 0x187c23086031bf2 0x18444cb8a010c0a 0x24344ac4e1b8faa 0xb343f68a111c73) (w 0x394e3f887eb1c93 0x1fc472cc6991049 0x131c52282b105de 0x391c5ab809b0b22)) (q (w 0x180c30f84611ca6 0xfbc27b86070c0a 0x265c70d8a010fe6 0x2f22500c611184e) (w 0x9742dd4b578a6a 0x34422ddc1f105ee 0x1dac17782b70142 0x5d444d855f0c9e))) (q (q (w 0x16cc4ac88770e82 0x16c45384bc98416 0x386e328864d05de 0xadc53880a118f5) (w 0x214c005818f1bca 0x1fb45ab8e0d0996 0x16ec3cb820b1792 0x1fac203851f059a)) (q (w 0x265c3f9861f08c2 0x1fc43ea87c71402 0xa0c0a74bc98f02 0x82c63dc25504b2) (w 0x39246c685bb0f2e 0x1f1c3f584070a3e 0x962729c7f30faa 0x301e1058255180e))))) (q (q (q (q (w 0x28c45858c0b0089 0x394c3f84e5d8426 0x39407480eb09ee 0x265c5e48a4b0a36) (w 0x2f263c0861f08c2 0x170c5ab88810015 0x328c70e4e53876a 0x157c3b584f70506)) (q (w 0x132c64e8e531c92 0x16ec3cb820b1c1a 0x187c23087eb0a3e 0x1f1c2038029004e) (w 0x28044cb87f31792 0x16ee3c087f10faa 0x139c16f88310c85 0x265e3368b9109ca))) (q (q (w 0x187c2308a010b76 0x28061db858e8b77 0x17640c68c9f0a6a 0x327e1db8dc69793) (w 0x2f2410980a31675 0x2f264be8ade9677 0x328a4b7c20b12dd 0x198a651c9b70506)) (q (w 0x94a70ec50d0616 0x2c2c0c94e498416 0x7c04d8d269cd7 0x143472a4e73973a) (w 0xebc6ec82349cf7 0x68470384c90542 0x6860518427040a 0x2a6ecc3af1739)))) (q (q (q (w 0x6346764e7f96ae 0x185473f4e838b8a 0x187c23085bb040a 0x11452d8c369d0b) (w 0x682743c0a3084e 0x3a1c1178bb51462 0x1fc20d0c205004e 0x25ac37787470c66)) (q (w 0x241620389049d13 0x185474284270c1d 0x16ec30f8461040a 0xc1403788c89d0b) (w 0xa840ab85289d17 0x31f420a8d3b0be6 0xed426483e9193a 0x34ee745802b0146))) (q (q (w 0x35742f98157110d 0x34ec5da82350afa 0xa1429a82050c2a 0xed426483e918fa) (w 0x3a2c01580a30c12 0x162c15088c89a77 0x313404684151aba 0xac64e83b51a76)) (q (w 0x31f41428535040a 0xc0c6eb4d3b9d16 0x187c230800b1a76 0x20a69dc5350c12) (w 0xbdc13288d10d46 0x3a243e8879115de 0x2f0426484cb09ee 0xae400685a3075e)))))) (q (q (q (q (q (w 0x2e7c0238401071e 0x3a1c24e8c4d12ee 0x382c30480270342 0x28c142862908fe) (w 0x39e47428d3b1cfe 0x11842dd8615040a 0x1b543fc400d8c3e 0x101c55686f70ece)) (q (w 0x594022839500ca 0x20e304851d045e 0x20c04680471d11 0x296415c85f30f8e) (w 0x24b420a83fd09ee 0x37f470382b10996 0x31f418c802b193a 0x18a423f8535001a))) (q (q (w 0x34ec73f80a3050a 0x18541028e791d0a 0x3630f84610b76 0x63426483af187d) (w 0x39fc051800d1496 0x118410286151c16 0x3a1430485bb0c3e 0x26c46ec84c8801b)) (q (w 0x1f1a041c0a30c12 0x11c5d784cb1d12 0x2b5417f82b91352 0x20c1028a3101d6) (w 0x10540f685f28343 0x327458582b107d2 0x20c05183190056 0x39a473f81a118fa)))) (q (q (q (w 0x39e47428609001a 0x11842dd8615040a 0x39fc0418a4b0c3e 0x118410286151d0a) (w 0x2e72006c5bb0c3e 0xac05082b51c1e 0x63c7418ced0b86 0x1a32041c2050a6e)) (q (w 0x2cec335890b1bce 0x11842dd8083001a 0x7f433c400d8c3e 0x14a458388868343) (w 0xcd4200839502b6 0x4940058e73068e 0x328c4be89e50242 0x1184102855d0f6e))) (q (q (w 0x185400682850c3e 0x2a1a3c7eb0b76 0x2ebc62886790642 0x135c15c868f073a) (w 0xb446ff856f0996 0x22f438c862f0c62 0x2a543a981fd03f6 0xbdc2d985930c9e)) (q (w 0x1fcc3f687970fe2 0x101c4e2861f08c2 0x16ec73c800d068e 0x19ac524400d8fd6) (w 0xd1c00687c6868f 0x363ea884d0b76 0xbb22ddca4717bd 0x9744aa46d5836e))))) (q (q (q (q (w 0x974131875c91a3 0x82c1818c0c925b 0xe5c1978bfe92ab 0x26c6085825892fb) (w 0x27962648c170985 0x11dc1b2836115fe 0xaca523c41f08ea 0x238c4644a958326)) (q (w 0xaec5784887910e 0x2c1e3d487c70f02 0xaba5e0c2f70481 0x2722606c1d103ae) (w 0x1e044e4c2f703e2 0x305e3e387f10f2e 0x30fe6d88d910ca1 0x3136308866d174d))) (q (q (w 0x314614189551b69 0xdaa39ec73d0fd5 0x132418288e30146 0x11f41a882550276) (w 0xa0c105841f12de 0x4a44bb435198a2 0x2b6e1088ada86d7 0x18c2651c5911cb1)) (q (w 0x1dc5064ced992e 0x19b460b4a0d8016 0x255460189369a77 0x12641418c5106a2) (w 0x34ea1a8c611182e 0x126444f88b311ee 0x227c1a8800d0e7a 0x1fcc006873d0932)))) (q (q (q (w 0x17bc0e781ec86a3 0x38a415a4c038bf2 0x1fac50887ec98a3 0x34ee3a08a119136) (w 0x1fc21a8c3511099 0x31344ef41c18382 0xd440e0800d0cda 0x1fca0ecc1d90383)) (q (w 0x85450349df982e 0xeec00380090672 0x27a441880bd098e 0x230c20f86450c82) (w 0x277c33681d91166 0xd440b385050382 0x11b431441c1801a 0x14242828281110e))) (q (q (w 0x704006835102ce 0x227c24c873c83b3 0x1daa0e0c1c1001a 0x221e3d487970262) (w 0x1fac52787550d8e 0x13dc0ec81c10fe6 0x5c20e0c35102ce 0x33f20ecc1e9027e)) (q (w 0xac3f987f11946 0x34ec71d48c385de 0x94c46187f30fe2 0x13dc141802b027e) (w 0xd440b385090a0a 0x309c3038603001a 0xd4470181c10c22 0x18544ef81c10c2a))))))) (q (q (q (q (q (q (w 0x260a0e0c1c10c22 0x39843e4435184be 0x260e0138c209187 0x141c3358a970c49) (w 0x198a4efc00d0382 0x260c3358a971472 0x107c30386110c2a 0x340e0850702ce)) (q (w 0x9c64f400d93be 0x36340054167804a 0x260e0b380a11c0e 0x277e0f8825d0de1) (w 0x2f92503cb6904b1 0x387c3c94a3983e2 0x1df443c87dc952f 0x6d40944be58fb2))) (q (q (w 0x6940d782ae982f 0x24343184ca383da 0xf342624d3b8ca2 0x36465ce82a3082a) (w 0x2d2247dc21311f5 0x2ed46244db1880e 0x1be45a44c4998a2 0xeac1ed4dd78eaa)) (q (w 0x37f60d58bb49bb3 0xabc15b81af1bd1 0xe4a6f1c2111bc6 0xa0c4aa4de987da) (w 0x383e73187b892ab 0x26e270fc9550055 0x1552714c0a101ce 0x310a72cc55307ea)))) (q (q (q (w 0x2fe42a84c4387e2 0x365c0154e618aaa 0x365e2a98147020e 0x260e4c18b290055) (w 0x398e0e881d50aa5 0x9c2128dcf0981 0x14cc0054e738052 0x3a0e102887c9cff)) (q (w 0x265a09ac36d0269 0x291415949978c22 0x10940c980a11d06 0x154400585cb17f2) (w 0x265c609800d0aaa 0x26c68586ec97f3 0x381c4c18a2f0016 0x3a16198800a9307))) (q (q (w 0x130426180a11cc2 0xf641e885f29d0f 0x26c2a984f50396 0xcc46e384c90b96) (w 0x2c2128e8717f2 0x265c703800d1306 0x1ec07a80ec9307 0xbb4744c5291d0f)) (q (w 0x6c06583369d1b 0xac415b81071d1a 0xac2df80a11616 0x260c108893d1b2e) (w 0x3a364cb8e07001a 0x1f543db89f10f2d 0x1fc467687470df2 0x27b436a887d080a))))) (q (q (q (q (w 0x26c15c83531946 0x5240838a15056e 0x2c1088a71027a 0x39645fa855106da) (w 0x3a3401380290b92 0x265c703800d1976 0xac05089b893e3 0x260c108893d0a56)) (q (w 0x27c420f8cbb123a 0x260e00689971c0e 0x1d5e2b787570c9d 0x3241098c51186d) (w 0xf2c1db84f50016 0x3a0c26184c9148a 0x238c43a855293e3 0x109c4f848759cc2))) (q (q (w 0x27c605081670016 0x5b2610ce831841 0x39444b14c378712 0x60e0c182b492c7) (w 0x39461f883ed12d1 0x3a361da85d31101 0x13d40c980cb1769 0x344f888749d1f)) (q (w 0x27c46858df893e3 0x14f46d749f1932e 0x1d543a984070d3a 0x1fcc17f864f17ca) (w 0x154445685b10f8e 0xe74265800b0662 0x132426181ef0426 0x27c41778e831842)))) (q (q (q (w 0x3443a80e70142 0x38ca29ec9971306 0x310c2a884c906da 0x34685853d0b92) (w 0x1b1c5c187808a7b 0x18c44f8c7970e8e 0x27c43174be58fe2 0xad415c8be493e3)) (q (w 0x26c6f2812d0b22 0x298474685530b12 0xbbc04185bf031e 0x8444cb800d1306) (w 0x6c5214be58a7a 0x37e652283371487 0x1d4c2c985211b1d 0x1fcc32787ed0fe2))) (q (q (w 0x5d408385530b62 0x2f941778df9056a 0x84400688750142 0x363e29e8983132e) (w 0x1d4c45e8ced0fe1 0x3a363f9864f19db 0x16c408382b50572 0x3a4610885510aaa)) (q (w 0x39de00282851ced 0x2f0c00d8d33066d 0x84400282b50202 0x154c2d88e8c866f) (w 0x153c2f94e8d8572 0x364420081ed1d1a 0x39dc19b8b9d05ae 0x107c6c78e9106e6)))))) (q (q (q (q (q (w 0x21d40508c210c0a 0x244cb898305de 0x3429e893d0422 0x52418c433797ca) (w 0x24f419b80271cb2 0xcde00689830a7a 0x14f6051896310a5 0x304c01483a71d1d)) (q (w 0x28c429853d0992 0x1824299852f1976 0xcde0068997066e 0x258e0c385a50b11) (w 0x1f7c3c587230f41 0xfcc1fb85508e47 0x73c0e585529307 0x23ec1db800a8397))) (q (q (w 0x73e2ea818d0b1e 0x39725f2ce6b056d 0x3982610c0e901d6 0x260c003851b19aa) (w 0xac73188fa9b1f 0x260c43a8d8f0016 0x36465f087889b1f 0x36443c088790fd9)) (q (w 0x19343aa86c70f2e 0x4b4263839d0fe6 0x15442aa8bf90b62 0x3a0c610898309ee) (w 0x3ac66789971a16 0x3419b8d8f0142 0x29140c986ae90f3 0x21e41988ad31826)))) (q (q (q (w 0x940508c210016 0x3a0c4cb83371b1e 0xaa43cc00d1a16 0x117a0e7c875039e) (w 0x1e5a54bc793152e 0x18bc6c84bf99212 0x1b1c37c88bd152e 0x2a5e5fc87550ea6)) (q (w 0x18da6c7c2f70f3d 0x1e2c403845f143e 0x82c54b87df1586 0x132c52285911462) (w 0xd8c56985870902 0x1424610800b076e 0x33bc096809b039e 0x1cbc4b1855306a6))) (q (q (w 0x342c74188790b7e 0xcdc4c1899709ee 0x33b432641cf801a 0x200443b88068903) (w 0xae40ba85b10902 0x28c415b8d8d1b2e 0x24f401580a101d6 0x265c4c181cf0422)) (q (w 0x73e19b84f7001a 0xaa240c9930c99 0x12743124879927a 0x2c1098be49327) (w 0x74447d4a1f804a 0x308618c8be4952f 0x25f2676c8451489 0x33be1b484990026))))) (q (q (q (q (w 0x29165218a451bd5 0x1146c8c22b0c51 0x2a5a6cbc47308d6 0x29146cb855711c6) (w 0xa42e58a4b18a2 0xcdc65d80a31842 0x14c430586090c06 0x340e7852f0a66)) (q (w 0x10542f94a97932e 0x50c0f68aa91b2f 0x32742ab8be51826 0xfcc1f483f70146) (w 0x37ae28d8a4b0016 0x32ec01583031895 0x182c19b8deb0a0a 0x73c29785330a62))) (q (q (w 0x265e54b8997001a 0x265c05080eb143d 0x73c29885330a5e 0x15420e7c00d066e) (w 0x311219bc5db06da 0xd8c4bc49978612 0xaa54bc5dd0016 0x73c3358d9d1bce)) (q (w 0x37e46098a949bd7 0x2f9421282050986 0x143401280271cf6 0x3a2254ac0a10616) (w 0x107c6fc810705b2 0x84429582b1056e 0x26e43338e07152a 0xc2c0508e1d19c6)))) (q (q (q (w 0x73c6f580270a1a 0x17542c749b9801a 0xa0c5fd89fe8bab 0xdcc7304deb8286) (w 0x39ae104887c9cbb 0x189a73bc50b11cd 0x2df41594e7b850e 0x3a3616682189d13)) (q (w 0x37023b6c76d0f55 0x2c4c2e78dbd039a 0x198428683109d1f 0x2c4c4934e9190e6) (w 0x2419c899e9d27 0x38c26489e5000e 0x198a32ec3110cba 0xd1c32e8e958d1a))) (q (q (w 0x184c20c8e911d26 0x3874015465d9d1e 0x3a5232ece8f0cba 0x1976747865d19b2) (w 0x1972119c2850465 0x2eac2c7465d9bce 0x7a40154e8f8db2 0x14347498e919b82)) (q (w 0x379c58985c11216 0x37dc005465d8cba 0x3a3c2c547258e4a 0x184c73d4de78db2) (w 0x2c8e59187809d1f 0x1e0254ec6131539 0x30643a386bd1d1a 0x3a4e24d889e9d1b)))))))))) (q (q (q (q (q (q (w 0x1b1274acaed085d 0x10bc3a1c2c10e86 0x3a5e3ea87970f52 0x22f437c845d14d1) (w 0x354c228445d8e8e 0x238c5fe4e998832 0x38ca5fecd1d0622 0xed471684c90a6a)) (q (w 0x252a74dc50b0bae 0x106474d4e9d8996 0x3a7e1958d469d37 0x1a224efc2cd13bd) (w 0xc3433246898832 0x1976335865c9d43 0x30546e78e510015 0x3a96106852a9d47))) (q (q (w 0x184c753c66b0c4d 0x324e1868c929d53 0x352a73ece7d10e5 0x142c286802b061a) (w 0x2b3410780351cfa 0x11342298cd709be 0x352e20c86130cba 0x324c73b8cd90cc5)) (q (w 0x39dc649868d0cba 0xa0432e8d4b0c46 0x352e5d7800a8d1b 0x14c473ecbad09be) (w 0x184c32e8ea5136e 0x183a755c6d90832 0x3a7c6a38531163e 0x31942ee8ace963f)))) (q (q (q (w 0x188c6494ead975a 0x3ab426f8e990056 0x2c7c285850d1a26 0x106434686d91d56) (w 0x1a36754865d0c26 0x2c1db876f14b9 0x17444258adf136e 0x1064752868d0a5e)) (q (w 0x3a1a346c65d0c26 0x11258fc30b0142 0x395403e88530882 0x106400382130146) (w 0x3956108852a9927 0x1974743c5c710e5 0x155c2988b729d53 0x14346ce802a9d57))) (q (q (w 0xdca754cea90a16 0x176c4af4ead8a62 0x3abe1b9855092bf 0x2794264833112f1) (w 0xad2758c66501c6 0x81469282d7034e 0x276e4ed802a9d67 0xc440eb8eab10e9)) (q (w 0x39dc32f86610a1a 0x3aa433585c713aa 0x1a36346865d0c26 0x371e29883371b8d) (w 0x3a6c0058c65193d 0x212c56d8b3b0426 0x327e32e86130832 0x327c73bc53d0015))))) (q (q (q (q (w 0xdc430984191caa 0x19742838ca706de 0x279400d8c10993f 0x21d2608cc550776) (w 0x30442978ce3062a 0x329c1b8836f193e 0x106434685070dd2 0x3394226465d8cba)) (q (w 0x1976589865c8d1b 0xaca64fc4191ba9 0x5fc0f384031b2e 0x365e63784df0972) (w 0x1e1c4968dc312e9 0x200a6eac79d1006 0x17ca754c7fd0b26 0x26c36a8a430806))) (q (q (w 0x398c0e582b7055e 0x385464f86030c0e 0xac334865b1b2e 0x142c28685c713b6) (w 0x37424edc65d0832 0xaa64fcc430a66 0xc1c10585db1c12 0xcda6cbc9971962)) (q (w 0x6dc6fe43378a62 0x155c0a681eb0be6 0x28c26483e507da 0x1d8c6a44dfd8016) (w 0x14cc2a9813d1c13 0xac20c8c6f1bfa 0x13044298c9e9c2b 0xac19b8e151cc7)))) (q (q (q (w 0x365c2e386650616 0x197420c89db132e 0x351c36c8dc693b7 0x25e473e4dc7932e) (w 0x21e468985c71cc2 0x1b646e3850b0a1a 0x32224edc41913b6 0x392c0054c898c2e)) (q (w 0x4d40154dc78612 0x2b243d841358a62 0x358e6b187a89c2b 0x155a4e5c9cb0f2d) (w 0x392e0a085531d5a 0x19a47114e7d8bba 0x3ab65e287609d57 0x1aec45e89e31a11))) (q (q (w 0x382673e8e089a13 0x1974286850b0056 0x186c02d8e429d6b 0x1f74217879e9d6f) (w 0x38c30188749d73 0x3aee20c84c31c9e 0x205e65d88170015 0x393c75d86031885)) (q (w 0x199275dc4190982 0x1b6475d8ebd8b8e 0x3ad44ed84190982 0xc444af8e7c9d7f) (w 0x23b43018e429cfb 0x13240718cf91cfa 0x19944ed865d0832 0xfb42ab4e439d6a)))))) (q (q (q (q (w 0x39f418681430056 0x9c7584e7d8cca 0x276c73e8e429d83 0x390e20c8eb51d82) (w 0x257c0eb83730aad 0x229a761c6650622 0x352468488a794fe 0x3b0c29888749a93)) (q (w 0xaa761c66512be 0x3adc761830d1d46 0x19947608e431a92 0x121c75a89db0832) (w 0x3afc27084cb0cba 0x171c4bc4e438b8e 0x10647218e9f1a8e 0x1b4c3ce4e439d6a))) (q (q (w 0x326c6918eae9d3f 0x276c20c8eb519c6 0x276e72185d10a5e 0x37f2721c09f13c9) (w 0x2bfc03b8ded000a 0xac1b8847d0e0a 0x10644cb8d9710be 0x1c164ed85c70a0e)) (q (w 0x106426086d91d75 0x276c2e38a090a0e 0x10fc5f74d978e0a 0x279460889a708ee) (w 0x141c20c855906de 0x269e50488e309c6 0xdc44af8cc51d45 0x35225f7c5070052)))) (q (q (w 0x11dc4c5816908fe 0x17cc60881b5036e 0xc340e685311976 0xac4718403134e) (w 0x3aac32e841917de 0x365c26f8c6f0996 0x141c38285c71412 0x10642e38ec113b6)) (w 0xb4c9db0a0e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832658),(6,136904634491092),(11,224855228514332),(17,222656339492894),(30,134155586429075),(31,29621892683356498305671218),(32,1099006967375159443),(36,1387141674337476627),(39,11363757330148387749917),(48,14228349077),(49,9187455940339495567509),(52,84628054252212832960765960),(54,1396163716932083743),(65,1058466321506148515),(66,11437233557519181594646),(68,27505866598602031528951835),(70,1022418282630906004),(85,92367500042293),(88,841895944026646574139248672797),(89,15495837047792337354805),(90,12544330956260780974100),(91,9335043411426850447556),(103,12544200351321898524740),(104,210015244001311),(108,945889557857503962288917987359),(129,806241101665296520),(139,973113960970621588436232142866),(141,1387139475112828948),(142,22971509232241996432949276),(151,1396185707164540963),(152,1396172513293557801),(153,68623971403456379650837624632935432210),(154,69823546702512806597869726),(179,8670969634170376511647),(180,9408893446912967614664),(189,6369414459848786694579663816376346),(193,6936818042713255731354),(197,1058459173606678686),(200,71939794188730202729169068),(206,1342130966160039973),(207,75263823593768775262331042),(208,1787965339641208866),(216,1153052360450621608),(222,96725281459813916304801824),(224,1144051209986597076),(229,127008761061551),(231,1144051209248342203),(236,828762948495548552),(242,1396148323836420118),(270,11363640236558076231700),(280,846777897163456660),(281,9187437918244471939241),(285,8670969634171584471212),(304,11437526295343385714710),(310,73752444958323253143847060),(313,145690391314460),(314,69293757475227655951596053707677515797),(334,846820508001854123969818067026),(353,139650057699387),(354,11363613216609780801565),(356,230905831325749),(357,11363577186163293044765),(360,208915598581789),(361,208915598319661),(362,1711436583582212125),(367,139101912670395),(371,138551150198964),(372,9298158932677642305733),(383,14363033689),(384,11437553313642615029791),(393,139650796044470),(394,1121514519010992287),(399,855785096552456355),(403,274852612402649217426667061271),(404,129660910084843282132140099),(411,140203236384963),(418,1459212463790161989),(419,140204444131497),(424,11363577185613537230884),(427,31133049908326391303356434),(428,69521204585167352296407176),(431,74054787057655958673309842),(437,569508035374402784728179818632),(442,1035950523265114306),(466,1486237360290619461),(472,67103463608385938268831900),(480,932356736383549611),(489,9445804937363395772592),(496,15237582610421116452943),(499,963885232645791938),(501,140753327743152),(517,25692736060538478311809058),(521,218259165700130),(522,15906611389),(532,981902380739748003),(535,170430141259831),(558,115153652702543886009425958),(560,8486488679886760657016),(561,36573253062157757671997462),(567,14967005335),(576,4686036005155095937084),(579,136353804779609),(582,116561655308377),(584,14228070489),(585,16644636761),(614,102762052371028396944760900),(620,11806479191216153272361),(621,3431499767861028945948),(630,138553297944788),(631,995415378645057725),(632,112161730027669),(649,139652943790294),(651,1099007515789009059),(660,1121500773102297254),(661,1099005316765728931),(669,1751970081485447198),(670,70730351788228314702241939),(688,1053968767917170794),(714,13355938164155175510058),(723,139104127639708),(724,9335110958272690364570),(733,1053941830285353125),(734,4095654622004349616158),(746,8671010170415783207082),(751,1878129702909657138),(762,9445804952206936875181),(766,11363685296194319745077),(768,237501088940082),(794,572025877857525813),(795,1711436585126035509),(799,572017629775437850),(814,140204444442837),(824,213859441066002),(825,27808503967444253914079282),(826,216058464321554),(827,128654940856372),(828,218257487577106),(829,220457182003228),(830,224855362748446),(831,36573400640615597048528916),(832,3449209),(833,3514709),(834,3547457),(835,227057674731575),(836,73752666337266536235303084),(837,213310356422684),(838,604185469449266829469641490586),(839,217708402933788),(840,220457316237342),(841,222656205258780),(842,227055728476210),(843,213860246470686),(844,209465488687166),(845,217708537167902),(846,231453774987314),(847,235302065684530),(848,3505286745255513014302),(850,3514649),(851,14027415752),(852,3219739),(855,1004406083547381919),(856,6937153597319948578877451872649270),(861,3416373),(862,3449141),(863,128651384184935),(864,3547445),(865,8781690577125961613367),(867,3449143),(868,3468384250458863525943),(869,3547447),(870,3383611),(871,3416379),(873,563009331009085466),(874,1135037410910306460),(876,13624737989),(878,73753109108662251763941538),(879,3383643),(880,3514711),(881,2711877),(882,3252551),(884,1121518367436087446),(886,8670969634171383210138),(887,3449173),(888,37782326334113491792052244),(890,128656686538949),(892,3449175),(893,3514715),(895,3416411),(896,229254751731762),(901,1040453574143271080),(903,3800299527601094262825),(905,3416421),(906,3449189),(907,3383659),(908,3416427),(910,3481963),(911,8781708649257691111597),(912,1058466323385409690),(913,93701122929993593387991102),(914,581898317464840813677416718498),(915,169328750534697),(916,73751264213560905136619668),(917,959367887847751827),(918,71939757254721205549359317),(919,15772475590),(922,8781713157805590323373),(923,124259109609619),(926,1884360),(927,38387453335714659312222246),(929,170982447611963),(930,9002984002601856041117),(935,1071986469458731210),(936,623995532318581461697775108292),(939,38387453542908282603651134),(940,3137883),(943,12215189561),(944,102265856663610),(945,13423149177),(947,69290958643848673845179311053771284562),(950,11364230279586041364582),(951,140204444147887),(962,8633913994991197044797),(966,837769594772381754),(986,116561655308372),(1023,1039945803960003394480294527029),(1028,136353804877913),(1029,100067638714425),(1030,819747499278802998),(1031,73751264213560905203736724),(1032,1693489813696184376),(1033,8523301092793580413097),(1034,8523413693780588945577),(1035,69823362217059869948977298),(1036,1071986469458452675),(1037,3121461),(1038,215509513912350),(1039,138554371817629),(1040,14228717637),(1041,9187519002281500098761),(1042,208915598770229),(1043,1720444884026351671),(1044,1139540462862508220),(1045,9408897944465281007823),(1046,1148557009912447166),(1047,1153051260670771376),(1048,16980484252),(1049,3383607),(1050,3136257270044453732370),(1051,2804202360970796040210),(1052,1062978719374139562),(1053,2878034374362090709022),(1054,9445881522748867182773),(1055,1148557009576886460),(1056,8781708649255677542556),(1057,1139541013624758459),(1058,139103053766828),(1059,2810197),(1060,140754603040958),(1061,1099007517198532786),(1062,1884328),(1063,1139541563380875466),(1064,11437373172956122243122),(1065,999920078253678739),(1066,544759813722670512407171031194),(1067,8154316667325106069658),(1068,140204712640687),(1069,140204713033950),(1070,14362288217),(1071,1148548761293119647),(1072,1148518522441556137),(1073,12080291861),(1074,40545916528978670063829794310695854130),(1075,140754602934479),(1076,140204712902863),(1077,140204712902846),(1078,1148531167496462494),(1079,140201558532283),(1080,66498779238544706291056787),(1081,140204444598494),(1082,1040455772562514078),(1083,563010433741979690),(1084,127007418769566),(1085,8117427683325660840084),(1086,1121520566123536562),(1087,129208120066218),(1088,1071985917487964323),(1089,4612100382032457539620),(1090,9187518998432269516950),(1091,1396218151281426535),(1092,968391031363518614),(1093,1040455773166575782),(1094,1148557009576747189),(1095,3137879),(1096,314470018906910242585545588798),(1097,1040449725718405270),(1098,73752592536779443454697672),(1099,11584834533905645584426),(1100,1148538315932745878),(1101,3383679),(1102,210564597612600),(1103,136903694655657),(1104,3416405),(1105,999917878962200774),(1106,1040432131384615062),(1107,1873596412307906648),(1108,209465488818238),(1109,127008760971375),(1110,986406529182982294),(1111,7728132914075768724591176608833586),(1112,2548021),(1113,1153058410180829385),(1114,11437553315291949621270),(1115,140754200223957),(1116,136903694672053),(1117,136903627808952),(1118,3416445),(1119,3121529),(1120,140754603008190),(1121,9371999958215322099796),(1122,3800398606792762212393),(1123,208919692550236),(1124,1121500773102297238),(1125,9002857885317668872356),(1126,140754199961781),(1127,1139515171880214682),(1128,1396149973036736534),(1129,8191322758108935536795),(1130,1121530461929676984),(1131,855787295844245658),(1132,210015244378174),(1133,1144036913717887150),(1134,140204713124055),(1135,1121514519010910377),(1136,235303609237560),(1137,113262516822174),(1138,1071983720075550921),(1139,1153061707843354831),(1140,1153061707843297487),(1141,1148521271623344282),(1142,1071983720075288745),(1143,136903493492920),(1144,3121493),(1145,169882935853116),(1146,128657827389637),(1147,1121530462130856105),(1148,314474551198016058893596508180),(1149,986392784549527699),(1150,1035941177416278213),(1151,71939794188723605458084010),(1152,11585118262331840045082),(1153,3383639),(1154,28413151358217949832331284),(1155,14130629347210840129606),(1156,210015244501047),(1157,140204444573918),(1158,3137917),(1159,4686036005156035461182),(1160,1720444883825385527),(1161,13909259411126936551492),(1162,11437733460926311882802),(1163,140203236540582),(1164,9003069580890380656821),(1165,6789194548878142365832),(1166,127008761372879),(1167,206716306915383),(1168,1071983720075485385),(1169,1153061706232570032),(1170,128658296479850),(1171,15436677288),(1172,9372067505057135509588),(1173,1153048512159940783),(1174,98967321255991),(1175,136903761928278),(1176,136903760986153),(1177,8523413684433464918178),(1178,981884780365406231),(1179,968387181864665239),(1180,77380587606835733886230722),(1181,1071983720075223203),(1182,15503581347),(1183,8523224525002375504008),(1184,100067571908759),(1185,139104127525077),(1186,140754468643004),(1187,999920078253891738),(1188,208915598639157),(1189,208915598762076),(1190,103366958029716727928602697),(1191,12765570287955625025562),(1192,1387175209643450404),(1193,14020561422897990426726),(1194,1121499123834806441),(1195,8539483772414766191041708695150614),(1196,208915598762044),(1197,217894373905068582172308439048),(1198,139104933019832),(1199,9408879931165477650614),(1200,8781713157805590405283),(1201,1071985919098577069),(1202,25233924184),(1203,127006882062499),(1204,1071983718196240547),(1205,12544200349672563974164),(1206,1153058410180550825),(1207,9187320822454331687062),(1208,12544200349672563974212),(1209,12617996333166656897079),(1210,37782916629923850497703956),(1211,69520023849408354581758088),(1212,130857387475139),(1213,9445872510601205874844),(1214,8375794703545371508872),(1215,25233924181),(1216,3137847),(1217,127008761438415),(1218,1121530462063894712),(1219,72241988714110318246510746),(1220,16644751449),(1221,959370086870974611),(1222,1387141674270367780),(1223,122609909031058),(1224,4686036005155968368732),(1225,9445854496201287303368),(1226,1711436584052023349),(1227,1148544913472184495),(1228,71335294326897291684176051),(1229,1040453574143418569),(1230,210015244632123),(1231,604183051228544081255485161618),(1232,140754603008222),(1233,140204712976606),(1234,1099007515990450354),(1236,71032767728592055201939643),(1237,73752334156245677089636499),(1238,4686036004052966744086),(1239,4612100383681657872406),(1240,8375677594010597482646),(1241,188574767890526),(1242,16980582616),(1243,1099002567986733239),(1244,136903896236219),(1245,37782916801080429493321778),(1246,11363464597822077575204),(1247,29622150964808873643917362),(1248,139104127262869),(1249,1121517267924459668),(1250,15705358435),(1251,73752813870676832989659316),(1252,572025877857493045),(1253,1396215944002863142),(1254,9445881501855595847854),(1255,12080996517),(1256,102266795630643),(1257,140201558532279),(1258,140204444647640),(1259,1153061706299465897),(1260,8781690623862655934622),(1261,9408879929516680192200),(1262,140754602647727),(1263,563000534647611412),(1264,572025879535517755),(1265,1711496513744511068),(1266,70730351788228314702299290),(1267,1144036913717919918),(1268,112712626946228),(1269,139103053717676),(1270,8707827083075684679856),(1271,84632186827306645718220820),(1272,55012766183341496111448102),(1273,1720444882482872351),(1274,1720444882482815007),(1275,139653412798585),(1276,231451157504041),(1277,1040435979809480854),(1278,11585127268431583174682),(1279,8523251547150365376681),(1280,8781708649257691013290),(1281,126458065264724),(1282,981901272838471763),(1283,7896062248094149165211),(1284,1148548761561784510),(1285,8191327264457543295155),(1286,534855084482626399624106328210),(1287,1058450378654703779),(1288,1860115304400543838),(1289,1071983720075436227),(1290,855787295844130979),(1291,127006881947811),(1292,12617996333166656675891),(1293,11363865418738669363250),(1294,71335294344894647226482863),(1295,70729318639943150436868250),(1296,12617996334815991488582),(1297,12618144953603694714950),(1298,3501636242490319922691048324254520553920438300),(1299,11437481256048577101871),(1300,1067481766225600674),(1301,1153060608666992821),(1302,9335110951675620638893),(1303,15906726044),(1304,1004406083547447455),(1305,4612231013361833705528),(1306,8043735249083731468372),(1307,15532428756830967447588),(1308,1387155418501275701),(1309,1148547113099509926),(1310,140752455327920),(1311,9408902456311715422415),(1312,8781690634858913194150),(1313,138552223965364),(1314,41875428493353922363717622420152418451),(1315,70730351788231613841219766),(1316,140754199945385),(1317,139652943757487),(1318,1720444882952609847),(1319,1720477324451766366),(1320,208915598762043),(1321,1376377),(1322,1144042956669296749),(1323,210015244501051),(1324,1035950524204638402),(1325,122609909285015),(1326,71939757146614470708412578),(1327,1071985919098699932),(1328,1071985916481134748),(1329,9408879931715770310831),(1330,139649252049017),(1331,100066833408057),(1332,12617996333166656798775),(1333,8781713147908308115632),(1334,126458199482454),(1335,777497073694332478412865028122),(1336,1071985916682657955),(1337,11806479191216354689072),(1338,140202699579566),(1339,75262569062031781549850772),(1340,8781713157803979694253),(1341,11437260581316170539046),(1342,139652608213087),(1343,98967321780281),(1344,12617996334815991488534),(1345,57491017589530227767376192838092308498),(1346,136353804517462),(1347,136354877866025),(1348,12544200349672429731917),(1349,119860593516741),(1350,4685968444562810060850),(1351,228706942173243),(1352,210023767326782),(1353,28110071253984067174236178),(1354,631425590996242293211807367327),(1355,9408879919618457878674),(1356,136353670299732),(1357,15436415097),(1358,140754200207561),(1359,1153060609204248796),(1360,8523413693230766112934),(1361,1121526613773295805),(1362,76775312959224383389999305),(1363,1121514519010205719),(1364,579413671530262612657850040474),(1365,11363577187812761837597),(1366,12617996333166656921622),(1367,1071986469458256035),(1368,128657222557782),(1369,1071986469458731178),(1370,36573400640615595303673875),(1371,63144699026110624466972192803066961970),(1372,69823657405502942164009110),(1373,75263712913305982071062686),(1374,69823546725023656029962390),(1375,13020618931),(1376,1144016572148334655),(1377,1144031967324389459),(1378,102266125508775),(1379,1135043460975624316),(1380,1414164371814653978),(1381,73752592523266994365243547),(1382,12080865429),(1383,8781690634857772146863),(1384,1071983720075288751),(1385,990912328639266975),(1386,1022439721631121555),(1387,138549740404857),(1388,15385007945872021471258),(1389,1099007515789058211),(1390,1099007515789025443),(1391,1099002568590680211),(1392,1693452427213086808),(1393,12617996333166656921670),(1394,139652272644191),(1395,11806479191216153337904),(1396,9039945049691890835657),(1397,1396185709312139314),(1398,3121463),(1399,963886874127425559),(1400,1387155418501259314),(1401,29622077177831479294066738),(1402,1720444884026613839),(1403,569519823655680271254642270358),(1404,129208120262822),(1405,9003002018100078551241),(1406,9187518980837935972488),(1407,12215083159),(1408,1148544913002586302),(1409,229253677752355),(1410,963872037365260377),(1411,1387225245946380338),(1412,71637488735172821102379162),(1413,855786745484386458),(1414,1531274456680013877),(1415,170980635459634),(1416,8117553796212875288733),(1417,140204444393673),(1418,139101912670389),(1419,860289795624386715),(1420,990912328840634522),(1421,4612172461069388365874),(1422,3136257265096450080786),(1423,5172564160505203339586295840342162),(1424,1040440377990373555),(1425,11364005066061245726740),(1426,1058472921193439433),(1427,11437553313642615029798),(1428,1062978720179380399),(1429,115463853326510728799469615),(1430,1387139475112869933),(1431,37783396461460141648576565),(1432,4464553466435654320178),(1433,15237262836703147900950),(1434,4612231012812077891640),(1435,1693419986183954488),(1436,9003002020299101733012),(1437,1148547112294113455),(1438,1144045709810909342),(1439,8670825501388973662362),(1440,29621708112329671178600470),(1441,1071983718196175017),(1442,12544348970109601751060),(1443,1711436583985127484),(1444,12617996332616766865463),(1445,11437373172956122243110),(1446,1139513522209980564),(1447,1878054926387961875),(1448,69520023853916902279889046),(1449,1148547112294277310),(1450,1062978719441445059),(1451,1099007516393103538),(1452,1720444882751512638),(1453,940872817863730640681400000556),(1454,1153061708312830135),(1455,12618144953603694714902),(1456,1441249191698858040),(1457,1720444883825385534),(1458,9408807852129016660127),(1459,855784546461073431),(1460,14362566807),(1461,66801195160903945496641682),(1462,102266259726501),(1463,4787228079226556281432398798028962),(1464,851282594758877330),(1465,1004422027338637506),(1466,1067481768373346498),(1467,1720444884026613847),(1468,130305551278274),(1469,995399983804268701),(1470,103915929641106),(1471,8080628783416612413621),(1472,11437260579116945915942),(1473,1396149973036736550),(1474,139650191056955),(1475,8781690634857973473426),(1476,1058472919515455634),(1477,8523364153085176234130),(1478,127008761045161),(1479,1153060608600146101),(1480,1153060609204125883),(1481,1121517267924459716),(1482,936859236700815528),(1483,136901614280841),(1484,106665178718370),(1485,13020651699),(1486,112162871140533),(1487,9002929945110931480740),(1488,1062978718233223331),(1489,1724912746170351664),(1490,1139515171880214698),(1491,1153058410180567209),(1492,837769594638147638),(1493,130307363242181),(1494,124808261599429),(1495,990912328102273171),(1496,124808798503109),(1497,93091900062088041737895956),(1498,986391685037899923),(1499,1035952723227951303),(1500,37782916801080429493280821),(1501,1153060609539801308),(1502,1058467972988494019),(1503,8191327264458147291295),(1504,11437553313642615029782),(1505,616558219569349973360910762130),(1506,208915598770235),(1507,11363577188362517651492),(1508,9003065076741601419411),(1509,7010605019007691284634),(1510,11437526295343385591830),(1511,855787295844245531),(1512,1099002567986421907),(1513,126457461932231),(1514,6789212563826609037448),(1515,94569275646117),(1516,4686036005154961473596),(1517,107214464581781),(1518,1139540462862295221),(1519,11476992165),(1520,1396185707164639270),(1521,1711436585125765173),(1522,70729171052474814881349786),(1523,4612172439626495467540),(1524,73752813906716077113884835),(1525,98966986522773),(1526,1148520721666203814),(1527,631419243582268978700674875550),(1528,1387177408398270500),(1529,11437553315291949621286),(1530,8781690634857973399710),(1531,972891332455989384),(1532,210018935758942),(1533,69823804871354847736512678),(1534,57733070904156361382412424),(1535,7969948313477736579208),(1536,138553901514876),(1537,1153051260938977448),(1538,1153061708111470767),(1539,616563659809352239834249511062),(1540,986405430141468826),(1541,1135011022027194517),(1542,846779546229661863),(1543,119860995530845),(1544,579423041849166354041236045975),(1545,138553297895597),(1546,67103463608383188885553298),(1547,130304208838818),(1548,102266796671027),(1549,229256563884091),(1550,572025878461775931),(1551,572025879401316411),(1552,5152311451789907329214400867582106),(1553,1103512766093451455),(1554,126038708035597594008600683),(1555,16712114228),(1556,38387453497865138430525490),(1557,15384998937023834923076),(1558,8523224523902394065032),(1559,210564866211899),(1560,572025879535648827),(1561,1153060608667197621),(1562,4686036004055584309303),(1563,65591642201524358180290724),(1564,968380583385489559),(1565,1116992775226073140),(1566,8191322759759008489673),(1567,14094366441082954178654),(1568,12214247475),(1569,127008761307339),(1570,1148544913472209071),(1571,117660831694999),(1572,66195846807381092649484442),(1573,69823399110542519071654035),(1574,139104932520105),(1575,119860459299015),(1576,846779546229661850),(1577,100066162565269),(1578,8191340772507713486999),(1579,9408825884121323061434),(1580,77077839544019371282784442),(1581,9335124487216131555484),(1582,1067454278904684692),(1583,1135028614817333420),(1584,126456052383783),(1585,1067477920552427668),(1586,140202699612334),(1587,73753219599959565679304852),(1588,9445872475962764271764),(1589,169328817643539),(1590,103915929772194),(1591,121510733455532),(1592,1139541563380678826),(1593,9408879933364098293918),(1594,115461787854213491823665214),(1595,1148544912465666214),(1596,127007486189734),(1597,616563659809334222686961025174),(1598,16040943774),(1599,76472601789873624123146395),(1600,115457101723629448165965854),(1601,9408879925118163730598),(1602,1693489813695438904),(1603,614082641722238621718240624804),(1604,1148557007966085307),(1605,14295916630),(1606,1139532216055341243),(1607,7859263338287885222045),(1608,539799590273130441112164728978),(1609,347129889444461672922638280106215606599827),(1610,9335002860335821774996),(1611,15704498285),(1612,1153060609204125877),(1613,8670969634170376544442),(1614,8117553783566612283539),(1615,77077544387106992138313874),(1616,140204712829109),(1617,7010605019008362463400),(1618,1121513418693992617),(1619,1121518367436087494),(1620,136901614297225),(1621,8523224525002509721750),(1622,1153061704890245278),(1623,1062978718635778217),(1624,1148548761762881719),(1625,77077839584549566758051999),(1626,9408915964910835785879),(1627,9408879910273146044591),(1628,127008828047506),(1629,15504007314),(1630,208922913775669),(1631,571995401465880107155968999574),(1632,1040435979809628329),(1633,16040911006),(1635,1153051260939133103),(1636,8523418197381021769911),(1637,8781690634858913095846),(1638,1040440376715141278),(1639,8634080632029593223327),(1640,631419243434582421274960904354),(1641,9408807860375689478291),(1642,1040449724778561682),(1643,73752444949314404689019026),(1644,1148531167496429742),(1645,7010587004609718722710),(1646,4612172441275964235802),(1647,9408879927317589729454),(1648,1071983719337238694),(1649,1148547113099706558),(1650,8634067138824910708890),(1651,140754468380845),(1652,1144019320927740062),(1653,842270998262964375),(1654,8154447285458933547180),(1655,75264155689208047080120488),(1656,129206173687981),(1657,64382236699012567529791657),(1658,9408830389920309264538),(1659,68311909709049317496742046),(1660,102265185853589),(1661,990912328102305951),(1662,1062978719843868847),(1663,1148531167496462510),(1664,1058470717337813140),(1665,8117553787416043864223),(1666,4612231013361833672757),(1667,138552223965370),(1668,126039814907782820544184412),(1669,14698569890),(1670,9408830389920309264546),(1671,136351656124469),(1672,529900603504439915668638515355),(1673,963883583378350277),(1674,999920078253891786),(1675,9002839870919159349396),(1676,111613651992722),(1677,14093884488297558556734),(1678,113812272791734),(1679,8634062631925674623125),(1680,67103500542408131735937186),(1681,9408897947763815891151),(1682,9002929945110730014868),(1683,70729097265500169176367258),(1684,8634062630276407222431),(1685,1071985367463542883),(1686,63475763668198435427893396),(1687,963872578731434007),(1688,9002835366219215044756),(1689,9003006503005659103389),(1690,13020602547),(1691,4612100397426022998069),(1692,93701049143017298549768254),(1693,4686036004055584063548),(1694,102762089264516544363667485),(1695,1720501510016426046),(1696,8707921672961711890605),(1697,8707723493685574607012),(1698,1860115304400543806),(1699,8191340772507579359426),(1701,8117553791814291906722),(1702,122608030015637),(1703,604170960900400739994484039826),(1704,589330793994154389098380648603),(1705,8117553796212875280533),(1706,4949489840399399017178788863074482),(1707,74960411403112718263451814),(1708,115762838568873246023598187),(1709,347127563579462400572508746605720407097499),(1710,106663500767381),(1711,65289927305006456960729237),(1712,131407344656581),(1713,1711470125062791276),(1714,631420150387336677060953809086),(1715,138553901154425),(1716,986394981894971547),(1717,9408902456311715061933),(1718,68310876628332994337489059),(1719,1062978719843958959),(1720,614092010675975200960264028308),(1721,14363033683),(1722,77077728922105571733528732),(1723,623995532097085408879574401179),(1724,1144013269855313977),(1725,12483289151),(1726,210019204194414),(1727,106663500800151),(1728,102266662002749),(1729,1711470125062791260),(1730,1387155418501308469),(1731,169330495414325),(1732,8523251547150365376687),(1733,136355146694762),(1734,1058450378587398298),(1735,1135007170179334207),(1736,9187577545776375963797),(1737,8523323606392395554974),(1738,1040455773703495846),(1740,71938096822548198619160739),(1741,71335294344902343807885467),(1742,140204444180655),(1743,14094366414690983952478),(1744,1153051261945897136),(1745,136354878521464),(1746,71938096854073946102120617),(1747,1144050657008746559),(1748,11437373169657520234534),(1749,954862088324022309),(1750,74960411403112718263451798),(1751,138554169589859),(1752,1540282755446382647),(1753,1099002567986733237),(1754,122610245099694),(1755,855786745148760218),(1756,1099002567986700469),(1757,837739358068654172),(1758,140204444205231),(1759,14020579437296499900508),(1760,1153052360316616880),(1761,1116991672023973949),(1762,67103463608385388982788270),(1763,5172566636989929404695086582063266),(1764,1135011022027137180),(1765,633902378470239620574169751727),(1766,4746633558828370686730265003573395),(1767,986399931912011934),(1768,9408830389920308936850),(1769,67405768890801585246396594),(1770,5111781293392472872453935521480724),(1771,14130629346660950097975),(1772,71334740911058234872725699),(1773,8191345281054673428652),(1774,604180029024783603213383516311),(1775,986405429537317021),(1776,986401580642582683),(1777,41875509622990522991342555760354967715),(1778,113262516986039),(1779,1071985917353828522),(1780,7969930302378097582276),(1781,9187519004478375608489),(1782,999919528095088794),(1783,986405430275440794),(1784,71637525696215513090637978),(1785,11585118262331840045098),(1786,12214296627),(1787,8117553797861740028051),(1788,5111746643162070122195947479269530),(1789,73752592550290241397096603),(1790,2654103136422698351714991390689658658134270114),(1791,25502392365),(1792,1139540462862434485),(1793,139650460450984),(1794,1058466323251175625),(1795,9298158932676165722259),(1796,77078171625942345317941423),(1797,1058448728917385385),(1798,563000536795357237),(1799,9371999958214516793416),(1800,1071985918628880557),(1801,1062978719373877406),(1802,94909974836499244401467418),(1803,12483723315),(1804,1414215499306721333),(1805,14094370921041806483550),(1806,1153061707037761695),(1807,9187406393047214530718),(1808,73753109063631204567433364),(1809,140754468692181),(1810,7010609527555859275949),(1811,215426352508498188554591346726),(1812,9039904515644030443671),(1813,846779545692692634),(1814,589330491430671611160809824443),(1815,1035926878462722105),(1816,9335110967619613073595),(1817,986394983572717723),(1818,126456052408487),(1819,382843905034723349),(1820,210564866203708),(1821,208922914275453),(1822,1153061708312797359),(1823,542282119738843478152698986644),(1824,73753219672020458453442708),(1825,579423041849166354041235824787),(1826,140204713009374),(1827,1058470171944542364),(1828,855786745887121574),(1829,71939609626716073086017705),(1830,604181842671807983931708883102),(1831,604181842671807983931708924090),(1832,1040445327000658083),(1833,73753145952609153544765586),(1834,1099005316765802659),(1835,1022614642672521157640169947234),(1836,127008761307302),(1837,767593554413067105440985702450),(1838,69823804974949734934921374),(1839,1148557008099983518),(1840,1040455772562571422),(1841,631419243692971966089072861371),(1842,69521425968616984666505402),(1843,107214598815895),(1844,75264303276668684913254568),(1845,1121520566123536531),(1846,9002826357371229806740),(1847,604173378862733952191225413783),(1848,529901812135089096124200550547),(1849,999920078253842627),(1850,1035932929870848162),(1851,579423041849166354041236054178),(1852,139104932815029),(1853,9445854496199139557544),(1854,42373970151125263975324852650524352670),(1855,127008828309650),(1856,4694734275228518870135844669667917891889414190),(1857,1121520566123585717),(1858,111613786210450),(1859,140204444541150),(1860,57430876324719854921883794),(1861,9187320822455136936083),(1862,115157047326842945460961316),(1863,9445854479156709327016),(1864,9445804935713725423774),(1865,1121513418693976233),(1866,209462804045879),(1867,963872587053506668),(1868,73752592550291891805569210),(1869,77077691956552683652341922),(1870,208922041360491),(1871,74960115993965770475790362),(1872,1148548761762848943),(1874,1099005316765769891),(1875,140204444647608),(1876,1135043461243666541),(1877,140204712878293),(1878,14020363257917316472940),(1880,5172603779120559642254789488263327),(1881,73752002110347100885827732),(1884,11438116350465978368059),(1885,571995401650388096784331694266),(1886,140203236507838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441057 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c716885f0055 0x1c162e8852f0a0e 0x17ca4d3cebb19c5 0x100c2c481a5834a) (w 0x138c63784df145e 0x326c2e88d47134e 0x348c2838ce30e0a 0x276c0b4852f0832)) (q (w 0xaec138886482d3 0x21bc157470583e6 0x269e108802b0312 0x7ac0b981b50be5) (w 0xadc0e48c6493b7 0x26c2f985ef0cb6 0x1fd2662c01f0b5e 0x1ee23fac55b12a6))) (q (q (w 0x368c0b4855b0aca 0x1e220b4c1690cba 0x17346f047b99c2a 0x82c6588b0b0b9e) (w 0x7ac092817292a7 0x254e18389529a93 0x1e620d2c1a50b15 0x156c3fc87ab0da6)) (q (w 0x365e2ff82988da7 0x368e20c8dfb0985 0x175c1da88811d35 0x2545178d509bf7) (w 0x2ef426084c3075e 0x38b602f8b389c2b 0x38b274dccbb0c1d 0x267a751c01b069a)))) (q (q (q (w 0x22f4756499f959e 0x3abe301893a959f 0x2a75ac3630675 0xcc452c4eb79276) (w 0x24ee65d893a9d77 0x3a2659c8acd1d11 0xe9275fc2051ba5 0x3a221a2c3450dc6)) (q (w 0x1c143d543a591f6 0x28458546e38f06 0x1464947058616 0x3892649c169092a) (w 0xeac0054e898612 0x7c04a802a9d83 0x27921afc35f1d82 0xc42760c3ed0662))) (q (q (w 0x2a761cd651a52 0x2ecc3f84eaf9d5e 0x306440587810f52 0x336e1868cda9767) (w 0x1fe43c18b2f0f55 0x30ee6878c3a965f 0x3b1601383b51829 0x1e243cf82771b51)) (q (w 0x10546334da98fba 0x3ae675c87b098cf 0x14bc2e88eb718c9 0x11441c085509d6f) (w 0x14bc425872d0072 0xac2ec81690832 0x262a01cc50b0a1a 0x15ca396c1b7036a))))) (q (q (q (q (w 0x1c643f887ed0b26 0x3752763c9650e66 0xa240b58ec71d52 0x5d40e481d11a56) (w 0x31441d288eb03de 0x173c32e8eab0612 0x2ce4023844d08fe 0xe9620c84c7073a)) (q (w 0x3692371c55b0dc5 0x9bc5f34d2b83d2 0x1e1c3d788031d52 0x4a41d2899f0dc6) (w 0xeec00483390662 0x11c5be80bb098e 0x38b47518b390032 0x3aac0b4865d0832))) (q (q (w 0x2a05dc5cf0a16 0xe9675a8917028e 0x31424cfc55b0fd5 0x2ec3038acd16fa) (w 0x154419883a49673 0x2df630185cf1d5e 0xe2454d89db06d5 0x1064004833b070a)) (q (w 0xa2425f86030b9e 0x2a6a6d2c1690cba 0x2c0c48de30272 0xc242e78eab1b4a) (w 0x2ec59c844f16fa 0x369620c81690a16 0x19746d28d111b59 0x2ec303850d0a16)))) (q (q (q (w 0x3446283898f0612 0xe4414489771535 0x273c0e88cc504b2 0x2c2c15b8a430312) (w 0x173c7558d1118a2 0x141c4c783090c0e 0x2ec59c844f16fa 0x25de32e841902d2)) (q (w 0x1b4534811506ad 0x1dc466d879d131a 0x1b1c37c855f18d6 0x1fdc4ac87470d7a) (w 0x1e1c40187db1b86 0x263c5be89770ffa 0x106459c844f08fe 0x3aac28384f702d2))) (q (q (w 0x2ec30381bb0cba 0x245c0a38a9680db 0x246c1b541478c06 0x6440f85f30722) (w 0x273c0ee41bb83d2 0x1fd46d4436b82d6 0x1ccc3988833117a 0x196c4eb491b92ca)) (q (w 0x7a40b8836b0722 0x4b454d89778b9e 0x2ecc023844f1236 0xa244b287330d76) (w 0x3aac0b484191312 0x36b24c6c65d0a0e 0xc344c78a6999b6 0x2f8a59cc5070cba)))))) (q (q (q (q (q (w 0x1f6c754879d1d2a 0x26343c387af1006 0x141c755806d1672 0x5a405d81470c0e) (w 0x32ec1d2406d8cba 0x12dc32e87ef133e 0xac20c816900da 0x1dc2036c50d0a16)) (q (w 0xe9654d80bb950e 0x1e7422ec45d12b1 0x300454d87fd0fb6 0x4b40a281390ebe) (w 0xae46e48de31b26 0xc244d3809b0312 0x143428584f71d56 0x197428389890b9e))) (q (q (w 0x22f43fa477199ca 0x1fc44c6c9650e66 0x5141068258934f 0x3aa474f4a87861a) (w 0x269c59cc7af1006 0x26243b8893b150e 0x19747558507131e 0x5a41a4800b0b9e)) (q (w 0x1dc60368ce5010e 0x516186814503b9 0x5aa4d3c3091b6d 0x47e0f38139023e) (w 0x1ebc3ed842f0f39 0x3424362873312ca 0x269c4c48289023e 0x12e40f3817d028a)))) (q (q (q (w 0x2c3b884cb18de 0x197475585070b9e 0x31940b4806d0692 0x47e4cf87ee80db) (w 0x1ea20a2c2051d36 0x22f43f687f114a2 0x5f63f789650e66 0x26247558419028a)) (q (w 0x1b430d85070cba 0x5161848ebe80db 0x1ccc45e89e30fe1 0x278a4d3c9650ee3) (w 0x200c3ed879d1d2a 0x1fba4d3c9a70f5e 0x294612d87710c42 0x269a5bec5c70aad))) (q (q (w 0x290c1dd4c019312 0x2ebc10983090562 0x31ae0038eab0146 0x141c4c48eab02f9) (w 0xe142f94cc58cba 0xac6358cc49a13 0x31ae285806d0a1a 0x30da534c30d14d1)) (q (w 0xa340ee8453139e 0x32dc0a58b7d1aba 0x2f24107830d14d2 0x197420c8989134e) (w 0x173c2838eab02d2 0x140038dc70996 0xac6358c6f03ce 0x269e285850d00da))))) (q (q (q (q (w 0xdaa61bc14b122d 0xe5c009813f14a2 0x296c1868c3714b2 0x10fc22480451312) (w 0x10644d386030c0e 0x3aac2e7850702d2 0x371c25c84cb0cba 0x31bc0f38005000e)) (q (w 0x1434036802b18d6 0x34245be413f8a16 0x79c52d8bc90296 0x12e4229804518ce) (w 0x8246fb805b18de 0x5a420c813f0c36 0x1b401585cf0a0e 0x1cca09fc50b0a1a))) (q (q (w 0x11264b28ad7159e 0x7741bf81ab0be5 0xc345e4814b0aae 0x79c22281690b9e) (w 0x3aac600444598de 0x371c25cc4cb0a0e 0x31ac2228005000e 0x142c286802b027e)) (q (w 0x29aa4d3c65d00da 0x26400f81e70e5a 0xd346728baf1d32 0x51425c472d8c36) (w 0x23d44d3872d088a 0x1434015813f0b9e 0x19740b4806d0a16 0x11242c9856080db)))) (q (q (q (w 0x2dd42f9413f8176 0x2ff40528391000e 0x1fc4144813f0376 0x31cc67c844f08fe) (w 0x19940e6830d0612 0x13042618da30c06 0x19740b48eab0832 0x1b42e780250052)) (q (w 0x173c1848664827f 0x278c75c414580da 0x1ccc39888bd1066 0x226460041bb92ca) (w 0x3a842658eab00ee 0x305427180a51d82 0x940368419028a 0xe4632e85cf027e))) (q (q (w 0x11160b48495148d 0x11144c481bb1671 0xe4400389e5010e 0x4fc26581451d42) (w 0x1b420c80290b9e 0x37a209fc65d1d56 0x284015814587fe 0x6ee20c84c10986)) (q (w 0x13221c8c30b0cc9 0x12e629e80a3028a 0x22f441986371b51 0x15864b287330e62) (w 0x200c3ed8d370f39 0x1fba2b0c5610c6f 0x4c6b6812d1236 0x37441f6801f072a))))))) (q (q (q (q (q (q (w 0xac15583ff074e 0x3aac6588bf50cca 0x26c05088530982 0x181c30184190986) (w 0x6ec24a847f1b46 0x5a432e806d027e 0x6ec1f8802a8377 0x106426084c30142)) (q (w 0x2a0ddc13f00da 0xfe425e8dcf1c56 0x17cc1c486d50356 0x1cb61ff81eb13b6) (w 0x4c1ca83670749 0x1e0409685608fb7 0x181c157816b05de 0x164436a81b50356))) (q (q (w 0x7ac39685f319ae 0x106401583ff0fb6 0xa2463784e30996 0x324c25c45619312) (w 0x12e675581690832 0x4fc75583910ac1 0x31bc4a984b9088a 0x19740b4806d0376)) (q (w 0x173458f802a8ac3 0x254c22284b90ac2 0x1b40dd84e318de 0x1e1453741bb827e) (w 0x1ccc3678c250f36 0x2ce460c87f112ca 0x3aac58b86650b62 0x113c23f8087027e)))) (q (q (q (w 0x130c32e81bb159a 0x1fba25cc41900da 0x31cc08f45618ab6 0x368c3018665061e) (w 0x12e403681690cba 0x5645b7835e8e5b 0x17842f4828d0276 0x38c331825904aa)) (q (w 0x1cb42e6802b013e 0x113c24a8b690972 0x130c6d18607159a 0x19740b484190982) (w 0x3aac173813f00da 0x3b04264435f8376 0x1cb62228c008973 0x3aac32e878580da))) (q (q (w 0x246e0a18c768fb7 0x246c4d3c55b1c5d 0x1dc43f7862115c2 0x291e0158c3d1312) (w 0x1b40b48419061e 0x1f6c09f865d1d56 0x29460dd835f0996 0x359a4d3c9a70c41)) (q (w 0x269c39988bd13c6 0x29664c487ef13c7 0x296452dc495177d 0x19942e385cd0056) (w 0x197420c87db14a2 0x4fc0368eab02d2 0x4fe1af84cb0376 0x35920ddce430055))))) (q (q (q (q (w 0x1fd469c435f8832 0x1ccc39888bd1066 0xbbc3f787f592ca 0x327c61e898906be) (w 0x106426088530dea 0x5a409f865d1d56 0x37f21afc06d1962 0x10645fa802b0a66)) (q (w 0x1e1a528ccb102d2 0xc2452887f50c6e 0x11144c4866505de 0xd7c2658c6f0722) (w 0x1974755806d1962 0xd7e0b4813f0692 0x35842e785cd1b89 0x4fc036841906be))) (q (q (w 0xd7c68e8d6486bf 0x106409f84c10dea 0x2d84535439180da 0x1a1475685910c5a) (w 0x1ccc39d8771117a 0x180c2288a7f15c2 0xa40138bf51236 0xbbc3f887ef131a)) (q (w 0x30f44c483911aca 0x1b420c84c10dea 0x347c75581690cba 0x291a1c8c13f06be) (w 0x1f6c75086651a52 0x1b420c83910996 0x5a409f865d1d56 0x4ec12c439186be)))) (q (q (q (w 0x34a400587db157e 0x132c01583a50376 0x173c2e684c118aa 0xd7c1c885c71ac2) (w 0xd24036865d0832 0x199209fc169027e 0x106426180a110da 0x47e731811e86bf)) (q (w 0x1b420c865d06be 0xd7c727866486bf 0xd7e09f861b00da 0x173c2e68de102f9) (w 0x3aac226847f06be 0x1b4261861b0cba 0x1bd20bec419027e 0x1b4260817d023e))) (q (q (w 0x1ca208fc65d0832 0x31dc6b282030492 0x186c7618969114a 0x2da41f680291ac2) (w 0x5a426086f5187a 0xd7e68f84190986 0x80c6dc81050471 0x1041888d1916e2)) (q (w 0x47c68f835f1aca 0x5f437a80270052 0x1b420c84c10986 0x1fc2020c13f0c36) (w 0x47e39988bd0c5e 0x47c0bec9650fdd 0x4c0f585f30b22 0x262426584410736)))))) (q (q (q (q (q (w 0x319c0d685f2823f 0xac1ff811f1a4a 0x8145ce8e890c36 0x3a24222802b0b9a) (w 0x8145ce89530e0a 0x31bc036865d1d56 0x5a409f804109be 0x1042658784823f)) (q (w 0xd7e32e8eab023e 0xe542208d310025 0x2c76081450246 0x31bc30d8c15014a) (w 0x138c20c83b107fe 0x246c1248e3e828b 0x5145e4805b18ee 0x3a84332830f0056))) (q (q (w 0x516101861b02d2 0x110400981251a61 0xe4630d8393072a 0x179c1c88a5b176d) (w 0x1734015830f0cc6 0x36e40a285c70b9e 0x186c036841906be 0x5a409f804118de)) (q (w 0x494145411f823e 0x2e744a98d25046a 0x51630d865d040a 0x197475584cb0e59) (w 0x137c08f8447028a 0x1b409f804118de 0x34a41ff802a86bf 0x106475086650be6)))) (q (q (q (w 0x274c4d8439182d2 0x35842e6853918aa 0x319c73683910b8e 0x5141af82031b72) (w 0x137c08f8349088e 0x5a420c804118de 0x10609f861b00da 0xaa036c0070375)) (q (w 0x143428580411676 0x4fe02c8454823f 0x7c2c4800b0c06 0x79c0e48e1316aa) (w 0x2ea0a2c4190bda 0x24ec6cc81bb8dc6 0x1641db800b0316 0x170420c84551aa6))) (q (q (w 0x47c286850b0cba 0x264438435f8082 0xdac7568ac68723 0x163c6b781d10b22) (w 0x2ecc02380cd097e 0x269c39988bd0d76 0xdae144898905ce 0x1e40a38a690fde)) (q (w 0xd7c30186070722 0x47c17385070cba 0x38140a2865b1d56 0x10407985c102d2) (w 0x1b8c3f741458a1a 0x7c6b586030a5e 0x197420c8145145e 0x47c0b480411c0a))))) (q (q (q (q (w 0x516286850b0056 0x25dc1c28a3b0375 0x1ea20a3c289089a 0x12fc066804717ce) (w 0x180c3c0858f1a1e 0x17c42c88a2f028e 0x7340e987f10bee 0x3014079884903ae)) (q (w 0x5a402085c10832 0x47c173850d0cba 0x142c01581451d56 0x33c463241458a1a) (w 0x1040a28c6f096e 0x2c0798390828b 0x17b40f38e13003e 0x14bc4cf41479c0a))) (q (q (w 0x28bc00f8d6b0377 0xd7e0b480411c0a 0x2c29b8add06d5 0x10641af83911d6e) (w 0x196c283865d0b82 0x3aac08f82e7028e 0x1040a2834901e6 0x19743f7850d02d2)) (q (w 0xd7e5178d74828f 0x2c25f818b0b1d 0xd7c0798391019a 0x17040a386030896) (w 0x143428580411c0a 0xb9c0b481450692 0x17c20a3ceab023e 0x62e517801f03ce)))) (q (q (q (w 0x5c21b5c4490175 0x275c0f48139071a 0x2c709859106d6 0x3cc14483911d6e) (w 0xd2428685071312 0x3aac08f82e7028a 0x19740a3818b180a 0x1042e081691c0a)) (q (w 0x31bc25b8cf081e7 0x10463280f3023f 0x354c54b8eba81e7 0x5a422a8df70e4a) (w 0x106428b8b3b0a0e 0x79c53541398c36 0xe920a2ca2f003e 0x264263857b195e))) (q (q (w 0xe4228838b028a 0xd24005805b0e6e 0x38142e085170272 0x5a432e80410c36) (w 0x10408f841901e6 0x33743d4403998ca 0x164417787810fe2 0x11543018d5b0cca)) (q (w 0xa40b48e051d56 0x33e40438bbd0b82 0x9420c80390986 0x21d2079c0411676) (w 0x940148ce30a5e 0x4e62c886d2823f 0x51404c800b1c26 0x21c702841908a2)))))))) (q (q (q (q (q (q (q (w 0x356a0a3c02519f2 0x38140a386030272 0x47c59d80250052 0x1045de85c11d42) (w 0x106401c84c3010e 0x3ce0b480f31d56 0x3ce079865d0fdd 0x51404c85170015)) (q (w 0x3cc30d8e4d08a2 0x10645de84c319f2 0x2cec01281691c0a 0x3ce01c80410b82) (w 0x1ccc02386bb1765 0x1f44c48965008a 0xdfc6ee41398fde 0x51624a847508ee))) (q (q (w 0x51409c805b1ce1 0x182c25e85f30016 0x33c40f38e130c06 0x31bc517835f1c22) (w 0x2cec75080f309c6 0x17047558419004a 0x19740b480411c0a 0x20ac01540f38072)) (q (w 0xe42e08e1501e6 0x199209cc4190082 0x5162e08dfb10de 0x6920a3c52f17e9) (w 0x28bc01583ff076a 0x4e42e08c6f09c6 0x3ce020816901e6 0x259439988bd1b05)))) (q (q (q (w 0x11da0c5c9890fe2 0x1fbc0c5849500e2 0x10640a280f30016 0xe432e81691d56) (w 0x28bc5578e110996 0x31bc02085c109c6 0x39c33240718272 0x3544104805b008a)) (q (w 0x106403880f30016 0x384401c81691c0a 0x17042718a2f155e 0xe609c8c6f0082) (w 0x1063e3896b0fa9 0x1ea2038c1ab032d 0x24542ab40f39396 0x26fc30083530d96))) (q (q (w 0x1fc209cc2f1125a 0x142c70441459d2e 0x291462841698a0e 0xc24051821310b2) (w 0x17c20c5c0070072 0x4a40ee81b50cb6 0x17ca0cbc5cf139e 0xe1c1868d2b00e2)) (q (w 0x65c0b6816b0512 0x173c0f481411686 0x1d843d74071927a 0x1c04453879c832f) (w 0x362c29084070272 0x173c60c8197150a 0x355a09cca991012 0x4e40a5830d041e))))) (q (q (q (q (w 0x24f454b818b00e2 0x141c27b803902d2 0x2cd43e740718a16 0x223209cc7cd0f96) (w 0xb0459a418b8c32 0x38ea0d2c27b032f 0xf345d741e7917e 0x2e7420085f3082a)) (q (w 0x28c47d88d70392 0x1e42107c5cf0612 0x4e412d8267196e 0x1f343d287cf0582) (w 0x2cdc133879e86bf 0x1b8445e87391c76 0x65a1b5cae30dee 0x1e9c3c987dd04ce))) (q (q (w 0xd4c430836b0fb2 0x2b8c3ea41979686 0x294a1b5c7311206 0xd7c3f785cf032e) (w 0x2a5c104820f1012 0x1c40c58169127a 0x267c01c850709ee 0x7cc2ef40718fde)) (q (w 0x5a639987830f56 0x155c6e083851255 0x75c0e68c230c4a 0x1c40068dbd0cd6) (w 0x1c628580390b9e 0x372a0cbc26714f5 0x245a107c5d90cd2 0x28cc2c8858903a2)))) (q (q (q (w 0x1e943b282c104f6 0x176459d80390f9e 0x83e107852f171a 0x99c2a9814b1019) (w 0x13dc107836b0c42 0x14bc5c685d90a0e 0x1fbc038872f06a6 0x83e01c85071012)) (q (w 0x2cec107899f08c1 0x83e01c850700e2 0x14bc286850b10e9 0x83c6de8039001a) (w 0x3052038cc6500e2 0x26fa107c4250662 0x83c2ac435f8a42 0xa52107c0070a62))) (q (q (w 0xa5615e831b0336 0x216a15ec0711345 0x395a1b5c0710b9e 0x1cc445e8e3b1b5e) (w 0x47c0be83918e66 0x1c46228997061a 0xe41b584591012 0x28220bec7ef133e)) (q (w 0x265c0be87d70b9e 0xdae2ad830900e2 0xec63d482f10f2d 0x111623b83690945) (w 0x941078c111132 0x28240eb8029083e 0x5f41b587d50b9e 0x2ada0bec03900e2)))))) (q (q (q (q (q (w 0x5f44cf420f8582 0x22f4367820e82fb 0x1c408f899e86d7 0x21ca08fc7ef02fa) (w 0x47c00685dd00e2 0x4f472c411f8072 0xe43e3417d8a66 0x19a470e8e5e8893)) (q (w 0x12fe038811f0897 0x62c1338169166d 0x5a6224855b080e 0x62c4058c191661) (w 0x12fc0b487990a4e 0xaf453682bd0892 0x11820b4c2bd124a 0x1c401c81690896))) (q (q (w 0x64a0b4c2bd023e 0xc3c435418b834e 0x21a4038811f0056 0x1e7a0b4c16900e2) (w 0x171c33282ef0d86 0x5f46e842bd80e2 0x159c265876b10a6 0x1ccc45e80711296)) (q (w 0x1994185802b123e 0x171c3cb811f00e2 0x112c361879a8897 0x1c433282ef057a) (w 0xe40b488090b8e 0x4f453342bd8faa 0x3ac43048d0b0aa6 0x199418883910c42)))) (q (q (q (w 0x1c415e895f0b8e 0xe40b48809023e 0xc2c15842bd933e 0x9fc54d43918142) (w 0x37e40838bed0897 0x2a540508391056e 0x82c2e385cd0056 0x47c0388cb1060e)) (q (w 0xe4615e803902d2 0x246c0be8e7d1a19 0x1fc2230c665061e 0x39f462a44bf82d2) (w 0x23b448d8cab0c12 0xcdc55f8665061e 0x180c29987288a0f 0x142c63987628a17))) (q (q (w 0x11c12d850715c2 0x1bbc34080b50c42 0xcdc55f8e3b0e8e 0x1c4332830f0056) (w 0x1daa283c11f0b8e 0x1fb43d48461034a 0xc3c01585070996 0x1c425f85c70cca)) (q (w 0xaf401c8809023e 0x359c3ea84490722 0xe440f3416982d2 0x1fbc224897f02d2) (w 0x6960c3858a82d3 0xaf60388e4502d1 0x5a41c8c5c10cc9 0x47c015444980e2))))) (q (q (q (q (w 0x394a224c4490616 0x1324301860b0146 0xed44408d0b1a46 0x5a403884490bae) (w 0x118656285528893 0x53225fcd4f19e9 0x65c3cb4507820e 0x1ea44b287311066)) (q (w 0x14bc1778553025a 0x20240388ce30ba2 0x267c01c844902d2 0x65c66c8390832f) (w 0xe46038811f02d2 0x14bc43f871f08c1 0x34cc25f4461876a 0x391c5b68605084e))) (q (q (w 0x175c013858f1a46 0x28bc0c844bf876a 0x20ac2648c130132 0xed42eb80391d8a) (w 0x156c7178b2e8133 0x182451f84bf0b22 0x65c55f84610132 0xe442eb8b531936)) (q (w 0x202408f8071057a 0x1fbc22481690072 0x1e5c1d8824082d3 0x38c25c8898832f) (w 0xac75e841f01ce 0x267c0388169023e 0xe4644387ea857b 0x11da1d8c13d122d)))) (q (q (q (w 0x14bc07388e50946 0xac01c8ce30ba2 0x1c408f8169083e 0x399215ec99f057a) (w 0x21a2224c0390946 0x2822230c2bd00e2 0x2ed225fcc591a3a 0x304c0c98dcd19da)) (q (w 0x1c401c800b10a6 0x14cc2a8450d823e 0xdc42ed81350a1a 0xba415e8027023e) (w 0x5a420f846100e2 0x1da09ac99f0072 0x28bc41c450d800a 0x26c05182ab0016))) (q (q (w 0xed43908b531102 0xaf40b481350bae 0x4d62e68cb08147 0x5a415e80a3097d) (w 0x9843cf44bf80e2 0x9c20f8bee84c3 0x14e41b284488a73 0x1b3c71d87b88af7)) (q (w 0x8c44d38733117a 0x29440f85f302ca 0x4c0438cf916e2 0x59411889e2814b) (w 0x13d42d780c90be6 0x130c2658c1318be 0x11241ca8013014a 0x92c23f83a707ca))))))) (q (q (q (q (q (q (w 0x226423a8c5719a6 0x9c08f82e90af6 0x26429c82ef0072 0x282425f8461083e) (w 0x1c40b482bd18b2 0x2844f240998146 0x2966598b648147 0x2c3a04cc0990fdd)) (q (w 0x1fb40fc842f0a42 0x26208fc7d50f2e 0xcc41b941658cd6 0x8c66998bc282d3) (w 0x2afc40983631729 0x1c40b289a0857b 0xe604c8039001a 0x38f2038c3850aad))) (q (q (w 0x177432f40998b9e 0xba62e7865e82cb 0x17c21d3c3070cc5 0x3b2224c5a50e6a) (w 0x19ca230c6570cb2 0x12fe13782cd099e 0x13d6527890d1b05 0x14e64a285e11051)) (q (w 0x2e7c02e81b5003d 0x25722bdc205046a 0x10243f445df8c22 0x106c20e800a8c6f) (w 0x19662ad88028caf 0xfec1ca465b8ff2 0x101c3e9439586ce 0xe428d43fb8812)))) (q (q (q (w 0x183419d45158a2a 0xf5c2f9451b8c16 0xe5620083950b92 0x14521afc35f1001) (w 0x78441d465d81d2 0x37aa0f0c31b063a 0x30ca339c6070c06 0xb3447c46c3882a)) (q (w 0x14b629687008da7 0x1fc2371c48f0f6d 0x1ac4944705981e 0x2e1c1ac471f8856) (w 0x182420b841d0bce 0x11e21acc4530736 0xd400386e906ea 0x105c309845319ae))) (q (q (w 0x1c8633688b686eb 0x9c07488fd194d 0x105c57b86e88e4b 0x8440c1472d892e) (w 0x1e5c17b88d08307 0x1e3432747358f02 0x1c946294761933a 0x1dc636387348e4b)) (q (w 0x1b1c5278aa71781 0x1b5e36b889b0db6 0x1fc43c2cc191645 0x1e9652787550d7a) (w 0x1fc23d3cc410435 0x11c3c087a7059a 0x125c309862904b6 0x2fe43f947a78e42))))) (q (q (q (q (w 0x1e9e3d386b91136 0x17c195801b069d 0x329c374803519ae 0x105c30987a709ee) (w 0x3a423a405f892e 0x1c195826d00ee 0x114422983d5069e 0x125c20b861300be)) (q (w 0x114426584f480bf 0x105c30987a5008e 0x1dc43a34077892e 0x1cd4458878484db) (w 0x360c26589c3008e 0x13dc374806504da 0x302c158407780ee 0xb344ba426d9616))) (q (q (w 0x5345ce8c0c8ee3 0x155c0a2860b0a66 0xd342f385930aa2 0x2ffc1cc83970fda) (w 0x34923c2c7f10e5e 0x16c7368145024e 0x1fb400585f30b26 0x182c29785330a96)) (q (w 0x55412247a58fe2 0x148438a86c70a86 0x193c3f687550b26 0x2a0aac5b10b7e) (w 0x2b94735887d040e 0x91436387551212 0x1fcc17b8553025a 0x1e9e3cb87d500d6)))) (q (q (q (w 0x16bc02d8e410289 0x14cc3d2800b0b22 0x18541a687a70a5e 0x1ac19e815506fe) (w 0x1fc43f982f70faa 0x78219ec7970ed6 0x1ea446382c109ae 0x23644fa8a7d1372)) (q (w 0x1d1c3aa84d91212 0xbfc3e389570db6 0x1f5403587f305ee 0xd3c19e87848f4b) (w 0x16c228845307aa 0x1e9c30485330016 0x27545cb825b0f4a 0x227c3b588b90f2e))) (q (q (w 0x18944da87f10c52 0x7f441b433d8c2a 0x256405c83c30646 0x1d5c09788511bfe) (w 0x148436388bd121e 0x1fb43aa87530b26 0x16c42df81550c9e 0x227c3b5825b067a)) (q (w 0x1ac4ea87f305ee 0x22e43cb86290faa 0xcf630a89b50fe2 0x256419080b91525) (w 0x7f419e81551296 0x1a14097885109b2 0x1d4c3ad86c7117a 0x16fc32787ed0eaa)))))) (q (q (q (q (q (w 0x227c3b5825b0b62 0x1ac4ea87f305ee 0x22e43cb86290faa 0x4be30a89b50fe2) (w 0x122402385ff12b5 0x1edc229800f1c4e 0xcac1b18333025a 0x25e43d2855306a6)) (q (w 0x1dac12d833d0a62 0xbdc4da87f1113e 0x1f5403589d50fe6 0x185445c87970c52) (w 0xa40f6400f825e 0x5560e5892a825f 0x28120fecb8514f5 0x17240d8432187f6))) (q (q (w 0xcf617b87948667 0x1e163c88aef0489 0x1f4a1a0c3410f7d 0x29544034795926a) (w 0x29ec69782448f4f 0x2b045c2878c8f5f 0xc841fd87c28f1b 0xf9c01483328643)) (q (w 0xabc3c6433386e6 0x38c59e43fb85de 0x1e7a3dcc2b5055e 0x148472d47d39752) (w 0x1f662c886308faf 0xc823edcaed12b1 0x1e923facac30072 0x1ea408f875f0b7e)))) (q (q (q (w 0x35cc3b587970fe2 0x1e5c36487a8823f 0x39e453e87a58faa 0x47e6b982ff023e) (w 0x25cc37c875516b1 0x1fcc3cb87e105ee 0x26e41908a7d0faa 0x1e4a08fc2ff023e)) (q (w 0x141c2c4480b9212 0x14bc2df8b290aa6 0x18bc4a585910fda 0x1b8c2184507918e) (w 0x2392406c7c71042 0x193c2d8880d19de 0x1d1c3a086ef1136 0x1c143f084090a0e))) (q (q (w 0x1e5c17b87f10f8e 0xc0451386a09057 0x27843a383e30d8e 0x7e41328507183a) (w 0x15a43db483b8f2e 0x4b403288850ad3 0x99436380f3032e 0x3ce3cb87a903f2)) (q (w 0x293c46c80d703c1 0x1b6c3aa829909b2 0x20ec26b80f30da2 0x26e43d481f90582) (w 0x99417b882b094a 0x1dac3cb87c70fe2 0x3ce08f84590fe6 0x14bc28b8e6b0015))))) (q (q (q (q (w 0x24c43b541978c2a 0x3cc4da84d988b2 0x20f4382411f823e 0x132c30a80390cd6) (w 0x20ee3368c989057 0x132c30a882b01e6 0x20ee30a883a9057 0x20bc5d681cb03d9)) (q (w 0x1fc241ecc03079e 0x1e5c3f687d508ba 0xccc3978555025a 0x1154304841b15ca) (w 0x125c23f84cb1076 0x189c12d882b0936 0x39b441743338c2a 0x24ca22ec83d003a))) (q (q (w 0x2eac004883d8656 0x884199845d16f2 0x126c30a86270456 0x2a110c2b91056) (w 0x81c22a89330656 0xcce11b808d0c1a 0x1fcc3f882f71a75 0x10e4307445d8f2e)) (q (w 0x188c3958333044e 0x132c41586150442 0x884311872b1976 0x2455042279056) (w 0x6cc394850b17ae 0x188c113822f044a 0x126c24b86150442 0x27b449942219056)))) (q (q (q (w 0x2f5c07f81ad036a 0x16c00540ff9542 0x741a78455044b 0x3fc3048533024e) (w 0x8a430740ff8996 0x106c499832b08aa 0x185407f80090a62 0x20ac24b849b0996)) (q (w 0x89e50c8aea81ff 0x10e443e852b1971 0x8a64c586150472 0xa5c3f6817510fd) (w 0x18b42c983310d9e 0x1ea4499800b0d8a 0x8141038aeb028a 0xbdc114860b03de))) (q (q (w 0x1fc43cb87f30faa 0x125c11080ff1316 0x3fe265882b1076 0x270c02d8b8b0ad1) (w 0x20f2110c76b001e 0x3fc11042298a62 0x3a1a07fc4cb1056 0x240c110c97309ee)) (q (w 0x8be01c87e1081e 0x6c418583e90a29 0x1ea46ce88c110e6 0x88437e86cb085e) (w 0x1e5c3f087d5081e 0x27542e388b708fe 0x20ac07f80390cd6 0x32ec2a940ff8c2a))))))))) (q (q (q (q (q (q (q (q (w 0x1f842d884f710a6 0x193c48487a9025a 0x1d54217824516b2 0xbdc37e86f90d96) (w 0x2a110c06b04ca 0x8cc5728ddb0a56 0x7bc199c8531372 0x10bc57582270f52)) (q (w 0x1fcc5af87e10c2a 0x814199482b80d6 0x5d455943338c2a 0x164c0fc82970fda) (w 0x5143d485910c5a 0x193c48485b10666 0x1b1436386cf0eaa 0xbdc3f884cb1056))) (q (q (w 0x1ac3f98b5f0fc2 0x89a0a2c7970faa 0x51427b89091302 0x1e5c3f987d50442) (w 0x177c44f847f0996 0x51607f8347050a 0x109c005813d1541 0x1fc2113c609084a)) (q (w 0x20ee07f82850bbe 0x35dc469820919a9 0x132c27b84c30c2a 0x20f638289b9083e) (w 0x1d0444d8a4d0fe5 0x1cbc1b781969093 0x20ec41e88491c76 0x107c4dc8c2d0f52)))) (q (q (q (w 0x12643828797002a 0x227c2ef8145092e 0x3fe07f8285068e 0x131c23683ef0cb9) (w 0x263a0a2ccab0986 0x23240a48e6f000e 0x185452589e70a52 0x130a0cbc2030502)) (q (w 0x18544dc8d7716fe 0xa0410185df0e0a 0x95a41dc4cb01fe 0x65c2368509157a) (w 0x35dc5bf81451076 0x3a9c10188b90996 0x177c38289b90c2a 0x11920cbc0ff0502))) (q (q (w 0x11b63ee8c75111e 0x11b43f68e391521 0x29f415c835308db 0x330c64e82b50aae) (w 0x19401d83170326 0xbbc073852f1976 0x32ac0ec8d49185a 0x132c6608deb0286)) (q (w 0x1854753847f0406 0x5445c84970bbe 0x3fc140819711de 0x1dac13c89ee8077) (w 0x16c41a989788fbb 0x226c481864d08ca 0x1ca402387dd0d46 0x23240a4800b00ca))))) (q (q (q (q (w 0x80c14086150a52 0x21f2232c8b908fe 0x2fec0a4800b0836 0x29f43ea87f308ca) (w 0x23bc30a8ea70406 0x1cac65d88b9092e 0x3fc14081970076 0x15440a48e8488cb)) (q (w 0x106443e45298aa6 0xec3958cbb08ca 0x3fc1408203032e 0x3fe103852a8077) (w 0x65e3cb842f0f51 0x23bc217c5690ed5 0x12e453e846c88cb 0x155c15c835316e6))) (q (q (w 0x16ec2f48317056a 0x5c40328b6901ce 0xbbc304852f0a62 0x50c65581d915fa) (w 0x3a9c1018cc11bd6 0x125c313847f0bbe 0x23bc00a86150c52 0x2bb4463431788ca)) (q (w 0x31bc11083331056 0x1fcc3cb84f714fa 0x255a110c7f10faa 0x164c3aa87ed0b7e) (w 0x9941108c351212 0x1fc43ea82f700d6 0x352418b87970fe6 0x23bc24b801508ca)))) (q (q (q (w 0x11fc2ef8ea70076 0x2422110c6150c52 0x1fcc3e38d731bae 0x2fec724431788b2) (w 0x2fd2199c5330292 0x14bc2df8b891d16 0x252c2c887ed1652 0x1ca2232c03b0c5e)) (q (w 0x2ab40238065114a 0x1d1c37786f90082 0x30743d4833308ca 0x1e5c3f987c70406) (w 0xec24e83170fe2 0x1854314847f1d4e 0xc5e22c85df0442 0x1cbc29784691d05))) (q (q (w 0x252c478880c8667 0xccc3f087ed0812 0x884314803b1372 0x24bc6dd83338c2a) (w 0xec3f887f30faa 0x177c30a86291d4e 0xc5e11087c7062e 0x12643f883330f8d)) (q (w 0x3a9c31489b914fa 0xc5c11086150bbe 0x1264204880c8667 0x11963e38a7d0fc2) (w 0x236414b81c31d01 0x20342fd85ff133a 0x1bbc17987c70932 0x142c00285288387)))))) (q (q (q (q (q (w 0x317c0a284c50e52 0x2dfc6bb82350366 0x16c40cb82031a2e 0x1f540208047133a) (w 0x1b3423284a50386 0xb0437786c71136 0x231c3d487470e82 0x185423f87f30fe2)) (q (w 0x88418b833309ee 0x18543148ea70bbe 0xa1421741458076 0x13dc34341c3828a) (w 0x3c283899b0e82 0x70c24d803b0f2e 0xa04315864901e6 0x13ca007c145050a))) (q (q (w 0x740f640f38032 0x8bc49841c38806 0x141c4ea874108fe 0x3c3f987970ed6) (w 0xa14140803b0c2a 0x322c228400f828a 0x1ecc24286c88077 0x8863d087df0fa2)) (q (w 0x47e0a28281023d 0x3982117c2750c99 0xf4a13ac47301d2 0x5560aa81cb0b96) (w 0x70e6e081c30361 0xc5e1a080cf0fcd 0xcce22983d51385 0x26ca1a0c2850289)))) (q (q (q (w 0x23121e9cb5f09f2 0x169c323446583e6 0x1adc07881bc88d3 0x6f613880b281e3) (w 0x45608a84130e01 0x11b626b85990c5d 0x23ba170c2e11455 0x32445d244c58502)) (q (w 0x29da283c20505b6 0x7c11880c90202 0x8145b581ab13d6 0x28ac308864507b2) (w 0x32453b41ab85b6 0xdc63442318032 0x8c44bd801f1612 0x19141ec8205000a))) (q (q (w 0x14a616d8a2b0c22 0x6ac01c84e1039d 0xb6c30886450a52 0x11441eb84f08357) (w 0xa0411a4529889a 0x16ee01483188a57 0x11320d5c66d0355 0x10ec64a43d787ae)) (q (w 0xfdc331443b93d6 0x1da22efcd1d0cc2 0x361c6d546878e4e 0x1ae410b82bb0432) (w 0x1882351c7f50d2a 0x2e8c3b046b78916 0x1b363d087d30f1a 0x1ca632681c70ca1))))) (q (q (q (q (w 0xc34187891b0055 0x1cae06584f2861f 0x241c5ac476187aa 0x223c5af476989f2) (w 0x102458d47d396b2 0x20360038cd68fbb 0x20cc526845b1169 0x171c472445b9136)) (q (w 0xda45a1802a9057 0x297a41dc50f0a22 0x1af4583483d8a5e 0x85c52788498eaa) (w 0x21463248a7d13a2 0x1a5242cc52f15f1 0x1ddc3bc8c1908b6 0x113c302845688b7))) (q (q (w 0x188403f831c889f 0x1af434086850436 0x216203fc7550eb6 0x273c0b644578286) (w 0x1f062b287c08eb7 0x7f204ac095098d 0xf1c41e41fd8e86 0x16fc00d85a30be6)) (q (w 0x1cc42ff8b328e87 0x9ac03586b708c6 0x201447289890fbe 0x216409684570f42) (w 0x16fc297855106a6 0x1cba135c8050f82 0x15dc2a846b7989e 0x1da620787688f83)))) (q (q (q (w 0x1f02222c44508f9 0x1f0629783cd189e 0x12343e6848f0f79 0x1f364048369091f) (w 0x49a41ec9831cc1 0x56c0464127836a 0x2ffc2ab801302c2 0x1c01a8cc3107a)) (q (w 0x123c23a847901d2 0xd623f87cd1012 0x20f2046c4910fdd 0x11d407480351976) (w 0x20243e6847f08f2 0x155409e8012806b 0x1084005860917fe 0x1f3424780350846))) (q (q (w 0x11d201ac47f1012 0xe4a0adc47904ea 0x123e1b181b58692 0x1bb2248c18f1c55) (w 0x23c45a24425884a 0x1dd409887b28ddb 0x1f3652787fb0f42 0x20265de88530015)) (q (w 0x2a1a8c1f106a1 0x138c006405980b2 0x13b43088ba690a7 0x22cc37148619372) (w 0x21c6410843090db 0x1fac43ec5e50aa5 0xae4099816d0c86 0xd4451c80670226))))))) (q (q (q (q (q (q (w 0x2e0c28e812d002a 0x20cc34a86c111a2 0x7c443886eb0de6 0x21843cb82f704ba) (w 0x102427e84fb0f02 0x22cc0d584cb0fc2 0x13b43088a7d10da 0x21f40b640679372)) (q (w 0x19e03387f28267 0x198c0ed830b1cbd 0x26e427680670cbe 0x2d22033c7c709ee) (w 0x1e043ea8b0d108e 0x3f4513832683b7 0x1cd45938301095e 0x20cc36f86950caa))) (q (q (w 0xbdc43886eb1136 0x1e5c3f9840903e2 0x22cc62687e10f02 0x11fc313825b11ba) (w 0x3f63e386110c4a 0x9763e381db0f2d 0x19c62680fd0642 0x26e427681ab0996)) (q (w 0xabc071831880cf 0x19b403340fd856a 0x2cfa033c9b909da 0xb345e343018606) (w 0x2774075802a864f 0x2a1a8c65f0cc2 0xee2211c4230842 0x13b62c4858f079a)))) (q (q (q (w 0x1bae3048421083e 0x1632379c5d31481 0x211e304858907e2 0x117618a8a7d08b9) (w 0x1f4428f81f10fb9 0x1e2c3fd87a10fd2 0x27dc40247dd97b2 0x18c43a0889b0c9e)) (q (w 0xae417788618cb6 0x21c616c831290db 0xbbc22e87050fb9 0x226c32a872288bb) (w 0x1f763a387410d8e 0x21b43f8887108b9 0x2334430445d8572 0x33ec22e830505ce))) (q (q (w 0x164417782b9082a 0x2a32173c5e10b62 0x13243e787e70812 0x1dcc5d386050c26) (w 0x23343c4855f03e6 0x1ec428f88070cb2 0x174607445d8ff2 0x243c26580cd19f6)) (q (w 0x38c2d8859105de 0x30bc32740cd81be 0x16c42c882ef0f63 0x102426789ba8f9f) (w 0x184c26487d10fd2 0x20123f3cba70c0a 0x1dd43f387e98ab6 0x147c3c5855f03e6))))) (q (q (q (q (w 0x23343f447e78582 0x3ac22e87cf0fce 0x16442d885e101c6 0x20923f3c30505de) (w 0x1de43f4c753117a 0xbbc3d980cd0c9e 0x33618285b10b22 0x3343e787e70ff5)) (q (w 0x38c075830508ba 0x33617785b10bc2 0x81432787e90f05 0x16441778313056a) (w 0x29ea22ec0e30b62 0x146a3c1c1f9161e 0x5b400a8389071e 0x18941c7c2870713))) (q (q (w 0x15823e7c6070512 0x305c00587cf0c4e 0x54430382050426 0x11741898491056a) (w 0x38c2f285e10af2 0x170c01582e7019a 0x168451785770b8a 0x299222ec5c10b7e)) (q (w 0x189c60b880502d6 0xad40a88607040a 0x18922b0c3130922 0x1dd414483898712) (w 0x84c60b800b0abe 0xad40a88607040a 0x3342b087fb0922 0x38c517857705ce)))) (q (q (q (w 0x17942e085c30056 0x17142bc85bf0bc2 0x33422e83130b42 0x17142e1802b05ce) (w 0x16fc2d08a2f0aee 0x81415a42898b82 0x19622b0c31308bb 0x157c00587730712)) (q (w 0x54460b86070426 0x15841898491056a 0xb9c06682890ff2 0x15dc2e0802b01c6) (w 0x170c2df85e10bca 0x28bc2d085c50af2 0x84e01385ba819b 0x37606f80dd04b1))) (q (q (w 0x37e00485331541 0x3124628810d1731 0xa261fb8514821b 0x190a02bc0570015) (w 0x1452173cbbb09de 0x29c4211438981d6 0x56e1fb815a89df 0xfde24c83691046)) (q (w 0x1df43bb84f90d91 0x15863c5877f0ef2 0x300c0338a4905c9 0x32c00e84e907a2) (w 0x2b5403645bb8cda 0x1cbc66185cb1976 0xe1417380390382 0xfac417849b00c6)))))) (q (q (q (q (q (w 0x2c540d785f90be2 0x182431285bb003e 0x184432086430196 0x1ebc3cb40638cda) (w 0x19543aa85c38d8e 0x1b43c684f70fe6 0xe43088adf084e 0x42410a406d825a)) (q (w 0x259c1434109848e 0x4243078d0b142e 0x1cbc2e5855500da 0xe1417380390382) (w 0x16c441784990936 0x6bc2fc85f107d6 0x96c00f8b1505be 0x32c31386250b76))) (q (q (w 0x19b430886410c86 0xa1411a406380c6 0x42617e8d1a80db 0x34cc118810517d1) (w 0x1d5436587cc842b 0x8540f7869d0c02 0x1f42118ca7d0642 0x126449342478c6e)) (q (w 0x8c608f89c50462 0x7bc30086cb0721 0x8a475a42e7938a 0x81c104800b05ce) (w 0x8541de860b0c1a 0x23742ef87f5093a 0x6ac52482310c92 0x105441885ab0502)))) (q (q (q (w 0x16b44f588450b42 0x1844312862700c6 0x224455842098cda 0x18443368e7a842b) (w 0x43c2a942298412 0xad455482491986 0x8c610582b1060a 0x30a2038c0710bed)) (q (w 0xd7c3ef4215842a 0x2ec42aa4215842a 0x178c10a8353172a 0xbbc12480710b62) (w 0x9342aa407188fe 0x330c5ca80ed1762 0x93402242158bc6 0x155c4bc86091cfe))) (q (q (w 0x11659082150aa2 0x444037c06f0015 0x153c0ca80ed057a 0x17dc4958cc30a96) (w 0x1141b183850702 0x4ac53e851300e2 0x1982022c49d0642 0x268c491802b01d6)) (q (w 0x114038c0990b8e 0x21142d584d9093a 0x189406480c513d6 0x189c11482310412) (w 0x20c405f86110cda 0x18c2d085ad082a 0x105411482311c2e 0x20c405f85ad0b42))))) (q (q (q (q (w 0x19b4308862700c6 0x21a2022c84d0412 0x7cc3514111947a 0x14542e788728257) (w 0x3ac32f41958056 0x1b0458342158cc2 0x171c4e282298c02 0x4443fa8195042a)) (q (w 0xa0c60c864911ba 0x824308866d0c4e 0x16b44f5804500ce 0x882088c0630b42) (w 0xc8453e856110a2 0x14842048af28443 0x1f843f687c71042 0x44411084990463))) (q (q (w 0x11403382831832 0x189c312847f0412 0x1684265866d0c22 0x18c2d689eb108a) (w 0xa0c60c8230808b 0x72a088c4cb00ce 0x7344268c4b1976 0x7b41438029004a)) (q (w 0x189c02280630b5a 0x44433686110412 0x16b44f588450b42 0x82431388b300c6) (w 0x19b4308862508fe 0x7245bd8e028223 0x20c408f81ed039a 0x18c2d689eb008a)))) (q (q (q (w 0x11fc11041cb909a 0x19c5d386250412 0x19b430881110396 0x18c2d689eb108a) (w 0x19c5d385de8223 0x8540e6851503da 0x44446e86610cbe 0x18444f580450bca)) (q (w 0x11603185ad0cda 0x2714033cc190451 0x177c0ca82150b8e 0x192446e87f50cda) (w 0xe8c1cf80888223 0x1e5407d856f02ee 0x79414c82971cb6 0x1e0c368871b0d96))) (q (q (w 0x3ee60c869d0c02 0x11545bc8bad138d 0x1ea417880fa8397 0x27140e584050f2e) (w 0x85458985b10b8e 0x23742ef81950222 0x16ac2d085910072 0x18c32289c10572)) (q (w 0x11464c8b91174e 0x19b4308862704b6 0x37c084829c81f7 0x1b8409687231cb6) (w 0x1a7c3c187550d96 0x3972084c69d0c02 0x4243d4411182fa 0x3b408889c50f2e)))))))) (q (q (q (q (q (w 0x106c20e800b00f6 0x72c53e85130c12 0x27042d58e230e42 0x326460c80c3017a) (w 0x189423f862704b6 0x3ec3c683130b42 0x1143228b91174e 0x18c41886110cda)) (q (w 0x148457887ca8213 0x11ac2aa41118cee 0x8fc032812d01da 0x44435c88330482) (w 0x271448e8b8d0056 0x12743cb80670a3a 0x30c05e82b90212 0x189c12d8c991832))) (q (q (w 0x1e3418985a10c4a 0x19145c88ba701f6 0x20c4308866d008a 0x1f5c34a406780c6) (w 0x2c1a061cc191066 0x126c3cb80c30d72 0x326460c80670932 0x1684313825b0c4a)) (q (w 0x2e445d380fb0f1a 0x18c308866d008a 0xeec29889c680cf 0x70426384c307de) (w 0x42656a8cba8187 0x2122088c651048d 0x101406181111832 0x19c2d085ab017a)))) (q (q (q (w 0x19145d380fb0f1a 0x2e4464c80631062 0x446308866d008a 0x44411884a70fc1) (w 0x16ac06182211166 0x11fc64c8c19017a 0x2e9c07d85a10c4a 0x19b402286451722)) (q (w 0x101403188310c22 0x2a740e540c380ce 0x16ac03384050186 0x19144e08c991722) (w 0x19b45d38063008a 0x126c21740678c22 0x19b4308862500ce 0x19b430889928187))) (q (q (w 0x189403384d90186 0x4aa07dc6110cda 0x1e2c40087b30a42 0x4ae2af87ea8223) (w 0x2640f680711099 0x2e442d685a10222 0xa1c24c80c304b6 0x189c031862501f6)) (q (w 0x184433680451932 0x1924701406380ce 0x2e4464c806700c6 0x1163368611008a) (w 0x222a031c1f30d3d 0x3a45064067827a 0xd84141847508f2 0x2400389850932))))) (q (q (q (q (w 0xdc44b440718842 0x176401540c393a6 0x143c43340fb8bae 0x9bc13c875c8223) (w 0x18343048dea82fb 0x303c37689488383 0x239c0b28cfe8397 0xa1440741658cc6)) (q (w 0x8261a0800c83cb 0x109c00380271c85 0x101c70b869c8443 0x1fb429087c70faa) (w 0x73c3f88e3b0e8e 0x8a602282090072 0x2bf449f81ad0251 0x261475280150463))) (q (q (w 0x38ea11fc2830ce6 0x16c43f987f11152 0x4a40ab85330aa6 0x107c11f878d008a) (w 0x73c00682090452 0x1e020abc1eb0072 0x1d1c36387971702 0x90609687f11c76)) (q (w 0x3064022815702de 0x8a420f823f0f1a 0xe40e7800d0412 0x3064022824082af) (w 0x8a420f823f0f1a 0xe40e7800d0412 0x1fc47468e3a8483 0x5c40b6825b0226)))) (w 0x8a420f823f008a 0xe40e78209001a 0x123c0150482 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220456510832658),(6,136904634491092),(7,136904701288573),(11,224855228514332),(17,222656339492894),(26,1117019715409453145),(28,2089179),(29,9003002018649833898070),(30,134155586429075),(31,29621892683356498305671218),(32,12544749856997159665684),(34,2072825),(36,1387141674337476627),(39,11363757330148387749917),(43,873797844385112213),(44,959373384130732181),(47,76775976992468691246825652),(48,14228349077),(49,1927594522087743541),(51,8523413693780588830883),(52,84628054252212832960765960),(54,75264635128894884081377428),(55,873798943896756375),(56,9187577545227425570985),(59,41875732719594758318022031991282573368),(63,115759111619422747193942066),(65,1058466321506148515),(66,11437233557519181594646),(68,27505866598602031528951835),(70,16644735065),(74,8117553796212875059357),(76,140754602614959),(81,579423041849166354041236054175),(82,77077839584549566758142111),(85,92367500042293),(88,841895944026646574139248672797),(89,15495837047792337354805),(90,12544330956260780974100),(91,9335043411426850447556),(93,136354878259320),(97,77077802691061419875950755),(102,131407546245311),(103,12544200351321898524740),(104,210015244001311),(108,945889557857503962288917987359),(110,824256599485063327),(111,1040449175089889443),(120,117277610689072970980458525),(121,1135028616763637933),(125,140203773485214),(126,76773726363573865208463530),(127,1099005316765753507),(129,806241101665296520),(132,1040456323458916500),(134,8080547705979137286298),(136,140754602877135),(138,126045163851022411665653797),(139,973113960970621588436232142866),(141,1387139475112828948),(142,22971509232241996432949276),(143,9372067512759489044648),(147,130303403532450),(149,1884201),(151,113811333152936),(152,1396172513293557801),(153,71637378225835268073881736),(154,1148539964663226551),(156,623996741834678803559212351544),(159,73752592523266994365243539),(162,136904701313205),(163,8781708652005261951134),(170,9445773421511853015215),(171,616564869805195601279219736712),(173,591805162583427259031927537862),(178,1153061707843354811),(179,8670969634170376511647),(180,963883583579685063),(189,6369414459848786694579663816376346),(190,12080971833),(193,846779545894019226),(197,1053937981793280162),(200,71939794188730202729169068),(202,1148554808540119198),(203,170436786045015),(206,1342130966160039973),(207,75263823593768775262331042),(208,1787965339641208866),(210,8781713157803979792557),(213,139104932552885),(216,1153052360450621608),(218,7969952820925856006339),(221,15772442745),(222,15495837047796296826933),(224,1121523314969731241),(225,9445804935713725464744),(229,539805934808961269579972517908),(231,1144051209248342203),(236,828762948495548552),(237,64684172600638144497991735),(240,6490564214786541294175865899655198),(242,75264635097368036818313364),(243,207273646833789),(254,628928550693938084902699720742),(260,1121516717967057065),(263,7708093142835769588253441504272434),(265,139651869827254),(266,140754603065503),(270,11363640236558076231700),(272,1053964373293523091),(274,959373385405841557),(275,8523382168034112766121),(276,9187532511431047676073),(279,8458710629299623772347559611744277),(280,616563961819428198558916165768),(281,9187437918244471939241),(285,8670969634171584471212),(287,75264155635162100826276009),(288,9187532511430913106087),(291,75264266333642042245513385),(302,64685353588624008233582674),(304,767598993398744847784148901910),(309,9372063011360159899774),(310,76169337240741745947525269),(313,145690391314460),(314,8523413698179575169175),(324,131406606549150),(330,792376528107145132633334587418),(353,139650057699387),(354,11363613216609780801565),(356,230905831325749),(357,11363577186163293044765),(360,208915598581789),(361,208915598319661),(362,1711436583582212125),(367,139101912670395),(368,1153060608666935469),(372,140754602934447),(383,14363033689),(384,8670811988391068295322),(391,9408879919619531792553),(393,139650796044470),(394,1121514519010992287),(395,841875397084375512808145223765),(399,855785096552456355),(400,119861130461267),(403,11363757346091507818532),(404,129660910084843282132140099),(409,616567892009077700153914794132),(411,140203236384963),(414,981884782848458815),(416,136904701288617),(418,3320792278522405650501),(419,140204444131497),(424,1153061708312985787),(427,31133049908326391303356434),(428,5213183448167504042025259579375752),(437,1032509096227615490115235176498),(442,616563660768709048951132160180),(452,122609909481663),(455,36059406915258315545822476846159413412),(458,8523328119890110709896),(466,16644882600),(467,1153061707239088311),(472,1148544913740472483),(480,932356736383549611),(489,4685968440714922221590),(491,73753219744093997557760205),(496,15237582610421116452943),(499,963885232645791938),(507,75264450855133672457781449),(509,9371792766241902772287),(517,25692736060538478311809058),(521,218259165700130),(522,15906611389),(529,14430134434),(530,1058467972921188506),(532,981902380739748003),(535,1638568),(541,9335047913926831808675),(546,74961924211786391649665174),(548,1153052362262986925),(549,1035929631403188345),(551,990910679573102740),(555,129208119910569),(557,8377095735015520238895674727792692),(558,846779546430947482),(560,77682892826165798889537686),(561,36573253062157757671997462),(562,463915845555757097),(564,9335151508813493272732),(566,1711436585058869325),(567,14967005335),(576,4686036005155095937084),(579,136353804779609),(582,116561655308377),(583,8523368656685273522371),(584,1058449279075770522),(585,16644636761),(604,8634076146023964139674),(607,4612095893827939115058),(610,1121513418693992629),(614,102762052371028396944760900),(621,3431499767861028945948),(630,71939757254718455763452074),(631,8781708643209840148667),(632,112161730027669),(634,56221766037640847205056604),(643,76472601713314080195051666),(645,69823841733316148160954516),(646,100066498166935),(649,139652943790294),(650,122609909481630),(651,1099007515789009059),(653,909835989534924979),(660,604186376143618027993171329179),(661,75264635128895983794405524),(662,1878059873988919331),(668,1139542112129949884),(669,1751970081485447198),(670,70730351788228314702241939),(692,1638441),(701,604186375885309554020270407861),(714,13355938164155175510058),(723,139104127639708),(724,9335110958272690364570),(734,4095654622004349616158),(737,127247338558672858736164902),(746,8671010170415783207082),(751,1153061706232447158),(762,9445804952206936875181),(766,11363685296194319745077),(794,572025877857525813),(799,572017629775437850),(811,14295916706),(813,138555109982332),(814,122609909481623),(824,213859441066002),(826,216058464321554),(827,128654940856372),(828,218257487577106),(829,220457182003228),(830,224855362748446),(831,36573400640615597048528916),(832,3449209),(833,3514709),(834,3547457),(835,11364176226488867577909),(836,73752666337266536235303084),(837,213310356422684),(838,604185469449266829469641490586),(839,217708402933788),(840,220457316237342),(841,222656205258780),(842,227055728476210),(843,213860246470686),(844,209465488687166),(845,217708537167902),(846,231453774987314),(848,3505286745255513014302),(850,3514649),(851,14027415752),(852,3219739),(855,1004406083547381919),(856,6937153597319948578877451872649270),(859,1058472920656478411),(861,3416373),(862,3449141),(863,128651384184935),(865,9445872497955345768629),(867,3449143),(868,3468384250458863525943),(869,3547447),(870,628949709146617412315794292784),(871,3416379),(873,38388006738036870464552980),(874,1135037410910306460),(875,53340324183239657721817338744377106482),(876,13624737989),(878,73753109108662251763941538),(879,3383643),(880,3514711),(881,13422501973),(882,3252551),(884,1121518367436087446),(885,8781708643209840279722),(887,3449173),(888,37782326334113491792052244),(889,8671010170416655884454),(890,128656686538949),(892,3449175),(893,3514715),(895,3416411),(896,229254751731762),(898,138553096568925),(901,1040453574143271080),(903,3800299527601094262825),(905,3416421),(906,3449189),(907,3383659),(908,3416427),(910,3481963),(911,76775977001475885534470167),(912,139104932782293),(914,5050889508714959228579277161291925),(915,169328750534697),(916,210015244501039),(917,1135028616763637949),(918,75264118741675603815604374),(919,15772475590),(922,1396215952123617302),(923,124259109609619),(926,1884360),(927,38387453335714659312222246),(929,129208120090800),(930,9002984002601856041117),(935,1071986469458731210),(936,623995532318581461697775108292),(939,38387453542908282603651134),(940,3137883),(941,6641620594089442721928),(943,12215189561),(944,1135028616763580605),(945,13423149177),(947,69290958643848673845179311053771284562),(948,4685882870672667492414),(950,11364230279586041364582),(951,140204444147887),(952,4612172437977026674708),(962,767587509710524341666984689702),(966,139650460467263),(978,7896044233140246085714),(979,1144052859521712237),(984,4686036005156035215419),(986,116561655308372),(988,76775607935975732257636522),(992,1067482319807004875),(1001,4685882870672667426838),(1004,208923115102268),(1005,170982447603772),(1006,943387084621031516069025267774),(1018,117661972283475),(1023,1039945803960003394480294527029),(1028,8670969634721742938274),(1029,14094276342698436444246),(1030,73752444949314404689141940),(1032,1693489813696184376),(1033,8523301092793580413097),(1034,8523413693780588945577),(1035,69823362217059869948977298),(1036,1071986469458452675),(1037,3121461),(1038,215509513912350),(1039,138554371817629),(1040,14228717637),(1041,9187519002281500098761),(1042,208915598770229),(1043,1720444884026351671),(1044,1139540462862508220),(1045,1148544913740849353),(1046,1148557009912447166),(1047,1153051260670771376),(1048,16980484252),(1049,3383607),(1050,3136257270044453732370),(1051,2804202360970796040210),(1052,1062978719374139562),(1053,77077802691065819533222057),(1054,1040455773703422110),(1055,1148557009576886460),(1056,8781708649255677542556),(1057,1139541013624758459),(1059,1062978718837366954),(1061,1099007517198532786),(1062,1884328),(1063,1139541563380875466),(1065,1121522765885300893),(1066,544759813722670512407171031194),(1067,8154316667325106069658),(1068,15772475558),(1069,140204713033950),(1070,14362288217),(1071,1148548761293119647),(1073,12080291861),(1074,40545916528978670063829794310695854130),(1075,140754602934479),(1076,140204712902863),(1077,140204712902846),(1079,140201558532283),(1081,140204444598494),(1082,1040455772562514078),(1083,563010433741979690),(1084,127007418769566),(1085,8117427683325660840084),(1087,129208120066218),(1088,1071985917487964323),(1089,4612100382032457539620),(1092,968391031363518614),(1097,1040449725718405270),(1098,73752592536779443454697672),(1099,11584834533905645584426),(1101,3383679),(1102,210564597612600),(1103,136903694655657),(1104,3416405),(1105,999917878962200774),(1106,1040432131384615062),(1109,127008760971375),(1110,986406529182982294),(1111,7728132914075768724591176608833586),(1114,11437553315291949621270),(1117,136903627808952),(1118,3416445),(1119,3121529),(1120,140754603008190),(1121,9371999958215322099796),(1124,1121500773102297238),(1125,9002857885317668872356),(1126,140754199961781),(1127,1139515171880214682),(1128,1396149973036736534),(1130,1121530461929676984),(1131,855787295844245658),(1132,210015244378174),(1133,1144036913717887150),(1135,1121514519010910377),(1136,235303609237560),(1137,113262516822174),(1138,1071983720075550921),(1140,1153061707843297487),(1141,1148521271623344282),(1143,136903493492920),(1145,169882935853116),(1146,128657827389637),(1147,1121530462130856105),(1151,71939794188723605458084010),(1152,11585118262331840045082),(1153,3383639),(1154,28413151358217949832331284),(1156,210015244501047),(1157,140204444573918),(1159,4686036005156035461182),(1160,1720444883825385527),(1161,13909259411126936551492),(1163,140203236540582),(1164,9003069580890380656821),(1166,127008761372879),(1167,206716306915383),(1168,1071983720075485385),(1170,128658296479850),(1171,15436677288),(1173,1153048512159940783),(1179,968387181864665239),(1180,77380587606835733886230722),(1184,100067571908759),(1185,139104127525077),(1186,140754468643004),(1187,999920078253891738),(1188,208915598639157),(1189,208915598762076),(1190,103366958029716727928602697),(1191,12765570287955625025562),(1192,1387175209643450404),(1194,1121499123834806441),(1196,208915598762044),(1200,8781713157805590405283),(1201,1071985919098577069),(1202,25233924184),(1203,127006882062499),(1204,1071983718196240547),(1206,1153058410180550825),(1207,9187320822454331687062),(1208,12544200349672563974212),(1209,12617996333166656897079),(1212,130857387475139),(1213,9445872510601205874844),(1214,8375794703545371508872),(1215,25233924181),(1217,127008761438415),(1218,1121530462063894712),(1219,72241988714110318246510746),(1220,16644751449),(1224,4686036005155968368732),(1225,9445854496201287303368),(1226,1711436584052023349),(1227,1148544913472184495),(1228,71335294326897291684176051),(1229,1040453574143418569),(1230,210015244632123),(1231,1884281),(1233,140204712976606),(1234,1099007515990450354),(1235,1693479915809087576),(1236,71032767728592055201939643),(1237,73752334156245677089636499),(1238,4686036004052966744086),(1239,4612100383681657872406),(1243,1099002567986733239),(1244,136903896236219),(1246,11363464597822077575204),(1249,1121517267924459668),(1250,15705358435),(1251,73752813870676832989659316),(1252,572025877857493045),(1254,9445881501855595847854),(1257,140201558532279),(1258,140204444647640),(1260,8781690623862655934622),(1261,8781587028974920605832),(1262,140754602647727),(1263,563000534647611412),(1266,70730351788228314702299290),(1268,112712626946228),(1269,139103053717676),(1270,8707827083075684679856),(1272,55012766183341496111448102),(1273,1720444882482872351),(1276,231451157504041),(1277,1040435979809480854),(1278,11585127268431583174682),(1279,8523251547150365376681),(1280,8781708649257691013290),(1281,126458065264724),(1283,7896062248094149165211),(1285,8191327264457543295155),(1287,1058450378654703779),(1288,1860115304400543838),(1289,1071983720075436227),(1290,855787295844130979),(1293,11363865418738669363250),(1294,71335294344894647226482863),(1295,70729318639943150436868250),(1296,12617996334815991488582),(1297,12618144953603694714950),(1298,3501636242490319922691048324254520553920438300),(1300,1067481766225600674),(1301,1153060608666992821),(1302,9335110951675620638893),(1303,15906726044),(1304,1004406083547447455),(1305,4612231013361833705528),(1306,8043735249083731468372),(1307,15532428756830967447588),(1310,140752455327920),(1313,138552223965364),(1316,140754199945385),(1317,139652943757487),(1319,1720477324451766366),(1321,1376377),(1323,210015244501051),(1326,71939757146614470708412578),(1327,1071985919098699932),(1328,1071985916481134748),(1329,9408879931715770310831),(1330,139649252049017),(1336,1071985916682657955),(1337,11806479191216354689072),(1338,140202699579566),(1339,75262569062031781549850772),(1340,8781713157803979694253),(1342,139652608213087),(1344,12617996334815991488534),(1345,57491017589530227767376192838092308498),(1347,1148518522038804630),(1348,12544200349672429731917),(1349,119860593516741),(1351,228706942173243),(1357,15436415097),(1359,1153060609204248796),(1360,8523413693230766112934),(1361,1121526613773295805),(1362,76775312959224383389999305),(1365,11363577187812761837597),(1366,12617996333166656921622),(1370,36573400640615595303673875),(1372,69823657405502942164009110),(1373,75263712913305982071062686),(1375,13020618931),(1378,102266125508775),(1380,1414164371814653978),(1381,73752592523266994365243547),(1382,12080865429),(1384,1071983720075288751),(1385,990912328639266975),(1387,138549740404857),(1388,15385007945872021471258),(1389,1099007515789058211),(1390,1099007515789025443),(1391,1099002568590680211),(1393,12617996333166656921670),(1394,139652272644191),(1395,11806479191216153337904),(1396,9039945049691890835657),(1397,1396185709312139314),(1402,1720444884026613839),(1405,9003002018100078551241),(1407,12215083159),(1408,1148544913002586302),(1409,229253677752355),(1410,963872037365260377),(1411,1387225245946380338),(1412,71637488735172821102379162),(1413,855786745484386458),(1414,1531274456680013877),(1416,8117553796212875288733),(1417,140204444393673),(1418,139101912670389),(1420,990912328840634522),(1422,3136257265096450080786),(1426,1058472921193439433),(1427,11437553313642615029798),(1428,1062978720179380399),(1429,115463853326510728799469615),(1430,1387139475112869933),(1432,4464553466435654320178),(1435,1693419986183954488),(1438,1144045709810909342),(1440,29621708112329671178600470),(1441,1071983718196175017),(1443,1711436583985127484),(1445,11437373172956122243110),(1446,1139513522209980564),(1447,1878054926387961875),(1448,69520023853916902279889046),(1450,1062978719441445059),(1451,1099007516393103538),(1452,1720444882751512638),(1453,940872817863730640681400000556),(1454,1153061708312830135),(1455,12618144953603694714902),(1457,1720444883825385534),(1459,855784546461073431),(1460,14362566807),(1462,102266259726501),(1465,1004422027338637506),(1467,1720444884026613847),(1468,130305551278274),(1469,995399983804268701),(1470,140203236311206),(1478,127008761045161),(1479,1153060608600146101),(1481,1121517267924459716),(1485,13020651699),(1486,112162871140533),(1488,1062978718233223331),(1490,1139515171880214698),(1491,1153058410180567209),(1494,124808261599429),(1495,990912328102273171),(1498,986391685037899923),(1500,37782916801080429493280821),(1502,1058467972988494019),(1506,208915598770235),(1509,7010605019007691284634),(1510,11437526295343385591830),(1511,855787295844245531),(1512,1099002567986421907),(1513,126457461932231),(1514,6789212563826609037448),(1515,94569275646117),(1516,4686036005154961473596),(1517,107214464581781),(1518,1139540462862295221),(1519,11476992165),(1520,1396185707164639270),(1521,1711436585125765173),(1522,70729171052474814881349786),(1525,98966986522773),(1526,1148520721666203814),(1528,1387177408398270500),(1529,11437553315291949621286),(1531,972891332455989384),(1532,210018935758942),(1533,69823804871354847736512678),(1537,1153051260938977448),(1539,616563659809352239834249511062),(1540,986405430141468826),(1541,1135011022027194517),(1543,119860995530845),(1547,130304208838818),(1548,102266796671027),(1549,229256563884091),(1550,572025878461775931),(1551,572025879401316411),(1552,5152311451789907329214400867582106),(1553,1103512766093451455),(1555,16712114228),(1557,15384998937023834923076),(1560,572025879535648827),(1564,968380583385489559),(1565,136351657132089),(1567,14094366441082954178654),(1568,12214247475),(1569,127008761307339),(1570,1148544913472209071),(1571,117660831694999),(1575,119860459299015),(1576,846779546229661850),(1577,100066162565269),(1581,9335124487216131555484),(1582,1067454278904684692),(1584,126456052383783),(1585,1067477920552427668),(1590,103915929772194),(1591,121510733455532),(1592,1139541563380678826),(1596,127007486189734),(1597,616563659809334222686961025174),(1598,16040943774),(1599,76472601789873624123146395),(1600,115457101723629448165965854),(1601,9408879925118163730598),(1602,1693489813695438904),(1603,614082641722238621718240624804),(1604,1148557007966085307),(1605,14295916630),(1606,1139532216055341243),(1607,7859263338287885222045),(1611,15704498285),(1612,1153060609204125877),(1616,140204712829109),(1617,7010605019008362463400),(1618,1121513418693992617),(1619,1121518367436087494),(1620,136901614297225),(1621,8523224525002509721750),(1622,1153061704890245278),(1624,1148548761762881719),(1626,9408915964910835785879),(1629,15504007314),(1630,208922913775669),(1631,571995401465880107155968999574),(1632,1040435979809628329),(1633,16040911006),(1635,1153051260939133103),(1636,8523418197381021769911),(1637,8781690634858913095846),(1638,1040440376715141278),(1639,8634080632029593223327),(1640,631419243434582421274960904354),(1643,73752444949314404689019026),(1645,9408663734191960432790),(1647,9408879927317589729454),(1648,1071983719337238694),(1650,8634067138824910708890),(1651,140754468380845),(1652,1144019320927740062),(1653,842270998262964375),(1657,64382236699012567529791657),(1659,68311909709049317496742046),(1662,1062978719843868847),(1664,1058470717337813140),(1665,8117553787416043864223),(1666,4612231013361833672757),(1667,138552223965370),(1669,14698569890),(1673,963883583378350277),(1674,999920078253891786),(1676,111613651992722),(1679,8634062631925674623125),(1680,67103500542408131735937186),(1682,9002929945110730014868),(1683,70729097265500169176367258),(1686,63475763668198435427893396),(1687,963872578731434007),(1689,9003006503005659103389),(1690,13020602547),(1693,4686036004055584063548),(1694,102762089264516544363667485),(1695,1720501510016426046),(1696,8707921672961711890605),(1697,8707723493685574607012),(1698,1860115304400543806),(1699,8191340772507579359426),(1700,828761848849703048),(1701,8117553791814291906722),(1702,122608030015637),(1706,4949489840399399017178788863074482),(1708,115762838568873246023598187),(1710,106663500767381),(1711,65289927305006456960729237),(1713,1711470125062791276),(1716,986394981894971547),(1720,614092010675975200960264028308),(1721,14363033683),(1724,1144013269855313977),(1725,12483289151),(1726,210019204194414),(1727,106663500800151),(1728,102266662002749),(1729,1711470125062791260),(1730,1387155418501308469),(1732,8523251547150365376687),(1734,1058450378587398298),(1735,1135007170179334207),(1736,9187577545776375963797),(1738,1040455773703495846),(1739,11584929111147557642266),(1741,71335294344902343807885467),(1742,140204444180655),(1743,14094366414690983952478),(1744,1153051261945897136),(1747,1144050657008746559),(1752,1540282755446382647),(1753,1099002567986733237),(1754,122610245099694),(1756,1099002567986700469),(1759,14020579437296499900508),(1760,1153052360316616880),(1769,67405768890801585246396594),(1772,71334740911058234872725699),(1775,986405429537317021),(1778,113262516986039),(1779,1071985917353828522),(1782,999919528095088794),(1783,986405430275440794),(1784,71637525696215513090637978),(1785,11585118262331840045098),(1786,12214296627),(1792,1139540462862434485),(1795,9298158932676165722259),(1797,1058448728917385385),(1798,563000536795357237),(1799,9371999958214516793416),(1800,1071985918628880557),(1803,12483723315),(1804,1414215499306721333),(1805,14094370921041806483550),(1807,9187406393047214530718),(1808,73753109063631204567433364),(1810,7010609527555859275949),(1812,9039904515644030443671),(1816,9335110967619613073595),(1817,986394983572717723),(1818,126456052408487),(1819,382843905034723349),(1820,210564866203708),(1821,208922914275453),(1829,71939609626716073086017705),(1830,604181842671807983931708883102),(1832,1040445327000658083),(1834,1099005316765802659),(1843,107214598815895),(1844,75264303276668684913254568),(1847,604173378862733952191225413783),(1849,999920078253842627),(1850,1035932929870848162),(1851,579423041849166354041236054178),(1859,140204444541150),(1863,9445854479156709327016),(1864,9445804935713725423774),(1865,1121513418693976233),(1868,73752592550291891805569210),(1870,208922041360491),(1874,1099005316765769891),(1875,140204444647608),(1881,73752002110347100885827732),(1882,69823804956933137469309123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441057 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d343428ae70f01 0x55c12d87f11c76 0x11400a824703be 0x8a420f823f0f1a) (w 0xe40e7800d0412 0x33842848cc282af 0x107c12081571046 0x23920abc00d0452)) (q (w 0x271c40b41cf87ee 0x89c01382211976 0x19dc22d877c8413 0x360c3b887410f16) (w 0x345422984cb008e 0x381c2c88b791832 0x310c1b6800b13da 0x10640158ce91306))) (q (q (w 0x344c40642278072 0x89c01383730453 0x154c2a8813d02ba 0x1fca113c25b0832) (w 0x347c22684cb09ea 0x13dc075810917ca 0x227c20c809f0442 0x184c31482830fe2)) (q (w 0x14cc30580450072 0x164c3b8409f9976 0x9b460c87ed0f02 0x4262298047159a) (w 0xd3c26f8baf1d31 0x27c18c81090db2 0x89c30585311976 0x227c20c80390fe2)))) (q (q (q (w 0x18a4141825b008a 0x17a113c1570c26 0x18a4141889f0072 0xa4725423f8c26) (w 0x89e0ab823f044e 0x4240ee83830eb5 0x292c0f4853d0626 0x154c3058cbb0fe2)) (q (w 0xa40a08b4319c2 0x227c20c80450072 0x184c314828304b6 0xaa084c22702ae) (w 0xffc1cc409f813e 0xd9c2ab816103bb 0x10645e884528483 0x170c3a342478016))) (q (q (w 0x28a45da8d630f1a 0x17cc2c8881f0daa 0x1143f8824706fe 0xd8c00580390c26) (w 0x1544096813d02ba 0x90404f81cf0aa6 0x227c20c82270212 0x184c314828304b6)) (q (w 0x1064346410982ae 0x1e343ee8d82844f 0x90472a8a1e8483 0x3ac07282270996) (w 0x16c444f841909ee 0x123c66182830fe2 0x11401c86290bce 0x55c08486130c4a))))) (q (q (q (q (w 0x335c1c18102844f 0x106430782210016 0x330c44f8555044e 0x123c20c83f70bd2) (w 0x42430986250bce 0x153c1cc410382ae 0x18a42f3810302c2 0x4240ab86130c4a)) (q (w 0x58605082088207 0x8842648d1919ad 0x58609e81610832 0x18bc6df89910f4d) (w 0x226c32687f28413 0x1e9c41242218e82 0x132c34642278f16 0x13dc07282210412))) (q (q (w 0x58601c841902c2 0x5842aa82291541 0x17246618103047e 0x227c20c80450fe2) (w 0x55c30986290506 0x27a081c1090b62 0x42408185cb0b92 0xbdc3c5409f82ae)) (q (w 0x37c0f581288207 0x1dda084c17102de 0x1c7a0b0c26504de 0x8260f88085164e) (w 0x18c417b85930ffd 0x1b1c45e82cd044e 0x11401c82090d8a 0x1143f881610f2e)))) (q (q (q (w 0x55c09681430f02 0xa0c1184209813e 0x4a400e882e8443 0x3762113c163182e) (w 0x154c55085eb0696 0x34bc4d687788453 0x8c60b086cd0f62 0x16c42ab83e70bdd)) (q (w 0x14c407e83fb0462 0x77c01c82290c16 0x2b3460442319486 0x8c409983cd18c6) (w 0x5b40f58c6f03d2 0x2eb409f4133802a 0xcc4569413f9976 0x154c55085551986))) (q (q (w 0x4cc09fc01f027e 0x5b40f58c6f0832 0x106409f4133802a 0x330c2ab413f98de) (w 0x13045698b730463 0x86c3c0423f8a62 0x13d43aa862d0d7a 0x115427b8047149e)) (q (w 0x306411f86d90d12 0x290c114860b01fa 0x10640998591027e 0x31bc01c87f102c2) (w 0x7a406f81eb0326 0x89c3f9801502da 0x37c11081090c46 0x184c02280390412)))))) (q (q (q (q (q (w 0x27c24d8015092e 0x26ac65d409f82ae 0xd0404f40df8c16 0x27c2d987ea813f) (w 0x4ce35f87f28213 0xd34278413f8fd6 0x31bc226845119ca 0x3ac43a42098832)) (q (w 0x2cc1668a36844f 0x86647982188167 0x25ea059c1190165 0x2ca114c64509d6) (w 0x141a059c26303e2 0x27ac270805b034e 0x244c59b405b8192 0xf8211fc483080e))) (q (q (w 0x2a120c4070906 0x1ea2123cadf15ba 0xbdc3c9424d978a 0x2694005429989f2) (w 0x25cc358429d8e6e 0xf601e807a857b 0x1dda173c6e30f8d 0x363c40341038206)) (q (w 0x1e6002807885e3 0x1ea002c005014d 0x1c053407b800e 0x1e00380a8814f) (w 0x2a016c02d0015 0x10c0054037806e 0x1ce039800a8087 0x2a04ec09d0015)))) (q (q (q (w 0x204c55f400b812e 0x2a60748e28812f 0xc0217ec5d10e9d 0x26645cd43018416) (w 0x67e211819e86bf 0x79208fc341023d 0x342c69041e5840e 0xdb62118d5e840f)) (q (w 0x51a1c1c09d143d 0x9bc19341478ba2 0xe4669a8e6e864f 0x35521e6ce17160d) (w 0x8f436b43e7957e 0xfae5558a24847b 0x183a0f0c27903c1 0x14cc6ae43f78cae))) (q (q (w 0x1acc09b43fb8a62 0x10762ad87aa880f 0x27ca210c2f90c9d 0x14ec327442785f6) (w 0xb44236868b16b6 0x116e0238d2c85a3 0xf8e1f181bf0d2d 0x11444f816100ed)) (q (w 0x1b0c5c74077892e 0x19ac5d3446d8452 0x129e039872c893b 0x1366039807510f1) (w 0x892278c41f039d 0x39c03c44f58a2e 0x143e14081448a0f 0xe22123c52f048d))))) (q (q (q (q (w 0x14c0e5453d87de 0x18140ad8ae88a97 0x56e30188e506d2 0x19422a7c2cd168d) (w 0x6f22afc4fd05f6 0x2fec129456185ee 0x35fc07080a68b27 0x16ec07080048b77)) (q (w 0x170e1ff85ee8b77 0x14b206cc50101b1 0xdc426c452d83f6 0x125c47b807689b3) (w 0xe1c2f945cb8c26 0x330c0e681d91686 0x27fc65580e70056 0x17660a18c79012e))) (q (q (w 0x178e4dc841913c9 0x155a2f3ccc313b1 0x14c42ac45eb8286 0x15664b4807304a2) (w 0x17e61f983ed0981 0x19ac0b283e906a1 0x17e46f805e82cb 0x6d2300c3d51759)) (q (w 0x33ac4fd41b586c2 0x63c7288de50056 0x26dc59486571742 0x184629786130416) (w 0x197a316c0430db9 0xaca31bc6611846 0x22bc4124655818e 0x114a32cc1f105ee)))) (q (q (q (w 0x19b66298e67069e 0x19ce5ed8beb06d9 0x19de16189b90f51 0x197c330830914e9) (w 0x14ae101852a8d1b 0x2bd234fcacd04d9 0x1a8e2af86970a76 0xaa358c0a110a9)) (q (w 0x314426184c707de 0x9ac3fd46b18d62 0x187e30f8a650ab6 0x162202bc0571a59) (w 0x340c4d446b98b7e 0xc042638b190056 0x26dc56e88091c66 0x82c5ab86130832))) (q (q (w 0x7c401f46bf8c26 0x89201fc40f04be 0x266a12fc5310a66 0x180422946c19076) (w 0x105c24b86131386 0x14c4112850a8c03 0x1e02285c60b0a66 0x1f543cb87e1007e)) (q (w 0x2b8c61586f6807f 0x9428a89968d87 0x25c4ff46cd8052 0xaba04bc30f0506) (w 0x1b8e52186d79bca 0x16242c683f10771 0x63c42084908ddb 0x1b8a38dc205053a))))))) (q (q (q (q (q (q (w 0x195c0c786ed108e 0x1b8e4db820b134a 0x19b238fc5b112f1 0x184c653847901d2) (w 0x14aa336c417092e 0x105c0e7452b808e 0x1c8e5cd860e839f 0xaa1cbc353072d)) (q (w 0xffc1368301060a 0x82c1ac839b159a 0x1cde0ed87c686b3 0xcf23a7ca350f85) (w 0xa66326864f0532 0x38cc2638e310d61 0x2afc307433d9a16 0x6cc063801e8eb7))) (q (q (w 0x2429b86ec8367 0x2541db8d2c8ddb 0x25668580cb018e 0x190632088430c89) (w 0x8a63208c8d0451 0x190629281ff0d29 0x1432236c61908d9 0x14364cd889301d2)) (q (w 0x342c10388f5098d 0x191671982b4840f 0x114a3aec0151a91 0x1ba23b8c34917b6) (w 0x31bc6e98b0b15fe 0x1dd625687008ee7 0x15044a847778a3e 0x14bc35c454197c6)))) (q (q (q (w 0x1aec1638d848d73 0x1b1c14781968ef3 0x1cf23beca570eaa 0x29f43ea877d194a) (w 0x5d464b86b90c92 0x164436782f31be6 0xa3c2e588bd104a 0x1a1c3bb876c8b97)) (q (w 0x1aec0f98217051e 0x325c35c89010b96 0x1b3c1798df302ea 0x22f44a488250b22) (w 0x1a1e24d873c8b97 0x18a4228825b1435 0x1aec16386870c26 0x16446f981750d72))) (q (q (w 0x7cc20c89490996 0x22f44128c970b96 0x1f122e5c2f30d9e 0x1f24006851f0eea) (w 0x325c3bc86b90b96 0x16446f9890102ea 0x7cc41282f31292 0x26522e5c6cf117a)) (q (w 0x260c11346878e0a 0x172e2e587f2844f 0x18ac343476d8072 0x652343c76d117a) (w 0x162c6f383ef1726 0xbbc0758df302ea 0x2c4c48585c10cc2 0xb1c31984cb0cd6))))) (q (q (q (q (w 0x325c36786870b22 0x6562e588bd17c6 0x9c44a885fd0229 0x1a3c35d82c703e6) (w 0xb4c1e287ef09aa 0x22f41638be30c66 0x15043f24115832a 0x65435d88bd022a)) (q (w 0x6746f945418072 0xb1c13789bc833b 0x35fc23e45cb8d76 0x10b408a84da8bfb) (w 0x1c040d186bb0436 0x18cc5f183c50a7e 0x7cc2e588bd058e 0x8406a819c822b))) (q (q (w 0x25640bd80330122 0x19ec35686cf03e6 0x18cc1e286930d6a 0x22f45f181a3058e) (w 0x14fc38084ad0b96 0x37cc48080f9015e 0x172c36781f305e6 0x22f45f182c70c66)) (q (w 0x18cc13b82c48043 0x201435d88bd058e 0xce2a08021032a 0x85c0198d790229) (w 0x15040ca8021100a 0xce1db8b9a8043 0x2c92048c61f1009 0x7240f640d58a5e)))) (q (q (q (w 0x3e62c485f10892 0x7a08ac3490899 0xbdc3e9417b8016 0x461398010833b) (w 0xfda0d1c4d71511 0x18dc75341c98c26 0x209c3cb41f38cd6 0x9c36b80fc8437)) (q (w 0xeb400f4273804a 0x63c0c3809d0126 0x2fec1fd823484ef 0x50c660827f114a) (w 0x73446042c58406 0x7ec0d041cd9256 0x26604c8a748343 0x198432f8cfd14e9))) (q (q (w 0xf162078462858f 0x30e21fbc5bb08f1 0x36ca216c5310a66 0xfbc276446389de) (w 0x141c12944ad8b1e 0xf2c37644ef84ae 0x15943df45079742 0x1bdc19f822e8a7f)) (q (w 0x151c4828ae30d86 0x8be27c84cf16ee 0x91603582690489 0x1f52001c0030d59) (w 0x6743f04269832e 0x1064358454180d6 0x166c2cc868a8a8f 0x61c719845c8b33)))))) (q (q (q (q (q (w 0x302a041c083173a 0x115435783ab05be 0x1064637819315a6 0x7a2cdc009004a) (w 0x2c2c1d78d8d012a 0x183a2e5c0a10562 0xadc1c1861f821e 0x9c05180eb0142)) (q (w 0x290a33dc4191736 0x186c01383bb0c2e 0x374c5698a310cf6 0x2e6c01380a301d6) (w 0x172c56940a38832 0x106407580e91ba6 0x1e021ddc0a31736 0x11c3f8879713be))) (q (q (w 0x132c20c8adb1a5a 0x9cc16b830501ce 0x2e6c58580a3030e 0x251c2708ded0072) (w 0x2422e5c0a10776 0x16242d887f117b2 0x10542e586030c26 0x61c17782730572)) (q (w 0x37b426584e11616 0x2e6c05183bb128e 0x27c2048c0a10072 0x109426587f1192e) (w 0x28417780eb128e 0x24409686170c36 0x2f9404a82ec8147 0x2840128b0b0562)))) (q (q (q (w 0x25418280a2812b 0x181c30d86170152 0x1fba051c0910012 0x1d1c3408989134e) (w 0xeee64b862e85db 0x155417685cb8fe2 0x132c21f80a308ea 0x3ac4a384250972)) (q (w 0x240508419012a 0x186c30386030122 0x25630b86130152 0x11542cd801917b5) (w 0x121c26581148147 0x22f431083bb08fe 0x2a63aa87530d02 0x3412176c60b1425))) (q (q (w 0x16c408182ed090e 0x30ec3268c3f0ca2 0x1fbc61d80a90fe6 0x1b4a054c7f1192e) (w 0x1e0422982f7008e 0x1a04310847f0fe6 0x132c37a83bb0e8e 0x1fc43cb89470992)) (q (w 0x10640f780a909ee 0x25404880a1004e 0x2a601c87ef1876 0xeec3a386811909) (w 0x3ac4a384cb0fe2 0x30ec3f780a917ca 0x24400480a1004a 0x82c1828be48153))))) (q (q (q (q (w 0x2405080250152 0x6dc35740a98122 0x2b4c63781871a82 0x10640b383b70a6a) (w 0x369c4d741038122 0x59e3ce88030f0e 0xeec3c482f104c1 0x1ccc39888bd1066)) (q (w 0x19423f816712ca 0x36d401c88ad1146 0x132c19c89b7004a 0x36d44a384c90972) (w 0x28401284190152 0x2a608180950122 0x10646da84b9194d 0x243c38f8d4482cf))) (q (q (w 0x1d0407a80ed05de 0x1ec3f88c970776 0x132c2718339136e 0x10644a384c90972) (w 0xe43f980950122 0x28408180a902ce 0x1bd40514261804a 0x2440138419096e)) (q (w 0x22aa051c103012a 0x27c32682ed829a 0xcec3a083791136 0x2b4c265843d0776) (w 0x106424d87f10146 0x333c27b87f3004e 0x182c01c80a902ce 0x9413080eb17ca)))) (q (q (q (w 0x24400481030142 0x193408482ec8147 0xe43f98d9f187e 0xbc626585ca85db) (w 0x22f417882070899 0x182c05182ed0ea6 0x13dc0758ccf17ca 0x9420c80a904c2)) (q (w 0x25404880090142 0x16b441440a38206 0x81c1d5859b05be 0x28c2708ad3128e) (w 0x24400480a10832 0x183a051c103012a 0x2f9407584c90672 0x25408180a3040a))) (q (q (w 0x9405080910012 0xd3405b40918832 0x28e0748940812b 0x2a63db85630fd5) (w 0x300c417812f0805 0x40e2988eb481d7 0x4be28a82e90055 0x1f543cb806b0e69)) (q (w 0x9866a18e24840f 0x8861108ca50029 0x33ca174c22508a1 0x23aa176c20304fe) (w 0x3ca178c307140e 0x10ec32b40f3803a 0x6d624a81b48877 0x72221fc6af0a31)))))))) (q (q (q (q (q (q (q (w 0x6c22cdc205031e 0x19ac43981c307d2 0x83610684ee8387 0x9d2277c7250e59) (w 0x23944cd88930b92 0xa4012851484eb 0x146e28d8b9a8b97 0x14f6330853d0b0d)) (q (w 0x3a4303c0e5180d 0x19ee183876f195a 0x125c5c9874509e5 0x882347c613082e) (w 0x70630981c11d4a 0x8865c984ef1385 0x146401283050c0d 0x2b741b2819f00e6))) (q (q (w 0x269420b80d507ce 0x67e24d86130416 0x7362e381cd0361 0x5be0b781ad02e1) (w 0xe6a0b8c36703b9 0x182422841ad8802 0x61437641dd8c06 0xd9e27489eb09c2)) (q (w 0x138416f8c7f0305 0x20f20c1c4e913d6 0xe6e4cd83690a12 0x26c58880330a8d) (w 0x185c20c84e108d2 0x191435385f48067 0x61c708835f0b16 0x8ec56d8c7d0b4a)))) (q (q (q (w 0x4ba1f3c0910832 0x198c32f830b0b9a 0x219c4e98662825f 0x65c0ca86c489df) (w 0x292414787d50f02 0x13be27b8a7d09de 0x29f4277812f0f51 0x1b1c10344ef89ee)) (q (w 0x193a2fac7550a8f 0xbdc303c5f50212 0x26e43098ba70f2e 0xe43f98a490ad6) (w 0x15ac303469389de 0x1a4c3d482f31492 0x181e27780390fe6 0x181c5d3861302ad))) (q (q (w 0x19da0abc56b09de 0x1af41e644ef8072 0x303c1d38d830e8e 0x55c27b84ef14fa) (w 0x126c2b443cd919a 0x1dac1e686130c4a 0x3a3c27743cd82ae 0x13be1e68157042e)) (q (w 0x3424d85630f6d 0x1e04312800f0fd6 0x55c3b584ef184e 0x1fac3ed813089df) (w 0xb040ab876b1d0e 0x4bc3d483cd0f2e 0x55e27b84ef14fa 0x1b141e6c5911835))))) (q (q (q (q (w 0x4b45628bf30d72 0xa3c29788590892 0x1b141e685f08893 0x1fac387813103be) (w 0xb043f982630892 0x55c3f6890b0f2e 0x1b14103426389ee 0x2924103c781032a)) (q (w 0x242c3f982630ed6 0x98e27b81570fda 0x115c5d386130019 0x242c53e88cd0586) (w 0x10641b543cd89ee 0x16fc6be800d0ea6 0x1e5c13181f90b62 0x1fcc14782f3079a))) (q (q (w 0x1fb427b890b14fa 0x126c1f3426382ae 0x1ea44dc86130c4a 0x1fb44858a7d04c6) (w 0x116a0abc4f702ae 0x1e5c46889df00ca 0xbbc3a383010d8e 0x1e0458589490056)) (q (w 0x20c71984cb076a 0x3844404835f0b16 0x2b6c00e85a5030e 0x24427b823b18fa) (w 0x35645b140838832 0x1064131c4f70b66 0x26e430980830fda 0xe43f9879705ee)))) (q (q (q (w 0x1dac17b80b286bf 0x3c04f87810fe6 0x20c3cb835f0fd6 0x2ce01c89b90c26) (w 0x13246f683e513b5 0x1d0474e435f8832 0x38cc6a28e7306d7 0x32ac12a810b05de)) (q (w 0x541af8b6912de 0x13dc1418ca51c3e 0x1fb404880390fe6 0x106430989b70416) (w 0x14c45a8435f9372 0xf361058b691c66 0x155c4a48d450e81 0x3acc17782510f02))) (q (q (w 0x110419c8b0b1a5a 0x13246f684cb0796 0x13dc1e684b9128e 0x83219cc20b0832) (w 0x26dc31483390216 0x184c041835f0832 0x26e405980390fe6 0x39540b88e76841b)) (q (w 0x82400c87710256 0x8343118281085e 0x1dac20c84f70026 0x184c04180b306be) (w 0x178a095c1571372 0x2da462384c907e2 0x5c64dc84190122 0x4ac0488cc31099)))))) (q (q (q (q (q (w 0x35141b5420d9372 0x9541f882ef0982 0x5c410682831c3e 0x2cc105812b1986) (w 0x184c20c80830fda 0x1fcc27b89b90122 0x98c3f940838072 0x27c3f540b38072)) (q (w 0x2d8a059c7ed0166 0x2ca095c7eb1c72 0x16c431f40b38832 0xedc3c0808714ba) (w 0x183c3ad8203084a 0x1ea401c87f309ee 0x1a9c2c5417195ba 0x5cc2d88b6d13b6))) (q (q (w 0x1d4c2d281eb0c9e 0x1fcc10b81950d12 0x5430987a90072 0x8941758a76841b) (w 0x8343c08d491bbe 0x5c430585351a8e 0x540ec80b315ba 0x13dc3098419194a)) (q (w 0x1fcc04187a905e6 0x2ce141862b0072 0x2cc0068457013d 0x143c05587808167) (w 0x1fcc04187a90157 0xb0409580b30072 0x1fcc04187a905e6 0x1064734412b8072)))) (q (q (q (w 0x2ac01c82c3001a 0x1ea4059812b0fda 0x2ae01c87f30106 0x106417984f7041d) (w 0x4c436288bd0d9e 0xb0c007800d0fd6 0x7e401c87f30ed6 0x20c3d480ab0f2e)) (q (w 0x325c0848c308167 0x4ae01c87f30fda 0x37b46a38d691c99 0x31bc0958517177a) (w 0x13dc1428e930eba 0x106430980830f52 0x1fcc10380b3001a 0xe405580830f52))) (q (q (w 0x216408487ec8257 0x1d4c5f0821b025a 0x3c3c081950d8a 0x2ac3cb80b30256) (w 0xe43f980830f52 0x13402a88368107 0x20c3358a7c809b 0x2f42dd408382ae)) (q (w 0x941858be48157 0x42633588c08167 0x444288846b0bcd 0x18dc312810910e6) (w 0x70a095c66b0b8e 0x4c62e38e870b96 0xaa097c67b025d 0x38cc2c58301076a))))) (q (q (q (q (w 0x20720abca2f030e 0xac20b8c55f0e52 0x5dc41b4195813a 0x15c40ff83a3073e) (w 0x5de38b86950ade 0x3d20e1c0450fe1 0x10ac08f41d98182 0x19ac0958992840f)) (q (w 0x1cf430a842b040e 0xe42a587e0840f 0x72c3f0420d8856 0x18d43d441cb8856) (w 0x8343f981cb1372 0x81c3c082e710c6 0x1a1c54741cb8856 0x1fcc08f87a90f02))) (q (q (w 0x10ac04180391372 0x47c2a58780840f 0x81c3f0842b0c92 0xfc4b6814c841b) (w 0x14cc177824903ae 0x2df42a886610a3a 0x19ac2e3863703e6 0x25c1a3825c829b)) (q (w 0x18940a68385039a 0x1fcc33585c70c6e 0x35cc04181cb041a 0x12142158207181e) (w 0x38343ea40978faa 0x10ac0068c0f184e 0x14ac020414d812e 0x1d5403586ef0f2e)))) (q (q (q (w 0x2ddc1e987810572 0x20c3ea854b0902 0xbfc2158c0f0fc2 0x53404b842b001a) (w 0x81e2a0879683af 0x1be43b3854915c5 0xa0411787550ea6 0xbfc2a58781040e)) (q (w 0x303c3f08d730106 0x5343ea842b001a 0x53604b87eb03ae 0xc8c0fd8003011d) (w 0x90c17a804b00a2 0x1044b884af0962 0x228437f86cb048a 0x1bdc37e876b18c2))) (q (q (w 0x1ac6d886c9068e 0x1f846b9879703b6 0xe3ea842b001a 0x4bc3c08e17097d) (w 0x11fc12d80030502 0x20c3ea89d50c4e 0x25c0068c0f0fc2 0x5343f9866b0856)) (q (w 0x4bc03187a88007 0x1cdc58687970d06 0x19ac3ea842b1ae6 0x185461387eb0a3e) (w 0x303c0a687f30006 0x10ac0418097001a 0x20d433880f08007 0xc9c08d833f0232))))))) (q (q (q (q (q (q (w 0x1bbc35e8685086e 0x1d1c3a681f503ee 0xb3413789490de2 0x10244318c0f184e) (w 0x12640ad800d0fc2 0x18540e580030856 0x1fcc4e487968083 0xc24c804113aa)) (q (w 0x47c426404b8396 0xa1424c89d50856 0x1044c2804b0f02 0xc9a025c1cb0006) (w 0x153c3a386bd0232 0x261414087810fc2 0x126402588f70ed6 0x14602081cb0006))) (q (q (w 0x34278836912f9 0x26140258ca900a2 0x10ac00184990082 0x2b404740038396) (w 0x19ec1d3400d805e 0x156423e402f8cd6 0x10606183710846 0x2732025ca6314e9)) (q (w 0x19ac028c9dd0222 0x25e1ce8ba080c7 0x1e42061cc4302d1 0x290c37640f185ee) (w 0x1a2a08fc18f141e 0x55c637412f8336 0x31f435f89a510a6 0x24420c861315b6)))) (q (q (q (w 0x2fc42b414d8416 0x1dcc0abc3d509e6 0x184c34f845108a6 0x35fc23b4169882e) (w 0x66e3228c51087e 0xe1c1c6836d08a5 0x31b4551816d0be6 0x31f40f4818d0336)) (q (w 0x39d410983150056 0x2e6c47b8adb02d2 0x1d84628416980e2 0x314c57f845108a6) (w 0x5b6015851908ee 0x1d1a0cdc5f50ca1 0x7dc04741cb8a8e 0x55c229408f8de2))) (q (q (w 0x23a0abc69f08a2 0x1aa420984b1001a 0x1ca416681710d36 0x1d0436f865105f6) (w 0xda45be408f9292 0x17ac1f989d283af 0x76e4d185c71182 0x16842e0853d0cbd)) (q (w 0x333c5e58258840f 0x162c1508642841b 0x21a410383ef0c06 0xac2e680510b42) (w 0x3222103c30b0612 0x3684434420f991a 0x8be101884a8437 0x23a121c91f0f3d))))) (q (q (q (q (w 0x12bc24080ad07be 0x87c2ff81f50962 0x206c16682191106 0x18ec5aa408f9292) (w 0x2462019c4e10066 0x83c4a242198c36 0x1c041008176841f 0xcc5cd833c82ef)) (q (w 0xce30b822909c2 0xadc58c818d0055 0x2445aa8b9b1c66 0x195c30d82e8843f) (w 0xd3402c801e848b 0x97632b844d08a2 0x2fea131c61708d1 0x1a2453e42e784a2))) (q (q (w 0x6cc15a42e989ee 0xe43f141b3959a 0x39410642eb8ff6 0x82c2e682890cba) (w 0x21a44e9420d860e 0x2ac157428990d6 0xa7630d829c85eb 0xac1d483c102f5)) (q (w 0x5ee0c6818704ee 0xada13bc4110e01 0x82c36b80ab8156 0x186c08a8244864f) (w 0x45412e43398cae 0x7145a541158cae 0x19e40fb82ca838b 0x10d41e1833f0d16)))) (q (q (q (w 0x2d624180b50236 0x5240c786f30dad 0x80c29789190846 0x9762e38cb08237) (w 0x2ca165c6691181 0x2cac64040b381ca 0xd7e05e8004867b 0xdae5078d8d01ca)) (q (w 0x8c20c1c4eb0305 0x17f422e436d86e2 0x14d42c283ef07da 0x7dc33c43878a6e) (w 0x19a41038660871b 0x61c4f542078b82 0x83a1cfc64711fe 0x14cc1d8420f8cd2))) (q (q (w 0x1cc65f82588763 0x212c29985310706 0x9da1e0c20b136e 0x258213bc35703ee) (w 0x7ac0dc43578a6e 0x9c61388b2c8373 0x162407e83f10dad 0x11521e1ca1d0b1a)) (q (w 0x72419783cd97b6 0x70a1e9c0090836 0xc3e343df8006 0xba1f2c0450fe2) (w 0x325a017c3070212 0x4261f285910c22 0xaa1f3c20b1095 0xc14181824906da)))))) (q (q (q (q (q (w 0x125c0ab83e51176 0xf94309820b082e 0xfb616687808493 0xc8c08b43f18c62) (w 0x13c0b88a8309a6 0x14842db808f0a86 0x1242078b590b6a 0x1f543f682cd0232)) (q (w 0x20c32687810ed6 0x7040be828f0492 0x1d1c35e871507ca 0xfc43a086df1136) (w 0x1fcc084850f0c56 0x5240e440498fc2 0x82c02488590a5e 0x2d7c3ea404987ca))) (q (q (w 0x2322027c7470df2 0x166c4238de5064e 0xf94309820b0c1e 0x23241518d2c811f) (w 0xff41fc41098416 0x387c63e83a9022f 0xddc5ce810900de 0x39a4300806d0a26)) (q (w 0x124304853709ea 0xf94309820b134a 0x168c5ce857a80db 0xa04477806d011e) (w 0xada036c3e50c26 0x72400582ef0afa 0x1fcc0418e1b0ca2 0xf94309820b134a)))) (q (q (q (w 0x67c5bc868e811f 0xfc43a0889b011e 0x18ac2c885a3145e 0xf94309820b134a) (w 0x129c347408f80da 0x2694024862b033e 0x4261f286130416 0x17cc62781a503d9)) (q (w 0x31f401583ff0732 0x32a40ab83050606 0xd3c4778ca50936 0x1b8c304820b134a) (w 0x184c036862b011e 0xd64312417187ca 0x184c477849b1952 0xdc22a417d87ca))) (q (q (w 0x6bc0798187056a 0xa0c311882f01d6 0x184c3a8820b134a 0x6cc0b940eb87ca) (w 0x7c5a8818703d6 0x82c4d280591aba 0x1f52079c3e50c26 0xac403282ef0fa6)) (q (w 0x13cc05f80cb1a5a 0x3ac00a80f308aa 0x5c40be875108fe 0x1fcc02487e10212) (w 0x14dc304820b134a 0x1b4315808f0dc6 0xaa075c3e50c26 0xc04079cc7d07f2))))) (q (q (q (q (w 0x162a037cb6900de 0x2e9c5ea82ab0bd2 0x184c1058b5104aa 0x188c601410987ca) (w 0x1bc69681090506 0x26941e883cb0882 0x125c00e86130416 0x160408b406f87ca)) (q (w 0xad4182802b0b0a 0x1154566869f0602 0x144c1bb801500de 0x82c4d28049092e) (w 0x23c37185370c12 0x3ac52183e50c26 0x1be315806d02fa 0xc0c289837701e5))) (q (q (w 0xdd41e883cb060a 0x5f4037844d02ae 0x182410589a50092 0x1b4315808f0dc6) (w 0x1be07583e50c26 0x3ce182830301e5 0xac40c68d7f18f5 0x144c1bb80f3055e)) (q (w 0xd3436c83cf094e 0x14dc0758a4300de 0x2694036808f0dc6 0x18ac1f286130416) (w 0x4fc326406d8092 0xfc2037c0830fe6 0x1d4c45e873d098a 0x2132037cc9700de)))) (q (q (q (w 0x1b4037849711ee 0x70c02483e50c26 0x41c0558a148093 0xbe017804880db) (w 0x2da2024c6d5023d 0x2f9471983351576 0x183c048831f04aa 0x82c1f286130832)) (q (w 0x1be4aa8283005e 0x9445b4816f1bdd 0x1d5c1a28542811f 0x1faa055ce0f0f76) (w 0x232c08980ab0aba 0x38cc15183d3192e 0x12942158b190136 0x1143f883dd0a3a))) (q (q (w 0x1064307896f0216 0x23c6558d450e22 0x82c0488e1f002a 0x22ec30980390fe6) (w 0xf946528283005e 0x36fa055c06f05de 0x132c63782331296 0x32ac6a287410156)) (q (w 0xbbc45d8015011e 0x32941418e1f00de 0x1fcc1f280910416 0xbc02287f10072) (w 0x2f92037c927002b 0xeea047c20b1b12 0x3ae26580ab8d32 0xbbc181802b1632))))))))) (q (q (q (q (q (q (q (q (w 0x14cc2988e33011e 0xe43f9809100de 0xf9430984190c1e 0x1143f880830416) (w 0x23541f288bb005e 0x2fda037c3e50c26 0xac6968b19088e 0x38cc58583030496)) (q (w 0x1dc4654820b0122 0x106430982090032 0xa041f2849b005e 0x54426408f80de) (w 0x184c04784191caa 0x2aa047c02f07ca 0x59c58c84cb0106 0x1143f880390fe6))) (q (q (w 0x38cc4b389268157 0x20c07583d30bf2 0x2ac04d8acd0c02 0x24417783030056) (w 0x106430780390fe6 0x5410583e50c26 0xbc02287f1011e 0x249a055c06f0502)) (q (w 0x9640858e330a62 0x1a7c300801516d2 0x23c03782810156 0xf9430984190c1e) (w 0x5601780450416 0x545858c6f1c41 0x1bc14080ab0d3e 0xf94309820b008a)))) (q (q (q (w 0x91c0a64015805e 0xbc20c8015134a 0x5610583e50c26 0xbe0b4828711dd) (w 0x20c24b847517a6 0x1d0425b889b0ca2 0xae420a863314f2 0x3844391810d0a5e)) (q (w 0x1fc400a84cb18de 0x184c20c8adb0066 0xba037c0390fe6 0x5428a8221092e) (w 0x2b6c01980910072 0x1c8c29786130832 0x1bc4a384c7076e 0x541098319167a))) (q (q (w 0x1064048803905de 0xebc604402f8c26 0xbc0e9845d173a 0x5401c80910632) (w 0xf2c1e48454805f 0xce2c2845d173a 0x2e72037c0fb1679 0x23e22e858b18c6)) (q (w 0x23c0c382a114ed 0x34b4073803300de 0x5456d8db309ea 0xce3098205134a) (w 0xe4a047c7d90fe1 0x3c1bd873d0936 0x23c5d083c9078e 0x1fcc3278753117a))))) (q (q (q (q (w 0x16c403780270616 0xae45ce82d90e36 0x182432b84170922 0x269417780150066) (w 0x6ac3f88613040a 0x184c24b83328067 0x3ae32b807d0157 0x540378315007d)) (q (w 0x1474019802f05de 0x3ce30986570e46 0xfc24b831502d9 0x2e6c019802f05de) (w 0x184c32b87230a3a 0x162a01fc0150426 0x4260e98c511086 0x169c13182a10b15))) (q (q (w 0xac0738d0100b2 0xfc2d489eb0212 0x1c8c5cd80150426 0x42607986130cae) (w 0x43630986670451 0x164089c07d1a59 0x54150858b0daa 0x3cc5cd86570066)) (q (w 0x45e084810d0616 0x7c1ed84430c49 0x184c03e8d2d00b2 0x1104312411f8cae) (w 0x15f408f81130c26 0xfa408b82b5030e 0x2e6c00a868d0cbe 0x3cc30986570e46)))) (q (q (q (w 0x42418583090056 0x242a079c1090cd6 0xfc52183b907de 0x3cc2c282b5008a) (w 0xbc3098b9b0e46 0x66a01fc6570066 0x543f987f10106 0xcc17783b310de)) (q (w 0x3342c640f3807e 0xa9c29a80f30b1e 0x114309803f134a 0x1d143398452819b) (w 0x1bc2c7832d0662 0xa9c0668497062a 0x195c01f89a50a6a 0xfe0198613002a))) (q (q (w 0x3360c784150a0d 0x1fc40418d3b0fe5 0x175c256890a81e7 0xbc17780f310de) (w 0x105c0c785370012 0x164415c861315b6 0x2601f84911086 0x2437680451485)) (q (w 0xcc01f818f0922 0x242c1094009805e 0x5403784ed095a 0xaa44d2853701c6) (w 0xaac3098adb0832 0xfbc439402f8012 0xf2c22a40338426 0x162c01983b91516)))))) (q (q (q (q (q (w 0x38c0378613145e 0x195c71980370016 0x184c15489a5005e 0x2600a80090556) (w 0xbe22a849b1bcd 0x28b4279861303ba 0x7c53886570c16 0xce00f89630012)) (q (w 0x195c309802f08a1 0xca017c00914e2 0xce004802f16f6 0xcc1ec83cb0b15) (w 0x2b3432a402f805e 0x241028b9b17b6 0xdc15b4033805e 0xbc019803f934a))) (q (q (w 0xbe0048a710c26 0xce4d28e33056d 0xcc3058a011735 0x245388613005e) (w 0x352c1568b56805f 0x31bc01583ef1632 0x6340c380910476 0x246335866080df)) (q (w 0x38e1bb83f90a26 0x77422a849b079e 0x274015858500de 0x2c00f80ab031a) (w 0x269401b802f030e 0x72429786570c26 0x38a079c00914e2 0xf541e884530936)))) (q (q (q (w 0x7c01580ab01e6 0x61c0058037013a 0x195c4d2806f031a 0x72429785850c26) (w 0x38e017800914e2 0x3ce32b80eb1a59 0x3cc084c4f504d9 0x195c4d28015004e)) (q (w 0x38c15880cb003e 0x29c4017818713d6 0x422079c6130012 0x27ac0718657134a) (w 0x184c0048a71030e 0x13c3194113805e 0x197423f86650fe6 0x34b4055845300ca))) (q (q (w 0x1fc41ea80f30226 0x132c06589eb003e 0xbc03787e1030e 0x29c43098657134a) (w 0x2407182b10572 0x1e5c0ce87d4809f 0x3a433287f3002a 0x5423f806500fa)) (q (w 0x29c4017806f0fc2 0x1f624b86130012 0x195c03e81091a59 0x2453889a501c6) (w 0xaa03ec0450c26 0x144c07a83f901da 0x1614037818d105a 0x11345d683cf01c6))))) (q (q (q (q (w 0x195c2288d5d00b2 0x1f408a822106ee 0x184c4d2802f030e 0x7242978015009e) (w 0x2eb4521800914e2 0x1f4122844d022a 0x72407182b1009e 0xbc0c38657134a)) (q (w 0x13e309800914e2 0x1fcc2c881cb07e1 0x2400a81c30122 0x3b203ec04f040a) (w 0x30422a40e38a26 0x24428980ed018a 0xecc00f802b007a 0x1f42c38819075a))) (q (q (w 0x6340c38657002a 0x184c0048a7100de 0x13c1568b9b0c16 0x1d1400f407d805e) (w 0x2462c38819075a 0x19b2062c3d907ad 0x1d14079c3490656 0x125c04880c5003e)) (q (w 0x13c3058b9b00fa 0x29c432b802f030e 0xbe0048613002a 0x28bc00c8b7b0a51) (w 0x242bc8aa30566 0x184c20b8497005e 0x20e419883f6809f 0xacc3058b9b1a82)))) (q (q (q (w 0x13ca03ec187055e 0x184c56d82a50066 0x1f416e8187003a 0x2420b8497009e) (w 0x2e6c41c84f28067 0x61c00e80331616 0x125c027807d05ba 0x3502019c009082e)) (q (w 0x1f63058b9b065a 0xcc22689c3007e 0x2b6c24b8009030e 0xce0278613082e) (w 0x269429a83ad1b35 0x8145ed4037806e 0x7c055803f934a 0x24630984170066))) (q (q (w 0x3165cd89870e45 0x7c05580370122 0x2b6c01780090066 0xce0278613082e) (w 0x125c3a2801b01e5 0x31200dc613082e 0x2b6c019801b0016 0x243098015082e)) (q (w 0x1184312401b805e 0x3b463e403381f6 0x1932019c0330a26 0x16c43f98a7d0bea) (w 0x163403789a5040a 0xbc062853515b6 0x6c00a86130012 0x115201bc02f0b82))))))) (q (q (q (q (q (q (w 0xdc196858316f6 0x184c004802f018a 0xac2e880e2806f 0x1d141fa849b06f2) (w 0x3144d2801b0a36 0x13e3098009005e 0x160c02784430065 0xacc10f803d031a)) (q (w 0xdc06380c90182 0x14d456d801b002a 0x184c004802f018a 0x27ac0c382b28067) (w 0x1bc41c40378c7a 0x314019803e807b 0xfe3098009005e 0x1d5437c8a230fa9))) (q (q (w 0xde42e887f30c9a 0xeb428d835307ea 0xbc2d8843d09e6 0x1fc400d8083134a) (w 0x11fc309803d0fc2 0x1f400f404f8936 0xdc114406f8696 0x1bc2298455009e)) (q (w 0x269456d8033007e 0x184c004802f018a 0x11540638bda8067 0xe3c31340378c26) (w 0x17842f2845102a2 0x4a4063887f0b8a 0x105401b834b003e 0x15e42bb82b3036e)))) (q (q (q (w 0x3144d282050066 0x2b6c0178009002a 0x24c63e40338c26 0xde517802f0066) (w 0x29f425987590c99 0x132c279810d0fe6 0x1f8400d802f0b62 0xf41028087079a)) (q (w 0xcb41d6839d15b6 0xab429a80370b1a 0xf60198613134a 0xcb401e8b7b1595) (w 0x14d415680370b1a 0xcc0048613134a 0xdc04e8c7c806f 0xbc3098adb0066))) (q (q (w 0x283c05e80488067 0x364422740379b1a 0x9c54580cd0c26 0x2e8450780bd000a) (w 0xcc32b8d8d0832 0xaf43ea403d8012 0x79411b8bd70aaa 0x126c21c862306e6)) (q (w 0x1c0c37c803d08fe 0x545d0839d096a 0x183420286090c26 0x1401380870836) (w 0x10643f08d8d017a 0xb5c00d87f10106 0x240198657141e 0x283c6c680bd145e))))) (q (q (q (q (w 0x1600480330cae 0x1bfc04780970969 0x1fcc3268753117a 0xbc2d880050cc6) (w 0x21c15c836b080a 0x2432b8d8d141e 0x20c01984190fc2 0x106401b801b0fe2)) (q (w 0x1600480330cae 0xa641ce8ad90ea5 0x169c3f98ae51742 0x2f40438005021a) (w 0x1f8432b8a0f1b1a 0x6c01984050832 0x54004802f0b62 0x1143f880030f8e))) (q (q (w 0x2ca43e085d4800b 0xb22004c52f031a 0x155a00dcbf10d7a 0x7cc2fb83f302ba) (w 0x36741a881650362 0x9e2e38e870cd6 0x214017c06b0fa9 0x1d1c0b087810d8e)) (q (w 0x1e5c3f88c9707e2 0x119a019c005002a 0x14742aa8353005e 0x7c43ea840f0d3a) (w 0x4b43a386f90106 0x1f8464b83f10066 0x1e5c02287f1000a 0x1404f8781002a)))) (q (q (q (w 0xf9400a805e805f 0x270c3958c508067 0xfec6bf80eb1842 0x1c4305842d013e) (w 0xcc0e7850d1126 0x54022802f004e 0xd041f28613000a 0x3e00787f0804f)) (q (w 0x6c3cb402f8356 0x9c3b58119002a 0x1143f8802f0f02 0x6c64b81c28037) (w 0x19643c0401b800a 0x1fcc24b84170f2e 0x227c0318161002a 0x1fc464b8497002a))) (q (q (w 0x9e1f280050e42 0x9c017c01b1099 0xce00d87ea804f 0x1edc69d8e9307d9) (w 0x325c00a879705ee 0x1143f88083000a 0x2c4c3db4037804e 0x157401780370fe6)) (q (w 0x2ee43bd40338066 0x543cb83470e0a 0x1fc401389b90642 0x1d3c3828990802b) (w 0x271400a87f31186 0x1f2c01789b9004e 0x1fc464b80330036 0x161ef8045000a)))))) (q (q (q (q (q (w 0x1b1200ac1010315 0x119200dc7810042 0x1fac3b58781081e 0x1ea401c87e10faa) (w 0x1c9c3c04027800a 0x65c2878780805f 0x1d543a986c70042 0x1143f8808314ae)) (q (w 0x1f5400287a90fe6 0x275423f87a48067 0x20c3e38613093a 0x103c00287f10006) (w 0x1f5401980390fc2 0x365c4a64033808a 0x136c37c86cf015e 0x16742cf87550ea6))) (q (q (w 0x34ec52b8c1d0ed2 0x1edc3f9835505e6 0x18a4477866b08fe 0x1f5401987eb0c4e) (w 0x20c00287a90582 0x1fc400187c70c26 0x6c0cb4033808a 0x143d48283050a)) (q (w 0xcc02287f10faa 0x275403b87f28037 0xc3e38613092e 0x70c141801b000a) (w 0xcc45d83e48067 0x3a9c161401b8036 0x1fc400187c70c26 0x143d48045028a)))) (q (q (q (w 0x23bc05440338036 0x1f1c019801b0ed6 0xce02287f10006 0x1b1c0cb8281005d) (w 0xcc00d876b0d7a 0xbe3ea80050f52 0x143d48a570fe5 0x6c0988026806f)) (q (w 0xbc3aa80371626 0x1fc400187c70106 0x12243d24027808a 0x9c20787b70502) (w 0xdc01c87e11626 0x1f54041802f0eaa 0xc3e38033000a 0x249a013c0450fe2))) (q (q (w 0x3a017cb130256 0x1ae43f6400f808a 0x20940ba856d0b22 0xb043688747052e) (w 0x1ea417980450fe2 0x143d489f9000a 0x329c26c86e8806f 0xdc32984f70e16)) (q (w 0x1e0414380210ea6 0xcc3b5800f1c2e 0x9c01787f305e6 0x1143f880030f8e) (w 0x3e00287a90036 0x16e4077859d03c1 0x1cfc0f1831d03fa 0x31840fc870f047a))))) (q (q (q (q (w 0x1fac16182810f2e 0xbc3f982f3001e 0xc16087c7004e 0x143d480450fe2) (w 0xcc00d876b04f2 0xd8405188888007 0x1f82002cd351416 0x7e45a0400f8072)) (q (w 0xb5c0bf845c8037 0x16240bd8586804f 0xce5cd8194805f 0xde157835f056d) (w 0xaa01ec0030fdd 0xae447585cd01c2 0x171c3f5403f8c66 0xfc25485750a4e))) (q (q (w 0xe43f08a810fda 0x240c3ea85b100ca 0x1ccc39888bd0e32 0x2fb412d803d0c42) (w 0x82c01c830700da 0x1166758036807f 0x2f940c980190b75 0x29c059825c8093)) (q (w 0x82c01c8019009f 0x13a00cc30713f6 0x640c982af017a 0xe44fd8be50086) (w 0xe9400cc20b060e 0x328c2f940438006 0x32c401583e9009f 0x53c298854d0706)))) (q (q (q (w 0x964021860f0216 0xc5a021c20b060e 0x1bec377874b0c62 0x1c1409c84b10e06) (w 0x4c63183950fea 0x14541158b9d160a 0xae427b8ccf14ea 0x183c65885ed0daa)) (q (w 0x642e388c1055e 0x2f940a78a29010e 0x96401c87e10c92 0x82c183825504b6) (w 0xc021881f0b22 0x32c42f083a68033 0x41c01b82b701ca 0x96401c80430032))) (q (q (w 0xf200cc20b060e 0x9640a18037933e 0x64021c20b060e 0x2f9402482f48033) (w 0x17e2e68cf68093 0x114087810101c2 0x32c4105803900da 0x1ff2031c30708de)) (q (w 0x1be001880310ee 0x1c664b848b1465 0x10a40378c8b0fe2 0x40415c805f00ea) (w 0x1b4022810f02ea 0x16c412d820b0072 0xc1c18f846f1962 0x17c03188ea80bf)))))))) (q (q (q (q (q (w 0x17342378cb080bf 0x183c08080e119ee 0x1240368045021e 0x82c01c83070032) (w 0x1de6418a9a80c7 0x10a4645807115ad 0x17c03b802b00ea 0x96c022810f0c1e)) (q (w 0x2fb403182b10572 0xc1c00c804900da 0x2ea038c20b0072 0x32c453a865d1b2a) (w 0x1b4038806f0b62 0x43c307805f02ea 0x6401c8049008a 0xc1c03182b10572))) (q (q (w 0x32c200cc0030416 0xc1c19381d50b96 0x17e00c80390052 0x62402f8cd1006d) (w 0x82c01c832703a2 0x17e00c8029060e 0xadc31680bd014d 0x2a1c0e8814b055e)) (q (w 0x64012805f04b2 0x66183820b0072 0x744157822d0519 0x95412c801919b6) (w 0x17e001820b060e 0xc1c12c8043029d 0xe92021c05f0416 0xc1c12c80430276)))) (q (q (q (w 0xfc2021c0030416 0x260c015405f992e 0x52c2e38cb1199e 0x82c12c804313f6) (w 0x10e00c8603060e 0x1454024806d1b29 0x32c4074804b0b96 0xc1c10580390b8e)) (q (w 0x180c021865b00c7 0xcea037c0030032 0x15741ce87bd0692 0x267c3fe87f70ae6) (w 0x1d2403984730e3a 0x5d40c4805f0b96 0xa42e783271962 0x18c4e283070072))) (q (q (w 0x1e2038c003192e 0x12465880e914ea 0x181430e806f00e2 0xc1c02180190c06) (w 0x1de001820b0072 0xac03a8989007d 0x1140ba80770b9a 0x187403780710092)) (q (w 0x1814183820b0072 0xc00c86030086 0x29d409a802a807f 0x8b447582f101c2) (w 0xe4024806d17da 0x1fba022c3070416 0xc9c0e88bed0896 0x18c01f80450052))))) (q (q (q (q (w 0x6430183070072 0xa3200cc0030086 0x9943ce403f8006 0x642021c00304fa) (w 0x2e3c58a86610796 0x81c2e08ce71456 0x14f2022c5a10cd2 0x1704301885b058e)) (q (w 0x31c2024c5a10cd2 0x86c62d85351272 0x32c17281af0352 0x168410385c10072) (w 0x19a40248a9f008a 0x1162d08049107e 0xaa024c0031311 0x1e5a004c009123a))) (q (q (w 0x18bc3a38681123e 0x1941e2406390ba 0x1643cb8d2d04ce 0x18c38287d50cae) (w 0x32c45cd800b0a7e 0x1f841f98921066e 0x21745178591008a 0x22042a88353007a)) (q (w 0x2e2e080390f82 0x8643708c3b11c1 0x1f5432b840f08be 0x18e001885d0e0a) (w 0x22f439c862f0485 0x1f52036c6f70dc2 0x2174031806d1442 0x96c5198ad680c7)))) (q (q (w 0x23ac22b82550572 0x3a427b80630416 0x21bc015866501ca 0x1f041a988810016) (w 0xe43f086cd0aa2 0x21742c880450b82 0x6ec01e899f007a 0x14bc004400b807a)) (q (w 0x2c42f899f0013 0x2e2e08039007a 0x21fa031c0030119 0xdc3e08859158a) (w 0x2e01c85a50016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,249),(2,65289927318518904305131699),(3,981891933634003099),(4,8671010166018609209502),(5,17114702059),(6,1270046982769172501),(7,2089050),(8,2804229382568962916361),(10,128654538793125),(11,224855228514332),(12,1148556459149582519),(13,3615931166055868063766),(16,229256563482677),(17,222656339492894),(19,842272647866065050),(22,13020446739),(23,71939794188743396600070299),(25,7158192487895150117023),(26,1117019715409453145),(27,230),(28,2089179),(29,9003002018649833898070),(30,120),(31,12416614568),(32,631421359645206690016930554039),(33,1491001),(34,17114833131),(36,1753177),(37,1148544913539522743),(38,25692477869176789232009237),(39,589330792997899595381948661928),(40,140754602877115),(43,519993456080634109460114260118),(44,959373384130732181),(45,76472712510875412037148821),(47,208922914226301),(48,14228349077),(49,1736793),(51,8523413693780588830883),(52,84628054252212832960765960),(57,968380584794800279),(61,117660831891607),(63,115759111619422747193942066),(68,27505866598602031528951835),(74,9335043411426850480329),(76,1153061707306426551),(82,77077839584549566758142111),(88,841895944026646574139248672797),(90,4427226096640227092714771327368272878600732692),(91,9335043411426850447556),(97,8523413693230967488711),(103,12544200351321898524740),(104,210015244001311),(106,129208120172745),(108,115465033918149040544563231),(110,824256599485063327),(111,73752998414688659489358005),(120,954863185084186687),(124,9445804952208749117608),(126,76773726363573865208463530),(127,1099005316765753507),(129,8523341629039725543619),(136,140754602877135),(138,73752592536779442850463906),(141,604185772086532072955127980213),(142,22971509232241996432949276),(147,130303403532450),(151,1747438440150294556),(153,139653681111143),(159,139653682085999),(163,9408897950511386706078),(170,9445773421511853015215),(173,1103508916796055753),(176,12215287865),(187,69294386187834501602953923268027310108),(193,9335047913925221171363),(208,218257487749171),(209,12544348968460132958285),(214,972890232944361608),(216,1153052360450621608),(218,968391031833305283),(220,8707709974640019710116),(222,15495837047796296826933),(226,93695846589165380760428591),(230,1153061707843240104),(235,1148544913002537126),(236,1319061),(237,9445881522747994464425),(238,1022438076189417620),(243,207273646833789),(262,77077839598064765767213239),(263,140204712829115),(265,139651869827254),(266,140754603065503),(269,9445881522748330205360),(270,11363640236558076231700),(274,959373385405841557),(275,127008761438399),(279,9003069580890380624053),(280,127006881923230),(287,4464526444837890195512),(288,15237582628563058335823),(294,208919692550252),(303,1040456322788008085),(304,71333560175305834697695396),(308,170438665126070),(309,9372063011360159899774),(312,1387175209240772653),(313,9371792768990681841823),(314,1040455773166674121),(315,8458019849992731988934586936868894),(324,140204712902839),(330,792376528107145132633334587418),(334,8670987645269411512482),(353,139650057699387),(354,9003051542850559189161),(357,140204712976574),(360,7748821341412801931671571618168862),(361,208915598319661),(362,1711436583582212125),(367,139101912670395),(368,1153060608666935469),(371,69823804871354847736512663),(372,628947292328135510060950716511),(373,126452293746778),(374,7859159752747676704937),(382,1148547663124029642),(383,14363033689),(384,1058448729051619482),(391,9408879919619531792553),(393,139650796044470),(404,129660910084843282132140099),(412,8117540287063193460898),(414,63476924660175675225109633277454860318),(427,1071986469458370723),(435,9335115480016541622435),(438,1040449725315465374),(451,4766928346623489481426420320657589),(452,122609909481663),(454,1787965339506991138),(456,73751633161954827477205143),(459,972888033585070151),(461,8523413695980551971017),(463,5132053816402838071569055324012731),(472,140203236073635),(477,208922913775708),(480,604184562828671077094010609847),(481,628944875251318074295981588650),(496,15237582610421116452943),(497,1751961284318208030),(499,9003069580890380656823),(501,427445830382119131187872109894350653554741),(504,208919289897068),(509,127008827957397),(515,14905428604010761609250),(517,25692736060538478311809058),(526,126456320434234),(528,210015244632111),(529,14430134434),(531,210015244443679),(534,1040456322922045591),(541,1139532216055521461),(546,74961924211786391649665174),(555,129208119910569),(558,846779546430947482),(561,604186678928520290956194832565),(566,1153060608600088757),(576,4686036005155095937084),(579,136353804779609),(582,116561655308377),(583,8523368656685273522371),(584,1058449279075770522),(585,16644636761),(614,102762052371028396944760900),(634,73753145925589205517770901),(645,8523418196279563821224),(646,8523364153085176234147),(649,139652943790294),(650,122609909481630),(662,1878059873988960291),(668,1139542112129949884),(669,1751970081485447198),(687,210015244476447),(688,15495837047796296769589),(713,8523413676736950714534),(714,13355938164155175510058),(716,1747465382212231196),(723,139104127639708),(734,4095654622004349616158),(737,1153052362329940169),(741,14967029935),(748,8707903644818099069097),(751,1153061706232447158),(757,1071983718196240553),(783,1098993769746096291),(800,227054654545955),(811,14295916706),(814,122609909481623),(826,216058464321554),(828,218257487577106),(830,224855362748446),(831,36573400640615597048528916),(832,3449209),(834,3547457),(837,213310356422684),(840,220457316237342),(842,227055728476210),(843,213860246470686),(845,217708537167902),(848,3505286745255513014302),(849,14353287334229856444462),(850,3514649),(851,14027415752),(859,1058472920656478411),(861,3416373),(864,77077802691061421352493225),(867,3449143),(871,3416379),(875,7600905337914900496554),(876,13624737989),(878,73753109108662251763941538),(882,3252551),(885,8781708643209840279722),(895,3416411),(896,229254751731762),(905,3416421),(908,3416427),(916,210015244501039),(919,15772475590),(922,1396215952123617302),(929,129208120090800),(930,9002984002601856041117),(943,12215189561),(945,13423149177),(962,767587509710524341666984689702),(966,139650460467263),(986,116561655308372),(988,76775607935975732257636522),(1018,117661972283475),(1029,14094276342698436444246),(1032,1693489813696184376),(1034,8523413693780588945577),(1038,215509513912350),(1039,138554371817629),(1040,14228717637),(1042,208915598770229),(1044,1139540462862508220),(1045,1148544913740849353),(1048,16980484252),(1049,3383607),(1053,77077802691065819533222057),(1059,1062978718837366954),(1061,1099007517198532786),(1063,1139541563380875466),(1068,15772475558),(1070,14362288217),(1071,1148548761293119647),(1073,12080291861),(1074,40545916528978670063829794310695854130),(1079,140201558532283),(1085,8117427683325660840084),(1092,968391031363518614),(1097,1040449725718405270),(1098,73752592536779443454697672),(1099,11584834533905645584426),(1101,3383679),(1102,210564597612600),(1104,3416405),(1105,999917878962200774),(1114,11437553315291949621270),(1118,3416445),(1119,3121529),(1120,140754603008190),(1127,1139515171880214682),(1131,855787295844245658),(1132,210015244378174),(1133,1144036913717887150),(1137,113262516822174),(1138,1071983720075550921),(1140,1153061707843297487),(1146,128657827389637),(1153,3383639),(1156,210015244501047),(1160,1720444883825385527),(1163,140203236540582),(1168,1071983720075485385),(1170,128658296479850),(1179,968387181864665239),(1185,139104127525077),(1186,140754468643004),(1191,12765570287955625025562),(1192,1387175209643450404),(1201,1071985919098577069),(1202,25233924184),(1204,1071983718196240547),(1212,130857387475139),(1215,25233924181),(1229,1040453574143418569),(1230,210015244632123),(1231,1884281),(1233,140204712976606),(1234,1099007515990450354),(1243,1099002567986733239),(1250,15705358435),(1257,140201558532279),(1268,112712626946228),(1269,139103053717676),(1277,1040435979809480854),(1278,11585127268431583174682),(1281,126458065264724),(1288,1860115304400543838),(1289,1071983720075436227),(1297,12618144953603694714950),(1301,1153060608666992821),(1303,15906726044),(1304,1004406083547447455),(1305,4612231013361833705528),(1310,140752455327920),(1313,138552223965364),(1319,1720477324451766366),(1321,1376377),(1323,210015244501051),(1327,1071985919098699932),(1328,1071985916481134748),(1330,139649252049017),(1337,11806479191216354689072),(1338,140202699579566),(1344,12617996334815991488534),(1345,57491017589530227767376192838092308498),(1349,119860593516741),(1357,15436415097),(1362,76775312959224383389999305),(1366,12617996333166656921622),(1370,36573400640615595303673875),(1372,69823657405502942164009110),(1375,13020618931),(1378,102266125508775),(1380,1414164371814653978),(1382,12080865429),(1384,1071983720075288751),(1393,12617996333166656921670),(1394,139652272644191),(1397,1396185709312139314),(1405,9003002018100078551241),(1407,12215083159),(1408,1148544913002586302),(1409,229253677752355),(1412,71637488735172821102379162),(1418,139101912670389),(1422,3136257265096450080786),(1428,1062978720179380399),(1432,4464553466435654320178),(1446,1139513522209980564),(1447,1878054926387961875),(1452,1720444882751512638),(1454,1153061708312830135),(1459,855784546461073431),(1467,1720444884026613847),(1470,140203236311206),(1478,127008761045161),(1485,13020651699),(1486,112162871140533),(1488,1062978718233223331),(1490,1139515171880214698),(1510,11437526295343385591830),(1511,855787295844245531),(1515,94569275646117),(1518,1139540462862295221),(1519,11476992165),(1522,70729171052474814881349786),(1532,210018935758942),(1548,102266796671027),(1551,572025879401316411),(1552,5152311451789907329214400867582106),(1568,12214247475),(1570,1148544913472209071),(1575,119860459299015),(1576,846779546229661850),(1577,100066162565269),(1581,9335124487216131555484),(1582,1067454278904684692),(1592,1139541563380678826),(1596,127007486189734),(1598,16040943774),(1603,614082641722238621718240624804),(1605,14295916630),(1607,7859263338287885222045),(1611,15704498285),(1612,1153060609204125877),(1616,140204712829109),(1626,9408915964910835785879),(1630,208922913775669),(1632,1040435979809628329),(1633,16040911006),(1635,1153051260939133103),(1636,8523418197381021769911),(1637,8781690634858913095846),(1638,1040440376715141278),(1647,9408879927317589729454),(1648,1071983719337238694),(1651,140754468380845),(1667,138552223965370),(1669,14698569890),(1682,9002929945110730014868),(1683,70729097265500169176367258),(1686,63475763668198435427893396),(1689,9003006503005659103389),(1690,13020602547),(1694,102762089264516544363667485),(1695,1720501510016426046),(1702,122608030015637),(1710,106663500767381),(1720,614092010675975200960264028308),(1721,14363033683),(1725,12483289151),(1728,102266662002749),(1732,8523251547150365376687),(1753,1099002567986733237),(1756,1099002567986700469),(1760,1153052360316616880),(1778,113262516986039),(1784,71637525696215513090637978),(1786,12214296627),(1792,1139540462862434485),(1797,1058448728917385385),(1803,12483723315),(1804,1414215499306721333),(1817,986394983572717723),(1818,126456052408487),(1819,382843905034723349),(1821,208922914275453),(1864,9445804935713725423774),(1881,73752002110347100885827732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441057 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2164562801d0d6d 0x170429785890072 0x1542036c00b05fa 0x127c0d6406f8186) (w 0xf1c027815f053a 0x2e6c01987431486 0xd8c4378a8b189e 0x248448b8551028e)) (q (w 0xbf429780450072 0x1b459485c106ae 0xbf403780030016 0x2e00585c10a5e) (w 0x1b4005885f0011 0x2601b85c10072 0x2042005c0030f0d 0xc25140338006))) (q (q (w 0xe600184a0806f 0xa2a022c0030cdd 0xc249404f8006 0x1be0018c8680db) (w 0x121a01ac0030069 0xc13540718006 0x1e6001844480ef 0x1f82001c0031ae1)) (q (w 0x2403b407d8992 0x19e299806680ef 0x252041c2110305 0x186464c408589d2) (w 0x23630180de810f 0x1b5a047c5c90b85 0x14c466540918416 0x7600e8eb28127)))) (q (q (q (w 0x2a9204ac24f05cd 0x186c27a40978736 0x27e334821a813b 0x1f82051c02902a9) (w 0x107c3f040a78832 0x2ae68587e08153 0x1f82057c3af0fc1 0x14143f040b3876e)) (q (w 0x2f61da87e08177 0x1f82060c5090fc1 0xeac3f040c389ca 0x31e27087e0818b) (w 0x1f82064c4bb0fc1 0x26c3f040a18142 0x32e25e87e08137 0x1f82066c4e70fc1))) (q (q (w 0x137c3f040df89c6 0x38e25b87e081c3 0x1f82074ce330fc1 0x13043f040eb8986) (w 0x3ce26387e081df 0xef207dc4a50a25 0x12940034101894a 0x41e2528518800f)) (q (w 0x252084c4a509e5 0x19a40ed40958496 0xbe1ab802e8217 0xdb2002c4950009) (w 0x504118410d8286 0x16bc17182c48227 0x25462e8603003e 0x9fc66084570bb2))))) (q (q (q (q (w 0x14cc0a48592822f 0x45c2d58d068233 0xe4411a83030bb2 0x180c29883fb0056) (w 0x94c63c809501ce 0x256101811904ae 0x45e39981770e61 0x26633480990511)) (q (w 0x199462280a50055 0x1fc2052c04b1602 0xb2c08cc009192e 0x27c17081ec823f) (w 0x10204fc10b0cd2 0x1064e985db0096 0x47c4e9830d013d 0x27e2c887810232))) (q (q (w 0x1c044a781ff0111 0xe8c25740898dfe 0xe4a044c6ff0112 0x26dc23c8073065e) (w 0x172c0754119882e 0x14cc29880e917ca 0x3534079411f936e 0x1cc03c412981de)) (q (w 0x2ec015412b8a62 0xfc12940bb8182 0x82c5c683030296 0xfec05d8078825b) (w 0x7c074801d004e 0x183c06680c30a62 0x18645ee820501fe 0x9fc5ef40278152)))) (q (q (q (w 0x233c03082350472 0x18630c82db174a 0x5622e8c510029 0x2d72098c0c3003d) (w 0x4d63348289041a 0x4e60ba82df055d 0x1652098c0cd0261 0x29209cc3bf0272)) (q (w 0x3a407540a58082 0x362449b82548283 0x51e04d80f2828b 0x7a0a5c0bd0b0d) (w 0x161c4b1814d815e 0x5360a68586829f 0x52e29785d30295 0x54605985350b0d))) (q (q (w 0x26c0a88a6101d1 0x55e057858c82ab 0x40a0aec0bd01dd 0xa4c25841038692) (w 0x177441d415f8bfe 0x1e5a0b2c99b19be 0x174418416784ce 0x9f401e41699052)) (q (w 0x5be63e8c7082db 0x382c037805b0005 0x18f44f58617040a 0x1be2d0836708da) (w 0x2764d2809d0471 0x5c611a8121009d 0x1f520b9c5650f6d 0x1684414417796b2)))))) (q (q (q (q (q (w 0xe092800282f7 0x8e20bec2051a4a 0x330c4bc40038006 0x185c041817c82ff) (w 0xa0bec4e913d6 0xaa001c2390246 0x297c62d83b30302 0x3b20c1c53518fa)) (q (w 0x1bc03d8313000e 0x27ac275818301ea 0xf2003c0c701f6 0xe1c0b7406f82e6) (w 0x1ee10182730122 0x40207acde513f5 0x3ee247810307fe 0x1fb43f989110fd5))) (q (q (w 0x406398889b0f2e 0x4020b7c8311051 0x1bc041822501f6 0x31c220843b09d2) (w 0x1cc4419826902d2 0x3ee024803d12ca 0x12c2080cd7b02ed 0x5dc27c82ef179e)) (q (w 0x226c3ea8183881e 0x62639987310dfe 0x240c3ea83971445 0x299431080490e62) (w 0x111c22082ed0026 0x3ec0b480c713d6 0x1bc01e816d0092 0xac51888a28027)))) (q (q (q (w 0x8941b081b507fe 0x814041805b04c2 0x174042801f092a 0x97c13a405b9286) (w 0x314c083847a8107 0x6641b08029004a 0x88c30f8495044a 0x7ac0dc8e3502d6)) (q (w 0x7c20b8a9b024a 0x185c02d808300ba 0x31c4a18085007a 0x96037801302d2) (w 0x9417680831535 0x1740098085003e 0x3aa009c03d00de 0x323a012c0f311ea))) (q (q (w 0xa6306865702e2 0x4840ac85570db9 0x34d411c8235009e 0x114422a83490702) (w 0x154c54d40298052 0x9fc0938bd7020a 0xa41018239046a 0x20a40b785390b5a)) (q (w 0x1bc009803d0c2e 0x16e5bb87d48053 0x1884398883304d1 0xf40b6817d01f7) (w 0xa4c3d441058092 0x192c20784b10d2a 0x226c0bb805b0faa 0x148439987310dfe))))) (q (q (q (q (w 0x299431081890fda 0x5b4024810505da 0x31c2658013007a 0x41a082c02913d6) (w 0x11dc696836501ca 0xc09180731112 0x114c1a48d350472 0x27ac21d8105092a)) (q (w 0x185c0098029018e 0x22740bb401380de 0x4e65080128053 0x20c4cf40e582f6) (w 0x894037803d000e 0x394236863906ce 0x1a041cca10026 0xc69a80051942))) (q (q (w 0x27ac03786170106 0x2a6a001c01301ca 0x185c42589eb05da 0x4c00182030876) (w 0x183a001c03d01ca 0x12407d400584be 0x226c08087f2800f 0x1fca009c6210e62)) (q (w 0x1cc444d87ed1a7e 0x35ec2ad82ea8107 0x3fc02486210106 0x4a405780c5044a) (w 0x5b430b80a708aa 0xd3427482db007a 0xc58a806f010a 0x3166bd87f28107)))) (q (q (q (w 0xb6c01e816d0025 0x2c5403780850092 0xe65080830006 0x92009c02508a9) (w 0x22540774025959a 0x1b640794049814e 0x4f42ab408388aa 0x5540508c7c81cb)) (q (w 0x3ce05780f301df 0x2ae207dc0c502ed 0x14c4181830500e6 0x26dc29989b70782) (w 0xb7c1a682e88203 0x3ac04d816f05ba 0x31c001861709ee 0x82c1f3811e820b))) (q (q (w 0x48607982de823f 0x47c09f85a1073e 0x194432682ef0b62 0x47e063861717f2) (w 0x185c2d081210c8d 0x226c08f4121818e 0x217408286210e62 0x1142082c06f04fa)) (q (w 0x41424a80b7004a 0xc30b80c70242 0xe8c541402580de 0x25a41ad8531005a) (w 0x1fb409f8133136e 0xd4c0e385b1051e 0x1fac28f8276805b 0x1a6c372802d07ce))))))) (q (q (q (q (q (q (w 0x103c5118b0307c2 0x1f543c08bf90abe 0x71c32589030dfe 0x2a0a016c89b00b6) (w 0x5da000c001064a 0x1ccc398889b005a 0xdf430b885d0c42 0x94001827d00de)) (q (w 0x2de4cd899e805b 0x462082c06f005a 0x43c083836507d2 0x82c4db82af1462) (w 0x185c3288bf905de 0x13dc04282df092a 0x1940398734810b 0x19c13a88930a62))) (q (q (w 0x159c2ad876b0fd6 0x41404287550d8e 0xb4012800300de 0x1c02012c7f3007a) (w 0x1b94018835b0a92 0x207434d80010cea 0x193406c8a231502 0x240c1f087290ca2)) (q (w 0x1ccc39886ff1136 0x9f4645885d0c42 0x195c07b8417080a 0xdf401e8001814e) (w 0x94572828f00de 0xbcc70c40258fe6 0x13dc3c087a901d6 0xb40628650805b)))) (q (q (q (w 0x40a016c0c70006 0x1b3c01640318166 0x1ccc01287311136 0x3ec13e885d0c42) (w 0x217431087311136 0x2da016c27d004a 0x1fc52b407389ee 0x1ea43c080c50576)) (q (w 0xb4039827d1c2e 0xf4001806f004a 0xbbc09d8b66805b 0x240c3288a4f1502) (w 0x188416187311136 0x9f4645885d0002 0x29c57286570c1a 0xc016803d082e))) (q (q (w 0x1fcc012806f06fa 0xe22012c20f0003 0x19a446089a30bbe 0x1be0008025005b) (w 0x23044e983e90399 0x433482890216 0x32d423e406f80de 0x10455f866506de)) (q (w 0x331a020c0a50096 0xd3c20188651286 0x27a447181d70126 0x23a410a83110572) (w 0x19a446085c7128a 0x306413e87810c2e 0xc00084170082 0x64cf806f004a))))) (q (q (q (q (w 0x29d441d81e91b81 0x268c2e3802d11d2 0x401e40038cd2 0x960fa838c8003) (w 0xc3c4e983ff0399 0x502020c2cb005a 0x11c407a404b8156 0xd5c211406f86e2)) (q (w 0x1fe2d3814c80e7 0x21620483430999 0x108c109818f0dd5 0x24e30c8db308c6) (w 0x46a052c20b00c1 0x1ee205bc61905b6 0x36cc0498423031e 0x186410282db016e))) (q (q (w 0xaec1f540938a5e 0x20cc2af833c816f 0x134469e40c79136 0xb6c51540d98812) (w 0x3de40a87b681eb 0x20cc09b806b1799 0xcc598873103f6 0x1dac16287970086)) (q (w 0x1f5429087c70ace 0x1864000806b8a8a 0xb1402140fb85b6 0x40e2b386210ed6) (w 0x228435d80530169 0xcc598873303ea 0x1acc07d827d0f02 0x14ec32580230d36)))) (q (q (q (w 0x35cc29087c70b6e 0x1f5428084ff0002 0x3ee42e810280a7 0xbbc17b80610f2d) (w 0x3ec398889b0c9e 0x430c820505b6 0x15426e823e8207 0x1c2401280b5067e)) (q (w 0x4e4348869b0d2e 0x226c32782ef05f2 0x7d445086bb0e32 0x2cc4399873103de) (w 0x40c13e87810066 0x14843e3862b00a6 0x140427f80011ae6 0x339c09840258faa))) (q (q (w 0xefc26e4053810e 0x1ac19f8b15047e 0x2cc410081ff0cf2 0x148400087c70c56) (w 0x15638386190faa 0x1cec45086850161 0x9f401980550e66 0x14ec011869b0d66)) (q (w 0x217400087c70b6e 0x1563ea850109fe 0x96c021863b0bb1 0x188407d876b02e6) (w 0x193c3aa86810ace 0x217430c805300aa 0x14e01280c50f52 0x14c13e8e171661)))))) (q (q (q (q (q (w 0x148400087c7004a 0x963f6899f0faa 0xb6c418809b1611 0x2a430c80ff004e) (w 0x80c095860e804f 0x102c2a1405381fe 0xafc2b68179163a 0x27f414f82950ace)) (q (w 0x1b1c38986cf0db6 0x6c45a840d0d8a 0x192c35080d701b6 0x99c29085b50b6e) (w 0x1a044bf401b83f2 0x6c4ce80558eaa 0x9c3d480530f2e 0x1fb427b82170c32))) (q (q (w 0x6e05484590f8e 0x1a9403188630101 0x34c06d87c70e72 0x11642da85b70d42) (w 0x180c07b803e804f 0x40410581450aca 0xbdc350879707ba 0x193c17782fb05f2)) (q (w 0x2a422c84f7004e 0x9e398889b04fa 0x1ea406280b71339 0x1aec367889b004e) (w 0x1e044bf87330e62 0x1f1c3f6801b04fa 0x6e4cf80250002 0x23941b8803708e9)))) (q (q (q (w 0x4b403a8cc30056 0x96080860300f2 0x15941ae40278f52 0x68419f83a30652) (w 0x148439987390e02 0x15143e3897f0812 0x1dac0a18ce0806f 0x1e5a029c56702e6)) (q (w 0x1a6c3738053006e 0x13ec2d885b70cfa 0xde27c87d509fa 0x1ae17b80550c9d) (w 0x1bc4fd80751999 0x29401384230292 0x267432787a905de 0x1e5c4bf87311136))) (q (q (w 0x1fb427b803700d6 0x13e43ea80010f8e 0x2fe200dc99f0036 0xfa013c7c700aa) (w 0xd4c12a85eb00c2 0x2b8c3d482ef00ca 0x7bc52b8651155a 0x1cc4380889b1206)) (q (w 0xde00087c70e66 0x1f5401b827d0065 0x14c000885d1ae6 0x9c3f685210b62) (w 0x1932013c0010036 0x43e3802700aa 0x284439840278036 0x280c4bf801b004e))))) (q (q (q (q (w 0x1f1a00dc0270002 0x344a740278002 0x1fca006c6ff0866 0x24200dc03d0036) (w 0x2284006403385b6 0x764076400d8812 0xc4c11c802b1aba 0x53c0c281a70302)) (q (w 0x33407180cb00fe 0x2bc69a8b151c02 0x52c42781510b12 0x6c2d085bf0a5e) (w 0x12a01bc99f0c32 0xb7c15888db019a 0x2ca41ab814f1736 0x161c057815101de))) (q (q (w 0x6c2d085bf0a5e 0x1ea444b8780807f 0x5d401f878d1832 0x16842df852f0b12) (w 0x188439986cf0036 0xde4cf803704fa 0xbfc01fc0d5133d 0x401b804b891a)) (q (w 0x3340a340378036 0x61c015801f017a 0xac415a80ab060a 0xc0410582df0922) (w 0x3cc5d080aa80a7 0x3bc02980c3015e 0x32470040538b42 0xb0c0578619045e)))) (q (q (q (w 0x16fc29784570b0e 0x14c3d4899f0b42 0xde01e80370036 0x1f54029c093133d) (w 0x1fcc00d803709f2 0x202c37f818280ab 0xbfc310889d0e66 0xb6c01b800100a6)) (q (w 0x6c2d08bdd0996 0x1ea43f9804300aa 0x147c0634053807a 0xbdc39987310e02) (w 0x267c06a848c80ab 0x10240f880550c42 0x1f1c3cb87810faa 0x1960b0856b09f2))) (q (q (w 0x1884398889b17f1 0x1fcc0b080650096 0x7e402a4065807a 0x18843e384090f2e) (w 0x1fcc0b3856b0096 0x40328053007a 0x1ea025c0370036 0x62401983c3108e)) (q (w 0x8d45a6827f17be 0x2f74265867f008e 0x186400d85a105b6 0x1024310804b0406) (w 0xf8c0974033806e 0x191c15c831b0536 0x11e26584d10956 0x11c218803f1041)))))))) (q (q (q (q (q (q (q (w 0x314328899d02ee 0x186404280330f52 0x157c39d86850d9e 0x1f1c20487311136) (w 0x1ccc450801b0b42 0x18c00080370c42 0x115c4cf40338002 0x12c019827b0ed6)) (q (w 0xce01e87f30036 0x267c2df80730049 0x9627b84f90faa 0x15943ea80d50f6d) (w 0x15ac2a285bd0482 0x1cc444d864d0e52 0x157c3d48025133e 0x9f431087311136))) (q (q (w 0x12ac52b403f8f8e 0x1b3c01f82f31592 0x1884398889b0e66 0x3201fc78104fa) (w 0x19e470b86ab004a 0x38dc19f827112a2 0x2ad42198431163a 0x102458180d9007e)) (q (w 0x22843e387810abe 0x1cc444d87330d76 0x6c2d0827d0c42 0x4019804b006e) (w 0xf400080630fe6 0x34cc05f8014801b 0xb6c10280f51062 0x1c0200ac0870c32)))) (q (q (q (w 0x3c20485211bea 0x99c00187988037 0x34310855b0ebe 0x9400d8732804b) (w 0x6e013800d0f52 0x14744e2882b0059 0x7e439987bb0e02 0x1eb401284090aca)) (q (w 0x400d87cb0f36 0x343348015001e 0x41838060802b 0x1f2200dc203001a) (w 0x159c2ad87650216 0x1072012c001001a 0x19a42b287a30082 0xc6a013c00d0132))) (q (q (w 0x45c40e81bf04fa 0xa441d086750b2e 0x22419f80ad0116 0x12c4257815f0402) (w 0x1a1404284310866 0x228437f87010c82 0x148439987310e76 0x13dc007802712fe)) (q (w 0x192404c87f50512 0x19a404384cb0002 0x5400d8025001a 0x1eec0208924804b) (w 0x19a404c80250aca 0x5600a801b001a 0x5600a80090019 0xf400a800100c5))))) (q (q (q (q (w 0x357400e8d26802b 0x19a4028401b95fe 0x1ccc6208700804b 0x5413e87810c42) (w 0x400686490fea 0xb2c11389a2804f 0x9e00680270a3a 0x85447181d70ec5)) (q (w 0x171c01280030222 0x3401386690596 0xe4cf800100c6 0x1d8a012c04d0439) (w 0x171c0858b5d0082 0x3400186690132 0xb60008a03004f 0x271409a8e170e01))) (q (q (w 0x3c20480090132 0x1ccc001800d002a 0xb413e80270c42 0x601e800100c6) (w 0x2e6a001c3fb03b9 0x29c018400d9426 0x3ac050802a802b 0x105c002402782ba)) (q (w 0x2a405d8026800b 0x26c51780ee804f 0x2e137800a8057 0x149429181a30049) (w 0x43f840258bf6 0x2c744318434805b 0xb4c2ff81f503ee 0x1ccc45088bd05aa)))) (q (q (q (w 0x2cc43ea40318c42 0x325c06a8031004a 0x1e04016882505a6 0x1ccc35d88bd1142) (w 0x1f1c031899f0c42 0x9601e817304fa 0x157c351853b0841 0x224c24a80028063)) (q (w 0x132c01d400384ea 0x224c0ad83bb07f6 0x116406a8275092a 0xde2b0878e8067) (w 0x16c0bb864b17f1 0xfe35385868077 0x16fc2f7803b0066 0x17c2c8852f08ae))) (q (q (w 0x22f444d804507e2 0x294c01287330e62 0x17ca01dc001005a 0xf541ff8109103e) (w 0x7742298cc3020e 0x224c0ad842d07f6 0x105c06a80971336 0x30843d440418002)) (q (w 0x13dc57f81e9183e 0x325c3058cc9085a 0x19c4cd88930082 0x217423f80d5012e) (w 0xb401d862100da 0xee3f98a53004a 0x2ea020c4950081 0xda4449842d0226)))))) (q (q (q (q (q (w 0x3b2023c2751336 0x1d4060830501ba 0xda025c20b0142 0xde31086810aca) (w 0x188439988bd1979 0x1974696404d90ba 0xd5c06f80eb00b2 0x29c047814f005e)) (q (w 0x5600a85bf0a5e 0x51c04d82b91be1 0x16445178a3301be 0x14bc2df800d002a) (w 0x1ccc01087a9009a 0x29c023885d0c42 0x325c0368a32801b 0x188434081bc802b))) (q (q (w 0x5422b878d00da 0x1e04022800d1b02 0x3a4200ac001004a 0x50c0258cc3021a) (w 0x8403680368043 0x86012800d009a 0xda017c03f0bdd 0x28c013403790ba)) (q (w 0xbc51780df006e 0x8429784570b7e 0xb4022800d002a 0x294c01d8781004a) (w 0x17a006c7f30002 0x1b0403640158012 0x1d1c340862110ba 0x3401285c7002a)))) (q (q (q (w 0x3ca006c02d14a6 0x267a00ac0e10b46 0x4022400d801a 0x600080188043) (w 0x3e200cc041008d 0x3401e402588ae 0x37c070801e801b 0x1a2c269862e804f)) (q (w 0x9f4005402f8b32 0x133c3e3400b801a 0x344034400d8c5e 0xee10b800a806f) (w 0x2c30d80e115f5 0x1ccc45e800c807f 0x1066648274801b 0x8941c2837f08a5))) (q (q (w 0x5241b181b10cae 0x115c42c872f15a2 0x2c30d852f0b7e 0x188439988bd1c76) (w 0x844cf804110ba 0xd40f38620808b 0x1144cf80d5008f 0x16fc01240458016)) (q (w 0x9342c88e3b0a5e 0x21743108733117a 0x96010899f008a 0x1d0444d8a4f0fe5) (w 0x944cd803309ee 0x1e0128007133e 0x3540058047133d 0x29ca003c007133e))))) (q (q (q (q (w 0x38ec2df85f103be 0x1a143c68021133e 0x9342c887a90e76 0x21743108733117a) (w 0x18a003c025000e 0x1a04310885d0082 0x1c04f824d0e8e 0x1882012c03b133e)) (q (w 0x13c285400d801a 0x188442e882b02ca 0x325c12687470d02 0x940038009133e) (w 0x325c00640258016 0x2c004800f006a 0x1e4cf8007004a 0x2c0a1827f0129))) (q (q (w 0x1e0038172804b 0x2a014c85d0051 0x16dc32740339b72 0x9f4003802c808b) (w 0x11e02b800a800f 0x132c2d884f70901 0x2bc07985ef00fa 0x1004003802b0b46)) (q (w 0x2c00382b9173a 0x2e742d181568097 0x1360c784910a6e 0x2cc2bf8047029d) (w 0x1f407385830b0a 0x314446b88db0632 0x814055804b08ba 0x13400580070056)))) (q (q (q (w 0x12e00580070056 0x13631088bf0775 0xa2017c031005d 0xb42014c79705ee) (w 0x1e6c3c98241084e 0x186c00540319136 0x14613f800a809f 0x2a029c2050015)) (q (w 0x8e40054055846a 0x16602e800a80af 0x2a02dc8d70015 0x382c005405d973a) (w 0x7600e800a80bf 0x2a01dc03b0239 0xd4005406188ba 0x18e046800a806b))) (q (q (w 0x2a032c2250015 0x97c005406981fe 0x1b619c800a80d7 0x2a037c29d0015) (w 0x140054073813a 0x2e00d800a800b 0x13c02980a70c1d 0x29c02780828037)) (q (w 0x76027801d004e 0xac402c80df10f5 0x54015805d003e 0x29c003805300be) (w 0x1845ef8072804f 0x29c00a802b00ba 0x1ba00ac04f00a6 0x14bc027841700d2))))))) (q (q (q (q (q (w 0x14c4074801c8057 0x14c00d800500d2 0x52002c417009e 0x4a00ac007004e) (w 0x1a4035853101d2 0x4e053804f0066 0xfc298805d0015 0x1a400d80411126)) (q (w 0x29c003804f000a 0x18c070805c800b 0x13c0288013136e 0xbe4022400b814e) (w 0x114c0da80648027 0x105c027834d0802 0x39c023401d892a 0x314402d83490632))) (q (q (w 0x17400f80bf0e8a 0x1c0298115003a 0x7624a8417009e 0x314402d88db01d5) (w 0x1ac00d401f80a6 0x17da00dc99f000e 0x15c22a838b02c6 0x330c00d845100aa)) (q (w 0x28cc15c801f0142 0x1c029802110ba 0x10c053804f133e 0x3940f581928037) (w 0x14541f98a3d01fa 0x8401c80490b96 0x330c002804f00a6 0x54005801f0142)))) (q (q (q (w 0xae44cf8007014e 0x132c00d80711466 0x2c0218c97000a 0x6e003899f002a) (w 0x10c00d885d0099 0x1c00a80050016 0xa403b4005933e 0x2e4cf80250086)) (q (w 0x5602180290fe5 0x132c4cf8003004a 0x2a001c00502e6 0x267c00380530056) (w 0x14340f5801c8017 0x267c012885d0032 0x94021800b009a 0x5cc0018005133e))) (q (q (w 0x5cc010804a8007 0x164cf807708ae 0x7c050817f01d1 0x1c054806706d2) (w 0x101a005c99f004a 0x1e1446c802303f6 0x1e44009842715d6 0x1f443e587c301e2)) (q (w 0x4e021899f0a8a 0xdc28181c50d2d 0xbdc484864f11b2 0x66419889b0062) (w 0x2d3c01d8b1d0a85 0x1e843fa85210a5a 0x4438680191002 0x135c16780170d16))))) (q (q (q (w 0x20cc352800b0026 0x2e438988bd1136 0x1cc439c84cb0572 0x25940268a330e66) (w 0x54c1be80250086 0x325c4cf8003006a 0x33a002c173000a 0x3543da84cf1042)) (q (w 0x259439988a1002a 0x267c001803508ae 0xbc3e5400b800a 0xb3c45e889b0fa2) (w 0x1ccc39884cf09aa 0x10c4b2804d1466 0x4664b899f006a 0x1ed4267827d0099))) (q (q (w 0x140058011004a 0xe4cf8003006a 0x15c1c0815916f9 0xae4036845500aa) (w 0x1ac0268a330996 0x195c0b2860f10ba 0x325c1d88053009e 0xc00480010086)) (q (w 0x32002c007133e 0x5ca005c99f006a 0x4021800b000a 0xc0078009192e) (w 0xf40168a53000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h50 h52 h58 h59 h61 h64 h76 h112 h114 h120 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u12 := (R (R (R Z4024 u48 48) u76 76) u112 112)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4161,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1235 57),(R u120 Z2049 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u12 Z550 12),Z1405,Z2225,Z3333⟩,⟨(R u65 Z824 65),Z1553,Z2401,Z3735⟩,⟨Z1034,Z1827,Z2739,(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨(R u7 Z295 7),Z1296,(R u121 Z2104 121),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z622,Z1456,(R (R Z2274 u76 76) u112 112),Z3390⟩,⟨Z873,Z1640,(R u57 (R u50 Z2493 50) 57),Z3824⟩,⟨(R u6 Z1073 6),Z1866,(R u120 Z2781 120),Z4076⟩⟩,⟨⟨(R u65 Z411 65),(R Z1345 u59 59),Z2156,(R Z3205 u125 125)⟩,⟨(R u70 Z670 70),(R u32 Z1485 32),(R Z2323 u125 125),Z3570⟩,⟨Z931,(R u50 Z1707 50),(R u52 (R u50 Z2554 50) 52),Z3873⟩,⟨(R u7 Z1124 7),(R u6 Z1912 6),(R u120 Z2834 120),Z4112⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1379,(R Z2193 u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z723 71),Z1525,Z2361,Z3629⟩,⟨Z985,Z1774,(R u52 Z2656 52),Z4034⟩,⟨(R u32 Z1168 32),(R u7 Z1977 7),(R u120 Z2887 120),(R (R Z4132 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1252 121),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z590,(R (R Z1424 u76 76) u96 96),(R u12 Z2232 12),Z3353⟩,⟨(R u65 Z832 65),Z1575,Z2421,Z3746⟩,⟨Z1041,Z1834,(R Z2748 u125 125),Z4061⟩⟩,⟨⟨(R u71 Z313 71),Z1303,Z2112,(R (R Z3102 u116 116) u123 123)⟩,⟨(R Z631 u69 69),Z1466,Z2278,Z3443⟩,⟨(R (R Z896 u66 66) u114 114),Z1661,(R u57 Z2502 57),Z3837⟩,⟨(R u70 Z1091 70),Z1881,Z2788,(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z424 12),Z1353,Z2162,Z3211⟩,⟨(R u70 Z677 70),(R u32 Z1492 32),(R Z2328 u125 125),Z3578⟩,⟨Z939,Z1721,Z2606,Z3877⟩,⟨(R u71 Z1139 71),(R u70 Z1938 70),(R u120 Z2838 120),Z4117⟩⟩,⟨⟨(R u12 Z480 12),(R u12 Z1383 12),Z2198,(R u120 Z3292 120)⟩,⟨(R u71 Z730 71),(R Z1530 u96 96),Z2372,Z3661⟩,⟨Z998,Z1780,(R u52 (R u50 Z2663 50) 52),Z4039⟩,⟨(R u120 Z1196 120),(R u71 Z1993 71),(R u120 Z2894 120),Z4139⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u121 Z1260 121),(R u57 Z2080 57),(R u121 Z2973 121)⟩,⟨(R Z602 u5 5),Z1434,(R u12 Z2239 12),Z3376⟩,⟨Z840,(R Z1581 u96 96),Z2427,Z3775⟩,⟨(R Z1051 u69 69),Z1843,Z2753,Z4066⟩⟩,⟨⟨(R u1 Z382 1),Z1316,(R Z2138 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z644 6),(R Z1477 u125 125),(R Z2299 u61 61),Z3491⟩,⟨Z907,(R u65 Z1679 65),(R u121 Z2528 121),Z3858⟩,⟨(R u70 Z1099 70),Z1889,Z2806,Z4088⟩⟩,⟨⟨(R u12 Z434 12),Z1365,Z2166,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),(R u32 Z1497 32),Z2336,Z3593⟩,⟨(R Z950 u67 67),(R (R Z1744 u66 66) u114 114),(R (R Z2641 u116 116) u123 123),Z3881⟩,⟨(R u71 Z1148 71),(R u70 Z1946 70),Z2843,Z4122⟩⟩,⟨⟨Z513,(R u32 Z1388 32),Z2211,Z3317⟩,⟨(R u32 (R u12 Z751 12) 32),(R u32 Z1535 32),(R Z2378 u112 112),Z3713⟩,⟨(R Z1002 u116 116),Z1789,(R Z2722 u61 61),Z4045⟩,⟨(R u57 Z1220 57),(R u71 Z2000 71),(R u120 (R Z2907 u116 116) 120),(R (R Z4145 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1291 u58 58),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨Z613,(R Z1451 u61 61),Z2257,Z3384⟩,⟨(R u50 Z860 50),(R Z1585 u96 96),(R Z2432 u112 112),Z3803⟩,⟨(R Z1056 u69 69),(R Z1850 u116 116),Z2761,Z4071⟩⟩,⟨⟨(R u65 Z402 65),Z1320,Z2147,Z3198⟩,⟨(R u6 Z653 6),Z1481,Z2306,Z3563⟩,⟨Z925,(R u65 Z1685 65),(R Z2537 u114 114),Z3863⟩,⟨Z1105,(R Z1900 u69 69),Z2823,Z4107⟩⟩,⟨⟨Z454,(R Z1374 u123 123),Z2170,Z3246⟩,⟨(R u7 Z703 7),Z1513,Z2348,Z3615⟩,⟨Z979,Z1763,(R Z2646 u123 123),Z3885⟩,⟨(R u71 Z1155 71),(R u70 Z1951 70),Z2847,Z4127⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u32 (R u12 Z1392 12) 32),(R Z2220 u123 123),Z3321⟩,⟨(R u1 Z798 1),(R u32 Z1543 32),Z2394,Z3719⟩,⟨Z1022,(R Z1797 u67 67),Z2730,Z4049⟩,⟨(R u57 Z1229 57),Z2005,(R u120 (R Z2911 u116 116) 120),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4165,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u121 Z1246 121),(R (R Z2059 u72 72) u112 112),(R u121 Z2932 121)⟩,⟨(R u12 Z551 12),Z1410,Z2226,Z3337⟩,⟨(R u65 Z826 65),Z1571,(R Z2404 u48 48),Z3737⟩,⟨Z1035,Z1829,Z2742,Z4057⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1298,(R u121 Z2106 121),Z3097⟩,⟨Z625,Z1457,(R (R Z2275 u76 76) u112 112),Z3432⟩,⟨Z876,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57),Z3830⟩,⟨(R u6 Z1076 6),Z1869,(R u120 Z2782 120),Z4078⟩⟩,⟨⟨(R u65 Z412 65),(R Z1346 u59 59),Z2158,(R Z3206 u125 125)⟩,⟨(R u70 Z673 70),Z1486,(R Z2325 u125 125),Z3572⟩,⟨Z933,(R u50 Z1710 50),(R (R u50 Z2566 50) u58 58),Z3874⟩,⟨(R u7 Z1126 7),(R u6 Z1923 6),(R u120 Z2835 120),Z4113⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u32 Z1380 32),(R Z2194 u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1526,Z2362,Z3632⟩,⟨Z988,Z1775,(R u52 Z2657 52),Z4036⟩,⟨(R u32 Z1174 32),(R u7 Z1978 7),(R u120 Z2888 120),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1255 121),(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨Z596,(R (R Z1426 u76 76) u96 96),(R u12 Z2233 12),Z3372⟩,⟨(R u65 Z834 65),Z1576,Z2422,Z3756⟩,⟨Z1043,Z1836,(R Z2750 u125 125),Z4062⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1307,Z2117,Z3158⟩,⟨(R u6 Z635 6),Z1468,Z2280,Z3445⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1670 65),(R u57 Z2503 57),Z3840⟩,⟨(R u70 Z1093 70),Z1883,(R u120 Z2793 120),Z4084⟩⟩,⟨⟨(R u12 Z425 12),Z1354,Z2163,Z3231⟩,⟨(R u70 Z679 70),(R u32 Z1493 32),Z2329,Z3579⟩,⟨Z942,Z1724,Z2632,Z3878⟩,⟨(R u71 Z1142 71),(R u70 Z1940 70),(R u120 Z2839 120),Z4118⟩⟩,⟨⟨(R u12 Z484 12),(R u12 Z1385 12),Z2201,(R u120 Z3295 120)⟩,⟨(R u71 Z732 71),(R Z1531 u96 96),Z2374,Z3707⟩,⟨(R Z999 u116 116),Z1783,Z2700,(R (R Z4040 u48 48) u112 112)⟩,⟨(R u120 Z1202 120),(R u71 Z1994 71),(R u120 Z2895 120),(R (R Z4141 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R u121 Z1261 121),(R u57 Z2081 57),(R u121 Z2975 121)⟩,⟨Z609,Z1440,(R u12 Z2243 12),Z3378⟩,⟨Z845,(R Z1582 u96 96),(R Z2429 u112 112),Z3776⟩,⟨(R Z1053 u69 69),(R Z1846 u116 116),(R u50 Z2758 50),Z4067⟩⟩,⟨⟨(R u1 Z386 1),Z1317,(R Z2140 u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z648 6),(R Z1478 u125 125),(R Z2300 u61 61),Z3505⟩,⟨Z913,(R u65 Z1681 65),(R u121 Z2529 121),Z3859⟩,⟨(R u70 Z1100 70),Z1890,Z2817,Z4089⟩⟩,⟨⟨(R u12 Z437 12),(R Z1370 u123 123),Z2167,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z695 7),Z1499,Z2337,Z3596⟩,⟨Z951,Z1746,(R (R Z2642 u116 116) u123 123),Z3882⟩,⟨(R u71 Z1150 71),(R u70 Z1947 70),Z2844,Z4123⟩⟩,⟨⟨Z516,(R u12 Z1389 12),Z2214,Z3318⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),(R u32 Z1538 32),(R Z2379 u112 112),Z3715⟩,⟨(R Z1003 u116 116),(R Z1794 u67 67),(R Z2725 u61 61),Z4046⟩,⟨(R u57 Z1223 57),(R u71 Z2002 71),(R u120 (R Z2908 u116 116) 120),(R (R Z4146 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1292 u58 58),(R u121 Z2098 121),(R u121 Z2982 121)⟩,⟨Z616,(R Z1452 u61 61),Z2263,Z3385⟩,⟨(R u50 Z863 50),(R (R u32 Z1609 32) u64 64),(R Z2433 u112 112),Z3805⟩,⟨(R u6 Z1060 6),(R Z1851 u116 116),Z2762,Z4072⟩⟩,⟨⟨(R u65 Z405 65),Z1321,Z2150,Z3199⟩,⟨(R u70 Z664 70),(R u32 Z1482 32),Z2307,Z3564⟩,⟨Z926,Z1687,(R u52 (R u50 Z2545 50) 52),Z3864⟩,⟨Z1110,(R Z1901 u69 69),Z2824,Z4108⟩⟩,⟨⟨Z457,Z1375,Z2183,Z3247⟩,⟨(R u7 Z704 7),Z1514,(R Z2351 u48 48),Z3616⟩,⟨Z980,(R Z1769 u3 3),(R u52 (R u50 Z2649 50) 52),Z3886⟩,⟨(R u71 Z1156 71),Z1952,Z2849,Z4129⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u32 Z1393 32),(R Z2221 u123 123),Z3323⟩,⟨(R u1 Z804 1),(R u32 Z1544 32),Z2396,Z3722⟩,⟨(R Z1027 u5 5),(R Z1798 u67 67),Z2732,Z4052⟩,⟨(R u57 Z1231 57),Z2038,(R u57 Z2926 57),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1249 121),Z2064,(R u121 Z2933 121)⟩,⟨(R u12 Z552 12),Z1416,(R u12 Z2227 12),Z3339⟩,⟨(R u65 Z828 65),Z1572,Z2419,Z3739⟩,⟨Z1037,Z1830,Z2745,Z4058⟩⟩,⟨⟨(R u71 Z311 71),Z1300,(R u121 Z2107 121),(R (R Z3099 u116 116) u123 123)⟩,⟨(R Z627 u69 69),Z1460,Z2276,Z3437⟩,⟨Z882,(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3833⟩,⟨(R u70 Z1086 70),(R Z1874 u5 5),(R u120 Z2783 120),Z4079⟩⟩,⟨⟨Z417,(R Z1347 u59 59),Z2160,(R Z3207 u125 125)⟩,⟨(R u70 Z674 70),Z1487,(R Z2326 u125 125),Z3574⟩,⟨Z935,(R Z1715 u2 2),Z2594,Z3875⟩,⟨(R u7 Z1129 7),(R u6 Z1925 6),(R u120 Z2836 120),Z4114⟩⟩,⟨⟨Z474,(R u32 (R u12 Z1381 12) 32),(R Z2195 u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z727 71),(R Z1528 u96 96),Z2363,Z3645⟩,⟨Z989,Z1777,(R u52 (R u50 Z2661 50) 52),Z4037⟩,⟨(R (R Z1186 u8 8) u56 56),(R u71 Z1988 71),(R u120 Z2889 120),Z4137⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1257 121),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨Z599,(R (R Z1427 u76 76) u96 96),Z2237,Z3373⟩,⟨(R u65 Z835 65),Z1578,Z2424,Z3757⟩,⟨Z1045,Z1838,(R Z2751 u125 125),Z4063⟩⟩,⟨⟨Z368,Z1308,Z2124,Z3178⟩,⟨(R u6 Z638 6),Z1471,Z2283,Z3446⟩,⟨Z898,(R u65 Z1673 65),(R u57 Z2506 57),Z3841⟩,⟨(R u70 Z1095 70),Z1884,(R u120 Z2794 120),Z4085⟩⟩,⟨⟨Z431,Z1356,Z2164,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z682,(R u32 Z1494 32),Z2334,Z3589⟩,⟨(R Z945 u67 67),Z1730,Z2633,Z3879⟩,⟨(R u71 Z1144 71),(R u70 Z1941 70),(R u120 Z2840 120),Z4120⟩⟩,⟨⟨Z493,(R u32 Z1386 32),Z2203,(R u120 Z3301 120)⟩,⟨Z735,(R Z1533 u96 96),(R Z2376 u112 112),Z3708⟩,⟨(R Z1000 u116 116),Z1784,Z2704,Z4042⟩,⟨(R (R Z1210 u72 72) u96 96),(R u71 Z1997 71),(R u120 Z2900 120),(R (R Z4142 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1263,(R u57 Z2083 57),(R u121 Z2976 121)⟩,⟨Z610,Z1449,Z2251,Z3380⟩,⟨(R u50 Z854 50),(R Z1583 u96 96),(R Z2430 u112 112),Z3778⟩,⟨(R Z1054 u69 69),(R Z1848 u116 116),(R u50 Z2759 50),Z4068⟩⟩,⟨⟨(R u65 Z396 65),Z1318,(R Z2141 u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),(R Z2302 u61 61),Z3524⟩,⟨Z916,(R u65 Z1682 65),(R u121 Z2531 121),Z3860⟩,⟨(R u70 Z1102 70),Z1892,Z2820,Z4102⟩⟩,⟨⟨Z440,(R Z1371 u123 123),Z2168,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z700 7),Z1500,Z2339,Z3613⟩,⟨(R u52 Z955 52),Z1754,(R (R Z2644 u116 116) u123 123),Z3883⟩,⟨(R u71 Z1152 71),(R u70 Z1949 70),Z2845,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z519,Z1390,(R Z2217 u123 123),Z3319⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R u32 Z1540 32),(R Z2381 u112 112),Z3716⟩,⟨Z1004,(R Z1795 u67 67),(R Z2726 u61 61),Z4047⟩,⟨(R u57 Z1225 57),(R u71 Z2003 71),(R u120 Z2909 120),Z4153⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1293 u58 58),(R u121 Z2100 121),(R Z2998 u114 114)⟩,⟨Z618,(R Z1453 u61 61),(R (R Z2271 u76 76) u112 112),Z3386⟩,⟨(R Z866 u2 2),(R (R u32 Z1610 32) u64 64),Z2488,Z3806⟩,⟨(R u6 Z1063 6),Z1852,(R u50 Z2770 50),Z4074⟩⟩,⟨⟨(R u65 Z408 65),Z1322,Z2154,Z3200⟩,⟨(R u70 Z667 70),(R u32 Z1483 32),Z2311,Z3566⟩,⟨Z928,Z1693,(R u50 Z2547 50),Z3866⟩,⟨(R u7 Z1118 7),(R Z1902 u69 69),(R Z2829 u56 56),Z4110⟩⟩,⟨⟨Z466,(R u32 Z1376 32),Z2185,Z3257⟩,⟨(R u71 Z717 71),Z1516,(R Z2353 u48 48),Z3619⟩,⟨Z982,(R Z1771 u3 3),(R u52 (R u50 Z2650 50) 52),Z4032⟩,⟨Z1158,Z1958,Z2850,Z4130⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R u32 (R u12 Z1394 12) 32),(R Z2222 u123 123),Z3328⟩,⟨(R u1 Z808 1),Z1547,Z2398,Z3724⟩,⟨Z1031,Z1799,Z2733,Z4053⟩,⟨(R u57 Z1232 57),(R u120 Z2040 120),(R u57 Z2927 57),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1251 121),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨Z580,(R (R Z1422 u76 76) u96 96),Z2231,Z3341⟩,⟨(R u65 Z830 65),Z1573,Z2420,Z3742⟩,⟨Z1039,Z1832,(R Z2747 u125 125),Z4060⟩⟩,⟨⟨(R u71 Z312 71),Z1301,(R u121 Z2109 121),(R (R Z3100 u116 116) u123 123)⟩,⟨(R Z628 u69 69),Z1465,Z2277,Z3441⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1659 1),(R u57 Z2499 57),Z3835⟩,⟨(R u70 Z1089 70),Z1880,Z2787,Z4080⟩⟩,⟨⟨Z421,Z1350,Z2161,(R Z3209 u125 125)⟩,⟨(R u70 Z676 70),Z1488,(R Z2327 u125 125),Z3575⟩,⟨Z937,Z1720,(R u52 Z2600 52),Z3876⟩,⟨(R u7 Z1130 7),(R u70 Z1935 70),(R u120 Z2837 120),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z477 12),(R u32 Z1382 32),(R Z2196 u59 59),Z3291⟩,⟨(R u71 Z729 71),(R Z1529 u96 96),Z2365,Z3651⟩,⟨Z994,Z1778,(R u52 (R u50 Z2662 50) 52),Z4038⟩,⟨(R u120 Z1193 120),(R u71 Z1991 71),(R u120 Z2893 120),Z4138⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R u121 Z1258 121),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R Z601 u5 5),Z1428,(R u12 Z2238 12),Z3375⟩,⟨(R u65 Z837 65),Z1579,Z2425,Z3763⟩,⟨Z1048,Z1840,(R Z2752 u125 125),Z4065⟩⟩,⟨⟨(R u1 Z373 1),Z1312,Z2135,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z642 6),(R Z1476 u125 125),(R Z2297 u61 61),Z3488⟩,⟨Z900,(R u65 Z1676 65),(R u121 Z2525 121),Z3854⟩,⟨(R u70 Z1097 70),Z1886,(R Z2804 u114 114),Z4087⟩⟩,⟨⟨(R u12 Z433 12),Z1360,Z2165,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R u32 Z1496 32),Z2335,Z3591⟩,⟨(R Z947 u67 67),(R (R Z1742 u66 66) u114 114),Z2639,Z3880⟩,⟨(R u71 Z1146 71),(R u70 Z1944 70),(R u120 Z2841 120),Z4121⟩⟩,⟨⟨Z512,(R u32 (R u12 Z1387 12) 32),Z2209,(R (R Z3313 u96 96) u112 112)⟩,⟨(R u32 (R u12 Z745 12) 32),Z1534,(R Z2377 u112 112),Z3710⟩,⟨(R Z1001 u116 116),Z1786,(R Z2721 u61 61),Z4043⟩,⟨Z1216,(R u71 Z1999 71),(R u120 (R Z2906 u116 116) 120),(R (R Z4144 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1269,(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨Z612,(R Z1450 u61 61),Z2252,Z3382⟩,⟨Z856,(R Z1584 u96 96),(R Z2431 u112 112),Z3801⟩,⟨(R Z1055 u69 69),(R Z1849 u116 116),(R u50 Z2760 50),(R (R Z4069 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z399 65),Z1319,(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),Z2304,Z3545⟩,⟨(R Z921 u3 3),(R u65 Z1684 65),(R u121 Z2532 121),Z3861⟩,⟨(R u70 Z1103 70),Z1895,Z2821,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z453,(R Z1372 u123 123),Z2169,Z3245⟩,⟨(R u7 Z701 7),Z1512,Z2346,Z3614⟩,⟨Z978,Z1760,(R (R Z2645 u116 116) u123 123),Z3884⟩,⟨(R u71 Z1153 71),(R u70 Z1950 70),Z2846,Z4126⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u12 Z1391 12),(R Z2219 u123 123),Z3320⟩,⟨Z792,(R u32 Z1541 32),Z2382,Z3718⟩,⟨Z1013,(R Z1796 u67 67),Z2729,Z4048⟩,⟨(R u57 Z1226 57),(R u71 Z2004 71),(R u120 (R Z2910 u116 116) 120),Z4155⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1295 u58 58),(R u121 Z2102 121),Z3052⟩,⟨Z619,(R Z1454 u61 61),(R (R Z2272 u76 76) u112 112),Z3388⟩,⟨Z872,(R (R u32 Z1613 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3823⟩,⟨(R u6 Z1067 6),Z1860,(R u50 Z2771 50),Z4075⟩⟩,⟨⟨(R u65 Z409 65),(R Z1344 u59 59),Z2155,Z3203⟩,⟨(R u70 Z668 70),(R u32 Z1484 32),Z2317,Z3569⟩,⟨Z929,(R u50 Z1701 50),(R u50 Z2548 50),Z3868⟩,⟨(R u7 Z1120 7),Z1905,(R u120 Z2833 120),Z4111⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u12 Z1378 12),(R Z2191 u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z720 71),Z1517,Z2360,Z3620⟩,⟨Z983,Z1773,(R u52 (R u50 Z2651 50) 52),Z4033⟩,⟨Z1163,(R u7 Z1974 7),Z2858,Z4131⟩⟩,⟨⟨(R u12 Z540 12),Z1403,Z2223,Z3331⟩,⟨(R u65 Z821 65),Z1552,Z2399,Z3733⟩,⟨Z1032,Z1826,Z2736,Z4054⟩,⟨(R u57 Z1234 57),(R u120 Z2043 120),(R u57 Z2928 57),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
