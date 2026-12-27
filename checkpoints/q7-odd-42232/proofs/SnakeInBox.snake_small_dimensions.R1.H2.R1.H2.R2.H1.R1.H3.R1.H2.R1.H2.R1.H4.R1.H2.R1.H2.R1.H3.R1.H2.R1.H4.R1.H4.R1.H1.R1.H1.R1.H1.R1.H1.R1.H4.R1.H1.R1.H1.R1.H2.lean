import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109964048269376) (lf 286739) (lf 286739)) (lf 3288703013) (lf 3837319124235667931144) (lf 61030211084331)) (node (lf 30238650327059) (lf 12416622757) (lf 14027448519) (lf 15638077617)) (node (lf 4093911069) (lf 279256166205636650) (lf 5973286937) (lf 3178761)) (node (lf 94569275629730) (lf 292768064666533920) (lf 69825364451415) (lf 3178861))) (node (node (node (lf 368669) (lf 138551887888456) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 58829979639883) (lf 130857655943338)) (node (lf 819742003801809042) (lf 101167352037526) (lf 14027432137) (lf 17249018073)) (node (lf 2214846487) (lf 33539064504349) (lf 1008925627905540248) (lf 3277077)) (node (lf 127004935774371) (lf 5570601027) (lf 123709622460577) (lf 123155503644696))) (node (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1053962173263995074) (lf 61030076833839)) (node (lf 101715631349897) (lf 31339638497305) (lf 50583441129492) (lf 8523726942)) (node (lf 53330676293661) (lf 139101174472891) (lf 6510321755) (lf 3195179)) (node (lf 3837174995301750308872) (lf 112163609419970) (lf 61029808365607) (lf 102266661453876))) (node (node (lf 3556941843) (lf 3557187619) (lf 14832771277) (lf 131407411994831)) (node (lf 102814874558611) (lf 136901614297241) (lf 14430027926) (lf 141304358772929)) (node (lf 2886000675) (lf 69823350956091) (lf 139103322218715) (lf 3162439)) (node (lf 102816082665643) (lf 118210990497987) (lf 66527500754985) (lf 1490998)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 119311039013063) (lf 61030076801067)) (node (lf 10256777031044749778962) (lf 34638441930775) (lf 16040714439) (lf 1153052362329948336)) (node (lf 6241624093) (lf 279255615845777434) (lf 66526963769369) (lf 3244301)) (node (lf 30239321546787) (lf 141300197728433) (lf 69825364418639) (lf 3285391))) (node (node (node (lf 1417373) (lf 126458199326806) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 113813212455107) (lf 1639370194860736556)) (node (lf 18143619768341) (lf 35737953558581) (lf 712787) (lf 1153058409375531192)) (node (lf 6375596059) (lf 35738221977645) (lf 423388948615282762) (lf 3162395)) (node (lf 100617059360931) (lf 6644359235) (lf 1153045214430625952) (lf 138548666662936))) (node (node (node (lf 1812127763) (lf 1917034) (lf 1812127763) (lf 1812127763)) (lf 1369129474381430828) (lf 7315497035) (lf 69826438291503)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 52232641470535) (lf 17181958382)) (node (lf 10625756967207516225564) (lf 139100906021021) (lf 8389369947) (lf 3309873)) (node (lf 101716705222821) (lf 1630279) (lf 468430992672604198) (lf 123157382692916))) (node (node (lf 3557007381) (lf 3691405331) (lf 15906611405) (lf 9372022478413690945710)) (node (lf 120407194820755) (lf 101716973658265) (lf 8120901719) (lf 17249018081)) (node (lf 11476967587) (lf 34638576148527) (lf 139103322218701) (lf 3162443)) (node (lf 129205167038635) (lf 127008023060679) (lf 15638257865) (lf 138550679928886)))) (node (node (node (node (lf 40134926082057) (lf 138551351017536) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 8560262142083443769540) (lf 495455339819909162)) (node (lf 118207768879251) (lf 279253966913945638) (lf 53331750395977) (lf 811059)) (node (lf 14832345243) (lf 103366643761306) (lf 123709622509721) (lf 3162383)) (node (lf 56628540153895) (lf 1153027620096901296) (lf 53332690051105) (lf 3219847))) (node (node (node (lf 385055) (lf 139652339056726) (lf 385055) (lf 385055)) (lf 7449468967) (lf 129206375243971) (lf 15906726061)) (node (lf 3246879176145877762056) (lf 35737953558569) (lf 6107619411) (lf 8389492796)) (node (lf 10805829787) (lf 68723839311901) (lf 423388398255423514) (lf 3178785)) (node (lf 819750800968704162) (lf 13624729795) (lf 6913024067) (lf 105564391079976))) (node (node (node (lf 10134659219) (lf 128658296356966) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 6241755205) (lf 16040943823)) (node (lf 50031738724379) (lf 101717107974313) (lf 423386749323591702) (lf 2089198)) (node (lf 106113677893785) (lf 139101174472877) (lf 8389402717) (lf 3277117)) (node (lf 8560118005452542083208) (lf 56630151028807) (lf 131407143297191) (lf 138550545711156))) (node (node (lf 85772108734610) (lf 1482805) (lf 6376005711) (lf 17248936113)) (node (lf 981871590655615122) (lf 136901614182553) (lf 53332287348761) (lf 9482770506747171569856)) (node (lf 29139809902627) (lf 69823216705567) (lf 53332690034775) (lf 3211601)) (node (lf 129205167022243) (lf 127008023109831) (lf 128108608430249) (lf 117660227125306)))) (node (node (node (node (lf 110512261243017) (lf 1638472) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 8560262142083443769480) (lf 130857723322570)) (node (lf 100615985488019) (lf 279253416822489110) (lf 14027448525) (lf 2039989)) (node (lf 12684861589) (lf 35738222026797) (lf 136904298930377) (lf 3293455)) (node (lf 10847144907794660253730) (lf 9445602263833815416992) (lf 436899747296051232) (lf 102264782405656))) (node (node (node (lf 1433759) (lf 139652607492186) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 129207314800843) (lf 16980484269)) (node (lf 119307280507029) (lf 66524279136281) (lf 6107586579) (lf 16980353213)) (node (lf 1318945) (lf 95509714830349899919622172) (lf 120960977551514) (lf 3162407)) (node (lf 26940786663433) (lf 5167947843) (lf 13060772241828601151522) (lf 1376296))) (node (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 12953460905) (lf 13758980293) (lf 16040911023)) (node (lf 10404368998033204142098) (lf 106115288719513) (lf 14497276102) (lf 141304358969569)) (node (lf 864779649745649816) (lf 9298023808194401697948) (lf 8389369933) (lf 3178821)) (node (lf 58827831894059) (lf 12027664488512367419458) (lf 1071984270166769830) (lf 109963377180726))) (node (node (lf 30238247673875) (lf 270246767524986900) (lf 6375989319) (lf 15906709681)) (node (lf 1946378261) (lf 34638710399027) (lf 6510288969) (lf 3219847)) (node (lf 95119098552483) (lf 1581121) (lf 53332690001951) (lf 3277151)) (node (lf 1417261) (lf 1035945575865442498) (lf 136904835670185) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 117660629778496) (lf 548883) (lf 548883)) (lf 4094042157) (lf 3837319128084159971336) (lf 59930565173323)) (node (lf 47832446984211) (lf 12148056213) (lf 16040730831) (lf 1153052362330144976)) (node (lf 6241394717) (lf 279256166205636634) (lf 8120901657) (lf 3227913)) (node (lf 98967590576290) (lf 292768064398032928) (lf 52232909938719) (lf 3195245))) (node (node (node (lf 630813) (lf 119861129461846) (lf 630813) (lf 630813)) (lf 1433647) (lf 58829979607107) (lf 1941613)) (node (lf 963857191877664914) (lf 101167352037526) (lf 15101206733) (lf 17249018041)) (node (lf 4228128799) (lf 68723570860085) (lf 1117012018962432152) (lf 3211543)) (node (lf 100617059377319) (lf 6644342851) (lf 1153045214430691536) (lf 1245208))) (node (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 1679437) (lf 69826438324303)) (node (lf 6789122479188201341064) (lf 66524279119913) (lf 48384015106068) (lf 8523726910)) (node (lf 53330676293657) (lf 103916399665325) (lf 68725987057755) (lf 3309867)) (node (lf 97318121824421) (lf 13423386818) (lf 61029808136231) (lf 105565196386356))) (node (node (lf 29139004497941) (lf 3557187603) (lf 15906513101) (lf 131407411994799)) (node (lf 120407060603027) (lf 106115288703145) (lf 1777753) (lf 17249050849)) (node (lf 3422871587) (lf 69823350956087) (lf 123709890977949) (lf 3211591)) (node (lf 129204361732267) (lf 127007083520195) (lf 57731273269289) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 128107132035269) (lf 58830516477995)) (node (lf 10256777044239291965458) (lf 34638307680295) (lf 1071971074416656582) (lf 1153052362061512880)) (node (lf 10805813403) (lf 12617998506) (lf 66526426767385) (lf 3260685)) (node (lf 56627600613411) (lf 141300197728417) (lf 69825364418591) (lf 3309935))) (node (node (node (lf 1679517) (lf 128657222615126) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 120410416455883) (lf 1639378441399271468)) (node (lf 3246879176145877778452) (lf 31339772813353) (lf 745555) (lf 2072701)) (node (lf 4228112407) (lf 35738221977629) (lf 423388948615282714) (lf 3195163)) (node (lf 127005338427555) (lf 5570650179) (lf 1153045214162190496) (lf 139648178307096))) (node (node (node (lf 3422740499) (lf 2031736) (lf 3422740499) (lf 3422740499)) (lf 106114751783085) (lf 5436448837) (lf 13503516619794991923246)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 47834326425623) (lf 17181958382)) (node (lf 106113677910169) (lf 106115557138605) (lf 6241869853) (lf 3195187)) (node (lf 101716705222793) (lf 47833655337027) (lf 495453140528185382) (lf 1474612))) (node (node (lf 10182836931263069331474) (lf 3959840803) (lf 8707854109071898132676) (lf 16040960209)) (node (lf 120409073901723) (lf 106115288604825) (lf 5973401625) (lf 17249018049)) (node (lf 11476983971) (lf 34638576148511) (lf 139103322218653) (lf 3195211)) (node (lf 102816082649251) (lf 118211393151171) (lf 15638257833) (lf 139650191573046)))) (node (node (node (node (lf 145138219417609) (lf 139650862661696) (lf 145138219417609) (lf 145138219417609)) (lf 15906218155) (lf 7969930299079227113608) (lf 486447590205374506)) (node (lf 100615985504407) (lf 279253966913945622) (lf 1513254010252525640) (lf 679987)) (node (lf 10805813397) (lf 12550750362) (lf 136903762043081) (lf 3211535)) (node (lf 56628540137507) (lf 1153027620096901280) (lf 436900847076180048) (lf 92369177608216))) (node (node (node (lf 647199) (lf 123159932829786) (lf 647199) (lf 647199)) (lf 7449600047) (lf 129207314784459) (lf 139104127639757)) (node (lf 88520954929301) (lf 35737953558553) (lf 5839151171) (lf 8389361724)) (node (lf 10805829783) (lf 68723570810925) (lf 121510733373595) (lf 3211553)) (node (lf 1035923583082487970) (lf 111063963566275) (lf 6913024035) (lf 117659019165736))) (node (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 7315497029) (lf 16040943791)) (node (lf 50031738740763) (lf 101717107974297) (lf 396364601467912214) (lf 17249067261)) (node (lf 123705863938201) (lf 139101174472861) (lf 6510321693) (lf 3244351)) (node (lf 8560118009301034123400) (lf 56630687899719) (lf 130857454854342) (lf 139650057355316))) (node (node (lf 98966516727957) (lf 33538661834773) (lf 7449747535) (lf 16040730801)) (node (lf 981886983952629915) (lf 9150418326558640242840) (lf 66526426882121) (lf 3162371)) (node (lf 29140078370853) (lf 69823216672815) (lf 69825498701915) (lf 3342673)) (node (lf 837765199746654370) (lf 963883583378350274) (lf 16712016073) (lf 119859250413626)))) (node (node (node (node (lf 11275534473) (lf 126457259802696) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 8560262142083443753096) (lf 130857723322538)) (node (lf 118208171532435) (lf 101717107859607) (lf 14027448521) (lf 2072757)) (node (lf 14832345237) (lf 35738222026781) (lf 123709622395033) (lf 3326223)) (node (lf 10847144912193109418018) (lf 1597507) (lf 123709890961617) (lf 105563317338136))) (node (node (node (lf 1695903) (lf 1835104) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 129207314768067) (lf 1135037413930401964)) (node (lf 101715631349911) (lf 35737953542185) (lf 6241804309) (lf 1153060608667254972)) (node (lf 53328528793625) (lf 106115557187765) (lf 120960977551514) (lf 3227943)) (node (lf 2066251531580122365960) (lf 5167980613) (lf 1892455) (lf 138549740404776))) (node (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 864788446912544936) (lf 14832738507) (lf 17114718415)) (node (lf 87421711769747) (lf 136902151184567) (lf 14497276054) (lf 141304358969537)) (node (lf 1008894837821505688) (lf 9298010295745849426076) (lf 8389369885) (lf 3195205)) (node (lf 58827831861283) (lf 12027736546106405347394) (lf 130857387475110) (lf 117659958689846))) (node (node (lf 30238650343447) (lf 252230719546621972) (lf 7449731143) (lf 17248919729)) (node (lf 4093878299) (lf 34638710399019) (lf 8120967257) (lf 3227907)) (node (lf 99517145063587) (lf 35738356260897) (lf 69825498701903) (lf 3318163)) (node (lf 3020251173) (lf 1646665) (lf 1117020816129196200) (lf 128655343566906))))) (node (node (node (node (node (lf 548899) (lf 119859653066816) (lf 548899) (lf 548899)) (lf 7315267629) (lf 3837319128084159954952) (lf 59930565173291)) (node (lf 47832447049751) (lf 846777897163456660) (lf 13893198023) (lf 1153052362330144944)) (node (lf 4093878293) (lf 279256166205571098) (lf 66526963769417) (lf 3178765)) (node (lf 98967590600869) (lf 292766964886405152) (lf 69825364451407) (lf 3309933))) (node (node (node (lf 630829) (lf 123159664394326) (lf 630829) (lf 630829)) (lf 4228259887) (lf 12175256455500821782594) (lf 68726792478797)) (node (lf 963870386419851410) (lf 12282282134) (lf 15101206729) (lf 16712016057)) (node (lf 6375612447) (lf 68723570860077) (lf 1117015867454455960) (lf 3227927)) (node (lf 127005338443943) (lf 5033746499) (lf 1013430876934635680) (lf 126454038577176))) (node (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 5167996997) (lf 69826438324271)) (node (lf 7969714099905612644488) (lf 66524279119897) (lf 50583441014804) (lf 8523595838)) (node (lf 10625612834976808796184) (lf 103916399665309) (lf 53332555816989) (lf 3178801)) (node (lf 101716168335525) (lf 13691822274) (lf 495453140528414790) (lf 109963242962996))) (node (node (lf 1946361877) (lf 3959873587) (lf 14832738501) (lf 140203773485231)) (node (lf 120409073885339) (lf 106115288703129) (lf 6510288983) (lf 17249050817)) (node (lf 6644129827) (lf 69823350956079) (lf 139103053766861) (lf 3227975)) (node (lf 102815948431523) (lf 118211393167559) (lf 66527500509225) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 128655746220096) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 128107668906181) (lf 495455339820105802)) (node (lf 87421443301523) (lf 34638307680279) (lf 1712209) (lf 1153051262549885104)) (node (lf 10537361557) (lf 12617998490) (lf 123709622509769) (lf 3293453)) (node (lf 30239724216359) (lf 141300197630113) (lf 105784551419033653416149022) (lf 3252619))) (node (node (node (lf 1679533) (lf 136353804124246) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 129206509478091) (lf 16980484331)) (node (lf 3246879172297385738248) (lf 31339772813337) (lf 680003) (lf 68726792364093)) (node (lf 6375596055) (lf 68723839311925) (lf 423388948615217178) (lf 3244315)) (node (lf 127005875298467) (lf 13356277955) (lf 9445746396616225063072) (lf 98967321215016))) (node (node (node (lf 5570224147) (lf 2064508) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 6241787981) (lf 16040943847)) (node (lf 7969822190145161560200) (lf 94298575369917379513745432) (lf 423386749323591750) (lf 2097407)) (node (lf 123705863954585) (lf 106115557138589) (lf 68725718605853) (lf 3178809)) (node (lf 6789194545579406164104) (lf 56629748359235) (lf 495452590436827174) (lf 126455917625396))) (node (node (lf 99516071190675) (lf 3959840787) (lf 1695823) (lf 17248936169)) (node (lf 120409073868947) (lf 136902151184553) (lf 53332287348809) (lf 141303956119745)) (node (lf 93469629776035) (lf 69823216705591) (lf 1135028616763637916) (lf 3342667)) (node (lf 129204361715875) (lf 127007486173379) (lf 136904835915977) (lf 105565599039546)))) (node (node (node (node (lf 145140366901257) (lf 117661166649416) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 8560226109437932765320) (lf 495454789460115498)) (node (lf 118208171548823) (lf 252231819058266134) (lf 1513262256791076940) (lf 6577340466)) (node (lf 12684894365) (lf 1548349) (lf 119311441666201) (lf 3244303)) (node (lf 56628540203047) (lf 1153027620096835744) (lf 436900847076180000) (lf 98966247473176))) (node (node (node (lf 647215) (lf 1785946) (lf 647215) (lf 647215)) (lf 11879702699) (lf 120410416439491) (lf 139104127639725)) (node (lf 84122774184073) (lf 66524816023607) (lf 5839151123) (lf 16980484317)) (node (lf 10671579287) (lf 68723570810909) (lf 14765744330) (lf 3277089)) (node (lf 1035927981531652258) (lf 1613893) (lf 7181459523) (lf 119858042454056))) (node (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 7315628109) (lf 17114718439)) (node (lf 50031738707987) (lf 136901614297269) (lf 423386749323493398) (lf 141304359002305)) (node (lf 123708011454621) (lf 7084401006900703232156) (lf 68725987057741) (lf 3277119)) (node (lf 8560118009301034107016) (lf 56630687883331) (lf 130857454854310) (lf 102266795671606))) (node (node (lf 1237015) (lf 33538661720085) (lf 6375989323) (lf 17248919785)) (node (lf 1286173) (lf 9150449853405299277976) (lf 48934106505241) (lf 3187075)) (node (lf 1315075283132653602) (lf 69823216672799) (lf 53332690034719) (lf 3342685)) (node (lf 1053937981860438178) (lf 1035941177416278210) (lf 16712016041) (lf 123157785346106)))) (node (node (node (node (lf 13423018121) (lf 128656283091016) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 1663051) (lf 1071986469458493610)) (node (lf 118209782145171) (lf 12349530278) (lf 15101206735) (lf 16913465524)) (node (lf 14832607389) (lf 68723839311931) (lf 136904298930329) (lf 3178773)) (node (lf 96218610196643) (lf 4765294659) (lf 123709890896033) (lf 109961363914776))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 981897982156300482) (lf 1957999)) (node (lf 119307817394327) (lf 35737953542169) (lf 6241689621) (lf 2089087)) (node (lf 35736342732825) (lf 106115557187757) (lf 14698496154) (lf 3309863)) (node (lf 3837174995301750325284) (lf 1459208065542299714) (lf 61029942616103) (lf 139649252048936))) (node (node (lf 1677893651) (lf 3691421747) (lf 15906480331) (lf 17114718383)) (node (lf 102815008792731) (lf 101717107875993) (lf 118761685827734) (lf 17249067233)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 105181121531399715726917660) (lf 3227973)) (node (lf 10994520702001000833058) (lf 12027736550504854511682) (lf 1908841) (lf 119858981978166))) (node (node (lf 47830836387863) (lf 270245118056103956) (lf 7449862223) (lf 15906513073)) (node (lf 6241361947) (lf 33539064487963) (lf 6510288921) (lf 3260675)) (node (lf 99517413499043) (lf 35738221944865) (lf 69825498701855) (lf 3342687)) (node (lf 4094009387) (lf 57729796874311) (lf 1925227) (lf 138550948364346))))) (node (node (node (node (node (lf 141841429446674) (lf 123158187999296) (lf 141841429446674) (lf 141841429446674)) (lf 4094009381) (lf 128106595147973) (lf 61030076801099)) (node (lf 10256632915856673923090) (lf 1499191) (lf 16040714443) (lf 1071986469257216176)) (node (lf 6241361941) (lf 270248416591036442) (lf 53332287234073) (lf 3195149)) (node (lf 1368103) (lf 106115557105825) (lf 69825364451359) (lf 3342701))) (node (node (node (lf 147339658756124) (lf 1753174) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 12175328513094859710530) (lf 68726792478765)) (node (lf 1253401) (lf 1515577) (lf 1008921229322191048) (lf 16711884985)) (node (lf 4228112411) (lf 68723570860061) (lf 1794139) (lf 3277079)) (node (lf 127005875314855) (lf 5570617411) (lf 1153045214430691488) (lf 136349643374616))) (node (node (node (lf 3422724115) (lf 1884262) (lf 3422724115) (lf 3422724115)) (lf 1369121227842879528) (lf 6241755211) (lf 69826438291535)) (node (lf 7969822190145161576596) (lf 66524816023593) (lf 1761367) (lf 69826371108926)) (node (lf 10625756950164884652056) (lf 139100906021037) (lf 6241869901) (lf 3211569)) (node (lf 101716705222823) (lf 13691846853) (lf 495453140528414758) (lf 117659824472116))) (node (node (lf 3556974613) (lf 3691405347) (lf 15906480325) (lf 140203773452463)) (node (lf 102815008776339) (lf 136902151184565) (lf 5973401673) (lf 141304224555201)) (node (lf 11208532131) (lf 69823350956063) (lf 139103053766813) (lf 3342663)) (node (lf 129204227498147) (lf 127007486189767) (lf 16712016103) (lf 136351656640566)))) (node (node (node (node (lf 13020446866) (lf 136352327729216) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 128107668971721) (lf 495455339820105770)) (node (lf 100615582834835) (lf 30239992635415) (lf 53331750412361) (lf 811091)) (node (lf 12684861595) (lf 103366643761306) (lf 136904298930391) (lf 3326221)) (node (lf 56628003282983) (lf 869298094524989600) (lf 1843297) (lf 3187075))) (node (node (node (lf 13691617436) (lf 138552827412566) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 120410282221763) (lf 15906726093)) (node (lf 3246879176145877778440) (lf 66524279136309) (lf 679955) (lf 8389492828)) (node (lf 6375858207) (lf 68723839311917) (lf 414381199000682522) (lf 3277083)) (node (lf 127005875364007) (lf 13624713411) (lf 7181492323) (lf 100066832859176))) (node (node (node (lf 3025491222364862709779) (lf 2080894) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702697) (lf 7315529805) (lf 17114718443)) (node (lf 1269787) (lf 106115288719541) (lf 3468384250458863616022) (lf 17181958382)) (node (lf 123708011454623) (lf 139101174472885) (lf 6510321741) (lf 3178813)) (node (lf 8560118009301034123428) (lf 47834058006599) (lf 128108608413863) (lf 128654940913716))) (node (node (lf 99516339658901) (lf 92484965266054652776169490) (lf 5436465223) (lf 16040927409)) (node (lf 837756402579759250) (lf 136902151184537) (lf 66526963769431) (lf 17248821441)) (node (lf 1351717) (lf 69823216705583) (lf 1135030266232406172) (lf 3178833)) (node (lf 129205167055019) (lf 127008023044291) (lf 136904835915945) (lf 109963645616186)))) (node (node (node (node (lf 145140367032329) (lf 123158724870216) (lf 145140367032329) (lf 145140367032329)) (lf 12685025453) (lf 8560262138234951729288) (lf 131407411765419)) (node (lf 118209782161559) (lf 279253966913847318) (lf 114912858317001) (lf 2072825)) (node (lf 14832378013) (lf 35738222026805) (lf 136903762043033) (lf 3260687)) (node (lf 10846928735012546469922) (lf 1153027619828400288) (lf 436900846807679008) (lf 100065759117336))) (node (node (node (lf 148439304618014) (lf 138553095848026) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 129206509461699) (lf 16980484301)) (node (lf 101715094462613) (lf 66524279136297) (lf 6107586627) (lf 16980484285)) (node (lf 87971601793174) (lf 95507501207548606221221916) (lf 14765744282) (lf 3227941)) (node (lf 1384489) (lf 4899512387) (lf 7181459491) (lf 123156577386536))) (node (node (node (lf 84672462880915) (lf 138554169589866) (lf 84672462880915) (lf 84672462880915)) (lf 12953460909) (lf 14027432139) (lf 16040911055)) (node (lf 10404224882845128286226) (lf 106115288719529) (lf 119311441649815) (lf 17249067257)) (node (lf 123708011454617) (lf 9298023808194401697964) (lf 68725987057693) (lf 3350935)) (node (lf 1400875) (lf 56630687948871) (lf 127558852591782) (lf 105565330604086))) (node (node (lf 17044108140563) (lf 270246767524986916) (lf 7449731147) (lf 15906709713)) (node (lf 2214830107) (lf 1531963) (lf 66526426882073) (lf 3195139)) (node (lf 1315079681447600162) (lf 96111964126363120197550110) (lf 69825498701911) (lf 3244383)) (node (lf 1053944579064430763) (lf 1035945575865450695) (lf 15638012073) (lf 1523770)))) (node (node (node (node (lf 13423149193) (lf 136352864600136) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 58829979623499) (lf 129758144315562)) (node (lf 118209782210711) (lf 12349530262) (lf 123709085556937) (lf 2039929)) (node (lf 1302559) (lf 33539064504365) (lf 136903761928345) (lf 3227925)) (node (lf 100616656707747) (lf 5033730115) (lf 141302345474209) (lf 117657945423896))) (node (node (node (lf 13825851550) (lf 128657893703776) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 1053955576194228418) (lf 69826438324327)) (node (lf 119309428007061) (lf 66524816023605) (lf 50583441129540) (lf 69826438225983)) (node (lf 53328528777241) (lf 106115557187741) (lf 1810525) (lf 3162411)) (node (lf 3837174995301750325256) (lf 112713432342723) (lf 61029808365639) (lf 100067638165556))) (node (node (lf 1946329107) (lf 3959857203) (lf 14027432133) (lf 140203773485287)) (node (lf 120407194837147) (lf 136901614297257) (lf 118761685827734) (lf 17249067201)) (node (lf 2885984291) (lf 35738356244535) (lf 123709890977997) (lf 3342661)) (node (lf 10994736874783114616866) (lf 113812943986883) (lf 66527500755017) (lf 123157516910646))) (node (node (lf 47832447000599) (lf 270246767524872212) (lf 14027448523) (lf 17248886993)) (node (lf 2214830101) (lf 34638576115755) (lf 8120901705) (lf 3350935)) (node (lf 99517413531813) (lf 292768064666533936) (lf 52232909938767) (lf 3309923)) (node (lf 7315234859) (lf 44535120453641) (lf 61030211084363) (lf 139650460008506))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217641684e51081 0x217e27d84e91049 0xb1c3d7485d90ba 0x25c26e48618fae) (w 0x2196389803690c7 0xdc37b87910e25 0x64c0ca8867800e 0x21ae21a83b290d3)) (q (w 0x1ac2436c3e909b1 0xdb4361486f865a 0x21ce19d830c90e3 0xba43ac4390a69) (w 0x20f2319c6350c66 0x1e3c38246358b92 0x21de00380270de6 0x10ec30f487980d2))) (q (q (w 0x1bce379800690f7 0x1c1a43ec6f500c2 0x1c4c37cc0270df2 0x1c1c3c8873290ff) (w 0xba440c027028e 0x117401748838866 0x221630d8621043e 0x221e1a48347005d)) (q (w 0xef2444c565005d 0xdc38886f50eb2 0x22360c882909117 0x14da447c07f0525) (w 0x20c434489181da 0x1b4c3644893810a 0x225e36b86c8912b 0xfa44cc64d0c41)))) (q (q (q (w 0xd2c017489b8cae 0x227e28685aa913b 0x12c42bf83d70999 0x1d963c687648aff) (w 0x1cea450c3e90bad 0xf442e2473b8f1a 0x22962a186b29147 0x74a453c351005d)) (q (w 0xc02454c2ed04b2 0x9641cc48ab862e 0x22be167829e915b 0x1382458c5730d89) (w 0x195436548b387de 0x22de18e86b2916b 0x1b0245cc259072d 0xc3245dc4cd08f6))) (q (q (w 0x1e4439548bd8682 0xdc06c87130e57 0x1b1423e86c2917f 0x1ca63c787289183) (w 0xba461c63f0b99 0x143426d48c58c72 0x11ce23986c0918f 0x1b1a464c57b0b2e)) (q (w 0x174a363c5850c86 0x15dc36248cb87d2 0x233e0d385d4919b 0x1a32462c6371189) (w 0x191c36048d18c6e 0x235634984c291a7 0x1c6a46bc3230605 0x1df437fc0370dfe))))) (q (q (q (q (w 0x1df6126838e8e37 0x22e2456c2e31159 0x11c423948d985c6 0x11ce1e985c488e3) (w 0xddc38b87890ea9 0xd8c3624755806e 0x225a46ec57711b7 0xd8c36148df8c9e)) (q (w 0x238e1b688cc91c3 0xa82472c5710b29 0x61c2ed48e7835a 0x23ae32b85d291d3) (w 0xa82476c3e509bd 0x6740e848ef833e 0xe42479c17b11e3 0x196444d48f584b2))) (q (q (w 0x23de1f385d29137 0x32a47cc51b0b55 0x1a2a47dc2eb02ae 0x222247ec48708fe) (w 0x4cc1ca48898ace 0x136c20484e091ff 0x240e00880b09203 0x196434549058582)) (q (w 0x242623283c4920f 0x174c2eb86590361 0xfa485c00d07de 0x196432b890d813e) (w 0xfbc48585d309c2 0xbc2b5863a921f 0xfc4475491188d2 0x244e16b829c91d7)))) (q (q (q (w 0x6ae32c81ab0ba9 0x74a453c353114d 0xa41ab4915834e 0x11641e2435786b2) (w 0x1e3c3b44359875e 0x1c643bd878a8ed3 0x9e2325c0370c96 0xcb4359478b80ce)) (q (w 0x24661e984cc922f 0x1302379c6f50de5 0x246e25486f580ce 0xa9248ec705004d) (w 0xc5c13b491f834e 0x9e2490c2bf04be 0x18fc470492380c6 0x183c2248424924b))) (q (q (w 0x8041c249278c2a 0x21fc01b4929840e 0x1bde3c886f690ff 0x4f609e80630155) (w 0x24ae25684af10ed 0xa4a496c1910b91 0x171a497c07f06be 0x15dc36049318c7e)) (q (w 0x24d631f85c49267 0x175a49bc43f0a79 0x6b42ed4939835a 0x24f631e86c09277) (w 0x9c21287690e09 0x1da625484c08e0b 0x171249fc2df0541 0x12a425f49418c7a)))))) (q (q (q (q (q (w 0x251603f84d09287 0x1aca4a3c1430b29 0x140c37a4949862a 0x25c16c80ca9297) (w 0x253e0c885c6929b 0x251a4a8c06704f5 0x14244a3495389fa 0x25061e4894092ab)) (q (w 0x25124abc3230d65 0x3b449b49598962 0x1b54366495b8016 0x25761e984d28dab) (w 0xa4238ac715006d 0x1b0a449c2931126 0x18f4361495f86c2 0x258e0d085d492c3))) (q (q (w 0x2c1f780a109c1 0x2c02a893692cb 0x259e03a84e0926f 0x1c9a4b4c25f04ed) (w 0xdc04387170f12 0xebe1d7843e92d7 0x1f52388c78f0e21 0x1a2a4b6c25f04ba)) (q (w 0x1a524b7c24f0cba 0xd7c14849718956 0x118c253497384ca 0x1fec18e880c88c7) (w 0x25de049829e92eb 0xd524bcc4e51285 0x25521aac02b005a 0xba4bdc5410ae6)))) (q (q (q (w 0x1a1a2b5c5690ad6 0x25f61f984810912 0xdd44bfc58b0d89 0x1acc08085949303) (w 0xf4c26a49838aae 0x261e0d682a4930b 0x1b0c4c4c3610fad 0xdb4181498b90e2)) (q (w 0x69c489498d84ca 0x26460d3829c931f 0x22123b0c78f0ec1 0x2216189830b021e) (w 0x264e37784a50d15 0x4da4cac10b0619 0x56a4cbc14f01d6 0xc2a4ccc1310216))) (q (q (w 0x15cc360499b83e2 0x267e31f86c0933b 0x26860c985b30b8d 0xc2a4d1c5430d5d) (w 0x6406149a582d6 0x26a60b48182934f 0x1d723adc7910eb5 0x1bdc003475d8f1a)) (q (w 0x26ae0aa83948def 0xba4d6c1a10305 0xe4c10c8469022e 0x168434649af8722) (w 0x39e073800e8b43 0x16044d8c4b10999 0x9c3bd870c9367 0x26d6073830c8e1b))))) (q (q (q (q (w 0x9e24dbc3b107e5 0x15f436249b9820e 0xa424dec3751377 0x9a4dfc2330462) (w 0x1abc19a83330aaa 0xcd435943338d62 0x7d24e1c5571383 0x1c4401b49c58426)) (q (w 0x271e0f4830a8e23 0x27263178631005d 0x194c4e5c651007d 0x273e25185a8939b) (w 0x9a4e8c1310619 0x1c1c19986270c4a 0x190c01b87130f22 0x42c1c943339386))) (q (q (w 0x1c4e0a7803e8e0f 0xe4a4e9c0eb0619 0x6406647138e26 0x275e28684d893ab) (w 0x10624ecc2ad111d 0x120c34649db8032 0x5441cc49dd8d0a 0x168c0ab852293bf)) (q (w 0x59c0da49e18b52 0x279600c80ca93c7 0x4742b7802d06b9 0x50c15e838093cf) (w 0xebe22c83ae93d3 0x25da4d4c20f1351 0x16bc46149eb85b2 0x4f615e813c9187)))) (q (q (q (w 0x1a4c2c4f31309 0x1bf400346fb8df6 0x1bf63858026800f 0x9a384c709004d) (w 0x1c5c01b40278e1e 0xde38c80368e17 0x16e2137c74b04dd 0x1e3c39c45b98efe)) (q (w 0x1c5e3c7873e8e1f 0x1daa38cc7910e81 0x1e443c147398f22 0x9be3c8826e8e7f) (w 0x1c7a381c78d0e05 0x1e34392471f8f1a 0x1cde3c687368e4b 0x1a37dc78d0df5))) (q (q (w 0x1e2437e40078f12 0x1c2e3c4870a8dfb 0x9a01bc77b006d 0xac444640278eae) (w 0x1882158c26506be 0x1e8a3a0c6190426 0xa523a5c7e105c2 0x1a542e484cb8996)) (q (w 0x1dae4ab87ca8eaf 0xa7a3bdc20d0c35 0x14243d1477f813a 0x19d430c45099076) (w 0xdb436247838cda 0x1fb446d87d48f13 0x1b143c489888f1b 0xd841b687d68f1f))))))) (q (q (q (q (q (q (w 0x1e363c7878c8f23 0x174a3c7c5af1261 0x272430c49318bd2 0x7c44e4861a9313) (w 0x8f411f816c93db 0xb2c00881c093df 0xae415b879293e3 0x1ebc165879693e7)) (q (w 0x1fc26a47af93e6 0x27d60f8888493e7 0x27de1af831d06fd 0x20e24fcc2650521) (w 0x27ee42288310ae2 0x27f62b985771045 0x27f441985811049 0xd8440449fb93f6))) (q (q (w 0x1f0a4ffc6c513fb 0x1eb2500c7b10586 0x280650082c7057e 0x1654464854f10fd) (w 0x219439c84269407 0x281e3958864940b 0x1cd40a280f70a55 0x164c2ca84710e16)) (q (w 0x209a07bc4ab0a82 0x282641a883b0ae2 0x282e0a286fd0e69 0x2132506c7250e29) (w 0x281c06b4a0f8d2e 0x284612f8694940f 0x284e41d84e5104d 0x285641385711069)))) (q (q (q (w 0x21fa50bc0d510ed 0x286e1b88a1986de 0xfca50ec481094d 0xdb41494a1f8912) (w 0x139427388169443 0x28960c8878e9447 0x7040df815d0335 0xc7c0b982768337)) (q (w 0x289e04b829e863f 0x219a514c4910b25 0x1a52515c18f0316 0x28be2da8a2d896e) (w 0x2ba518c09709b5 0x2062519c0110286 0x15cc41a4a358bca 0x28e61ce83dc946f))) (q (q (w 0x1bea51dc3610d89 0x13f437a4a3d8972 0x29062a78a28947f 0x28fa521c6971095) (w 0x24aa522c5410956 0x2132495c17102e6 0x291407b4a479486 0x1b141b0836f06e2)) (q (w 0xc7a07bc4fb106a 0x2926161831f84be 0x292e2a9854f0df1 0x213c5238a3701ed) (w 0x19342e940f79076 0x111423b8a18946f 0x14a436286c101a6 0x286625584bf0a56))))) (q (q (q (q (w 0x29362d885b310cd 0x22fa07bc0f70f95 0xb0c42548bf845a 0x29460088404949f) (w 0x112630784490c29 0x5d2529c011037d 0x1a413c41758e6e 0x295e12f832114ab)) (q (w 0x186a52cc4a909a1 0x11c42c94a5b83ce 0x1ccc3888a4b14bb 0x22fc1804a5f8e62) (w 0x295c13c80610606 0xc5c1b0825f0a4e 0x26fc506808894c3 0x29843614a638526))) (q (q (w 0x27fc2be857b06c2 0x12b41dc84be93ff 0x12bc03084c08773 0x27fe4ff880894c3) (w 0x292c1dc8a610df5 0x1c4438a8865123a 0x15f42bd836f14cb 0x13ec52b86c10d86)) (q (w 0xc54067830294cf 0x29ae35d853714d3 0x1c5406c822d0611 0x1e00386fb0e5e) (w 0x12fc536c3a30d29 0x298400384ad14df 0xc0413a84c2800f 0x192411685b90746)))) (q (q (q (w 0x1c3443286950c8a 0x97c2a78a4b1256 0x97c003817302e2 0x15f43618a5702e2) (w 0x1e27d86c50af6 0x16e213ac4fb14c9 0x1c3434a84c30746 0x190c2c9854f1256)) (q (w 0x19c13a847111a6 0xdbc5018a5f028a 0x299c00386bf06e2 0x5cc42584fb14ae) (w 0xde412f852702e2 0x89c11881bc800f 0x29961f0800e8b73 0x179439687030029))) (q (q (w 0x6ec18481bd01b2 0x8b6113822d0462 0x58400a82490375 0x3642cc83090922) (w 0x24743958a4b028a 0x219438087310e8a 0x15ec11682750e22 0x295c36186c50afa)) (q (w 0x9ec0338061063e 0x280a116c25f09f6 0x1cb627d8a5f028a 0x209c42388a11031) (w 0x7040c38a2b0bba 0x124400a82490376 0x247452581450b32 0x1438087310e8a)))))) (q (q (q (q (q (w 0x15dc13a871110ca 0xdc41b7872d0af6 0x9ec0308067045a 0x212c27d8a57063e) (w 0x27fc1bc87b9000e 0x1e34b825f0a4e 0x137200ac3f1007d 0x13820ddc51507d2)) (q (w 0x1a5c52741c1802a 0x1faa003c7b9000e 0x27a2116c81306be 0x1c4274491862e) (w 0x145c518400781ee 0x1cb60b581f281ef 0x1d1625684af0ded 0x1e41d80071099))) (q (q (w 0x1bda4f4c57714b1 0x19402e891d0772 0xee43a284c08773 0x13ec38888651496) (w 0x27fe3a284be8773 0x1bda501c5e91195 0x1c3e5405f80be 0x293e2bd8a5c800f)) (q (w 0xc1a52ec55112ad 0x1c5c2da80d903be 0x1c2437d86950e52 0x5c403084bb123a) (w 0x25a452b827908aa 0xc8c4ab86b11492 0x234a183c2c304be 0x162445d4a5f8b12)))) (q (q (q (w 0x299e52e883a9177 0x18240ef4007800e 0x29ce091859494e3 0x21da18fc31f0df1) (w 0x1e143144a7582e2 0x18140ef4a778e1a 0x155450585968c0b 0x282e2bd8a4f08e2)) (q (w 0x219253cc2570d19 0x1342505c6f91416 0x21a021c043096a 0x21e26a84cd009a) (w 0x1c22514c5551451 0x48c057417582ea 0x440574a7b8256 0x29fe388873094fb))) (q (q (w 0x150c4ab4a81828a 0x2a1622b84a69507 0x293c192844f10fd 0xdc435986af0b26) (w 0x3a543c6c506de 0x1c3e54a8981d2 0x28861328a20800f 0x11ee238847b0805)) (q (w 0x2a2e1b8836f10c9 0xc9435881ff0601 0x2a3e1d8800e951b 0x186a548c2c314ad) (w 0xc844914a9383ae 0xc5c181492384be 0x2a5e22a86f8952b 0x22fa190c3211371))))) (q (q (q (q (w 0xc0c18080610252 0x202245fc25f04f2 0x97c1904a998dca 0x2a6e071800e8643) (w 0x28e62018a390809 0x176a54ec1a90539 0x10ec0074a9f835e 0x1794008847a9543)) (q (w 0x16545278a8088f7 0x2a96068852a9547 0x2a92553c36d111d 0xfbc00745458a8a) (w 0x2aa616187b8954b 0x10fa555c6f71515 0x101c1e04aad890a 0x248c18f43c1875a))) (q (q (w 0x144c436431f8582 0x2abe25484cc9247 0x1e2a558c4b30999 0x5943024ab38582) (w 0x181653f814682cb 0x171a53fc4ab097d 0x28c255ac5b30316 0x2740074ab78a2a)) (q (w 0xfc54e800e9573 0x2af619386b29577 0x1a3c2664abf8aae 0x14344364ac18b8a) (w 0x2b1603384c29587 0x28c2043c4f3010d 0x151c25f4ac78a22 0x12ac37c8ac98776)))) (q (q (q (w 0x1c2c43287790b1a 0x3442a388768ef3 0x2b2e298852901aa 0x13a566c5af0d29) (w 0x12ac12f806101aa 0x3561a8856a809f 0x25360ab85111299 0x2b3e0ab82d90725)) (q (w 0x2b461d8848507e5 0x286238dc71b0b19 0x292454883070a92 0xc1a50cc36f06e2) (w 0xdc41b78a1b0b0a 0x1ac422a82c30642 0x1b0a183c9570646 0xfa190c3010c02))) (q (q (w 0xf6c269460187ca 0x57c0fd81de95a7 0x7ee2748a5883bf 0x2aa0efc1df0601) (w 0x1c8c399808b0292 0xe5433e85ac8e47 0x2b5e12b868895ab 0x2b5256cc4ab0a55)) (q (w 0x1b8c35d88c502aa 0xb644a587a295ab 0x20d412b84ab0722 0x2b5429f85610ad6) (w 0xd8437188090fc2 0x1d143914ad586da 0x140c530891b0982 0x1d14261472380ce)))))))) (q (q (q (q (q (q (q (w 0x2b6e50d8a8b08a2 0x1e8a56acad51099 0x2b3e40487e1159e 0x15ac56ec4a30b59) (w 0x1e8c1a888a702ae 0x1e2c1b086e31012 0x2b7e12f82c3062a 0x16b406684a5003d)) (q (w 0x85c1ad811d0232 0x3360ab82d9072e 0x1fa440887a90dde 0x2b5418a878b15be) (w 0xdb412f82f70586 0x466003884b06c2 0x18421adc581104d 0x212432186c108ea))) (q (q (w 0x2b6c35d86230c5a 0xbec0b887230a7e 0x2b3c033878b04f6 0x163c1618a491522) (w 0xd841b6837104be 0x1c8e42586e309c6 0x21320cdc2490335 0x15ac4e742498e46)) (q (w 0x1e8c1a888a702ae 0xb0c13c80671012 0x1b8c18a836104be 0xf2c55547239096) (w 0x1d452c84d30b12 0x208441780c30952 0x14440ab82d9003e 0x1e2c03087a90a36)))) (q (q (q (w 0x9dc13c817100b2 0x1fa440888590586 0x138c12483150e46 0xdb412f80070232) (w 0x20b208cca0f06c2 0x1752124c50b09ea 0x97c55943cb8c9a 0x2b3a410c3230e47)) (q (w 0x1c41088090dde 0x216608c836106da 0x462507c58511a5 0x3343d14a919042) (w 0x1bbc1b687e11522 0x464355885906ae 0x2862066c00705ee 0x212c2718a49060e))) (q (q (w 0x9e2066c119019a 0x74202dc05b04c6 0xa5208cc1a705be 0x2192183c293045e) (w 0x2821abc479025e 0x1b843664859826a 0x2a4619182789433 0x16c403c807b10d1)) (q (w 0x2aae34a82930522 0xba56ac6f906ad 0x14dc29e811d08b6 0x8a40b081dc95b7) (w 0xc34108831283bb 0x8a6275891a8423 0x106248dc3ad07f1 0x13ac5624adf894a))))) (q (q (q (q (w 0xf5c4334ae18952 0x17cc20d43d787aa 0xac014863a95c7 0xa5404186fa95cb) (w 0x2512573c1910b62 0x1b32574c4e50952 0x18b430c46db8db6 0x2bb6254891895d7)) (q (w 0x1662577c4eb1289 0x280a09fc493027e 0xd8c1484af18c9a 0x2bd60f7861a95e7) (w 0x2bde1b989bf0d85 0x1ac257cc1a30545 0x145426d4afb8646 0x424082876895fb))) (q (q (w 0x112c226894295ff 0xe0c080837e889b 0x2c0e27487689603 0x1e2a582c4ab0981) (w 0xdc44dd4b07858a 0x2c2e19d830a9613 0x2a42586c3410615 0x185c1894b0f80ce)) (q (w 0xcda30bc0eb0a7a 0x1342588c6fd0ea2 0x15e45394b13810a 0x2c561cf842494e7) (w 0x1d4247ac6e511e9 0x33c18647518dfa 0x2c662b9852b162f 0x2c6e1ba807b0525)))) (q (q (q (w 0x1b1258ec04501ad 0x2c7e1ba8293025a 0x1aa2590c6430e21 0x1e2a591c6eb0be6) (w 0xf3c2664b25865a 0xcac52a4b278b12 0x29560b98a748657 0x236a53ac32d06fd)) (q (w 0x7bc1894b298b02 0x2cb611d861a9657 0xdfa597c4790b89 0x80619482770402) (w 0x2cc625585490981 0x21da599c5490d65 0x11bc24a4877876e 0x9a42578694966b))) (q (q (w 0x1b2e36f86ca966f 0x19b6368866d0d99 0x48e09181250d89 0x134208cc5ef0231) (w 0x1b3259cc4b10ae2 0x160436246d38da6 0x2cf61b3887e9677 0x186a009c7010025)) (q (w 0x11c424a47018c7a 0x2ae0a180aa967f 0x13425a0c49d0d05 0x9043434b438b02) (w 0x18fc3614b45891a 0x2d0e2588b42968f 0x2cb60d9823f1659 0x1aca5a4c09f0549)))))) (q (q (q (q (q (w 0x233a5a5c3310a9a 0x4d40514b4d8bd6 0x294459a8400969f 0x198c57a4a518022) (w 0x2cd62fa86a895eb 0x2c8a5a8c09f053d 0x11e42684b538a32 0x17a420a4b5589a6)) (q (w 0x15dc2c94b57894a 0x2d6e08b815a96b3 0x2ac25aec5810d81 0x154c2ca4ab1873a) (w 0xaa414841418282 0x18f447442a984ba 0x23a61b688710522 0x16b25afc45314ed))) (q (q (w 0x21925b0c4a50dde 0x1b0c4608123044e 0x1b9412c868c96c7 0x2d9e0d285d496cb) (w 0x3f45034b698bd6 0x281e2988529024e 0x28f25b5c6570915 0x47401744b7896e)) (q (w 0xd140174a3d88d2 0x7c430f4b6d8686 0x132e34984ca96df 0x1f525b8c2590d09) (w 0x70c1c74b73863a 0xc340b5810b0302 0xb3c142829d0616 0x4344394b758052)))) (q (q (q (w 0x1cf40cb4b7596ea 0x246c20d4b77806e 0x26940d84b798832 0x2df6279891896f7) (w 0xc425bfc5510d5d 0x8141bf4b8181da 0x1e2c03388d49707 0x10ec29a42c5858a)) (q (w 0x2e16197837e91ab 0x1b0a5c3c31d0d61 0xdcc3614b898c92 0x2e3615a82969717) (w 0x2e3e2ac83bb097d 0xcbc35882050709 0x2e4e2ad86b29723 0x4ac2684b958662))) (q (q (w 0x40c1c04b978d8a 0x2e6e1d883f49733 0x6025cec57311b5 0x13944f44b9f82ce) (w 0x1154227859893d3 0x81410583849743 0x2b8c48d8418870b 0x276612e89d89237)) (q (w 0xa725d1c00d07e5 0x7c430d4ba5833e 0x2ea60b48180974f 0x2eae10382030379) (w 0x9e25d6c57b11a5 0xa825d7c067055a 0x164a5d8c09705a6 0x27e25d9c5730a86))))) (q (q (q (q (w 0x15443594bb586da 0x2d3e02a8b4e976f 0x216247bc8f7007d 0x12145cd485980aa) (w 0x1cb611d872c9737 0x2be20b2c1ff02c9 0x19645b44af985ae 0x24d62d7893496d3)) (q (w 0x29024f8c5e513e1 0xaf45924a4189f2 0x2ee612f8b0e964b 0xb12548c25f1521) (w 0x6dc06642c58a06 0x2b2e2558aca819b 0x23a2066c2710199 0x27c26d48e984ca))) (q (q (w 0x2ef611f803e9777 0x7525dfc01903a5 0x1b643664bc18032 0x106422f83c48db3) (w 0x2f0e1fc83c5882e 0xe4a5e2c3e509b1 0x12a434a4bc785de 0x22160f788849793)) (q (w 0x2ae03382bd0155 0x136a5e5c1a30539 0x11942b74bcd812a 0xd6429e85350222) (w 0x2f46230856e979f 0x2f4e2a885491065 0x1f2c5eac9171011 0x2f6602a80ee97af)))) (q (q (q (w 0x15ba5edc9570fed 0x116c21f40298052 0x1f0413287be97bb 0x2f8634c87ca97bf) (w 0x2b8c20c83ad1211 0xbbc176801b17c7 0x129428c8b230b46 0x11dc3254be58be6)) (q (w 0x1b1436085290466 0x2fa60d785d497cf 0x7425f5c50f09b1 0x68c4894bed8342) (w 0x2fbe106825a9227 0x2a125f8c08d001d 0x2a16341847f88fe 0x72e48d81cb0035))) (q (q (w 0x1aea04dc09b001d 0x95c251856b114e 0x15aa48dc6850d06 0x1a525f9c6b515ae) (w 0x95c1cc4bf584ca 0x2fe62fb868c97ef 0x2c725fdc65b0d91 0x2c7629785290252)) (q (w 0x2dc25fec1570b55 0x17dc5df4bff8dde 0x300631f87ce977f 0x1be2601c0e50621) (w 0x15243574c05820a 0xfc424e8b6a980f 0x2f6609a8bd896d7 0xa92333c6670da1))))))) (q (q (q (q (q (q (w 0x17c44504c09813a 0x302e2f785d49143 0x30362b180df0a6d 0x10de006843703e9) (w 0x2cd2607c5630a6d 0x7ca59ac2ed0dd6 0x304630f8619047a 0x1b32609c11117b1)) (q (w 0xaf402d4c158dba 0x305e16e8a2680b7 0x176260cc21b0305 0x306e2f4865707ce) (w 0x7a460ec0e5005d 0x21a260fc30b061a 0x212a610c4ad095e 0x82c5884c2397c2))) (q (q (w 0x1ee42f08846984b 0x187c11e89ca984f 0x794185461f8c32 0x2e0e1058b829397) (w 0x30a636188c10c95 0x30ae19f833d005d 0xfa33fc67f0b4d 0x287c2eb41ed83da)) (q (w 0xd1c4e34a1f8baa 0x2d8c0818a96985b 0xe044378917040a 0x220a102c32d14ea) (w 0x220e29b853501ca 0x61c0c88bb10fc1 0x22761a6889c952f 0xa82297c5490a5d)))) (q (q (q (w 0x12a426942a1834e 0x2c82617c4e916c7 0x93c3434b218c8a 0x30ce0c082849863) (w 0x23da61ac48107e5 0x2b261bc5d5035e 0xeca61cc2cb0022 0x30ee214848b08be)) (q (w 0x26420e0c1af0381 0x10ec6084c3d85a2 0x310632a86ca987f 0x1a2c341821904b5) (w 0x311644d85da9887 0x311e28184ff0f39 0x22520e6c24d0399 0xb6415148958cba))) (q (q (w 0x1ca406b42a3812e 0x28d651a87b89893 0x285a625c08f05e9 0x25401f40d181a2) (w 0x136426d83f1142f 0x313e0bf8284989b 0x133232fc65f0da1 0x3146258857109de)) (q (w 0x2fb247cc4a511f1 0x115c1d94bed82f6 0x31561df841518a7 0x315e12c85eb03a5) (w 0x171a56ec6ef15b9 0x2ff262cc18f0c82 0x2db46014c5b8dde 0x186c31789c91807))))) (q (q (q (q (w 0xbc219898898bb 0x3186234861898bf 0x3092631c20b10fd 0xdcc5264c65889e) (w 0xba526caab0d2a 0x154440343498692 0x20ea555c86f0d5e 0xd6429a4c678aa2)) (q (w 0x31ae254882698d3 0x209c636c5771075 0x21242d7884698df 0x20f42bb882898e3) (w 0x20bc2bb8842907b 0x18fc4234c7390b6 0x31de3618c759092 0x211c40c83d31269))) (q (q (w 0x1aba63cc849104e 0x12a43f84c7b98ce 0x31fe2d785c698fb 0x3ba46bc25f11ad) (w 0x1c3fb40ef821a 0x32065c38812821b 0x2122641c6ef0d11 0x7ac0b64c85968e)) (q (w 0x322612f87ca990f 0x322e404832d0f95 0x101e20383ad0785 0x20ea646c4ff1039) (w 0x1a640864c8f89f6 0x14e02980ee9923 0x3a077c6e50d11 0x13e44124c9381da)))) (q (q (q (w 0x215c31f885289f3 0x28e02a80a2992b 0x325e3e582af0fc1 0x1f32028c051001d) (w 0x1bc43444c019802 0x2a5612f8a949933 0x21625bec4a916f9 0x326e27084d90a2e)) (q (w 0x32763f082b90f45 0x327e29a8439007d 0x328625484e9097d 0x209a651c25701dd) (w 0x15c0074ca58aee 0x1fdc45b8808994f 0xc8c18e87c29953 0x2ff63708bfc9957))) (q (q (w 0x32b628184e90f3d 0x32be3f8807f0f31 0xba658c4a9105d 0xadc4464cb38ac6) (w 0x32d649987f0911b 0x32de4138ca11095 0x32a265cc4650a69 0xd844064cbb8a7e)) (q (w 0xd844084cbd8ff6 0x27f43fb4cbf8ffa 0x103420585a293fb 0x1ff41b687e88817) (w 0x330e63a86c09983 0x142442084fd0f4d 0x31ae63584c29083 0xa9255dc77f1575)))))) (q (q (q (q (q (w 0x9446414cc5835e 0x13cc3ce4cc78cb2 0x1a6c0864cc98f3e 0x25b64b68bde9997) (w 0x2f7e0178a5b001d 0x204c4018933100d 0xa74625800e999b 0x38c29b4c4b854a)) (q (w 0x37c0748bde999f 0x33460048c1097bf 0x2d82669c1ed0c35 0xd8c3ea4cd5829e) (w 0x319c4264cd78fda 0x336e65587f699b3 0xa7415282dd0145 0x186a051c03f0346))) (q (q (w 0x5e40b64cdd83c6 0x1fe43c487e299bf 0x338e51d87f699c3 0x1fdc672c8710fc1) (w 0x18f4674c84f19cf 0x33b604183d699d7 0xe441ca82eb1331 0x33c62a8882499df)) (q (w 0x33ce3ec89190fc5 0x1e9a383c10f0e0d 0x32b6656882d09d6 0x1e9641489450f49) (w 0x33d63fa85770fe1 0x88267bc1ed02d9 0x33e60f1824b8496 0x33344af8cb50fe9)))) (q (q (q (w 0x333609a8538996b 0x202a67dc3630fd9 0x1fd267ec7f906c2 0x1ffa67fc7fd0aa2) (w 0x18fc67e422d845a 0x205265ec6c5197a 0x926664824909ee 0x2de14e80b70549)) (q (w 0x1f0a664c681072d 0x33c44174d0192be 0x288c27c881499e3 0x288e2a8884c89f3) (w 0x339a681c1af0539 0x2dbc0074d0598ea 0x321e643803e9a0f 0x212c41384e918d5))) (q (q (w 0x3426274882898d7 0x321a685c0eb0a71 0xfa643c03f0352 0xd8c4044d0d95ea) (w 0x31da688c7e11a1f 0x344e3f0880906c6 0x1f6268ac1f10625 0x200640d8801124a)) (q (w 0x202e40583630fc5 0x1f8240dc6ef13c1 0x344c42749e184ba 0x34660f2816c9a2f) (w 0x346e3f283631019 0x14d429b84591839 0x347663c884e983b 0x18fc40688db0fc9))))) (q (q (q (q (w 0x34860f0830a9a3f 0x2062691cc670d65 0xadc3d84d2589fe 0x205a430c861056a) (w 0x2df44134d2789fe 0x1f825bec8471032 0x92a694c80911b6 0xc54358424b83c2)) (q (w 0x8ec11e85da9a57 0x32f665e86c09a5b 0x1b0233fc67f0b49 0x14043d14d1f9a3e) (w 0x9441ca4d2f9032 0x30ac125802e9a63 0xc2c11a83908497 0x20fe2a8883e9a67))) (q (q (w 0xc3a69ac5510fbd 0x17cc1e34d379856 0x95c61582209a73 0x34f618e87fe9a77) (w 0x8b269fc59d0729 0xf0426c47918f22 0x31a423283c7081a 0x31a429f83b5196e)) (q (w 0xf0663484651a72 0x103626c851112c9 0x259601f80eb0a79 0x2592634c89d0441) (w 0x7940f0800f07d6 0xc320f2c53d01da 0x13ec6934cb796da 0xa601680289a4f)))) (q (q (q (w 0x246269cc2a30a49 0x194430c4d4189ce 0x194c4424d438872 0x303c1088c5e910b) (w 0x221401f80eb0c2e 0x144462d4c0f9a86 0x32ce2af8cb29a8b 0x169a6a3c63d14b5)) (q (w 0xc32207c5a9081e 0x269468c4adb95b6 0x32cc2074d19867a 0x352e1088ada9a93) (w 0x32cc08e845b0add 0x2244108830d0a7a 0x10bc0174d4d81da 0x353e29b853501ca))) (q (q (w 0x3a6a8ccb31a4d 0x84c1854d538766 0xbec2248a1a8427 0x125217dc325064e) (w 0x100620084030896 0x1e52092c125015d 0xc026aac2c30596 0x2dda6abc32304be)) (q (w 0x172c1b783710b66 0x35661e986c308e6 0x1c02092c12d0249 0x1c0618086c303ae) (w 0x100637f87730801 0xc8c57d86230e01 0x356e047800e8e03 0x1fea680cd010f81))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a6aec7f90c7e 0x14923c9c2c70592 0x22741c84d5f8b1e 0xb3c25186811ac3) (w 0x1d40574d638dde 0x24d41ea8a2a9acb 0x98c45d858b0f1e 0x2f2425484e90d82)) (q (w 0x18fc3dc87cb104e 0x2b5c65985a29457 0x359e37784a50a1a 0x11e409780cd0ea9) (w 0x145417a4d69968e 0x344c51584d9053a 0xf243c7818718e2 0x77430a4a2b926a))) (q (q (w 0x17ec2ee8a2a9ad7 0x31645128d689457 0x1ee43e586c1126a 0x97434a4d698c7e) (w 0x28ac1bc8d689adb 0x168a515cc710bba 0x5626b4c4a50a1a 0x146c6b7c1310216)) (q (w 0x28ae51588469ae3 0x21226b9c3410d75 0x15641de4a2b9456 0x131c5818c6b1aeb) (w 0x2134001804707b2 0xbe45db871a9607 0x1d94581826f07ae 0x1d6c3a287150d2a)))) (q (q (q (w 0x2d1c23c8357025e 0x24d462c8a25156a 0x213431f8c710d82 0xbe60ab88f884df) (w 0xfec1374b038dde 0x17ec2ee852704e2 0x28ac34d87b91456 0x13241d383d884df)) (q (w 0x1ce43b143a788f2 0x11241d283d9084a 0x9be1378846884b 0x140c583d90b91) (w 0x112657f86b28317 0x219437c84c98ab6 0x137a3b1c58b09d2 0x172414b83c900ea))) (q (q (w 0x2e5459e4a2b8322 0x2a1c61286b2967b 0x13ec5bf85511306 0x2ea61078ba8976f) (w 0x219424981230b2d 0x31ae01386f90ee6 0x32ca137c26f1091 0x14346b385a30c62)) (q (w 0x2e4a6b3c6ef094a 0x35d42614b93866a 0xf5434a80470ed2 0x1d6c3a284e907ae) (w 0x63c23c83570e36 0x4bc55a85c70b8a 0x114c35743d58d7e 0x1d8c2ac89430eb7))))) (q (q (q (q (w 0x6e4092476389d2 0x1e8c1e485030b92 0xe0c3f08ac709b2 0x359c0918a2b1012) (w 0x149c413871b0a1a 0x192431e88c10b1e 0x9145c24a2b8d86 0xbc219846a848b)) (q (w 0x352420581551392 0x32cc12288090dde 0x1294515876303f2 0xf5436186491182) (w 0x149c2ee83fb0b1e 0x1e8c28d8c5a87ab 0xf5416382cb1012 0xee43d143d5894a))) (q (q (w 0x2ad42e3818f152e 0x62c22989fe8773 0x21943c287650c52 0xee432480370e2a) (w 0x13ec5bf86b30416 0x31bc2bb857b0afa 0x17741ea883b18ce 0x2e420c5c5fd07f6)) (q (w 0x146c62d8809058e 0x130c02e87a3028e 0x1cd40108025077a 0x13a43b1875d0df6) (w 0xfec38d87150e16 0x3172010c4a50b1e 0x1fdc04e800f03da 0xc7426d83e507c2)))) (q (q (q (w 0x1f84163838109b2 0x14346b382991012 0x1b0c413863d0b82 0x48c097858b025a) (w 0x33da012c691023e 0xf84007809f0502 0x136460484db053a 0x14340c381910fc2)) (q (w 0x11f423c88270b96 0xfa04ec46d14be 0x2dd407589c91a86 0x20243f0833b10e6) (w 0xdbc1b283730fee 0xa6611186490d86 0x149c012809d0041 0xa642d985b10d1e))) (q (q (w 0x82c2298c048043 0x1acc25f84c110ca 0x15ec2be84fb16fe 0xa64010883b18ce) (w 0x1a742ee818b0d1e 0x229c0ac4021909a 0x14dc29a81310866 0x103c2d181150a36)) (q (w 0x158437184a50d76 0x222444140258c5a 0x2e044cd800e813b 0x2740f4834710f6) (w 0x1a6c003409d8c5a 0x9404e8cca822b 0x17ec42387b90042 0x2e64359402184de)))))) (q (q (q (q (q (w 0x157c235418b8662 0xc7631784330533 0xd1e01781551a91 0x1bbc1a3863115ad) (w 0xcc43594347894a 0xf941f08aba8703 0x1dbc09f43b9859e 0xf561e0831c827f)) (q (w 0x1b0c112822f0379 0x19c0a341bd8b72 0x18a40b9838504fe 0x1ac435987cb0ab2) (w 0x1cc460f831516da 0xd9c43287110e7e 0x191c3248b950d8a 0xb1c51d86c10fee))) (q (q (w 0x18f41a341478bfa 0x202425283d50d82 0x163c25283d5028e 0x113c63541478f72) (w 0x234c2c9820b0c92 0x260c5bf86b30d82 0x51c41d8c6709f6 0x9bc2fd83fb109a)) (q (w 0x30b41a441478042 0x1c3fa4347983e 0x12842b2846a8693 0x27f21c2c62d0866) (w 0x307c0864347868e 0x1b141a388a70d36 0x51c1e08385004a 0x211c010826f0bf6)))) (q (q (q (w 0x965b68c1e8043 0xa720a3cc2b183d 0xd9459e426f830e 0xe160f7803e868f) (w 0x882010c0211095 0xd0c12a81e902fe 0xc76251831c8817 0x102c207ccb31105)) (q (w 0x172e442803e8b73 0x14f239acc03005d 0x10cc683473f81ca 0x1cd639a8b810ebb) (w 0x10ec6a1888512c9 0x39408e83108ec7 0x21ee6a6800e8edf 0xc5439a89ff83e2))) (q (q (w 0x102c2dc8c670d66 0x3a2dcc84d0ec6 0xc5469d8b8102f2 0x1cd648b86b31012) (w 0x14dc43a80eb0b95 0x1d8c0f487350a7e 0x172e426831d081e 0x1cd601681e90e69)) (q (w 0x15ba515c43316dd 0x27fc3b78b810eba 0x1acc18a87351106 0x16e43e585cb18ce) (w 0x213401087630782 0x1abc29f88828b73 0x18c442685cb8c46 0x53c45645b98b72))))) (q (q (q (q (w 0x55c1cc47358dde 0x2734641475d85d6 0x33723b7c14f0b3a 0x21d4074803f139a) (w 0x33e464f49ff8a6e 0x5fc016889d0e6a 0x5e40f382208e6b 0x2ad64a4800f02f3)) (q (w 0x18f40cf834b1315 0x79c52d817919be 0x5e655a8cff001e 0x129c0f18c691931) (w 0x3a421c89cd193e 0x5fc0bc85370a6a 0x8412a802d0bee 0x26220bcc02911aa))) (q (q (w 0x78e21d83b31282 0x32a4377876f1159 0x3a4a0c53f1292 0x20244ff895f1a8e) (w 0x9544a088d50e6a 0x156453b47358fee 0x1f2c4ab8afb1726 0x1fdc0fc85fd0e6a)) (q (w 0x319c0bc876a8e6b 0x213439a87f7109a 0x22b20bcc5b90042 0x194c66947358dde) (w 0x138465a476b807e 0x19bc29e8bd919de 0x10cc62f87830c7a 0x3461f466f805e)))) (q (q (q (w 0x24429284d88f07 0x25266a1876a9283 0x333c00749ff981a 0xc74659802f13fe) (w 0x46c33749ff8782 0x5ec6a1828507ea 0x19be2fb8783001e 0xbc08d894100ad)) (q (w 0x33442198b9b0a66 0xb8c35983150cde 0x1e0c4ff8c671952 0x19be01085f7109a) (w 0x37c0718949001d 0x14dc29a8433005e 0x1e0c4ff8c6f0cde 0x3562071c5b902f2))) (q (q (w 0x162438086bf06da 0x54c33f8511104e 0x319c3d1831d005e 0xc8c4ab8b070a7e) (w 0x177407187cb04be 0x211c0bc83c1036e 0x213401085f71032 0x14da071c5b90fee)) (q (w 0x31ec65985a90216 0x19dc31889c9109a 0x38e07186230cea 0x77431381fd0d61) (w 0x249c0b0819706da 0x1c5438c87390e76 0x11e41ab83cd025e 0x1e3c49a8b47045e))))))) (q (q (q (q (q (q (w 0x31d440c8849109a 0x149c0718c71108e 0x842fb81b70bba 0x42e318840a81c7) (w 0x317a071c0e31095 0x1b0431e80250056 0x96010810b01c6 0x35820bcc4a307a9)) (q (w 0xc7612c82e30dde 0x29045db43d582f2 0x28ec4fe83d51076 0x17dc40c87f70d8a) (w 0x94071802104e2 0x172c30c4025909a 0x3534007843b0e82 0x2134360863d13ea))) (q (q (w 0x1f84563882687ab 0x255c3c48aed18ce 0xc8c12f8b070f46 0x21343fb87cb09fe) (w 0x9442383d51032 0x212c07180210bee 0x14d45cd84d8804b 0x1f0451d87c287ab)) (q (w 0x940718cc28817 0x13846078bd8804b 0x235429b83f5021e 0x158437188750d76) (w 0xafc1bf40e38c5a 0x350c25345b9862e 0x16e440485cb9946 0x1d24123869b0f96)))) (q (q (q (w 0x18f435f8649006e 0x15f42bd862d036e 0x22240fc85651076 0x19be3bf800e848f) (w 0x19fe16b8677974a 0x1b0c380cce713fa 0x1fdc2b381e3048e 0x2a5454c41e3813a)) (q (w 0x97c29b80cf14d6 0x1d0435f87008e83 0x18b446a869b0f96 0x286a380c09d0fee) (w 0x91c3618a8b00be 0x16cc26084bf0776 0x78c0fc868f0b62 0x15ec380853f1112))) (q (q (w 0x2743fb80e31076 0x17e40c84ff108e 0x20244fe80cf1529 0x27445387f70a6e) (w 0x1a6c0bc86bb0f96 0x17c63785610dc6 0xf0401085f70bba 0x172a02fc0250c5a)) (q (w 0x158444485650c5a 0x17e02f884a81c7 0x3bc29a8457114d 0x1b9412c80e30d76) (w 0x28ec36088090c7a 0x842fb809d0fee 0x17e02f80250c5a 0x249a04ec8870d75))))) (q (q (q (q (w 0x38e38c873903ba 0x15ec11783cd06ae 0x1b0c63f85c5133e 0x31d440c88491076) (w 0x5e663882f7108e 0x61c1e48d3909b1 0x1b0c63f85c513fa 0x31d44248c791a0a)) (q (w 0x15840fc8179108e 0x5e663885271112 0x10740ee81ff0c19 0x1c6439c8535124e) (w 0x8bc23c83cd06ae 0x1e3c49a899f168e 0x31d44238c710a4e 0x177417b88491032))) (q (q (w 0xa8c6af871a83bb 0x11e409789fd09b2 0x339c0c3822f0792 0x31e4239899f168e) (w 0x31c4293878f126a 0x212440c8c75108e 0x17dc2ee817903ba 0x8602f80250042)) (q (w 0x1c2012c99f1091 0x30ac1ca405f8012 0x18e41a886ba80e3 0x30ac65989ce82f3) (w 0xf0423541dd867a 0x7fe3178a2a83c7 0x91e1a08cef0619 0x168a010c021109d)))) (q (q (q (w 0x1aba151c55f093e 0x1dd42ae44798aaa 0x6740e6455d804e 0x73628187a2833b) (w 0x27522e5c3e10cfd 0x146c174806f02a6 0x10ac21783f88cff 0x1d06349832a8e03)) (q (w 0x3a364c6dd0d91 0x244007474980da 0x1dfe5fd803e8eeb 0x823c1cc671951) (w 0x5542d440218cda 0x1f0e3c1884c8cdb 0x21d64048b870fed 0x22264238aed104d))) (q (q (w 0x215a4a0cbd71099 0x33644a04857907e 0x172414786949283 0x22264448818851f) (w 0xadc0c882650ead 0x252636f86cc8eaf 0x14f24fac9c91a85 0x4c401f49ff88b6)) (q (w 0x28ae23485348263 0xe3a520c133053d 0x14fc3574a5b84a6 0x2a662198c6094d7) (w 0x2ad6171817b0509 0x24dc29e845b0a6d 0x121c6a9405580aa 0xafc40449378912)))))) (q (q (q (q (q (w 0x28fc3cb42bf8f96 0x124255dc7df0f7e 0x304c29e4aed86be 0x128c44e4b3d8a6a) (w 0x1b5e36b86cc96df 0x31d44274b818042 0x2e4660087d2970b 0x20ae418863f1055)) (q (w 0x2cf25ccc2650fed 0x143c26d84d91736 0x17cc2ee8d1d176f 0x2825fdcb810042) (w 0x17d464840a18016 0x845fd8b819702 0x300e4fe8b4697f7 0x1eca5c0cb810041))) (q (q (w 0x59c0074c0591c6 0x147466485aa9813 0x303637482ef02ae 0x20244fe82bb0409) (w 0xc8c55987a3181a 0x1ee434c87cb04be 0x845c085f50fee 0x2fec46f884f109a)) (q (w 0x32fc24848df8042 0x210c3d488110fa2 0x326a5c0c7fd10b6 0x2fee29b85351736) (w 0x12423c5c78b0f45 0x213c41d87a306c2 0x124640487f70f96 0x237e010869711bd)))) (q (q (q (w 0x1a322f1c5e30f71 0x45c1cc4c0d88c2 0x11a46064c0f823a 0x3034607856e981b) (w 0x1a7c5ed8a46981f 0x319c5234bdb97c2 0x812523c69f17b6 0x32243fb42bd857a)) (q (w 0x213c1b082bc97b7 0x1b645f088090f46 0x237c37486a90a3a 0x8742d042bd948e) (w 0x59c60c81830732 0x168612c81d303aa 0x97c3d18ab30f71 0x1a642d08be10646))) (q (q (w 0xaf428e8519003a 0x291c46f86e90d52 0x18c433442bd8fee 0xe40e5868d0d16) (w 0x45c65981590076 0x1ba425285ab0b46 0x168c0608be28397 0x30637484a511f2)) (q (w 0xa9c413888f0f45 0xbc415887b8911f 0x1f841af8265111e 0x1fdc42382bd1012) (w 0x1f2c39187b88563 0x32ac16f82870e96 0x1fdc15e82b105aa 0x45c09981588563))))) (q (q (q (q (w 0xb5606085ab0b46 0x143c26d8bb7094a 0x291c37488df0562 0x2c3c3d142b1857a) (w 0xbbc4b687f70f96 0xa9c15882db05ce 0xacc49742b1857a 0xbbc35442b384ca)) (q (w 0x72a15ec6ed0a3a 0x1ba428c86a90182 0x129416a86a88183 0xac442641cb8dd2) (w 0x45e08b81368563 0xb5628e82f10d51 0xb9e34689dd094d 0x1a521afc7a50fc5))) (q (q (w 0x1a5c158472398e2 0x19040ca8c7e8563 0x1d2e1758bc08c83 0x2c523d2c21f1479) (w 0xf421b4445888a 0x92634f8248886f 0x1e420bcc6e502f1 0x6bc00a479185ee)) (q (w 0x237e377891a911f 0x3162055c4fd0155 0x1bac5f244fd8b5e 0x246e3778bf291f3) (w 0x772206c3ef0819 0x1af406641dd8dde 0x24be34d87ca819b 0x1d5a123c24d048d)))) (q (q (q (w 0x1bbc2d047578bc2 0x11ee285847a8b43 0x2dd245fc47d117d 0x12ac2974345868a) (w 0x28f62858c388a5f 0xcca523c5b315cd 0x1a426043338c8a 0x1a42a984c095cf)) (q (w 0x234625088d080d3 0x276e28d84a513b5 0x2c3e28d814d0b4d 0x2c8a158c2b11095) (w 0x1a1258ac2ef0a3e 0x2132231c68b08c6 0x2cd25bac7f714ce 0x1aa22d0c2ed0b42))) (q (q (w 0x1f825dbc2ed0bf2 0x6d25e0c7a3128a 0x2f8e0ea81d1046e 0x27d25f2c08519d9) (w 0x2f5239fc4390e7e 0x25924fac83b0aa2 0xe443d8bd58876 0x21ee01f80eb1a2a)) (q (w 0x7d24a0c6971281 0x1a644a04bf38422 0x194c0f78c5c9283 0xc440ff8b6c8ca7) (w 0x3174328803f01d6 0x3a0ffc1f10ca6 0x27a442746539a9e 0x317c30b89cc9827)))))))) (q (q (q (q (q (q (q (w 0xac40a3802b005a 0x267a30bc9410d3e 0x185c424884f0aee 0x209c36b88471076) (w 0x23be04b88ee8c2f 0x61210fc21f06b9 0x216429e41858436 0xd7626c84db0762)) (q (w 0x306642389351091 0x14da60fcd6509c1 0x21645eec53d17ba 0xa4c5108cfa9873) (w 0x316611d830a987f 0x136c1ae83e51871 0x1d7c1de435d89b2 0x19c0584c39804e))) (q (q (w 0x347c40586c48163 0x317e64d853c98bb 0x318641d8551122d 0x1a34341823904b5) (w 0x31866308be098d3 0x74a635c55117ad 0x1e0c5c04c7b8346 0x322618a8d229703)) (q (w 0x352c4cc86eb0726 0xb6c30b8a27109a 0x14f2648c9410d2e 0x15bc550c0e51542) (w 0x7d422d8d369933 0xec01c80eb12ca 0x254615689509947 0x213a655c8591a95)))) (q (q (q (w 0x32645fd4c199832 0x1d8c0074c998c2e 0x2b6a3b1cc990c5e 0x3439f83f51936) (w 0x2fec0148d4d0ec6 0x1d8e34b8c910c2e 0x144c58a8cab09b5 0x32444a086170ec6)) (q (w 0x1a946448d328ec7 0xfac01f8251181a 0x3c0728c9b0ade 0xa46a68ca31a96) (w 0x2504375861717f6 0x1d8c6488697109a 0x1a0c2ee8c1895b7 0xfd4244848108d2))) (q (q (w 0x39464d856f0792 0x1bac30b8bfb1a96 0x1d8c64886971282 0xd7256dcadb001a) (w 0x1d8c6488941162a 0xd7630b8adb0a26 0x2dd230bc06704f9 0xd765f0869706ba)) (q (w 0x32cc29b47638dae 0x2f524a0c0eb0422 0x3a56dc0390076 0x2b6c0758d4d1a2a) (w 0x2dd612e8bae95b7 0x194a5d7c4a90fb5 0x194e44881eb03c2 0x60a5eaccb31a9d))))) (q (q (q (q (w 0x1e941094bfb843a 0x12744ee85a31966 0x83410b830a8427 0x178c4234c1984b6) (w 0x168416a801c8bc7 0x20622d0c6e90bea 0x324668e85e38bc6 0x187264cc5af0c1d)) (q (w 0x220a655c9cd1392 0x2f2a441c02d0abe 0x17d416a4cb585be 0x221443d4cbf8dd2) (w 0xa7a39fc6970e7e 0x23f243dcd4b169e 0x14dc29e8cb304aa 0x95449b868a9993))) (q (q (w 0x157c659819f078e 0x35bc5a785a9127e 0xfc24e8cc901da 0x17d465a8cbf0182) (w 0x24de3b189410dd2 0x211c25484e712b9 0xa7c03a8819104e 0x354a4aec2e1127f)) (q (w 0x128c29981a9078e 0x1a9c2d585a7054a 0x257443d8d6f169e 0x35346a586e907ee) (w 0x1a5c3b18941007e 0x3062f980c08353 0x1ba435286a70425 0x24dc01e8c19127e)))) (q (q (q (w 0x345c3b180c10352 0x32d401f40c18e7e 0x30434c85a08353 0x220c0a342138ec6) (w 0x3043b182131922 0x306060876311f2 0x17120a3c3eb0ced 0x1acc429885b192a)) (q (w 0x6a42f1830b062a 0x32ac2d58c71093a 0x1a5c07b81590dd2 0x7942b1853f0792) (w 0x3ac28783d51966 0x3045f58b9b0a7a 0x32ac68b41a98ec6 0x14f40f280eb0352))) (q (q (w 0xf545cd85631966 0x3043b18beb0a1e 0x84e0758d4a8353 0x136c0d485f30395) (w 0x6a63b180c10a1e 0x32cc61581e50615 0x23e41ea8b9b0abe 0x3042878beb0352)) (q (w 0x30634f82b10ec6 0x30606086d90ec5 0x6a62ea84890bad 0x72e24384850ba5) (w 0x7962eb8bbd0ba5 0x209c4278c6f155d 0xfde56d8d0c8563 0x21aa299c9e10f95)))))) (q (q (q (q (q (w 0x279c18745e387da 0x2ef40fa80eb0d32 0x179c2eb85d30cb2 0x1a9634b80290182) (w 0x35341fb8aa11391 0x3ac54781e487ef 0x1a1a39fc5350a6e 0x15bc11b846908c2)) (q (w 0x14f432c80e50baa 0x1cfc35283b112ca 0x3042f383f7001e 0xfa352c6971a9a) (w 0x1d8e0d582138426 0x1a9606085e70d4a 0xf8c128865908c5 0xa465181e5007e))) (q (q (w 0x179c1fb800f0e7e 0x1bac34b8d4d0182 0x179c1fbc6a50ec6 0x133441746a58182) (w 0x1a6410f476398e6 0x87e2f38c1912fa 0x1bac6158a2b0d05 0x269418980e5043e)) (q (w 0x120400781a102d6 0x72c47b85d307da 0xec01e86570352 0x353406085e70d4a) (w 0x23ac1fb421f8d2e 0x87e06085e7043e 0x24ea1fbc9ff12b5 0x20ba243c487090a)))) (q (q (q (w 0x2242272c84309ca 0x2faa076c0ed07ee 0x18c430d43f7954a 0x193420786a583d2) (w 0x1a1432c8212881f 0x2f5437482170f4a 0x103c076873f001e 0x84e06085e7043e)) (q (w 0x3042f389d303c9 0x34844b283b10426 0x3b40078bd50426 0x3b610f80c1081e) (w 0xfc109c0eb17b9 0x103c076800d0356 0x3b610f80c10bce 0x2faa207ccb30a69))) (q (q (w 0x27643d1473f87e2 0x214e3e588270fc2 0x1a2c3418219081d 0x1ba432b849d0396) (w 0x87c06080ed0bce 0x8ec11e85d481db 0x8e411b85d48433 0x8f65f98312843f)) (q (w 0x7d2189c4e50ec5 0x6ac01f440f841a 0x139601c823c8357 0x13923b1c1af0bb1) (w 0x2bbc3cc486b81d6 0x21ee3f88c7d0faa 0x792441c2df1321 0x2d9a448c1cb0762))))) (q (q (q (q (w 0x72c29e46638cc6 0x24de0a187a291ef 0x2f6249fc1a50bb1 0x2cf421f8bdd0056) (w 0x257632a86d092b7 0x20422f1c5e3007d 0x1f824bec7fd152a 0x2e1c40449e1856e)) (q (w 0xe3c0e2822093cf 0x3a45ee41c584a6 0x88632e86d081d3 0x1f4232ec5df1031) (w 0x188c357497d92fa 0x9540bf81d493ff 0xf241ff8c1e951f 0x2b6e169829e9543))) (q (q (w 0x10cc06f89c917bd 0x235646a85350a6e 0x164a327c64f0da1 0x2792225c4510896) (w 0x17a401049e585d6 0x2d9e24d803e95df 0x186a5adcb5b0729 0xfa5dec67b046a)) (q (w 0x17c449f48d591aa 0x2f560d28c0a927f 0x211a5efc1870551 0x2a45404bf38cba) (w 0x2f940fd4c1f8242 0x12a434a85b3155e 0x16542378c1e8b67 0x1da455781fb0b26)))) (q (q (q (w 0x198a3b4c5511306 0xc6437c46638bde 0x2f9613287228633 0x20222bcc5791625) (w 0x6a2589c7e1056a 0x20c5aa41a98342 0x2b6a5aac7110de6 0x9745e44adb8126)) (q (w 0x202416387b8983f 0x2d54041830698e7 0xc1e384891d0df6 0x1d2a5aac5330d29) (w 0x5ac0d849e393c6 0x21ac0068bdc98fb 0x1f0c110803f01d6 0x88636986cd0dbe))) (q (q (w 0xa423e1c09515f9 0x193c110486b9842 0x88432d86d08443 0x25f63c1897c8443) (w 0x88257ec4e9104d 0x274a110c6cd0dba 0xb2c3cd46cd862a 0x189c384479b8f62)) (q (w 0x1dec34247b18c4a 0x13a4401477b8c62 0x3256110884e9923 0x8a2651c1870bb1) (w 0x285c26d42298a92 0x32ae24185aa942f 0x213225cc4b90d29 0x2c0524cb597a6))))))) (q (q (q (q (q (q (w 0x67c0e84cc987f2 0x3c052819f82f6 0xf401c8cc89997 0x23cc01f4cc9836a) (w 0x2274627802e91e7 0x105c0a8845f189f 0xbac00c89d50832 0x2f4c2a08836999f)) (q (w 0x209c609883a99a3 0x145428d80751827 0x337e5e986b299b3 0x20bc4218b39106d) (w 0x1d418a834f19be 0x88428a851b09c6 0x1b7c456434f99b2 0x2f666c80bd069e))) (q (q (w 0x20d441d8b39104d 0x2ce666f884c869f 0xf9c66cc4970829 0x69412681d299bf) (w 0x227452d802e99db 0x106420b845f19ef 0x3c4ea83e300de 0x2fb405e808d0296)) (q (w 0x2362f882eb0032 0x120c46788cb0149 0xf9c667841900da 0x17c4676808d007e) (w 0x23605e82eb0032 0x120e02883bf19ed 0xfc66583e50789 0xf16006817b11e2)))) (q (q (q (w 0xfc052824d18f5 0x120c20b83df07c2 0x1bc05983c500a2 0x2f4175801900da) (w 0x33240488a64814b 0x1d2c0e9817b0346 0x2341758019049a 0x304a0d1c0bd199e)) (q (w 0x6d40e9838d0d9e 0x12246658009011e 0x68c01f83e507be 0x2944ea8ccf02ae) (w 0x2f403a82eb0032 0xa0c5f140a5811a 0x23404980190347 0xbac052814b13aa))) (q (q (w 0x345e141b5817a 0x29401d8095036a 0x29604680bd0032 0x6d625584a91045) (w 0xc5459c438d8986 0x6d466884c08907 0x209a411c85d1076 0x232e1e4884b185e)) (q (w 0x27540ab885d069d 0x8405e807505d6 0xd3e04680a50bf2 0x2942fc80211045) (w 0x23c61a78059011a 0x17e403a88cb0825 0x232e00c80bd014a 0xe3259cc49f19ed))))) (q (q (q (q (w 0xed4425882709d2 0x1a6c4788b391196 0xd3c02c806f0166 0x2942fc802105d6) (w 0x2f1401f408d811a 0x144052c17b033a 0x27540378cf7077e 0x25405e82eb0032)) (q (w 0x5ec0ce434f811a 0xfc62783bf001e 0xd3c0598151178a 0x24405e82eb0032) (w 0x3a1a7c08d012a 0x2cc67b40a5814a 0x313a1c6c2eb00de 0xbac1c689d502a2))) (q (q (w 0xf842098c53017a 0xbac00c834f014a 0x23404a8091017a 0x1bc0a889d4811b) (w 0x67401f40a585d6 0x12ac41a40bd82f6 0x16447d8822833b 0x23400c82eb0192)) (q (w 0xd3e1388be10d36 0xe360bf82530e95 0xf9c20c8497005e 0x104e05280190be2) (w 0x5fc1ef8c55005d 0x74c3a58167001e 0xd74010806d014a 0x23ec17580c90442)))) (q (q (q (w 0x5fe209808d0032 0x125c2158cb90835 0x840bf8253005e 0x23ec1a7822106ba) (w 0x104c00c808d014a 0x137a0bfc08d11da 0x2f445bc425394ca 0x8841ae80210a6a)) (q (w 0xfc57c81a2869f 0x52c05e800f07c6 0xbac064806d02fe 0x68e04689e50032) (w 0x68c209c5f91045 0x3c1f183b1069e 0x1a6c02c80a511f6 0x52c0bf80bd04a6))) (q (q (w 0xbac064806d13ca 0xba0d1c08d0032 0x2de420b845f151e 0xfa209c413069f) (w 0x6417585f119da 0x5fc04689e50296 0xd74010834e882f 0x68c20b84130442)) (q (w 0x1a6c0bf80bd04a6 0x279402c806d0296 0x6406488fb014a 0x3a052c08d05d6) (w 0x642508415077e 0xbac00c8a8f005e 0x644f181d2817b 0x5444d3417f85d6)))))) (q (q (q (q (q (w 0x68e04682eb00de 0x20ec2548a230981 0x145428d84e3104e 0xe1c3a54253814a) (w 0x23417589a7050a 0x1fdc471884e869f 0x1b3c413883b0fc2 0xe2c457817f047e)) (q (w 0x29428a851b0676 0x70c04682eb134e 0xd761298059069e 0x14d44268bd30d5d) (w 0x1a1c1d8862308d2 0x5fc11f80bd0942 0x70c0d18c4f115e 0xbac1298059069e))) (q (q (w 0x3c052851b011a 0xfc1ef8cd88717 0x74c126800f077e 0x641a7817b0716) (w 0x269c0a581a3189e 0x234175825300b2 0x2f4c50a8594849b 0x20dc2a088e4869f)) (q (w 0x20ec1a7838b905e 0x138c126834f8042 0x29428f85150a36 0x94c02c89a70272) (w 0x1a1a126c08d05d6 0xfe438084891456 0x12840058bcf082a 0xa7c62c817e877f)))) (q (q (q (w 0xd7402b83bf01e6 0x9341a78259177e 0x313c4d381390296 0xbac00c825300b2) (w 0x68c28d84e3011a 0x15e052851f0a2a 0x17c41c640a58d36 0x119c34340f3814a)) (q (w 0x9362508cdf0cae 0x1b405e83e31811 0x93401f814b0186 0xbc12c8c570e96) (w 0x17c46768bed01e6 0x6404681a3014a 0x26b43a5406d85d6 0x1b412c82eb18ae))) (q (q (w 0x86c0e2408d8032 0x52c046821d041e 0x96462b874b007e 0x23600c82eb19da) (w 0x1ffa052c1cb087d 0x16dc34a40bd9902 0x68e130862901e7 0x219a0e2c5b50c51)) (q (w 0x2282107c3cd07a2 0xd8c3f0421b834e 0x262c66b86c2843b 0x94e28784da849b) (w 0x20421a7c21f120d 0x195c621435d8a92 0x1f741b18804871b 0xefe36186c106b6))))) (q (q (q (q (w 0xa5a1e8c4a318d1 0x335a1efc9f9195e 0xe32116c22d0f22 0xe361f98c35007a) (w 0xfe63eb8b730fd1 0x20da209c4a91049 0x20443f4885b173a 0x105e69e8812882b)) (q (w 0x1fa214bc1b9052d 0xc6c18c445f9a6a 0xc6e11088348633 0xb412d4497909e) (w 0x8843ee44df894e 0x17e62bb85710fd6 0x2b64380c475084d 0x1d2e00180450a5e))) (q (q (w 0x114c53081a30de5 0x180c2974791897e 0x1ac02380450d2a 0x114c1db86290f22) (w 0xef2297c4ab097e 0x71434a46038006 0x180c03582730f22 0x1c843af87870a5e)) (q (w 0x114c48e86fd004e 0x1abc25f820b020a 0x2eda0e2c4ab1666 0x226a297c6ed0a32) (w 0x6ee0dd8a03012a 0x25404881ab001d 0x118c26f8c428c07 0x1c862a8885a89bf)))) (q (q (q (w 0x25404883c5001d 0x24628a801905d2 0x210a08ec11d0ad9 0x16d434a43c5882a) (w 0x17cc56f44158966 0x17d445444b38a32 0x9642fb89928be7 0x12942fb84188f23)) (q (w 0x13341d284268fbb 0x20162588581140e 0x15fc3ab8a470e29 0x27e41b4836b04ca) (w 0x10021b4c2b70322 0x112c25f436b8022 0x156431286ae8897 0x1d5e2b98a3a8aff))) (q (q (w 0x16660a185070b31 0x208e3f58b5d0fb5 0x350242dc5810999 0x1652450c4ab0b02) (w 0xbac45c48a989de 0x1b0411986c49173 0x1d141ce84c28467 0xf8404848cb8dee)) (q (w 0x146c00c87dc8123 0x23961698a268fbb 0x23b63f882650fb5 0x3042478c4f712b1) (w 0x23ee006802d08ce 0x148a483c3e71261 0x25662d485a7094a 0x262e0d385eb0795)))))))))) (q (q (q (q (q (w 0x269e31784a30d05 0x18bc34384570c31 0x9640e749ad8c9a 0xfa429241cf8bd6) (w 0x1b024eac4e109b6 0x152441a49e393f6 0x2134598883493f3 0x1e9c280881e942b)) (q (w 0x288e65683e9188e 0x32b451184e309b1 0x1e9c27a881e9447 0x1362124c249105a) (w 0x16c451644f587de 0x19b6377866c8b63 0x1e9e324836f0d85 0x21da40fc1f10621))) (q (q (w 0x12fc5c7806500ba 0x17625585011662 0x20ea416c25d12a1 0x3450f48778ae6) (w 0x5de0ae817692a3 0x16b250fc6e70d75 0x9441cb4a2b8a36 0x15ac1a88bf6945b)) (q (w 0x1a1c1c4868286a3 0x25c4f581c08713 0x1bbc1cc4a479762 0xd6c41a4a6582ae) (w 0x26604c800e95bf 0x2ce63fb81110619 0x2dce41d88cd104d 0x2de601d80390cd1)))) (q (q (q (w 0xfa3dac4ab0f69 0x2bb43fe497792ee 0x1ea43f487d11086 0xfbc2e947d19022) (w 0x2e3e2f1800e95db 0x2e76427822d0d85 0x3a6005803b01d1 0xfc00a81cb18bd)) (q (w 0x71c34540e981d2 0x18f412641c78baa 0x12943548883038e 0x3b424885190dd2) (w 0x325406085ef0442 0x2c943d141c78d32 0x1f2c426896d1012 0x254410a8182964b))) (q (q (w 0xb7c0d38119122a 0x1a5c0e3801d164a 0x1a6406085ef01da 0x1aa42878b80838f) (w 0x1a5c0e18c0b0ce2 0x30434c81c70bde 0x12420e1c22101da 0x3a455284d90a1e)) (q (w 0x3a6060822101da 0x93c0e181d10342 0x1a640e388830bde 0x69407441c38182) (w 0x71c44185ef0342 0x2e020d2c0c10d32 0x74611080ed0d2e 0x136c1fb873f00a9))))) (q (q (q (q (w 0x15606081d10a1e 0x3b4353895b09b5 0x15400681a903a3 0x3040e385ef03a6) (w 0x15600e81a50d32 0x9540fb81a502d9 0x70c0e4824f01da 0x93c0748055003a)) (q (w 0x71c44185ef00aa 0x71c49180c10d32 0x326c29b40558182 0x7423185f30ba2) (w 0x143c28988eb181e 0x1bac1768b350bde 0x3a6060888304b2 0x5b659a85a10a41))) (q (q (w 0x303c29b8999072d 0x964074816d0a5e 0x1a6402a82ed0dd6 0x15606085ef0d2e) (w 0x2da447e81311171 0x96460785350a6e 0x17bc15e82f10dd6 0x3a634b80550182)) (q (w 0x3a411080ed1739 0x2f32098c0c11106 0x18f4098416d8a2e 0x696116897c8263) (w 0x884427822d16e5 0x1540b680e901da 0x31a0d4c055197e 0x14d459e80530b3e)))) (q (q (w 0x147416a81cb11ee 0x692029c5ef05e2 0x1a5c11088f7019e 0x6a401f80530d32) (w 0x3042f7805501d2 0x4c45ea88cf01da 0x1f6a029c0c10bde 0xb9a02ac7df0bf2)) (w 0x31e5fd8183005a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1144037462735388731),(9,213307940339721),(10,1040449724778659998),(16,136355080093915),(18,128651384119390),(19,224855228514332),(20,138553499295917),(27,222656339492894),(33,423386749323091987),(39,409860005240684563),(40,106663500767381),(41,136904902926505),(42,1008923976489754678),(43,76170813043325184521871513),(45,292766964684890131),(46,37782326473734425485262873),(47,89620667891861),(52,436897547869921309),(54,905329640121639065),(56,9445651806178696888480),(67,5638809479717638263097731842293784),(70,70126220861262583056113817),(72,574469165407708167345565540503),(76,873798943896756375),(77,968380583385489559),(78,9445872506202152861883),(80,878301993499820183),(81,7896134305687583047835),(82,8634121188616904990914),(85,436884901539815446),(88,3246879187691219656712),(91,100616455266453),(94,9371810782835945480300),(96,16711991515),(99,633895426076694513155696795810),(102,9150157052351189786665),(104,27505866598602031528951835),(106,1139534415615500477),(113,65300556622939184350563343603536855079),(115,873801142920011931),(118,16711901371),(119,9335124487764679598256),(121,58829375422499),(123,136903627563161),(133,1058448728917385385),(134,1144037463138140328),(138,1144053408606781499),(139,995382939360641174),(140,9187518980837935972488),(142,1135028616763637949),(145,8523096095),(146,3505277721560429568008),(158,3246919720087664664598),(159,7869815114393010317680865037230105),(160,436900846807556125),(163,7933032306231729381545),(178,1342132618984276011),(182,136903627366553),(186,2804103279580172009500),(187,1315079681447616549),(188,139102986444973),(191,4706088541220902511881684694409369),(194,103915929796773),(197,562985691710423069),(205,413832209414329425122460071603082866532360),(206,1785939),(207,70124486763725866201800840),(209,110016271344476278023880739),(213,1044962120968724638),(218,14631485523),(221,127008023060633),(222,4685941399872952672292),(224,8523364136590219919510),(226,4612100399626790830101),(229,127558852665547),(230,10201538649),(231,8523265057948307865764),(232,75264266333643691915755705),(238,8302021227603249553568),(239,737844302235972945069583220773),(241,71335220530913798463791306),(242,1044962120969011358),(246,1058459173606678686),(253,66526762426390),(255,1058466321506148515),(256,2398355983549021437997),(258,4686035980413936533557),(263,31132533399492327435911186),(264,12550774938),(265,8634062628077182607519),(268,127558852403371),(269,1040449724912951465),(270,100064081485887),(271,127558852419759),(272,2089179),(276,562999987039281177),(278,1144019870952112191),(281,8523595823),(286,1053945128820162714),(290,4611978786491785912361),(291,77380587516749996168175785),(292,1117010368755073113),(293,71334150498142738969821340),(294,864793395251372142),(297,136904298913942),(311,12349530151),(314,2454411745985482529617804351750172),(327,31435871780657390867111959),(331,18740416487087927969628169),(332,71334925378498971968291012),(336,1040432681274646678),(337,9445746396066469224649),(340,292768064330965030),(344,1144037465016434758),(345,391848905669009433),(350,1121523865665151129),(351,105565196853305),(354,544972942334140441),(380,1153045213155434649),(381,2576175537922991572939750506995771),(387,981351220625164488163134259088009896659238940),(393,76776087713466074805190726),(396,1769956439361036347),(397,2089050),(398,1013422079297888425),(399,14499483147946537852953),(400,38387416644891793995292722),(405,292764765661839389),(409,38388006958741292705030174),(418,869297544702107805),(419,38388006810105460424171564),(420,9371954898027645567072),(423,1153049063459520687),(424,77380587521268989361062048),(426,923343489412317364),(427,1765463285496799278),(428,1663173),(429,117656267776091),(430,1135012665455501376),(431,569517102317923755169482997842),(436,299612622704620889241899425833),(437,17281911274426880569359516397950189593),(448,68725651283997),(450,1058459174680486046),(452,8781713156155115053245),(453,76170370379976271859482656),(454,5192871332536418235015771951988904),(467,1468225710895726663),(471,128656686538949),(476,64987179291726390381420702),(479,8043744292022952910958),(480,15638159557),(482,76776087713468278392668284),(485,129208187412646),(488,633896635297774636699877736616),(490,8486493186235435770056),(491,31133049908326391303356434),(495,64684394222759312779304998),(508,9298023806544864845878),(512,2109608309866562569501894091456520),(515,15637995717),(517,7084387492799728828468),(518,8523409190180558913694),(519,1053939631262097570),(521,123159664394323),(522,58829711106098),(523,9371810782835945480253),(530,18279055402533635685229875156897816618),(539,932356736383549611),(546,1486237360290619461),(548,563000536862482461),(549,3579091739248066969677),(550,48384350756941),(559,1135030263614251062),(561,77380034150473625606095024),(568,8523489359),(569,4058752127208774099017),(572,68726725288013),(573,38387859384773308255117337),(575,123159329726664),(577,138553499271357),(579,1040445327000658083),(587,1032282),(601,1121520015763882120),(603,218259165700130),(604,53882177077267),(612,68725383028765),(613,3210107306630955065382),(623,5192886188119490076386349611860136),(626,1053945128014831770),(634,127008090284227),(636,123159665246297),(638,481942341645885481),(644,123155503849561),(665,12215287859),(674,3579091738697908314141),(686,37480242601799905119141916),(693,139103322218668),(700,3579064714901120802847),(703,8389484621),(716,3579082725450735689753),(720,9187491968587631329449),(728,56630956286002),(729,299612622815301353683888259118),(732,4464404833902310891568),(741,7933005284634569138345),(753,8523382158137434161310),(761,1121502421430091912),(768,968384434159337630),(769,70126220901797728548495511),(770,29017097570010325697396760),(779,270245118056103961),(783,129758144315550),(793,139104127639708),(794,69521499237614443184046118),(800,481942341645951023),(805,4095654622004349616158),(807,2089195),(809,990912327095541931),(814,109959283810407),(815,17114685671),(817,1121525515335098537),(819,17114652847),(822,1013430876397641885),(823,968380584862081186),(827,968380584862081193),(831,8301940156211544694937),(850,130857655820461),(867,572015982655692862),(868,17114710241),(869,17114710209),(870,120409073901629),(873,2089213),(874,17114833089),(875,2089209),(876,17114800353),(877,17114800321),(889,213859441066002),(890,414379549733068825),(891,216058464321554),(892,216059135492124),(893,218257487577106),(894,220457182003228),(895,224855362748446),(896,12175328522440708546626),(897,3252489),(898,27203708975719462916685852),(899,1153027619828244635),(900,217708402933788),(901,220457316237342),(902,222656205258780),(903,3186983),(904,213860246470686),(905,77379554418017075207798958),(906,217708537167902),(907,3186987),(908,3219755),(909,29017724957496355705962526),(911,3252501),(912,1144052852273717341),(913,128658296160306),(914,3252503),(916,3186971),(917,3219739),(918,102266125508775),(922,8301904131263621832864),(923,3252517),(924,3219787),(925,3252519),(928,373834506958184477),(930,26374463522),(932,873797844385079445),(933,817078208771338063420154093587),(936,174277693636636),(938,23576414949485369715179550),(939,572010485097439291),(941,68725651382341),(942,77379554359467530467483801),(944,3187015),(945,8781695141206178586799),(946,3252551),(948,309521583406480148306292375598),(949,1062978718501462174),(951,71335294340409189943607457),(954,968380583385440407),(956,15952662996234779080905466184946925596),(957,1153052362263036077),(958,7121289990348647768224),(959,140754602541214),(961,123158188736637),(964,69825297080375),(965,684580132467679282),(966,864793395251372126),(967,572015983528304678),(968,1071980419862765737),(969,756688308402659385),(973,7084306412612870471737),(978,15906611389),(979,69825901060143),(983,819747501359702073),(984,1783494179231195164),(986,119858042396712),(993,118210990170265),(1000,623989486730117571685739855996),(1006,1013420430365892761),(1024,69520614190261853903216712),(1026,3679795838814065516420644456109508010994679826),(1029,8486367065098930667583),(1037,74961702841849757855973569),(1039,1058449279075770522),(1040,562982392571437081),(1041,9371909859827650355254),(1045,9371999949412451016790),(1046,30240126828569),(1054,8486511197879192567903),(1055,1053965466496483421),(1056,136354475475033),(1065,963870387896254526),(1067,1135035763991068765),(1068,100065961246871),(1069,4685882870672667590726),(1070,136354475982937),(1071,123159664599129),(1072,864791195288543289),(1073,972895730301067417),(1074,215509513912350),(1075,2877989338365145890834),(1076,31132717844420014532444178),(1077,255040736181516669650198741022),(1078,127008090284233),(1079,68726725025845),(1080,69826370822199),(1081,106115422920858),(1082,105565599539308),(1083,123153825914971),(1084,22972025781610655768551442),(1085,7896044233144138448954),(1086,1751936542487887893),(1087,2878034374362090684444),(1088,29017023774026831604449304),(1089,136904701305001),(1090,15772115119),(1091,139101912670395),(1092,1035945575461929048),(1093,23576857711881583510011934),(1094,4464575970687882510377),(1095,8523364145387386757278),(1096,1044962120767660190),(1097,255041945107354301976484962354),(1098,17114833071),(1099,17114800366),(1100,129208120066218),(1101,16040911006),(1102,112163139592373),(1103,9445746393866909065376),(1104,572013783632502857),(1105,4058752127208774033481),(1106,68725987041340),(1107,139101912703165),(1108,4464548966684787662880),(1109,2398355985198288879658),(1110,9445602263833614033056),(1111,106115154485398),(1112,69825498669118),(1113,127008023011478),(1114,17181958375),(1115,68725651284027),(1116,1153027618821636249),(1117,572005537026818127),(1118,139101174456474),(1119,2251582701815918247153089135419420),(1120,8523472958),(1121,572015983460925478),(1122,16980484252),(1123,123709488177302),(1124,572010484896227360),(1125,14499537197737860825106),(1126,69825498636350),(1128,9445872504002122948784),(1129,69825901346895),(1130,8781708645959156220078),(1131,562984042241630234),(1132,1153027619627016352),(1133,69825297129527),(1134,572010484829003831),(1135,9335124487766290473153),(1136,69826370871351),(1137,572010484828954679),(1138,118209782390937),(1139,1040432681274597526),(1140,8523287544602980450359),(1141,127558852731087),(1142,963872587053187123),(1143,7932928714643200041113),(1144,4464535454236302303257),(1145,574466444697343664533032648840),(1146,1139516821214789801),(1148,136904298799297),(1149,8670893063630996660410),(1151,9445602263833278406807),(1152,118211527385238),(1153,26599061508380724706877460),(1154,26599061494869925824765972),(1155,130857387548873),(1156,14832672962),(1157,8560329699925742239912),(1158,968387181864665239),(1159,1044962121572966568),(1160,1067481769648562348),(1161,106115154436265),(1162,70126220762173494508462216),(1163,68725651284021),(1164,3800452665933491224649),(1165,9335124481718238183617),(1166,213310356422684),(1167,127005875314838),(1168,544971292999589924),(1169,136904701567177),(1170,572015983460884535),(1171,817073675336435017756311044138),(1172,292764765124861984),(1173,3062501818947275628572),(1174,3837386691973973729321),(1175,2072628),(1176,130857387499718),(1177,69826371133527),(1178,572015983528304710),(1179,83569393803297),(1180,1044962120432017571),(1181,1071983718196240547),(1182,16040058974),(1183,8781690621113876734121),(1184,123709756498079),(1185,50583441170500),(1186,3468384250458863493145),(1187,3579091739248066830361),(1188,2089153),(1189,544986137950068761),(1190,8302003213204337139848),(1191,4058752127208773836841),(1193,436900847075991577),(1194,4464548966684787482649),(1195,68725651234869),(1196,77380403053827703918821528),(1197,8634062628077182599319),(1198,2089191),(1199,69826370871355),(1200,16040058942),(1201,1071984270166532259),(1202,986401581649322158),(1203,14430027799),(1204,270248416993779748),(1205,23576045938027306682605586),(1206,102266796671027),(1207,9445881511201578803369),(1208,6577414194),(1209,292766415130648614),(1210,8633941019887496151101),(1211,927842690590425241),(1212,53332488675396),(1213,4686017983609559326745),(1215,69824827342879),(1216,69824827285535),(1217,563003286044213277),(1218,4464575988282216226838),(1219,127005875265686),(1220,130857655943324),(1221,129208119910569),(1222,571990141984759834),(1223,127006546518185),(1224,127005942538409),(1225,8781695137907845111984),(1226,103366643687581),(1227,8302021227603115106454),(1228,123156108107928),(1229,129205234262179),(1230,69826371133531),(1231,69826169856094),(1232,495453140528062499),(1233,68726725288027),(1234,103366643736739),(1235,9445804951658791968973),(1236,12080996517),(1237,9445746381770938777757),(1238,1058473471284715696),(1239,9445800440359965655224),(1240,423388398658183238),(1241,572007186361409606),(1242,873801694353571999),(1243,963883583579685063),(1244,3431364644477501587485),(1245,69825498431519),(1246,69825498374175),(1247,499930348655099951),(1248,68725651185693),(1249,68725986730013),(1250,1067481766225600674),(1251,129205234262189),(1252,15906726044),(1253,103366643785891),(1254,16040943774),(1255,1153045214430601376),(1256,103366643687583),(1257,120409141239967),(1258,9150625515233592148118),(1259,123709488177350),(1260,391847256133115929),(1261,8560302670631597842585),(1262,1153051262549876912),(1263,77378373745326615895974041),(1264,100063678767145),(1265,9371954915622112977006),(1266,65289410719595254227607702),(1267,105561505759291),(1268,69825498636310),(1269,106115154305177),(1270,1071985916481134748),(1271,131403384914083),(1272,4464440855001540362265),(1273,3468384250458058186777),(1274,123158188236853),(1275,4611978784842518552624),(1276,14630756445),(1277,1144037465285902431),(1278,105565599555647),(1279,15905824860),(1280,864790095776915513),(1281,130857387614409),(1282,32039412254177979615526942),(1283,1906771832616264286537480967405586),(1284,123159933796447),(1285,172884213550882510722986643721084022784024),(1286,153387106943006),(1287,69825901322319),(1288,53881573171253),(1289,15034138713),(1290,138553095553044),(1291,972895730837864601),(1292,17114603713),(1293,38386272807148185243189276),(1294,1008921229187940551),(1295,9335115474518916210876),(1296,571989592027619350),(1297,136354945237081),(1298,4685954937063872061481),(1299,118209849516185),(1300,4612122919274195558473),(1301,77379554481075717200412825),(1302,1153027619828392096),(1303,58829979541554),(1304,118761685704857),(1305,240186966682912694698724499478),(1306,109962438058089),(1307,129208187412678),(1308,6612323053149471331787553427234824),(1309,69825297129531),(1310,4464440851152175808532),(1311,436899746893176857),(1312,101167351996575),(1313,2072696),(1314,53332421287961),(1315,8523364142088851988633),(1316,544967994061987881),(1317,216060545179692),(1318,21103583724320458166969515725975396370),(1319,572010485164736591),(1320,6815147147372599261565236942282777),(1321,31434764786843090300485657),(1322,22972025781609006702493714),(1323,32439351549981),(1324,51682952798230),(1325,7121289990348513550496),(1326,68725986779189),(1327,69825901289551),(1328,50583440891923),(1329,18444782921879008325203193786251018258),(1330,8301904131263823216793),(1331,123153691402293),(1332,851265545885409330),(1333,14832083052),(1334,45084607799346),(1335,414379549733183538),(1336,90069069184355891866329122),(1337,3579082729849721708575),(1338,4611978786491785977904),(1339,490950638600290332),(1340,9445795942808658911405),(1341,3246910714537811582984),(1342,26599061508380724706877462),(1343,50583642505284),(1344,23576414872910430543773720),(1345,563003285842649141),(1346,77380034168492423370072264),(1347,314474552489441286234153902108),(1348,986394981894971547),(1349,1765480878152605755),(1350,562984042241605677),(1351,8560118012050081652872),(1352,562982392772861972),(1353,130857723322411),(1354,292768064599400474),(1355,7932915187347213328423),(1356,1071985918763294925),(1357,986394981894955163),(1358,101167352111267),(1359,1071983718196240559),(1360,532340816249446381798633504793),(1361,21103462059577629620796900757192540184),(1363,38386604771976469790736409),(1364,92367097372725),(1365,1008911878036750389),(1366,1053954476615459010),(1367,51682952798278),(1368,423386749323485251),(1369,270245118056144921),(1370,7121289988698977624212),(1371,118210990366873),(1372,968380584794800279),(1373,67706561323993566045421622),(1374,68725651234845),(1375,68725986779165),(1376,33249297426092078463115334),(1377,127008694264009),(1378,396361851749179417),(1379,123709488029849),(1380,409875950105894985),(1381,28413114401667861012906018),(1382,58830784970802),(1383,9445746379013837209624),(1384,117661368910023),(1385,6612318097158036910111605876342806),(1386,28714792440736857998065692),(1387,9445804952206936907949),(1388,51683221266458),(1389,100617461948569),(1390,8302025743848334434464),(1391,119861129764959),(1392,47833319645209),(1393,9187451440589568508040),(1394,138554371817629),(1395,414379549733068829),(1396,436900846740365337),(1397,139104194748618),(1398,1071984270166909123),(1399,136355080003785),(1400,129208120172745),(1401,4685765759488022167590),(1402,1062978720179380399),(1403,571987942693027887),(1404,869295345141883030),(1405,68726724976693),(1406,14362288217),(1407,48384350593053),(1408,292768064398032925),(1409,123708548587673),(1410,50583642505236),(1411,544968543817842713),(1412,69825498406943),(1413,106115422920874),(1414,139101174456490),(1415,9445746396615218028697),(1416,22971952030670855738851356),(1417,105565331071033),(1418,136902688120985),(1419,12617998363),(1420,56826413176181623748255826),(1421,4685725226541284319257),(1422,698225990808482368784529850389),(1423,571987942693027871),(1424,1751970081485447198),(1425,1121515067961516216),(1427,4685869359323694096457),(1428,572007186294120503),(1429,129205167055002),(1430,8707921675158453280930),(1431,4058752127208774164559),(1432,68725584363540),(1433,8389353532),(1435,6577119251),(1436,121508652621882),(1437,69825095983166),(1439,1513279300227965004),(1440,9445804952208547782863),(1441,572007186361409558),(1442,1071986469256175665),(1443,69826169856062),(1444,118209782268063),(1445,68725584175133),(1446,130857387352233),(1447,117658147291287),(1448,118209849516191),(1449,1121520015763841208),(1450,100067638526034),(1451,8523409182484178960520),(1452,4685909894469522219088),(1453,633893008114343298655744934040),(1454,69826371084375),(1455,490950638130528284),(1456,8302025743848065999008),(1457,48384350666774),(1458,9335115478366401601705),(1459,114912455409822),(1460,15503581353),(1461,1040455223410811082),(1462,112162871140533),(1463,1013424828077023413),(1464,9445804952208547520681),(1465,123159664648254),(1466,32989040255001),(1467,23576045938032805247467550),(1468,1144045712696983711),(1469,6936818044912346136743),(1470,1035945575462150238),(1471,8389492833),(1473,490928097672495149),(1474,139653682085999),(1475,68726725025851),(1476,69825901084719),(1477,69826370789423),(1478,4464404833902042333206),(1479,69823546639450314972053650),(1480,9371999958213174616116),(1481,8389042205),(1482,8389140509),(1483,4685896381471549702175),(1484,12482699315),(1485,126457461932231),(1487,94569275646117),(1488,490945691603542048),(1489,963883583378350243),(1490,101167352062115),(1491,1071986469458370723),(1492,11476992165),(1493,3837197517698202148902),(1494,69825901371471),(1495,117659958665270),(1496,968374537346662553),(1497,4686035998008068997200),(1498,571989592027619366),(1500,562982392772861977),(1501,118761685704863),(1502,1157555961889956015),(1503,7416419876731041923225),(1504,6715299441656589901906),(1506,118761685901513),(1507,9445854468161995538585),(1508,6577381426),(1509,101167352111273),(1510,118761685508249),(1515,105565196886108),(1516,102265051635863),(1517,12483723315),(1518,1053962723153952922),(1519,752136876059975733),(1520,2039860),(1522,1053968762145300535),(1523,314468810276265557482871078942),(1524,1071984270166646959),(1525,136904298913990),(1526,70126220762172394527023240),(1527,864788446912536744),(1528,873787398823288983),(1529,126457259958377),(1530,53881573171255),(1532,9445795929614049476777),(1534,9408852906269245710489),(1535,8781713156156255903913),(1536,8634112153374935605300),(1537,864793391560220775),(1538,64683730027401910205997096),(1539,8389492827),(1542,1153049062788407472),(1544,8707921659766498492578),(1546,2089185),(1547,118209782292633),(1548,864793944672026792),(1549,127007486189734),(1550,990912327766728876),(1551,53881908682805),(1552,3800403120837884174366),(1553,983092),(1554,32946032777861764011687964),(1555,126455112474729),(1556,4685950432361981526046),(1557,112163139592379),(1558,139103993028781),(1560,8781713156155114905769),(1561,56826302738952798155849876),(1563,8781695141206379913374),(1564,2804229396314603225116),(1565,1071970524526592195),(1566,127005875413161),(1567,58035302102285563032125462),(1568,17114652865),(1569,77380034150464828573335720),(1570,127006881923230),(1571,109961364316249),(1572,14351828114618972332050),(1573,614076899472173907868537634978),(1574,1040450275608215705),(1575,61662338072320388378099860),(1576,544988887333396550),(1579,8523265057948307865736),(1581,1013428677374386329),(1582,8634112159975696490590),(1584,136904231067713),(1585,32946106618881253572853788),(1586,32946217245302501107204124),(1587,15033409629),(1589,105565196886113),(1590,123153825914967),(1591,123159664648287),(1592,15705358435),(1593,105564391546937),(1594,128658296529007),(1595,128658296528958),(1596,8634112172071532355688),(1598,819750801170038951),(1599,495454789863006246),(1601,8781713152306824356016),(1602,128651384119358),(1603,7600900832114974679198),(1604,15033933949),(1605,105565196886077),(1606,1053952272088514649),(1607,15033376857),(1608,963875881494454336),(1609,986394983572717723),(1610,1794174),(1611,100067638714425),(1612,495455339820146730),(1614,100065759666233),(1615,1058466873409388702),(1616,66526628208708),(1617,1071984270166769703),(1618,117656267792479),(1619,873787398487720084),(1620,105565599539292),(1621,9445809449759787311264),(1622,136353804386393),(1624,138552827412563),(1625,123709890977964),(1626,138553499271261),(1627,112162736873626),(1629,121508921294973),(1630,8634112159975964926046),(1631,136904298537113),(1632,9297996782744386895935),(1633,128658296528990),(1634,127005875363990),(1635,8707903658013849297071),(1638,990912328102043799),(1641,8781713157804248031390),(1642,8302025743848065999007),(1645,864793395117137981),(1646,1071986469458272429),(1647,70126220865768382243831944),(1648,8486340043501166444638),(1649,102263104979009),(1650,100064081854523),(1651,102266796236910),(1652,139650460467310),(1653,139654017269942),(1654,70126220802706440843501704),(1655,77379517465979383048380571),(1656,1135030265761734742),(1657,569512871077293887491932831798),(1658,8265105217605241397306),(1662,8486367067297953923135),(1663,1135030263882686522),(1664,7084387492799728959540),(1665,127005942538415),(1666,1053968769125630079),(1668,1035945570160394329),(1669,990912328102273183),(1671,105561639608375),(1672,105565331120191),(1673,1053968769528283263),(1676,869297544030879907),(1677,8633941017688607113279),(1678,9371999958215457046632),(1680,103366643802285),(1681,15033409596),(1682,13422764121),(1683,123158725075033),(1684,105565331120222),(1685,12684599404),(1686,127006881996971),(1687,13423018073),(1688,1153027620096827552),(1689,9445602263834016809135),(1690,1008906380478488630),(1695,77379554485579866046955696),(1698,1013428127618572441),(1704,8154447278860722446425),(1706,810731503931039785),(1707,562984042241630250),(1709,873798943896707223),(1710,8634112156673470488634),(1713,8597196163176728027317),(1716,1153045214430683337),(1717,737845512822170671365331714087),(1718,53881573138485),(1719,105563922063512),(1720,8302012224802242437275),(1721,9445872506202152771771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3a074c3330d81 0x17b43544131869a 0x42445441838a3e 0x23c5c741a58202) (w 0x8cc3b4408f8126 0x1d841ed41a989de 0x2ac40a2846f0e62 0x2abc4bc88a90b26)) (q (w 0x13ec260414589de 0x12a427488ba8387 0x12a427484cc838f 0x74e2a88a3e8393) (w 0x200a0fbc7211089 0x1fc3ce421586c6 0xd7c67984d11232 0xb9e0aa85a685ab))) (q (q (w 0x20dc4218571105d 0xd3604281fa85e3 0xb8c098435f8b06 0xf6e2558ac88263) (w 0x3c21fbc5031589 0x2c07840098012 0x106020800e8017 0x3a06dc0db001d)) (q (w 0x9c45f0400f81c2 0x3c6326898881c3 0x2ef2248c0e709c9 0x178451242398472) (w 0x144e1328aa689cb 0xb521edc4ff07b5 0x1af418942d5898e 0x148652b88be8627)))) (q (q (q (w 0x16a2297c4e90b65 0x18413d4583829e 0x714598459f84c6 0x15f40918594838b) (w 0x17b61b286c28b67 0x17b22fcc36712fd 0x2c8436145ed8c92 0x15fc48e83470ce3)) (q (w 0x1d6c650457f972a 0x19426047318ab2 0x2444336473f8ab6 0x1d6e3168639118a) (w 0x96425285f70d1a 0x35c01984268ec3 0x12ac29585290e96 0x109e27487f08067))) (q (q (w 0x1d2e0ab82d9072d 0x22e2196c32d1665 0x1b123b4c1570dde 0x11fa3cec58706ce) (w 0x9645b886870dde 0x1dec39648bf8bd6 0x1aca467c64d0796 0x97415783351372)) (q (w 0x228e32388a291ef 0x2cba47ec51110c5 0xe52469c8d30c8e 0x15cc3c44911829e) (w 0x254624d86829233 0xe440aa8257005d 0x25e6377889d0726 0x1ee416082cb1845))))) (q (q (q (q (w 0xaec61142c18f46 0x25f63dc8809058e 0x22224bfcb9f0509 0x1b6c42749b99412) (w 0x211c27383d310b6 0x30441a81b5104e 0x1f8458a881901ee 0x1f2c161884b0556)) (q (w 0x3de160897d0f72 0x2fa42e98481007d 0x179c4f5889b0d06 0x1f8442586eb01ee) (w 0x188c3e582ab0586 0x3de3dc897d0582 0x162c5cb40e181c2 0xb0e28d8b608557))) (q (q (w 0x212a273c15718f2 0x139a42dc0e109d2 0x139e3598d230a7e 0x2e1461282fb168d) (w 0x32842298849108e 0x71c27386ad15fe 0x25f41bc82c1109e 0x309c63880f704e2)) (q (w 0x209c42d80e11096 0x95c4bf42fb909a 0x139e1c983910166 0xbee4be894905f5) (w 0xbea42dc9610d0d 0xadc3f082c111ca 0x3dc3dc80e11096 0x2ec404b81c085f7)))) (q (q (q (w 0x14fc0f188348383 0x13cc31186b31686 0x78c45a884e83c7 0xc5444e84990852) (w 0xfb42e9807509ce 0x6b46ad89071032 0xfc44d88af053a 0xbec4f582a71a06)) (q (w 0x3dc472882712fa 0x212c15b87e10582 0x78e42687b901c2 0x2d0c41a83c1011d) (w 0x13cc0f186df109e 0xfb42e989071032 0x1d401f81ad1ab6 0x22bc681829d104e))) (q (q (w 0xbec4f5889b11ca 0x38442582b70fc2 0xb044be87b901ee 0x32cc336408f854e) (w 0xa6456b80e1805e 0x10ac07040f78dde 0x1bbc24e848b15ae 0x78e313887e81c3)) (q (w 0x66c3dc42c19092 0x1be44c7873b0e8e 0x202442386270f62 0x26141ff83fd1092) (w 0x4ac2cb87e109aa 0xb0409185f906ea 0x66e27982330d8a 0x66c17dc6431091)))))) (q (q (q (q (q (w 0x31b422a86c10aae 0xff4527819a87fb 0x31b441d89831452 0x964343419b89e6) (w 0x29cc4c182c087fb 0x8cc36082fb1452 0x13cc636883b0d8a 0xa8604b82a087ff)) (q (w 0x10a61f783f10c05 0x712273cb69007d 0xb7415046038a92 0x5ee0bd81ce8543) (w 0x174079c26701e5 0x189c41a819d0a92 0x6ac55c41cf9092 0x1cee1f783f1013e))) (q (q (w 0x73c1098a210fed 0x1d415c8c41109e 0xfc12886848e8f 0xc5458349619136) (w 0x23641ca87cb0a66 0x4cc3a3890b04b2 0x4ce3f0862312c2 0x1bbc09986571681)) (q (w 0x2ae2099c7a30c46 0x24e43a3c89b15da 0x20642888133013e 0x212c2708ac309b2) (w 0xc9c3bc490b97d6 0xc843c4847d137e 0x1fdc673826506da 0x212431381cf0426)))) (q (q (q (w 0x1de63f082b9023e 0x1e8c3bc88af0d39 0x94c27185111096 0xfc4263858f09b6) (w 0x213c1f4881907de 0x4ca3bcc6ab1882 0x20643bc873b012a 0x242c1f8896107d2)) (q (w 0x2ce2099c6230dde 0x19c2b6811d1522 0x1aa43e582a703a2 0x128c099884b0d32) (w 0x135c3d185ab0b4e 0x25840a78779012a 0x188c48583f107de 0x1ee208ec6ef0d56))) (q (q (w 0x8a441a41339042 0x168409987f701da 0x1a643e5882707f6 0x74447c881883a3) (w 0x74608e82bd0f46 0x2c8430a822b0d85 0xaac16084450d22 0x71c3b68b07058a)) (q (w 0x9c48e86ad0a92 0x189c033873f0982 0x13ac25488490c4a 0x1f845a788ae8453) (w 0x2c843618373061a 0x24740e382ab0582 0x212431286270e7e 0xcec27580a70952))))) (q (q (q (q (w 0x310442782290f96 0x2d044b04229904e 0x5da162c6ef1136 0x27c43fb81bf0266) (w 0x212431382290022 0x1ee42f286ab011e 0xb9444e839282ef 0x105443e82788453)) (q (w 0xb0226bc32304be 0x2b3c593825d15ee 0x1fdc6208c2b109e 0x8a43e581a309ae) (w 0xde425481770f46 0x128c0a7811f0dde 0x13cc355808f123a 0x1cdc41384a51032))) (q (q (w 0x3d438687850f62 0xbc42486270c4a 0x2dc4342824104ae 0x74442584a30dde) (w 0x47608e8623058a 0x8844278b211265 0x165c2a1813b106a 0x125a0bbc8490b26)) (q (w 0x124c237847118a2 0x9c48e877302ee 0x212431286271306 0x3b4029810c82ef) (w 0x2b320d1c2210d32 0x211c42486990a66 0x8a642580c1033a 0x145c28f80c11371)))) (q (q (q (w 0xaa2237c4e30a3a 0x28c456f42a99a22 0x1b5c4278b850d82 0x1a7c114846f0182) (w 0x1ba437589f48453 0x1a643e585e70d52 0x68c0e2883488df 0x11bc271851d18ce)) (q (w 0x1f2a237c229014e 0x674249c6990dea 0x1cbc58e44d78a02 0x1942e386fd0bfe) (w 0x174598816304d6 0x135c42585df0d2a 0x20d442486250c4e 0x14044238c71033a))) (q (q (w 0x58e09987f680bb 0xb6c5a98d2f0925 0x15240ce82290f46 0x1a645aa80c1106a) (w 0x8a663880c1033a 0x74611485e703a1 0x1f2a0d1c1a30339 0x1a640d18c67147e)) (q (w 0x11ba0d1c1d11076 0x68e0d187a305de 0x20d20e8c8a51069 0x1a114ca8300a6) (w 0x8a4138858f0442 0x19a20e8c32303a2 0xb02114c68513ba 0x260c11985950246))))))) (q (q (q (q (q (q (w 0x20642a185730a0a 0x1a1c64185f71076 0x172135c2590c46 0x20ec28887a30a92) (w 0x14da02ec835133a 0x14fc167829f026a 0xc9c06686b30f96 0x1a7c4fe87f71436)) (q (w 0x124e42486250c4e 0xb5c0d3801d18ad 0x1bbc0a787b91172 0x16244a089fd0926) (w 0x1b0c3608adf18de 0x1bc2249c3fb104e 0x1a1c34284a50cce 0x17a401f889b049e))) (q (q (w 0xb5c16f81a71836 0x1d409e44d79322 0xd942c4891f0582 0x245c22a86c30d82) (w 0x1f2c16e87a309ee 0x202416f884b05a2 0x135c08f899105ae 0x1aac427863d0c46)) (q (w 0x209a09ecb4d0caa 0x138209ec13d0436 0x27c3a342df87d2 0x17a41f4893905be) (w 0x135e44d893085bf 0x213c275cc6d0d81 0x14fc66688348a3f 0xd641da8ca11686)))) (q (q (q (w 0x12cc5ab884b195a 0x213c03a88270a3e 0x6c2e9863d0caa 0x4f42f484d70126) (w 0x6ac6ad44d785be 0x13dc5b1451f8126 0x12c4267456d80ea 0x13c45ee88350ae2)) (q (w 0x133e03a88271076 0x1ba457189090b45 0x133c2cac519094a 0x6c5a7856d1096) (w 0xf9c1f1851f0f46 0x4f42f484d70792 0xa92267c2df104e 0x147e26784d78ba2))) (q (q (w 0xdfc05486ad0981 0x1cc416083650706 0x72439f807d0b12 0x213c27b84a909a6) (w 0x1bbc36e82411012 0x212c28f86830d0e 0x23c2f486230b2a 0xf2416f88270d56)) (q (w 0x129409e801b0f46 0x1f2c25481d280fb 0xb7c413883b0d32 0x213c63681768153) (w 0x212c62888350442 0x1f441d84f10152 0x206416f88270f46 0x31b40e4407d8792))))) (q (q (q (q (w 0x314441a8221109e 0xa7a054c83b1096 0xb7c41380a905c2 0xb840c140a9899e) (w 0x32ec2d241778dd2 0x74e267829e8307 0x81640489fd0409 0x85c10280e7061d)) (q (w 0x1b7412d884f041a 0x174401f86830d0e 0x1f2c4c382a5035e 0x12940e982d305b2) (w 0x188c1e4807d0152 0x1aac09e808f0bd2 0xfa03ec819099e 0x24e415281af0922))) (q (q (w 0x5340c140a98bd2 0xfc3c184a50a36 0xa7c15282d9035e 0xb02054c4cf0152) (w 0x62c0c1c37f0486 0x1fdc51d83610b12 0x32a422a86ad1012 0x8144ae884e840b)) (q (w 0x1aac09e808f0f72 0x81608f82df104e 0x24e40e982cf0922 0x24e424841d38bd2) (w 0x74c3e581630bd2 0x2a609e80a90f46 0x2a444d8763007d 0x1f640c85e900fa)))) (q (q (q (w 0x2b8410288af0f95 0x2d5c1da83af12ca 0x6c41a89331076 0x133c09e80a716ba) (w 0x209c32c863d03ca 0x174c32a884f05be 0x3352054c3e30bd2 0xed465082050a7e)) (q (w 0x209c252851b0822 0x58e1f185e905be 0x14fc2a48d0b1069 0x10441da83af1942) (w 0x20ec252851b02c6 0x212c05487a31266 0x18f40f282df104e 0x17a42e98655109e))) (q (q (w 0x5dc00d40a987c6 0x213c05484eb0966 0xf8c2e9863d0caa 0x209c09e85e900fa) (w 0x241a03ec81905be 0x206403e80a98cae 0x3b456f86c080fb 0x4ce3d181330fee)) (q (w 0x18f403e84931095 0x195442784c71136 0xb840a680ca827b 0x7c09980930a3a) (w 0x18f403e888307f6 0x195442784c71136 0x4ce09e86990f96 0x1954427863d09d5)))))) (q (q (q (q (q (w 0x135c27041338266 0x226c0998827013e 0x4f611982c08267 0x1acc09d84550b22) (w 0x1b7c18a883b109e 0x3fc1cb838f0dde 0x2b405782410272 0x44236850b037e)) (q (w 0x61c14d803f1096 0x17742f387b9011e 0x2bb45a685db153e 0x27c04b8ab90f46) (w 0x1f435584e100ea 0x1e8a056c1331276 0x4ee03a80971466 0x13820b1c2fb0581))) (q (q (w 0x69c2ec413b8276 0x141409d41778bd6 0x5dc04787b900fa 0x2b440486ab0266) (w 0x74e2f385d28277 0x4ee099813b1096 0xdf421a8b331069 0x61c01f81bf16d6)) (q (w 0x2ae405785db153e 0x20240088075013e 0x1e8c28585e5015a 0x74c425893b11fa) (w 0x1aac09d883b011e 0x4cc0bb87b900fa 0x1ddc2c640ad89c2 0x1c9459888c10d8a)))) (q (q (q (w 0x1e8c4258a3d0116 0xa1c2c78ac704a6 0x136c271811f098e 0x11540c1413b813e) (w 0x2024654818b0d5a 0x1fdc3bc80068307 0x47c35e8183115e 0x1ee414f82a71182)) (q (w 0x2b404f82a5034e 0x16409d883a8307 0x39c41a8ca70ae6 0x1f436281830426) (w 0x1ee44c3804107e2 0xfbc04f82a5034e 0x1a8c26f4041815a 0xb0209dc2db04a6))) (q (q (w 0x113c09280ff81fe 0x100c46086c5015e 0x1ee42858011147a 0x179c2f587a31096) (w 0x1cec04b82a70bba 0xa9414e822300ea 0x1f4020888f007e 0x10605683f10792)) (q (w 0x29ec227847101fd 0x4451e8403015e 0x1e8c42587b90a16 0xa9c2ee85e70bd6) (w 0x88c03a873b012e 0x223c01f82a5053a 0x2b41f883c900fa 0x2d1420140af8082))))) (q (q (q (q (w 0x17942858011037e 0x33424887f681ff 0x3fc3d188e50f96 0xa7c15386231096) (w 0x4ec04f82a5030e 0xf24099807d07f6 0xa7c01c804107e2 0x69c3dc85cf130e)) (q (w 0xfbc057809f054a 0x1b444274041815a 0x1b42020c1330082 0x4cc5a640ad8266) (w 0x3fe0768834815f 0x1c27689b10fee 0xe34374883b18da 0x1f41fd83c907da))) (q (q (w 0x10441380ad109e 0x174c34c85e7015e 0x174a092c5e70266 0xa7a09dc5e707e6) (w 0x8f434281350d46 0x188c2f38be91832 0x4ec5f4803f001a 0x1f41fd8041015e)) (q (w 0x49609285e70266 0x1ba4342824114e9 0x4943fb8361000e 0x188c34c85e70f96) (w 0x2b442788090266 0x49635580af011e 0x11540e38b950581 0x1894424413b8bf2)))) (q (q (q (w 0x4ec1c082c08307 0x4ee0e385f90306 0x8c40df80111101 0xe0c0c586c3048a) (w 0x17e409d824306ca 0x212c2f2819b0b1e 0x2bc3dc808f024a 0x213c03e81831012)) (q (w 0x10441386ab015a 0x2b3c0ab81dc815f 0x1fdc0df80110f46 0x1b0c50d8225045e) (w 0x82448e88491642 0x8cc2c08835037a 0x60c2f2819b0dde 0xd41bc8827050e))) (q (q (w 0x4960d180ae806b 0x4ee27984a90e7d 0x127424283c101ed 0x27ac01f82c501c2) (w 0x160441a813b0f46 0x212c01a819b0466 0x2b44278223024a 0x2d3404787b9104e)) (q (w 0x1f40998041015e 0x112201ac6ab0c46 0x55c37785a90a7e 0x13cc4f582c51ac6) (w 0x213c04788270336 0x1045a686ab015a 0x2bc311807d0266 0x6f409d87a2837b)))))))) (q (q (q (q (q (q (q (w 0xd40c181c70582 0x104056884f104e 0x40c482413b80fa 0x18e19a80630d66) (w 0xb041e784710805 0x13cc0c1801100c6 0x1c943a941038bca 0x230404380cd06ee)) (q (w 0x33634f83cf0b12 0x40c0668b930581 0xa1c0c1813b0f96 0xde441380ad109e) (w 0x1040578b4d0f72 0xd601a807d0266 0xf240708a9f007d 0x4ac25884d5106a))) (q (q (w 0x47c2c586c50556 0x212c279819b006a 0x2bc5a6808f024a 0x10441380ad109e) (w 0x188c355807d0266 0x1e8c03f8a7c806b 0x25e41ca82e50272 0x23dc01787cb0696)) (q (w 0x66c37784f301ea 0x1fec0ab80708083 0x1b0423d86430f46 0x162437782510f12) (w 0x331c25180410582 0x60c311819b1302 0x20643dc80350fc2 0x23c12882230bd2)))) (q (q (q (w 0x1b02020c6ab0bd6 0x92a03ec57b05f6 0x55469982f30502 0x128c0388c2b02ae) (w 0x1fe12886ef198e 0x14144c1807d0581 0xdd43fb807f1076 0x60c31186c50f12)) (q (w 0x206434f80350fc2 0x310442782230bd2 0xc9c3fb40ad8bd6 0x20ec2a6807f0d66) (w 0x16142b985870582 0x1a7c01a81830c46 0x310442782230bd6 0x166c29a40af815a))) (q (q (w 0x10344ad843f09b6 0xf466384a300fe 0xfbc64940398072 0x21cc1858d2d03d6) (w 0x2afc3e587f70676 0x15f403e82c111ee 0x2bc41a80391076 0x213c0208827015a)) (q (w 0x1f840c186231882 0x88c2f5869f006a 0xb0455f87f68073 0x230436281830afa) (w 0x20ec1f880e08083 0x161c4de8827106a 0xd43f086231302 0x38424280f680fb))))) (q (q (q (q (w 0x73c3d1407f893a 0x110422d85a30a22 0x1604413840d16d6 0xec41a80350fc2) (w 0x2dac41340ad893a 0x14b4295841d0962 0xb042a686b301f6 0x2b411986c506ea)) (q (w 0x60c37786cf109e 0x17a440c80350fc2 0x2b632b846d106a 0x2be0c189bd0279) (w 0x2bc066cc41109d 0x11b401a87e11306 0x20ec2f488190a0a 0x15cc06640e1815a))) (q (q (w 0x20d4056883b01c2 0x3863228848815b 0x240a07bc3730d86 0xb942d587a309c6) (w 0x4141ca83930d02 0x1f2c35983150202 0x3dc16088f70a9a 0x161441d86ef029e)) (q (w 0x60c620884f0ae6 0x17a440c80350fc2 0x20d42f587b9011e 0x2b401f811f0d56) (w 0x17fc50241018072 0x14b429583ab08ee 0x3ee2a686b301f6 0x60c11986c102c6)))) (q (q (q (w 0x2b401f811f106a 0x2b606681010072 0xa646a889831075 0xbc24c842b08d6) (w 0xfc2f18c931a32 0x21cc18580eb1752 0x3d447b87cb0676 0x2124313864310fe)) (q (w 0x1b143c483750fee 0x188c1e081830d82 0x2b4110884f01ee 0x1f842f485eb0072) (w 0x2dec6224101806a 0xfc43e587f70676 0x20ec63788f7157e 0x11b403e807f0582))) (q (q (w 0xf040c1889b007e 0x88442780f70c46 0x1f842f58039015a 0x21ca01cc101006a) (w 0xc9c190407d81d6 0x1f43fb836d04ca 0x88442788f70f96 0xe4c04a82f280ff)) (q (w 0x53c4cb81dd00fa 0x20ec4138ce90dde 0xb042bd85890c86 0x60c01c811f00fe) (w 0x88442780f70d3e 0xd43f085eb015a 0x6aa01cc8490202 0x226c5768c9311d6)))))) (q (q (q (q (q (w 0x1a1c230802e80ff 0xfc12881e10ca6 0xffc2ab80ae815b 0x3de4278c6d1076) (w 0x306c24d83fd16f5 0xf423680f71032 0x39403f8827015a 0x1f8419d88730616)) (q (w 0xe4162889b006a 0x2122056c2210c46 0x20ec49989810666 0x14ea07bc7e1109e) (w 0xe24250847f08c2 0x209c03f830d1856 0xd405687cb01ee 0x188c01c82c51136))) (q (q (w 0x238c3f0407f8442 0x102056c84f1076 0x20ec047804195ee 0x1f843fb826506da) (w 0x20ea080c6ab006a 0x1fdc132836d0082 0x139a020c0350fc2 0x40444d85d307e2)) (q (w 0x2b44138221109e 0xd4110807f0fee 0x1fe3118039058a 0x20ec03f89191069) (w 0x1f843118039058a 0x280c40c40ad806a 0x4062778505104e 0x944343848d1765)))) (q (q (q (w 0x3104427807f106a 0xe4162883b0202 0x23aa081c89b0c46 0x496081803f0072) (w 0x126c60d826b16f5 0xffc3e588190676 0x11b4092882701ee 0x2b43fb8103007e)) (q (w 0x20d42a18c41109e 0x226c162883b00fe 0xe401a81830c46 0x260c52780ae80ff) (w 0x1f84056c5730a86 0x14d2057c101006a 0x23423f84a708c2 0xae412c87a30d0e))) (q (q (w 0xd43f08623011e 0x1fc01d80390d56 0x1acc366804081ef 0x20d42c7807f01ee) (w 0x2be0668551015e 0x20ec377811d0d05 0x2be01c8623015e 0x1bbc33984a300e1)) (q (w 0x41416040cd829e 0x32cc41a8b310b0a 0x14fc27182570d66 0x3342d485ab0d1a) (w 0x1b0436187f706e6 0x47c0c1862310e2 0x1f840a786ef0c7a 0x213c03f8039006a))))) (q (q (q (q (w 0x1f2a01cc0af0caa 0xdcc03e82c11386 0x1b0436187f70af6 0x60c056883510e2) (w 0x1fc01a87e1023e 0x2bc32a884f0c7a 0x20ec27d80391076 0xc5458b40398072)) (q (w 0x12c465486b30a56 0x88441a85430ae2 0x1f640488dd109e 0xe0c36182270581) (w 0x213c68888c90316 0xad40c1814312ba 0xe427d811f1012 0x84a03fc0350fc2))) (q (q (w 0x2b441a84e107de 0x25401d895d109e 0x1f4413807f0f46 0xd43f0803909f6) (w 0x1042a184968077 0x20242c782b51952 0x10601a87e10072 0x10401d889b0da1)) (q (w 0x2e341f8896680fb 0xb041118231007e 0x62c36188c1104e 0x213c68888dd137a) (w 0x60c020803b00fa 0x202401a87e1056a 0xe74202403b8072 0x2cfc2f281b90806)))) (q (q (q (w 0x1c3c37987710332 0x2062020c91d0df2 0x9a413380411586 0x2c7c4138383171a) (w 0xb042fc8123025a 0x20ec15a85bb0306 0x236c68888c10076 0xd43f080391012)) (q (w 0xd468886c301c2 0xfec64640418072 0x20645018afc80fb 0x1b0c31e864500fa) (w 0x1f601c80351a22 0x17e44138a031a49 0x23040c1807d0582 0x3444361863d1012))) (q (q (w 0x10203ec039006a 0x1f8415a807d1706 0xe401a8d111012 0x1f8415a8d110316) (w 0xe601c8809006a 0x213c32a86c91075 0x212a01cc03b0072 0x2f8201dc039112e)) (q (w 0x10601c884b03a2 0x1f8403ec2ad1771 0x212c34c87cb006a 0x2f7c2ea407f8072) (w 0x1e8c15e8809015b 0x20ec34c87cb00fe 0xec427836d0082 0x212c2f380350fc2))))))) (q (q (q (q (q (q (w 0x344405640418072 0x213c2f382bd1012 0x1f2c01a87e10076 0x1fe01c884b0d32) (w 0x1e8c28080671661 0x1f2c40c883500fe 0x1a0c34c84a501da 0x1043fb85e70c46)) (q (w 0x2ba203fc0391096 0x212c491882718da 0x20ec01a87e10072 0x141c5d980fe815b) (w 0xe442580ad1032 0x2b642787a31076 0xe442586a708dd 0xbbc1548808815f))) (q (q (w 0x17540c380af0d52 0x1fc05686990f96 0x1a0c24680410fee 0xe442585e70c46) (w 0xd43f0803b109e 0x1bac34c8c6a8077 0x212c01d86e91076 0x18f4470403b8072)) (q (w 0x1f8401d8655109e 0x68c4044035806a 0xd601c884b006a 0x1ac424871f0f61) (w 0x1a54082804704e6 0x20d459984ab1662 0x206427f803518e2 0x169c2888c788073)))) (q (q (q (w 0x213c01a8bf31966 0xee05380390442 0x18f43fb874b19c9 0xb412b868500e2) (w 0x88442780210076 0xd431182f90072 0x55c05386ef0d3e 0x11dc07d82c08073)) (q (w 0x8cc56c8529024e 0x15240c186c10d8a 0x974583403b8956 0x1f8401c87a3062a) (w 0xe5c46c82d70f96 0x10612c86ef072a 0x1f2c1b983350581 0xe4416b82e30fc2))) (q (q (w 0x168c29f86b3062a 0x161c361882700ba 0x20d440c858516ba 0x18f401085f70d82) (w 0x60c3118c830d1a 0x213c377869f006a 0xd4423404784b2 0x1c6c2a689c080bb)) (q (w 0x24d4239812f15aa 0x21244cf863f168e 0x1f2c5f9822311a6 0xc7440c803f03f2) (w 0x128c252849d005e 0xd46388183008e 0x53c427858f00ba 0x2fe2020c04102aa))))) (q (q (q (q (w 0xb3c4bc4047894a 0x1f8416080630f96 0x1b04361894f025e 0x8a4251863d0446) (w 0x60c311868d0d0a 0x213c02e88d30dde 0x1e8c285803518e2 0x47c43f40638072)) (q (w 0x1274017803f01ea 0x12e203fc2090946 0x83c38d875504da 0x1b0c23985c5025e) (w 0x1fc341863d0d82 0x6fc0ae8191031e 0x90412b825113e2 0xfec00885fb00c6))) (q (q (w 0x1a7c1bc81830c46 0xe43d186ef0b1e 0x213c02e88d30f72 0x309c355808f18e2) (w 0x14341514011806a 0x12a45988827106a 0x3d401780650e7e 0xb0427e884880c7)) (q (w 0x1a0a032c05d0306 0x1fe41a863d0042 0x188c09785870d86 0xec03f408f8d3e) (w 0x18c032808f0d82 0x1bbc34f86230a06 0x234c3dc80390f46 0x309c638884f00ba)))) (q (q (q (w 0x4440c84a5006a 0x2af43aa40398082 0x23c0c780650a9a 0x1b0c2e3894f106a) (w 0x1a3431e80210d82 0x129401c825715ae 0x309c46980111032 0x188c42780410f72)) (q (w 0xde402e803518e2 0x11a008c6ef0d3e 0x42010c6ef04b2 0xbf462440119432) (w 0x14ac090804b123a 0x13440d288a90d2a 0x1acc10584ef0962 0x17201cc5710a86))) (q (q (w 0x213c6368025804a 0x1a5201dc0111292 0x1d9c3aa83a70516 0x8bc56a86ff157e) (w 0x1e3c5a389350afa 0x2eb44248627133e 0x17401a8c710306 0xfec008883b06f2)) (q (w 0x78a020c949109e 0x14cc3f089c315ee 0x15c55b87cb192e 0x309c01d88270306) (w 0x267c2be8bad006a 0x213c02e80411092 0x4441d86ab1292 0x1c442ab813e8083)))))) (q (q (q (q (q (w 0x1852025c1830582 0x8bc11588c3084a 0x1043d185090096 0x267c5a385730afa) (w 0xec4248b85175a 0x31c41fd8949109e 0x4441d805d006a 0xd5c55f80e28077)) (q (w 0x267411783cd15aa 0x1e3c49a899f168e 0x31c40c188a318ea 0x2124313805d006a) (w 0x1044a4884e8083 0xec40c805d0cba 0x212a008c0111076 0x302008c0110346))) (q (q (w 0xcb4404403b806a 0x1f2c01d88350022 0xf5441a403b8d32 0x12e60a883a8083) (w 0xb042e482310b89 0x255424785751542 0x60c16481430b32 0x14142a1805d18e2)) (q (w 0x212c1fd803517e6 0x71400888090076 0xe441386b30662 0x31c40c185050a86) (w 0xec42580111012 0x12c1108835006a 0x212c5f98c788073 0x213c1fd80350076)))) (q (q (q (w 0x1c6c01240578072 0xcc4359854d0aae 0x15c26381830582 0xd45f98c711146) (w 0xe442785ed07f6 0x44404803b1096 0xd9c63b402580ba 0xd40088809004a)) (q (w 0x322012c039109e 0x106c1d687491ab6 0x67c252851b13b6 0x53447940398032) (w 0x24406480cb0e92 0xf841f2801909c6 0x445ca880880af 0x11d46b588c280c7))) (q (q (w 0x24741608ad50e2e 0x267c4af836700c6 0x212463a8627168e 0x17b401a8c710306) (w 0x17602e80111012 0x1a22032c3671375 0x13ec025407f8482 0x20d4301805d109e)) (q (w 0x12e02e884f0442 0x1d7c58e839f0779 0x82c48e80270e52 0x2ccc45b84bf0982) (w 0x12c2a484ab0a06 0x213c110883500c6 0x44404818300ba 0xec4254011804a))))) (q (q (q (q (w 0x152445b40118022 0xc8c18587f6804b 0x193430d403b862a 0x193447588d48097) (w 0xf7202ec5ef0cc6 0x2d3c18640638eca 0x53c038408f853e 0x24604a825280e3)) (q (w 0xa52056cd0312ed 0xadc3de40af8312 0xe8453640c98fd6 0x38e2f58b7081c3) (w 0x9f415d815f02e9 0x59434a40f584f2 0x9425d80d90062 0x1c3448e87430e52))) (q (q (w 0x2a3419180f5008a 0x21bc22a8d5704be 0x245c1b088d701fa 0xc61918b32804b) (w 0x20d206cccb512ad 0x9440440318062 0xa9c177878a804b 0x1ee207ac32304be)) (q (w 0x743f0816f0232 0x146403e86171566 0x97c15e86a90f46 0x3d42f386ed0646) (w 0x299c01280310182 0x362018cc95004b 0x1f601886ab0db2 0xc8c03e8b331071)))) (q (q (q (w 0x6c2012c031004a 0x1274252821f1746 0x1a0c34285d50ba6 0x1f604c803e8063) (w 0x31a06cc63f0c19 0x17cc34c81d502ce 0xbb437582590bea 0x3d60f48310818f)) (q (w 0x233a07bc2e514c9 0xbc35d8111061a 0x8d422b825b114e 0x186434286830ef6) (w 0x3ee326862d0c36 0x3f603385011209 0x2efa007c00f005d 0x16a207fc25905d6))) (q (q (w 0xfc0a789110f4a 0x1e4401082590cb6 0x4062fb84a512de 0xc4a081c49d0b45) (w 0x3b412641199962 0x27e45eb411d877e 0x1fa4594882e823f 0x49608f88371022)) (q (w 0x213c08c8c611011 0x5b400a41198d2e 0x197c3318cbf0232 0x188c55540158792) (w 0x1cc01584a70d06 0x27245424073994e 0x1a8403980db1312 0x1a645f083c509b6))))))))) (q (q (q (q (q (q (q (q (w 0x26c129864d1246 0x45c2b740738d2e 0x1cc02e8a891532 0xf2c0d0809b04a6) (w 0x1a5c32f85ef0c9a 0x176331803f1106 0x3b43e88cdb1a45 0x32d45eb83c480e7)) (q (w 0x197c34b869900e6 0xfc402e40739106 0x20ba02ec01507de 0x943f487a913b2) (w 0x49204dc7f7045a 0x174427809b01da 0x220c34c8be1002a 0x213a00ac6970cbe))) (q (q (w 0x18f4441865f023a 0x1762f780150ba6 0x1364287851700e5 0x31a00ac01500ba) (w 0x5434c801d0b42 0x3132039c92300bb 0x1ce33180730a2e 0x1fdc43880550d81)) (q (w 0x209a02ac9e301da 0x13e407681b5099a 0x1fdc0128cc08137 0xf243628be10136) (w 0x17bc02a863d0ba6 0x197c427888300e6 0x197c4278c6f0d2e 0xaf402e405580e6)))) (q (q (q (w 0x1562f7801500aa 0x17623184810d15 0x28dc12c84090d15 0x17bc3268b230dd6) (w 0x5602a801505da 0xba02ac5f716e1 0x7a407380dd0862 0x13fc40a407383e2)) (q (w 0x2ccc3f9409b89d2 0x13a43ed40c78ffa 0x45e16e88ee81b7 0x30da08cc51509b1) (w 0x49e4f581259136 0xb0a099c06d0f71 0x129462d413b82ae 0x4ce4f08132827b))) (q (q (w 0x4fe25585410385 0x5120a1c8ed163d 0x5162a2857906d2 0x57611989831545) (w 0x58e0ae86031065 0x4fc1c580f91501 0x20bc4218ad91176 0x8cc1ba8163106e)) (q (w 0x6d44fd8cb50d8a 0xde434d869f10ba 0x2c0c3f0884f014e 0xe8c22683bc82c7) (w 0x1d645e48b591286 0x2bdc58f8a4f0e22 0x38422983bc82cb 0x2240574167897e))))) (q (q (q (q (w 0x2dfc0b384af0e8a 0x1c940b287b3105e 0x1c4438a88650eb2 0x2be57b8b1f149e) (w 0x1acc35784c918c5 0x209442181c70e62 0x2be58f8af7015e 0x1fdc02c81ff1865)) (q (w 0x2bc34982650982 0x1a7c42e853f0052 0x59e5d4830a82cb 0x13043fb8059050a) (w 0x5b6057869304ca 0x5be132830b19fd 0x1c740358c6f0085 0x2ea40b78af70e22))) (q (q (w 0x9c402c8107050a 0x1a7c42e81c71302 0x20c569404399e2 0x2bdc070888a820f) (w 0xac2070c1c71302 0x9a413388651196 0x5bc1118c9e82df 0x3841328cff13a6)) (q (w 0x12a402184c308a2 0x5b467881c71302 0xfec34f885d02ca 0xc0c06785388087) (w 0x14fc67f826506da 0x2bc13287fc81c3 0xcec21980e10d66 0xfec0218315113a)))) (q (q (q (w 0x1ff2021c69f10ba 0x38618a833b0d66 0x38414281670fed 0x1a4c13284c100b2) (w 0x16634f885d015e 0x2c8438e806b02dd 0x29c13886c30c8a 0x2be134869f10ba)) (q (w 0x134c38e806b1195 0xdcc146871110ca 0x29c138855b015e 0x1a4c4c0869f10ba) (w 0x1342035c26904ce 0x1a4c2bb88cd051a 0x2bc0358842815f 0x1a7c42e86931176))) (q (q (w 0x1bea035c85719e2 0x1bfc38a8767020e 0x71c25485b70b5e 0x105457b89811792) (w 0x164678885700d6 0x2174427869b0086 0xb9405383fb0d3e 0x2c0c3f0813300da)) (q (w 0xcec1c9404382c6 0x227424f8bfc80b3 0x55c28d86e10726 0x514421406b85ca) (w 0x6d441b87bb105e 0xbc465a869f10ba 0x2be65a80c70d66 0x2c00487491865)))))) (q (q (q (q (q (w 0x1c1c1c8814b04ae 0xb9419d887300b2 0x1dfa005c6df0442 0xe4c1c8814b04a2) (w 0x88405783150dbe 0x1ac0058379014e 0x10c03682e507f6 0x324a005c69b0fc2)) (q (w 0xfc186830b03d6 0x10e19d83e107ca 0x263418481fd14e1 0x13402487430d2a) (w 0x2c7c23e8a63006e 0x1e241b68a2115ee 0x298a024c26510e2 0x2c7c23e804d8002))) (q (q (w 0x21c43c4836d0092 0x16642787f704ca 0x131c3f08133014e 0x3072035c2210016) (w 0x274c021841108ca 0x2bbc250806b0676 0xb400585150d3e 0x1644e9804280d7)) (q (w 0x131c3f08133014e 0x145426c82210016 0x10e035889d0016 0xe3a035c1190015) (w 0x136c04a803f04a2 0x5f414240af85ca 0xbc26d80b30eea 0xf841f280af02a2)))) (q (q (q (w 0x1ac005851505ca 0x1fdc3328be4815f 0xc4402c819d0da2 0x2f144368009007e) (w 0x1f8409980a70f86 0x10c0058515098e 0x1660b480af0056 0x2ce347892d0f69)) (q (w 0xb403680590301 0x11746694059815e 0x2cc39181ed0c42 0x27bc3fb884704ca) (w 0xac004803f061a 0x52c04a80ca8013 0x2661383c90012 0x1d2400480b509b5))) (q (q (w 0x1ac1f483e107ca 0xb940578059050a 0x2c28a87e100da 0x1a6c02184830086) (w 0x55c17283928013 0x2428a813c8057 0x338442a40098016 0xd601a86ae8017)) (q (w 0x1aba021c1e7005d 0xb5c3be40598022 0x1e8c284894680d7 0x102c3e940af9076) (w 0x226c5f4803e8167 0xa6c65340b591d6 0x38631b86ba818f 0x312083c8a7143d))))) (q (q (q (q (w 0x2f1a062c14d17e2 0xfa08cc6ed02ae 0x320c24e84a300e2 0xe62fb803880e3) (w 0x4ce1f3849b0831 0x224a09ec99d1075 0x1742e941458b62 0x21e202ec2590bd6)) (q (w 0x8ec63e416380c2 0x1e74119886482cb 0x5a61938a1a82cf 0x174a012c0250fed) (w 0x3e406b416d927a 0x33c56c40d7808a 0x15443598315061a 0x1fdc07688350ae6))) (q (q (w 0x20ec4278be114ba 0x5be6458b3281f3 0x88441a81758d32 0x202207cc0f90db6) (w 0x152402c417d926e 0x3e447c81748303 0x1f2c01280ed106a 0x5402940258d32)) (q (w 0x2a3453b40158182 0x17f43fb89fd04be 0x20d42ac801101da 0x2024196891710de) (w 0x1b645f08b93109e 0x233c025405381f2 0x179c57d86230022 0x2f8406080ed0fee)))) (q (q (q (w 0x3e402986ed142a 0x19c0128d2f0d56 0x462025cbe10f46 0x3e43598bd7062a) (w 0x5441a85490096 0x136421484da802b 0x12c28e85e700a7 0x55c51640ed81f2)) (q (w 0xfc24e8d448233 0x5bc177811902eb 0x24407680c1106a 0x24607c86e90096) (w 0xbbc1cb868118b5 0x1ba428e82bd02ae 0x53404980ca81db 0x186c5f786888233))) (q (q (w 0x3b4060811e82df 0xe32060c0f90096 0x17542e981b1001a 0x213c31e811c823f) (w 0x179c35482e101da 0x12c374851d0182 0x47607c86d90122 0x188c11d803b0d61)) (q (w 0x47401885d5023e 0x3042f386a905c2 0x54374809101da 0x3e45f0804b0a3a) (w 0xb41e84015804a 0x5634c8014804b 0x1f82018c1cb136d 0x1c4201dc7a30a26))))))) (q (q (q (q (q (q (w 0xe4a025c79d141e 0x1d72048c38f0cf6 0x246c5b040c184b2 0x128c4bc40ed894a) (w 0xbac4ef40f9859e 0x107c2a38528823b 0x13d455c84dc823f 0x60e1f485e91272)) (q (w 0xcec0c4c6ef0725 0x294a0c7c15705a6 0x14340c141918596 0x666251831c8307) (w 0x1e6a0cdc0031871 0x2a1c632419d8f26 0x260c2c986af0d66 0x5762d9815c833f))) (q (q (w 0x68e2d98a4f0ea9 0x7d20d2c64d0d0d 0x1cc443f41ab8432 0x4bc0fd41b19176) (w 0x2c42042c0850526 0x9645324105820a 0x9641718390825f 0x111c23a8704836b)) (q (w 0x6e630786110b6a 0xfc2168437001d 0x3e0f781e900e6 0x246c35d866d1189) (w 0x1a0469f40738dde 0x128c37788df020e 0x231433e89aa837b 0x6f63778073037a)))) (q (q (q (w 0x18dc2d483870d11 0x6f445385690946 0x97457b41bd8dde 0x2c6c03c8868837f) (w 0x273c08341c39442 0x19ac3ad41c58dde 0x73e25a86948397 0x240a0e8c6dd1169)) (q (w 0x4c20041d38a16 0xa72009c3d30e22 0xc9435841d5859e 0x8c31441dd8c4e) (w 0x82c3a78781066e 0x78e1b98b8883c3 0x1bea03cc0791499 0x13402441e984c6))) (q (q (w 0x11e2024c8c104ca 0x1d44ea404d9742 0x223a0f5c0a70156 0x261c05f80c701ce) (w 0x13841f78a27054a 0x16a05fc0971462 0x2ac525808b0652 0xbd4137878e80b7)) (q (w 0x249a045c1b70bc2 0x160cb8161000a 0x31e1eb8263039d 0x2132073ca0f02cd) (w 0x187200ac697002a 0x209a0b0c46908b6 0x150440341679366 0x23043ce8604832f))))) (q (q (q (q (w 0x4fa0e7cb010706 0x5442541ed80ce 0x8163ba84e083ff 0x51612e8145104d) (w 0x174a057c0af03fd 0x2adc69340318062 0x239a104c0151082 0x542fd420d813e)) (q (w 0x86600a85248427 0x1a7210fc0150a45 0x543784221802a 0x8ae00a87e6844b) (w 0x203a117c01505e5 0x5417a4235802a 0x91600a8c4a8487 0x206a129c0151959))) (q (q (w 0x54420425d802a 0x9ae00a8a2284cf 0x2562124c0150491 0x544ea426d802a) (w 0x7ae00a81ea84df 0x1a00ac0150115 0x22e14e82cf05ae 0x21c32386491419)) (q (w 0x21e2ef83d31582 0x20d2139c53d1069 0x325c0ff427d8a72 0x8d664882348503) (w 0x2fca145c64f109d 0x36c115428d87f6 0x3e0f8800e81b7 0x313a0f8c50d1789)))) (q (q (q (w 0x116447d422b85c6 0xa5637387608527 0x40214cc7a5135d 0x17a409941018dbe) (w 0x2362f8808c8267 0xe214dc6e706a1 0xb2c0e9403985a6 0x6462f2819083a7)) (q (w 0x284a08fc4ab023d 0xb644bb42098412 0x49e2f481268547 0x7fa0b4c32502d1) (w 0x284c15842a996fa 0x6fe15781be855b 0xca02bc2e900ad 0x10cc41a40338a92))) (q (q (w 0xac621d8834855f 0x20d215dc42b1069 0x157c41a42bd8872 0xb0e2b088348583) (w 0x20d216dc5631069 0x10bc41a42df8aca 0x3ae075883485c3 0x20d2072c0e51069)) (q (w 0x159c41a40df81be 0xbbe21a883485db 0x20d2178ca9b1069 0x2a2441a42f39926) (w 0xbe629b883485eb 0x10f217dc5351069 0x15dc0d442fd8a4e 0x54c16d85a48353)))))) (q (q (q (q (q (w 0xc0e0f8803e82a7 0x2192187c1ad0539 0xc5418240d381a6 0xc2418c80d2860b) (w 0x1b9407140d38602 0x9bc03a80aa8623 0xc4e3728d728157 0xa7218cc0eb0619)) (q (w 0x6be5b481af0486 0x1b9412c82470451 0x56c05d84e08453 0xbcc1c8839507d6) (w 0x92c68c8257007e 0xb7c4d480eb005e 0xc4c586830d05da 0x92e372869b0682))) (q (q (w 0xc862718a311425 0xc8e03288c110c9 0x103a194c2df005d 0xa746998391134a) (w 0x15cc0cf432d8616 0xca617683288667 0x29219ac347168d 0x29613982f908b6)) (q (w 0xbe219bc09f115d 0xfc421f434794d2 0x231c27083b11736 0xbec17c810f17b2) (w 0xd2e1d88aac821f 0xd4644e84a31a89 0xd5e2718bcd1a5d 0x16741b4cd31007d)))) (q (q (q (w 0x237c34689dd019a 0xd0435d856b04ae 0x12742d440cd8dce 0xdd607582f886e7) (w 0x226a1bbc49d0cd9 0xb6c017437d829e 0x17ac12d42db8582 0x195c3448683042e)) (q (w 0x2a7a1c0c03d093a 0xa921c3c03f1136 0x2ec5154135826a 0x1a6c152829d0486) (w 0x8dc05dc4a50dc6 0x8fc05d4237849e 0x129411b80470d12 0x17dc12d40478dc6))) (q (q (w 0x12943448683042e 0x85e17982f88177 0x8de681890d053d 0x93e29f8b050585) (w 0x23212dc2c305f5 0x96411f817f0cae 0x712046c0ff0bee 0x3fe1a988c501aa)) (q (w 0x5720bfc2af05f5 0xbea1c4c5730a86 0xe3616d838b857a 0xbc1c7c0e505f1) (w 0xe8615e8618873b 0x279208ec3530239 0x4721d1c0950a2a 0x47612c88c50dca))))) (q (q (q (q (w 0xe9e0e3898110c9 0xeae37382c30d75 0xba046c08d00a9 0x186435283ad855e) (w 0x2afc5408ba0875f 0x2dfc10581e10c52 0x78637f87870e22 0xe821d6c3ad0c31)) (q (w 0x30ac4da43a18cc2 0xaf415882af007e 0xec657a8ba70c32 0x83a1dec511142d) (w 0x26842e385c5032a 0x153c3a88338877f 0xc6401f43c18aa6 0xc661d88af50cc2))) (q (q (w 0x18621d1c14b0745 0x22fc30c43b18562 0xf360a588b8878b 0x3941d889ed05e5) (w 0xc6619d8318879f 0xe4633c86750721 0x95c318876f0731 0xf4616082db113a)) (q (w 0xb2640482c90f45 0xf4e2b885731061 0x1fac3ff82b31061 0x272a159c8130f56) (w 0x26421eac02f110e 0x160405942dd85ba 0x20ac4af40b38f8e 0x160440187f11052)))) (q (q (q (w 0x3ac4e643d7997a 0xabc13e83cf879e 0xc1d28a0687bb 0x7a613081e88007) (w 0x192a1d2cb3b104d 0x207a042c085137e 0x221c017821701ca 0xb0c12d82af0562)) (q (w 0xeb631983ac87c3 0x50c1a6c58b0699 0xf962fc87da8287 0xf961f282b50285) (w 0xfa1f3c58b19c5 0xad44b943f386ea 0x1b14290895e87fb 0x1e3c2f68b7687ff))) (q (q (w 0x16142c38acd04c2 0x128c03f44018d82 0x1aec18a888706fe 0xbe407288c50807) (w 0x18f41d286e30586 0x1a6c14088090d86 0x1026404821d080b 0x2b4454a88e90f7d)) (q (w 0x1fdc17c82fb019e 0x8b43c6835b0586 0x1a6c40482810812 0x11cc3ed4409909e) (w 0xd8c35f88010cba 0x102e6388d1b1016 0x35741eb83170a41 0x102c36184051722)))))))) (q (q (q (q (q (q (w 0xa04204880918ba 0xdd21ebc84f0d36 0x271418544058586 0xd3c34189630d6e) (w 0xd8c411430b8dc6 0xc2c204c63d0d86 0x2a401f84051012 0x129437185e9069e)) (q (w 0x1024621430b87ae 0xd3c01f84050616 0x202425286e30152 0x1e32185c3d70bd2) (w 0x35bc17c435b86b6 0xd3c01f8b0f0b52 0x129437182c30152 0xf5c185835b0bd2))) (q (q (w 0x16a46b882f88617 0xc2c689434f8b46 0x151c0b1430b909e 0x269c2f5816e86b7) (w 0x15ac35d88870946 0x18b43718af50d4a 0xc5c3ea416f8c9a 0x89c57b837f0f7e)) (q (w 0x25b414083e50c96 0x200c04287d686ff 0xa0412688c106fe 0x8b4427808592da) (w 0x1a6c2fe85bb02de 0xe941f0437f8616 0xc2c361863d0d4a 0x1f6445087da87af)))) (q (q (q (w 0x8521f2cd0f07c3 0x2ec31e882316ba 0x1aec44383dd07ca 0xf5c4058c2d0ad6) (w 0x18b444286e306fe 0xf7404e40bb8616 0x85631686e30586 0x1fda05dc0bb109d)) (q (w 0x1b8c16186bb068e 0x51441443478c5a 0xd1c0598b3b0fb6 0xa044b6822d1182) (w 0xdfc05d884f0d36 0x14440ac40bb8616 0xf5425185a30b52 0xbe420680e505e6))) (q (q (w 0x51637182c3080a 0xcac43f83db1031 0x14cc57b87cb0402 0x23043ce863d1406) (w 0x20241b182810d86 0x1a6c05d81450fc2 0x13842888858828b 0x35a45cd815989b2)) (q (w 0x1b8c161825b05f2 0x12ac6b68b9085e7 0x1f8463883630d86 0x2ec0a282f31012) (w 0x3820a2c84f0d36 0xd2c0ac40e186aa 0xb0c12d82f901c2 0x1a520acc6e30d36))))) (q (q (q (q (w 0x34a185c4ab1732 0x18243fb881907b6 0xc2c3488af71852 0x16ec12688c10f3a) (w 0x18f45018809056a 0x213c0ac87e1049a 0x34e0a2822d0176 0x9342558bf51ab9)) (q (w 0x2ec179814518e2 0x34e42787e101a6 0x5163ce8af71851 0x4a43258af70f7d) (w 0x9343c688c1062e 0x16ec14083010612 0x213c40487f712da 0x5bc30d822d03ae))) (q (q (w 0x1a6c31685fd0c9a 0x15ac201412981a6 0x1b8c361863d0d4a 0xa041b181598c5a) (w 0xa3a15ac7e10d36 0x170c2e085bd096e 0x30fc14887150326 0x934460879d0bda)) (q (w 0x8b44b687e1028a 0x1a6c14085fd056a 0x2ec09482f301a6 0x2ee0ff884f1012) (w 0x34e161838f1189 0x101c12282e108d5 0x9464383870b9e 0x221c1c081850946)))) (q (q (q (w 0x226c5a680d30d76 0x1a6c37182c3080a 0x69c5a480b48253 0xedc03140b58bd6) (w 0x19141fb836b0e2a 0x212440c87b90f46 0x2b1c51a8c470f96 0x1b0c460863d169a)) (q (w 0x2cec1d281830f3a 0x18e25585bb0b1e 0x33c5e486070a61 0x2d7438a823d03d2) (w 0x71c4c38cc50006 0x16040e481fb00ea 0xbdc3e588271092 0x18c1b283670956))) (q (q (w 0x16a2001c69b0252 0x8f43448d6f0d6a 0x30640d6849d0cae 0x90c0d7829d046e) (w 0x1b8c00180b5158e 0xbea001c8090d36 0x17ac0d385d70696 0xffc3fb40638586)) (q (w 0xd843e583170f96 0x3840318a010fee 0x1a6c37180030586 0x182418040639012) (w 0x257c18b825f1422 0x21243fb87cb13fa 0x18c34d88090956 0x28a001c0bb0006)))))) (q (q (q (w 0x18e17c82fb0576 0x1aec44384a3069d 0x28e16186e301a6 0x28c03182130049) (w 0x34c20286bb110e 0xb0c00180bb0dc6 0x257c54a8b90804b 0xbe43fb80cf06c2)) (q (w 0xc031c2c30d36 0x272012c809004a 0x27616186e301a6 0x211c03180d91019) (w 0x27408786bb0c46 0x10746b785a90946 0x9412d82f9158e 0x31c405d86e30586))) (q (w 0x152c57340258006 0x2e145ae40638956 0x2760018025104e 0x20642e285ed041d) (w 0x9841318b85108e 0x12ac63886950f96 0xa38f3a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,628950013149180486661992079481),(2,449221575695813872622077860534568731607079),(3,1144037462735388731),(4,7416460412427028340857),(5,9371981919625543467102),(7,1058457525413044379),(8,15704498285),(9,141574580396885357287116658316582544719896),(10,3894675784362769435458886202875945),(16,1062973220608024745),(18,628950013149153446917923872858),(19,224855228514332),(20,138553499295917),(21,9445746381770938818713),(24,8781695141207252492488),(25,449219582158053862214076055295554146762773),(26,128658363621468),(27,222656339492894),(28,8301940157311861727385),(29,6715299459798464421944),(32,8486493184586101096538),(33,1058458074095050908),(35,626468994803785417821389250735),(36,2576140868346676281985163791155224),(37,14352138903129663479854),(38,563003285641469984),(39,409860005240684563),(40,106663500767381),(41,1044962121640239257),(42,9445804952206467145897),(43,4706076166052045251199259276157017),(44,15704498268),(45,65303964042992285740579936975064383513),(46,77380034145970025576013993),(47,89620667891861),(49,50033685078045),(50,69825498456095),(52,436897547869921309),(53,7121289989798891954336),(54,905329640121639065),(56,633897239908258390006736224430),(57,9335124481717365645500),(60,21103583724320458166969515725975396375),(62,7600932357313037353111),(63,1153052362329948209),(66,35560743570459108101252054840351965246),(67,21103948859691642431037325390442119192),(69,9371954901876137574459),(70,77379960223868698278305945),(71,7896053243094320472216),(72,1067459227176861856),(76,873798943896756375),(77,117661166936153),(78,628950013149153459016913903737),(80,878301993499820183),(81,5152311464786523981839674878156865),(82,8634121188616233500762),(84,15503843529),(85,571996005928528658406322905113),(86,1040444775969775769),(87,1008889885723689025),(88,3246879187691219656712),(89,628938224572710055109330690100),(91,100616455266453),(93,1144053408674087094),(94,9371810782835945480300),(95,1040449723973427353),(96,9445746381770938720409),(98,557138306830746684840423358600),(99,255045269985422148583150600222),(100,9371765736944067092537),(102,9335115478367542452411),(104,27505866598602031528951835),(105,1139541012953653338),(106,1139534415615500477),(107,1270046982769172501),(109,117659958714422),(111,87421711769690),(113,9445804952208480411817),(114,102814874558554),(115,14462819367572122329153),(116,38388006940721396436082718),(117,102815008776282),(118,76473339754233057951359136),(119,9335124487764679598256),(120,129208120066204),(121,58829375463459),(122,1058449279075852442),(123,8301904131263621890201),(124,1013424828076974261),(125,9445872505653202575528),(126,328791912607907865),(127,1139534413736419488),(128,1148541613528064169),(129,1153045214430691535),(130,22971952030670855738851349),(131,9335115474518916300993),(133,1058448728917385385),(134,1144037463138140328),(138,1144053408606781499),(139,968374536541331609),(140,68010047175525681025196168),(142,1139541010806022297),(143,58830181064781),(145,8523096095),(146,1044962120633344158),(147,1040442027794686105),(151,8301904131263823159449),(152,7121258460752806936733),(153,1040450275071565960),(154,100616455315611),(157,1013430875927879833),(158,123153826037851),(159,66526963785748),(160,436900846807556125),(161,529894558579941704420613873695),(163,7933032306231729381545),(169,8302007725048556888154),(172,626468692572181854685938303032),(174,314474552489441286234153943064),(176,1071985918763180202),(177,2804202365919269502997),(178,100067035119783),(179,963840145353277510),(180,38388006810105460289937467),(182,1044962120431558750),(183,9335110974218159259835),(186,8302003213203733201049),(187,1071983718196240553),(188,139102986444973),(189,69822587354719135307448483),(190,105563317608481),(191,129207381893210),(192,15704498267),(193,1040455223410761911),(196,1013416031648415904),(197,562985691710423069),(199,8301904130714000335001),(200,4464440855001540378649),(203,1008911875889127488),(204,1013424828076957865),(205,2804229396313126699027),(206,864783497633407033),(207,314474552489441286234153943092),(209,2576106207839924273973089903493166),(210,8707921676262193103024),(212,4686036011202611175488),(213,8634121188614757245090),(215,8523260553799662952600),(216,21104030033894085026347268142419656732),(218,1153027620096876713),(220,2231332483792440363723157412331548),(221,127008023060633),(222,139104194666689),(223,572023676820955183),(224,8523364136591159443609),(225,21103583714413311185912600431264325657),(226,9335115474518916210848),(227,69827109249103),(228,66526762426438),(229,1139542113270898881),(230,10201538649),(231,2576103731656765689070443955601432),(232,17114652897),(233,4464440851152645595156),(234,106115154485414),(238,68726657867821),(239,737844302235972945069583220773),(240,170158797699025014444544477685569829453848),(241,69825901027375),(242,1044962120969011358),(245,69823731192417107279519769),(246,544988887333117977),(248,123709488226505),(251,1144052858850623581),(255,120),(256,2398355983549021437997),(258,968382784556253337),(260,123157584224345),(262,8523364137141049516191),(264,12550774938),(266,1139539913442025562),(267,990898583200088154),(268,123159866572952),(269,1040449724912951465),(270,100064081485887),(271,119311374549144),(272,2064564),(274,1157564759124213952),(276,42208120900179232100785279651366265001),(277,7527140876318724554900),(278,1144019870952112191),(279,833265998702641304),(281,8523595823),(282,117660629803072),(283,1040449725248503991),(284,141303016202415),(289,864792845361676440),(291,77380587516749996168175785),(292,117661167190105),(293,76473265962752613193048154),(294,864793395251372142),(295,1139534415614640148),(297,14362542169),(301,139103322062938),(302,8302025742749024190657),(307,15033630809),(309,15503392857),(310,9445746396616090452120),(311,1040454673654546582),(313,13557252186),(314,2454411745985482529617804351750172),(318,120959836307546),(320,12215287865),(325,1925246),(326,126451958227017),(329,1058458625595957434),(330,1139534414273323177),(331,18740416487087927969628169),(332,1153051811567378616),(333,9335065932722179866784),(336,1040449723704877209),(337,927847638392750233),(340,126458200129630),(341,572005537026818079),(342,139653010866246),(343,129206375243866),(344,129206240960602),(345,76774685616785895533510782),(349,113813212455002),(350,129206509461594),(351,105565196853305),(352,123709890863194),(353,139103322218586),(354,8707908164913152401566),(356,105563317805113),(362,569512871077555099568922353746),(365,123709890592858),(366,127005875314841),(367,139103053652058),(371,9445746396616224940189),(374,139103053258842),(375,113813078171738),(376,873787398689087578),(377,9335088452920816353370),(378,873787398823305306),(380,14765211738),(381,14765604954),(382,927853687049044059),(385,1013428127148654750),(386,851214418393251866),(387,981351220625164488163134259088009896659238940),(391,127005942538403),(392,9335124487766223102121),(393,1139540462862344379),(396,71335294367415394142429274),(397,2089050),(398,1013422079297888425),(399,14499483147946537852953),(400,123157584486489),(401,14462819364271641051182),(404,139103053381722),(406,77379886400860857977733303),(409,314474552489432278485143388212),(410,314474552858416692407604617260),(411,968380035039142047),(418,869297544702107805),(420,9371954898027645567072),(421,128656552321223),(422,572023678968455199),(424,8302003213204740022425),(427,118210923061337),(428,1663173),(429,28110882910728258867970069),(430,1135012665455501376),(431,544985588529815583),(436,9445660813378018607262),(441,1153045214430617760),(442,120958829715546),(443,1013430876330533021),(446,1076487319635632289),(450,1058459174680486046),(452,38388006895682101224931352),(453,129207381909594),(454,1058469621383135322),(455,120958829699162),(456,1067481217744994488),(462,990904080758308954),(464,1062978720179544154),(465,7933005281334423445657),(467,14462819377467256922158),(469,9335115474517104230490),(470,9335124487212507562074),(471,8781713157802972905562),(472,1071986469458436186),(476,64987179291726390381420702),(478,1013428127484199065),(479,272378244514564312919865278482),(480,37480279495273757880565804),(482,71939794188746146251808937),(485,129208187412646),(486,1153027618821628057),(487,1062978717226328154),(488,633896332808047295014534291546),(489,1144031959606616155),(494,8707921669663378333786),(495,64684394222759312779304998),(496,64684910866737102750179382),(499,837739355518279711),(505,990905180269953114),(508,9298023806544864845878),(510,544971292999606310),(511,314463973207783904729255837749),(512,172881721451254132284744354210975595274280),(521,123159664394323),(522,58829711106098),(523,9371810782835945480253),(531,963872582959571002),(532,8560329699926010437783),(546,1486237360290619461),(549,3579091739248066969677),(559,1135030263614251062),(569,4058752127208774099017),(575,123159329726664),(579,1040445327000658083),(612,68725383028765),(613,3210107306630955065382),(626,4686017989107922690089),(627,127007418818718),(649,4685864840329158909977),(663,36573806496007914122526766),(665,12215287859),(686,37480242601799905119141916),(693,139103322218668),(700,3579064714901120802847),(703,38388006940710949129388062),(705,9445746396615688069279),(719,30789882642451),(728,56630956286002),(729,572010485164736543),(732,4464404833902310891568),(741,7933005284634569138345),(758,69825901109295),(764,69824827367455),(768,968384434159337630),(769,68725584363544),(783,129758144315550),(793,139104127639708),(794,69521499237614443184046118),(800,481942341645951023),(805,4095654622004349616158),(807,2089195),(822,1013430876397641885),(823,968380584862081186),(824,1751970081216643102),(827,968380584862081193),(831,8301940156211544694937),(850,130857655820461),(867,572015982655692862),(869,17114710209),(873,2089213),(874,17114833089),(891,216058464321554),(892,216059135492124),(893,218257487577106),(894,220457182003228),(895,224855362748446),(896,12175328522440708546626),(897,3252489),(900,217708402933788),(901,220457316237342),(904,213860246470686),(905,77379554418017075207798958),(906,217708537167902),(908,3219755),(909,29017724957496355705962526),(912,1144052852273717341),(913,128658296160306),(917,3219739),(918,102266125508775),(920,68727597621325),(922,8301904131263621832864),(924,3219787),(928,373834506958184477),(930,26374463522),(932,873797844385079445),(939,572010485097439291),(942,77379554359467530467483801),(946,3252551),(948,123708011520153),(949,1062978718501462174),(951,71335294340409189943607457),(961,123158188736637),(964,69825297080375),(966,864793395251372126),(968,1071980419862765737),(974,69825095802911),(979,69825901060143),(983,819747501359702073),(1006,1013420430365892761),(1026,3679795838814065516420644456109508010994679826),(1045,9371999949412451016790),(1046,30240126828569),(1054,8486511197879192567903),(1055,1053965466496483421),(1065,963870387896254526),(1068,100065961246871),(1069,8707908152265479807038),(1071,123159664599129),(1072,864791195288543289),(1073,972895730301067417),(1074,215509513912350),(1075,2877989338365145890834),(1077,255040736181516669650198741022),(1080,69826370822199),(1081,106115422920858),(1082,105565599539308),(1083,123153825914971),(1085,7896044233144138448954),(1087,2878034374362090684444),(1091,139101912670395),(1092,1035945575461929048),(1094,4464575970687882510377),(1096,1044962120767660190),(1098,17114833071),(1100,129208120066218),(1101,16040911006),(1102,112163139592373),(1103,9445746393866909065376),(1104,572013783632502857),(1107,139101912703165),(1109,2398355985198288879658),(1110,9445602263833614033056),(1111,106115154485398),(1112,69825498669118),(1113,127008023011478),(1115,68725651284027),(1117,572005537026818127),(1118,139101174456474),(1120,8523472958),(1122,16980484252),(1128,9445872504002122948784),(1129,572014334193713231),(1136,69826370871351),(1137,572010484828954679),(1138,118209782390937),(1140,8523287544602980450359),(1141,127558852731087),(1144,4464535454236302303257),(1146,1139516821214789801),(1151,9445602263833278406807),(1152,118211527385238),(1158,968387181864665239),(1159,1044962121572966568),(1161,106115154436265),(1162,70126220762173494508462216),(1165,9335124481718238183617),(1166,213310356422684),(1168,544971292999589924),(1170,572015983460884535),(1171,817073675336435017756311044138),(1172,292764765124861984),(1173,3062501818947275628572),(1175,2072628),(1180,1044962120432017571),(1181,1071983718196240547),(1183,8781690621113876734121),(1186,3468384250458863493145),(1188,2089153),(1189,544986137950068761),(1190,8302003213204337139848),(1192,9445804952208547635401),(1193,436900847075991577),(1199,69826370871355),(1201,1071984270166532259),(1204,270248416993779748),(1205,23576045938027306682605586),(1206,102266796671027),(1208,6577414194),(1210,8633941019887496151101),(1212,1013422079297913013),(1213,4686017983609559326745),(1216,69824827285535),(1218,4464575988282216226838),(1220,130857655943324),(1221,129208119910569),(1223,127006546518185),(1224,127005942538409),(1225,8781695137907845111984),(1226,103366643687581),(1228,123156108107928),(1229,129205234262179),(1233,68726725288027),(1238,1058473471284715696),(1241,572007186361409606),(1246,69825498374175),(1247,499930348655099951),(1251,129205234262189),(1252,15906726044),(1254,16040943774),(1256,103366643687583),(1259,123709488177350),(1264,100063678767145),(1267,105561505759291),(1268,69825498636310),(1269,106115154305177),(1272,4464440855001540362265),(1273,3468384250458058186777),(1275,4611978784842518552624),(1278,105565599555647),(1279,15905824860),(1281,130857387614409),(1282,32039412254177979615526942),(1285,172884213550882510722986643721084022784024),(1287,69825901322319),(1288,53881573171253),(1292,17114603713),(1293,38386272807148185243189276),(1294,1008921229187940551),(1296,571989592027619350),(1299,118209849516185),(1302,1153027619828392096),(1303,58829979541554),(1306,109962438058089),(1307,129208187412678),(1308,6612323053149471331787553427234824),(1309,69825297129531),(1310,4464440851152175808532),(1311,436899746893176857),(1312,101167351996575),(1313,2072696),(1314,53332421287961),(1315,8523364142088851988633),(1316,544967994061987881),(1319,572010485164736591),(1320,6815147147372599261565236942282777),(1322,22972025781609006702493714),(1323,32439351549981),(1324,51682952798230),(1325,7121289990348513550496),(1327,69825901289551),(1328,50583440891923),(1329,18444782921879008325203193786251018258),(1333,14832083052),(1335,414379549733183538),(1339,490950638600290332),(1340,9445795942808658911405),(1343,50583642505284),(1344,23576414872910430543773720),(1349,1765480878152605755),(1350,562984042241605677),(1351,8560118012050081652872),(1353,130857723322411),(1355,7932915187347213328423),(1358,101167352111267),(1364,92367097372725),(1367,51682952798278),(1369,270245118056144921),(1370,7121289988698977624212),(1372,968380584794800279),(1373,67706561323993566045421622),(1374,68725651234845),(1375,68725986779165),(1377,127008694264009),(1379,123709488029849),(1381,28413114401667861012906018),(1384,117661368910023),(1387,9445804952206936907949),(1388,51683221266458),(1389,100617461948569),(1390,8302025743848334434464),(1394,138554371817629),(1397,139104194748618),(1400,129208120172745),(1401,4685765759488022167590),(1403,571987942693027887),(1404,869295345141883030),(1406,14362288217),(1409,123708548587673),(1412,69825498406943),(1413,106115422920874),(1414,139101174456490),(1415,9445746396615218028697),(1416,22971952030670855738851356),(1417,105565331071033),(1420,56826413176181623748255826),(1421,4685725226541284319257),(1422,698225990808482368784529850389),(1423,571987942693027871),(1424,1751970081485447198),(1427,4685869359323694096457),(1429,129205167055002),(1430,8707921675158453280930),(1432,68725584363540),(1433,8389353532),(1435,6577119251),(1437,69825095983166),(1441,572007186361409558),(1443,69826169856062),(1444,118209782268063),(1445,68725584175133),(1447,117658147291287),(1448,118209849516191),(1450,100067638526034),(1453,633893008114343298655744934040),(1454,69826371084375),(1455,490950638130528284),(1458,9335115478366401601705),(1459,114912455409822),(1460,15503581353),(1461,1040455223410811082),(1462,112162871140533),(1463,1013424828077023413),(1465,123159664648254),(1466,32989040255001),(1468,1144045712696983711),(1471,8389492833),(1473,490928097672495149),(1474,139653682085999),(1475,68726725025851),(1477,69826370789423),(1478,4464404833902042333206),(1480,9371999958213174616116),(1482,8389140509),(1485,126457461932231),(1490,101167352062115),(1491,1071986469458370723),(1493,3837197517698202148902),(1494,69825901371471),(1495,117659958665270),(1496,968374537346662553),(1498,571989592027619366),(1501,118761685704863),(1504,6715299441656589901906),(1508,6577381426),(1509,101167352111273),(1516,102265051635863),(1517,12483723315),(1523,314468810276265557482871078942),(1526,70126220762172394527023240),(1527,864788446912536744),(1529,126457259958377),(1535,8781713156156255903913),(1536,8634112153374935605300),(1537,864793391560220775),(1538,64683730027401910205997096),(1539,8389492827),(1542,1153049062788407472),(1544,8707921659766498492578),(1547,118209782292633),(1551,53881908682805),(1552,3800403120837884174366),(1555,126455112474729),(1556,4685950432361981526046),(1558,139103993028781),(1560,8781713156155114905769),(1561,56826302738952798155849876),(1565,1071970524526592195),(1566,127005875413161),(1568,17114652865),(1571,109961364316249),(1579,8523265057948307865736),(1587,15033409629),(1591,123159664648287),(1592,15705358435),(1593,105564391546937),(1594,128658296529007),(1596,8634112172071532355688),(1599,495454789863006246),(1602,128651384119358),(1604,15033933949),(1607,15033376857),(1612,495455339820146730),(1614,100065759666233),(1617,1071984270166769703),(1618,117656267792479),(1619,873787398487720084),(1620,105565599539292),(1621,9445809449759787311264),(1627,112162736873626),(1633,128658296528990),(1635,8707903658013849297071),(1641,8781713157804248031390),(1646,1071986469458272429),(1647,70126220865768382243831944),(1652,139650460467310),(1653,139654017269942),(1654,70126220802706440843501704),(1655,77379517465979383048380571),(1658,8265105217605241397306),(1662,8486367067297953923135),(1663,1135030263882686522),(1664,7084387492799728959540),(1665,127005942538415),(1666,1053968769125630079),(1668,1035945570160394329),(1673,1053968769528283263),(1678,9371999958215457046632),(1680,103366643802285),(1681,15033409596),(1682,13422764121),(1683,123158725075033),(1684,105565331120222),(1685,12684599404),(1687,13423018073),(1688,1153027620096827552),(1689,9445602263834016809135),(1690,1008906380478488630),(1706,810731503931039785),(1709,873798943896707223),(1716,1153045214430683337),(1719,105563922063512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e442e283c913ad 0x2b1c00a40b58f9a 0x2d45c288470802 0x12ac63882870146) (w 0x1ae469040a39092 0x1adc4ca40b58ad6 0x2d42d68047118a 0x1b8c25281f1007e)) (q (w 0xc05140479776 0x2ec34d809d004a 0x2fcc28680468147 0xc05d809d0146) (w 0x97c3fd40479012 0x1a544238c030f9e 0xc34d84ab18e2 0x52001c047004a))) (q (q (w 0xc4274015812e 0x9625185a28007 0xc12023c6bb110e 0xb0c17c86bb019e) (w 0x2b1c0c88794813b 0x16e405987ad0f8a 0x1e7432582270462 0xd844af88c1013a)) (q (w 0x18b42fe80bb0dc6 0x1fdc40480030d36 0x186c07d81d70bd2 0x16ec326816f1316) (w 0x2ec001862d0dc6 0x19c494827e8147 0x2b1c2d487a30272 0x16fc00080c68167)))) (q (q (q (w 0x209c4d98b5d100a 0x1f2c031891d0166 0x1ce438882f70bfa 0x17b43ce8a0f10ca) (w 0x221c2518443062a 0x564616856b0d76 0x1a6c423862d0dc6 0x202434d82bf042a)) (q (w 0x18f4549809c8167 0x1b8c3fb836112be 0x89c2dc409d8c5a 0x1fe43e68c290d86) (w 0x77c49040b599fa 0x1f2c063c25f062e 0x1c643fb8361019f 0x2d42f68a0f10ca))) (q (q (w 0x1a6c2fe809d0f3a 0x2ec00180a30166 0x17a440c40a39012 0x2ec371898b01f6) (w 0x1b8c02340b38006 0x271a023c62d09c6 0xc023856b0d72 0x18f403f81ce808f)) (q (w 0x34041b082bf094a 0x1fe2c787c10f8a 0x1fc3fb8361018d 0x17b450788650e32) (w 0x17f4371879d016a 0x274281869b0c5a 0x28c27f80b3008e 0x7fc42788090006))))) (q (q (q (q (w 0x1c42023c83b0007 0x2ac3d1407f8102 0x1d040344081817e 0x27616f817e80d3) (w 0x9ba051cca5008d 0x28840248075014e 0xfc410c84d88157 0x27c44d803f1406)) (q (w 0x2ce05f826f035e 0x804531800104e9 0x1f2c03487e10a66 0xa84086406989f6) (w 0x7ac3d180690102 0x15ec2bb86bf0c8a 0x1f82034c7cb0afa 0x1b0c3fb83630166))) (q (q (w 0x1a6c15f806912be 0x28c02380031092 0x24943f040699012 0x1382040c849108e) (w 0x31fc1e48005002a 0x2c2002c2870b8a 0x305c00b87a302fa 0x14613828d0bc2)) (q (w 0x1c5439e876d0e06 0x1f2c2f680370dfe 0x2044248b85108e 0x15ec34d82bf09f6) (w 0x31c405180470afa 0xc43b880900d2 0x5602d8952800b 0xf2414f81770485)))) (q (q (q (w 0x5e4f48aaf00ea 0x5c3e380150f3d 0x5cc13a4017850e 0x5dc000859f0f72) (w 0x27a405383c912d6 0xa1c4138017055a 0x1c9c43284fb0282 0x63e582bf0e16)) (q (w 0x131c00a80bf0f45 0x219439387cb0002 0x18f4321870b0d36 0x1b0411980650fee) (w 0x212469482871476 0x20240018005008e 0x40028cc28003 0x130406b8ad88003))) (q (q (w 0x7fc000884e800b 0x1625580048003 0x15cc073879d0e56 0x153c22540158a82) (w 0x17041fe87e0802f 0xebc1768216806f 0x193402dc3b1174e 0x1f22034c0010c5a)) (q (w 0x1efa03ac7f51156 0x26fc11387d50b72 0x93403a80651852 0x2aa03ac96d057e) (w 0x201c3eb87ed0afa 0x1e340428075098e 0x75c034822d049a 0x17f42dd864d0c36)))))) (q (q (q (q (q (w 0x1a6c15f80010c5a 0x18f402d40698006 0x410e862d0d86 0x21ac3df405b9012) (w 0x1c6401b80c70d2a 0x211c32488650fee 0x25b412680651182 0x8b440482bf1076)) (q (w 0xc34d806900b6 0xde42780010bfa 0xf7202dc8870619 0x18b41e7805b05be) (w 0x1fdc4c5811480b7 0xc5c1ff406580b6 0xafc03287cd0ff2 0xdc02d80030d36))) (q (q (w 0x1c6406740378002 0x1a6c3fb87a70646 0x16c2fe8047006e 0x402d89fd0002) (w 0xde0ff8809109e 0x2f9a023c8771a51 0x1c9c0444015802a 0x12ac2d9801480cb)) (q (w 0x281200ac5410ae6 0x14a41198a0f073e 0x16cc5f38017097e 0x5200bc5730956) (w 0x5a00ac5fd0eae 0x17f441d8015032e 0x5e2a08016802b 0xc01b80150001)))) (q (q (q (w 0x7fc0018c8f109e 0xe2558b548003 0xbea000c6d30001 0x2d0a00ac8e915a2) (w 0x37c31940378106 0x1a604e82f9020e 0x1aec18680dd0c65 0x203ac0010682)) (q (w 0x307c413406980d2 0x1d41c240818fc2 0x182c545830880eb 0x2b2c37c80d10842) (w 0x18c524811f0b6e 0x97c2c08a11082a 0x168c22b834a810b 0x1b9c161825b09b2))) (q (q (w 0x15ac03a40898002 0x43738c2d161a 0x28e6aa87b880eb 0x131c438836d0155) (w 0x2e6c42c82728157 0x21ea058c4d909b6 0xe2c1f940b399ea 0x2ee1588272816b)) (q (w 0x1f7c3d088f11049 0x31e29f82f8817f 0x33e25585411631 0x7d2068cc6f0f11) (w 0x2c340358a5b174a 0xb5c1a088bd1332 0x1454431406b8002 0xe8c57c860081af))))) (q (q (q (q (w 0x206bc09701ae 0x18ac30940d9961a 0xce40af84450046 0x1d3c3c086fb0eda) (w 0x12b438887150dfe 0x298452784c50d1e 0xde435583c1147e 0x81c0338a450002)) (q (w 0x1e8c2a0894a8047 0x38a06ec2a31076 0x4372864d0c5a 0xa8400e891481c3) (w 0x37c46240e785ae 0x53c16182f9038a 0x61c5da40fb8002 0x93c0e281cb0baa))) (q (q (w 0x41a08394821f 0x45408787f6822b 0x1f843d187cb00ce 0xfc0a78357077a) (w 0xa043728b6911d6 0x9642f5829501ce 0x436a884f0002 0x9bc42c80a4821f)) (q (w 0x4a62f584d907de 0x20ec3d181ed0f95 0x50407081288283 0x9642f580e70432) (w 0xf3444d41298002 0x1b94094811d0622 0x4a608781ff0002 0x2d9a0a2c8ff04dd)))) (q (q (q (w 0x51444d868b127e 0x6ec1f488d1114e 0x412c86e50252 0xe52087c10f0bd6) (w 0x1b940a781c501aa 0x1372094c0010c5a 0x2e6c08380a10b36 0x1864251849d05fa)) (q (w 0x18b409489cd01de 0x53c1cb40a18002 0xfc24e80ee8253 0xb5c4898129139a) (w 0x431682590dca 0x3bc05082f281df 0x414a810f04b2 0x31c400182f28143))) (q (q (w 0x1c8a0a2c10f0142 0xd0419641598956 0xb5c5ed815f8002 0x2840ac80010dca) (w 0xfa0acc145021e 0x244c0af8bd906ee 0x96c17c8b9b09c2 0xb5c09481590586)) (q (w 0x43c12c86e5028a 0x2860508001052a 0x144414d8add020d 0x40ab811d05d6) (w 0x290c0a080a18142 0x2e6c4e68aea8283 0x136c26c80b1013e 0x28410c810f0282))))))) (q (q (q (q (q (q (w 0x190443880228163 0x31d44168b751636 0x1f8442487a30a66 0xa04050883b108e) (w 0xefa011c10f17e6 0x1f346008b37137a 0x8c3e487c50f7e 0x43c5f98c710142)) (q (w 0x9cc1768bd88047 0x136c26c8b9b05f6 0x5040ff802300d6 0x864133810f0162) (w 0x8e369884f0142 0x2d944e688ff1201 0x2344453862d00aa 0x412c85f70dca))) (q (q (w 0x1aec5bc8b5a80d7 0x1b9446888a700aa 0x2c600082590bee 0xb5c1cc899905f1) (w 0x504194838f1a0a 0x17dc37288d1114e 0x231431c800104b2 0x284011806b0162)) (q (w 0x1b4c42786d3021e 0x2c600b883a8047 0x229c47a41419a4e 0x4175809d028b) (w 0x290c2fe8140813b 0x284011809d00d6 0x33a2035c6d3109e 0x31d4369813d0496)))) (q (q (q (w 0x43c0358c170002 0x2840008023023a 0x8e34d86d3109e 0x1ae0ab80ff0181) (w 0x1a2402a847f15d5 0x18b400082590dca 0x29041cb405581de 0x9643728055139a)) (q (w 0x51202ac00105ae 0x96437285f711a2 0xaa204ec00105ae 0x205a050c5bb0aee) (w 0x2fcc63880a108e6 0x8c04e88270b76 0x204ec1ff00aa 0x2e1404e40a1931e))) (q (q (w 0x211c02a80a10d7a 0x127412e40558142 0x8c1618913007e 0x96416b8129052a) (w 0x206204ec0010dca 0x15414a809d1142 0x211c01188270002 0x238c5d740558142)) (q (w 0x31bc444409d8826 0xdb455d40a190be 0x229c35d853f10a6 0x2842fb88d1011a) (w 0x38431682590dca 0x434d81ff0046 0x23602d87f700aa 0x1fdc046809d104d))))) (q (q (q (q (w 0x2c4011805500b6 0x17f40ff802310be 0xd4c4e683ac811b 0xb0c1d5817900d2) (w 0x14ba034c0010c5a 0x2ed441381950b02 0x286140896d0fee 0xc4c24e86511235)) (q (w 0xf84050807580ea 0x8c046829500d2 0x434d862d03fe 0x236070884700aa) (w 0x2ebc04e882b10e1 0x1af44b687f70d2a 0x2314072830c813b 0x41a082290143))) (q (q (w 0x17742fb8c788163 0x1af434d809d0162 0x16ec638802300aa 0x154001409d811a) (w 0x27404685bb18e2 0x27606887e08007 0x307c3e640b18fee 0x5b2060cc710fc6)) (q (w 0x20ec2bb81c90792 0x1a6c00180c10bd6 0x3060ff8055011a 0xd0408a89d1007d) (w 0x2a402e40d18002 0x30441480d10cae 0x1b9401180b1048e 0x1a6c001800104b2)))) (q (q (q (w 0x1cac1d3400380aa 0x16cc11980050346 0x162c085411676 0x1aa02ecc711791) (w 0xfa035c0010dca 0x1745b4810301f6 0x1a6c161896d043e 0x414a86e50046)) (q (w 0x23402a800300d6 0x1ac1248bc080bb 0xc14a802300aa 0x1742c084b10002) (w 0xeaa02ec023104e 0x236000834101a6 0x2c62c0824905a9 0x33406886b50205))) (q (q (w 0x96437285eb16d2 0x2c441340c18002 0x87c04680c10956 0xc14a806b00ba) (w 0xe011800100aa 0xc011c6d3109d 0xe5412b83288007 0xb64462815b0626)) (q (w 0x22f40af80e501d6 0x15600086e50682 0x243c49c82f50149 0x2a42f483e903ca) (w 0x16e02d810c80bb 0x1fc2035c64f0006 0x41bc8007000a 0xc1a4885f0006)))))) (q (q (q (q (q (w 0x2cb409a4005909e 0x44457580f1139a 0x364189899b001e 0x1ac0028341117a) (w 0x4001864f0c5a 0x154086400583fe 0x1ae00280030636 0x372052c0030219)) (q (w 0x1b2c3e584ab0cb6 0x7fc00080a5112a 0x95c0fa406b80d6 0xa94698839502d6) (w 0x57c16c8b4f1332 0x1ac1a088bd01b2 0x1600086e5000a 0x292035c32104cd))) (q (q (w 0x6cc5a440a58da6 0x44457580f1139a 0xc4c4cd800f03de 0x2941a088bd01b2) (w 0x1400180010c5a 0x20ec067884e800b 0x14052834100aa 0x1634d80010da6)) (q (w 0x3cc022842310cd 0x68c56c85290b66 0x22c42a084ab027e 0x15cc36086430466) (w 0x1c00b800106f2 0x213c41d86d30006 0x3e41d84fb0da6 0x41a080a10495)))) (q (q (q (w 0x3c18d80070fee 0x71c43340078006 0x6fc1d480f30106 0x12a452c85790102) (w 0x21243f082ad18de 0xc6c41d88270f96 0x14003885f001e 0x16c007831b109e)) (q (w 0x16001800f0636 0x130c25f8a4906b5 0x1e25580f3145e 0x349a002c00503fd) (w 0x12007c2670012 0x72c0de40058d36 0x44a5853f0626 0x5e3d187cb0956))) (q (q (w 0x66c03b814901f9 0xc7c52a8733009e 0x28bc2618a4904f6 0x12ac4a5854b0a8e) (w 0x11612f80670a06 0x41bc87cb0fee 0x5c00180a30b1e 0x1ee442487a3000a)) (q (w 0x57c3fb40178006 0x253427f8827010a 0xa6c09d801f1032 0x21243f082d90956) (w 0x55c37380030f96 0x1ee40028001002e 0x72c53c40178006 0x12942f480ed0ad6))))) (q (q (q (q (w 0x40ab86e70276 0x12746558072809f 0x55c3738511077a 0x1143d140558002) (w 0x4002858f06f2 0x13e28d804e808b 0x24740c6807f0df5 0x1b1c5da8a210e12)) (q (w 0x1c0318a490776 0x25c42db85b506da 0x114027881909fe 0x1e00284e5108e) (w 0x1ca022c14f0725 0x1c8c389849d0cae 0x1b9c001822f1a66 0x41a082870a66))) (q (q (w 0x6345d5405b800a 0x1bdc52a886504ee 0xd7c01b8b27060e 0x16d42db8063023e) (w 0x13c51a881912e2 0x209c27485810e46 0x16c0ab8d3100aa 0x12ac00387f70682)) (q (w 0xc3e588490a66 0xa0400080050dce 0xc3dc8017050e 0x4ec04d40078046) (w 0x4271808904a6 0x2aa449740178586 0x24ac53740238006 0x9e40b8855d02c6)))) (q (q (q (w 0x97c5248a5704ee 0x1aac18a88a70886 0x2343fb858f0002 0xdcc1b44037800a) (w 0xdc1d588c502aa 0xb0c00086e70f96 0x1c01180fb002e 0x7fc00187b9000a)) (q (w 0x1b9c0128106800f 0x1d200bc62d0002 0xe52012c0010c5a 0xea40b340378ede) (w 0x1843d186fb0a22 0x9e4559870902e2 0x284403189691492 0x110c27184ab04be))) (q (q (w 0x1aec0838017062a 0x1fdc52180690c5a 0x286442786e7004a 0xda00bc001000a) (w 0x5c06a856b04ae 0x290c011862d0f96 0x400286e7000e 0x634d80030f72)) (q (w 0x41104003909a 0xdd410882da800b 0xcfc1ca400781d6 0x8e15581b0802f) (w 0x169417c86ef1add 0x9628684a51ad2 0xde07289c9079d 0x162c362812b1309)))))))) (q (q (q (q (q (q (q (w 0x12942f48682809f 0x5e0aa801680ab 0x188c008864d17fd 0x8cc325405b8bd6) (w 0x16045ae88bb0556 0x28742e940618962 0x440d2864d135a 0xac431040638c46)) (q (w 0x1a1c11c8bee80cf 0x186c2f484a500aa 0x2472039c64d00d3 0x2caa025c04b1696) (w 0xc3203ac0b5006e 0x43dd4077806e 0x206000863a80ff 0x1ea2041c0010add))) (q (q (w 0x440840858002 0x23600087e88113 0x2b92050c0010449 0x467f40a38002) (w 0xa60008028814b 0x1c82058c00108bd 0x41fc40c18002 0x33e000835c819b)) (q (w 0x1c42000c00103ed 0x1b12068cb211716 0x5c4e440d38b0e 0x1934377825901c6) (w 0xf43288070802f 0x192c074819e807b 0x1b0411985b3149e 0x200a038c5430ae6)))) (q (q (q (w 0x1dac55c40d58352 0x2e6c15884e1013e 0x29da06cc38b05f6 0x4da06ecb83168e) (w 0x2cac01f814d0126 0x37606e8b868127 0x2cec52f81690d65 0x227a070c5490e62)) (q (w 0x38e0a786ef094a 0x33d43f7804f010d 0x1b12027c85f0fe2 0x1f6a043c58b06e2) (w 0x1c0401940e58352 0x34e1b880d28067 0x3a616d817f0739 0x12076c33d138d))) (q (q (w 0x150c19940ef84e2 0x213c41d826701e3 0x16c40e140f381de 0x9941b68bb50092) (w 0x34c50787e119d2 0x3ee15e848a8093 0x19bc30d816b0115 0x22e00282cf0762)) (q (w 0x15cc04583371399 0x13ec0cf80590c46 0x20ec3fb8c6716fe 0x3bc0028379109e) (w 0x36207ec0030f06 0xb3c311801107a2 0x35a206cc0050dde 0xb3c37780d907a2))))) (q (q (q (q (w 0x136206cc0050022 0x142868bbb0772 0x444e6868881ff 0xb3c09481038c46) (w 0x41e00280f90dde 0x2fcc48980e30605 0xe2c64240e3984e 0x11b429f855902d2)) (q (w 0xfc3578c070d62 0x1bbc12c8129020e 0x4360028913059e 0xc9425f845310fd) (w 0x12ac0698549064e 0x211c06c8b33141e 0x74c25e8a5081a7 0x9c40c81390ee6))) (q (q (w 0x156c07f83250b52 0x1abc358853f0ab2 0x3e43d1850301a6 0x1e9c2c78ac70dde) (w 0x14423810d0f72 0x3f4071884f0fee 0x62c2ac80dc81a7 0x1fdc4fe80d9916e)) (q (w 0x211c42780dd9012 0x1c6a071c00301a6 0x308403c40fd963e 0x288431f86b303c2) (w 0x26f45d68265176a 0x1f846748c670f4e 0x211c427883b0fee 0x3bc1bc80e3001e)))) (q (q (q (w 0x4145984079800a 0x40a07fc0ef1666 0x9640cc83d10b06 0x14377801105c6) (w 0x2bdc46080fc8207 0x3f61b682650f12 0x213c3fb87e10092 0x131c03c858f108e)) (q (w 0x3643fb404981c6 0x8b4423884f1012 0x12607180030092 0x9b203cc55b1579) (w 0xa4c1e1814f161e 0xabc30c846b139a 0xba06cc6ef05b6 0x3e431180d90cda))) (q (q (w 0x77416d86b11092 0x1e9c01181f9064a 0x13a4254883b00f2 0x1fdc41381a901c2) (w 0xde40248847109e 0x20f40054079800a 0xb04251825c8017 0x243ae889d01c2)) (q (w 0x96437785130f46 0x9941b6888d0f72 0x1fdc41387e1013a 0x12403c8847109e) (w 0x211a024c003000a 0xc427804901ba 0x1e629f89fe8093 0x32a04ec0ef01e1)))))) (q (q (q (q (q (w 0x140ab82e50a22 0x44603831a81b3 0x122070c64f01bb 0x4443a40e39292) (w 0x124071864f01e3 0x33e5c380ce8093 0x32a2024c0490005 0x328c26540e38a92)) (q (w 0x25144f9863d0792 0x33d43ea87f10d82 0x1e7a082c7ff0f32 0x1eac3d0879711c6) (w 0x43e5bf87a0821b 0x446038af100b9 0x22ba02ecaf10436 0x28dc09283e30132))) (q (q (w 0x142f482cf061e 0x22bc5a782f8822b 0x164008853f180e 0x1408a812700ba) (w 0x43c03d80aa80bb 0x40528d351442 0x2bc402480590022 0x14024805d0012)) (q (w 0x1ee07287de8003 0x2ae413884f0a26 0x43203dc07b0fd5 0x3c00081050156) (w 0x17a41bc805d0012 0x3843c180050092 0xc5402281248003 0x4542f480110d62)))) (q (q (q (w 0x12400286ef059e 0x14fc13640458002 0x188c4e486af02aa 0x2b0c377864d00aa) (w 0x1e441be873480ab 0x53c136405d800a 0x119c66f40ab8dde 0x94412b802f007e)) (q (w 0x226c16289930146 0x6c05580e58bd2 0x1ac429f831500ba 0x154561801100b2) (w 0x12400080450012 0x30f40024045800a 0x17a456d812480ab 0x41600280490157))) (q (q (w 0xbe4653811b1391 0x26402a82f500e6 0x6b40928a3707c6 0x1a2086c5e90796) (w 0x4342a486af0c46 0x15fa034c0550c9a 0x7640dc410d838e 0x12a40d882330c8a)) (q (w 0x2e1c1928803010e 0x21e35881090fee 0x1ac42a48975017a 0x60c03480111952) (w 0x124000810504d6 0x30c401f4069808a 0x1cb41e540bd9136 0x69412a864d0c36))))) (q (q (q (q (w 0x425280490bd2 0x2f43a480c4820b 0x1f745f6813307c6 0x17a428d82e90032) (w 0xaca05ec005094a 0x1a40008ac3010e 0x316022804904d6 0x1ac44ba8ca90a92)) (q (w 0x41400880bd021f 0x2f602280010092 0xf7c11881431851 0x19fc358824d019a) (w 0x17f4578828b1392 0x8b400080490b76 0x2f4311804500d2 0x119c0404105800a))) (q (q (w 0xba400c8a8f0836 0x43c00284a50a36 0x17a405e8623020a 0x20602280010092) (w 0x25d43578087082d 0x216a043c0110d62 0x109c4fb884f0482 0x8b4043823501b6)) (q (w 0x12942f481bb01c6 0x114040807300d2 0x21a05ec0490002 0x20400080731586) (w 0x11402480bd04d6 0x1fdc0678ca8817b 0x1cc05e80cf8022 0x12404080450002)))) (q (q (q (w 0x8d45c384268103 0x301c0a989c8817b 0x2f404340db8c46 0x6ec28d80db0c46) (w 0x129402280490102 0x2043118c070002 0xf7c0c383ca810f 0x33411685e915e2)) (q (w 0x12404380690d62 0x1a602280810c46 0x1a44ba80cf0189 0x188c04386b10d5e) (w 0x40e880450102 0x2ec04c40018092 0x8dc5a781ad007e 0xe8445781d51a06))) (q (q (w 0x162022c005059e 0x188c603406998ce 0x21e0638ca88103 0xb3c02283a10159) (w 0x23ac11b4045800a 0x114317889d0722 0x10a04cc005059e 0xb94142874900de)) (q (w 0x30a2021c005113a 0x9941b68af7163e 0x1fdc3f0884f0177 0xc6c05ec5fd0b76) (w 0x26602480990092 0x292062c64d0789 0x12407b807b002a 0x412c83790636))))))) (q (q (q (q (q (q (w 0x226200ac0050a7e 0x7462b872d0062 0x188c31886af002a 0xa2c4d6889d018a) (w 0xb8c4c585eb04b2 0x26400080490c9a 0x5942ed4015800a 0x186430d804515a2)) (q (w 0x402480150c9a 0x44c04840318132 0x2724167830f1866 0x14317889d0c62) (w 0xb940a88090808b 0x2ec0594091800a 0x29602485bb00f6 0xde405286ef05cd))) (q (q (w 0x14fc4278001043e 0x227402280910d5e 0xc4311862f1392 0x17f40248099002a) (w 0xbc200ac0050636 0xc61d880df19a6 0x33740f382f5007d 0x21c1d88031005e)) (q (w 0xe8430c861b055e 0xbe02480150c9a 0x1fdc017862313cd 0x29c0794015802a) (w 0x4693802f8c06 0x8342438cd28063 0x331c30c861b03e6 0xc437780f915ae)))) (q (q (q (w 0x19341bc8015059e 0x2f400280491882 0x5404080491882 0x213c03088268063) (w 0x17f400085bb0136 0xc40248c41002a 0x1f9200ac01501c6 0x155443f40318176)) (q (w 0x3f44de86430c8a 0x16ec01887e119d2 0xc9400a81090092 0x44357803b0063) (w 0x14c697403b802a 0x2daa022c5eb09c6 0xb3c11b89790576 0xc43584061800a))) (q (q (w 0x319c03080150022 0x1fdc263884f006a 0xd42a48049002a 0x972018c0150092) (w 0xaa030c00501f2 0xec015c0050dde 0xd429f8c6700c2 0x4435883150092)) (q (w 0xc400a884f0fee 0x12401a85490002 0x600a80f1002a 0x602018c8af0009) (w 0x6000831b002a 0x19c200ac4a90045 0x1b0a011c91d1436 0x400140358c8a))))) (q (q (q (q (w 0x1ac00780048003 0x12632880fa8077 0x15541928b090045 0x16435880c1107e) (w 0x142011c011157e 0x1174177822b00be 0x964343848b0146 0x1a52028c0050092)) (q (w 0x249c17f81db0e8a 0x1d941ec85cd10a2 0x1c5439c839b030e 0xdbc545867703aa) (w 0x142638b090d86 0x18f441d8c71109e 0x11b424d804900a2 0xa9c270809f007e))) (q (q (w 0x172c2fb83fb1226 0x188c4d1404981ae 0x126c328868680a3 0x1448688ae80bf) (w 0x164028805e80c3 0x17dc02485491076 0x126489806104b2 0x18d2028c16102fd)) (q (w 0x1cb40288c710046 0x329c178822b005a 0xf241f584890e92 0x25c08b818709c2) (w 0x244c030846d1762 0x51c26c4051800a 0x18415380510432 0x1fdc0248bf31226)))) (q (q (q (w 0x29c30140498002 0xde4017804880a3 0x2394002402f8076 0x17e2a880588093) (w 0x2a7411f866f00ce 0x18603081d50476 0x19e3db82cb0f41 0xe2c13981111391)) (q (w 0x8c32882bd0116 0x19c002806108da 0x1fdc00082a70092 0x2394079402f805e) (w 0xbe1bc802f000a 0xe2c030c1111311 0x2c2033c2bd04e6 0xbea035c15d0f12))) (q (q (w 0x812030c27300c2 0x3042040c2b11736 0xbec01481111392 0x2ad2014c08104e6) (w 0x1364270889d0172 0x19c03083f5055e 0xa46758005001a 0x8c002802f0012)) (q (w 0xde4427806b0af6 0xec01780a70fee 0xae43f040299076 0x29c3018028810f) (w 0xbc01d8001193a 0x20604080608053 0x254669862316fd 0x20400683f509c2)))))) (q (q (q (q (q (w 0x8c674863d00ce 0xde4427806b0af6 0x2401d80a70fee 0xa401780010f5e) (w 0x1f7a006c83b000a 0x32040c7b7056e 0x29c06480810712 0xec01780290f5e)) (q (w 0x9ca006c3790002 0xa617d80830222 0x244c5d2807d115d 0xa415882bd000a) (w 0xbe00082a700d2 0xb43178ba51821 0xa9c0178069055e 0x2a746ad402d8002))) (q (q (w 0xaf400282a3115e 0x187a014c0290562 0xa4157862f13d6 0x20ec00082a700be) (w 0x1e8c16587b88053 0x40168029005f 0xf4c2a1819e8053 0xa442f83791076)) (q (w 0xa642780ef001a 0x1fbc36282891309 0x467a87f1009e 0x9941b68a8c805b) (w 0x1d3402682cd1416 0x1e9c58487111502 0x29c004802d157e 0x2eb442f83790002)))) (q (q (q (w 0x2e00280ef0016 0x20ea016cc9d0001 0xb4427800b8016 0xb6014800d036e) (w 0x3243d789e10015 0x34014802d0002 0x1ac418a81b48017 0x964083800d8dde)) (q (w 0x4ba014c00b000a 0x2a016c00506a2 0x2c0818005001a 0x8414c8d68801b) (w 0x21c30140218dde 0x340168021188e 0x2c00082a70052 0x2545168174801b))) (q (q (w 0x55c00f80218196 0x34c3d780090a22 0x1bbc00082a7001a 0x12006c0050016) (w 0x1da4005403b863a 0xa60008029193a 0xb6c44e825701ed 0x1bbc0ab85a90582)) (q (w 0xbc026c00501f2 0x13e00080290016 0xb6c0158b6f04b9 0xae1cb800504ae) (w 0x13c3d7800902ae 0x2c3778001054e 0x13e0028029001a 0x180a005cb030015))))) (q (q (q (q (w 0x29c005805f8136 0x2005c04f001a 0xc0058029005e 0x3616480008017) (w 0xa6001800b0f05 0x13e04482c700fd 0x2c0148ac70591 0xf9c009407d8002)) (q (w 0x209c40c81c70b1e 0x213c04d88090bda 0x29c01c8bf3108e 0x1f40db80290016) (w 0x36005800d000a 0x2c0068c730001 0x4e5898000801b 0x143ee85f700ad))) (q (q (w 0x2c00680128053 0x86c12c80e68017 0x291c002400d8bd6 0x4005800d005e) (w 0x1fdc0b48d22801b 0xbbc1d983c70886 0x6b46ad83ed08da 0xa9c05681d5115e)) (q (w 0x180c5b980050002 0x3442f80a7024e 0x263c000802f0016 0x3642780030016) (w 0xc455c8c3b12f1 0x8dc32b83f11276 0x17c0014013800a 0x4c0538127009a)))) (q (q (q (w 0x2c00082a7001a 0x2c000898f005e 0x154513819c801b 0x340058001054e) (w 0xa9c05480ac8027 0x193403380ac805f 0x29c017805f01e2 0x4c4c8819d009e)) (q (w 0x400682a70016 0x4e2f588ea801b 0x1d246538c0705e9 0x4c27388b3000a) (w 0x96403685eb00c6 0x6840bd4013800a 0x4c001402f800a 0x4e00082a7005e))) (q (q (w 0x254214889b0ba5 0xa9c01685eb0026 0x212009c00b0002 0x3272016c08d0572) (w 0x4e000800d0026 0xc603f82b70119 0xa0c4e480430c35 0x52c04a80c300de)) (q (w 0xac41578223007e 0x193403380610c96 0x15ec0118ce90bfa 0x3c035809d0afa) (w 0x3243fb83790b76 0x7c00582a7014e 0x20401887af0012 0x14000800d0026))))))))) (q (q (q (q (q (q (q (w 0x55c2888020801f 0x2400f800f0dde 0x415380130f5e 0x3272007c005001a) (w 0x340048001001a 0x5440984013800a 0x1412c80c51392 0x8e03480028043)) (q (w 0x327400580130042 0x972009c001001a 0x4bc44e84a3181a 0x1bbc12c85eb00da) (w 0x34ac02e4021800a 0x87c56e404380b6 0x226c01d8469029e 0x10c0cc868b0d1a))) (q (q (w 0x4c3778021005a 0x415385eb04b2 0x14007800d0016 0x1ec15b8c048017) (w 0xde404080c90062 0x3400087f7001e 0x17c01540138016 0x1bbc01880a7054e)) (q (w 0x1ebc004801302ae 0x3c00680010016 0x40068b13000a 0x193c00180dd0003) (w 0xcec03b40018002 0x2006c0050017 0x180c005c0050016 0x4e693800f80d2)))) (q (q (q (w 0xcec43986df19dd 0xa010c00504b2 0x29c036812f0026 0x1400082e50676) (w 0x30cc59680b68027 0x1a4076899b1392 0x241a28127031e 0x400982e50676)) (q (w 0x2540ba4009800a 0x55c37780d91a62 0x419d8d270136 0x55c0c4402b800a) (w 0x2400f802b001e 0x4c172833b014e 0x2600180050002 0x419d8b190515))) (q (q (w 0x2007c0050956 0xabc139401380ee 0x45b68001006e 0x401b830d000a) (w 0xb664480128057 0x14174899117e5 0xee01680688063 0x42c01b838d0125)) (q (w 0xb7468e4043800a 0x2b1c01c80310086 0xc600280010076 0xbea014c02915f9) (w 0x2a3c20d82db06b2 0x642fb851b094a 0xe6002803b05d2 0x10e13e82af196d))))) (q (q (q (q (w 0x14085803705b6 0x16429f8040809b 0x40268c790a22 0x116022809a8083) (w 0x13e2f5851100a5 0xcbc2548b270afd 0x212440c88270bf2 0x1ac402780539012)) (q (w 0x440048041008a 0x342020c001009a 0x205440e8981038e 0x2c9c06840558fb2) (w 0x1f84413858b0952 0x247402a8d291092 0xcc419780590ab2 0x2fcc022804f0d62))) (q (q (w 0x4400480411012 0xe44278001009a 0xc6001803b0062 0xe605382090c05) (w 0x2402340418062 0xc4020884f008b 0xa42a48a7e8083 0x146c00c841b076a)) (q (w 0x10401885f7094a 0xa669280508033 0x6600180310032 0x112018c0d5100d) (w 0xe6427803b0072 0x10a01dc0ab0009 0x1429f8d13006e 0x16418a80768083)))) (q (q (q (w 0x402080438d66 0xcbc4698334808b 0x31c440488471092 0x443588559009f) (w 0x309c000853f00ea 0x16418a801280a3 0x213c02880138d66 0x14600c80090076)) (q (w 0x15fa020c0410001 0x43202ac1c70bf2 0x209c424832f069a 0x1ac400488090fc2) (w 0x429f80750022 0x164311807280af 0x6ec02b805b8d5e 0x1444278009008a))) (q (q (w 0x209a022c0390032 0x82c2f6804b0e62 0x8d468486af0d66 0x2405386030a92) (w 0x20c427486028097 0x29c01d80490096 0x9a4032403b808a 0xd8c5798b8d0e16)) (q (w 0x2a5c3ce81e3141e 0x20243dc88470fc2 0x2184053804b098e 0x16a024c0050012) (w 0x213c00480490a92 0xe400c80450076 0x4402986b08077 0x4009853f00ea)))))) (q (q (q (q (q (w 0x24563884f0136 0x12a009c03b0072 0x4640e04045958e 0x1416984e30136) (w 0x7c05380450c06 0xe400c8013109e 0xa5c1c140138076 0xe9c091812d1472)) (q (w 0x1d943b98b21092a 0x1be448e88c10c8a 0xd8c4708709004e 0x20646948849065e) (w 0x349440487b90fc2 0x4242ac80410b76 0x14fc03a80110d62 0x24430858f0002))) (q (q (w 0xa40008043146a 0x6401d80130072 0xc0708003109e 0x4e16880048013) (w 0x1200cc2e30009 0xd0c002401f8676 0xe643980048053 0x1201dc2cf0009)) (q (w 0x3bc5884041915a 0x11654780048087 0x12024cb0b0009 0xc64002404b836a) (w 0x82c22980fe800b 0x417b86b3097e 0x734028c4ab0a92 0x14e1bc80090016)))) (q (q (q (w 0x2d202bc1ef0091 0x301c000805714d6 0x272401e405380a6 0x10412c871302aa) (w 0x212463a8c98807b 0x10c0fe8847109e 0x1abc2ad85590d62 0x14c008800105ee)) (q (w 0x144357404186f2 0x13401640518a92 0x2e545af404d8002 0x732029c05114fe) (w 0x82c029805b8012 0x14e2a48b330d5e 0x1642ac804f109d 0x10600880410d62))) (q (q (w 0x1cbc58e839f0065 0x114c01386fd0eda 0xcc41978b310d5e 0xbdc02886b3097e) (w 0x9e25585490002 0x2fc41285811089 0xa407a40338012 0x401b802d01d2)) (q (w 0x38402085fd00a6 0x9ac013800a806f 0x1062fe8009006e 0x10c0fc81ab0091) (w 0x17ac00c802f0ab2 0x424000837905ee 0xdc00886b100b2 0x14e0208068809f))))) (q (q (q (q (w 0x1e8c3dc89f11031 0x10c101820701ca 0xbdc02983750ab2 0x42429f83790002) (w 0xdc00886b100b2 0x24020804f0036 0x241bc826b00a2 0x3a40164041806e)) (q (w 0xdc000864d0d4a 0x242fe826b004e 0x258c10b402d806e 0xbec1ba88911136) (w 0x14fc00080438bd6 0x13e016803700b2 0x19c2028c02d00d1 0x28f40e9812106f6))) (q (q (w 0x212440c8a51097a 0x2b0c42787a30f72 0xcbc48e86f90ee2 0x424020804f1012) (w 0x1ac4028858f0ab2 0x2401b826b00b2 0x209a01bc02d0022 0x1ac4197884900aa)) (q (w 0x104404884f0022 0x1642a48037005a 0x1e405a4037805a 0x160008057000a) (w 0x7c004803b011d 0x1c072403b8002 0xc6c0168180800f 0xf2016c003006e)))) (q (q (q (w 0x1bbc02b801f0032 0x3a40148076806f 0xd61b280348053 0xdc1bc80f30019) (w 0xc000802d184e 0x1bbc025400d8012 0x400f800d0046 0x82006c02d184e)) (q (w 0x309c000800d0202 0xfa006c02d17e6 0x2d445e589cd12a2 0x4e01685dd0026) (w 0x188c00980470055 0x2fcc63380a10d5e 0x340168003184e 0x132453b4013909e))) (q (q (w 0x4c10588270e62 0x16435986af0bfa 0x4e02d800318ce 0x42fe80270051) (w 0x2024197857e8043 0x12a40e382ab1092 0x1ac429f8025104e 0x840088059180e)) (q (w 0x2fcc004884f0026 0x16c006802d0006 0x1e8a006c00301c2 0x1400640138012) (w 0xfc0758038800b 0x400680a916d2 0x16ec03880328047 0xa2c5788025801a))))))) (q (q (q (q (w 0x8c2a48059001a 0xde4004826b00ba 0x4006898f003e 0x2c0fa8048803f) (w 0x34676802f0002 0x64004801d008a 0x20ea005c02d0bba 0x340008017001e)) (q (w 0x2c2a480590a92 0x14fc021400b803e 0x34000804d00b2 0x25ec010883a801f) (w 0x9ac14588090026 0x3c0058009001a 0x2e070800f0302 0xec01080250009))) (q (q (w 0x28d4578884f06f2 0xb4004800d04d6 0x31bc05740058016 0x14010803118ce) (w 0x340048af104d6 0x2c016884f146a 0x1524003883a800b 0x6c0008b7f00b2)) (q (w 0x340028011146a 0x6005802d0012 0x209c42480350029 0x4245618809065e) (w 0x2dfc35880591076 0x14008826b0002 0x28d40068009109e 0xc070800b005a)))) (w 0x3fe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h95 h106 h111 h114 h120 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R Z1823 u164 164),Z2704⟩,⟨Z486,(R u122 Z1310 122),(R u71 Z1991 71),(R u120 Z2904 120)⟩,⟨(R u6 Z647 6),(R (R Z1450 u61 61) u157 157),(R u42 Z2238 42),Z3351⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z1610 u64 64) u160 160),Z2394,Z3810⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4111,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,Z1866,(R (R Z2752 u113 113) u125 125)⟩,⟨(R Z521 u67 67),(R (R Z1372 u89 89) u123 123),(R u120 Z2049 120),(R u122 Z3090 122)⟩,⟨(R u7 Z691 7),Z1487,(R Z2271 u106 106),Z3417⟩,⟨Z928,(R u1 Z1649 1),Z2479,Z4024⟩⟩,⟨⟨⟨Z368,Z4144,Z368,Z368⟩,Z1163,(R Z1903 u69 69),Z2819⟩,⟨Z570,Z1389,(R (R (R u42 Z2140 42) u58 58) u170 170),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z755,Z1511,(R u42 Z2330 42),Z3519⟩,⟨(R Z977 u148 148),(R (R Z1742 u66 66) u114 114),Z2607,Z4049⟩⟩,⟨⟨(R u42 Z431 42),(R u57 Z1225 57),(R u70 Z1946 70),Z2844⟩,⟨Z612,Z1411,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3300⟩,⟨(R u1 Z804 1),Z1538,Z2358,Z3642⟩,⟨Z1032,Z1774,Z2656,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),Z1830,Z2713⟩,⟨(R Z496 u3 3),Z1328,(R u71 Z2003 71),(R u120 Z2909 120)⟩,⟨(R u6 Z653 6),(R (R Z1454 u61 61) u157 157),Z2242,Z3375⟩,⟨Z900,Z1628,Z2399,Z3823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4126,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1879,(R (R Z2776 u50 50) u56 56)⟩,⟨Z528,Z1376,(R u57 (R u42 Z2067 42) 57),(R Z3103 u123 123)⟩,⟨(R u7 Z701 7),Z1492,(R (R Z2297 u61 61) u173 173),Z3441⟩,⟨Z935,(R u1 Z1656 1),(R Z2485 u111 111),Z4030⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4148 u50 50) u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1187 u8 8) u56 56),(R u6 Z1915 6),Z2824⟩,⟨Z577,Z1394,Z2181,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R Z763 u8 8),Z1517,(R u42 Z2335 42),Z3550⟩,⟨Z988,Z1746,(R (R Z2618 u59 59) u179 179),Z4055⟩⟩,⟨⟨(R u42 Z440 42),(R u57 Z1232 57),(R u70 Z1951 70),Z2858⟩,⟨Z619,Z1415,(R u42 Z2226 42),(R u120 Z3307 120)⟩,⟨(R u65 Z824 65),Z1545,Z2369,Z3661⟩,⟨Z1039,Z1780,(R u120 Z2679 120),Z4075⟩⟩⟩,⟨⟨⟨⟨Z161,Z4100,Z161,Z161⟩,(R u70 Z1091 70),Z1846,(R (R Z2724 u61 61) u181 181)⟩,⟨Z504,(R (R Z1344 u59 59) u155 155),Z2022,(R u57 Z2927 57)⟩,⟨(R u70 Z668 70),(R (R Z1479 u89 89) u125 125),Z2256,Z3382⟩,⟨Z907,(R Z1635 u95 95),Z2439,Z3868⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4131,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z1884,(R u120 Z2783 120)⟩,⟨(R Z553 u140 140),Z1380,(R u57 Z2076 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1497,(R (R Z2302 u61 61) u173 173),Z3469⟩,⟨(R Z945 u67 67),(R u65 Z1679 65),(R u57 Z2502 57),Z4035⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4153,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1198 120),(R u6 Z1923 6),(R u120 Z2835 120)⟩,⟨Z590,Z1403,(R (R Z2193 u59 59) u171 171),(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125)⟩,⟨Z777,Z1522,(R u42 Z2341 42),Z3602⟩,⟨Z1001,Z1752,Z2639,Z4061⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1269,(R u7 Z1967 7),(R u120 Z2894 120)⟩,⟨(R Z628 u69 69),Z1421,Z2230,Z3313⟩,⟨Z847,Z1550,Z2383,Z3690⟩,⟨Z1048,Z1789,Z2683,Z4080⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4106 u50 50) u114 114),Z187,Z187⟩,(R u70 Z1099 70),Z1850,(R (R Z2747 u113 113) u125 125)⟩,⟨Z512,(R (R Z1348 u59 59) u155 155),(R u120 Z2040 120),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u70 Z676 70),Z1483,Z2266,Z3388⟩,⟨(R Z921 u3 3),Z1639,(R (R Z2461 u64 64) u176 176),Z4018⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4139,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z1892,(R u120 Z2794 120)⟩,⟨Z557,Z1385,(R u57 Z2083 57),(R u122 Z3203 122)⟩,⟨Z739,Z1505,(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨Z957,(R u42 Z1698 42),(R Z2511 u50 50),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z421,Z4165,Z421,Z421⟩,(R u120 Z1207 120),(R u70 Z1938 70),(R u120 Z2839 120)⟩,⟨(R Z602 u5 5),Z1407,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3296⟩,⟨(R Z786 u72 72),Z1530,(R u42 Z2346 42),Z3632⟩,⟨Z1019,(R Z1768 u3 3),(R Z2645 u123 123),Z4065⟩⟩,⟨⟨Z477,(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),(R u120 Z2898 120)⟩,⟨(R u6 Z638 6),Z1429,(R u42 Z2234 42),Z3320⟩,⟨Z872,Z1587,Z2389,Z3754⟩,⟨Z1057,(R Z1798 u67 67),Z2693,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),(R Z1824 u164 164),Z2706⟩,⟨Z490,(R u122 Z1315 122),(R u71 Z1994 71),(R u120 Z2906 120)⟩,⟨(R u6 Z648 6),(R (R Z1451 u61 61) u157 157),(R u42 Z2239 42),Z3353⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z1612 u64 64) u160 160),Z2395,Z3811⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4123,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,Z1869,Z2753⟩,⟨(R Z522 u67 67),(R (R Z1373 u95 95) u123 123),(R u120 Z2051 120),(R u122 Z3091 122)⟩,⟨(R u7 Z694 7),Z1488,(R Z2273 u106 106),Z3424⟩,⟨Z929,(R u1 Z1650 1),(R Z2482 u111 111),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4145,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,Z1905,Z2820⟩,⟨Z574,Z1390,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z758,Z1512,Z2332,Z3524⟩,⟨Z978,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2613,Z4050⟩⟩,⟨⟨Z433,(R u57 Z1226 57),(R u70 Z1947 70),Z2845⟩,⟨Z613,Z1412,Z2223,(R u120 Z3304 120)⟩,⟨(R u1 Z806 1),Z1541,Z2359,Z3644⟩,⟨Z1034,Z1775,Z2657,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),Z1837,Z2719⟩,⟨(R Z500 u3 3),Z1333,(R Z2005 u111 111),(R u120 Z2910 120)⟩,⟨(R u70 Z661 70),(R (R (R Z1476 u89 89) u95 95) u125 125),Z2243,Z3376⟩,⟨Z902,Z1629,Z2401,Z3824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4127,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1880,(R (R Z2779 u50 50) u56 56)⟩,⟨(R Z550 u140 140),Z1377,(R u57 (R u42 Z2070 42) 57),Z3158⟩,⟨(R u7 Z703 7),Z1493,(R (R Z2299 u61 61) u173 173),Z3443⟩,⟨Z937,(R u1 Z1658 1),(R Z2486 u111 111),Z4031⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4150 u50 50) u114 114),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1191,(R u6 Z1918 6),(R Z2829 u56 56)⟩,⟨Z578,Z1395,Z2185,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z771,Z1518,(R u42 Z2336 42),Z3555⟩,⟨Z994,Z1748,(R (R Z2619 u59 59) u179 179),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1234 57),Z1952,(R u120 Z2888 120)⟩,⟨Z622,Z1418,(R u42 Z2227 42),(R u120 Z3308 120)⟩,⟨(R u65 Z830 65),Z1546,Z2371,Z3663⟩,⟨Z1041,Z1783,(R u120 Z2680 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4101,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),Z1847,(R (R Z2725 u61 61) u181 181)⟩,⟨Z506,(R (R Z1345 u59 59) u155 155),(R (R Z2034 u8 8) u56 56),(R u57 Z2928 57)⟩,⟨(R u70 Z670 70),(R (R (R Z1480 u89 89) u95 95) u125 125),Z2257,Z3384⟩,⟨Z913,(R Z1636 u95 95),(R (R Z2456 u64 64) u176 176),Z4015⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4132,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),Z1886,Z2787⟩,⟨Z554,Z1381,(R u57 Z2078 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z717 71),Z1499,Z2311,Z3470⟩,⟨(R Z947 u67 67),(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57),Z4038⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4156,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,(R u6 Z1924 6),(R u120 Z2836 120)⟩,⟨Z596,Z1404,(R (R Z2194 u59 59) u171 171),(R u120 Z3292 120)⟩,⟨Z778,Z1523,(R u42 Z2342 42),Z3609⟩,⟨Z1002,Z1754,(R (R Z2641 u113 113) u123 123),Z4062⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1275,(R u7 Z1968 7),(R u120 Z2895 120)⟩,⟨(R Z630 u69 69),Z1425,Z2231,Z3317⟩,⟨Z856,Z1552,Z2385,Z3696⟩,⟨(R Z1051 u69 69),(R Z1794 u67 67),(R u120 Z2690 120),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4107,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1851,(R (R Z2748 u113 113) u125 125)⟩,⟨Z513,Z1356,(R u120 Z2043 120),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u70 Z677 70),Z1484,Z2267,Z3390⟩,⟨(R Z924 u3 3),Z1640,Z2472,Z4019⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4140 u50 50) u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1895,(R Z2804 u114 114)⟩,⟨Z559,Z1386,(R u42 Z2124 42),(R Z3208 u125 125)⟩,⟨Z746,Z1508,(R (R Z2327 u105 105) u125 125),Z3501⟩,⟨(R Z972 u148 148),(R u42 Z1704 42),Z2594,Z4046⟩⟩,⟨⟨⟨Z424,Z4167,Z424,Z424⟩,(R Z1210 u72 72),(R u70 Z1940 70),(R u120 Z2840 120)⟩,⟨Z607,Z1408,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3297⟩,⟨(R Z787 u72 72),Z1532,(R u42 Z2348 42),Z3633⟩,⟨Z1022,(R Z1769 u3 3),(R (R Z2646 u113 113) u123 123),Z4067⟩⟩,⟨⟨Z480,(R (R Z1293 u58 58) u154 154),(R u7 Z1977 7),(R u120 Z2900 120)⟩,⟨(R u6 Z641 6),Z1430,(R u42 Z2235 42),Z3321⟩,⟨Z873,Z1590,Z2390,Z3756⟩,⟨(R u6 Z1063 6),Z1799,(R Z2697 u114 114),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4093,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),(R Z1825 u164 164),Z2707⟩,⟨Z493,(R Z1316 u89 89),(R u71 Z1997 71),(R u120 Z2907 120)⟩,⟨(R u6 Z650 6),(R (R Z1452 u61 61) u157 157),Z2240,Z3372⟩,⟨(R (R Z897 u66 66) u114 114),(R (R Z1613 u64 64) u160 160),Z2396,Z3816⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4124,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R Z1874 u5 5),Z2761⟩,⟨(R Z526 u67 67),(R (R (R Z1374 u89 89) u95 95) u123 123),(R u120 Z2054 120),(R u122 Z3093 122)⟩,⟨(R u7 Z695 7),Z1490,(R Z2275 u106 106),Z3425⟩,⟨Z931,(R u1 Z1653 1),(R Z2483 u111 111),Z4026⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4146,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R u6 Z1912 6),Z2821⟩,⟨Z575,Z1391,(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z760 u8 8),Z1513,Z2333,Z3545⟩,⟨Z979,(R (R (R Z1744 u66 66) u106 106) u114 114),(R (R Z2615 u59 59) u179 179),Z4051⟩⟩,⟨⟨(R u42 Z434 42),(R u57 Z1229 57),(R u70 Z1949 70),Z2847⟩,⟨Z616,Z1413,(R u42 Z2224 42),(R u120 Z3305 120)⟩,⟨(R u1 Z811 1),Z1543,Z2363,Z3645⟩,⟨Z1035,Z1777,Z2667,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4097,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),Z1839,(R (R Z2721 u61 61) u181 181)⟩,⟨Z501,Z1334,Z2011,(R u120 Z2911 120)⟩,⟨(R u70 Z664 70),(R (R (R Z1477 u89 89) u95 95) u125 125),Z2254,Z3378⟩,⟨Z903,Z1633,Z2404,Z3854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4129,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z1881,(R u120 Z2781 120)⟩,⟨(R Z551 u140 140),Z1378,(R u57 (R u42 Z2072 42) 57),Z3178⟩,⟨(R u7 Z704 7),Z1494,(R (R Z2300 u61 61) u173 173),Z3445⟩,⟨Z939,(R u65 Z1670 65),Z2487,Z4032⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4151 u50 50) u114 114),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1194,(R u6 Z1920 6),(R u120 Z2833 120)⟩,⟨Z579,Z1396,(R (R Z2191 u59 59) u171 171),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125)⟩,⟨Z772,Z1519,Z2339,Z3581⟩,⟨Z998,Z1749,(R (R Z2620 u59 59) u179 179),Z4057⟩⟩,⟨⟨Z450,(R u57 Z1235 57),Z1958,(R u120 Z2890 120)⟩,⟨Z625,Z1419,Z2228,Z3309⟩,⟨(R (R Z840 u89 89) u113 113),Z1547,(R Z2380 u106 106),Z3670⟩,⟨Z1043,Z1784,Z2681,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4103,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1848,(R (R Z2726 u61 61) u181 181)⟩,⟨Z507,(R (R Z1346 u59 59) u155 155),(R (R Z2035 u8 8) u56 56),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z673 70),Z1481,Z2258,Z3385⟩,⟨Z916,(R Z1637 u95 95),(R (R Z2458 u64 64) u176 176),Z4016⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4133 u50 50) u114 114),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),Z1889,Z2788⟩,⟨Z555,Z1382,(R u57 Z2080 57),(R u122 Z3201 122)⟩,⟨(R u71 Z723 71),Z1500,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3472⟩,⟨(R Z950 u67 67),Z1693,(R u57 Z2505 57),Z4039⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4157,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1202 120),(R u6 Z1925 6),(R u120 Z2837 120)⟩,⟨Z599,Z1405,(R (R Z2195 u59 59) u171 171),Z3294⟩,⟨Z781,Z1528,Z2343,Z3610⟩,⟨Z1003,Z1760,(R (R Z2642 u113 113) u123 123),Z4063⟩⟩,⟨⟨Z474,Z1286,(R u7 Z1973 7),(R u120 Z2896 120)⟩,⟨Z633,Z1427,Z2232,Z3318⟩,⟨(R (R Z868 u2 2) u50 50),Z1553,Z2386,Z3749⟩,⟨(R Z1053 u69 69),(R Z1795 u67 67),(R u120 Z2691 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4108,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),Z1852,(R Z2750 u125 125)⟩,⟨Z516,(R (R (R Z1370 u89 89) u95 95) u123 123),(R u120 Z2045 120),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u70 Z679 70),Z1485,Z2268,Z3412⟩,⟨Z925,(R u1 Z1644 1),Z2476,Z4020⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4141,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2806⟩,⟨Z560,Z1387,(R u42 Z2135 42),Z3211⟩,⟨Z751,Z1509,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3505⟩,⟨(R Z973 u148 148),(R (R Z1716 u2 2) u50 50),Z2601,Z4047⟩⟩,⟨⟨(R u42 Z425 42),(R u57 Z1220 57),(R u70 Z1941 70),(R u120 Z2841 120)⟩,⟨Z609,Z1409,(R (R Z2220 u105 105) u123 123),(R u120 Z3298 120)⟩,⟨(R u1 Z795 1),Z1533,Z2353,Z3635⟩,⟨(R Z1025 u5 5),(R Z1772 u3 3),Z2647,Z4068⟩⟩,⟨⟨Z481,(R (R Z1294 u58 58) u154 154),(R u7 Z1978 7),(R u120 Z2901 120)⟩,⟨(R u6 Z642 6),Z1434,(R u42 Z2236 42),Z3323⟩,⟨Z876,Z1601,Z2392,Z3757⟩,⟨(R u6 Z1065 6),Z1805,Z2700,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4094,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1074 6),Z1828,Z2712⟩,⟨(R Z495 u3 3),Z1322,(R u71 Z2000 71),(R u120 Z2908 120)⟩,⟨(R u6 Z651 6),(R (R Z1453 u61 61) u157 157),Z2241,Z3373⟩,⟨Z898,Z1627,Z2398,Z3817⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4125 u50 50) u114 114),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),(R Z1875 u5 5),Z2762⟩,⟨Z527,Z1375,(R Z2059 u72 72),(R u122 Z3094 122)⟩,⟨(R u7 Z700 7),Z1491,Z2276,Z3427⟩,⟨Z933,(R u1 Z1655 1),(R Z2484 u111 111),Z4029⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4147 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1186 u8 8) u56 56),(R u6 Z1914 6),Z2823⟩,⟨Z576,Z1393,Z2170,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z761 u8 8),Z1516,(R u42 Z2334 42),Z3546⟩,⟨Z982,(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2616 u59 59) u179 179),Z4053⟩⟩,⟨⟨(R u42 Z437 42),(R u57 Z1231 57),(R u70 Z1950 70),Z2850⟩,⟨Z618,Z1414,(R u42 Z2225 42),Z3306⟩,⟨(R u65 Z821 65),Z1544,Z2365,Z3651⟩,⟨Z1037,Z1778,(R u120 Z2678 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4099,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),Z1842,(R (R Z2722 u61 61) u181 181)⟩,⟨Z503,Z1336,Z2016,(R u57 Z2926 57)⟩,⟨(R u70 Z667 70),(R (R Z1478 u95 95) u125 125),Z2255,Z3380⟩,⟨Z905,(R Z1634 u95 95),Z2435,Z3866⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4130,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),Z1883,(R u120 Z2782 120)⟩,⟨(R Z552 u140 140),Z1379,(R u57 (R u42 Z2074 42) 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z706 7),Z1496,(R (R Z2301 u61 61) u173 173),Z3446⟩,⟨Z942,(R u65 Z1673 65),(R u57 Z2499 57),Z4033⟩⟩,⟨⟨⟨(R Z391 u137 137),(R (R Z4152 u50 50) u114 114),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u120 Z1196 120),(R u6 Z1921 6),(R u120 Z2834 120)⟩,⟨Z580,Z1402,(R Z2192 u171 171),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩,⟨Z775,Z1520,(R u42 Z2340 42),Z3598⟩,⟨Z999,Z1751,Z2630,Z4058⟩⟩,⟨⟨Z459,Z1237,(R u7 Z1965 7),(R u120 Z2892 120)⟩,⟨(R Z627 u69 69),Z1420,Z2229,(R u120 Z3310 120)⟩,⟨Z845,Z1549,(R Z2381 u106 106),Z3689⟩,⟨Z1045,Z1786,Z2682,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4105,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1849,Z2742⟩,⟨Z510,(R (R Z1347 u59 59) u155 155),Z2038,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u70 Z674 70),Z1482,Z2259,Z3386⟩,⟨(R Z919 u3 3),(R Z1638 u95 95),(R (R Z2460 u64 64) u176 176),Z4017⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4138,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),Z1890,(R u120 Z2793 120)⟩,⟨Z556,Z1384,(R u57 Z2081 57),(R u122 Z3202 122)⟩,⟨(R (R Z735 u95 95) u111 111),Z1502,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3491⟩,⟨Z951,(R u42 Z1695 42),(R u57 Z2506 57),Z4040⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4160,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u120 Z1204 120),(R u70 Z1935 70),(R u120 Z2838 120)⟩,⟨(R Z601 u5 5),Z1406,Z2205,(R u120 Z3295 120)⟩,⟨Z784,Z1529,Z2345,Z3613⟩,⟨Z1004,Z1763,(R (R Z2644 u113 113) u123 123),Z4064⟩⟩,⟨⟨Z475,(R (R Z1291 u58 58) u154 154),(R u7 Z1974 7),(R u120 Z2897 120)⟩,⟨(R u6 Z635 6),Z1428,Z2233,Z3319⟩,⟨(R (R Z870 u2 2) u50 50),Z1555,Z2388,Z3753⟩,⟨(R Z1054 u69 69),(R Z1797 u67 67),(R u120 Z2692 120),(R (R Z4083 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4110,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),Z1860,(R (R Z2751 u113 113) u125 125)⟩,⟨Z519,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2048,Z3052⟩,⟨Z686,Z1486,Z2269,Z3415⟩,⟨Z926,(R u1 Z1647 1),Z2477,Z4022⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4142,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2817⟩,⟨Z569,Z1388,(R (R (R u42 Z2138 42) u58 58) u170 170),Z3231⟩,⟨Z752,Z1510,Z2329,Z3517⟩,⟨(R Z976 u148 148),Z1720,Z2606,Z4048⟩⟩,⟨⟨(R u42 Z428 42),(R u57 Z1223 57),(R u70 Z1944 70),Z2843⟩,⟨Z610,Z1410,(R (R Z2221 u111 111) u123 123),(R u120 Z3299 120)⟩,⟨(R u1 Z798 1),Z1535,Z2357,Z3641⟩,⟨(R Z1027 u5 5),Z1773,Z2655,Z4069⟩⟩,⟨⟨Z484,(R (R Z1295 u58 58) u154 154),(R u71 Z1988 71),(R u120 Z2902 120)⟩,⟨(R u6 Z644 6),Z1439,(R u42 Z2237 42),Z3328⟩,⟨Z882,(R (R Z1609 u64 64) u160 160),Z2393,Z3773⟩,⟨(R u6 Z1067 6),Z1806,Z2703,Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
