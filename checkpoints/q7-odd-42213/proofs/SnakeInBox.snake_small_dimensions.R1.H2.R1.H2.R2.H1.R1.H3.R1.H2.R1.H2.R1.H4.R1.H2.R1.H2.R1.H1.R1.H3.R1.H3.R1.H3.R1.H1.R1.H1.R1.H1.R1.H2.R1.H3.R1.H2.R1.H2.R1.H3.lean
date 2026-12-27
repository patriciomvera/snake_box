import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2550303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 132503030849705) (lf 121510330671253) (lf 811059)) (node (node (lf 96217938911367) (lf 16644374648) (lf 96217938911367) (lf 96217938911367)) (lf 139100906021021) (lf 68725987057749) (lf 1720444884832075870)) (node (node (lf 14563877001) (lf 136354475212896) (lf 14563877001) (lf 14563877001)) (lf 125908377182341) (lf 15101321433) (lf 3309867)) (node (lf 125905692565637) (lf 15906480325) (lf 893035) (lf 3424613))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 12148170899) (lf 122060287959250) (lf 16712114389)) (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 1564859) (lf 139103322218701) (lf 141304358969585)) (node (node (lf 10478164998020038606868) (lf 139654083887216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14430036103) (lf 13134550210374361710628) (lf 3309887)) (node (lf 92919941079177) (lf 14966972615) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 1098981675319459988) (lf 123709622493337) (lf 2056315)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 2105535) (lf 69825498701903) (lf 3162371)) (node (lf 999903581552459918) (lf 119310502125705) (lf 16040648871) (lf 3244363)) (node (lf 128655344124076) (lf 132505178595529) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 1925155) (lf 92919001391241) (lf 92919001391241)) (lf 16845889723) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 7822230220957885309060) (lf 125358553464916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 55530505183301) (lf 140202699612319) (lf 3178773)) (node (lf 1843345) (lf 1794243) (lf 16175145161) (lf 3359067)) (node (lf 1433647) (lf 14430150867) (lf 62129856946257) (lf 116557896908816)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030833321) (lf 9002984002601856041108) (lf 2007267)) (node (node (lf 7674638247921714299016) (lf 13087703092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992669) (lf 68725987057693) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 15772450916) (lf 32437673631771) (lf 32437673631771)) (lf 8412670172895966150788) (lf 15101305041) (lf 3211569)) (node (lf 1026919682631049348) (lf 1695823) (lf 1941739) (lf 3260781))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 123709622509781) (lf 16980549813)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 1564831) (lf 139103053717661) (lf 17249067249)) (node (lf 14832345237) (lf 57729796874311) (lf 125909316706469) (lf 3227973)) (node (lf 792726454291169416) (lf 1712209) (lf 132507057823917) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 138549069316126) (lf 40133852209157) (lf 40133852209157)) (lf 1556646) (lf 136904298930377) (lf 8523833435)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 140750240579760) (lf 69825364451359) (lf 3252619)) (node (lf 10671562897) (lf 8560262138234951729288) (lf 130857454583974) (lf 3375445)) (node (lf 7315267629) (lf 132506252353741) (lf 17114734831) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 17046683683) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1548349) (lf 16846151899) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 55531042086981) (lf 8265145767599913156766) (lf 3408153)) (node (lf 811043) (lf 5436448837) (lf 15638012073) (lf 3318163)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 132507192107185) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 16174686377) (lf 47834326425623) (lf 2056403)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 139100905971885) (lf 68725718491165) (lf 1153061709118554302)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 12027628456416746422278) (lf 13060772240729089523746) (lf 3522869)) (node (lf 11745435815) (lf 5436465167) (lf 1941613) (lf 3309935))) (node (node (node (lf 13221798021) (lf 11275583518) (lf 13221798021) (lf 13221798021)) (lf 3557072917) (lf 123709622509769) (lf 2039929)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 17114325151) (lf 9298167940976811278492) (lf 17249050873)) (node (lf 1302559) (lf 12101532526851584983048) (lf 9003074085041039229092) (lf 3342663)) (node (lf 1044931881915957384) (lf 53331750412305) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 20938948660) (lf 9150593986187843240136) (lf 16980598971)) (node (node (lf 99516339626117) (lf 13422649416) (lf 99516339626117) (lf 99516339626117)) (lf 680003) (lf 69825364353055) (lf 3416479)) (node (lf 1843359) (lf 12175328519692063703106) (lf 62129454227529) (lf 3490133)) (node (lf 7315365933) (lf 132506252353681) (lf 140203907735727) (lf 83572547584016))) (node (node (node (lf 42333143965709) (lf 13423149128) (lf 42333143965709) (lf 42333143965709)) (lf 68723570810909) (lf 1810525) (lf 139104127525053)) (node (node (lf 10256524826167014998022) (lf 15772336214) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 117111747322053) (lf 53332690051153) (lf 3522845)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 136904835899593) (lf 3473761)) (node (lf 12819226791) (lf 1531274456545771588) (lf 8892402629997261095088) (lf 11275534360)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 1540282755446259734) (lf 1728691)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 1564735) (lf 139103053766869) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 16913358972) (lf 981886983952621714) (lf 981886983952621714)) (lf 14430052551) (lf 59930430971973) (lf 3326265)) (node (lf 11745419399) (lf 100949364644900102929432590) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 11208302727) (lf 109961766567966) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 119311441666201) (lf 140754200461544)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 17114325151) (lf 69825498701915) (lf 141303956250849)) (node (lf 10551960982613777399830) (lf 128106595147973) (lf 9003074085041038983332) (lf 3457353)) (node (lf 1433773) (lf 53331750363153) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 4228341811) (lf 9150593986187708924056) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 138551887888456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1728707) (lf 140202833862871) (lf 3547567)) (node (lf 1286289) (lf 1925325) (lf 16712016101) (lf 3424599)) (node (lf 15906218149) (lf 6107603027) (lf 16040714415) (lf 98965710602256))) (node (node (node (lf 43432789811215) (lf 15302197348) (lf 43432789811215) (lf 43432789811215)) (lf 12685107357) (lf 68725718605909) (lf 9445872513899808129212)) (node (node (lf 1677893641) (lf 139652339056726) (lf 1677893641) (lf 1677893641)) (lf 117111478853765) (lf 1585320401457348688) (lf 3309861)) (node (lf 99517145063557) (lf 14027432133) (lf 136905372803241) (lf 3309923)) (node (lf 1450033) (lf 1531274456545656852) (lf 1007715) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 10201423896) (lf 286725) (lf 286725)) (lf 11879702673) (lf 9003002018649834406084) (lf 679987)) (node (node (lf 927837190414786694) (lf 16912810108) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685058221) (lf 53332555767837) (lf 1720444884832075838)) (node (node (lf 118757524668552) (lf 138553498501216) (lf 118757524668552) (lf 118757524668552)) (lf 7822338331541218279556) (lf 15101321425) (lf 3326251)) (node (lf 125906229436549) (lf 13758931085) (lf 909419) (lf 3457381))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 1532083) (lf 118761685926086) (lf 16712114357)) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (lf 12819325087) (lf 139103322218653) (lf 141304358969569)) (node (node (lf 10478164998020038557708) (lf 138555109113976) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 7896134315035445444742) (lf 13134568224772871192612) (lf 3350935)) (node (lf 97318121824393) (lf 16040714439) (lf 110016824881924623630434348) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 15771877406) (lf 13745036271623) (lf 13745036271623)) (lf 12752142502) (lf 136903762026697) (lf 8523849851)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 1548465) (lf 69825498701855) (lf 3187075)) (node (lf 10671595673) (lf 128106595131529) (lf 130857454813382) (lf 3293515)) (node (lf 1417261) (lf 132506252353743) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 12550824091) (lf 14967087323) (lf 1711436586065690684)) (node (node (lf 17044108140563) (lf 15772319828) (lf 17044108140563) (lf 17044108140563)) (lf 55531042054213) (lf 140202699579599) (lf 3277077)) (node (lf 1008893188419813520) (lf 1925339) (lf 16175145129) (lf 3178845)) (node (lf 4228259887) (lf 14698586323) (lf 13577312605488510992464) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 11879686289) (lf 9003002017000365523092) (lf 2007251)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 16980091053) (lf 68725718556749) (lf 141304358756543)) (node (node (lf 50029859676187) (lf 131956697071716) (lf 50029859676187) (lf 50029859676187)) (lf 1630279) (lf 15101272273) (lf 3391797)) (node (lf 1368103) (lf 5436465223) (lf 1958123) (lf 3309933))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 33538661834773) (lf 119311441764553) (lf 16443547861)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 2089151) (lf 139103053652125) (lf 17249067233)) (node (lf 14832345229) (lf 44535120453641) (lf 130307766132933) (lf 3260741)) (node (lf 1044931881915957412) (lf 53331750412361) (lf 139104396091597) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (lf 12752142502) (lf 123709622395033) (lf 8523833403)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (lf 1597507) (lf 69825364418639) (lf 3293443)) (node (lf 1302681) (lf 8560262142083443769480) (lf 130857051930790) (lf 3391829)) (node (lf 4094009381) (lf 132506252353737) (lf 16175194319) (lf 3473791))) (node (node (node (lf 7379454313395251101828) (lf 12080971828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 68723570860085) (lf 14967070875) (lf 139105067180221)) (node (node (lf 47830433718279) (lf 139652204838996) (lf 47830433718279) (lf 47830433718279)) (lf 55531042021381) (lf 9371954918371161129118) (lf 3424537)) (node (lf 1351717) (lf 6241787981) (lf 136905372803301) (lf 3375457)) (node (lf 11879702695) (lf 14698569875) (lf 132507057856721) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 11275567132) (lf 1597575) (lf 1597575)) (lf 16174686353) (lf 1540282755446358086) (lf 2056371)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 1153061709118423230)) (node (node (lf 837756402579759250) (lf 16107044971) (lf 837756402579759250) (lf 837756402579759250)) (lf 12027664488512300269574) (lf 1876195) (lf 3211577)) (node (lf 11342766215) (lf 7449731143) (lf 68727060930661) (lf 3342703))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (lf 33538661720085) (lf 136904298930391) (lf 25233924200)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 17114325179) (lf 9298167940976408625308) (lf 141304224686305)) (node (lf 34636696870935) (lf 12101532530700077023240) (lf 8707908163813707907236) (lf 3375433)) (node (lf 1044931881915941000) (lf 62127843418185) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 20938948632) (lf 8265118743802991411352) (lf 17114816731)) (node (node (lf 117108525670533) (lf 15772221512) (lf 117108525670533) (lf 117108525670533)) (lf 811075) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 10537345169) (lf 1695949) (lf 66527500738633) (lf 3539285)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 132507191861423) (lf 85771570872336))) (node (node (node (lf 95118293049477) (lf 14228455508) (lf 95118293049477) (lf 95118293049477)) (lf 68723570745373) (lf 53332555817045) (lf 9445872513900345131228)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 125907840344261) (lf 1585320401457348688) (lf 3522847)) (node (lf 99517413531813) (lf 5167947789) (lf 136904835899561) (lf 3490145)) (node (lf 16040452263) (lf 12544200348022960848916) (lf 9445818464107209818288) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 3557187603) (lf 119311441748167) (lf 1126034062429536434)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 69823216705567) (lf 123709890928845) (lf 141304359002353)) (node (node (lf 1286173) (lf 17047576702) (lf 1286173) (lf 1286173)) (lf 118210990497927) (lf 59930430971941) (lf 3178813)) (node (lf 1433767) (lf 14027448519) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 13355786375) (lf 116558836432926) (lf 13355786375) (lf 13355786375)) (lf 1098981675319574692) (lf 136903762043033) (lf 140754200461528)) (node (node (lf 99516071190675) (lf 16107724912) (lf 99516071190675) (lf 99516071190675)) (lf 1564861) (lf 53332690001999) (lf 17249018097)) (node (lf 10551960982613777367054) (lf 110514274869385) (lf 16040927399) (lf 3490121)) (node (lf 1532077) (lf 62127843385361) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 15033172003) (lf 92919001325701) (lf 92919001325701)) (lf 4228341787) (lf 6241869907) (lf 68727732019293)) (node (node (lf 7822122132367603810436) (lf 139651399532616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1859779) (lf 123710025162911) (lf 3383707)) (node (lf 1843357) (lf 1695939) (lf 15638241481) (lf 3473751)) (node (lf 15906349229) (lf 5704933395) (lf 9372026984762365821102) (lf 9664225296))) (node (node (node (lf 43433863536647) (lf 1376363) (lf 43433863536647) (lf 43433863536647)) (lf 16980091067) (lf 51133398294557) (lf 9335178535360133824700)) (node (node (lf 1261021641035644936) (lf 125359358771296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 125907571875973) (lf 193520556818512) (lf 3162411)) (node (lf 125906229469349) (lf 14832771277) (lf 132506789159081) (lf 3342691)) (node (lf 1369121227842879504) (lf 117112149942421) (lf 1007699) (lf 116558433779736))))) (node (node (node (node (node (lf 155655) (lf 15771828248) (lf 155655) (lf 155655)) (lf 16174686383) (lf 8117540287063797563540) (lf 1666398938913718322)) (node (node (lf 1187857) (lf 17047027838) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 68725987057741) (lf 1720444884831944766)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 8412634141899923931268) (lf 17248821471) (lf 3359023)) (node (lf 810742502202318980) (lf 15906611405) (lf 876643) (lf 3506533))) (node (node (node (lf 10000343173) (lf 15771861020) (lf 10000343173) (lf 10000343173)) (lf 1466515) (lf 122060287959238) (lf 16980549861)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 17114325179) (lf 139103053717709) (lf 17249067257)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (lf 1646665) (lf 13134568226422339960868) (lf 3547567)) (node (lf 97318121808009) (lf 13893165199) (lf 139104396091621) (lf 3408249))) (node (node (node (lf 40133852209159) (lf 131951999451166) (lf 40133852209159) (lf 40133852209159)) (lf 1556658) (lf 119311307448473) (lf 8389615707)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 2105533) (lf 69825364451415) (lf 3195139)) (node (lf 10671595665) (lf 8560262142083443769540) (lf 130857454813350) (lf 3342667)) (node (lf 3288703013) (lf 123709085556937) (lf 69826438094895) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 16643981347) (lf 110512261243017) (lf 110512261243017)) (lf 16845856923) (lf 16846135515) (lf 1711436586065559612)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 46734143692805) (lf 140202699579551) (lf 3211543)) (node (lf 303139) (lf 1053962173398220994) (lf 16712016073) (lf 3277149)) (node (lf 7449485359) (lf 14295916691) (lf 13577312605488510992432) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 16174686381) (lf 9003002018649834291348) (lf 2007219)) (node (node (lf 82814444134824463330082835) (lf 116560312827956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16980091037) (lf 51132995575837) (lf 140203773386943)) (node (node (lf 87421711769747) (lf 136354743648356) (lf 87421711769747) (lf 87421711769747)) (lf 47834058006599) (lf 9445746397716005191888) (lf 3424565)) (node (lf 11745435815) (lf 6376005711) (lf 1925347) (lf 3211631))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 4094074917) (lf 136903762043093) (lf 16443547829)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (lf 12819226783) (lf 8265136760400524181660) (lf 141304224751857)) (node (lf 121506572181645) (lf 57729796874309) (lf 130307497435301) (lf 3293509)) (node (lf 8560081976655523119240) (lf 62127843434569) (lf 139104396091565) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 1376291) (lf 84122371432583) (lf 84122371432583)) (lf 8120606745) (lf 136904298930329) (lf 17114833147)) (node (node (lf 117108257235077) (lf 123158724870216) (lf 117108257235077) (lf 117108257235077)) (lf 565315) (lf 52232641437727) (lf 3326211)) (node (lf 15100797081) (lf 8560262142083443753096) (lf 1908841) (lf 3424597)) (node (lf 3020201997) (lf 123709085524113) (lf 16175194287) (lf 3506559))) (node (node (node (lf 15944059559941) (lf 1376323) (lf 15944059559941) (lf 15944059559941)) (lf 68723570860061) (lf 16846119067) (lf 141304224653533)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 97926090784102505085681668) (lf 9371950412022486253726) (lf 3473689)) (node (lf 55528894341157) (lf 7315529805) (lf 132506789388489) (lf 3408225)) (node (lf 12819243183) (lf 1744981) (lf 9445818464107210014928) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 8855234388183685070992) (lf 1540282755446358038) (lf 1859795)) (node (node (lf 945853788618653843) (lf 12080472116) (lf 945853788618653843) (lf 945853788618653843)) (lf 139100905906333) (lf 123709890978005) (lf 1153061708313116862)) (node (node (lf 981886983952629915) (lf 16643981419) (lf 981886983952629915) (lf 981886983952629915)) (lf 118211393167559) (lf 1876069) (lf 3227961)) (node (lf 1384615) (lf 5302181903) (lf 62129722662989) (lf 3408241))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 11363464594523139899412) (lf 123709622509721) (lf 141303956185305)) (node (node (lf 83417800140907063963435012) (lf 1925187) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 140200551866527) (lf 1826911) (lf 17249050865)) (node (lf 34636696870927) (lf 12101532530700077006856) (lf 9003056068993060733092) (lf 3408201)) (node (lf 368675) (lf 62128917192781) (lf 130307497500845) (lf 3375485))) (node (node (node (lf 110512261111943) (lf 13422362659) (lf 110512261111943) (lf 110512261111943)) (lf 171531867422744) (lf 9150593986187843240088) (lf 17114816699)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 1614019) (lf 123710025195735) (lf 3482023)) (node (lf 1286297) (lf 1679555) (lf 66528037642313) (lf 3359063)) (node (lf 15906250925) (lf 1728595) (lf 17114718415) (lf 86871082516496))) (node (node (node (lf 918820095555379332) (lf 14362673238) (lf 918820095555379332) (lf 918820095555379332)) (lf 11658617006051033448476) (lf 68725987057755) (lf 9445872513900345131196)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (lf 112713432342661) (lf 1585320401457348688) (lf 3178789)) (node (lf 95119098552453) (lf 7315628109) (lf 128108474212521) (lf 3514795)) (node (lf 16040583343) (lf 1531274456545771540) (lf 9445818464106941382832) (lf 10201096216)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 1482931) (lf 122610110881991) (lf 16980582645)) (node (node (lf 46731190509587) (lf 138550545711156) (lf 46731190509587) (lf 46731190509587)) (lf 69823216607263) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 51131384569883) (lf 136355548954736) (lf 51131384569883) (lf 51131384569883)) (lf 13490512007) (lf 13134568226422340206660) (lf 3211583)) (node (lf 1368199) (lf 14966989007) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 1098981675319574676) (lf 123709622493385) (lf 136905574121688)) (node (node (lf 117108257235091) (lf 16643981379) (lf 117108257235091) (lf 117108257235091)) (lf 1564849) (lf 69825498701911) (lf 17249018081)) (node (lf 14966579355) (lf 114912455614601) (lf 15637995687) (lf 3162443)) (node (lf 1925293) (lf 62128917192721) (lf 9298226494919463764140) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 15301640227) (lf 110511187370117) (lf 110511187370117)) (lf 12819341499) (lf 6241869851) (lf 68727732019261)) (node (node (lf 7822230220957885309074) (lf 117661971955796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1613893) (lf 140202833862815) (lf 3522833)) (node (lf 1253521) (lf 1794255) (lf 15638241449) (lf 3490135)) (node (lf 15906218125) (lf 6107619411) (lf 1974385) (lf 13087408144))) (node (node (node (lf 96216999387271) (lf 1925288) (lf 96216999387271) (lf 96216999387271)) (lf 103916399665309) (lf 68725718605853) (lf 9445872510601273245884)) (node (node (lf 10268876937) (lf 15772418144) (lf 10268876937) (lf 10268876937)) (lf 125908377247941) (lf 193520556802128) (lf 3195179)) (node (lf 125905424130181) (lf 15906513101) (lf 136904835670185) (lf 3375461)) (node (lf 1369155862660497452) (lf 121510599237829) (lf 1007667) (lf 117657945423896))))) (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 11879686313) (lf 9003002018649834406036) (lf 2056437)) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16980091061) (lf 53332555702301) (lf 1720444884026638398)) (node (node (lf 17044376608787) (lf 15301697636) (lf 17044376608787) (lf 17044376608787)) (lf 8412670170696942895236) (lf 15101305049) (lf 3178801)) (node (lf 1026915284316102788) (lf 15906480269) (lf 1007723) (lf 3178861))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 12550824083) (lf 122060220809414) (lf 16980549845)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 1564847) (lf 121510330736797) (lf 141304358904033)) (node (node (lf 14832345243) (lf 139654889193596) (lf 14832345243) (lf 14832345243)) (lf 40136939708425) (lf 130307497681093) (lf 3178821)) (node (lf 128104447385737) (lf 16040845519) (lf 132507057823949) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 136350046027806) (lf 13745036271621) (lf 13745036271621)) (lf 1458342) (lf 136903762026649) (lf 8389615675)) (node (node (lf 99516339658901) (lf 17047249022) (lf 99516339658901) (lf 99516339658901)) (lf 2105521) (lf 52232909938719) (lf 3227907)) (node (lf 1302685) (lf 8560226109437932765320) (lf 127558517047462) (lf 3359055)) (node (lf 4094042157) (lf 132505178579145) (lf 13503521126143666798638) (lf 3408255))) (node (node (node (lf 6198790635083801870468) (lf 16912449571) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 9224227824150620029082) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 17044108140551) (lf 136353669906516) (lf 17044108140551) (lf 17044108140551)) (lf 55530236715013) (lf 140202699514015) (lf 3375385)) (node (lf 417827) (lf 1679437) (lf 16712016041) (lf 3211615)) (node (lf 7449600047) (lf 14698602707) (lf 13577312604388730732592) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (lf 11879653521) (lf 1761367) (lf 2056419)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 103915996946589) (lf 68725718556701) (lf 1153061709118554334)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 47833655336967) (lf 1859683) (lf 3506485)) (node (lf 96218610196615) (lf 7449747535) (lf 2056427) (lf 3285391))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 4094074901) (lf 119311441764505) (lf 16443416757)) (node (node (lf 46731190509573) (lf 15033983072) (lf 46731190509573) (lf 46731190509573)) (lf 17114325167) (lf 9298167940976811344028) (lf 141304224751841)) (node (lf 8117414155484147122316) (lf 12101532530700077023300) (lf 9003074085041039229124) (lf 3227975)) (node (lf 1044928033423917192) (lf 62128917192783) (lf 132507057627309) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 20938391576) (lf 136903761928345) (lf 16980599003)) (node (node (lf 117110136316053) (lf 125357748158536) (lf 117110136316053) (lf 117110136316053)) (lf 581699) (lf 69825364418591) (lf 3350935)) (node (lf 1302673) (lf 647245) (lf 66528037642341) (lf 3473749)) (node (lf 7315234853) (lf 132505178546321) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 1597608) (lf 24740957921293) (lf 24740957921293)) (lf 68723570810925) (lf 9224371956933029675162) (lf 141304224522429)) (node (node (lf 47830836371463) (lf 125358687682646) (lf 47830836371463) (lf 47830836371463)) (lf 97926681079912863791333380) (lf 1843297) (lf 3522841)) (node (lf 10773132750418740527108) (lf 6241755205) (lf 132506789388457) (lf 3440993)) (node (lf 16040468655) (lf 51132995625029) (lf 9445818464107210014896) (lf 10200834072)))) (node (node (node (node (lf 106662426886276) (lf 10469531676) (lf 106662426886276) (lf 106662426886276)) (lf 1466419) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 9298010295745849426076) (lf 139103322218715) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 16644923512) (lf 981886983818403986) (lf 981886983818403986)) (lf 13893181639) (lf 59930162520133) (lf 3309881)) (node (lf 11342766215) (lf 7449731087) (lf 62129722662957) (lf 3457393))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (lf 103915996995749) (lf 136903762043081) (lf 1153058410180968664)) (node (node (lf 83418980732527781374738436) (lf 1597547) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 17114325167) (lf 53332690034775) (lf 17249050849)) (node (lf 10551960965571011592206) (lf 119310502125765) (lf 9003074083391570215076) (lf 3424585)) (node (lf 10994736881380318609442) (lf 62128917192777) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (lf 4228358203) (lf 9150593986187843141784) (lf 9372081034554964132026)) (node (node (lf 117110136283269) (lf 136352864600136) (lf 117110136283269) (lf 117110136283269)) (lf 1630403) (lf 123710025162959) (lf 3514795)) (node (lf 15100780697) (lf 1794253) (lf 16175145189) (lf 3408215)) (node (lf 12684992677) (lf 5839167571) (lf 17114718383) (lf 11275468816))) (node (node (node (lf 918828892453707908) (lf 15033761888) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107381) (lf 53332555816989) (lf 9445872513900345000124)) (node (node (lf 1677910025) (lf 138552827412566) (lf 1677910025) (lf 1677910025)) (lf 125908377215173) (lf 193520556818524) (lf 3227941)) (node (lf 125905692598437) (lf 7315496973) (lf 136905372803273) (lf 3539297)) (node (lf 8781505959783715618958) (lf 1531270608053633044) (lf 9445818463007429755056) (lf 13087473688)))) (node (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 12550840499) (lf 999917878962176198) (lf 16712114405)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 1432179320012783646) (lf 123709890928797) (lf 17249067261)) (node (node (lf 10478164980977407000588) (lf 138554572243056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14430101703) (lf 13134568226422340206628) (lf 3244351)) (node (lf 97318121824421) (lf 14027448463) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 891803995215036551) (lf 123155906297886) (lf 891803995215036551) (lf 891803995215036551)) (lf 1098977826827436180) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (lf 17248542897) (lf 53332690001951) (lf 17248952545)) (node (lf 14966841503) (lf 128107668906183) (lf 15235342503) (lf 3195211)) (node (lf 1532079) (lf 123709085573321) (lf 1957999) (lf 3506557))) (node (node (node (lf 110512261111941) (lf 876579) (lf 110512261111941) (lf 110512261111941)) (lf 12685107355) (lf 6376087579) (lf 68726792364093)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 46734412161093) (lf 140202699612375) (lf 3522835)) (node (lf 1843353) (lf 1925327) (lf 16712081641) (lf 3539287)) (node (lf 8707709976289488437388) (lf 5839151123) (lf 62129856946281) (lf 109960827043856))) (node (node (node (lf 113809185431687) (lf 16107503728) (lf 113809185431687) (lf 113809185431687)) (lf 139100906021045) (lf 53332555767885) (lf 2089087)) (node (node (lf 14563877013) (lf 131956428636256) (lf 14563877013) (lf 14563877013)) (lf 117111747289221) (lf 15101321437) (lf 3244331)) (node (lf 125906229502117) (lf 14832738501) (lf 9150666052578913616040) (lf 3391845)) (node (lf 11879702697) (lf 121510599237781) (lf 811091) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bae37587a90edd 0x8e611c860d0481 0x1a12120c21d0489 0xf5c20a49298c86) (w 0x19842fd83f09257 0x1b543dd874f125b 0x14943c087830da6 0x1b562c982e30aa2)) (q (w 0xa9615282af0381 0x1dfa497c5fb0d09 0x181c33c49318f72 0x12fc20c46798cfa) (w 0x24ce3e287548cfb 0x1db449ac7b90f6d 0x13dc49cc661126f 0x24f60f9824a9277))) (q (q (w 0x14ce29986090a71 0xc1229cc6170a89 0x100c20385a5005e 0xf8c313864f0ce6) (w 0x4940478112927f 0x10343058404811f 0x19cc30884068227 0x193433941258c4e)) (q (w 0xfd2206c627080b 0x32c00b494187ae 0x1f143e149438176 0x1a144a3c7b5128b) (w 0xc5421249498cca 0xbe4204494b89ae 0x24d43ca494d81ae 0x25462f18661129f)))) (q (q (q (w 0x254e1128223022d 0x101233ec0e90cf9 0x169444944058d32 0x240a4aac899113a) (w 0x21224abc6b10d7a 0x7024acc90302a2 0x2322151c2a3055a 0x239a4adc447089e)) (q (w 0x25764ad88d7088a 0x20243fc84430ff5 0x1134466495d92ba 0x112c46b495f889e) (w 0x1ffa4afc95f1202 0x257c40487f90892 0x258e0a5883292c3 0x25963e187c50f45))) (q (q (w 0x259e326869f0ced 0x1d224b4c0cf080d 0x211a4b5c7550f8a 0x18124b6c90102a2) (w 0x249a3cdc6db0f36 0x1cfa4b7c6a50d62 0x1e3c3c449718f66 0x57c0a5883e8f13)) (q (w 0xa1c314896692e7 0x25de3e2876a92eb 0x25e627d87c38f86 0x13e24bdc61d0c6d) (w 0x25fe368897d8eda 0x2492272c4e50841 0x25be4b789230d3e 0xaac4c0c5c90d21))))) (q (q (q (q (w 0x261615c82489307 0x15f431f4987832a 0x262e2ff85209313 0x1d2a4c6c2b90489) (w 0x26463b6898f8f72 0xfce1eb84f507e6 0x1d524c9c5a50a5d 0x1db427e497792ee)) (q (w 0x104a4cac74b0da2 0x6542a3499792ee 0x151a4cdc3191333 0x1dd43b9499d8632) (w 0x25fe4bf874a8ee7 0x1a024cfc3190845 0x187431d49a18c86 0x26963d4874c9347))) (q (q (w 0x104c4d3c5fb0d01 0x26ae4bf83f89353 0x10924d6c64d0ce9 0x18bc4b449af8636) (w 0x26c60aa880e92d3 0x13e2078c6e501e1 0x18fa22ec45f08ba 0x33c40e445f8aee)) (q (w 0x81c0e046e5902a 0x21cc067886a9367 0x188c30e889c936b 0x26e62d28678936f) (w 0x26ee30686130ce9 0x26f630e862711cd 0x26fe31486271119 0xd4438087690e85)))) (q (q (q (w 0x64c12349c1836e 0x2716311886a9387 0xe561ca83971351 0x5a1cbc2110591) (w 0xa6412249c78636 0x272e14386769393 0x1b3c38149cd8c52 0x182c2114703836e)) (q (w 0x9124e7c31b0c7a 0x64c12449d18556 0xb224eac2a913a7 0x275e1438173054a) (w 0x22324ecc2250489 0x31e37280c70192 0x101a372c60d048d 0x8f24edc4a90c4e))) (q (q (w 0x74c0e049dd843a 0x1c2e3dc870a93bf 0x23d245fc8bf002d 0x232a4f0c439089e) (w 0x27864f088d70876 0x278e3c187990e9d 0x2796403854f1001 0x15224f3c225002d)) (q (w 0xa4c11e49e9832a 0x27b60c6824893d7 0x1d424cac99507f1 0x57c44849ef8eea) (w 0x271e16b89c693e3 0x23b246fc15f11bd 0x141433b49f382be 0x27d63d487a68a0b)))))) (q (q (q (q (q (w 0x1a124fbc98f0f49 0x186412349f98c92 0x1c0638081b693f7 0x15a44fec1970361) (w 0xc744f3824693ff 0x183433949e7832a 0x280e4fb86329403 0x281610381730365)) (q (w 0x5a503c6070d25 0x18a44f54837906e 0x8440d849eb843a 0x1ea43dd4a098af6) (w 0x283624486649417 0x21d2507c6210c79 0x11c43324a11832a 0x251e4a386629427))) (q (q (w 0x14d250ac19510e5 0x110c31e4a1785ee 0x1d6250dc6211433 0x287e3e48a1d8f52) (w 0x1dbc39bc7a90e6d 0x13ec511c3331443 0x289e326868e944b 0x16ea514c7a10d8d)) (q (w 0x28ae297853503b2 0x16ec0ea81d90365 0x28b60ca87f08b77 0x9fe13f82910381) (w 0xd440048a290e81 0x91413086569453 0x13ca517c2250c36 0x184c34b49399272)))) (q (q (q (w 0x1b443db86649463 0x28d649b86649467 0x1e843a04a3789fa 0x28ee2fc851e9473) (w 0x104a51ec21d047d 0x1ee439a4a3f897a 0x290e1978a418e96 0xa0614082950381)) (q (w 0x1b3214ac7c30d09 0x88404a46cd8d9e 0x29162ff851c8d9f 0x1b443a5877f07e2) (w 0x291e111861a8eff 0x13cc33085e10d01 0x1b4c3b587b50f92 0x104c3aa87590db6))) (q (q (w 0x29263ba875c8db7 0x702525c0bf13d5 0x190c3304a4d8446 0x120c05883f4949f) (w 0x294e311863894a3 0x13ea52ac6430cc9 0x24dc27e4a57876e 0x1a3c20e863e94b3)) (q (w 0x13da52dc6390c0e 0x264427b4997932e 0x297e1db84fc94bb 0x17bc1cd85af06c9) (w 0x13da1cdc2d70bea 0x7542f64a35946a 0x25dc27b4a618bea 0x20c443a867d14c7))))) (q (q (q (q (w 0x1a4425a841d0572 0x18e431f86070d1e 0x14f41858481032a 0x18da532ca2d0a82) (w 0x2852533c621085a 0x29a629e86390c42 0x19540e04a6594ca 0x298653081c094d7)) (q (w 0x1bba39dc7750e75 0xef427d46ef8db2 0x29be17183f094db 0x13f2538c0a51029) (w 0x26943dd4a738752 0xb7433083f914eb 0x29de29885350b22 0x1d4433285fb07e9))) (q (q (w 0x1c3c36986d70f76 0x1b1c004470d8e1a 0x187c53b46c78d92 0x1c3e30f852e8d93) (w 0x299453cc1951109 0xfd44b58a3e94cb 0x7ac1644a7b87ae 0xea42f64a7d83e2)) (q (w 0x164c28d887f065e 0x1cd43dd86610b22 0x1d2c3a686d10da6 0x1b2443c82e307f2) (w 0x29cc2f6451b82d6 0x1db43dd86610b22 0x1d2c3a686d10da6 0xb8c36a83f910fe)))) (q (q (q (w 0x18e22f6c0ab0902 0x17b443c86c98c3e 0x21d418c88710a36 0x2ac532864314f6) (w 0x14fc2a0853d0616 0x28b453481950902 0x14f44e286388a37 0x235228dc51b032a)) (q (w 0x224a2f6c8cf0b26 0x1e4a4e2c88b05c6 0xdc433047938e06 0x29a60ca886a94cb) (w 0x29fe0cd8a4d0489 0x2a0643882e310f1 0xd645174a83832a 0xc400b830306ae))) (q (q (w 0xc1a542c70f0a62 0x87411d4a878062 0x2a2e1dc87d89513 0x186a546c0ab10d5) (w 0x70453f822304c2 0x6440e04a8f8336 0x1d3454683f89523 0x2a4e33087bb0da6)) (q (w 0x224c2c986bb1131 0x164c35d887e952b 0x2a4e5498a9790f2 0x29da542c61f1509) (w 0x162454781d9151a 0xf54549861f150a 0x14fc29e803d05ae 0xc64321867f0cb2))))))) (q (q (q (q (q (q (w 0x2a1253bc19507da 0xb5c30f863d0836 0x19842c88a93150b 0xfc43a686d30f76) (w 0x14fc29e803d14ee 0xc64321867f0cb2 0x2a3a53bc19507da 0x18f42c481d90836)) (q (w 0x2a0c30f870f0a6a 0x14fc29e8a7705ba 0x1c4220dc4810632 0x1cd419746d98db2) (w 0x1edc2a883b70da2 0x271435d86611132 0x1c46240888b152a 0x106e28d841b1459))) (q (q (w 0x2a1253bc17f1511 0xfa45474a83807a 0x14d40bf8183002e 0x25c51e4a858c3e) (w 0x2a1416e852d07f2 0x19843dd86d30e9a 0xf416b85890b22 0x187c240853f0a7a)) (q (w 0x19fc541841b0c86 0xc641f6853f0a7a 0x288427e4a838cb2 0x2a363528884950b) (w 0x89e32a82270c35 0x2a0c546c1951519 0x290c1fc4a838a36 0x24442a883b705c6)))) (q (q (q (w 0xcba521c8db1242 0x1a945214a8f876e 0x1bfc0db4a438d76 0x2a4e53a83f48dff) (w 0x6544384a958cc2 0x2a6e2fc851c9533 0x120418c830b1485 0x1eec54b86609487)) (q (w 0x1b4e240874d0da6 0xfe23a0c74106a1 0x190c24086d31502 0x1d3613b81c08da7) (w 0xc6452181950da5 0x1cd2369ca830a36 0xb8c1978661126a 0x206c2a883b70b26))) (q (q (w 0x290e2408823104e 0x290c540c28513b9 0x290e31186430616 0x9f6147827d0381) (w 0xc6420d86bb1485 0x29404b8a830a36 0x1992147ca2d0da6 0x1edc1f8841b8bf6)) (q (w 0x1e5a368c6d10e96 0x1d2e3b886d38f32 0x2a323cbc4fd0bce 0xcba147c51b051e) (w 0x220a3dbc2e30aa2 0x24c439a4a43832a 0x2a76016823c9507 0x18e254fc1d70479))))) (q (q (q (q (w 0x1ac431c4aa18d5a 0x1ce2552c61d1547 0x2ac53847398f32 0xedc1de87de94e3) (w 0x187429e8aa2954f 0x2aa62d985309547 0x1ba2555c5fd0d09 0x11fc1f84aad931e)) (q (w 0x1b0c3608008955f 0x1b0e5518a428d83 0x120c27b428f851e 0x2ace14c82409563) (w 0xfd2535c58f14d5 0xa3c5084aad955a 0x12f45318a3e851f 0xa3c1858a8d07ae))) (q (q (w 0xa3e521851b0902 0x20c428dc21d1319 0x290e32686909423 0xa3a531c3d7147d) (w 0x14d2147ca151546 0x1b5c3df4a158602 0x2a3630682448daf 0x2a8e20c897709f5)) (q (w 0x44a542c4891509 0x12f44424ab58602 0x89430d4ab790ea 0x43404a4ab987ca) (w 0x4361f282250182 0x9140a0814712a5 0xd740ca88310552 0xe9607483a50742)))) (q (q (q (w 0x1dac0ca8a5710fd 0xe9420c87550f8a 0xc7c55b88750616 0x1a940ca83171532) (w 0x14f431c8a2d0d76 0x18f21d2c28f0c42 0xb5c1918953885a 0x14f414783a50c42)) (q (w 0xa3c3108a19007a 0x75c3a6428f8a7a 0x283a1d2ca3d047a 0x10ec31e4a0f888e) (w 0x28b621088749433 0x28d255dc70d0469 0xb045464abd84e2 0x2b062c98660957f))) (q (q (w 0x65431e843b10e9 0x2b0e55f828f0a7a 0x5a43c94ac5897a 0xe3c0f386050b8e) (w 0x7442f0826b0456 0x13cc34089290b02 0x1f243cf86610cca 0x1ea43ba87b50ed6)) (q (w 0x1d543ac875d0f8a 0x190c1eb8a6314f6 0x2b14561822b8902 0x2af23aac6c30616) (w 0x50c40e87598912 0xa3c29e8a0f1076 0x1d5436186430d86 0x1dd61f084208ebb)))))) (q (q (q (q (q (w 0x1e4e147853d141d 0x12f43c98a1911b9 0xa3c29e87550eba 0x98c30d4755957e) (w 0x12f4115426384ca 0x166c13786628ebb 0xc2c11588728f27 0x6543aa84c30d86)) (q (w 0x21d4147853d141e 0xa3c29e8a19032a 0x18f2115ca79157e 0x25c43b347558c3e) (w 0x1a94115476786a2 0xae4518898c8457 0x1ea630584208f3f 0x224a4b8c6230c79))) (q (q (w 0x190c31e861f0e22 0x25c418586a5113e 0x283c44647118876 0xc6421d89710e22) (w 0x8ac361828f0a7a 0x190c25e86da8e23 0x1a9435d889f1132 0x223c446848107ae)) (q (w 0x1c4411586c30616 0x8ae29e828f141e 0x277236dc2830e99 0x97453f474d8c46) (w 0x188c51e81d70382 0xc8c1af874d0336 0x8ac4a18971089e 0x14f401e82d70e22)))) (q (q (q (w 0x1d74435422b851e 0x221421d830b10ea 0xc8c1d0868f10e6 0x181c311843b089e) (w 0x65450786390c7e 0x150429e803d05ae 0x8ae11586c3051e 0x1124147c19510ed)) (q (w 0x181c34783a10646 0xb5c31c863f14b6 0x8ac2a0853d007a 0x8ac147453d94f2) (w 0xa3e29e8a790d46 0x250429eca750cc9 0x1b0e13880b1091e 0x1c462fa837d0bdd))) (q (q (w 0x25023a6c62112a5 0x18ea3aec0a5091e 0x10cc31d49438c46 0x25c61dd833292a7) (w 0x270250cc48f07e9 0x18ea518c1090216 0x151a51ec621087e 0x18341214a5b8a26)) (q (w 0x29ee2eb81c094f3 0xfdc520ca410669 0x1e065058780957b 0x108a54eca9d1511) (w 0x262c1fb4abf87d2 0x14ec2fb4ac385c6 0x13643494ac58be6 0x25ac1fa4ac78556))))) (q (q (q (q (w 0x246436d496b9256 0x3a441d4ac9850e 0x9e414481c09597 0xa2655680fa84f3) (w 0x2ab622485710c79 0x123c549ca930cc9 0x8ea566c0a50c86 0x6ee0dd821f030e)) (q (w 0x8e2567c03d048d 0xe8c2ed4ad182d6 0x2b56018818695a7 0x18f256bc5130a89) (w 0x29d43334ad98aca 0x2b6e4f1851c8ccf 0x152a56ec5930cc5 0xa644944adf8616))) (q (q (w 0x1a4429d824295c3 0x1e643c14ae38556 0x1e662ac87548f07 0x1ae4572c55f0c7d) (w 0x2ba6309823c95cf 0x1e9a575c19b0485 0x18cc33287a79416 0x1e8a576c6431417)) (q (w 0x25943194aef9266 0x18cc577841495e3 0x43c1334aef87ae 0x2bce1558242821f) (w 0x1082578caf11251 0x10a43ba4af58a0e 0x14fe29f8a2e95ef 0x28be01280270471)))) (q (q (q (w 0xfd2563c6ab158d 0x19d24fbc63313ee 0x7b44ef4af98b4a 0x2bee01d854693bf) (w 0x179a57ec0cf0811 0x14d24a7c661129e 0x133c5774aff8052 0x182430b823a9603)) (q (w 0x2c161dd83349607 0x2c1e3048617047d 0x2c2631783e115f9 0x28c2366c6cd0011) (w 0x1be090812300de 0x91a4a7c643129d 0x123c3324b0b833a 0x18b40c1823e961b))) (q (q (w 0x9040f88246961f 0x2c4e0e08b11843a 0x2c561eb8a031431 0x108254fca9f047d) (w 0x1e943194b1789b2 0x2b461348ad09633 0x90258dc2990485 0x29ac3484b1d8556)) (q (w 0x102417b8186963f 0x1af431d4b21847e 0x12742034b238c46 0xa2c13d81c0964b) (w 0x2ca60588a18964f 0xa5e0dc81bf052d 0x150a595c6130d21 0xf5c4b54b2d8a26)))))))) (q (q (q (q (q (q (q (w 0x2cbe2df854a92d7 0x922598c0290811 0x1b5c3344b338552 0x1c9437946d78ea2) (w 0x1d464a389288de7 0x29aa22fc44908bd 0x251e34a86930ba2 0xbbc1a88a390e51)) (q (w 0x28e62c985990e53 0x24a259ac60f0a6d 0x163c32b4b37899e 0xc8e16b83228caf) (w 0xc0a184c2d50611 0xb54182430385aa 0xc1e16a8306860b 0x176a4a5c4311295))) (q (q (w 0x16242dc45db8b16 0x16f62c485bc8b73 0x2c22543c2d5150d 0x162c5694b09885e) (w 0x117e35c845e95a7 0x16822d1c5810b45 0xb3417745a18b02 0xc4e167831285df)) (q (w 0x5ba188c2cf0621 0xb34176416f82ca 0x171e2c185c685db 0x5c2288c5850a21) (w 0x1544ff417182ca 0x285e3158a1693ff 0x2852554c6251551 0x18bc57e4a158c56)))) (q (q (q (w 0x273e21b89ce95fb 0x16ea0dec1bd0735 0xd8449f439b8b12 0x16ee16b89e68b13) (w 0x28e21cac4cb0729 0x1b2c004493f8b02 0x2636280088d97 0x6da046c6df0119)) (q (w 0x1bf40db46c58df6 0x7a638281e8836f 0xd4236fc73d06a1 0x1d0c1a846fb8e7e) (w 0xd463a283508dfb 0x11821ccc7470731 0x1dec28844618ec2 0x14463bc85108e0b))) (q (q (w 0x7a2302c79d0c09 0x1f141cc41e98f8a 0x11863e284608733 0x1bc2302c7b90c09) (w 0x1c9436e46f18e4a 0x236392808c8dbb 0x1b7a362c7b10d89 0x1ecc00446df8f62)) (q (w 0x6de3d981b68013 0x1bda37dc7b30df5 0x1e8438a46f78f42 0x1c963d0872e8e2b) (w 0x1cb2395c78f0e55 0x1da4365472d8ed2 0x1bf63b486fc8d97 0x5a38cc7230e31))))) (q (q (q (q (w 0xb6400b435b86b6 0xb5616a801685b3 0x5a391c853002d 0xb2c00b472f916e) (w 0xb5e16b80168597 0x5a16dc2db002d 0xd8400b435586aa 0x1cf6437801686c3)) (q (w 0x5a39fc8b3002d 0x229c00b47439146 0x1d1e46180168e8b 0x5a3b0c8c7002d) (w 0x22ac00b47699176 0x1dee3fb80168ef3 0x5a3c7c8af002d 0x1f7400b479d9112))) (q (q (w 0x5e40c80168f43 0xd9200ac01506c9 0x4c1b2400f801e 0xd960b487048027) (w 0x922288c1690a21 0xd5c2c4470594fe 0x1ec6166893e8b13 0x1ece33485910a6d)) (q (w 0x8fc54f8027030d 0x4c00a88be8f73 0x19da3e2c917001e 0x18443eec5b903b6) (w 0x189c20381130702 0x622092c49d024a 0x8fa3fbc1af03a6 0x91240cc17b0442)))) (q (q (q (w 0x181c4c04853854a 0x2f4066873c90df 0x158c2e485ee9113 0xf7c18786c69147) (w 0x8fa453c4150832 0x153c449417982f2 0x153c49048ab9132 0x154c48848af9222)) (q (w 0x155446748b391b6 0x154c46448b78a9e 0x64c16c48bb91c2 0x1f7433948c393f6) (w 0x222c2a988928fbb 0x90c15989de918f 0x158c29c81b1035e 0x29aa159c1950b92))) (q (q (w 0x1a442a285a90322 0x15bc28985c91146 0x24fe0ca854491c3 0x6ec10f802d0475) (w 0x147c2fc86608377 0x28a24f3c931126a 0xfe2514c3db07b2 0x2944ca4a39814a)) (q (w 0x5ac2904a7f8906 0xfc404b85ff0472 0x2ce64c7893107f2 0x2cee310842d0c75) (w 0x61a59ec64d0d25 0x8ec11e802d03b2 0x2cfe33c86770c26 0x6ee10f81bb0479)))))) (q (q (q (q (q (w 0x80e10582030381 0xd42105c4b913f1 0x43a5a0c3af076a 0x80c3f2410f843e) (w 0x13041a84203922e 0x2d0427e84fb08fe 0x2d163e184f69687 0x8745a3c2a90489)) (q (w 0x2d2e23983f09693 0x2d3623984b909ed 0x2d3e15482ab1095 0x263c4a2892f07e9) (w 0x2d4627b876d0ed6 0x19da28bc5170f35 0x2d345a14b538ca2 0x1de1c180769687))) (q (q (w 0x2cf25aac0d5080d 0xed427e4b578d3e 0x2d6614d8684876b 0x5940b4851f10b9) (w 0x23042c9851c96b7 0x2d7616682d31162 0x9d25afc64315b9 0x1c0c5a04b618e36)) (q (w 0x2d0615586968e07 0x9b45b1c6470cc9 0x2536317894c96cb 0x1a0a3cbc3b70f2d) (w 0xfc20f1c1e303ca 0x26b25b3c2d1059a 0x16fc2f94b698d3e 0x16b41524b6b8d06)))) (q (q (q (w 0x1b7c3c385a296db 0x1e2e37e878a8b47 0x10822d1c5810b45 0x2cf25b7c3e10856) (w 0x161428f4b718572 0xb24141894696e7 0x19a25bac6a90556 0xa144154b77838e)) (q (w 0xa1c4ee4b79850e 0xda41764b7b8c52 0x18a41438a8885db 0x2dfe15582c896fb) (w 0x160e2c385830d01 0x2e0634f86b51241 0x2e0448f86a9124d 0x2e0e1ba851c9703))) (q (q (w 0x1a025c2c3e10815 0xe3e26084fb071e 0x198a5b9c58116e5 0x198a0e3c59f038e) (w 0xc416a4a9b9536 0x2d561f08b54970f 0x71a5c4c3b90669 0x1cfa0e3c59f1476)) (q (w 0x28ee00780150026 0x267a0e4c1c916ed 0x4625bbc3e10856 0xa643424119828e) (w 0xda41b6877e9717 0x10241bf84b0971b 0x2e462d689ac971f 0xb5a148c6290522))))) (q (q (q (q (w 0xdb44964b93802a 0xea41a54b9586d2 0x17340cd8544972f 0x2dd410689469733) (w 0x1de25bac6a90556 0x23c400a800f0026 0x2e7615382c89737 0x13ec510ca210669)) (q (w 0x109c30a8542973f 0x2e862b083190b92 0x8840618a9f1641 0x108a590c94d0c5e) (w 0x288c27e4ba38636 0x2e961ec83f09447 0x2e9e35482a5128d 0x83410282a5163d))) (q (q (w 0xc7c2a54b1f8d52 0xa1406a89dc9753 0x1e0428e4bab8c5e 0x15842e48710975b) (w 0x2ebe35485c9163e 0x2ec613482990591 0x2ece2b083190695 0x101c204837f0609)) (q (w 0x2ede00680c3176b 0x24a25dcc6510ce9 0x16b433a4bbb968a 0x2efe0e0827f177b) (w 0x130c5e0c6431469 0x2f160098b869787 0x2f1e26084b90df9 0x2f2626084b90e81)))) (q (q (q (w 0x2f2e24180a516a1 0x101a5a5c3d91695 0x26b25e6c3e1085a 0xb745cf4bcf8d32) (w 0x2f4e2c985e697a3 0x13da34bc3a30d2d 0x8140e04bd58902 0xee45cf4bd7841a)) (q (w 0xa4614882a497b3 0x109a5edcbd70591 0x18542a34bdd8616 0x19043484bdf884e) (w 0x28842794be1946a 0x2ce413486d09443 0x12042c9877e9673 0x35406b80168eff))) (q (q (w 0x2f96498851c97c7 0x2e4e18a831b1725 0xd325f3c0c305ad 0x30c5f142f585ea) (w 0xd2c014834497c7 0x13dc4c883f497d3 0x2fae3b984f69323 0x28d25f6c3e905b1)) (q (w 0x1f0c3404bef84d2 0x2c4413f47c389ee 0x174425a8be097e3 0x9a414186db174e) (w 0x6ec5ed4be18592 0x2fce24086d497b7 0x204a5c4c04b1711 0x22925aac87316aa))))))) (q (q (q (q (q (q (w 0x1bdc0b74bf596ce 0x2fde1c083048def 0x263c2ce82e91259 0xcbc450459d926a) (w 0x90a5fcc2cf059a 0x16443344bfb831a 0x282e2fd8a0a97fb 0x2ffe3b789f50c65)) (q (w 0xa3c2a24c0189ee 0x12ba147c67f0a86 0x18fa257c4b306ae 0x13ea259c5770d76) (w 0x159431f4c038772 0x268e35789a2980b 0x1022603c6a30c75 0xf5c4fb4c098c42))) (q (q (w 0x303618c8abe9817 0x303e2df854d0bc9 0x1412608c19d0e79 0x11344d1450589fe) (w 0x30562d286729827 0x2ce61718b391631 0x305e22686bd0c7d 0xa9260cc9311631)) (q (w 0x172458f4c1b8b52 0x914306863a963f 0x2bee01c8afa983b 0x1a1a60fc6a50c75) (w 0x13ec3b58945165e 0x21e42898afa965f 0x24cc20a4c218aa6 0x1e641824c238ed6)))) (q (q (q (w 0x1884203837f064a 0xd0c5074c259812 0x190c3ac43439812 0x21c41a18102984f) (w 0x24dc27c4343984a 0x9c41de8665126f 0x1f5c441887f0c86 0x1ac435d88851026)) (q (w 0x309660f815502ba 0xe612380390205 0x309440984891105 0x1cf2614c1550d62) (w 0xd0c30c83e50072 0x30ae25a87748687 0x40c30c80291811 0x2adc25f8831131a))) (q (q (w 0x57c43b8c2b10ea 0x308c27b43438686 0x21dc614863a9847 0xd0c614c62102be) (w 0x30b60ce82488687 0x261252aca551105 0x2adc25f8831033a 0x57c43b8c2b10ea)) (q (w 0x18ea1a1c3431112 0xd0c6144c2b8d62 0x30a65ff84fa8687 0x15342b088710772) (w 0x12d425f8a2c985f 0x5743eb8c2f145b 0x30a2617c14b1062 0x30bc618c87f077a))))) (q (q (q (q (w 0x5743eb854d145a 0x19da617c14b1062 0x122412288830576 0x30ce3b984f708e2) (w 0x21d425f86330f5a 0x30bc308861907c2 0x204c0a588310a9a 0x12246004c2f82aa)) (q (w 0x189c5168883186b 0x30c261bc54d0c16 0x28b461a88830d6a 0x18641224c318a9a) (w 0x30bc1608c311873 0x1f5c0aa8813186e 0x30be0a5883102ba 0x91415d82c10ced))) (q (q (w 0x220c3b984f708e2 0x30c63198c350f5a 0x30de43c854f10fd 0x220c33a85b30b5a) (w 0xaac0e08885166e 0xa6415d81f10542 0x184443e824513f6 0x30cc3e686190c16)) (q (w 0x204c61882450582 0x1864305861102aa 0x20c41f08875097e 0x17a45b441f18296) (w 0x290c2e88b270592 0x28d432089808bd3 0x17a4441848904e2 0x260643e886f145a)))) (q (q (q (w 0x922613c4c3184d 0x3f44448349007a 0x8946084c318812 0x30c417c82450492) (w 0x16fc10685ee9823 0x14c43408301030a 0x144c2d289450a5e 0x154c27d88790ed6)) (q (w 0x1f5c60888710772 0x52c41884c302ba 0xea41118a609863 0x91412481990b7e) (w 0x1dcc444868109f6 0x1e8c3d68407128a 0x30c4600863308e2 0x220c261822910fa))) (q (q (w 0x7c44c08885184e 0x204c0a58831185e 0x6641244a6182aa 0x101c33b8889164e) (w 0xa2c0c2419990fa 0x14c433a83011863 0x21e428985a50a5e 0x300460888710aa6)) (q (w 0x2984320819908e2 0x130c1148c271106 0x30bc0f88981110a 0x52c41881551026) (w 0x189c61388828333 0x7c44c088850332 0x554409814b1062 0x30442aa88708333)))))) (q (q (q (q (q (w 0x1dbc4fa86331303 0x153c6004a6189f6 0x18ac44188790912 0x21fc1de8a610c4e) (w 0x5544098a2d0332 0x52c418815d0fae 0x1f1a0ccc1f1185e 0x9c449486431466)) (q (w 0x16b42fb4a338912 0x30461d483bd10fe 0x8b411883730245 0x170428e851f1382) (w 0x21fc43c854f0b86 0x19d42c885ad0b66 0x82c32085f90c96 0x24c44a286870d0a))) (q (q (w 0x1ddc3b6876b0de2 0x21ec436884d09f2 0xdce51988830386 0x19dc44486131615) (w 0x30441b98471080e 0x130c51988830c4e 0xa8415581c1110a 0xa6415d82bd054e)) (q (w 0x7c4617887d0332 0x5743eb814b1062 0xd0c44081551026 0x29820ccc15f10ee) (w 0x189c35a887f077a 0xb04516815d0fae 0x30d21b9c14b1062 0x164c43c862b1302)))) (q (q (q (w 0x13e43b689350cd2 0x22261388489077a 0x21fc3548c271109 0x28b41b988831112) (w 0x30bc0f881990582 0x52c40987d71062 0xd0c440815502ba 0x1d620ccc15f10ee)) (q (w 0x5544098b290bf6 0x9c42fd8a3483e3 0x13dc3b6898f1652 0x263c0f843438902) (w 0x120427b876d03e3 0x2ca41ea8a2c86e7 0x5540a588131062 0x22145d088749113))) (q (q (w 0x204c4188c27097e 0x21fc25a81550296 0x13f41dc83bd10e2 0xdcc444898f0eda) (w 0x21cc0af88770902 0x2d5c44243738332 0x12d40a588310986 0x298634f8a429303)) (q (w 0x2e8643e828b0e09 0x21fc2aa831910e1 0x118c5d086770d6a 0x18342a08a6109d6) (w 0x92421083a10c26 0x18cc43a8423048a 0x27d452883d507ae 0x2ac43b6876f131e))))) (q (q (q (q (w 0x26040aa814b1026 0x1554319498190ee 0xdcc4c088829743 0xdce0cc887302be) (w 0x26062aa83b71851 0x1f5a608c48312d5 0xdce1b98c2f82ba 0x181c3068ae30c7d)) (q (w 0x2222571cc1f0d4a 0x2d0c3b68c25131e 0x1aec43f887b10da 0x12044428c1d151a) (w 0x1874615488995c6 0x222460ec88315c7 0xdcc44082530e32 0x21cc0af887701e6))) (q (q (w 0x120c5a843738332 0x204c612c0b11113 0x20c42618c2b82aa 0xa6415582a9110a) (w 0x21cc0af887706e6 0x24cc49541998332 0x30ce2af863c86e7 0x2b6261dc9fb0845)) (q (w 0x15c43aa4c3d8c3a 0x31061718994987f 0x2ff2621cbff1561 0x185c11c853104d2) (w 0x2c3e3168b0f0306 0x6645fecb1d10d5 0x311e1908422988b 0x2c3a624c14b1061)))) (q (q (q (w 0x130c6244b0f8196 0x9a41438a549897 0x32c517810294ab 0x220c5598928945f) (w 0x2ec110823d0c52 0x251452a8a2f0e7a 0x2ac43b6876b126a 0x3082517c4831896)) (q (w 0x1dbc4fa86330a9a 0x1f5c43883b909fa 0x136081804d00a6 0x13404b8ab316a1) (w 0x22146258483145e 0x5544098873188a 0x57c43b819910d6 0x2f1c2e187c2809b))) (q (q (w 0x198413985990dfe 0x1db449a8b650cca 0x28be32184831686 0x295643d886d109a) (w 0x21fc572c6bb15c9 0x188c60f888514aa 0x1c6438a8c1d10e6 0x13444082550e2e)) (q (w 0x21dc07981551026 0x1360cc886b02be 0x664435887d17e1 0x7642968ad484ab) (w 0x184c30c867515fa 0x33c12a823d0472 0x664435804d0c5e 0x29565ff84fc84ab))))))))) (q (q (q (q (q (q (q (q (w 0x2b5631780cf13b9 0x2d0e0cc886b009a 0xf9411f8039170d 0xe64b481130c32) (w 0x33c12a8b430cde 0x664435804d0c5e 0x1864162823c84ab 0x61a337c62f019e)) (q (w 0x8fc54f861b0a52 0x8e2294c21d030f 0x11942948031058a 0x2bf44b4837f0962) (w 0x33c0af81550cde 0x664435804d0c5e 0x17ec611446584aa 0x8dc2984529946a))) (q (q (w 0x144c33481870b22 0x190443c8935161e 0x28d42a685530eda 0x28b41348c0109ee) (w 0xf8458484e51062 0x18bc31d8881019e 0x13412a888308ca 0x57c43b819910d6)) (q (w 0x21dc25f8a10830f 0x8de0cc886b02be 0x1724289830b0a85 0x21fc43c89330826) (w 0x15342a9876b0bf6 0x300427b8a351302 0x220c0c38875046e 0x119431d888104aa)))) (q (q (q (w 0x664435804d0c5e 0x61e134815f10ee 0x5243eb83b909f9 0x1efc3b98bc31062) (w 0x61c44286430cca 0x21dc12a888304d2 0x11c401c418782be 0x21ac026862f019e)) (q (w 0x61c5a140398332 0x14c08140398072 0x2534590873d030f 0x664435804d019e) (w 0x40a11bc03910e2 0x8fc0c3873d004e 0x21c411b861907ca 0x134067862f0072))) (q (q (w 0x150a01cc19910d6 0x2c1c29a404d8b92 0x220c4f58812830f 0x111443984810906) (w 0x6660af88770072 0x8de360872705dd 0x2212aca590cd1 0x1c4c1f883f50046)) (q (w 0x3bc3b6824f131e 0x12fc61184f701da 0x21b4426814b1062 0x111443983d701e6) (w 0xe4114843910ea 0x3fc0cc815f10ee 0x12fc62441998072 0x10e443a887708cb))))) (q (q (q (q (w 0x1db44c78a5089cb 0x13940aa84f71026 0x10e443a83d710ee 0x1396435844510e6) (w 0x120c337c1551025 0x1114439819909ca 0x66601c815f10ee 0x294443580ff16f5)) (q (w 0x2514497876d131e 0x130c1db84fb0ed6 0x221414c82a91062 0x2e8444044e58556) (w 0x27d42728873088e 0x221426184fb0ede 0xedc15482ab1062 0x21ac4da8b7a89cb))) (q (q (w 0x12d45ab8ab68e4f 0x111c21788811302 0x312c442494d89ca 0x12d4213854114c2) (w 0x15045ff84f28a83 0x114412482450c32 0x13941db86310aaa 0x21c44a688730906)) (q (w 0x2cf455b454190ee 0x263c3b684f3096a 0xf5c120886b14a2 0x220421d86b110ea) (w 0x253443984830a82 0xe40aa881309ca 0x21dc0cc8871076e 0x12d434944e582be)))) (q (q (q (w 0x1db444284f30d4a 0x1b0c4c786410c86 0x15061eb84891652 0x21d42a0824110d5) (w 0x150622388730876 0x15041558a2f1109 0x21cc38b87190e2a 0x2134318844704a6)) (q (w 0xe4079887b10da 0x220c0cc8871076e 0x94e0af887709ca 0x29522a0c4c31301) (w 0x122412988810aaa 0x220c0cc8871076e 0x94e0af887709ca 0x2212272c8a70e81))) (q (q (w 0x14bc3528591149e 0x187c2ac85130c72 0xfc416e82e310f2 0x13cc3b6898f126a) (w 0x19ba361c3d70902 0x119443a425384a6 0x19be2af863888cb 0x1c5e35d82ab10de)) (q (w 0x1b0c38cc3b9185d 0x21e417183f28d87 0x21ac24180b10772 0x2dec40987d70ad6) (w 0x3fc0aa815d0c72 0x119436188830c3a 0x111c35d887510e6 0x30c433c43f38876)))))) (q (q (q (q (q (w 0x14bc29883fd0602 0x154c43c85a50a26 0x1dbc4fa86330a9a 0x8a43eb83b909f6) (w 0x2204313872702ba 0x260a1fec3ed07e6 0x309c3ac88850c82 0x87458883a488cb)) (q (w 0x21e4315846510d6 0x1dbc4fa86330aa6 0x52c27d88131062 0x220c43e80ff02aa) (w 0x1c641f9888107fa 0x94c43f83f308a2 0x21dc01c819910e2 0x18bc11e43a582be))) (q (q (w 0x119629c824287fb 0x18ac43589b513b9 0x199443c826904e2 0x1db45ff89350aa6) (w 0x554409848909e6 0x220c44286430e32 0x22041d286b50d52 0x21fc1f9845107da)) (q (w 0xe40cc887104a6 0x264a1d2c15f10ee 0x91443c860d0c2e 0xa642a6855305ba) (w 0xee46158c011356 0x1f5c43584830162 0x5540ae8b7b1026 0x11461f9888101fe)))) (q (q (q (w 0x88c5eb8bef0591 0x2e943c546c3848a 0xdb41d5832d0b42 0x24d43b9866109e6) (w 0x1f1c3e681c3131e 0x2bc449481c10aa6 0x120414c82a70542 0x604298432d8c86)) (q (w 0x1c140ce85a90e7a 0x21f42a6855310f2 0x7c43d247198492 0x89443587190c66) (w 0x914120860d0c2e 0x21f42288883065a 0x10bc439887b10da 0x7c643f83f31102))) (q (q (w 0x1c64196c4811801 0x17a430b82251106 0xaac354824510de 0x7c4442445190fa) (w 0xe94217887308a2 0x94c43f83f31102 0x21dc01c819910e2 0x184c122403982be)) (q (w 0xaac0ccc6a90d26 0xe425a8c4b110a 0x57c43b825310fe 0x16841a785c68073) (w 0xfdc118852083e3 0x150c11585448463 0x263c498823084a7 0xd3e2388c008463))))) (q (q (q (q (w 0x2ce21d2c5130a61 0x15ac31c43f38aa6 0x12245aa44518d42 0x7d449e471988e2) (w 0x1d661f084228e4f 0x1e2e06b80c30e79 0x17ce2c883a90be5 0x21aa437c2e31471)) (q (w 0xe43f8824d1756 0xc3417384e4927b 0x1f5c074867d1712 0x1cdc0a381591062) (w 0x13ec3b5876f1266 0x21342af887f076e 0xe43f8887b10da 0x188431c848508ea))) (q (q (w 0x24f44408b3b10ea 0x120443984891026 0x25a65958af2929b 0x21c24c1c19b0bae) (w 0x18ec2a68443129a 0x220431086a50c72 0x12244398813127a 0x1db45ea494d8902)) (q (w 0x2ac1eb83f5131e 0x188c21b886b10ea 0x286c31c863f10e6 0x253401c87f10aca) (w 0x18344e849ab8d4a 0x27ae3528639136b 0x9e416481f90f2d 0x157c43f85931306)))) (q (q (q (w 0x21c4352887d0556 0x25344d589eb0a9a 0x22041268bfc8f2f 0xe43f887971357) (w 0x99c09e89468f2f 0x834303860d02c6 0xb245ed821317ae 0x13bc155887d0072)) (q (w 0x2ffa09ec7970a2a 0x303c34842678a9e 0x99c44086230c72 0x190415582c903f2) (w 0x4f443f85930cc2 0x1dc4369876d126a 0x21fa09ec94d09ee 0x1a94354888104ce))) (q (q (w 0x21fc1028be084cf 0x1b6c33482af0b26 0x24d443e813d04d2 0x253427b82670eda) (w 0x1a442e4887e827b 0x199415585930c82 0x4f443582710cd2 0x13dc3b6893504ce)) (q (w 0x4f64a687971026 0x187c133c5590c71 0x4f443c86a5055f 0x21cc49e8812827b) (w 0x26aa3cbc4810912 0x4f601c87f1027a 0x24f614684a912cd 0x251e53081f30491))))))) (q (q (q (q (q (q (w 0x21f41458b27054a 0x16fc0fc85e4929b 0xaac34f8a610592 0x7e62c8854d10fe) (w 0x1b4c0fc8b6d0bd1 0x259c23884f70ee2 0x187431c894d179e 0x4f4441869f10fa)) (q (w 0x4f601c87f11356 0x19040fcc29509ed 0x253633a8471052b 0xa840e081d90cf2) (w 0x91443e8299054e 0x18a45be813d110a 0x1fc4126886b043a 0x192c38149ab8072))) (q (q (w 0x82c34284fb0b86 0x1eb44a287730d0e 0x21e42a786330f46 0xa840e081c302fe) (w 0x21fc1208299054e 0x21f45be89ab0d6a 0x221443d886d109a 0x1fc4126886b027a)) (q (w 0xa645dd47038072 0x220c3cb8b449357 0xec42e349eb8e06 0x18bc43943b18bbe) (w 0x145428c81bb14fe 0x47a0ddc0390fe2 0x27740438097026a 0x21e42d0862d06ee)))) (q (q (q (w 0x2f5c3eb83b10376 0x934435887d0426 0x21fc0f380390fe2 0x154c0f840878bbe) (w 0x17c40b183cf10e2 0x46c43f81fd010e 0x9d42a685df0262 0x1c6c3c38633053e)) (q (w 0x27d4384871d0f1a 0x6dc36286f10dba 0x74412b87770ede 0x24ec51a84f70b22) (w 0x24a434081e70b7e 0x220c321879713d6 0x13bc43d884d0e06 0x220409e8885049a))) (q (q (w 0x28d2043c0390fe2 0xa1c44186430f2e 0x934435808704d2 0x221401c87f11102) (w 0x144c1294087827a 0x16fc43c811f8ab2 0x6ee3898250826b 0x1f0c49481e7036e)) (q (w 0x2514318887b109a 0x24ec0e884f70ed6 0x4f44428643146a 0x25144948257010e) (w 0x190c51a84f70ed6 0x1b0a0f8c13d110a 0x27042e0887f0d76 0xfd41fc83d906e2))))) (q (q (q (q (w 0x1db44c7886d10fa 0x28d449d81d109ee 0x7f6426887b0c86 0x946074804b01f5) (w 0x110c43a87d710e2 0x1fc431d8b3b02b2 0x145409a42758072 0x1ddc3778275152e)) (q (w 0xa7c0fe88731026 0x24ec0e881b70e3a 0x24a40f3884d10f6 0x26ac27b876b128a) (w 0x9c4135822f0f86 0x21c3218a3503e2 0x21cc310813d110a 0x24a44d581e703fa))) (q (q (w 0x1dac4a280870f86 0x28d4117826b09ee 0x7c409e88850c86 0x18743588266826b) (w 0xfe407c8a2083e3 0xf7427241fd85c6 0x308c17382e1061a 0x3e407a83351446)) (q (w 0x1dbc39b876b1266 0x96c14f427589ee 0x82c23087c303ce 0x1b1c38f87410c92) (w 0x394075830d0822 0x1bbc07d8a2301d2 0x13dc3b589450eee 0x3dc193841886ef)))) (q (q (q (w 0x24cc17382e106ee 0x9d613a84f70ed6 0xf7428e85950e81 0xc3461188a70bfe) (w 0x288419780f70092 0x21cc59d887504ea 0x21c443f83b703fa 0x18e42a685650abe)) (q (w 0x1ac430e81f110f2 0x24cc39b81351106 0x1dac3b7898f1262 0x21b442684f70eda) (w 0x221401c87f110f6 0x1d0209ac087027a 0x17fc22d851d06ea 0x7c620a88a7061a))) (q (q (w 0x21cc44186b11675 0x21aa0fec47f090a 0x2b7438c8525045a 0x1ac444186430b26) (w 0xfb43108b3b085a 0x9d6043813d110a 0x17ec51485c10d01 0x7f413a887307ee)) (q (w 0x1cdc19781f110ea 0x24c449a8933128a 0x3e40228049131e 0x1db43b5876f01ee) (w 0x21341db84fb173e 0xe43f8887b10da 0x4d4043813d110a 0x3de15381c0808b)))))) (q (q (q (q (q (w 0x1140f8c55f10fd 0x1b320fec0870a9a 0xd4445380e501d6 0x75416442758e82) (w 0xa34382867903ab 0x11dc10588130532 0xe621bbc47110fa 0x24cc2e0830d072a)) (q (w 0xddc4414395928a 0x25141ca827508ea 0xedc27d876b1266 0x2cec43a855f10fe) (w 0x1fc443d886d109a 0x21c09e88850072 0x21cc173813506de 0x9d21bbc1fd05c6))) (q (q (w 0x21d43b58933072a 0x11d41db83e109f6 0x18d4441887f0806 0x18841bb86b10d76) (w 0xdbc17182e710e6 0x21b442681fd05ba 0x221401c87f110f6 0x4d42388087027a)) (q (w 0x18fc310845283fb 0x121413a43778c72 0x11423a82e7072a 0x220c43f83b70aa2) (w 0x24cc1bb86b10d76 0x1fc443d886d109a 0x4d404384ef0072 0x221420781fd064a)))) (q (q (q (w 0x1aec1bb4045827a 0x1dac27d83b710fe 0x13bc01c840f008a 0x1160fe8325010e) (w 0x21cc2408aa51105 0x7f402288750e9a 0x1d32022c135010e 0x220c24088730ab2)) (q (w 0x47a0fec2af0d62 0x25141ccc6810b7e 0xedc27d83b18ed6 0x1aec441887f0c86) (w 0x15641bb43d98d62 0xf6419284ef0072 0x11443c813503fa 0x11609e8885010e))) (q (q (w 0x21c30e85650c71 0x18ea09ec04510e2 0x120443986210886 0x4d4043813d1106) (w 0x286a09ec04510e2 0x120443981fd8aca 0x21c409e86b11106 0x1160438135008a)) (q (w 0x18f2043c3e10805 0x4f62b88135886e 0x1a54349872714d5 0x10dc56c4377854a) (w 0x130c5a4883087b3 0x1bec0dd4411910a 0x116e35286928377 0xaa444284c31061))))) (q (q (q (q (w 0x14ec57944e58556 0x18e434986950c26 0x8ac21345198d4a 0x177e12282490c32) (w 0x14663528a070a31 0x139428c85df156d 0x1042272c045096a 0x2204126886b163a)) (q (w 0xe43f8804509ca 0x8e40b589e6808b 0x302c31980970f4a 0x1982208c54f0b26) (w 0x221432186330f4e 0x21dc2088875158e 0x18bc4398607008a 0x153c31488830b26))) (q (q (w 0x188c440862d10f2 0x14660ad881289cb 0x21dc27285df891e 0x21cc3148883008a) (w 0xaf45b544e58c5e 0x16441e582450532 0x2514437866110e2 0x1e943d1898f126a)) (q (w 0x123c31688790c1a 0x21fc35f815b1026 0x190c317887309ca 0x11443b8ac7110a) (w 0x220c01c87f10c0e 0x2fa403346358c52 0x10c418c8bb31746 0x15342a988710796)))) (q (q (q (w 0x21e430586350c66 0x139443f81610c5a 0x21dc01c86231102 0x2dd44424067808a) (w 0x3a44b584b5099e 0x123c052806710ea 0x56c0a888131062 0x11443b84e510fe)) (q (w 0x18bc43986291106 0x2baa033c0390fe2 0x19c36d84e5854e 0x1b6a033c87d0c1a) (w 0x100a31ac87d1622 0x2c1234ac43d05ee 0x10fc59146c38096 0x12c05280fa8dbb))) (q (q (w 0x5840ad87d71026 0x11443b80390fe2 0x1b9c26783728e07 0x21dc0a887031062) (w 0xb8c55e4373808a 0xdca381c55910f2 0xaa4418837381d2 0x112443a88710482)) (q (w 0xe43f886bd12a6 0x2214033804510ee 0x7645894713963a 0x2a2433b86790ca2) (w 0x21d421888708e33 0x2b1443f84110daa 0x7040bf81d910f2 0x2c4412382a1057a)))))))) (q (q (q (q (q (q (q (w 0x2a240b5821d0482 0x1c64441848f0a16 0x18d438988810a0e 0x56c409887d00ce) (w 0x25aa208c04510ee 0x142e43a80e9099e 0x21c2208c41110e5 0x21d4292843105c6)) (q (w 0x2bc43d284cf1262 0x21e42a785930c66 0xaa40e0883102fe 0x5ac43e8299054e) (w 0x221402288770482 0x1c4c4408a89163a 0x2c0236ac0670c6a 0xa84120471381d2))) (q (q (w 0x220c43f86d50e33 0x21dc20886b70d7e 0x1cf2208c873008a 0x204c43880bf135e) (w 0x21d4292848f05c6 0x12d4267893113ce 0x164c3198af10f4a 0x20c40bf88790a9e)) (q (w 0xa6415382a90382 0x2a740b587190482 0x21fc10e8a8913ba 0x1af435f88831102) (w 0x11443b887d0d6e 0x2c74442863500ce 0x14fa36ac41110e6 0x2afc123842109aa)))) (q (q (q (w 0x21f432c848f0a16 0x11443b80390fe2 0x1084285453f910a 0x220c33c847109fe) (w 0x204c06d80930a7e 0x70441881d902b6 0x21f415382a90542 0x87454e8a890daa)) (q (w 0x18d403389dd012e 0x21dc43980390fe2 0x2c744428411008a 0x1ccc19940938482) (w 0x142e24e86788823 0x21c429fc3cb0bed 0x15342a7855310fe 0xf84567841e8dab))) (q (q (w 0x12d426788750852 0x2bc438cc04510ee 0x220428588830daa 0x5fc0ec88790dba) (w 0xa9c150878b0382 0xaf410e8a8913ba 0x18d4033887d0532 0x20c40498b1d110a)) (q (w 0x904022887702a2 0x21e42a78af08dab 0x20c40e0871902fe 0xa6415382a90542) (w 0x2a244ee878b0482 0x220c440887f043a 0x1b5435b86bd0d7e 0x18d458e88850126))))) (q (q (q (q (w 0x11443b887d00ce 0x123c138894880cf 0xdcc43a40938c86 0x268c224843310e2) (w 0x21dc35e8a3d10e6 0x22141268881008a 0x21ac15488310556 0xdce01c87f100ce)) (q (w 0x28f443980930a31 0x220402288770d7a 0xaac4428299049a 0xe43f8806710d6) (w 0x18d62248c048a33 0xdce28c83731105 0x10cc35e87a912a5 0xaa441884cf10ea))) (q (q (w 0x93444082ab110a 0xe43f8806710d6 0xdcc25a804510ee 0x14941168a9a86e7) (w 0x1d3c4f787830f7e 0x14642ef83f88a33 0x21cc055887105c6 0x164c31f854d147a)) (q (w 0x1af431d861f10f2 0x934440804510ee 0xe43f8806710d6 0x21dc35e863f0aca) (w 0x21ac1268881008a 0x7c401c87f100ce 0x11443b86bd0c7e 0x19c435824d1102)))) (q (q (q (w 0x22020f8c0390fe2 0x19c435824d0abe 0x18e22efc0390fe2 0x1af41b985df151a) (w 0x934440804510ee 0xe43f8806710d6 0x146628c83f686e7 0x21e417185930aa2)) (q (w 0x112443880ab0c3e 0x21cc219887507ae 0x11443b86bd147a 0x19c435824d1102) (w 0xdcc43f80390fe2 0x164c28c45df83e2 0x112443880ab05c6 0x21cc219887507ae))) (q (q (w 0x7c41b9887f147a 0x1af42ef86390a9a 0x934440804510ee 0xe43f8806710d6) (w 0x7c42ac887883e3 0x21dc35e85df0c72 0x21ac1268881008a 0x7c601c87f100ce)) (q (w 0x1f5c02583bb0e05 0x21fc2a683d702c2 0xdcc31c887110ea 0x268c30e84490866) (w 0x21cc05581f11106 0x93444086bd147a 0xe43f8806710d6 0xfe201cc04510ee)))))) (q (q (q (q (q (w 0xf74611404585c6 0x2d72033c475096e 0x7c6458854f1832 0xe41b9c195048d) (w 0x101a2acc21d0a33 0x2d9a2efc403005e 0x123c5b346d58902 0x34c17c81128dbb)) (q (w 0xb3c2aa8a8e8e07 0xc5c2a14719859a 0x8e238dc5130baa 0x1724347471f82f6) (w 0x1e2e032886c8f0f 0x1e5e00a800f0595 0x19e23d3c62d1031 0x19408147a9851a))) (q (q (w 0x205c2418bf48faf 0x22940af8155115a 0x20c614686769027 0x22824a4c2f70811) (w 0xa2c33a4953933e 0x27ae2d986250c9a 0x298a503c6271649 0xfc445487491266)) (q (w 0xb3416882cf0876 0x10841d084229423 0x288e21684209443 0x28a6203837f0811) (w 0x22e2516cb8f080d 0x1e2c0814a2f96ba 0x28d62b3886c8f17 0x2a3a51cc57310d9)))) (q (q (q (w 0x288a531c2cd059e 0x2ac1fb4a2387c2 0x2d72546c2cd05a2 0x22e43a785510f06) (w 0x230445885c90daa 0x182430e861f051e 0x2a0c5ae428f8c72 0xb3c4588551065e)) (q (w 0xe043394a83859a 0x15f450d4a8f860a 0x2a6e3d68632952f 0x2a9638c85550e76) (w 0x252255bc0510361 0x11b408b49498c56 0xee43ed41178ca2 0x2b163128c14957b))) (q (q (w 0x17da56cc2850e3d 0xbdc0894b018422 0x2c3e2b7886c9613 0x2ee23cbc0130f2d) (w 0x22d43cb4b118b4a 0x2c4e1f289488f2f 0x272a590c5130a69 0x189457c49cb8d6e)) (q (w 0x135426b879695f3 0x24f6313893c9647 0x13b2592c6110ce5 0x2f4165414d829a) (w 0x1ae42bc863e9657 0x25e64bc86868d73 0x17d2595c0cd1655 0x12d42104b398782))))) (q (q (q (q (w 0x14402d82ca9687 0x2d2625f84f6968b 0xfc25aac197035d 0x18ca5b2c4811406) (w 0x2db63d28b6b8aa6 0x1082043c2f7010d 0x1e5c5918b8f87ce 0x92411189de9647)) (q (w 0x6540d781b1048e 0x20625d2c8b510da 0x91a40cc62d0176 0x6545a28bb3844a) (w 0x8941b94b4590da 0x2f1e1e5834c9773 0x2c4a5e7c195035d 0x15744364b13817a))) (q (q (w 0x2a9655288ac97b7 0x21b24c9c6251325 0x2d145d24be1832a 0x9225d2cbdb168b) (w 0x10144624bdb9716 0x147451f84710b22 0x24c4499861d14de 0x1cd43998a83131e)) (q (w 0xb3c2a88a63076e 0x22c416982cd05a2 0x2d744f186d4880b 0x228461e89e39182) (w 0x1a945694a83880a 0x183412989990e4e 0x18f431f886d0c12 0x22842278a830a9a)))) (q (q (q (w 0x283a541c5dd080a 0x2e9454188a5146a 0x20d45f0898497df 0x28fc20988c5097e) (w 0x153c31987a31266 0xb441678bef117a 0x1e7a5f7cba51162 0x12fc46288350b92)) (q (w 0x91a3cfc4b5097a 0x82410081c10446 0x21b40ca80650362 0x18cc2a685531142) (w 0x1e7c20989330f46 0x22e416888b5059e 0x1884223863a8f3f 0x2a8630e8aa097e3))) (q (q (w 0x284446286a1051d 0x228455088c10902 0x283c4528ae5089e 0x22e43cf88bd0abe) (w 0xa3e5d288b117de 0x22a41f0842f133d 0x129c40b4a11851e 0x118c4608797186a)) (q (w 0x12d420481130c4e 0xf8421084230742 0x154c14788a9085e 0x2e944588a111142) (w 0x18341a7840297df 0x154c5f78b2b159e 0x108c25a8a111142 0x22a421783e10842))))))) (q (q (q (q (q (w 0xd3e5d288b1051e 0x254a508c2ab0491 0x280c40949538aa6 0xa0440b481392a6) (w 0x120c46085910cf6 0x2fd436a851d08e2 0xb3445a898f1262 0x2fbe58c88a505a6)) (q (w 0x204e4098be113f5 0x18cc118c2310f49 0x2f84123821d110e 0x229416982cd05a2) (w 0x6345f74be18aa6 0x2f844504bef90da 0x22a41a788130872 0xd3e5d288b1051e))) (q (q (w 0x183451aca350c79 0x2fd621d824517c3 0xd3c45e843b1469 0x108a51ac28f1152) (w 0x22f421d860b0456 0x28d414788a9069e 0x8ac5f082468457 0x22a41a788bd0876)) (q (w 0x55c40b422b851e 0xd3e0af88ac851f 0x189c201422b8456 0x182c4cf4a35893a) (w 0xa4017810297c3 0x30161ab84ea97fb 0x18fc09f83090d16 0xce418a87550e9a)))) (q (q (q (w 0xfa455f82450842 0x1c6219ccbfd044a 0x22b440b83b7150a 0xbdc450815f02aa) (w 0x1c663cc88bd0456 0x111c2208aa51179 0x8ac17b88a10e32 0x111c0f888bc8e33)) (q (w 0x2cac1f28a28950b 0x15940ce83050596 0x104a552c6210456 0x303e16882cf097e) (w 0x303c34584211151 0x301c15c88ad106a 0x85c3cd8643118a 0x2a944fd8249048e))) (q (q (w 0x15345ae877d1266 0x22f43108a0f17e2 0xb445428bfd03e2 0x1c6432c822b05a6) (w 0x1c662bc8a0e83e3 0x205a542c617048d 0x1f6a40bc0c9186a 0x19403088a117b2)) (q (w 0x12d440b81030082 0x10bc1f0842112a6 0x57c456879f1152 0x22e41668719117a) (w 0x22c238cc86d03e2 0x7c445c8719161e 0x15345a241f1968a 0xe8424c87968e33))))) (q (q (q (q (w 0x108421184071452 0x2304313842f07c2 0x28fc1a7479783e2 0x22b21a7c2d1059e) (w 0x22845fc815d157a 0x1e5c595831b02be 0x22a421783e10846 0x1eb4499873b069e)) (q (w 0x26b218dc6330f46 0x2c9c0e081d583aa 0x914124822303e6 0x23141558a610d3e) (w 0x230431388b50636 0x111c571431b83e2 0x7c4460831b117a 0x1e6418341f18e32))) (q (q (w 0xc6e0f8822b17fa 0x22e41a7c55f1541 0x22b436a8a631182 0x22e4159886c8f2f) (w 0x22d418384050052 0x22840f888a50456 0x230434c82668567 0x298c39a898f0daa)) (q (w 0xacc30f84511172 0xb441678a3f118a 0x99e45081f1114a 0xace3cc8ae7145d) (w 0x99c456844d0635 0x304c22682b284cf 0x263c0f888a50f2e 0x1d6c39c87571262)))) (q (q (w 0x1d52133c8a104ce 0x10ec5fe83071472 0x7c411582671152 0xd4c34584ea84cf) (w 0xf9c09f83090c76 0x2e8c4d785710c16 0xce45fa82cb139e 0x8ac2278bfd03e2)) (w 0x27f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019703812),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(28,168),(34,12544240884268099248148),(38,1148550411701731526),(51,563003285842878486),(55,25942836127355921462632720756362311845709443399697),(59,887303695062114436),(67,73752924596188818339176649),(70,130869245464505973024653331),(71,102265185853589),(73,38388006882168002063015965),(99,689132662241525788),(120,14462382474972792766470),(123,128655679766700),(134,117108659953811),(135,75564874335441879479607453),(137,990910679573102740),(139,1139548704904274066),(140,981886983885512850),(143,136905171443809),(146,633901773527669425848832401556),(154,1121530463204860105),(158,1121530463003533513),(159,9187487473234877816899),(166,76775091584784699926102169),(183,1315079681447600132),(184,1315106069726666756),(188,9002826357370692731013),(195,73753035317174659844440212),(204,140203907596478),(219,14499618255385133416482),(221,36271685703549354183770164),(222,633898146676441616215547707565),(227,940942028866989159237143601188),(228,1711436584051941421),(234,77380661434358717948068013),(241,1720444884831576111),(244,124825649438156246720233486),(248,14295441475),(252,4686022487209388245054),(254,16711852233),(257,1116994974048518160),(261,1720444883154198590),(275,9408938480159858057363),(277,13154590787),(280,933438225419170410020041424949),(283,2028429149014349121198275170451460),(284,103366241058964),(288,1556661),(296,84628017435272684597575697),(297,1121527164670066785),(298,4612172460519632535612),(305,1099002567986733211),(307,1121506268646539331),(314,3813571724292565617873350145786860462323998724),(316,128655545450653),(318,1053946228801650845),(319,1139539361270243502),(320,1139539361270186141),(324,27808430166937916458303496),(327,123705326329884),(328,77380661434357071633440949),(330,9260837535487493898302),(331,1135011022027219100),(337,128655679651999),(338,140203437580460),(343,17181909221),(357,80273342496835),(362,108311694327940),(363,109411205955716),(364,116008275722372),(365,124804368744580),(374,11953868506667541897220),(375,11953940561512800755716),(378,70125667467949770584162437),(385,954875284611965060),(386,1026932878649892996),(387,1026937276696404100),(392,1468216364308684806),(393,1468220762757849094),(401,963883583378350214),(406,4612231011163414708309),(417,4612122919273994035229),(423,16980582641),(424,15053020595190753755202),(426,112709740839044),(429,113809252466820),(432,120406322233476),(434,224307083763778),(441,1458345),(443,9445881512302029979820),(455,14094897809210108289103),(458,1022576860013884418400430186569),(459,1153054008510218409),(460,115461603283139935385428062),(461,76171182140357687318487176),(466,1099008067021611172),(472,106696891090933873868808286),(474,1585329197751697485),(492,136905573982409),(505,54708505568571483967103049),(510,959370086871089300),(518,9445881522748330311893),(520,15200585535083281694728),(525,1711436584052219964),(557,1148555360644874430),(558,1585320401255923739),(559,136905372737737),(560,124826092304153396034289690),(562,130857454518438),(599,1135030266232471708),(601,136905372664009),(626,1458351),(642,9335178535359395651772),(645,9445872506202488479932),(648,222108060508226),(651,124826092371712337643085874),(652,178),(653,17114243231),(660,37782510954696409709248534),(665,1062977070777794724),(668,130857454428326),(670,1535796200598110268),(671,77380144848956865694474416),(672,4686017992406055067679),(684,181),(705,210015244607582),(708,633901773564526881900697657544),(718,15385147562958699274317),(720,13429734148748914294828),(721,307042983687519092713074475052),(732,1080994217999302828),(733,110514274640004),(734,1135037413527748780),(739,1648379043718479918),(749,1144046262788145326),(751,9003002018649834406021),(756,77380661434358721370996926),(758,8855464086055177527368),(761,9445818464103182475345),(770,1878068121400131634),(794,140754200305865),(811,1144052860663316666),(819,12581242475300793319484),(823,140754200461553),(828,1153060608667254972),(830,12618009843414641926169),(842,73752924618709015365042377),(843,9408965499558397796542),(860,1121528813467664553),(864,14351864145614343290884),(865,99136086640974748669124625),(866,14352044302795457003554),(867,14647012050793696116740),(868,140754200363237),(869,14942159955973048942596),(870,15089733908562725355524),(871,945855437886095507),(872,15385147558010427047996),(873,3481969),(875,1535796199658586172),(876,3547445),(877,128655545508014),(878,1531292598487506973),(879,14352044320389790793794),(882,2007206),(885,2892057),(887,3547417),(888,3547421),(889,3547423),(891,1787957642321502212),(893,14499618272979467206722),(894,14942340130748496445506),(895,14610298719827390726178),(896,14905446625006743552034),(897,8117540287063193264261),(898,15705030828),(901,3416373),(902,11400650838089163833364),(903,9187541525778134745284),(904,9445818464106941358256),(905,38387859353252509715259417),(906,3252537),(907,17114800369),(908,10268516419),(909,1148545463697924297),(911,1031427680908943508),(913,80273342496803),(914,3252551),(915,16040476847),(916,2150183033198643116711202311913476),(917,3285317),(918,3318085),(919,80273342496875),(923,3449161),(924,3481929),(925,3514697),(926,92368775725188),(927,1026900988382969956),(928,14610298737421724516418),(929,900800198816596040),(930,954843394345042004),(931,1134987379439861884),(933,3023201),(934,136904768676053),(936,38388007008281438160666684),(938,136904768790744),(940,118761685950662),(942,12544348967910376710169),(944,1143994578694602878),(947,12950091770787864870978),(948,1080944183911415920),(953,3514721),(954,122060287959253),(956,963850593599782998),(957,684627416702812184),(959,1032479775865302696979031826500),(960,3121509),(961,3481957),(963,1153061709118578910),(964,3285357),(965,972888030699487299),(967,1008886589873487968),(969,14020088513050473570349),(973,1860053722890649650),(974,810728206269186100),(975,46245877216784093756973123),(976,657604719426961424),(979,1031423831812767891),(980,1153060608667254941),(984,309519165997544756919897989124),(985,7707919833346148010728638538022972),(987,99136086627470547662479430),(988,73752887527039391577047177),(993,4686022494356415168604),(994,1117012568181407864),(1003,972888031773270164),(1006,633901773896676373164203933900),(1019,574473093641759578005508784260),(1033,65289927313988912304398403),(1036,1031423831812808851),(1048,9445872513900345000093),(1051,711649014467035166),(1065,140203437473964),(1079,102762421323924269040902169),(1092,38386973864499874327928852),(1105,9445881516151260184745),(1107,8052963392049551181626759792738308),(1109,8855464075059792781364),(1111,9372026978707803414633),(1113,9371972920119112179817),(1115,1026930674324349033),(1117,8412670170691841892436),(1119,1116972980930379896),(1121,116009819324548),(1123,8412616116501197168692),(1135,116558500986964),(1136,77380661380307276082315433),(1172,1720444885033271358),(1173,1540282755446382614),(1174,114860497212369227316109380),(1175,1720444882952806462),(1176,3416421),(1177,3383639),(1178,3416445),(1179,1715924790651093072),(1180,37783433354953239219109968),(1181,4612235516962065334364),(1182,140204712829085),(1183,130857454813353),(1184,1531274456680013844),(1185,140754200232117),(1186,3383679),(1187,140204712640687),(1188,8449581680390569533588),(1189,123709488226505),(1190,42540427918933105754469548990692835390),(1191,314474553079800153584981114928),(1192,309521886228302930912586989648),(1194,8744567407048492089396),(1195,141303955292256),(1196,138546787385374),(1197,1121515614495211592),(1198,977347095474798616),(1199,977365239832772680),(1200,977347096280104984),(1201,98966314582046),(1202,3137913),(1203,1148557009576755388),(1204,1153061708312854694),(1205,3468402264857574031380),(1206,136347495694366),(1207,141295700902008),(1208,99136086640974748803276808),(1209,10268442654),(1210,140204712886453),(1211,2892119),(1212,4685968444013859700798),(1213,1153060609539768536),(1214,1873550777609060432),(1215,1535780805556273232),(1216,544997683829129289),(1217,140754602672303),(1218,17114120351),(1219,17114144927),(1220,1153058408301666473),(1221,13134550210373355077668),(1222,17114218655),(1223,3416405),(1224,3579091739247865643028),(1225,9335137996365948010692),(1226,3579082728199984545812),(1227,3579091739247999860806),(1228,127558517047465),(1229,1044959372793946281),(1230,1044959372793946278),(1231,118761685926089),(1232,1720444885033402462),(1233,139104932864216),(1234,3449173),(1235,1720444884026638419),(1236,115465033918161135642271814),(1237,7047228262035711836252),(1238,9445881522748867313852),(1239,999917878962102407),(1240,86871686496284),(1241,1053944579265773737),(1242,2089205),(1243,136905640345652),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,139104663568468),(1247,139104663273524),(1248,2150158270771006118241827568320546),(1249,11946762375),(1250,8412616116498780954676),(1251,968384434159108228),(1252,1458239),(1253,9335178535359395627189),(1254,1153060609606779061),(1256,2089138),(1257,12752068743),(1258,11342700679),(1259,633902378470221576485691793573),(1260,1556627),(1261,9335025395928627650708),(1262,134153036538004),(1263,1053947328648847525),(1264,977365239832690760),(1265,76170738859983188569792579),(1266,8855464059666629992472),(1267,126035128867289459990429732),(1268,130857454583977),(1269,1153061709319807149),(1270,12752117929),(1271,3514709),(1272,98966314942516),(1273,117658012614742),(1274,3449209),(1275,4464580490782197825556),(1276,1720444882952871998),(1277,1728678),(1278,1044931881915711623),(1279,110512731136135),(1280,9445872513899808129203),(1281,22885113960),(1282,1044934630963486856),(1283,9335065929974743187604),(1284,1085478022457639048),(1285,4612231011163079073852),(1286,14020088513049399885853),(1287,136904768659609),(1288,2089126),(1289,1711489362825265212),(1290,8560320698775009263749),(1291,8560320698775009566884),(1292,12544348966810663755796),(1293,136904768659657),(1294,3449175),(1295,3137879),(1296,118761685926095),(1297,136904097587413),(1298,31435650401713008532832264),(1299,1153061709319880926),(1300,9002984002601856114836),(1301,5111771407403575510474127448834244),(1302,5111771402567281864138860839272596),(1304,17613853160286055090968586459025743899),(1305,38388006895683748747452445),(1306,9335065929974743187652),(1307,4612235510914415722556),(1309,8634103167071704154212),(1310,140754200305877),(1311,12618144956902162448454),(1312,12581147876616525348872),(1313,1153061709319880894),(1314,13134568226422340083780),(1315,1126034062429536443),(1316,3514711),(1317,139100368904339),(1318,128654874362028),(1319,1711437685778645084),(1320,12544222866021097578525),(1321,140754200363189),(1322,544992736026787920),(1323,1585329197751713865),(1324,209463475404880),(1325,127558718374054),(1326,187473242865756),(1327,1585329197751697481),(1328,140204713033918),(1330,14020088513049064480837),(1331,1153058409375523029),(1332,12080963636),(1333,140204578291884),(1334,1585329197751713809),(1335,12544240884268099321929),(1336,810733700538114069),(1337,193528073035868),(1338,3121493),(1339,1099004215777730733),(1340,16443228326),(1341,1148549312323993772),(1342,140750106255527),(1343,3579051200253008257049),(1344,134152566579348),(1345,616563053981050057407890890819),(1346,1859750),(1347,1026937276696404133),(1348,134153036538020),(1349,6641476438213530296372),(1350,1531270607046877209),(1351,5192923331761572794913563709317252),(1352,1053944578930188455),(1353,37783433282889047305846804),(1354,37783433354950489835978772),(1355,136903493492905),(1356,13423140936),(1357,28723585128),(1358,1098981675319574661),(1359,1098977826827509908),(1360,139104932995304),(1361,3579091736498750930966),(1363,900799097895395409),(1364,9335097462319832473764),(1365,1720444882952634419),(1366,1121530463003615433),(1367,12544222866021097775172),(1368,1585320401457291293),(1369,1482815),(1370,8449599696438547349637),(1371,8560081976655523029127),(1372,1126034062429560979),(1373,309512818251412942844479176724),(1375,118761685827731),(1376,14020088513050473963612),(1377,881516070503235676836121051156),(1378,9445872513900143747292),(1379,140204511600855),(1380,103915996954748),(1381,7822131103828367581207),(1382,38388006841633956014825497),(1383,13356122247),(1384,99515734925349),(1385,1144046262788087982),(1386,117110606307481),(1387,130857454837926),(1388,1031423831812841620),(1389,12581165904211053658180),(1390,14020088513050473963580),(1391,130857051668551),(1392,1720480069539831902),(1393,16980582616),(1394,16712081624),(1396,1130537659506532500),(1397,12752142511),(1398,4686036011203080978492),(1399,4464580491881843695638),(1400,4686036011203080994878),(1401,17114218662),(1402,1013431976781865170),(1403,123709958054101),(1404,9445872513900143747260),(1405,127558516547719),(1406,7969952822025031950489),(1407,73753035317191151377784965),(1408,9445818463007429755049),(1409,124807187701924),(1410,99136086640974748669059080),(1411,124806717800596),(1412,8449599696438547783828),(1413,1458311),(1414,14020088513048594579485),(1416,77380587606848379813331131),(1417,8449581680389965160595),(1418,37783396443445195127889940),(1419,1148541614534877394),(1420,27918278760),(1421,11946737727),(1422,2089141),(1423,140203907694769),(1424,1099005867796758692),(1425,8302007728900136337475),(1426,9445872510601273245907),(1427,139103925936302),(1428,12544348966810663952413),(1430,130857454837958),(1431,559608745709953851355422130238),(1432,73752444949314401467441285),(1433,1360031),(1434,9261364533069014925476),(1435,14093884498192089202719),(1436,77380144857964063741255856),(1437,140754200223957),(1438,1153061709319749822),(1439,633901773675243375687850434728),(1440,140204511707358),(1441,118761685925983),(1443,1458335),(1444,1585320401323089951),(1445,1531277205727518788),(1446,1585336894333083733),(1447,12818825246),(1448,38386973864503724162400276),(1449,9445872510600199241915),(1450,1044928033289470087),(1451,140204712902846),(1452,14093884496543291498527),(1453,1603406818918072355),(1454,13135216812939207835715),(1455,14020097521898996146236),(1456,14314948152665208881180),(1457,1711436584052031547),(1458,37783396443450692686463044),(1459,186923151433795),(1460,1148557009576886460),(1461,206716307021897),(1462,228706539577417),(1463,122060220833993),(1464,1153061709319749791),(1465,1603340298196131876),(1466,140203907596469),(1467,14430150857),(1468,103915996545052),(1469,16980025492),(1470,16980025508),(1471,140754602655920),(1472,141295700902000),(1473,107598235323386772811522116),(1474,9003002018100078477460),(1475,108312969494662),(1476,99135754568056224505602065),(1477,1720480069539807326),(1478,126034354072506568654069837),(1479,122060489294039),(1480,77380661434358721370620077),(1481,70730204196258027646017668),(1482,114860497212360430753292365),(1483,8560262138234951237713),(1484,132506722255023),(1485,981902380337037398),(1486,140750106263727),(1487,31435650401713008532815880),(1488,206716307120201),(1489,972895731106521223),(1490,15369183299),(1491,1148550411835916460),(1492,1071980970558218406),(1493,14295670941),(1494,14056905430107817787460),(1495,1148550411835777225),(1496,140749300031549),(1497,1360019),(1498,604183655912936430039030988932),(1499,604183655912936430039031259283),(1500,1384595),(1501,4686035998008270356542),(1502,77380587633871627650302125),(1503,5192923331761572853468054506873006),(1504,4686035998008270356540),(1505,4686035998008135876639),(1506,70730204155725630730969234),(1507,72846340934460285912645768),(1508,119688342092277903713206338),(1509,38386973864499874327928857),(1510,9187577547977144311956),(1511,127554691563656),(1512,59543433975688664711766024),(1513,111225787599528250737033264),(1514,1585335794821480533),(1515,132506856145073),(1517,1720466325644460126),(1518,122060220809287),(1519,1044957173770666150),(1520,134704671678665),(1521,959366236432547868),(1522,15385071003414905503812),(1523,7859209291241918349444),(1524,8560262142083443769477),(1525,235851754487900),(1526,118211661054084),(1527,5071206579731319068649665139056707),(1529,37783101282034714451451940),(1531,1067478469435760772),(1533,104465551450281),(1534,118760477499525),(1535,23690420328),(1536,544992736026804316),(1537,1585320401457192977),(1538,9371954918370355814558),(1540,9187451443338951557268),(1541,4464580490782332067860),(1542,118761685852307),(1543,1540284404713676831),(1544,29319919505400513654079508),(1545,139104932864153),(1547,136904768757913),(1548,23958855784),(1549,9408924975409900855487),(1551,140204444647640),(1553,3579091739247999860758),(1554,38386973864499874328125469),(1555,4686035998005518393373),(1556,544992736026804304),(1558,1556615),(1561,136905574195416),(1562,4612231011163414708253),(1563,1080989266169765993),(1564,1728702),(1565,118761685827750),(1567,136904567357641),(1568,30528956027997586645917716),(1569,4464580493531580899357),(1571,118761685926023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550303,get4 s2550303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e144f786dd051d 0x22e459182f316ba 0x304c22f894b1182 0x7c4452822b027e) (w 0x2ab209fc267089e 0x113c61f428f8c3e 0xc262278ae48567 0x305c456431b84ce)) (q (w 0x159418d88b91506 0x99c09f88a90566 0x2b4a09fc1f1114a 0x26642a2824303da) (w 0x1a8c03281950362 0x1544456886d1142 0x7c445285dd1506 0x18f430686090c7e))) (q (q (w 0x4fc2a687551162 0x7b457288b883db 0x267c5fe830683db 0x7c411581ed1152) (w 0x153431e860b0eaa 0x2f3c43641ed827e 0xc1c543802904cf 0x7b4227854d0456)) (q (w 0x99a159c1f1027e 0x99e2a680290062 0x92411181f50381 0x22d40ca8177048e) (w 0xc0c1c0853110da 0x187c08f851304ce 0x113422788ad0566 0x8ac09f854d03da)))) (q (q (q (w 0x18b411f413f83e2 0x1c6431941ed843a 0x2fba115c13f117a 0x10e440942678c1a) (w 0x22c409f88bd03e2 0x99c4c242b3974a 0x4fc45e81f1131a 0x23143268ba51162)) (q (w 0x24cc6078a3f106a 0x153c4f186330f46 0xb3c15988a90f3e 0x229409f88bd05a2) (w 0x99e5d288b103e2 0x99c456844b0f15 0x263c3d2822a84cf 0xb44133809707ee))) (q (q (w 0x99e0f888a5059a 0x21b4159c21d06e5 0x221c118822a860f 0xb4c16682d1060e) (w 0x22f44508553114a 0x2e9413388b1027e 0x44404a413f83e2 0xae4125411187d6)) (q (w 0x7b60bd81ec83e3 0x4c00780150e89 0xad4087422b91c6 0x10841908bec821f) (w 0x3143a24231884a 0x7bc2ed40b98172 0x5ec10f823a84cf 0xc1e0ff89b2856b))))) (q (q (q (q (w 0xc6e2418a5d14a1 0xce624086431275 0x26621f3c0310309 0x306428e43eb8a26) (w 0x190c3e144058b26 0x1ad433c44258902 0x2cc3664451851a 0x1204368445f813e)) (q (w 0x4c00a877a8c77 0x1b3a368c805001e 0x702367c3e50186 0x19dc33981db04ba) (w 0xb401281a884bb 0x21e31580868dab 0x1b7632182711419 0xfaa38cc26f0cc9))) (q (q (w 0xa3433a43eb8aba 0xc423aac6090c1e 0x11c44b5475b8716 0x1e2e0ca82428f0b) (w 0x87412381951099 0x1e662b3884c8f2f 0x13da3cfc2a717f5 0x1e0433047db8986)) (q (w 0x1e0642e859316b6 0x5e631780d702f1 0x594409c2e30a41 0x15a442a481782d2) (w 0x18cc3d28931102e 0x157442e48358a9a 0x27b241ac857106a 0x66c56b486d854e)))) (q (q (q (w 0x22a64d38414914b 0x3c00980150e45 0x22d60bf8aa89163 0x22e61f0842b1291) (w 0x13ca460c5c91485 0x6aa462c67b08e2 0x1a8431c495382e6 0xe0418146a18af2)) (q (w 0x26363518638930b 0x269e32184bd0d01 0x25024d9c6a514a5 0x14439149418902) (w 0x9dc15a49cf80b6 0x9c440849e38c5a 0x59c04b80c9046a 0x28363cb884f02ca))) (q (q (w 0x213438584450fae 0x101a517c85710aa 0x18842238a139426 0x28e63858a0d126a) (w 0x1482509c62b1425 0xb74509885d0aa6 0x24d4498816902ca 0x2834089870b141a)) (q (w 0x154c2d04a138e16 0xeac25d8c290aaa 0x1b8437186df0f12 0x110442d8489016e) (w 0x199423883751426 0x8d451c88650cc6 0x6d40b280070006 0x1c2c42b885f10a2)))))) (q (q (q (q (q (w 0x28bc07983dd126a 0x1e5c427860507aa 0xc8a001c16702d2 0x1c8a003c5450746) (w 0x2de123805b044a 0x9c40dac1551021 0xe3cb884f0006 0xdd63c083b109e5)) (q (w 0x47c36985bf0bc5 0x197c5ad83990f96 0x218a2d0c4bd06ea 0x197e42e8b5b0b26) (w 0x1b8e2a685730af2 0x25c07c8bd10815 0x16841ba823508e2 0xf54498870b02ca))) (q (q (w 0x5a43cb884f0c0a 0x12f41db862102ce 0x99c57d81b081f3 0x6541f583a30646) (w 0x154442e811f0a26 0x218c192840f01f2 0x18e435288690d76 0x1884498884d0dc6)) (q (w 0x3e421f885a81f3 0x24c442686e30c7a 0x15c432f40f98c42 0x215450d854d0aee) (w 0x102a07cc93101f2 0x266208fc62b05ee 0x157432f4375800e 0x93443245a18ac6)))) (q (q (q (w 0x213c42b80f90cbf 0xe00187ef0f2e 0x3e64708c1b1145 0x9343f784450fad) (w 0x2ce23c0c797109e 0xc742a345cf8b9e 0x9343f74789832e 0x213c3c08a0d0f97)) (q (w 0x286c43247818f2e 0x1e06426854d0f02 0x217458f86a901f1 0x15542a9884d10c6) (w 0x1a9431c40f990c2 0x2194310854d10a3 0x21a43c0885501f2 0x1b8c42640f98c86))) (q (q (w 0x21a431086a50c72 0x6ca371c9310c86 0x70402d878182ea 0x64c0c683070e46) (w 0x91412482250446 0x1fbc42fc2ab10c2 0x1e5c427824d109a 0x1b8c432864310d2)) (q (w 0x2132371c8570006 0xc49880f90b42 0xe371870b10ae 0xaa44348b37105d) (w 0x204207cc2990556 0x55442d882f184e 0x1e5c427815f0296 0x213c12687ef0b43))))) (q (q (q (q (w 0x217c43446e38f2e 0x93442687ef0dc6 0x1c2e3cb884f0a9a 0x1c2e38580031631) (w 0x157e2af86bb0c71 0x215c38588650c42 0x1db425e84fa90bf 0x18f421f885b076e)) (q (w 0xc50d88550c42 0x218c42b870b10ca 0x1a94434400390be 0x215c31086390006) (w 0x21943cc870b10ca 0x88c12140038e16 0x1c2e0ca8248887f 0x20bc40884bf0685))) (q (q (w 0x57c0a5815510b6 0x217e0018797109e 0x9c4058848f1575 0x1e5c427816502ce) (w 0x238610781b09147 0x2632506c7990c71 0x213460f84530ace 0xc9430f83ed081e)) (q (w 0x159c35e8638931b 0xfd4240884d10b6 0x213c05583d70e92 0x15c44284a138f2e) (w 0x190c434898d10aa 0x59c30f8a130f36 0x217c3f783d702d2 0x1974291498d8006)))) (q (q (q (w 0x1b643cd8783046a 0xfdc3a987490e9e 0x213c0b4816502ce 0x3e41224a138f2e) (w 0x18fa07cc60d128a 0x28be35e8a1b8892 0x190c07c885110d1 0x12041fa87490f36)) (q (w 0xb8c42a8a2f10b6 0x217442685671426 0xf5c0b48167131a 0x1fbc3cb884f0156) (w 0x1fbc32f800310be 0xe3cb884f10be 0x3e63cb824d109d 0x59e2a98c19102d))) (q (q (w 0x7761c381dd0b71 0xe1e07c815f0fdd 0x6d21dac47f0769 0x1fbc1c3885b14a2) (w 0x1e5c42783d701f2 0x12fc55840f990ca 0x57c0a5885b105e 0x9343f781551022)) (q (w 0x263c3b68797109e 0x18e207cc86501f2 0x187450643878ace 0x1ac4001886701f2) (w 0x3e6001886701f2 0x3e442b86270c71 0x219c358800310ce 0x2c9a40bc7990006))))))) (q (q (q (q (q (q (w 0x153c5ad482f8ba2 0xea427d485190ba 0x285c0be872290bf 0x144c2228b13063a) (w 0x88c183498d8aba 0x26341918acf156e 0x6542ae85450746 0x103c43083eb0a26)) (q (w 0x1fbc42680f910ae 0x213c40b8865049a 0x260c593498d8f2e 0x218434f82ab16d2) (w 0x19042f088c4941b 0xa9c3428687164e 0x21a425e82490532 0x21442c88195141a))) (q (q (w 0x1eb449889450ee6 0x153c31987a50f46 0x189c430898d10ba 0x1fbc0af885b109a) (w 0x215c3cb884f049a 0x2194001886701f2 0x2adc05b4003902e 0x8442b181950362)) (q (w 0x21343f7800310c6 0x213c40b8865049a 0xea44ca40038f2e 0x1e0c29185910bee) (w 0xb8c05580450e9e 0x216c3f788550902 0x10ec21b886710ba 0x2a8442b861f0866)))) (q (q (q (w 0x15e453386390c7e 0x213c0b481650422 0x1aec00188590f2e 0x1d3442c40b7909a) (w 0x3e642685670006 0x9220b4c60d06e5 0x1e0e5698523854e 0x144c0ca899904a6)) (q (w 0x21544338bf310ba 0x10dc35286b110b6 0x59431e86390866 0x2dc431800310b2) (w 0x3e442b884d0f32 0x2fcc4cd8854902f 0x21640b286bd10b6 0x1e6405b88630006))) (q (q (w 0x182407c8857109a 0x1874433861f10ba 0x2fcc42a4851902e 0x18fc219843710b6) (w 0x187442e886710a2 0x21640b288170c3e 0x215c05b88630006 0x22c205bc79901f2)) (q (w 0x11c433c40f990c2 0x1e66289899a82cb 0x14e440bc2a70bb5 0x30ec1238249063e) (w 0xc41814851832a 0x213c05b865e90b7 0x273c0d4465f8f2e 0x704183867503b2))))) (q (q (q (q (w 0x184c3068225164e 0x92412382a70542 0x197c3f7884d032a 0x10e44cf486190c2) (w 0x2186430886690c7 0x22c605b88650dc6 0xf439180cd1459 0x108c306822509be)) (q (w 0xaac12482450842 0xc42c842f07c2 0x55440888a310ae 0x21a4430865902be) (w 0x2dc43287cb1162 0x6d201ec797109e 0x9c39141b59146 0x91c0d881ab044a))) (q (q (w 0x21641f581950642 0xc7c2a282670006 0x144c1f581950aba 0x1a7c35a816710ba) (w 0x10bc42b884d007a 0x9343f7843910aa 0x1e5c42780b710ca 0x219a0b3c00310b2)) (q (w 0x10bc42b8167036a 0x9343f7800310b2 0x1e5c42780b710ca 0x219c35a885082cf) (w 0xf400188590b42 0x21943e5867f02ce 0x6d63cb884f016e 0x28a424c8a2101f1)))) (q (q (q (w 0x21641f08167080e 0x9222d0c6270006 0x1c8c0c987978582 0x197c3f780cd017a) (w 0x219441a803d0b42 0x1b8c43245a1816e 0x6d42d08867016e 0x2dc4e88868816f)) (q (w 0x1a7c43341b58c32 0x33440888571146 0xd5402d8103018a 0x92407c82250326) (w 0x1a2c26f84e3048a 0x6d432f87ef0842 0x59c01e800310b2 0xe42680b710d2))) (q (q (w 0x144201ec13f0fe9 0xb4c1b240b785a6 0x3e63108bcc818b 0x27aa09fca8d0079) (w 0x1a6c46041678d3e 0x21e2158086836b 0x3032169c4451625 0x93401e43658872)) (q (w 0x168631586948a23 0x272a32fc6251621 0x18b415a468b8c52 0x1a562ae8798856b) (w 0x2eda2c4c4990b11 0x122c2ce46e38c5e 0x1c8e34f89d68b3b 0xa423ccc629167d)))))) (q (q (q (q (q (w 0x153c20242918d52 0x1f2e3148bbe880b 0xe520e2c1c5038d 0x1a7c2f441c78996) (w 0x37400680e0872b 0x3861f286e281bb 0x2e321acc359175d 0xadc4c145e986d6)) (q (w 0x1fbe2458b948dc7 0x1f920e3c3ad038d 0x22fa3fac88100c6 0x108a408c88100aa) (w 0x2df241acabf1186 0x11fc1a8484d82e6 0x545e2484f88e6 0xb8c52083f090a3))) (q (q (w 0xc11b485587ae 0x215e34e8a26846f 0x19e242cc5791541 0xdfc42d485d8702) (w 0x21862bc863890b7 0x21961db859304a9 0x9c3dc805105b1 0x242451d47b98c32)) (q (w 0x21a637e80b690cf 0x2274493851b1091 0x228e0288b548a37 0x164c52f89e70ed9) (w 0xb842ca851c9163 0x35c5f348c18bfe 0x102c19b840681af 0x29941f848c581ae)))) (q (q (q (w 0x260e49a898f0916 0x29520bcc21d02f1 0x2656244898d8772 0x1b6c18381f30351) (w 0x12c4205499b8b16 0x272e1aa836105aa 0x23e24e7c3050815 0x212a4ebc4c3097e)) (q (w 0x275e4eb883d097a 0x23524f5c5ff0829 0x22de45b890b0aa6 0x2b244128c35122d) (w 0x275c0c7854d0db6 0xb1434881a90366 0x266c0a582bb0586 0x184c30c89cb00a2))) (q (q (w 0x18bc40c817b047e 0x111c2178179019e 0x20661428277050e 0x246c15d82c50d21) (w 0x245c2a9848915da 0x24244698919104a 0x111c222858f0b16 0x234e142828704d2)) (q (w 0x230c4e5818f0491 0x1b6c14282870c5e 0xaec40c817911a6 0x119c4e748c3819e) (w 0xf94367811506ae 0x33c317814b1186 0xa1413b844502f2 0x1ee44e541159032))))) (q (q (q (q (w 0x3002233c0cf0c5e 0x4544ee46cf93ae 0x6a208ac0cf0c5e 0x21b436d47b9831e) (w 0x45608a88fd15aa 0x119a0d3c1a70205 0xa1c0bc81b1156e 0x382233c17b050a)) (q (w 0x5ec0d8846700ca 0x702070c1150586 0xd8c02883070f72 0x18641108a2d1396) (w 0xa0c1438277050a 0x33c3178239047e 0x40a0bcc11502f2 0x45406781790342))) (q (q (w 0x2b540d380e084ef 0x33c08a817904ee 0x152c2c58a7a81c3 0xef41dc88d4822b) (w 0x69e2148a3482f3 0x270213bc19515e5 0x148428f83710b2e 0x131434043718006)) (q (w 0x133c45444678c92 0x131c20a452181d2 0x1cc418847b981d2 0x182430a840a9033) (w 0x13ec1b584f69187 0x1ab6356897a91a7 0x1ba484c0031461 0xc360406f8006)))) (q (q (q (w 0x2600180088d83 0x1b1a366c0030d99 0xc36546c78006 0x1c0600187008d97) (w 0x1b1237fc0030dfd 0xc0db46c58006 0x229e00188a6836f 0x9d248cc0031381)) (q (w 0xc22f42758006 0x117e23184e88007 0x25ee404842f11e9 0x25ec21684470ff9) (w 0x266e02889fc92f7 0x91a4e0c1950071 0x1b2c38049cb8a72 0x27762b3863c939f))) (q (q (w 0x15742a249fd82d2 0x91a506c513032a 0x284e30986511522 0x4d237cc6cb0df1) (w 0x10cc4d141358afa 0x12dc23989909347 0x3c009878e944f 0x1092517c8fd002a)) (q (w 0x1b341a84a31897a 0x118c1d386d09473 0xe1434f8a61167a 0xa1c3148b6912ea) (w 0x29061db87289477 0x108251dc2ab1475 0xdfc42e4a5387d2 0x20be4178a6086ff)))))))) (q (q (q (q (q (q (q (w 0x16442c985371001 0x1dea42ec6170c1a 0x15a44ff81b100be 0x6c401381aa93ff) (w 0x28063098a0094bb 0x298e30b85690a89 0x1704340838d0bc5 0x1eac36987a3128a)) (q (w 0x132c1868412871b 0xc3c00180c494cb 0x2600480f0818b 0x3c60cb83210a8d) (w 0x299e25d84b70e81 0x924429818d1499 0x293616f8a3890a7 0xbe406684450225))) (q (q (w 0x29ee2b3887c85f3 0xc8a541c1950a95 0x162c49f4a878076 0x65443e493f8b1a) (w 0xc463928310951b 0x187c09e4aa58e82 0x2ab62cd8918827b 0x18d22b8c5711435)) (q (w 0x2a342a246358d7a 0x206250dc58b0b1a 0x2f408148198d9a 0x69e1f081a6951b) (w 0x127431383e10bbd 0x16342c58a82956f 0x2aee10e82428b1b 0x7460e581d10a3d)))) (q (q (q (w 0x2af632284790cc1 0x190c33142ed85da 0x286e53d8a1a95ab 0x29ee1db84bd09e5) (w 0x2b5e3308a7514dd 0x1b32572c2e307ed 0x198a573c0e501d6 0x1632587c64704d6)) (q (w 0x153449f458d8616 0x19841b585e2927f 0x1b4c3d289350b32 0xacc43e436b8f56) (w 0x162c2c78b409623 0x93458888968b17 0x163e50d8917100a 0x44a402c3d71305))) (q (q (w 0x34c55a48978052 0x23f40af858e9307 0x24bc2c68a3e91fb 0x23f425e870b0532) (w 0x16363d189451266 0x21f255ac5690361 0x245c48d86330b1a 0x52c274458d9436)) (q (w 0x163c1b1835f0b16 0x163447e840f09de 0x2c4614c870a8b1b 0x163c0aa8ab11049) (w 0x18cc48b482591fa 0xaa427549179436 0xd7c3ba82490556 0x10bc47e84ef06c6))))) (q (q (q (q (w 0x1dcc412435f8b1e 0xd7a1b1c9170f5a 0x23c41b188e3032a 0x262a1afc87d0b1a) (w 0xaa4385436385c6 0x246c26188430b1b 0x23f41af84b50b16 0x10bc3ba435f90fa)) (q (w 0x21f449f835e8b17 0x1fbc2cc85e686bf 0xba45c183f08b1f 0x104c1c989a08fdf) (w 0xb406d44cb8996 0xdda016cb7b16fa 0xa0c410882d0d56 0xd7c10e8239050a))) (q (q (w 0xa1c35b879881b7 0x20961588b5686ef 0x20fa331c6470cc5 0x209a421c14702b6) (w 0xd4243ec82d16ea 0x3945738237061a 0x28e2471c2cf01d6 0x2032478c2e5061a)) (q (w 0x23f63f9880b1476 0x91248bc19d0a8d 0x3da48dc6411716 0x3de1af82450542) (w 0x2bc23d848d1471 0xe2c1c985e2815f 0x262e3258b58927f 0x1a141c9864906a1)))) (q (q (q (w 0x19243cd4a1b8d0e 0xb8c16f88f1018a 0x1fca062c09f07ae 0xe2c27d4a3996f6) (w 0x192c12b86849477 0x160c51d884e84af 0x155c2e48b2c8c97 0x1cac18682ee909f)) (q (w 0x124c3b187650dbe 0xc3443442ef86de 0x1cae05b879a8927 0x1d02152c35f0549) (w 0x259a3b1c48b08f2 0xd7c4058b270c4a 0x22444ba89028ecb 0xc3c4784869920a))) (q (q (w 0xaac5ab430f85be 0x1a7c35b890491e3 0x2c6615586929627 0x2c8e44886b31131) (w 0x2ba595c60f0a5d 0x175c42b409d813a 0x215e2ab852e815f 0x215a0c2c5b30309)) (q (w 0xd7c0e048578a26 0xa8e1af82a28383 0x1c12391c35f0e45 0xd7c140470586be) (w 0x9f61af827c8503 0x1b6a515c35f1455 0xd7c13c46db86be 0x277e1af89de84f3)))))) (q (q (q (q (q (w 0x9fa593c35f164d 0xd7c007427f86be 0x4e1af8012801f 0x1f2a00ac35f0029) (w 0xd7c5d347cb86be 0xe561af83949673 0xa4259fc35f17ad 0xd7c58f429186be)) (q (w 0x2d061af8b92963f 0xc1a12ec35f04b9 0xd7c428430786be 0x2a461af8a9090a3) (w 0x214a417c35f105d 0xd7c509485386be 0x20cc412889e86bf 0xf404580089427))) (q (q (w 0x22e36d82388013 0x25cc3ff81510fd9 0x2d565ba88fe968b 0x2d5e0aa815f1041) (w 0x1e725acc4811815 0x2b443344b5b801e 0x2d544824ad193ce 0x196c28b4b559122)) (q (w 0x2d763628b608a2f 0x209a04ec09d07ed 0x87413b4b61828e 0x53c0a387d296eb) (w 0x874154878a9707 0xe42078b1d13ae 0x24140a8884a971b 0x2dd65c6803916ea)))) (q (q (q (w 0x2b42046c1070119 0xe042de4ad1926a 0x15ec2fb8347140a 0x105a5c6c2110796) (w 0x236c4998b8d0616 0xfd4020804b0e92 0x58405282890fd2 0x248435f815b10fa)) (q (w 0x36a43ec80d07ae 0x25c05289e702d6 0x164c3198c0b0f4a 0x249c48280e910fa) (w 0x2dd425f8b1d101a 0x36e01c8515096a 0x21f605881470fd5 0x202c3f687f316b2))) (q (q (w 0x2dd60a3883293cf 0x22725c6c0ab14e2 0x279c5c68b59049a 0x2e3460549e781b6) (w 0x279e4f380db168a 0x2d6644f824d1019 0x1aac58c861304ed 0x22425c9c0390ffe)) (q (w 0x2ac5388b9582b6 0x12fc5c98c0b174b 0x12d406d8b5913ce 0x299c38a824e81b7) (w 0xf5c28d8b6505d2 0x36c11480f3007a 0x18cc56887a4849f 0x93c4b942e98b26))))) (q (q (q (q (w 0x2c44d8424f81b6 0x36c0a5851b9066 0x2d52127cc0b049e 0x25c174822902be) (w 0x1c560af890285d3 0x2c52174cc0b05d2 0x12fc4f88b570162 0x12fc25a82e90e2a)) (q (w 0x241206dc0db049e 0x112c3eb424f82be 0x294142882685d3 0x25c48588070e3e) (w 0x29541da8a408897 0x18cc3d68773059a 0x8fc42e8668876b 0x1c7c0bd862d04d2))) (q (q (w 0x12ec1da47159002 0xf5c5b28023096e 0x15bc31681868faf 0x51c411418782f6) (w 0x61c4008841014a 0x2d9416e87d70896 0x25c25f803907ae 0x1c7c0528b788faf)) (q (w 0x1f5c42ec90f1016 0xf5c4fb8039012e 0x54440747d781b6 0x2082421c8431042) (w 0x210a487c8fb15b2 0x243a4f3cb45014a 0x243e04b87ff014a 0x7944fbc64716b9)))) (q (q (q (w 0x201433485e30392 0x1ca43d883690b1e 0x29404c8417061e 0xb74011871501d2) (w 0x24cc36983f116ce 0x1e8c3d5898f126a 0xe41eb86330f4a 0x2ce204cc0970452)) (q (w 0x20042c7c71f0506 0x2942c788228e2b 0x264225815b0e2a 0x12d44f384cd098e) (w 0x26601c890f012e 0x29438f82851059 0xa1604b880d1222 0x25c142809910b9))) (q (q (w 0x302c3eb803901b6 0x1fcc43e87ec8133 0x1faa142c4bf171a 0x1fcc058844b82b6) (w 0x131e04c82850ffe 0x1c5600a801316b5 0x2641428ba5098d 0x5dc2d485308133)) (q (w 0x302a263c56f050b 0xb1434940998132 0x8fc1418613054a 0x242c0bd862d0e3e) (w 0xb740c3423f896a 0x12fc424884116ca 0x163c47d418787ae 0x8c1da42c582be))))))) (q (q (q (q (q (q (w 0x18cc3d2898f07e2 0x8e1eb84bb096e 0xfc449a82dd0f65 0x9a43198a030f4a) (w 0x5ec316871f160e 0xf5c01188fb1206 0x61a011c09702be 0x8c11f82c50296)) (q (w 0x146a011c097096a 0x2d5a0c3c14b097e 0x8c0c389f10162 0x8e06d80990072) (w 0x15bc0bb85a90a65 0x103c0a589d681b7 0x8c04c8187849e 0x12d447840239816))) (q (q (w 0x20b2011c0230133 0x275c60580a5028e 0x56c416423f881e 0x2414605880d014a) (w 0x8fe011880d047e 0xc1a162c17b16f9 0x8e411e8723043e 0xe5a1dac629050e)) (q (w 0xa46143869f0522 0x5cc502853b0351 0xa442dc868f040e 0xed45b4838501fa) (w 0x1934314828712ea 0x52c4d843b58d3e 0xc1c15282c88a37 0xa1c1da89e302ce)))) (q (q (q (w 0x8c0c343b58d3e 0x8743c54023847e 0x14ee4c38832847f 0x1b422c7c55d1641) (w 0x2ac44c47238b62 0x2c43f947b1900e 0x14fa3d9ca710fd6 0x164c29247d78af6)) (q (w 0x18b40bd858e90bb 0x243e152885290fb 0x156443584bf0a75 0x123c40a8b950a77) (w 0x9724d8c5590046 0x193434982b702d2 0x22444d8889d0d3a 0x12d42ac886b0a76))) (q (q (w 0x1ffa15bc02308e2 0x120415b853b849a 0x123c41081550046 0x7024d8c0230902) (w 0x1fb2100c2010412 0x12d4126880b104a 0xadc29d82b7097e 0x120c28d48259362)) (q (w 0x209641284bf0046 0x26c441280991205 0x112c12682b68133 0x23c4405444b8132) (w 0x12d4225848f049a 0x26215bc2b70046 0x220a04cc2b702be 0x5ec54442b791e2))))) (q (q (q (q (w 0xacc44f444b8c5a 0x56c4824825910a 0x8c247882d0902 0x292c3b049b18132) (w 0x275c24189d5105a 0x18a410e8287153a 0x24141af868a93cf 0x11c444f884d13ce)) (q (w 0x8c207824d124e 0x26440689b1110a 0x2bba011c099030e 0x183413b409981d2) (w 0xb241038852830f 0xa2c429435f8556 0x214e155869f06be 0x13a2004c0b30011))) (q (q (w 0x26c659e8a43074e 0xfa4f3c57b0691 0x5a520c18f0102 0x290e00780150026) (w 0x1dea525c37d068d 0x2fe3f580bf01a2 0x17d2068c1690071 0x272533c3cb0af6)) (q (w 0x11ec1eb830d061e 0x29c61f588fa813b 0x1c2a046c21b0119 0x2b4601c8a9d8556) (w 0x227a56cc2a10381 0x2d3c1204b07849a 0x203444f8aef01d2 0x2b44011880d049a)))) (q (q (q (w 0x2c86241882c962b 0x20b2412cad11049 0xf5c5aac1550636 0x2b440118825120a) (w 0x8e58a815f162a 0xdcc412c6171331 0xcb25abc569162b 0x28e44054b59897a)) (q (w 0x2b9c1c583509473 0x2a427d8b4d11a6 0x28e21c5c2cf097a 0x2bbc04b838b16b2) (w 0x28fc3d68773097a 0x8c31987a31266 0x3a45ba438b87ae 0x2bbc2ac87f3102a))) (q (q (w 0xe2c1fa8483097a 0x18cc3d2898f07ae 0x15a44cc438b8046 0x5cc10e80f691a7) (w 0x185c1214a398472 0x22440a88832969b 0x133c1c5855916b3 0x2dec4814b5b8046)) (q (w 0xa9c0c68aba96bb 0x3da51cca391592 0x256455dc21d109a 0x2ace5598af092b3) (w 0x2dec4154ac98046 0x2b2404b8a3896cb 0x1caa51cc03916b6 0x95c33182590a2e)))))) (q (q (q (q (q (w 0x2a9212cc643128a 0xdc14f80ed061e 0xb3437e872103ce 0x104c4a286810726) (w 0x1bf412c83d71266 0x104c34082cd0726 0x24d4499894507ee 0x1e8c2458479131e)) (q (w 0x18cc6058aef0f4a 0x8c1eb864315e2 0xe41c5895884b3 0x145e5ad8a3904b2) (w 0x18a41438ae91399 0x26455d880a8cc7 0x28e412c80390a2e 0x8040d8409996b6))) (q (q (w 0x1cae0ad87b28a2f 0x1fcc0a887131065 0x8c1c580991122 0xe2e249879a8133) (w 0xe4267858d1065 0x2d92249c5590046 0x554600832d0906 0xcb45598b5c865b)) (q (w 0x64c504432d82be 0x300c536881b104e 0x1eb43e980170ee6 0x57460086330906) (w 0xa9c56c471382aa 0x240c42689d312b3 0x3f412c87130f1e 0xcb404b80bb0196)))) (q (q (q (w 0x26401c802302be 0x1440d440bb8926 0x310c40a40cb831e 0x124c05d89f102aa) (w 0xb9452640998132 0xb6c46987428177 0x63e1f5880081fb 0xe2a12cc5c30d05)) (q (w 0xb3c1eb864308f2 0xfac5698a0c865b 0x124e1858b568717 0xdcc1a082230a2d) (w 0x145e2bd819516ae 0x1816302821706e5 0x8c26784bd12e5 0xc3c10d832c8e27))) (q (q (w 0x1dea10dc2e3059a 0x170c2f2432d849a 0x54412687ec8bcb 0x2640118713099e) (w 0x26438984bd0a76 0x5443ff47138046 0x2cc363876291a7 0x28e61fb83f1013e)) (q (w 0x11e43b1821b0621 0xe4c51c8643100a 0x104c01b89451342 0xf5c288898f1266) (w 0x27c05989ce8437 0x2bb41fa871904ae 0x268401b81e70436 0x24d449989450826))))) (q (q (q (q (w 0x2bbc3d287a3131e 0x190c57886330a22 0x1c4c04c802307ae 0xc462b18b148437) (w 0x192c38cc1551041 0x2c405980370d9a 0x1dcc1fb8413013e 0x1eb44c78933128a)) (q (w 0x18cc57787a50f46 0x1c4c04c802307ae 0x20160af80f3007a 0x1e944c7872b07ed) (w 0x26411483d70c66 0x8a43954821900a 0xdc366864a8e57 0xfdc209809f0166))) (q (q (w 0x263c49989450ee6 0x2bbc3d287a30f5a 0x8c1eb86330a22 0x14ea059c7130132) (w 0x26440280b31042 0x6543248bda8167 0xbbe27782cd05de 0x15bc2d286251655)) (q (w 0x3b45a24511958a 0xbbc23d809d04ea 0xb3417282e314ca 0x104c01b84ef06de) (w 0x3a43f5409d87ae 0x2bbc277815b1086 0xe4c588868685df 0x274177847b154a)))) (q (q (q (w 0x24cc4a28413006e 0x2bbc3d287a3131e 0x1c4c01183d70c66 0x2cc1b782cd0436) (w 0x6240d5409d82be 0x16ec5ab421b94ba 0x146a29dca5d05df 0x11cc241830f01da)) (q (w 0x2cc16682e314e2 0x24cc209830b013a 0x2bbc1eb86330f46 0x55440d40ed8e26) (w 0x16ee1858b57061f 0x2944325cb571199 0x104c18580ed0b76 0x1e943d1898f1266))) (q (q (w 0x1c4c04c83d70c66 0x9d40c740ed813a 0x29941858a7108e6 0xb9417183d70826) (w 0xb220c7c36f059a 0x2a92172c2110d6a 0xb3432584731476 0xc2c3d6877306de)) (q (w 0x24ac1eb8413006e 0x18cc3d18933031e 0x1c4c059809d01da 0x4cc230409d8046) (w 0x31405d8a1b0bfa 0x27c1f882df14ca 0x104c01b8003128a 0x27e1eb83f51266))))))))) (q (q (q (q (q (q (q (q (w 0x2404f81571035 0x24cc1748413006e 0x8c3198aef0f46 0x25c126803d0e26) (w 0xf5c50183f50162 0x1c62059c099013a 0x2646058c010162 0x2ce04e87130166)) (q (w 0x1cac3ff875b09e5 0xc0048731013e 0x24cc3b98413006e 0x1e943d187ad131e) (w 0x8c3198aef1816 0x274126803d0e26 0xe405983d70132 0x161c30287a48007))) (q (q (w 0x21ec319858507ae 0x9c433340038006 0x151a004cb29091e 0x1512003c567000e) (w 0x11244c4402395a6 0x2664eb8904806f 0x2d5c1b9878314c5 0x1c5c44c409d832a)) (q (w 0x87454f80f6813f 0x31635883868167 0xfda076c79f0db5 0xa6459b40bb8176) (w 0x87407641338486 0x55e0ca8a7881db 0x63e495897714d9 0x145c166ca870361)))) (q (q (q (w 0x2b4c1d181c10412 0x14e44cc863d03ea 0x88c30b82490ace 0x103c33f8209848e) (w 0xc159889b0dca 0x14e4344863885d3 0x1b94174889f0ace 0xacc44d82470492)) (q (w 0x822174c1950006 0x5dc554436f832a 0x16162e685448a2f 0x43e0e08a6b021d) (w 0x1f122c3c051117d 0x1fd446b45bb89c2 0x71c18684108c0b 0x192e52f88d68823))) (q (q (w 0x14c2333c6b31589 0x702359c5a50ade 0x2aa40e047138b66 0x7ac13f82b51606) (w 0x14320f5c1af0366 0xd4c1ab837d029a 0x7aa0a6c7dd0ce6 0x78c2f241eb82f6)) (q (w 0x14c40178984856b 0x166455645e58a6a 0x1c00581888e33 0x18240d781b103a6) (w 0x1cc656d83f08e57 0x116e41982b108b5 0xdc23adc4bf1845 0x139c2dd43718bf2))))) (q (q (q (q (w 0xe1423184ac89cf 0x16ee1718730895b 0x116a398c44f1311 0x1c5222dc4b5097e) (w 0xb32250c4970942 0x88c29c83a30402 0x1e0e0ca83730622 0xdba3cfc987108d)) (q (w 0xbec299436f82d2 0x1a402c57502fa 0x103c1b74007832a 0x14e2351c6a31043) (w 0x6541b982490d12 0x1eda4bbc5670d13 0x2b3c16b47358e6a 0x654291838a930b))) (q (q (w 0x273e0af89008a47 0x6542324a1b8006 0x286c352836e9473 0x170448c4a1b881e) (w 0x2cdc340898b053a 0x11e449a87cd0f26 0x25ac3ab8a490916 0x190c05584cf1256)) (q (w 0x28ee1388acc88f3 0x20a223cc0e908f1 0x249451d8a4d82b6 0xc1eb88090d56) (w 0x210a351c6a305d2 0x23fc23cca3b08f2 0x1ffc35286bb120a 0x286c3518901115a)))) (q (q (q (w 0x1a8e174800307ae 0xc35189571245 0x5541a188288d47 0x261c4918925097a) (w 0xc17486a31012 0x210e0aa88288687 0x211c25f89578636 0xf5c40483431437)) (q (w 0xd0e00186a305d2 0x1db449284bd17a9 0x120405583f5131e 0x1e7a51dc3d71246) (w 0xfd44c7876d1692 0x248c24083d70156 0xba435183431476 0x1a8e41083438006))) (q (q (w 0xd0e35189770685 0x190c4d385e11529 0x1db4279848107ae 0xfd43a4898f128a) (w 0x2d82351c48107ae 0x1efc49088450dba 0x2ac24083f513de 0x12f4351479f87ae)) (q (w 0x20861de84fc8d47 0x212c410814f0fd1 0x1db45a4879f0d46 0xf5c24083f5131e) (w 0xafc21f479f8156 0xe8c543484b860e 0xc0af88089477 0x29441dc897e94c7)))))) (q (q (q (q (q (w 0x5540ae88290fca 0x52c42384bf12ff 0xf5c53189010902 0x2022531c0031012) (w 0x309c4214a65939e 0x29c6404814b108e 0xaac16481d7121d 0x299453889250422)) (q (w 0x235c032857b0366 0xc404821114c6 0x1a8c058884294c7 0x286a351c809124a) (w 0x1a8c40483d7130e 0x298c5328923123a 0xc491834305d2 0x123c02582888d47))) (q (q (w 0x56c0b088290fca 0xf5c0a8884701d2 0x17ca4c3c0ab0006 0x269c33084f30b7e) (w 0xcca2f9c643097a 0x117407d885511c6 0xee45c4807100da 0x9c409181210096)) (q (w 0x51c0a788290fca 0x1ce43a986f10dde 0xfd44c7876d0e9e 0x240424083d70156) (w 0x1b600182e9130e 0x19f4144832b09e9 0x1b442380e9097e 0x1d244c789330eda)))) (q (q (q (w 0x261c480848107ea 0xba4055800307ae 0x190c0048a4c80db 0xcae2c883d7124a) (w 0x25ac32084b51631 0x56c414848f0012 0xcac0a8884701d2 0x2ac1eb853f0b22)) (q (w 0x17da004c57b0422 0x76c273832b878e 0xa5c041890f0282 0x4844ea81050592) (w 0x51c0a7882904e2 0x1d4c37882290562 0x1efc2f989250b9e 0x25144c7876d13de))) (q (q (w 0xf5c05583f50e92 0x248c00489010902 0x2e5a041c57b0422 0xa2427a830b0082) (w 0x211c07484bf0cfa 0x263c499876d0106 0x115424083f50e92 0x235c2bd80091202)) (q (w 0xf5c20783ed00da 0x3cc00189230686 0x2617486a30156 0x42c1a884cd12d5) (w 0x48c09086cd00e2 0x1bc40468043008e 0x123c13887530512 0x58441487e51652))))) (q (q (q (q (w 0x54442380e902b6 0xc49188bd07ae 0x1b617486a30156 0x211c041c14f0fc9) (w 0x263c3b68b491042 0x1b4480848107ea 0x1a8c0558009123a 0xc49182e907ae)) (q (w 0x1b62b986c88013 0x1caa082c5670c7d 0x18240ca800715f6 0xdc003c567070e) (w 0xd0c114840f00da 0x1a144c2e90012 0xf1e192800780da 0xba422ac229081e))) (q (q (w 0x1a22ec0090686 0x1a266c229081e 0xba2273c8010e62 0x241a185cf899a) (w 0x202c39885ce8d47 0x1fe22e7c3430012 0x25844c488cd02be 0x8a4001840f078e)) (q (w 0x1cae0b68918878f 0x241a183c705d1 0x294413886d6878f 0x1c5c2f6830f0902) (w 0x94c2df8a3111b6 0xf5c39883870c12 0x2032187c5670a2a 0x94c2df8a3104ee)))) (q (q (q (w 0xc3c1c386090c1a 0xba41e3845d0ace 0x6c2187c0090686 0xd060ca89990682) (w 0x84431f83870c12 0xd0c26683c78af2 0x11e222ec2e90012 0x11e647f88ad07ae)) (q (w 0x183423c82771209 0x1a8c2be80370c72 0xc3c004834308ba 0x8441a0445d85d2) (w 0x18e422986090683 0x103c1f685790c7e 0x13bc07980090686 0x41223cc30f08ba))) (q (q (w 0x103c1f685ed88a6 0x13bc07980090686 0x1e7a351c30f08ba 0x61c31c46d78cfe) (w 0x1a8c2be879f030f 0xba4187845d08f2 0x139a187c0090686 0xba4114840f00da)) (q (w 0x117618780090686 0x1b447d8037119d 0x241a182e908aa 0x8442f94455861e) (w 0x1db43a489450dae 0xfd44f787bf131e 0x11e61eb80ab0902 0x183430f82771221))))))) (q (q (q (q (q (q (w 0x414229857d0c72 0x3cc22a84ef08f2 0x103c1f6830f08ba 0xc3e004834305d2) (w 0x173a229c7310999 0xc942f64455861e 0x63a22ec40f07da 0x56442487e701d2)) (q (w 0x247c18d882b028e 0xf5c31c86090682 0x23644c4857d097a 0x3cc144890308ba) (w 0x241a182e908aa 0x15f40c34341861e 0xa2422e88d9124e 0xba4187834108a6))) (q (q (w 0x2402004c0090686 0xa2600180090d6e 0xa241eb858d1435 0xc404800305d2) (w 0x274c15f899a861f 0x24cc24984128683 0x1adc25e89008687 0x24229c65912de)) (q (w 0x10407d44558006 0x11e642581b088bb 0x235c22e81950ad2 0x1d5c4c783f705c6) (w 0x24ac3af86ef07ae 0xc3c17480ab08aa 0x51c423445d8006 0x1174266c0e90927)))) (q (q (q (w 0xc3c144831b1052 0xc1eb82e908aa 0xedc1d7872888bb 0xfdc07d84fb003a) (w 0x24cc377898f0ed6 0x11fc239875f0eae 0x1ad44b5891d1256 0x761eb80ab117a)) (q (w 0xc6c414845d099a 0xf5c18784550512 0xa26001800905d2 0x2992187c5630f05) (w 0x2dc449243af8006 0x211c0048455897a 0xc25a8289097e 0x654504445d875e))) (q (q (w 0x13d403283bd123a 0x263c4bf876d11ae 0x57452884830fca 0xc1eb81551052) (w 0x2024174845d075e 0x12d422a43af8006 0x133c478892488ab 0xb0c3eb445d896a)) (q (w 0x16442cb8679123a 0x5b411a86010a3e 0xa6c14e811d0e02 0xd4403c813b026e) (w 0x12c36686cb11ae 0x24c407d8043008e 0x1bbc37986d9011a 0x123423d875f0eae))))) (q (q (q (q (w 0x22f41eb896b1256 0x56c41482e90156 0x3a414481610fca 0x544423845d075e) (w 0x2c9a03cc0030012 0xaac1af86910bae 0x1e4492811d8c9a 0x1e600480030512)) (q (w 0x10c023804b046d 0x2344c780fb07ee 0x12343af87570dde 0x2ac1eb896b1256) (w 0xba403c804381d2 0x56c41483af117a 0x211c22e81610fca 0x1e14001800902a2))) (q (q (w 0x54442380e908ba 0xba41d780ab0012 0x11e00189010006 0x1e625f8455108d) (w 0x17d4046c5cd164d 0x235c108857b0592 0xea41de83b9123a 0x120c4c7876d09ea)) (q (w 0x51c3f2882914a2 0x1e41eb82a9029e 0x8de4ac82c8826f 0x19e41fbc2110b5a) (w 0x25ac0c78471123a 0x1e414681590fca 0x63c6088828831f 0x1e409b884701d2)))) (q (q (q (w 0xebc02380798156 0x2417480030512 0x71c09f80ba8013 0x13ec3b6876b131e) (w 0x11e1eb8a27076e 0x2ee2f1874b09f5 0x259a09bc1670549 0xe9c59e413f851a)) (q (w 0x1e620c7c64d0d22 0x246a144c2870a0e 0xe1c01c43af8c26 0x70222ac61d0d62) (w 0x16b415244738bb2 0x85c58d8aaa88f7 0xb242d682a2891b 0xa2c1bf44cd8cea))) (q (q (w 0x14c401883e70606 0x18942d285570a5e 0x120c41440318a26 0x17041b843e782aa) (w 0x262c34386850b86 0xc004888086e3 0x61429a44e788aa 0x12f44ab41858a5e)) (q (w 0x141e1eb84551012 0x11e6032819508f1 0x273a0c2c6250309 0x141e22a88090a0e) (w 0x17240da847b0bdd 0xef44be447b963e 0x120c3f284bf131e 0x20a40ae884714a2)))))) (q (q (q (q (q (w 0x20241eb81550296 0x11542a6847b123a 0x141c4b78925139e 0x115440484e70cb2) (w 0x24342a8891c8a0f 0x226c15988808b2f 0xc0a283c4550a0e 0x17b60c185cf86fe)) (q (w 0x144c38f817b0bc9 0x17ce5dc89fe8bcb 0xb22300c211032a 0xe2c4ac86a383fe) (w 0x90a366c67f0d97 0x1c7e4ac86d7844a 0x9ec1838a9113fe 0x200428985170d9a))) (q (q (w 0x153430088070a9e 0x139c28387f90fe2 0x118c39189ac8c03 0x63c2eb8765164e) (w 0x59c1528b3d14c2 0x201c2a788010c4a 0x1964300880d08f6 0x59e28384e70a9a)) (q (w 0xbcc42883c10bed 0x14c4297864f167e 0x6c403287828783 0x8442078601832a) (w 0xc1c15e843e8d9b 0x654391c1b1087f 0x1c9a3a5c54d0e53 0x1d0c1c58a0d044a)))) (q (q (q (w 0x194028805b116e 0xe4366867f0e96 0x139c2a6850702ce 0x1d4e18381b08e9f) (w 0x2be432f860f0781 0x22121e0c5a50c4a 0x6123afc54d08f6 0x4c00a800f05aa)) (q (w 0x4dc59e818f08c6 0x22144b389ad070a 0x1d7c61b86250a26 0x251c59341858a9a) (w 0x1d7c61b8885026e 0xd0c3a44185830a 0x209c4228a51097e 0x12fc18d434387ae))) (q (q (w 0xd0c2a788411046 0x23ea1a1c8b707ae 0x57c1a188ff0a9e 0x2d521a1c14b02aa) (w 0x1d961eb840f13ae 0x259c59e84631361 0x1d943cfc625026e 0x1d960a5840f09de)) (q (w 0x1e7e0a5815f0f3d 0x103c1a18765049e 0x1512127c54d0d9a 0x144c46d83438bae) (w 0x6ac0d8818900ca 0x2c9c1838a9114ba 0x614127828b04f6 0x59c3a782290a9a))))) (q (q (q (q (w 0xe2a0b3c50709ce 0x145c365424f83fe 0x2a440d546cb8a26 0x278c0bd8517060e) (w 0x52c22f47658a26 0x25d459e818f02be 0x1d7c61b8885026e 0x1e7c4554137830a)) (q (w 0x12b44d6445f913e 0x1d944578975076a 0x117c314815f02aa 0x153420783ed0d9a) (w 0x222c03281b0876b 0x9ec14383071522 0x23f409b83b50516 0x196420781670e9e))) (q (q (w 0x4de28384e70a9a 0x14c429782870bd9 0x189428985a50062 0xc62a6887f10f2) (w 0x16940be85cf0a5d 0x59e31285130d66 0x8440b386011001 0xed62a6840f07da)) (q (w 0x15341da86cb116d 0x59c45943b58cfe 0x248222fc54d08f6 0x117c45b88070f3e) (w 0xc420783ed076a 0xfb419285550aa6 0x117e4ac8704876b 0x4dc1da84ad8516)))) (q (q (q (w 0x163a09bc50709ce 0x2721dac2fb02fa 0x1fe409b86b50d3e 0x11e445b458f8072) (w 0x145c22f44798a9a 0x153423c85cf8a26 0x27444544798d6a 0x141c23c858e8bdb)) (q (w 0x11e62738039026e 0x155445b85cf10fd 0x4dc35a8479064a 0x4de273854d0a0e) (w 0x200c43d80650e95 0x234422a89150006 0x12b40b34479826e 0x21ec48989070d6a))) (q (q (w 0x11e419285550aa6 0x4dc48a80030a9a 0x1ba09bc45507da 0x2292037c12300e2) (w 0x8c2a3407183de 0x19e41fb809c8047 0x25b407484cf0f0a 0x2ac22a867f00f2)) (q (w 0xd7c4924479826e 0x115446b888108f2 0x139e55d888088f3 0x11e622a84791136) (w 0x2c9c14582a5128d 0x297438f88108a0f 0x15a454883070ea6 0x11e4145827b1102)))))))) (q (q (q (q (q (q (q (w 0x220223cc45511ae 0x115435a869f013a 0x11e622a88d708f2 0xf022c7c6251219) (w 0x21344ac43c18ada 0x844359c2c90adb 0x308c1fb81648d97 0x2ac3d8886b01ea)) (q (w 0x2642366c0f307ae 0x21ac44c83f702ca 0x5961eb86cd049a 0x5400780130e85) (w 0x8441fb853e8d9b 0x21ac44588991122 0xc2a68165049a 0x1b2e365803882cb))) (q (q (w 0x5943658abb10fd 0xe412685ec82cb 0x3da2f6c5dd0cfe 0x21e4289821d116a) (w 0x1c7e55d86cb8a9a 0x594001854f0bda 0x93423d889e82cb 0x236a23dc0030a9a)) (q (w 0x11ea2f6c9110782 0xc3af82110d66 0x1ace1af892088f7 0x2c1a23dc47b10fe) (w 0x616001818506be 0xd7c2a68765115d 0x153c2ee81850d96 0x5960b2800308f6)))) (q (q (q (w 0x17dc1548509107d 0x8441fb82c90cf2 0x133c001854d0072 0x21120c2c165097a) (w 0x133c0c288ff02a2 0x21020c2c165097a 0x2d6223dc8fb02a2 0x59425e84cf049a)) (q (w 0x1b2c225847a8a13 0xc0c2854f0a12 0x6160b284bd099e 0x12d432c82b71109) (w 0x4dc23c818502ca 0x236c29f8098856f 0xe5c1af83f70552 0x103c2a786b30422))) (q (q (w 0x6140b280030a9a 0x26615b813708f2 0xd7c457824f0591 0x17b44904165872e) (w 0xe2c488424f86be 0x17740b2835f054e 0x6140018099049e 0x26615b813708f2)) (q (w 0x27b20b2c18d0435 0x2620c2c03912b2 0x1b5c16b4099895a 0xfac0ca82a7063a) (w 0x22ac31283b50716 0xe4001824d1116 0x1a7c35a8479026e 0x2aec61b421b8132))))) (q (q (q (q (w 0x1ad423c80030a2a 0x86c38f821b0132 0x247204cc4790006 0xc9420785510f06) (w 0x86e48a80090a9a 0x20a43f2845d0085 0x24040ad816112da 0x226c440821b00f2)) (q (w 0x26409b8455117a 0x1e604685ee8087 0x22644aa821102ce 0x9342a68659118e) (w 0x1554046c5530062 0x4dc1f680430006 0x11a021c099064a 0x154400e80eb01ca))) (q (q (w 0x240405588810012 0x245444d8453123a 0x1ad404c813708aa 0xb32004c0430d6e) (w 0x28340ca80710bb2 0x21fc28989990716 0xc2aa88b70a9a 0x103c02186b50012)) (q (w 0x2633f8099064a 0x2200ec65f167d 0xc2021c45509ce 0x155419283ed1576) (w 0x21fa023c0030aa6 0x11c35a88b70bca 0x10c00185550a9a 0xfb40048629050e)))) (q (q (q (w 0x2202004c099064a 0x19644b78925023a 0x11e00484550087 0xc2aa8b810119) (w 0xc9432c8009008e 0x23609b83ed0132 0x179448882911215 0xc40468629050e)) (q (w 0x15542a9854d1702 0xc9400480470006 0x2632c83ed0132 0xc60e08a910685) (w 0x19e4023c5ad0381 0x19dc30786511732 0x2662ab83a4811b 0x1c4a072c2a30e09))) (q (q (w 0x12ac33940eb8ca2 0xdf43ee411d8b62 0x19dc0758678826f 0x4dc33940eb8502) (w 0xae0158076826f 0x2ada03bc0c90171 0x46c28d40b98852 0x86e2a888c082cf)) (q (w 0x472127c42f1519 0xf743dc411d8c4a 0xa4616788188503 0x61a087c27d021d) (w 0x130c53641878d4a 0x3ae31280ea84fb 0x2a9215bc62f1189 0x160438c42cd859e)))))) (q (q (q (q (q (w 0xe9635a83f68687 0x1042144c6b70511 0x1a7c1af43ad875a 0xed62a888b086bf) (w 0x1d6a1fbc6af1479 0x2bc12e441181d2 0x128c3cc40af967a 0x1be40b742938526)) (q (w 0x19e4328804682df 0x184c12540478cee 0x15241cf85da88f3 0x65c01f8a410696) (w 0x7d44e9434b863a 0xfac1c585d90646 0x2c4445439f941a 0x154c43c447b9036))) (q (q (w 0x185c12244a390e2 0x139e18e82d68957 0x80610081bd0061 0x16fc12582990d0d) (w 0xc2c2a385490c2e 0x12f44998945147e 0xbbe177830e8a13 0x70228dca730bed)) (q (w 0x9fe314827f16a6 0x160630786090ced 0xc207ec2d701f9 0xa9412186170446) (w 0x7d41c545d9832a 0x201c03288d48bcb 0x18a632787dc8bdb 0x197e06083e513b5)))) (q (q (q (w 0x284a357c2ab031d 0x1ace25a84bd097e 0x259a365c4a90f51 0x17342fa45078a0e) (w 0x15840468b270586 0x23635b849d0796 0x1b421d7c4bd075d 0x17363578499094a)) (q (w 0x17d6289855b142d 0x2ae42ef80d9080d 0x1b5e313864f07c6 0x8260ca89770411) (w 0x6ac52e81d90311 0x25142df88a88df3 0xc2c3b585491266 0x1c4e25e8aa309f6))) (q (q (w 0xdd2104c209070d 0x177c2734375832a 0x185c30c82251332 0x8441d285f68e33) (w 0x1f943fa88e0874b 0x24741db83bd11ae 0x249438983a9074a 0x26f4062819506be)) (q (w 0x144c1ba435f8012 0x1d4c0b28063009e 0x9ec59382c302c6 0x6541af828d0516) (w 0x26f4062858d1202 0x181213dc40f0012 0x1c4c0d883b7077a 0x1ad44b7884b123a))))) (q (q (q (q (w 0x24040ca865904f6 0x9ee00489bd018a 0x14942ca828104e9 0x1f9410781a902d6) (w 0x1040258049064e 0x1bbc498893301f6 0x1ddc3b6876b061a 0x24341db84fb1546)) (q (w 0x15a42ae891d11ae 0x3a413d854d0ac6 0x24042c68847097e 0x31445e8915032a) (w 0xc3a161c009137a 0x1c9c5694327811a 0x160430985451332 0x27b21afc1950cee))) (q (q (w 0xd7c292cb270576 0x165624e8507064e 0xb9c13a46058d6e 0xa0420a8b050436) (w 0x1bb449889330e72 0x3ec1d686e90dce 0x247446b890d0096 0x15342b185690aba)) (q (w 0x3a422e89250c0a 0x58442385070fca 0x239c1618151093a 0x103c0628915117a) (w 0xb0e01c8009137a 0xeb6289817d1429 0x1a0414c85bf08c9 0x12f428485fb125e)))) (q (q (q (w 0xb5c4cc445d928a 0x1794506446585b6 0xf7410d87408a13 0x20ca10dc415114e) (w 0x9443ec45e59666 0x9460a881611066 0x94444886b31301 0x1bbc12688991116)) (q (w 0x158c2b486330f5e 0x26fc2ca42518a9a 0x103c35b824d111a 0x84429d45958012) (w 0x18cc0ca88ab118e 0x227c22e87a30b9e 0x1654429824d1122 0xb0c01c819504a2))) (q (q (w 0x1a7426e80ae84a3 0x1541a540af8c9a 0xaec12142c38ad2 0x152a1a5c35f0e32) (w 0xc2c2df8299169a 0x105420c88a9125e 0xd2a1afc933128a 0x1adc24e808d087a)) (q (w 0x2362b48627032a 0x24bc2df8adf0825 0x24cc4a2834b8d0e 0x201c2aa86330f46) (w 0xc1c4ff87f9061e 0xa8430b8225099e 0x92412387ed0532 0x103c429880d1666))))))) (q (q (q (w 0x105601c8251032a 0x189c20a82091011 0x103c01c82510ff6 0x158c44c42518012) (w 0x1376060879c882b 0x2c2229dc0c1117d 0xcdc2054595887a 0x183c30883379332)) (q (w 0x2e2c23c46058ad2 0x26a223cc641128a 0xfac506830b0b7e 0x4c00a82d48dd3) (w 0x117217ec30105fa 0x1c4e2b186ed832a 0xb3e16782d10825 0x56c22b86051101))) (q (q (w 0x12a433b861113b6 0x26f44738829051a 0x25c004840f049a 0x235a168c2510146) (w 0xd7c2b4876b14ae 0x65442380e904f6 0x247444089010b1a 0x1adc35a824d08a6)) (w 0x27b85a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,9445854479707673100457),(4,16979255381),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,9445872508951535780017),(17,9372026980913537990822),(21,108313439338637),(22,9335007363934308204690),(24,9408884436962718875817),(27,1153058408905646249),(28,168),(30,548888),(33,139104864944248),(34,12544240884268099248148),(35,77380587606848379209351342),(38,1148550411701731526),(51,563003285842878486),(54,140754200338601),(55,386578382959305066761281567924922548912145),(56,127558718202031),(59,707149264137011284),(60,77380587593334832353484976),(65,136350113136656),(67,1031445275377049801),(69,99517480599700),(70,9372085523859530916009),(71,102265185853589),(73,38388006882168002063015965),(76,1099010816069116068),(78,139654084501673),(79,1148554806257647668),(87,9408979022453115945119),(89,16376045716),(91,27112800355),(92,1139534415213011077),(93,34156213174255431157792848),(95,6678405983748827086872),(98,139104933019817),(99,689132662241525788),(101,6494042136800291659911),(104,245),(107,959376134184804486),(109,1085493417432424617),(110,954862087519273109),(112,1008923426667438233),(114,1409183),(117,9445872502353861918877),(118,12685058217),(120,1044959372793684103),(123,1458348),(124,1121517267924459668),(126,761188610368110664),(130,140754200232105),(134,117108659953811),(135,9408654724793481027741),(136,986386185466314899),(137,990910679573102740),(138,9408857399971791863974),(139,1139548704904274066),(140,981886983885512850),(142,9445872513899338244253),(143,8449599694789079015572),(146,633901773527669425848832401556),(153,115458983561754692306001951),(154,1121530462063894697),(155,633901773896676373164203933905),(158,136904567349449),(159,1148557009576755357),(166,2854841154338618008881611258860206433200947353),(171,16443228329),(178,70126110063690805383889065),(179,10537345054),(180,2007209),(183,19949194683203772953444356),(184,1315106069726666756),(188,1080973868241920017),(194,1433772),(195,140204444549289),(199,1153061709319626942),(204,140203907596478),(211,1139534415213011140),(218,140204713058494),(219,1769972931565568044),(221,36271685703549354183770164),(222,633898146676441616215547707565),(224,12483674284),(226,114861087508177387602190381),(227,15237582624165011775561),(228,1711436584051941421),(232,13134550210374361653293),(234,77380661434358717948068013),(238,131957302001805),(241,1720444884831576111),(244,124825649438156246720233486),(245,9335097462316812542088),(246,125906229469332),(248,140199679279263),(252,4686022487209388245054),(254,16711852233),(256,42540468476325277691007478992463151273),(257,1116994974048518160),(260,136905573974185),(261,1720444883154198590),(269,3969998170393894388983600433318137190303318020),(275,9408938480159858057363),(277,981901280825409620),(280,122060287959172),(283,140750106263724),(284,103366241058964),(287,12752167081),(288,1556661),(295,968391028141875336),(296,1139509671972495380),(297,1121527164670066785),(298,4612172460519632535612),(299,1720444882952626235),(300,14093884496544566591535),(302,77380587633871626241040558),(305,1099002567986733211),(307,1144046262788145329),(314,465523892125557326400555437718122614956036),(315,17114218665),(316,12685000861),(317,626472619920731009611414806553),(318,12987079847173117173777),(319,9445872497403442348204),(320,1540281106178498585),(322,73753367372096930460311721),(324,9335079445721695821992),(327,136904567431369),(328,2878016373705731522564),(329,77380587534781986460991645),(330,9260837535487493898302),(331,1135011022027219100),(337,12819202207),(338,17114325164),(343,17181909221),(345,1482921),(346,945897415875457571913424764975),(347,66498779337646440900370566),(353,76775644955572364951937159),(354,139103590326441),(357,80273342496835),(358,32039854985043498058178566),(359,188022797295683),(361,1031441426146336915),(362,108311694327940),(363,109411205955716),(364,116008275722372),(365,124804368744580),(370,1139543209628106921),(372,761165517469425716),(374,7708117872316008457067274237943812),(375,132505513828484),(378,70125667467949770584162437),(380,990909029500002437),(382,1031444175731146949),(385,954875284611965060),(386,1026932878649892996),(387,12483698857),(388,136905372541081),(391,132505514082473),(392,16174858409),(393,1468220762757849094),(397,3579091735399373381661),(401,963883583378350214),(403,76473561187224485178810537),(405,77380144848956864352297136),(406,5608467797629438206005),(411,40546159950083377995021470132648353940),(412,4686036004055785652309),(416,1157552658925691015),(417,309519165997544756919495245870),(421,945889561510283569497526427710),(423,16980582641),(424,15053020595190753755202),(426,112709740839044),(428,140203907457225),(429,113809252466820),(431,15237758272247530446870),(432,120406322233476),(433,107598235323379625314820132),(434,118210990121107),(437,113945870734198511432958029),(439,139654688587945),(440,34897321296802865514502310159146617903784384561183),(441,1458345),(442,8560307181378185011334),(443,9335079445721897148584),(447,1153060606586691772),(451,140754200461481),(453,1144046262116794537),(454,113945944521174806136946767),(455,14094897809210108289103),(458,1148557009576927422),(459,1153054008510218409),(460,115461603283139935385428062),(461,76171182140357687318487176),(463,9372026979263465455785),(466,77380587593332631719608489),(470,1044961021926908037),(471,1720513054888435799),(472,106696891090933873868808286),(474,37783101282034714921213988),(480,9445872508951535886524),(483,1153058409979388073),(492,136905573982409),(499,9150274177280133275733),(501,15369552041),(505,54708505568571483967103049),(507,139104932864213),(510,959370086871089300),(514,4612231016111485501508),(518,9445881522748330311893),(520,3579082729299630088217),(522,1049437680566140980),(525,1711436584052219964),(530,4686036005155297280085),(543,11879653542),(549,125906699329705),(552,1139543212715376797),(554,2072825),(557,631424987086559104494945886260),(558,15238055531265628315735),(559,172),(560,124826092304153396034289690),(562,1044928032081494148),(563,1720444884026613847),(569,131405532577964),(572,1860124645954412638),(573,7379508363184359145493),(582,1720466325644230707),(585,136349978918942),(592,9335065932723052249140),(593,1026930677478531177),(597,1859774),(598,2072765),(599,1135030266232471708),(601,136905372664009),(611,9003096601389706879145),(613,115465033918169381509677135),(614,633901773896676373711275032735),(622,64381941429492603098791988),(626,1458351),(627,110514274451588),(642,9335178535359395651772),(643,140204713083100),(644,1144046262116933801),(645,9445872506202488479932),(648,77380587593330983257538729),(651,9335097462319832473769),(652,178),(653,871587167801756670391388741724),(656,115465033918161135172050969),(657,139654084731049),(658,16980091049),(660,37782510954696409709248534),(665,1062977070777794724),(668,130857454428326),(669,74961259836229473207877752),(670,1535796200598110268),(671,77380144848956865694474416),(672,4686017992406055067679),(684,181),(687,16712106225),(694,139101040189609),(696,1153058409174278345),(704,1153060608063275196),(705,210015244607582),(706,1085495068713148582),(707,74959636504734939191738488),(708,77380587593325485431103688),(709,122060220833945),(710,1384607),(711,1139547061609234532),(714,8449622216635707891860),(715,9150666049822886010953),(718,1878069770868924493),(720,8449622216635707965641),(721,307042983687519092713074475052),(732,1080994217999302828),(733,267426484283635825972804730953),(734,1135037413527748780),(739,1648379043718479918),(742,77380661434346075107557400),(743,139103792046249),(748,140203303207081),(749,1144046262788145326),(751,9003002018649834406021),(754,98967186997278),(756,15385052987366054699085),(758,8855198339041673674776),(761,7416383844085530820632),(762,125908377215140),(768,8892375596301110550681),(788,633901773675297423283573186764),(794,16711950537),(797,15385147560759206117436),(805,106394622611933831067607132),(811,1144052860663316666),(815,1139529467276009619),(817,1153060607593193620),(819,9335178533710396661980),(823,140754200461553),(828,1153060608667254972),(830,12618009843414641926169),(836,141304358830249),(837,1139548159779504309),(842,125908511432873),(843,9408965499558397796542),(848,1148554810553671849),(849,1153025970829385897),(854,1139547611097530584),(855,140754603188431),(857,9334863202562649808948),(860,1121528813467664553),(864,1751936540138848260),(865,99136086640974748669124625),(866,1751958533056086060),(867,1787965337157812228),(868,140754200363237),(869,1153060608667197597),(870,981897982156275784),(871,76774685463627768840069212),(872,981897982155882520),(873,3481969),(874,792726454291046533),(875,5132009245120630334746427953217688),(876,3547445),(877,12685058222),(878,14020097521897922011165),(879,14352044320389790793794),(881,17181958319),(882,2007206),(884,115465034377560735441731671),(885,2892057),(886,15238055532914895757399),(887,3547417),(888,3547421),(889,3547423),(891,1787957642321502212),(892,71637415128336662732808358),(893,14499618272979467206722),(894,14942340130748496445506),(895,1783483730447679532),(896,1819512527466643500),(897,8117540287063193264261),(898,1556652),(901,1556649),(902,11400650838089163833364),(903,9187541525778134745284),(904,9445818464106941358256),(905,15238096065311542091863),(906,981897982156111924),(907,17114800369),(908,604184864986343509706099024041),(909,1148545463697924297),(913,127554691580040),(914,3252551),(916,15570641032),(917,17614319690372888063741565640496234533),(918,3318085),(919,80273342496875),(920,1153058407294771353),(922,125732454658992389506015302),(923,3449161),(924,3481929),(925,3514697),(926,92368775725188),(927,1026900988382969956),(928,14610298737421724516418),(929,900800198816596040),(930,954843394345042004),(931,1134987379439861884),(934,136904768676053),(936,38388007008281438160666684),(938,1153060608667312285),(940,118761685950662),(942,12544348967910376710169),(944,1143994578694602878),(945,119688268305299409180672066),(947,12950091770787864870978),(948,1080944183911415920),(953,3514721),(954,122060287959253),(956,963850593599782998),(957,684627416702812184),(959,1032479775865302696979031826500),(960,8560081978854747472005),(963,1153061709118578910),(964,1044959371854160007),(965,12752142505),(967,1008886589873487968),(969,14020088513050473570349),(971,2105510),(972,77380587534779238151790760),(973,1860053722890649650),(974,810728206269186100),(976,657604719426961424),(979,1031423831812767891),(985,810733705034899477),(987,99136086627470547662479430),(993,4686022494356415168604),(994,1117012568181407864),(997,77380587633869974691815598),(1003,77380144848953015792959657),(1005,1585336894333091871),(1006,633901773896676373164203933900),(1015,881516070503235683983752314957),(1018,1117003217701371920),(1019,574473093641759578005508784260),(1026,1062975419631083653),(1032,9150490364358582894712),(1033,107598235323386772274618404),(1035,1144046262788145343),(1040,1585329197751697425),(1042,127556637843625),(1047,1148557009375183037),(1048,9445872513900345000093),(1050,972895730300952708),(1051,711649014467035166),(1057,136349710483484),(1062,139100369035433),(1063,140203907653830),(1067,1099010816069116100),(1068,139104932995241),(1069,995412079304810661),(1070,107599010140684363212816420),(1071,193528073035870),(1072,1153058410181042345),(1073,118211594494105),(1074,37783101282034714921214012),(1075,1026940575633997924),(1076,8265132206217455468596),(1078,1433769),(1079,102762421323924269040902169),(1086,125907236200617),(1092,38386973864499874327928852),(1099,8117540287059636330629),(1105,1044928033289609351),(1106,130857454837935),(1107,983027757818548728225922727940),(1109,8855464075059792781364),(1113,9371972920119112179817),(1115,1080989268317249641),(1116,1031442526463664276),(1117,8412670170691841892436),(1119,1116972980930379896),(1121,1022438075987951764),(1123,8412616116501197168692),(1129,87421375741976),(1135,116558500986964),(1144,17114833118),(1156,2150128559605231334346751075393563),(1159,17114169513),(1163,127558517047431),(1164,262470492037476332793191841836),(1172,1720444885033271358),(1174,114860497212369227316109380),(1175,1720444882952806462),(1176,3416421),(1177,3383639),(1178,3416445),(1179,1715924790651093072),(1180,37783433354953239219109968),(1181,4612235516962065334364),(1182,140204712829085),(1183,13577312604388730724423),(1184,12544348973408069525524),(1185,140754200232117),(1186,3383679),(1188,8449581680390569533588),(1189,123709488226505),(1190,42540427918933105754469548990692835390),(1191,314474553079800153584981114928),(1192,309521886228302930912586989648),(1193,8560104498502420471974),(1196,1564844),(1197,1121515614495211592),(1198,977347095474798616),(1199,977365239832772680),(1201,98966314582046),(1202,3137913),(1203,1148557009576755388),(1204,1153061708312854694),(1205,3468402264857574031380),(1208,99136086640974748803276808),(1209,10268442654),(1211,141304358969513),(1212,4685968444013859700798),(1213,977398225181523992),(1214,1873550777609060432),(1216,544997683829129289),(1217,8449599696438547423365),(1218,109413353537668),(1220,1153058408301666473),(1221,1720444882952609823),(1222,4464580493531446583313),(1223,3416405),(1224,3579091739247865643028),(1225,9335137996365948010692),(1226,37783396443450691880722449),(1227,3579091739247999860806),(1228,127558517047465),(1229,1044931881915850887),(1230,1044959372793946278),(1231,118761685926089),(1232,1720444885033402462),(1233,139104932864215),(1234,3449173),(1235,14093884498193632993367),(1237,7047228262035711836252),(1239,999917878962102407),(1240,633902378470176560832933511326),(1241,140204444549301),(1242,2089205),(1243,136905640345652),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,139104663568468),(1247,139104663273524),(1248,167),(1249,11946762375),(1250,8412616116498780954676),(1251,968384434159108228),(1252,1458239),(1253,15973810342),(1254,1153060609606779061),(1255,136349710483552),(1256,2089138),(1257,12752068743),(1258,11342700679),(1259,1144031963700273247),(1260,1556627),(1261,9335025395928627650708),(1262,136905573990569),(1263,105015844151461),(1264,977365239832690760),(1266,8855464059666629992472),(1267,72845750530553640209686664),(1268,130857454583977),(1269,1540285504695230486),(1271,3514709),(1272,98966314942516),(1273,117658012614742),(1274,3449209),(1275,309522188201282710365987504156),(1276,1720444882952871998),(1277,1728678),(1278,16711876777),(1280,1153060608667254963),(1281,22885113960),(1282,1044934630963486856),(1283,9335065929974743187604),(1284,1085478022457639048),(1285,4612231011163079073852),(1286,15973785769),(1287,136904768659609),(1288,2089126),(1290,8560320698775009263749),(1291,8560320698775009566884),(1292,12544348966810663755796),(1294,3449175),(1295,3137879),(1296,118761685926095),(1297,136904097587413),(1298,31435650401713008532832264),(1300,9002984002601856114836),(1301,623995533130310267332200071364),(1302,5111771402567281864138860839272596),(1303,1008926177124515936),(1305,38388006895683748747452445),(1306,9335065929974743187652),(1307,4612235510914415722556),(1308,130857454518441),(1309,1076477972109123721),(1313,981897982155915292),(1314,13134568226422340083780),(1315,1126034062429536443),(1316,3514711),(1317,71637415024765417651994760),(1319,1711437685778645084),(1320,12544222866021097578525),(1321,122060287959187),(1322,544992736026787920),(1324,209463475404880),(1325,127558718374054),(1326,1044931881915957381),(1327,1585329197751697481),(1331,77380144857960215047700649),(1332,12080963636),(1333,140204578291884),(1334,1585329197751713809),(1335,12544240884268099321929),(1338,3121493),(1339,1099004215777730733),(1340,16443228326),(1341,106390158108042179981795401),(1342,140750106255527),(1343,3579051200253008257049),(1344,134152566579348),(1345,130857051930793),(1346,1859750),(1347,963883583378350217),(1348,134153036538020),(1349,6641476438213530296372),(1351,5192923331761572794913563709317252),(1352,102266125492391),(1353,37783433282889047305846804),(1354,37783433354950489835978772),(1355,136903493492905),(1356,13423140936),(1357,28723585128),(1358,2089129),(1360,139104932995304),(1361,3579091736498750930966),(1363,900799097895395409),(1367,12544222866021097775172),(1368,1585320401457291293),(1370,905320293467472008),(1372,1126034062429560979),(1373,16980025513),(1374,1711436585126027349),(1375,118761685827731),(1376,14020088513050473963612),(1377,881516070503235676836121051156),(1378,9445872513900143747292),(1379,140204511600855),(1381,7822131103828367581207),(1384,255),(1385,1144046262788087982),(1386,1711437685778645052),(1387,309521886043794948981476966473),(1390,14020088513050473963580),(1392,1720480069539831902),(1393,16980582616),(1394,12544240880419607224340),(1395,15089828501747556081668),(1397,12752142511),(1398,4686036011203080978492),(1400,4686036011203080994878),(1401,17114218662),(1402,1013431976781865170),(1403,123709958054101),(1404,9445872513900143747260),(1405,127558516547719),(1406,7969952822025031950489),(1407,73753035317191151377784965),(1408,9445818463007429755049),(1413,1458311),(1414,14020088513048594579485),(1415,1711436585125765173),(1417,141304223744096),(1418,15570878633),(1419,1148541614534877394),(1420,140754603163870),(1422,2089141),(1423,17114734769),(1424,9371648620262064889941),(1425,9482765963555997745204),(1426,9445872510601273245907),(1427,16980091054),(1428,12544348966810663952413),(1430,130857454837958),(1431,559608745709953851355422130238),(1432,73752444949314401467441285),(1433,1360031),(1434,9261364533069014925476),(1435,14093884498192089202719),(1436,140203907596460),(1437,140754200223957),(1439,16174760113),(1440,8043748802220925706372),(1441,118761685925983),(1443,1458335),(1444,1585320401323089951),(1445,1531277205727518788),(1446,15235268774),(1447,12818825246),(1448,38386973864503724162400276),(1451,13490503849),(1452,98962489376798),(1455,14020097521898996146236),(1457,1711436584052031547),(1461,206716307021897),(1462,228706539577417),(1463,122060220833993),(1464,1153061709319749791),(1465,1603340298196131876),(1467,14430150857),(1469,16980025492),(1470,16980025508),(1471,140754602655920),(1472,141295700902000),(1473,10670538768),(1474,9003002018100078477460),(1475,108312969494662),(1476,99135754568056224505602065),(1479,122060489294039),(1480,77380661434358721370620077),(1484,132506722255023),(1485,981902380337037398),(1486,140750106263727),(1487,31435650401713008532815880),(1488,206716307120201),(1489,972895731106521223),(1492,1071980970558218406),(1493,14295670941),(1494,14056905430107817787460),(1496,140749300031549),(1497,1360019),(1498,604183655912936430039030988932),(1500,1384595),(1501,4686035998008270356542),(1502,77380587633871627650302125),(1504,4686035998008270356540),(1505,4686035998008135876639),(1507,72846340934460285912645768),(1508,119688342092277903713206338),(1509,38386973864499874327928857),(1513,111225787599528250737033264),(1514,1585335794821480533),(1518,122060220809287),(1519,1044957173770666150),(1520,134704671678665),(1521,959366236432547868),(1522,15385071003414905503812),(1524,8560262142083443769477),(1525,235851754487900),(1531,1067478469435760772),(1535,23690420328),(1536,544992736026804316),(1537,1585320401457192977),(1538,9371954918370355814558),(1540,9187451443338951557268),(1553,3579091739247999860758),(1554,38386973864499874328125469),(1555,4686035998005518393373),(1558,1556615),(1561,136905574195416),(1562,4612231011163414708253),(1564,1728702),(1565,118761685827750),(1568,30528956027997586645917716),(1569,4464580493531580899357),(1571,118761685926023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2550303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4635984cf16b1 0x2360468ba11115 0x222c10780631569 0x13ec53683b70fb2) (w 0x1dac3d1808d1122 0x223433f80f506be 0x21ac16881950012 0x9ec44c889b04a2)) (q (w 0x17dc3b5885e811b 0x173c44886f90e26 0x158c10882d1064e 0x26fc446840f032a) (w 0x23443586b50012 0x1874062408d84f6 0x23601c808d018b 0x1c6213dc24d11cd))) (q (q (w 0x7c430b8619066e 0x24920f8c1950ad2 0x20a2168c08d049a 0xb4449e80a3049a) (w 0x1154004827b04a2 0xd4c1ab84e884f7 0x2be24e80ae85a3 0x44c22b81f110d5)) (q (w 0x1c5425286730702 0x103c5b8818f09c2 0x2bc3268251012e 0xae4004888d137e) (w 0x1a7c13d808d113e 0x2be13d808d113e 0x141a0c7c4a50e29 0x244df888d093a)))) (q (q (q (w 0x7c613d808d113e 0x227c00489bf0a0d 0x22aa15cc27b011a 0x18cc445854d0e36) (w 0x1c543b789f51302 0x11c424c84a51692 0x2444688990572 0x12fc44d808d113e)) (q (w 0x2bc41981f11122 0x154c148433784f6 0x19f43198893006a 0x24cc4fa884f0276) (w 0x2841c483a10de6 0x1ddc3b5876f07be 0x2d24208881509d2 0xae423884a90932))) (q (q (w 0x1a6c0da87870532 0x7c444884bf066e 0x226c057883301d2 0x244468251081e) (w 0x23413d889f0c9a 0x2be24c818e8143 0x63e34c838710d5 0x28404689bf113e)) (q (w 0x234c046c27b0012 0x1b1c07788a68143 0x1ba423c87dc81df 0x1d041b387f1032a) (w 0x1fec3138803007a 0x71c4a289330012 0x70c38241f1900e 0x1a142e182990dfe))))) (q (q (q (q (w 0x3bc0f8864908ce 0x56c3f580ad0136 0x24cc4a2898b0d6e 0x9442aa86330f46) (w 0x12743f98803007a 0x201c26780090ff6 0x1adc092409b811a 0x26c3fc843d0b2a)) (q (w 0x1fec24e8251012e 0xc9a04dc009011a 0x1fec20787f10c4e 0x20343f6809b0012) (w 0x20243ff80a1011a 0x2604404409b811a 0x15a437640a1897a 0x1fe404e8038815b))) (q (q (w 0x203404d88070142 0x2974177409b811a 0xe42b181950422 0x82204dc09b081e) (w 0x243fd8627081e 0x26e046809b0fe2 0x189c34f85cd0a0d 0x23400487fb0136)) (q (w 0x20fc267834a8137 0x92430b82990552 0x3343c740a1848e 0x1adc0a640ef817a) (w 0xdcc12486130a12 0x654220849d0c4e 0x49604d840f0072 0x1e8c49989450141)))) (q (q (q (w 0x27446685550c66 0xe40ca88ff120a 0x161a04ec1251202 0x84430040a180b6) (w 0x103c01c81258ac6 0x21da0a6c09d0136 0x53422383f713ba 0x2620a6c09b0c4e)) (q (w 0xaac1ca40998c4a 0x26c424c87dc83e3 0x189c47882ab05a2 0xf8c20142518c9a) (w 0x201a13dc6270932 0x189c0f84291849a 0xae630c824283e3 0x184c168c1730475))) (q (q (w 0x8441cb84cd0546 0x12c46b42a3850e 0xa9441742ef8fca 0x345fb43278516) (w 0xb6406c840a866f 0xbf400a800f0026 0x20c21afc6270b62 0xbf21c4c6270952)) (q (w 0xe5656285110c9e 0x11a1efc4431311 0x111e4368047964e 0x28ba229c40f0249) (w 0x102a22ac499094a 0xf8c313827b01fe 0x3bc080840684f7 0x14ac29680cb0366)))))) (q (q (q (q (q (w 0xf8c12687ff04f6 0x16c45938a2f03fe 0x1154434840d12ce 0x21dc48286270cb2) (w 0x3be35789048197 0x40624e86270a0d 0x27340bd86130475 0x16e4285423b850e)) (q (w 0x1f74309828705a2 0x143213dc627093a 0x4ba206c43d078a 0x2c9451a41198232) (w 0x127431382fd06be 0x47400982d886bf 0x28d432f89830c22 0x47624e82fd06be))) (q (q (w 0x102a1afc15d0fd1 0x79c2e34455819e 0x6742a444678d02 0x1336128892088f3) (w 0x13341de825106bd 0x86a270c4ef0296 0x1ad4580421b861a 0xd32274c56f0b4a)) (q (w 0xbdc22280650aea 0x14460ae87de8a0f 0xea428384e902f2 0x114c0ae87e289d3) (w 0x1dcc27d80390772 0x141e31989810f5a 0x111e31386b5088d 0x133632c8b810999)))) (q (q (q (w 0xb0415383af04b9 0x40c05e876913a6 0x17b422282f9099a 0x13bc313840f11aa) (w 0x1a7c1af425d81e6 0xef428880ad09c2 0xe4207844704ba 0x13ec3d189450a0e)) (q (w 0x1eb43b984f708e2 0x13ec274814b0c66 0xe431987ad0ee6 0x2d3c38540ad8a0e) (w 0x2b425f84bd0072 0x193434d8786815b 0xa8e35a82a284bb 0x26a0f5c57503d5))) (q (q (w 0x15b417240ad815a 0x15d450b42e5850e 0x2b62ac80ac85f3 0xb4c17b84e70691) (w 0xb4e1d6844500ca 0x14ba1afc55511b5 0x24821bcc37d06f2 0xacc04d435f86be)) (q (w 0x49601c840f024a 0x27941d7c0650e45 0x111e45b81950a9a 0x2360798abb0119) (w 0x4940568039088e 0xa961528508888f 0x17d4169817b0135 0xc8c15289d2899b))))) (q (q (q (q (w 0x144c1d18517099a 0x4942238a0d07d6 0x103c01c80ad0a9a 0x32a092c877015b) (w 0x32e0568b1301de 0x32c080815f1019 0x2c4c0a582508197 0x494229840f120a)) (q (w 0x19fc04e40ef815a 0x1ffc22980e101de 0x23409280ad0c62 0x86c20c408d824a) (w 0x2340af809a813b 0x32a046c0390566 0x26c0a680f30cfe 0x494056808d058a))) (q (q (w 0x2b4080814c8197 0x7bc0d640ad8196 0x2a440e08afb0a72 0x32e110821f05aa) (w 0x23401c81ed0159 0x14c4335861a81c3 0x145c0bd887d0196 0xfec22585130aba)) (q (w 0x189c43e83ad01c2 0x23401c80ad0aba 0x2b62388bea811b 0x1dfa065c9f906e1) (w 0x107a070c55105c6 0x702077c4d90862 0x19545cc8543037a 0x2c7c348860f0ca6)))) (q (q (q (w 0x40615586a90b92 0x3ba092c82504ed 0x151a077cac70c22 0x18e20a6c3190ad2) (w 0x6542b389770dca 0x7b64e08248837b 0x30e421041ef8532 0x87e2b780388437)) (q (w 0xe2110c57b0071 0x172c596425187d6 0xa96305841e84ef 0x109a0cfc19f0591) (w 0x164c19c42b387aa 0xdc64cc80388673 0xf4a1d1c48910c9 0xf561ab835d0b12))) (q (q (w 0xf541e585a1026d 0xf561f184970c9e 0x18fa1fdc8e7137a 0xd5c1ae83d30bd6) (w 0x193c24b861d0ce6 0xf2c2b881368833 0x193c24b84190c3a 0xf5631383d48833)) (q (w 0x111e2778b8f13e5 0x2734229c24d111d 0x2424b864f0ffa 0x111e0048447171e) (w 0x16e21e8c3d10831 0x19cc0ed83d1055e 0x2e3c47a861d0cee 0x125c286864f06ae))))))) (q (q (q (q (q (q (w 0x2232157c4470012 0x3ec12680970cc6 0x22ec31987af0dde 0x232433380e90096) (w 0x20ec3fd87e111ba 0xd5c1ae83d507a6 0x57c0b084970c9e 0x2e3c24b850d02a2)) (q (w 0x9343fd435d855e 0x11bc12f808e87a3 0x125c32783e3140e 0x4dc2b98872811f) (w 0x19cc28686370bd6 0x26f433b808f11ce 0x54424b864f06ba 0x934446408f855e))) (q (q (w 0x237c3fd89cd04bf 0x4dc2b883fb06bb 0xf341ea84ef0c9e 0x125c286808f0796) (w 0x13bc1ae4137855e 0xf5409b89bd0c9e 0x125c286808f079a 0x5a433b408f855e)) (q (w 0xa2c33c41378a4a 0xe21aec5ad055f 0x125c32786b7026e 0x2234004888e826f) (w 0x1ff412688f4879b 0x24046887287a7 0x234004874487ab 0x1adc11d809a87f7)))) (q (q (q (w 0x8ee01c8627093a 0x15b432883070591 0x26c3458377050e 0x8ee35b849d0476) (w 0x26c11d8abb10e5 0x85453e82428477 0x5fc4ac82c9003a 0x2df410e82870d6e)) (q (w 0x294c016421582c2 0xa2424e84ff11ba 0x1adc10a829306ee 0x2ddc5fb402d8476) (w 0xa2c43981a70a16 0x89400686b701ee 0x107a10ac23b10ea 0x3645034289862a))) (q (q (w 0x2e61f084290172 0x854439815b10ea 0x47210ac02d0476 0xf84214842109ae) (w 0x21d2149c8f5023b 0x21cc35b8137023a 0xb611d802d042a 0x4743fe82c508a5)) (q (w 0x4dc35b82c50526 0x4761fb802d0476 0x223c1fb823b07a5 0x1a8c13f42158476) (w 0x854143884d0ada 0x85624e802d0d6e 0xa1c172837f04f5 0xdfc00a427b8d6e))))) (q (q (q (q (w 0x294c12284d70576 0x9ec0ad80b9044a 0x47410a8429034e 0x2e601681370d6e) (w 0x2aec4d1825f11cd 0xb405c88dd0ff6 0x2bd433b402d8476 0x183430c85250a0a)) (q (w 0x2e635b83730c26 0x2aec44780c507a5 0xb605c802d0012 0x2e626b84310511) (w 0x26bc5298be905b1 0x10c41df83150172 0xb401c40b989ae 0x24115402d82be))) (q (q (w 0x135404740c59736 0x4de2ba8038823b 0xe210ac1a90071 0xc7c2a1423b80aa) (w 0x1a342ed425f8baa 0xbf424d840284f7 0x183430c8a2884ff 0xfa411280948513)) (q (w 0xb5c16c841e8527 0x19a44fb8660858b 0x3fe07f80b286ef 0x272a1bfca8515f5) (w 0x6e40cd870503ea 0xfa61dc8a2487a7 0xd0e32386450685 0xe6a1fbc4330d71)))) (q (q (q (w 0x16c23244198052 0x2ee40ca81af1146 0x6f60de836e888f 0x1c52169c57505a5) (w 0xf321b7c4e309be 0x1b221e6c88f011a 0x169404c44538ad6 0x11be17e83048133)) (q (w 0x134a24bc55d0e79 0x15a401c449d8ece 0x134e2bd873c899b 0xfd2270c271002d) (w 0x3844be44e79416 0x1c240fd44e98902 0xedc27444ff836e 0xb7c2cc892c89d3))) (q (q (w 0x141e126879c8a0b 0x44a01bc6bd006d 0x136457b450b893e 0x14ae2b384648a23) (w 0x16fc541452d8e7a 0x152616b82db0d0e 0x108a245c48b0a09 0x109a282c2d905ae)) (q (w 0x13aa2b5c2d905ae 0xd841ad84350296 0xb5c21385050cfe 0x7cc2ed456d85b2) (w 0x30220f9c5470a86 0x93445f4571885a 0x14ae3bd873d0a56 0x8fc39e456d8ada)))))) (q (q (q (q (q (w 0x15b614c856d0f3a 0x3b4121819f1511 0x51c521419f843a 0x13ac3bd87451796) (w 0x109c21d842d096a 0xb6416b84ef0846 0xd841ad856d0cfe 0x10cc211458786aa)) (q (w 0xb6416b8587145e 0x161e1aa836106b6 0x7ca2c4c4290805 0xb5c16d85dd0a9a) (w 0x15220f9c67f06b6 0x109c25a863312ca 0x161c45f81f30072 0x7ce16c82d70ada))) (q (q (w 0x7ce0f98ad10ec1 0x2cea225c0ed0895 0x12ec48c45498d4a 0x13ec0f2848508ea) (w 0x15b62f185e714aa 0x1cd207ec0fd0e79 0x2462070c3b701c2 0x9b41398587856a)) (q (w 0x2f8c136c49108fa 0x164c56e84710816 0x71c43e873f1582 0xb54165872f0c86) (w 0x1554001874505b2 0x1e8c4a287a5126a 0x1d1c5d087ab0da6 0xd6c0f98b9b07f6)))) (q (q (q (w 0x14b445f836106aa 0x2c743b0427381fa 0x1cf4295879d04e6 0x150c0ca857e84e7) (w 0x18bc283447d8a96 0xc3a2877b04e6 0xd6c0f98b9b0aaa 0x14b445f836106aa)) (q (w 0x125c515427381fa 0x177456088670c56 0xc3a282d505b6 0x2e843d289350aaa) (w 0x7cc5cd83fb0e8e 0x22fc1b0835506b6 0x11f2248c0fd0a5a 0x1cfc2c985e30b7e))) (q (q (w 0x290c03b840b0c56 0xedc24884710912 0xb5c16a82db0bba 0xc3a2832505b2) (w 0x2e843d586d30aaa 0x7cc5cd83fb0e8e 0x22fc1b0835506b6 0x124613980fd0a5a)) (q (w 0x1cfc00b827115b9 0x100c089862b0192 0x1d1c5d087a5126a 0x110457e879d07f6) (w 0x9cc16c8491145e 0x3f42aa80030e8a 0x7cc5cd852d117e 0xb541b0835506b6))))) (q (q (q (q (w 0x127c27086648a0f 0x2bf43ce850708e2 0xb542488a2f0882 0x1554001874505b2) (w 0x1d1c5d087a5126a 0xd6c0f98b9b07f6 0x14b445f836106aa 0x12c2248c27301fa)) (q (w 0x8d404b840b02be 0x219c315853702d6 0x9c433485910b26 0xb6416a82db002e) (w 0x1b642aa80030e8a 0x2e843d289350f5e 0x7cc5cd83fb0e8e 0x22fc1b0835506b6))) (q (q (w 0x17f413980fd0a5a 0x1dcc52f44e18922 0x22fc07e8ba10f5a 0x110428545078a5a) (w 0x138403b8507145e 0x1554001874505aa 0x2e6c29688bf01fa 0xd841aa835b03e6)) (q (w 0x7941bb407784e6 0x19742f185e70392 0x14dc0bf810e8393 0x164c1a1886703c2) (w 0x20dc0e486690b22 0x13cc08d84bb097e 0x110451784b1076e 0x18bc57e80cf0816)))) (q (q (q (w 0x1cbc16d80770f3a 0x1d1416c82d50596 0x1e9449a85550006 0x1eac36987ad0ee6) (w 0x1d8413980fd1742 0xfec3a384910c86 0x7cc5cd852d117e 0x1de1b0835506b6)) (q (w 0x15b2087c62f08a9 0x1cfc1db851f02da 0x102c220862b145e 0x24c4165872f0226) (w 0x1b4c3d687730f4a 0x191c2fc8ba10f56 0xfec3a384910cb6 0x1dc238810f0f3a))) (q (q (w 0x1554001874504e6 0x2e6c29688bf01fa 0xd841aa835b03e6 0x28ba087c2d505b2) (w 0x32400b848902be 0x1d141398077021e 0xfec2aa87470006 0x2e6c07e852d117e)) (q (w 0xd841ad835503e6 0x32630689c280ef 0x150a07ec4d50841 0x183c32986550402) (w 0x1a9c3c385c90ac6 0x5b62fd8416821f 0x16ea047c69d011d 0x2b720bfc5fb0bf2)))))))) (q (q (q (q (q (q (q (w 0x190c527838d04da 0x25143d289350b26 0x7263d586d30f46 0xff20bfc17f0cc1) (w 0x123c1f940cf819e 0x17f43018a9283e7 0xfc2100c70d046a 0x9b64c7893106c6)) (q (w 0x114a139c31f04ed 0x18841c342778d76 0x12ec1d58aa28597 0xd8e1f085708687) (w 0x7021bbc42d13b9 0x92a1fdc0f70446 0x2ae40ca81c104c2 0xbf2130cb99044a))) (q (q (w 0x8c421184630742 0xf8407e43fd87c2 0x105e35f839681fb 0x2e3a229c17708bd) (w 0x8440d5445589aa 0xd341e2839a8923 0x1ab2258c2fb100a 0x163a270c4370aee)) (q (w 0x16bc19545078c3a 0x142e25e8bc08657 0xc565a08315001d 0x118c1ce837b0e29) (w 0x14ae4ee886a86f7 0x21aa296c05b0071 0x27f401c456d8afa 0x144435444d889a)))) (q (q (q (w 0x15de032886a8ae3 0x2f92295c6210a55 0x178c4a887950bf2 0x242409c457f8b26) (w 0x26dc0c7889c8273 0xf4c56989ca831f 0x165630b83728b1f 0x163e0ca858f1629)) (q (w 0x22741a7818f0ace 0xf2438a418f90d6 0x1b444943c38786 0x1af408245b18aa2) (w 0x4142198006820b 0x1e19280390d7a 0x263c2c8876d0a35 0xb8c32183f115ae))) (q (q (w 0x53c5458a7e820b 0x130c21d88330fe6 0x4141eb87c3111e 0x94c44682e30b7e) (w 0x9dc30486211126 0x18fc1088643070e 0x63c24486bb0af2 0x1092082c0071122)) (q (w 0x188444682530b7e 0x20cc26186390c12 0x15e40828815028e 0x63c00388910d76) (w 0xc2c213888e820b 0x13a407082e9096a 0x1884449888d0aa2 0x94e0c7860b0c3e))))) (q (q (q (q (w 0x38456b830b0565 0x1062070c4810b26 0x5f429885350702 0xc0c1b381ba84ef) (w 0xc9444a88870e1e 0x224425c84c10ae6 0x19820ddc89b000e 0x224c0dd859114b2)) (q (w 0x2234240864301c2 0xedc25a84bd111e 0x1c44881051132 0x144c13b889b031e) (w 0x223407088930ae6 0x94c0c786430cb2 0x223c25a81051132 0x226c0038891097a))) (q (q (w 0x94c25e888f06ee 0x1c44881051132 0xec444940e19136 0x190c24084e909e6) (w 0x224a0ddc3b7031e 0x24d44a28ac10732 0x29ec129c76d0ed6 0xcd2159c18f0c86)) (q (w 0x224c17380490aa2 0x71c39b839904ea 0x1dac3b78933128a 0xedc3218895110e) (w 0x63c1598475090a 0x283c44787f309f6 0xedc0dd888d0e9a 0x41444c80e10ace)))) (q (q (q (w 0x12644d80071122 0x224427482cb1119 0x1a940368893000e 0xe8a070c09f031e) (w 0x51c164881504d2 0x195441983070562 0x1a8422d84bf1132 0x63c2a48621111e)) (q (w 0x416352806d1126 0x16c434785bf0afd 0x1c5c1c388990c0e 0x63c24084b51126) (w 0x384082888d138a 0x1a9403680071122 0xedc04f40e1864a 0x2244024889f01c2))) (q (q (w 0x1d62003c89b000e 0x1c43540498642 0x113c5f083d8800f 0x94c27c409f9116) (w 0x20543ec8489077a 0x63c321815502ba 0x41625e896a81c3 0x27c44784bd01c1)) (q (w 0x27e44583091132 0x222c070c1fd1119 0x308a0ddc89b000e 0x63c0dd848107ae) (w 0x1c44586351122 0xf5c4c841bb9136 0x2a5c43542538902 0x3d412980e084eb)))))) (q (q (q (q (q (w 0x27c3f9818f0376 0x1c44586351122 0xce4449409f9136 0x2262070c18f027a) (w 0x9d444680e10966 0x224404f888f086e 0x226c003888b0c6a 0xa942b6863c813f)) (q (w 0x12f444784370632 0x18d4448809f096a 0x27e44d80071116 0x1a9421b898910d5) (w 0x1ecc12940e19116 0x51c208883281eb 0x181c3f9845b01ea 0x18e424083d7089e))) (q (q (w 0x7f42b2888d0c7e 0x22440c780e1111e 0x1a94003888b0c6a 0x1e44d809f113e) (w 0x86a04fc4371311 0x12d426188330552 0x2b042ff8bac81c3 0x27142c9855114de)) (q (w 0x195a07ac3251126 0x4f6131861b08da 0x761028b270039 0x6ee315827f0e29) (w 0x24421084690c35 0x101c1fe84088123 0x144c31583e10122 0xbf42d388568123)))) (q (q (q (w 0x1e7404882730e2a 0x21ac44c80f1075a 0x153444585550a26 0xdec1a240918c56) (w 0xbdc0438b6f0632 0x231a048c54d0122 0x2461f08091133e 0xeb43ce828504c1)) (q (w 0x18ac2a681fd81e2 0x222c2aa889910d6 0x24421588c70a26 0xc611380308123) (w 0xfaa102cc470f39 0x194c55c421b883a 0xc40bb853505fa 0x97c2ae85130c56))) (q (q (w 0x163c2ae851307c2 0x157407883ad0f3a 0x7f2018c51310d6 0x144c018862b0aae) (w 0x26543ec403190d6 0x222c2aa889883fb 0x223c001888c844f 0xe2130c4350882)) (q (w 0x1aa43c342638aba 0x9d650184e684e7 0x21aa13fc36f0f0d 0x226c1e6831916ae) (w 0x72142c659031e 0x18c01c401d8d6a 0xac626184fa854b 0x2aba159c3531809))))) (q (q (q (q (w 0x114440a42cb85be 0xeac27984710906 0x177444385a30982 0x164432c82851116) (w 0x84019816e85d3 0xf6c1fc8335065e 0xba43f7847f0bd2 0x221c409851d039e)) (q (w 0x1eb43b9873b1262 0x18cc3d2898f1696 0x226c142888b0aa6 0x1a12010c659031e) (w 0xcbc278816f88ce 0x1e3405a80050626 0x1d0437d86e10e4a 0xe4c19740058dbe))) (q (q (w 0x2d626083ab0d02 0x400d83130661 0x2d43a080050e4a 0xb2c5378ae50906) (w 0x2d2c01085f90bfe 0x103c44a8887138a 0x1e944c785dd079a 0x1eb439d87a3128a)) (q (w 0x222c44985530c66 0x19640c7889b050a 0x177c05e82048003 0xf8421780af080e) (w 0xf34000888d137e 0x19640c7889b01e6 0x16ac5008518800b 0x128408e87150037)))) (q (q (q (w 0x144488b2304c2 0x224c142888b0aa6 0x19640c7889b079a 0xf0c28640058bba) (w 0x98425084d9011e 0x19640c7889b079a 0x1a6c00d40218d36 0xf3413f8005113e)) (q (w 0x193432c818f1136 0x6e002889f0d36 0x12d4047c5531801 0x226c23882851116) (w 0x227a05ac659031e 0x224400d80b504ba 0x154c002889f0042 0x226c44982851116))) (q (q (w 0xc4a002c659031e 0x6e19783350066 0x24a42df82991471 0x863b589451342) (w 0x3c2019c7f70361 0x205205ac5130aba 0x1e2444540f182aa 0x84444c85550a26)) (q (w 0xce2a681b10066 0x14408ec00b000e 0x265444e418f8326 0xf8410241cf879a) (w 0x29541de8898840b 0x227444584891412 0x1c20783cd039e 0x40c10280de839f))))))) (q (q (q (q (q (q (w 0x46c028800b0022 0xcc0e740df81e2 0x2c00380df111e 0x27c4078819300a2) (w 0x2632019c15d0fb2 0x10e4446888b0906 0x1c0e7888f085e 0x5743ec8033031e)) (q (w 0x1440c980f113e2 0x115c10d8bde8067 0x18c402a803b118e 0x1c08e854d09de) (w 0x15450440df8066 0x1c318845701e3 0x2e1208ec4ef0066 0x2240ac80d90056))) (q (q (w 0x11c402381b900fa 0x4427d84f70752 0xae31386b50016 0x1ad459c83271721) (w 0x130c508889e80fb 0x2bc2044c14f1066 0x2844124889f0532 0x63e06f8089000e)) (q (w 0x2f54445842b1119 0x2f7419941cf9806 0x222c1dc804b0e76 0x18cc3d683e10856) (w 0x3c40e78459096a 0x1f6431987ad0ee6 0x1fcc0038631031e 0x47406f84ef0066)))) (q (q (q (w 0x45c1ca8a8e81e3 0x7dc0a08b850ba6 0x51c04082ad01b2 0x11c44f84c31066) (w 0x13f425a847100fa 0x2c00883b91806 0x222c35a82110066 0xaa03ec627050a)) (q (w 0x1f43ec804f0112 0xa1422c811d0422 0x13bc01980f1113a 0x37c5ff80070c62) (w 0x27544194033800e 0x2272040c4c300fb 0x120c244888d0056 0x1f6427b8159102a))) (q (q (w 0x3cc10880811806 0xac403e402b8076 0x21ac0158899076e 0x20d40c980328057) (w 0x2264005802b0072 0x2232019c2b1076e 0x205453c8483170a 0x5d45c3815912b2)) (q (w 0x1e7402c86d50352 0x11a03ec4711766 0x122444e86b5137e 0x2052040c4710906) (w 0x1f40c6808102b2 0x102a03ec2130072 0x18ac17b83e50182 0x222c5ff80328103))))) (q (q (q (q (w 0x2bc444e8285079a 0x284414c889f0986 0x22440a388330492 0x11ac18a408982b6) (w 0xbc42118b6f012a 0x10ac203860d0226 0x10ac5d1409587c2 0x2cc206fc88b07c2)) (q (w 0x33444b40f1819a 0x2f40688bb4822f 0x1c5424d81170f3a 0x162c26b84d50376) (w 0x3462b8842f07c2 0x13aa08bc5771115 0x2afc18f846313a2 0x4c4217858b044a))) (q (q (w 0x18401c411d89de 0x1dc460187d900c3 0xc2c25a83310e72 0x44c16e84230842) (w 0xf843ce80bd023a 0x45c0488041085e 0x10bc01d8758823b 0xc2c25a8a248263)) (q (w 0x1f641dc84230842 0x45c098811d00ae 0x244020842f07c2 0x2afc24d831480af) (w 0x1e7405e809501fa 0x2244068805300ba 0x14e4b1842f00ae 0x28a4231833b08dd)))) (q (q (q (w 0x1e7405e80f906c6 0x3c42118a210076 0x14c44d86211446 0x27c2029c42f07c2) (w 0x18ca02bc15d03fa 0x1444c405d8122 0x13ec24483b7113a 0x1f640a9881509ee)) (q (w 0x145418c888b1806 0x2c5c4488a210846 0xf842178421096a 0x13da04ac7ad0ee6) (w 0x18ac17e840308e2 0x1eb43b980951126 0x12d458b88911442 0xf84217842109be))) (q (q (w 0xc4002405d80ba 0xb5c02b80de800b 0x93c08180cd018e 0x108c048805307da) (w 0x2274018c3e1085e 0x10bc1f08a21000a 0x22442a08962800b 0x226402e889f005a)) (q (w 0x2274142888b000a 0x1372002c0070062 0x244600403181a6 0x11c425a852b1136) (w 0x135c24d871480a7 0x14e23180531122 0x2bc414c8a690495 0x227430684b50122)))))) (q (q (q (q (q (w 0xf8402984070c4e 0x14e3ba852b1136 0x1eb43b98b4309ed 0x11c424d88910c66) (w 0x14ac44d809107c2 0x79c12b829e80af 0x1c8432186851342 0xac06f405d8dfa)) (q (w 0x300424488150062 0xf842108423096a 0x18cc3d6877300a6 0x24444880050fe6) (w 0x20ca015c52b1136 0x1fcc0188033028a 0x226204ac053000a 0x13dc4c0807d80fa))) (q (q (w 0x3640088231096a 0x1dcc5c487d9012a 0xb7431987ad0e76 0x189c44584030bbe) (w 0x2244015889d050a 0x24400287f307c2 0x15c029852b1136 0xcc41858abe8057)) (q (w 0x5843ec40958e76 0xbc06c80950096 0xbe3f9811b05ba 0x108425a89c915e1) (w 0x69c201889d0c1a 0x226c0488005005e 0xac02b80530a56 0xf844cf402b87c2)))) (q (q (q (w 0x222c0158a9a805f 0x14ac44d8091005e 0x205462380308057 0xae02983e10056) (w 0x1c5405785950dad 0x46c61a889d1442 0xe4015809107c2 0x14295889b01c2)) (q (w 0xc40c98088805f 0x24401c802f102a 0x226c00287f300a6 0x135c38a402f8a56) (w 0xbc4488af709aa 0x158c1d2402b8056 0x30d444e86b50a4a 0xedc44c8159102a))) (q (q (w 0x2ffc158402f8752 0x244215888b005e 0xe421488910986 0xbe015842d1136) (w 0x10b444d809117fd 0xedc03e40538056 0x20ca02bc2b10fb6 0x2f74512402f805e)) (q (w 0xbc3ec804b0772 0x222c1f088330986 0x10a444880910856 0x1fcc015842d1136) (w 0xbe01c858d000a 0x64c0a780571065 0xcc02b407d8492 0xe403e82a91066))))) (q (q (q (q (w 0x14c3f98c030fb2 0x222c448802f096a 0x14015842b0852 0x18ac1808b848057) (w 0xce4bd8406805f 0xb8c2c98a4515c9 0x1a5a029c931131e 0x1b1a02bc3230742)) (q (w 0x245a03ec0e301ce 0x119439e4089863a 0x2560d680388123 0x2be29a8a1505a9) (w 0x60c03bc0770ed1 0x245a057c62d015e 0x1b6c53b40c78642 0x1ff2068c62d12b2))) (q (q (w 0x226a06fc7fb0012 0x2447a40e184c2 0x67450840e391ce 0x205207cc07701cf) (w 0x227444687f30eba 0x2b4c0df865681fb 0x46e11189de822f 0xd2208ec569075d)) (q (w 0xb5403b81318ac2 0x65408e414185ae 0x2264202889c823b 0x16dc15741459126) (w 0x215c42d80988307 0x283401c40998b4a 0x24a40f389a0831b 0x69e2ae83ac831f)))) (q (q (q (w 0x2bda0d6c1f504f5 0x35401841bb89b6 0x35614182d08063 0x3420e7c49b0819) (w 0x113407040d1854e 0x79e35a83c081c3 0x18ca023c6b5008d 0x6e40b241f78a9e)) (q (w 0x7f6186834282cb 0x229a102c2e304d9 0x1ad41d24213859e 0x8c625a856a8437) (w 0x722125c05f0961 0xb3c04e41c98a9e 0x1762c1805c813b 0x254a065cb730195))) (q (q (w 0x8fc1508959060e 0x9762a68257832a 0x12d4209830b0249 0x1efc33286410d26) (w 0x9c43a489ef1266 0x1fac1558a19091e 0x1fcc355815b0f66 0xf5c004880b101a)) (q (w 0xe4001854d0ab2 0x93454e889e824b 0x4962ac8039024a 0x2ca424782710a79) (w 0x93440587eb0c86 0x9b6290883284c3 0x24cc4a2827b82a2 0x9843f980fd0e92))))))))) (q (q (q (q (q (q (q (q (w 0xf5c00483ed02b6 0x28342df81250ab2 0x1be42fb40fd8072 0x22ac1e586bf0422) (w 0x9fe01c854d118e 0x65413f815b04c1 0xf5c004812501fa 0x57c2ac80030072)) (q (w 0x4964ac878a81fb 0x2112088c2250221 0x1da130c8390aaa 0x190c5604283801e) (w 0xabe1f98870855b 0x1a0c2df85630bdd 0xabc20b82110532 0x235452786bf0b22))) (q (q (w 0x1e8c0e48935128a 0x2bb431982690f4a 0xfcc45088d10c86 0x153412b84a2855f) (w 0x2672157c62d055e 0x14d2165c5130ab6 0x18ac0be83011186 0x88c26381c0859f)) (q (w 0x5a444142d18c2e 0xba4104888285d3 0x82421989dc8413 0x2b0a104c2e91106) (w 0x1682174c98f1262 0x1e02178c3e3092a 0x3f4491430180be 0x97444e42098412)))) (q (q (q (w 0xc126803904bb 0xc6c12e43039246 0xf5c44181551056 0x12f4181880b0006) (w 0x8244818923124e 0x266c0e9890e8413 0x111a0e9c7471146 0x2ee40e9425d8a9a)) (q (w 0x17642a6825d02ea 0x202c49180030a9a 0x6ca0e9c2090606 0xa5c53e420982fa) (w 0x74e0e9888284bb 0x220c0e9840f0379 0xbcc525852e837b 0xa5e1db8a5483a7))) (q (q (w 0x2b520eac28b03a9 0x24d4498859f03a2 0xbce2b1803883a3 0xc0e2df831d08f1) (w 0x1c0448c872d05d9 0xbfc08942ed86d2 0x1e318800685ff 0x190c07a8a750559)) (q (w 0x17c17a40f59126 0x9de13b879c85eb 0x1740b785e115a9 0x11d425e8643134e) (w 0x17c3ce405d890a 0x274c394861706ea 0x18cc01c854d0f16 0xc36003889b081e))))) (q (q (q (q (w 0x1bf43c887bb00b9 0x25143b984fb071e 0xc343d187ad13ea 0x221c44a8833021a) (w 0x121423a84bd0c86 0x12044468489102a 0xb3202ec09b113a 0x19f41c880350652)) (q (w 0x17201ac0e90276 0x13ec01a88330552 0x1f343798a1d0ee6 0x1a1457887cf0f92) (w 0x190c23a848503de 0x3cc04d889d097a 0xd644a80071136 0x13dc2a680210071))) (q (q (w 0x26c44e80351802 0x12f4003889b01e6 0x16141684021913e 0x5dc3158513024a) (w 0x226c319849104fe 0xd60ca8563000e 0x158c29c85bf04f5 0x1e8c4a28933032a)) (q (w 0x226c07e888d006a 0x4cc419405d800e 0x1e8c4a2805d02a2 0x26c44e8195006a) (w 0x226c07e888d01e6 0x22444358899000e 0x7240ad8814806b 0x221c44a839f1126)))) (q (q (q (w 0x227c003889b081e 0xc94448805d8bba 0x3cc04d889d1742 0x226c44f8021006a) (w 0x1e72092c86b000e 0xbc404481171572 0x144c50681a707d6 0x9b208bc5690c56)) (q (w 0x15a421e82c30606 0x18cc3d189451266 0x222c43581171156 0x224407e888d024a) (w 0x26c01080350bba 0x1c44d889f01e6 0x3a426789ea8267 0x43416e8833028a))) (q (q (w 0x4cc018879d0226 0x24cc40a849f0e06 0x22ac31987a30392 0x10f443581171126) (w 0xd42ee81251116 0x8444880fd111a 0x221c44a809b113a 0x3cc003889b113e)) (q (w 0xa7414d82ec8043 0x1a0c2f18481093a 0x1b4c1568abd1342 0xbac49a81d1128a) (w 0xe343d287a30f56 0x164c319814506d6 0x22ac28786430b7e 0x53444e89e91126)))))) (q (q (q (q (q (w 0xa1418c86950ad2 0x22344438895064a 0x22640ca888f0056 0x1bda018c0071136) (w 0x2a41c687630396 0x164c1568add10ba 0x221c44a864300a6 0x18cc3d289351262)) (q (w 0xd617180071136 0x224401a802d1139 0xd6003889b0a82 0xb453c8bb304ed) (w 0x144c2ae8509016a 0x150444880351126 0x89c4458899032a 0x223c015888d0062))) (q (q (w 0x1c44d889f0042 0xc42015c1950bca 0x2ecc52e879d0642 0xc62b181950422) (w 0xaa01ac60d05a1 0x21ac010888f0062 0x12f457082488043 0x272c07a84148057)) (q (w 0xa6434185bf141a 0x47412484811116 0xac4478005111a 0x190c31987a3128a) (w 0x21ac0ca80210fe6 0xae003889b113e 0x158c00083d305a1 0x5a4002888d113e)))) (q (q (q (w 0x1c44d83cd06e6 0x643580210fe6 0x11f421383a7102d 0xedc44987b70616) (w 0x1cec00088990a12 0x27ec31986170f5a 0x1444683730492 0x227414283cd1116)) (q (w 0x1fcc003889b0056 0x643581950042 0x1e7402d86d50205 0x2ee461d843f0642) (w 0x2244070886b032a 0x1601087f30002 0xc3c44c805d0c65 0x21ac01087f3023a))) (q (q (w 0x227444780011122 0x1c44d8005079a 0x89c16888c68003 0x4740b4837307a6) (w 0x1fcc43580010a9a 0x2844003889b0042 0x29ac5234001832a 0xe1451540058382)) (q (w 0x443540078a5e 0x86306867a8003 0x1214279836d0cc1 0x21b401a82448057) (w 0xd602f82088063 0x14e41380a5100d 0x232a02ec9b90f31 0xbfa052c8d7011a))))) (q (q (q (q (w 0x17ec51b40a98936 0x1db44c7827114a2 0x236a05ac48109fa 0x20e2070c9210612) (w 0x2ca07ac8450612 0x256c04b847b0c46 0x3fa059c44f02aa 0x1c5c07040ff8c46)) (q (w 0x1efc07f80010dba 0x206c05983f513de 0x113c46a83d702aa 0x278400481bd0902) (w 0x2ce4ad863112be 0x1aec31f857910e1 0x21fa07fc0b311aa 0x3fc18486a50e62))) (q (q (w 0x23fc01b887e821b 0x250c1608240822f 0x247c61388fe824b 0x3d40928001104e) (w 0x3840af814b02aa 0xc240598ae3021a 0x15f443f40b381fe 0x188c619863d11aa)) (q (w 0x25c540805281c3 0x240de8481020a 0x23fc47988e51242 0x3d62b289b280a7) (w 0x3fe0748b471089 0x23cc07f80f500a5 0x23dc0de88e880a7 0x3fe24083f481eb)))) (q (q (q (w 0x41606980c100ed 0x25aa086c6430ea1 0x236c26780e90156 0xfdc58c88391196) (w 0x15e431f850102a2 0x218431088c90c0e 0x274446d41258d76 0x23345a388391786)) (q (w 0x1884464848f024a 0x1aec13888610c1a 0x49442c88d8824b 0xa642618b50824b) (w 0x9e45bf82c911b6 0x2ac240806d02ca 0x1aec10882291192 0x15e455088d9119a))) (q (q (w 0x1b4310886080db 0x206c0ad81471072 0x1b643886bb024a 0xf1a092c4bd04a5) (w 0x1b603680390d76 0x190c2858bb103f1 0x120438b880d097a 0x1fec3fe80df037a)) (q (w 0x8441ef809f0ffe 0x1fe43f886bb006e 0x19ba01bc0b300da 0xdc00086bb0c46) (w 0x10dc2218052806f 0x188c10e80e10892 0x2cc01b880711aa 0x21fc2be818680a7))))))) (q (q (q (q (q (q (w 0x2448f81251242 0x2a5c43f406d8156 0x201c46a806d11ca 0x14c00080b3006e) (w 0x14e01b88d5022e 0x27c09a82c102ad 0x235402988f310fe 0x137c5c74037806e)) (q (w 0x1b625a8c4280a7 0x95a029c0531459 0x21fc46a80010ad2 0x2ce1128076813f) (w 0x27c43f811d0521 0x27e46a8037123a 0x92a06fc24d0001 0x15a439440e18aea))) (q (q (w 0x16f208ec05f022f 0x14fc01a82f50602 0x1afc01c82110af6 0x9741fd41258796) (w 0x4ce4ac82410492 0x49209ac2710fd5 0x2b2a09dc02d0862 0x834195414581fa)) (q (w 0x21d407e8872829b 0x1fec07e87fc82af 0x4ec08e815682cb 0x5441ac84ec823b) (w 0xd4c1ab811d039e 0x49208ec13b0d7e 0x23aa092c02d087a 0x16f20c3c8f901fa)))) (q (q (q (w 0x15ec3eb8301006a 0x55c35f802d0422 0x27c09d811d024a 0x207c07e881c806b) (w 0x2e6c07e822a823b 0x4ee2bd8256824b 0xbc41a283170da1 0x1be20abc43d05ee)) (q (w 0x41268157032a 0x15ec0af83cb0276 0x1afc01c82110fae 0x51424788dc8277) (w 0x1bbc49a80fb149e 0x190c34187cf0f8e 0x10404b81870532 0x281411c8b7f072e))) (q (q (w 0x54410881d903b6 0x47401680f50b22 0x16f204bc6bf02b6 0x93400080970896) (w 0x1f5c2df813b02ca 0x8442bd815f14ce 0x27c35f802d0072 0x5416a8344812f)) (q (w 0x2e422a83150026 0x115418a411d8862 0x4a09dc431157e 0x51621884551296) (w 0xf2c08e813b09a5 0xd404f8097028a 0x8342b0832a806b 0x1afc016815b0266))))) (q (q (q (q (w 0x67a01ac09f006a 0x87431780d512b2 0x1fe435f887101be 0x9343fc409782be) (w 0xd404b809e823b 0x87415780d4812f 0xb2446d8959091e 0x112c07688cf16fe)) (q (w 0x84406f802d11b2 0x1fe40ad881b10e2 0x25c464809f0d7e 0x111a01ac15f006a) (w 0x37e0eb80390ac6 0x130c5a8855908f5 0x20e414c82ab11b6 0x206c241814b0592))) (q (q (w 0xb5a06fc20d01be 0x1ca4188834100b6 0x37c01c8bb90ac6 0x9c413a405b88be) (w 0x27c0aa805a81bf 0x236202dc035119a 0xa6415d8a33177a 0x2c2c12486130c1a)) (q (w 0x206c3a1845f033a 0x52c41c84c302aa 0xf84078810281db 0x33431380a5085e) (w 0x3c461388d881e3 0x5160ce879681e3 0x20e4078874301da 0x3b60aa881b0296)))) (q (q (q (w 0x236425a854d1869 0xaac0da81990202 0x55440d80ed11b6 0x1b6c15d8aea81db) (w 0x2362067c21d019e 0xa6405289d71466 0x2744122824f11b6 0x441128bb900d6)) (q (w 0x33c00080ed001a 0x52c0aa815d1036 0xd4466809f006e 0x246201bc05b1192) (w 0x2eac000405b961e 0x1224464881b049a 0xa6432181f90902 0x236c15488390986))) (q (q (w 0x1f2c000406b8556 0x11c40fc824d0c82 0x1ad42d6828b0cf2 0x236c261806b11b2) (w 0xaa415582a71072 0x1ae14c82a112b2 0x1ad4172828700b9 0x102c19b811880bb)) (q (w 0x181c308846d04ca 0x18ac5c240a5825e 0x3b601b811c819f 0x3b4000823f10e1) (w 0x233401b87f900d6 0x201bc035013e 0x2c7c164406b8ab2 0x151c3aa816281db)))))) (q (q (q (q (q (w 0x1ca40ca8065067a 0xe42bd821b079e 0xdc01a89590b5a 0x2c9c154809f0d6a) (w 0xe5c01c40f1854e 0x46604f86b501e2 0x15845cc819b1699 0x27c01b8119164e)) (q (w 0x1c7414f403781e2 0x5f401c409f836e 0x159c344863881e3 0x7d45698b14823b) (w 0x5a43858567023a 0x4762b381951396 0x24ea097ca7502fd 0xe20abc645096e))) (q (q (w 0x4bc437411d823a 0x752097c593091e 0x5a41c3417d8556 0x47608e86bb0072) (w 0x5a600489410379 0xa0a02dc79300b5 0x25e20bfc0150026 0x2f243a081878b82)) (q (w 0x5e60bc87e28333 0x5fa097c551025d 0x5fa0cec499094a 0xbf4201417f878a) (w 0x69e1ab8628833f 0x2cd20d6c3a70359 0x1ad41ae41b58c0e 0x7262ba8880836f)))) (q (q (q (w 0x20b9c1730001 0x8a406c41cb847a 0x30e061800081b3 0x20e7c62f0001) (w 0x5ec00041d1843a 0x626114818882f7 0x20eac7a70001 0x2df400041d796f6)) (q (w 0x7d615b800083b7 0x37206bc0d70001 0x8a43d940dd8452 0x2fe05f80008413) (w 0x2045c08b0001 0x7ac00040d581aa 0x836151800083d7 0x204dc2290135))) (q (q (w 0x2bc00040d181a2 0x7ce0f98000815f 0x1caa000c05d0001 0x263c2a780cb0fde) (w 0x17e449787a51262 0x1a1c2e185c10d0a 0x16a02ec7a3128a 0x164c1c68abd056a)) (q (w 0x25143d289350c86 0x86e3d586d30f46 0x37a10ec5230071 0x167410d40df891e) (w 0x89e0e48a2a8437 0x67a0bfc3bf02fd 0x67e21483e10c56 0x8a624489370db9))))) (q (q (q (q (w 0x1a3a115c7030a75 0x6f211cc65309be 0x15a44f441bd8012 0x9c4586423d8632) (w 0x5546128828847f 0xa640af89010986 0x8944e88245124a 0x19d44914241917e)) (q (w 0xaec0d48c2703b2 0xfec21f89250582 0x28444e980c90c26 0x270c43681930142) (w 0x55448088291102 0x286120801102be 0x3261fd886d1101 0x19d429b82c10955))) (q (q (w 0x141c0c085b3036a 0xfe402282dd121a 0x13d4491876d131e 0x120c05884c3184e) (w 0x5f634f817c8303 0x5f40c9c0b51245 0x60449289d10c1a 0x1f941dc81551052)) (q (w 0x6060af890102ba 0xee40c0828b0325 0x554414815d0fca 0x284064815f1202) (w 0x15d40bd85328143 0x3560e780d48193 0xc20bdc2d30071 0xbdc01c80db12b2)))) (q (q (q (w 0x36e10880388063 0x14a4134822f0395 0x89c07484bf0c2e 0x2d243bb86ef01f6) (w 0x18ac45c88f501d2 0x11c40bd880905ee 0x240401884a91246 0x34c4084181893e)) (q (w 0x129c0c041938182 0x15402f88bf0102 0x51c42380410072 0x144c11340558326) (w 0x60601882f70c56 0x19c433681a5046d 0x20441f284030072 0x285c297802703b2))) (q (q (w 0x64e17b862b0392 0x6840d185b303bd 0x21b412380f7164e 0x9401c806300ea) (w 0x64c30b86151292 0x14ca031c0550302 0xe41c2857508a6 0xbdc31583e50806)) (q (w 0x17e02f803880eb 0x18c03a80f79022 0x68425582f880c7 0x29b203acb330552) (w 0x3a425f80fb0dd6 0xe43fa8075108e 0x1040bd88090146 0x10ac47a80551052)))))))) (q (q (q (q (q (q (w 0x2474031843d1202 0x75444040558062 0x17c40880550186 0x144c2ad800680ab) (w 0x2c0e88984800f 0xcfc05740638022 0x7d408988c307ca 0xc417b806301ae)) (q (w 0x7ac1be839a80c7 0x220401882f70192 0x15417b81c9068e 0xe141cd406380c6) (w 0x22042ba80c903d6 0x15401882f700c6 0x5fc0e4834c80c7 0xbdc480843d05e2))) (q (q (w 0xe203ac0550062 0x1a057c055022e 0x1e01882f70c56 0x30e32184bd1275) (w 0x32649d85fb132d 0x2b9c00c8ab901f1 0x144c45e862b02da 0x2e0a06bc6410616)) (q (w 0x1dac334882104e2 0x35c3ab8933126a 0xe206bc91d1246 0x208404140f9841e) (w 0x35c33087bf0ee6 0x12ec25f8351108e 0x55c06189250192 0x248c48e8915117a)))) (q (q (q (w 0x2202041c30b1012 0x20403b80d3059e 0xc7404184891052 0x14bc1b381d30b22) (w 0x18ac289855b1456 0x248c018805505ee 0x1c04388f500c6 0x262a003c17b00ea)) (q (w 0x7fc01c40558986 0x1d626a87c480c7 0x1fe2040c90f0071 0x202408f80838a82) (w 0x19ec40386b10c22 0x189459380470cf2 0x1ff445c87f88187 0x2022064c08d0a82))) (q (q (w 0x1ffc06480d7823a 0xa5457c40c9805a 0x11c406488070d6a 0x1ffc2618b270186) (w 0xaac4068299005a 0x16cc15382a90fda 0xb0433c40c392b2 0x5dc01c40c98b66)) (q (w 0x4ac15e81df0227 0x2c9c4ac85b30192 0x82444440c9854e 0xa643fd80c90fd6) (w 0x203401687ff0986 0x34415487ed0556 0x145c3f840c38186 0x1f244fa86330a9a))))) (q (q (q (q (w 0x32630786410d0a 0x4b40ef81770fe1 0xafc40480c90cf6 0xa9c59382990d62) (w 0x203401687ff0986 0x189415487ed0556 0x32606189590b66 0x190401681f90ffd)) (q (w 0x324075867508e2 0x130c1538b270532 0xaac406802d0ffe 0x16cc31282a90fda) (w 0x28843fe40c992b2 0x2b8c0bb880907aa 0x10041ff86d10a6e 0x183c308864f094a))) (q (q (w 0x16cc31286750cf2 0x28840ce411781ba 0x1fe41f0842b010e 0x201c04685410ffa) (w 0x45c35886b51012 0x34406180c901ba 0x1fb4155880d12b2 0x1ffc1538b270552)) (q (w 0x2ddc0414087805a 0x201c041c08d0ffa 0x1740b581da8187 0x251402a820b0196) (w 0x7dc3d287a31262 0x200c01e880713ca 0xb43ff88010986 0x464238808e80ab)))) (q (q (q (w 0x130c02a85dd036e 0x1fec406802d0ffe 0x6da02ac0d71002 0x2dac06187ad015a) (w 0x1ffc261811d1012 0xda02ec801005a 0xb43ff880d0106 0x20244ae8ae28107)) (q (w 0xfb4406805d0106 0xa64593808700aa 0x1fb44ac82a70556 0x177c06c40558552) (w 0x18340e882250512 0x126c01c815b06e6 0xf8422a8a210da2 0x74406a405d8852))) (q (q (w 0x20c0ad81348107 0x2dac04b8add0072 0x1f1c3e4893513ea 0xa6402e87fd166e) (w 0x190c15487ed12b2 0x202c155880d1002 0x17cc3fc405d80aa 0x2bc44008553032a)) (q (w 0x1ffc26182a1060e 0xa6415487ed00ba 0xaac40680551016 0x17608e88090072) (w 0x1fc2041c4c70071 0x18ac28980830716 0xaac4ac82a700ba 0x12042618bba80bb)))))) (q (q (q (q (w 0x154405805d0ff6 0xaac40682a90fda 0x115436840838532 0x2e42998383010f) (w 0xc1c0bb857503be 0x16d4043408f8862 0xe42ba808f0172 0x10c404987eb04f2)) (q (w 0x38401c40879016 0x12d452989af0ef6 0xd2043c431010e 0x20240b280870bba) (w 0x21e3fd8325051e 0x24d40ad823f0fd5 0x23e32186830f8e 0x23c2df821f0bdd))) (q (q (w 0x202c35f8b3f0b52 0xaac406805501a2 0x1fec14c82a112b2 0x23e04187ff00ba) (w 0x6c3cd83ef0cc9 0x2dc392821904d6 0x1bf43a089190bc2 0x122c12c868300b6)) (q (w 0x263c49a89450e76 0x1e8c3d684d10992 0x15545d08af10f4a 0xf407e808f100e) (w 0x70c15487ed1006 0x145440587fb0c86 0x20c3ff80870ff2 0x203402a805d01a2)))) (w 0xa9c15089590556 0xdc0d70532 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139104395952180),(1,66527433515093),(2,9408938480159857950892),(3,9298276031765579112568),(4,16979255381),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,125906900418584),(14,139104396026033),(16,9335178530961013309619),(17,9372026980913537990822),(21,114860939934234693262360653),(22,2072801),(23,8449599695888791535749),(24,132506520821961),(25,604181237950603191449312477208),(26,123703179214920),(27,139096342003784),(28,168),(30,548888),(33,139104864944248),(34,12544240884268099248148),(35,1139544862318362798),(36,118761685950599),(38,1148550411701731526),(41,42374254137046760656881509012809678996),(42,139101039951896),(43,77078245336349749439611014),(46,117110807396376),(47,13490004101),(48,10268844169),(49,1450159),(51,563003285842878486),(53,52),(54,8227792849610486751261),(55,386578382959305066761281567924922548912145),(56,127558718202031),(58,74961702855361106359713912),(59,131951194325124),(60,77380587593334832353484976),(62,14647012049144898576388),(64,2089132),(68,127558517072007),(69,95668518682676),(70,139102516093015),(72,127553147814020),(74,1044931881714614408),(76,76473561187226684671819976),(77,139098422173749),(78,59157582676319694354885823030704128004),(79,3910993502291873857566),(80,74959046060272253382598687),(82,41709335863394957651673430663833485452),(84,8302007727800557142149),(87,1117018615965098104),(89,131953408917636),(90,4612122914325856165917),(93,34156213174255431157792848),(95,5608481308422950846488),(98,9335034403677772824780),(99,127558517186695),(103,8449599695888791928980),(108,5756068780064155664437),(109,1974449),(111,37783396443444093468778516),(113,1139547059529613432),(114,1409183),(115,2089095),(117,9445872502353861918877),(118,1153061708514181308),(119,1148541614467653830),(120,15369281669),(122,138552828133500),(123,1117003218305491064),(124,1450129),(126,123703179010133),(127,12544348973407935283220),(128,17114734824),(130,1080981019094589574),(134,4686036004055584063548),(135,1148550411231936681),(136,120407060545683),(137,15369347237),(138,9408857399971791863974),(141,105015374389413),(142,249),(146,68010121097625910757654649),(151,37783101282028116576018457),(152,8892303531561723658376),(153,140754401198236),(155,15638241481),(156,3189150858733464753756798055739965689200615446),(157,1013428127350202515),(158,76776087803544670194516123),(159,1148557009576755357),(160,7969898743641104498820),(162,2105479),(166,9445818460806594502829),(179,10537345054),(180,1531277205459083284),(183,115465919361883271978532942),(184,1315106069726666756),(185,95119098552372),(188,8855337954478413062225),(189,125908377215129),(190,140204713083053),(193,1153060607593390253),(194,1433772),(195,38387564173825980926386238),(196,1026915284114505781),(198,1949925),(199,1720444885033271343),(204,65799361937179488462671738836804452414),(206,1139542661952872654),(207,69219305198682468769243342),(211,77380587606847829990670555),(214,131957436178623),(219,139104395952301),(221,123709488275615),(222,8322211925),(224,12483674284),(226,114861087508177387602190381),(227,15237582624165011775561),(232,1466420),(235,16979755060),(238,131957302001805),(241,1720444884831576111),(243,1139543212245459132),(244,124825649438156246720233486),(246,190),(247,63),(248,140204713058517),(249,37783396429933295929032733),(252,4686022487209388245054),(254,436896997912944662),(256,37782326446705681499455508),(257,1116994974048518160),(258,126034354072506568654004260),(262,9335151512108605366324),(265,119998505593084561550655492),(266,96768164659336),(269,567653630469602260047068508300723681247285),(270,17047617765),(271,16175145189),(272,16175145161),(276,38388006895683749955411997),(277,5030582340612753309935096401281144),(280,968354193227153503),(283,140750106263724),(284,1153061708313092311),(285,13490004103),(286,130856313757865),(287,14020088513048594522141),(295,968391028141875336),(296,1876166),(298,4612172460519632535612),(303,1148545463496663247),(304,8855337962175598501918),(305,1908965),(307,1144046262788145329),(313,140204511731934),(316,12685000861),(318,12987079847173117173777),(320,1540281106178498585),(329,118207835963539),(331,4464621029776719315017),(338,13490069641),(342,14020097521898996146268),(344,1585336894332993567),(345,1144037465621373086),(346,945897415875457571913424764975),(348,14161526950),(354,8191327264453851922564),(357,125908511432870),(362,108311694327940),(363,109411205955716),(364,116008275722372),(365,124804368744580),(372,126034354072502719557697556),(375,9150485859658302169097),(377,1974505),(386,1026932878649892996),(406,5608467797629438206005),(421,945889561510283569497526427710),(423,16980582641),(426,112709740839044),(429,113809252466820),(431,9372026963314640625769),(432,120406322233476),(434,118210990121107),(440,15571108038),(444,9003056068993060839629),(447,127554490015879),(452,1153060609606721693),(474,37783101282034714921213988),(488,954846692007116853),(499,9150274177280133275733),(500,31435650401709160040374280),(509,1425580),(525,1711436584052219964),(558,15238055531265628315735),(559,172),(560,124826092304153396034289690),(569,131405532577964),(574,74962256325244460224544966),(582,1720466325644230707),(585,136349978918942),(587,1049464617057697924),(598,2072765),(599,1135030266232471708),(613,115465033918169381509677135),(614,1908937),(624,1139547611097391305),(626,1458351),(639,3910970979345934680080),(642,972895726811005060),(648,140202833797333),(662,10268778629),(672,4686017992406055067679),(687,16712106225),(704,1153060608063275196),(707,285879952189649323800356369704677015495351146732011564),(708,73752777022235678772707524),(715,9150666049822886010953),(751,9003002018649834406021),(797,15385147560759206117436),(805,106394622611933831067607132),(828,1153060608667254972),(864,1751936540138848260),(865,99136086640974748669124625),(866,1751958533056086060),(869,1153060608667197597),(870,981897982156275784),(871,76774685463627768840069212),(872,981897982155882520),(873,3481969),(876,3547445),(878,14020097521897922011165),(879,14352044320389790793794),(881,17181958319),(888,3547421),(889,3547423),(894,14942340130748496445506),(897,8117540287063193264261),(904,9445818464106941358256),(923,3449161),(927,1026900988382969956),(928,14610298737421724516418),(929,900800198816596040),(930,954843394345042004),(931,1134987379439861884),(944,1143994578694602878),(953,3514721),(956,963850593599782998),(957,684627416702812184),(967,1008886589873487968),(971,2105510),(976,657604719426961424),(994,1117012568181407864),(1005,1585336894333091871),(1018,1117003217701371920),(1035,1144046262788145343),(1040,1585329197751697425),(1057,136349710483484),(1070,107599010140684363212816420),(1073,118211594494105),(1074,37783101282034714921214012),(1079,102762421323924269040902169),(1106,130857454837935),(1113,9371972920119112179817),(1115,1080989268317249641),(1119,1116972980930379896),(1164,262470492037476332793191841836),(1172,1720444885033271358),(1176,3416421),(1177,3383639),(1178,3416445),(1179,1715924790651093072),(1180,37783433354953239219109968),(1181,4612235516962065334364),(1182,140204712829085),(1183,13577312604388730724423),(1186,3383679),(1190,42540427918933105754469548990692835390),(1191,314474553079800153584981114928),(1196,1564844),(1204,1153061708312854694),(1208,99136086640974748803276808),(1209,10268442654),(1212,4685968444013859700798),(1213,977398225181523992),(1216,544997683829129289),(1223,3416405),(1225,9335137996365948010692),(1232,1720444885033402462),(1234,3449173),(1235,14093884498193632993367),(1237,7047228262035711836252),(1242,2089205),(1244,9445872508951536042172),(1245,1153060608666992819),(1246,139104663568468),(1248,167),(1249,11946762375),(1251,968384434159108228),(1255,136349710483552),(1256,2089138),(1259,1144031963700273247),(1260,1556627),(1261,9335025395928627650708),(1266,8855464059666629992472),(1267,72845750530553640209686664),(1271,3514709),(1273,117658012614742),(1277,1728678),(1290,8560320698775009263749),(1295,3137879),(1296,118761685926095),(1298,31435650401713008532832264),(1309,1076477972109123721),(1316,3514711),(1320,12544222866021097578525),(1322,544992736026787920),(1325,127558718374054),(1327,1585329197751697481),(1334,1585329197751713809),(1340,16443228326),(1341,106390158108042179981795401),(1347,963883583378350217),(1354,37783433354950489835978772),(1356,13423140936),(1363,900799097895395409),(1368,1585320401457291293),(1376,14020088513050473963612),(1378,9445872513900143747292),(1379,140204511600855),(1384,255),(1390,14020088513050473963580),(1397,12752142511),(1401,17114218662),(1403,123709958054101),(1407,73753035317191151377784965),(1413,1458311),(1415,1711436585125765173),(1420,140754603163870),(1424,9371648620262064889941),(1427,16980091054),(1431,559608745709953851355422130238),(1433,1360031),(1441,118761685925983),(1448,38386973864503724162400276),(1455,14020097521898996146236),(1457,1711436584052031547),(1461,206716307021897),(1462,228706539577417),(1467,14430150857),(1474,9003002018100078477460),(1475,108312969494662),(1486,140750106263727),(1487,31435650401713008532815880),(1489,972895731106521223),(1492,1071980970558218406),(1497,1360019),(1505,4686035998008135876639),(1507,72846340934460285912645768),(1513,111225787599528250737033264),(1531,1067478469435760772),(1537,1585320401457192977),(1555,4686035998005518393373),(1558,1556615),(1568,30528956027997586645917716),(1569,4464580493531580899357),(1571,118761685926023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2550303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x56c3f5823f03e5 0x154c31987a5126a 0xd63fd85dd006a 0x8f202dc21b0f49) (w 0x20e32186830b7e 0x200c01e805b0c65 0x1ed44a28082807b 0x123c0f98ac10ff2)) (q (w 0x5cc4e1808b017e 0xf401c81d10c86 0x1ff401a880713ca 0x190c08e880901fa) (w 0x7e201ac8010ff6 0xd43ff84c30902 0x190c02e87fb0036 0x20343f680551016))) (q (q (w 0xaac15382a912b2 0x43c01c401b8532 0x6cc01c403589b2 0x1460288038807b) (w 0x5e202ac1970071 0x120c40d405b954e 0x64401c405d9192 0x21e26182288107)) (q (w 0x22e13884890cd1 0x23e1278c470a09 0x502049c1af0071 0x279a04bc43906ca) (w 0x2b603b82d505ae 0x138c12f860f04e5 0x2e62728046816f 0x2b205fc56f1325)))) (q (q (q (w 0x1da056c0650872 0xe2061c74703e2 0xffc16240c9841a 0x32427581d70002) (w 0xd841ad8077049a 0x1de4061802d0c4e 0x1da000c747011a 0x43e286270abe)) (q (w 0x1d1c1aa835b06c2 0x1de421785048003 0x1b4408e88bf011a 0xd541b0835b0002) (w 0x2b401c40018e8e 0xd541b08001018a 0x22fc196874706b6 0x31403b86cd09c2))) (q (q (w 0xd6c1aa874706c2 0x2fc39f40ad8002 0xb6c03b85530072 0x1b400b40bf85aa) (w 0xb6416b8155084e 0xd8400080c50e8a 0x2fc1ad83550e8e 0x9343688747015a)) (q (w 0x61ad835506c2 0x1d1c000802d0f1d 0x41a787c48003 0xd543a3836100ee) (w 0x189404c400186b6 0x26608e847c80db 0xe2056c2070071 0x19401c40bf82ea))))) (q (q (q (q (w 0x16602c803880cb 0xe2027c04f0071 0x6c401c40c38356 0x31621a85048073) (w 0xe2000c00100d5 0x125c04840c981b6 0x10e403283488123 0x346126806a8197)) (q (w 0x1d0c11080cb0ef6 0x35616b807705aa 0x35e22280650261 0x376138848904a9) (w 0xee406e8155002d 0x1843d0815f0f1e 0x27042c880db0072 0x18ac10f87430a5e))) (q (q (w 0xb6c16a80770062 0x13403b40178002 0x1de2026c2d705b6 0x16fc4d386810462) (w 0x190c16b82db0a86 0x2dac3d189450002 0x1dc179804d0ec2 0x1e3a00bc0170e7e)) (q (w 0x35c3a1801702be 0x1ac16a807705ae 0x1e3c0628124802f 0x18ec1198044809b) (w 0xb8c240898f040a 0x24439f855316da 0xdc2000c00101aa 0x43bc80030a9a)))) (q (q (q (w 0x1ac00b874505b6 0xd841ad804d05ae 0x22fa000c01706aa 0x60008017823a) (w 0x7b2022c017065a 0x34400b404d8552 0x2ecc030c0010ef6 0x242062c0270123)) (q (w 0x2fc4ac40918a5a 0xfa068c0930486 0x154030403f80fe 0x35610f85f080ff) (w 0x8aa03ac4d700e9 0x12a421589db1746 0xf842c440d787c2 0x1f94177897081bb))) (q (q (w 0x28ec01c40e191ae 0x22dc52d8071114a 0x7b207ec19b0a9a 0xd2a087c24d0036) (w 0x92412382990c2e 0x45e4a289331382 0x155408cc6330f46 0x144c011411f899e)) (q (w 0x4642a688b701fa 0x19fc267811f1532 0x25ca07ec40f0bba 0x3f4130811913ae) (w 0x43c20785dd0cfe 0x47e07880c281fb 0x23a092c0bf0429 0x2f4030408f80a2)))))) (q (q (q (q (q (w 0x144c0788a14825b 0x2c047413184c6 0x88c068408f87c2 0x2b403181890382) (w 0x13344e080390126 0x218c4e089fa81a3 0x5064e08090826b 0x924123811b0071)) (q (w 0x133c2a681188237 0xaa4056883f0072 0x24044e0824908be 0x1440484119823a) (w 0xe2048c9c10232 0x274201cc9c105e6 0x14b40924119844a 0x8940028061015a))) (q (q (w 0x270430686170c32 0x15a092c9d101ce 0x185c08a8545099a 0x6e40df85d70c26) (w 0x4944e880e71382 0x241420780578556 0x46c04940918122 0x3b615580ec822b)) (q (w 0x322092c16b0429 0x55e11d822100aa 0x5962e8808312d1 0x1e44dc81e700d9) (w 0x1440a0406d8b4a 0x1b203cc0db0072 0x20200ec01d0aae 0x5b6313806d82fa)))) (q (q (q (w 0x3c009801500c1 0x4e18c80ee801f 0x56028852d0089 0x14608d80bf00fd) (w 0x37a03fc09111d9 0x59413c40df8162 0x5a2076c2ab01da 0x106c07f40ef845e)) (q (w 0x3fe240898f126a 0x46e07c82a50079 0x31c4e081410229 0x25a08ac2630a26) (w 0x133403280cb05f6 0x25e16580550632 0xae430b817d0009 0x27044e886e314f2))) (q (q (w 0x3a002c69f0556 0x17243548239016e 0x27443098ac6816f 0x201c2aa87f88197) (w 0xbcc38880b682cb 0x2de06d86a90b92 0x1da0b4c26b16c5 0xf202cc04f00b2)) (q (w 0x1de02f813701e2 0x20b9c0d3005d 0x27640224001819a 0x33659088ea808b) (w 0x185c21383a70a95 0xc7c4e0824713f6 0x2484066829682eb 0x54c02d40cd95a2))))) (q (q (q (q (w 0x2b440aa880c82a7 0x59e261816682ef 0x51c3f641799302 0x2604261817902fb) (w 0x13441d417982ee 0x130c0a1884482ff 0x50e5688921100e 0x50c0a9c15309f5)) (q (w 0x201c31987ad0ee6 0x236a0a1c24d02f2 0x1dcc0a98ad102ce 0x9343fc86330f5a) (w 0x13440741438286 0xedc2618a550906 0x2604261817f1302 0x16c0a4884482a7))) (q (q (w 0x209c2418a550fb6 0x1dcc0a988e5100e 0x50c06686330f5a 0x52441c40cd849a) (w 0x310c52a84c300b6 0x93440d805d0ff2 0x50c06688c911b6 0x2ecc00a405b95a2)) (q (w 0x17617989c10192 0x5dc261816702f9 0x5540ac87d0819b 0x1dcc06684fb0772) (w 0x33612686330f5a 0x33412681550ff1 0x2b4403c880c819b 0x1fac0a5880e80f3)))) (q (q (q (w 0x1dcc26184fd0906 0x1f520a1c6330f5a 0x526261814b02ba 0x5243f6814f0fa1) (w 0x1e426181430772 0x1f4a03cc05b019a 0x2ac41dc87eb02ba 0x1eb43b9807909f6)) (q (w 0x1e612680cd0c66 0x23ac261814b1075 0x5743f0414395a2 0x1dcc0a184fb0772) (w 0x1e41e886330f5a 0x37c01b88d880f3 0x33403c88c91036 0x2c9a01bc05b0bba))) (q (q (w 0x314061405b8106 0x30b406d89c10072 0x22da00dc01b02ca 0x153400d805d022a) (w 0x61a00dc24d006e 0x184c01040378982 0x174c1bc800e8043 0x3e2fb85ef0c1e)) (q (w 0xf8405e8c47002d 0x3c457f809480f3 0x31c011801700e2 0x270431282630a26) (w 0x2b142d2800e80e3 0xb8c0258b9e801f 0x2560318b9c8097 0x7740528b0b0209))))))) (q (q (q (q (q (q (w 0x35c04a80b901d6 0x11c436583890c26 0x2eca052c28d0c4e 0x33603880b99382) (w 0xbe082802f00c1 0x4633f801100e1 0x11c400880b9005d 0xbba008c0a50d6a)) (q (w 0x2e1416e8b9f02b2 0x165c2618145020a 0x51c46b8847076e 0x1ad448e801101ae) (w 0x189c4808471014a 0x87c327800e8023 0x1ad402380db158a 0x19fc3138471019a))) (q (q (w 0x1f144e08ba8801f 0x7042f181830b7e 0x160404a86510b22 0x24740d386770cf2) (w 0x1c615887710da6 0x70c2e1807d0271 0x256401b89790332 0x130c00c82490532)) (q (w 0x6615887770de6 0x91c5c28bf70041 0x2ddc313801901b2 0x211c4e084ad1766) (w 0x2ddc46b83b7009a 0x22f448a8471123a 0x20a44808477090e 0x474404800f0022)))) (q (q (q (w 0x6dc0c28046801f 0x3e3138471001e 0x474007816d1249 0x4633f80cc801f) (w 0x49200cc4c30925 0x10407c82e91382 0x13ec5cf87e50eda 0x165c1db82e30096)) (q (w 0x3da010c90d123a 0x12e06880379766 0x8446b807d9382 0x4400c80218156) (w 0x239c24188291012 0x4608e8901001e 0x6dc14680db046d 0x20a423880110d6a))) (q (q (w 0x240400788e70906 0x26d409f4011823a 0x249423884831052 0x240400788e70022) (w 0x31c017400f823a 0x262008c2630a26 0x2ec185850f0b7e 0x8b42cb8a250a3e)) (q (w 0x164c5af88d705de 0x2ecc008890d00fa 0x1db449889351382 0x1f9426183bd04fa) (w 0x11c40a38159108e 0x1224414848111ce 0x3c4048923123a 0x20a2008c11d1202))))) (q (q (q (q (w 0x32200cc4890032 0x5a017c0550076 0x5cc10f802f0172 0x30c08989588077) (w 0x352052c055185a 0x1f1429383a7073a 0xa4c08880cf027a 0x29400b80c1044a)) (q (w 0x5cc01d84270566 0x51c1f0862b043e 0xbbc1f4401781b6 0x30a01dc8d70fca) (w 0xbcc4e08039004e 0x56401d40a581b6 0x109c185802f0a9a 0xbe1f080a500c2))) (q (q (w 0x10ac38189c7083d 0x2cba017c3e1005e 0x10740ac87e50772 0xa6430686170806) (w 0xc1402a8c2d048e 0xf8446b80a500c2 0x55c0304055805e 0xacc02a842b0e06)) (q (w 0x24040a3867f005e 0x19fc47380170172 0x122441484710032 0x5e48089230902) (w 0x4200cc42b0e05 0x4740078809002e 0x2e1c01482148023 0x183458c8b85058e)))) (q (q (q (w 0x344e889c10c26 0x2e25a80d30016 0x24fc0fd80850075 0x71436289190e0e) (w 0x1b4c5878bd303ca 0x1db43b88931126a 0x245400580bb09f6 0x11d42428809117a)) (q (w 0x24342c98011124a 0x235c2cb891d076e 0x122441481730032 0x3c491848111ce) (w 0x2e238811d1202 0x3607382ab0089 0x47400889250016 0x5e35480ec8017))) (q (q (w 0x248c24488290016 0x444928901001e 0x2bdc473400b823a 0xb44918829091e) (w 0x135c0cf400f8016 0x99c08f401189aa 0x2ecc2a2831f00c2 0x144c4e08371018e)) (q (w 0x11c4008800e8033 0x248c414848f11ce 0x852008c00b005a 0x2a44ac8025015a) (w 0x124030816b0492 0x27042468bb3046a 0x251400784b500ea 0x2b743e087b50db2)))))) (q (q (q (q (q (w 0x239c2148011121a 0x20a424780a304e2 0x248c48e89250c86 0x46404800b005a) (w 0x4200cc2630031 0x239a008c00b02b6 0x248c414848f0a22 0x440ad800b005a)) (q (w 0x56c00740118016 0x256453c400f8016 0x16bc1c080dd1382 0x123c47382f30bee) (w 0xb449184711052 0x1d41e480db0d7e 0x56c0058011001e 0x4b2005c11d0016))) (q (q (w 0x25ec01985df011e 0x103c47389bd07c2 0x11c41f3800f81e6 0x4649189010016) (w 0x240400884891085 0x474005815f0016 0x463cb80708017 0x8540b5823504d2)) (q (w 0x28c0b180f900b2 0x1b642cb83b71766 0x130c24689bd0eee 0x263c437804d108e) (w 0x2704492890d0eda 0x235c52f876b128a 0x20a400580cd00fa 0x2404002891d1012)))) (q (q (q (w 0x185c0d68098804b 0xc2c21382470492 0x235c2cb891d01c2 0x1f43b9864a8053) (w 0x19fc36e80190f7e 0x235a017c91d0016 0x4c4486807d10ca 0x85201dc00b0067)) (q (w 0x5ac46b87f50406 0x2d410083b7077a 0x34111803b11ce 0x9c4017892515e6) (w 0x2c4e080251246 0x20a40518901123a 0x11cc2a540259012 0x256412186170446))) (q (q (w 0x2fc01f80608077 0x3e402c82150076 0x297c3b787370052 0x3345d9807d11ae) (w 0x5b40ce831f1382 0xa648e800b07c2 0x1f446b83b71881 0x239c00280cd121a)) (q (w 0x240448e800b0052 0x9440488290146 0x2494019800c800b 0x12bc4918271005e) (w 0x2c4148025000a 0x42002c91d1202 0x211c4e080cd0b2e 0x35c46b804d076e))))) (q (q (q (q (w 0x189c49e84a9124a 0x46146891d1202 0x19fc26180190041 0x239c0218147108e) (w 0x1448088090022 0x24342c9893a8023 0x249400c86430986 0x8b41da4021923a)) (q (w 0x243403e88d710ca 0x2bfc04940258016 0x185c012826301e2 0x3415589d114f2) (w 0x270448e800b0042 0x444918147108e 0xb22002c901000a 0x1ad4154824900b6))) (q (q (w 0x312006c00501b6 0xe40618163009e 0x3417980db1382 0x85c585400d800a) (w 0x30c0b580c5046a 0x1f0436c89c10072 0x3449182710dba 0x28c05b82f3124a)) (q (w 0x36c48088091052 0x2c2c030400d800a 0x26ec0ef8293017e 0x16b4094812b024e) (w 0x1ad41648959036e 0x3400280db051a 0x1cc05f81de8023 0x20c11283fb00c2)))) (q (q (q (w 0x866168249048a 0x24e413485911356 0x36c26186431786 0x1f941dc8147108e) (w 0x9646b8017124a 0x239c5a882990041 0x36c012807d0062 0x190c49d859102b2)) (q (w 0x24945e182690986 0x2c0a38847002e 0x211c0058bc3045e 0x248c00b8925028e) (w 0x2404002800d0022 0x142888018800b 0x170c2e0806e801b 0x1f92008c3bb0bc6))) (q (q (w 0x22f448a801102c2 0x211c3de86d311ae 0x1bc440480a30376 0x24742c986690f82) (w 0x14016892304e2 0x32c49240118016 0x3448685970022 0x36002882911ae)) (q (w 0x4bc48680cb0031 0xb44918829123a 0x202400688e7000a 0x36002815b11ae) (w 0x1f2008c0130009 0x3600680110032 0x140c2d782f30bed 0x10a4210813300ea)))))))) (q (q (q (q (q (q (w 0xb406d86bf07c2 0x46002800d02b6 0x78c03d85c503d1 0x1b0436f818b053a) (w 0x87c37a80c30d8a 0x7c0e6817105be 0x8041fc890d02d6 0x41c00888e710de)) (q (w 0x48409181090216 0x25144d28151108e 0x1f043da87bb0de2 0x22f448a800b0cca) (w 0x202405188d701b6 0x340ad882904e2 0x1401689230c86 0x4401a89248023))) (q (q (w 0x2f1a008c00d000a 0x18402f803d170e 0x53409940138442 0x56c0ab80130276) (w 0x36c00884310442 0x1400686bf005a 0x25ec1f08a20800b 0x3c0ce840f01e6)) (q (w 0x211a006c00511ce 0x14050800f8296 0x14a006c8d7001a 0xf84315813100f2) (w 0x4620780f312f6 0x1efc3b98b4309f1 0x4448685930116 0x52c4238087124a)))) (q (q (q (w 0x2c20783e112f6 0xedc414800501e6 0x2474480892311ae 0x2c05a88e68017) (w 0x248c41488d7076e 0x2e48e8901001a 0x2c002809700f9 0x2c0af80048017)) (q (w 0x2c02e80048017 0x1608e800502aa 0x45c3f2876b14d9 0x248c244882902b2) (w 0x249448e84bd0136 0x382005c00511ea 0x16fc0ac80990616 0x27452487cd1342))) (q (q (w 0x217428f82e70a1e 0x2b74138822d1052 0x45c3da87330efa 0x2ccc42380e9099e) (w 0x202400288f5122a 0x235c2cb89250c86 0x248c48e890d0b26 0x240410e89c1005a)) (q (w 0x248a005c00b001b 0x4600288f50136 0x18c57580770165 0x144c0448023054e) (w 0x12c009c9c1099a 0x2432005c00b1382 0x29ec0064017843a 0x190c33287bf0ee6))))) (q (q (q (q (w 0x247400589250022 0x3600288f511ae 0x25140e386d30b0d 0x164c56087b50f7a) (w 0x245445e80170aa2 0x190c48e800b11ea 0x9ac00288d7124a 0x7e008800d04de)) (q (w 0x253c15a86c309fd 0x874486859705c2 0x1ef44a287370da6 0xecc33087b50f76) (w 0x2c48a801f0b32 0x235c4928643123a 0x34137826b1012 0x1c03e400d8022))) (q (q (w 0x270401140078cb2 0x132c0b4891903c2 0x25143df85130ab6 0x1d244f7890d1266) (w 0x2a541fa85930b36 0x1c47380ab07ae 0x23d44048915117a 0x190c48e800b000a)) (q (w 0x4200fc9250022 0x2a52003c00d000e 0x1c47380ab07ae 0x23d4006801f0b32) (w 0x24740058809000a 0x1e49280110c86 0x211c04f81c301c9 0xa04494818f04b6)))) (q (q (q (w 0x1ed4499894508c2 0xf742628643122a 0x5a006c00511ea 0x2c404800d055a) (w 0x1c4928011123a 0x287c0b7400795a2 0x1d0405387910426 0x1dac01580fb0dfa)) (q (w 0x7f403387b50dce 0x2494020864308ba 0xbcc4e08ad10072 0x177448a88bd01b6) (w 0x12fc40480e9000e 0x248c46b804d108e 0x2e00288f50136 0x36c4e080370071))) (q (q (w 0x2e005800d800e 0x30c013837f00d1 0xbcc4e0803902c2 0x2c480800701b6) (w 0x45c3b54007801a 0x3625f800e8017 0x24da007c06501a1 0x1f94244808b077a)) (q (w 0x1c0aa815d1052 0x24344238593097e 0x23d400380af0296 0x4dc4864011800a) (w 0x22c3f285930236 0x1db40b587bf1042 0x294407f820113de 0x1447a83d70162)))))) (q (q (q (q (q (w 0x4600888e70902 0x5e4928c271051 0x6f449189bd00d9 0x45c3b584fa803f) (w 0x8646b891d076e 0x5743f2800b1805 0x1c006801f124a 0x2e00288f511ae)) (q (w 0xa6448685930219 0x2b440f6821d124a 0x211c25f805d123a 0x1447a800b009a) (w 0x2bc068400b800e 0x194002892301c6 0x44421400d800e 0x1a008c00d000e))) (q (q (w 0x144040401f8296 0x211c0aa80170232 0x36c110803d003e 0x1940068011123a) (w 0x82005c0070016 0x4647a8925097a 0x256402385ad1299 0x1ad416480950532)) (q (w 0x12f449181bd137a 0x9c4421401781b6 0x1c0088017003f 0x23d4492800b04d2) (w 0x15c0034011800a 0x7c00680050022 0x2002c0070016 0x144e74001817a)))) (q (q (q (w 0x43c002c11d000e 0x31c30b8b0a800f 0x36c06480c3018a 0x40447c89c105e6) (w 0x154c477400b85e6 0x27cc003400d9196 0x5e02e80068023 0x23fa00fc15f000d)) (q (w 0x86003801f00ba 0x85419080bf00c1 0x205c00a80ad0132 0x9245d9845f0c2e) (w 0x270409a8175048e 0x4400ac00715a2 0x1fa008c0210bba 0x1c008801f022a))) (q (q (w 0x1c0af80908023 0x8602e88e4803f 0x40a008c01f0021 0x10bc02480010282) (w 0x7e02b882c8003 0x1b3a011c155000d 0x15c4e08b3306be 0x8c00f8489002e)) (q (w 0x14008840f000e 0x3e0bd800e803f 0x249a00fc007003e 0x103c046801f00ae) (w 0x5200fc007000a 0x2b4400588f90032 0x22dc319400b803e 0x5c08b821d0f46))))) (q (q (q (q (w 0x2c25e80050cfe 0x56003800f0022 0x275c00b898111e5 0x4446589c11666) (w 0x54002800b0cfe 0x1c00780070002 0x2e07786648003 0x63406485cb150d)) (q (w 0x2704459835f04a2 0x324009400f8a9a 0x3c032801381a2 0x23e400189c10a9a) (w 0x140008ad111d6 0x3f40104003800e 0x400289c11666 0x2a007c003000e))) (q (q (w 0x2e240898f126a 0x2c3e381ef1251 0x12f400080f50c86 0x2400780110006) (w 0x27040094009801e 0x1334003806515a2 0x72004c0090017 0x3d4479800d0d6a)) (q (w 0x207c61385411886 0x20f44eb88cb0046 0x23744e08b330016 0x2b4400880030012) (w 0x6a001c0050002 0x440008003026a 0x358007000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1215,Z2161,(R u57 Z2927 57)⟩,⟨⟨Z343,(R Z4031 u20 20),Z343,Z343⟩,Z1536,Z2341,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u80 Z609 80),Z4138,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1758,(R u80 Z2468 80),Z3524⟩,⟨Z928,(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37),Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3952,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1271 121),(R (R Z2219 u75 75) u123 123),(R u121 Z2975 121)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R u96 (R u91 Z1580 91) 96),Z2369,Z3295⟩,⟨⟨(R Z694 u16 16),Z4164,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u115 Z1811 115),(R Z2565 u58 58),Z3611⟩,⟨Z1018,(R u101 Z1995 101),Z2776,Z3854⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R Z1340 u92 92),Z2262,Z3105⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,(R u96 (R u80 Z1642 80) 96),Z2390,Z3317⟩,⟨(R Z776 u75 75),Z1853,(R u115 Z2639 115),Z3665⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2043,Z2814,Z3879⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u85 Z1488 85),Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z511,Z4116,Z511,Z511⟩,Z1724,Z2424,Z3412⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1898 101),(R u115 Z2679 115),Z3733⟩,⟨Z1129,(R u121 Z2093 121),Z2862,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1221,Z2167,(R u121 Z2932 121)⟩,⟨⟨Z402,Z4037,Z402,Z402⟩,(R u96 Z1540 96),Z2345,Z3246⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,Z1763,(R u80 Z2476 80),Z3546⟩,⟨(R Z934 u81 81),Z1958,(R u101 (R u85 Z2736 85) 101),Z3814⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,Z2250,(R u121 Z2979 121)⟩,⟨⟨Z474,Z4083,Z474,Z474⟩,(R u96 (R u91 Z1585 91) 96),Z2374,(R u96 Z3299 96)⟩,⟨(R u80 Z710 80),Z1824,Z2577,Z3635⟩,⟨(R Z1036 u92 92),Z2011,Z2792,Z3861⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2266,(R u57 Z3117 57)⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,(R u96 (R Z1654 u92 92) 96),Z2398,Z3322⟩,⟨(R u80 Z808 80),Z1868,(R (R u115 Z2645 115) u123 123),Z3707⟩,⟨(R u21 Z1080 21),Z2051,(R u115 Z2837 115),Z3883⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,Z1500,(R u101 Z2316 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1729,Z2430,Z3433⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u115 Z2683 115),Z3756⟩,⟨Z1154,(R u121 Z2106 121),Z2889,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1226 96),Z2185,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1544,Z2349,(R Z3259 u123 123)⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,(R Z1788 u51 51),(R Z2511 u51 51),Z3570⟩,⟨(R u115 Z969 115),(R u37 Z1962 37),Z2753,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3963 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1302 28),Z2254,Z3052⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,(R u96 Z1589 96),Z2379,(R u96 Z3303 96)⟩,⟨Z724,(R Z1842 u44 44),Z2589,Z3651⟩,⟨(R Z1040 u92 92),Z2020,Z2796,Z3866⟩⟩,⟨⟨⟨Z175,Z3989,Z175,Z175⟩,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),Z2270,(R u121 Z3138 121)⟩,⟨⟨Z502,Z4108,Z502,Z502⟩,(R u37 (R u1 Z1677 1) 37),Z2402,Z3331⟩,⟨(R u96 (R u80 Z813 80) 96),(R u37 (R Z1888 u5 5) 37),Z2659,Z3713⟩,⟨(R u21 Z1085 21),Z2057,Z2841,Z3895⟩⟩,⟨⟨⟨Z262,(R Z4022 u20 20),Z262,Z262⟩,Z1519,Z2329,Z3204⟩,⟨⟨(R Z533 u27 27),Z4128,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1749,Z2437,Z3458⟩,⟨(R Z906 u20 20),(R u37 Z1911 37),Z2687,Z3761⟩,⟨(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z2908,(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,Z1553,Z2361,Z3291⟩,⟨⟨(R Z670 u69 69),Z4159,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u115 Z1799 115),Z2553,Z3587⟩,⟨(R u91 Z979 91),Z1983,Z2767,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3969,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1335 u92 92),Z2258,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u91 Z1598 91),Z2385,Z3307⟩,⟨(R Z747 u16 16),Z1847,Z2593,Z3656⟩,⟨(R u85 Z1060 85),Z2029,Z2802,Z3875⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,(R u21 Z1458 21),Z2275,Z3158⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,(R u101 (R u65 Z1703 65) 101),Z2414,Z3339⟩,⟨(R u96 (R u80 Z817 80) 96),(R u101 Z1892 101),(R u115 Z2675 115),Z3719⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u115 Z2851 115),Z3901⟩⟩,⟨⟨⟨Z309,(R Z4026 u20 20),Z309,Z309⟩,(R u96 Z1529 96),Z2335,Z3208⟩,⟨⟨(R u28 Z579 28),Z4132,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1753,(R (R Z2459 u16 16) u64 64),Z3495⟩,⟨Z923,(R u101 Z1932 101),Z2691,Z3773⟩,⟨Z1182,(R (R Z2143 u44 44) u58 58),(R u57 Z2923 57),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3934,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1216 96),Z2164,(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),(R Z4032 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1537 96),Z2342,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4139,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1760,(R u80 Z2470 80),Z3525⟩,⟨Z929,(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2220 u75 75) u123 123),(R u121 Z2976 121)⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,(R u96 Z1582 96),Z2371,Z3296⟩,⟨⟨(R Z697 u16 16),Z4165,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1813,(R Z2566 u58 58),Z3613⟩,⟨Z1021,(R u101 Z1996 101),Z2777,Z3858⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2263,(R u57 Z3106 57)⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,(R u96 (R u80 Z1646 80) 96),Z2392,Z3318⟩,⟨(R u80 Z804 80),Z1860,(R (R u115 Z2641 115) u123 123),Z3668⟩,⟨Z1076,Z2045,Z2815,Z3880⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1726,Z2425,Z3417⟩,⟨(R u80 Z825 80),(R u101 Z1901 101),(R u115 Z2680 115),Z3742⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R Z2880 u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3938,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1222 96),Z2168,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1541 96),Z2346,Z3247⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,Z1765,(R u80 Z2479 80),Z3564⟩,⟨Z936,(R u37 Z1959 37),(R u101 (R u85 Z2742 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1294,Z2251,(R u121 Z2980 121)⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,(R u96 (R u91 Z1586 91) 96),Z2375,(R u96 Z3300 96)⟩,⟨(R u80 Z712 80),Z1825,Z2579,Z3637⟩,⟨(R Z1037 u92 92),Z2016,Z2793,Z3862⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2267,(R u57 Z3118 57)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1659,Z2399,Z3325⟩,⟨(R u96 (R u80 Z809 80) 96),Z1869,(R (R u115 Z2646 115) u123 123),Z3708⟩,⟨(R u21 Z1081 21),Z2054,(R u115 Z2838 115),Z3884⟩⟩,⟨⟨⟨Z190,(R Z4017 u20 20),Z190,Z190⟩,Z1507,(R u101 Z2317 101),Z3193⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,Z1732,Z2432,Z3434⟩,⟨Z883,(R u37 Z1907 37),Z2684,Z3758⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),Z2897,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3943 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1228 96),(R (R Z2191 u44 44) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1545,Z2353,(R Z3260 u123 123)⟩,⟨⟨(R Z665 u69 69),Z4154,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1791 u51 51),(R u121 (R u115 Z2516 115) 121),Z3582⟩,⟨(R u91 Z970 91),(R u37 Z1970 37),Z2764,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1305,Z2255,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,(R u91 Z1592 91),Z2381,Z3304⟩,⟨Z736,(R Z1843 u44 44),Z2590,Z3652⟩,⟨(R Z1041 u92 92),Z2023,Z2797,Z3868⟩⟩,⟨⟨⟨Z176,Z3990,Z176,Z176⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2271,(R u121 Z3143 121)⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,(R u37 (R u1 Z1678 1) 37),Z2404,Z3333⟩,⟨(R u80 Z814 80),(R u101 Z1889 101),Z2661,Z3715⟩,⟨(R u85 Z1103 85),Z2060,Z2842,Z3896⟩⟩,⟨⟨⟨Z290,(R Z4023 u20 20),Z290,Z290⟩,Z1520,Z2330,Z3205⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1750,(R (R Z2456 u44 44) u64 64),Z3467⟩,⟨Z920,(R u37 Z1912 37),Z2688,Z3762⟩,⟨(R u85 Z1168 85),(R Z2139 u44 44),Z2909,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1245 57),Z2198,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,Z1569,Z2366,Z3292⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1800,Z2554,Z3598⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1985 101),Z2768,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3970,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1336 u92 92),Z2259,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z488,Z4096,Z488,Z488⟩,(R u96 (R u80 Z1635 80) 96),Z2387,(R u96 Z3308 96)⟩,⟨(R Z749 u16 16),Z1848,(R u115 Z2627 115),Z3658⟩,⟨(R u85 Z1062 85),Z2030,Z2803,Z3876⟩⟩,⟨⟨⟨Z181,Z3999,Z181,Z181⟩,(R u21 Z1461 21),(R u37 Z2281 37),Z3166⟩,⟨⟨Z507,Z4113,Z507,Z507⟩,(R u101 (R u65 Z1704 65) 101),Z2415,Z3341⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1894 101),(R u115 Z2676 115),Z3721⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),Z2856,Z3904⟩⟩,⟨⟨⟨Z319,(R Z4028 u20 20),Z319,Z319⟩,(R u96 Z1530 96),Z2336,Z3209⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4133,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1754,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3517⟩,⟨Z924,(R u101 Z1933 101),Z2692,Z3774⟩,⟨(R (R Z1203 u20 20) u32 32),Z2152,(R u57 Z2924 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3935,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1217 96),Z2165,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z353,(R Z4033 u20 20),Z353,Z353⟩,(R u96 Z1538 96),Z2343,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1761,(R u80 Z2471 80),Z3536⟩,⟨(R Z930 u81 81),(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37),Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2221 u75 75) u123 123),(R u121 Z2977 121)⟩,⟨⟨Z472,Z4081,Z472,Z472⟩,(R u96 Z1583 96),Z2372,(R u96 Z3297 96)⟩,⟨⟨(R u80 Z698 80),Z4166,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1818,(R Z2567 u58 58),Z3620⟩,⟨Z1027,(R u101 Z1997 101),Z2790,Z3859⟩⟩,⟨⟨⟨Z150,Z3977,Z150,Z150⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2264,(R u57 Z3111 57)⟩,⟨⟨Z496,Z4101,Z496,Z496⟩,(R u96 (R u80 Z1648 80) 96),Z2394,Z3319⟩,⟨(R u80 Z805 80),Z1865,(R (R u115 Z2642 115) u123 123),Z3670⟩,⟨(R u21 Z1077 21),Z2048,Z2826,Z3881⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z516,Z4120,Z516,Z516⟩,Z1727,Z2427,Z3424⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u115 Z2681 115),Z3746⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R Z2881 u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1223 96),Z2169,(R u121 Z2934 121)⟩,⟨⟨Z429,Z4039,Z429,Z429⟩,(R u96 Z1542 96),Z2347,Z3257⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,Z1770,Z2482,Z3566⟩,⟨(R u91 Z967 91),(R u37 Z1960 37),(R u101 (R u85 Z2745 85) 101),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1299 28),Z2252,(R u121 Z2981 121)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R u96 Z1587 96),Z2377,Z3301⟩,⟨Z715,Z1830,Z2586,Z3639⟩,⟨Z1038,Z2017,Z2794,Z3863⟩⟩,⟨⟨⟨Z172,(R Z3981 u20 20),Z172,Z172⟩,(R u28 Z1410 28),Z2268,(R u121 Z3132 121)⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,(R u37 (R u1 Z1666 1) 37),Z2400,Z3327⟩,⟨(R u80 Z810 80),Z1870,Z2647,Z3710⟩,⟨(R u21 Z1082 21),Z2055,(R u115 Z2839 115),Z3885⟩⟩,⟨⟨⟨Z258,(R Z4020 u20 20),Z258,Z258⟩,Z1510,(R u101 Z2322 101),Z3198⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1734,Z2434,Z3436⟩,⟨Z901,(R u37 Z1908 37),Z2685,Z3759⟩,⟨(R u85 Z1157 85),Z2117,Z2906,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1231,(R (R Z2193 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R Z455 u75 75),Z4044,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1546,Z2356,(R Z3262 u123 123)⟩,⟨⟨(R Z668 u69 69),Z4156,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1796,Z2541,Z3583⟩,⟨(R u115 (R u91 Z971 91) 115),(R u37 Z1971 37),Z2765,Z3827⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1313 u58 58),Z2256,Z3095⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,Z1595,Z2382,(R u96 Z3305 96)⟩,⟨Z738,(R Z1844 u44 44),Z2591,Z3653⟩,⟨(R u21 Z1045 21),Z2025,Z2798,Z3873⟩⟩,⟨⟨⟨Z177,Z3993,Z177,Z177⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2272,(R u121 Z3144 121)⟩,⟨⟨Z504,Z4110,Z504,Z504⟩,(R u101 (R u65 Z1692 65) 101),Z2409,Z3335⟩,⟨(R u96 (R u80 Z815 80) 96),(R u101 Z1890 101),Z2664,Z3716⟩,⟨(R u85 Z1106 85),Z2064,(R u115 Z2849 115),Z3897⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4024 u20 20),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1521 u32 32),Z2332,Z3206⟩,⟨⟨(R u28 Z568 28),Z4130,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1751,(R (R Z2457 u16 16) u44 44),Z3488⟩,⟨Z921,(R u37 Z1913 37),Z2689,Z3763⟩,⟨(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z2910,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2201,(R u121 Z2973 121)⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,Z1573,Z2367,Z3293⟩,⟨⟨Z681,Z4162,Z681,Z681⟩,(R u115 Z1801 115),(R Z2562 u58 58),Z3608⟩,⟨(R u115 (R u91 Z982 91) 115),(R u101 Z1986 101),Z2770,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1337 u92 92),Z2260,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,(R u96 (R u80 Z1640 80) 96),Z2388,(R u96 Z3309 96)⟩,⟨(R u80 Z754 80),Z1851,(R u115 Z2630 115),Z3661⟩,⟨(R u85 Z1064 85),Z2031,Z2804,Z3877⟩⟩,⟨⟨⟨Z182,Z4001,Z182,Z182⟩,(R u85 Z1475 85),(R u37 Z2285 37),Z3167⟩,⟨⟨Z508,Z4114,Z508,Z508⟩,Z1712,Z2418,Z3399⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1895 101),(R u115 Z2677 115),Z3722⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),Z2859,Z3905⟩⟩,⟨⟨⟨Z332,(R Z4029 u20 20),Z332,Z332⟩,Z1532,Z2339,Z3210⟩,⟨⟨(R u80 Z602 80),Z4136,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1755,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3519⟩,⟨Z925,(R u101 Z1934 101),Z2693,Z3775⟩,⟨(R (R Z1204 u20 20) u32 32),Z2154,(R u57 Z2925 57),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1219 96),Z2166,(R u121 Z2931 121)⟩,⟨⟨(R Z377 u16 16),Z4036,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1539 96),Z2344,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1762,(R u80 Z2474 80),Z3545⟩,⟨(R Z932 u81 81),(R u101 Z1941 101),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1280 121),(R (R Z2222 u75 75) u123 123),(R u121 Z2978 121)⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,(R u96 (R u91 Z1584 91) 96),Z2373,Z3298⟩,⟨⟨(R u80 Z701 80),Z4167,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1822,Z2573,Z3632⟩,⟨Z1031,(R u101 Z1998 101),Z2791,Z3860⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2265,(R u57 Z3112 57)⟩,⟨⟨Z497,Z4102,Z497,Z497⟩,(R u96 (R u80 Z1652 80) 96),Z2395,Z3321⟩,⟨(R u96 (R u80 Z806 80) 96),Z1867,(R (R u115 Z2644 115) u123 123),Z3680⟩,⟨(R u21 Z1078 21),Z2049,(R Z2829 u51 51),Z3882⟩⟩,⟨⟨⟨Z188,Z4013,Z188,Z188⟩,Z1496,(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨⟨Z517,Z4121,Z517,Z517⟩,Z1728,Z2428,Z3432⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u115 Z2682 115),Z3752⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R Z2885 u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1225 96),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1543,Z2348,(R Z3258 u123 123)⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,Z1774,Z2488,Z3569⟩,⟨Z968,(R u37 Z1961 37),(R u101 (R u85 Z2746 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1300 28),Z2253,(R u121 Z2982 121)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u96 Z1588 96),Z2378,Z3302⟩,⟨Z722,(R Z1839 u44 44),Z2588,Z3645⟩,⟨(R Z1039 u92 92),Z2019,Z2795,Z3864⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z2269,(R u121 Z3137 121)⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,(R u37 (R u1 Z1672 1) 37),Z2401,Z3328⟩,⟨(R u96 (R u80 Z811 80) 96),(R u37 Z1873 37),Z2658,Z3712⟩,⟨(R u21 Z1083 21),Z2056,Z2840,Z3886⟩⟩,⟨⟨⟨Z261,(R Z4021 u20 20),Z261,Z261⟩,Z1518,Z2325,Z3200⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,Z1735,Z2435,Z3439⟩,⟨(R Z904 u20 20),(R u37 Z1910 37),Z2686,Z3760⟩,⟨(R u85 Z1159 85),Z2122,Z2907,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3947,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1235,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,Z1551,Z2358,(R Z3263 u123 123)⟩,⟨⟨(R Z669 u69 69),Z4157,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u115 Z1797 115),Z2547,Z3586⟩,⟨(R u115 Z972 115),(R u37 Z1974 37),Z2766,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3968,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1319,Z2257,(R Z3099 u123 123)⟩,⟨⟨Z481,Z4093,Z481,Z481⟩,(R u91 Z1597 91),Z2383,(R u96 Z3306 96)⟩,⟨(R Z746 u16 16),Z1846,Z2592,Z3654⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2028,Z2799,Z3874⟩⟩,⟨⟨⟨Z178,Z3995,Z178,Z178⟩,(R u21 Z1449 21),Z2274,Z3155⟩,⟨⟨Z505,Z4111,Z505,Z505⟩,(R u101 (R u65 Z1698 65) 101),Z2413,Z3337⟩,⟨(R u80 Z816 80),(R u101 Z1891 101),(R u115 Z2674 115),Z3718⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),(R u115 Z2850 115),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4025 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1527 96),Z2333,Z3207⟩,⟨⟨(R u28 Z573 28),Z4131,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1752,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3491⟩,⟨Z922,(R u37 Z1915 37),Z2690,Z3764⟩,⟨Z1180,(R (R Z2141 u44 44) u58 58),Z2911,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1268 121),(R Z2217 u123 123),(R u121 Z2974 121)⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R (R Z1574 u27 27) u32 32),Z2368,(R u96 Z3294 96)⟩,⟨⟨(R Z693 u16 16),Z4163,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u115 Z1808 115),(R Z2563 u58 58),Z3609⟩,⟨Z1016,(R u101 Z1988 101),Z2771,Z3840⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3972,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1338 u92 92),Z2261,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z491,Z4098,Z491,Z491⟩,(R u96 Z1641 96),Z2389,(R u96 Z3310 96)⟩,⟨(R u80 Z760 80),Z1852,(R u115 Z2636 115),Z3663⟩,⟨(R u85 Z1066 85),Z2042,Z2806,Z3878⟩⟩,⟨⟨⟨Z183,Z4005,Z183,Z183⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3178⟩,⟨⟨Z510,Z4115,Z510,Z510⟩,Z1723,Z2420,Z3410⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1896 101),(R u115 Z2678 115),Z3724⟩,⟨Z1128,(R u57 Z2080 57),Z2860,Z3906⟩⟩,⟨⟨⟨Z333,(R Z4030 u20 20),Z333,Z333⟩,Z1533,Z2340,Z3211⟩,⟨⟨(R u80 Z604 80),Z4137,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1756,(R u80 Z2465 80),Z3521⟩,⟨Z927,(R u101 Z1936 101),Z2699,Z3776⟩,⟨(R u96 Z1213 96),Z2156,(R u57 Z2926 57),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
