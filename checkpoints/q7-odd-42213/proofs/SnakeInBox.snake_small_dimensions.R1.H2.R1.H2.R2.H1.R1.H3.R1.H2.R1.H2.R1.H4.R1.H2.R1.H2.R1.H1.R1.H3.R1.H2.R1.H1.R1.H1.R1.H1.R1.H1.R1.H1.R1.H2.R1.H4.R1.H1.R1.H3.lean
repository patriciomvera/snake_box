import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 1859779) (lf 2056439)) (node (node (lf 92919001325703) (lf 15771959336) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 1053962173398220994) (lf 3260675)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 6241755165) (lf 3391797)) (node (lf 14832345237) (lf 2056379) (lf 108807751456828358694338600) (lf 3506533))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1026932878448541828) (lf 25233924200)) (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 8707854109071898083468) (lf 3522833)) (node (lf 87421443301511) (lf 34638307680279) (lf 55531981545509) (lf 3506497)) (node (lf 2214797329) (lf 12148121757) (lf 13429720636300764741676) (lf 3309935))) (node (node (node (lf 1105927) (lf 1294403) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 57729259986953) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 12885778496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 12396716465226405969936) (lf 3326235)) (node (lf 119307280507029) (lf 9076653868811560468630) (lf 61029808136231) (lf 3195211)) (node (lf 1351717) (lf 106115691372703) (lf 16175194343) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 13422362659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128655344124076) (lf 119310502109321) (lf 17249050873)) (node (node (lf 29138736029715) (lf 2064451) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 22817767444) (lf 3424553)) (node (lf 155035032051730) (lf 136901614280857) (lf 66528037642343) (lf 3539287)) (node (lf 125906229469349) (lf 175926223028256) (lf 13577312605488510992432) (lf 98965710602256)))) (node (node (node (node (lf 286727) (lf 125354526933016) (lf 286727) (lf 286727)) (lf 100616656707719) (lf 4899512325) (lf 2056419)) (node (node (lf 92918464454789) (lf 100067638165556) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 6241755205) (lf 3416479)) (node (node (lf 810733704834072708) (lf 16108052592) (lf 810733704834072708) (lf 810733704834072708)) (lf 837769598330101906) (lf 121510666272924) (lf 3359031)) (node (lf 720663361889681550) (lf 12953542837) (lf 909419) (lf 3457383))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 6912794631) (lf 25233924200)) (node (node (lf 1171471) (lf 125356540198966) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 16040714439) (lf 3227925)) (node (lf 100615985488007) (lf 1396149973036711958) (lf 13134568226422340206628) (lf 3227973)) (node (lf 88521357631641) (lf 864793395117523100) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 4764852231) (lf 15436333158) (lf 4764852231) (lf 4764852231)) (lf 876589) (lf 12101532530700077023300) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 16913006656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 132505178579145) (lf 3178789)) (node (lf 88520954912905) (lf 136901614297269) (lf 13208364209916567142438) (lf 3342667)) (node (lf 55528894308389) (lf 12953575583) (lf 16175194287) (lf 3195259))) (node (node (node (lf 22541666164741) (lf 16107044899) (lf 22541666164741) (lf 22541666164741)) (lf 3020201997) (lf 972888033719779464) (lf 17249018049)) (node (node (lf 29139004497941) (lf 15772221512) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 581655) (lf 3162411)) (node (lf 120407060603027) (lf 136901614182553) (lf 66527500754985) (lf 3440993)) (node (lf 810742502202318980) (lf 12953575601) (lf 13577312604388730732592) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 97926681079912863791333380) (lf 1126035161941164210)) (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 14027432133) (lf 3178761)) (node (node (lf 30238247673863) (lf 2064619) (lf 30238247673863) (lf 30238247673863)) (lf 169328347856916) (lf 193520221159456) (lf 3522871)) (node (lf 855771350710796430) (lf 16980074677) (lf 1958123) (lf 3228009))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 127007083520135) (lf 140754200477880)) (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 1712209) (lf 3326231)) (node (lf 18143619751945) (lf 101717107957927) (lf 129757741859012) (lf 3293511)) (node (lf 106113677910169) (lf 1564735) (lf 130307497500845) (lf 3359091))) (node (node (node (lf 9597689991) (lf 16644292728) (lf 9597689991) (lf 9597689991)) (lf 876603) (lf 12101532530700077006856) (lf 17249034431)) (node (node (lf 10109040946669330530323) (lf 15436636262) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 132504104607919) (lf 1080978823360118984) (lf 3309861)) (node (lf 119309428072601) (lf 101717107875993) (lf 1108016365720846534) (lf 3424597)) (node (lf 88253503491431971867082756) (lf 105015642808479) (lf 131407143362735) (lf 3342715))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 1450157) (lf 181426532745282) (lf 141304224686273)) (node (node (lf 1946329093) (lf 126459138850916) (lf 1946329093) (lf 1946329093)) (lf 3691421747) (lf 14564262040) (lf 3309867)) (node (lf 1286173) (lf 9150449853405433495704) (lf 62129454227497) (lf 3539297)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 141303419347121) (lf 136349106503696)))) (node (node (node (node (lf 106662426886276) (lf 10469269532) (lf 106662426886276) (lf 106662426886276)) (lf 1035923583082487942) (lf 125907840311429) (lf 2023655)) (node (node (lf 110512261243017) (lf 15772057652) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 15906480325) (lf 3244303)) (node (lf 3691175943) (lf 12416622757) (lf 15504023779) (lf 3375425)) (node (lf 2214830105) (lf 16980123829) (lf 62129722662989) (lf 3211631))) (node (node (node (lf 11074183301) (lf 11275583528) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 44535120453701) (lf 2056315)) (node (node (lf 927837190414786694) (lf 13087801408) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 7583965257) (lf 3473689)) (node (lf 1261025489527668744) (lf 9076653869361651925158) (lf 129757741613220) (lf 3424585)) (node (lf 303139) (lf 1432179320012849198) (lf 62129856897071) (lf 3375481))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 119311039013063) (lf 140754267586750)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 119860928987282) (lf 3309863)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 62129454243941) (lf 3359063)) (node (lf 99517413531813) (lf 7084410014100092207262) (lf 62129856946225) (lf 85771570872336))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 1925325) (lf 3187075)) (node (node (lf 86321931657363) (lf 136354743648356) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 1126020867820241050) (lf 3211569)) (node (lf 86322065875085) (lf 8254906427) (lf 66528037642313) (lf 3342691)) (node (lf 56627600613383) (lf 811075) (lf 1153054011731607728) (lf 10200834072))))) (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 1613893) (lf 2023651)) (node (node (lf 110511187370119) (lf 131952670539816) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 1679437) (lf 3293443)) (node (node (lf 99516071190661) (lf 136354877866086) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 6241755165) (lf 3473717)) (node (lf 8117288054694580748428) (lf 12819325083) (lf 108807751488355205487591464) (lf 3539301))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 1630279) (lf 25233924200)) (node (node (lf 112710479126669) (lf 12214362166) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 14027448519) (lf 3490067)) (node (lf 100615985504407) (lf 30239992635415) (lf 57731139018789) (lf 3522881)) (node (lf 4362346521) (lf 16980025517) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 1543577607) (lf 1597598) (lf 1543577607) (lf 1543577607)) (lf 828759099802157192) (lf 44535120437257) (lf 2056411)) (node (node (lf 7674566190327676371080) (lf 15772155968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 132505178595529) (lf 3440925)) (node (lf 101715094462601) (lf 106115288719541) (lf 13208364209916567371846) (lf 3244363)) (node (lf 29140078370853) (lf 12953575607) (lf 132507192058063) (lf 3506553))) (node (node (node (lf 1122313) (lf 15301640227) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 972891882211819716) (lf 17249050865)) (node (node (lf 1677893651) (lf 2064579) (lf 1677893651) (lf 1677893651)) (lf 132504104607913) (lf 22817570836) (lf 3457321)) (node (lf 87421711769747) (lf 106115288604825) (lf 62129454243913) (lf 3318163)) (node (lf 125905424130181) (lf 1441187619047604256) (lf 111225344864161882050265136) (lf 100065222246416)))) (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 6778626117) (lf 2056371)) (node (node (lf 110510650499205) (lf 105565196386356) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 7315497029) (lf 3514795)) (node (node (lf 1237015) (lf 16643981419) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 761937) (lf 3408183)) (node (lf 855771900802187414) (lf 12953542813) (lf 876643) (lf 3506535))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 12027736542807803314182) (lf 136905775325369)) (node (node (lf 148437156880390) (lf 126456051843126) (lf 148437156880390) (lf 148437156880390)) (lf 35737416622121) (lf 13893165199) (lf 3277077)) (node (lf 711652314142883974) (lf 1396146124410372118) (lf 13134550210374361710628) (lf 3342661)) (node (lf 88521357631633) (lf 1135012671697354924) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 2617434119) (lf 1294443) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 12101424440460528091144) (lf 17249050861)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 114912724066449) (lf 3195173)) (node (lf 101715094446217) (lf 106115288719529) (lf 13208364209366475784230) (lf 3178833)) (node (lf 55528088969221) (lf 105015911309471) (lf 132507191861423) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 16643981347) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 972891882211819656) (lf 17248952513)) (node (node (lf 1946361877) (lf 131954818023496) (lf 1946361877) (lf 1946361877)) (lf 8855234388183685070992) (lf 22951804950) (lf 3195179)) (node (lf 981871590655615122) (lf 7084382990303170461848) (lf 57731273269289) (lf 3473761)) (node (lf 1026915284316102788) (lf 17248559295) (lf 141303419363565) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 125907840344261) (lf 2040055)) (node (node (lf 92919001391241) (lf 125356405981236) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 14832771277) (lf 3227913)) (node (node (lf 1677910023) (lf 136355548954736) (lf 1677910023) (lf 1677910023)) (lf 1387137825643986964) (lf 1859683) (lf 3211583)) (node (lf 1318945) (lf 16980074653) (lf 1925347) (lf 3178861))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 927851487757353094) (lf 1153058410315055288)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605737) (lf 5436448841) (lf 3375385)) (node (lf 1261025489527685140) (lf 105015777091751) (lf 129757741858980) (lf 3342663)) (node (lf 106113677910161) (lf 35738356244535) (lf 9298240007368015970476) (lf 3391859))) (node (node (node (lf 11208302727) (lf 2064542) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 114912455614661) (lf 17248936127)) (node (node (lf 10134659219) (lf 876611) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 941365585509941392) (lf 3326245)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 1108016365720846502) (lf 3473749)) (node (lf 88255274378863047984037892) (lf 12819292335) (lf 16040714415) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 105564391079976) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 1695949) (lf 141303956250817)) (node (node (lf 3557007381) (lf 15301697636) (lf 3557007381) (lf 3557007381)) (lf 3959857203) (lf 16644776088) (lf 3326251)) (node (lf 10478164982626875818004) (lf 9150449853405299277976) (lf 66527500738633) (lf 3195235)) (node (lf 56628003282983) (lf 1597507) (lf 1153054011731837136) (lf 16912613392)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 1035927981531652230) (lf 1026932878649893058) (lf 2023607)) (node (node (lf 7379454313395251101828) (lf 131953475846196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 13758931085) (lf 3326223)) (node (lf 10256632912558071889926) (lf 12148056213) (lf 1053968771944571074) (lf 3408193)) (node (lf 2214830097) (lf 12953428125) (lf 62129722662957) (lf 3244399))) (node (node (node (lf 13221666949) (lf 12080889908) (lf 13221666949) (lf 13221666949)) (lf 828759099802173604) (lf 57729259987013) (lf 207815952908346)) (node (node (lf 82209907429028706310520840) (lf 109964048269376) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446957) (lf 5436416017) (lf 3490073)) (node (lf 88520954929301) (lf 9076653869361651925142) (lf 1892455) (lf 3457353)) (node (lf 319523) (lf 106115691405471) (lf 1648379043718709350) (lf 3408249))) (node (node (node (lf 11208417415) (lf 12885426211) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 119310502125705) (lf 140754267521214)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 6241689621) (lf 3326247)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 66527500755045) (lf 3408215)) (node (lf 95119098552453) (lf 1581121) (lf 62129722499121) (lf 10604380176))) (node (node (node (lf 79791760605869319544422404) (lf 125355600674856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 15906218149) (lf 1794255) (lf 3195139)) (node (node (lf 99516071190675) (lf 16913301604) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 1810525) (lf 3277107)) (node (lf 10537361557) (lf 8254873627) (lf 66528037642281) (lf 3375461)) (node (lf 56628540203047) (lf 1614019) (lf 1153054011597390000) (lf 92369177608216))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 96218610196615) (lf 5167980613) (lf 2023635)) (node (node (lf 110512261111943) (lf 136350717116456) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 5436448837) (lf 3326211)) (node (node (lf 99516339626117) (lf 16913317990) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 139103053766813) (lf 3506485)) (node (lf 87421577519247) (lf 12550824091) (lf 1925227) (lf 3359079))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 57727112224777) (lf 6912811079) (lf 3080313)) (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (lf 16040452239) (lf 16040730831) (lf 3522835)) (node (lf 100615582834823) (lf 34638307581975) (lf 59930162274341) (lf 3547567)) (node (lf 4362346513) (lf 16980025501) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 2617319431) (lf 13423067208) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 57729259970569) (lf 2056379)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 3522845)) (node (lf 119307280507017) (lf 101717107974313) (lf 13208364209916567371814) (lf 3260747)) (node (lf 55528357437477) (lf 106115691307167) (lf 132507192058031) (lf 3539321))) (node (node (node (lf 22541666164743) (lf 15435874339) (lf 22541666164743) (lf 22541666164743)) (lf 3288703013) (lf 7969930299079227113608) (lf 17249050817)) (node (node (lf 1946329107) (lf 125357748158536) (lf 1946329107) (lf 1946329107)) (lf 132503030800529) (lf 186923151294484) (lf 3506473)) (node (lf 102815008792731) (lf 136902151184553) (lf 62129454243881) (lf 3375457)) (node (lf 125906229502117) (lf 1441187619047604256) (lf 13577312605488510795824) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 10201423896) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 5167947781) (lf 1859795)) (node (node (lf 92919001325701) (lf 12080144436) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 5167947789) (lf 3547567)) (node (node (lf 30238247673875) (lf 16644923512) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 761889) (lf 3473719)) (node (lf 855771900802187406) (lf 16980123835) (lf 1007723) (lf 3539303))) (node (node (node (lf 10000343173) (lf 10469859356) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 127007486189767) (lf 141303956054201)) (node (node (lf 87420906365063) (lf 12214689846) (lf 87420906365063) (lf 87420906365063)) (lf 26941189333009) (lf 16040714383) (lf 3326229)) (node (lf 1253401) (lf 1396149973036613654) (lf 13134568226422339960868) (lf 3211591)) (node (lf 106113677910173) (lf 1135012671697289372) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 4764917767) (lf 1925278) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 12101532526851584983048) (lf 1153060609606910172)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 132505178579089) (lf 3227941)) (node (lf 119307280490633) (lf 106115288719513) (lf 127008828350631) (lf 3375445)) (node (lf 55528894341157) (lf 12819325111) (lf 16040911055) (lf 3277179))) (node (node (node (lf 22541666230281) (lf 2064419) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786243596) (lf 972891882211803272) (lf 141304224751857)) (node (node (lf 1677893637) (lf 136352864600136) (lf 1677893637) (lf 1677893637)) (lf 8855301943827497320592) (lf 136903761928345) (lf 3244331)) (node (lf 981886983952629915) (lf 9150449853405433594024) (lf 66528037642341) (lf 3490145)) (node (lf 1026919682631049348) (lf 17248559281) (lf 141303419363537) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 16912678936) (lf 1597575) (lf 1597575)) (lf 819750800968704134) (lf 112713432342661) (lf 16712130791)) (node (node (lf 110511187435657) (lf 126455917625396) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 15906513101) (lf 3326217)) (node (node (lf 3691192343) (lf 16913399920) (lf 3691192343) (lf 3691192343)) (lf 1387137825643986964) (lf 6913040483) (lf 3326271)) (node (lf 18143888220177) (lf 12953493677) (lf 2056427) (lf 3309933))) (node (node (node (lf 11074117765) (lf 16912711708) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 1035941177349128326) (lf 136905708208312)) (node (node (lf 113810124955783) (lf 16912924726) (lf 113810124955783) (lf 113810124955783)) (lf 26941055115281) (lf 62127843418185) (lf 3408153)) (node (lf 1261021641035644936) (lf 105015642742935) (lf 125909249589412) (lf 3375433)) (node (lf 88521223381137) (lf 35738356211759) (lf 9298226494919463764140) (lf 3539315))) (node (node (node (lf 13355786375) (lf 11274616867) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 119310502125765) (lf 140754267586798)) (node (node (lf 10403094675) (lf 1925187) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 1080978823360118928) (lf 3211559)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 1108012517094375590) (lf 3490133)) (node (lf 88255274414891845003001860) (lf 12819292319) (lf 8855513644349823500462) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 11274838056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 1679555) (lf 1157563659344281792)) (node (node (lf 3556941829) (lf 15772450916) (lf 3556941829) (lf 3556941829)) (lf 3557187603) (lf 14832853147) (lf 3457325)) (node (lf 10478164982626875817996) (lf 4228341811) (lf 66527500738601) (lf 3228003)) (node (lf 30239321546759) (lf 565315) (lf 1153054011731837104) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 918844288368394372) (lf 16577781943)) (node (node (lf 42333143965709) (lf 136351522422836) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 15906611405) (lf 3408145)) (node (lf 87421443301523) (lf 828761849185206420) (lf 1876069) (lf 3440961)) (node (lf 4362346525) (lf 16980123821) (lf 62129722466349) (lf 3260783))) (node (node (node (lf 13221798021) (lf 12215107638) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 40136939708425) (lf 2072827)) (node (node (lf 82209907429036952849072140) (lf 125357211287616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 62127843385361) (lf 3522841)) (node (lf 84122774184073) (lf 9076626847213796245654) (lf 57731273252903) (lf 3490121)) (node (lf 417827) (lf 12953575611) (lf 1648379043718709294) (lf 3424633))) (node (node (node (lf 13355901063) (lf 548899) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 119311039013061) (lf 140753999085758)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 22817767492) (lf 3375401)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 57731273498697) (lf 3473751)) (node (lf 125905692598437) (lf 35738356162593) (lf 62129454063665) (lf 9663963152))) (node (node (node (lf 84122371432583) (lf 126455112319016) (lf 84122371432583) (lf 84122371432583)) (lf 1417357) (lf 1925327) (lf 3227907)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 761933) (lf 3309875)) (node (lf 10537361549) (lf 1564859) (lf 62129453998121) (lf 3391845)) (node (lf 56628540137479) (lf 1630403) (lf 811059) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 109961363914776) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 6778593349) (lf 2023603)) (node (node (lf 84122371432581) (lf 16912810024) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 6241787981) (lf 3350935)) (node (node (lf 702645114753925252) (lf 16107044971) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824083) (lf 139103053652125) (lf 3522869)) (node (lf 7010483411371519295630) (lf 16845856923) (lf 893035) (lf 3408231))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 4899528711) (lf 25233924200)) (node (node (lf 112710479093893) (lf 109963377180726) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 14027448463) (lf 3178773)) (node (lf 100615985488019) (lf 1396149973036711974) (lf 13134568226422340206660) (lf 3178821)) (node (lf 10625612834976674545680) (lf 16979959965) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 4764803079) (lf 15302115428) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 57729796874249) (lf 16980599005)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494649641645491191824) (lf 132505178595473) (lf 3178785)) (node (lf 119309428007063) (lf 101717107974297) (lf 13208337187768711561254) (lf 3293515)) (node (lf 29139809902597) (lf 12953575599) (lf 16175194319) (lf 3187075))) (node (node (node (lf 40134925950983) (lf 1925155) (lf 40134925950983) (lf 40134925950983)) (lf 7315267629) (lf 936859236700815496) (lf 17249018097)) (node (node (lf 3556941843) (lf 126457259802696) (lf 3556941843) (lf 3556941843)) (lf 7084346957107568115856) (lf 186923151294484) (lf 3522857)) (node (lf 120407194837147) (lf 136902151184537) (lf 66527500755017) (lf 3408225)) (node (lf 125906229436549) (lf 175926222913568) (lf 13577312605488242360368) (lf 9664225296)))) (node (node (node (node (lf 1204357) (lf 15771828248) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 6778560517) (lf 1859763)) (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (lf 4228243471) (lf 7315628109) (lf 3383707)) (node (node (lf 1677910035) (lf 2064491) (lf 1677910035) (lf 1677910035)) (lf 169328347856932) (lf 663585) (lf 3506487)) (node (lf 855771900802154638) (lf 12550840477) (lf 1941739) (lf 3211625))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 113812943986823) (lf 140754200477912)) (node (node (lf 96217938927759) (lf 15772074038) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688745) (lf 1071971074416623758) (lf 3211543)) (node (lf 18143619768341) (lf 11437260579116744491030) (lf 130307497435301) (lf 3227975)) (node (lf 88521357598865) (lf 1135009372759752860) (lf 139104127590573) (lf 3539313))) (node (node (node (lf 4765048839) (lf 16107421808) (lf 4765048839) (lf 4765048839)) (lf 876591) (lf 12101532530700077023240) (lf 17249034479)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 132505178546321) (lf 3260709)) (node (lf 119309428007061) (lf 136902151184567) (lf 131407143297191) (lf 3391829)) (node (lf 55528894275589) (lf 12819325087) (lf 16040911023) (lf 3309947))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 876621) (lf 141304224751809)) (node (node (lf 3556974613) (lf 16913072200) (lf 3556974613) (lf 3556974613)) (lf 1466419) (lf 16644776136) (lf 3260715)) (node (lf 981886983818403986) (lf 9150449853405433594008) (lf 62129454227529) (lf 3514795)) (node (lf 1368103) (lf 17248559265) (lf 141303419347153) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 10604478492) (lf 1597587) (lf 1597587)) (lf 1035927981531660455) (lf 125907571875973) (lf 16712130743)) (node (node (lf 110512261177481) (lf 12080472116) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 14832738501) (lf 3211535)) (node (node (lf 3691175955) (lf 16913465464) (lf 3691175955) (lf 3691175955)) (lf 169328347742228) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 35736342732825) (lf 12953493661) (lf 1941613) (lf 3342701))) (node (node (node (lf 13221601413) (lf 1294371) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 1646665) (lf 140754200232120)) (node (node (lf 113811198828687) (lf 12885450816) (lf 113811198828687) (lf 113811198828687)) (lf 62125695672361) (lf 7583965261) (lf 3424537)) (node (lf 1261025489527685128) (lf 7010591510958326464662) (lf 1062975421309026468) (lf 3408201)) (node (lf 106113677893785) (lf 1432179870104240174) (lf 1957999) (lf 3252619))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 110514274869385) (lf 1153058960071049406)) (node (node (lf 10403111059) (lf 1925315) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 14698569875) (lf 3227943)) (node (lf 7969822190145161576596) (lf 106115288703145) (lf 1108016365720617126) (lf 3539285)) (node (lf 88255274414894044026257412) (lf 12819226783) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 79791760533807327459983364) (lf 13087604776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417381) (lf 1794253) (lf 3162371)) (node (node (lf 83417800140907063963435012) (lf 131956697071716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959873587) (lf 16846119067) (lf 3178801)) (node (lf 10478164982626875768844) (lf 4228341787) (lf 57731139051561) (lf 3309923)) (node (lf 56628540153895) (lf 581699) (lf 1085498367919390896) (lf 10604445720)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1026930679425286276) (lf 2039929)) (node (node (lf 86321394720901) (lf 16912908340) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 15906480269) (lf 3457297)) (node (lf 100615582834835) (lf 1499191) (lf 59930162520133) (lf 3473729)) (node (lf 35736342700049) (lf 16980123805) (lf 13429734148749316948012) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 12886196288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828755251310133384) (lf 44535120453641) (lf 16980599003)) (node (node (lf 82209907429036952849072136) (lf 126456722931776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 7583965201) (lf 3277083)) (node (lf 101715094462613) (lf 9076653869361651826838) (lf 56631493189671) (lf 3162443)) (node (lf 811043) (lf 106115691372719) (lf 1648378493627318318) (lf 3449251))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 114912455598217) (lf 137455464202430)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 186923151294484) (lf 3408169)) (node (lf 155035032059931) (lf 136901614280873) (lf 57731273498665) (lf 3490135)) (node (lf 99517145063557) (lf 175926223028272) (lf 13577312605488510992464) (lf 92368640737296))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 1941677) (lf 1925339) (lf 3252619)) (node (node (lf 86321931657349) (lf 15772467302) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 761885) (lf 3375413)) (node (lf 14832345243) (lf 1532059) (lf 66527500509225) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 203417839222834) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c231dc58d0c75 0xcfa48cc8ab0ac2 0x1da219bc3370c0e 0x246e35b833f8f7e) (w 0x98248ec2fd0675 0x621dec3bd078e 0x1df248fc083011e 0x3bc188477d8fa6)) (q (w 0x1d62491c2f11243 0x249e39a89258faa 0x1acc384c7d50e11 0xbc409983291253) (w 0x1a4005492b81de 0xa9405c492d80ca 0x181c3078552925f 0x24ce08a81329263))) (q (q (w 0x193249ac9250d65 0x40c00c49378c7a 0xccc10d493981f6 0xda4439493b8536) (w 0x198449b493d918e 0x227c2d18892927f 0xd6443949419136 0xf14130494386ba)) (q (w 0x14542a143bb8776 0x1d643ea874c878b 0x251e3e9871a928b 0x23224a4c3671279) (w 0x22124a5c6690cc2 0x24f649e894906c6 0x1ec634787b10bfd 0x25261ae83611109)))) (q (q (q (w 0x18da4a6c3d704c1 0x1994463494f86be 0x1d724a8c94b122e 0x1bfa4a9c7890f5a) (w 0xf5419b49558e12 0x186c1ea833a92af 0x256e3e9874e92b3 0xd44450495d8ece)) (q (w 0xd8c438495f90e6 0x20024afc95f069a 0x257c3ff87fb0696 0x1db63b7876c92c3) (w 0x251c38049638e42 0x5861bd816092cb 0x204a4b3c9591141 0x24f43fd880106ca))) (q (q (w 0x1b0c3df8750927b 0x20020bbc17709ca 0x1b0e4a187fb06ae 0x252443783691139) (w 0x78447a82608ea3 0x834030496983b2 0x25b60db881692d7 0x1c62357c6af0235)) (q (w 0x764130496f8e12 0xb5616a826092e3 0x25ce44884ed1139 0x206a4bac6130c61) (w 0x6224bbc82106c6 0xbc418949798352 0x25f630b863492f7 0x250c445836310dd))))) (q (q (q (q (w 0x26060f0824292ff 0x11c437887630e8d 0x1724130498384a6 0x261e2e485f4930b) (w 0xf241f849898b46 0x1a1c379498b8362 0x1f4c3dd46f384a6 0x25ec312898d8e02)) (q (w 0x264630d833a931f 0xf044c9c209066d 0x2656182833a8783 0x5524cbc5fd0a55) (w 0x6a441c49998352 0x21bc1a888889337 0xd741a38870933b 0xd4440f499d933a))) (q (q (w 0x1244235499f9036 0x1a1c35849a188d2 0x268e13782608d63 0x624d2c7d30e01) (w 0xd4445648df91be 0xda445949a790fe 0x1dbc38249a986a2 0x26b618989ab8eaa)) (q (w 0x26c617889af89c6 0x26ce3bf87ad0ea5 0x14424dac52b09c6 0x15b440449b792ba) (w 0x18742ab49b99022 0x80c19b49bb8416 0x26fe1e68260937b 0x18ba4b2c96507cd)))) (q (q (q (w 0x26dc27349c18c26 0x1d563b7875489cf 0x184c4e1c6610c61 0x271e1af8630938b) (w 0x1ef638e87bf0f79 0x256c3dd49c98c46 0x273631284e31397 0x17d24e7c7d50f09)) (q (w 0x186c19e49d18b46 0x1bc6378825293a7 0xbb24eac20d0481 0x90411f83d304de) (w 0x150a176c20b066e 0x90a4ebc68f0f0a 0xb642fd49d985b2 0x210c00c49db8b52))) (q (q (w 0x90c13d85f49087 0x277e171824093bb 0x72415f8965062d 0x278604a815492cb) (w 0x63a4f1c09f0181 0xd243ff49e5835e 0xd8444449e78ffa 0x624f3c9e706aa)) (q (w 0x1b7a4f4c0ff01f2 0x27b638089eb8fa6 0x15c418789ef8452 0x5724f8c1c9057e) (w 0x12642d949f381fe 0x27de0e0822893eb 0x1da44fcc7bf0e71 0x19524fdc44f0ed3)))))) (q (q (q (q (q (w 0x1edc33e49fd8c7a 0x16ca4ffc00b0dda 0x2806298853504f6 0x16cc13a827b0485) (w 0x28161d182609407 0x281e3d487bf0dc1 0x197a502c3911409 0x25c418e4a098c16)) (q (w 0x282e178830e92e3 0xc72506c7b70e85 0x1f4c39b4a0f85fa 0x284e2248a118e9e) (w 0x137250ac6611029 0x90a4aec51112ba 0x16b429840898112 0x28662d68532942f))) (q (q (w 0x98250dc2f1064d 0x1a1250ec393074e 0x17c44fa46858d0e 0x14cc121853504ea) (w 0x137213ac35f03c2 0x1d7a2f8c6890e9e 0x27d638786878ede 0x15c450fc1c90451)) (q (w 0x288e18182609443 0x289627f80f309c1 0x14aa513c1c10625 0x2052514c1c90aee) (w 0x153c30a8a1513fa 0x28ae25c8510942b 0x28b614982330429 0xcaa517c64504c1)))) (q (q (q (w 0x1dbc39e4a3193ea 0x8b422786e51467 0x28d615f857d0972 0x4e435ec68d0d79) (w 0xfc41cd83ba946f 0x101c26e41ad835a 0x28ee075881c9473 0x2a51ec4b10a21)) (q (w 0x290633f8a3f8cfa 0x13824f5c9eb0e9d 0x12542da4a438e9e 0x11322dac5f50bf2) (w 0x5940c54a458aee 0x29160398a44948f 0x292644884071125 0x292e4548407114d))) (q (q (w 0x29361088a230675 0xcfe288833f0dc1 0x1c42370c68d0dcd 0x81c13046e78d1a) (w 0x12e42be844e8e23 0x2946077897a949f 0x1c1a529c16504c1 0x27fc12947078d1a)) (q (w 0xc424c841c93ff 0x78413a85330a6a 0x295e1a48a0e94ab 0x184252cc0ef1485) (w 0x12e42244a5b860e 0x297e376825294bb 0x982530c74308e1 0xe3c1304a638712))))) (q (q (q (q (w 0x230c410838f8742 0x182c1c0897094cb 0x1eb43d549718b2a 0x17a43b5c76b0f57) (w 0x1da42244a678a22 0x12e4203856f0a22 0x101c2b784488ed3 0x1984333891494d3)) (q (w 0x190c0b384f894d7 0x29b60398a3489f3 0x1c0638087d30d69 0x2882537c77d0e6d) (w 0x28cc2244a21857e 0x29ce075883094e3 0x1c8c2f4868d0f5d 0x29d607783128d1b))) (q (q (w 0x1cea3b4c4ff0ed1 0x29de35c873b8f5a 0xc2251dc0ef1475 0x29dc09c40db81b6) (w 0x2472184c073149e 0x16bc2994a778692 0x29663e98a5894f3 0x29ee29a840309c5)) (q (w 0x29f60d181991041 0x137253fc95b0d69 0x19dc0054a8189fa 0x59c0c846778cf2) (w 0x2a0e3448a428cf3 0x13fc0cc81390d6a 0x295c06f838f106a 0x2a164888a150422)))) (q (q (q (w 0xbbc18e835b1191 0x4dc19580df0346 0x1a2c359870f026a 0x13ac3ac875f0d1e) (w 0x108c54288b5022a 0x2322542ca1503de 0x18d4098835b07ce 0x14d4201845509c6)) (q (w 0x1bb412981c511f6 0xbe4496867d0cfe 0x1d34387832b05ee 0x1d7c347868b0e32) (w 0x45414184eb0eb2 0x7bc21188b5042a 0x2384436890f00be 0x1cc47782230382))) (q (q (w 0x1c6c1f34a87910e 0x1d3c4a586891513 0x20d427f819909c2 0x295c31880df071e) (w 0x88c54382110692 0x24442a68615110e 0x13fc2704a878382 0x37c546c8351517)) (q (w 0xcac177831d071e 0x1a3c345874d0e1e 0x45427587590ebe 0x82c103835f116a) (w 0x108c0e08a85150e 0x2a164888a1503de 0x2324543c3971069 0x29aa547c1a30332))))))) (q (q (q (q (q (q (w 0x81c1f38887057e 0x20d41cb838f1192 0x18c4547813301d6 0x23ea548c9110c2a) (w 0x8a448a8a010ae2 0xacc26784530996 0x1bb40d58253018e 0x19f4075867f106a)) (q (w 0x4cc42988ef0fe6 0x1b4496829d0526 0x8540d183b500e6 0xd6c1af88c9110e) (w 0xcac17b82f91522 0x1b7438c870f065a 0x1d7c347868b0d66 0x22d408a84eb0eb2))) (q (q (w 0x153402f81ef0846 0x23844368911121e 0xe3c41a468b80c6 0x8a2376c91101d6) (w 0x1a2415f85710dbe 0x13843a7894b14d6 0x2a4e06c86109523 0x9841be838114ee)) (q (w 0x14d40f381e50032 0x20d427f8a9111f6 0x13c422a86ed071e 0xbf444386310c6a) (w 0xff410582110692 0x153402f81ef0c2a 0x2a465428911142a 0x1a3c3598a8f026d)))) (q (q (q (w 0x1a2c08a84eb0eb2 0x108c5428a91116a 0x249437f468b942a 0x2a1608a8a5109d6) (w 0x1ae4371c7ad0dc5 0x24b409c8227151f 0x11c43a1867f0cfa 0x23bc21684810906)) (q (w 0x190c5358a6d057e 0x13ac087865f0cba 0x7bc30a842307fa 0x21b4488890f0a9e) (w 0xc5a113c1a311c2 0x89c3ac868f0dfe 0xd3c19988871192 0x108c54288b50416))) (q (q (w 0x24d4275433381de 0xf9a496c1151266 0x1ad438d81390446 0x100c271874f0d12) (w 0x221c0e488fb0a6a 0x68c49688b50416 0x704077854d0846 0x2854345889f0666)) (q (w 0x143452c875a8667 0x22d408a892d09d6 0x108c19988c9069e 0x2854345889f01de) (w 0x24d64a586308667 0x19fc5304a598c2a 0x1a4087800b0cfa 0x1acc09c813300ca))))) (q (q (q (q (w 0x19f627e81a301de 0x7040e4853511f5 0x214c1ea82268cff 0x24b445a820b110e) (w 0x89e21180ef0346 0x1a3c344867d1485 0x19fc11387590eb6 0x24b445a820b110e)) (q (w 0x13c422a8a590346 0x227c07783330c6a 0x153430a84230d16 0x2384436890f142a) (w 0xcce51884ea844f 0x195a33ec11505e2 0x1c1c53a467f8786 0x1a2e2ca8a2e8d13))) (q (q (w 0x1a3e2708a7f0265 0x6f453a4a1581d6 0x135c3084a2f8372 0x290e20184dc9463) (w 0x1ada52cc111026d 0x29b638e86b78f7e 0x19841134a858266 0x2a5631e86569523)) (q (w 0x89c548854f13f9 0x251c3a742278c2a 0x2a46512894787ce 0x4da54bc3b10659) (w 0x29b409b4a9980c6 0x81c1c74a6d87ce 0x2a761ea865e9537 0x227a54fc3cf0cbd)))) (q (q (q (w 0x89c1b08aa18cc2 0x1fcc0da80c69547 0x28d40318071075a 0x221c12a825b0526) (w 0x2a961ed81ef042a 0x20d447d819d0ed1 0x252c5528a9b14aa 0x153402f83fd0846)) (q (w 0x1da653588ef044e 0x2474308811f09b1 0x9dc130837d0702 0x1da417e821114ae) (w 0x12ac55089390cc2 0x10cc23e847b0946 0x1854551863509da 0x89c2a6805f07fa))) (q (q (w 0xd844fe889e8703 0x153c30a83810c62 0x12e45354381844e 0x24e639b84490ed3) (w 0x1b944a58a2114d5 0x15dc224873d0ede 0x19c51f46e5880e 0x29ac3a18a350f6e)) (q (w 0x39c07a84711296 0x1d3c26e84e309fa 0x29aa39ec9390fa6 0x2384436873d0afa) (w 0x1914308473d921e 0xc0c00784d90e87 0x14d42d3826103d2 0x1cf42018a010a62)))))) (q (q (q (q (q (w 0x108c0f786e511f6 0xe04185854d07fa 0x82c44386150422 0x1cf604380c28dcb) (w 0x11cc47787690dc9 0x17c1fe843308f6 0x1da626c86108dcb 0x1b9249cc0711469)) (q (w 0xd5430a86310cc2 0x13b431a46e5844e 0x18541138355147f 0x1b9423e843294ab) (w 0x1b9602f83fd14aa 0x17e252ac7d50db9 0x19844fe4a9b8cda 0x2a962a786151547))) (q (q (w 0x61a553c1a910a5 0x554429891f02c6 0x108c0f783330216 0x61e1fe805f13d2) (w 0x128c03180c70fe5 0x23bc2198a351272 0x221c14e829b030e 0x18d41b48a2d042a)) (q (w 0x17c1fe842303de 0x89c4a58a6b05e2 0xe0437288b50c2a 0x19443b44187954a) (w 0x63c0b280db02c6 0xccc085885312f2 0x13b4219847b0956 0xff421181ef030e)))) (q (q (q (w 0x89c178830b00be 0x1b9445a86150a9a 0x2a945538aa50702 0x26dc5124187844e) (w 0x23bc25c854d89fe 0xafc5484651906a 0x13b431a8369110e 0x20d40ce8a6b0ca2)) (q (w 0xe04552894b030e 0x214a0c3c615044e 0x85414e829b031e 0x18bc1b48151028e) (w 0x185455281870c62 0x61e372822700be 0x1cf2113c0df09c1 0xdfc1d54381813e))) (q (q (w 0x19463228a9e8757 0x572372c29d0171 0x1cf627683690132 0xf9a3b4c10b09d5) (w 0x27d4275491f857a 0x28244ac432f865e 0x18d249cc12307aa 0xe5453149e986c2)) (q (w 0x282613b83ac93eb 0x25be1f2896f0659 0x18c2516c6150c5d 0x65c4964a638692) (w 0x1b841144a9181d6 0x2a1654283e6953f 0x1cf23eac7d50ef5 0x17f42944aa58352))))) (q (q (q (q (w 0x2a3c09c4aa98626 0x2aae039857d045a 0x2ab61f882cf13e9 0x31a557c0b70319) (w 0x340954ab1815e 0x28442284ab3801e 0x2ad620384e29423 0x2ade1cc891113e9)) (q (w 0x2ae61c5839b04c1 0x13aa4b3c967107d 0x42c4b34abb92a6 0x2af63e9878692cf) (w 0x154a55fc9270899 0x1efc3d44ac18a32 0x13844a284ea8f7f 0xb441f84ac3884a))) (q (q (w 0x1dbc3c58546958b 0x13ac197875f0bfa 0x1d7e4d98526865f 0x1d3a3c4c7ad0f11) (w 0x2924271474f957a 0x29543c249b3886e 0x295604789f28f0b 0x1dfa272c9ab09c9)) (q (w 0x185431a477f8f5a 0xc741be8a08957b 0x1ce63df87389413 0x27d41dd829307e1) (w 0x2bc15347bf872a 0x1efc1dd82cf054f 0xce23dfc39513ea 0x24943dc4ac78422)))) (q (q (q (w 0x186c1e183389593 0x18844e584e09597 0x14ac3ea87589397 0x1454212840709d6) (w 0x1f5614a89a28eb3 0x195a4d1c0550aa9 0x18642aa4acd8c12 0x2b46307831c959f)) (q (w 0x23da342c6850015 0x26fa569c57b0aea 0x79c18e49bf87a6 0x2b5e14f833895ab) (w 0xbf448e829b0679 0x2b6e28a854495b3 0xc7256ec61d1239 0x1eec3104adf84ee))) (q (q (w 0x1ce639c85e695c3 0x1c8a571c5b70cbd 0xa740c747238e4a 0x2472572c3d1066e) (w 0x14542a34ae7937e 0x2b9a575c42515d3 0x186c48e4ae78c36 0x2c42574aed8786)) (q (w 0x2bbe3458656895f 0x2bc63f982c11229 0x2bce009800d020d 0x98257ac05b0671) (w 0x11b257bc39d071a 0x96c1d74af98946 0xa6454a43af84aa 0x1ef41f24afb95ee)))))))) (q (q (q (q (q (q (q (w 0x17243454afd8c4a 0x1ca257fc65d0cb2 0x28362088471141a 0x2c062bf857b11d5) (w 0x2c0e17e812312b1 0x19624a6c94d15fd 0x2c163458261079e 0x196e32d86010cb9)) (q (w 0x1976477840711f5 0x7ae01a827903d5 0x1b9213cc4ad125d 0xff421a46e580ae) (w 0x17562c885d4886b 0x10ca28dc4010a35 0xfec20d443387fa 0x13661ff84d88837))) (q (q (w 0x1072210c3fb0841 0xfec20f441d87f6 0x16ce2c785b2883f 0x36a497c61714ed) (w 0x185c53140db870a 0x298e1a18aec870b 0x168253bc3471605 0x161c2cf45a18b0e)) (q (w 0x8060dd82008b3f 0xbea0ffc1bb03fd 0xfd420842fb837a 0x10ae1fb842a8823) (w 0x16f20e8c1b903a1 0x16242df45bd8b12 0x16ee2c485ba8b7f 0x74a28bc58b0a2d)))) (q (q (q (w 0x6e40eb41d38372 0x7560dc81d483af 0x27521e0c1290781 0x6d41c049d5810a) (w 0x2bae2ae8aea8703 0x29324eec2d913b9 0x163c5014a4d8c3a 0x259e08a89669407)) (q (w 0x1efa1f6c3ed15f5 0x1a0c00547bf8366 0x19ee33d800a8d07 0x342005c6810015) (w 0x1a9406846818d46 0x1a8e374825281a3 0x94a352c6eb04a5 0x1bd413642538dde))) (q (q (w 0x1ba637d82fa84db 0x11c217dc6fd05f5 0x1d0423846eb8e7e 0x1bd63a284708ddf) (w 0x11c237dc74708e1 0x1dd428b44718e92 0x1cfe3bc85168dfb 0x145a3a0c7730a2d)) (q (w 0x1ecc2ff45178eee 0x17fe3da85fe8e8b 0x18ea3a3c7cd0c75 0x1f2431d47498fa2) (w 0x18ee3e7863a8ee7 0x1a7a3a2c7d30e89 0x1eb4136469f8f5a 0x1aee3b786ba84db))))) (q (q (q (q (w 0x1b12340c76f0d01 0x1c9435046c58e4a 0x34639280d08d43 0x1baa351c7c70d45) (w 0x1f2c36546eb8f8e 0x19ee3e5867a8d97 0x1bba352c7cb0d49 0x1f2c3a046ef8f96)) (q (w 0x1d063e587728e4b 0x1aa2349c7b70d25 0x1edc36646a98f6e 0x1b5e3db86d68d9b) (w 0x1cba394c7b70e51 0x1edc3c8472f8f6e 0x1bf63db86fc8edf 0x1e72367c79f0d9d))) (q (q (w 0x1e7c00547738f3e 0x94e3cf82528017 0x1cc237ac79f0de9 0x1d8c34147318ec6) (w 0x1bee3b186fa8d07 0x1a6a38ac7170e29 0x1c5c369469b8e2e 0x1b0638b86c08da7)) (q (w 0x1a5236dc7170db5 0x1c5c35646958e2e 0x1c5e46b80188d5b 0x621ffc3ff0031) (w 0x217c00c43fb87f6 0xfce1f980188ec7 0x621fec3fd0031 0x11d400c44018802)))) (q (q (q (w 0x1dd643b801888eb 0x623bbc8b90031 0x236c00c477991c6 0x1e7645280188f23) (w 0x623cfc8d10031 0x223c00c47ad900a 0x6641280188f67 0x120200bc0170901)) (q (w 0x5424040118022 0xf061a583c0802b 0x145a240c1bf0e7d 0x6fc3924517837e) (w 0x1bf60df86fc8e4b 0xfb239fca4d066d 0x15743ac43ed87d2 0x1ed60e48aa88eb3))) (q (q (w 0x1ede092811f0eed 0xc3a3e3c9c907cd 0x26943be81c9132e 0x5400b88de8f93) (w 0xfea3e5c90d0022 0x237a3e6c125023e 0x15523e7c125023e 0x1f4e10587d18c3a)) (q (w 0x17ec32082d90751 0xce2320c5a30c9a 0x9bc0f648059412 0x209610689d5047e) (w 0x182c3228adf0759 0x188c4c6831090bf 0xc72447c2f110ef 0x2642452c1e10602)))))) (q (q (q (q (q (w 0x1ef41f048b9937e 0x122c4c148d18c46 0x14a4295858704ce 0x2244212889491af) (w 0x238e2e085f491b7 0x27f432c82a307b1 0x77c18e43d98c7a 0x15b4449498d85fa)) (q (w 0x15b445849979136 0x15e447249c99152 0x15b448a49d58ada 0x15b44804a0991f6) (w 0x15cc4774a4d8ab6 0x47c3ba4aa991f6 0x1ef43124aed824a 0x169c103868a8f7b))) (q (q (w 0x170447186570aa6 0x154a57dc5190c32 0x2c1e2e08b038416 0xfc2584c61b0a32) (w 0x2bdc1f683c7878e 0x28ae0d18a2a87db 0x137a585c4b908a1 0x12dc5334b0d94fe)) (q (w 0x2c464ad84e2961f 0x7ce0f981f913fd 0x1782589c63d0cb1 0xb3c1304b158b6e) (w 0x43452042cf85b6 0x2c5e25b847085b7 0xf9a58cc1f715b5 0x16242f04b1b857e)))) (q (q (q (w 0x6e41144b1d8b0e 0xb3c3f84b1f8376 0x1e542d04b21921a 0xbe419445a18df6) (w 0x23e2086c10d0f2b 0x20f2591c57b0ae2 0x179a592c3c30792 0x7dc2a34b278b6e)) (q (w 0x5400b87769653 0x101c2284b2b8022 0x7d41954b2d80e6 0x27c04580c8965f) (w 0x2cce3328b129663 0x22c00884c50191 0x12dc288408b813e 0x6fc2948862966b))) (q (q (w 0x44416d4b378372 0xb6e03981368223 0x2cc22edc5db0a21 0xfd426e4b39899e) (w 0x1bac3c9859e9677 0x2cf613387938b0e 0x1bde16386a30ded 0x130626086eb0e95)) (q (w 0xa9a2cfc2670b3d 0x198c4fe42a787a2 0xf54589474b8b82 0x2d062e089fc967f) (w 0x29161fb83f51489 0x28125a1c58b0a51 0x151a5a2c591053e 0xa141964b478bfa))))) (q (q (q (q (w 0x14543a24b49850e 0x13602685469697 0x2d36144828515b5 0x2d3e03480ed0271) (w 0x14a45a8c77f0f81 0x2a1a5a9c5150c4e 0x12c0264a878732 0x2d5635e87c4809b)) (q (w 0xeda5abc3b1064d 0x1cc1154b5986f2 0x1224247852c96b7 0x29840718a4096bb) (w 0x2d861cc88c096bf 0x19944624b63921e 0x19ac4644b658cc6 0x149a5b2cb65122a))) (q (q (w 0x198c4184b67891e 0x2dae26785f696d3 0x214a5b6c5150099 0x133c2334b6f87aa) (w 0x2dce2cb864c96e3 0xfea5a1c5871685 0x19452c4b75807a 0x2dde012822a94b3)) (q (w 0x19d25bcc48509b9 0x2dee32c865f0b82 0x8ba5bec5c10cbd 0x18a25bfc1cb00d2) (w 0x8ba5c0c6e30f82 0x1f0a5c1c139151e 0x230c5954b859466 0x2e1e24285f09657)))) (q (q (q (w 0x2e262c3858b0a4d 0x2e2e15582b30de1 0x19625c6c6090cbd 0x18f433183a3137e) (w 0x27ee4fd8510971f 0x1ade35b871d07c1 0x1c7628385050f95 0x2bba5c8c6bd026d)) (q (w 0x19ac16e82d1077a 0x2e4e24187ca95df 0x2e5626184c90f95 0x20ba5cbc5c50aad) (w 0x18242a94b99874a 0x199c2e086551737 0x19543048550973b 0x199c5ce85c1030e))) (q (q (w 0x4dc494832c973b 0x8b454781369253 0x2ab415189f4951f 0x9823dfc1b30f7e) (w 0x1e42168c2dd05a2 0xb764848017002a 0x2ab64d0842108d1 0x15542a8829f0429)) (q (w 0x11ac4d084d4973f 0x146e2c9851a9743 0x207a5d1c2a30ba9 0x2e9e27f8ba5874a) (w 0x1a2c13083cf0cad 0x195a5d4c2df05a6 0x2b1a5d5c5c907ae 0x2ea42fc4ac787a2))))))) (q (q (q (q (q (q (w 0x184c333862e9753 0x2ebe05887ca975b 0x137221fc43f026d 0xc9a5d8c7810eaa) (w 0xcaa5d9c3b503f6 0x70418e4bb583fa 0xfd422488ca976f 0x17042fb4bb987ee)) (q (w 0x2ef610183389777 0x2efe4ad87bb0c49 0x3b426f4bc19676 0x16dc2a24bc3881e) (w 0x15440c38552978b 0x1f0a5e3c613030f 0xa8405c4bc98eda 0x2a525e5c18b0312))) (q (q (w 0x13643084bcd8c36 0x2f462d1864c979f 0x179a1f6c61b07d9 0x17045774bd38f56) (w 0x14c4d14aef8c32 0x21ec2b688829347 0xfb633283ec97ab 0x17c14f854f0431)) (q (w 0x2f5e3328a948a9f 0x299a5ecc08702b9 0x14425edc2c3097e 0x14d23b5c5e70ed6) (w 0x1c9c2084bdd95a2 0x9e432f47278cee 0x2f861cc888697bf 0x14ca5efc60b17bd)))) (q (q (q (w 0x220a5f1c5a703ca 0x18543184be58af2 0x2fa60ce854c97cf 0x14ca5f5c3d70cb1) (w 0x199c3184bed8a32 0x2fc628c853097df 0x85405782930181 0x2b5e1518ad697e7)) (q (w 0xbf430b8af5125d 0x2fd6336863095eb 0x2fde30d83c31625 0x6b25fcc05b0431) (w 0x61a1c5c38b059e 0x151a0c3c6150a32 0xa6455c4bfb92a6 0x2ff60d683c90cb6))) (q (q (w 0x1a2a5ffc6131625 0x26fc32d865915ae 0x300e20389b49803 0x13aa602c6690cb1) (w 0x1d7c2714c07924a 0x302e16185e69813 0x30360dd81bd064d 0x1892607c11509d5)) (q (w 0xfdc6078ac99592 0x304e07789cc9823 0x30444514c1587ea 0x306638487b8982f) (w 0xbc41948c1b8c4a 0x307e28c8610983b 0x13fc586cb0d0265 0x27ca610c0eb0332))))) (q (q (q (q (w 0xb843f349f3811a 0x308e031806f0482 0x2102612c6bd0265 0x3a4613c82302ce) (w 0x30ae0d181329853 0xd7c09b807310e9 0x30be07784e2985b 0x137e07584ff09bd)) (q (w 0x9845f5cbeb1081 0x2354326827f06fe 0x13d647084f509ee 0x13d427bc66111c1) (w 0x30c61fb8c0e89eb 0xc4227ac61309e9 0x30d65128c339356 0x63a61bc5c90cb5))) (q (q (w 0x189261cc65b054a 0x30c261dc7b10f72 0x1ee43134c3d924a 0x1d32620c925187f) (w 0x200a61ec4e3187a 0x13fc6134c439822 0x18943dd895b1676 0x9941298746984f)) (q (w 0xc3c1f383b50766 0x234c42e819d07c2 0x311617887070e46 0x13d627a8c2711b9) (w 0x152c467861916f9 0xfe41fb88d90b7a 0x10b6216855096fb 0xf9a613c6190b9a)))) (q (q (q (w 0x1dcc1298b7d0576 0xc8419287450e8e 0x273c59d84eb0a1a 0x18f4391895b124a) (w 0x23843e287bb0f72 0xec41da83b30c4a 0xfe4469885d07ee 0x2cec28683e08643)) (q (w 0x1f143dd872312b6 0x14aa190c3210c4a 0x170432a47738aea 0xc84451485d8c32) (w 0x441f94321916e 0x3cc1884b7d802e 0xfdc2bf844c988f 0x7243b94c4987ea))) (q (q (w 0x7a23b9c3f907ea 0xe7c4114c4b84f6 0x256c59d84ff11c2 0x13fc59d4c4d8f76) (w 0x31460b18822989f 0x2ca61fc83f71651 0xc863128c4d0641 0x196a629cae9119d)) (q (w 0x31444204c558b8e 0x2a46548882298a3 0x5ac12b825b1609 0x198430988d502de) (w 0x315e1b4863482d7 0x287254fca9f0f05 0x198430988d517d6 0x3bc4964beb8c7a)))))) (q (q (q (q (q (w 0x5ae5f5816a98b3 0x2fae1fc86390f61 0x237262dc63d1755 0x5ae27a832102d6) (w 0x200c62ec3610c61 0x31861fb84ea98bf 0x26a4f0c1af13c1 0x54c27682cf0592)) (q (w 0xeec0d8815707e2 0xe7457b836702da 0xdfc46a866f073e 0x5b639183e68137) (w 0xb3e05783d7031d 0x318e0d7809302a5 0xc425ffc66117fd 0x13ec1fa80f309ca))) (q (q (w 0x9fc330863d0c9a 0xd8444683a905e2 0xdfc0b18823138a 0x354007809b1082) (w 0xe94548409b81ae 0x1d843838923111a 0x30f206ac3f71862 0x208c44680e907ea)) (q (w 0x35445b839f0732 0x228c0b5809b1006 0x26e19088dd09ea 0x22da0b5c56b1651) (w 0x23544a643218346 0xd9c0db815686ff 0x23641b48bee89cb 0x184c0b5856310ea)))) (q (q (q (w 0xe1c1c1865889eb 0x26e04d88e08707 0xe1e1fa83f714b9 0x253650c841d0a69) (w 0x303a52ec4f71459 0x15f4039844d124e 0xd7c1b088751006 0xc82493c3f507ee)) (q (w 0x30ba190cc2d06b6 0xe944704a9187ea 0x137c617c823185b 0x303c3ad895b07ea) (w 0x30f630a8c5f07ee 0x1d54224850b09b9 0x28a42bb87811466 0x317e1fc83f507ee))) (q (q (w 0x15f415f87390891 0x16dc2e088d90972 0x21d462f88cd030e 0x18c41b38369116e) (w 0xfd41fb84ed1196 0x256c54847398c2a 0x1ce44018c0f0eb6 0x13dc1fb8c3d111a)) (q (w 0x238252ec8a314ba 0x2e8c32c4c3d8cda 0x19f25d1c6130caa 0x2234401887503ee) (w 0xfdc1ad836706ca 0x22341d2882298cb 0x256c54884df11c2 0x13b44018c0f0eb6))))) (q (q (q (q (w 0x228c1fa83f71382 0xe0c139837e89bf 0x2b40d780c3018e 0x200c3f388d90c26) (w 0x12ec25c80631082 0x11242268c310962 0x5ac3c58a330d0e 0xdfe1fa83f70ad6)) (q (w 0x200c1c1c36912e9 0xb942fc4c679862 0x12e42db87e711b2 0x11242a184b10976) (w 0x31a61fc83f507ee 0x200c0d18115026d 0x9046328369116e 0x17e42db854b03de))) (q (q (w 0x12ec3f382e500fe 0xfe41fb84b1088e 0x158c46c87610d7a 0x1d7439d878918d2) (w 0x168c470407f98ce 0x13d440144478bf6 0x236417287e700de 0x19f4446454b8ac6)) (q (w 0x308c12181ef03c2 0x19f603183f706ca 0x30a444683211301 0x5433e88b71856) (w 0x1bc3f384cd098e 0x111c27a8803022a 0x1fc22580630a96 0x15742b188cd11b2)))) (q (q (q (w 0x1af439d878918d2 0x21d463387610eba 0xfdc26f88cb06fe 0x228c04d83f511aa) (w 0x315a037ca5d119e 0x13dc037407f89da 0x22dc33288e080df 0xdfe06f89cc8643)) (q (w 0xb0c0c780ad0fcd 0x111e1f083e70762 0x208c33181a911b2 0x2cec28684ff11c2) (w 0x249463088410216 0x1eec3dc872312b6 0x304431288030f8a 0x1bc46e809b0642))) (q (q (w 0xdfc0aa43219146 0xbc461d437f87ea 0x30dc46c444b87f2 0xf842238a1d0762) (w 0x42c28688230352 0x2cec63084ff1082 0x1ee4391895b124a 0x235431287c50f76)) (q (w 0x22dc6268624888f 0x26c46e88e1088e 0x2374621832100de 0x2b3a037c8a300de) (w 0x26e2188519041a 0xc42190c2f10e89 0x2e14624444785e2 0xc72263c57f0c4e))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc18744cd83c2 0x14cc32681c117d6 0x2f4226fc2f10b46 0x15d431344f58c7a) (w 0x19f600a8b7c8a97 0x19f23dec7bd07cd 0xa042d9467d91aa 0x1f9e28c85348503)) (q (w 0x18c24c0cc3309c5 0x68c62c4a5d86d2 0xd944468803116e 0xfdc31889c706d2) (w 0x2702567c6131146 0xec45ff4b7d89da 0x22dc15f81a307ca 0x2a4444688e106b6))) (q (q (w 0x233c2b28b28970b 0x1e245c286310c2a 0x1d6c3ae872312b6 0x2df44018c310ec2) (w 0x2ca656788751146 0x18bc49387391119 0x184c40188cf0c62 0x24944e78c3102d6)) (q (w 0x12e42be8bb90e6a 0x2b3c43a8b291196 0xafc2f349279146 0x2ca61b38636959f) (w 0x2702493c4f7124d 0x2e1649388d90cda 0x2e1427680d51005 0x223206ac8a311c2)))) (q (q (q (w 0x256c4708a910732 0x22dc4518c310eb6 0x13b45944b8581aa 0x22dc3398b851006) (w 0x35649388d901aa 0x18bc4938c3d11b1 0x1ce44674b298c26 0x35446589cf02d6)) (q (w 0x2ca449388d9187a 0x182426f47399146 0x1d3459d84fb0c9a 0x233447085a30e72) (w 0x18c41b0888d18be 0x236461e80d51196 0x2ee226fc8a3124e 0x297443a47398a16))) (q (q (w 0x249c46c8c3d09be 0x253c44644df8c26 0x30f44018a9109e2 0x1d6c4ad892711b2) (w 0x35426f88031862 0x17040c3494f9146 0x291446788cd14bb 0x1e244a7887502d6)) (q (w 0x228c618875d0e76 0x137c401892711b2 0x18c206ac0d51196 0x305c46e416b86b6) (w 0x198c62d44df81aa 0x253e0e08538924f 0xfca522c5cb0be9 0x8fa594c081011a))))) (q (q (q (q (w 0xf5c50e420d841a 0x1bc46a81a90316 0x210447084df1006 0x62a5c2cc610216) (w 0x311445b83c90362 0x21040858b851046 0x1f143dc892518c2 0x228c037844b0c4a)) (q (w 0x35446e84df1006 0x1eec4ad8c4e80df 0x35606a88dd0c4a 0x2232225c1a91081) (w 0x208a037c06f185a 0x18d2037c06f01aa 0xc0c3ea40d586aa 0x8fc120833d066e))) (q (q (w 0x233c43a820b06a2 0x1bc46a85670afe 0x14d401783f289bf 0xcdc307830500a6) (w 0xcf2451c06f0676 0x21d41058b29060a 0x1bc2b3857f119e 0x14d462585309653)) (q (w 0x3cc628460d8c1a 0xfd43dd895b09c6 0xc1430680dd0c4a 0x232c047808307e6) (w 0x18c0a58143098e 0xd1c446835110ea 0x20e037835511ba 0x42c0aa844b1045)))) (q (q (q (w 0x138c27580df01e6 0x1eec3dc895b124a 0x20c1fa83f70c4a 0xd1c1aa888d11ba) (w 0x37c513408380de 0xbbc30781590a6a 0x186c1ea89591146 0x2494275810b1082)) (q (w 0x18943e287b90e0e 0x52e041806f07ee 0x5660378a771081 0x13aa0a5c14b111a) (w 0x187446744c79592 0x228e105823e8c1b 0x159c43a88cf03c6 0x2372513c06f0afe))) (q (q (w 0x1bc041814b12fa 0x185c27b86328107 0x3104275414b80de 0x25f61d883de89ef) (w 0x42c27bc3f709ed 0x1bc09188409593 0x23544df873e970b 0x9ec298473f80de)) (q (w 0x2ee42e78a529773 0x112c29a865f0316 0x289447088230c7a 0xf5431287bb12b6) (w 0x23540ac888d1082 0x2e1428c806f0c3a 0x1cfc13d853494a7 0x294c46e835517e2)))))) (q (q (q (q (q (w 0x9ee28c8b8500de 0x193226fcb2909bd 0x294e31e85a30cc6 0x13ec1c388e111b2) (w 0x1f0c4ad8a331676 0x2ca62b386210f76 0x186c32f83d51081 0x150c47085b70c7a)) (q (w 0xfdc31087b9139e 0x14c25dcc06f07f2 0x183c32c865f0bd6 0x21041ea89590c16) (w 0x21d41a8806f0c36 0x2ee42b0856911b2 0x9ec4678b8500de 0x2fae5fa88e08bd7))) (q (q (w 0x1bc30b856311b2 0x2fae30b8bea9823 0x7bc2a34c1780de 0x1cd442089cf12ae) (w 0x304460b88d9070e 0x23741aa84ed1196 0x2e1413d88cf0bd6 0x1bc1fc83f70106)) (q (w 0x13ec2cb893e8107 0x256c3be8a390a4e 0x15bc1c3873711c2 0x9ee46683f907ea) (w 0x52a1c3c6610c65 0x20c13d88cb09da 0x7bc1058c528297 0x21043b9895710ea)))) (q (q (q (w 0x13ac0ac810b111a 0x1ee43be8925139e 0x23742b686210f76 0x233403783f70296) (w 0x170449c414b8106 0x233c037861d1082 0x255c420427b91b2 0x13ac574810b03de)) (q (w 0x1bc1fb8925139e 0x9ec2ad8c3f0ab6 0x149c27d8b7284f7 0x9ec5f588dc8bd7) (w 0x2334037814b11b2 0x2d44312414b8106 0x223446e88750ee6 0x52c1a3835506a2))) (q (q (w 0x20e04188cd00de 0x13fc4708a1d1045 0x1eec46a895b1676 0x52e03782030c42) (w 0x1dce3b9877d15c1 0xcf20a5c14b10ea 0x183426f49398416 0x238226fc06f0ace)) (q (w 0x183603786171386 0x356276861701a9 0x256c519873909b9 0xfd431087bb0f86) (w 0x183446e88cb09be 0x1f3413b873e89bf 0x1cfa39cc08300de 0x1f34470851914f2))))) (q (q (q (q (w 0x1ce603787390106 0x20c39c841709bd 0x105c4658a271592 0x237404187390062) (w 0x118446544df8c1a 0x20c0ab81531652 0x1da4225860d11ba 0x256c49284e301be)) (q (w 0x13fc3dd87b91046 0xfd41fb8bc10c4a 0x1ce630688dd119e 0x1cfe0f080fb0639) (w 0x56a26fc4df0e71 0x9c412147398132 0x1bc0a58956927f 0x137c466860d11ba))) (q (q (w 0x21040ac888d0216 0x18843dc892509d6 0x23741fb827b0ada 0x52e26f88cd0c1a) (w 0x21d41aa877311b9 0x52c1a3888d06a2 0xde41ef415980de 0x137e28585e884f7)) (q (w 0xafc306c50d0f8d 0x13ec4708a5311b2 0x18a43dd895b09ba 0x23341fa835511ba) (w 0x22dc1a8887502b2 0x566037814b069a 0x19f426b816901b9 0x55422b85510b86)))) (q (q (q (w 0xcc410983f301f2 0x1874209857b11b2 0x1f342b488cf0a32 0x23342bf88cb082e) (w 0xd4443a81590aea 0x1bc0a5835511ba 0x115c1bf40dd8106 0x233c28c861d0aaa)) (q (w 0x232c20b87cd0ad2 0x5642ba88cd0afe 0xd5446e835110ea 0x374041806f0296) (w 0x273407988230896 0x23741a3888d07ea 0x376037814b06aa 0x37422a85c10aa1))) (q (q (w 0x2334467861d0a32 0x15d42b488cb11b2 0x21d40ac857f0af6 0x52c1aa835111ba) (w 0x200a041c06f0106 0xf8206ec083182a 0x186c54e414b86f2 0x186c1ea834082b3)) (q (w 0xd140f08a0e82d3 0x3ac1cb88228663 0x228408a893c86ff 0x112e077893287e7) (w 0x25aa169c2d3071d 0x3344ff4455815a 0xc9c5d9832b0766 0xb5616482d488af))))))) (q (q (q (q (q (q (w 0x28742e282cd0be9 0x81c16682408cfb 0x1f3630e83388ee7 0x10d2411c615147d) (w 0x118c23684a900aa 0x232e30c855080ab 0x2bac21282210899 0x123e2478470919b)) (q (w 0x17042abc6190aad 0x20841d2888a919f 0x7a246cc0eb01de 0x14c413b896b807a) (w 0x193430489c38a66 0x20824ffc66d0b46 0xa4c11f4a27874a 0x2a76502831b0486))) (q (q (w 0x12ba564c5190fa5 0x6943ed44af898a 0x39c07a86849653 0x5400b87ac96a3) (w 0x24025b9c80f0022 0x2f325c2c5670af2 0xdf41304bc1937e 0x2fae326827f179b)) (q (w 0xb76484801105b9 0xae01a802b0471 0xd601c802d0471 0x13ba4ccc1211331) (w 0x2560a98157012a 0x1b3408c8b2f03a5 0x2cbe3788a5f0d06 0x1d141888b510e91)))) (q (q (q (w 0x189c3e287bb0e0e 0x3046263853d0a7e 0x305615284ad0ba9 0x2494195804f09d5) (w 0x4643e287b90dce 0x308e330886c982f 0x2702614c1150655 0xf5c1c74c239846)) (q (w 0x3ac40c88370cb2 0x1d1435d86390266 0x454195870b0e1e 0x308c315862d0346) (w 0xd2442d87f910b2 0x6f40dd835b06c2 0x18ea315c1bf10ce 0x24c42a462d8df6))) (q (q (w 0x308e16182bf0fba 0x156c42a833110c5 0x2d543134c2d8ad2 0xe8c4364c3b8266) (w 0x1d8c0818ad4987b 0x30fe17e8125023e 0x1d8a620c6610709 0x20dc40c8129020a)) (q (w 0x4ca621c0d3032e 0x9c401a46b78d6e 0x2aee55d8546806b 0x151a622c3bf1779) (w 0x31260df81bb084a 0x2d6a625cc4110d9 0x1fe25adc1b90376 0x42c06f813b1876))))) (q (q (q (q (w 0xec457e413b8326 0x313e3328bf6989b 0x26361a281031319 0x3146092811f0ec5) (w 0x216c629c39910d9 0x31464c68c5098af 0x2b9a62cc345141d 0x31444338c5903b2)) (q (w 0x40c3b14c59868a 0x82462c8c5b81f6 0xbf430d8c51067a 0x30f4130433d868a) (w 0x247456c886706fa 0xb411f491d868a 0x4a441b4c3d83be 0xd1419a8c3d0ec6))) (q (q (w 0x168c4364c5181a6 0x218c434853918b3 0x65c61d855b0ac2 0xec082881918ae) (w 0x82c3b1886503be 0x34c628833900b6 0x21ac17e891d0216 0xcf43fc83451896)) (q (w 0x2814436433d81be 0xa5411d491d90ce 0xcf630d833c98a3 0xcdc09381290ec5) (w 0x77c48e820307a2 0xcf41a282fd063a 0x14bc0f5433d906e 0x133c06285f708ce)))) (q (q (q (w 0x218421188690fba 0x151c15f82bd00c6 0x273c58f822b16b6 0x18a43e287b90dc2) (w 0x21540df81b90376 0x1fe40918836818b 0x2b020f5c61b15b2 0x31442d452f8422)) (q (w 0x1b8458f82a915ae 0x21ac30d86270f8a 0xcf442a81eb1896 0xa7462982fd063a) (w 0x2b5c1538836818b 0x8440628864854f 0xaa403687dd054e 0x1f143708b1f0456))) (q (q (w 0xbf40dc81bb0c4e 0x186c0f5833d10aa 0x218a062cc4b10d6 0x15a42ba88650a5e) (w 0xbf430d8ad7018a 0xcf442a8c4b10d6 0x18745638836818b 0x2dac43041eb85fa)) (q (w 0x10f42cb88690fba 0x14ac2a382bf057a 0x273c58f822b166e 0x1eec3dc86e10efa) (w 0xa5442d86230f8a 0x6fc0dc81bb077e 0x1f72153c51d0ad2 0x30ec0ca813b0182)))))) (q (q (q (q (q (w 0xb43fc813b9032 0x1d8c0818033020a 0xce414e8293041e 0x21942b480df054e) (w 0x2154625886b03d6 0x42c17e8ad7067a 0xa9e0628ad901a6 0xcc082802d0275)) (q (w 0xa74149820f0ec6 0x7ac432856901be 0x215406280d30216 0x1fe4625886b067a) (w 0x2b641538863187e 0x216c62186b68067 0xcc19c83b1077e 0xa9c4318c3f0ff2))) (q (q (w 0x37c17e8ad90216 0x133c4344033818a 0xca062c7dd08ce 0x108c06240338c36) (w 0xaf403188610806 0x2d6c2718547057e 0x256c4e78b1f0456 0x1f143dd87b90dc2)) (q (w 0x6e40dd85690c4e 0x216c19e8855037e 0xd1c3fc80df0686 0x316625886b0066) (w 0x17dc43185970a51 0x1f742e284cf0a5e 0xafc15e886110d2 0x1df458f8b5b0552)))) (q (q (q (w 0x6e43e287bb0dc2 0x4ee313861d037e 0x21a443185c50a5d 0x187409d857b0aea) (w 0x21ac062813b90ca 0x216c19e88551896 0xcc1a387f90686 0x7ae5c08b5a818b)) (q (w 0x165c5a98c5910c5 0x21a43ee84cf0bee 0xaa415f82bd0b6e 0x1b844e78b1f0a8a) (w 0x6e40dd87c50f72 0x18a4430886b037e 0xcf442a8c2d03d6 0x216c1a387f9018a))) (q (q (w 0x312c43580330686 0xd1c42d87f90276 0x312c43580330686 0xce48e833d10aa) (w 0x37c0808a8b1031 0x21ac31487bb12b6 0x4ee4ad8ae0818b 0x15ec0f5c2bf163d)) (q (w 0x7842d18bec841f 0x15cc2b3886310ca 0x189c60c832a854f 0x2a7219ec1bd0376) (w 0x14cc4308ad10132 0x78443385a3054e 0x8fc1038a048687 0x15e41538868877f))))) (q (q (q (q (w 0x6f40dd8c28854f 0xa9c2bf88548c47 0x1d8e30989c6854f 0xcaa315c62b12e9) (w 0x21ac3fc81151836 0x6ec01988590c56 0x186454a491d837a 0x1a5403b4a9d8b82)) (q (w 0x2c7c2de82bd0f46 0x15a462485450456 0x21a454e88651583 0x1ee437089cf041e) (w 0x30341d886250f8a 0xd6442a885b1836 0x6ec48e812d06ba 0x6fc0dc8009000a))) (q (q (w 0x2164315886b0496 0x6ec560491d8066 0x6fc0dc8009000a 0x273c3e286e10496) (w 0x13a42a340058f72 0x273c0df81bb0013 0xd0c431424b8f72 0x1442a824b0ab6)) (q (w 0x175c48e81150ff2 0x21ac3e286e70656 0x6ec01988590c56 0xe6442d8625037a) (w 0x3032002c62b10d6 0x2a741d886251832 0x18ac435800510ca 0x21aa002c03310b2)))) (q (q (q (w 0xefa125c62b0c4a 0x2194431809903c2 0x15842b6886110aa 0x21ac43382a70af6) (w 0x14434891d0c56 0xd0e1cc885a854f 0x1b840028869041e 0x18ac435824b0f8a)) (q (w 0x6742ed87c6877f 0xe9427d885b1032 0x14a42cb864d0732 0x1443481bf0372) (w 0x1f0c3b687bb0efa 0x21ac125863d054e 0x316c63145db8c56 0xb0c11c87dd040a))) (q (q (w 0x6743e382a91846 0x219c50283a51032 0x42c0028869123a 0xa9c0de81bb0656) (w 0x21542ed886303c2 0x1f143738837077e 0x2164315886b0496 0x188a002c3430066)) (q (w 0x216400287f91836 0x16315886b0066 0x31600286610189 0x6ee16181a50f8d) (w 0xcf408580c518c5 0x20dc370820f10aa 0x18840dd87dd0f8a 0x1984435803310b2)))))))) (q (q (q (q (q (q (q (w 0x199442d866310d2 0x4543fc40c5800a 0x216419e80c50497 0x14330886b0066) (w 0x3141ae824a818b 0x1f14370820f10aa 0x21a44358621067a 0x1994331866110b6)) (q (w 0xce002803310b2 0x784062c64b0a65 0x215443288630a32 0x21ac2bd85610ada) (w 0xcc331866110d2 0x281c2f34005800a 0x83e24c841c8067 0x318a125c66902d5))) (q (q (w 0x186432c42a786ba 0xd0e1038b96867b 0x14cc29a84991405 0x19ac2e085b4877f) (w 0x27d41de8ac48b6b 0x1443645db872a 0x4940408152800b 0x24762db85de8c57)) (q (w 0x18d24fac5c1178d 0x188a503c61706a6 0x215c0dc8a5112aa 0x2642774623800a) (w 0xc3a4aac15702a6 0x18943e28ac18e0e 0x1442b81b9037a 0x13f459a486b90d6)))) (q (q (q (w 0x1c143aa8a24958b 0x2c7e1a7863095c3 0x21aa59ac86b0c2e 0x188c3fc836712ea) (w 0x2cd64358b3510b2 0x312459bcac10f19 0x215c0dc81bd0ad6 0xcc0f54b81800a)) (q (w 0x16dc15f857d0972 0xec454e865710d2 0x26941874033981a 0x6f401981eb8e16) (w 0x185400288570372 0x18f44358b8110ca 0xce4368b3510b6 0x21ac0198b7d10c1))) (q (q (w 0xda442a86230ff2 0x25d431187f910d6 0xd4c318403390d6 0x6ac55841b98c2e) (w 0x20dc3ee8869099e 0x18c03682a9057e 0x206409c83e7143a 0x3bc4338a250346)) (q (w 0x1c6c38287550d76 0x1442b8a2f134a 0x218c2d188688c47 0x21845ad84070afa) (w 0x138c27d864d0c46 0x1b8c3aa863909c2 0x1bfc38187050f62 0xd543fc80ef145e))))) (q (q (q (q (w 0x185c0df81bd0c62 0xcc42c81b910aa 0x2cd442d886b10da 0x21ac330800510ae) (w 0x1874297400590da 0x6f621184688067 0x200a01ec03d0839 0xfe428b40838106)) (q (w 0x145e1fc86fc837f 0x1c92240c3f90901 0x127c14043f987f2 0x14be1a48af48503) (w 0x20a311cc310105 0x198c54e46fd9522 0xe1e30983868e4b 0x2ba2125c6130495))) (q (q (w 0x156c5b647dd8ab6 0x200e30c8b9c8ff3 0x2b1a40cc619160d 0x184c60248378c3a) (w 0x215e30a8c1e90ab 0x1cfa247c587091d 0xd44315473f86ba 0x216631e885e8c57)) (q (w 0x209242dc55b16a5 0x15dc5964825801a 0x16862c385a090bf 0x176a430c61b171d) (w 0x186c60045db8cd6 0x219630c8b7a90c7 0x1cfa433c61317dd 0x157c58c43018602)))) (q (q (q (w 0x209604288248e7f 0x2ab2243c487170d 0x23c2434c4690076 0x1fc2435c5690aea) (w 0x1faa436c885012e 0x237a3f5c7e90ab6 0x11c2517c885010a 0x1134259806716a2)) (q (w 0x11c2259c0050892 0xbc45604a9189fa 0x99c2458792953b 0x1e0c29585290bb2) (w 0x1cfc18f806f153a 0x14540fb855f0452 0x297c2cd85bc8bb3 0x1e6e002879b0b12))) (q (q (w 0x137254ec1cf0625 0x2ab62038a119422 0x17ea393c0050e4d 0x26ac18b4ab185be) (w 0x2b0632684fb09c2 0x184c1d189271609 0x2b1e33688c3107e 0x2baa574c1f715d5)) (q (w 0x2334295474f8e9e 0x1d4c4e7873b0efe 0x233628a8a390e9a 0x2bd629984970079) (w 0x28e42718b511521 0x186c59f4b07800a 0x150e21285429633 0x45409a4b2d8a2a)))))) (q (q (q (q (q (w 0x18f4332833c966b 0x2cfe0258548867b 0x22d45a9ca7710a5 0x2db644f881516b7) (w 0x2dee0408209047d 0x18845c0cbc90a21 0x2e3e21284ea970f 0x63c0c881a902dd)) (q (w 0x45c17c832a8323 0xa3614685be972f 0x1433b86a701ed 0x2f261ae8954973b) (w 0x2f625f6c26503ad 0x15cc4754bd98206 0x155a4eac9d511ee 0x173c32f4c018b9e))) (q (q (w 0x45c08c8b9c980b 0x82c5654c0d822a 0x99c2d04c198696 0x2aba133c5df0bce) (w 0x9f45e64aaf87ae 0x62c4bc81830542 0x122c2cd898284fb 0xa86002852b0a52)) (q (w 0x24825e6c7330855 0x140f94c1b85e6 0x235e00288d683e7 0x2a33bc0050ced) (w 0x1433d400b800a 0x1a1600286848cf7 0x1a0a520c0051481 0x143784683800a)))) (q (q (q (w 0x1bce00286f28de3 0x1a8a52fc00514bd 0x1435246a3800a 0x94e00282528d4b) (w 0x2e2a4c1c0051305 0x1437b4b8b800a 0x2d7e0028b5e8def 0x3042088c0050221)) (q (w 0x1422b4c11800a 0x2d460028b5088af 0x237a002c005165d 0x8241204b2f81f2) (w 0x1b640ff4c1f8102 0x156c4554c238d06 0xd4445a4c299152 0x1a0c3784c2d902a))) (q (q (w 0x30fe1aa88229863 0x310e47784bb0fe5 0x1a42624cb5108e1 0x1a0c3684c4b8cee) (w 0x184c5514c5383a6 0x316625c85e698af 0x56a316c62d0e89 0x27cc3e788df0102)) (q (w 0x300e28a8c0298b7 0x2dca62fc68508e1 0x2e2a5b9c5070a0a 0xf841f38c618766) (w 0x319e25c8a0c98cb 0xc4a634c3c90fed 0xbc11d4c6b8392 0x1c442ab402f8482))))) (q (q (q (q (w 0xc440128c5298db 0x19ec3574c53861e 0x22e41018a228d5f 0xd1c56a48b9866e) (w 0x26fc32f4a238206 0x31c62028c5e98df 0x1074018803b02b9 0x24e630e893898e7)) (q (w 0x31d617881150651 0x31de48482e31101 0x11e4298803d0a65 0x23d201ec5930b1e) (w 0x18745814c798a72 0x154c02f85509607 0x10aa63dc5930b22 0x57263eca610e5e))) (q (q (w 0x1c5a63fc15b01a6 0x286a640c11f024a 0x15a463b4c8383ee 0x12fc5c34c778ac2) (w 0x321e07789ca990b 0x2442644c6711221 0x184c32b4c8b8cca 0x7dc1164c8d8cd2)) (q (w 0xce45fc833a991f 0x2a7e54f852897f3 0x1422648c4071199 0x3a44174c93873e) (w 0x3cc44740e990ee 0x186c457839f105e 0x32344868c7717ae 0x24442ca859107d2)))) (q (q (q (w 0x31de5eb891090ef 0x2264646c25d156d 0xc3a43bc877192b 0xbc41178c9793da) (w 0x186432b4c998392 0x2f363428bcc9937 0x24442c785950c99 0x25ac2984c9d89f6)) (q (w 0x163c12c896b8a66 0x8c42994c9f8b26 0x164430c8c768463 0xfa643b88ff07d2) (w 0x265243bc0ff02a5 0x2f5a4cac7171902 0x186432f4bd78c32 0x17402c819098ef))) (q (q (w 0x15c0c84ca18026 0x31e2651c01300b6 0x32962c78403080e 0x2132653c47d0865) (w 0x165432f8ca987aa 0x198c4884cab8b22 0x32be26785f3195b 0x163c2c88c7b194e)) (q (w 0x97412c82e705d2 0x232a653c61907d2 0x329e65385930b22 0x32c641783a51221) (w 0x29045ce850314c1 0x1864626865e9967 0x2f1c48682a90b2a 0xfa446185930b22))))))) (q (q (q (q (q (q (w 0x42c08082a6989b 0x1b9c50d832d1132 0x7bc45786250f8a 0x197c2a983b107aa) (w 0x164c2c885950c32 0x20bc407884d196b 0x6940ce81a30fda 0x16445e3890d189a)) (q (w 0x329c1f488c30b26 0x23d44b48532989b 0x164c2c7825f04ba 0x164c2c88b0292d3) (w 0x16541d88c769607 0x48c19b4c778b22 0x68c4614ca786a2 0x7041504cb787d2))) (q (q (w 0x264331823f1212 0x24445c788e90cb6 0x1df446a85850b22 0xd741da83b30a2a) (w 0x156c1d88cb7101e 0xf9c62688ff124a 0x1c8c15487bb12d2 0x230c30d88af0f8a)) (q (w 0x32e631287b907d2 0x40427084ff105d 0x23a404c815301be 0x32e4085832515d6) (w 0x64c65b880f06ba 0x1f1439182a907ce 0x22bc4e787bb12b6 0x230c31287b90c36)))) (q (q (q (w 0x313447f896907d2 0x1f1439182a907be 0x32de1f488c30c4a 0x94c28a87470e89) (w 0xc3c1d981cd0b0a 0xbc45d982a907be 0xfa44618c4d11fe 0x1eec38387231973)) (q (w 0xc3a65dc7c50dce 0x23d42998cbd8382 0x32dc44c82f11976 0x1f14383861b115e) (w 0x32de2c9858f0c4a 0xf7a65dc3b51305 0x18943e287230552 0x197a65fc3e91186))) (q (q (w 0x16442ca8cbf0762 0xbf419c4cb7996e 0x1f74274832c997f 0x330e04c81529983) (w 0x24aa662c09911d1 0xda440781150346 0x18c41d888af1132 0x198454a81b9138e)) (q (w 0x184c1f488c30b22 0x32dc4868911198f 0x33265fa8910996f 0x7ca665c66d1221) (w 0x8ba0f9c2f305ea 0x32b432b4ccd838e 0xba42c885951952 0x32dc1f4825d04b2))))) (q (q (q (q (w 0x2bac47a46578c36 0x7042c9858f0a66 0x7dc37089cf0452 0x18a445787c50f72) (w 0x22042b482a90cae 0x195e65b8c4d11fe 0x13aa625cc4b00ed 0x23a2654c4290232)) (q (w 0x163c2c88657195e 0xfa465b82e705d2 0x23d232bc25d04b2 0x199c64e803d1922) (w 0x313447f88e90ad6 0x243433385f3099e 0x220417382e90cae 0x9742c88259196e))) (q (q (w 0x196a01ec3e90b1e 0x68c1f246578b22 0x32be07c87169923 0x32de07c811d18c5) (w 0x30c0a9817912f1 0xc9a667c0ad0242 0x2d1e37389cf168e 0x1f1437381f71981)) (q (w 0x8c2668c7b9139e 0x8c601e85930b1e 0x27dc2994cd39102 0x164c2c789691102) (w 0x147401e81ef0552 0x27dc1188c9e93ef 0x8c631387c50dc2 0x23fc118856919a5)))) (q (q (q (w 0x16e44c14231989a 0x265407f809493ef 0x22bc10481230c36 0x2134407882f1972) (w 0x68c0ce83b10fda 0x1ef41ef8193034a 0x1c8c3dd861f0552 0x189c3e287070dce)) (q (w 0x23fc2ad83e91186 0x8cc11888f5189a 0x39c62f4233807a 0x287c1198880932b) (w 0x1b8401e81ef0552 0x23d42ad86270f8a 0x8c662688ff0462 0xaa43de819d1961))) (q (q (w 0x8c444c83e91186 0x8c4663890c8463 0x329427342339222 0x133c47481a3193a) (w 0x163c2c885f30962 0xfa417482e71186 0x864006830b03d2 0x8cc626803d04ba)) (q (w 0x243466580ef04b2 0x96411982e90462 0x33220f4c25d07d2 0x185c12c82e906aa) (w 0xf412e8233042e 0xfa4118890d189a 0x2f3a0f4c1e9101e 0x16540f4889905fa)))))) (q (q (q (q (q (w 0x864009859308fe 0x97411982170c2e 0x8c44868c4d007a 0x287c3c28ada807b) (w 0x24442c88c5683d3 0x8c65378448842f 0x16644c142338a4e 0x72418742598b36)) (q (w 0x24341cf80e885cf 0x186c33f40e9842e 0x2132174c5910b2a 0x19ac32b83e98792) (w 0x195e4b4888089cf 0x19fe0e5840f0a55 0x1e160fc84290fb9 0x17d448886631211))) (q (q (w 0x242401e858f0b22 0x287e33d86f88fbb 0x1372228c07308a1 0xbc40744a6f8a1a) (w 0x199444c82e9115e 0x15ec4078911191a 0x1f7410b890d1102 0x43c089868481d3)) (q (w 0x3a607488c285d3 0x9ac3784bcf9922 0x2c5c2a285e90522 0x1a0c34285fd05ee) (w 0x1941148b970656 0x45464781f700d2 0x186c30c88af11fe 0x16442ca83b10cbe)))) (q (q (q (w 0x1b8437388d50b0a 0x1eac3dc89cf0f8a 0x15ec40786290f82 0x1f7410b890d1102) (w 0x18a43e28723179e 0x2434440857b101e 0x196a2cac7dd042e 0xafc0744bcf8762)) (q (w 0x3a63ee88810b2a 0x297a2cac4031399 0x186c65546938d26 0x3b40238a40989b) (w 0x24cc607813701c6 0x23542c28a61022a 0x31344578c9d901e 0x1f1435e81a3158a))) (q (q (w 0x1f0c3b687b9124a 0x24343ee880f0c52 0x3bc64a4c9f842e 0x85c486880f1396) (w 0x325664f88c30a1a 0x22bc64a8ac51939 0x24943e286bd189a 0x18a43e1876d0f72)) (q (w 0x32563ee8217121a 0x2e6264ec047181d 0x327e25b85110a02 0x14c444c84031825) (w 0x32542b688f512d2 0x85c48685930b1e 0x3a607487dd101e 0xf821bbc37702bd))))) (q (q (q (w 0x1fe426347dd8762 0x15fc2b986568ff3 0x2f2232bc217121a 0x13bc0aa480f8202) (w 0x70c07380049827 0x223c18780250392 0x1c1c37388d50b0a 0x85c48686290f8a)) (q (w 0x7dc5cb488f85e2 0x329647f8005192b 0x304a655c071089d 0x23443b4c1380c6) (w 0x2e660ce8b9890ef 0xf42c7859116d5 0xaec1d9898296d7 0x16143e383e1050e))) (q (w 0x327c3e2872311aa 0x22bc31487c30eda 0x2e6410b890d189a 0x230c48489111132) (w 0xc53 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,13208337187768711299095),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,6789194545579405975685),(23,828759099802173573),(25,1071983720276615343),(26,6789181034780523929733),(30,1925297),(38,13208337187768711176199),(42,8818579613908676976836),(55,1491011),(63,1121531560635736217),(65,548888),(68,6789194545579271790725),(69,4746623650774252489188737853563013),(74,74960189938586197033123985),(77,1040457421494231175),(98,1157564207824912548),(104,15975105562108967944211),(106,136902688039065),(109,100067639189659),(110,8120721461),(116,1925272),(134,1396149973036507155),(136,14647012062339038109700),(157,22885113960),(165,1441219505086226464),(172,137454926880927),(176,155039394127890),(180,824256599485046934),(181,1153058410314866869),(182,238048629882912),(187,3394507171931351056396),(195,136905171460325),(200,539799287967762446625228865678),(214,77379886400858658216075421),(220,140754199961769),(221,544997684298653713),(222,972888033585070151),(223,222108194734179),(232,10773132750418941878276),(233,10773348923201055662084),(234,10773348927599102173188),(235,10773348927599370608644),(244,272378244514577812723161440294),(245,170977615298596),(249,2150190453584401461496005454520324),(255,10847144907794660253702),(256,10847144912193109417990),(262,8523224517304988532871),(263,130305551278212),(267,2040043),(275,22818234460),(280,13171443686975231017028),(281,267426484283635819374929559620),(293,16711688373),(297,1806001728584532012),(300,34156176271758433135837230),(307,911158025127196121158239486018),(310,15680218877804174147596),(314,5213203265182545509298726564601992),(316,131401304367238),(317,1441219505086226480),(318,4746628589234676002875033202638996),(320,138554573168781),(326,201218077802535),(336,59152937987188693109471610799615492132),(339,54710129053215347442876561),(359,788217906391597201),(360,1085496166010273969),(361,8892384585358490443921),(362,1053948428160475305),(365,10330505466592283009046),(366,1080983771162443888),(371,1387164214124494889),(372,1842008533156159492),(374,4868350291209779315007319813783688),(381,14905230450026009223186),(384,1031423831812808851),(388,34154847944022551831978004),(400,1878068121399910453),(407,31435871654545605177688086),(408,1031424932129874068),(409,315282213841453078),(411,855785096552431766),(414,139103724642494),(415,163283651395616),(417,9076883578782177681577),(443,155035367604251),(447,869294238381318165),(448,7674552683927042113669),(449,140754199847065),(450,140754199961781),(451,139104932790456),(453,77379886400858657075208337),(455,128655008579741),(469,1135012671294636187),(471,138550546129052),(477,1053948428495978655),(478,128655814025388),(479,623994323798635236740813848712),(480,869295344739147911),(482,13208364209916567396422),(483,9445602261634255282336),(492,77380587615828638147461278),(500,15772164287),(502,9335106449725059424416),(505,58035265456530580094386199),(508,216060880781411),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(520,11953940561512800755716),(525,125358017413317),(526,112163609419908),(527,125357748953220),(528,125358017388676),(533,1468229558448218118),(534,9076870067985174880457),(537,113263121064070),(538,126457663250566),(543,84627796074365790785314838),(547,169328482099220),(549,1261038135790534681),(552,99135754491495030840434713),(554,571988146213632262875227684999),(555,3456759802610970310560007358970267057571020804),(568,224307486228546),(570,112709740839044),(576,224307217989731),(579,27985059917),(583,224307687694402),(599,8781582534722819711121),(601,54500498020113131516538543423025913877),(608,33853834023786599407960080),(611,8120746006),(614,8449437547608159887508),(620,14631461010),(623,13577312604388730839088),(626,75263602133731558665928852),(627,16175161537),(634,1153060609002873052),(635,66527433351190),(636,990912328638914717),(651,218259904036963),(653,15436906723),(663,1121500773102297223),(673,13208364209916567371849),(677,206716307021865),(678,43984022143005),(679,131404995559591),(683,130857387475110),(714,13221437460),(719,1639371844329504817),(720,490947340065587244),(729,1135039063399170220),(730,623994626214580123324206416044),(733,201218144985190),(734,201218144985134),(735,201218077802542),(746,1080995317645164718),(748,886454532439467932373360123940),(749,8892384591956030169248),(757,7221171720673890716718013046562884),(760,27985150020),(767,237502699683890),(774,544992735758131248),(785,22951780407),(788,1080993116070936628),(789,6752269527285920596103),(790,126034427845963267241885746),(797,27112988730),(800,42540427911503349861769561325069213852),(808,135255903658143),(811,129204763828297),(813,17181819070),(814,138553767559237),(827,1751936540138848260),(828,8080529675635695730830),(829,1769950938648330244),(830,633901773564598947742079066269),(831,13134550210374361489413),(832,15827531609519291531283),(833,1823994134176776196),(834,1842008532686258180),(835,3514711),(836,1950087779065298969),(837,16845750444),(838,11843318661460032880688),(839,414348759582031892),(841,1193512179262144556),(842,3350793),(845,3350799),(847,3481873),(848,3547409),(849,1751958533056086060),(850,1769972931565568044),(852,3252501),(854,3350805),(855,19949268380100378662846468),(856,3350807),(859,2398355970353002627092),(861,3514649),(862,3547417),(864,3350811),(865,833265441161150488),(866,3547421),(869,3219749),(870,3252517),(871,3285285),(873,3350821),(875,3252519),(877,3350823),(880,3547433),(881,3481897),(882,113260906021007),(883,3547447),(884,14757656497436332810258),(885,213862125764674),(886,1135006623576825877),(887,216061149020226),(888,1819512527466643500),(889,1842030525603495980),(890,220459195531330),(891,277330607695589446404865884176),(893,222658218786882),(894,22817562677),(896,2531609),(899,3547445),(900,3383607),(904,8634116660276118233255),(906,3350847),(907,129202415255684),(910,9335169515514481582200),(913,3547457),(914,139104396042430),(915,247610980104290664207699984388),(916,3252549),(919,3252551),(920,3318087),(924,65289410679062857581273238),(925,3481929),(926,9187383865151929393300),(927,13208364209366676987945),(928,26374791226),(929,1108009767241474226),(930,229256362475570),(931,26844553274),(932,27381424186),(933,139104731668711),(935,1535784104560762918),(936,833250051756556328),(938,3514709),(940,463926291855605782),(943,12581165904211053658180),(945,140754199945385),(948,22952468550),(949,34156213156234434437316640),(950,3514721),(951,3252585),(953,8892371076208741654664),(954,756685010740740136),(955,864771401797632064),(956,138548264091780),(958,3416421),(959,3481957),(962,13208413748962577948679),(964,3481959),(968,1080944183911415920),(969,504463086750023724),(970,1396149973036482579),(973,14610321265866765189166),(974,819735405523927094),(975,1035908187637710950),(981,3481969),(982,684627416702812184),(984,227057339220018),(985,810728206269186100),(986,881506399244266231986032812052),(987,7084373967159050666048),(990,66524815949856),(991,77379886400858658551619729),(995,544992733878943776),(996,15385052987364913618985),(997,1117012568181407864),(998,8523251547150365376678),(999,9150409303414520447096),(1000,1040455772025577638),(1001,1040455772025577641),(1002,1053947328648847525),(1006,175934678769696),(1011,127008962543780),(1013,8486529173794392449040),(1020,13208413748962578186247),(1025,16712081639),(1026,41875671815411940733006092303873573012),(1031,74960079298658000182648982),(1036,1085494518957400233),(1041,1121523314298650777),(1042,69823878703367138647023751),(1051,8523224525002509770911),(1057,86871217586308),(1066,137455665160382),(1067,9224493560170953719986),(1068,9261130317297867784340),(1069,544994935452770340),(1070,140754267545831),(1071,12101519019901194674201),(1072,1139543212580855989),(1073,9445786909219447259308),(1074,9298285049411402203326),(1075,16712081592),(1076,8412688185645274931336),(1077,1035953266741813289),(1078,9150490359409638965264),(1083,55616823422432118175875205),(1095,71028229086365814115123241),(1105,8523224525001905701000),(1106,8449437547607555735699),(1116,70729171038966764644147350),(1125,130857387704518),(1126,31435871794173687508795433),(1127,132506654916774),(1128,544992733879058464),(1131,7220795340957158834399698741477412),(1132,1139516263136174101),(1133,1035937877538168884),(1135,1116972980930379896),(1137,1153054011597578416),(1164,8855473083358559150134),(1165,2892057),(1166,13577880060690827116624),(1167,1441187617638187025),(1168,169328347856921),(1169,169328482099225),(1170,3383639),(1171,1139545961829621919),(1172,18740379517029239962648584),(1173,2287643992258695602198),(1174,315282212633387028),(1175,1121500773102297238),(1176,130857387319462),(1177,1261038134381191188),(1178,136905707946048),(1179,140754468831452),(1180,8523224525002509721750),(1181,1035932930072174726),(1182,833231906056503320),(1183,828757450534715528),(1184,1067452075250319412),(1185,833265447134036008),(1186,2810197),(1187,187471095005216),(1188,833265447134494760),(1189,17249017920),(1190,9335083949869938016388),(1191,129757741613093),(1192,17247961152),(1193,2941271),(1194,74960189979122442171498644),(1195,828762947891486870),(1196,828762948696793238),(1197,3416405),(1198,50582904143904),(1199,833250047998476328),(1200,833201119059836952),(1201,2892097),(1202,34155880939179279103819796),(1203,7084378484496734035991),(1204,129204764352612),(1205,8707894651362471149736),(1206,869283249372995612),(1207,19647332212727234408218646),(1208,9261094286851111723156),(1209,8006697660043565269044),(1210,17181909176),(1211,6825997952931338715164),(1212,5866771765253798805646),(1213,1387138925356941332),(1214,175934678769712),(1215,833250047998459944),(1216,37386952523796),(1217,3911052053485881507884),(1218,1085498917540806828),(1219,1153054011597127855),(1220,9445872508951535681711),(1221,9445602261634255151257),(1222,824258248953766021),(1223,544965795038658580),(1224,855785096552530070),(1225,7010591510957722353799),(1226,32039338422153590855483396),(1227,8855464075059792781364),(1228,65287861030954679141466247),(1229,756693258621624360),(1230,833250047327371304),(1231,6825997952930667626524),(1232,972890232944377992),(1233,1108012517093875847),(1234,3416373),(1235,833250050884157480),(1236,833258850064728118),(1237,2793781),(1238,1535756613347213332),(1239,306273915075067924),(1240,306275014788022292),(1241,12544812889798481444884),(1242,3837377684774584614932),(1243,187472907206688),(1244,8855464059666629992472),(1245,1071983718196240553),(1246,7010591510958125162646),(1247,128655679742124),(1248,17181909208),(1249,1062975421308895400),(1250,16980582584),(1251,1153058410314768553),(1252,8855464076159304409142),(1253,66527433555988),(1254,8120729620),(1255,3383655),(1256,9445872508952140095664),(1257,828762948696850582),(1258,1080989268317249641),(1259,15237506058024618049606),(1260,8892159400978538594440),(1261,9445872508950126370985),(1262,77380144857937673180225672),(1263,8892199939422498898056),(1264,65289410566464070132859025),(1265,53198639728292136364343429),(1266,7010478904473088565390),(1267,1121498015665127448),(1268,1121531561642467481),(1269,2793769),(1270,2531625),(1271,11400556238304780271652),(1272,34155880939179279707873318),(1273,65288783422205409042309253),(1274,136905372786914),(1275,279808000481163904260715790380),(1276,3449161),(1277,31435465871218028161794056),(1278,140754468913390),(1279,76473745654667421699965096),(1280,76171182126845240645615812),(1281,76171182140342292813521032),(1282,139103925870766),(1283,136903694672041),(1284,1135039062794510441),(1285,169328482099236),(1286,32040223910915573769846788),(1287,828762948898160788),(1288,3837337142482669436936),(1289,12581147876616525365316),(1290,414348759850491926),(1291,1139536614974398660),(1292,1139536614974398628),(1293,1396149973036736550),(1294,139103925813405),(1295,1373634171439726596),(1296,89464680070542517336350758),(1297,8449433044008532385925),(1298,22817447965),(1299,1139516270988230684),(1300,107598124629397786098835497),(1301,12987016785231851560985),(1302,140754200355032),(1303,74960817064825511073480744),(1304,9224480046622621188243),(1305,3514697),(1306,34154847944035746575597576),(1307,1950076232515354632),(1308,186923755470921),(1309,98966515687445),(1310,193528072994848),(1311,1121531560635859097),(1312,1787965337157812228),(1313,22818627676),(1314,9445818463005751771311),(1315,7010605009111549714582),(1316,1026930678283411508),(1317,1026930678417629238),(1318,1080990362527146085),(1319,12101573059248231096328),(1320,1387138925356941337),(1321,139104396026076),(1322,65289410679057909577621637),(1323,1121496924677243028),(1324,10330424401798990340103),(1325,9224480046622017282195),(1326,136905372786917),(1327,1783483730447679532),(1328,217710416461890),(1329,106115154485398),(1330,864790645934915612),(1331,34156139369258139599110176),(1332,12101573074642065236038),(1333,17249017968),(1334,2398292919958219440136),(1335,22817570849),(1336,15827774833589406449732),(1337,1080949679992283157),(1338,1387137825643986969),(1339,100617461948569),(1340,1139536614974136484),(1341,1531349782555295764),(1342,105563585519641),(1343,2793753),(1344,22817644612),(1345,27985149972),(1346,2398292919958219440148),(1347,12953493532),(1348,228702781046816),(1349,22817251348),(1350,186933889433620),(1351,257506036793998641153001570312),(1352,224307486367810),(1353,9224480046619869503635),(1354,1153060609338491070),(1355,1396220891536605206),(1356,1261083214357930006),(1357,9335174030111373131952),(1358,11363649242107861958661),(1359,267426484283635801780595769380),(1360,141303955750964),(1361,139104933036270),(1362,75263048623324056102576276),(1363,138549270913177),(1364,1135032463845695593),(1365,279796513545776008663348224020),(1366,3837377681476855341064),(1367,932341340871843994),(1368,9445818463005818855569),(1369,86871620378757),(1370,186923755315220),(1371,12953493678),(1372,128655813886109),(1373,3837386691973973590038),(1374,136904701575352),(1375,12654934849062871531528),(1376,77380587633867216986079252),(1377,463921344053166100),(1378,193521630421024),(1379,9335174030108285902912),(1380,1040457421293019305),(1381,869295895434641574),(1382,1153056760510832830),(1383,111225344864159681416273961),(1384,1022418282630906004),(1385,1080989263015518249),(1386,8449437547608159715461),(1387,9076874545743393079471),(1388,9076626847213997645974),(1389,13208364209916567396390),(1390,8523251547150365401238),(1391,828761849185280148),(1392,20737073181),(1393,137455463809135),(1394,6789226074074929946774),(1395,8633904989444968382614),(1396,13208332683067894718505),(1397,1612345298226061350),(1398,6752265019837868179496),(1399,1085496168560468145),(1400,1135039057156775977),(1401,85772108734599),(1402,8707894651365222842565),(1403,139103925969070),(1404,7969925795479666851976),(1405,77380144826437215941165225),(1406,544971293200875552),(1407,1153056760711856300),(1408,1080973869852729385),(1409,129208119910569),(1410,9445840979902162370719),(1411,841831266974849477654486622214),(1412,1085494519158726825),(1413,12101573076290862874632),(1414,3394507171931082637332),(1415,34156139369258139397783584),(1416,27984953364),(1417,140754468913342),(1418,13577880060690827116592),(1419,1837530777488334914),(1420,140754468397215),(1421,1441214007527940128),(1422,1657386792460812336),(1423,1153058410314866871),(1424,9150454357554480742416),(1425,1117018059497611305),(1426,12953575478),(1427,13577880060690558484528),(1428,86871082803233),(1429,981897982156210240),(1430,13208364209916567396425),(1431,74959193782878819228614776),(1432,62871559003799854209179781),(1433,139104731275454),(1434,1261038133911388168),(1435,197365894365220),(1436,72845197015620544900505733),(1437,22817767491),(1438,504463086750023729),(1439,108202919607636518030729223),(1440,1153060609338515687),(1441,1603340298196131876),(1442,139104261415079),(1443,1072180899449401205105204060198),(1444,1396146124343336982),(1445,1878068121735831602),(1446,13208337187768912715823),(1447,1261030437799796741),(1448,1842008535035191302),(1449,138550747504793),(1450,3088665),(1451,1396220891536703526),(1452,1432212305764409390),(1453,138550613057590),(1454,13134550210374026240036),(1455,32039338422138197692694532),(1456,139100368494656),(1457,12147580992),(1458,17247895616),(1459,107598235323386772811522116),(1460,1157564202925031452),(1461,132506923376785),(1462,138542089404440),(1463,16912998583),(1464,8892235975917911023752),(1465,9335047910074916995096),(1466,108312969494662),(1467,89464347758918367367462917),(1468,186923151401037),(1469,6789226070776663449735),(1470,140754200109209),(1471,89464348029139843910148101),(1472,207264116506656),(1473,257506036793989633953746812936),(1474,1080990362527146057),(1475,544992735691145248),(1476,1603340298196131908),(1477,14905446628855839596585),(1478,135255903985854),(1479,188023401160726),(1480,1950076232515371016),(1481,1117012568180719693),(1482,9150670547930928717944),(1483,170427993604115),(1485,1130538762374013094),(1486,163423802254450952530827460612),(1487,74357461319984127709347974),(1488,72543519098169630454317192),(1489,9445859002551438721230),(1490,1139510773430009884),(1491,1139510773430329398),(1492,633899657944423629338734485649),(1493,9445859000902237937823),(1494,16712081624),(1495,74961444515344891086233720),(1496,23958618180),(1497,11437445232199360462895),(1498,11437445226701466550279),(1499,828761849185075237),(1500,66527433646147),(1501,1085497268072218800),(1502,74355948497810652570968233),(1503,2793593),(1504,9445872507302603841708),(1505,1531279404817391621),(1506,13208945174268498165798),(1507,136905171460322),(1508,74960079298657999914188948),(1509,62265583384414002768642182),(1510,30830265051111516765470724),(1511,17181818943),(1512,9445872513900143747292),(1513,15680241429891131244592),(1514,8855464068462723014696),(1515,1139541563112169662),(1516,65288783476248604302254213),(1517,34156139369258138592346129),(1518,8449491592453157060756),(1519,9076653866610255323270),(1520,106115020161064),(1521,1085493419445756077),(1522,8855193826645483528232),(1523,140754200355000),(1524,43984827621405),(1525,77380587633866128682901678),(1526,10773348927599706152964),(1527,136905708413112),(1528,129757876101316),(1529,3691814546196360548097185681571974),(1530,1139547611433148600),(1531,140754468479159),(1532,609136019573626447386241253544),(1533,12654934865557425012774),(1534,9445786914167316537501),(1535,16980582590),(1536,127006881996966),(1537,3837386693623442341908),(1538,1126035162276544687),(1539,27716534294),(1540,3984965149814424109076),(1541,111225344864159681416273937),(1542,19949305399692064763060228),(1543,188021186420761),(1544,2454426597639360994306448974594054),(1545,74960780234396555738775561),(1546,131957436235919),(1547,207261633232903),(1548,1040437629077045417),(1549,169328750534681),(1550,544969643463712790),(1551,6789226074625289691271),(1552,37385341706262),(1553,252559716987521837668862312452),(1554,1950076232515371028),(1555,127008761307337),(1556,8486529194685113376822),(1557,1261043631469543444),(1558,1135008822264774680),(1559,12147253276),(1560,262463237744553761983627837444),(1561,187470289715220),(1562,29140413816852),(1563,140753663148207),(1564,9445588745886496972950),(1565,4464580457792821968916),(1566,6789217063577542893701),(1567,1121523314298642585),(1568,139104932520117),(1569,138551888052305),(1570,74356059178275094828277929),(1571,169328347856925),(1572,3911052053485545758726),(1573,178283313818643190094904737796),(1574,1925303),(1575,16980123831),(1576,7047484994707095077028),(1577,6247229765881803170348101124898822),(1578,140753663287486),(1579,16980582638),(1580,13577312605488242303024),(1581,41210449325424029869817061098728341624),(1582,1153058410314768537),(1583,3911052053483196825604),(1584,122105418783589787157012521),(1585,55616823417926319323906193),(1586,122113314174702019078856736),(1587,279806489102429377898132029444),(1588,106115691118616),(1589,11363649242107862130708),(1590,71939720383737310022566057),(1591,9224480053220697628844),(1592,32039227755207094104539140),(1593,65289521431600288649969817),(1594,1396149973036736537),(1595,15772475455),(1596,1062978717830381668),(1597,135255702691975),(1598,32040297697891868742270982),(1599,7969822190145161552008),(1600,1058446528014901380),(1601,11437445230550093045801),(1602,4464621029776383279121),(1603,544992735690924057),(1604,141303419330753),(1605,17248903361),(1606,15772164277),(1607,89464348038150891925479432),(1608,1441187619047604249),(1609,1139532216391008449),(1610,1396172513025007635),(1611,163281033904164),(1612,31435797800010367656861704),(1613,1153058959534121150),(1614,1540261310808268807),(1616,65893799828924820876370055),(1617,65893467769506650234495111),(1618,231991008247189202985184842417783587025732410001367044),(1619,7010586999661312336025),(1620,188023401013255),(1621,99135754491495030974652433),(1622,17248952555),(1623,8670676863907626270852),(1625,2150165694783578738792524186435588),(1626,581901640165927129613939646585),(1627,55616823417928518548480145),(1629,262466260354336282576882688044),(1630,169335864074290),(1631,9076653869361651949734),(1632,886458764343928402717641728038),(1633,60755311598650549368701076),(1634,1058438831433392200),(1638,89464347812967061796225029),(1639,4219196807856904024472061639458951),(1640,113945723074670928545112105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c2c886630be9 0x32343148911007a 0xed444746299132 0x1f1439183df0766) (w 0xafc62688af0c4e 0x242446186291102 0x24da447c217121a 0x11fc23c86651926)) (q (w 0x46452049378b1e 0x223c49b89109733 0x31dc65244e789ce 0x23542c283b3076a) (w 0xf7c10f8a1a911f 0x71c0e481c3111e 0x139c46182f1061e 0x1c1c37387231102))) (q (q (w 0x313445786270f8a 0x139e10b890d0c52 0x1b343a38b4b03a5 0x94e2c28a5f04a6) (w 0x9ac1f3850f0bd1 0x94c47f488f8576 0x1eec1d983b518ee 0xc4401284e7043a)) (q (w 0xbc41878909111e 0x1f043d588c30e0e 0x18a431387c50e46 0x31344578217121a) (w 0x298420585f084a7 0x46408b8a4118a6 0x94c1f083290a1a 0x23542c28909111e)))) (q (q (q (w 0x1eac37387230f76 0x230c273821d0f82 0x1c1c188830f004a 0x22bc17886270f8a) (w 0x85c4868629189a 0x161628683e684a7 0x16441d88cad0cb5 0x45c50f82c4911f)) (q (w 0xa1413281a50232 0xf7c1f08a1b0652 0x9412985d7111e 0xbc446a8311061e) (w 0x1f1438386e70e46 0x18a462688af0c4e 0x243446184e7043a 0xa442a24253842e))) (q (q (w 0x322c32d42c58516 0x94e2c8825307d2 0x32ba1f4c0310839 0x2bf2273c0e901fe) (w 0x1fb40d282bd18ee 0x242447f88e916d6 0x22042bd85690afe 0x18a610b890d04a6)) (q (w 0x37c08084471131 0x18943e2870701d2 0x8f2488c217121a 0x62c65a893b197a) (w 0x11f438b81631796 0x1c1c44c82f1007a 0x21340d481530c52 0x85c48686250f8a))))) (q (q (q (q (w 0x3a462688af1222 0x23fc2b08908926f 0x2cc465a893b899e 0x85c4868253007a) (w 0x287e07481a90c52 0x2e40d287dd0321 0x24dc0078a1f0fda 0x11fc23e825f04ba)) (q (w 0x18943e2884d0e46 0x3a404c8217121a 0x232c47f425f8c52 0x97c47484330ace) (w 0x94c2c9847d0b22 0x21340d489111792 0x243462688af01d2 0x31a12fc629042e))) (q (q (w 0xf40568cb51276 0x6a410b890d04a6 0x11fe31480e90102 0xf8249bc61918f5) (w 0x23fc2b08909111e 0x11fc3f681a5126e 0x97c040899909de 0x18a412980e91222)) (q (w 0x18943e2884d0e46 0x85c4868c4d115e 0x17dc2b6890884bf 0x144444c84b112d2) (w 0x16440ce84ff144a 0x2434129803d0b1e 0x20ba23fc629042e 0x256c3b6847f04be)))) (q (q (q (w 0x243431287bb0f86 0x32242fa425f842e 0x16442bd847f9212 0x2434129803d0b1e) (w 0x85c40747ed842e 0x7044c7480f81d2 0x307c12188af111f 0xf406f84e70102)) (q (w 0x3a41b18217121a 0x6dc407889912aa 0x1fb44408363042e 0x139e12f88c301d2) (w 0x16444b4856d08fd 0x3234461447f8b1e 0x3134457480f84be 0x1c1c07981c112f6))) (q (q (w 0x20bc44c8a250eae 0x31cc2b98c78905f 0x5240a6809911d2 0x163c23c882f0486) (w 0x94c10b890d007a 0x3a43f6888106c6 0x54c0d8884c8293 0x3a43f6888106c6)) (q (w 0x230c273880f0292 0x17dc484414984be 0x26447484d30af2 0x22040a4814d8126) (w 0x11f423c85910fda 0x85c486803d0b1e 0x97c461825301d2 0x18a43f688c28293)))))) (q (q (q (q (q (w 0x474426425f9102 0x90c02d81df0e2e 0x3a401e835d0482 0x23fa269c25f0292) (w 0x305c19583b31822 0x22bc1788c1d1196 0x1f1421186e7189a 0x164c2c88625098e)) (q (w 0x24340a4810b11aa 0x331426944e7842e 0x3a427388990cae 0x2432269c25f04a6) (w 0x134c461821708fe 0x11fe129803d04be 0x23fc0f1855b11e9 0x85c4868b031902))) (q (q (w 0x232a273c25301d2 0x86c17883330846 0x11fc44c84e7115e 0x90412181ef00b6) (w 0xf42c9825d0b22 0x230c1b181490216 0x53412f80e909a6 0x11f423c859104be)) (q (w 0x85c486803d0b1e 0x1bc201ec25301d2 0x44c09a40e9838a 0x13c116414980ca) (w 0x85e2158047029b 0xba4342842909d5 0x8b402184c684a7 0x1f1437081f90852)))) (q (q (q (w 0xdd41ef41f98c4e 0x123c293425d85f6 0x256c530840b09ba 0x163431387bb0efa) (w 0x1a0c520825d0f62 0x24943e2872304a6 0x38c07686270f72 0x1f1a12ec51503f2)) (q (w 0x97612e84f7025e 0x97e2058b6709b9 0x11e640f8169102d 0x163412886e90f61) (w 0x87c2de8ada88fb 0x1e8c2cf847f90b6 0x134e1298b4d0f2e 0xcac2fe85bd0a89))) (q (q (w 0x45412981f70f46 0x149e21487f889cf 0x29822c7c19f00f1 0x16460058a4108fa) (w 0x31c25580ad0869 0x18644fe40c788ce 0x18745a044ab8b82 0x167e0d187c68b27)) (q (w 0x167c1118b4314c1 0x4e427084890efa 0x43c52087c50d7a 0x68c61d811307ea) (w 0x1eec4ad84e3081e 0x1a5403c42238c4e 0xba4238459f88e2 0x21fc0d18c3b0c53))))) (q (q (q (q (w 0xfd4244840f0446 0x1eec4ad84e109c6 0x1940a642238c4e 0x536174868509d6) (w 0x2d7a23ec58b08f9 0x101c21384871712 0x28cc3dd877d10be 0x134a32bc0ed0f86)) (q (w 0x145412e825f057e 0x1eec3be895b1772 0x189c3dc89cf124a 0x2e1a12ec0e301da) (w 0x11f45308a91090e 0x44c1748a410016 0x1cc5e644878346 0x121c275813700ca))) (q (q (w 0x24943e286bd0f76 0x30bc0d186270f72 0x3b4075830b04ba 0x137212ec22301c6) (w 0x2a4423884d38816 0x11c38bc6850dd3 0x68c243813709d6 0x38c12e887510fe)) (q (w 0x1af4185822301da 0x24943dd895b0f8a 0x317a111c6270f72 0x7dc39f8b970b12) (w 0x8845a186ee84bb 0x2f342158b970e5a 0x101c2078c9d04ba 0x13842718b350912)))) (q (q (q (w 0x256c3e286bd0dce 0x188c4e787bb0efa 0x189c3dc8925181e 0x297c0e2885a8443) (w 0xecc1da85890f36 0x1e14668873f1482 0x2f32243c7b9139e 0x195e07180ed0cae)) (q (w 0x19419683dd0459 0x121c32b8a5903ea 0x1b9c11080ed01c6 0x188c3e286e10d7a) (w 0x1ee44928115181e 0x32742cf44878c4e 0x1224203840f033e 0x13842718933166a))) (q (q (w 0x97c62f459f8c46 0x188c3be85150852 0x167c07180ed181e 0x256c3dc892510fe) (w 0x189c3e286bd0f76 0x28e23cbc223090e 0x188c3428bcd1522 0x167c07180ed181e)) (q (w 0x256c3dc892510fe 0x189c3e286bd0f76 0x121e3cb8223090e 0x121c64e81a3026d) (w 0x1af44928223022a 0x88e31387c50f72 0xbea243c399144d 0xa14100437586ea))))))) (q (q (q (q (q (q (w 0x30ea2cfc22b045e 0x164408786238a1a 0x273c3c2830b09c2 0x145412f867f0f72) (w 0x189c3dd895b0efa 0x1e5c07185908f2f 0x14543c2867f04be 0x1eec3be895b0616)) (q (w 0x164631387b9139e 0x30ec3cbc2e91521 0x1eec4ad84e10a1a 0x19409a47ed8c4e) (w 0x10aa3fcc2e90d0a 0x1fe439684eb000e 0x1fe623886ef05d2 0x103c1cc88c10fd9))) (q (q (w 0x189c3dd895b09c6 0x203c48787f8901f 0x138c2448407081e 0x256c3e286bd09c2) (w 0x189c3dc89250f76 0x203e027822a8ff3 0x20be089806509d6 0x3ac426c4871191)) (q (w 0x2a1c2c882230ff2 0x88c2c887f901d6 0x22dc1bf84e28b23 0x11c21bfc95b07ea) (w 0x256c28a825304be 0x1ee449287bb0efa 0x88407180ed0c4e 0x1a9438983b68ff3)))) (q (q (q (w 0xbdc11681c5050e 0x305c032882f065a 0x1b9c3fc865703ea 0x303c11087c50dc2) (w 0x189c3dc8925022a 0x23041cb882c8caf 0x164411080eb0cae 0x88c31387bb06fe)) (q (w 0x138c20787968443 0x2f84439437f89c2 0x1a02110c2210446 0x43417c819506ee) (w 0x1b0434a868500f2 0x101c2078c9d08e2 0x138c4998b350912 0xcf203cc11509c2))) (q (q (w 0x91410041958792 0x167c5f681d7045a 0x2c23e84708403 0x43c08a83f505d2) (w 0x88c2868b4e8447 0x1af40a487b90616 0x138427184890f8a 0x188c31387bb12b6)) (q (w 0x189c3dd895b09c2 0x2c23e8c5e8293 0x3b407187b90447 0x189c18581150226) (w 0x88a19ec14909fa 0x88e18581150226 0x88c2c8c485170d 0x256c3dc833d09ba))))) (q (q (q (q (w 0x38c07686270f76 0x1372111c149025e 0x88a19eca910b22 0x88e0a480eb185e) (w 0x5343428bed105d 0x75c417414d8da6 0x92423e86cf0016 0x13dc0a68a91124a)) (q (w 0x52407680e30446 0x1f1437087b9124a 0x92618582210c4e 0x11442ef84e71799) (w 0x142c52c824f0b12 0x1b9c124850d1522 0x1f0c51989cf0d7a 0x123c26d87c10f56))) (q (q (w 0x52407680e3029a 0xc2c11087c50dc2 0x249411184eb09ee 0x1ec2124c6270f72) (w 0x1b44100424f8c76 0x114633d86830daa 0x231423ec91d0cbd 0xf430d88610c7a)) (q (w 0x137424584851192 0x4c45c344e792b6 0x139e1ea84e68263 0x7dc6478bed0455) (w 0x16463418bcd0da2 0x305c41782ef176d 0x139c45083710b22 0x11c420284850262)))) (q (q (q (w 0x1f043d588c1107e 0x13dc0a684eb01be 0x52407680e30446 0x1f1437087b9124a) (w 0x92426e830b0442 0x187c31387bb12b6 0x12142084131825a 0x68c09b851100e6)) (q (w 0x1f0c3b686bd0262 0x88c27b814d0e56 0x24940a480ed01c6 0x8843e286e10f72) (w 0x256c12484dd0616 0x2182098c6270f76 0x2fb41164221807a 0xa441db42238456))) (q (q (w 0x3ac54381308493 0x10f439341318292 0x10f450641498042 0xdc627581350042) (w 0x1434273c0210271 0x13843e286bd0fda 0x189c3dd895b09c6 0x4c443f887509ef)) (q (w 0x138c24483708b23 0x2de4288437189c2 0x29045308a910b3f 0x21d4089812f05d2) (w 0x1db43dd895b10fe 0x38c07686270f86 0x11c2097c1310b22 0x4dc0238685067a)))))) (q (q (q (q (q (w 0x21fc43a88730346 0x1eec4ad87c50d7a 0x13ac2c880e301da 0x189c3dc8925025e) (w 0x1044537412f8262 0x29040238427026e 0x4ba19eca610e52 0x1644075881b072e)) (q (w 0x1a0c17d412f8262 0xbee2058a808263 0x222c5928b33113d 0x4dc30c81a30cae) (w 0xba41298065112a 0x1af453084711482 0x189c3dc89250f8a 0x225c27b80e301da))) (q (q (w 0x1eec4ad82fb111a 0x68c5c345918c4e 0x222c1cf889e8c47 0x2a4426e84850c46) (w 0x38c2c8814d08e2 0x225c27b8a3b01da 0x256c3e286e1111a 0x189c3dc89250f76)) (q (w 0xdcc4ac414d825e 0xe7c456810b05de 0x212c2258c3b0f62 0x16342c5890f105a) (w 0x3bc27084f70a1a 0x1ee40a68a250dfa 0x1eec4ad87c50d7a 0x187c096812f0c4e)))) (q (q (q (w 0xdce0e68316829b 0x13da2c7c0470b1d 0x21bc43a887f01de 0x11fa097c12f029a) (w 0x226a23fc2bf167a 0x29dc4224591959e 0xd1c4e94657914e 0x1c9c014822a8d4b)) (q (w 0x1bf60a4842503ee 0x2c72395c40918bd 0x183c1a04797857e 0x31f43d0847e8fdb) (w 0x213a155c2ab0df6 0x18ea23fc8b114ee 0xc08d427b84f6 0x20c5488a0d0d62))) (q (q (w 0xe94414411b8912 0x1ff41cc88148d63 0xd341e1833a8ff3 0x216e3428a90905f) (w 0x1552426ca871099 0x140c62f485f8426 0x745bb487581e2 0x74012822e9103)) (q (w 0x16342c587b09133 0x230e1d287f4915f 0xc5a156c2ad14bd 0x101c22848d58386) (w 0x72418b4451804e 0x23d628c88ca91d3 0x1bec0df48ff8b82 0x1bec12741bf884a))))) (q (q (q (q (w 0x186c1a0424f837e 0x207c1cf88a09213 0x244601e8bc0921b 0x297a48ec03d137d) (w 0xab2157c2b7055e 0x168c29c42ad856a 0x109421e8450856b 0x138c2448726856f)) (q (w 0x7dc22b445189c2 0x3d40e3897a926f 0xa3e14780aa9277 0xc9c4b4c3790f61) (w 0x274e5b188969333 0x232445e84f51189 0x287e17a831089eb 0x5246664a598e56))) (q (q (w 0xc941ef41498e4e 0x2c0e15a88c494df 0x2cd6414839f1179 0x224c44f8a531135) (w 0x2d061cf881c967b 0x16bc30d89bf1625 0x18f45e8864d1162 0xbcc5c549bf807a)) (q (w 0x29662138a589697 0x211c5a6c6631631 0x28725b1c8a911ee 0x63c32f8c150b9e) (w 0x186c5b3c3d50352 0x2044458884f1062 0x18f45b189bf0cc6 0x15c10c4b6b807a)))) (q (q (q (w 0x182c2e485c11212 0x242630d86590cb6 0x2b408d8cab0fe5 0x46e429890f0082) (w 0x104421b8c13089d 0x46c3bc801b01fe 0x1ca40c5818f02c6 0x20d453083d50352)) (q (w 0x243c40a88b510a6 0x20c08584e916d6 0x46e285848909f6 0x22c45bbc123109d) (w 0x2dac4df86631022 0x2d2c1894b6b96c6 0xc00081c70292 0x243c37d8a59141a))) (q (q (w 0x289408d84eb16d6 0x1c1c37080830c3e 0x28cc3dc89250f8a 0x138424484fb0f86) (w 0x189c3dd895b09c6 0x3cc27d8b6a8237 0x1014213872a8293 0x27f41be89848e57)) (q (w 0x14c413b860315fe 0x261601e85a3056a 0x2de62018b4b8cc6 0xb740c784ad0cbd) (w 0x141c09183d50352 0x20c4427861b0a0a 0x2d8c5bc88111162 0x18f40a484dd16d6)))))))) (q (q (q (q (q (q (q (w 0x24240c7414981e6 0x310a484c12307aa 0x1442278779010e 0x1cac277815500c6) (w 0x1de2028c90f086e 0x1fcc05880ad0022 0x120c2428511034a 0x28cc26d8051141a)) (q (w 0xf448780df0eda 0x12ce21384b280a3 0x119c48285ed11e9 0x1fca2f6c4230852) (w 0x8b415482bd1672 0x17b4275804b0086 0x12cc4778417011e 0x2a445a880410ef2))) (q (q (w 0x59c0b1805109ba 0x6a40c5818f1212 0x20d4429812307aa 0x205447d88b5122a) (w 0x20c30f8149121e 0x1eec4ad87c50dc2 0x1f0c51987b9124a 0x39c07a80f30c4e)) (q (w 0x1e4a028c12f0236 0x13843da88d516ba 0x11c407411b8392 0x12ce58c87f68293) (w 0x22c42f6cb19109d 0x20f42c98848901f 0x12ac45545938cc6 0x29043c285931632)))) (q (q (q (w 0x198c3e4840b14c2 0x7245a187b9139e 0x23d631387bb0efa 0x213c30d812316cd) (w 0x23d440888b11062 0x3d407980830c7a 0x8aa47ac03d01ce 0x524275804b0086)) (q (w 0x3d407387170293 0x1440e48b430236 0x1c1c370812f0106 0x1eec3be895b0f8a) (w 0x14631387b9124a 0x46e48a89bf11ed 0x22d442981b11211 0x28945b588c9102a))) (q (q (w 0x2d9427084fb0236 0x1c5e30d890c8237 0x13ec26e8b79101d 0x2422407cb6b16c6) (w 0x245441a8853036e 0x24264648815116a 0x2d9408d80f3101e 0x2d9447a89088237)) (q (w 0x14408d88e901e6 0x1f1438387bb12b6 0x137a028c12f0c4e 0x138c46a84890b42) (w 0x17a208dc2bf09c2 0x283424284df8916 0x2c5c26f8470901f 0x17a424585a089bf))))) (q (q (q (q (w 0x5240e187c70a1e 0x249437084df16a2 0x46c15f87970f72 0x1eec4ad87c10f56) (w 0x46e31387c50e0e 0xafc08d860d09b9 0x46e31387bb12b6 0x1836028812f0106)) (q (w 0x27f2417c60b105d 0x56441f48e98e2e 0x23d631e86651142 0x99c2db88e991d2) (w 0x20bc32f49098106 0x214c1e1861b0246 0x24244648815116a 0x13f428582670b6e))) (q (q (w 0x2c6441f482f8106 0x1c5c59949099142 0x287238bc909164a 0x48c0d4818f054a) (w 0x2284400883f1042 0x1c5c47a86650ca6 0x18c1164717807a 0x2540a981ef15e2)) (q (w 0xd340db812312ae 0x205445a883510a6 0x138406f87171192 0x4bc30f8a25105e) (w 0x1eec4ad87c50dc2 0x175c31387c10f56 0x1a12028c60d00a2 0xc4c207848f05ea)))) (q (q (q (w 0x72427084e30f6a 0x102c238448f8106 0x1df42478b511686 0x20c38387bb12b6) (w 0x1ee449281c90292 0x183631387c50dc2 0x183426e8b5d14c1 0x123c07a80e71482)) (q (w 0x1440e48b430292 0x1c1c370812f0106 0x1eec3be895b0f8a 0x14631387b9124a) (w 0x13aa247c1170d01 0x290452c860d822e 0x138c2448a61141a 0x24943dd895b09c2))) (q (q (w 0x22bc3e287071276 0x189c1788c170f72 0xcac0fb8bcc8d03 0x1ec41bc87488e2f) (w 0x273c50d85490902 0x87c1ef47b585e2 0x16ec27587b5064a 0x282c0e189370856)) (q (w 0x249437387230236 0x137420287a30e66 0x1eec4ad8b511522 0x29043dc88af14c2) (w 0x1c1c49d868101ce 0x189c1788c170f8a 0xc9627487168237 0x24022ddcb031179)))))) (q (q (q (q (q (w 0x2cd415a884f032a 0x170464d47178b76 0x245442989050792 0x178c5b287171192) (w 0xc3c50d81c1043e 0x1d2412683790b7e 0xbc424087b10c72 0xb040d3421f8f46)) (q (w 0xa442de8ac50bd2 0x87c0fb8c830a92 0x1214245811b064a 0x2a4426e8403080a) (w 0x29043d186c714c2 0x3cc0738b510cee 0x1b9c09780830d02 0x1db44e787bb12b6))) (q (q (w 0x24ec3e087ab0f86 0x1ee445787c50e0e 0x14431382f1182e 0x298454884d28237) (w 0x25ec0738b511482 0x22bc60b811b0392 0x20c02882f11276 0x1f1438387b9025e)) (q (w 0x14631387bb12b6 0x186428c85c10aa5 0x186c1e186588237 0x87e0418c48834f) (w 0x93621380670899 0x802192c1f70a91 0x8062758b8f087a 0x13aa1bcc861120d)))) (q (q (q (w 0x109c03382230096 0x437d8a0d0da2 0xf0e15f87c68097 0x2dac13385b711d2) (w 0x13fc285850d09fa 0x256c3d584e109f6 0x20c31387bb0f82 0x10f6028812f16da)) (q (w 0x22b2269c1250ef1 0x8021bcc03d06f2 0x80606686d10db2 0x20c35782b709d5) (w 0x2fdc44542b7804e 0x80415b45499112 0x9c202804b0df6 0x20c40782018106))) (q (q (w 0x80450642b79132 0x522100c0270106 0x33c0988a0f0382 0x94440688af068e) (w 0x4c649280df0106 0x1372128c6090a61 0x2b3c15f850b056e 0x198c44585b71136)) (q (w 0xf5458c8b330cbe 0x222441d863d0c36 0x11fc40845e3912e 0xafc15b447f8442) (w 0x9c492813108fe 0x14440ce8ba48263 0x4c44568201090a 0x2daa098c92509b6))))) (q (q (q (q (w 0x13ec27f850d0786 0x178c3b6813109ba 0x24943e187c10f56 0x1b843dd895b0f72) (w 0x20fa098c6270f8a 0x8061cc880114ee 0x80610083991141 0x24943d585e30262)) (q (w 0x1ee43e086e112b6 0x4c631387c50f76 0xade44586650a91 0x4bc21e813116d9) (w 0x45c3ca413180a2 0xa4010822a8787 0x2f3221ecb970d0a 0x245223fc0270e56))) (q (q (w 0x11c11145498236 0x13aa340c1f50bc7 0x19ec08c81f50bc6 0x2d5c32d45e38d96) (w 0xc942a385b70bfa 0x25045f846c783ee 0xef2365c893112a 0xf413043bd807a)) (q (w 0xeee01e83ba84c3 0x9d20d6c03d0359 0xf450e4275807a 0xe3e01e838e8e2f) (w 0x2ae23cac03d1401 0xf43ea47b5807a 0x203e01e8af68fab 0x2c12417c03d1409)))) (q (q (q (w 0xf45734861807a 0x4601e80109133 0x5a00ac03d0029 0xf40454017807a) (w 0x1efe01e87be8117 0x2ea2168c03d05a1 0xf42ed48e9807a 0x23d601e8aee8bb7)) (q (w 0x218a1f6c03d07d9 0xf41c54863807a 0x243601e8bfc8717 0xb5249bc03d17d5) (w 0xf433e42d5807a 0xb4e01e82d28cfb 0x16d213ec03d04f9 0xf463745b5807a))) (q (q (w 0x26fe01e8c6c9277 0x22e2388c03d0e21 0x99437b403d807a 0xbdc3668b49055a) (w 0x305c0a48681042e 0x178c396847f0e56 0x24943e286e10dce 0xaba37bc0270f72)) (q (w 0x1a0410b82f70d9a 0x11fc395872d182e 0x24943e286e10bc6 0x16ea157c0270f72) (w 0xc8c11481c10732 0x1a0617b89988b77 0x1d2415685bb0f61 0x1a141118c4b0d02))))))) (q (q (q (q (q (q (w 0x20c33b86c91482 0x312c163822e855b 0x91c0eb81750336 0xc8c3d8874902c2) (w 0x1afc34282ad03e2 0x20c33b86c90016 0x17a414485be8017 0x122c246800b0bbe)) (q (w 0x11c42758485080a 0x2e74342847f0902 0x1f043d586c50dce 0x1e6437c84db0806) (w 0x1ee449280270bc6 0x4c431387c50dc2 0x8740a6808300a2 0x13ac15786f68017))) (q (q (w 0x20c028800b0232 0x189c3dc8925029a 0x2e5b0821d0262 0x20ec44581951129) (w 0x5d65ac87b082c3 0x1cb439983f90e2a 0x6fc4b4824e832b 0x7c40ca842b080a)) (q (w 0x2e5c1e184eb115e 0x2c0038117019e 0x534041805102c2 0x1ee449287c50dce) (w 0x2e10e81310c4e 0x16f42fe8291064d 0x6560fb83250a8e 0x1014625819b0a21)))) (q (q (q (w 0x1f0c3b68471090a 0x88c21e8b9d09b6 0x249465486770d92 0x20c3738b970f72) (w 0x9c0fb8051029a 0x4c431387c50dc2 0x1bf419241bf843a 0x6fc23782898b12)) (q (w 0x2c0fb8b971952 0x1b84373814d0106 0x1ee44e789250f8a 0x2e10e81310c4e) (w 0x6fe5cb888101ed 0xab60fb848702c1 0x274c37586a7037e 0x2c26e84ff09fa))) (q (q (w 0x1b9c0a6808300a2 0x1eec4ad87c50dc2 0x2e10e81310c4e 0x12c54882ad0879) (w 0x138c27f84fd13a6 0x20c028800b09c2 0x1f1437086e7029a 0x1ee449287bb12b6)) (q (w 0x2e10e81310c4e 0x67423884850a21 0x9c0418b9d0d0a 0x14441ee8216855b) (w 0x13ac1968485080a 0xab408c81f50096 0x20c02885e30e5a 0x1f1437086e7029a))))) (q (q (q (q (w 0x1f0c3b687b9124a 0x2c10e81310c4e 0x1ec2157c02709b6 0x93a163c3f90e82) (w 0xb1c396842b080a 0x33c1e184eb0766 0x20c1578007022e 0x24943e286e7029a)) (q (w 0x87409886270f72 0x18643a542af8016 0x1e5c47e8907058f 0x13f437d8c648647) (w 0xabc26e83f98a1a 0x1f14391814d0106 0x2c19187bb12b6 0x4c431387c10f56))) (q (q (w 0xfe427042af843a 0x5340418323055e 0x1eec4ad87c50e46 0x4c431387c10f56) (w 0x1c9a157c00b043a 0x144411184850886 0x13fc0ce86c909ba 0x20c4408b9d0cee)) (q (w 0x10f414484708887 0x110c27084e309fa 0xabc0fb8b971952 0x24944e7876d0016) (w 0x1f0c37386e112b6 0x189c3e287bb0f72 0x53404180510262 0x176c3ca400b843a)))) (q (q (q (w 0xa2628c84030906 0x7c406781750785 0x1c54013843d0d0a 0x11c453085170096) (w 0x6c41444175924a 0x2324482885306b2 0x14444f881511f6 0x5d410e800b029a)) (q (w 0x8740a6808300a2 0x1f1437086e70f72 0x4c40058627121e 0x9ac0eb4175843a) (w 0x7c627f8a8683af 0x189c3dd895b09ba 0x1440ba889f1192 0x1aba0bac00b043a))) (q (q (w 0x13aa135c083019a 0x75c11442898856 0xabe08e877883af 0x5240fc86cf17d9) (w 0x14407b8b9d0d56 0x1b8410e814d0106 0x189c3dc89250f8a 0x66c16080bc83f3)) (q (w 0x176c0558c4b122a 0x88c2428405091a 0x1b2426e84710506 0x21d43428ab70d2e) (w 0x22042f18b9d0cee 0xd640d88b971952 0x2054464885303ee 0x2494098890f113e)))))) (q (q (q (q (q (w 0x1b9c37086a112b6 0x189c3e287bb0f72 0x8740a6808300a2 0x232205ec1750016) (w 0x1bf463e41758016 0x20c028804b0e56 0x1f14370821d029a 0x88e31387b9124a)) (q (w 0x1eec4ad81f109c1 0x874028889f0c4e 0x2f60ba80bd0016 0x205a0bac129066d) (w 0x7e20f8c81f14ee 0x189c3e286e7192a 0xcb40fa82ac83f3 0xafc2f443598786))) (q (q (w 0x145e1da86f08887 0x1214072804b0559 0x13fc28884e109ba 0x5340418051033a) (w 0x1eec4ad87c50dc2 0x1f0c3b687b9124a 0x2f410e890f0c4e 0x33c12745bb8016)) (q (w 0x24942758a0d0446 0x30341ac83b30f72 0x243c04185bb004e 0x1eec4ad84e109ba) (w 0x1b9c3e1876d0016 0x53402886270f8a 0x88e05e821d0262 0x110c48a85c11195)))) (q (q (q (w 0x146411184850916 0x7e427589050846 0x138426e8027181a 0x256c0a6808300a2) (w 0x1eac3dc89250f76 0x23ec09886270f82 0x16ec005821d017a 0x24141338548817b)) (q (w 0x23ec0f781f7051a 0x7e648786fb0f42 0x6fc271804b0879 0x13f454886ad03f2) (w 0x243c2dd80bd0a16 0x256c49287ab0262 0x1ee43e086e70dc2 0x2c31387c50f76))) (q (q (w 0x8740a6808300a2 0x12e56b893a8017 0x2f65b68487056d 0x1445b68201056d) (w 0xa22098c21d029a 0x6fe003811704ba 0x71410b82870de1 0x1e1427582f7065a)) (q (w 0x46460b81f50292 0x1bec39781bf1482 0x1f1437086e714c2 0x152c3dc89cf124a) (w 0x5860b0889e837f 0x7dc34082491981 0x7e64e785150e7e 0x1374207840b037d))))) (q (q (q (q (w 0x1eec4ad81bf9472 0x53404181310a96 0x2f2098c00b043a 0xadc44f40bd89fe) (w 0x1440a680bc8403 0x58205ec131043a 0x2a4438a81f9109a 0x534041805109fe)) (q (w 0x1b9c3dc821d0262 0x2c05e854b0f8a 0x4c60fa822c817b 0x16dc567850f0f8d) (w 0xf54408865f057e 0x1fdc110863d0c36 0xe940f841618ffe 0x145413d874483eb))) (q (q (w 0x13ac06782ab18fa 0x20c37d826b055a 0x52e0a5863a83f3 0x52c3d8837507c1) (w 0x52407b8521033a 0x1bec35481f9000e 0x1374207840b14c2 0x20c02884e11472)) (q (w 0x1b84391800b029a 0x24943dd895b0f8a 0x1f0c3b687b9139e 0x52e05e821d0c4e) (w 0x16420b0c1f502c1 0x2c6432f86630b6e 0x20ec30d863d07aa 0x13fc28581611112)))) (q (q (q (w 0x1440a68b6d0296 0x2f431387c10f56 0x20c0df414b843a 0x1eec4ad800b029a) (w 0xfe40a5821d0c4e 0x1c8c0a680830296 0x87405e86270f8a 0x4400b879c817b)) (q (w 0x24ec56b882e8297 0x58600b8778829b 0xde2074c68301d1 0x1eac3cb83230e7e) (w 0x189c3dc87c1139e 0x162400583991182 0x243c10e8051112e 0x4bc3fd400b817a))) (q (q (w 0x94c23840518016 0x137459d80e30816 0x306205ecbc309c2 0x232445a890505fa) (w 0x1ee44ad8925017a 0x14440a86270f76 0x179c3c98528825f 0x914143829103a2)) (q (w 0x17f417b83b70a1e 0xcb409b86cd0e2a 0x11c5308471182e 0x303c2058c7d009e) (w 0x1eac51c84dd017a 0x1af44ad877d124a 0x1ee43e080ed0dce 0x189c27b87c50f76))))))))) (q (q (q (q (q (q (q (q (w 0xc7c0378815022a 0x2f6185800b025e 0x1384097c0ef113d 0x205431387bb12b6) (w 0x321c40040bd817a 0x2d6c05e41bf9116 0x7d6005888683a3 0x81c5208ca91209)) (q (w 0xb24543823901ca 0x4843bc81df156e 0x6c404c8bc9023a 0x102c530885311de) (w 0x249451c84dd081e 0x18843dd87b912b6 0x4b4041861f01be 0x2c4a181f503a2))) (q (q (w 0x305a0e8c9cb017a 0x48c45a81f985e2 0x2d440d8809902a6 0x11c444f885311de) (w 0x256c51c84dd0816 0x20c0fa86210f76 0x37c0e880bd025a 0x7441b1888683a3)) (q (w 0x23244e580bd0016 0x7460fc8b50817b 0x85e1f883950779 0x85e10b82c9156d) (w 0x319a111c945171d 0x1db41fa8b87158a 0x2f72122c6210f86 0x3ac543424983c2)))) (q (q (q (w 0x205212ec9cb102a 0x97612e812f825e 0x9ee0ee85a70a65 0x1ed212ec25d1395) (w 0xa1e1e4865b0b92 0x3cc40d88390cd6 0x48404687908513 0xa7c5e48239109e)) (q (w 0xef432c865f07de 0xe5455b86070c16 0xe240f082d5063a 0xa461b188f70602) (w 0x181c305859708f9 0x2b4418e853707d6 0x143c10b88fb03c2 0x100c01382450326))) (q (q (w 0x1f044ad87ab09ba 0xd8c06f86210f76 0xaae4c58852842f 0x85c148866b05c6) (w 0x85e06f83630c3e 0x19ac17183630555 0xa4612e81f5122a 0x137a155c1230079)) (q (w 0xc3c5a88c5304ca 0x1c1c00582f103f2 0x18843e087ab0f8a 0xaac45a42b781ce) (w 0x20d41cd82b70792 0xd8c096808310a6 0x18843dd895b09ba 0x7d410b889f01e6))))) (q (q (q (q (w 0x2f614880bd04ba 0x85e0ee85a70a71 0xf205ec0bd1395 0x196212ec12307aa) (w 0x48c1ea89590c16 0x2f7c0c742918c36 0x48c1ea895918c6 0x2322155c61b0c56)) (q (w 0xe7c3fa40bd817a 0x2d02191c7f901e6 0xc8c07580ef0732 0xb52191c0bd1396) (w 0x20ec1acc98b071a 0x1dd21bac3630cca 0xfc21bcc011002e 0xe741c683bd05aa))) (q (q (w 0x122c2ef43958cca 0x220c5308b170737 0x7e41448a410d0a 0x9c1cc886f01ce) (w 0x1eac2db84e109ba 0x1eec3e0865b12b6 0x21c441c86270792 0x69c09680830016)) (q (w 0x25b20d3c6650c7a 0xd8c1ca82898362 0xfac09d8a2487d7 0xc8c0d3839906ea) (w 0x3ac243413b817a 0x13da0d3c1bf1002 0x4ec40081a7116e 0x32145b241a7817a)))) (q (q (q (w 0xc8e5d58860837f 0x20bc1f7c3d7186d 0xfe464288c487f3 0x64c0d787e5037e) (w 0xa645a28238837f 0x20bc30383d70cbe 0x1ddc04681df063a 0x6fc5e4811d0242)) (q (w 0x8fa0dfc63d0c3e 0xcac3bb81ef03c6 0x54c085811d0242 0x101445e88bb0132) (w 0x2d4426e84710816 0x1eec0fc86e712b6 0x228431382f10f8a 0x3cc41081a90556))) (q (q (w 0x22dc06f81bf1116 0x14a20dfc00b10e6 0x6fc4e5443d8a2a 0xadc5b241bf907e) (w 0x13845a884710816 0x1eec4ad84dd03f2 0xf5c130447d8c4e 0x261415b88c48a43)) (q (w 0x11c420588bd08fa 0x138426e8b510806 0x189c3dd81f912b6 0x2c0df897f12c2) (w 0x4b409d88b7017a 0xbfc1ec40bd834e 0x3bc3ff413b8c0e 0x149c40541a79112)))))) (q (q (q (q (q (w 0x2d4423ec809037f 0x154524854981de 0xf6c20188650cbe 0x20ea2a5c61f09e6) (w 0x94a2c8c7f701de 0x16ee3fe889501c6 0x44409b8c9d1481 0x7443fe811181c6)) (q (w 0x24943e286bd034e 0x4645a445e38f72 0xed41e18afd1482 0x25c267846c8d2f) (w 0x69451c87d7100e 0x1db431185111012 0x256c26e84030f86 0x2832364c6210f76))) (q (q (w 0x11c2366c8e715b6 0x12142878a610bc6 0x188c40a45e3804e 0x13744e585e30dd7) (w 0x18843dd895b1676 0x182c5de868a8bc7 0x10e4506851d0a96 0x9c01e810b09d6)) (q (w 0x121423884b10c36 0x20642a485ba8def 0x1bdc10b854b0c12 0x100c258848508e2) (w 0xf6c30f8675004e 0x2e3c50645498c36 0xf542a486ea8def 0x273c49285910bc6)))) (q (q (q (w 0x256c26e8b3b0f72 0x1444e586210f76 0x11b41748a988a93 0x1be62018a4b0ffe) (w 0xae432e84370981 0x1f1c1f083b30de2 0x1f1437387230d2e 0x121437d89cb004e)) (q (w 0x1eec4ad8b3b09ba 0x15436642b98c42 0x13ac32f84390b6e 0x80c105810b12e2) (w 0x100c19c833b03de 0x186c17e84850962 0x11c415c86f90fba 0x12c4242850f14c2))) (q (q (w 0x37c2a482490d92 0x24943e286bd0e46 0x100c59d87b9139e 0x1eec4ad84dd004e) (w 0x19d42eb89cb0c42 0x187c279805107b6 0xba419e84ea80ab 0x1be43ff851d01c6)) (q (w 0x12c430f84f3004e 0xae624284710a1e 0x298415c81111029 0x9c59d84850a1e) (w 0x272c1a286eb09ba 0x1ee449287c50d7a 0x14431087bb12b6 0x3bc23e821e8223))))) (q (q (q (q (w 0x152c30488190b76 0xf6c30f8675004e 0x3bc40a42b98c36 0x11c415c8b090b76) (w 0x273c49284b1090a 0x13740138b3b0f72 0x14431087bb12b6 0xdbc4e5859107aa)) (q (w 0x15430f86750222 0xab202ac6eb07b6 0x33627580cd0232 0x197404c84670846) (w 0x37c4438249116a 0x446185812d0806 0x272c00584b116a6 0x1f0c3b687b9124a))) (q (q (w 0x18843dd895b09ba 0x133c06442b980aa 0x21c5ec809f09de 0xb4c08e81210eea) (w 0x20e440d87df012a 0xcf60498b7085a7 0xdbe20187e31496 0x14fc23ec63b0e89)) (q (w 0x2e5c1da83b303fe 0x3dc00382f90786 0x298437d86a90dae 0x2392260c19d004e) (w 0x102c20287e9067a 0x27c01f433d8806 0x2ca4421809303be 0x7c41b78a770c56)))) (q (q (q (w 0x1aa407b80cb0982 0x13ac211833d14c2 0xb4c1248bc90216 0x14440c9819d034a) (w 0x37c005830b0572 0x1ee449287c50dce 0x100c59d87c30eda 0x1eec4ad84dd004e)) (q (w 0x187c33a89cb0c42 0x2f402a812d07b6 0x22d40e8889e8197 0x18843dd895b1676) (w 0x6a415542b99396 0x2894429883505a7 0x121423882b9113e 0x2cec4e5888701be))) (q (q (w 0x18843dd895b09ba 0x2ce4277436f8016 0xb94020815d0f3a 0x207c5a88093196e) (w 0x37c444883d0fc6 0x303426084ea8a93 0x11c42a481d10a97 0x24943e286e70c3e)) (q (w 0x13740138b3b0f72 0x64c09687bb12b6 0xff22a4c1a5033a 0x32dc1728ccf1662) (w 0x1fcc04c84cf08ce 0x1014429883511de 0x187c33a84030a92 0x256c26e888707b6))))))) (q (q (q (q (q (q (w 0x6940ce81930f76 0x16ee15588528a93 0xdbc28881930a92 0x37c00580cb110e) (w 0x272c31087c30eda 0x221a065c0bd00aa 0xae4238454986ba 0x2cec2a4888706a2)) (q (w 0x2c31087bb12b6 0x46c32887108573 0xb9406386190b82 0x1fcc10b8099099e) (w 0x69442988fb11de 0x121420285110326 0x32c44382b90816 0x2c30f867500aa))) (q (q (w 0x100c3e1876d07b6 0x18843dd895b09ba 0x11c2754055817a 0x38c17481370d0a) (w 0x11c440a80cb8346 0x256c26e80271676 0x46c24286ea8237 0x24943e286bd0237)) (q (w 0x1eec4ad84dd0f72 0x2f4364c9cb0c42 0x1bae21184668d9b 0x12c408846f989d6) (w 0x1ee4492800b170e 0x256c26e87c30eda 0x4464e586210f76 0x22d4088819d0a95)))) (q (q (q (w 0x24943e286e70016 0x13740138b3b0f72 0x272c31087bb12b6 0x1b34096830b017a) (w 0x102c12488fa8223 0x100c4e580df0222 0x18843dd895b09ba 0xc7c5b6411183ea)) (q (w 0xc2c366812d0222 0x11fc1d98c108223 0x7d62758c1d0656 0x214c3f98c630216) (w 0x227c07381f905e2 0xdbc28881a5116a 0x249437380df0bc6 0x221c3e1876d0f72))) (q (q (w 0x137459d89cb0222 0x18843dd87c512b6 0x214a088c00b017a 0x2f408886c90522) (w 0x152408d411180aa 0x24943e286bd0016 0x1eec4ad84dd0f72 0x46e05e89cb0c42)) (q (w 0x2f408d82b90bc5 0xbc407381f48573 0x17e42e080c683eb 0x245417284cf06df) (w 0x1fcc4778093056e 0x64c0d2889f10a6 0x12142028511116a 0x221c2f182b90816))))) (q (q (q (q (w 0x1f0c3b6800b0236 0x256c26e84031676 0x2f44e586210f76 0x14202ac11100aa) (w 0x11c208dc347068a 0x1af431180cb090a 0x2cec3dc89250f8a 0x1eec4ad84dd004e)) (q (w 0x44215cc9cb0c42 0x15444386cd06a2 0xed419640558016 0x2e74353804f0d46) (w 0x540b0411181ee 0x9941ef40118022 0x7fa0b0c30f18a6 0xca419583b50a7e))) (q (q (w 0x80c1c7447f89d2 0xbf430d83d50672 0x2e1c25884628a93 0x100c18584230982) (w 0xc2c30f84f3019a 0x24943e286e70016 0x13843e1876d0f72 0x28e440384dd0816)) (q (w 0x2f431387bb12b6 0x2f415c806f0ffe 0x9140ce88c2819b 0x138401380cd00aa) (w 0x189c3dd895b09ba 0x100c15a8811017a 0x33440481e109ba 0x1eec4ad805500a2)))) (q (q (q (w 0xae405e40cd8c4e 0x2b7c0a640cd819a 0x18f430d89cb01be 0x3340a6c11b05fa) (w 0xecc23e40cd80aa 0x33c1e184eb08fe 0x20c07b8c0d000e 0x1f1c13288d688fb)) (q (w 0x305c2fe82f71306 0x6740728697055a 0xc2c005887108fa 0x24943be87c50dce) (w 0x9c3e1876d0f72 0x1b5c35486fb1396 0x256c26e840b14c2 0x20c05e86210f76))) (q (q (w 0xfe2260c0cd025a 0x12fc45883f98cc6 0x13ac08582a70fc6 0x6745c384b10dd6) (w 0x20f432b8099174a 0x100c3dc892501be 0x256c51c89cb09ba 0x1f1a153c6210f76)) (q (w 0xbdc18e81c111ae 0xab460b82ef0bfa 0x11f40ce80e50d2e 0x1b9c06f830b0016) (w 0x1ee4492877d0f8a 0x272c01387c30eda 0x298436b86a90df6 0x1eec4ad84dd0816)))))) (q (q (q (q (q (w 0x4b404180bd0c42 0x13041ae82a7019a 0xa9e05e80cd00aa 0x2c02a83a51035) (w 0x152e21384ea8983 0xab42428119141a 0x178e0ce80e5170e 0xc2c00588710982)) (q (w 0x2494066812d0106 0x9c3e1876d0f72 0x18843dd895b09ba 0x130615380bd1396) (w 0xd7420182491151 0x93e1278a0c8c47 0xcf232bc3a51061 0xf742f486570492))) (q (q (w 0x12142458511034a 0x33c1e183b3049e 0x1db43e286e701be 0x100c3e087ab0f86) (w 0x3034275842306ba 0x9c09680830616 0x272c3dd895b09ba 0x33e31087b9124a)) (q (w 0x44428883dd04d9 0x1214245848d03aa 0x283436782f7065a 0x1cac3558c17009e) (w 0x13ac06780f7055a 0x20c185800b181a 0x1f1437387c1025a 0x1f0c3b687b9124a)))) (q (q (q (w 0x1eec4ad84dd004e 0x188c2f189cb0c42 0x137401382a70982 0x37c4ad89250eda) (w 0x272c3dd87b90f86 0xc2c02a80bd0c42 0x336066812d0106 0x2c4a067c5150a55)) (q (w 0x20bc303813b07ae 0x63a07bc1e1063a 0xf5c61c4111982a 0x7561eb865a8277) (w 0x20bc31e861b0095 0x534066404b95be 0x2d2c40840cd80aa 0x11c42058809056e))) (q (q (w 0x1bc15c87fd03a2 0x13840d384dd0806 0x53631387bb12b6 0x9b640880ef1135) (w 0x28ec3fa80f30ff9 0x7560ea8716854f 0x2f4066814d00a9 0x51c0de84ea829b)) (q (w 0xf5c60241bd8216 0xcf638b82f78c32 0x87c293848d9156 0x4b43dc89cf0816) (w 0x256c512881f0c7a 0x130641e86270f76 0x197c2f1c3d70e2d 0x752311c63d0c06))))) (q (q (q (q (w 0x16dc31185310c96 0x10dc506848b0bbe 0x1cac3b441d58806 0x187c27788a702aa) (w 0x1944290465780de 0x14e430181dd0cbe 0x75432b45218a62 0x6ec28787e30126)) (q (w 0x1ee4492806f048a 0x9c06f87c10f56 0x1eec4ad84e109ba 0x6a400588710c4e) (w 0xc8a0eac8a9107a 0x168c10b85310c06 0x22a40ea88b10cc6 0x2894073881f0982))) (q (q (w 0x2c4388889107a 0x256c26e840309c2 0x75631e86270f76 0x1aa436b81d108f9) (w 0x1eec53086fb08e2 0x1ee449287c50dce 0xb94331836e8983 0x2643f488f7099e)) (q (w 0x23940d481a5056e 0x21ec44988470a22 0x13042058485080a 0x1db4037800b02e2) (w 0x137401384030f86 0x189c3dd895b09c2 0x3340a681d5025a 0x1be21b7c0bd00aa)))) (q (q (q (w 0x2e1c04c81190962 0x3944378a49055a 0x11c426081d1033a 0x2494037800b0816) (w 0x100c3e1876d0f72 0x256c27084dd004e 0x4b406686270f76 0x20a2287c0bd029a)) (q (w 0x143c4498657944a 0x189c3dd895b06de 0x154066814d03aa 0x42c0fa436f817a) (w 0x21bc3ef809503f2 0x1bc1ed861f06da 0x1ee449287c50dce 0x143e0d2819301be))) (q (q (w 0xf0c196804f1739 0x133c44d85e907ba 0x264275842308ce 0x4b44488c0d0fc2) (w 0xe0421783fc87bb 0xb7426280b108ce 0xb721c0c16302ce 0x9f44bc85050162)) (q (w 0x23ac3f780990702 0x4ec1c9826085bb 0x85e16e8663042e 0x85c16ecb4b109d) (w 0x7e415b81f50216 0x64c0d2850f07ba 0x1214202848b0a22 0x2c0b884c10906)))))))) (q (q (q (q (w 0x24943e286e700de 0x1eac3e1876d0f72 0x9c20180df0f82 0x1eec4ad84e109ba) (w 0x5340ea812d0c4e 0x147405e8055019a 0x289440d41f586de 0x46437b438190de)) (q (w 0x91415684850d96 0x20740ce80e5170e 0x20c2156c0270806 0xab451282b71696) (w 0x7541b7851d03ea 0x1ee4492806f00aa 0x137420187c30eda 0x189c3dd895b09c2))) (q (q (w 0x53409680bd019a 0x177c15885be829b 0x13ac5c784390bd2 0x7d608c854a83ab) (w 0x6ac5c384bf0fad 0x18f419e42ad8326 0x87c258839a856f 0x10a4403809108ca)) (q (w 0x13ac5c787ad0846 0x63c0858129024e 0xab415b880b182a 0x198c32f826d0b6e) (w 0x16443fe8b1907aa 0x187c02882a709e6 0x24944e5861b0c7a 0x100c3e087ab0f72)))) (q (q (q (w 0x18843dd895b09ba 0x226c3318290855b 0xdbe18f899d1076 0x2da21cdc593109d) (w 0x10421eecb190352 0x6d429387db0976 0x1ca41ee88170736 0x2e1c2428a61043e)) (q (w 0x273c041831f0326 0x256c26e80270f72 0x272c07986210f76 0x85c3318882885f) (w 0x2c645b48b190246 0x2d8c28881a505ba 0x120c2058485080a 0xaaa10bc403063e))) (q (q (w 0x2c64331888306a2 0x13ac2db8b3e85bb 0xe6c331842913fa 0x85c10f82dd109e) (w 0x2c1b780f3085e 0x272c06f861b063e 0x1db43dc89cf124a 0x1eec4ad84dd0f86)) (w 0x85e15c82ad0c42 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,13208337187768711299095),(5,8121024553),(8,138553096519884),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(21,6789194545579405975685),(23,828759099802173573),(25,1071983720276615343),(26,6789181034780523929733),(30,7010591510957923836054),(37,9334881264245931393172),(38,13208337187768711176199),(40,92369178271848),(42,1134973633665237084),(55,1491011),(60,4783975407861244568791948342761576232388861972),(63,1121531560635736217),(65,548888),(68,6789194545579271790725),(69,539803519761609985081052635269),(74,74960189938586197033123985),(77,1040457421494231175),(94,544993836008177728),(98,1157564207824912548),(99,4665469252651981267735742023606408),(101,1012738325623492070250482147332),(102,815218060121931868),(103,13134550211474074664996),(104,15975105562108967944211),(106,136902688039065),(109,100067639189659),(110,8120721461),(116,17614319630945720442027993338986151940),(123,5192923325412793582373819148214420),(134,1396149973036507155),(136,72544367756477362286616726),(141,833266548525178984),(151,138550545940501),(152,89464347821974261050966023),(157,1153017722612998294),(164,12618906069084391374855),(165,8043708269823003770934),(166,819721659749302364),(172,137454926880927),(176,435612606965043340591911210396630716137478),(180,824256599485046934),(181,1153058410314866869),(182,238048629882912),(186,7010591510957521100935),(187,3394507171931351056396),(195,136905171460325),(200,539799287967762446625228865678),(202,7424248373700523266678784516349993),(211,819754098428919829),(214,9445602261634255151261),(220,140754199961769),(221,544997684298653713),(222,103370574050975667736207496),(223,108207347042396888121933831),(232,15091134545641507037205),(233,10773348923201055662084),(234,61151912014806209675519645191368089622),(235,49187358577548517910310562427864137732),(244,272378244514577812723161440294),(245,170977615298596),(248,815237304729124892),(249,2150190453584401461496005454520324),(250,188021387747335),(252,207261633257479),(255,10847144907794660253702),(256,98960341909556),(262,8523224517304988532871),(263,130305551278212),(267,5131902770184377565624857589940289),(271,3911052046336774021126),(272,139104395649205),(273,187473645346838),(275,22818234460),(280,13171443686975231017028),(281,267426484283635819374929559620),(290,2454451368531102210205294226833412),(292,8449491592453157101716),(293,16711688373),(294,12101532526851450544135),(295,68623545465425249083121153958574702596),(296,138004548853956),(297,123625283092449297627758596),(300,34156176271758433135837230),(302,6789226072426266484889),(303,13135613061535890161741),(304,12483674284),(307,911158025127196121158239486018),(309,1992356458997481521156),(310,1080962876816883733),(314,636377351706831180215142916232),(316,131401304367238),(317,1085493419445690537),(318,544741980185123671376401711252),(320,138554573168781),(323,1153054008711307421),(324,106113677860892),(326,201218077802535),(327,148438297731078),(328,1153022671958827161),(336,59152937987188693109471610799615492132),(339,98966516727829),(341,55617339971800228359774356),(342,5131902770185521304289824228474904),(343,9297875169613139984516),(346,1139543212245418148),(347,139103724363933),(348,4464589504578991955993),(354,13208337187768711503919),(355,16980517095),(359,788217906391597201),(360,132504104681649),(361,55617339971799678469742740),(362,106115355779241),(365,10330505466592283009046),(371,1387164214124494889),(372,1842008533156159492),(374,4868350291209779315007319813783688),(379,137454457053343),(381,22817841229),(384,1031423831812808851),(388,34154847944022551831978004),(400,1878068121399910453),(401,9445859000902237913247),(402,108202919607636518030991401),(407,31435871654545605177688086),(408,1031424932129874068),(409,315282213841453078),(411,855785096552431766),(414,1139548160181657757),(415,163283651395616),(417,9076883578782177681577),(428,77380587377133458709274777),(440,6937425968304303876740808297332756),(441,1387164214124453908),(442,9334921794992504774708),(443,155035367604251),(444,8043708269822064246824),(447,102762605831886954201014292),(448,1531322840628035624),(449,140754199847065),(450,140754199961781),(451,139104932790456),(453,9445602261633114284177),(455,12148129949),(458,1139516820946231456),(461,1139497574660358198),(469,1135012671294636187),(471,138550546129052),(477,106115691282591),(478,12953575596),(479,623994323798635236740813848712),(480,869295344739147911),(481,170428463505427),(482,13208364209916567396422),(483,9445602261634255282336),(492,77380587615828638147461278),(494,76471310324123234445688860),(500,112163609419913),(501,1139516819939467292),(502,1139516820946346144),(503,140753663025311),(505,58035265456530580094386199),(508,139104395632799),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(520,11953940561512800755716),(525,125358017413317),(526,112163609419908),(527,125357748953220),(528,125358017388676),(533,1468229558448218118),(534,9076870067985174880457),(537,113263121064070),(538,126457663250566),(542,13134568226422474448932),(543,84627796074365790785314838),(545,111225344855152482161532969),(547,169328482099220),(549,1261038135790534681),(552,841829452516177347846678298628),(554,571988146213632262875227684999),(555,3456759802610970310560007358970267057571020804),(568,224307486228546),(570,112709740839044),(572,6567788573550717616156),(574,312073352306889129885289641558681731123550584414838788),(575,6288274915798651400910043118632966),(576,224307217989731),(579,139100368142364),(582,76473782282404703968739382),(583,15827554140711836352531),(597,140754468872423),(599,8781582534722819711121),(601,1153060605109927960),(608,513163423129345910647871396612144967622660),(611,8120746006),(614,8449437547608159887508),(617,9297983256004196974724),(620,14631461010),(623,1010270297401716449599853969456),(626,75263602133731558665928852),(627,10330487447245501399045),(634,9445723863217945215040),(635,4464589504577246797844),(636,990912328638914717),(651,122105418783589787358388268),(653,15436906723),(656,75566645439068828461244575),(659,1612355193965158407),(663,1121500773102297223),(673,13208364209916567371849),(676,6789226077374068809885),(678,43984022143005),(679,131404995559591),(683,130857387475110),(706,175928102101040),(711,5354734420190529641733038620614660),(712,98966650945557),(714,13221437460),(719,1585453991985782816),(720,490947340065587244),(729,1135039063399170220),(730,76171219006822037211971756),(733,76169115861792414401503380),(734,201218144985134),(735,201218077802542),(746,1080995317645164718),(748,886454532439467932373360123940),(749,1085473625417883808),(753,139101040009373),(757,7221171720673890716718013046562884),(758,1153060608935387248),(760,27985150020),(767,237502699683890),(774,188021186420755),(785,1139541562843455645),(788,3911052053483666726916),(789,6752269527285920596103),(790,126034427845963267241885746),(797,27112988730),(800,42540427911503349861769561325069213852),(808,135255903658143),(811,1531349228101337141),(813,17181819070),(814,138553767559237),(827,1751936540138848260),(828,8080529675635695730830),(829,1769950938648330244),(830,77380587593334832286212253),(831,13134550210374361489413),(832,15238406774648604123174),(833,1823994134176776196),(834,1842008532686258180),(835,3514711),(836,1950087779065298969),(837,16845750444),(838,11843318661460032880688),(839,414348759582031892),(841,1193512179262144556),(842,3350793),(843,8052884172046511400401973916467204),(845,3350799),(847,3481873),(848,3547409),(850,6752323580377926148246),(854,3350805),(855,19949268380100378662846468),(856,1139536062197825564),(859,2398355970353002627092),(861,3514649),(862,3547417),(864,3350811),(865,833265441161150488),(866,3547421),(867,886458769324553807318896533545),(873,3350821),(875,3252519),(877,3350823),(880,3547433),(881,3481897),(882,113260906021007),(883,3547447),(884,1837655572058251330),(886,1135006623576825877),(887,216061149020226),(888,1819512527466643500),(889,1842030525603495980),(890,220459195531330),(893,222658218786882),(896,2531609),(899,3547445),(900,3383607),(904,1040433780048076967),(906,3350847),(907,16979968157),(910,9335169515514481582200),(913,3547457),(914,139104396042430),(915,247610980104290664207699984388),(916,3252549),(917,3911038545436516827154),(920,3318087),(924,65289410679062857581273238),(925,3481929),(926,9187383865151929393300),(929,1108009767241474226),(930,229256362475570),(931,26844553274),(932,27381424186),(935,1535784104560762918),(936,833250051756556328),(938,3514709),(940,463926291855605782),(943,12581165904211053658180),(945,140754199945385),(948,22952468550),(949,34156213156234434437316640),(950,3514721),(951,3252585),(953,8892371076208741654664),(954,756685010740740136),(955,864771401797632064),(956,138548264091780),(958,3416421),(959,3481957),(964,3481959),(970,9298240002969432588484),(973,14610321265866765189166),(974,819735405523927094),(975,1035908187637710950),(981,3481969),(984,227057339220018),(985,810728206269186100),(986,12953436317),(987,7084373967159050666048),(990,66524815949856),(991,9445602261634590695569),(995,544992733878943776),(996,15385052987364913618985),(997,1117012568181407864),(998,8523251547150365376678),(999,9150409303414520447096),(1000,1040455772025577638),(1001,1040455772025577641),(1002,105015844151461),(1011,127008962543780),(1013,8486529173794392449040),(1014,9076820505846399418518),(1020,106113073053720),(1025,16712081639),(1026,41875671815411940733006092303873573012),(1031,16980123822),(1041,1121523314298650777),(1042,69823878703367138647023751),(1047,16980025518),(1051,8523224525002509770911),(1057,86871217586308),(1066,137455665160382),(1067,9224493560170953719986),(1068,9261130317297867784340),(1069,3911128614676862124036),(1070,140754267545831),(1071,9076838540037124972679),(1072,1153056756215414943),(1073,1153022671958982828),(1074,9298285049411402203326),(1075,16712081592),(1076,8412688185645274931336),(1077,1035953266741813289),(1078,9150490359409638965264),(1083,55616823422432118175875205),(1095,743160462661034004),(1100,828762948898226326),(1105,8523224525001905701000),(1106,8449437547607555735699),(1111,27716837426),(1121,1139510221727825944),(1126,31435871794173687508795433),(1127,132506654916774),(1128,544992733879058464),(1130,1387137825308483604),(1132,1139516263136174101),(1133,1035937877538168884),(1135,1116972980930379896),(1137,1153054011597578416),(1140,77380329338918898320531601),(1146,132506654875825),(1151,132506655170758),(1156,1153060605713186870),(1158,1153027619828261021),(1160,1153060608801169580),(1164,8855473083358559150134),(1165,2892057),(1166,12819292332),(1167,1441187617638187025),(1168,169328347856921),(1169,169328482099225),(1170,3383639),(1171,1139545961829621919),(1172,18740379517029239962648584),(1173,2287643992258695602198),(1174,315282212633387028),(1175,1121500773102297238),(1176,130857387319462),(1177,1261038134381191188),(1178,136905707946048),(1179,9445872513898734149806),(1180,8523224525002509721750),(1181,1126035162746249388),(1182,833231906056503320),(1183,828757450534715528),(1184,1067452075250319412),(1187,187471095005216),(1188,833265447134494760),(1189,17249017920),(1190,9335083949869938016388),(1191,129757741613093),(1192,17247961152),(1193,2941271),(1194,74960189979122442171498644),(1195,828762947891486870),(1196,828762948696793238),(1197,3416405),(1198,50582904143904),(1199,833250047998476328),(1200,833201119059836952),(1201,2892097),(1202,34155880939179279103819796),(1203,7084378484496734035991),(1205,8707894651362471149736),(1207,19647332212727234408218646),(1208,9261094286851111723156),(1209,8006697660043565269044),(1210,17181909176),(1211,6825997952931338715164),(1212,5866771765253798805646),(1213,1387138925356941332),(1214,175934678769712),(1215,833250047998459944),(1216,37386952523796),(1217,3911052053485881507884),(1219,1153054011597127855),(1220,9445872508951535681711),(1221,9445602261634255151257),(1222,824258248953766021),(1223,544965795038658580),(1224,855785096552530070),(1225,7010591510957722353799),(1226,32039338422153590855483396),(1227,8855464075059792781364),(1229,756693258621624360),(1230,833250047327371304),(1231,6825997952930667626524),(1232,972890232944377992),(1233,1108012517093875847),(1234,3416373),(1235,833250050884157480),(1236,833258850064728118),(1237,2793781),(1238,1535756613347213332),(1239,306273915075067924),(1240,306275014788022292),(1241,12544812889798481444884),(1242,3837377684774584614932),(1243,187472907206688),(1244,8855464059666629992472),(1245,1071983718196240553),(1246,7010591510958125162646),(1247,8781690619463803961513),(1248,17181909208),(1249,1062975421308895400),(1250,16980582584),(1251,1153058410314768553),(1252,8855464076159304409142),(1253,66527433555988),(1254,8120729620),(1255,3383655),(1256,9445872508952140095664),(1258,1080989268317249641),(1259,15237506058024618049606),(1260,8892159400978538594440),(1261,9445872508950126370985),(1262,77380144857937673180225672),(1263,8892199939422498898056),(1264,65289410566464070132859025),(1265,53198639728292136364343429),(1266,7010478904473088565390),(1267,1121498015665127448),(1268,1121531561642467481),(1269,2793769),(1270,2531625),(1271,11400556238304780271652),(1272,34155880939179279707873318),(1273,65288783422205409042309253),(1274,136905372786914),(1275,279808000481163904260715790380),(1276,3449161),(1277,31435465871218028161794056),(1278,140754468913390),(1279,76473745654667421699965096),(1281,76171182140342292813521032),(1283,136903694672041),(1284,1135039062794510441),(1285,169328482099236),(1286,32040223910915573769846788),(1288,3837337142482669436936),(1289,12581147876616525365316),(1290,414348759850491926),(1291,1139536614974398660),(1292,1139536614974398628),(1293,1396149973036736550),(1295,169328347611155),(1296,89464680070542517336350758),(1297,8449433044008532385925),(1298,22817447965),(1299,1139516270988230684),(1300,107598124629397786098835497),(1301,12987016785231851560985),(1302,140754200355032),(1303,74960817064825511073480744),(1304,9224480046622621188243),(1305,3514697),(1306,34154847944035746575597576),(1307,1950076232515354632),(1308,186923755470921),(1309,98966515687445),(1310,193528072994848),(1311,1121531560635859097),(1312,1787965337157812228),(1313,22818627676),(1314,9445818463005751771311),(1315,7010605009111549714582),(1316,1026930678283411508),(1318,1080990362527146085),(1319,12101573059248231096328),(1320,1387138925356941337),(1321,139104396026076),(1322,65289410679057909577621637),(1323,1121496924677243028),(1325,9224480046622017282195),(1326,136905372786917),(1327,1783483730447679532),(1328,217710416461890),(1329,106115154485398),(1330,864790645934915612),(1331,34156139369258139599110176),(1332,12101573074642065236038),(1333,17249017968),(1334,2398292919958219440136),(1335,11806208971389683425303),(1336,15827774833589406449732),(1337,1080949679992283157),(1338,1387137825643986969),(1339,100617461948569),(1340,1139536614974136484),(1341,1531349782555295764),(1342,105563585519641),(1343,2793753),(1344,22817644612),(1345,27985149972),(1346,2398292919958219440148),(1348,228702781046816),(1349,22817251348),(1350,186933889433620),(1351,257506036793998641153001570312),(1352,224307486367810),(1353,9224480046619869503635),(1354,1153060609338491070),(1355,1396220891536605206),(1357,9335174030111373131952),(1358,11363649242107861958661),(1359,267426484283635801780595769380),(1360,141303955750964),(1361,139104933036270),(1362,75263048623324056102576276),(1363,138549270913177),(1364,1135032463845695593),(1365,279796513545776008663348224020),(1366,3837377681476855341064),(1367,932341340871843994),(1368,9445818463005818855569),(1369,86871620378757),(1370,186923755315220),(1371,12953493678),(1373,3837386691973973590038),(1374,136904701575352),(1375,12654934849062871531528),(1376,77380587633867216986079252),(1377,463921344053166100),(1378,193521630421024),(1379,9335174030108285902912),(1380,1040457421293019305),(1381,869295895434641574),(1382,1153056760510832830),(1383,111225344864159681416273961),(1384,1022418282630906004),(1385,1080989263015518249),(1386,8449437547608159715461),(1387,9076874545743393079471),(1388,9076626847213997645974),(1389,13208364209916567396390),(1390,8523251547150365401238),(1391,828761849185280148),(1392,20737073181),(1393,137455463809135),(1394,6789226074074929946774),(1396,13208332683067894718505),(1397,1612345298226061350),(1398,6752265019837868179496),(1400,1135039057156775977),(1401,85772108734599),(1402,8707894651365222842565),(1404,7969925795479666851976),(1405,77380144826437215941165225),(1406,544971293200875552),(1407,1153056760711856300),(1408,1080973869852729385),(1411,841831266974849477654486622214),(1413,12101573076290862874632),(1414,3394507171931082637332),(1415,34156139369258139397783584),(1416,27984953364),(1417,140754468913342),(1418,13577880060690827116592),(1419,1837530777488334914),(1420,140754468397215),(1421,1441214007527940128),(1422,1657386792460812336),(1423,1153058410314866871),(1424,9150454357554480742416),(1425,1117018059497611305),(1427,13577880060690558484528),(1428,86871082803233),(1429,981897982156210240),(1430,13208364209916567396425),(1431,74959193782878819228614776),(1432,62871559003799854209179781),(1435,197365894365220),(1438,990890881585020980),(1442,139104261415079),(1443,1072180899449401205105204060198),(1446,139104395649183),(1447,1261030437799796741),(1448,1842008535035191302),(1450,3088665),(1453,138550613057590),(1455,32039338422138197692694532),(1458,17247895616),(1461,76472675162475864973869080),(1462,138542089404440),(1463,16912998583),(1465,9335047910074916995096),(1466,108312969494662),(1467,1080964526151753840),(1468,139104396025925),(1469,6789226070776663449735),(1470,140754200109209),(1471,89464348029139843910148101),(1472,207264116506656),(1473,257506036793989633953746812936),(1474,1080990362527146057),(1475,544992735691145248),(1476,1603340298196131908),(1478,135255903985854),(1479,188023401160726),(1480,1950076232515371016),(1481,1117012568180719693),(1482,9150670547930928717944),(1483,170427993604115),(1484,14647012062338903851012),(1485,1130538762374013094),(1487,74357461319984127709347974),(1488,72543519098169630454317192),(1489,9445859002551438721230),(1491,1139510773430329398),(1493,9445859000902237937823),(1494,16712081624),(1495,74961444515344891086233720),(1496,23958618180),(1497,11437445232199360462895),(1498,11437445226701466550279),(1501,1085497268072218800),(1502,74355948497810652570968233),(1503,2793593),(1506,13208945174268498165798),(1507,136905171460322),(1508,74960079298657999914188948),(1510,30830265051111516765470724),(1511,17181818943),(1512,9445872513900143747292),(1513,15680241429891131244592),(1514,8855464068462723014696),(1515,1139541563112169662),(1516,65288783476248604302254213),(1517,34156139369258138592346129),(1521,1085493419445756077),(1522,8855193826645483528232),(1523,140754200355000),(1524,43984827621405),(1527,136905708413112),(1528,129757876101316),(1529,3691814546196360548097185681571974),(1530,1139547611433148600),(1532,609136019573626447386241253544),(1533,12654934865557425012774),(1535,16980582590),(1536,127006881996966),(1537,3837386693623442341908),(1538,1126035162276544687),(1539,27716534294),(1540,3984965149814424109076),(1541,111225344864159681416273937),(1542,19949305399692064763060228),(1543,188021186420761),(1546,131957436235919),(1547,207261633232903),(1549,169328750534681),(1551,6789226074625289691271),(1552,37385341706262),(1553,252559716987521837668862312452),(1554,1950076232515371028),(1555,127008761307337),(1556,8486529194685113376822),(1557,1261043631469543444),(1558,1135008822264774680),(1560,262463237744553761983627837444),(1561,187470289715220),(1562,29140413816852),(1565,4464580457792821968916),(1566,6789217063577542893701),(1567,1121523314298642585),(1568,139104932520117),(1570,74356059178275094828277929),(1571,169328347856925),(1572,3911052053485545758726),(1573,178283313818643190094904737796),(1575,16980123831),(1576,7047484994707095077028),(1577,6247229765881803170348101124898822),(1578,140753663287486),(1579,16980582638),(1580,13577312605488242303024),(1581,41210449325424029869817061098728341624),(1582,1153058410314768537),(1583,3911052053483196825604),(1584,122105418783589787157012521),(1585,55616823417926319323906193),(1588,106115691118616),(1589,11363649242107862130708),(1592,32039227755207094104539140),(1594,1396149973036736537),(1598,32040297697891868742270982),(1599,7969822190145161552008),(1601,11437445230550093045801),(1602,4464621029776383279121),(1603,544992735690924057),(1608,1441187619047604249),(1611,163281033904164),(1612,31435797800010367656861704),(1614,1540261310808268807),(1616,65893799828924820876370055),(1617,65893467769506650234495111),(1619,7010586999661312336025),(1620,188023401013255),(1625,2150165694783578738792524186435588),(1627,55616823417928518548480145),(1629,262466260354336282576882688044),(1631,9076653869361651949734),(1633,60755311598650549368701076),(1639,4219196807856904024472061639458951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc0c98c850fc1 0x21bc4ce883b0556 0x6bc3ec42dd863e 0x6d43ed436f8352) (w 0x2e1c25f836f102e 0xa9438b442f8326 0x267c15583808873 0xf540c7865f0872)) (q (w 0x186c31e831f0246 0x15521c0c0f301be 0x247421187cd0c1e 0x904085826f09d6) (w 0x26410588a302a6 0x28e429388451092 0x572232c3510c36 0x10dc59484ef0126))) (q (q (w 0x1ca42328411048a 0x20c30f8a61043e 0x273c49280df0572 0x256c26e80270f72) (w 0x3cc21786210f76 0x2c41c83511396 0x197c19a824082bb 0x2642db82a9012a)) (q (w 0x21142ef85e91652 0x1214202848b158a 0xe0441c835102ba 0x85c16e80f3085e) (w 0x1db43d584dd055a 0x1f0c3e080df12b6 0xae431089cb0f76 0x186c31e800b0c3e)))) (q (q (q (w 0x12c41548b2682bb 0x82c233802f0aae 0x1540ae80bc842f 0x2d7a02ac14d019a) (w 0x2f60768137193a 0x22d440a80cd822a 0x334400414d80de 0x32a066c06f1142)) (q (w 0x33446180cb81da 0x143427f814d0732 0x24943e286bd09fa 0x1bc54886210f72) (w 0x11f446440cd80aa 0x4843bc801b072e 0x22d40d48bc9023a 0x187c4298887106a))) (q (q (w 0x206a0a6c12d01be 0xfe4418415d9336 0xe9440b836f0376 0x6c00c421f890e) (w 0x2f2423e811d0242 0xe9440f881b102e 0x4b40a68487043e 0x2c30f80df019a)) (q (w 0x1f1437387bb09fe 0x1bec31087b9124a 0x2a4435686db09fa 0x2052066c05500de) (w 0x230a0a6c06f09ee 0x13fc0a6824589ee 0xaa0a6c05500de 0x2abc0c682970dca))))) (q (q (q (q (w 0xe3c0be809f07ae 0x1de404681df007e 0x6a45e4811d0242 0x221c41a835d0202) (w 0xecc316402b90a6 0x234460b847f055b 0x640ef831d05de 0x42c08e812109d6)) (q (w 0x249427e821f1792 0x207c40b86db0f72 0x121c1d2881b06ba 0x256c27184030056) (w 0x1bc548861f0f76 0x143431087c50dce 0x534005805509fe 0xae61eb882e843f))) (q (q (w 0xdbc3ec80ad031e 0x4841fc88310376 0x87c07d81030032 0xac24383a5102e) (w 0x3342718403029a 0x256c27f800b0c3e 0x6602a86210f76 0xae42985491069)) (q (w 0x912025c2fd0095 0x12c06f84e307ea 0x256c27f80510056 0x46c02a86210f76) (w 0x7c41d28b6c80a3 0x6418f8051025a 0x1f9a00cc05509fe 0x24745de405183c2)))) (q (q (q (w 0xbf41d08a65019b 0x3341c7414d8c36 0x82435240cd8742 0x13f405e84f683e3) (w 0x1f1435e81150a1a 0x1ff431387b9124a 0x2f600c888d00aa 0x30210fc2c30f8d)) (q (w 0x60c0c287170596 0xab41e14185813e 0x14fc520824585f2 0x217444a842915b6) (w 0x87c44d85bd0cc6 0x10dc50681850fc2 0x130434b84ef09c6 0x1ecc00d808d13e6))) (q (q (w 0x42c08e812109d6 0x18f409684fb0c3e 0x20ec0d48a610a1a 0x1bec3d084ff103a) (w 0xdd4445888d09fa 0x2f444f800b10de 0x1eec4ad87c50dce 0x18843dc89cf124a)) (q (w 0x187c4aa80550032 0x20ec0d4800b10de 0x15427f881d017a 0x145412242ad8032) (w 0x217420788951482 0x223444d8b3d0cc6 0x256c271889f0c7a 0xb761548afc848b)))))) (q (q (q (q (q (w 0x63c0bc83b10182 0x87c3f080ad12f2 0x1040408121048a 0x37c07c80ff0f66) (w 0x13f4530850d09f6 0x207441d81a9111a 0xdd444587bb09fe 0x2f444f800b10de)) (q (w 0x18843e286e70032 0x149c44a417980aa 0xe86122866310ba 0x1f8410f889b167a) (w 0x1ecc00d81850982 0x13ec0a1811d0242 0x2984286863d025a 0x20ec0d4888d09fa))) (q (q (w 0x222c3dd84ff103a 0x227c005886f06ea 0x273c3e286e7017a 0xab402a86210f72) (w 0x226a208c01902f2 0xe8644f863d0742 0x1c5c11b80af0181 0x87c3f0809f007e)) (q (w 0x100c21b8a0d0742 0x13040aa84e309de 0x13ec30f801b011a 0x13f4530850d025a) (w 0x207441d81a9111a 0x21bc1ba888b09fe 0x1b9c05e889f0016 0x273c3dd895b0f8a)))) (q (q (q (w 0xab402a86210f72 0x8de208801902f2 0x130401280cf1129 0x914331885d09b6) (w 0x18f4096889b167a 0x222c27e888d14c2 0x227c005886f06ea 0x1eec3be87c50dce)) (q (w 0x8dc3d980410c42 0x13ec208827d02c6 0x20740bc80bd0352 0x6441d805509fe) (w 0x2b42f1818e848b 0x1ecc122821f0fc2 0x104413e8163046e 0x20740d4888b02f2))) (q (q (w 0x13fc286883b06ea 0x2c437805509f6 0x2f600c889f017a 0x3052065c0cb09ed) (w 0x329c0c781798416 0x6ac06587fd0246 0x16dc2f382c30fc2 0x1af449287ab1136)) (q (w 0x1ee43e086630cbe 0x2c641ea863d0f8a 0x227c1008621103a 0x13fc2858a911076) (w 0x2c437888d00aa 0x6405e88890c36 0x2f609289928033 0x32e16682d904c1))))) (q (q (q (q (w 0x13dc3ff4201847a 0x123a0d3c30b034e 0xa452083c306ee 0xbc40e8831309c6) (w 0x1c1c37387c303f2 0x1b043dd895b0f8a 0xadc0df8266846f 0x198c32f88110b6e)) (q (w 0x205458c83d50c7a 0xc2c0778b510b22 0x1eac3dc89cf0a16 0x8dc0d3861b0f82) (w 0x188427e8a611522 0x6402a80dd09fe 0xc4c17982a0837f 0x179c292851f0562))) (q (q (w 0x200440882670bbe 0x197c33286630b6e 0x1fdc31e8b1907aa 0x37427184f7102a) (w 0x1df44ad87c50e0e 0x18843e087ab0f76 0x6fc15342458c36 0x2a4411b81a7048a)) (q (w 0x13f431080dd14c2 0xc2c02a84ff0a16 0x4541b841a78032 0x2174455407980f2) (w 0x2dac45885270cc6 0xb3c3f141bf8c7a 0x10a4275810b0376 0x6fc38b82f71156)))) (q (q (q (w 0x6a431e83eb1142 0x20f445a881f10e2 0x273c492812d0016 0x20fa0dfc6210f72) (w 0x221a122c2890352 0xaac41f42898b76 0x91414483ed10e6 0x149c1cd42a192be)) (q (w 0x1f6c10f82ad96d6 0x4b40d481b510a6 0xdd631087b9139e 0x4b44438c2d0511) (w 0xdde2e787168513 0xe6e31e861b0cbe 0xe6c1d0c3b111a1 0x42c66188448737))) (q (q (w 0x212421484eb0892 0xe0441c83510736 0x2c15083750512 0x256c286850b0616) (w 0x28cc3dc89250f76 0x2d440df84db0f86 0x13f4530823701be 0x188409680831522)) (q (w 0x13ec00c81a709fe 0x6ec1b7438180aa 0xfac15583dd1042 0x206c41a899f102e) (w 0x37c5a881bf0702 0x298411b84fb0016 0x4b40418a9109fa 0x188400c84ff034e))))))) (q (q (q (q (q (q (w 0x287c52041bb80aa 0x20c5b582ab881e 0x22d41b7c95b09c6 0x256c15584e28703) (w 0xc4417983b88557 0xaac13385b911a2 0x1eec096808314c2 0x1f043d587c50e0e)) (q (w 0x207c41e848d0c42 0x1c1c0dd83810c7a 0x228427d87bb0f8a 0x22d4005887107d6) (w 0x8dc285850d0e2a 0x20c54884fd14c2 0x13fc31081a7025a 0x13ec0df80550032))) (q (q (w 0x2a4427e8a61046e 0x18840d3812d0106 0x6fe02a801909fe 0x214c46483c10ef1) (w 0xf5405e4381910e 0x21cc41f87770773 0x3e407f838107da 0x9164af82a1048a)) (q (w 0x206c41a83eb1041 0x3fc3bc4245848a 0x256414480bd060a 0x30b409181a907aa) (w 0xa26096888710a6 0xf540c784390cbd 0x186c41c815d0246 0xd4416942a18c7a)))) (q (q (q (w 0x87c1558b6a85a7 0x13ec0da83750fb6 0x1f1438387bb0a1a 0x6fc14482450376) (w 0x2a4427e8a61046e 0x13fc310812d0106 0x2c0d380550032 0x210c00d8a0c86eb)) (q (w 0xaac085811f171e 0xe6c3ed8849012a 0x1c1c30f836f043e 0x138c3dc89250f8a) (w 0xd443dd895b0376 0xa8416983750c56 0x298411b82450512 0x2a4400c862109fa))) (q (q (w 0x13fc286812d0106 0x6fc005805509f6 0x10a43b441bb834e 0xe6c3ed8849012a) (w 0xdd40dd82ad043e 0x187c150835105a6 0x273c492850d09f6 0x6fc14482450f72)) (q (w 0x2a4427e8a61046e 0x13fc310812d0106 0x2c0d380550032 0x2b410f87de812b) (w 0xf54331818f1106 0x5743ba8aed1632 0x5e432f415d9072 0xf543318957031e))))) (q (q (q (q (w 0x186c58c81230352 0x2f20bcc3510c7a 0xd440bc88430742 0x25407c80ff02ba) (w 0x6fc122850d0512 0x13f453082370016 0x188409680831522 0x640d3805509fe)) (q (w 0x20ac56d8266812b 0x20c40f7820b0b6e 0xf5433189570cbe 0x205c31e8b190246) (w 0x25440d8835133e 0x273c3d581bf0c36 0x188411b87b90f82 0x142c27e8a9114c2))) (q (q (w 0x6402a800b09fe 0x660d3812d0106 0x1562ea847b0321 0x2561e883cb04c1) (w 0x20020aeca1309c5 0x298c4b341918ff2 0x6ee07a826a834f 0x6fe21a84a90ca9)) (q (w 0x2caa01ec91d0079 0x59c13e421f8a0a 0x8140598060846f 0x3241658716848b) (w 0x69a051c4cb0146 0x14a20d3c10b05fa 0x58c13e426b8382 0xa8624a84668513)))) (q (q (q (w 0x22d2156c40f1481 0xa422842d389a6 0xdd60e6830e86df 0x24e21c0c4bd1815) (w 0xed450d439b860a 0x286a146c5bf051a 0xe860ff86f10766 0x52a1bcc01506f1)) (q (w 0xbf449c414b802a 0x7fe14581fe8783 0x1e7a145cb970786 0x82c3e643cb8fa6) (w 0x256c492807887a3 0x1ee43e186e70d7a 0x5d21eec7c50f76 0xb5412141758412))) (q (q (w 0x54a104c1e10712 0xa221c4c0810242 0x25042fa4289823a 0x102463843eb9136) (w 0x38c07686848823 0xf2e20083ca885f 0x2f2221cc6b111f5 0x145412f44658326)) (q (w 0x8ea23ec77d12b6 0x209a017c02f03da 0x7b645d88ef073e 0x7bc105854511f9) (w 0x212a23fc58b0b12 0x273c23f833907aa 0x2c43f86210f72 0x22b408d82fd0c36)))))) (q (q (q (q (q (w 0x23ca08dc019112e 0x150c47e840700a2 0x6443f858b0b12 0x1332246c4030016) (w 0x2e2427188f301be 0xc741358726891f 0x177a135c0df004e 0x212c1fc89070a16)) (q (w 0x12ee4e585890b0e 0x11bc2c3890f04d6 0xbe43e087ab11a6 0xbbc247848d0236) (w 0x1df42c5858d0e8a 0x2c43f87bb12b6 0x225c31087b9139e 0xbdc417426b8032))) (q (q (w 0x243c246c63d08df 0x13ac21488fd1096 0x249408d826b0232 0x6444b86210f72) (w 0x3ac1d2882c8237 0xd74406890f0976 0x46c31387c10f56 0x64005887f112e)) (q (w 0x186c1ea83388237 0x21fc4e7847f1096 0xbbc17888ad0016 0x1ee42c5858d0e8a) (w 0x6408d86210f76 0x30ec085816884d7 0x273c23f82ef0a1a 0x22b44258c870f72)))) (q (q (q (w 0x269c40680ef10fe 0x1d14178800b04d6 0x162c2c686210f76 0x1ed2005c0190236) (w 0xbf440240198592 0x4a409388de8237 0x2e3c4a98aea84d7 0x20cc07588128593)) (q (w 0xbf430d80cc88ff 0x136423d85d4819b 0xfa247c6110cbe 0x2ffc44f44bb8502) (w 0x227441d83d5097b 0x2472260c00b019a 0x186c19c823904e2 0x133653b88508473))) (q (q (w 0x2a4c24744d388fe 0x199c56b820b0a36 0x2474431893b0236 0x2b7c42c804b1132) (w 0xbf419884d30c2e 0x46e1ed80df0016 0xc1432f827900a9 0x318c333820b0c16)) (q (w 0x329c4c889bd04ae 0x9740ba81230522 0xa9c30b883b07aa 0x37c260811b113a) (w 0x26343e740558016 0x23ec32e852a8237 0x134e3e788988983 0x146c30880d907fd))))) (q (q (q (q (w 0x205c07587f687ff 0x2b2c1018ab689ef 0x532287c2fd118e 0x20020a6c171072e) (w 0x208444c80eb0f6e 0xe5c6228ab6872f 0x295c56f81df029a 0x37c17e850f0c2e)) (q (w 0x222c33481b8829b 0x2c02a814d113a 0x102c04e817680ab 0x2c08d409d8a06) (w 0x46c56f803c8237 0x7c446f411b85fa 0x46c08180fb0f9e 0x245a07dc2fd0016))) (q (q (w 0x245a025c00b0096 0x80c08dc00b105e 0x41c55983d50672 0x53630d82fd01a6) (w 0x12c0a68ad90235 0x12e30d80cd01f6 0xffa07dc91d0a5d 0x46e101820b12e2)) (q (w 0xd619a80350129 0xbf456f891d0671 0xcc430b811b0c2e 0x3ec52b81df05fa) (w 0x8e204ac2fd15be 0x3ee18d82fd027a 0x3ec08380350255 0x185c17e833901a6)))) (q (q (q (w 0x273c2898bc4806b 0x13843a6848f0ca2 0x9c427f82610d16 0x24144ba82430cce) (w 0x40c559802d0056 0xbf418d882f0ef2 0x80c0f780d30c2e 0x25401a83350416)) (q (w 0xae02580cd00aa 0x34c0068125020d 0x33402580950056 0x2b644178b6e8057) (w 0x12c015892f0c2e 0xb660a818c8057 0x26ca01acaa10371 0x1ce2025c8930e9e))) (q (q (w 0x98c4c1405589da 0x2c01a889c812b 0x34c19b402b8056 0x8ec11f8295145e) (w 0x784198821d187a 0x23e4476882f0406 0x77453c4035922e 0xd4c1a2889c819b)) (q (w 0x237a015c00b0056 0x138a07dc11d0242 0x1d1421782f9055a 0x41e4ad85150852) (w 0x186417b85cf1735 0x29fc499411b840e 0x10fc288412b89c6 0x4f608a81a3181e)))))))) (q (q (q (q (q (q (q (w 0x1a3a0a6cbfb181d 0x204c419847f032e 0x28e425c89b682ef 0x260c1d983e2832f) (w 0x1dc42cd85990e46 0x12fc161851114ce 0x3ec0ef824283e3 0x1fc405782cb031e)) (q (w 0x20bc14183d703e2 0x65c47680991226 0xa0c0f841df9226 0x77c0d787f1105e) (w 0x67427f83f91226 0x77e00583a51066 0x13fc11cc3a51065 0xab61d281768477))) (q (q (w 0x2c11d42f98476 0x77c4098115055a 0x2c48b88b300de 0x88e1118a3883bf) (w 0x77e00581df10a1 0x245c156c399118d 0x77e015800b03be 0x256c35d868706e1)) (q (w 0x14ca18dc70b0e1e 0x31407b43358b46 0x20ba062c1e115a2 0x24942758423048a) (w 0x237c07d874d0102 0xc0406f810309c2 0x3dc1cc80c481ef 0xe9441984ff10a2)))) (q (q (q (w 0x20cc27f8176818b 0x5de17c891681ef 0x23e406282ad0016 0x290a062c00b122e) (w 0x165c3b3853712b6 0x244c25f8bdb0a22 0x2b4463183350fe2 0xe94419819d09fe)) (q (w 0x81441742f983c2 0x40c46f8081047e 0x784085830105f2 0x214440982ad0016) (w 0x23e448b80c5022a 0xac00588b303be 0x77e2188868818b 0x8fc1218293105d))) (q (q (w 0xab60f08099040b 0x22d217cc1170821 0x173c5e343978056 0x11c4654868487c7) (w 0x234040877887ff 0x960128c0c887f 0x2494271852b171e 0x1cdc39a895b0efa)) (q (w 0x123e28a84250892 0x140e56883e3071d 0x300426084230461 0xe3c1f182070a26) (w 0x123c48285030382 0x184c5f789150972 0x23bc03781710202 0x214a0b8c51d0cba))))) (q (q (q (q (w 0x252c46487f30f7e 0x24540cb819d0336 0x20d427f861317de 0xac1cb88ef02e2) (w 0x6944fd4171818a 0xeb433985b28463 0xbfc13f84990c62 0xc7429a85330c0e)) (q (w 0x14ca17fc1e115a2 0x144c13a43e3841e 0x184c4e786310a8e 0x109427f84e10e9a) (w 0x40c3bc820d120a 0xe3c41a82ff01be 0x90c11f81ef0526 0x23ec0f08301087e))) (q (q (w 0x40e062817111de 0x40c0b8c61300fd 0x6740cb4103818a 0x16dc551420d89fe) (w 0xbe422442ff965a 0xbe60fa8425171e 0x113451c801d1965 0x4643c08a330eaa)) (q (w 0x300c3ac852b022e 0x762038515084a 0x2ffa247cbb10a55 0x271408144c187ae) (w 0x7841024103818a 0x140e2788634840b 0x303a287c103018a 0x22d440a8905084a)))) (q (q (q (w 0x101c271874d124a 0xc7406f88ef0c2a 0x143c081802b0c0e 0x11c2287c8fb018a) (w 0x13c5e6451b885e 0x149e38583288a3f 0x4cc09a858f181d 0x14be08a86bb0d0e)) (q (w 0x205448281150eb1 0x18d430a81c1116a 0x13c428780c50056 0x143e47d88ef0206) (w 0x40c06284f1070d 0xec10743878a1e 0xc74107c5350a66 0x78428186030c0e))) (q (q (w 0xe1e08180c5070e 0xcbe21481fd065d 0x271a281c1031029 0x140c287c6130cc2) (w 0x1c3c0864503818a 0xffa086c6850a5e 0x7f45fd452f924a 0x2a445af82530852)) (q (w 0x14de27e80ed01c6 0x2bc060817d0319 0x1fcc04b81ab0596 0x214c1eb828303e2) (w 0xe3c0d185150a6e 0x5b20bec0eb106a 0x303c12087610552 0x81c600842308b6)))))) (q (q (q (q (q (w 0x18d448a817d120a 0x20d43098bef071e 0xe5c03780eb11f6 0xac06283870346) (w 0x46c1c7417d8a06 0xecc31d41f1920a 0x7c42148107021a 0x20d453086fb0d2a)) (q (w 0x13fc27e8a91081e 0x23ec429868f0256 0x5f4615892d0d6a 0x10dc037821d0346) (w 0xe5c08a802b070e 0x92c46441078a06 0x143c0628107021b 0x118413a4107818a))) (q (q (w 0x7841248ad102fb 0x1420f8c9c70c6a 0x15120bec51902fa 0x7c20fdc5b903f6) (w 0x7c60f0831d0c0e 0x2141d88b8d04e9 0x16dc2a08779065a 0x20d413380fd020a)) (q (w 0x271c28e84ff0a16 0x25c3f9431d8c26 0x100c25884bf08ce 0x241418e8b0d0a22) (w 0x271c48a817d158a 0x1dc430988670c6a 0x1af421187090f56 0x30ac49686b30d72)))) (q (q (q (w 0x20540d188b5022a 0x4340f880df00de 0x3141c381030056 0x22941fd4103820e) (w 0x143c08141078492 0x1d7c26e40c5818a 0x4361e488548207 0x22720bec0c5113d)) (q (w 0x3140be800b138a 0x5f62f584dc818b 0x4541ab8177118d 0x22cc10e87511026) (w 0xac00580c506be 0x7c627c87ca82ef 0x2afa18ec3a508fd 0x308a1c3c1f5084e))) (q (q (w 0xcb460783ff009e 0x3b438c8709124a 0x1adc1f0828301c6 0x13f444f881d0e2e) (w 0x222c0d1806f09fe 0x1ff408a889d06ca 0x87400580c50ea2 0xe5e0bb802b1112)) (q (w 0x1a3c1eb8717054d 0xe5c41d889f17fe 0x4541b2888b0346 0x87406287510ffa) (w 0x2c44e802b1112 0xec425e402b82ee 0x2c0bb889d0056 0x23404084008057))))) (q (q (q (q (w 0x7841808205066a 0x88c42e8902818b 0x90414d865a82ef 0xe4441780cb0b92) (w 0x23b404c822386ba 0xfe442843019226 0xffe2768636872f 0xfaa230c4ff1429)) (q (w 0xe4c38b80cb0b92 0xc3429543eb8bae 0x256c3be874509c6 0x12f60e789b0861b) (w 0xaba27cc00b122d 0x140e42982af8242 0x11a423684a30869 0x14ae02e8778886b))) (q (q (w 0x197a29bc3691029 0x14e229fc18f182a 0x119a2a1c1e3082e 0x16405a80150826) (w 0x58202cc8df145e 0x150a2a4c7230e0e 0x12ee0f184170976 0x249435d875506e1)) (q (w 0x248c2a5c6ff0e0a 0x180c29a458b822a 0x163e0f184170b1b 0xbc4275851f0655) (w 0xcdc32989308a3f 0x2f6a19bc20b1272 0x1c040994593834a 0x179e03f88ee8b77)))) (q (q (q (w 0x6ea2f5c12310a5 0x273c27184eb009a 0x1cdc39a895b124a 0x101c25c842514d2) (w 0xcdc48285e70a2a 0xc7c30b8a6b0bd6 0xda409688fb0056 0x114199404d89f2)) (q (w 0x2a420ddc427070e 0xecc65d45e796a2 0x1d5c0e686e70652 0x13f42f384e31362) (w 0x73617884070376 0xecc1da869300e9 0x1de419483750036 0x48408e86e70e0e))) (q (q (w 0x28444298757034a 0x6ec0e68a39032e 0x238410e84070972 0x42c01582f1025a) (w 0x181e55288528377 0x34c43480ff0a55 0x34e04c84ed0c0e 0x181e51289ab188d)) (q (w 0x34c477462185e2 0x188441a88fb0376 0x317a069c02b116a 0x13f4470802b01ea) (w 0x26c40e7885a8377 0x73408b81190376 0x101c01588b511c2 0x241422a87788c4f))))))) (q (q (q (q (q (q (w 0x112417c8cb70846 0x249439d88770fe6 0x64c0d2885300c6 0x65c508874d0ea6) (w 0x101c25c86271472 0x22d4310883511c2 0x2a9c0ad41978056 0x65c47784ed0132)) (q (w 0x29ac310883501a6 0x23ec015804d116a 0xaaa026c4f906d2 0x24410b89050852) (w 0x100c32e84230ef2 0x138c27581270252 0x24943d5885314d6 0x1ae453089a512b6))) (q (q (w 0x4cc27e86b50d66 0x23ec470810b0d1e 0x20540d1802b01de 0x34e27c8353009a) (w 0x2b6c1748c250f19 0x197c3bc85b70036 0x5d40f7860b060a 0x2a441ea895712b2)) (q (w 0xac07788e110a6 0x7bc00441978346 0x1d3442989cf12ae 0x14540cb868f09c2) (w 0xd4c0698337120a 0x3bc47d84f90c2e 0x13440a81a30056 0x26941b989828013)))) (q (q (q (w 0x1ad424483b3076a 0x112c095892b0d1e 0x24069c8b5022a 0xac07788fb11c2) (w 0x2602688150346 0x280a026c1a910ed 0x14cc1fd8499011a 0x2dec30783050a6a)) (q (w 0x8fc149821a832f 0x11d43ca42178486 0x476090811d16ea 0x59c0b184d910ad) (w 0x11560d4818b01b6 0x214a23ac1ef0655 0x7740cb862792b2 0x17ac1a98667007a))) (q (q (w 0x1de20cbc4f90012 0x6c093c1270252 0x138c4708a0d10a6 0x4cc27e86b512b6) (w 0x3bc28e810b0d1e 0x14d420b87788253 0x25640ba860f060a 0x214c01e81dd07aa)) (q (w 0x13c40d184370252 0xd4c5038197102a 0x4a627c80090056 0x7bc11f81e30a05) (w 0x65e08584250666 0xefc0f1811d10a5 0x5140cb89050a32 0x199c03f863511de))))) (q (q (q (q (w 0x4761b482f10c26 0xe1a0a2ca9109b9 0x136c0a981bb00c6 0x20d40d480df01ce) (w 0xc420cbc02b0c42 0xbc45c787610e0e 0x249439d82f88377 0xe1e37f870305f3)) (q (w 0xac17881970621 0x65e47084b9070e 0x318c03182310fe5 0xbe43a9423182a6) (w 0x89c11842f98e9a 0x188441a81a9032e 0x12e417c84250056 0x194c22a419791c2))) (q (q (w 0x20d418581870c9e 0x13e4004811d0c42 0xac09488b510a6 0x24140cb8a6a844f) (w 0x4741b48853044e 0x13e40048129116a 0x5c4477411d8056 0x93a08ec4f9023a)) (q (w 0x29441d984fd0052 0x152c495868f0d66 0x454225812b125a 0x47440a80ef0346) (w 0x238409488b505e2 0x2601580090a3a 0x26004800b12a1 0x4760d084bf0a21)))) (q (q (q (w 0x17ea094c3cf148d 0x28dc3ab41718992 0x89e077858a832f 0xffa118c3cd0fa9) (w 0x13c44e0424f86d2 0x240dc84f8877f 0x241c18814879b 0x34a22ac4f90897)) (q (w 0xac07788e1079a 0x34e46484550346 0x34c0dc82271169 0x2401588e108aa) (w 0x640d640d389f2 0x6b636b8a608033 0x25d21e6cbe71209 0x2600480d306ca))) (q (q (w 0x10a462f40d389f2 0x152e091885088ab 0x56c4aa8081165d 0x21440d489f301f6) (w 0x22cc27786211066 0x25641828c5a8103 0x20cc42881230352 0x198c48984b917d2)) (q (w 0x23b440984ef12a2 0x114227458b8016 0xac2c58080808b 0x206005881301a6) (w 0x21dc07c83b911bd 0xee609181a912aa 0xc4c228802909c5 0xc42227c9a512b6)))))) (q (q (q (q (q (w 0x1d1c1d9832f16a2 0x11f43a284710dea 0x145401582f1134a 0xb0c59887f0865f) (w 0x9642f044518552 0xcac27583b30a82 0x1d6c3d383291766 0xac178832f0e16)) (q (w 0x614282808a8a83 0xb0c22887f10996 0x1c641ef44518552 0xbc4194858b8e12) (w 0xed417d89828bc3 0x256c1ba85e10766 0x2c5217dc2f1134a 0xecc1da865f04b2))) (q (q (w 0x1c2c3d383290762 0x1504481861905f6 0x34c005863d11ba 0x114417dc02b05e2) (w 0x214407d81a901fe 0x22cc31088330216 0x34c04c802b0a96 0x146410b45418016)) (q (w 0x105c0f185e18a6a 0x3ec090854111f2 0x2c04c854b10a2 0x5cc1bd863a8a83) (w 0x12dc36287b10df6 0x13fc0ce87570e9a 0x20cc0798a2517d2 0x240c46f8515009a)))) (q (q (q (w 0x2f410582ef060a 0x23741ea895712b2 0x244c2a0802b10a2 0x34c00589510cc6) (w 0xbc4197852682e7 0xaac530432f8056 0xaae01589a508fa 0xdee0d282c307c9)) (q (w 0x333c056845900c1 0x286c0f7837b0fe2 0x252030c1a902b6 0x2cc60482610816) (w 0xec41d9818f04b2 0x1c6c3858bb300c2 0x209448185150556 0x37c07c88df0082))) (q (q (w 0x6a402689550252 0x26446e830b10a2 0x147433189130a82 0x22cc310883305e2) (w 0xac069895102e6 0x2564428404d8016 0x16bc0ee85330c1e 0x13f45064095807a)) (q (w 0x138c270800302e7 0x62a12cc95b089e 0x1c2c03083b102f6 0x10dc46e82590e36) (w 0x20cc17886631226 0x18602080df0c42 0xbc40bdc9a50621 0x3e403088de8a4f))))) (q (q (q (q (w 0x1884419887712aa 0xac04c80951166 0x254433189130a82 0x2c02688f901a6) (w 0x188441988510352 0x13447c80951166 0x254433189130a82 0x204005802b01a6)) (q (w 0xf7a026c00b1026 0x4640e640618d1a 0x2062038a39160e 0xbec15882f90741) (w 0x19ec34184e90daa 0x1cec1ba81f514d2 0x1d4c3738707124a 0x87404087570e9a))) (q (q (w 0x12e4178800b11ba 0x20601580f501ce 0xac17884071302 0x10442f384dc8743) (w 0x1cec022454181ce 0x7d4213875d0666 0x1eac1468380808b 0x1d4c17c80750dce)) (q (w 0x1e8c3488a110eae 0x19dc20885e70a82 0xbc410e804516a2 0xac07a80e70972) (w 0x18c5488a1080eb 0x4640aa8b510822 0x37c07380750216 0x260203ac4b90056)))) (q (q (q (w 0xbe601581f585e2 0x165c3d5868703a9 0xa2c298870d0e1e 0x240c36b87a10a32) (w 0x10440dd8a610df6 0x11417c8403080a 0xac17888dd043a 0x11600588f90972)) (q (w 0x45c274841102b9 0x237403a80450232 0x188441988510352 0x204c1d084b90056) (w 0x13bc33189130016 0x87449e80d311da 0x2c409804d1352 0x57608d8716808b))) (q (q (w 0x34c19781bb9206 0x2e4a0eac00b11ba 0x63c4c181670162 0x23741d883b30316) (w 0x21440d481d50163 0xaec01586211066 0xbec16187f10562 0x13449e88131352)) (q (w 0x34c3318913043a 0x114407d41d58016 0x6a4022809903aa 0xac310883310a2) (w 0x244c40989a905f6 0x13449e80d30cc6 0x240a0eac00b043a 0x2c446f832f03be))))))))) (q (q (q (q (q (q (q (q (w 0x53c09f80f901fe 0xaec15887f103aa 0x26446e82fb0586 0x20cc42881a9008a) (w 0x24f440989a90c42 0x244c015821d009a 0x147400580d30cc6 0x1e9c14685de829f)) (q (w 0x40c2f885150e16 0x2c5c23885990816 0x12f2081c7a31522 0x2d4434281d5881e) (w 0x46408b810303bf 0x24f446e802b029e 0x204c02689a9043a 0x2c06986631226))) (q (q (w 0xaa404588de829f 0x28c1f2804102ce 0x2f343f8828904fa 0x13ec27e850d08aa) (w 0x1c6426e84eb06f6 0x1c3c384895b0d0e 0x10dc46e83290e16 0x22e42881a90132)) (q (w 0xaec3a987ab0bd1 0x11c452f84dd0b3a 0x2d445208a91162e 0x305213ec0f501ce) (w 0x163c308865f0a32 0x136413e804111be 0x63c06d816702c6 0xec41d983b50316)))) (q (q (q (w 0x6a446e830b0116 0x188441982f110a2 0x34c00589130c7a 0xac07a80e701be) (w 0x128c0c284d48083 0x11b423486490b5a 0x51c07d84170a86 0x1f2a045c1a90132)) (q (w 0x14842578649046e 0x177c27585b70846 0x1c3438787ab0d0e 0x198c489863d0352) (w 0x63c0b38bae81b7 0x36c19483b10316 0x12dc24585930fe2 0x100c26d8a0d0906))) (q (q (w 0x37c07a808b0082 0x6a4022843711ba 0x20cc1a882f110a2 0x24f440989a90c42) (w 0x244c015821d009a 0x53c47c80d30cc6 0x40b940418016 0x99c2db852081b7)) (q (w 0x129c3e584830b5a 0x63c23381670962 0x6f41d884230316 0x1d6c3d3832909d6) (w 0x7d420185270e16 0x6a404c88dd0082 0x188441982f110a2 0xac02688131352))))) (q (q (q (q (w 0x34c33189130c7a 0x114005814f11f2 0x1d5c17885488083 0x5ce5a88a9109ba) (w 0x5cc1d983b504f9 0x18615d806082e7 0xbc40c2c9a518a5 0x116412288de846f)) (q (w 0x192406382610512 0x148429d81dd03c6 0xaa42db828d047a 0x8dc3d384df0bbe) (w 0xbc410e832703de 0x55409488f90c7a 0x100c3d181a90132 0x2c5c238848b00c2))) (q (q (w 0x8de331891311ba 0x18411b81850e15 0x1fc458b82f1043a 0x2374238848b0b26) (w 0x982030c6631226 0x2c40c78263015e 0x1fc403083b1076a 0x11c40b9848b0b26)) (q (w 0x237406f8b511522 0x34c3318913008a 0x4a408b8119029e 0x20cc0d480410216) (w 0x26a401588510c42 0x874026893d1026 0xb2c13040618016 0x7bc11e80af85ae)))) (q (q (q (w 0x2c61bd83270fe2 0x1fc40ee82cf04c1 0x1fc2058c37b0162 0x12c405682bb0176) (w 0x8c02c88df1306 0x237400d840d0042 0xaec52f401b8152 0x6c3428a4109be)) (q (w 0x62c0c7816702c6 0x2c41d883b3076a 0x1c2c34e87a703ea 0x4a403085270e36) (w 0x1040858119022e 0x198c489814f11f2 0x11404c88dd01a6 0x20cc17888510352))) (q (q (w 0x24f440989a90c42 0x2c015821d009a 0x12d403586288037 0x1d4c39d8449089a) (w 0x8e087841109c6 0x138c2078a1f0d09 0x1ad454889a512b6 0x3bc46e81330d1e)) (q (w 0x2b1462f40418346 0x1c1c3b38a9d008b 0x240a026c75712b6 0xbbc1e281690416) (w 0xdfc3a6804d139e 0x186c1ea865f0b6e 0x45408784e91166 0x3bc46e80410216)))))) (q (q (q (q (q (w 0x254400d81a30056 0x198c489863d10a2 0x1c5a02cc00b01a6 0xbcc4c180618506) (w 0x13f44d283731242 0x3dc099868f0d6a 0x4b446e80590226 0x6c0d1802b01de)) (q (w 0x16600580d312a2 0x16dc0ac85271165 0x13f428587ab04ce 0x4cc34786b50d72) (w 0x68c01580ef11ba 0x18f442889510036 0x2c06986631226 0x1a243ab406b80b2))) (q (q (w 0x142c52084e1003e 0x4e4562826714c2 0x96435a87670f4e 0x11aa054c02b01de) (w 0x82c2ea84a50952 0x25640b482350406 0x23b42db80a905de 0x13a4459802302b2)) (q (w 0x42c08a810f0226 0x198c489805900d6 0x68c27988510c7a 0x2c46e80d312a2) (w 0xac00d80ef025a 0x26d42fe83148037 0x244a011c4e31356 0x23740e6808102ee)))) (q (q (q (w 0x34c58c88b30c7a 0xac005801b10a2 0x7f4214833280b3 0x2d44040c1bb00d7) (w 0x22cc17888dd1522 0xed461840a99632 0xdd428f8ca90766 0x1b9c38389250652)) (q (w 0x2a426e87570e9a 0x188441982f111ba 0x6c0698b191166 0xac07a80e70016) (w 0x29840408a408153 0x3d402c80a90816 0x20cc17888dd01ce 0x34c58c88b30c42))) (q (q (w 0x2c015801b10a2 0x2c640fa88b280b3 0xac00d80d310a2 0x3442ff40818016) (w 0xecc520863b02be 0xbc428a832f00d6 0x5ec38540a98056 0x186458983b10652)) (q (w 0x1bd435f80a91206 0x102c2078a610df6 0x237431080590102 0x34c58c88b305e2) (w 0xac005801b10a2 0x24f40d8839480b3 0x206409821d118e 0x240c1e28bb30b79))))) (q (q (q (q (w 0x273c081891310ba 0x13743ab874d0dce 0x1e8c54884710816 0x45c0ef82f111ba) (w 0x20402c84e90232 0x214431e8b191166 0x6c46e80d30056 0xecc28b40598016)) (q (w 0x173c1eb8a948103 0x174c0f840a98c32 0xf5c32c865b0c0a 0x18f432685ad0e2e) (w 0x13bc20b85e0815b 0x3460f1808d13e6 0x3de2e386230669 0x23b420b8af908d1))) (q (q (w 0x51c07b891300ea 0x48404681e301a2 0x204c0d488dd01f6 0x2b428385050f96) (w 0x1884419805911f2 0x21440698b191166 0x1d6005802b0036 0x138207bc13b0e2d)) (q (w 0x3dc03a81039866 0x20cc0d480ad09f6 0x2c6445982f10c42 0x6c069802b10a2) (w 0x2c02c88f91026 0x1c5c0658a4480b3 0x53e2d180758726 0x21420afc1b110a1)))) (q (q (q (w 0x164463893d06b2 0x2c069821d1026 0x2c6406940598036 0x214400588b30036) (w 0xdbc18b41738016 0x5ee4d2895b1622 0x19320c2c3e70e36 0x6ee2d6841304a2)) (q (w 0x248a0e6cb1910a1 0x45461586b5134a 0x164077817303bf 0x66434741738056) (w 0xe7c41941f189fe 0x734459811503e2 0x1640778173118e 0x34c015800b0036))) (q (q (w 0x16607781de8037 0x77e00d866101a5 0x15320faca830e15 0xd0c38b4235897e) (w 0x9160dc88aa846f 0x946453824f0ffd 0x10a460386b30265 0x18e40be42638226)) (q (w 0x5f64ad877d061a 0x9140dc84ab1161 0x5e60bc8848848b 0x1ffa133c4f10c5d) (w 0xefa13ec1b90706 0x6c21b827d025a 0x6e4128427d83be 0x94613e81df0036))))))) (q (q (q (q (q (q (w 0x13843ab872307c1 0x2c4c1d8893709f6 0x3bc0d1863d0c26 0x34c00d81df04a2) (w 0x2a441e427d8056 0x77c0dc88ab04fa 0xf1213ec0d30036 0x1a3c15584e90f0e)) (q (w 0x24dc2db84fb04c6 0x1bc0d18b131546 0x9f40dc863d0c26 0x6c0ef825101de) (w 0x2a8a131c0d30056 0x184c1318b130546 0x98e00d80d303be 0x1a3c3a684e913ad))) (q (q (w 0x33427d851309c2 0xf5c2db8261126e 0x184c5898aa3079e 0x20f413188a90c7a) (w 0x3bc0d1827d0372 0x34c00d802b04a2 0x1e1c17f425183be 0x184c28a840702fa)) (q (w 0x98e1b489c482fb 0x1fd43fb80a90e2d 0xa365d5871684fb 0x130438b42ab8c7a) (w 0xb3e3fa87f70597 0x6c06986210706 0x164015825103be 0x87a069c02b04a2)))) (q (q (q (w 0xd64424421f8a0e 0x87449e89c484a3 0x14340fa42d78c3e 0x19641d8892b18ea) (w 0x7d6077863d0c26 0x25d41b283f31142 0xb5c10e861f0372 0x1aa16bc02b03be)) (q (w 0x26b4270406b8232 0x1854276862e85f3 0xe741de8b1285f7 0xc361ce83bc85ff) (w 0xca63098c691625 0xcbe30983670c61 0xd0e20381c90045 0x1a02194c32f0651))) (q (q (w 0x173c4fe432f8e12 0x2c4c1eb883e86df 0x184c07988210e2e 0xc44570882086e7) (w 0x2284178836f0e2e 0xdbe4e2861306aa 0x1bfc38489cf0d8d 0xd5445082f10622)) (q (w 0xbc41c383108703 0x1c5c1e98b128707 0x12e41c18908870f 0x10941c08bf5118a) (w 0x2df445d836f117e 0x2004439861306e6 0xb5e04182d70652 0x10dc4498a491199))))) (q (q (q (q (w 0xdbe1b389c48653 0x2e8a0c8c2d70322 0x184c62e437388f6 0xb5c0c888011116) (w 0x7c440e41919296 0x13c426785fa85af 0xfd420843818c5e 0x7dc08a82c8872b)) (q (w 0xe8644a88891122 0xbfa1dfc11503e9 0xf3e30983c58cde 0xfce0c8894b077d) (w 0x2422206c377030d 0xfce1e783f31296 0x109e1e788d90321 0x2c4a226c1f1144d))) (q (q (w 0x109c22642b98572 0xf3c1f9888b0322 0x22841a481a6884f 0x222c0c88427022a) (w 0x23020c8c3cf07e6 0x22b20d3c19106de 0x69c40683bf163e 0x69e0c888c10cde)) (q (w 0x19bc0d3816b112d 0x64630981911182 0xef20d3cae1062d 0xefc438436f8b52) (w 0x22fc52e88bc879f 0x15f42b58577118a 0x18bc49e84ed1176 0x187c400894b0c62)))) (q (q (q (w 0x24721f9c3c50322 0x231456087250b52 0x6e443985710392 0x64407783bf1142) (w 0x15c443944278c7a 0x222c56389c7118a 0xc5a213c191084e 0x1c1c4398139044a)) (q (w 0x22843ab81b90d7a 0x20bc44583bf144a 0x29f441085cf01d6 0x109c45e840d030e) (w 0xefc450440d8322 0x6e64e381b91116 0x138453e8225032d 0xdac07783871582))) (q (q (w 0x2b1c2d184fb1116 0x157c46284f5117a 0x22fc0dc88730aca 0x252c318863d081a) (w 0x6441e283f3025a 0x1fec27688788323 0x6463098190832f 0xbfa0dcc0b304c1)) (q (w 0x240c30c800b12a2 0x22ca112c1910016 0x186417f43bf989e 0xf16149855685ff) (w 0x1704392836f0be9 0x254417f436f91ea 0x14d21f9c1911206 0x1552206c41703ce)))))) (q (q (q (q (q (w 0xbfc405442780b6 0x11465df8a24889b 0x21e222ccad317a9 0x15ec41844839602) (w 0xb5412044a39036 0x12d62e78bd6894b 0x261a25ec5cf0aa5 0x168c1c6880f05a2)) (q (w 0x1306435857b1202 0x130443e836304a1 0xfcc112844d05fe 0xbfc260887c844b) (w 0x21f42bd890084a3 0x105c0f187e685ff 0x896332822487e7 0x1c3437187890bb1))) (q (q (w 0x18841df444d8392 0xe6444e839f1066 0x25dc3fa43bf8322 0x129414f85f48983) (w 0x26440785a309ab 0x20c40f6882905aa 0x7b61cf838d1036 0xe7c4b086210981)) (q (w 0x8941df800b0ad2 0x203c16a89888983 0xe343fd88111012 0x147e4c4887a8a2f) (w 0x17d44bd85a31151 0x90c14f82030382 0x2644224521894a 0x28943ab87070a42)))) (q (q (q (w 0xd64079800b0ab6 0x156c2b482d10a3e 0xd6442742d18016 0xe3440782d11106) (w 0x7b400585610ad2 0x15842b484c10a2e 0x8941df800b0ab6 0x203c16a84d483db)) (q (w 0x25fc44d89410132 0x7b444887fd10de 0x15842b48399071a 0x8941df800b0ab6) (w 0x20c4228889a83db 0x2c2b081ed0ce2 0x8941cf8399077e 0x42c09d885083db))) (q (q (w 0x22cc0fb82f10666 0x27b4188413b869a 0x7dc1788071045a 0xfc445982a91642) (w 0x15ac09d830d07da 0x22740af80f3084a 0x244c15189d08277 0x15742b183f111f2)) (q (w 0x221449e801b05aa 0x203c419815f0276 0x8941c6839f0732 0x644409890b03da) (w 0x159c005413b92a2 0x4ee11281ed0276 0x203c1ce83bd0969 0x15a410e825082bf))))) (q (q (q (q (w 0x1af427341ed8016 0x18944e687c50e4e 0x2252112c113021e 0xdbc45542d186de) (w 0x263c29189cc861b 0x80c017434d8016 0xd66454802f8696 0x156c28e82d1132d)) (q (w 0x1aec3aa807885a3 0x1c143848925115e 0x1e617889230dfe 0xb4403c830d1391) (w 0x94416a802f00de 0xbe005851d0ab6 0x454037807905ad 0xe641cf8a3b063e))) (q (q (w 0x24442e4888285a3 0x94612888710ac2 0x2624627815f1231 0xb4412882d506b2) (w 0x7b4005880f005e 0xe7c51d838d073a 0xbe09d83bf0732 0x4ee47b856111e1)) (q (w 0xd0a017c665005d 0x1bc03c415f8aee 0x270a03cc0ef063e 0x22fc0f6c5a30a32) (w 0x15ec2b488bd118a 0x1902128c21d0aea 0x107424884970cfa 0x146419a853103c6)))) (q (q (q (w 0x231445e88bf0b46 0x10dc2bc85730ace 0x87a168c25110e6 0x9dc49f407580ea) (w 0x22844b087b7007a 0x13843ab8707088e 0x150c03a882101e6 0x22f427a85a309f6)) (q (w 0x26425588bf0ab6 0x944439888b1002 0x231c00582d11176 0x1d62eb802f0322) (w 0x18f42ad885d117d 0xbc0c888c70016 0x1d403c8908843f 0x231c00582511116))) (q (q (w 0x12f203ac02f0322 0x1e630c82610e22 0x2cac16ac413142d 0xb5e183861109ae) (w 0x1ddc0668c2700f2 0x26c30c851907e6 0x15b42b088bd117e 0x22ec31e8075118a)) (q (w 0x2c128887305a2 0x1d60c8802f118e 0x17cc2fa84530789 0x1464298882f0b8a) (w 0x15fc2b488bb117e 0x117c10042518b46 0x22ec2fa85fb168a 0x20bc1c88567059a)))))))) (q (q (q (q (q (w 0xad42998519117e 0x168c128887303c2 0x231c005821f117a 0x87e03a8191005e) (w 0x21cc40086c30559 0x121c07589cc84a3 0x22fc028840304a2 0x158443988bd1176)) (q (w 0x23142bd856d0af2 0x231c0058075043e 0x2d9203ac191005e 0x644463800b0ada) (w 0x2d9210fc02f00ea 0x1dda03ac0750bae 0x26c613807905ae 0xfcc066863d0c32))) (q (q (w 0x21cc45d88bf0a32 0x23142bd85790ac2 0x2c10f88bd00ea 0xbe0c8802f118e) (w 0x1d62d482710be9 0x10b20c8c35509e1 0x24745ff421f8b86 0x2b041c382a684a3)) (q (w 0x1d54512882a85a3 0xc5c2e487050e2e 0xb5e40580ef1222 0x1c5c186c5c91221) (w 0x1e0c3838317054e 0xb5c2af85150a52 0xb5e0e485970b52 0x72416b863d05a1)))) (q (q (q (w 0xb4458c884685a3 0x185c336863106aa 0x1c5c1d3830c85a3 0xc362af843c85af) (w 0x17ca168c2c705a1 0xdac4e243358b96 0x1c5a1acc12d0687 0x209c422836f924e)) (q (w 0x13b445386130c42 0x13b45d64387975a 0xf6c1c38342871b 0x20ea168c2d1005e) (w 0xe6633683879632 0x27145d6897306d5 0xbc1ed82d10732 0x20cc07981a685a3))) (q (q (w 0x227447c81c905ae 0x1da0d3c66305a2 0x14bc37f4399834a 0x7544d883130816) (w 0x27bc1ba41d585e2 0x75407a84570566 0x7dc226806b172e 0x157c0d388b305e2)) (q (w 0x227447c89030392 0xb1c168890b11ba 0x9bc2fd41a7805e 0xace4b5853308ba) (w 0x28b457a851917e2 0x270a168c51917e2 0x9421cec5a30c06 0x14e422e85fb04e2))))) (q (q (w 0x168c31e8ac10382 0xd54336862f09e2 0x14c2128c39d17ea 0x9440d342b38566) (w 0x17cc2e5871684a3 0xa9c4038b730986 0x168c1aa825101de 0x19b41ce8bf513fe)) (w 0xecc0024251834e 0x1b9c6418bb3172e 0xbe43ab81c3038e 0x160fb82f109c2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614360279955127024219283512006877204),(4,1135044006637289576),(5,991336),(8,138553096519884),(10,119860593524871),(11,119860593524883),(12,9445602261633785389213),(13,136350784110696),(14,17614380569795091252955042655789940760),(17,3837377668280903565332),(18,19949305399697012900945941),(21,92915846938676),(22,72544367756477362286616730),(23,2072640),(25,1071983720276615343),(26,614073876825574464719038480456),(30,828762948294221974),(32,5030334719355303511258571083005958),(34,871543943722318825598394351620),(37,68915413009811295680380948),(38,464163925975786027924992046276366051721222),(40,1040457421158785193),(42,75263048690883548272599190),(44,35737819324441),(48,16979828783),(53,56628540227591),(55,1491011),(58,1153060609002946733),(60,1040455771220181161),(63,1121531560635736217),(64,14905446628856175190060),(65,548888),(68,6789194545579271790725),(69,192333344206808938234577733032358982383060858642268280),(74,626472621728656074814856020088),(77,1040457421494231175),(78,3726589097654769319953),(81,626459624743009982783893414024),(84,1153060608331341983),(86,633901773822821831875207864440),(87,102266461036689),(88,16071280922657128175716373694744864779301527151860314211278898),(94,7010591510957722378375),(98,76473450452694305189732505),(99,4665469252651981267735742023606408),(101,132503634845865),(102,1139536614974136489),(103,13134550211474074664996),(104,41210712996748575110077668755701284997),(105,92915846938689),(106,136902688039065),(109,32040223987476767435145223),(110,8120721461),(116,17614319630945720442027993338986151940),(123,9445872464416616980630),(125,9150301217023463555192),(129,50581092057108),(131,69217792390001096586739844),(134,137455665160351),(136,72544367756477362286616726),(141,127005338443935),(142,1585329197415604241),(147,1135007722082852996),(148,842261101920100502),(149,306275013378646036),(151,138550545940501),(152,89464347821974261050966023),(157,8855473108647326589028),(158,871613161145075816903024762905),(162,1837655572057980994),(164,12618906069084391374855),(165,981897982156128310),(166,31435871780650792790573081),(167,77380587593330982384902301),(172,137454926880927),(174,1139537710660444317),(175,454903698095939604),(176,435612606965043340591911210396630716137478),(180,824256599485046934),(181,1153058410314866869),(182,238048629882912),(184,9445818463005617758384),(185,1116985623434821697),(186,7010591510957722427527),(187,5192915903516763005905969523269654),(188,76473044417150852772601958),(189,1032472218566125928323219603462),(190,633901773859152305743882428469),(194,16616810444230643517378108655224897542),(195,136905171460325),(200,1121515617650155703),(202,7424248373700523266678784516349993),(203,9187455922190305001496),(211,626470506071560238418245517353),(214,162185079259202),(220,837764099362381959),(221,9445872502353862172873),(222,103370574050975667736207496),(223,9445859000901499936902),(230,1153060609472258168),(232,15091134545641507037205),(233,10773348923201055662084),(234,2150190464162982016489273157648402),(235,49187358577548517910310562427864137732),(239,141298586435688),(244,272378244514577812723161440294),(245,170977615298596),(246,9335137995816191819944),(248,15944596504596),(249,2150190453584401461496005454520324),(250,77380587629264111556304918),(252,207261633257479),(253,108203030288100962167349295),(255,10847144917140509089798),(256,8892168405978568753288),(258,9335083926778918805640),(260,8449478081654274990216),(262,508962288129548317),(263,1031448572904898709),(267,69520023849408354581545094),(271,9076883578784056991945),(272,139104395649205),(273,77380587593304591555567752),(274,2454419173021956398432334995709972),(275,3911160139876737130521),(280,105015642824869),(281,267426484283635819374929559620),(282,508935897098723345),(283,76473634974204077477798045),(284,1139547057314267164),(285,1139547057314267229),(290,77380587629326787679141942),(292,8449491592453157101716),(293,16711688373),(294,12101532526851450544135),(295,1153058407294771353),(296,42041886283431687679903660181423562793),(297,123625283092449297627758596),(300,8458027278236877186183341763887110),(302,6789226072426266484889),(303,13135613061535890161741),(304,12483674284),(305,139104932405401),(307,1153058410314924184),(309,9150409306713055330424),(310,1080962876816883733),(314,636377351706831180215142916232),(316,131401304367238),(317,1085493419445690537),(318,9445872503448808947736),(320,138554573168781),(323,1153054008711307421),(324,66496823753066854348914835),(325,93702598165046503502143494),(326,77380587633872727161692317),(327,148438297731078),(328,1153022671958827161),(336,8744680039376146169992),(339,98966516727829),(341,9445872511701119918237),(342,76473007604735746594119833),(343,1134994527540666500),(345,5192893616968836165804704277102760),(346,1139543212245418148),(347,139103724363933),(348,1153060609338024095),(354,13208337187768711503919),(355,16980517095),(356,463926291855622166),(357,139104932323485),(359,1139547605123170328),(360,5192913425520880283349017613992104),(361,9297848146915528572982),(362,1139536614974398665),(363,1153060609002496157),(365,10330505466592283009046),(366,797203658860642336),(371,1387164214124494889),(372,1842008533156159492),(374,4868350291209779315007319813783688),(379,137454457053343),(381,1153058409308299417),(383,8855473075661977755750),(384,5192923331154785329603744694665288),(388,34154847944022551831978004),(390,13134568225872583925796),(397,93997893635177293057015828),(398,9335169493520624844821),(400,1878068121399910453),(401,9445859000902237913247),(402,108202919607636518030991401),(404,564555063413402752342502572073),(407,1860040526133649446),(408,1031424932129874068),(409,315282213841453078),(410,9445818463005819134127),(411,9482666886567984177302),(414,1139548160181657757),(415,163283651395616),(417,76473745433965198751105176),(422,544991083940454420),(428,76473745433965198751105049),(439,1139545961829490845),(440,6937425968304303876740808297332756),(441,9445859002551438721243),(442,1387164214124494893),(443,139104261824669),(444,981897982156013608),(445,1441214007528112145),(447,102762605831886954201014292),(448,633900564823269292943957229713),(449,2150192940648040086963142804283412),(450,140754199961781),(451,1153060605110157364),(452,55616823422433217687486599),(453,9445602261633114284177),(454,136905372541081),(455,12148129949),(458,477421697306345478),(459,1139547061341298808),(460,653654103805659210036570800132),(461,8523224525001905586323),(462,9335165022911514181800),(464,569512871077681204204363128857),(469,1135012671294636187),(471,138550546129052),(476,614073876825520416028435357816),(477,106115691282591),(478,12953575596),(480,8523224525002711048342),(481,170428463505427),(483,9445602261634255282336),(485,59848580340443732211957862),(486,1153060059783561318),(487,633901773859503622245723734041),(488,8523251547150365376681),(492,77380587615828638147461278),(494,113945169505690240801775636),(497,8449626709239144939652),(500,112163609419913),(501,633901773564346710423851794484),(503,140753663025311),(505,1040457421494231173),(508,139104395632799),(509,108311694327940),(510,109411205955716),(511,1153058407294894233),(512,124804368744580),(518,1031448572972146821),(520,3911038544336803479558),(525,125358017413317),(526,112163609419908),(527,125357748953220),(528,125358017388676),(531,9076838540037124710535),(533,1468229558448218118),(535,1842008533156143110),(537,113263121064070),(538,8486475161939978813574),(540,125356473090076),(543,1135000025098764425),(545,111225344855152482161532969),(549,9298280502372676206616),(550,11474338740137988890665),(551,8458012414493703604840307800293382),(552,8120606749),(554,32040334591379466069622788),(555,3456759802610970310560007358970267057571020804),(556,1080989266169765993),(560,17594132406294),(562,74960079298654151422148641),(567,1139548160181837983),(568,224307486228546),(570,1396207697397170198),(572,6567788573550717616156),(574,1878058226131181645),(575,1116978479696379925),(576,224307217989731),(577,8855337967673156640840),(582,139103724544159),(583,3837377684776195489828),(593,8855193845888011018268),(594,7121280983148990349448),(599,8781582534722819711121),(601,1153060605109927960),(605,623994323798522638502382862469),(611,8120746006),(614,1116993325049782392),(617,614073876825574466370520776824),(620,14631461010),(623,1010270297401716449599853969456),(626,75263602133731558665928852),(627,10330487447245501399045),(635,86871888822293),(636,16913465448),(641,138548733993092),(647,139104932503721),(653,3911052053483666710534),(659,229251865813012),(661,1135016517638963332),(663,1022570512784315483783228964868),(667,1135044007711547416),(671,619044377436069524903029891222),(673,1062975419631083653),(677,1116993323170717816),(678,43984022143005),(679,131404995559591),(683,130857387475110),(706,175928102101040),(709,170978420703280),(710,135805055565988),(711,1112515015532159109),(712,98966650945557),(714,13221437460),(719,1585453991985782816),(720,490947340065587244),(729,1135039063399170220),(730,76171219006822037211971756),(733,1391629878721429524),(734,201218144985134),(735,201218077802542),(746,1080995317645164718),(748,886454532439467932373360123940),(749,1085473625417883808),(753,139101040009373),(755,3911128614679211057158),(758,1153060608935387248),(771,3557179421),(774,188021186420755),(784,3691421725),(787,1135008273449500822),(788,3911052053483666726916),(808,135255903658143),(811,1531349228101337141),(813,17181819070),(827,1751936540138848260),(828,8080529675635695730830),(829,1769950938648330244),(831,13134550210374361489413),(833,1823994134176776196),(834,1842008532686258180),(837,16845750444),(839,414348759582031892),(842,3350793),(845,3350799),(847,3481873),(848,3547409),(855,19949268380100378662846468),(861,3514649),(862,3547417),(873,3350821),(880,3547433),(881,3481897),(883,3547447),(884,1837655572058251330),(886,1135006623576825877),(887,216061149020226),(888,1819512527466643500),(889,1842030525603495980),(893,222658218786882),(899,3547445),(900,3383607),(907,16979968157),(910,9335169515514481582200),(913,3547457),(914,139104396042430),(915,247610980104290664207699984388),(917,3911038545436516827154),(920,3318087),(925,3481929),(926,9187383865151929393300),(929,1108009767241474226),(932,27381424186),(938,3514709),(945,140754199945385),(949,34156213156234434437316640),(950,3514721),(951,3252585),(953,8892371076208741654664),(956,138548264091780),(958,3416421),(959,3481957),(964,3481959),(970,9298240002969432588484),(973,14610321265866765189166),(974,819735405523927094),(981,3481969),(985,810728206269186100),(986,12953436317),(990,66524815949856),(991,9445602261634590695569),(996,15385052987364913618985),(997,1117012568181407864),(998,8523251547150365376678),(1000,1040455772025577638),(1001,1040455772025577641),(1011,127008962543780),(1013,8486529173794392449040),(1014,9076820505846399418518),(1025,16712081639),(1041,1121523314298650777),(1047,16980025518),(1051,8523224525002509770911),(1066,137455665160382),(1069,3911128614676862124036),(1071,9076838540037124972679),(1072,1153056756215414943),(1074,9298285049411402203326),(1075,16712081592),(1077,1035953266741813289),(1078,9150490359409638965264),(1095,743160462661034004),(1105,8523224525001905701000),(1106,8449437547607555735699),(1111,27716837426),(1127,132506654916774),(1130,1387137825308483604),(1133,1035937877538168884),(1135,1116972980930379896),(1137,1153054011597578416),(1140,77380329338918898320531601),(1151,132506655170758),(1158,1153027619828261021),(1164,8855473083358559150134),(1165,2892057),(1166,12819292332),(1167,1441187617638187025),(1170,3383639),(1171,1139545961829621919),(1172,18740379517029239962648584),(1174,315282212633387028),(1177,1261038134381191188),(1178,136905707946048),(1179,9445872513898734149806),(1181,1126035162746249388),(1187,187471095005216),(1188,833265447134494760),(1189,17249017920),(1190,9335083949869938016388),(1191,129757741613093),(1192,17247961152),(1194,74960189979122442171498644),(1195,828762947891486870),(1196,828762948696793238),(1197,3416405),(1198,50582904143904),(1201,2892097),(1202,34155880939179279103819796),(1205,8707894651362471149736),(1207,19647332212727234408218646),(1209,8006697660043565269044),(1210,17181909176),(1213,1387138925356941332),(1214,175934678769712),(1217,3911052053485881507884),(1221,9445602261634255151257),(1222,824258248953766021),(1223,544965795038658580),(1226,32039338422153590855483396),(1227,8855464075059792781364),(1232,972890232944377992),(1233,1108012517093875847),(1234,3416373),(1239,306273915075067924),(1240,306275014788022292),(1244,8855464059666629992472),(1245,1071983718196240553),(1246,7010591510958125162646),(1247,8781690619463803961513),(1249,1062975421308895400),(1250,16980582584),(1252,8855464076159304409142),(1254,8120729620),(1255,3383655),(1258,1080989268317249641),(1260,8892159400978538594440),(1261,9445872508950126370985),(1262,77380144857937673180225672),(1263,8892199939422498898056),(1264,65289410566464070132859025),(1265,53198639728292136364343429),(1266,7010478904473088565390),(1267,1121498015665127448),(1268,1121531561642467481),(1269,2793769),(1272,34155880939179279707873318),(1274,136905372786914),(1275,279808000481163904260715790380),(1276,3449161),(1279,76473745654667421699965096),(1281,76171182140342292813521032),(1283,136903694672041),(1284,1135039062794510441),(1285,169328482099236),(1286,32040223910915573769846788),(1292,1139536614974398628),(1293,1396149973036736550),(1296,89464680070542517336350758),(1297,8449433044008532385925),(1298,22817447965),(1300,107598124629397786098835497),(1301,12987016785231851560985),(1302,140754200355032),(1304,9224480046622621188243),(1305,3514697),(1306,34154847944035746575597576),(1308,186923755470921),(1310,193528072994848),(1311,1121531560635859097),(1312,1787965337157812228),(1316,1026930678283411508),(1318,1080990362527146085),(1319,12101573059248231096328),(1320,1387138925356941337),(1321,139104396026076),(1322,65289410679057909577621637),(1325,9224480046622017282195),(1327,1783483730447679532),(1328,217710416461890),(1331,34156139369258139599110176),(1332,12101573074642065236038),(1333,17249017968),(1334,2398292919958219440136),(1335,11806208971389683425303),(1336,15827774833589406449732),(1337,1080949679992283157),(1338,1387137825643986969),(1339,100617461948569),(1340,1139536614974136484),(1341,1531349782555295764),(1344,22817644612),(1346,2398292919958219440148),(1348,228702781046816),(1349,22817251348),(1350,186933889433620),(1351,257506036793998641153001570312),(1352,224307486367810),(1354,1153060609338491070),(1355,1396220891536605206),(1357,9335174030111373131952),(1359,267426484283635801780595769380),(1361,139104933036270),(1363,138549270913177),(1364,1135032463845695593),(1365,279796513545776008663348224020),(1366,3837377681476855341064),(1368,9445818463005818855569),(1370,186923755315220),(1373,3837386691973973590038),(1374,136904701575352),(1376,77380587633867216986079252),(1377,463921344053166100),(1378,193521630421024),(1380,1040457421293019305),(1382,1153056760510832830),(1383,111225344864159681416273961),(1384,1022418282630906004),(1386,8449437547608159715461),(1387,9076874545743393079471),(1390,8523251547150365401238),(1391,828761849185280148),(1393,137455463809135),(1394,6789226074074929946774),(1396,13208332683067894718505),(1400,1135039057156775977),(1401,85772108734599),(1405,77380144826437215941165225),(1406,544971293200875552),(1407,1153056760711856300),(1408,1080973869852729385),(1411,841831266974849477654486622214),(1413,12101573076290862874632),(1415,34156139369258139397783584),(1416,27984953364),(1417,140754468913342),(1420,140754468397215),(1421,1441214007527940128),(1422,1657386792460812336),(1425,1117018059497611305),(1432,62871559003799854209179781),(1435,197365894365220),(1438,990890881585020980),(1442,139104261415079),(1443,1072180899449401205105204060198),(1446,139104395649183),(1447,1261030437799796741),(1448,1842008535035191302),(1450,3088665),(1453,138550613057590),(1455,32039338422138197692694532),(1458,17247895616),(1462,138542089404440),(1463,16912998583),(1466,108312969494662),(1467,1080964526151753840),(1468,139104396025925),(1469,6789226070776663449735),(1471,89464348029139843910148101),(1472,207264116506656),(1473,257506036793989633953746812936),(1474,1080990362527146057),(1478,135255903985854),(1480,1950076232515371016),(1482,9150670547930928717944),(1483,170427993604115),(1484,14647012062338903851012),(1487,74357461319984127709347974),(1488,72543519098169630454317192),(1491,1139510773430329398),(1493,9445859000902237937823),(1494,16712081624),(1497,11437445232199360462895),(1498,11437445226701466550279),(1501,1085497268072218800),(1503,2793593),(1507,136905171460322),(1510,30830265051111516765470724),(1511,17181818943),(1512,9445872513900143747292),(1513,15680241429891131244592),(1516,65288783476248604302254213),(1521,1085493419445756077),(1522,8855193826645483528232),(1523,140754200355000),(1524,43984827621405),(1528,129757876101316),(1529,3691814546196360548097185681571974),(1530,1139547611433148600),(1532,609136019573626447386241253544),(1535,16980582590),(1538,1126035162276544687),(1543,188021186420761),(1546,131957436235919),(1549,169328750534681),(1551,6789226074625289691271),(1552,37385341706262),(1553,252559716987521837668862312452),(1555,127008761307337),(1556,8486529194685113376822),(1557,1261043631469543444),(1558,1135008822264774680),(1562,29140413816852),(1567,1121523314298642585),(1568,139104932520117),(1571,169328347856925),(1572,3911052053485545758726),(1573,178283313818643190094904737796),(1576,7047484994707095077028),(1577,6247229765881803170348101124898822),(1578,140753663287486),(1579,16980582638),(1580,13577312605488242303024),(1582,1153058410314768537),(1583,3911052053483196825604),(1584,122105418783589787157012521),(1585,55616823417926319323906193),(1589,11363649242107862130708),(1598,32040297697891868742270982),(1599,7969822190145161552008),(1601,11437445230550093045801),(1608,1441187619047604249),(1611,163281033904164),(1612,31435797800010367656861704),(1614,1540261310808268807),(1616,65893799828924820876370055),(1617,65893467769506650234495111),(1619,7010586999661312336025),(1620,188023401013255),(1627,55616823417928518548480145),(1631,9076653869361651949734),(1639,4219196807856904024472061639458951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188441382ab1089 0x9441b584ed114e 0x18bc5fa802f07b6 0x9460d3866d073a) (w 0x9444b9838706d5 0x19b41ce8bf50c5e 0x9460d3802f07b6 0xcd43e542f9839a)) (q (w 0x2f442838505172a 0xe9c38b896b0c12 0x188441943358b46 0x69c17c88b3066a) (w 0x198c128889d11da 0x94658c8838834f 0x65c5d642f98cda 0xbc17c887100b2))) (q (q (w 0x69e0d3888510de 0x185c31881910c5d 0x69c17cc4370323 0xa3442343358cda) (w 0x18f430986211052 0x57e336815f1152 0xc3c58382f11159 0x1cdc3838755049a)) (q (w 0x14b43e487830f02 0x1bc2bb81c9080e 0x1c5c4938846851b 0x17f418743879052) (w 0x2a44383848f073f 0x93458386850eae 0xa343e485870e6e 0x1bc2bb81c9080e)))) (q (q (q (w 0xe1a146c0e701ea 0x57c079828d0c26 0x165c211823282bf 0x2a6c2fa88cf0962) (w 0xdf413082950536 0x1704392851300ea 0xb22119c66d13ea 0x7427f804b004a)) (q (w 0x22541d0832903ee 0x222444b806f086e 0x15dc11988930aee 0xcd40af88931492) (w 0xbe200ec1a7086e 0xaac42440258cda 0x12e45586211056 0xbd4178824d0d5d))) (q (q (w 0x1cec29c83110806 0x1d4c0e081c70e0e 0x13845608ac30eae 0xe4c1ec415f8ad6) (w 0x151a119c81f0556 0x14e428981c1166e 0x273c0ca428d8a62 0x13743ab874d0dce)) (q (w 0x2d443d1828d0806 0x8cc17881f700d6 0x168c2eb802f07b6 0x3cc037866d09f6) (w 0x12c2b5842502be 0x644278806f025a 0x19b431784fb0b46 0x642025c4370c8e))))) (q (q (q (q (w 0xb44025415f8cda 0x19b41ce85a313fe 0x100c538878a8097 0x17ec29c83250962) (w 0x1d413882770b6e 0xdf441d82ab0752 0x15ac01288891626 0xb44025889511b6)) (q (w 0x742d189ff073a 0x69c21b802f07b6 0x18541b7401d8cda 0x21c441c86211036) (w 0x15740be4025804a 0x12c012887c8097 0x622012c86f0cda 0x141438b8379016e))) (q (q (w 0x20e440d817f0a0e 0xdac0a881470c42 0x57c5fa862f10e2 0x9443d89ff073a) (w 0xf6c336801d10de 0x760d38437005e 0x28cc3aa824d160d 0x28a2012c4070aee)) (q (w 0x1c142038781073e 0x72448588dd004a 0x12e00e81cc804b 0x6a4056818102ad) (w 0x204c42888330216 0x89c0fb86210666 0x12c459836d05e2 0xf6c0f68903084a)))) (q (q (q (w 0x23e401788dd1216 0x13bc44e8885004a 0x198c0d38437003a 0x961bb8aa2803b) (w 0x5ea025ca251061 0x9441e74075821e 0xbc427d8102815b 0x7dc5cb81d48207)) (q (w 0x2e0a0afc1c9089a 0x138a0bec06d033e 0x5fe2078b7f13d6 0x52636f875b0291) (w 0x16b424b894f1581 0x17b41b541818376 0x184c4e2862f09da 0x62601783db11d6))) (q (q (w 0xf9c1fa8b110e35 0x2d3c0224185830a 0x44c08786bd0ece 0x1384347875712b6) (w 0x212c49b84fb008b 0xdac1e983d51082 0xf6c31e89c517fe 0x64601781a3025a)) (q (w 0x18bc27684b30685 0xbc1ed81958c26 0x6ee38b8826834f 0x2c641eb88a70c42) (w 0x6440d3884517fe 0x6120c4c01d0312 0x6165428113021e 0x96427080db09c5)))))) (q (q (q (q (q (w 0x19840c440db92b6 0xa8c0ca81ba8313 0xf6c3098aa317fe 0x62407980ef005e) (w 0x2b40cb41898cc2 0x62433086130c5e 0x19fc0748228815b 0x4da074cca903f6)) (q (w 0xd640ca418980ca 0xbc1ed883b1632 0x2b633080ad1122 0x6462db897d1529) (w 0x188443083a71061 0x184c5ff88b107ae 0xf7a0cac5ed109e 0x65e56787af0e46))) (q (q (w 0x65a0d3c1a30611 0x2a8c5ff85b70762 0x15f425c82bf0c26 0x1c5a0cac02f032a) (w 0x206c5518bff0546 0x220c25c861317d2 0x31220cac02f032a 0x65e26d84fd049a)) (q (w 0x10443958067149d 0x256c4fc819709ba 0x39c2be87a70f52 0x656330819480cf) (w 0x1c8c3d58191159d 0x198415f87570ea6 0x6741f241918c26 0x2ffc07b83b1103a)))) (q (q (q (w 0x5443d787231076 0x16dc5f38acf028e 0xafc516818709e2 0x273c19241518cc2) (w 0xf5456788890f4a 0x2a8c5ff883b0b6e 0x15f421b889511b6 0x20720cbc4b90c26)) (q (w 0x224c51c84ff004a 0x15f421b819102a2 0x226c0cb84b90c26 0x740ca886f005e) (w 0x173c0194025815a 0x5460d18044815b 0x22142b282b71205 0x646012801d1226))) (q (q (w 0x656512819d128d 0x21420cbc0ad0e2d 0xafc0ca88330322 0x2274442801d1226) (w 0x1020c8c025005e 0x2e0c0328a9105d2 0x242c0d1815102fe 0x22740e482bf11ba)) (q (w 0xadc4194041910a 0x7448982bf032a 0x94017889d110a 0x5620a8c02510a2) (w 0x6a4088c1230222 0x20cc1ea80411026 0x22cc48982bf032a 0x240c46e890b02be))))) (q (q (q (q (w 0x106428889d110a 0x221448982bf0309 0x6440a88041113a 0x94017801d0c7a) (w 0x4461ea811082bf 0x22cc17880db1511 0x57c40981a90222 0x65441988dd1216)) (q (w 0x22744428913057e 0x18f40c881510082 0x36e017801d004a 0x444459850d0009) (w 0x36c0c981a31026 0x227444288dd1216 0x6440a880411206 0x94017801d0c7a))) (q (q (w 0x2142002c02510a2 0x20cc31e8041867a 0x36e012889d01e6 0x18f4088c1a90221) (w 0x115c0e1830e82bf 0x1c6438d8709134a 0x325a0bfc1f705e2 0x1dc52f822d0386)) (q (w 0xf7c0d283b3076a 0x19dc348817f07ce 0xbc40fb806b1482 0x22cc0af885080ef) (w 0x36c481856500ee 0x244c15f88dd1216 0x3d4442802f003a 0x20cc077881301ce)))) (q (q (q (w 0x9444e800501e6 0x69c2748a84800b 0x301203bc2bf0346 0x18f41d38717123a) (w 0x65441980db8c32 0x221400e8913057e 0x57e012802f113a 0x1d5438d858509c1)) (q (w 0xbc41888705134a 0xafc44e815f1166 0x744898885005e 0x444459415f804a) (w 0xe0c419881310a2 0x242c25c819500ee 0x15f401782bf11ba 0x57c481863d1226))) (q (q (w 0x1444e8885003a 0x5644284077804a 0x242c0338c590b6e 0xbc15f857d11ba) (w 0x55a033c63d1226 0x214408581a909de 0xdb417881f70666 0x240c21280671166)) (q (w 0x221400e83db02a2 0x37c0028437005e 0x3cc41980ef1026 0x16012889d00ee) (w 0x2f200ec2fd1445 0xd141e0406786a2 0x4461a88b7a817b 0x1520a8c351183d))))))) (q (q (q (q (q (q (w 0xfd4393405586d2 0x57e30d893a82af 0x2f320bfc0831895 0xd5c104419187ee) (w 0x6ee1a8825c832b 0xab20eac353066d 0x24425d41ed86ba 0x3161ae80c483f7)) (q (w 0x2832104c66305ad 0xfdc63e422787ea 0xd61a28034849b 0x27da128c3f708a9) (w 0x157c0f442598b12 0x1e003828a83d3 0xfaa051c0970145 0x7242ec425d8cc6))) (q (q (w 0xa360d58cce8517 0x6f214dc3f509bd 0x3e414441bd8286 0x9761d2825c8513) (w 0xa6a03ec07d0519 0x3104012428d963a 0xaae27d868e8537 0x11603788ad0089)) (q (w 0x24da156c0a9105d 0x7c29742ab8556 0x2e5c114822d158a 0x256c37386e10ece) (w 0x7dc27087570e9a 0xe8c19142b78aca 0xb26330863d0c26 0xb244588ba70089)))) (q (q (q (w 0x279c01781a3107a 0xa8c15540458616 0xbc0d18c571626 0x454330863d0c26) (w 0x2c4c3848a968557 0x4540178c2b0d66 0x11615580448593 0x198430982b90fed)) (q (w 0x1dfc5cb80e88557 0x1b8449289cf065e 0x1d5c3a687530dce 0xaaa074c51503ee) (w 0x20e2022c9c5008a 0x198430980450572 0x2712022c0250536 0x96012804506c2))) (q (q (w 0x1d9c64885dd0a21 0x13843ab895b0e46 0x173c1d8893709f6 0x68c1228c571626) (w 0x1ffc31e866101a6 0xbc1b48353115a 0x1164e286150a76 0x207c174809d08e1)) (q (w 0x1a3c38b81cf0fc6 0x16a427d8ac10702 0x2c4c430893705b2 0x1bc2ac88b11756) (w 0x34c330863d0c26 0x1ffc41e81a3115a 0x2761a9802f06d2 0x117428489db06e5))))) (q (q (q (q (w 0x7742d785390e2e 0x2c4c1eb893710c2 0x18bc04e88a90302 0x184c31e8661107a) (w 0xd4c44488a71156 0x11601289c5008a 0x1e3c52888970ddd 0xc7c03785830a46)) (q (w 0x8dc483409d8816 0x4ac04e80d3105a 0x108c29d821d03e2 0x1ad44d281a3125a) (w 0x27608a802f1856 0x60608a81f51125 0x225c164804f0499 0x16401781a3125a))) (q (q (w 0x1dc40c0809d158a 0xbc0d18c2b0d7a 0x45430a853b004a 0x7bc164409d808a) (w 0x24b428c84230aaa 0x11401781a3013a 0x9f204ec6610c2a 0x2743fe86210cc2)) (q (w 0x2760128369008a 0x184c164853d0055 0x24b402c8897112a 0x606330802f0346) (w 0x6043fe8621059d 0x1140128369013a 0x116012850f138a 0x10dc309866104cd)))) (q (q (q (w 0x96012804504c6 0x1c0c4e786e30515 0x732022c3130dfe 0xbc02c88b30cc6) (w 0xbbc026409d804a 0x43c089837f02d2 0x306c379404d8216 0x2a4415d82b1134a)) (q (w 0x4cc3478a850d6a 0x214446e81a3009a 0x242c02c88b30416 0x11e2026c025005e) (w 0x9ac5f48197060a 0xfcc04d85dd07fa 0x13447c81851592 0x16445981a30416))) (q (q (w 0x2144485843702e6 0x9aa026c025005e 0x6ac0c780c1013e 0x1fc45f48c151066) (w 0xb0c2ee815910da 0x240c2ac81850552 0x18f442883d5009a 0x5cc10e809d1226)) (q (w 0x16445981a3086e 0x204c012802f1216 0x9444e8077004a 0x18043058340809b) (w 0x2b438b8832813b 0x15bc25c88f917d2 0x3061ea87251226 0x240c2b18b4d1225)))))) (q (q (q (q (q (w 0xbc0b9889d0182 0x13447680771216 0x164017404d804a 0x22cc02688508183) (w 0x9444e88130182 0x90c16c8912809b 0x70447c808d0ab2 0xc5406688df1206)) (q (w 0xbbc30783050416 0x25644ab870700ce 0x28943ab83d50376 0x5cc44e83b91066) (w 0xd44012890b005e 0x306026812300ee 0x2274310815d1065 0x9403b80c11166))) (q (q (w 0x198c1f7871682bb 0x240c2ac89130303 0x242c03b817302ba 0x30445986211066) (w 0x576012889d005e 0x3340c2c39300f1 0x53c38e41bb8a32 0x237a0a7ca530cc6)) (q (w 0x180c2c780cd0372 0x63c60a865f0373 0xa2409480b10762 0x26431e81a90206) (w 0xbc4293870b0e36 0x53c489804d0376 0x20cc0ae88f900ee 0x227406088b30c42)))) (q (q (q (w 0x13aa026c025005e 0x134085832b0a7a 0x240c293870b0eb6 0x20cc0ae88f90376) (w 0x1dc48581730c42 0x22cc44e802f05e2 0x23b2026c0250182 0x53c489804d0ac6)) (q (w 0x57447c81bb1206 0x5cc44e86211066 0x22cc485802f00ee 0x9442880250182) (w 0x1de2a58094809b 0x1441028a1907d1 0x1d3204ac51903c2 0x132058c757168e))) (q (q (w 0x944898025072e 0x40e33182ac8183 0x314481855d11f1 0x45442888130206) (w 0x562081c2211166 0x42c31e8169168a 0x94459804d05fa 0x5fa0aec02510a2)) (q (w 0x7e1168229003e 0x15940ddc46f1205 0x1b8400f41cd8c7a 0x138415b8757034a) (w 0x240c00fc1f7057e 0x214411d81cd091a 0x57408a81170232 0x221402688dd1216))))) (q (q (q (q (w 0x576060802f004a 0x204c0e7c1a31509 0xbc15f804d14ee 0x214401288b30182) (w 0x7c6012888502ba 0x7a0e7c2bf039d 0x1b9c4928b971952 0x7dc27087570e9a)) (q (w 0x73411d848d1206 0x23744858851039e 0xbc0128885009a 0x7e0f8815d0182) (w 0x82c19c83d3105d 0xd1401a85591206 0x20ba01ac2fd0c36 0x23e42ac89030236))) (q (q (w 0x454428881303da 0x5cc01a88b311da 0x94026890b005e 0x2fc024828e82bb) (w 0x18c43682c306f6 0x1a7c39084690d36 0x108c201850b1522 0x4ac34786b90d76)) (q (w 0x13cc0d18c2b125a 0x12646e890b1026 0x7b447c85590375 0x874476863d0092) (w 0x242c0b980351166 0x30400f815d009a 0x7e0128851005e 0x1dc201ac19d0471)))) (q (q (q (w 0x8ec01a851102da 0xafc00f804d0972 0x9444280c1005e 0x29e41c88078806b) (w 0x240c024c1e10a32 0x5cc2b7856311f2 0x242c060801f006a 0x7e026802f004a)) (q (w 0x158c47c80951205 0x62a012c4370ade 0x14c233403582ce 0x5342fe8332809b) (w 0x1b840eb4053822a 0x256368877114ce 0x137420582511575 0x15940fb851501d2))) (q (q (w 0x184c15c84f6817f 0x1400f83a50cc2 0x1984309800518ba 0x1418e801e8183) (w 0x1334002412b8182 0x5761d28004829b 0x102c62f8119017d 0x39407880e909ba)) (q (w 0x21440dd82bf09fe 0x20cc1cb89131646 0x23e40a688b302ba 0x14017863d003e) (w 0x30444288dd1216 0x2b7c26940bf8256 0x761a382fd003a 0x252074c48d10a1)))))))) (q (q (q (q (q (q (q (w 0x317c3418ac5096e 0x67407280f1057e 0x17f455d409589fe 0x25408c806b0852) (w 0x3a448181f70aca 0x74459815d1066 0x2fc28e83971226 0x242c46e88850256)) (q (w 0xbc002830b0182 0x2f1a002c01f01be 0x14a00ec5190b9a 0x20aa04ac1f7084a) (w 0xa9a05fc89501e6 0x31a060c01f0596 0x25c0518b310842 0x1642051c4cf0356))) (q (q (w 0x14131801f0182 0x20441d28a728183 0x1428780c0818f 0x105c04283fa8183) (w 0x39612488a5040a 0x3cc419818110a1 0x536060812b803e 0x7c07980411065)) (q (w 0x30444e863d0182 0x105c0df84688083 0x3ec0a381210b1e 0x18f40d4809901ee) (w 0x20cc2f1885081ef 0x51e060801f01e6 0x63c29f81630371 0x22c09481470316)))) (q (q (q (w 0x240c2ac88f901ee 0x6c06f863d0082 0x1442881a91216 0x3bc40980f31066) (w 0x304489801f113a 0x30444e88ed029a 0x304095889c8117 0x6d4176890281ef)) (q (w 0x152c47c89550ab2 0xbc1ed80df00ee 0x3cc419890b0036 0x7c07788130132) (w 0x1de0608913000a 0x25541c480d101f5 0x21442ac81a911f2 0x37c03b80411206))) (q (q (w 0x20cc48580050036 0x2274077881301e6 0x3dc0608913003e 0x10606088ed0116) (w 0x7c03bc9490639 0x22e0608005043a 0x175c33183010639 0x7c00280410182)) (q (w 0x1564074890281a3 0x244c04580e511f2 0x37c476804101a2 0x242c002801b003e) (w 0x53c23f40418182 0x8ec0bb88f9018a 0x227431e86630206 0x1400d801f029a))))) (q (q (q (q (w 0x22e02080c11216 0x227407981851065 0x240c28c80cd003e 0x244c2b788f90ac6) (w 0x1400d80410116 0x92062c0c11216 0x22c48980c500ee 0x6c10e801f0082)) (q (w 0x16060890b000a 0x21ac43d855b10f9 0x15842b488828037 0x96056882e803f) (w 0x106427857b1071 0x1de5808be50905 0x1400582c70035 0x21fc2bd89068037))) (q (q (w 0x2b624282268117 0x13742708511004e 0x1372060c4ff033a 0x1eec27d895b16f2) (w 0x6c002862514a6 0x180c307833a8037 0x18640548860818b 0x6c005801f05fe)) (q (w 0x1042d7864b000a 0x1400d800b08b2 0x7c17f85191386 0x14005801b08b2) (w 0xe9406084a2803f 0x1eec3e1895b0eda 0x1474045802f0c4a 0x7c03b8459086e)))) (q (q (q (w 0x6e002800b0036 0x7e449855b1129 0x1063f582e50145 0x308c1428afd034a) (w 0xdd434180811436 0xbc405f80e701ea 0x22ac473834d03f2 0x8742b9855b11fa)) (q (w 0x1c1c37380dd0036 0x2c00f86250f8a 0x10203bc005005e 0x99413484850176) (w 0x2ac187807b02ae 0x1a64629869109ba 0x2d4452086771522 0x149c5d980e701ea))) (q (q (w 0x1640fc82f111ca 0x23cc45486570ace 0x8745a6807711e2 0x1c1c37380dd0036) (w 0x1eec4ad87c50d42 0x2c163801f0c4a 0x212200fc005005e 0xf2020c00b0ab6)) (q (w 0x104423407786a2 0x7e00282c7003e 0x10626e84fb14a5 0x1431287bb12b6) (w 0x100c020407b8806 0x1eec4ad85a30a62 0x1d2045c0050c4a 0x4e40998043088a)))))) (q (q (q (q (q (w 0x2c07781a3139a 0x1af43dd80dd0a3a 0x1401786250f8a 0x1d61b787f48087) (w 0x1d4091835112b1 0x22c301860f0086 0x7c002801b08a2 0x256c020801e8087)) (q (w 0x10600286250f76 0x180c3318a0b0465 0x100c15a85310382 0x18943e287070082) (w 0x7c2d183db08a2 0x10c020c005005e 0x114410488168087 0x2644ec4075800a))) (q (q (w 0x10402180748117 0x1db451e85fa8083 0x18943de87c30552 0x97427d881d033a) (w 0xbc0208b3d0cc6 0x7c2d1851d000a 0x64200fc01b0bae 0x4546078137193a)) (q (w 0x1af407180ed0346 0x18943dc89250f8a 0xe941fc88168083 0x156c0ab404389fe) (w 0x14440238041090a 0x454607813d026e 0x1af400580e30346 0x1db43dc89250f8a)))) (q (q (q (w 0x138426e80270f86 0x9e31287bb12b6 0x1d6404855b1015 0x6943f580930445) (w 0x17242fc84b10a22 0x9c03a882f059a 0x18943e1876d0086 0x88416386631852)) (q (w 0x6c002802f0016 0x1ec15a4043803e 0x6c021801f03c2 0x15b40b4884e803f) (w 0x84188815705de 0x4e40858113021e 0x1384244800b0266 0x82c05e899709c6))) (q (q (w 0x24cc09989c90216 0x68c00589d5086e 0x256c3e287070d7a 0x10e2021c6250f76) (w 0x3ac4cb80c70ada 0x6c017804301de 0x1400f800b1372 0x1d6526813a8087)) (q (w 0x14005801f0086 0xc4c17787cc8087 0x18943e28707123a 0x90413781c1132e) (w 0x82c4ea80991146 0x10c1a8801f00ea 0x1ee00d80050016 0x47c09283fd0795))))) (q (q (q (q (w 0x6c03d80bd131a 0x2c00f80750a76 0x1eea03dc043000a 0x265c051c6250a4e) (w 0x2c00f807b1392 0x15b4418407b800a 0xe9427084ff1052 0x7c31287bb12b6)) (q (w 0x1ee002800b00f6 0x183c054c30300f1 0x2ae105891d0f9a 0xd4411f824104de) (w 0x275404c80750416 0x18461140bb8016 0xdd402580811436 0x256c383821d0ada))) (q (q (w 0x7e434188af0f76 0x1f14373812d0106 0x1d429d86250f72 0xbc403d80f501ce) (w 0x6c02180bb1392 0x7c0058997005e 0x91c629404b800a 0x1204190874900c3)) (q (w 0x744383804b017b 0x18943e287bb03f2 0x20c03a853b043a 0xbc403d80e7025a) (w 0x6c02180bb1392 0x1400f800b132e 0x1ef408584648097 0x26fc211861f098e)))) (q (q (q (w 0x81c12082a90532 0xd74417825504b6 0x26403d80df0096 0xbc4ea80750086) (w 0x7c00d80050016 0xc7c0cb84788087 0x138427f80a90416 0x131c3dd810b12b6)) (q (w 0x1428c80cd0c4a 0x10c00d8ac90846 0xdc40d182248097 0x1f1435e88fd1016) (w 0x12241fa87b9124a 0x18943dd895b09c2 0x68c2734075939a 0x15844838811044e))) (q (q (w 0x2c0258b8500ea 0x1af4021851d003e 0x256c27084890f8a 0xbc4e686250f76) (w 0x36c153407b800a 0x2254077880a8153 0x1ec13685610152 0x1ee00f80050016)) (q (w 0x89c001800102f5 0x12240058b85120e 0x1eec4ad84e1139a 0x147409680830c4a) (w 0x6002801f0086 0x42b081791055 0x138427f801b0016 0x1431287bb12b6))))))) (q (q (q (q (q (q (w 0x226c2b088948003 0x2c02580010007 0x6002801f00f6 0x10c28c80cd0155) (w 0xb72025c01b06a2 0x64c06282430762 0xf44aa80cd03ba 0x2645bb83510c3e)) (q (w 0x2e14017804311d6 0x6c002800b003e 0x15840bc80be8107 0x6c00080df0106) (w 0x14005807b0096 0x52c26b879c8003 0x1864613809b0c22 0xbbc2bc88a70c7a))) (q (q (w 0x7c4bd83131162 0x70431287c50e0e 0x16b400d87e703c6 0x14644e684030a62) (w 0x12e02180050016 0x13fc02581851039 0x18943dd895b09c2 0x6c28c80cd0002)) (q (w 0x296a025c0050086 0x26c0a5879d09ae 0x18f430c8c2700f2 0x15e445383f305aa) (w 0x1464066801f1162 0x1400580430036 0x7e40e880bc80f7 0x874073807b05e2)))) (q (q (q (w 0x1bc021851d0036 0x18943dd87c50e0e 0x12c29d80050002 0xc1c51880168097) (w 0xb54613809b0f66 0x18f430c807907e6 0x7c44d85791122 0x10c00d8519019a)) (q (w 0x12e02580050016 0x14d43a485130641 0x137418784030382 0xbc4030895b1522) (w 0x74405180e70a3a 0x1eec3e287070146 0x1ee417888af03f2 0x12c00189190c4a))) (q (q (w 0x14005800100de 0x10c00f801b043a 0x142ca80508003 0xe00d80430002) (w 0x20bc1018c510671 0xd1417e81e10b1a 0x4021801b0b2a 0x7b4408404b800a)) (q (w 0x87448388eb07ba 0x4021801f0036 0x239c0f6807480c3 0x246431280610ac2) (w 0xc5c2804b00de 0x7c002800b005e 0x6c02180010a3a 0x4024801a8007))))) (q (q (q (q (w 0x94c54840498086 0x204401380e301da 0x202a013c9071202 0x2e1401385610082) (w 0x2344a640278016 0xd741028ad101ca 0x18943dc8925004e 0xcc403780491232)) (q (w 0x2c017800301be 0x40f0801f000a 0xc4a000c01b0086 0xe17a810f0b76) (w 0x1f4a002c29504c1 0xf9a00dc40107fa 0x64200fc31704ca 0x44c0c44027808e))) (q (q (w 0x9e01384ea805f 0x1061a8811f0735 0x277a021c20b194d 0x1552023c3630132) (w 0x35c0b7404988ea 0x252025c18f031a 0x140428840618ad6 0xf8415d808080eb)) (q (w 0x12dc03a407987ce 0x1e637d807880eb 0x12203dc1171731 0x10a024c42309d2) (w 0x1d403c404387aa 0x20e39886d880eb 0x134424a84910a61 0x1a0c03d8bb4812b)))) (q (q (q (w 0x26e1d9808114be 0x82c1a2861d197d 0x2ae1a880aa8153 0x8a422485250885) (w 0x273c3708a330f4a 0x7dc574878d0f16 0x8ba05dc2bf084a 0xafc58584430a4a)) (q (w 0x1eac39d86e30972 0xd4c0ea8974817b 0x3060778132817f 0x154c2a8805f0429) (w 0x71c20489ae80bf 0x3365aa8624818f 0x3460fe842900a5 0x35e12b825b05d5))) (q (q (w 0x6a06dc0311405 0x82c11f8111011a 0xffa00dc04106a2 0x2e0a06ec3670ce6) (w 0xf9a072c1a3057e 0x1de2074c2c3033e 0x18545cf40f78002 0x40e265846681f7)) (q (w 0x49628c858d0aa9 0xc3c18880f503a5 0x69448f412985e6 0x1e0d680068257) (w 0xe07081c90005 0x3860fb8515153d 0xcca09dcb1b14d5 0xeea09ec1f7084a)))))) (q (q (q (q (q (w 0x6cc17083f104ee 0x52e2138b9e828f 0xf420a6c5190fa1 0xd2c10584a50606) (w 0x5761d58182829f 0x11b20b4c5ef0c5d 0x16ac0b8416d811e 0x5c648d82da82df)) (q (w 0x17a0b9c001113d 0x14cc25485b304aa 0x1e5420b8b750866 0x3c28c814b00ba) (w 0x5e607f815482ef 0x2e0a0bdc4b9159d 0x2220c0c1cb01da 0x126406d408985c2))) (q (q (w 0x36e0f185330a6a 0x2f1a0c1c07b14c1 0x1ed20c2c613159a 0x3220c4c1b7078e) (w 0x106c20f849b0062 0x3262d28bf08063 0x65e0d28b810c49 0x197a066c0cd026d)) (q (w 0x258c074402d805a 0x101454040e9823a 0xd8c0d88954823b 0xdc24d841c833f) (w 0x6b629b8886806f 0x161be82710009 0x138c270848902ad 0x1874218885e82af)))) (q (q (q (w 0x79413f85328367 0xd020dbc519036b 0x187410880330546 0x16cc10f80168373) (w 0x14d42998499083a 0x187456e83910632 0x36412b800f0a32 0x1842007c37d09ae)) (q (w 0x146417e800f0d16 0x3e12b825b0c3a 0x3c10881b704c1 0xb5431f80168377) (w 0x5c2638916802f 0x42c06c84330c22 0x98456b81b90692 0x154c21184a9036a))) (q (q (w 0x4c00781bb0fa2 0x3e17e85190c3a 0x11ec13084d90e85 0x103429984330b4e) (w 0x982009c00d03ce 0x10640da85b30722 0x79c00985350a66 0x1544019821307fa)) (q (w 0xbf428c861d0aa6 0x6cc20e4013801e 0x1e5429981e716ea 0x184426c84770b66) (w 0xbf428c861d0d16 0x4c2e08025001e 0x10342194017836e 0x6e43e8805d07fa))))) (q (q (q (q (w 0x146400b82110ba2 0x3e009800f05fa 0x4e07e810501ed 0x23ba00bc19d0ed5) (w 0x9648a888702f6 0xce24f849b17e1 0x10c420982a117e1 0x17628c86151346)) (q (w 0x20e215808303fd 0x35c17582970095 0x35e0b2818c8097 0x5f2027c04f0105) (w 0x157c0704083857a 0x31e07a80c681b3 0x2f2070c0690301 0x67403a40bd8aee))) (q (q (w 0x23bc2b3890480eb 0x24142ad88fa81ef 0x221c2bd891481fb 0x24542b08904820b) (w 0x20541ee88b482f7 0x572037c06f0002 0x16ca0bec28104fe 0x1442998413036a)) (q (w 0x28240bd851903c2 0xcaa0c0c00b0002 0x3220c6c2f10636 0x247457f40c98826) (w 0x15d444341b38c36 0x15e448a41b591f6 0x7841f141b791de 0x221a028c51900a2)))) (q (q (q (w 0xfa0dcc8ef0afe 0x124c248815d04ee 0x96c2ea815e8377 0x3b409a415f84ae) (w 0x9ec130413580d2 0xcec18180c5137a 0x68c0b88a2a837f 0x72e0d1839882e3)) (q (w 0x15c400589f112a1 0xec01c853511f6 0x9e4043891502a6 0x8640ac87790b82) (w 0x15c177860b060a 0x2564572829103de 0xf540c780c512ae 0x1fca043c8870246))) (q (q (w 0x6a40d78835046a 0xd5453580870326 0x190c0648010810f 0x146461388650193) (w 0x15a40da81b9120a 0x21c48b800b0cea 0x412043c88707aa 0xa7c00582190b82)) (q (w 0x191404e89171946 0xa4432c83550c86 0xf5430d80870cb6 0x6a401a40878246) (w 0x27648780d2806b 0x106405c80af0061 0xfc00684730376 0xc613080a503b6))))))))) (q (q (q (q (q (q (q (q (w 0x13e204ec09d1191 0x58c21f815306d2 0x169c2fb40af8316 0x2bc0db8aa90196) (w 0xc400884ad094e 0xd741b18035031e 0x10fc0a98369122e 0x62c0b2826102c6)) (q (w 0x9fc0658bba8063 0x117404e80fd1412 0x76c01f8031082e 0x5540b28261014a) (w 0x54c1b4891706c6 0xc60c58163087e 0x78c2fb8a090139 0x57424b849d007e))) (q (q (w 0x2dc00880a70376 0xc412a82a5052e 0xd741b18035031e 0x10fc0a98369122e) (w 0x3f2018c18b02c6 0x16ac26481dd1776 0xfe48b80cb0402 0x2760ee84130249)) (q (w 0x13bc01f8a0902f6 0x15c00a8261015e 0x1de465080b50166 0x5541b489170062) (w 0x59401a818f02a6 0xc60c58163087e 0x28240bd809d036d 0x32c447823c807f)))) (q (q (q (w 0x37c21f800b007e 0x2d400a80571942 0x63c0598261006a 0x1de403388b502ca) (w 0x227c0c5816301fe 0x90200ac0310202 0x245c0d6823f04de 0x10fc10e812d002a)) (q (w 0x1de4059826100ae 0x63c0b1803101fe 0x18ca00ac18b02ca 0x20d2018c17306c2) (w 0x23c0bc403581d6 0x7044ad8a7a807f 0x19e09c8b830d6a 0x1962047c1630ef1))) (q (q (w 0xd4c433409d96de 0x44c010885a814b 0x4cc09c84e1021e 0x1af4470890f139a) (w 0x18943dd895b0f8a 0x110401340a7922e 0xba412980cd098e 0x18943dc89250016)) (q (w 0x2a442cf8470815f 0x29c07680e3015e 0x1eec3e1895b0eda 0x245c470890f0c4a) (w 0x1be097806e814f 0x15ec31281810696 0xa1c48a81b7020a 0x1fcc096890f0716))))) (q (q (q (q (w 0x20d40d188c90342 0x2c05388530332 0x53c03740af922e 0x6dc0828181012e) (w 0x19ac312857b02f6 0x243c1e480af16ca 0x1fcc09689170016 0x214c0d188c90342)) (q (w 0x223c121406f814e 0x3e4080843f113e 0x2efc54540a781be 0x245c05380af906a) (w 0x22d406f806f102a 0x113c0f78b96814f 0x1eec0fc823f0dce 0x189404c81c10f8a))) (q (q (w 0x6dc2b68579131e 0x205400588e1122a 0x2ce178891700de 0x23243f981a50f79) (w 0x245c05982e305ca 0x40405740b38552 0x22d405380b3113e 0x37c0378815122e)) (q (w 0x544137803c814f 0xc7c3bc82d30222 0xb640a08076807b 0x90c07b817b086a) (w 0x3401c803b0036 0x189a057c43f007a 0x29c057811f060a 0x1bc40a89170016)))) (q (q (q (w 0xd74051889e814f 0x245c06f80a7185a 0x52051c06f102a 0x232410e81610762) (w 0x214c0d4889f05e2 0x6f447740a791c2 0x137408e80a70806 0x243c3428a9108e2)) (q (w 0x24944ad872311c2 0xbc462388350f72 0x1eec0fc87c50e0e 0xd8c1ae889f0c4a) (w 0x245c0378c2d102a 0x3d401489cc814f 0x13c08e80068053 0x2e5c1e184c70a7a))) (q (q (w 0x512003c00b022e 0x1c05386850a46 0x1c1c4ad8a0b0052 0x1f143dd81f90dce) (w 0x30b41ae889f0c4a 0x245c00588e1121e 0xa610e806f102a 0x7040ec8a0b113d)) (q (w 0x194413080cb0486 0x189442987c50e0e 0x3f43b985c10c32 0x205455480990052) (w 0x245c0058a0900de 0x3c41ca80ac809f 0x13fc54584dd032e 0x318c0d487f3106a)))))) (q (q (q (q (q (w 0x2054085811912aa 0x214c01480a300de 0x1b9c3dd895b000e 0x245c10e86250f8a) (w 0x13c28e890f11c2 0x10ec05640079192 0x2a2c26e819701e2 0x6a43f9883509fe)) (q (w 0x2c487895518c6 0xa4051806f102a 0x189442987bb12b6 0x1c263804f0a3a) (w 0x6da053c9171192 0x78c10b88ff03f6 0x29c1578121011a 0x13c00384c70846))) (q (q (w 0x2054005831f10a6 0x245c01480a300de 0x5ec0df80fc800f 0x186c091804307aa) (w 0x3dc045817a8087 0x10407e401b8036 0x6c0ed81dd007a 0x22d402188528037)) (q (w 0x205448b800b000e 0x90a003c02900de 0x10fc01e82e303c6 0x2ac08f817b01fa) (w 0xeba00dc01b00ee 0x19ac02d821b0312 0x264023819505c6 0x6c07b817b01fa)))) (q (q (q (w 0x2bec2d383bc8037 0x106171866b11c6 0x1040db81fb0a05 0xa4003801b0146) (w 0x245c005806f102a 0x2644ee85b48083 0x2aa4171866b0b82 0x2c00d80411412)) (q (w 0xa40378815122e 0x67c429401b800e 0x205405180070036 0x56402f400780de) (w 0x309c42980c905ee 0x241430c85c10a32 0x4140da81b90ad2 0x245c0058007110e))) (q (q (w 0xfc047818a800f 0x181c41a400b8352 0x194c44f82f10016 0x42c27682fb13d2) (w 0x184c60784eb102a 0x194c005401b800e 0x45440a84ed05f6 0xcc0dd40298216)) (q (w 0xabc0bb841702da 0x18d4005813f0286 0x2e27681a913d2 0x30ac0178ac50a35) (w 0x194c005403f8346 0xa401f881505f6 0x1af43b28075106a 0x6c3b089250e46))))) (q (q (q (q (w 0x238448780fb0846 0x170448a85190c26 0x221c4648007030e 0x194c4f2400b916a) (w 0x170427682fb1742 0x20d41d886788037 0x4540d18c2112de 0x7bc02b801b102a)) (q (w 0x440a585550806 0x268c02e84310f2a 0x221c46482bf0016 0x245428c801d0c26) (w 0x22d400381870b82 0x168428585e48017 0x1dc446a84e1158a 0x1af44d2895b0f56))) (q (q (w 0x6e15f86b50d72 0x11c44ad87671589 0x2d3c08782e902ae 0x68c00d80c1005e) (w 0x35444f812f102a 0x434464800b001e 0x147444388e1121e 0x61c2e089150b6e)) (q (w 0x2fc2005c8ef000e 0x190c00885b10826 0x23bc005801d0d16 0x2e00381870b9e) (w 0x24542be800f90a6 0x1c44381870b82 0x15c440189148037 0x221c003801b11f6)))) (q (q (q (w 0x133c47488528037 0x184c494806d0fe6 0x45412588c90346 0x1c1c288b503ee) (w 0x2eb42768815179e 0x18245f14029800e 0x1c30988610cb2 0x117455887f2805f)) (q (w 0x794494853900da 0xbc43083b10b4e 0x7dc01485c910a6 0x232445a81a3022a) (w 0x2054309824b070a 0xa60038bad09da 0xbe08a81f70319 0x6cc30485a70565))) (q (q (w 0x22d40038613013a 0xa444f812f005e 0x23bc5d684ed102a 0x15ac48a8a6b11f6) (w 0x6c48285650abe 0x221c00388e1121e 0x10606a80068037 0x54c15480631931)) (q (w 0x10e33483670312 0x232415f8a6f1441 0x282c4d2871b0086 0x20d464b81a90216) (w 0x10e17880df01e6 0x12408e818309d5 0x1c1438489250eaa 0x10cc5cf40478dfe))))))) (q (q (q (q (q (q (w 0x14cc24c841d001a 0x11c18781c10fce 0x14640058437018e 0x221c470890f003a) (w 0x1c30a82f1063e 0xbc4173400b90a6 0x221c482800b11f6 0x28e42f38ab4801b)) (q (w 0x1a14126860c808f 0x2d444d7840f0816 0x52402386e905e2 0x1c144d289250eaa) (w 0x23ec0e4800d0dfe 0x238448789050016 0x2e44f801b110e 0x7dc22680430655))) (q (q (w 0x214c022881505e2 0x1c226832b022a 0xbc444381f70036 0x8ac0108156801b) (w 0x1c243718755172e 0xc4c37f87030e0a 0xbc403581f7135e 0x12fc19f82288043)) (q (w 0x1fcc57888c9034a 0x42c42989e109ca 0x13b42eb801b110e 0xb040bf4043800e) (w 0x10a022c22b0452 0x1b74384832b1522 0x39c5a88835008a 0x4bc07780f301ea)))) (q (q (q (w 0x23bc006802101be 0x7dc00d88e1121e 0xbc4005806b110e 0x474530400d913e) (w 0x1b7c022c95b0087 0x25441b3898a808f 0x13e15482bf1192 0x214c52080470452)) (q (w 0x4f40638815022e 0x2384487800d00c2 0x7dc00d80070c3e 0xbc4005806b110e) (w 0x187c027400d913e 0x37c61a8834809f 0x19a41b381530716 0x2c40214057835e))) (q (q (w 0x1fcc02b88c90102 0x13c116806300e2 0x214c03d8683008e 0x109440a810b022e) (w 0x23844878061027a 0x221c0fb801b000e 0xc9a021c2f100d6 0x232415f80810b16)) (q (w 0x1a0c0e182f1121e 0xffa023c8e1038e 0x11c1ed836712a2 0x1ac0fb861f022e) (w 0x10c477800705e2 0x15e44381c70386 0x11c20180e709c5 0x18bc031866908d2))))) (q (q (q (q (w 0x256c3718613045a 0x1c2c3868853009e 0x15c199832b0846 0x1ac0fb801b09da) (w 0x70c02188ef05e2 0x10e4438007038e 0x10c40a812f005d 0x243c005800d0392)) (q (w 0x2e44f888711c2 0x1c09e838d11dd 0x320c5d9809a801b 0x113c06e870b1192) (w 0x70c0e3806b11de 0xbc40a800d022e 0x1c0e4890f11c2 0xd9c433404385e2))) (q (q (w 0x243c64180811192 0x23840e386830386 0x11c022870a808f 0x3408b807b0086) (w 0x2384487802f102a 0x7240e382f100d6 0x5a4231400d800e 0x108c21288ef09da)) (q (w 0x14e42c685130a8e 0x2a4426e84030a6a 0x1c2c386895b0f12 0x4bc0738b51008e) (w 0x7040e488fb001a 0x6c00388e1121e 0x221c0fb800b122a 0x3644f82f100d6)))) (q (q (q (w 0x3444f82f103d5 0xd9c63088c8805f 0x8ac114806302a6 0x6a450587030dc6) (w 0x3cc07a88350d06 0x10e470890f01be 0x1b8c208828b0041 0xc4c37f8703139e)) (q (w 0x214c40a8043135e 0x320c195810b022a 0x1c470890f005e 0x1ac44381f70036) (w 0xbe006889f05e2 0x39c09e844d0041 0x340178117172e 0xbc400d888703ee))) (q (q (w 0x200c003400d913e 0x24540068021920a 0x29ac003400b8016 0x1d9401f400d8bae) (w 0x4543b089250d7a 0xb6c0718026805f 0x45409a8c2b026e 0x1c8458d403f8346)) (q (w 0x68c017803f0d76 0x1162e7838e8087 0x10c40a836117cd 0x241400588e1121e) (w 0x844438915000e 0x10c0b588c88087 0x1c48286150016 0x10c4a580068087)))))) (q (q (q (q (q (w 0x1c7c2df8bd2808f 0xafc1c7813b0506 0x142c28686fb0f42 0x243c27f84fd106a) (w 0x2c00d800711c2 0x11c4438021122a 0x1b8c098404f8086 0x38c35c8191004e)) (q (w 0x5c43478c0f007e 0x4540d180e1005e 0x27c5f94027857e 0x108c15781210aae) (w 0x1c453481530fe6 0x4040d4804500c6 0x1d4c41a8aad0e76 0x23bc25c8a39041a))) (q (q (w 0x9c40a83611046 0x23ec0238853009e 0x6c44388e1121e 0x2414003800b063e) (w 0x5a013c021122a 0x173c1c7883509fe 0x16dc00d8887057e 0x23bc25c8027030e)) (q (w 0x2c48283611046 0x25440108915000e 0x5e00380430c3e 0x24140138437001d) (w 0x68c5c887ae801f 0x2af41ad88c9004a 0x3c47784f100e6 0x16dc00b8815022a)))) (q (q (q (w 0x24140108027030e 0x2c00d8887000e 0x2d7c35e8932801f 0x2b3c3b587af09fa) (w 0x1a448788e101a2 0x45415f81a3151e 0x221c00d800f03ee 0x5c3218ae2802f)) (q (w 0x1fcc25884c50022 0x18c03689a108d6 0x25bc30983b1151e 0x1c46482bf0346) (w 0x108c03088ef022a 0x6c00781f700a6 0x1c1258915110e 0x104c08140218016))) (q (q (w 0x190c0b3802c804b 0x35c0508260804f 0x12bc25685d30186 0x20d40d580270022) (w 0x9e23384031842 0x5c3ca85b71719 0x9401384b108ba 0xec4031806d0fe6)) (q (w 0x68c4b78a8f10a6 0x184c12588c9057e 0x14ec00589150042 0x7dc0298423022a) (w 0x18447780070036 0xa200bc00f110e 0x23bc0058017001a 0x36007888700c2))))) (q (q (q (q (w 0x19fc2388b970d09 0x1acc3be847d0e12 0x5e28a81f70d6a 0xedc15d81c501b1) (w 0x1c4c378879b0b7a 0x1a0c52082c50f46 0xcb42a286850cf6 0x1c244e7832f172e)) (q (w 0x24ca010c51503ee 0x11c421784e10a1a 0x843a6877b04be 0x34408a8017026a) (w 0x243c00688fb0a2a 0x221c007801b11c2 0x37c0808a8c801b 0x1c8c3b38074802f))) (q (q (w 0x5c41a875712b6 0x5e470890f0202 0x3440a8361147d 0x8600386130016) (w 0x6bc5ec82af02b5 0x28d403180710fe6 0xd84185803114d6 0xbbc56a40258c26)) (q (w 0x42c0a082af027a 0x9c00b8152804f 0x1c447d87f3035e 0x12e451a80bb00c6) (w 0x109401283610036 0x2054429802111de 0x2c00781f7001a 0x2452007c007110e)))) (q (q (q (w 0x20541b0800f10ce 0x3e0058007001a 0x176c32182710095 0x21543df898b121a) (w 0x23244a881b10792 0x20541b08853001e 0x1c30f800b001a 0x1c1c281728017)) (q (w 0x24d2006c00b116a 0x1c464834f0c2e 0x32007c00b116a 0x362eb800714d6) (w 0x5e33385c10309 0x1962010c3d50cb5 0x13410c40258c86 0xb7c0b740278a9e))) (q (q (w 0x9c1a0830304c2 0x8c04184030fe6 0xa626488870392 0x104c29880270fd9) (w 0x132401488fb0b4a 0x842e480250022 0x199c1ea8c55002e 0x13ec25040178c2e)) (q (w 0x49c139868f082a 0x13240b785ab0216 0x315400881a3002e 0x6cc0128815025e) (w 0x214c535808707aa 0x2c45a86170036 0xc2c2eb83db000e 0x18c2006c00f001a)))))))) (q (q (q (q (w 0x22d430b835514d6 0x462eb80070016 0x1c00884f11759 0x4ac0bf400d801a) (w 0x1b840a4822f0023 0x39c3c1877d0e46 0x8c06780ef01ea 0x39c00840178392)) (q (w 0x1a14146401181de 0x1a540e589648043 0x1c143aa84e11522 0x4401082f50626) (w 0x1c6c36f87a7045e 0xafc00b840f0392 0x7cc12c81e88023 0x166c4d28c6b05e6))) (q (q (w 0x26540e4877d061a 0x5c207840b0022 0x21c4294011857e 0x3c1ed800b116a) (w 0x1fcc0d589e2802f 0x2a3c031806d075a 0x96c149829d03de 0xce4085812704aa)) (q (w 0xf544ac81a317f2 0x185c443885316da 0x5cc17e834907b6 0x53447d4021916a) (w 0x10940f780bd120a 0x69c55586b90846 0xafc00588b50272 0x3c0d1800d122a)))) (q (q (w 0x18d2011c88700e6 0x13c4011812f0692 0x2c45a8617102a 0x2d6c011c437000e) (w 0x5c44f40258016 0x2a1200bc023004a 0x2564085838f006a 0x245415f8853106e)) (q (w 0x68c44382fd001a 0xd2431a84ed102a 0x2c45a861702e6 0x3c00b88ef000e) (w 0x1c005801b0042 0x221c0068915057e 0x21801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,3726481016211716120595),(2,1564849),(3,2064632),(4,1135044006637289576),(5,16912810039),(6,16913408168),(7,16912810048),(8,153825244228833980576661384119165227704326),(9,99516339626118),(10,623979210011983513710876631190),(11,16912810057),(12,9445602261633785389213),(13,16912810089),(14,136904701681871),(15,96725429056282854917668884),(16,16912810036),(21,92915846938676),(25,127008962617485),(27,13423386765),(30,76169115861792413931683972),(32,138551955480729),(36,93700827858673789640826930),(40,8523427196331791556740),(42,9187383865151929393302),(44,35737819324441),(51,4645231379567831901044788194082824),(60,792315781208099542695976296480),(62,62870931737938504883249287),(63,1121531560635736217),(68,7121271967703062683781),(74,8855468603954093998280),(82,136905372393641),(84,1040435979809628329),(95,1121523313090568342),(96,1261037034869563414),(98,1022421581367271574),(105,92915846938689),(109,76171182104325590422462597),(114,279805883348067319445595521032),(116,508957339790024721),(131,69217792390001096586739844),(141,127005338443935),(147,1135007722082852996),(148,93098061459257894717718568),(151,138550545940501),(163,77378373727303970311102609),(174,5111711971772587458231506138464396),(175,9224453027223007879351),(185,1474612),(186,7010591510957722427527),(190,5111761502976050173715964948095124),(195,136905171460325),(214,1135044007710490648),(239,141298586435688),(263,1031448572904898709),(275,3911160145375436251140),(280,105015642824869),(295,1153058407294771353),(314,636377351706831180215142916232),(397,93997893635177293057015828),(455,12148129949),(486,1153060059783561318),(488,8523251547150365376681),(549,9298280502372676206616),(560,17594132406294),(568,224307486228546),(641,138548733993092),(661,1135016517638963332),(673,1062975419631083653),(678,43984022143005),(720,490947340065587244),(788,3911052053483666726916),(834,1842008532686258180),(839,414348759582031892),(861,3514649),(862,3547417),(873,3350821),(886,1135006623576825877),(926,9187383865151929393300),(945,140754199945385),(951,3252585),(956,138548264091780),(970,9298240002969432588484),(981,3481969),(1041,1121523314298650777),(1075,16712081592),(1105,8523224525001905701000),(1174,315282212633387028),(1177,1261038134381191188),(1178,136905707946048),(1189,17249017920),(1192,17247961152),(1197,3416405),(1198,50582904143904),(1217,3911052053485881507884),(1234,3416373),(1240,306275014788022292),(1245,1071983718196240553),(1281,76171182140342292813521032),(1283,136903694672041),(1322,65289410679057909577621637),(1328,217710416461890),(1334,2398292919958219440136),(1338,1387137825643986969),(1352,224307486367810),(1363,138549270913177),(1374,136904701575352),(1378,193521630421024),(1384,1022418282630906004),(1401,85772108734599),(1415,34156139369258139397783584),(1463,16912998583),(1473,257506036793989633953746812936),(1523,140754200355000),(1528,129757876101316),(1567,1121523314298642585),(1599,7969822190145161552008),(1627,55616823417928518548480145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x23bc00580411169 0x1945c14023802e 0x68c15f81c90022 0x138c56282268023) (w 0x1ad435e895b0ee2 0x68c0728139038e 0x3045628628804b 0x1d5c4ad86bd0ece)) (q (w 0x138427e8226804f 0x94034802709c6 0x205409781a30022 0x238448789050046) (w 0x5c00689150036 0x221c00780210616 0x11c400186848023 0x122c5874003844e))) (q (q (w 0x138a001c00309fa 0x1940348003004e 0xafc00d88e1121e 0x3bc4438017122a) (w 0x8400781a3001a 0x23ec28c80668007 0x3bc00180e50392 0x245415f801b0346)) (q (w 0x221c0078021001a 0x30fc40a40038022 0x5c47780110006 0xe003800b116a) (w 0xc003890f0895 0x23bc2b183cc8017 0x8740d68815049e 0x187c1ed8950801b)))) (q (q (q (w 0x7740ae400f800e 0x5f45f88533006e 0x26c445a40118a32 0x3e4107803d0382) (w 0x13ec4ae401781be 0x205418580170022 0x146410e81ad01b6 0x50400a88528023)) (q (w 0xcc2d8849d02ba 0x44201879517e2 0x146455e8653154e 0x15bc48288fb030e) (w 0x6b418588ef0ac6 0x175c2a68835043a 0x1c001800d001e 0x184c03f88150016))) (q (q (w 0x2e0038003102a 0x14aa006c1af10a5 0x1cf402a8c7f0076 0x13b4235846d001a) (w 0x12e43f988ef0126 0x205400584b1097e 0x1c001821d035a 0x8740d688668017)) (q (w 0x2454006c0070006 0x2954281400b8016 0x2243f9400f8326 0x6740cd80391192) (w 0x31fc00788350212 0x264276873d00aa 0x25440a3400f8326 0x1fcc04982e10486))))) (q (q (q (q (w 0x6740cd88c910a6 0x8740d6800b0c3e 0x460038003102a 0xc003894b0031) (w 0x1f200ac85307b6 0x146406d8779012a 0x241447d8cb7003a 0x158c2b787f310a6)) (q (w 0x5446480d3034a 0x3c477890f122a 0xc40a821d035a 0x4441a800d000e) (w 0x2322005c30b0016 0x77c069863706ca 0x360018007121e 0x68c18d80491259))) (q (q (w 0x22d446482f1022a 0x2af428c8a0706ca 0x15bc48288fb0c2a 0x10dc278800d0ac6) (w 0xc00388e1121e 0x3600580ef025a 0x1aec27e872100f1 0x68c08a89330d1e)) (q (w 0x16e42f2400f81de 0x260c2d085810562 0x1b4c00f876f0252 0x26943d5872114c2) (w 0x1aec27e850b1522 0x30434786b50d72 0x1c30f88e1121e 0x68c0068003043a)))) (q (q (q (w 0x1de2006c00b01de 0xcec062830501b6 0xf540ba800d0216 0x22d41a9861710a6) (w 0x238448a88c9001e 0xc00388fb121e 0x184c49a400d8016 0x34008c36507b6)) (q (w 0x243c0048003000e 0x1a004c003000e 0xf42006c0030022 0x148c53a82ef16de) (w 0x1ad44d2895b09c6 0xd4c05f810b0182 0x3c2ac88b5120a 0x3446480d30346))) (q (q (w 0x238448789150012 0x2c0778003000e 0x16405288b48013 0x240058003000e) (w 0xd9443380088017 0x1c001800b1192 0x146406d80508013 0x158c2b7890511f6)) (q (w 0x20d2005c91511de 0x5cc34784ff071e 0x3446481a30012 0x81c45a81150dda) (w 0x5cc1af82410416 0x3e0018009000e 0x46001811b10a5 0x441c784611069)))))) (q (q (q (q (w 0x208c40a81a3022a 0xd7c487802b0016 0x1c001800902e6 0x228a008c00d1192) (w 0x4445a80a90462 0x2c4118815001e 0x5cc1af890f0056 0x3e00380090006)) (q (w 0x4605486531375 0x4445a811514d9 0x116c04b87f30586 0x2af448a800f00c6) (w 0x208c40a81a317ce 0xd7c487802b0016 0x1c001800902e6 0x280a007c00d1192))) (q (q (w 0x49c2a1815f08e6 0x2bcc10d80c510a6 0xe3c0028271075a 0x184c3048ad100fe) (w 0xa4c005800d04ea 0x7841af8243047e 0x3c482855911f6 0xac0038173122a)) (q (w 0x1648780030012 0x24003876302e5 0x13fc07440118006 0x4c40a87f3106a) (w 0x21404c8097020e 0x23ec00880050122 0x2c00789050ab2 0x2324487802b122a)))) (q (w 0x240b9835f001a 0xd7c43380070006 0x1c001800902e6 0x2) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h94 h112 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3925,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121)⟩,⟨⟨Z175,Z4029,Z175,Z175⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),Z3323⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,(R u121 Z1271 121),(R u48 Z2344 48),Z3564⟩,⟨(R u94 Z716 94),(R u94 (R u85 Z1482 85) 94),Z2671,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R Z1763 u106 106),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,(R u85 Z1169 85),Z1957,Z3399⟩,⟨Z543,Z1353,Z2551,Z3618⟩,⟨(R u48 Z795 48),(R u94 Z1543 94),(R Z2778 u62 62),Z3824⟩⟩,⟨⟨⟨Z88,(R Z3967 u15 15),Z88,Z88⟩,(R Z1040 u116 116),Z1828,(R u121 Z3138 121)⟩,⟨⟨Z400,Z4073,Z400,Z400⟩,Z1201,(R Z2034 u39 39),Z3449⟩,⟨Z595,Z1393,Z2613,Z3663⟩,⟨Z883,Z1585,(R u127 Z2837 127),Z3862⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1859,(R u127 Z3291 127)⟩,⟨⟨Z462,(R Z4099 u62 62),Z462,Z462⟩,Z1225,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3510⟩,⟨(R (R (R Z644 u5 5) u15 15) u45 45),Z1436,Z2652,Z3724⟩,⟨Z924,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2881 u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3932,(R u1 Z10 1),(R u1 Z10 1)⟩,Z970,(R u42 Z1727 42),(R u121 Z2939 121)⟩,⟨⟨Z179,Z4034,Z179,Z179⟩,(R u21 Z1133 21),(R u37 Z1910 37),Z3331⟩,⟨⟨(R Z510 u106 106),Z4155,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1282 u81 81),(R (R Z2377 u106 106) u112 112),Z3572⟩,⟨(R Z772 u111 111),(R u94 Z1527 94),(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1011 u28 28),(R u43 Z1785 43),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,Z1182,(R u101 Z1996 101),Z3415⟩,⟨Z555,(R (R Z1364 u28 28) u59 59),(R Z2563 u58 58),Z3635⟩,⟨Z804,(R u94 Z1547 94),Z2794,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3974 u15 15),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1048 21),(R Z1839 u44 44),Z3198⟩,⟨⟨Z405,(R Z4077 u62 62),Z405,Z405⟩,Z1213,Z2049,Z3488⟩,⟨Z602,Z1424,(R Z2619 u59 59),Z3670⟩,⟨Z898,(R u127 Z1589 127),(R u127 Z2841 127),Z3867⟩⟩,⟨⟨⟨Z155,Z4009,Z155,Z155⟩,(R u21 Z1082 21),(R Z1868 u116 116),(R u127 Z3297 127)⟩,⟨⟨Z471,Z4109,Z471,Z471⟩,Z1230,(R u47 (R u43 Z2188 43) 47),Z3517⟩,⟨Z651,Z1440,Z2656,Z3760⟩,⟨(R Z930 u81 81),(R u94 Z1634 94),(R Z2885 u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1735,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z183,Z4038,Z183,Z183⟩,(R u21 Z1144 21),(R u101 Z1932 101),Z3351⟩,⟨⟨Z520,(R Z4159 u62 62),Z520,Z520⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3579⟩,⟨(R Z776 u111 111),(R u94 Z1533 94),(R u101 (R u85 Z2742 85) 101),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,Z1801,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z335,Z4061,Z335,Z335⟩,Z1191,Z2011,Z3430⟩,⟨Z576,Z1369,(R (R Z2588 u116 116) u122 122),Z3649⟩,⟨Z809,Z1553,Z2798,Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1057 21),(R Z1844 u44 44),(R u127 Z3241 127)⟩,⟨⟨(R Z429 u41 41),Z4090,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1217,(R Z2058 u112 112),Z3495⟩,⟨Z610,Z1428,(R Z2641 u116 116),Z3710⟩,⟨Z904,Z1596,Z2851,Z3872⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,(R u94 (R u85 Z1104 85) 94),(R (R (R u37 (R Z1888 u5 5) 37) u39 39) u45 45),Z3305⟩,⟨⟨(R u42 Z477 42),Z4141,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u57 Z1239 57),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3524⟩,⟨Z671,Z1445,Z2660,Z3764⟩,⟨Z941,Z1657,Z2900,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3941,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z985 u81 81),Z1757,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z187,Z4045,Z187,Z187⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z3385⟩,⟨(R u43 Z532 43),(R u94 Z1325 94),(R u121 Z2516 121),Z3614⟩,⟨(R u48 Z790 48),(R u94 Z1539 94),Z2765,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3963 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,Z1819,Z3105⟩,⟨⟨(R Z349 u69 69),Z4066,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R u48 Z2028 48),Z3436⟩,⟨(R (R Z591 u28 28) u44 44),Z1389,(R (R Z2593 u116 116) u122 122),Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1579 u15 15) u63 63),Z2813,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),Z1849,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1221,(R (R Z2112 u106 106) u107 107),Z3505⟩,⟨Z615,Z1432,Z2648,Z3716⟩,⟨Z920,Z1600,Z2863,Z3896⟩⟩,⟨⟨⟨Z164,Z4022,Z164,Z164⟩,(R u85 Z1108 85),(R u101 Z1892 101),Z3318⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,(R u57 Z1251 57),(R Z2325 u111 111),Z3546⟩,⟨Z702,(R u21 Z1462 21),Z2664,Z3774⟩,⟨Z946,(R u37 (R u1 Z1678 1) 37),(R Z2910 u116 116),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,Z1712,(R u121 Z2936 121)⟩,⟨⟨Z176,Z4030,Z176,Z176⟩,Z1129,Z1905,Z3325⟩,⟨⟨Z499,Z4151,Z499,Z499⟩,(R u121 Z1274 121),(R u42 Z2347 42),Z3568⟩,⟨Z719,(R u85 Z1487 85),Z2672,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1001,Z1765,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z288,Z4051,Z288,Z288⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z3408⟩,⟨Z544,Z1355,Z2557,Z3619⟩,⟨(R u48 Z796 48),(R u94 Z1544 94),Z2790,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3968 u15 15),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u116 116),Z1831,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z401,Z4074,Z401,Z401⟩,Z1202,Z2043,Z3454⟩,⟨Z599,Z1421,(R Z2615 u59 59),Z3665⟩,⟨Z894,(R u127 Z1586 127),Z2838,Z3863⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,Z1076,(R Z1865 u116 116),(R u127 Z3292 127)⟩,⟨⟨(R u42 Z463 42),(R Z4100 u62 62),(R u42 Z463 42),(R u42 Z463 42)⟩,Z1226,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3512⟩,⟨Z645,Z1437,Z2653,Z3756⟩,⟨Z925,(R (R Z1630 u30 30) u64 64),Z2882,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u42 Z1729 42),(R u121 Z2941 121)⟩,⟨⟨Z180,Z4035,Z180,Z180⟩,(R u21 Z1140 21),(R u37 Z1911 37),Z3337⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,Z1288,(R u48 (R u47 Z2437 47) 48),Z3574⟩,⟨(R Z773 u111 111),(R u94 Z1529 94),(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),(R Z1788 u39 39),Z3088⟩,⟨⟨(R (R (R Z326 u5 5) u15 15) u39 39),Z4058,(R (R (R Z326 u5 5) u15 15) u39 39),(R (R (R Z326 u5 5) u15 15) u39 39)⟩,Z1187,(R u101 Z1997 101),Z3417⟩,⟨(R Z560 u107 107),(R (R Z1365 u28 28) u59 59),(R Z2565 u58 58),Z3641⟩,⟨Z805,(R u94 Z1548 94),Z2795,Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3975 u15 15),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R Z1840 u44 44),(R u94 Z3199 94)⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,Z1214,Z2050,Z3489⟩,⟨Z605,Z1425,(R Z2620 u59 59),Z3689⟩,⟨Z899,Z1591,Z2842,Z3868⟩⟩,⟨⟨⟨Z156,Z4011,Z156,Z156⟩,(R u21 Z1083 21),(R Z1869 u116 116),(R u127 Z3299 127)⟩,⟨⟨(R u42 Z472 42),Z4110,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1231,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3519⟩,⟨(R Z666 u69 69),Z1441,Z2657,Z3761⟩,⟨(R Z932 u81 81),(R u94 Z1636 94),Z2887,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1750,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z184,Z4042,Z184,Z184⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z3353⟩,⟨⟨(R u43 Z521 43),Z4162,(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1312 u28 28) u58 58),Z2488,Z3608⟩,⟨Z777,(R u94 Z1536 94),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R Z1813 u107 107),(R Z3101 u122 122)⟩,⟨⟨Z343,Z4062,Z343,Z343⟩,Z1193,(R u48 Z2022 48),Z3432⟩,⟨(R (R Z588 u28 28) u44 44),Z1372,(R (R Z2589 u116 116) u122 122),Z3651⟩,⟨Z811,Z1554,Z2803,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3979 u15 15) u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1845,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R Z2059 u112 112),Z3496⟩,⟨Z612,Z1429,(R Z2642 u116 116),Z3712⟩,⟨Z906,(R u127 Z1597 127),(R u127 Z2852 127),Z3875⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,(R u85 Z1105 85),(R u101 Z1889 101),Z3308⟩,⟨⟨(R u42 Z478 42),Z4142,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u57 Z1242 57),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3525⟩,⟨(R Z694 u30 30),Z1446,Z2661,Z3767⟩,⟨Z943,Z1659,(R Z2906 u116 116),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R Z988 u81 81),(R Z1759 u106 106),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z190,Z4046,Z190,Z190⟩,(R u85 Z1166 85),(R u101 Z1938 101),Z3390⟩,⟨(R Z533 u15 15),(R u94 Z1331 94),(R Z2537 u81 81),Z3615⟩,⟨(R u48 Z792 48),(R u94 Z1540 94),Z2766,Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3964 u15 15),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u116 116),Z1821,(R (R (R Z3129 u45 45) u62 62) u63 63)⟩,⟨⟨Z376,Z4067,Z376,Z376⟩,Z1197,(R u48 Z2029 48),Z3437⟩,⟨Z592,Z1390,Z2594,Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),Z1582,(R (R Z2827 u39 39) u63 63),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3987,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),Z1853,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R u42 Z2135 42),Z3506⟩,⟨Z616,Z1433,Z2649,Z3718⟩,⟨Z921,Z1606,Z2875,(R Z3897 u15 15)⟩⟩,⟨⟨⟨Z165,Z4026,Z165,Z165⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z3319⟩,⟨⟨Z488,(R Z4146 u62 62),Z488,Z488⟩,Z1256,Z2329,Z3559⟩,⟨(R u94 Z703 94),(R u21 Z1467 21),Z2665,Z3775⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),(R Z2911 u116 116),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3927,(R u1 Z6 1),(R u1 Z6 1)⟩,Z968,(R u42 Z1723 42),(R u121 Z2937 121)⟩,⟨⟨Z177,Z4031,Z177,Z177⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z3327⟩,⟨⟨Z502,(R Z4152 u62 62),Z502,Z502⟩,(R u121 Z1277 121),Z2365,Z3569⟩,⟨Z761,(R u85 Z1490 85),Z2700,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1005,(R u43 Z1773 43),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z3410⟩,⟨Z546,Z1358,Z2560,Z3620⟩,⟨(R u48 Z797 48),(R u94 Z1545 94),Z2791,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3969 u15 15),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),Z1834,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z402,Z4075,Z402,Z402⟩,Z1205,Z2044,Z3458⟩,⟨Z600,Z1422,(R Z2616 u59 59),Z3666⟩,⟨Z896,Z1587,Z2839,Z3864⟩⟩,⟨⟨⟨Z149,Z4003,Z149,Z149⟩,(R u21 Z1077 21),Z1866,(R u127 Z3294 127)⟩,⟨⟨(R u42 Z466 42),Z4106,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1227,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3514⟩,⟨Z647,Z1438,Z2654,Z3758⟩,⟨Z927,(R (R Z1631 u28 28) u64 64),(R Z2883 u64 64),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u42 Z1730 42),(R u121 Z2942 121)⟩,⟨⟨Z181,Z4036,Z181,Z181⟩,(R u21 Z1142 21),(R u37 Z1912 37),Z3339⟩,⟨⟨Z515,Z4157,Z515,Z515⟩,Z1296,(R u48 (R u47 Z2439 47) 48),Z3577⟩,⟨(R Z774 u111 111),(R u94 Z1530 94),(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),Z1797,Z3097⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,Z1188,(R u101 Z2000 101),Z3420⟩,⟨Z565,(R (R Z1366 u28 28) u59 59),(R Z2567 u58 58),Z3644⟩,⟨Z806,(R u94 Z1550 94),Z2796,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3976 u15 15),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R Z1842 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2053,Z3491⟩,⟨Z606,Z1426,Z2636,Z3707⟩,⟨Z901,(R u127 Z1592 127),(R u127 Z2849 127),Z3870⟩⟩,⟨⟨⟨Z158,(R Z4013 u62 62),Z158,Z158⟩,(R Z1102 u30 30),(R Z1870 u116 116),Z3301⟩,⟨⟨(R u42 Z474 42),Z4111,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1232,Z2269,Z3521⟩,⟨(R Z668 u69 69),Z1442,Z2658,Z3762⟩,⟨(R Z934 u81 81),(R u94 Z1647 94),Z2893,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3938 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u81 81),Z1751,(R u121 Z3027 121)⟩,⟨⟨Z185,Z4043,Z185,Z185⟩,(R u85 Z1157 85),(R u101 Z1934 101),Z3359⟩,⟨⟨(R u43 Z522 43),(R Z4163 u62 62),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2490 57),Z3612⟩,⟨Z788,(R u94 Z1537 94),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3959 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,(R Z1817 u107 107),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z344,(R Z4063 u62 62),Z344,Z344⟩,Z1194,Z2023,Z3433⟩,⟨(R (R Z589 u28 28) u44 44),Z1384,(R (R Z2591 u116 116) u122 122),Z3652⟩,⟨Z814,Z1558,Z2804,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),Z1846,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u65 Z437 65),Z4092,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R Z2061 u112 112),Z3500⟩,⟨Z613,Z1430,(R Z2644 u116 116),Z3713⟩,⟨Z907,(R u127 Z1598 127),Z2855,Z3881⟩⟩,⟨⟨⟨Z162,Z4020,Z162,Z162⟩,(R u85 Z1106 85),(R u101 Z1890 101),(R Z3316 u112 112)⟩,⟨⟨(R u42 Z479 42),Z4143,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3531⟩,⟨(R Z695 u30 30),(R u21 Z1458 21),Z2662,Z3769⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),(R Z2907 u116 116),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R Z1760 u106 106),(R u121 Z3040 121)⟩,⟨⟨Z262,Z4047,Z262,Z262⟩,(R u85 Z1167 85),(R u101 Z1939 101),Z3393⟩,⟨Z539,(R Z1338 u122 122),Z2541,Z3616⟩,⟨(R u48 Z793 48),(R u94 Z1541 94),Z2769,Z3822⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3965 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),Z1822,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z377,Z4071,Z377,Z377⟩,Z1199,Z2030,Z3439⟩,⟨Z593,Z1391,Z2604,Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 Z1583 127),(R (R Z2830 u39 39) u63 63),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3989,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),Z1855,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,Z1223,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3508⟩,⟨Z617,Z1434,Z2650,Z3721⟩,⟨Z922,Z1614,Z2878,Z3898⟩⟩,⟨⟨⟨Z172,Z4027,Z172,Z172⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1896 101),Z3321⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R u121 Z1265 121),(R u48 (R u42 Z2340 42) 48),Z3560⟩,⟨(R u94 Z705 94),(R u94 (R u85 Z1475 85) 94),Z2666,Z3776⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u42 Z1726 42),(R u121 Z2938 121)⟩,⟨⟨Z178,(R Z4032 u62 62),Z178,Z178⟩,(R u21 Z1131 21),(R u37 Z1907 37),Z3328⟩,⟨⟨(R Z507 u106 106),Z4154,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1280 121),Z2375,Z3570⟩,⟨Z771,(R u85 Z1493 85),(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R u43 Z1774 43),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z291,Z4053,Z291,Z291⟩,Z1180,(R u101 Z1988 101),Z3412⟩,⟨Z550,(R (R Z1363 u28 28) u59 59),(R Z2562 u58 58),Z3632⟩,⟨(R Z798 u15 15),(R u94 Z1546 94),Z2792,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3973 u15 15),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),Z1837,(R u94 Z3194 94)⟩,⟨⟨Z404,Z4076,Z404,Z404⟩,Z1206,Z2047,Z3469⟩,⟨Z601,Z1423,(R Z2618 u59 59),Z3668⟩,⟨Z897,(R u127 Z1588 127),(R u127 Z2840 127),Z3866⟩⟩,⟨⟨⟨Z151,Z4006,Z151,Z151⟩,(R u21 Z1080 21),(R Z1867 u116 116),(R u127 Z3295 127)⟩,⟨⟨(R u42 Z469 42),Z4107,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1229,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3515⟩,⟨Z648,Z1439,Z2655,Z3759⟩,⟨Z929,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2884 u64 64),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u42 Z1732 42),(R u121 Z2943 121)⟩,⟨⟨Z182,Z4037,Z182,Z182⟩,(R u21 Z1143 21),(R u37 Z1913 37),Z3341⟩,⟨⟨(R u43 Z516 43),(R Z4158 u62 62),(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u48 (R u47 Z2444 47) 48),Z3578⟩,⟨(R Z775 u111 111),(R u94 Z1532 94),(R u101 (R u85 Z2736 85) 101),Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),Z1798,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,Z1189,(R Z2009 u111 111),Z3424⟩,⟨Z566,(R Z1367 u59 59),Z2586,Z3645⟩,⟨Z808,(R u94 Z1551 94),Z2797,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3977 u15 15),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1052 21),(R Z1843 u44 44),(R u127 Z3239 127)⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,Z2056,Z3493⟩,⟨Z607,Z1427,Z2639,Z3708⟩,⟨Z903,(R u127 Z1595 127),(R u127 Z2850 127),Z3871⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,(R u85 Z1103 85),(R u37 Z1876 37),Z3303⟩,⟨⟨(R u42 Z475 42),(R Z4112 u62 62),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1235,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3522⟩,⟨(R Z669 u69 69),Z1443,Z2659,Z3763⟩,⟨Z936,(R u94 Z1648 94),Z2899,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3940 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u81 81),Z1754,(R u121 Z3029 121)⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,(R u85 Z1158 85),(R u101 Z1936 101),Z3384⟩,⟨⟨(R u43 Z528 43),(R Z4165 u62 62),(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2511,Z3613⟩,⟨Z789,(R u94 Z1538 94),Z2753,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3961 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1026,Z1818,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z346,Z4065,Z346,Z346⟩,Z1195,(R u48 Z2025 48),Z3434⟩,⟨(R (R Z590 u28 28) u44 44),Z1388,(R Z2592 u122 122),Z3653⟩,⟨Z815,(R (R Z1577 u15 15) u63 63),Z2806,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z1848,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u121 Z2109 121),Z3501⟩,⟨Z614,Z1431,(R Z2645 u116 116),Z3715⟩,⟨Z908,(R u127 Z1599 127),Z2859,Z3895⟩⟩,⟨⟨⟨Z163,Z4021,Z163,Z163⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1891 101),Z3317⟩,⟨⟨Z480,Z4144,Z480,Z480⟩,(R u57 Z1248 57),(R u101 Z2322 101),Z3545⟩,⟨(R Z697 u30 30),(R u21 Z1461 21),Z2663,Z3773⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),(R Z2908 u116 116),(R Z3919 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,(R Z1762 u106 106),Z3052⟩,⟨⟨Z284,(R Z4048 u62 62),Z284,Z284⟩,(R u85 Z1168 85),(R u101 Z1941 101),Z3395⟩,⟨Z541,Z1341,Z2547,Z3617⟩,⟨Z794,(R u94 Z1542 94),(R Z2777 u62 62),Z3823⟩⟩,⟨⟨⟨Z87,(R Z3966 u15 15),Z87,Z87⟩,(R Z1039 u116 116),Z1825,(R u121 Z3137 121)⟩,⟨⟨Z378,Z4072,Z378,Z378⟩,Z1200,(R u48 Z2031 48),Z3446⟩,⟨Z594,Z1392,Z2610,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),Z1584,(R (R Z2832 u39 39) u63 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),Z1857,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,Z1224,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3509⟩,⟨(R (R (R Z642 u5 5) u15 15) u45 45),Z1435,Z2651,Z3722⟩,⟨Z923,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2880 u64 64),Z3900⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1901 101),Z3322⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,(R u121 Z1268 121),(R u48 (R u42 Z2342 42) 48),Z3563⟩,⟨(R u94 Z707 94),(R u94 (R u85 Z1481 85) 94),Z2667,Z3780⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
