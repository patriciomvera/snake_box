import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423108168) (lf 57349) (lf 57349)) (lf 16040452263) (lf 14430134419) (lf 141304358887615)) (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3326251)) (node (node (lf 50029859676187) (lf 139654083887216) (lf 50029859676187) (lf 50029859676187)) (lf 46734412161093) (lf 1925347) (lf 3408225)) (node (lf 127005875298439) (lf 1679555) (lf 132507057660081) (lf 245776))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 16174686383) (lf 188022327394326) (lf 17249050873)) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 1062977070777794724) (lf 3522871)) (node (lf 811043) (lf 117111747289221) (lf 139104396091597) (lf 3408231)) (node (lf 792726454291169416) (lf 15906480325) (lf 2056371) (lf 16912449552))) (node (node (node (lf 1543577607) (lf 131952670539816) (lf 1543577607) (lf 1543577607)) (lf 1482805) (lf 136903762026697) (lf 3514795)) (node (node (lf 14295670933) (lf 136353669906516) (lf 14295670933) (lf 14295670933)) (lf 69823216705567) (lf 132506789404901) (lf 3211591)) (node (lf 95119098552453) (lf 98531217785703672605851654) (lf 69826438291503) (lf 3457393)) (node (lf 1053944579064430754) (lf 16040845519) (lf 140754200363224) (lf 1925148))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239992635415) (lf 1024085) (lf 3227941)) (node (node (lf 14429642887) (lf 139653278580836) (lf 14429642887) (lf 14429642887)) (lf 1564849) (lf 136905372803273) (lf 3178833)) (node (lf 56628540153895) (lf 1477224663142154308) (lf 8855513644349823500462) (lf 3219847)) (node (lf 1433647) (lf 132505178595529) (lf 2072701) (lf 15435874334)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362632278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 1531270608053633044) (lf 1153061709118554334)) (node (node (lf 9961593105863934074886) (lf 15302418532) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228358203) (lf 1603340847750594628) (lf 3178801)) (node (lf 14631256219) (lf 55530236715013) (lf 62129722662989) (lf 3514795)) (node (lf 1384489) (lf 1794255) (lf 9445818464107209818288) (lf 12080021520))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 16174686377) (lf 122609976533143) (lf 3162371)) (node (node (lf 29139004465171) (lf 126457259802696) (lf 29139004465171) (lf 29139004465171)) (lf 11658900734477227884572) (lf 1612349146651181094) (lf 3244349)) (node (lf 1859747) (lf 8412634141899923931268) (lf 139104127590573) (lf 3539303)) (node (lf 1044931881915941000) (lf 5436465223) (lf 137454121795762) (lf 1335324))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 11363464596172608782372) (lf 1794139) (lf 3326223)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 69823216607263) (lf 136905372803303) (lf 3408201)) (node (lf 125905424130181) (lf 127008023060679) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 7315267629) (lf 5436465225) (lf 8389615675) (lf 17046683676))) (node (node (node (lf 40133315338245) (lf 116560447045686) (lf 40133315338245) (lf 40133315338245)) (lf 11437233557518980268054) (lf 1024029) (lf 3260711)) (node (node (lf 963870385950048390) (lf 138553901154406) (lf 963870385950048390) (lf 963870385950048390)) (lf 2105521) (lf 9150666052579048063176) (lf 3473749)) (node (lf 88858040197222780681601030) (lf 110514274869385) (lf 62129856946257) (lf 3416479)) (node (lf 4228243495) (lf 1728595) (lf 139105067180221) (lf 17046683678)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 26941055115281) (lf 972894631594852500) (lf 1148555359906676926)) (node (node (lf 10035244958226898321416) (lf 1597547) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 94905178124558541550665754) (lf 130307497681061) (lf 3473717)) (node (lf 34636696838159) (lf 97926681079912863791333380) (lf 62129722466349) (lf 3342691)) (node (lf 10920688686960707141640) (lf 1679437) (lf 1007699) (lf 13422362640))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 3557187603) (lf 999917878962077846) (lf 3252619)) (node (node (lf 46732801122309) (lf 138551887888456) (lf 46732801122309) (lf 46732801122309)) (lf 12685058221) (lf 131407277777063) (lf 3326271)) (node (lf 29139809902597) (lf 47834058006599) (lf 9298226494919463764140) (lf 3211631)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 25233924152) (lf 548892))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 11363464596172608667668) (lf 16846151899) (lf 3211543)) (node (node (lf 47830836371463) (lf 136353804124246) (lf 47830836371463) (lf 47830836371463)) (lf 12819292335) (lf 136904835915945) (lf 3539273)) (node (lf 125906229436549) (lf 127007486173319) (lf 140203907735759) (lf 3375481)) (node (lf 90673421238059478307602444) (lf 5436448841) (lf 114248139091603012690067514) (lf 12080021534))) (node (node (node (lf 11342520455) (lf 12214689846) (lf 11342520455) (lf 11342520455)) (lf 105015642742935) (lf 140202699579599) (lf 3408169)) (node (node (lf 1777815) (lf 16643981419) (lf 1777815) (lf 1777815)) (lf 581699) (lf 9150666052579047833768) (lf 3408215)) (node (lf 96218610196615) (lf 8560262142083443769540) (lf 1657386792662171696) (lf 3359103)) (node (lf 7449600047) (lf 6107619411) (lf 139105000063164) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 11215841098488869093392) (lf 47834326425623) (lf 141304358969585)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 1062977070778040516) (lf 3408183)) (node (lf 1335331) (lf 125908377215173) (lf 110016824868412175078228012) (lf 3457381)) (node (lf 97318121824421) (lf 7315497029) (lf 679987) (lf 15435874320))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 14564384981) (lf 3350935)) (node (node (lf 14295408787) (lf 126458065109076) (lf 14295408787) (lf 14295408787)) (lf 1135011022429913260) (lf 1071984270166999206) (lf 3227973)) (node (lf 55528894275589) (lf 56629748359175) (lf 62129856897071) (lf 3342703)) (node (lf 1925293) (lf 16040730831) (lf 140754200363224) (lf 14362001436))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 846776247694688404) (lf 1024091) (lf 3522845)) (node (node (lf 10256777031044682629126) (lf 15301697636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 140200551833775) (lf 132506789388457) (lf 3260747)) (node (lf 1368103) (lf 8486430125394151096454) (lf 140203773452463) (lf 3473785)) (node (lf 11611185293) (lf 5436416017) (lf 17114816731) (lf 13422362654))) (node (node (node (lf 13490004101) (lf 139650191573046) (lf 13490004101) (lf 13490004101)) (lf 104465886920854) (lf 139652943757518) (lf 3195179)) (node (node (lf 1777801) (lf 17046683755) (lf 1777801) (lf 1777801)) (lf 1630403) (lf 876643) (lf 3539287)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 141303419363565) (lf 3473791)) (node (lf 12819243183) (lf 14430150867) (lf 1720444884832075838) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 14227767331) (lf 155653) (lf 155653)) (lf 12819226767) (lf 8043744303020015894674) (lf 141304358756543)) (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (lf 66524279119913) (lf 15504023779) (lf 3440941)) (node (node (lf 10404369013426366930962) (lf 138555109113976) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 55530505183301) (lf 2056427) (lf 3440993)) (node (lf 6715398561535624495238) (lf 1794253) (lf 9445818464107210014928) (lf 286736))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 11879686313) (lf 1540278906820018198) (lf 17249050865)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 1892455) (lf 3326265)) (node (lf 1351843) (lf 125907840311429) (lf 139104396091565) (lf 3424615)) (node (lf 1044931881915957412) (lf 15906480269) (lf 1859795) (lf 17046683664))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 33538661834773) (lf 14564368585) (lf 3547567)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 34638307647519) (lf 136904835916005) (lf 3227975)) (node (lf 125905692598437) (lf 118211393167559) (lf 69826438094895) (lf 3482023)) (node (lf 1417261) (lf 14966972559) (lf 2056315) (lf 16107044892))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 34638307581975) (lf 696349) (lf 3309861)) (node (node (lf 14429905047) (lf 15435915366) (lf 14429905047) (lf 14429905047)) (lf 2105535) (lf 136905372803241) (lf 3277139)) (node (lf 56627600613383) (lf 1477220814650114056) (lf 9372026984762365821102) (lf 3309947)) (node (lf 3288719399) (lf 132505178579145) (lf 8389615677) (lf 16107044894)))) (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 117112149942421) (lf 1153061709118554302)) (node (node (lf 13825597574) (lf 15435874371) (lf 13825597574) (lf 13825597574)) (lf 4094124083) (lf 1603340847750594596) (lf 3326257)) (node (lf 4093878293) (lf 55531042086981) (lf 62129722662957) (lf 3539297)) (node (lf 26940786663461) (lf 1925327) (lf 9445818464106941382832) (lf 12214255632))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 999917878962176198) (lf 3187075)) (node (node (lf 46732801122323) (lf 13422649416) (lf 46732801122323) (lf 46732801122323)) (lf 12685107381) (lf 1612345298024710182) (lf 3277117)) (node (lf 1351717) (lf 8412670170696942895236) (lf 130307497500845) (lf 3178861)) (node (lf 385069) (lf 7449747535) (lf 2039929) (lf 11274616860))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 11363464596172608782356) (lf 745555) (lf 3522833)) (node (node (lf 47830836371475) (lf 14362173526) (lf 47830836371475) (lf 47830836371475)) (lf 11732412989545260630046) (lf 132506789404873) (lf 3424585)) (node (lf 99517413499013) (lf 118210990497927) (lf 140203907735783) (lf 3506547)) (node (lf 4094009381) (lf 62127843434569) (lf 8523833435) (lf 286750))) (node (node (node (lf 40134925950981) (lf 117659958689846) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579666835849238) (lf 8389304349) (lf 3309863)) (node (node (lf 1237141) (lf 139653412798566) (lf 1237141) (lf 1237141)) (lf 140750240579760) (lf 9150666052579048063144) (lf 3490133)) (node (lf 88859811084653856798556166) (lf 119310502125705) (lf 62129856946225) (lf 3441021)) (node (lf 3154436111) (lf 5839167571) (lf 140754468946156) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 876579) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 117112082825364) (lf 141304359002361)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 130307766132901) (lf 3506485)) (node (lf 1288063580369010710) (lf 97926681115943859833552900) (lf 68726792429613) (lf 3375461)) (node (lf 10920724715757726105608) (lf 5436448837) (lf 1007667) (lf 14227767312))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 3959873587) (lf 999917328870719638) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 139651399532616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16980091061) (lf 128108608413863) (lf 3350935)) (node (lf 55528894308389) (lf 56630151028807) (lf 1957999) (lf 3244399)) (node (lf 1433773) (lf 12322920481182758518798) (lf 25233924152) (lf 1597468))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 103366241173668) (lf 14698569883) (lf 3277079)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 17114325175) (lf 128108608430249) (lf 3162443)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 140203907735727) (lf 3408249)) (node (lf 11879686309) (lf 62127843418185) (lf 17114833147) (lf 12214255646))) (node (node (node (lf 13490004103) (lf 131953610063926) (lf 13490004103) (lf 13490004103)) (lf 104465887019174) (lf 122610177982670) (lf 3457321)) (node (node (lf 14563860617) (lf 16644923512) (lf 14563860617) (lf 14563860617)) (lf 680003) (lf 9150666052578913616040) (lf 3424599)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 1657386792661942320) (lf 3383707)) (node (lf 7449468943) (lf 5839151123) (lf 140754468831420) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 11216124826914795126800) (lf 188022327492678) (lf 17249067257)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3424567)) (node (lf 303139) (lf 117111478853765) (lf 139104396091621) (lf 3506533)) (node (lf 92919941079177) (lf 893005) (lf 1666398938913718322) (lf 1925136))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 136903762043081) (lf 3375365)) (node (node (lf 117110136283283) (lf 14227955796) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 1044962122311188646) (lf 3260741)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 69826572574799) (lf 3375473)) (node (lf 1433763) (lf 14966972615) (lf 17181909224) (lf 15301640220))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (lf 103366241058964) (lf 745501) (lf 3490079)) (node (node (lf 12282159251) (lf 131956697071716) (lf 12282159251) (lf 12282159251)) (lf 1144019321196298414) (lf 136904835899593) (lf 3293515)) (node (lf 30239724216359) (lf 8486466157489704943750) (lf 131407143362735) (lf 3506553)) (node (lf 15906218149) (lf 62127843385361) (lf 17114816699) (lf 14227767326))) (node (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (lf 855784546461073558) (lf 2883664) (lf 3244331)) (node (node (lf 118757323341960) (lf 17047576702) (lf 118757323341960) (lf 118757323341960)) (lf 1728707) (lf 1007723) (lf 3277149)) (node (lf 100617059360903) (lf 8560262142083443753096) (lf 132507192107217) (lf 3506559)) (node (lf 16040468655) (lf 14698586323) (lf 210015244730430) (lf 1335363))))) (node (node (node (node (node (lf 286725) (lf 14228414548) (lf 286725) (lf 286725)) (lf 16040583343) (lf 1744981) (lf 140204578824383)) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 1405154423445291048) (lf 8634112179769926238370) (lf 3522861)) (node (node (lf 12483518610) (lf 139654620758136) (lf 12483518610) (lf 12483518610)) (lf 55531042054213) (lf 1941613) (lf 3473761)) (node (lf 8486285992611741450374) (lf 1925325) (lf 9445818464107210014896) (lf 1335312))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 132503030833321) (lf 122610110881943) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810925) (lf 61029808136231) (lf 3391803)) (node (lf 1368227) (lf 125908377182341) (lf 132507057627309) (lf 3457383)) (node (lf 1044928033423917192) (lf 1062963875027648652) (lf 1859763) (lf 245788))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 29140480991253) (lf 16711885013) (lf 3383707)) (node (node (lf 954862087049461892) (lf 139652204838996) (lf 954862087049461892) (lf 954862087049461892)) (lf 69823216672815) (lf 128108608659657) (lf 3342663)) (node (lf 99517145063557) (lf 127007486189767) (lf 110620845065368920025317422) (lf 3539313)) (node (lf 3288703013) (lf 16040714383) (lf 8523849851) (lf 16643981340))) (node (node (node (lf 22541129293831) (lf 13087719478) (lf 22541129293831) (lf 22541129293831)) (lf 11437260579666835947558) (lf 1024077) (lf 3211559)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 1548465) (lf 132506789159081) (lf 3375445)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 9372022478413690945710) (lf 3375485)) (node (lf 4228259887) (lf 114912791199944) (lf 8389500989) (lf 16643981342)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 26941189333009) (lf 118761551708356) (lf 1153061709118423230)) (node (node (lf 113261375774854) (lf 15436636262) (lf 113261375774854) (lf 113261375774854)) (lf 8254890043) (lf 1603336999258325028) (lf 3375413)) (node (lf 10478020865789331144716) (lf 55531042021381) (lf 68727060930637) (lf 3162467)) (node (lf 26940786663433) (lf 1794243) (lf 9445818463007429755056) (lf 548880))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 999917878962176150) (lf 3195139)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (lf 16980091067) (lf 1612349146650951718) (lf 3326269)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 3309933)) (node (lf 368675) (lf 7449731143) (lf 3080313) (lf 12080021532))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 11363446580124630417428) (lf 1007707) (lf 3178773)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 12819325111) (lf 132506789404841) (lf 3457353)) (node (lf 125906229502117) (lf 127007083520135) (lf 132507192058063) (lf 3539315)) (node (lf 7315234853) (lf 7583965263) (lf 8523833403) (lf 1335326))) (node (node (node (lf 40134926016521) (lf 125356540198966) (lf 40134926016521) (lf 40134926016521)) (lf 11437260579116744491030) (lf 12839492371139302883356) (lf 3326247)) (node (node (lf 14563860629) (lf 16107044971) (lf 14563860629) (lf 14563860629)) (lf 1597507) (lf 8855486620552901755048) (lf 3539285)) (node (lf 88859811120685952352403462) (lf 128106595147913) (lf 62129722499121) (lf 3506557)) (node (lf 7449468967) (lf 6107603027) (lf 1153060609606910140) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 62125695672337) (lf 118761551593620) (lf 141304359002353)) (node (node (lf 5570207763) (lf 16107724912) (lf 5570207763) (lf 5570207763)) (lf 12685107355) (lf 128108474179749) (lf 3522869)) (node (lf 1288063580369010702) (lf 117111747322053) (lf 110016824881924623630630988) (lf 3391845)) (node (lf 10920724719606218145800) (lf 663629) (lf 811091) (lf 14362001424))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 3691405331) (lf 119311441764553) (lf 3293443)) (node (node (lf 10182981046450943836164) (lf 117661971955796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16980091053) (lf 131407143297191) (lf 3547567)) (node (lf 55528088969221) (lf 56630687899719) (lf 69826572574823) (lf 3285391)) (node (lf 1417379) (lf 14027448519) (lf 25233924152) (lf 13422362652))) (node (node (node (lf 10134610055) (lf 125356405981236) (lf 10134610055) (lf 10134610055)) (lf 103366241173652) (lf 1126021967331868826) (lf 3326231)) (node (node (lf 47832446984199) (lf 139652339056726) (lf 47832446984199) (lf 47832446984199)) (lf 17114325167) (lf 136905372803301) (lf 3195211)) (node (lf 8412490009117514285188) (lf 8486466157489772093634) (lf 132507191861423) (lf 3424633)) (node (lf 15906250925) (lf 7583965261) (lf 16980599003) (lf 548894))) (node (node (node (lf 110512261111943) (lf 136351656640566) (lf 110512261111943) (lf 110512261111943)) (lf 104465887019158) (lf 139652943790294) (lf 3522857)) (node (node (lf 1220745) (lf 16912449643) (lf 1220745) (lf 1220745)) (lf 811075) (lf 893035) (lf 3473751)) (node (lf 100616656707719) (lf 8560226109437932765320) (lf 1657386792527724592) (lf 3408255)) (node (lf 91277957943850287122137102) (lf 6107586579) (lf 2089087) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702697) (lf 188022327492630) (lf 17249067249)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 1548349) (lf 1044961022799544484) (lf 3473719)) (node (lf 319523) (lf 125907571875973) (lf 132507057823949) (lf 3539301)) (node (lf 128104447402149) (lf 14027432133) (lf 2056419) (lf 16107044880))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550856883) (lf 14564384969) (lf 3449251)) (node (node (lf 12147925125) (lf 15772319828) (lf 12147925125) (lf 12147925125)) (lf 34638576148511) (lf 1071984270166769830) (lf 3293509)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 69826572574767) (lf 3408241)) (node (lf 1532079) (lf 16040714439) (lf 17181909208) (lf 15435874332))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 6107602973) (lf 3522847)) (node (node (lf 14429642899) (lf 136354743648356) (lf 14429642899) (lf 14429642899)) (lf 1564861) (lf 136904835899561) (lf 3342667)) (node (lf 56628003282983) (lf 1646665) (lf 140203773255855) (lf 3539321)) (node (lf 15906349229) (lf 7583965201) (lf 16846119099) (lf 14362001438))) (node (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (lf 31339772813353) (lf 1859683) (lf 3260715)) (node (node (lf 17044376608787) (lf 136355548954736) (lf 17044376608787) (lf 17044376608787)) (lf 1859779) (lf 1941739) (lf 3318163)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 132507192107185) (lf 3539327)) (node (lf 12819226791) (lf 14295916691) (lf 210015244632126) (lf 1597603))))) (node (node (node (node (node (lf 286739) (lf 14362001443) (lf 286739) (lf 286739)) (lf 16040452239) (lf 5704818709) (lf 140203773386943)) (node (node (lf 43432789811215) (lf 15301640259) (lf 43432789811215) (lf 43432789811215)) (lf 1531963) (lf 1876069) (lf 3457327)) (node (node (lf 14631002258) (lf 139654889193596) (lf 14631002258) (lf 14631002258)) (lf 46734143692805) (lf 68727060930661) (lf 3490145)) (node (lf 8486322024707295297670) (lf 1695939) (lf 8892402629997261095088) (lf 11274616848))) (node (node (node (lf 1409392645) (lf 17046683683) (lf 1409392645) (lf 1409392645)) (lf 16174686381) (lf 119311441649815) (lf 1157564759124410608)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 1612349146651181126) (lf 3178813)) (node (lf 1466531) (lf 7822338331541218279556) (lf 139104127590605) (lf 3506535)) (node (lf 1044931881915957384) (lf 1695823) (lf 1728691) (lf 286748))) (node (node (node (lf 4764852231) (lf 139649252048936) (lf 4764852231) (lf 4764852231)) (lf 33538661720085) (lf 16711885001) (lf 3178761)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 69823216672799) (lf 128108608659625) (lf 3375433)) (node (lf 125906229469349) (lf 113812943986823) (lf 110621361578709332567638062) (lf 3359091)) (node (lf 4094042157) (lf 1712209) (lf 8389615707) (lf 16912449564))) (node (node (node (lf 40134925950983) (lf 109963377180726) (lf 40134925950983) (lf 40134925950983)) (lf 11437260579666835947542) (lf 630813) (lf 3227943)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 2105533) (lf 136904835670185) (lf 3391829)) (node (lf 56628540137479) (lf 1477224663142137864) (lf 1974385) (lf 3391869)) (node (lf 7449485359) (lf 131955422773452) (lf 1711436586065690684) (lf 16912449566)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 118761551708308) (lf 1153061708313116862)) (node (node (lf 13825851535) (lf 1925187) (lf 13825851535) (lf 13825851535)) (lf 8254906427) (lf 1603340847750348836) (lf 3391797)) (node (lf 34636696870935) (lf 97926090784102505085681668) (lf 68727060930605) (lf 3309923)) (node (lf 10920724719606218145828) (lf 1053962173398220994) (lf 1007715) (lf 1597456))) (node (node (node (lf 78582687194285503361908741) (lf 11274838056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3959857203) (lf 972895731106496662) (lf 3227907)) (node (node (lf 46732801187861) (lf 136352864600136) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021045) (lf 131407277777095) (lf 3277119)) (node (lf 55528357437477) (lf 1630279) (lf 9298240007368015970476) (lf 3342701)) (node (lf 483363) (lf 5302181903) (lf 25233924152) (lf 12214255644))) (node (node (node (lf 9597689991) (lf 109963242962996) (lf 9597689991) (lf 9597689991)) (lf 11363464594523139899412) (lf 14967070931) (lf 3227925)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 17114325179) (lf 136904835915977) (lf 3490121)) (node (lf 125905692565637) (lf 127008023109831) (lf 132507192058031) (lf 3252619)) (node (lf 7315365933) (lf 5436465169) (lf 8255135803) (lf 11274616862))) (node (node (node (lf 9740205138888510980100) (lf 126456051843126) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015642841255) (lf 140202699612375) (lf 3375401)) (node (node (lf 1237129) (lf 16108052592) (lf 1237129) (lf 1237129)) (lf 565315) (lf 9150634525732254580904) (lf 3359063)) (node (lf 100617059377319) (lf 128107668971721) (lf 1657386792662171728) (lf 3539325)) (node (lf 4228243471) (lf 5704933395) (lf 140754468946108) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 62125695639569) (lf 1761367) (lf 17249067261)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 16845873339) (lf 130307497435301) (lf 3359031)) (node (lf 1288063580368977934) (lf 125907840344261) (lf 110016824881924623630434348) (lf 3424613)) (node (lf 10920724719606218129416) (lf 630853) (lf 811059) (lf 15301640208))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 12282405043) (lf 136903762043093) (lf 3326211)) (node (node (lf 12147925139) (lf 125358553464916) (lf 12147925139) (lf 12147925139)) (lf 139100905971885) (lf 1071984270166999238) (lf 3178821)) (node (lf 55528894341157) (lf 47833655336967) (lf 62129856897103) (lf 3309935)) (node (lf 1532077) (lf 14966989007) (lf 141303956185305) (lf 14227767324))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 99517749035156) (lf 745557) (lf 3326235)) (node (node (lf 10256632915856606773254) (lf 126459138850916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 140200551866551) (lf 132506789388489) (lf 3244363)) (node (lf 8412526040113556504708) (lf 7896134315035445444742) (lf 140203773452495) (lf 3449251)) (node (lf 12684992677) (lf 7583965257) (lf 16980598971) (lf 1597470))) (node (node (node (lf 11342520453) (lf 138550679928886) (lf 11342520453) (lf 11342520453)) (lf 100617260679318) (lf 139652943790286) (lf 3162411)) (node (node (lf 1777813) (lf 16913358972) (lf 1777813) (lf 1777813)) (lf 1614019) (lf 909419) (lf 3490135)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 132507192107241) (lf 3441023)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 210015244730478) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 1540278906820018198) (lf 141304224751857)) (node (node (lf 14161191059) (lf 17046683715) (lf 14161191059) (lf 14161191059)) (lf 33539064504349) (lf 1062975421309026468) (lf 3506487)) (node (lf 417827) (lf 125908377247941) (lf 132507057823917) (lf 3359079)) (node (lf 128104447385737) (lf 15906513101) (lf 2056403) (lf 16643981328))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 12282388627) (lf 16711885015) (lf 3482023)) (node (node (lf 14295408773) (lf 131955623329876) (lf 14295408773) (lf 14295408773)) (lf 69823216705591) (lf 1071983720075411622) (lf 3342661)) (node (lf 99517413531813) (lf 98530627489893313900199942) (lf 69826438291535) (lf 3441009)) (node (lf 1532067) (lf 13893165199) (lf 16712007896) (lf 876572))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 696397) (lf 3178789)) (node (node (lf 12282159239) (lf 138553766936676) (lf 12282159239) (lf 12282159239)) (lf 17248542909) (lf 128108474212521) (lf 3359055)) (node (lf 30239321546759) (lf 40136939708425) (lf 9372026984762366017742) (lf 3187075)) (node (lf 15906218125) (lf 101553901283135817486237712) (lf 9372081034554964132026) (lf 15301640222))) (node (node (node (lf 900812293645844612) (lf 14227767363) (lf 900812293645844612) (lf 900812293645844612)) (lf 66524279136309) (lf 6913040483) (lf 3309867)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 1958123) (lf 3375457)) (node (lf 127005338427527) (lf 1695949) (lf 132507057856689) (lf 229392)) (node (lf 11745419407) (lf 14698602707) (lf 1720444884832075838) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a2e8c4fb0ba1 0xcec20d4909866a 0x243611b82749217 0xb1c487c5c50bf5) (w 0x244e1f5841c9223 0xb3e16782d50381 0x1c5248ac5910bf5 0x11c421547158ed2)) (q (w 0x24663b986ee922f 0x165c134491b8d8e 0x1c9434f891d8956 0x1bd437b863f0c82) (w 0x18fe19a81610842 0x1d9a48fc7730d2d 0x56c13247678ed2 0x19ec09d81b1058a))) (q (q (w 0x18bc31586310cbe 0x12e2490c0090c52 0x167c30449238b4a 0x146c01c8328924b) (w 0x17542f5840d081e 0x26c082492787f6 0x17ec2c98266820b 0x19043bb869f1253)) (q (w 0x18f637986f70c7a 0x103a320c5990839 0x8b4133492b8b3e 0x17aa497c0d3125b) (w 0x2f400e49318ba6 0x1dcc3b84933816e 0x24de18d8410926b 0x1cd433449398186)))) (q (q (q (w 0x24ee30b89308cd3 0x214249ec47f094d 0x110642e884f0882 0x24fe22284471145) (w 0x24fc45784431181 0x1dc43b987509283 0x17ba4a2c5b11287 0x103a4a3c5d30c2e)) (q (w 0x1dcc37249498182 0x1884483494b8dde 0x1d8436a494d8c36 0x25461598946929f) (w 0x1dc44a9c7730dfd 0x252c204495588f6 0x255e1f5841b1297 0x1d1e32287470b35))) (q (q (w 0x253448186171209 0x1c943a186f492b3 0x257648f868c92b7 0x1b9a4afc4e70b81) (w 0x146c24c46e78ed2 0x258e26f849892c3 0x9324a9c9530ddd 0x5dc25d496584fe)) (q (w 0x12ea4b4c34912cf 0x1c24383496b8692 0x25be1a4842e92db 0x106c4b8c5910bed) (w 0xc5618a840c92e7 0x21a24bac5d30bd9 0x35a4bbc8670886 0x3043db49798ca2))))) (q (q (q (q (w 0x88c0e0497b8f5a 0x22f416788c492fb 0x7ac132497f900a 0x1a5c13241eb83de) (w 0x1a5e116896483df 0x259641a80c11055 0x260645180c1109d 0x16fa4c1c7730e75)) (q (w 0x304460498589ce 0x146c2f9498790ba 0x262e06080fa9313 0x23124c6c2b30be5) (w 0x22fa4c7c8610182 0x1b6a4c8c85b0182 0x6c41be867f0dfa 0x2ec11d82549327))) (q (q (w 0xebc1d88972932b 0x25ce11482ea8763 0x17ba4cbc34b0039 0x18e434049998566) (w 0x1da43a946818362 0x26762d8899b8d1e 0xfe4207499f8d2e 0x268e0ba82789343)) (q (w 0xbaa4cfc27f133d 0xacc09f89a5859e 0x26a611f8274934f 0x7024d5c5970919) (w 0x175c0e049ad8a46 0x26c611b8254935f 0x26ce1bb839d06f1 0x70232ac6390ca9)))) (q (q (q (w 0x1da434749b583a6 0x208444c801c8d1f 0x1bac38486929133 0x26e6204824d136f) (w 0x102438c87430dd1 0x5bc13c49bb891a 0xb5e16b81c0937b 0x16ea375c7090dd5)) (q (w 0xbe44cb49bf8c26 0x48c09281a4932f 0x270e28285f29383 0x1c7a4e2c7570ea9) (w 0x272638989c78ee6 0x9da4e5c5cb0bf5 0x272425549cd8b4e 0x27462ea8454939f))) (q (q (w 0x10224e9c2e304e9 0x19fc0d849d58b32 0x260e4c1877093af 0x14d44ecc5fd0ae6) (w 0x27764c185f893b7 0x6a24efc3bd0ac9 0x10724f0c223027e 0x1bbc3b889e3922a)) (q (w 0x11ec37f87718c8a 0x1f343eb801c93cb 0x1f5e3ee80e101ba 0x49409382770fe9) (w 0x139411481a693cf 0xd3c1a288a493d3 0x27b630d88c493d7 0x31c4f7c0a701f5)))))) (q (q (q (q (q (w 0x27ce18c849c93e3 0x1cc22eec5dd0b51 0x15144a7c37d129e 0x1bce3ab86f293eb) (w 0x27e620d89f78eee 0x1c0c365c7570d95 0x27f623d836513f7 0x1a6a4ffc5d30c11)) (q (w 0x99434dc7770eae 0xb240d84a018bf6 0x1d3c3174a038582 0x281e004867b140b) (w 0x126424e81db0a5d 0xabc15b81c09413 0x2450286d69417 0xc945044a0586fa))) (q (q (w 0x283e1168248941b 0x122a508c74f0dad 0x8dc12b4a138b1e 0x285e11c81c0942b) (w 0x126a50cc5270931 0x8b41324a1b8a4e 0x287e099848c943b 0x29231bc6390c6d)) (q (w 0x8f42d440a58476 0x1bde38486f68c73 0x4cc0c74a218d3e 0x289611e81c09447) (w 0x28062e282c71401 0xe3a513c3eb0835 0x162c2c283b50a4a 0x7542c14a2985f2)))) (q (q (q (w 0x176c0e045838b16 0x288651082689457 0x1b3a2c1c5830381 0xf7423d4a2d8e12) (w 0x18c43178008945f 0x7be32281ee8c5f 0x18c60fe81f705d5 0x16142c5839f0a61)) (q (w 0x17761ff85dc8c8b 0x28c6427830510a9 0x4940be8a2504e9 0x28d611b82529467) (w 0x1a8233ac6430ce9 0x5cc0e04a378c86 0x28ee1eb83649473 0x6c2321c6430d29))) (q (q (w 0x53451a4695940e 0x28f61eb8360940f 0x99233dc67b0361 0x1b5c1be4a3f8b2e) (w 0x290615581c08daf 0x1c143a0c7430e81 0x291618283609487 0x952523ca2d06c1)) (q (w 0x75c12a4a49806e 0x1b363a186cc9497 0x29361eb83dd0f21 0x17ea527c5290935) (w 0x18a40044a518b26 0x1d0c33946298c56 0x19ce510841e8c57 0x28aa529c0c70841))))) (q (q (q (q (w 0x8f414d4a2b8a06 0x295e2e9860a94ab 0x1ee252cc4630f5d 0x8b41344a5b88c6) (w 0x297e192849c94bb 0x64a530c2c70fc5 0x254c23d4a638266 0x104a532c42112a7)) (q (w 0x8fc2d44a67814e 0x11142df4a6987fa 0x11ea536c4b314d7 0x254c5134a6f8dfe) (w 0xcbc45883d71186 0x254c31288fe92a7 0x10fc223862111a6 0x16ec53684b30b7e))) (q (q (w 0x118c3d549538966 0x29c631085ba94db 0x16fa539c4630f8d 0x1dcc3374a75887e) (w 0x29e622385be94ef 0x1eda53dc4470b81 0x29fe2308a7d88d2 0x254a540ca7906ad)) (q (w 0x29ac3ed4a8388c2 0x10b2542ca830966 0xe2c5404a8787f2 0x8b45004a8185f2) (w 0x2a2e23088689513 0x34c546c4611169 0x1df435a86a104da 0x2a2c1168911058e)))) (q (q (q (w 0x254c259815914d6 0x70c51946a1950a 0x108415d8a03018e 0x1dcc3bd86ef121e) (w 0x1c1e38386ff0e12 0x143e28782a50bcd 0x11ec31283d7117d 0xfc4232837c9407)) (q (w 0x1bbc37e841b0db6 0x1bfc38387730cfe 0x21fc40188a31406 0x254c19784611176) (w 0xe9c5358a81150a 0x1a842df844706ae 0x2a3402f82f90966 0x29d44a984b314d6))) (q (q (w 0x118c3e4467f8966 0x29ac383c8c50d43 0x23233fc4b30cfe 0x164420d408d83fe) (w 0x19fe30d867e83ff 0x2142501c4b314e9 0x29ac33f895308c2 0x1bbc513467f8966)) (q (w 0xac452049538ee6 0x2a0606987da9483 0x8dc4348a8594ca 0x494499832f04aa) (w 0xf5c17382f900be 0x22d44518625117e 0x16fc2238a6b1506 0x19fe50184b30cfe))))))) (q (q (q (q (q (q (w 0x19fe33f84b30b75 0x24ce2fb89830ae1 0x126a4aec95d0495 0x1052501c49d0742) (w 0xfe42084a8385fe 0x2a3e3b987129517 0x934548c5970915 0x162c1cf85849527)) (q (w 0x27764ee8570952b 0x2a5e253858f0bfd 0x107c54cc595094d 0x16840e982529537) (w 0x17da54ec1d50bda 0x4044c94a9f8a6a 0x1d5c3bb4aa181fe 0x130c24184ba9547))) (q (q (w 0x2a9e2ac81c0954b 0x292611b8a491469 0x2aa615988f71481 0x6dc11c815504a5) (w 0x17402f82769557 0x2abe1de8562955b 0x2ac629f85411325 0xd8a559c5950955)) (q (w 0x120c25c4ab59236 0x1cfe3ab873e956f 0x9d455cc1fd0309 0x15ca55dc5a7139a) (w 0x2ab455c4abd8e76 0x38c217827704ea 0x9b42cc84229573 0x129a55fc69d0dea)))) (q (q (q (w 0x34c55f4ac18b1e 0x1d5c38b4abf858e 0x2b0e28285ec8e2f 0x106a551caa30e45) (w 0x1d0c3924ac58dea 0x279a563c4ab0e4b 0x2ae655c89e781c6 0x215238fca770e3d)) (q (w 0x2a8253bc86d04fa 0x1dec2fe4085810a 0x2b2e28385e69593 0x2b36299832f097d) (w 0x16fa38cc7430e31 0x168412a4acf8986 0x2b0c2474ad18bde 0x96c12a812b0b42))) (q (q (w 0x2b560be827295a7 0x1d4256bcab3083d 0x2b6e2108ad99232 0x16b256ec3350b5a) (w 0x2b6420e4adf9286 0x2b8e1f58ae18b5a 0x243a572c2d304e5 0xbfc2464ae795be)) (q (w 0x9c402d818295d3 0x1d4c2d6427183fa 0x2bb628d85ec95d7 0x2bbe45f85351171) (w 0x2bc646783351159 0x107c2468a8f0ddd 0x1bbe23f8335060a 0x12ea0fcc1f91369))))) (q (q (q (q (w 0x1d6c2d649b580a6 0x16b2367c6cf0e12 0x3042084a8f95b2 0x12fc2ce860a95e7) (w 0x2bde2d2825295eb 0x182a57cc3f915e5 0x18dc0044afb83f6 0x2bf603683668c6f)) (q (w 0x1f8a57fc18104ed 0xb5a580c87301a6 0x54412b42d785b2 0x2c16299860a9607) (w 0x9da583c20104e5 0x2c2611b890d03fa 0x12a2585c5d70382 0xd341bc4b0d88fe))) (q (q (w 0x292e5258256961f 0x3a239fc73f0ea9 0x9e2006c00d0016 0x17f43aac1590576) (w 0x2c4e29a85709623 0x12aa58ac2970b51 0x2c6619a8b1788fe 0x17ca4fbc9f70839)) (q (w 0xb4c4864b1b83b6 0x2c7e515860a963b 0x2c863d0821711fd 0x2c8e3c98217117d) (w 0x2c9645682170f21 0x17f2593c05b04e5 0x1d5c3914aa39546 0x1d5e12e89e68e47)))) (q (q (q (w 0x2ca615a82ad0381 0xae60d981bd0571 0x12da595c5a10c15 0x14cc25f4b2d8906) (w 0x2cc60198410965f 0x212232ec6b50cb9 0x21d2599c85d0502 0x2ccc59ac28304fa)) (q (w 0x18342a98a2a9667 0x284435c4b378c1e 0x2ce61888a1186fa 0x2cee3f380d310ed) (w 0x2cf62f5859d093d 0x2cfe3f080d310dd 0x9c202bc0570119 0x140c2ef408d824a))) (q (q (w 0x159627f856484e3 0xd6a2afc4ff0abd 0x13fc2b0435b85f2 0xd5617c83548ac3) (w 0x12121acc2f906b1 0xbe41ab448585fa 0x100e17d840286af 0xc9a196c2f70659)) (q (w 0xbdc194432785ee 0xcae17b832a8653 0x61a0c1c1250305 0x4940c24187824a) (w 0x158e27f8562830b 0x14ba296c4fd0a59 0x13f4298452f89fa 0x55609181548a63)))))) (q (q (q (q (q (w 0x55a0a9c12302a5 0x13fc4ef41578246 0x277e21c8af88bbf 0x2aba0fcc12303f1) (w 0x13d428a4aaf89fe 0x146627a85188a2b 0x5a228bc4f50a2d 0x4740b64169823a)) (q (w 0x5ae08e816a82db 0xc4a1fbc2f307ed 0xbbc188431385de 0xcfe178833e8623) (w 0x151a1a0c2f10681 0xbbc187454789ee 0x152627b8548861f 0x12022a2c4f70a89))) (q (q (w 0x46c09d448189f2 0x4f608d813c8277 0x2a7257cc43b0b7d 0x6e45144a9d856e) (w 0x28a60df8aaa8373 0x2ac2493c38d124d 0x48c4d34aab89ee 0x2ac612e8ab8934f)) (q (w 0x22490c11b1241 0x18b400446358c6a 0x2631980088c5b 0x6c2017c63b005d) (w 0x19e40d846338cee 0x6c633e81b08c77 0x74233bc68303a1 0x1a1c0fa41d18d0a)))) (q (q (q (w 0xa46352829083eb 0xdf233cc6d306f9 0x1b641be467d8daa 0x1a1636d837c8d07) (w 0xeca1bec6dd06f9 0x1b8c1fb43b38dbe 0x1a1e388848087ef 0x1202352c70f0901)) (q (w 0x1d242cd44818e1a 0x1b563a6859a8da7 0x17422cdc74b0b35 0x1dcc1d945d18ec6) (w 0xa463b482908767 0x7d2369c7690da5 0x1c2432d41f58e86 0x196635a86588cb7))) (q (q (w 0x742325c6b50c95 0x1d7c31941d18d6a 0x19e63af86788c67 0x18b2240c75f0901) (w 0x1d8431d462d8ec2 0x19f63b0867c8c77 0x1982327c74f0c9d 0x1d3c33346618e9e)) (q (w 0x1ad63a786b88ccf 0x1aea35cc74f0d85 0x1cd400446bb8e6a 0x6c639a81b08013) (w 0x1af2341c7350d05 0x1bf431a46bd8dfa 0x1a1637e86848c6b 0x1922358c6b30d61))))) (q (q (q (q (w 0x1acc32b46498d66 0x19b6359866c8caf 0x1a2a356c6b30d59 0x1acc351468b8d66) (w 0xe1e1c3801c8d47 0x7217dc2fb0039 0x1fe400e42f785ee 0x1b0e448801c8d67)) (q (w 0x72176c2ed0039 0xbf400e42f985f2 0xe061c0801c85fb 0x721c6c38d0039) (w 0x222400e46d99062 0x1b7643e801c8db7 0x7236fc8810039 0x228400e46e3913a))) (q (q (w 0x1c2644a801c8dfb 0x72386c8850039 0x223400e470f90ca 0x1cd6426801c8e23) (w 0x723a1c78f0039 0x6c1c7401d8f66 0x1d263fe838e8037 0xe3a008c011071d)) (q (w 0x20643a44017802e 0x12160948484871f 0x1b0a359c1190d65 0x1fec17646c3902e) (w 0xbf609482fc85db 0x1a92343c1210d0d 0x48424046a58242 0x1b663f686d88903)))) (q (q (q (w 0x1b7236dc80d0db5 0x201436f46dd9002 0x1b8e41286e28dbf 0x1c2237ec8290df9) (w 0x20243864709903a 0x1c3e3fa870e8e1b 0x1cd2388c8110e21 0x1e143a147358fe2)) (q (w 0x763d4801c8e87 0x249a3a4ca3304f1 0x4cc549474b8706 0x1d3e099848e8e9b) (w 0x1d7e09989ab0491 0x1d86118822f0d29 0x1d8e128824b0262 0x95c525803102a9))) (q (q (w 0x1a3c38a875e8ed3 0x5c00d88988ebf 0xbda3b9c8f30022 0x22623c2c0df01b6) (w 0x9223c7c0df01b6 0x1dac32187171522 0x4cc28385e70ede 0x1dae51b82668e2f)) (q (w 0x2c44586476f8efa 0x7742f747b38a6a 0x24ba3fec52d0ff3 0x92a40bc2c704fe) (w 0x8b440cc5af1336 0xb5c13a483184fe 0x2e405f86d8909b 0x7241cc899290cb)))))))) (q (q (q (q (q (q (q (w 0x21f6245848d09ea 0x2206427833510ad 0x10841f983370c5d 0x14d442b4885883a) (w 0xbe41bb488990b6 0x223606d80df0f0a 0xbea448c14504ad 0x17aa44ac9cd02ea)) (q (w 0xff417b47fd8ffa 0x1ff244ec4151292 0x45a450c40d0742 0x45c0438113010a) (w 0x8b44ae892e810b 0x37c06d86d8924f 0x37c06d873492bb 0x1cfe39f85749467))) (q (q (w 0x163c34887190915 0x141c09987170492 0x2ae617f84129527 0x1c5e38b85931525) (w 0x8e4549c03704a5 0x1adc1874a299452 0xfbc1f68a049623 0x2d061eb8366940b)) (q (w 0x17cc2f781d5135d 0x2d0e21b85bc935f 0x5525a2c5d30c19 0x94c12a803703b6) (w 0x2d1e2f985ef0b42 0x28a611c8a2904a9 0x2d261e683d506f9 0x2c325a5c59f085d)))) (q (q (q (w 0x170c2f74b4d82c2 0x13dc2b84b4f8bf6 0x46c0c74b5189ea 0x115c1be4b53823a) (w 0x1a14396851896ab 0x2d5e05384088a33 0x17ba5acc50512e9 0x14d45864b5b8bae)) (q (w 0x2d7e0b084aa96bb 0x245a5b0c2c70bf9 0x174c2f74b638686 0x2d9e061840e96cb) (w 0x9a25b4c59304c9 0x5c37e4b6b82be 0x2d125b6c8fb0022 0x14142b74b6f8c2e))) (q (q (w 0x11fc29a84a696e3 0xb0616085fa96e7 0x46c090848b1015 0x226c283848896eb) (w 0x2dde17782f5110e 0x13d427d85e711e9 0x2dee053840e96f3 0x17e25bec435081d)) (q (w 0x17f22fcc1e503ce 0x25d25bfc1e503ce 0x1cac28b4b818c2e 0x7245c1c4f50cf2) (w 0x78c5b485f8970b 0x18cc34445f983ca 0xac247421b8436 0xf7c33c86e08d13))))) (q (q (q (q (w 0x1b861a4842a87bf 0x1afa5b4c1c90a2d 0xbbc015830f0c6e 0x2e2630a89fe970f) (w 0x2d125c5c4f90915 0x7941324b8d8c2a 0x47408d8192971f 0x2e4e02584aa9723)) (q (w 0x2e560f381e31619 0x122c5cbc7190eb1 0x1f1a5ccc47f0b66 0xacc4d84b9b8566) (w 0x2e4e0248b92973b 0x12225cfc393061d 0x4d43444ba188fe 0x2e8e1e486d68d13))) (q (q (w 0x28d25d2c2b312e9 0x188c4394ba78566 0xe6c2474ba990ee 0x188c4494bab872e) (w 0xfe45be4bad9136 0x2e161cd8b8496fb 0x13d45b486810e5d 0x13ec27b85f6975f)) (q (w 0x185c31189009763 0x23fc30e89069767 0xe6c2444bb39766 0x2ede2a5860e976b) (w 0x132c5dcc349096d 0x14142f54bbb8a96 0x11ec1d585f6977b 0x2e2e27a8b8a977f)))) (q (q (q (w 0x2f0628981c70bcd 0x2f025e1c03b05ed 0x5525e0c5131426 0xa40c94bc58a46) (w 0xfe421a896e978f 0x2f2e516875a9793 0x2aa615988251551 0x17ea5e6c54b0979)) (q (w 0x48c5e14bcf8576 0x1cce39985449787 0x1d6223ec47d0919 0x2f4e2d98bd18e4a) (w 0x2f5615b852312e9 0xbe25ebca290381 0x1ae436b4bd98036 0x153c0be84b897b7))) (q (q (w 0x4400b870c97bb 0xbaa466c8cd0036 0x27ec1b34bdf85a2 0x168c25b49fb88f6) (w 0x132c1a4854b0866 0x2342ce861097c3 0x152c5e68be1096e 0x39c2174bcd8692)) (q (w 0x282c5eb4be18696 0x18741678b3697af 0x8841678b1e966f 0x2f3258fc61d044e) (w 0x24942154bcd8996 0x2d341d684aa924b 0x2a525f1c16108fe 0x2c7c5f2c4cb0a96)))))) (q (q (q (q (q (w 0x1b825f3c61d0a96 0x17da370c43507f2 0xaec1754be98a66 0xf8c3b94beb853a) (w 0x2ec2074bed87c2 0x2fc62eb85ec97df 0x2f0a5f9c5230bd9 0x28dc3944bf5802e)) (q (w 0x15344f584bc97ef 0x7be0f7866e93d7 0x23ee47d801b16d9 0x2db61fc8437081d) (w 0x7025fcc3bd0c21 0x94a5fdc2270442 0xb3a5fec1270246 0x168412b4bd597aa))) (q (q (w 0x3006230887697ff 0x2f62601c7150911 0x1c225ecc3430696 0x3016477801b002e) (w 0xdda603c3490861 0x60a604c9b3065a 0x302e25d84b70402 0x30361bc89b307cd)) (q (w 0xdc2242c5010909 0xdc2280c3790066 0x2a4c12a4c0f865a 0x304610285609527) (w 0xbea609cb4513fe 0x17142fb4c158802 0x30662a9860a982f 0x16e260dc5211261)))) (q (q (q (w 0xee42b145b98c32 0x307e1e4847a983b 0x129a610c16704d1 0x308e23d83ab0752) (w 0x21ea612c7310a8d 0x309e17882ef06c2 0x10aa614c16f04e5 0x27142d64c2b88de)) (q (w 0x19fc25c4c2d8e06 0x10fc2de4c2f896e 0x30ce4b6875a9863 0x55261ac0c104a9) (w 0x18942e04c378632 0x30ee1ec847a9873 0x30f60ac80c704f1 0x24ce29a85c51265))) (q (q (w 0x277628385c513b9 0x2c7a61fc51b0bd5 0xc141b14c418a96 0x26d602889b49887) (w 0x16f2622c51d0b19 0xcd44fe4c478c36 0x312e23488449893 0x16f43108c4d8f56)) (q (w 0x314631085bc989f 0x122461181371705 0x1c544e3896d091a 0x16b43a987510eb6) (w 0x132c41c883b08fe 0xbfc2b3882f0632 0x3156616847a98a7 0x314c4198c5787b2))))) (q (q (q (q (w 0x119c234845b081a 0x3152629c7ab0f0e 0x316e4208c5987ba 0x17ba629c78718a6) (w 0x11a413a884505ba 0x1d4448c841d018e 0xfa41fc88370b5a 0x1eac629859f0b4e)) (q (w 0x3176619847a98a7 0x211462fc62318b5 0x1e1c3d58c5308d2 0xb7417185ee98a7) (w 0x246420e80c704ea 0x16b42348751108a 0xfa42d3859f0f56 0x2e02630c3f9106e))) (q (q (w 0x154c59482eb0afa 0x20fc625857d94ae 0x8f42c14c638fda 0x9e40bd8533078e) (w 0x21942fb847b04ea 0x103c49a896d01d6 0x20fc2d687510eb6 0x318463188470fda)) (q (w 0x9e22c1c7ab18a6 0x21945948c5382f6 0x20fc20785ef01d6 0x21142c185c30fda) (w 0x316c3d58c6108d2 0x1c8c5ae45838f0e 0x5640c087771076 0x9dc2fd88411072)))) (q (q (q (w 0x16842e185230a52 0x17bc2f980eb10ca 0x211c2348845081e 0xb4416682d30382) (w 0x20fc2c182bb05ba 0x20b43d58c610fda 0x160e627884304fe 0x160c6258c5f0f0d)) (q (w 0x160e62788430f56 0x20d241fc61714ad 0x160e2c18b5d94da 0x16f2627c3d718a9) (w 0x27342174c5b8c3e 0x1cc17d4c5f81c6 0x318e26d85be98c3 0xd62632c30513f5))) (q (q (w 0x31a62168c678776 0x244a635c5350bf9 0x1d442d64c6d81a6 0x31c6231883498df) (w 0x954639c5a71291 0x2d7463bc0c118eb 0x20ac15985831056 0xb9c12d45838b06)) (q (w 0x11a43d54c798076 0x160e2c18c4c98f7 0x14ba61bc31b186d 0x110c5ae43a38746) (w 0x1adc1884c7d8b06 0x292c0aa4c7f8c52 0x104a641c2571903 0x17342fd4c8587f6))))))) (q (q (q (q (q (q (w 0x32266278842990f 0x1e1a645c44516b9 0x20cc645884318ae 0x24222c1c58318fa) (w 0x271c0ac8ab39566 0x31c3a882791232 0x2b9c56e85ad0576 0x53424d4c7d866a)) (q (w 0x3dc12d4c8d8a3e 0x185c2e985ed0926 0x34c48c8912991f 0x324e26485ba9923) (w 0x242429a86f71591 0x3256241849a9593 0x126264bc4d50b75 0x2c1a64cc4c30906))) (q (q (w 0xfe42174b07840a 0x32760c08aa49937 0x2c9e11b8b271219 0x15f264fc61f192d) (w 0xcd42104ca197aa 0x2cae5958ae49947 0x612652c17d0ab2 0x120c6174ca780b6)) (q (w 0x130c2dd4ca98986 0x32b629d85f69957 0xb7416889ad0be5 0x7345c149ad859a) (w 0xbaa658c48d195f 0xec41d94cb383aa 0x24d448c853b0662 0xece4ad84a68763)))) (q (q (q (w 0x256c2554cb58842 0x9cc06381590842 0x260c2b74cb784ea 0x32e629a8a9f1307) (w 0x26ea65dc3f90819 0x186c3064cbd860a 0x24644e38a9a997f 0x330636383649537)) (q (w 0x122a661c0e71935 0x47c1324cc588fe 0x2b642d84cc7823a 0x332648f875095b3) (w 0x332e2068039081d 0x96c12a823b1785 0x20ba667c413199b 0x1324271888b16be))) (q (q (w 0xbc41b083d71126 0x1c9436682f505de 0x107c06987d499a3 0x106a3eac2f305e2) (w 0x14cc6544cd39232 0x29142fe888719ab 0x2b24366877b1116 0x335e310889a9593)) (q (w 0x183a66cc9b70495 0x334c3a84cdb8aa6 0x16c266ec5b11106 0xbc41b04cdf8ea2) (w 0xbc451e4ce185de 0x2e5c2444ce385de 0xd1425b4ce58b5e 0x96a673c557068b))))) (q (q (q (q (w 0x152c3044ce9828e 0x33b65e5836299d7 0x1e32677c0af0495 0x33866708cf187b2) (w 0x107a679c27f0b61 0xbc41b14cf595b2 0xbbc50f4cf785de 0x1d4c2d74cf985ea)) (q (w 0x54a67ec71519f7 0xc6420a4cff83b6 0x10e43ea88829a03 0x1e323eac7511232) (w 0x34161b18d0380da 0x21fc683c4630f61 0x3ea3eac7d51a13 0x155c25f4d0b80fa))) (q (q (w 0xbd41788b5e9a1b 0x34465e585b49a1f 0x303a689c3190821 0xad42f64c0f8a02) (w 0x345e29485d31a2b 0x222a3b5c76b0df1 0x170c3a34d19899e 0x1c7268dc2f505e6)) (q (w 0xeec2174d1d8c86 0xbc420f4d1f885a 0x10dc2164d2185e6 0x1d1c346824a9a47) (w 0x10bc1dd84769a4b 0x3142694c42d1a4f 0x11146284d2b887e 0x34be1a789169a5b)))) (q (q (q (w 0x343a698c61b1861 0x27264178b771392 0x34ce215805d0859 0x138427389c91125) (w 0x14b61d0852c9393 0x34d61fc84371a65 0x129a69bc65b0d3d 0xc9c24e4d399546)) (q (w 0x10ba50dca1b1a77 0x14ac0a94d3d80b6 0x21ec6688ac48a57 0x2b1617982f1099e) (w 0x1832668c4611135 0x2722608c6091822 0x33c41b049c989b6 0x1bd43668ce099e3))) (q (q (w 0x2a7c2e28cd69a7f 0x350e22389849a83 0x69a367c6cf19c5 0x30420a4d4580e2) (w 0xc526a4c4431a8f 0x16c26a5c3f9086a 0xa9c1254d4d9992 0x3386670887a9a9f)) (q (w 0x129a6a8c5510c1d 0x99a6a9c5af17a2 0x92a69bc1131a6e 0x2f2c67b4d55845a) (w 0xa9c3d84bcb8b66 0x8b413f8d4e99ef 0x3566114858c9aaf 0x16ca680c0c11a01)))))) (q (q (q (q (q (w 0x1f41bd4d5b8502 0x146c5f84d5d89ca 0x357e1fe8d1297e3 0x16b26b0c4830939) (w 0x33b617782f119da 0x183a66cccd90811 0xdca6b1c3b70772 0xd2425e4d6580f2)) (q (w 0x35a63928b729acf 0x13246b5cd0f1115 0x35be1ff8d329adb 0x34626b8c0b905d9) (w 0x13442df49c99392 0x35ce3668ce29a33 0x133c6b5cd6b105d 0x1c946b9887b09ce))) (q (q (w 0x111c2de4d7390c6 0x10fc56288829aeb 0x159c43184ed0b7a 0x309a562c1891aea) (w 0x222c6878727145a 0xf5c4318ac50986 0x220a562cd7510f6 0x222c687cc311212)) (q (w 0x21ec562882f09a2 0xbcc6b986f51aea 0x32a45bb4ac58b76 0x35042fb888b0a66) (w 0x1bc437b87150ef6 0x171417982f10836 0x188444d861b113e 0xf5c5644d41958a)))) (q (q (q (w 0x21ec43f86f50dee 0xbc422384450836 0x246c6134ac985e6 0x21ec1eb89091237) (w 0x130c6b54d7385e6 0x1c544e38b7709ba 0x29d461386c90d8e 0x17846a0888310c6)) (q (w 0x35044418af914eb 0x17844318a751392 0x10ec4e485be94eb 0x178453a83d710f6) (w 0x10ee6a0888310c6 0x17f24e4c40112dd 0x10ec66b4a7592aa 0x2fc6b8443b958a))) (q (q (w 0x13843128a7a958b 0x2dde21d889315f3 0x35b439386f71a1d 0x138c264882f1116) (w 0x218c17986250b82 0x2ddc43d843b1126 0x309e31285ba8877 0x10fc4418d3f0835)) (q (w 0x21ec17982f10876 0xf842c5443b96ee 0x193e32786a896ef 0x10c403983b706e5) (w 0x110c6704cd781c2 0x1c403b82ec9a1f 0x34865478d209a7f 0x33c2680c4431a01))))) (q (q (q (q (w 0x21ec2d6875b145a 0x225c17782f11a02 0x1f544a44cf18876 0x4ac06082570b4e) (w 0xbd43a98715091a 0x16b4678888705de 0x21fc21d889710c6 0x20c2678c89b08c2)) (q (w 0x33c442580a719ee 0x10ec44b889b10c6 0x268420d888299ef 0x1d4448c82f305e2) (w 0x118443f8cf70b5e 0x218c678884b04fe 0x343c21d88971136 0x21fc2d7875b145a))) (q (q (w 0x33c4425827f08c2 0x10ec44b889b10c6 0x33de231887e99e3 0xbc4547ca8f0835) (w 0x10ec44b8d0f85e6 0xbd41778c029a83 0x33cc4314c038a0a 0x300c3a9843b112e)) (q (w 0x118c4d0887e9807 0xa7441887b1014e 0x16bc3ea8d411106 0x218c21d889704fe) (w 0x16bc3a88d1b0be2 0x8b421d889704fe 0x1f56601886319e2 0x3044d0c4391341)))) (q (q (q (w 0x212c6b5cd091807 0x350444188870faa 0x2eb44c6884a8fab 0x10ec44b886304fe) (w 0x1f54449851b0bc2 0x35ac441498d99e2 0x2eb42f54d6b9a82 0x35ac425822d1a36)) (q (w 0x10ec44b85b10ea2 0x224c28d85e110c6 0x218e4c68cf10faa 0x34244c6c3191975) (w 0x218c367887b087a 0x220c3ea843b112e 0xffc216443b9a82 0x224c28d8cd08fab))) (q (q (w 0x168c24c48638d9e 0x33c665d8d08975b 0x126268dc23f04ed 0x33fe2d1849d19fe) (w 0x33de3d88d4719ed 0xbbc17880af12ad 0x212c3d88cf11106 0x2f2c43d495799ee)) (q (w 0xbb441780730506 0x105405c80bf1a7e 0x21fc67b884b00c6 0xdec43d495792ae) (w 0x1e3423d83c707b2 0x106c48c86ff12ae 0x33c444182f305e2 0x255e05c8d5e8f1b))))))))) (q (q (q (q (q (q (q (q (w 0x1e363c685bf112d 0x17c5e5c2e304f1 0x10bc21683bb06b2 0x34e2678c43b01c6) (w 0xaec301889f0a6a 0x169c55682750862 0x220c0718cf11576 0x136c449888b1ae6)) (q (w 0x135426e8acf0b7a 0x10ec17a87fb05e2 0x2d5c07d4cf18f1a 0x33b43a980630dce) (w 0x21fc17782f30b5a 0x38c67888971976 0xdb462f4b578876 0x12ac053815901f6))) (q (q (w 0x1d4437389c70812 0xbcc17885ad0ea6 0x10ec07182f505de 0xbb21b6c4c51116) (w 0x255c2088be1017e 0x21ec1b6887f07f2 0x225c3c6843b16ae 0xb4c44f436d99e2)) (q (w 0x129c0ac853504f2 0x16bc3a889c70956 0x10ec17a82f10506 0x3ec0398aba96af) (w 0x2d5c42580c115e6 0x222c417843b0ff6 0x212c1418cf495e7 0x2fc68985a71606)))) (q (q (q (w 0x2bcc06380df05da 0x10ec17982f112ae 0x137c417836d1106 0x1e3426b8893098a) (w 0xdb66848cf1112e 0x225a579c6cf10f5 0x33b25abc87b0d9e 0x224c26c882f1a06)) (q (w 0xdb443d878d16ae 0x224a1b6ccf1112e 0x3c41b6478d95e6 0x2d5e30d85ba95e7) (w 0x223c3fd82d70e91 0x2c744254ced8876 0x13143c64cf18506 0x50c24e478d8982))) (q (q (w 0x226c4b0889299eb 0x21fc43d84610d9e 0x33741b68439087a 0x1e3424182f305e2) (w 0x2bcc67a8cec8d9f 0x33c436749618906 0x10ec3c68961105e 0x76c24e46cf95e6)) (q (w 0x225c2618c9919da 0x1b3e2418af30d9e 0x1d2444982bb1591 0x16ec61781db0af2) (w 0x130c64c849d1106 0x2bcc1b6888f087e 0x1b3c44f84830876 0x21fc431887a8d9f))))) (q (q (q (q (w 0x343c4418439087a 0x1264367889706da 0x1b3c44b878d0906 0x146c30a85ea8d9f) (w 0x343c441478d8ba6 0x218e683887f0872 0x223e17982f10835 0x3342431c86306d9)) (q (w 0x35cc4494961993e 0x1114441887f12c2 0x218c44b843f088e 0xdb61b686cf1116) (w 0xbc46718cd30d8d 0x184c2de46cf85e6 0x218e6b486f48c27 0x227c267841b1116))) (q (q (w 0xbc466886130b7e 0x1b3c43d888705e6 0x2b2630d8aae92c3 0x1b3c43d844712c1) (w 0x352467c884a8d9f 0x1c844c28715105e 0x221c1788b731ae6 0x21fc2228c47113e)) (q (w 0x106a4b0c36d0d9e 0x133c43d83d71236 0x21fc53589611116 0xdb417982f10d9e) (w 0x1b3c54788968d9f 0x27a2367c2f305e2 0x11142de491b80fa 0x2a3e5de848892c3)))) (q (q (q (w 0x21fc230889b0ba6 0xbd4177861912c2 0x91436946198e26 0x28542f5884b0b86) (w 0x29c44d85050256 0x10242308489091a 0xbbc179896110fe 0x32da579c43b05ea)) (q (w 0x171415d86d30456 0x2bcc30f889b121e 0x106c37886f70ef6 0x1b943898619113e) (w 0x10ec17a82f305e2 0x186617982f119a6 0x16ea579c4c91871 0x21fc6688bbd8c3e))) (q (q (w 0x186444584c914d6 0x1b3c4498d0f112e 0x32ea1b6c36d110e 0xdb61b688830872) (w 0x16b230cc2d304f1 0xa0c67e46cf97a2 0xdb61b68d08996f 0x95a65dc17704ed)) (q (w 0xe407d4cd18182 0x14c62f40338066 0xe0c23b4cd380a2 0x1ec623487b099bb) (w 0x29aa671c3fd081d 0x18944b04ced89c6 0x334c1b4807e99e3 0x2e721b4c03301f6)))))) (q (q (q (q (q (w 0xd2c6704cf58182 0xfe421789a1158a 0x28b444788830872 0x16b43a8875b1232) (w 0x32ce659897499c3 0x226c6708d2d112d 0x31c69047b18f62 0x10ec3d880e31106)) (q (w 0x224c6b9888a99c3 0x38c4418ced09a2 0x1fec3d887850636 0x225c21d8a6b06da) (w 0x28b4682488b99c2 0x222c4178cf90e36 0x221c43d8a151096 0x2f0c56283250636))) (q (q (w 0x1ec406f80db0f0a 0x10ec17787fb05e2 0x13245de436d86da 0xdb61b68d088f63) (w 0x95a3fdc44718c5 0x54a43dc147016e 0xe8419641d983b2 0x9a2445c3710a02)) (q (w 0x6c36f48938c82 0x22f645e80170022 0x285605b80bd0dbd 0x10c421683531829) (w 0x51c11c8252958b 0x25f610e897c982b 0x318e0b9821f034d 0x338615f82c51325)))) (q (q (q (w 0x5a2676c03b02a5 0x33de25384ab03da 0x18da67cc48312cd 0x29267ec0ab0162) (w 0x99a05dc3fd0176 0xa4c0e04d038c82 0x34162f785eb03ba 0x301647780111809)) (q (w 0x9e402ac0550115 0x1d84125405780ae 0x30ae1ff8c2a8ec3 0x4ea67cc4c719f1) (w 0x18d433080d516d6 0x107a09dc9d70cf6 0x28dc48c8269009a 0x198606a875d0ea2))) (q (q (w 0x1e9a683c2e71361 0x343e4118d0988d2 0xfac3774d218c42 0x2c644ad84208ddf) (w 0x2643594d39866a 0x34e44074d3f84aa 0x47427384d10ffe 0x351e05e8b029a83)) (q (w 0x8dc06f80db0d66 0x357e07b8c509a93 0xb44505823704aa 0x2e726b4c119102a) (w 0x243431085bd01da 0xb446144d699ad2 0x47419a84aa9853 0x35a46874d6b8242))))) (q (q (q (q (w 0x35b6071842e9ad3 0x12a26b8c0730d65 0x35d64078d738a6a 0x22426bbc0c10825) (w 0xc1424648918186 0x34fa6bcc1210236 0x134c6ba4d3f9526 0x1c544e38d790ffe)) (q (w 0x4742d687530ea2 0x1d642d74d758242 0x2f442544d7b8c56 0x1aca6bec5af17a3) (w 0x1aca6bfc0df01b6 0x16b26c0c0b7017a 0x24e25e8c53517a2 0x2b8c40149398886))) (q (q (w 0x47469c87ff1272 0x9cc0be880f1afe 0x201c6a4880b05a2 0x207c58480c701c6) (w 0x2b826a4c2371ad2 0x201c0638d4907d2 0x35a440f8b0901c6 0x2ade0be8ab69a93)) (q (w 0x360e0be82d104e5 0x290411b80df1a7d 0x34fe08c8d49102a 0x200c6a4c4630f4d) (w 0x2b9c4118cf51b0b 0x2c74413890d0576 0x34fe6b4881f1a7e 0x203a4b8c9710839)))) (q (q (q (w 0x4741978349162e 0x1ffc270881a9ad3 0x4742548d6b0a6a 0x169c12b4d878242) (w 0x16cc66482689b13 0x1aca664c11f023a 0x362e00880170036 0x262a6a0cd410b75)) (q (w 0xd944018063088a 0x31c3938a2d148a 0x350458c833507ae 0x1ffc405880f1036) (w 0x139c26e84d109c6 0x16ec6188807023a 0x29160a68a4e9317 0x13844078d6b0ffd))) (q (q (w 0x7ec5eb4d418992 0x174c3058c47191e 0xb1c1758827153a 0x16ec40a81190576) (w 0x34fc3f987cb0566 0x258440141fb9316 0x9b434f86f71226 0x4743e580d303f6)) (q (w 0x7ee69f87f3023e 0x7ee0fd8c31100d 0x262e1fc84351a25 0x207a54ec54b14ad) (w 0x323e0fd8bd78b62 0x2d4c10582b305d5 0x28dc66382bb0cea 0x34fc3f98c8f0eba))))))) (q (q (q (q (q (q (w 0x363616387ca96a7 0x2e926c7cd3f0fe6 0x48408d848b0a0a 0x363c41387530e2a) (w 0x28dc69f87f3198e 0x25f26c7cc8f0eba 0x202c15982eb182a 0xaec5a987eb1b1e)) (q (w 0x323c3ae8a37198e 0x34fc3f988150232 0x1f2c1638b4e96a7 0xacc2d68751126a) (w 0x7ec40f8d3f0fe6 0x345c4be89a4969f 0x25d42828b75182a 0x1d4c38a8b4f104e))) (q (q (w 0xa043f582b30b5a 0x4640fd881f16a6 0x7ee69f87f3102a 0x2696282829d0be1) (w 0x96c12a813f142d 0x1aca50bc8150232 0x185c0fd4b4f8802 0x323e2418bb896a7)) (q (w 0x188440d8bd1103d 0x2f46090811d0c46 0x285a6c7c62103f5 0x285e0b981791b02) (w 0x200c1a98a27100d 0x95419780c11b02 0x17c26c0c923097a 0x30412a8d918b42)))) (q (q (q (w 0x2dd46bc85051006 0x134c26387ff1016 0xa043f58a171b02 0xfda50bcd3f0fe6) (w 0x363466343f78d06 0x1c542998a17198f 0xacc3a889190ea6 0x207c2d6875d146e)) (q (w 0x209c5e8880f1b1e 0x7ec69f87f316a6 0x15cc1ee878283f7 0x2d843e547838416) (w 0x16b43a8893503f6 0x2d4c4138d8f103e 0x12a20fdcd3f0fe6 0xe8419347cb9546))) (q (q (w 0x2a8e2cf8432942f 0x2a7a0fdc1fb1a1d 0x186c4134b538b8a 0x48408e8d729a7f) (w 0x35e63788a269ae7 0x360603b80710d65 0x5a4fec3d913f9 0x2e5c5ba4d8f8782)) (q (w 0x141c5ba4b978b5e 0x152c3224d939016 0xaac60a4d958c3a 0xfde22583f69b2f) (w 0x1e9a225c94f0a8d 0x29c127894f854e 0x7ec3f7811b023e 0x202c57484109b33))))) (q (q (q (q (w 0x46c3ff84431a26 0x1a3c6cc87150242 0x11142074d9b9006 0x367e3478d991b3b) (w 0x31526d0c96d08f5 0x2d432686790792 0x207c2f3839b08d2 0x1c002824f1b3e)) (q (w 0x200c40987f70236 0x366c1f887670d1e 0x7ec3f786d307d2 0xd5a62ac11f0242) (w 0x35aa6cdc4b9077a 0x253c62a4d9f8d9e 0x92262ac1fb0fde 0x141c40d494f929e))) (q (q (w 0x104a6d1c80b16ea 0x131c6d14da58632 0x15445bb4da7899a 0x209c30d896096ef) (w 0x46c4a74da98b8a 0x1a3c0fd87ef023e 0x1dc0a081a89b57 0x5bc4be86b30382)) (q (w 0x9e411f823d02ea 0xb4c40a811904ea 0x2ddc1ad83769b5b 0x206c3ff861d0886) (w 0x5244078d931b3e 0x69c0d481770076 0x35fc03b80df082e 0xe8c01e4daf9b5a)))) (q (q (q (w 0x364c19281490942 0x36bc11482231036 0x36646d68d7f00ee 0xa0c13f87eb0fe6) (w 0x17840fd87ef1b56 0x207c38a85c5104e 0x1a3c4018c551b52 0x139426f8da28747)) (q (w 0x369c4078d9f0ffe 0x1fbc6d582830fd6 0x36a440f871503f6 0xe8e1d1880318aa) (w 0x1fca2dccd410b71 0xe8c5754c5584d2 0x203c6c38d3e95d7 0xfa42074d3f899e))) (q (q (w 0x366441385c50e8e 0x1c7438986430c36 0x35ac40784c31b26 0x25845358d3f0ffe) (w 0xe8c3908121023e 0x200c575881f088a 0x35062648a6a9a7f 0x35044078d871871)) (q (w 0x34fc40d85b9104e 0x207c1d18721088a 0x9ca1d1c80315d6 0x11841d145b9847a) (w 0x2bae14e89c28747 0x266e2d8899b0499 0xaa418886bb0d55 0x30e605787a68d77)))))) (q (q (q (q (q (w 0x2a0a69fc4450b81 0x34b44014d6b814e 0x35fe1d188231a92 0x2f5a6c3c5531651) (w 0x193c05a4d939afe 0x6b400380050552 0x3524002c10b035e 0x190c124824d0746)) (q (w 0x46c08f8d930eba 0x11b20d7c1fb0fde 0x2254206464f872a 0xed41ad800b01be) (w 0x255c26f837706f6 0x1ffc221807d0632 0x105c08c84a31b3e 0xa0c3f58d491006))) (q (q (w 0x207c0d7827f0fe6 0x364e0fd87ef1afe 0xd344f981490d65 0x131c241844312ae) (w 0x351411e897c9b33 0xef46cc8357155a 0x120c0bb84c70972 0x366640a811919f2)) (q (w 0x105c6cc8d93101d 0xa0c3f58d491006 0x207c0d7827f0fe6 0x35260fd87ef1afe) (w 0x209c6c9c2d3107d 0x4742548d730a66 0x32945944d998242 0x46430b82d31702)))) (q (q (q (w 0x2b344b84d9f902a 0x9cc06385a50842 0x170c2f84da384f2 0xaec16885fb1652) (w 0x5dc6cf88271b46 0x2dd42828d99101e 0x1c5448c89c7126a 0x35242d687530ea2)) (q (w 0xa0c3f588150232 0x1fbc0d7827f0fe6 0x207c1d1882303f6 0x346c3594d9f9afe) (w 0x69c6a2807701de 0x346e11484cd02ee 0x308c1cc845b1705 0x271c4b68b75091a))) (q (q (w 0x1d4c3a8875b0e2a 0x202c68d880f0b5a 0x367c40d87a71a92 0xa0c13f87eb0fe6) (w 0xe8c6bf881f035e 0x1fdc0d681210236 0x10ba0d6c1fb0fde 0x348461841af86d2)) (q (w 0x9321b4c1ad100e 0x20546c543a39872 0x2f5e1b48bd69a43 0x315606380e318a9) (w 0x3526347875317ad 0x1c541278aeb16e9 0x47c39487210c86 0x35fe0fd87ef0236))))) (q (q (q (q (w 0x35a4407817718bd 0x29c2438d7f1b32 0x201c071807d01f6 0x120c4b44d7f835a) (w 0x1e0c5f585fc92d3 0x190c39d8779049e 0x14d439489c70e4a 0x202c4b4880f1b32)) (q (w 0x29c08d811f1afe 0x36b4413807d01f6 0x1fac0d6880701c6 0x1fbc13f87f30506) (w 0x1e0e1b4881f03f6 0x25a618e807906ed 0x363a4e4c0dd1391 0x25bc21889b307fe))) (q (q (w 0x272435980e1136a 0x120c1a484b712d2 0x2fae0d68807102a 0x1d4441389c71ae5) (w 0xedc00b85af1856 0x1cc21883791366 0x201c40a80e10696 0x207c5f5880f035a)) (q (w 0x2f4c6b94d7f86d2 0x207a6c5c369103e 0x10ba6c7c36917a6 0x12ac1978969169e) (w 0x35fc090811d1b1e 0x201c3c18beb101e 0xcbc5634b4f835a 0x1acc13489690d3a)))) (q (q (q (w 0x31c07180dd0fe6 0x2fac4078d7f169e 0x201c090811f023a 0x2e424b4c783035a) (w 0x1f43ae87eb0cea 0x34844d985af00c6 0x14cc61589ff08e2 0x202c08e8b0d1ad2)) (q (w 0x209c1b4881f12d2 0x6b440387831b16 0x2dd414e8b58958f 0x1c8432187150492) (w 0x362c4138ac70e52 0x7ec3f7811b023e 0x1faa563c9690f06 0x474031807d0326))) (q (q (w 0x47462a4b4f8236 0x2d660d68807023e 0x10c41ff83b71a41 0xde44d98b5912de) (w 0xd2451b8675169e 0x35c25a7c1ad100e 0x123417f837700f2 0xd244e48b4f0e3a)) (q (w 0x25a44058ac7101e 0x201c090811b0f06 0x1d745eb4783835a 0xe5c20383f692d3) (w 0x17dc1b087470a76 0x174c2178827065e 0x1c08f859f0b86 0x201c40987f70242)))))))) (q (q (q (q (q (q (q (w 0x17bc49a83d7035a 0x2f5c3a8875b145a 0x2d641268249053a 0x47c4b48a370c86) (w 0x1e0fd87ef0236 0xd3c49182d10ac5 0x5dc62f827704f2 0x1b3c6b9412181c6)) (q (w 0x36b44138121101e 0x9fc3f587f301c6 0x1e0c3ff80070506 0x207c0d688071036) (w 0xfde0fd87ef06d2 0x16142c683b90ac9 0xb340e085230f07 0x1fde40a811905a2))) (q (q (w 0xbac13c816f1651 0x346c3fbc7f71027 0x1fcc0718dad0452 0x464141827f0fd6) (w 0x201c0fd87ef102a 0x25a61b4881f035a 0x4641148dad0fed 0x18c4f747f7902a)) (q (w 0x19d43218b91049a 0x1fdc3f585af0eba 0x7ec3f7811b023e 0xda440f83f712d2) (w 0xfe40d784108fef 0x1fbc05380af1006 0x266c0d6880703f6 0x47c3d387f71a36)))) (q (q (q (w 0x1fbc1b4881f0236 0x6be1fb896903f6 0x2ca469085211701 0x2d142a9855108de) (w 0x201c40a811914ae 0xaec6c68827035a 0x266e6a68a1c8fef 0x4740d787f30fee)) (q (w 0x7ec3f78369103e 0x24da08ec3f712d2 0x35345ac41af87f2 0x207c1fb8969023a) (w 0x10e46c2411d86d2 0x4741fbc1ad100e 0xda45cb881e823b 0x24de29185f28fef))) (q (q (w 0x46c08f8d490499 0x6824b4c1fb0fde 0x25f42f681db1b02 0x168411f8b290382) (w 0x9e413b82d1059a 0x1fac3f9817701c6 0x4644b4828304fe 0x207c0fd87ef102a)) (q (w 0x25a60d6880706d2 0x1fac2698c4f0ffd 0x1fbc1b4881f0506 0x30e440149ef83f6) (w 0x10f44b74ac78872 0x1fdc2cf8ac292df 0x1c3ff84c512de 0x46c08f8249053a))))) (q (q (q (q (w 0x7ec3f781ad100e 0x3522003c11d13de 0x1a3fbc11d13de 0x6b440387f7158e) (w 0x206c4b481fb0fde 0x38c66487f2800f 0x6b44038007018e 0x206c4f78369103e)) (q (w 0xa742f74007823a 0x47c3ae86430492 0x174c0fd87ef0236 0x209c1b4881f0b5e) (w 0x206c003880f1b16 0x1fcc3678d98823b 0xda440f811d04fe 0x203c40d81fb0fde))) (q (q (w 0x190c1d14007800e 0x47c0fd87ef0236 0x190c124824d000a 0x207c08d85af0eba) (w 0x47c0fd87ef06d2 0x205408c89ac800b 0x8a40718813000e 0xa0c13f87eb0fe6)) (q (w 0x1fbc40a8119000a 0x207c0d6880703f6 0x3424411800706d2 0x4845e8880e800b) (w 0x201c68488230c46 0x17d41fb8005035a 0x4760718d1e800f 0x201c1fc83f7081d)))) (q (q (q (w 0x5d45e54121835a 0x38c05f80b90d66 0x140d688070242 0x202c263880e8243) (w 0x4844018d7517a2 0x207c00286231036 0x1e0038d0f06d2 0x1fcc13f891f198d)) (q (w 0x1fbc1b4881f000e 0x1fcc13f8cdf03f6 0x207c0fd87ef000e 0xb4c13a400786d2) (w 0x1c41380e30243 0xe8e0d688070b4e 0x200c23586171045 0x1dc07d80bf0f4e))) (q (q (w 0x348411f81750702 0x11bc238827504f2 0xe8c071842d0c06 0x140d688070232) (w 0x466003882707ee 0x1c41386170009 0x1e13f899c800b 0x4643f981fb0fde)) (q (w 0x253a0d6c369103e 0x46c08c87f304fe 0x6b40fd87ef023e 0x144118369103e) (w 0xfdc5ac80fa800b 0x19d45c88063146e 0x1d74321824d014e 0x143f582830b5e)))))) (q (q (q (q (q (w 0x1fbc08f8369103e 0x1a92002c11b03f6 0xbd4343411985ea 0x47e17a84808237) (w 0x345a0d6c3f91a45 0x185454e41fb8c2e 0xda60608a1485eb 0x255a1d1c4351319)) (q (w 0x10f44e443f78886 0x180e2668c628903 0x269a343c4cf14f1 0x30444e46a58c2e) (w 0x146627a85188d67 0x2f523d3c03918f1 0x7145e047eb8c3a 0x1fce30e8ca08fdf))) (q (q (w 0x11e22bec6170af9 0x21ea23ac4750712 0xff45f744798476 0x1ffe1c28be68fef) (w 0xec216cc2d91949 0x4cc4cf43b18796 0x201e09f8ba69007 0xf240338cfd16a9)) (q (w 0x141b0836307a2 0x115c22f837c9017 0x204e23f8a1e901f 0x204a40ac01b17e9) (w 0x2bac3a7481b996e 0x16cc3a987150ebe 0x2e4c34a481f8506 0x9240f282890126)))) (q (q (q (w 0x2874134818f049a 0x8b451b86750c86 0x92234ac00502c2 0x190c34a818f038e) (w 0x1a560b0822d0cea 0x2e540f881ef031d 0x18d20f7cb4d02c2 0x9a40158b930126)) (q (w 0x1c5448f824d091a 0x8b4338866f0d1e 0x4cc23f825d0876 0x932411c00502c2) (w 0x8b432186950042 0x1b5234ac25d0876 0x18d418785c707de 0xd7c1cc856b16d2))) (q (q (w 0x1234245887d004a 0x63c02286950e3a 0x1af439588230326 0x97421d89d70c66) (w 0x11fc0b084ab17c6 0x13dc099822d03de 0x1b520f7c005169a 0x1b521fac5cf07ea)) (q (w 0x1ad42e4830f140a 0x141cc86d71706 0x18a41f68b108b8f 0x171c2e783f50daa) (w 0xe642b581c903de 0x1c74246848b06be 0x2f8c12e843b0d2a 0x1140c78b4d09ee))))) (q (q (q (q (w 0x11fc0b084ab0326 0x4e412643ed800a 0x171e0028c7e87eb 0x224a2e7c4e31779) (w 0x203a36ac91f1232 0x208e002840919fa 0x209e1268d1d0919 0x79c0f28a3f0951)) (q (w 0x1da403882fa90f7 0x253e09185a70062 0x11fc253c335094d 0x25a667a886c92af) (w 0x174c2d4498d8502 0x148c15b85f2934f 0x1c40ba81a4856f 0x38406e86fc935b))) (q (q (w 0x27be23489069393 0x2856009800b0189 0x10ca50fc335083d 0x8d41344a3f87fe) (w 0x19340594a79819a 0x4f2059c0050c52 0x1b543a84a9d838a 0x244a563cd5b1587)) (q (w 0x32046684ad995b2 0x169c6654b118182 0x11a44694b4f9122 0x1f7a5acc7b916ab) (w 0x2c64470886d157e 0xd8451686cd0e4e 0x11a43da4abf866a 0x23a25bac8b116d3)))) (q (q (q (w 0x2afc5c8c7bd08d2 0x16241e38b5916ea 0x5cc100860b09d2 0x11a43e04abf82b2) (w 0x2ef65208aa9172f 0xc941908531157e 0x6840d4841305fe 0x3c16e82e505ce)) (q (w 0xac411b85a100ee 0x3040a2825b0566 0x10e444885a71272 0x8040d04321888a) (w 0x224627f8a4112fa 0x104a190c321169d 0xca42094abf85ee 0x2b9c6278900969f))) (q (q (w 0x22c25e0cae71166 0x2f045e8c8ff189e 0x2f5623487c49783 0x165420e4bd79206) (w 0x1d4438a89190916 0x1f0c28385ad0ea6 0x2f4423487bb0f72 0x180c3de4be797ae)) (q (w 0x1f043dc8a4115ba 0x6840b88bbc97d7 0x169c55f807105ca 0x11e40a38257024e) (w 0x16225f7c3210182 0xe141c584fd07ca 0x5e40b884e91482 0xb9417381a10352))))))) (q (q (q (q (q (q (w 0x8ec55f80711122 0x30412b81270b4e 0xaac22284430642 0x22465cb88f68717) (w 0x34c5f54b978566 0x2fae23487a50f5e 0x2fac59d8add11d1 0x13a45f5cbd70566)) (q (w 0x2d645ba8059097e 0x2fd60b882b30412 0x18425783bd06a9 0x5c46a28bf5040e) (w 0x12be2d182fb112a 0x81c2aa835500c1 0x30e61c18b4e97eb 0x2fac5ba4c5588e6))) (q (q (w 0x9e415984e916b2 0x313c5804beb82e2 0x2f5c5f38b5916ea 0x9e46a28beb0c06) (w 0x110c2578abf02e2 0x4ac15984450872 0xc845cb897d1482 0x2fbc1c581230556)) (q (w 0xe2e06080f105ba 0xff405d8c390211 0x110c19080c10716 0x2ee5f780f10556) (w 0x48c060894f157d 0x12be1ec879c8717 0x253e3bf84690f41 0x69a05dc0f90175)))) (q (q (q (w 0x333a520c21d01f2 0x30412a85a702e2 0x189c2ac8610972f 0xe841bf85f118aa) (w 0x13a417184130652 0x110c1908b971482 0x168467484450872 0x30405d82550b4e)) (q (w 0xe161c28b4e8c4f 0x110c19086270382 0x8e42d38bfd19d2 0x2ec12d813f04aa) (w 0x2f045eb46278182 0xbac15d82cf1332 0x110c190838512fa 0x169c2d08bfd19d2))) (q (q (w 0x96c09f82550472 0x189c22280c10176 0x110c19083848c4f 0x2ec12a85a719d2) (w 0xf645ba43858182 0x253c3ad896d08f6 0x110c3118bd70b5a 0x2d3a520c627088a)) (q (w 0x2afc030835506fe 0x3c407c82030c06 0x70452082eb0c62 0x4fc3138229070a) (w 0x96c2d3823b0472 0x2ec674825517fa 0x10e422183210182 0x34c16389e28177))))) (q (q (q (q (w 0xd5607882788407 0x2b2a1c2c2d102de 0xb9c4b046279426 0x31dc1598bd71427) (w 0x35141c54a418176 0x1fdc0a38321034e 0x103a1c5c0bb05ca 0x30455fc2570b4e)) (q (w 0xc8444e4acb8176 0x66c07d805b0246 0x227605d80c11596 0x30412a80bb18e5) (w 0xfa45708b58969f 0x290415980e11292 0xe2c0cf80fb018e 0x304565889d169e))) (q (q (w 0x2b2c09186b30176 0x2a9a05dc3210176 0x22b20cfc4bf09fe 0x15ca190c3dd07b2) (w 0x1d321c5c1e303da 0x72428c489d8e2a 0x2a7a28cc56f0ae6 0x12406c495592aa)) (q (w 0x2442520c26704ca 0x264a553c27f128a 0x123424583990a16 0x172c2fb4acb800a) (w 0xe561ca847a969f 0x2aaa550c0051541 0x143b14aab800a 0x21f6002887c8ec7)))) (q (q (q (w 0x22314c0050c51 0x143164009800a 0x28160028a048c5b 0x18ba31bc0050c6d) (w 0x1431a462f800a 0x275e00289d68c6b 0x1a02042c0050109 0x1433d4681800a)) (q (w 0x18ce00286328cf7 0x6c231dc0050c75 0x1444241b1800a 0x264e0028992910b) (w 0x2e1a10dc0050435 0x145d74b87800a 0x2ebe0028ce0972f 0x33f23b0c0050ec1))) (q (q (w 0x1409d4bc1800a 0x4ee26e85be800b 0x2f9e222843911a1 0x22fa5f5c43f1169) (w 0x19ac0b54bef888a 0x1a0c37d466b8c6a 0x323a327c64f0df7 0x18d44eb4c39898a)) (q (w 0x456044811498ab 0x2faa631c0d10839 0x9da5f5c5ab17ce 0x131c25c4c799246) (w 0x20da63fc48302ee 0x682640c8c70266 0xf643d04c8f82b2 0x14d43e54ca19162)))))) (q (q (q (q (q (w 0x18a432347cb88fe 0x19ec33381688c8f 0x32961eb857282d3 0xdf265bc47f1979) (w 0xcc41b04cbd8c6e 0xa0c2d94cc78792 0x333e099824c9993 0x68a66fcd87107d)) (q (w 0x17aa670c1a70062 0x49451c4ce98b42 0x9d267ec4bd1473 0x2a1a684c5a701c6) (w 0x24d46564a8781c6 0xcc420d4cad8ea2 0x25e631689789a1f 0x151268bc0930165))) (q (q (w 0x5bc51241e783ce 0x32f2512c279109a 0x110c20a4d1b8602 0x348618d80bf1a3b) (w 0x348e2ce85a50535 0x17b26a4c177097d 0xd5a6a6c4fd0a06 0x130425c4d6980a6)) (q (w 0x1b5c35c83409ae3 0x35d607182769ae7 0x28726a6cd4d11ed 0x35ec0cb4d7f82c2) (w 0x360630d860a9af7 0x361614081610329 0xb943e084691a99 0x73c0f74d4d85d2)))) (q (q (q (w 0x8b46bf8249057e 0x19bc4e3891f0d1e 0x4cc33887150916 0x329c13a466f88fe) (w 0x38c13c4ca784e6 0x9ec1978a529b0f 0x17aa6c5c4bf14a7 0x1262281c4fd0a06)) (q (w 0x1072676c49b19da 0x133c5354d8d819a 0x37405c80fa9b1f 0xe404d82f89b33) (w 0x367e11b8b108137 0x28dc49a8a5104c9 0x10b26d3c75d0ea2 0x2ba42094da9939a))) (q (q (w 0x72c0e7848a95d3 0xcfc31b86c49b57 0x36b609881968d8b 0x1ba559c3351565) (w 0x35456b406f8c8e 0x34c31f4647867a 0x34f602f8d3c95af 0x36be48c89c71565)) (q (w 0x2c326d8c05f06b1 0x179a6d9ca230e3e 0x271c2534db58b8a 0x11ec4aa86ff0b1e) (w 0x9426dbc53507ae 0x18842814db98256 0xca420645039122 0x33140c584a89123))))) (q (q (q (q (w 0x264a6ddc7150e46 0x1dba6dec50b0a12 0x27e454f476f8c82 0x165439184a693f3) (w 0x14d454f89f90eee 0x4cc1244723866a 0x36fe01b815293f3 0x17da6e0c22f0491)) (q (w 0x18cc3954dc38a7e 0x4d4186848c9b8b 0x19ec0af862e826b 0x224e0b088929b8f) (w 0x17262e482a10bcd 0x14f433d4dc99326 0x25164a2890e9b97 0x19926e6c30306c1))) (q (q (w 0x37460b58dcf8c76 0x12a26e9c1c50491 0x14d454f8dd58b1e 0x1e6e517879a9baf) (w 0x11a42c4862311ed 0x23bc23d87c1078e 0x353427e84ff0f36 0x11ea27ec75b12da)) (q (w 0x1e6e2c484ff878e 0x140c47984fd0b59 0x140e0b3864689fb 0x191e0f481f10951) (w 0x194a3e0c0bf01f5 0x342a477ca410012 0x73c2ba48f3887a 0x202e203880a91ef)))) (q (q (q (w 0x4cc23f86950325 0x290607480fa8d2b 0x2b6420d804b1a2d 0x16cc3a8891907d6) (w 0x35431b4d4d86da 0xc2e1858bb49bb3 0x2c340c7812f1555 0x37761d68c169bb7)) (q (w 0x377e3e48b1d0f5d 0x64c0cb81e302d9 0x378e02681929bc3 0x37962f885c30bed) (w 0x4f40ca81ab02d9 0x23b209ecde1153a 0x17443a341ab8ade 0x1994331813c8ba3))) (q (q (w 0x6526f3c62d0c6a 0x171a0cac193153a 0x1aaa54ec02506be 0x71c0d8c2a90362) (w 0x37a60c58b0c8d57 0x1b5c32f86670279 0x9840ca4deb8cf2 0x19b409e41958e8e)) (q (w 0x47e08f811b0cbe 0x47c3a3844d1bd5 0x65208fcde7012e 0x4f608d8663089a) (w 0x5842e3802d0325 0x32f20caca9d066a 0x4f2130c3070662 0xc1c13086370c6a)))))))))) (q (q (q (q (w 0x3340ca8a9d07d6 0x264a09ec3970096 0x1d1a226c33b02ba 0x4f408f465f851a) (w 0x2424183833106be 0x12c1cb891907d6 0x64c13185fc823f 0x171c6b9802d075a)) (q (w 0x12c0668195153a 0x376c097887c827b 0x11fc25285411556 0x17f40ae82ca86bf) (w 0x1d1c2e6835f161a 0x18dc23f80970196 0xfac4078d730d62 0x115c0258935138e))) (q (q (w 0x198e1d4847a86bf 0xfac48c841b06be 0x19b6331880e86bf 0x12c1af80cd0c6e) (w 0xd7e1f589190836 0xd7a358c4630f59 0x1c543ae867506da 0x1d443ad896d0ea6)) (q (w 0x1f1a1afcad90b66 0x1f2243ecb9b168e 0x1eb46edc7c712a2 0xc34182835f1bcf) (w 0xd7e2318461072e 0xdb420d86631671 0x37b613c87ae9bd7 0x17f41d684a51ae5)))) (q (q (q (w 0x64c0ac8ded0576 0x31c6f58025005a 0x106c025836d027a 0x376a09ec919126a) (w 0x4f43d6846308c2 0x2b641b6835f023e 0x1d6c4b6875d0cea 0x16cc3a889190836)) (q (w 0x118c22b839707d6 0x1b9c20484630f7e 0x47e1f585b30ea6 0x4f66eb875518d5) (w 0x35cc0ed83ad1bc9 0x1f0c54987b302aa 0x1ebc3118ba7046e 0xdb45cd887d0f8e))) (q (w 0x118422f8457090e 0x12c5d880c708c6 0x102420d83050f5a 0x1b9c48c89c7126a) (w 0x16b457187530ea2 0x47c140846307d6 0xd7e23084631bce 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,231979223440663917566649083371293077455485437705601028),(3,169882667114549),(4,1805979735667294212),(6,117659959222405),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,80273342496796),(23,124521868339641412000743429),(25,118760477474949),(42,13825663119),(43,113262449844367),(55,21763099804354644795244548),(66,47522050972915565068371924547673440273),(70,105014636109975),(77,7342691439533838475398),(82,7748447747163028619411),(89,19949194611137382822494212),(93,14295670953),(130,12483518613),(138,5801437657841932932530395320287238),(140,222108194734179),(141,224307217989731),(142,972895731106570423),(143,36573216159648116138909716),(144,140200014921878),(154,13134536697925339521029),(157,136904567357609),(158,115465624466195065928032359),(169,810742502202318980),(170,1026915284316102788),(171,1026919682631049348),(180,262460819745340580137078677510),(181,10847144907794660253702),(182,10847144912193109417990),(193,819750800968704134),(194,1035923583082487942),(195,1035927981531652230),(202,27038928915126831978328443059721036149668295360518),(207,631419243840446821342454792354),(213,13577884562641187070032),(214,1121518367436087446),(215,7969961830873889407109),(216,37480611392548597035008028),(220,633898146676441616215547707565),(232,130870204740245898366582796),(236,810740302977540228),(243,13503521126143398363185),(245,11437233557518980341775),(247,7261357684282907819923501408944169),(250,128452426897000134244352014),(252,1053947328648847525),(253,140204712960173),(255,188024743452742),(257,14094852773211485429791),(269,33853833920188962826453008),(304,144294679154210597108698960016868626284550),(312,1144052860663316666),(328,126035017979635242799349786),(347,1153060609002479789),(348,138551150149807),(352,1720444884831658015),(359,1148546560659128482),(363,9408893424920318804130),(364,1153061707843035311),(374,80273342496835),(378,1148557009375518910),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(389,1603336999258464333),(391,11953868503918762827780),(392,11953940561512800755716),(393,11953940565911115702276),(394,972894631594926281),(400,131954817769489),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(415,12027664488512367419398),(416,12027736546106405347334),(418,8781695141208057831625),(426,119309763797158),(427,963883583378350214),(428,1035941177416278150),(429,1035945575865442438),(431,415984426932565277688285437972),(436,99515802632276),(438,67),(446,15053020595190753755202),(448,923326993851793540),(450,119309293969577),(451,932334193106534532),(453,1657386790648406055),(454,986377388634980484),(455,119860593524899),(458,2883661),(465,125908511531209),(472,15237582624165011775561),(473,1544795152240623686),(495,2271892346101135253292025345753104),(502,487333532955966191557898434356806246760452),(506,93091014604860055328292869),(507,125908377215123),(513,981902380739747986),(541,1491011),(544,8006697641899207491636),(549,2555860942180513008015369606545454),(550,144296839210555928168030771995941166981159),(570,17047478486),(572,125906229469331),(574,1603406268692201508),(576,127008023060627),(578,15436906723),(595,13208364209366475923529),(599,131948912189513),(638,235),(639,2883793),(640,8560262142083443769477),(641,13209409044479287418887),(647,14020088513050473570349),(650,13429788193594314358860),(651,13429788193594314162220),(652,61147003104704680988997221355635703874),(661,71637304344289428509073540),(662,1080994217999245484),(663,1135039063399170220),(664,1135037413527748780),(674,13503521126143398363182),(675,13503584177088541343790),(676,13503584176538181550126),(687,1144046262788341966),(688,1080995317645164718),(689,1144046262788145326),(690,1144045712428351662),(702,9408979020804452237474),(705,11274756136),(717,1927607717301207090),(732,104466155495590),(739,247610980104290664207699984388),(740,1711436585125765173),(743,139104932995241),(744,8377635459945621024145679254503474),(750,1017933926738911410),(751,1144045712428294318),(764,115463853326510728799461423),(769,1085494515534733448),(777,140204713124056),(780,140200014823574),(787,940942028867029695485570416676),(788,1751936540138848260),(789,3481897),(790,1769950938648330244),(791,1787965337157812228),(792,140750106255527),(793,1751958533056086060),(794,1823994134176776196),(795,1842008532686258180),(796,1126024165750956215),(797,1769972931565568044),(798,12655038425806047469590),(799,31133049917339089525612566),(800,188022327238678),(801,3547445),(802,5192920853161189796119410466226348),(803,1612345298024652847),(804,3350799),(805,3547409),(807,2515281261345065992355733280669724),(810,3350807),(811,3350811),(812,3547421),(813,3514655),(814,3547423),(815,15237452002731642806322),(816,113944468601473584639393799),(817,23622967367),(819,3252519),(820,3285287),(821,252559716987521837668862312452),(822,15054128489495649640514),(823,735374770530772821302925762601),(825,215426352397754669868924583958),(826,3547433),(827,126941195826498353548787724),(828,14352044320389790793794),(829,1783483730447679532),(830,14499618272979467206722),(831,136904701436071),(832,1842030525603495980),(833,14794766178158820032578),(834,14942340130748496445506),(835,16711999689),(836,13134568224769045602309),(837,3350833),(839,3416373),(842,589428548463732510806666561155844920385574),(843,11363739315200122454036),(845,3137847),(848,17046683733),(849,3350841),(850,77078356106875737340190885),(853,37480611392548597236351004),(854,3350845),(856,12080291892),(857,7969952806079831261316),(858,3252549),(860,3252551),(861,20605062363815210379107702907263483908),(862,3318085),(865,80273342496875),(866,212949263467218831024366600196),(869,3449161),(870,3481929),(871,2941049),(873,1878068121400131634),(874,15237402448841687744534),(875,14610298737421724516418),(876,756685010740740136),(877,1026900988382969956),(878,900800198816596040),(879,954843394345042004),(880,1040453574143418569),(881,1134987379439861884),(883,3416405),(885,3514709),(887,31133566489239492302766102),(889,3449175),(891,3514711),(893,12876304794493026664514),(894,1143994578694602878),(899,17047388286),(900,1080944183911415920),(902,963850593599782998),(903,819735405523927094),(904,1035908187637710950),(906,3416421),(907,37783101282014371540017193),(908,3481957),(911,2941225),(913,4686022496006085206089),(914,3481959),(921,14610325770565971460142),(922,810728206269186100),(927,1697919189174059056),(928,3481969),(929,80273342496784),(931,1860053722890649650),(932,8634116662475879710870),(933,77380587593325485431103688),(934,881506399244252696448139075604),(935,13134568224770857803817),(938,100615380787239),(939,14429905059),(943,126034243243405744561102889),(944,419245489656327940694835022079388746301444),(945,419245489656327940694835022079390155702278),(947,3416445),(948,8412530547011919970441),(949,12654745688531666354198),(951,115767265192894417011662870),(952,1860056470931357718),(953,1117012568181407864),(961,633902075796053850299794063534),(962,887309742778802308),(966,140204713058533),(967,1116993323036344440),(973,12987660881903256174768),(979,141300466098309),(984,139104932995303),(992,972894627567829125),(997,4685981958111746310182),(1002,999919528296767638),(1003,83021986971678),(1013,77078356138430072796651682),(1015,14021128846212858257453),(1017,9408979020804452163746),(1019,118761551470739),(1020,1153060609606918317),(1021,16711983305),(1022,9445872513900076630220),(1023,9408924972109419585698),(1025,4464566959640202780692),(1027,1139511323186798761),(1029,6652892818978443606406869949947925),(1031,1837526927788326978),(1033,13134545706772720951337),(1034,8634058124478226407589),(1035,93696437038111870624899103),(1036,4464382312605236477972),(1037,4464575992129231691817),(1039,77380587052828649027182633),(1041,6896281734222595728917461140414470),(1043,250093509127236798688449036308),(1048,544968543952085012),(1055,140204713033918),(1062,77077654900915705845399702),(1073,12655038453846748471366),(1074,959359089606967336),(1085,886458763679633921591971536934),(1088,8486403092793753395252),(1090,119998505561551667107905540),(1092,8855473082259450224692),(1093,586853704731496090487578239174),(1094,574469467639091002962252726404),(1095,22951944259),(1096,68916741670855888527229060),(1097,846844682422641364933806465046),(1098,63777589254200074196631684),(1100,1116972980930379896),(1102,1032535084037069089985832230932),(1104,5192923331761425261497769799622866),(1118,981901280825409620),(1126,981902380337037398),(1143,421964425521710937873090705925288419704836),(1145,968384432145875092),(1147,13577312588992682000429),(1149,1144034165945630846),(1156,1540287703248683081),(1157,1540287703248683087),(1158,104465887043734),(1159,210015244755006),(1160,1720444885032951839),(1161,188022327517206),(1162,210015244410942),(1163,9408812373322977894598),(1164,3383639),(1165,132504641413286),(1166,886458763679696972536913117206),(1167,3383607),(1168,231981141728482844655400983932343267865469223761395716),(1169,1071984270166614182),(1170,77380661366792630654656710),(1171,215420307399721715249061290004),(1172,115463853326514027401502742),(1173,138003206545556),(1174,11437260579666835972118),(1175,93694961032856553415680031),(1176,140754603188460),(1177,4686036006805302992944),(1178,3383679),(1179,1153060609002537133),(1180,959382182841196677),(1181,17114833132),(1182,1612349146651205702),(1183,136903760969800),(1184,119305065365576),(1185,3137913),(1186,572025880273469496),(1187,17114833084),(1188,118761551708341),(1189,1544781406935744532),(1190,141303955308668),(1191,2064400),(1192,17114833077),(1193,227054990303302),(1194,572024230469492816),(1195,13208364209366677250121),(1196,141295700902008),(1197,2941271),(1198,824251100920053800),(1199,1153058408301666473),(1200,17181909205),(1201,8707894651363880632489),(1202,756686656652083240),(1203,8560329705973257527465),(1204,9335079439122209472566),(1205,8560329705974398525606),(1206,3514721),(1207,1040449725517078678),(1208,14094852773213029195798),(1209,1153054008510218409),(1210,1153061709319864508),(1211,977381180335259702),(1212,19949268407121976427069444),(1213,81919253839900),(1214,1053944579265732770),(1215,954868135906754644),(1216,900801844728102964),(1217,1724940787072729168),(1218,136903694819497),(1219,1116974629257904180),(1220,1153060609002873020),(1221,1031442526463664276),(1222,626466576509248646421902991401),(1223,1143996227424780340),(1224,1080945831702069300),(1225,262470492037476332793191841836),(1226,117110606307475),(1227,7933005284632488460420),(1228,140754468946101),(1229,4464391319804625461286),(1230,20737630264),(1231,544965795038658580),(1232,14430150804),(1233,855784545856962695),(1234,139104999022653),(1235,1148557008368713906),(1236,104465886789779),(1237,1603336997244919844),(1238,1044935730206638215),(1239,77380587561783242991714466),(1240,103366375415956),(1241,8560262140434176327816),(1242,1044962122310688903),(1243,2793781),(1244,210474592166826171374978236436),(1245,30528992889958886600376340),(1246,855784546259771542),(1247,140204713124072),(1248,127554691555464),(1249,140754468438125),(1250,3449209),(1251,3383655),(1252,1144032512986611838),(1253,210015244476478),(1254,116010759012502),(1255,1607841698397339686),(1256,1139532766213980314),(1257,141299526549654),(1258,1531270607113969684),(1259,1819512527466643500),(1260,4685981961958627721264),(1261,4685981958110337024048),(1262,38388006967750141495722032),(1263,118211795779765),(1264,1044934630963486856),(1265,14094852773211485487126),(1266,572004986801078294),(1267,118209782243382),(1268,1085478022457639048),(1269,72846340961476933524832328),(1270,1157562007659987028),(1271,139654889193501),(1272,118756382793749),(1273,8560320698775009566884),(1274,2271904730338006202848682145497134),(1275,210562315862038),(1276,93091014622876103306788905),(1277,43985364615176),(1278,40136872173576),(1279,1153061709319880926),(1280,38388006711014722743091231),(1281,1044961022799618212),(1282,262468981064678267941168398340),(1283,1031427681043259565),(1284,623994323983129723818510745796),(1285,9335106447525834768546),(1286,5111761502069798697521240633606277),(1287,11363464596172743024676),(1288,11990861078954968186946),(1289,16711852221),(1290,116560313360519),(1291,1067469673342738564),(1292,9335097462319832735940),(1293,626467786025566783427505848452),(1294,11437260579666835972134),(1295,12618036865013211799574),(1296,12654718666383810674710),(1297,89464237146016167670128678),(1298,631420149206578397316054794390),(1299,188022327517254),(1300,1026924081684324520),(1301,1148555905367113890),(1302,3514697),(1303,23623245841),(1304,8412616116498780954676),(1305,824257697989820468),(1306,103366375415972),(1307,3547447),(1308,8634116660276118233255),(1309,1477242805084012552),(1310,1477242805084012612),(1311,999919528229519510),(1312,65289890285390028963119238),(1313,3023201),(1314,9335097462319832539309),(1315,1932088225506574404),(1316,103366375415941),(1317,99517749108884),(1318,13422698577),(1319,9335097462319832473764),(1320,210015244238899),(1321,103370500236976677299994711),(1322,9224227824150620070042),(1323,1153061709319880894),(1324,12214509622),(1325,14362001493),(1326,11437233557519181594646),(1327,8560320698775009263749),(1328,1080933737073991735),(1329,89464237146016167200342024),(1330,47834125090838),(1331,117112082825237),(1332,1126024165952250003),(1333,16712007893),(1334,11274985512),(1335,3375184),(1336,16980582632),(1337,16912449621),(1338,69826370994238),(1339,8412535051706494820393),(1340,11437373169657520111635),(1341,140754200363209),(1342,14228103252),(1343,1736829),(1344,954810955395948567),(1345,118761551200325),(1346,7821811346605288767543),(1347,999917878962200759),(1348,38388006711014722944417823),(1349,972895731307806868),(1350,117661972275286),(1351,107603843818215887296282692),(1352,1603340847750209572),(1353,103366241173637),(1354,9445818464106941358256),(1355,115465624213971494951764030),(1356,1612349146651058246),(1357,15237506057473788264470),(1358,247610980067397176060280905734),(1359,1720444884832100455),(1360,2150128559605231334346751075393563),(1361,1130525566690705558),(1362,1121523316177813670),(1363,4686036011199792324639),(1364,103915996954748),(1365,314470321470415540720478142508),(1366,109413689344135),(1367,1144046262788087982),(1368,69521204589670400959856808),(1369,13209409044479287566374),(1370,1544774809060671496),(1371,8781695141208258961583),(1372,117112082432069),(1373,69521019978091384634785926),(1374,1855545176266244144),(1375,972894629648433300),(1376,1612356293946564678),(1377,13909236875534600028182),(1378,69823657410009289765077124),(1379,36573216029043176451129366),(1380,9482747982151360766126),(1381,484580867991042345405566264820243863289892),(1382,1040455769877504071),(1383,136904701681880),(1384,1153060605445709972),(1385,881490688558545369538071666756),(1386,1040435979809603759),(1387,31133049917339089525612575),(1388,544983389372350486),(1389,207263780880406),(1390,544992185599729686),(1391,3137657),(1392,66526292623382),(1393,66526292647958),(1394,140200014921894),(1395,69827377963070),(1396,107602257204514689204895780),(1397,140754467790909),(1398,9445872513900143747260),(1399,8855473099851636269140),(1400,8855401035659521876039),(1401,136905372786904),(1402,77380661366797577248817318),(1403,124807187701924),(1404,16712081609),(1405,9445881521095975510191),(1406,12101424440460393652241),(1407,1040432131183132807),(1408,1080963973643952151),(1409,1031423832416747653),(1410,1153061709118161007),(1411,131403921899695),(1412,100617462079638),(1413,626473528607483721824894992534),(1414,1612349146651205670),(1415,70126220906302428157116551),(1416,8412674663849934520452),(1417,13577375657532561612848),(1418,1017928977191755954),(1419,1612345298226036774),(1420,13208332683068834390054),(1421,1153060605445644453),(1422,140200014946454),(1423,9408924975959656243362),(1424,1135039055814598697),(1425,1080980464439009321),(1426,1080973866563936297),(1427,104465887043719),(1428,1139539361270186146),(1429,9445881514498905792678),(1430,1071984270167023814),(1431,1040455772025438319),(1432,7969952822021810364549),(1433,1116992775226073129),(1434,1116992766971650089),(1435,9408924973759827640482),(1436,2150183033198643116711202311913476),(1437,1135007169977704471),(1438,9445872506202756776100),(1439,1035927976699158551),(1440,1477242805083996168),(1441,140754200223957),(1442,1153061709319749822),(1443,9445872501801958678696),(1444,15053052129185043718210),(1445,1130522268155822230),(1446,13208364209366676987945),(1447,210015244632155),(1448,202317723689008),(1449,1720444885033427047),(1450,138552827101213),(1451,17114800360),(1452,16913186902),(1453,140754468438203),(1454,14228455464),(1455,13208332681418425950249),(1456,1720444884026318879),(1457,9408812373322977894601),(1458,140754603188412),(1459,972894631594729605),(1460,13422796872),(1461,93693817303195486557224967),(1462,136903627808916),(1463,140204712902846),(1464,1657454962584436816),(1465,13208440776058035019846),(1466,16913072200),(1467,77380661380308926490812592),(1468,208924121587772),(1469,118761551708181),(1470,118211795820692),(1471,210015244132399),(1472,140204713017532),(1473,307042983687519092713074475052),(1474,37480832969667857997119537),(1475,25390246441303524251942918),(1476,1148557009375576286),(1477,195720251220004),(1478,1148557009375445182),(1479,93693817303195487094300710),(1480,16913317990),(1481,1612345298024325127),(1482,1612345298225864751),(1483,307042983687456031321362907180),(1484,4464598511229094789156),(1485,103915996545052),(1486,139100503318676),(1487,11953868506667541897220),(1488,1603340847884836932),(1489,119687567256960416505995330),(1490,1153061709319864501),(1491,139100503318692),(1492,1157525168114761782),(1493,195719848370212),(1494,1062977070777917636),(1495,2576128490155799620174094440783916),(1496,25636626539),(1497,141295700902000),(1498,1603336999258398788),(1499,9445881516150925017278),(1500,8781695141208057897161),(1501,9408924972110828986569),(1502,103915996954786),(1503,1720568580225843279),(1504,15089819494550180372486),(1505,108312969494662),(1506,76473450488747290592059524),(1507,89462576871487291250507781),(1508,1040449725718405270),(1509,141299526451350),(1510,77077913371529712034717864),(1511,210019539738746),(1512,1135039060915486841),(1513,24093073464),(1514,16644022392),(1515,16913465464),(1516,579421832775745762476176982148),(1517,12064648055249806393410),(1518,8892375605650314944687),(1519,1153024870982221999),(1520,7969961829224622252167),(1521,13208332683068297371689),(1522,77380661380308376600780976),(1523,119311306784854),(1524,210022760964218),(1525,136903760986196),(1526,9150670547930928717944),(1527,1121528263174127700),(1528,9445872508951535780027),(1529,9445872513900143411373),(1530,40047841438432966402568670886589694087),(1531,2941239),(1532,9408965499558397796542),(1533,1085496165540438178),(1534,12617949347),(1535,138000857333908),(1536,138550679609398),(1537,14430150837),(1538,1080983771162443888),(1539,8523395679932774949014),(1540,574473094970082794893887996036),(1541,70126220951332925597876358),(1542,72544109439018734414512264),(1543,574473094970082798742581878982),(1544,77380661420845722727334094),(1545,77380661434356521609445582),(1546,1031427681311695017),(1547,210015244755054),(1548,9445881521099398168751),(1549,1153061709319905485),(1550,1144046262788169902),(1551,23622967369),(1552,93695551301644764265496583),(1553,1612482187558142031),(1554,14462814868921438027822),(1555,16712081640),(1556,100617260753065),(1557,1148538315999994054),(1558,2891897),(1559,1121527164670107874),(1560,17181909207),(1561,3088737),(1562,117110606307506),(1563,7859218307238809895077),(1564,1071983720276877513),(1565,23622918161),(1566,104465885880343),(1567,1153060609606951141),(1568,9408924973760431661218),(1569,12101519022649973981192),(1570,77380144830940816776732848),(1571,17114800344),(1572,463918595744276488),(1573,138549739716637),(1574,16912810024),(1575,8121098313),(1576,16980582616),(1577,855784546259615879),(1578,262463237744553761983627837444),(1579,8120770577),(1580,8121098257),(1581,139104932995288),(1582,3088464),(1583,972895730301067430),(1584,7785431311700773118084),(1585,1540278906819698695),(1586,454910296977907720),(1587,1035950523265114246),(1588,569517707998579934010404946054),(1589,1720444884228038718),(1590,1540278907021221919),(1591,3375225),(1592,116559507161117),(1593,118761551470771),(1594,972894630118334612),(1595,118761551528117),(1596,8781695141205171814550),(1597,11275313192),(1598,55313042283380487756636233),(1599,1071983720276615337),(1600,8412679160296561352741),(1601,8412530547011919970436),(1602,120410819035284),(1603,210015244238907),(1604,1116985074148515880),(1605,136903761657896),(1606,8892375604550803300525),(1607,792726454156722215),(1608,1860034480564527135),(1609,140754200436967),(1610,1062977070912282788),(1611,140754200436965),(1612,1121526065091354820),(1613,972895731307823254),(1614,9187519006128649724039),(1615,139104932995301),(1616,138551887888465),(1617,1540287703248609302),(1618,1657386792661884976),(1619,8486358058452854882472),(1620,136905171460325),(1621,140754200355045),(1622,1697926886695247951),(1623,307042983687519092713074475045),(1624,484582695801250815234419662848978682675266),(1625,9445881522745243041965),(1626,4058747620859629322262),(1627,31133566480230643780583444),(1628,4686022496006420881488),(1629,1040432131183288470),(1630,262470492037476332790507159556),(1631,1148555360644874430),(1632,1855527031841275912),(1633,7969961830873688367239),(1634,1603340847884836900),(1635,1477228511835529284),(1636,206716306628649),(1637,118761551708293),(1638,887312492832915590),(1639,93091014604860055328464916),(1640,117110136520868),(1641,972895729294057607),(1642,136904701681775),(1643,65289927291497307614773383),(1644,210474592166844187422956601364),(1645,9445881516150320775343),(1646,139652943691981),(1647,77078356138430072729608354),(1648,1044931881915957381),(1649,118761551200403),(1650,4464598510129381933112),(1651,9408884439714182586569),(1652,140754468831411),(1653,9445881521099398504670),(1654,71335183677961894102401192),(1655,93090424327065744601137181),(1656,16712081621),(1657,206716306645045),(1658,139102516601013),(1659,886453927976544622506294968326),(1660,1040457421293019305),(1661,27918278712),(1662,589330189420618157237992784041),(1663,70126147096801536703266948),(1664,125908377215157),(1665,103374594950223750559621142),(1666,77380587633866126736605346),(1667,141299526574228),(1668,118211661512887),(1669,972888031773245588),(1670,9408879933364501004454),(1671,1540278906820091977),(1672,22079807544),(1673,8449581680390569533588),(1674,1153060609606910125),(1675,19949194611138482535448580),(1676,136904701575337),(1677,17614096571487847391846150224063021060),(1678,117111478845588),(1679,972895731106570390),(1680,14295834757),(1681,1022421581635739802),(1682,302086991293749620346058063892),(1683,76775017775289307506557078),(1684,9371927892924904915094),(1685,16980582615),(1686,16980582613),(1687,9408879927867479834831),(1688,17114800343),(1689,999917878962176135),(1690,1121518367436087431),(1691,18740416487088477054386198),(1692,3800484190580187119638),(1693,574473397570472581674774593668),(1694,972895731106242695),(1695,140754200363221),(1696,136905372786901),(1697,16711753897),(1698,1044931881915957383),(1699,125906229543045),(1700,8781690634857772146857),(1701,118211795853513),(1702,299607786779837367409075986436),(1703,93091900048575593386844180),(1704,9445881516150320914622),(1705,4464607518428148318264),(1706,11363464596172743024660),(1707,93091900341310668878880788),(1708,9445818463007429755049),(1709,206716306645033),(1710,8892303535410215682217),(1711,16980582549),(1712,1044962122512498852),(1713,1153061706366836926),(1714,7969930299079227113605),(1715,8781695141207319584934),(1716,963883583378350217),(1717,118761550553109),(1718,972895731106496695),(1719,999919528296767623),(1720,8892402627248280846502),(1721,2150187984958800258232302042628102),(1722,118209782366374),(1723,117112082825397),(1724,228704257744966),(1725,4464364293807875063816),(1726,4464607518428148203558),(1727,93695551328666912121331753),(1728,1148555360645005502),(1729,127005875388591),(1730,89464975227449398050234376),(1731,118210252169382),(1732,116010624778388),(1733,6937173413731375992851509940633687),(1734,1540278906819895315),(1735,136904701550793),(1736,139104060145843),(1737,140204713033911),(1738,5172638443557390542735124527972524),(1739,125906632220841),(1740,972895731307405448),(1741,574474002033391393989526339718),(1742,136903493566612),(1743,8412674664949647474820),(1744,3514448),(1745,945889561694859127416836579415),(1746,1031441426750709908),(1747,13909417022818296979494),(1748,8191327264456335212694),(1749,1603336999258267693),(1750,89462576925535985679269893),(1751,1860043276791914534),(1752,1035941177416278183),(1753,272377942209133270787797884966),(1754,1711437685778645052),(1755,572019281995948105),(1756,11363937476332707291156),(1757,8539926918379562255679575762018345),(1758,2292182188181463838263381710028846),(1759,810742502202318997),(1760,11363464597822077575204),(1761,1720444884832018511),(1762,1643872141999194156),(1763,17613609726801645310645872814238875652),(1764,517249969098023311461261407400700556984364),(1765,119688342123810798424244268),(1766,12101519019901463371846),(1767,1328620168083259436),(1768,262474118076930293647676858374),(1769,93089501971846011145297965),(1770,1612356293946564646),(1771,14094924830807268581414),(1772,123615875086332472095555588),(1773,99514259046428),(1774,1720444885033148487),(1775,815234004382302236),(1776,6004321182253668927816248772853766),(1777,89463130341365147221688327),(1778,14094452012774811754606),(1779,69277554475036),(1780,108202919603131817482592293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea3d9c4fd1615 0x14d46b9487d8302 0xdd41e3856f075a 0x2c2e19787b500e6) (w 0x2c2c484887d0f79 0x141424884930f86 0x1ecc4cc85f10c46 0x2a4c05b814d003a)) (q (w 0xcbc11b8b9d174e 0x1eec3e387af0f52 0x106c5d882ff0096 0x246449a87410812) (w 0x1d443ac80c70dce 0xfac2d68ae30ea6 0x2e6c22f845706da 0xd7c6ed846108c6))) (q (q (w 0x47c140846308c2 0x170c5e78274823f 0xb4409281c086bf 0x13f413a8277059a) (w 0x118c08f87ac8923 0x1ece0108bc6823f 0x2c2e0108029032d 0x2f1e27d84f90e8d)) (q (w 0x376e1d483ad0add 0x942106c20d0cf5 0xb026f5c12d038e 0x2dfc33d42c18b9a) (w 0x172c1be4ded9bd6 0x37be2fe85fb075a 0x65c2cb8dab1539 0x19ec096824d04a2)))) (q (q (q (w 0xb046f68def0592 0x98415f89ca9bdb 0x4cc09685c71242 0x28dc11680cd0d2e) (w 0x12c49a875d0c86 0x2b643a889190836 0x1b9c1f58409072e 0x12fa6f8c5b30ea6)) (q (w 0x73c28b4df38a9e 0x37d6099874d04a2 0x37c634b81311be1 0x1d7432186751bd9) (w 0x10241cb89350e2a 0x18dc31787530dce 0x1d4448c841b0096 0x25e456c83eb0b66))) (q (q (w 0x246420d804b06da 0x2b641f585b30ea2 0x37de2d084909bdb 0x321a40fc305103d) (w 0x4b44904df9857e 0x8c46f64921845a 0x190c099830d049a 0x1b9c1f584090eba)) (q (w 0x24826fdc5b30ea6 0x117415449218266 0x3784252844d182e 0x19ec31986670d4e) (w 0x65c11781e31bd6 0x9412682510326 0x1d7432186750262 0x246420d804b126a))))) (q (q (q (q (w 0x10241cb8ad90ea2 0x16cc3a986e707d6 0x1d743218df088bb 0xb1433d4df18b66) (w 0x37826fecae7054a 0x194c33e86691216 0x199c6f046518ca2 0x11360c9867b089a)) (q (w 0x242c48483df08f5 0x1994331867c87bf 0x84c10883df1bc2 0x194406b82c1089a) (w 0x2c2c22b8b7f08be 0x118c6a680210052 0x25b43ae867506da 0x12c49a8bb10eb6))) (q (q (w 0x16b43a889190836 0xf7e571809307d6 0x12c1b684631a2d 0x16b43a889190836) (w 0x79a328cae307d6 0x1a0434282130e6e 0x17ec6f783ad0b9a 0x98c0b0845f0bfa)) (q (w 0x2c2c0c9845716fe 0xf7c32880210052 0x19d4571836d023e 0xfac48c841b0eba) (w 0x16b43a889351762 0x242c4848b3883cf 0x173414485fa87bf 0x203c35682a88ca3)))) (q (q (q (w 0x199632884611762 0x194433283310d75 0x4b46f682310496 0x1d74321836d0262) (w 0x102423189190836 0xfac2308dfb08be 0x24d45d887530dce 0x37b2332c5ad0ea2)) (q (w 0x1994126823108ba 0x2ec43ae864306da 0x11762d68751126a 0x2f04332cbb10cd9) (w 0x1d6c4b6836d08ba 0x246420d804b126a 0x2b8c1f585ad0ea2 0x19a60e3818e88bb))) (q (q (w 0x37ba35dc2630552 0x9246fe86bb08be 0x18bc3548df91242 0x3346f880b11782) (w 0x79c231845d045a 0x190c33a8a3706da 0x12c49a8bb10eba 0x16b43a889190836)) (q (w 0x203a0f3cae307d6 0x17dc06b83ad0caa 0x2ec41b685cd0582 0xdb4336445d8096) (w 0x7b40c846bb9762 0x12940c8473796fe 0x45461d82110682 0x2ec42fe873713ae)))))) (q (q (q (q (q (w 0x275c1088090822b 0x1b0408a82c90222 0x2ec41b686850cfa 0x35c3bf86630096) (w 0x192432b86550206 0x115c22f845d0d76 0x2cc01080270052 0xa0408f84630126)) (q (w 0x106c02581e70506 0x192c48c893512da 0x1d443ad86750cba 0xfac2d68ae30eba) (w 0x152c596402786da 0x1a1408c40918982 0x35e19883350167 0xcc406b86850ba1))) (q (q (w 0x4461698a568207 0x456109820f0cf5 0x370208fc2110419 0xe5c2e341918542) (w 0x4c434b41e78812 0xa3c3a3420d8162 0x197c125445d84ca 0x35c13082310206)) (q (w 0x48443840d787d6 0x23e45e3822b045a 0x2f0406b84088207 0xfac22b845f101e) (w 0x31c1b681030662 0x1d4c373875d0c86 0x246456c841b0096 0xfac14185b30ea2)))) (q (q (q (w 0x2a746d640d788c2 0xf7c08c41038b8e 0xaa41468bc70e8e 0x1afc35e812d0d5a) (w 0x8c4188824b049a 0x21c2001c9190006 0x5640f1844d04ee 0x9340c9822b045e)) (q (w 0x40c098820d1bd6 0x101c00185c7153a 0x190c33a80c706da 0x106c02584630eba) (w 0xfac2d987511232 0x115c06b828315b2 0x198c20d400388be 0x2f043df880f1232))) (q (q (w 0x25b41b680030812 0x1d4c37384630eb6 0x1d4448c841b0096 0xa0c56c83eb0b66) (w 0x216a001c461004e 0x218442a885f0f1a 0x40e2318de681af 0xe001802708c2)) (q (w 0x21e208ccddf0f59 0xaa20f1c861173a 0x8c4117862f0d52 0x944230830d039e) (w 0xdb4204874d049a 0x83609984630506 0x2f043ad896d0cd9 0x2b64025820d06da))))) (q (q (q (q (w 0x1b9c3a889190836 0x2e2c1f5875d0c86 0xa0c2d987530e2a 0x241a001c0030266) (w 0x9c08141e383c6 0x2cf2001c4610006 0x146c4c4829d1b72 0xc0419b8260804f)) (q (w 0x8360228de28207 0x107c02480410325 0x2bc3d24041841a 0x127c01a81d8841b) (w 0x7661698b6e806b 0x494139428d90da 0xa8c1284301824e 0x152c3054311825a))) (q (q (w 0x120c2a58d7087bf 0x171e0b084ac889b 0x12622e8c0df0dc5 0xb3a325c4830982) (w 0x13f40e042cf89fa 0x195627e86a48383 0x1d2232bc4fd1419 0x13f4322466389fa)) (q (w 0x1a9627e8a088c8b 0xb5a0fcc4fd03f1 0x13f459442d789fa 0x1aee27e8a0a8d53) (w 0x4235ec4fd1099 0x13f44d7401189fa 0x5e27e80168d7f 0x2c7a00dc4fd0035)))) (q (q (q (w 0x13f459b473789fa 0x1d2627e87f28e8f 0x2fea2bec4fd0af9 0x13f43f547f389fa) (w 0x213627e8c408fd7 0x34124d7c4fd17b1 0x13f44be4a0989fa 0x205627e881492fb)) (q (w 0x33f2505c4fd1b29 0x13f451c4a0d89fa 0x2a7627e8cde9473 0x117227ec4fd1449) (w 0x8cc32f445d8466 0xdb404989788cbf 0x2074226881092f3 0x2896092880d1052))) (q (q (w 0x15bc2a4820f0ae9 0x2c7e00887348a93 0x179a594cae50e1d 0xacc12d4b378b26) (w 0xe0c480029673 0x1c4259ec01b0dc5 0x2dfe008801b002e 0x19825ecc4d306e1)) (q (w 0x2f04330c22d04fe 0x6c00b8b1e97f7 0x49c0918256963f 0x1d7451b892e9883) (w 0x540928b2899bf 0x2ca600c8127001e 0x95432a823912f9 0x19561598bfd04b6))))))) (q (q (q (q (q (q (w 0x1b623f5c7eb12e5 0x1faa67ec0110036 0x1fae1598bfd0c2e 0x33da5fdc3eb17f5) (w 0x131c6b04cf79726 0x4400b8b3c9a0b 0x107e19b841e967b 0x107a68bc5330c1d)) (q (w 0x141c247441f81aa 0x34160a38d049a9b 0x7024d1c0df1345 0xbaa6b0c21f044a) (w 0x1f0c1698229153a 0x11ca6b8c7af0f8e 0x36565a28a570782 0x1dfa27ec2d709f9))) (q (q (w 0x185c23d8d7107ba 0x16b43ad896d0f8e 0x118c00187ab1652 0x34c3d24d7188c2) (w 0x35c66b8846315c6 0x4400d80170039 0x17462e888769b5b 0xddc1b984e507cd)) (q (w 0x36e611f8cba87cf 0x70267ec01719f9 0x35c43504dc1859a 0x377e29c85729ae3) (w 0x378e65d85a512cd 0xc5364de789a6 0x48c5d388249bd7 0x1f1c5ce87ae9bdb)))) (q (q (q (w 0x2b461598ad09be3 0x69a14dc29b0381 0x25f40d44dfb9ac2 0x365e0a38d9709be) (w 0x1d443d28c911be1 0x324623085ad08c6 0x1ed43e1817513d1 0x34c61d8a2f0f5e)) (q (w 0x1e943bf801d12da 0x16b457184630eb6 0x37061688dc09bfb 0x2dc05e80f51bf9) (w 0x682648cdeb1922 0x55a6f5c17100e2 0x37f60d081a709b2 0x1ac26ffc4d90b09))) (q (q (w 0xc1c68d4c919922 0x1c5423f830a9a37 0x33e45578c7e8617 0xdac11e8dfa99f3) (w 0x13940bb8de71976 0x380655a841a9bf7 0x380e0938cbb1021 0x378a700c3351c01)) (q (w 0x18dc3324de3899a 0x106c05580b10096 0x246449a896d0812 0x1d4c3a8875b0dce) (w 0x35c41f585ad15c6 0x68a332c36d1922 0x1e92702cce102ae 0x115c23181030196))))) (q (q (q (q (w 0x246420d866505de 0x2b8c1f585ad0ea2 0x379e6f387bc9c0f 0x1f427284ff06e9) (w 0xcbc17f87b50f86 0x379c3da437588c6 0xdd409e8463065e 0x24d44b6841b1c0e)) (q (w 0x1d6c0638919138e 0xfac2d68ae30ea2 0xdd652c86651ae2 0x29b2332c6670dad) (w 0x374a1bac00306ea 0xb146f74dd3838e 0x72c31b862f0cf6 0x92c1cb8651005a))) (q (q (w 0x10ec1168409049a 0x10ec3364de784ba 0x379c5fd8a2704ba 0x9fc5138ad9019a) (w 0x97421d83eb0cc2 0x24643a986e70c86 0x1d6c4b68751126a 0x32446b88cf30eba)) (q (w 0x24d42fb437586ea 0x238a330c5ad0ea2 0x13dc0ac81770952 0xc14244466d89f2) (w 0x271c336827695b3 0x16b45718751018e 0x8ac0018375107a 0x1d4c369822d10e2)))) (q (q (q (w 0x13e41f584fb0b5a 0x1d42001c3751922 0xdd61168cf3178e 0x13ee50f895b1631) (w 0x1344336cd9b0975 0x2fee55784b895c7 0x220449e895b143d 0x15ca4adc35d10ae)) (q (w 0xac5a04c919486 0x118c00e4d718042 0x8dc52584909b37 0x30a66148bbc9bcf) (w 0x1b8a6f7c23704aa 0x240a703c01d08d6 0x2262704cb9d08d6 0x382404c80df017a))) (q (q (w 0x26f2704c0030f8a 0x382e1588bbd1b82 0x382c51a813f0921 0xc4108e091c17) (w 0x8dc6144e09846e 0x3b46288e069853 0x26406f8c291492 0x16f2614ce091bde)) (q (w 0xc045fe82df01da 0x2ff67048c291882 0x2ff413b81251c15 0x35a40d34bfd846e) (w 0x7041128dfb1853 0x16fc1028aaf077a 0x9e4268892312ce 0x310613b823d0b4a)))))) (q (q (q (q (q (w 0x16ea5fecbfd0d61 0x335442b4def89a2 0x12e266aca9f0bee 0x87c0d44dfb8a9e) (w 0x15542c44e0989ca 0x383623187c49c17 0x3832707c0d30fc9 0x14d45604e118006)) (q (w 0x293e52781c09583 0x293a211c32f0845 0x7dc35d8c1515ee 0x309a0fbc1a50352) (w 0x118c3da4a4f89c6 0x30562308a7295ef 0x309e24e8a170935 0x29c259ccd5f1671))) (q (q (w 0x254c3894e1389a2 0xc1423f8335091a 0x30543108ad092a7 0x118c3de4e159c22) (w 0xfac65b8e131c2f 0x4ac70a80a715ee 0x2ce67088c151672 0x2ce465bc4630f75)) (q (w 0x51c4e081f69673 0x1c417e8a1a83ef 0x51c23c81f700ee 0x38442028b3909ba) (w 0x11e67088d43182a 0x286e271861f0b81 0x285a59cc1c50ae1 0x285e24e849b0072)))) (q (q (q (w 0x38561e6833b14c9 0x215c4408ab5143d 0x118442f4a1f909e 0x217270cc479156b) (w 0x386e23c80031a86 0x15a40d284e310b5 0x1224095815900c6 0x256c27d8a1f06c2)) (q (w 0x2154518847f0dde 0x213c001885d07d6 0x1b34709888110ae 0x244c37886f50e2a) (w 0x11e4001885d1c32 0x1b34663880e80c7 0x380401186f50c6e 0x13ee1f589531212))) (q (q (w 0x331a377c58f1595 0x215a4a9c3b10d8e 0x33406a84fb1c26 0x2ff4424843b00c6) (w 0x2154001885d1c32 0x18e23c8a31109e 0x13ee22386210b81 0x2174031895b89ce)) (q (w 0x18e23c8e190006 0x146250fcc9f10b5 0x117c22b8ca90a66 0x1b343a083611102) (w 0x121c001885d0dea 0x1466427895307ae 0x21745138e131101 0x22242534e018006))))) (q (q (q (q (w 0x14cc5b84e1d90ae 0x163c70e8ca91932 0x1d043bd82ff19aa 0x1bd437b85190e4a) (w 0x178421d88611c02 0x217450f83d70ace 0x26fc27d884f0006 0xc42e806309ba)) (q (w 0x18e23c8e1917fa 0x19aa23cc1ed0a89 0xeac2b8438b8716 0xf743cf44fb8aea) (w 0x26fe26e85ba8a33 0xca50fc0f70ca9 0xc5c2504b71801a 0x111c4af4bfd8a3a))) (q (q (w 0x1024122848c92bf 0x91637387150da6 0x248c1de8d611851 0x5dc65d8de3047a) (w 0x3266197841a9853 0xddc1bd83b506b5 0x35860bb8ae299ab 0x32ec13c86011245)) (q (w 0x2ab417c4de382ee 0x38662688de29c03 0xfac182894b1211 0x387629d89929297) (w 0xeca70fc4690f85 0x1c8c19a89090b1e 0x1c0423d43b38a6a 0x9845e084090dce)))) (q (q (q (w 0xfac22f8457101e 0x98619883d706da 0x1b72391c0db04ed 0x68a710c0db01be) (w 0x69a711c123024a 0xdae0bb896706d6 0x32f24dfc9bf0f75 0x1022712c33d0676)) (q (w 0x1b9c12681e7005a 0x24d409e41e78d1e 0x115c0814e27938e 0x1dae3b589129c53) (w 0x26ee4dd8597049d 0xd824dbc409136e 0xcf43394e2b878e 0x34c43a433d82ce))) (q (q (w 0x72c0d846738fca 0xbaa717c2891c5b 0x38c611485231b82 0x32a2719c33706c1) (w 0x9845134e35955e 0x3842130c6e51232 0x208a513cc150c42 0x1bd437386cd1c66)) (q (w 0x38ce18283eb0de2 0xc1c18286370235 0x2a3a183ccd91a4a 0x91638a82450b86) (w 0x35e2547c0af0f91 0xfac23f8305048a 0x290c23d4d25866a 0xc141224a438ade)))))))) (q (q (q (q (q (q (q (w 0x1bc44df824588fe 0x385c1f5890908c6 0x1bc448449bf9bde 0x289c4df4245848a) (w 0x139c57b406380c6 0x18e51380630b76 0x26fe06989f716c1 0x138442085350f9e)) (q (w 0xfac41984470b82 0x289e4e383ec93ef 0x934413868d061a 0x8b4099847f0cde) (w 0x117c0ca466f84fa 0x9f411683eb19b2 0x24860988920832b 0xa74175820b031e))) (q (q (w 0x106c15d82bf032a 0x1a6433886f11afe 0xfac06680d503ce 0x19bc13e8161045a) (w 0x79e510841c832b 0x79c069820d0329 0xfac4fb816104fa 0xcf20cac22d06da)) (q (w 0x18c0ca41e781aa 0x2484405824c832b 0x35fc53c81e7057e 0x1b343d5816104fa) (w 0x1be437a8a370c86 0x8b41f584630836 0xdb40318195066a 0x4cc18289b8832b)))) (q (q (q (w 0x208c066826083cf 0x254c719841f083a 0x20e4420830507ae 0x20ec2dd84c30992) (w 0x106a130c36d07d6 0x1a342e589190206 0xfac1258cd9060e 0x106c7148408860f)) (q (w 0x1a3434989190dd6 0x197c490433d87d6 0x9f437686e5146e 0x166c37b841a883f) (w 0xaa422b85cd0206 0x1a9c20f84630812 0x4c431b86290236 0xc1c19e824d0396))) (q (q (w 0x9f40f380cd01aa 0x932066c3eb045a 0x1be4321824b1c5a 0x244c23182bf058a) (w 0x9f411680cd0ed6 0x1ef465587ba819b 0x46e069820c8207 0x1dac0f3c2c70f49)) (q (w 0x9f406680af0236 0xdb403185e104c2 0x20ca066c195045a 0x1e9208dc83b0d0e) (w 0x1a1c3de420d88c6 0x34c10642618f6a 0x1dac23181e6860f 0x46c13e822d060e))))) (q (q (q (q (w 0x3360318195019a 0x46e2f985050e9d 0x24d420e80c70279 0x1ef20cac919138e) (w 0x2f0440741e78992 0x254c719841b066e 0x1f0c18283eb07ae 0x2bc13085bb03ce)) (q (w 0x79e1b680af0206 0x3144130c44715ed 0xcf61ec8afc860f 0x168419e835f0f15) (w 0x26ec282829d0bda 0x1bb432181330e9e 0x1c6436686e5126a 0x31c18284090dd2))) (q (q (w 0x166e1eb847a883f 0x107c41d84c91082 0x1b9c48c8701083a 0xfac18284090dca) (w 0x40a20fc3070b76 0x3340f3841f08c6 0x111c3da40cd80c6 0xfac122810398a2)) (q (w 0x13543e141e7815e 0xecc122c5bb0f76 0x3341f581e70206 0x118c12241e7815e) (w 0xfac18383b31296 0x289a066c1e7019a 0x122c38e87130cea 0x79e116847f0266)))) (q (q (q (w 0x18340fdc1fb059d 0x1b43668a3a848b 0xb3c2ac860a8767 0xad43de87a90d52) (w 0x28ea20fc9470ba6 0x1dfc36687ab00da 0x327c3e1841b0dea 0x107c19a8d250f76)) (q (w 0x2bc08183eb151e 0x4cc4db410380c6 0x118c20f44d5860a 0x1bd41d9877e883f) (w 0x1eec64f87c31212 0xfac26a8463066a 0x107c5368947053a 0x18c08183070d42))) (q (q (w 0x247c22e4063819a 0x182c1e08b44819b 0x2d3c71241038ba6 0x2b4435843078836) (w 0x18e31080631abe 0x5ae0b581371b9d 0x329a177c2ef1a35 0x1d8a1d9c2730c62)) (q (w 0x2bac3a643eb8622 0x118c3df441f84a2 0x8042b0406380c6 0x135629182ce88bb) (w 0x54a32fc5d50bdd 0x13544ba466f83ae 0x15342c5467185ea 0x18e0318e108d27)))))) (q (q (q (q (q (w 0x1072350c2b3168d 0x14f44c946e5818e 0x14f429d86ee8dd3 0x1bae16085fd0bf6) (w 0x152c17a84d50b09 0x1f44f046ed909a 0xc740a8849c8ddf 0x1c6602d84ba8de3)) (q (w 0xc5c40a83e10b19 0x126c24c85d50fe6 0x1dae14185828ec7 0x69c03e80ef1851) (w 0x69a405ce2302ee 0x1d8a40ac9c112fa 0x146c5768bf10b3a 0x208e2ac883e8ec7))) (q (q (w 0x2004489c07d1381 0x254e2ac84b89297 0x25d66e080db0cc5 0x20524dbcc6d0fd1) (w 0xfb24dcc07d1472 0x1c543158725026a 0x4cc23f86990d3a 0xb4c2be49bb845a)) (q (w 0x271c49a8dd69383 0x27de5fd84ba93c3 0x208a510c4cb0dd9 0x208e35482b5059e) (w 0x37023b1c4d70ec5 0x5c36e4807900e 0x3812513c01b0022 0x1aa253cc86d02de)))) (q (q (q (w 0x1fca547c5850a9e 0x9fc6aa4aeb97e2 0x70451c8952968b 0xc5e18b8a1892a7) (w 0x23ea349c3e10d25 0x70247dc54b0a9a 0x2f742f98a198a46 0x2d3e2f7859d0bae)) (q (w 0x7021a2c54d0689 0x2fc62ce85d717ba 0x295a5fdc4c11929 0xf3c23d4c298ac2) (w 0x336629e8e1c992b 0x346e2f5859d19d9 0x1a6e6bf869b18d5 0x25e2692c9210491))) (q (q (w 0x40c61449798096 0xec429d8abc9853 0x4b41244abd8796 0x28c22984029abf) (w 0x114e2378a3e8147 0x351a51fc439150d 0x135c5fe4a87846e 0x351e21c8d9897fb)) (q (w 0x28121a2c4cb0689 0x7245cb42f385e6 0x1be1b6806e940b 0x25d2376c61d0dd9) (w 0x134c4dc49758032 0x7be13e81ee9373 0xdaa5cbc2f11ae5 0x13d46de436b89a6))))) (q (q (q (q (w 0xbc61788e249ae7 0x26ea6bcc6231c61 0x153c5fa49bb84fa 0x21ee0b2887a97eb) (w 0x29e21afc5a106bd 0x4cc1f64a798366 0x248613e892087db 0x35fa565cb8b1595)) (q (w 0x8045fa4d7f84fa 0x29e610e8a7897eb 0x1a6a1f6c27d07d9 0xc14204469b84fa) (w 0x13862708a7a8813 0x32f253dc1591b5d 0x28626ccc3d300d6 0x28662f785f30bae))) (q (q (w 0x36f64e3862b07d9 0x36661b08d9906c5 0x28a26e7c3d70f85 0x155c6174dd7855e) (w 0x9d26f7c4830986 0x75c6764e058b4a 0x17f270ec48317f6 0x1694299827b0576)) (q (w 0xcbc06384bb097a 0x246449a841b083a 0x1aec5ad81c09c4b 0x20a42a584b89c53) (w 0xbf2718c1250252 0x38ce00b801b0022 0x254a71bc59d0bdd 0xb5c13985a5047a)))) (q (q (q (w 0x81467c495382ee 0x38e603e88ac99f3 0x107a71dc07105ed 0x107e099868f0e2a) (w 0x5b244ec68f1139 0x324423d416d8086 0x38f616981029923 0x105271fc823128d)) (q (w 0x1fe44984e41806e 0x38fc3f447f98ba6 0x49413b4e438f9a 0x7fc5df4e45824e) (w 0x2efe23d81ff8752 0x3792723c17d0381 0x18ca724c5050ad2 0x29446f286a703e2))) (q (q (w 0x141428586510552 0x4cc44e8251049a 0x4c46f046338bc2 0x165c187848c8d4f) (w 0x120c26289f29bc3 0x38647018c409bcb 0x259a620c1770946 0x35862688d6100ba)) (q (w 0x68c67081db02ad 0x175418a877299c3 0x248c5294e038b3e 0x17dc15d8533097a) (w 0x24647128591122a 0xbe44b34a53926a 0x33e463f4e1985fa 0xa7c15189d698ff))))))) (q (q (q (q (q (q (w 0xfd418489aa99f3 0x8bc12541398272 0x12fc2d28272845f 0x245419785330576) (w 0x24d420e842112e2 0x13421049ab9232 0x362a712c0d504d2 0x16742d085c317d2)) (q (w 0x170c48c8935179e 0x5f406389aa979f 0x5c00d82f697d3 0x392e192831f071e) (w 0x1334529c17714a5 0x22141d687329c9b 0x9e2399c42112e2 0x1adc1894e4f80ba))) (q (q (w 0x1d5606387549ca3 0x394e2da83d718b9 0x25c420e81f11229 0x4b400247338e66) (w 0x16ea72ac133000b 0x1cca620c4d11882 0x3952399c919126a 0x395612e843b045a)) (q (w 0x395e1bf838308e5 0x106a72cc3f10839 0xdb41f8873312f2 0x193405a49799232) (w 0x372a05ac36d0c52 0xf4c2ba85730a22 0x2212288c6d7022a 0x922326c62f01a2)))) (q (q (q (w 0x294a6e5c0b50052 0xfcc6c64a5389a6 0x11ec22d8ba29b1b 0x56c50e4ba3872a) (w 0x27e467c8e5b858a 0x18bc5d1870b0c86 0x247c39980d50c6a 0x397605480ad045a)) (q (w 0x106a72fc4671325 0x36c6dc4e61959a 0x12fc1e280609b73 0x39842fe43c586a2) (w 0x36344904e61922a 0x1d743a88919146e 0x2daa731c99f0b62 0x8b47318b6b81aa))) (q (q (w 0x19442d8875d146e 0x398e2d88751126a 0x27e2732c29d0ebd 0x2ae2548c1331522) (w 0x107c3af8e67814e 0x343c0208cbc9cd3 0x8c4015830312f2 0x27e43af82510b32)) (q (w 0x19d43a9836d0266 0x1d4448c875d0c86 0x4cc24549798b62 0x1d7c6b582509a1f) (w 0x15fc04682ea9cd7 0x17cc5e7835f099a 0x15fe49a85ef169e 0x202e26682291015))))) (q (q (q (q (w 0x198a5a7cdc10cc5 0x2f3e15a86a917d2 0x2b431a4be985ba 0x27e2736ccf90152) (w 0x134c0d44e6f845a 0x103a738c84300fa 0x226455d8e738172 0x314a73ac78f1042)) (q (w 0x37da629c6a905ba 0x314c2f985ef0a46 0x2084690878f1cea 0x39d604081d09bef) (w 0xc6426b8bad1a25 0x2b41fa4bad8a36 0x1ff2178c2f11a27 0x39de2e981d91cae))) (q (q (w 0x39e6410882316c9 0x8c61288231170d 0x224e4398b011125 0x33ca73dc3fb0819) (w 0x21cc5808adb95b6 0x26f466587849cfb 0x365461483fb1cf6 0x239419a8e7d05a6)) (q (w 0x1c2273fc81d082e 0x58436a4e818172 0x333c05683ec9d07 0x1a74347862b0e4a) (w 0xfb613e822d0d32 0x1622315c8230ce1 0xb0c6e84671876e 0x58456185b28d3b)))) (q (q (q (w 0xf0c6f5808a9587 0x154c104812b0c1e 0xbac14e86a90492 0x1b5449781590576) (w 0x8b43ae8751146e 0xbaa045c22901a6 0x33ca1e1cb8109aa 0x251a045c27f0116)) (q (w 0x2eb441c44d5853a 0x20f44eb8833026e 0x59415e8635066a 0x24bc281842102c2) (w 0x28dc48c89c70daa 0x9fc2d9875d0ea2 0x2b4069825d0876 0x2d1412480a70152))) (q (q (w 0x8b4003808b09aa 0xb7454e44d584fe 0xf0e11483c30a07 0xa7c57681ef0fbd) (w 0x1f626e8c29d0546 0x1f7c0538bad1b5e 0x271c6e889f9168a 0x16cc3ae87510c86)) (q (w 0x13541e187cf02c2 0x135613f822d0ba6 0x235a045c0070115 0xa747368aed199e) (w 0x2b40024bad91c6 0x2eb44fc8b450492 0x2dac6c6815b057a 0x190c48c86d5125e)))))) (q (q (q (q (q (w 0x16cc3ae8751146e 0x2cfc3f0808b1076 0x8b42e984d511c6 0x1612e843b04fe) (w 0x34c0458ac30f55 0x9fc00287bd0f4a 0xcd448c8420800b 0x13942d988010ea2)) (q (w 0x49409182290346 0x2b0c3f6408b9022 0x20443e680d30116 0x2d12002c27f000a) (w 0x2e8226ac29d014e 0xb3c54e4ac385fe 0x14140998b98953b 0x140c5768b8110da))) (q (q (w 0x27041e1876b105a 0x27021e1c5d31652 0x141e1886f1022 0x132c1dd8356800b) (w 0x4940948e31097e 0x174c675862b002a 0x249a1e1c5f50a96 0x1bdc20e83e916f6)) (q (w 0x249e069892f0d3e 0x1bdc2c7877b0bfd 0x22bc19a8421196a 0x2cfe29982011236) (w 0xfec22a8105081d 0x5c46fe41058baa 0x103c05c80f51132 0x2e471d41719996)))) (q (q (q (w 0x1034665840f1bfa 0x68401d841488ab 0x26f407780eb0f1e 0xad46e086a902de) (w 0x2eb641082ad0fe6 0x1bd46d78c3d0841 0xf641b286cd0d8e 0x37dc457833500da)) (q (w 0x37045d688430f3e 0x2eb64738821056a 0x20846bccd790be5 0x37de11086be9ba3) (w 0xbac6fec9371b81 0x20845d68df71c77 0xed40828772975b 0x13342c58a0d152a))) (q (q (w 0xb1c13e8926820b 0xefc25f4927853a 0x9cc10485a500ae 0x249c43a8dc102fa) (w 0x11d43f281051086 0x1fcc15a8905082e 0x2084354854f055a 0x146c2608e1c80af)) (q (w 0x148c0b882da820b 0x17bc2f9859f0bae 0x90411489731016 0xc420b8c057082e) (w 0x1cc4316863b015a 0x16442ff81f30a8a 0x108420e83af008e 0x196c37b877d022e))))) (q (q (q (q (w 0x28dc07e80ff0d1e 0x24bc69b86990d3e 0x8b416380d304fa 0x21d44108e3a808f) (w 0x225c47884a3008e 0x210c6fb81f38ace 0x20843f287c502e2 0xbea02bc057120a)) (q (w 0x103c20a83fd16e2 0x924053812b1bd6 0x8b413f80070496 0xa7420b882904ba) (w 0xebe2d3827282e3 0x3ac0d08bc30822 0x268c4de80db01de 0x5c443c8dc102de))) (q (q (w 0x8a441482b50d52 0x9fc66f8cf282e3 0xefc6bc8878877f 0x1fa441489730576) (w 0x3a0a0b8c17108eb 0xfa45bd45ff81a6 0x18b6320841d0496 0x314c1f58abb16f5)) (q (w 0x78431680c701a2 0x20a414e86a90f92 0x1d74321889f11f2 0x1d442ff88791232) (w 0x5c4423876b0b66 0x33820b8c7e911d6 0x133451c85850a36 0x21d45998ad68c5b)))) (q (q (q (w 0x23945788e7c8cb7 0x105c07884fd0a06 0x22a27ec443056a 0x1f3459480d304fe) (w 0x22e4a384fd103a 0x13bc2c58d6307c9 0xb3c3f985530f1a 0x110c15a82ad0d52)) (q (w 0xcd441944fd9836 0x246406984210bfe 0x1e641ec88a8913f 0x1e041ec87d8924f) (w 0x13f627e8946941b 0x36bc21082d31879 0x22b457888411126 0x224e48c841711ca))) (q (q (w 0x20443e6889f1651 0x1d4451b889309fa 0x1dac22185b30eba 0x207471f408b8116) (w 0x22e20b808b0786 0xd5227ec0d315b5 0x13f443c816f1b82 0xcd423a82b50d52)) (q (w 0x1fa441484431166 0x227e733874e86ab 0x9e46e082dd126d 0xd943638daf02b2) (w 0x3c43cf83d900da 0x18c4a083350cb6 0x196e12088431042 0x2b41848069005d))))))))) (q (q (q (q (q (q (q (q (w 0x18dc04181370112 0x3f41be8aa10c92 0xf446e6402f8202 0x146c6ff4069805e) (w 0x2a5c29f806911ba 0x7844788897167e 0x1bd439286cd1232 0x45c08986f70ef6)) (q (w 0xcd421086f90cba 0x9b40b382290f8a 0x34c21086f9146e 0xe1443a822d058e) (w 0x250419a88210d52 0xbc46e406980c6 0x59c04384671312 0x9b4089811702ca))) (q (q (w 0x1be448c8a370cba 0x8b4069879f0842 0x25cc6e882bb10ea 0x250419a87c500d2) (w 0x196c478889700c6 0x3c4331402f8fca 0x210c023887505a2 0x1f143f9854f0c5a)) (q (w 0x90415a82ad0d52 0x208447888970ace 0x11c3e2406991ce 0x11e47888970ace) (w 0x7cc11382e10cc5 0x11c43a80f10f8a 0x1f94017806911ce 0x180c5ad82da808f)))) (q (q (q (w 0x210c4b980f91016 0x1f9420b8069008e 0xbe482802f11ce 0x11e1f4859515d1) (w 0xacc15a87f11539 0x356c2ff875080d3 0x1a44a340878502 0x38dc6f98e2880d3)) (q (w 0x211a044c2b3056e 0x222043c0870176 0x1b542108159065e 0xa046ad87511232) (w 0x2ec42388611052 0x2184069808711d6 0x22667a8878810f 0x1d4451b89191a05))) (q (q (w 0xa0407ec5b30eba 0x45e0608ad08203 0x7ce0d981b705b5 0x333a15bc27d0b05) (w 0x1c7433a86430f66 0x8b409981e7198a 0xa742f641e782c2 0x2c6438f8a628bff)) (q (w 0x18b62228a1a8c07 0x39b2324c2ff0e9d 0x8b472d869716d6 0x104c05380268cb7) (w 0x127c6df8412804f 0x1aa43f98e0a8d8f 0x84473a471f855a 0x28e60b08b189437))))) (q (q (q (q (w 0x3f606982c701f9 0x167c1598ab915a5 0xb1c1df4a979332 0x28663548a18953b) (w 0x48c09382b304a5 0xc5622183149543 0xfec73d80f70825 0x210454888da9573)) (q (w 0x2b5e1c782fa95a7 0x2e0a56dc92f0fb5 0x27e45cc83031b56 0x2ba623f81331026) (w 0x1a5633a81610d29 0x16ac002c08b0009 0x105c1e18af18ace 0x98c48a43c380d2))) (q (q (w 0x2cfe6d78add1212 0x24d448c8833108e 0x2d6e3b585b10ea2 0x2dc60998b8b0d29) (w 0x1d4c38a875d16b6 0x1dac2d88751138e 0x211c54e87ce96b7 0xb0c73687c896f7)) (q (w 0x2e2c1b68a9d077e 0x1f6472e87a4953b 0x27e45c58a9d0fd2 0x38945bd81331006) (w 0x1c543ae8643146e 0x16c43a889190ea6 0x2a761b6822d0ed6 0x924014862f1745)))) (q (q (q (w 0x1d6c4b68643168a 0x8b47128d8d06da 0x1d7451b87511232 0x1aac5854b458b62) (w 0x19446c686ab816a 0x190c33a8e5b0cb6 0xdb43a889351232 0x16c43ae8a3716d6)) (q (w 0x159c54e4651845a 0x30ec3c3465b96b6 0x1d6c4b68a9d9066 0x22cc61d87a296b7) (w 0xfc429f8ae896f7 0x2ba648489570b32 0x1adc20f8b0b061d 0x116c6118679170a))) (q (q (w 0x18c2f08ae90f6a 0x271c3ae86430cea 0x223c23f875b12da 0x1c545c587511232) (w 0x2e641cc85b10ea6 0x2d6c5bd881b0266 0x16c43ad896d0ace 0x2b4326481b8ed6)) (q (w 0x2d6e5d1841f0152 0x11ea5c2cc3b0efe 0x223c5c28a0d941a 0x4cc5c587511232) (w 0x1d6c4b687530e2a 0x2fa42bf4b858b62 0x2dec5c288a910ce 0x16c43ad896d0ea2)))))) (q (q (q (q (q (w 0x20045ad87a88aff 0x4cc5c5857f0f9a 0x1d4c38a888f153a 0x1d6c4b687511232) (w 0x196c40d876b0b62 0x30ec3cb457f8786 0x1d6c4b6857f114e 0x1fa22bfc76b0b62)) (q (w 0x21840448087810e 0x196e0608a968113 0x1d4c38a881b8fa2 0x2a7632d884e952f) (w 0x1c5432d8c3b0f11 0x16b43ad896d0ea6 0x1d4c38a8a9d0afe 0x1f7a54ec57f0b5a))) (q (q (w 0x1d4448c89350406 0x20e41408b5b8b6a 0x2a74470885512d2 0x1a21e1c3c30afe) (w 0x211c002ca21000a 0x15fe3f685670b56 0x1b62510c2030f9d 0x2fa46298abb1ce6)) (q (w 0x110c69082eb12ba 0x1fb450c82d10442 0x24d42bf8a21105a 0x160c2d887511232) (w 0xe545c3811a8aff 0x2e1c732411b80c6 0x2b8402080930236 0xe5420f80a7008e)))) (q (q (q (w 0x1c543ae867500c6 0x25b43a889190ea6 0xd7409985ad0eb6 0x1a404440478ed6) (w 0x2261e1857f008e 0x24d448c8203152d 0x15fc02385ad0ea2 0x14140978a1a8237)) (q (w 0xa742f5845b1326 0xbac1af87ad079e 0x78411082d10f12 0x212451982c11432) (w 0x196c690881b0fe2 0x1d7423d83951762 0x223c49a87530e2a 0x1d6c4b687511232))) (q (q (w 0x46c2bf80470b5a 0x46e6908d9e808f 0x11e1e180470111 0x159c2d5800511c1) (w 0x145433b4005901a 0x4b410880810e56 0xa7422d89930cf2 0xbac3dd82c1079e)) (q (w 0x159c2f087df0f2e 0x11ec1ca888711b2 0x8845ad886d05a2 0x27144068a1903c2) (w 0x1d6c4b68751126a 0x1441c876b0b62 0x18f43b789e28113 0x1f7c108c2c701a6))))) (q (q (q (q (w 0x21544c689690a2b 0x11c41c80050112 0x37a466240058786 0x2262658692808f) (w 0x1d6c19a83c7148d 0x16c441983c38e3e 0x20ec17f83191c96 0xad415981050d8e)) (q (w 0x26242ce859f0baa 0x143f6851b187e 0x16c41e188b28aff 0x23ac17f83191c96) (w 0xad415981050d8e 0x20a42ce859f0baa 0x146c3c68c3f1312 0x363415f8d248787))) (q (q (w 0x1fd231ec22d16d6 0x18f427f871f0602 0x190c51b80271c96 0x223c3ad896d0eba) (w 0x167c28d8bb11232 0xaec4c4829d0baa 0x24d461f85c30bf6 0x9e1e185b50ea2)) (q (w 0x162442788811c55 0x1b1c3f984d705fe 0xad408287f11a36 0x16744c4851b0566) (w 0x9c61f85d70b3e 0x30fc2e185f70a66 0x28b43a889350786 0x2482013c5b50eb6)))) (q (q (q (w 0x18f41248b6b190e 0xf0e5d8822d1b1a 0x9e00280270afd 0x1fc419287850921) (w 0xad415986c71666 0x33a42ce859f0b06 0x1dac28d8c3f1312 0x1600280270b56)) (q (w 0x25b44208a2f0f0d 0x15fe2da80278eb6 0x2a4431eca2f0f2d 0x1d74321829d15a6) (w 0x1d6c4b687530e2a 0x5b40c7465b8b6a 0x19de517878882db 0x15fc32d869390b6))) (q (q (w 0x16d4282875b12da 0x211c73488608d8f 0x5fc1ab472b91c2 0xc5427984b9096e) (w 0x33f454f86a91076 0x1dbe20b87ed1082 0x196c734856911b5 0x25b423d8753053a)) (q (w 0x213a32dc5b50eb6 0x216c58f8c4f062a 0x17dc299876f0cb6 0x175414e87530e56) (w 0x17ac2ce859f0b86 0x1d4449a86c71262 0x1415985ab0b6a 0x216c1ee87888d8f))))))) (q (q (q (q (q (q (w 0x25b432d86928edf 0x24d42fb80270eb6 0x1d4c2cf872b0ea2 0x1ff42e185d3053a) (w 0x1b1c15985b506fe 0x25b433b4027800a 0x19de2d6865b8eb6 0x9c159876b10b6)) (q (w 0x160c2bf4027800a 0x1dac44f841e8d8f 0x18f446d441f8e2a 0x18f420f86928c7b) (w 0x1d4c2cf85f30a0a 0x17bc2d6875b12da 0x21cc10187e2883f 0x168461a841e8c7b))) (q (q (w 0x1401386c70bde 0x107e64c8372804f 0x71420980a704a1 0x15c467e821907f6) (w 0x1a2c52b85330aba 0xf744198b490632 0x20bc23d8e5308b6 0x1fb40fd883d0b06)) (q (w 0x24c4293850503c2 0x1d64321896d0e82 0x20ac2d8875d0eb6 0x211c35482b30f56) (w 0xa742c187ed1082 0x157618c8ab88433 0x149c71e8c051126 0x2c04134468b9262)))) (q (q (q (w 0x2394439822d02c2 0x1a2c2d8875d146e 0x16c43ae8751146e 0xacc411885b0ed6) (w 0x9c002881d1202 0x2dac05686368d17 0x28dc6c6822d1062 0x16d43a889190eba)) (q (w 0x1cae221840c8d27 0x1a4c3fa82cf14ad 0x14cc088843b1692 0x1d0414e857116a2) (w 0x14143fc847b0eb2 0x1d6c4b6845b1262 0xfa46d247878b6a 0x29c5a483751156))) (q (q (w 0xdd61b688310d26 0xb4c6ca855d1649 0x1e1c1ba84170f16 0x11ec1ee8e53053a) (w 0x16d43ad896d08b6 0x25b423d83dd0f12 0x2d21bac5b50eb6 0x20c41248b6b0262)) (q (w 0x190c51b8d8d045a 0x16d43a889190eba 0x1ebc3d6829d00c6 0x193c2248dad1c7a) (w 0x18c2f083750f7e 0x25b423d83cd072a 0x1d4448c888f0eb6 0xacc49885270b6a))))) (q (q (q (q (w 0x25b423d83dd0f46 0x28ca1bac5b50eb6 0x2c7c13c8ab9064a 0x7ec0888e3d0402) (w 0xacc59481c11666 0x24c429387f9055a 0x78e4c781e28223 0xdd43b582810222)) (q (w 0x1a2c2d580630bc2 0x44600280270432 0x211a10ccd8d0169 0x4445b242ad928e) (w 0x17bc2cf872a86eb 0x157672988b30632 0x2402345c9010ed6 0xa040f1455d8aba))) (q (q (w 0x18c2f0868b0aba 0x140888375055a 0x318c3174111804e 0x92405680a90b32) (w 0x1b5c4c9812d0622 0x1f0c354845b03c2 0xe54447829d103a 0x2a4021806e83c7)) (q (w 0xc440cb818f015a 0x116c4c9812d0426 0x223c3ae86430cea 0x11ec0ff83951762) (w 0x1d4449a82c11232 0x1d6c4b68a2f1ca6 0x7843bf80438b62 0x1d6c4b68a2f0d52)))) (q (q (q (w 0xb24635406f8b62 0x20046f280431022 0x394c03781230f52 0x1d7432182c103c6) (w 0x25b423d81ff1762 0x1d4448c89350eb6 0xa3c16540438b62 0x1e02037cc6b153e)) (q (w 0x16c43ad896d145e 0x16d2021c0430fc6 0x1b1c021885b0cb6 0x5f46d140438566) (w 0x324448c89351112 0x28bc1ee82170dfe 0x1fc46e086a90f12 0x10c3b58b3310b6))) (q (q (w 0xacc15a86c70b56 0x10e00280270222 0x78e54f85910329 0x1caa147c3e90dc9) (w 0x1e7419082ad8632 0x25b423d85ef0b3e 0x9c02185b10eb6 0x91c32842cb800a)) (q (w 0x190c51b83c31cc6 0x2ec448c888f0eba 0x91e2da8751126a 0x167c1bac2ad0f21) (w 0x1d6c4b68a2f0bde 0x9c1658e530b6a 0x33d443940438086 0x141424c42cb90b6)))))) (q (q (q (q (q (w 0x22242ba8483098a 0x85c3828c910e82 0xc643c48a2f07ba 0xa041658c4f109e) (w 0x60413943c3822e 0x1dac1e185828abb 0x44401380050086 0x9e0b089e0800b)) (q (w 0x25c2021c15913c1 0x14d45b981950832 0x44649a89c71232 0x15fa0cac2df179d) (w 0x25e216fc0050c46 0x2ba405480ad0c9a 0x1d743218df5168a 0x1b5c4e387530e2a))) (q (q (w 0x11ec0ff86850e5a 0xe543a88919126a 0x16c43ad896d08b6 0x2214065864c8787) (w 0x19360568b9e8aff 0x194638a8df50ebe 0x12236c6fb08d9 0xf0c328465b8c46)) (q (w 0x16d43ae86430ea6 0x33d431e43c386da 0x42c1e1465190b6 0x1cb435a86511bea) (w 0x2ecc0ff86850dae 0x18c2f088ed11b6 0x1d4c38a875d0c86 0x25b43a889351232)))) (q (q (q (w 0x116c1b685b50eb6 0x1d7c326825083ff 0x31dc3c443c38266 0x19363c8844305ce) (w 0xa740858e491139 0x1b5c35a864d0786 0x1d4c03187a31762 0x1d4449a875d0c86)) (q (w 0x1e5c30b836d0b6a 0x7fc72983cd07ba 0x116c1ca82df000a 0x16d43ad896d08f6) (w 0x8c43af41ff8cb6 0x35aa118c13313f2 0x1ed4319874f0886 0x190c23d8e531c92))) (q (q (w 0x24d43a987150eba 0x16d43ad896d0ea2 0x4443de81950f7e 0x18c2f082470f5e) (w 0x185c3e485b50ea2 0x80c3d241958f52 0x6543d6897b1be2 0x178430b87c30f92)) (q (w 0x1d4449a891900c6 0xc245a041958b6a 0x654002424780d6 0x6560ff865b05be) (w 0x1eea1e1c6170f91 0x37620cac1ff032a 0x38920ffc88f1b1a 0x28dc31b81ff0c82))))) (q (q (q (q (w 0x24646c6888f0eba 0x24645df41ff8ea2 0x1d6c4b68751126a 0x19365d888f88c67) (w 0x278463581e900dd 0x7c42a2406f926a 0x1cc20f45458bee 0xfdc206870907d2)) (q (w 0x22b418c84431a42 0xf1c3a88919095e 0x16d43ad896d08f6 0x2c2c0e7810c883f) (w 0x275c10980831626 0x1734065810f060e 0x1bc4b8815d0b22 0x9c4f08c6b153e))) (q (q (w 0x1d7432c86750a6a 0x1d043a889351232 0x1a0c35786850eb2 0x25b422d847b079a) (w 0x2e5a037c5b50eb6 0x20e20d841d0096 0x1bc04183e906e9 0xf3430b864d0f46)) (q (w 0x116c20f8e5307ba 0x1d4449a891908f6 0xdb42da875b12da 0x20e30b88f880df) (w 0xf74086c6170f45 0xc1e2f0810f9766 0x1d6c4b68dcf08f5 0x65416f865b00de)))) (q (q (q (w 0x1ef21bac5b5000a 0xc642218371098a 0xdd43e18a9f0f6a 0xfc42e5841b065e) (w 0xc1c5d886330c9e 0x1784447847b078e 0x1d4449a891900c6 0x1bc2da875b12da)) (q (w 0x140ca82df0cb6 0x16d43ad896d072a 0x128424184f0800b 0xbfc282812b093e) (w 0x1b457e8575032e 0x1442037c35d042e 0x21020cac2c10afe 0x33dc21042df8c46))) (q (q (w 0xc1e48483350b2a 0x34721bac9151211 0x33d4437441f8632 0x313c16544a190ae) (w 0x160c140865b0ed6 0x19dc16544f1800a 0x142c182810ed6 0x25dc4a4464f8cb6)) (q (w 0xacc61a8cf50b4e 0xa0403184f10c9e 0x112a002c0050b06 0x16541f884a709ee) (w 0x24646d7890902ca 0x2bc4475444b938e 0x153c50c44f18c46 0x1334718864f8b16)))))))) (q (q (q (q (q (q (w 0x215a328c2290c46 0xf24225865109e2 0x1423d8395078e 0x159c3ad896d0ea2) (w 0x142da80bb06da 0x24d448c8b3e8897 0x11ec1e3864e8ca3 0x1334711864f8c46)) (q (w 0x112c10886510fc2 0x16d43ad896d0ea2 0x2bc2225c0050452 0xd540b846518c46) (w 0x14311865108ea 0x188c034808682e3 0x21e0b884f080d3 0x21c2668e310c9d))) (q (q (w 0x141148069010f 0x246c100858a82e3 0x188c50c87d909ca 0x246c40043558452) (w 0x42c1244475824a 0x13940d4812b133e 0x1f643d2822d00fa 0x112c0b882110fa2)) (q (w 0x25b43ae86430452 0x1405d85b50eb6 0x24040458e7e82e3 0x2402045c0050b56) (w 0x112e729881d1c7e 0x394c225808b10b5 0x3652045c0050176 0x1fe416787fd0706)))) (q (q (q (w 0x13f2225c4170ba6 0x23ac3f4845b05e2 0x112c470864d0f92 0x363449a875d0c86) (w 0x5c41ca87511232 0x8b42da875b12da 0x193e1ee874289e3 0x640078015103a)) (q (w 0xea422d8b968ca3 0x128c27e864d0f92 0x38942788e430896 0x24643ae8a37045a) (w 0x19441ca8751126a 0x1d6c4b6847b0116 0x11ec3b781710b6a 0x5c42da875b12da))) (q (q (w 0x2d22045c0050176 0x7fc1d4c47b08b6 0x2384430822d1a26 0x185c5d980830786) (w 0x190c1b685e10116 0x16d43ad896d0eba 0x18f2041c0050176 0x1f7a045c9351232)) (q (w 0xdb41d481ff1a26 0x1d6c4b6875d0c86 0x22c49a8bb1045a 0x1e942da875104ba) (w 0x1f440b880830422 0x20c10880050176 0x22e05681388107 0x21e0028229010d))))) (q (q (q (q (w 0x4e63e98e4d0fc1 0x5c64368e4d11ad 0x5c4045857f0271 0x6245d18667060e) (w 0x2ec44e3891906da 0x11ec1ec877f126a 0x9240568de08117 0x29e209cc13704a2)) (q (w 0x4e20b8c8a709ca 0x1a144c986b519f2 0x246a09cc45b0dae 0x1ed43d781ff82de) (w 0x78416081710272 0x22c23a8a1906aa 0x18cc23d8395078e 0x1d74321836d00c6))) (q (q (w 0x1d6c4b687530e2a 0x1d4449a8bb10c46 0x1d6c4b680870b6a 0x1404180bb0b6a) (w 0x213c0ff8a18810f 0x21243f887891876 0x1d6c4b68623010e 0x20c00280bb0b6a)) (q (w 0x21cc73b8900810f 0x1e2c73b87a28117 0x43c0b8c08b07ba 0x43e20b85e108f6) (w 0x17f21aace53095d 0x239409c85410592 0x22b43f18a530582 0x24d45d888db10e6)))) (q (q (q (w 0x4443cc4139872a 0x1e2c3c8879714a6 0x1d6c4b68751145e 0xf0c09c87c28787) (w 0x18c319847b06aa 0x1d74321875106da 0x1d6c4b687530e2a 0x21c08780050b6a)) (q (w 0x16d43ad896d0106 0xd5605f8e808273 0x12845298e53109d 0xb2c42a88490222) (w 0x20c043810f0272 0x25b43a880050176 0x20c2041c5b50eb6 0x370c36b40879b96))) (q (q (w 0xc1c2c883f10cce 0x2ec44e389191212 0x37c07d410f926a 0x26442218d210d66) (w 0x21cc71c88ad10b6 0x1e1407d4111903a 0x35c405a4139882a 0xc1e3118d588597)) (q (w 0xf1c225c4d90a36 0x1e743ad896d08f6 0x14729847b07b2 0x16d43ad896d0106) (w 0x12be19087908943 0x110c03e84df06f5 0x112c25744f18632 0x11ec225c3c709e2)))))) (q (q (q (q (q (w 0x16d43ad896d000a 0x216a041c4a10106 0x24d410180bb00d2 0x9fc00285ad0ea2) (w 0x2ec3e840698106 0x1d4448c80690943 0x1413f85ad189e 0x543a144af8106)) (q (w 0x249a2c8c019001e 0x270440587a3021e 0x62420b878b0b22 0x1e741ec835d06da) (w 0x25b423d839507b2 0x16b462787510eb6 0x1eb2087c4af000a 0x24d41ba44af8176))) (q (q (w 0x2ec3c443759232 0x9fc002806907ba 0x25b423d84a10106 0x143a8875b1232) (w 0x213a034c08304fe 0x1a42d644a18176 0x9e4147845480d3 0x8a41c2816f05a2)) (q (w 0xa3e3118a190366 0x1f469081571c11 0x28640d9828f10ce 0x22a147c4750c46) (w 0x2822045c5e11766 0x37c17182d106be 0x4e405c87091346 0x38e42218d210116)))) (q (q (q (w 0xe1620b8873115a 0xf741e1810d02e1 0x105c1478651070a 0x904034810f000a) (w 0x11ec3a889351232 0x4362d6875b12da 0x216408883a9095d 0xdb403180bb051e)) (q (w 0x1d443ad891912da 0xa14351810f0b5a 0x1a404180050312 0xc5469088948107) (w 0x21245328b1f018e 0x7dc4a5832f076a 0x137c1e38e7b06ee 0x20c278831907ee))) (q (q (w 0x14250844300fa 0x112c0868069021e 0x16b43ad896d08f6 0x342a002c10f000a) (w 0x255c47140698886 0x13dc0d5408389ee 0x7b4612410d89ea 0x20c4ab8b190cfa)) (q (w 0xd8401283128107 0x35cc2ba410f86ca 0x21e11680868223 0x78a0b8c4df03ed) (w 0x188c4b941ab926a 0x27ca0f1c2b3100e 0x6ac3a841f789be 0xa161fe8e728357))))) (q (q (q (q (w 0xa3e1cf839d0931 0xc5640a82cd0b71 0x171a1c2cda70b5d 0x33fa1d4c28117a6) (w 0x2a843f843c3817e 0xf841f180108897 0x128625284fc88ab 0x29520d5c1ab0b59)) (q (w 0x2c6c71442cd859a 0x24c05a44a58d76 0x239c0f3885c895f 0x34fc457459191ba) (w 0x16462c888428b73 0x142c886211a7d 0x27e40f28e6c8b23 0x19c6bf8a23199e))) (q (q (w 0x1f1451b86750c86 0x58411687290c06 0x210c473885d1472 0x16e469f800511ba) (w 0x23f2033c36d000a 0x256445788e71b6e 0x180e31086230bc2 0x180c2c884f500cd)) (q (w 0x148c0454067800a 0xaec6e082cb06ea 0x333c4fc82791cda 0x5742cc83f3018e) (w 0x2424210815902c6 0x190c48c8daf145a 0x331438e87130e36 0x217443a8133066a)))) (w 0x208446e884311ce 0xdb4031841711e2 0x45c505000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,169882667114549),(4,1805979735667294212),(6,117659959222405),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(19,15237582624166085320745),(23,5192925808548493362882815583772725),(25,118760477474949),(26,71335072983970160288530573),(32,846840450591954385373912924167),(33,1860078463848685671),(35,886472666585048120431806390313),(42,13825663119),(43,348491351847970878495122460197386233503797),(49,16979255381),(51,344404307601386261465727046887704472518711),(52,959377232891134100),(55,33618195383758859511485768336414131217889608671249),(65,3992146471252161624255490651304732565120294978),(66,47522050972915565068371924547673440273),(67,51177732217273365512439038432784826374),(68,9445818460256972906672),(69,2821381867105154292262036503685785537219067958),(70,105014636109975),(72,1148550411634647238),(77,7342691439533838475398),(81,117661972979867),(82,7748447747163028619411),(89,262474119626695511910847709250),(90,3099179116718851145732),(93,14295670953),(102,124825206806376518156476454),(107,6641395388265725198388),(126,4686017978109652295711),(128,4464503913093844508694),(129,1153061709319626942),(130,76473450461726243993059496),(134,202326246514768),(135,812186592452325406393152118854),(136,61146779968482434510751544350584733742),(138,14610330271413866733609),(139,140754468642997),(140,675609216962428956),(141,8412674674845386449064),(142,972895731106570423),(143,14610298719827592028177),(144,140200014921878),(154,13134536697925339521029),(156,65289853396413177886998660),(157,136904567357609),(158,115465624466195065928032359),(169,810742502202318980),(170,1026915284316102788),(171,1026919682631049348),(180,262460819745340580137078677510),(181,17614340000011127101951973209923690502),(182,49187399125022055856702240644382621705),(184,9335083936124767641736),(193,819750800968704134),(194,1035923583082487942),(195,1035927981531652230),(200,11363757331797856657444),(202,285879954586986238289696171750609059346438512319913988),(207,631419243840446821342454792354),(213,6752080354658409570391),(214,1121518367436087446),(215,7969961830873889407109),(216,37480611392548597035008028),(220,633898146676441616215547707565),(224,102266259734690),(232,130870204740245898366582796),(236,140204712902839),(241,9335137969424691437730),(243,32644797613768524266119209),(245,11437233557518980341775),(247,886396201694690895436865437737),(249,139650796011693),(250,128452426897000134244352014),(251,8449626716386238996644),(252,105015844151461),(253,1148557008569884834),(255,1085478023397236905),(257,14094852773211485429791),(262,696350),(264,572004985190408223),(268,846777284107077443972833001476),(269,33853833920188962826453008),(279,11363464597822077575188),(280,567642165350694443185681472544201622495238),(290,77380661434362019100475554),(291,12101573074641595211781),(304,136903760977992),(312,1144052860663316666),(322,14497259667),(326,9408979013656820613174),(327,1044961022799651021),(328,126035017979635242799349786),(333,619027450555899340452879679642),(342,125908377288905),(347,92362802389045),(348,138551150149807),(352,210015244214303),(358,1126003273486491802),(359,140200551743650),(363,1148522920622260386),(364,1153061707843035311),(367,1157564203730337832),(374,80273342496835),(375,262470492295739760873408970758),(376,28135088598328521798953154800358904207786746552338),(377,32039670540121858879045636),(378,1148557009375518910),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(384,12752183459),(387,9335137998565172445353),(389,1878057676241018957),(391,11953868503918762827780),(392,93089354384378223936118804),(393,11953940565911115702276),(394,1044935730206654600),(395,9335097462319832735945),(400,131954817769489),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(414,1477220814515675153),(415,12027664488512367419398),(416,12027736546106405347334),(418,1085494518957596873),(426,1080981018557595760),(427,963883583378350214),(428,1035941177416278150),(429,1035945575865442438),(431,1720513058646966399),(436,99515802632276),(437,69823804988457783896965289),(438,67),(442,15237582618667453587518),(446,15053020595190753755202),(448,923326993851793540),(450,4686017964365756948518),(451,932334193106534532),(453,61146779970955291758093282631647019012),(454,986377388634980484),(455,119860593524899),(458,2883661),(465,125908511531209),(468,4464607518426269147177),(471,116011228913830),(472,15237582624165011775561),(473,77379738813397469150724264),(479,4464503913093844607007),(481,574473397090852727759310225557),(482,69823804943402543954854023),(495,9445881521099398504638),(499,534852364178171346622323433608),(501,419245489656327940694835022077740082954246),(502,93997782959210404992327709),(506,93091014604860055328292869),(507,125908377215123),(513,981902380739747986),(516,12544240880419607224340),(527,125908377215124),(529,1540340479806816278),(541,1491011),(544,8006697641899207491636),(549,16979877940),(550,1148550411634647206),(553,1148538315932745878),(554,1085487370991116421),(558,1080995317645164711),(566,307041169597786374370585231388),(570,132502493880392),(572,13503521126143398363175),(574,1603406268692201508),(576,127008023060627),(578,15436906723),(584,100617260728470),(592,299615040998977455077061877791),(594,9445872475962495770786),(595,13208364209366475923529),(599,3099179117818564100100),(618,11364045611656393711669),(624,140754200436937),(632,1031441426616492201),(637,1657386792527716400),(638,4464503917491891118111),(639,2883793),(640,8560262142083443769477),(641,1148557009375174818),(647,14020088513050473570349),(648,539068416266718458408634578121970246172713),(650,8412287309745651908663),(651,13429788193594314162220),(652,136347495833681),(661,71637304344289428509073540),(662,1080994217999245484),(663,1135039063399170220),(664,1135037413527748780),(674,945896811412547764048678731839),(675,13503584177088541343790),(676,7464832944337904382840132212473897),(686,1040435979809603719),(687,1144046262788341966),(688,1080995317645164718),(689,1144046262788145326),(690,1144045712428351662),(702,1148557009375183010),(703,119998505561551667107979268),(705,11274756136),(717,23623245897),(732,9445777917964251496520),(739,13208364209364596613161),(740,1711436585125765173),(743,139104932995241),(744,9297839136966555172918),(750,1017933926738911410),(751,1144045712428294318),(764,115463853326510728799461423),(767,1153060609606910013),(769,9482765991049694216279),(777,140204713124056),(780,140200014823574),(787,940942028867029695485570416676),(788,1751936540138848260),(789,9445881522748665946274),(790,1139547611097374889),(791,1787965337157812228),(792,140750106255527),(794,1823994134176776196),(795,1842008532686258180),(796,1126024165750956215),(797,1769972931565568044),(799,31133049917339089525612566),(800,188022327238678),(801,3547445),(802,633901471333153050184327233708),(803,1612345298024652847),(804,13134969048988199067689),(805,1085497268072390852),(806,25637666923),(807,657599221734449233),(810,1148557005348479124),(811,623994323909329235074650570885),(814,3547423),(815,140754468692156),(816,69827176636526),(817,1040435979809554582),(818,10884056434532395089986),(819,3252519),(820,89462761406485872389701668),(821,252559716987521837668862312452),(822,70126220951341722898841734),(823,851279296895164548),(824,77380144857966263838302384),(825,1116992771199787031),(826,3547433),(828,14352044320389790793794),(829,1783483730447679532),(830,14499618272979467206722),(831,136904701436071),(832,1842030525603495980),(834,14942340130748496445506),(835,16711999689),(836,13134568224769045602309),(839,3416373),(842,8783169755489636329807197258555433),(843,11363739315200122454036),(845,38387564200829984826630185),(846,17614339905927684190041041413173665798),(848,1153060608130064552),(850,76171182117838041390874820),(851,49187399125022055856724755891525566469),(852,139100905914530),(853,27039163081117694591207198538888223282490434011142),(854,3350845),(856,12080291892),(858,3252549),(860,3252551),(861,1139514621721690274),(862,9408663734191759048854),(863,9445872479810987868322),(865,80273342496875),(866,212949263467218831024366600196),(869,3449161),(870,3481929),(871,2941049),(873,1878068121400131634),(874,15237402448841687744534),(875,14610298737421724516418),(876,756685010740740136),(877,1026900988382969956),(878,900800198816596040),(879,954843394345042004),(880,1040453574143418569),(881,1134987379439861884),(883,3416405),(884,21103786620225480697445307646606786604),(885,520010609877152227081282126804169385082911),(886,9408979020804318355618),(887,1044945626616668329),(888,8560320698774204096645),(889,3449175),(891,3514711),(894,1143994578694602878),(899,17047388286),(900,1080944183911415920),(902,963850593599782998),(903,819735405523927094),(904,1035908187637710950),(906,3416421),(907,37783101282014371540017193),(908,8560329705973257265287),(911,633901773564598933446817456290),(913,100617260679315),(914,3481959),(921,8376949636931804848533996983992324),(922,810728206269186100),(923,1148550412103983266),(927,1697919189174059056),(928,3481969),(929,80273342496784),(931,1148550411030200482),(932,1148557009375109282),(933,77380587593325485431103688),(934,881506399244252696448139075604),(935,13134568224770857803817),(938,100609542119447),(939,14429905059),(943,126034243243405744561102889),(944,419245489656327940694835022079388746301444),(945,77380587593330981982404770),(947,3416445),(948,8412530547011919970441),(949,92367097372725),(952,1860056470931357718),(953,1117012568181407864),(961,633902075796053850299794063534),(967,1116993323036344440),(973,12987660881903256174768),(979,141300466098309),(984,139104932995303),(985,10920724715757725982725),(992,972894627567829125),(997,4685981958111746310182),(1002,999919528296767638),(1003,83021986971678),(1013,1148557009375109289),(1015,14021128846212858257453),(1017,132503634845858),(1019,118761551470739),(1020,140754603188397),(1021,16711983305),(1022,9445872513900076630220),(1023,9408924972109419585698),(1025,4464566959640202780692),(1031,1837526927788326978),(1033,13134545706772720951337),(1034,1044937379474096264),(1035,93696437038111870624899103),(1036,4464382312605236477972),(1039,633901769136772302177871241257),(1041,1148557008704086178),(1043,250093509127236798688449036308),(1048,544968543952085012),(1055,140204713033918),(1062,1148550411634221218),(1073,12655038453846748471366),(1074,959359089606967336),(1085,108210298300736562694332463),(1086,8560329705973257527431),(1090,119998505561551667107905540),(1092,8855473082259450224692),(1093,586853704731496090487578239174),(1094,574469467639091002962252726404),(1095,22951944259),(1096,68916741670855888527229060),(1100,1116972980930379896),(1102,126034501646439364973371412),(1104,5192923331761425261497769799622866),(1118,981901280825409620),(1126,981902380337037398),(1143,421964425521710937873090705925288419704836),(1145,968384432145875092),(1147,13577312588992682000429),(1149,8892407130847169839230),(1156,1540287703248683081),(1157,1540287703248683087),(1158,104465887043734),(1159,210015244755006),(1160,1720444885032951839),(1161,127556839088291),(1163,9408812373322977894598),(1164,3383639),(1165,132504641413286),(1166,886458763679696972536913117206),(1167,3383607),(1168,421971238626495623837783361260723659489286),(1169,1071984270166614182),(1170,77380661366792630654656710),(1172,115463853326514027401502742),(1173,138003206545556),(1174,11437260579666835972118),(1175,93694961032856553415680031),(1176,140754603188460),(1177,4686036006805302992944),(1178,3383679),(1179,1153060609002537133),(1180,959382182841196677),(1181,17114833132),(1182,1612349146651205702),(1183,136903760969800),(1184,119305065365576),(1185,3137913),(1186,572025880273469496),(1187,17114833084),(1188,118761551708341),(1189,127554691555400),(1190,141303955308668),(1191,2064400),(1192,17114833077),(1193,77077581330114941900103842),(1194,572024230469492816),(1196,141295700902008),(1197,139104932667561),(1199,140754200109225),(1200,17181909205),(1201,8707894651363880632489),(1202,756686656652083240),(1203,8560329705973257527465),(1205,8560329705974398525606),(1206,3514721),(1207,1040449725517078678),(1208,14094852773213029195798),(1209,1153054008510218409),(1210,127005875339411),(1213,81919253839900),(1214,102266461036706),(1215,954868135906754644),(1216,900801844728102964),(1217,1724940787072729168),(1218,136903694819497),(1219,1116974629257904180),(1220,1153060609002873020),(1221,1031442526463664276),(1223,1143996227424780340),(1224,1080945831702069300),(1225,262470492037476332793191841836),(1226,117110606307475),(1227,7933005284632488460420),(1228,140754468946101),(1229,4464391319804625461286),(1230,20737630264),(1231,544965795038658580),(1232,14430150804),(1234,139104999022653),(1235,1148557008368713906),(1236,104465886789779),(1237,124830114095222515898703894),(1238,1044935730206638215),(1239,65894390187793823386845316),(1240,103366375415956),(1241,8560262140434176327816),(1242,1044962122310688903),(1243,12618716929997757128759),(1244,1040442027324833961),(1245,93997782959226897801060393),(1246,855784546259771542),(1247,4685968438515496050719),(1248,1148557009375125666),(1249,140754468438125),(1250,3449209),(1251,3383655),(1252,1144032512986611838),(1253,210015244476478),(1254,116010759012502),(1255,1607841698397339686),(1256,1139532766213980314),(1257,141299526549654),(1258,1531270607113969684),(1259,1819512527466643500),(1260,4685981961958627721264),(1261,4685981958110337024048),(1262,38388006967750141495722032),(1263,118211795779765),(1264,1860056472676524070),(1265,14094852773211485487126),(1266,572004986801078294),(1267,118209782243382),(1268,1085478022457639048),(1269,72846340961476933524832328),(1270,1157562007659987028),(1271,139654889193501),(1272,118756382793749),(1273,8560320698775009566884),(1274,2271904730338006202848682145497134),(1275,76775645027646455489609894),(1276,93091014622876103306788905),(1277,43985364615176),(1278,40136872173576),(1279,1153061709319880926),(1280,38388006711014722743091231),(1281,1044961022799618212),(1282,37480832969660160073408558),(1283,1031427681043259565),(1284,9445872513896787853474),(1285,631425591254555267487008948396),(1286,23623958558),(1287,11363464596172743024676),(1288,11990861078954968186946),(1289,16711852221),(1290,116560313360519),(1291,70126147164364328548991125),(1292,1153060609002422434),(1294,11437260579666835972134),(1295,1148557007764496553),(1297,89464237146016167670128678),(1298,734156016010969188),(1299,981897982156275784),(1300,1026924081684324520),(1301,1148555905367113890),(1302,3514697),(1303,23623245841),(1304,8412616116498780954676),(1306,103366375415972),(1307,3547447),(1308,108202661339699891323461673),(1309,1477242805084012552),(1310,1477242805084012612),(1311,122060220833975),(1312,65289890285390028963119238),(1313,62129789829200),(1314,9335097462319832539309),(1316,103366375415941),(1317,99517749108884),(1318,13422698577),(1319,16712081577),(1320,210015244238899),(1323,1153061709319880894),(1324,12214509622),(1325,14362001493),(1326,11437233557519181594646),(1327,8560320698775009263749),(1328,1080933737073991735),(1329,89464237146016167200342024),(1330,47834125090838),(1331,117112082825237),(1332,1126024165952250003),(1333,16712007893),(1334,11274985512),(1335,3375184),(1336,16980582632),(1337,16912449621),(1338,69826370994238),(1339,8412535051706494820393),(1341,1860078462237859913),(1342,14228103252),(1343,1736829),(1344,954810955395948567),(1345,118761551200325),(1346,7821811346605288767543),(1347,125906363785349),(1348,38388006711014722944417823),(1349,972895731307806868),(1350,117661972275286),(1351,5192923329041194570895913798467746),(1353,103366241173637),(1354,9445818464106941358256),(1356,1612349146651058246),(1357,15237506057473788264470),(1359,1720444884832100455),(1360,16980025507),(1361,1130525566690705558),(1362,1121523316177813670),(1363,4686036011199792324639),(1364,103915996954748),(1365,314470321470415540720478142508),(1366,109413689344135),(1367,1144046262788087982),(1368,69521204589670400959856808),(1369,13209409044479287566374),(1370,138550545391668),(1371,8781695141208258961583),(1372,14698586308),(1374,4685981949314176983088),(1375,972894629648433300),(1376,13208440781556264263750),(1377,1603389776487833701),(1378,69823657410009289765077124),(1379,36573216029043176451129366),(1380,9482747982151360766126),(1381,59152937974807478921969944492704645156),(1382,1040455769877504071),(1383,136904701681880),(1384,140754468380820),(1386,1040435979809603759),(1387,65894242622850078675615876),(1388,13134568224772871331913),(1389,767586900635487151066496557109),(1390,544992185599729686),(1391,3137657),(1393,616563963369094323334083297414),(1394,140200014921894),(1395,69827377963070),(1397,77380587593330981109899426),(1398,9445872513900143747260),(1399,8855473099851636269140),(1401,136905372786904),(1402,77380661366797577248817318),(1403,13422469192),(1404,16712081609),(1405,9445881521095975510191),(1406,12101424440460393652241),(1407,1040432131183132807),(1408,1080963973643952151),(1409,1031423832416747653),(1410,1153061709118161007),(1411,131403921899695),(1412,100617462079638),(1413,10920724719606218006533),(1414,1612349146651205670),(1415,70126220906302428157116551),(1416,8412674663849934520452),(1418,1017928977191755954),(1419,1612345298226036774),(1420,13208332683068834390054),(1422,140200014946454),(1423,981897982156111924),(1424,1135039055814598697),(1425,1080980464439009321),(1427,104465887043719),(1428,17114095670),(1429,9445881514498905792678),(1430,1071984270167023814),(1431,1040455772025438319),(1432,7969952822021810364549),(1433,1116992775226073129),(1434,1116992766971650089),(1435,1711436585125773363),(1436,13577312605488510509093),(1437,1135007169977704471),(1438,1135026966690889852),(1440,1477242805083996168),(1441,140754200223957),(1443,9445872501801958678696),(1444,15053052129185043718210),(1445,1130522268155822230),(1446,13208364209366676987945),(1447,1040432130780577942),(1448,202317723689008),(1449,1720444885033427047),(1450,138552827101213),(1451,17114800360),(1452,16913186902),(1454,14228455464),(1455,13208332681418425950249),(1456,1720444884026318879),(1457,9408812373322977894601),(1458,140754603188412),(1459,972894631594729605),(1460,13422796872),(1461,93694961005834405560000519),(1462,136903627808916),(1463,140204712902846),(1464,8783169831047500055721520677691433),(1465,13208440776058035019846),(1466,16913072200),(1467,77380661380308926490812592),(1468,208924121587772),(1469,193531093778558),(1470,118211795820692),(1471,1035947774888738918),(1472,140204713017532),(1473,307042983687519092713074475052),(1476,1148557009375576286),(1477,195720251220004),(1478,1148557009375445182),(1479,93693817303195487094300710),(1480,16913317990),(1481,1612345298024325127),(1482,1612345298225864751),(1484,4464598511229094789156),(1485,103915996545052),(1486,139100503318676),(1488,1603340847884836932),(1489,14611406631725815054365),(1490,1153061709319864501),(1491,139100503318692),(1492,1157525168114761782),(1493,195719848370212),(1494,42540427928838137558194650877464084567),(1495,2576128490155799620174094440783916),(1497,141295700902000),(1498,1603336999258398788),(1499,9445881516150925017278),(1500,8781695141208057897161),(1501,9408924972110828986569),(1502,103915996954786),(1504,15089819494550180372486),(1505,108312969494662),(1506,76473450488747290592059524),(1507,227056332455986),(1508,1040449725718405270),(1509,141299526451350),(1510,77077913371529712034717864),(1512,1135039060915486841),(1514,16644022392),(1515,16913465464),(1516,69823436013043914066395305),(1517,12064648055249806393410),(1518,8892375605650314944687),(1519,1153024870982221999),(1520,7969961829224622252167),(1521,13208332683068297371689),(1522,77380661380308376600780976),(1523,119311306784854),(1525,136903760986196),(1526,9150670547930928717944),(1527,1121528263174127700),(1528,626473528865958842727098843298),(1529,9445872513900143411373),(1530,596759340149382546285063635079),(1531,2941239),(1532,9408965499558397796542),(1533,1085497268072390820),(1534,1085493418036633764),(1535,138000857333908),(1536,138550679609398),(1537,14430150837),(1538,1080983771162443888),(1539,8523395679932774949014),(1540,574473094970082794893887996036),(1541,70126220951332925597876358),(1542,72544109439018734414512264),(1543,574473094970082798742581878982),(1544,77380661420845722727334094),(1545,77380661434356521609445582),(1546,2064469),(1547,210015244755054),(1548,9445881521099398168751),(1549,1153061709319905485),(1550,1144046262788169902),(1551,23622967369),(1552,93695551301644764265496583),(1555,70126147164364328548991108),(1556,77380661434356521609183406),(1557,1148538315999994054),(1558,2891897),(1559,1121527164670107874),(1560,17181909207),(1561,3088737),(1562,117110606307506),(1563,7859218307238809895077),(1564,1071983720276877513),(1565,23622918161),(1567,1153060609606951141),(1568,9187518997881305768086),(1569,12101519022649973981192),(1570,77380144830940816776732848),(1571,17114800344),(1572,463918595744276488),(1573,138549739716637),(1574,16912810024),(1575,8121098313),(1576,16980582616),(1577,9334903782242792947847),(1578,262463237744553761983627837444),(1579,8120770577),(1580,8121098257),(1581,139104932995288),(1582,3088464),(1583,972895730301067430),(1584,7785431311700773118084),(1585,1540278906819698695),(1586,454910296977907720),(1587,1035950523265114246),(1588,569517707998579934010404946054),(1589,1720444884228038718),(1590,1540278907021221919),(1591,3375225),(1592,116559507161117),(1593,118761551470771),(1594,972894630118334612),(1595,118761551528117),(1596,8781695141205171814550),(1597,11275313192),(1598,55313042283380487756636233),(1599,76775645023141754001875113),(1600,8412679160296561352741),(1601,8412530547011919970436),(1602,120410819035284),(1604,1116985074148515880),(1605,136903761657896),(1606,8892375604550803300525),(1607,792726454156722215),(1608,62129789599792),(1609,140754200436967),(1610,23622967313),(1611,140754200436965),(1613,972895731307823254),(1614,9187519006128649724039),(1615,139104932995301),(1616,138551887888465),(1617,1540287703248609302),(1618,1657386792661884976),(1619,8486358058452854882472),(1620,136905171460325),(1621,140754200355045),(1622,1697926886695247951),(1623,307042983687519092713074475045),(1624,484582695801250815234419662848978682675266),(1625,9445881522745243041965),(1626,4058747620859629322262),(1627,15301640277),(1628,4686022496006420881488),(1629,1040432131183288470),(1630,262470492037476332790507159556),(1631,1148555360644874430),(1632,1855527031841275912),(1633,7969961830873688367239),(1634,1603340847884836900),(1635,1477228511835529284),(1636,206716306628649),(1637,118761551708293),(1638,887312492832915590),(1639,93091014604860055328464916),(1640,117110136520868),(1641,972895729294057607),(1642,574473699433001609407595872390),(1643,65289927291497307614773383),(1644,2576145827664243249198766473297964),(1645,9445881516150320775343),(1646,139652943691981),(1648,71637415128336662732808358),(1649,118761551200403),(1650,4464598510129381933112),(1651,9408884439714182586569),(1652,140754468831411),(1653,9445881521099398504670),(1654,71335183677961894102401192),(1655,93090424327065744601137181),(1656,16712081621),(1657,206716306645045),(1659,886453927976544622506294968343),(1660,14905446626656480772125),(1661,27918278712),(1663,70126147096801536703266948),(1664,125908377215157),(1666,1040457421158785193),(1667,141299526574228),(1668,118211661512887),(1670,9408879933364501004454),(1671,13134568224772871069737),(1672,22079807544),(1673,93091014604860055328366597),(1674,1153060609606910125),(1675,1153061707239112815),(1676,136904701575337),(1679,972895731106570390),(1680,14295834757),(1681,1022421581635739802),(1683,76775017775289307506557078),(1684,9371927892924904915094),(1685,16980582615),(1686,16980582613),(1687,9408879927867479834831),(1688,17114800343),(1689,999917878962176135),(1690,1121518367436087431),(1692,3800484190580187119638),(1693,574473397570472581674774593668),(1694,972895731106242695),(1695,140754200363221),(1696,136905372786901),(1697,16711753897),(1698,1044931881915957383),(1699,118211795378312),(1700,8781690634857772146857),(1701,118211795853513),(1702,13134644792563807584292),(1703,93091900048575593386844180),(1704,9445881516150320914622),(1705,4464607518428148318264),(1706,11363464596172743024660),(1707,93091900341310668878880788),(1709,206716306645033),(1710,8892303535410215682217),(1711,93089501971846011145265193),(1712,616563963369094323335022846103),(1713,1153061706366836926),(1714,7969930299079227113605),(1715,8781695141207319584934),(1716,963883583378350217),(1718,972895731106496695),(1719,999919528296767623),(1721,279807395833728110513388732462),(1722,118209782366374),(1723,117112082825397),(1725,4464364293807875063816),(1726,4464607518428148203558),(1727,11437445230550093045801),(1728,1148555360645005502),(1729,127005875388591),(1730,89464975227449398050234376),(1731,118210252169382),(1732,116010624778388),(1733,6937173413731375992851509940633687),(1734,188022327271443),(1735,136904701550793),(1736,139104060145843),(1737,140204713033911),(1739,8449514108801221148808),(1740,3657476037802967013552518815928230494878187526),(1741,80273342496853),(1742,136903493566612),(1744,3514448),(1747,13909417022818296979494),(1748,8191327264456335212694),(1749,1603336999258267693),(1750,119860593524764),(1751,1860043276791914534),(1752,1035941177416278183),(1753,272377942209133270787797884966),(1754,1711437685778645052),(1755,572019281995948105),(1756,127005875314835),(1757,8539926918379562255679575762018345),(1758,8621046651157975999391358970568708),(1760,105015642783906),(1761,1720444884832018511),(1762,1643872141999194156),(1763,17613609726801645310645872814238875652),(1764,517249969098023311461261407400700556984364),(1769,11363446580124630523949),(1770,1612356293946564646),(1771,1139536062601142440),(1773,1657386792527716423),(1774,1720444885033148487),(1775,13577312601638340788271),(1777,77682892794679635771465878),(1778,1040457422299799716),(1779,100617461874836),(1782,100617461981308),(1783,1148554809681158351),(1788,210015244214327),(1789,8892375605650314879142),(1790,77380587593310090389020834),(1792,7342628397935618048132),(1793,626473529124141192270933729400),(1794,124807321936022),(1795,1134987379439861845),(1798,16643981397),(1799,1116958684124471319),(1800,16643711061),(1801,139104932913321),(1802,508963388580814870),(1803,15435874389),(1804,574474000446768720772995268740),(1805,905316439673184308),(1807,16107151472),(1808,900820540922560584),(1809,127555161366691),(1810,103374594950220451957587975),(1811,15237834846087794270311),(1814,37480611392548597034950684),(1815,37480611401557445557133340),(1816,1085495069048594558),(1817,124809201172684),(1818,76775977105068579482034350),(1822,1153061709319626935),(1823,140204712976546),(1824,972894630655074437),(1826,12282257558),(1827,8523233532201361793186),(1829,1031444175731146949),(1831,896320791733649543),(1832,14315123807345938309124),(1833,66528037380152),(1834,3456759799952352037430425803351889702669139972),(1835,14967029965),(1836,188022595969046),(1837,93696436745360302525505577),(1839,262470492037431292398066303005),(1840,945889561695021247654955507774),(1845,69292256797301140587292826187338162212),(1846,262463237855265752723526688774),(1847,93091014622876103441031209),(1848,74961924117189355776180264),(1851,77380661434356521475162295),(1852,9445881522749135708280),(1853,120411020501188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2e6678e6d13f1 0x20844e0802f1759 0x24c44824591800a 0x22c2c888fd1b6e) (w 0x34fc473885d10ea 0x1430185b900ce 0x97469f8b3280cf 0x39dc482408b8b06)) (q (w 0x21d42c888fd1b6e 0x22c69f88e710ba 0x105c30185b900ce 0x34b42774067800a) (w 0x180c08b806780ce 0xbc02b408b800a 0x22c002885d1cf2 0x116c0ca402f822e))) (q (q (w 0xec43658741048e 0x1c0c3828919126a 0x225c3f2847b0dfe 0x1402bc3d711e2) (w 0x22c3e28e79120a 0xbc47e884311ba 0x1f12017c005115e 0x1446e88fd00ae)) (q (w 0x22bc42185e112b2 0xbc311802f000a 0x15e4e586ea805f 0xba045c44518e9) (w 0xc0c4c9402f9a5a 0x35cc5658489026e 0x272c2fd853d0b1e 0x38c4b741178bfa)))) (q (q (q (w 0x12dc0dc81c0832b 0x16742ec85db17ba 0x18742a5884d0c16 0x343c46c41b985a6) (w 0x23b41eb810c8607 0x16466d8827889df 0x2c0a2dcc0790f81 0x10fc30945db8186)) (q (w 0x13e427b8d7c8c07 0x18f62a68b2c8c67 0x371a328c50105ed 0x3fc148465982b6) (w 0x10541e1840c8523 0x15c628385708787 0x12e425b805f0305 0x19de03687928cb7))) (q (q (w 0x1a0e09381290b51 0x1a2e29182b50be5 0x1a4e428806310a5 0x1a8e00280630dbd) (w 0x6400780151012 0x1ace03188048d5f 0x391a363c3051741 0x1b9624184bf024a)) (q (w 0x1bae46680631179 0x10ac37dc5a3097d 0x1cae2d1842a8e37 0x10c4217844f08ed) (w 0x1dbe29d85fc8e5b 0x1e062ab834f096d 0x24cc3ba8dbb0eed 0x141c23f8b530a6a))))) (q (q (q (q (w 0x24402f844c8f0b 0x1e361528d5e8f0f 0x1e5e17c82fb0855 0x21a23d1c4690039) (w 0x1ba403c86b00c6 0xb8c61843db87b6 0x206e68385bc9017 0x206c1b482e3164d)) (q (w 0x32a445b481b8b7a 0x3c407b8de69077 0x20ea40dc81b1103 0x17f41608533022e) (w 0x1bfc38a89350762 0x22fc1eb847b0e02 0x21fc23488c30f62 0xa9c38b41179176))) (q (q (w 0x221e261849c9077 0x182a449c9ed0b75 0x18642d0826f0962 0x12c64f685bc84df) (w 0x16dc078826f0241 0x9be46284b11126 0xb0402b82c90cf5 0x1c5448c89350afe)) (q (w 0x21fc23d87010dfe 0x1f6c00f83d71176 0x70c13c81810dbe 0x1eda258c805169e) (w 0x45e15d87db022e 0x22dc099823f0962 0x20d440d88510986 0x22fc5f5826f09a2)))) (q (q (q (w 0x12c626788a30992 0x9bc258811704e9 0x206c42884cf1146 0x45e2de80f117d6) (w 0x1884137ca7d1185 0x81463c4117822e 0x12c60d9817d0cc6 0x45c53e8a711185)) (q (w 0x132611e87f2822f 0xcd43c9806d13f9 0x173c4a08beb106a 0x22e42d588c318b6) (w 0x230a2dbca7d022e 0x206e3db8c5108d2 0x32fc6c083c108b9 0xb4c09082790b42))) (q (q (w 0x25045f58db7118a 0x45c45c85ab1036 0x314208bc5b7117e 0x45e137811701e2) (w 0x38622dbc6250b79 0x5dc0d289ad00ee 0x4a425d481b9b72 0x20241a48893824a)) (q (w 0x11c42378b1e912b 0x1942476cbcd113f 0x120421e83711a7a 0x1434946518692) (w 0x8a4711491590a6 0x1b04066863a924f 0x63a066c33f05e6 0x19d40978cc50392)))))) (q (q (q (q (q (w 0x7263a987150eba 0x1cc413482330c75 0xc06685471726 0x3363ae8a370ea2) (w 0x99402280970d89 0x21ec3238d8504d6 0x19d451b81610502 0x207429a8710812f)) (q (w 0x640da84751372 0xd740df8015001e 0x4a409284be85e7 0x18ee014866a8a8f) (w 0x3c00c89e70e1d 0x38d45524647802a 0x28e2360c1bb024a 0x19a362cd7f17ee))) (q (q (w 0x187c36f84e10c5a 0x54007801900c6 0xcd41eb8a6480cf 0x2b8c268891289c3) (w 0x187e0948125002a 0x1a0a489c51b17f5 0x54336493387f2 0x43a336c129024a)) (q (w 0x24ca2b6c5070ada 0xd242a349578ba6 0x25a6001880492bb 0x25de091812719a1) (w 0x38c51f8c67085d 0xe3a4bcc43907f2 0x2bb24c6c46f08e2 0x127a4d1c5d30c2a)))) (q (q (q (w 0x26b609481230a36 0x8b405580b111dd 0x114c21e835891df 0x263400a838f0faa) (w 0x48c26b89f288a7 0x353c00e49c18252 0x27b6153801c93cf 0x3c00c80a713cd)) (q (w 0x139c4a549e7802a 0x11ac00e494b86ba 0x3c00c8063104a 0x118441249f3802a) (w 0x1c3421f8c5113fb 0x5400c800f13e6 0x311c500882893e7 0x280621f8c51104a))) (q (q (w 0x202437b877d0405 0x35fc500869f146e 0x6436c82b702c2 0xb1c1168015001e) (w 0x28062228c471052 0x286e41284690f51 0x218c2104a218c42 0x34c19a86db103a)) (q (w 0x34fc40484dd09c6 0x252c36e8a211862 0x111462388291402 0x3c00c89f30dbe) (w 0x200226ec7cd002a 0x1fb454d833500d2 0x20940b084a113ce 0x3a4069800504d2))))) (q (q (q (q (w 0x1d44116825d1012 0x16cc3ae8643146e 0x5400c800f0dbe 0x30ec3a140e984fe) (w 0x5400780190943 0x3a44ab8a1a90c7 0x5400c800f0dbe 0x20041798b6081d3)) (q (w 0xb1c6bf87ed10c6 0x1d7451b80e91052 0x1d6c4b68751126a 0x682074c27f0b66) (w 0x35fc3f6807d05d2 0x1f32431c1250246 0x3c26e889901d2 0x27f2074c0150032))) (q (q (w 0x218c16386fd0c2e 0x1f342d8875d146e 0x137444c80e904fe 0x218e00a8019001e) (w 0x27f24f3c46b0f51 0xaec16386fd1852 0x3a43e684a30376 0x218c00a8019001e)) (q (w 0x31c06288f293e7 0x27cc6bf82670fda 0x9042d9875d146e 0x1c34202827f045a) (w 0x137444c80e90006 0x31600a8019001e 0x2ff4229898d1aa1 0xb1c063880d0dfa)))) (q (q (q (w 0x35fc1348b710576 0x1d4451b8715138e 0x5842d9875d0ea6 0x218c062891b0db2) (w 0x8b425181250246 0xc386827f0f9a 0x3c26e889901d2 0x1ea2062c0150032)) (q (w 0x25b425040e9815e 0x31436e85b30eb6 0x3c26e889904fe 0x2012062c0150032) (w 0x2584033845393fa 0x36dc3848625192e 0x128c00a800f0032 0x19e3ab88090482))) (q (q (w 0x207436d87851049 0x2be43fd8c510db2 0x19c40084471296 0x3c3878b291052) (w 0x2772033c019002a 0x207436d81a10416 0x11d40fb807d05e6 0xc0415d89450ed6)) (q (w 0x20a409481250246 0x202435188251652 0x6400a870f0eae 0xc36f835d001e) (w 0x226438787571012 0x5400c800f00ce 0x128615d890e85e7 0x128413c80c715b9))))))) (q (q (q (q (q (q (w 0x1b742d68751126a 0x2264351882505e6 0x20a43ab880900ce 0x64062870f1652) (w 0x19e0928015001e 0x2012062ccd108a5 0x114e66882f393ce 0x1fc4093844b0189)) (q (w 0x305a033c12300ce 0x1b43a140c5926a 0x137656f8c168943 0x1fee09481231405) (w 0x218e35187570e19 0x36dc40889ab14dd 0x391406386471012 0x1c3c18082d31052))) (q (q (w 0x49400a800f0032 0xbc359430187ae 0x1ace03387108c8f 0x1b045528def06ad) (w 0x191c360c125002a 0x6435188211c26 0x191e20b8015001e 0x1cd400e82b71075)) (q (w 0x1b64091812719a2 0xbcc00c8015001e 0x64360861f0db6 0x209420b8015001e) (w 0xc0403388110c8e 0x2262180c56706ba 0x3c00c8301189e 0x2b3c4084301802a)))) (q (q (q (w 0x313c4108067087e 0x6400783010e1a 0xe0c448461f802a 0xfe43418c4704e2) (w 0x314441284610dbe 0x313c410861f087e 0x3c00c83010e1a 0xc061ae81bf002a)) (q (w 0x5400780190d65 0x191e13f892c8c3f 0x12ec25c8ac90b81 0x4940338811099e) (w 0x1ea20ddc1bb0252 0xf0437044cf854e 0xc0440086b312ba 0x6400786a30e1a))) (q (q (w 0x175449945c1802a 0x20046a585c1071e 0x2264351870d0602 0xe3e00a8019001e) (w 0x200a19fcbdb067d 0x317c387844b01d2 0x131436c86db087a 0x204444a834909a6)) (q (w 0x1c341c7880500ce 0xc0440081250d46 0x5400c800f1132 0x37944b4889481d3) (w 0x1cd21c7c123098a 0x48c14e825b099e 0x6405380e9104a 0x1c5a267c015001e))))) (q (q (q (q (w 0x114c3f845c18ed6 0x1b6c26785c108a7 0x20444dc86d9071e 0x48c09381b500ce) (w 0x22641808801037e 0x209400a8019001e 0xe3c40844cf81d2 0xc04400880d00ce)) (q (w 0x5400c800f1132 0x1dac44e8cfa871f 0x20444dc86d908a6 0x49c00c81b500ce) (w 0x6fc0918015001e 0x2094267838f0a0e 0x3c00c889901d2 0x3a61808801002a))) (q (q (w 0x8b43468dbd0d21 0x3a422381ba824f 0x3a62b383011002 0xdca0dac2c70d35) (w 0x14cc6a441bb89fe 0xbf463585fd0e22 0x11da0dfc0e905f2 0x17d4074838d070e)) (q (w 0x1f5c163870e8603 0x10ca1c7c41701c6 0xbec17c838f0602 0x8042b1438f81d2) (w 0x1042229c4bb096e 0x10fc3cb44cf886e 0x17ea180c0e90602 0x369c38744ff871e)))) (q (q (q (w 0x12fc2d48159046e 0x31ac2fe87110a66 0xbf427f85c30b62 0x22641c782fb05f2) (w 0x2b6227fc0e90602 0x1b7c36d86dd1ae6 0x1b644ef8d0509a6 0x1c3c3a982810e2a)) (q (w 0x12dc2d482370b5a 0x173438885330a7a 0x31ac2fe85c30b1e 0xbe417682fd0bf6) (w 0x272c3b782f705f6 0x3a41808899071e 0x16b444c44ff89fe 0x13fc3bb89c50602))) (q (q (w 0x1d4449a8c6a8d07 0x11dc21946918b5e 0x17d417d82f901c6 0x1ace074838d070e) (w 0x31ac2fe8b2f0e21 0x1acc3878a1d02b2 0x28dc49a84ff0e6a 0xbf42d7875d0ea2)) (q (w 0x22641c780e905f2 0x250c0df44ff8602 0x1dac13f870f0b5a 0x226427f86830e6a) (w 0x381a0dfc38f0602 0x10e42b086df107e 0x9e44de842f02ee 0x9fc38782d301c6)))))) (q (q (q (q (q (w 0xbec17c85670ed6 0x3a41c381bf0dfa 0x287c3d186e28603 0x10bc38782810db2) (w 0x1cd417d82f9163a 0x3a40df86fd0602 0x289c03e81ba8603 0x1c3c14086d9189e)) (q (w 0xbdc180842501c6 0xe041c6838705f2 0x1dca0ddcc2d01d2 0xe341c381bb1a62) (w 0x6fc37e80e90702 0x1b6432a8e068377 0x1c3c13f82810e6a 0x38c07688990dbe))) (q (q (w 0x10ac219843f0872 0x3a417d82f90376 0x2d0a076c1bf0dfa 0x34c437e41bb8c36) (w 0x193c62e41bf837e 0x6fc44c80ed0b62 0x6fe10b857481db 0x3b436f86eb1c0d)) (q (w 0x3a41c68381070e 0xbdc17d840c8603 0x1b7a180c30101d2 0xc36f438f88c2) (w 0x18c70344ff9132 0xe041c380ed119a 0x29aa327c0e9071a 0xbdc206465589a2)))) (q (q (q (w 0x1b7c22283008d07 0x111420643018c9e 0x12dc0bb84f28c9f 0x11a46d644f3897e) (w 0x3b446686a30dc6 0x3a41c68381070e 0x1042180c3011132 0x16c57246b3817e)) (q (w 0x1c3202dc237163a 0x241a360c0db01be 0x29aa36cc06308c2 0x284c04546e189ce) (w 0x1bae19886848117 0x6cc0e981db0f05 0x1dbe0b08a5c83a7 0x325a3b9c03b1c81))) (q (q (w 0x147424c47838c4a 0x1ea623487c88f2f 0x241469687d7920e 0x20861e48a64901b) (w 0x2312267c3f9099d 0x8f40e0480d901a 0x16c440644918922 0xb742f789ee9077)) (q (w 0x2ab413c8bcb0b42 0xfe421c8cc31a7a 0x1a3c3a9883a9123 0x224443c827f0d2e) (w 0x27244c786fd0f92 0x231405380370172 0x23144d0880d0256 0x12dc1e0842a9077))))) (q (q (q (q (w 0xef41e084309123 0x1c6638c8c0a919b 0x209a496c39d0b11 0xa8432c493388fe) (w 0x231400287d69287 0x1f5e41d88d5101a 0x24ca406c3930625 0x120c443483b8266)) (q (w 0x1ace18d86b2910f 0x11fc4098161139d 0x24cc18481269267 0xbe2184c22d13f2) (w 0x4201bc037013a 0x103a04ec9af0686 0x252e202846912f6 0x1cd607080dd0e69))) (q (q (w 0x2576222861310bd 0x1a4a081c1fb0205 0x180e42f895d0c06 0x1a4a4aecd2b10bd) (w 0x25a642f84051a56 0x217c2d5844118a1 0x130c535444192d2 0x216c6db885712d3)) (q (w 0x11043018861193e 0x263642f84170d26 0x215c6db862d10b5 0x180c43084410caa) (w 0x180e42f84170d26 0xd74301898d005d 0x217c20b86930882 0x11044ae88528883)))) (q (q (q (w 0x12c45578c788883 0x11a43d644b1884e 0x2dcc42b46038882 0x1962316c32f0692) (w 0x132417542338466 0x1a4e1eb856e8993 0x15d2301c60310b9 0xc30142138426)) (q (w 0x21345f288ec92bb 0x11fc6a948ed8fe2 0x14744458855065e 0x101454a858d0a66) (w 0x215c30185ab1666 0x6244ae885311da 0x25c066488b87c6 0x4d45a684ab17c6))) (q (q (w 0x1d440e48715138e 0x11fc2d9875d0ea6 0xe4444584d710aa 0x2ccc2b388591096) (w 0x58421e835d0b56 0x218447688571092 0x180c0c4895d10a6 0x14cc1978924812f)) (q (w 0x3360b08b4d162e 0x14cc615832f0751 0x147c5bb8585163e 0x271c066885509ae) (w 0x16ac59985b30ea2 0x62447688571092 0x214c44f87470c06 0x1d1a066c7f112ba)))))))) (q (q (q (q (q (q (q (w 0x1fc444f80cd044e 0x2152066c95d10a6 0x14cc0958b0d17fa 0x25c1058737031e) (w 0x1d4433a89c7019a 0x215c0b085b30eba 0x6243f8843d11da 0x2ccc4ae885310c2)) (q (w 0x25e30188490b56 0xcf4182846101ad 0x1d6c51685670f12 0x180c2d58b330b66) (w 0x2ad204bc097109e 0x1fc404b82d30afa 0xf8c622409790c2 0x8843548aea819b))) (q (q (w 0x392c28e864a81af 0x7266908734826b 0x1d2a1d4c89f0859 0x35bc1ac44ab8c46) (w 0x187467543599856 0x2443c383568afb 0x10dc1fc842a8c97 0x2ccc0b083848e6b)) (q (w 0xfe40e4842e870b 0x15a465741c9886a 0x103417f8489091a 0xfe423d83950756) (w 0x245442a884b0872 0x150c6e2456990be 0xc3a2a1cb830a2e 0x10f45ec430f87ae)))) (q (q (q (w 0xf1c1878a310c5a 0x4bc0e2882b0aea 0xe5c33c89930d6e 0x35cc24482ff005a) (w 0x15c29e853b1112 0x37e442c884b0ace 0x17ec2e5858f0bfa 0x1c5442f8915058e)) (q (w 0x1d043a889c70ea6 0x110442e85ad0eb2 0x369a097c4871222 0x20ac599838508f2) (w 0xeac33e87311aba 0x97442c884b078e 0x10f423d885b10ba 0xb1c2fd85cb0bfa))) (q (q (w 0x1d6c4b6885f122a 0x2444220885d0b5a 0xbfc09784871462 0x163c2b485fc838b) (w 0x217416385fb0b96 0x1d4c38a89110882 0x2142187c75b12da 0x21742d6830f038a)) (q (w 0x71624389110882 0x122424681cd0a85 0x37e442c884b038a 0x17ec2e5858f0bfa) (w 0x16b43a98715058e 0x4bc488844110ba 0x4bc1cb8bb4825f 0x1c5416385fb0b1e))))) (q (q (q (q (w 0x110442e85ad0ea6 0x2e4c610412f9222 0x17c42bc85ee838b 0x35e31180d6861f) (w 0xeae2f882e70bd5 0xe8c23cc6b110a1 0x1784220885d122a 0x91630b82448913)) (q (w 0x11e2081c6170205 0x80425d448d9a96 0x158c1a48483098a 0x1cc1b945438abe) (w 0x10d46a583a88abf 0x110442e891507f2 0x1e463043a98bc2 0x24541fc84788b97))) (q (q (w 0x11e62f0844110ba 0x1d4449a812f0fa1 0x218424488550b5a 0x245423c8b1f16c6) (w 0x1ac62f0844110ba 0x2c7c358811d1091 0x110442e8479122a 0x17543fe46b18bc2)) (q (w 0x123424485670d62 0x1784220885d122a 0x4bc6b68848891b 0x1d444e389350c5a) (w 0x122442a89150b5a 0x1784220885d08f2 0x1f44246861710c2 0x110442e8915087a)))) (q (q (q (w 0xdfc66e44798bc2 0x27404d89d0891b 0x21441fc8d4b081a 0x217448a834b0fe2) (w 0x10d45be85e10882 0x214204dc46310a2 0x21743d684630ad2 0x215c23f85e10882)) (q (w 0x25b449e844910aa 0x1d443ad8715138e 0xcbc23b85ad0ea6 0x21541a488570686) (w 0x110442e89150912 0xc1a224c5f50bc2 0x14841f1830789ca 0x20aa2b4c47910b6))) (q (q (w 0x218430a8569012e 0xea4428847910b6 0x10a42248861113e 0x1784220885d122a) (w 0x110442e89150136 0x20aa04dc7ad0bc2 0x1fc45044307860e 0x174c5c48b8d040a)) (q (w 0x218423c885b0c2a 0x185404b83068753 0x214423c885b10c2 0x227c1f185211a96) (w 0x217448a88610752 0x11e442d85e10882 0x2124071872c812f 0x26c42a8915025e)))))) (q (q (q (q (q (w 0x16b43a889350bea 0x110442e80970912 0x245421e87d10bc2 0x25e2f0844110ba) (w 0x245404d843d0855 0x4be2f0844110ba 0x217448a843d0239 0x47604b85e10882)) (q (w 0x20ac27281c9181d 0xdfc04d8857070a 0xb1c23c885b07c2 0x122408e8849087a) (w 0x4bc3e8847110c2 0x110442e8915012e 0x19444f5411d8bc2 0x105c3f8811d0996))) (q (q (w 0x110442e835d122a 0x216c04b83e10bc2 0x32c45d0411d88f2 0x15442388b88825f) (w 0xbfc22b812e8393 0xc2c21e85cb06e6 0x11fc2d687530e2a 0xfe41a2885110ae)) (q (w 0xf8408e85a30802 0x216c04d8097074e 0x212c244885508f2 0x110442e89150fe2) (w 0x15142fd40978bc2 0xd8204dc67d0e62 0x4761e485f7075a 0x180c04b8c57109d)))) (q (q (q (w 0x25c234885e812f 0x29d204bc7ad0f12 0x18742b2412f858e 0x10ba183c5870b1a) (w 0x39413b430b86a6 0x2fc5984385847e 0xeb617f89fa8753 0x34d40d6809905f1)) (q (w 0x123419441ad8e6a 0x10060e5848e87c7 0x2eda214c5d91821 0x185460d44418c3a) (w 0x282410289fe8893 0x2db223cc5d30c1a 0xfe421b8ccb035a 0x122630a8478835b))) (q (q (w 0x158a247cbe7081d 0x134c6044545840a 0x1b7a2a8c07d0692 0xe922b2c0df01b6) (w 0x128c0414035806a 0x106c2ca8cf68107 0xe964e389190842 0x15a61ab83bb17f1)) (q (w 0x28d22c3c34d10f9 0x16560a6849b03ba 0x53461384c50906 0x81413d46038906) (w 0x19460be8ab70c5b 0x2432149c2931361 0x27e04f82930142 0xa644d880991219))))) (q (q (q (q (w 0x120c04f85a9052e 0x16540e0409f846e 0x27c00c848302fa 0x8dc04c82768143) (w 0x77412c42938142 0x7020eec14d0936 0x12e414981dd160e 0x120c00c809f0142)) (q (w 0x285c581409f846e 0xe1a050c1510de2 0x380425d84530302 0x27c11b84830142) (w 0x7042018b148527 0x285c28f838904b2 0x544378849b06ae 0x2fc418742978016))) (q (q (w 0xd4432885630d76 0x60425d84b900ba 0xc3e2418a45046e 0x48c07489131039) (w 0x146c17b84988b2b 0x16540508293061e 0xa4e04f82370906 0x180c3718dc10ab9)) (q (w 0x8dc050809f1bda 0x6041c7430f8906 0x28404f8e010976 0xa4c1878483046e) (w 0x286149830f05e6 0x702179c5951049 0x77412c852f055e 0x127424d8a170646)))) (q (q (q (w 0xbe40a886f1052e 0x12dc55b81250302 0x27c11b84830972 0x28c35d829a824b) (w 0x269c2e9855905ae 0x8dc2418a450526 0x161c19340a3824a 0x1a9424d81511786)) (q (w 0x16a420183830a5e 0x27c11b84831456 0x28e092854b0146 0xe450b858705ed) (w 0x120c0a681dd093a 0x282149c09f046e 0xd5a051c2930146 0x12ec02e82f90de2))) (q (q (w 0x28c0be855b0ca2 0x49404f82370906 0x20742a580a08147 0x28609280a301d2) (w 0x3a440e89c10cd9 0x392c3cb80168147 0x9ec14c85a907f6 0x8dc25a835700ba)) (q (w 0x120c5ee8c8d0382 0x4962a680a10146 0xa5e24e8a5f05ed 0x54417d8bc31aed) (w 0x49425d8181052e 0x2840518483013e 0xbe40a88296824b 0x120c25c84b70302))))))) (q (q (q (q (q (q (w 0xa6605080a3013e 0x54414dc3010e11 0x102c24e4297852e 0xb5c2d4814d03ba) (w 0x194413d8aaf0c0a 0xa5c0c084bb00ba 0x28c04f82370906 0xdc20eec2990142)) (q (w 0xbe424c857b0886 0x4942c386f10632 0x284051829903ba 0x300c050c09f0906) (w 0x4961a9887c8147 0x44157854d0a5d 0x2f0c19182590936 0xe624182f70072))) (q (q (w 0x170c2dd86611131 0x1c242d488fb0af2 0x544076838105f6 0x177401c849d0932) (w 0x5f429982930382 0x8dc25d84b71126 0x28409280a3013e 0x17a429740398906)) (q (w 0x7042d4817d1bf6 0x96400885dd07fe 0x127424d8a170646 0x8dc14982f902a2) (w 0x120c09280a3013e 0x28401c834f0692 0x48c3fd8d3a813f 0xe41a4809f001e)))) (q (q (q (w 0xe624180a10146 0x380204fc0e91039 0x12cc11b8a870e46 0x28601c84c1013e) (w 0x704372817d0c59 0xe4260809f046e 0x2c1c37240a38142 0x292c1558bbd01db)) (q (w 0x130404f82371362 0x158a092c0a10072 0x281a0eec2710712 0x2bfa12ccdc1177a) (w 0x2c1c12c427181be 0x130404f82370aba 0x120c0c084bf0072 0x2c2412c42938142))) (q (q (w 0xe4260809f121a 0x2ef415880ec84b3 0x26414d8a930556 0x8dc092829304b2) (w 0x28401c84c1013e 0x2660738afe8073 0x28641a8063106d 0x2342076ce4b0931)) (q (w 0x3432092c8c100c6 0x221a12cc18106a2 0x120c72580ed0a56 0x2fc1c342938986) (w 0x8f40fc42978172 0xa6622185b883f3 0xbdc14d84cb06ed 0x8ec18042af85f2))))) (q (q (q (q (w 0x54612d815104aa 0x1d6c51684a11885 0xcbc40087ed1ab6 0x152c2a38bbb099a) (w 0x19c4088a251c62 0x5400780190bea 0x1fd4074881d0252 0x27b4412430f85a6)) (q (w 0x4cc3218957141e 0xefc3f6875d0e1a 0x38c413f84cd0b66 0x25dc4088a250fe2) (w 0xaec2fa897f00ce 0x207400a800f0032 0xb3c3fa87cd01d2 0xc404432385a6))) (q (q (w 0xc3e1678323061e 0x48c28d84d70935 0x4a6074881d0252 0xc8e48781f1182d) (w 0x27a074c0e91449 0x26b404f43279c62 0xdc64e0809e86a3 0x27a1c7c6171c79)) (q (w 0x249c04f43ff88ea 0x102e07186c08807 0x79a01bc123006d 0x2a840f141e784fa) (w 0x11d609184a483c7 0x33224cc4c10c79 0x185c31540cd89ae 0x129631187628943)))) (q (q (q (w 0x396a259c6231431 0x340408d44b584fa 0x12de1a788908237 0x314a295c6230e3d) (w 0x6242e04547802a 0x15760608d9c8a9b 0x2082184c27d0611 0x223c44243318662)) (q (w 0x15ee447857e8af3 0x8c22bfc27d1ca9 0xdb447742318d1e 0x15e5c580568b2b) (w 0xa6a1edc18907b5 0x2cc36945b98022 0x73450740b3978e 0x1d7432182a51b6a))) (q (q (w 0x1c3a2e0c7530ece 0x177617c82fb1ada 0x231c301c063116d 0x63e5c7818e8c0b) (w 0xa2e145828904cd 0x18ae24184c512d5 0x22e2316c0bd04b5 0x16c231ec063000a)) (q (w 0x20d22e0c27f0b82 0x2472328c845000a 0x1d743a88a37138e 0x19b621e8c068cc3) (w 0x35a233ec1611b65 0x20541de836b0962 0x248c2df896712fa 0x5dc5ab85a5047a)))))) (q (q (q (q (q (w 0x12c610887e686d7 0x1a9606d823f0241 0x1e82358c30d024d 0x2ec46146bb80da) (w 0x153c47f46c194e6 0xa0431f8e5311d2 0x22c410488771676 0x144039804f04f2)) (q (w 0x1b8c1fb807e809f 0x2aa417282dd009e 0x230c3b482550bb6 0x31cc07d884514e6) (w 0xcf2027ca731186 0xa046bb82ff1a22 0x230c2d3823710ee 0x164104407f94e6))) (q (q (w 0x2fd4260817f097a 0x21dc1408e5311fe 0xb7462488e90146 0x320c55482ab05ca) (w 0x1b8c03f8a4b04aa 0x1b465080f9082e 0x110c45888450f42 0x16653988c3009e)) (q (w 0x1fe12b85a71aed 0x24640cb857b023d 0x1d743a882bd0cea 0x2cec1408d5b0202) (w 0x4ac0a58b4f10ee 0x1b43f3882511ea 0xeb403f40a3803e 0x1e840368ca10146)))) (q (q (q (w 0x13c22188b1108a 0x1fe53988c30d82 0x125c729858d11fd 0xf946428281092a) (w 0x2d3c1c4838310ee 0xa5408482e705ca 0x265452582571906 0x1641fe823b014a)) (q (w 0x1b462488e900fe 0x211441287a11942 0x230c02784431162 0x240a027c6c114e6) (w 0x29cc461804f0116 0x13c0788c76809f 0x230a02cca731186 0x105203fca731292))) (q (q (w 0x1fc2d38257186e 0x13c07880590562 0x16653988c30d82 0x1bd43668a8315f9) (w 0x10741f4894880ff 0x1644588ca100fe 0x29cc46180f10f42 0x13c06386c1108a)) (q (w 0x283c7368696809f 0x374371405984fe 0x169c588407f81c2 0x234a045cacf0aba) (w 0x13e060804f1806 0x3041d480311b11 0x36bc3aa84208063 0x28e19a891906ea))))) (q (q (q (q (w 0x8dc05e80b71c01 0x3e623188c2814b 0x24a2027c7c7009e 0x29cc4614109858e) (w 0x58422688e8823f 0x11fc672414b82b2 0x95e15a8cb2832f 0x30ea14ac1770629)) (q (w 0xbfc6a643159866 0x14e40ae84a8875b 0x12f65838ca6892f 0x254c26381431035) (w 0x13040dc4539898e 0x70451586388abb 0x18e61698b2a8bb7 0x28dc379864104d9))) (q (q (w 0x61a136c77d0eee 0x68e0d181a900a2 0x18fe11284d90286 0x1fca214c3890851) (w 0x8a415980d71452 0x1b364c48b468d83 0x22d2369c2b30c46 0x1b4c05d86e588c6)) (q (w 0x11a402746d38f72 0x1ee2378c7b90da6 0x102c48646f388d2 0x19d40c747099b82) (w 0x17b20c7c15b146e 0x130432d452b8a56 0x25a32dc54b0906 0x5844cd471f977a)))) (q (q (q (w 0x1b4e36980968e47 0x2e6a398c2b3012d 0x3e239ac7b708c2 0x180a07cc73508d2) (w 0x144524603800a 0x2b342b94735915e 0x14e463f475586c2 0xa6a29cc17704e6)) (q (w 0x2b0454f47638616 0x1e26070830a8ed3 0x3342119c2350465 0x18c60a4235846e) (w 0x986130893e8f2f 0x23fa2dbc8ad0b6e 0x98462887ad9c3e 0x2432130c5b715f2))) (q (q (w 0xb8c173825501d6 0x23fa2dbc5bd046e 0x2dc14d47cd88d2 0x11bc21447d19906) (w 0x333c358883a8853 0xbfc40946b1845a 0x240410887e28fe3 0x11945d747f58c36)) (q (w 0x170613f85c1128a 0x15040b2887b03e9 0x7d23fdc2c503d6 0x7ac2a081650bf2) (w 0x18c45f45f9858a 0x7a47164815800a 0xa2e13482670516 0x1052034c0691081))))))))) (q (q (q (q (q (q (q (q (w 0xa6a324c5e50c92 0x10f424083490abe 0x206e23187c28abf 0x3741aa81af0535) (w 0x1a20d7c43d01c2 0x16bc3a987151026 0x262c54588db05fe 0x6bc5e488e5087a)) (q (w 0x65c4d2883080d3 0x9fc17f831911b6 0x30120cbc0a711ca 0x65c73d8373076e) (w 0x1cc1a584311696 0x6bc5e4806906aa 0x9fc40d88bf1a96 0x1a640a88cf087a))) (q (q (w 0x1eb20cbc46f0fa9 0x22b413088fd00d2 0x6be23088fe80d3 0x98447e88cf102a) (w 0x10741f4894a86ab 0x22b4221825d1602 0xa042d887511232 0x2ec420881511fe)) (q (w 0x23f44678355117e 0xd56034809704c2 0x22fa3eacccd1515 0x2ec3e1881d88c6) (w 0x1f32410c069012e 0x209604b87c312a2 0x31c45f8bc911c9 0x994133846302c2)))) (q (q (q (w 0x209448082c714a2 0x1d743a88a37126a 0x210414087c30b5e 0x1a41aa87e31042) (w 0x1a6456826111fa 0xd5646788150f99 0xa6a3f1c07d1b2d 0x2ac45f08821847e)) (q (w 0x38c1fc8bc90532 0x233c40e8825887a 0x23f43e187cd102a 0x1a443988ad04c2) (w 0xa645f0829a8f9b 0xd5407183f91a8e 0x1f0c40d88bf0886 0x9843e688fd00fa))) (q (q (w 0x1a60348873115a 0xdca1aac82104e9 0xa6a028c05f00a2 0xeca073c0e701ca) (w 0x132c44a43b38992 0xece4b983b28993 0xfe407183a901f5 0xea605f87350872)) (q (w 0xea61d484691161 0x1cd65de82dd15a9 0xb4423484b31161 0x2fca3e6c7b51002) (w 0x11a445886230a8e 0x8fc36e817b0922 0x388413a82790b42 0x1f343da88010752))))) (q (q (q (q (w 0x1a41308af71146 0x36d40e682508753 0x1dcc17d41cd854a 0x1eda3e6c40f0fee) (w 0x25ec07d807d0236 0x200604b846108d2 0xea4400844314fd 0x514078888c9003)) (q (w 0x13941ff807d0352 0x30d453f43ff8452 0x46c07c481d846e 0x13c40083ff103a) (w 0x3e604b83a900d2 0x5521ffc4e50ddd 0x2e9c54984a5126e 0x112c31181e30566))) (q (q (w 0x1a404b823701f2 0x188c6fe40f98752 0x54431415580d2 0x5520f1c019001e) (w 0x55616881e30d52 0xeca159c63d1191 0x18f6034862302aa 0x1084377c6e50f71)) (q (w 0x303c3a8832f1232 0x34842f985810b62 0x3c4077888d0706 0xb3408380c701c6) (w 0x89c3f989750cc6 0x25cc3b584a505d6 0xbaa113c4cb0c46 0x18f411385d70fe6)))) (q (q (q (w 0xea4311815501f2 0x15413d422780d2 0x5f404485a50412 0x1562658bdd0a9e) (w 0x152104c22105d5 0x331202ac2210c46 0x28213dc8c71902 0x143018b990266)) (q (w 0x16bc3a9871504f6 0x206213dc76b0566 0xe3403c80fb014e 0x16a4115823f013a) (w 0x1dac14e85210bd2 0x10f4071842f090a 0xb366748274813b 0x34240718547013a))) (q (q (w 0x1aa402a862304f6 0x188c07182cc80ab 0xb3630188c6813b 0x20dc2fb859313f1) (w 0x25c4462448591aa 0x31c242800500c6 0x14cc1008279059a 0x246449a896d0f36)) (q (w 0x1d743a8875b0c86 0x154282809d0b5e 0xa740aa86230752 0x1a411386a90442) (w 0x12f202ac0f90ed6 0x41467685850b4a 0xea402a84d70a36 0x55431180f90482)))))) (q (q (q (q (q (w 0x89c3548221056a 0x89c35481ff00d2 0x1560f180690752 0x276312861b0ac5) (w 0x221c24d831f0a5d 0x54c082c4c30906 0x25a421f880682a7 0x11144344155959e)) (q (w 0x55443b8acf08c2 0x78e535811e82ab 0x7fe0c08e4f1939 0x6a110cd611881) (w 0x7742ec8def0526 0x6dc0d9848314d2 0x195c1c3803902a6 0x274557837f193a))) (q (q (w 0x188404f84c30906 0xd5a01cccab0c36 0x156c1028aa503fe 0x10dc6c7803902fa) (w 0xdac29c4039959e 0x78a0a9c09f0986 0x130c655862108c2 0x1e0c0a98039022e)) (q (w 0x5542618483185e 0x259c21382208073 0x180413981538b4a 0x16ec2df81771bc6) (w 0x54c13c415589a2 0x13442df817704e6 0x3ce079829482a7 0x2abc4b385a51976)))) (q (q (q (w 0x13442df8155040a 0x16fa0a9c68702a6 0x54c63c84d101e6 0x21a2079c4d102ee) (w 0x21dc268846114d6 0x1922079ce1301e6 0x54e38a889d014e 0x21ac2308d2b10ed)) (q (w 0x332c2ee41558f2e 0x111404f80e101ba 0x5f60aa886907f2 0xfe420780b90bb9) (w 0xcc05f84ce836f 0xfe4222830b036e 0x21a404f817d036f 0x11a43d7417d82aa))) (q (q (w 0x21ac017887703bb 0x363c079803902fa 0x305a0aac15510d2 0x18c3dc417d9306) (w 0x1a3c73541e38f6e 0x363c01741ff8266 0x1eb403188bf0443 0x1d8a113c03901e6)) (q (w 0x38c0db429381ce 0x89c4678155013e 0x22fc69581ae836f 0x6de11388cf036e) (w 0xa4c18081811399 0x169c4e98c30844f 0x9e2149c67f085e 0xa4e0aa82931016))))) (q (q (q (q (w 0xa4a12bc2d304ad 0xa4e0aa80e3087e 0xa5611b87351491 0xc7e08b8d2d16e9) (w 0xc7a1abc461023d 0x45a18fc8a50f2e 0x19ea1b5c063005e 0x15c12382c90af6)) (q (w 0x246449a86cb0582 0x1c0437f87030e2a 0x1d0428582128753 0x256423d87050752) (w 0x47c47a87e712c2 0x6dc1eb836d0b56 0xe4079815506d6 0x1d040df894e8427))) (q (q (w 0x6fe283847b0e0a 0x4cc109836b07ae 0x3cc0db8293063e 0x2faa109c1550072) (w 0x11a44698c5118ca 0x84c3ca87b900da 0x554149831f07ae 0x11a43dd41b7836e)) (q (w 0x231c1b588df0427 0x5540798039036e 0x2820dbc6870526 0xa4c62688370442) (w 0x2860798039036e 0x27c13882950fa1 0xe40508097046e 0x189a01cc15501e6)))) (q (q (q (w 0x28628387150ece 0xe43128c930071 0x3ce3cb88d48073 0x25320aacacf11c1) (w 0x6de0798c3108c2 0x8860db8d8f1189 0xa4e1168133104d 0x152214ac445157d)) (q (w 0x63c66386810e72 0xa8438e86c90e7a 0x1c5c6a68153054a 0x8b41eb81330a0e) (w 0x128c483815504fa 0x6dc46288f90072 0x55662882211166 0x55404b898f0529))) (q (q (w 0x24040db87d7118a 0xbfc0db88c5088a 0x55432a884682ab 0x23146a081b7118a) (w 0x2d0c4624155836e 0x6cc04e4295836e 0x130c6548105096e 0x2bcc1fc87d70906)) (q (w 0x18840db88c5086e 0x6b4665829507c6 0x55446a83f9086e 0x8840db88c51052) (w 0x6dc4b088c4813b 0xfe421b840c820b 0x272418586fc82ab 0x10dc1fc80b9017e))))))) (q (q (q (q (q (q (w 0x6dc462809d099e 0x24040df8846852b 0x189448083d7120e 0x22cc4628d19005e) (w 0x27444388e10442 0x235408281b70fae 0x6dc4628445052a 0x35419b8420813b)) (q (w 0x4162878dc881ab 0x13445358e1304dd 0x10147098356836f 0x1242ca41b7836e) (w 0x6fe116826704ca 0x9aa110c0e10535 0x97421d82670466 0x18c01787da8467))) (q (q (w 0x2e43c482f684d7 0xfe45b681551996 0x63c5b582ca852b 0x97421d8a370c86) (w 0x25a165c133045a 0xa944a1430b8faa 0x1e9218fc25d0876 0x11a43d24357854e)) (q (w 0x118414a87b686d7 0x10fc579809f08d2 0x27c14a811e8753 0xea4695843f15e6) (w 0x256415b84b0852b 0x234c0278961012e 0xe42d58c51023e 0x2af21d4c295036e)))) (q (q (q (w 0x37e43178511022a 0x1df412380d51b1a 0x10ec36886f90e8a 0xadc165411584ba) (w 0x109c3508096884f 0x116c71f809d022a 0x188465581b70072 0x1ec46558bef116e)) (q (w 0x22ec41a87b70c42 0x2fac4a088c3100a 0x6dc2d583a9088a 0xea623181e2822b) (w 0x10de2028427823e 0x1f6a08ac295022a 0x111453f44858422 0x1a1c5b4449b822a))) (q (q (w 0x12de24d8c468963 0x1db225eca7f0229 0x14f42e281051b42 0x10ec0be84f70a76) (w 0x1e9c20a417d84ba 0x5f404b897b0116 0x116423284bd12c2 0x11840db803908d2)) (q (w 0x141c1eb84b7013a 0x5f608a849b0962 0x1fdc00580311481 0xe412e808b0182) (w 0xc453b85148063 0x5f441c88b7118e 0x2b3c14a81b704ba 0x27401c849b08c2))))) (q (q (q (q (w 0x1fd2045c115096e 0x25840188097056e 0x118404588cf117e 0xa5408a849b15e6) (w 0x30ea018c1b70072 0x332c1f1403992da 0x2c3a045c155035a 0x95404b409d936a)) (q (w 0x10fc2228604822b 0x5f60088ad682ab 0x2d9c06187731b11 0x6c00b85b88187) (w 0x6de29d8a74835b 0x9561a787191199 0x5f214ac3210f39 0xe4c2ba417d802e))) (q (q (w 0x19e472843218e9e 0x1c54561837a8727 0x2d4c65c8775078e 0x33521f1c5070b8a) (w 0x1434087449b8636 0x82c65244b18a0e 0x12f629a812e896f 0x31ec4228c8b18a1)) (q (w 0x245c1de89fe8987 0x392c29643bd88e2 0x1fe4206850308de 0xef42f7893108f2) (w 0x174c002883707f2 0x130c42187ed0c2e 0x11e64238c4b077b 0x31c2267c2bb0c8d)))) (q (q (q (w 0x11a4328447988f2 0x118c2618843106e 0x11e423188350872 0x167c20844798f56) (w 0x2df426a809689a3 0x20dc4cc882d0bde 0x19442e182df00aa 0x17d448785fb108a)) (q (w 0x130c421856706ba 0x1d74321883508f2 0x313226ac751126a 0x1354163882d00aa) (w 0xd742fa84c31086 0x160c2da84790ace 0x1f3c53684c31086 0x14562658d6689ab))) (q (q (w 0x194441b886516f9 0x130c4218c7b080a 0x14f40b589648a5b 0x2d846d3805718d6) (w 0xfc5f0882d058e 0x20bc3e782c10a5a 0x2df421a83f9107a 0x1d4449a87530e2a)) (q (w 0x20dc1d188390b5e 0x160c2028c7b0ca2 0x210c23c84d51082 0xd0c66b43a38986) (w 0x142c59c848a88f3 0x20cc2618c8889ab 0xf2404d452d8746 0x110c18c83c28137)))))) (q (q (q (q (q (w 0xf2626188428787 0xd62261c90d012d 0x25a1acc38908de 0x1254641423b8476) (w 0x10540618d890b7e 0x22ea061c40f0b4e 0x1f6a29cc8f5000a 0x30ec3c945498406)) (q (w 0x1d6c4b680050a9f 0x1a2a2adc0030b5a 0x2a0443445638c46 0x201415d8dc113c6) (w 0x15222c0c9351232 0x16b43a88919126a 0xf4c1b3454980c6 0x3845e443d3872e))) (q (q (w 0x7ae0f581f48b2b 0x25a09fc13f012d 0xaac04b41f584a6 0xaae158809684a7) (w 0x25a060c0c1012d 0x2dc04b425b84b6 0x2f605e8096816f 0x25a0a2c145012d)) (q (w 0x8e404b4237846e 0x51e0a380968473 0x55a0a6c14d012d 0x252404b41578482) (w 0x16a64ef80968563 0x25a15cc2410571 0x26c404b45b9973a 0x16fe4a880968b77)))) (q (q (q (w 0x25a2e1c749012d 0x333404b45d79a02 0x18064cc80968bd3 0x33fa1b4c369012d) (w 0x24e404b46038482 0x189e60180968c0b 0x285205dc0bb012d 0x2b4404b463d8482)) (q (w 0x19563f580968c93 0x25a32bcdd7012d 0x9046704663986a 0x46e08d80968cf3) (w 0x25a0b8c171012d 0x25dc04b447588ea 0x19be120866e8cff 0xd202dc05b012d))) (q (q (w 0x54404b40358482 0x13e027809682a3 0x25a340cbff012d 0x29404b462d8c5a) (w 0x8d611a8096814b 0x25a2dbc5b7012d 0x1f3404b46878de2 0x1a3e36080968d17)) (q (w 0x25a350c709012d 0x1b3404b46c1974a 0xffe1ff80968d93 0x25a366c7e3012d) (w 0x9041e146d19102 0x25e06180968483 0x30e18689d507e9 0xc3646080311171))))) (q (q (q (q (w 0x35ea1e1c22d19dd 0xb0c4eb43f5842e 0x18d432980d9057a 0x4c44cf40098012) (w 0x18c3ed40d98162 0x18c3ee4635800a 0x18c46446538fb6 0x35942af46f1861a)) (q (w 0x234308455f8692 0x339c2ab84d30e36 0x10ac2d1859f0862 0x10d45b1408d8692) (w 0x19bc24f442b87f2 0x103420a85a3017e 0x2a9c1ab8830882b 0x16c4062875086af))) (q (q (w 0x155e48488a2818b 0x271c132859716bd 0x18463ae8751146e 0x23144bf861705d5) (w 0x22fc06984e08cdf 0x257c45185cf0fb6 0x45c31088b910d2 0x316445f45cf8062)) (q (w 0x1d442c0866e8df3 0x188c2d683ff05d6 0x1e4c62b88a30df2 0xffe2e788c10e62) (w 0x23042c0c6f90f25 0x8a41ff45cf92b6 0x11d21ffc8b50b9e 0x1f448d81a90c62)))) (q (q (q (w 0xa042c1868f09ca 0x11d63118731100a 0xaec48d81591b4d 0x1cc432a8973118a) (w 0x16b436484750c46 0x314223ac7310c46 0x15242c1c8c11282 0x514316454986ba)) (q (w 0x4422a8c43d0aa2 0x24d43a08df91396 0x1d443ac853b0a7a 0xa0459185af13b2) (w 0x21fc45b8551106a 0x44645f879307ba 0x120c61c825508a5 0xd2408886cd098a))) (q (q (w 0x1cc42fa825d100a 0xb1c21e835d0b06 0x4462a488b50fb6 0x2143e5825f0b5d) (w 0x15bc366839b116e 0x19744e28741106a 0x1ddc3bc8215042e 0x2bbc63589db0efa)) (q (w 0x1e4c1ee81111172 0x160c3ed82c70f6e 0xd7443f88bb100a 0xa1c5024085917e) (w 0xfb46bf81e703ca 0x1b0445b867d0382 0x22e43db85330aa6 0x140c52b852115da)))))))) (q (q (q (q (q (q (w 0x201446185d305ea 0x29fc1c888bf0c3a 0x25fc2378471117a 0x22fc14088050e8e) (w 0x11bc3044111918a 0x19e42c242158bb2 0x95665a81590a66 0x9a212fc0d31a71)) (q (w 0x29ca143c22d04fe 0x584308439b80c6 0xaec68b85c688a7 0x114e3a88453138e) (w 0x1e52290cc4f119d 0x1d6c4b685499876 0x95a2e7c5ad0aa3 0x33c13442578c2e))) (q (q (w 0x1ab4397415f82be 0x822154c5170552 0xa041fa42098c3a 0xc542d843f580da) (w 0x314452d8bea862b 0x145e46886f311a6 0x14d41ee821713b1 0x18464b08a7e8c13)) (q (w 0x266a2dbc6d10b6d 0x7c613f81ed03e2 0x1ee2316c20f0ae6 0x195628b80a71aae) (w 0x2d6233ecddb021d 0x2d52356c2d305ea 0x1ee446788090a06 0x187416986ad0766)))) (q (q (q (w 0x162356c809119e 0x99432d815b1902 0x220c46582bb05aa 0x21ac11688370502) (w 0x99417a8b5484cb 0x1d7451b864302be 0x20dc140822d0b5e 0x145c3ee868710d6)) (q (w 0x1b4c5aa42658f72 0x4b409880088cb7 0x57c16180c900b2 0x28dc3218d7f050e) (w 0x196c11685af0eba 0x232c13288c902c2 0xa043dc87dd1106 0x99628b886b106e))) (q (q (w 0x202426686ed16a9 0xa1c06480088cb7 0x122c0ac8137143a 0x9fc2c285050cf2) (w 0x139461d88a48cf3 0x25b468981c50cf2 0x28dc3218715138e 0x1d743a987510eb6)) (q (w 0x232c463847f0b5e 0x1e543ee861d1106 0x1a1c13f822d0452 0x1ee432d88c90a2e) (w 0x161428d8b548cf3 0x1ee430e867909b2 0x1c50746798452 0x4ac4b9829d000f))))) (q (q (q (q (w 0x136431f81a3061e 0x1a1c13f82290c3a 0x1ee432d886b0a2e 0x234c2bb89308c7f) (w 0x16409586f30346 0x271c58681c502ca 0x1d743a88a370c86 0x18fc463847f0b5e)) (q (w 0x232433c85330aa6 0x8a4116827f0cb6 0x21ac3dc82650d0e 0x220c46585170d5a) (w 0xf20d1c8cf0c3a 0xf60a7849f03be 0xdcc1a38297083d 0xfdc1b885cb0886))) (q (q (w 0x30407d414f8632 0xfe40a7835b00ba 0xc641b9837b098a 0xfdc1b885cb0886) (w 0x92c59b887683bf 0xa9c43b42659062 0x34c14345778f5e 0x1ef43d587a502c2)) (q (w 0x190c51b8655054e 0x58459d82868c7f 0x18fc469884511d2 0x29c13b82650aee) (w 0x1d9c3ae8643146e 0x169c3b585af0ea6 0x14142938bd707f2 0x1740ef841f006a)))) (q (q (q (w 0x53c0be835b00a2 0xdec1b984db098a 0x168c221831909e2 0xdc42e583f907f6) (w 0x136c5eb403587ee 0xe7c29740518482 0x350c4b1814317da 0xfec2d1831903ee)) (q (w 0x42028c051006a 0x31643d0405d876a 0x125c3b0414f91fe 0x92c09681310b2e) (w 0x83c6ef41df84a2 0x15d410b877e83ef 0xf1c0ef82a70bca 0x1d444e3875d0c86))) (q (q (w 0x1f0c2d787590e82 0x43423487bd0f56 0xf1c2d787590e82 0x116c72f410d8ed6) (w 0x77c0fb829f04a3 0x271c3a083111216 0x1d443ac86431232 0x23a43e385b10eba)) (q (w 0x23d446988ff108a 0x135c262803f021a 0x107c12082fb014e 0xfa41b6876b1a42) (w 0xdc401a83c707f2 0x5f2028c05107ee 0x258c1bb839f076a 0x168c221831909be)))))) (q (q (q (q (q (w 0xfdc1b885cb07f6 0xc5c02e410d806a 0x1762d183770c06 0xe7c0efc4150be1) (w 0x5f61fd859f02fa 0x1cfa0efc59f03bd 0x233c3ca85af042e 0x7de002876b106e)) (q (w 0x58415d827310e9 0x14d44f085fd02b2 0x27fa120c9350b4e 0x1cec120890512b2) (w 0x239c3cf82170aea 0x14140fb884311fa 0x5f41dc83b703be 0x17426d84d7098a))) (q (q (w 0x110c18c80510bc2 0xd41e385cb07f2 0x4341fb83fb06e2 0x306201ac2ad0bae) (w 0xb5c30540518c3a 0x246449a897080bb 0x271c54c841a821b 0x5f629b833b1232)) (q (w 0x19420efc5350219 0x11431b41f78736 0x7de63d81f6808b 0x21940708d271a65) (w 0x1d2c1de83f9081e 0x14b4420843905be 0x31ec42281f7106e 0x5a20fbc3c90746)))) (q (q (q (w 0x7dc5ae404d809a 0x2874024864682d3 0x30e05880c28093 0xbaa0fbc1cf0801) (w 0x328c46841f383e6 0x2f142f64241915e 0x51412d426595da 0xab629381ac828b)) (q (w 0x1ba16fc2bd125d 0x43a037c1890b56 0x84022410f8d6a 0x21a2022c36706c2) (w 0x29fc08f43179802 0xd862e489d68633 0x23521b3ca5910d1 0x1e521bdc8c500c6))) (q (q (w 0x283a1cfc79300c6 0x166c4524127824e 0x364a1d1c0a7083e 0x21ac0b184a90a66) (w 0x92c41883eb0b2e 0x78414e88831196 0x190c15987b90d52 0x16bc3a889c70eba)) (q (w 0x58e14188091046 0x24c428283a304f5 0x25b40b180af116a 0x208c3dc85af0eb6) (w 0x185c14181891012 0x1e520b1c9470346 0x234c36988cf145e 0x16b43ad896d0de6))))) (q (q (q (q (w 0x14c64d41e18a2e 0x10e406080e101f6 0x9ee22a837280a7 0x4520d4c1a902d1) (w 0xa040b443a38e62 0xf265a58600877b 0x5c4196847907cd 0x5c6039834b0016)) (q (w 0x4521f3c6810c15 0x81c04743f78b4a 0x18603083c5097e 0x29fa047c14702d1) (w 0xa6a0a3c1e10c4e 0x29fa103c2af0992 0x11a44bd42af8182 0xa565268294878b))) (q (q (w 0x130c07b82e30791 0x1cc42dd80a501c6 0x13c0f080a58896 0x118c3bf43c9828e) (w 0x1d6c5168305067a 0xa042d98cb715ee 0xc160b483c914b2 0xa043bf806f0f85)) (q (w 0x28b43a0836708c6 0x1d743ad87590cea 0x5a43508af70b5a 0x13c18284050896) (w 0x130a037c295028e 0xfd43d743c99b82 0xfd6231877f0f86 0x4ac0a683c915ee)))) (q (q (w 0x1bc29485f08793 0x3841e481f50b42 0x5a405e80b70536 0x13c182844b0e62) (w 0xfd2037c1e1028e 0x16e412d8af70256 0x13c398816900de 0x188c364406f828e)) (w 0x13c398806f03eb 0x6f828e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139102516093015),(3,4464382312605370720292),(4,17614015394803177156301048845757890564),(6,117659959222405),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(19,15237582624166085320745),(23,9335079439123485098071),(24,2040039),(25,118760477474949),(26,15369674953),(27,896314743211597958),(28,28790300689),(30,69219341984059481622904965),(32,846840450591954385373912924167),(33,1860078463848685671),(34,1012734087004457316413960527890),(35,886472666585048120431806390313),(36,93696215411453565665189895),(38,262464748901864310168371920935),(39,16912449588),(40,1148555360107741359),(41,118211795279924),(42,9372085500763611988040),(43,7748761920290473484528563232473119),(44,51177732271744540592822693277680771078),(45,140200014569524),(46,77380661420844620061180066),(48,69823804902870147308519559),(49,16979255381),(51,1335399),(52,16107044936),(55,7379454300747444428852),(63,1135025313731870844),(65,487305287043602413890328299680920874065986),(66,626470203249904077452016541748),(67,51177732217273365512439038432784826374),(68,9445818460256972906672),(69,5152348602383830086924239042576546),(70,77077544396112542662516937),(71,125905154768936),(72,1148550411634647238),(75,9187451443336132591668),(76,1040449723704950919),(77,519972560624358359966120225943177501679682),(78,70126220951342822947627143),(79,1966243),(80,15385147569556372815908),(81,15237834833441799725129),(82,139102650818612),(89,567659611894114294978831787170373013356594),(90,3099179116718851145732),(91,10000425012),(93,14295572532),(94,10000310324),(96,14295408692),(97,102770058316503180300951557),(98,572025880273862712),(102,9445818459157327061168),(106,1540278906215915527),(107,1139543212245262498),(108,4464494902046164852741),(115,1080982120351064196),(116,89618654216292),(118,71335183677961896652873934),(121,139652339056725),(124,100612830724148),(126,4686017978109652295711),(128,4464503913093844508694),(129,1148557008570015906),(130,4237311749177297981555786200275051154778791982),(132,115463853326510728799313942),(134,1860056472475066390),(135,983023526799527498958405967942),(136,4361243003350225510317978775117865),(138,103366039601204),(139,136903426236500),(140,675609216962428956),(141,959377233830805556),(142,115464517409333667837845572),(143,16913170556),(144,140200014921878),(146,1139547059529613432),(147,2089338271200011277764908911198212),(148,139103590490275),(151,572017631184740383),(154,72846304058987637320040653),(156,65289853396413177886998660),(157,136904567357609),(158,115465624466195065928032359),(159,95119098552372),(162,846769648611401780),(163,8389312564),(165,631425591254541697852643811367),(166,125905692565556),(167,138554572243065),(168,8449455543861774262324),(169,69290390808163368288309086914617974825),(170,1139547610224992356),(171,1026915284114505781),(175,93693817303195486557298695),(177,77078356016770753403199529),(180,1376296),(181,17614340000011127101951973209923690502),(182,49187399125022055856702240644382621705),(184,5131984484808429044155818232045620),(190,1860048775423909967),(193,819750800968704134),(194,1035923583082487942),(195,1035927981531652230),(199,130868286256345334082248740),(200,11363757331797856657444),(202,1040449725517078711),(203,1148538315999994006),(207,631419243840446821342454792354),(209,140202094755926),(212,1044931881580167208),(213,6752080354658409570391),(214,131956026753228),(215,138554572144725),(216,37480611392548597035008028),(218,38387564200826136401616927),(219,572019280452378686),(220,9408924972660920082594),(221,140204444410069),(223,6287759928510736232138759754465301),(224,102266259734690),(226,886458763679823073326479589383),(228,1148557009375387855),(230,940927521831035310835316924436),(232,130870204740245898366582796),(233,77380624486820780614983845),(236,140204712902839),(238,12214837302),(239,15237582624166085582870),(240,14362001460),(241,139102583947292),(243,3984960646211910934569),(245,70621525095416336825116922681294708774),(247,886396201694690895436865437737),(248,544996581498593327),(249,9445876983410950799533),(250,1139543209493725236),(251,1603336997245001773),(252,860288146155643045),(253,1148557008569884834),(255,1032507282617034211193044508713),(257,14094852773211485429791),(259,571993587560353594931449725014),(260,1148550408882847919),(262,696350),(264,572004985190408223),(265,15301845092),(266,1153061708313092311),(268,846777284107077443972833001476),(269,33853833920188962826453008),(272,1080982118203539588),(275,4868350298464477930817219225223281),(279,11363464597822077575188),(280,69288058011655607540941719208565481478),(281,6287809439160762819127105703559172),(282,117110270623796),(283,12282388532),(284,12550823988),(285,12013690932),(288,103372308125991633848950806),(290,9408979025751919280290),(291,12101573074641595211781),(296,32039412209132636150792221),(297,12685107252),(298,23386713752910792701980821683330038554389777801238),(299,140204712583341),(300,9408879933364500881543),(301,103365100077108),(303,31133566489232894025056287),(304,16711024712),(306,633901773896662833773992517764),(309,9335079431974511370270),(310,14130597807717649530902),(311,16913170516),(312,127005875388551),(317,596752993362621062023832731781),(322,14497259667),(323,11437526291494960676886),(325,51510100117918069395687896143800533014),(326,9408979013656820613174),(327,1044961022799651021),(328,1032478867289171909012273487901),(329,250093509127236799788162031636),(330,16107765841),(331,959380530956247174),(332,117111478468741),(333,131951194325124),(340,307042983687456032971234312220),(341,12684992564),(342,9335133495515099644110),(343,10000244788),(344,118761551708212),(345,1139537163924217958),(347,92362802389045),(348,138551150108725),(352,210015244214303),(357,8782545832198088725157469804109853),(358,1139536064412590180),(359,140200551743650),(363,1148522920622260386),(364,1153061707843035311),(367,93694961019345754533568543),(374,80273342496835),(375,262470492295739760873408970758),(376,28135088598328521798953154800358904207786746552338),(377,127008962273404),(378,1148557009375518910),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(384,80273342496881),(385,107602810147447198309589033),(387,596758434119235748101247860910),(388,255046176163273525740431646761),(389,65289927318511755197464628),(390,116556286443604),(391,140200551743609),(392,93089354384378223936118804),(393,11953940565911115702276),(394,66525352886289),(395,138552693669942),(396,2064596),(399,2535563662182935433296210846433284),(400,7464808181607925262507409217552425),(401,210015244754991),(403,127558852305022),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(408,47834058006550),(414,1477220814515675153),(415,2150158273188931589491075288940550),(416,12027736546106405347334),(418,1085494518957596873),(424,139103590449315),(426,8855292939925166538884),(427,4686036011199792324628),(428,9408875425917187055816),(429,1035945575865442438),(431,1720513058646966399),(432,1000370404307623117354906796076),(435,14228570166),(436,81922609545268),(437,1024030),(438,67),(440,125908377215139),(442,15237582618667453587518),(445,1144053407936053374),(446,15053020595190753755202),(448,923326993851793540),(450,118209782268051),(451,932334193106534532),(453,61146779970955291758093282631647019012),(454,986377388634980484),(455,140204712779959),(457,2150183033198864486649485104529412),(458,2883661),(461,8322211925),(463,139102583947280),(465,139100167503924),(466,124832438024644398577795112),(468,139102583947349),(469,16980590828),(470,13134969058334853603364),(471,116011228913830),(472,15237582624165011775561),(473,77380144821912175702892706),(478,92367097372727),(479,4464503913093844607007),(481,93090424327065744735379485),(482,81922005565492),(489,1477242805352472584),(493,500950148459655933253254766944173930389521),(495,9445881521099398504638),(497,4706053878897699344683563483979877),(499,77380661366775034978402356),(501,419245489656327940694835022077740082954246),(502,93997782959210404992327709),(507,124807187431476),(511,76472454251962476251480116),(513,15570641059),(516,12544240880419607224340),(517,100615448461398),(529,1540340479806816278),(531,117661972267093),(532,9445881515601102069975),(533,1148536116775346377),(539,14362312789),(541,1491011),(544,1148550411634589886),(548,140204713058509),(549,16979877940),(550,1148550411634647206),(553,7647102322954005683239447299547177),(558,1080995317645164711),(566,307041169597786374370585231388),(570,626470505481358977810775334964),(572,7969961827575354916999),(574,1603406268692201508),(576,127008023060627),(578,7821991492239919349815),(580,1148557009375445154),(582,17047478477),(583,959382179283927126),(584,824254400864469142),(588,1085494519158923462),(589,4706088545755149238312969694134405),(592,1148557009375518882),(594,9335137994714801209506),(595,13208364209366475923529),(597,9335137989218249908424),(599,3099179117818564100100),(600,6653432572926306143529197363601478),(601,139104395575458),(602,11437553313092724973609),(603,1657421977235603529),(606,4685981958110336966687),(609,104465886789684),(612,1085494517279514710),(615,11437841579752894668822),(616,1130522268021588116),(618,111234309995293603084910637),(622,69827377963118),(624,508963388580765718),(631,202326246514761),(633,5030631864864080937448332884230327),(637,1657386792527716400),(638,4464503917491891118111),(639,9150539903954282643543),(640,8560262142083443769477),(641,1148557009375174818),(647,14020088513050473570349),(648,539068416266718458408634578121970246172713),(650,8892402627247341117606),(651,14362280022),(652,136347495833681),(656,1080981566433968201),(661,633901773896662860164956283042),(664,1135037413527748780),(668,558512881428783188),(673,76775645059170552631640265),(674,1144046262788145343),(675,1139514621855711367),(676,193528408490057),(678,37783396483985286678093865),(679,193528274255945),(680,207272303837257),(683,103370979897314603449352274),(685,139096341798985),(686,9408924972111030050978),(687,72544072545535535267520708),(688,1080995317645164718),(689,16980517037),(690,954863736451006548),(692,77078245336349749439611014),(694,54504919637412299927791182603600052273),(696,13577366650333441073200),(699,1135007165749575733),(700,14648255073431599628292),(701,14648255073431599702020),(702,1148555360108077278),(703,421967749017621098016838501415330152333316),(704,131955623403604),(705,1139527262011031624),(707,8560329705973458854023),(712,69520835587228885514117270),(714,1040449725718405255),(717,23623245897),(724,118211795779636),(731,16711606324),(732,139100503048244),(733,103366375145524),(735,17114832948),(736,2576175541247500647363036500647989),(737,1148557009374953524),(739,13208364209364596613161),(740,1711436585125765173),(743,117655865049161),(744,9297839136966555172918),(749,77077359874610465344946338),(750,65289927088805083517845558),(751,1144045712428294318),(756,887312490618208308),(764,8620969961438410917737639629439023),(767,1153060609606910013),(768,140754468945972),(770,959382182840803380),(772,4685981958109128892433),(776,17181909117),(777,140204713124056),(780,140200014823574),(783,1884323),(787,14430150708),(788,1751936540138848260),(789,1040457422434017446),(790,911160443089407703726965514281),(791,1787965337157812228),(792,140750106255527),(793,544994385696587814),(794,139096341798942),(795,1842008532686258180),(796,1153061708312797350),(797,2068969201561778894193766430818310),(798,116558232870965),(800,188022327238678),(801,3547445),(802,633901471333153050184327233708),(803,11437526295343385714710),(804,140754468110388),(805,77077913371533560258347208),(806,25637666923),(807,136903493566660),(809,139102583947294),(811,1139536062601035828),(812,2150098843603716459575852614696964),(814,3547423),(815,140754468692156),(816,113945058843240747816501270),(817,117110606282804),(818,10884056434532395089986),(819,3252519),(820,89462761406485872389701668),(821,252559716987521837668862312452),(822,1040453574143320214),(823,76472380356886046662705236),(824,77380144857966263838302384),(825,1116992771199787031),(826,3547433),(827,954809305390194697),(829,1783483730447679532),(830,500950149027229118445583048286155013980233),(831,14295523380),(833,65289853518010367691767940),(834,14942340130748496445506),(836,13134568224769045602309),(837,65289853315348384594313268),(839,1139543208755478580),(840,4686017992406457630776),(841,1657386792662171721),(842,8783169755489636329807197258555433),(843,11363739315200122454036),(845,38387564200829984826630185),(846,17614339905927684190041041413173665798),(849,9334710100518767632471),(850,17114259603),(851,49187399125022055856724755891525566469),(852,139100905914530),(853,27039163081117694591207198538888223282490434011142),(855,139102583545977),(856,255046176605932330365764313108),(857,972894631594893445),(858,3252549),(860,3252551),(861,1134975280717570057),(862,9408663734191759048854),(863,9445872479810987868322),(865,80273342496875),(866,255046176679795871702692831273),(867,13134568225872584286281),(869,3449161),(871,2941049),(874,15237402448841687744534),(875,14610298737421724516418),(876,139646433157205),(877,1026900988382969956),(878,900800198816596040),(879,954843394345042004),(880,136903493492905),(881,1134987379439861884),(882,117661971955741),(883,3416405),(884,21103786620225480697445307646606786604),(885,1002763471676183598563062243394),(886,9408979020804318355618),(887,14363033686),(888,9335088446873300566118),(889,14362320982),(891,3514711),(893,1071983719068778662),(899,17047388286),(902,963850593599782998),(903,819735405523927094),(904,1035908187637710950),(906,3416421),(907,37783101282014371540017193),(911,103915527094324),(913,36573806351875683616464937),(914,3481959),(917,1022439175701061830),(918,9371918885175290282134),(920,16980090932),(921,8376949636931804848533996983992324),(923,1148550412103983266),(928,3481969),(929,80273342496784),(933,77380587593325485431103688),(934,881506399244252696448139075604),(938,61151141008452736484956076237912571952),(939,14429905059),(943,126034243243405744561102889),(947,3416445),(948,14094924830807268581446),(949,92367097372725),(951,93695551301644764466978838),(952,1860056470931357718),(960,9408884439714182652111),(961,16712081637),(962,4686036006804967432233),(963,1148550411634647175),(964,1040450275608510599),(966,93091900048575593386975273),(967,1116993323036344440),(971,712789),(973,12987660881903256174768),(977,80273342496893),(980,17046683773),(985,10920724715757725982725),(992,972894627567829125),(997,4685981958111746310182),(1003,139649050722388),(1015,14021128846212858257453),(1016,13134969046239419998249),(1017,132503634845858),(1021,8620910540316525219484444471476271),(1022,9445872513900076630220),(1023,9408924972109419585698),(1025,4464566959640202780692),(1027,1139528367697477686),(1030,11953940565911451246596),(1031,1837526927788326978),(1033,13134545706772720951337),(1034,1139542655241158743),(1035,93696437038111870624899103),(1037,16107044949),(1039,633901769136772302177871241257),(1040,1080964527896445060),(1041,1148557008704086178),(1042,8855405546411948171432),(1048,544968543952085012),(1053,255046175978743030759926603796),(1055,140204713033918),(1062,1148550411634221218),(1094,574469467639091002962252726404),(1100,1116972980930379896),(1104,5192923331761425261497769799622866),(1145,968384432145875092),(1147,13577312588992682000429),(1160,1720444885032951839),(1164,3383639),(1165,132504641413286),(1167,3383607),(1168,421971238626495623837783361260723659489286),(1173,138003206545556),(1174,77380144857966262630260912),(1175,93694961032856553415680031),(1176,140754603188460),(1177,31133566412668951580811305),(1178,3383679),(1181,17114833132),(1183,136903760969800),(1184,119305065365576),(1187,17114833084),(1189,972894631594270772),(1191,2064400),(1194,572024230469492816),(1196,141295700902008),(1200,17181909205),(1206,3514721),(1207,1040449725517078678),(1209,1153054008510218409),(1212,8486470664937690030214),(1213,81919253839900),(1216,900801844728102964),(1218,136903694819497),(1219,1116974629257904180),(1220,1153060609002873020),(1224,1080945831702069300),(1225,262470492037476332793191841836),(1227,7933005284632488460420),(1229,4464391319804625461286),(1230,20737630264),(1231,544965795038658580),(1233,1148557009375502524),(1236,104465886789779),(1237,124830114095222515898703894),(1241,8560262140434176327816),(1243,12618716929997757128759),(1245,93997782959226897801060393),(1247,4685968438515496050719),(1249,140754468438125),(1251,3383655),(1253,210015244476478),(1254,116010759012502),(1257,141299526549654),(1259,1819512527466643500),(1260,4685981961958627721264),(1264,1860056472676524070),(1265,14094852773211485487126),(1266,572004986801078294),(1268,1085478022457639048),(1270,5387052824449413259317),(1272,118756382793749),(1274,2271904730338006202848682145497134),(1275,76775645027646455489609894),(1276,93091014622876103306788905),(1279,1153061709319880926),(1282,37480832969660160073408558),(1284,9445872513896787853474),(1285,631425591254555267487008948396),(1286,23623958558),(1287,11363464596172743024676),(1288,11990861078954968186946),(1294,11437260579666835972134),(1297,89464237146016167670128678),(1299,981897982156275784),(1301,1148555905367113890),(1302,3514697),(1303,23623245841),(1307,3547447),(1308,108202661339699891323461673),(1309,1477242805084012552),(1310,1477242805084012612),(1313,62129789829200),(1319,16712081577),(1324,12214509622),(1325,14362001493),(1328,1080933737073991735),(1329,89464237146016167200342024),(1330,47834125090838),(1331,117112082825237),(1335,3375184),(1337,16912449621),(1338,69826370994238),(1341,1860078462237859913),(1342,14228103252),(1343,1736829),(1344,954810955395948567),(1346,7821811346605288767543),(1348,38388006711014722944417823),(1349,972895731307806868),(1350,117661972275286),(1351,5192923329041194570895913798467746),(1354,9445818464106941358256),(1359,1720444884832100455),(1361,1130525566690705558),(1365,314470321470415540720478142508),(1369,13209409044479287566374),(1372,14698586308),(1378,69823657410009289765077124),(1379,36573216029043176451129366),(1386,1040435979809603759),(1389,767586900635487151066496557109),(1390,544992185599729686),(1394,140200014921894),(1395,69827377963070),(1399,8855473099851636269140),(1402,77380661366797577248817318),(1403,13422469192),(1404,16712081609),(1405,9445881521095975510191),(1410,1153061709118161007),(1413,10920724719606218006533),(1414,1612349146651205670),(1420,13208332683068834390054),(1424,1135039055814598697),(1434,1116992766971650089),(1437,1135007169977704471),(1438,1135026966690889852),(1440,1477242805083996168),(1441,140754200223957),(1444,15053052129185043718210),(1445,1130522268155822230),(1447,1040432130780577942),(1448,202317723689008),(1449,1720444885033427047),(1451,17114800360),(1455,13208332681418425950249),(1456,1720444884026318879),(1458,140754603188412),(1460,13422796872),(1461,93694961005834405560000519),(1463,140204712902846),(1464,8783169831047500055721520677691433),(1467,77380661380308926490812592),(1468,208924121587772),(1469,193531093778558),(1470,118211795820692),(1471,1035947774888738918),(1472,140204713017532),(1473,307042983687519092713074475052),(1476,1148557009375576286),(1477,195720251220004),(1478,1148557009375445182),(1480,16913317990),(1482,1612345298225864751),(1489,14611406631725815054365),(1492,1157525168114761782),(1493,195719848370212),(1497,141295700902000),(1500,8781695141208057897161),(1501,9408924972110828986569),(1504,15089819494550180372486),(1505,108312969494662),(1509,141299526451350),(1512,1135039060915486841),(1514,16644022392),(1515,16913465464),(1519,1153024870982221999),(1520,7969961829224622252167),(1523,119311306784854),(1526,9150670547930928717944),(1531,2941239),(1533,1085497268072390820),(1540,574473094970082794893887996036),(1541,70126220951332925597876358),(1542,72544109439018734414512264),(1543,574473094970082798742581878982),(1545,77380661434356521609445582),(1546,2064469),(1547,210015244755054),(1549,1153061709319905485),(1550,1144046262788169902),(1551,23622967369),(1556,77380661434356521609183406),(1557,1148538315999994054),(1560,17181909207),(1564,1071983720276877513),(1565,23622918161),(1567,1153060609606951141),(1571,17114800344),(1572,463918595744276488),(1575,8121098313),(1576,16980582616),(1578,262463237744553761983627837444),(1580,8121098257),(1583,972895730301067430),(1585,1540278906819698695),(1588,569517707998579934010404946054),(1589,1720444884228038718),(1590,1540278907021221919),(1591,3375225),(1598,55313042283380487756636233),(1607,792726454156722215),(1608,62129789599792),(1610,23622967313),(1613,972895731307823254),(1615,139104932995301),(1618,1657386792661884976),(1622,1697926886695247951),(1630,262470492037476332790507159556),(1632,1855527031841275912),(1634,1603340847884836900),(1636,206716306628649),(1637,118761551708293),(1639,93091014604860055328464916),(1641,972895729294057607),(1644,2576145827664243249198766473297964),(1645,9445881516150320775343),(1649,118761551200403),(1653,9445881521099398504670),(1656,16712081621),(1657,206716306645045),(1660,14905446626656480772125),(1661,27918278712),(1668,118211661512887),(1673,93091014604860055328366597),(1674,1153060609606910125),(1679,972895731106570390),(1680,14295834757),(1681,1022421581635739802),(1684,9371927892924904915094),(1685,16980582615),(1686,16980582613),(1687,9408879927867479834831),(1689,999917878962176135),(1694,972895731106242695),(1698,1044931881915957383),(1699,118211795378312),(1702,13134644792563807584292),(1705,4464607518428148318264),(1706,11363464596172743024660),(1707,93091900341310668878880788),(1713,1153061706366836926),(1722,118209782366374),(1725,4464364293807875063816),(1727,11437445230550093045801),(1729,127005875388591),(1731,118210252169382),(1733,6937173413731375992851509940633687),(1734,188022327271443),(1736,139104060145843),(1737,140204713033911),(1740,3657476037802967013552518815928230494878187526),(1741,80273342496853),(1742,136903493566612),(1747,13909417022818296979494),(1748,8191327264456335212694),(1749,1603336999258267693),(1751,1860043276791914534),(1754,1711437685778645052),(1755,572019281995948105),(1760,105015642783906),(1761,1720444884832018511),(1769,11363446580124630523949),(1770,1612356293946564646),(1773,1657386792527716423),(1774,1720444885033148487),(1788,210015244214327),(1793,626473529124141192270933729400),(1794,124807321936022),(1798,16643981397),(1799,1116958684124471319),(1800,16643711061),(1802,508963388580814870),(1803,15435874389),(1805,905316439673184308),(1807,16107151472),(1810,103374594950220451957587975),(1811,15237834846087794270311),(1814,37480611392548597034950684),(1815,37480611401557445557133340),(1817,124809201172684),(1823,140204712976546),(1826,12282257558),(1829,1031444175731146949),(1833,66528037380152),(1835,14967029965),(1836,188022595969046),(1840,945889561695021247654955507774),(1846,262463237855265752723526688774),(1847,93091014622876103441031209),(1848,74961924117189355776180264),(1851,77380661434356521475162295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de05b823b0745 0x22e211dc2811ca5 0x130c04c82bb0c12 0x1e4c11d8869046e) (w 0x14c45188c5117e 0x784037816901c2 0x8ee62788be8133 0x17a42d483059146)) (q (w 0x1cc40f0809906d2 0x2660378147009e 0x30421c80530615 0x1cc40fa809880a7) (w 0x22e204cc147009e 0x18c410281610a2a 0x195c2d782db1b4e 0x188c34784a505d6))) (q (q (w 0x21a41638281010a 0x112c0b480a50fb6 0x2643988053118a 0x2660a3804f03c2) (w 0x1dfa052c73103e9 0x1d6c4b68463145e 0x29403485ad03eb 0x13c04c806f06ba)) (q (w 0x51c02785bf028e 0x26653f804e80df 0x29603780bb0b7e 0x51e03780bb14fd) (w 0x34a2185caf71145 0x3dc075859f0baa 0x13c31186490c02 0x3de05281e1028e)))) (q (q (q (w 0x8ec2318c4f0f85 0x23ca0a3c0bb0616 0x10c20a2c1450442 0xa6c4cb8171091a) (w 0x10f40a280bd01d6 0xc6439880b7028e 0x29407b809f0176 0x4ea037c1e100de)) (q (w 0x383446040a5887e 0x2f65fb8b5e816f 0x1bc0f08053016d 0x2de5ea804e80a7) (w 0x14e03780530e62 0x1be06e80e11131 0x14c3138d2b0631 0x16fc027405383c2))) (q (q (w 0x4ee0bf84be81ef 0xbaa0a2c5a10229 0x51e16781c115f6 0x51c0a6813f09d9) (w 0x2d5c623861b088e 0x5c611c81230062 0x16fc0bfc469009d 0x159c0b887c503c3)) (q (w 0x88608a825b028a 0x48c47e85c3016d 0xc6205bc22104b6 0x311c0b884450b86) (w 0x48c0a28115016e 0xa0413340b784b6 0x11a43d787a501a6 0x8ac2d6875d146e))))) (q (q (q (q (w 0x5a43f982eb0576 0x8e430e8147027e 0x8dc2e1804f028a 0x96c09180b7022a) (w 0xeb4209417180a6 0x8862d687530e2a 0x5341098e1f0632 0x28ba115c5e10256)) (q (w 0x1d6c01a879112da 0x8842d68213189e 0x169c095822194fe 0x387c12d80b7022a) (w 0x5140a38617009e 0x45411c825b0246 0x8ac027414782e2 0x169c12d81470b7e))) (q (q (w 0x2de0b880b7022a 0x34c45183d713c9 0x205443482c7010a 0x51e0298635000a) (w 0x14c1868db70b05 0xcbc09d81c082e3 0x29940a681510a66 0xf5c01788e7025e)) (q (w 0x48c1fb835d1b6e 0x2504207402f81a6 0x34b43f28875005e 0x8e42d381710176) (w 0x2dc3eb81470746 0x14c1cd85b904b6 0x34b445f402f809e 0x1f5c0a3802f11fa)))) (q (q (q (w 0x14c027839b0b72 0x3672017c0b704b6 0x1f14097c6630b4e 0x1f5a09dc46914fe) (w 0x4ec01741478db2 0x4542d382208277 0x4ac017813b1c3e 0xa04108402f84b6)) (q (w 0x1d6c01c87b4822b 0x17842d68469129e 0x188c2f7403997aa 0xbc0a28039009e) (w 0x201c0b0825e8073 0x105c0aa86f104d6 0xc640b485ab0062 0x1894130812f0b7a))) (q (q (w 0xe452787830b6e 0xe6017856700a6 0x244416380d304d9 0x56423087db10d2) (w 0xe4029891b0176 0xc5ea412f805e 0x21a209dcaf900a6 0x45646087db022a)) (q (w 0x198c22185a71295 0x4bc0b4813b022a 0x14c017803915f2 0x2dc029825b028e) (w 0x11d440341158b76 0x246c1328605024a 0x169c11c82db0c62 0x1a3c2dc83a305d6)))))) (q (q (q (q (q (w 0x454027839b0c46 0x14c20b803915f2 0x2dc12d8123028a 0x1cc404c402f805e) (w 0x101405bc02f0073 0xf9401a8a7e822b 0x191454a858b1ac6 0xaac38f82cf0aa6)) (q (w 0x4be0178731009e 0x4ee03383271021 0x94c09d87f3025d 0x29fa097c5f5005e) (w 0xf94227836f0562 0x4ee72b8d6308e6 0x1624298849307cd 0x154c66d8e570276))) (q (q (w 0x14c20b871f059e 0xbc398804f0556 0x19fc402412f825e 0x94c3f9812e8277) (w 0x45608a813b005e 0x13c70f8c59129d 0x2f5401781150e62 0x1cc4027803912c2)) (q (w 0xef41084039805e 0x29fc3d287af0176 0x14c398804f08d2 0xe4398804f0f52) (w 0x1cc40278bd5005e 0x1cc40278611005e 0xe601782e7005e 0x25e53f8445012d)))) (q (q (q (w 0xf5c19a810f0dad 0x1f0c3da80a102fa 0x119422c811b0f7a 0x1d9c5168b7908d2) (w 0x16b43a987510eb6 0x4ac202829d06da 0x1cc40278053046a 0x19fc38f8d830176)) (q (w 0xe411b802f016e 0x16c078868a8143 0x1ef405187d70232 0x3e42d684690ea2) (w 0x13c02980a10ace 0x8d4202825d0e62 0x2dc33f871f1b06 0xe601c8237005e))) (q (q (w 0xe423480970f89 0x1cc402780b70176 0x314404c402f805e 0xe601780c1088e) (w 0x231202dce110789 0x26648280978006 0xbc01c805b00a5 0x314027405b81ee)) (q (w 0x261c43480850502 0x6ac2b3802f0182 0x26429a8797130e 0xbc060803900b6) (w 0x14a01cc16900a6 0x11d40bf405b8f2e 0x261c4bd8869010b 0x98403480f900b6))))) (q (q (q (q (w 0xd7401780c10072 0x2661ff83188073 0x26401c8e1b00a5 0xbc06084170072) (w 0x7844bd403980a6 0xdd437f4099805e 0xbac3c982bb1876 0x13c39886230d1e)) (q (w 0x23146db899108d2 0x26044bd80670132 0x14c01780c10072 0xe6c157802e8073) (w 0x5a201cc0530072 0x8dc138407180e2 0xe42c0830c8133 0x159c01780c100b6))) (q (q (w 0x26042ad817e8143 0xe4029830d12f6 0x21402d802f0182 0x26443480a11322) (w 0x25ec1b4830d1172 0xe401780c100b6 0x31b423587a4805f 0x145c6958c148073)) (q (w 0x14e23085ab0736 0x38c4bc8d3d1795 0x294045405b87f2 0x16c43b81b502d2) (w 0x189447f861f005e 0x6ec47489071686 0x14c46183f90fce 0x216018843f1a56)))) (q (q (q (w 0x5a441281b510ed 0x23fc3f380850dc2 0x6ec5a189070c4a 0xbc69588c311d2) (w 0x1f9a042c0530062 0x1b840178169036a 0x189447f8db71162 0xc447485ab0a2e)) (q (w 0x47c2228c47120e 0x10c13c408b810a 0x18242b982bb0e76 0x1e8459083dd0087) (w 0x174204cc8ff0a6a 0x5a404c80db1a42 0x22c40458877130a 0x23a431288ff1b6e))) (q (q (w 0x111462389070062 0x16ac0428517023e 0x17aa045c11f12c2 0x34b404540999142) (w 0x36dc49f8c508143 0x16ac18680850a2e 0x2de02980a10116 0x145c18683351509)) (q (w 0x184c4a083d7010a 0x21a42d580b7118a 0x14c050808b022e 0xe6416582a8816f) (w 0x24cc3948289039e 0x28e418486c503ce 0x2ee19a8169056e 0x1f6c069825504bd))))))) (q (q (q (q (q (q (w 0x11fc05d84e30452 0x22fc19a8c9f116e 0x45c43480b704c2 0x188405088bb061a) (w 0xbc04285170116 0x29f4042c0530b56 0xf8c042405380a6 0x14c03e84e7088a)) (q (w 0x14c01a80850426 0x22c6db8b688117 0x29410940a1810a 0x141c2d580a10a2e) (w 0x1a4c3da40a1810a 0x1d9439d85e7054e 0x2d4a052c02f010a 0x22c05080a5126a))) (q (q (w 0x22e29a80850b8a 0xdaa02dc82500b5 0x5a40b082b71512 0x28601780850116) (w 0x30c4222803100b5 0x21423487af00a6 0x16e050808b0ace 0x1ed402980350f75)) (q (w 0x145c6db878508d2 0x16ac045816900b6 0x11a4042405b810a 0x16e02d80310f7a) (w 0x14a045c4690f79 0x21402d8e1f19e2 0x14c2228c470f52 0x158c4834053810a)))) (q (q (q (w 0x313c2348dc11202 0x2f8469e88b304f2 0x14c48288790f92 0x21da02dc0e10c3e) (w 0x313c23488730892 0x265c43a87af10ce 0x326c68f80170c32 0x38402981971a7a)) (q (w 0x21ca042c61f0bba 0x313c43b8ba90e96 0x2863d7886708d2 0x2f42052c51f0b11) (w 0x28242ef80a515ce 0xaec6e082d105c2 0x187c0508bcb04f2 0xb4450489028143))) (q (q (w 0x21d45e5827908d2 0x103419480a10f8a 0x265c23b83e508a2 0x34f464d8d1f091a) (w 0x21402d80531a66 0x351c30f85dd01c2 0x1c3c3ab85dc80b7 0x2143c4805a810b)) (q (w 0xd5c3d4405b9a8e 0x5a411481a08143 0x267c47f812b0266 0x29645888df189e) (w 0x1ed405bcc3b0efd 0x20c43ad82a712da 0xbc13f80a50b5e 0x2ee0298bd4814b))))) (q (q (q (q (w 0x82c0d084951a89 0x1a6c29a816913b2 0x241416384ab11fa 0xbc1c1846f0652) (w 0x1e7c45783d90fca 0xe8449840c180a6 0x30423b80170c2e 0x17c05d8903081a)) (q (w 0x1e24473805b0776 0x188c295405f80a6 0x38402f8c9a8177 0x3060d2816880bf) (w 0x17e070805f0859 0x3163cc83151151 0x2d844e584671555 0x6c46fc836d058e))) (q (q (w 0xbc11687fb1bf2 0x19340e58a0d16f6 0x271c49a896d0d2e 0x1d6c3ac8a370c86) (w 0x20c42d7875d0ea2 0x284062802f04fe 0x286017827f0f12 0x392c1d0893b0149)) (q (w 0x2840cb8471002e 0x38407d80a700b6 0x34f4699840d00be 0x2864f4816880bf) (w 0x38402f89971935 0x288a02fcd47002a 0x187c34140a5940a 0x105c6a3805f040e)))) (q (q (q (w 0x120410340c5887a 0x366206dc43d082e 0xa1c1e5880d0832 0x18a418f862d0d6e) (w 0x28b409881330afe 0x2dac3ac87410eb6 0x8b4664875d146e 0xa841f883f304fe)) (q (w 0xf4c375836281f3 0x2d44eb806b0056 0xa8407c8697031e 0xdb41f983f1010e) (w 0x28dc5b5875b145a 0x33243ae86430f1a 0x162a043c27f045a 0x152c325884d076a))) (q (q (w 0x246260861d0122 0x11c43c0859d0af9 0x3e606986d4816b 0x43e5dd83490e55) (w 0x17ba08ac81f02d1 0x148c68a41179c06 0x46e0b68d7a8233 0x11da097c029095d)) (q (w 0x14403413b8cbe 0x132c605414590d6 0x53608a86dc828f 0x1b6c351870d087a) (w 0x49c5a585fe82a3 0xa1c28280b1018e 0x5844dd81e70d62 0x454513814716fe)))))) (q (q (q (q (q (w 0xa6c0a885dd04ba 0xbe4351870d05fa 0x4cc1c0838d070e 0x2c63b581690db6) (w 0x8b4053899d199d 0x1b7c21c85dd0822 0x1a8c386876b0162 0x5a436d82f705f6)) (q (w 0xa6c264861e8163 0xc430f411585ee 0xc04130412785ee 0xcaa0a3c32b06ba) (w 0x51c27f4115822a 0x13342014115822a 0xcf43a141478c3e 0x1d6c516814702d2))) (q (q (w 0x226436e827f0b66 0x10e404280530992 0xa6c386861f0cfe 0x21608a82f705fe) (w 0x16cc3a989ed0ebd 0xa6c0a381690506 0x1b8c33f82ff0db6 0x2140298899000a)) (q (w 0x5a2042c2f7022a 0xbcc30f4115828e 0x118417b808502a3 0x25402241558dbe) (w 0x26c121837d0166 0x14146da846508b2 0x3a45fd85c5023a 0x1d9c033861f0cfe)))) (q (q (q (w 0x28b43a889350ea6 0xa6c24385ad0eb6 0xbfc17686c30602 0x5541b886dd1786) (w 0xbdc04281271132 0x11641918992812b 0x47428285c908ca 0x2fec3b585c5039a)) (q (w 0x187c0a3867f01d2 0x24d4516809500ce 0x1d443ad86430ece 0xa6c2d6875d0ea6) (w 0x2f0c17f82ed0d86 0x5541b886dd090e 0x49c44c808505ee 0x19e04282f702a2))) (q (q (w 0x267a042c1470535 0x10e43878a8b014e 0x4cc44c86af0eae 0xd4436d867f00a6) (w 0x256402816900ce 0x25204dc4390819 0x532042c6e3010a 0x187c0a388990992)) (q (w 0xd4436d802f00a6 0xe6c14d862300ce 0x266a042c6e3010a 0x25cc15d80f5191e) (w 0x4ac321824b053a 0x8a4679899f0eba 0xa6c31180850162 0x14c44c827f0dc6))))) (q (q (q (q (w 0x256053802f045a 0x146c24f812b133d 0x177454580a7012a 0x2264002870d0872) (w 0xbf414d802f00a6 0x256371808500ce 0x1b7a058c4e502d1 0x14e204ac0951b36)) (q (w 0x6404240b38736 0x3a615986f0810b 0x4d208ec1290949 0x10f423c412786fe) (w 0x4d613e8e6e8253 0x1aca046c4710119 0xb5410441478886 0x14616a8050829b))) (q (q (w 0x12420a8c5d30489 0x10f42af41559c8a 0x5c60188e7082db 0x27d2018c03109e5) (w 0x9f4149417f89ee 0x6ee13e8694834b 0x15fa0e5c0e7044d 0x14342b641cd8262)) (q (w 0x7862848320839f 0x7fa004c36d0011 0x88c0b4415382a6 0x8261128168840f) (w 0x5a20a0c14102d1 0x8740b4413f827e 0x8861148168843b 0x5a2111c4d902d1)))) (q (q (q (w 0x137c0b44225898e 0x8a62668168844f 0x5a2115c4d302d1 0x87c0b441998332) (w 0x1f603e8168843f 0x5a203bc07702d1 0x5bc0b4407580ea 0x5ce0b9816882df)) (q (w 0x5a20bcc17902d1 0x50c0b4417782ee 0x5260a481688287 0x5a203dc07b02d1) (w 0x6740b4419b8336 0x5d60ba8168833b 0x5a20d0c1a102d1 0x6240c14169834e))) (q (q (w 0x6160c481848307 0xf6a0c4c18909d5 0x23c24e41a78ace 0x8d6533899e811f) (w 0xba11bc22102d1 0x1f41bb42398506 0x2c41bb423b887a 0x110c1f2424380fa)) (q (w 0x91609183870702 0x1b7438686cf1631 0xc1c12282430bba 0x6cc0ed818704ba) (w 0xbe436d80670536 0x6740ac8123070e 0xba0c3c4a30332 0xba0c3c18702ae)))))))) (q (q (q (q (q (q (q (w 0xbec0958067046a 0x27b450741998246 0x254679875d0c86 0x110c1bb423584fe) (w 0x5dc11a870e848b 0x50c09f81870e22 0x28ac02e413f8256 0x12b43eb85330c3a)) (q (w 0x1d443b389c71b6a 0xa9c2d681230ea6 0x23c19a8505003a 0x25e40c3870d01da) (w 0x1c3c0bb816f0e22 0xa6c04a813f0332 0x10141c3838d05fa 0x67412286dd02b2))) (q (q (w 0x19c09182f90336 0x743278898803b 0x7609182fb00ce 0x18e202ec2d30765) (w 0x1e8c04a40678c3a 0x2560fe8182811f 0x102076c17704f1 0x10612482310b32)) (q (w 0x3702091c15901f1 0x4fe06082730282 0x7020a1c175011d 0x1da20c1c209043e) (w 0x126a0c3c77b0e4e 0xde20ccc00b0886 0x2b920cdc07d0162 0x1694730419d82ee)))) (q (q (q (w 0x31c13c82770576 0x24d448c81771356 0x219c10fcc6f0413 0x8c6141827f189e) (w 0x15ec000806b0d4d 0x8c472940018cce 0xdb4232868480d7 0xc8c4eb8c170a76)) (q (w 0x143c3a889350582 0x17142d887530ece 0xc45180051162 0xd0420d42359156) (w 0x1ae411a83f118c6 0x305c191867b0a76 0x246449a850f0582 0x16c43a987510ece))) (q (q (w 0x1445885c51156 0x1ac3ec80031146 0x313c454406b8462 0x14451406b80d6) (w 0x14d426e8db71162 0x361a035c06b0006 0x120c4fb84b9040a 0x5040d0420582ee)) (q (w 0x8d628381528463 0x17a122c2c70d21 0x347c2c8425380e2 0x23a12ac3f91936) (w 0x1404047425b8172 0x120c2a183b9013a 0x2761a48c39098a 0xce1db803302d9))))) (q (q (q (q (w 0x8d6141823519f5 0x5642d08b051619 0x97e16986190242 0x1f0212ac0e304a9) (w 0x5d430c426180ee 0x31a464d40df81be 0x2c669805e84cb 0xfe4699405f87f2)) (q (w 0x11dc1e0867084d7 0x9ae28d80d704d6 0x94e00583f904a5 0x4fa05ec0bd1afd) (w 0x8740ab81c1047a 0x5dc0b480c1040e 0x5dc4e6413f8456 0x60a136c0e3032a))) (q (q (w 0x60e6ba8169047a 0x99204ec4810139 0x7f40c2426587f2 0x8fc072838504ea) (w 0x9dc0fc816881cb 0x5bc0e041f984f2 0x1af416b823d04f2 0x8f60ba823683fb)) (q (w 0x9ce0bb822902d1 0x83c2b881ed1445 0x81c03b82308527 0x169c11f85db011e) (w 0x67406f81770b4a 0xb401586968463 0x355415081cc8057 0x1d743218a37133e)))) (q (q (q (w 0xa84117402d99e6 0x12e41158568845f 0x15642d085a5033e 0x37c0bb81b3037a) (w 0x67e1698231033a 0x1d40d9c1f90181 0x4dc24541bd82ea 0x19410d42318a26)) (q (w 0x2a432c8a230326 0x63c151829f00b2 0x19d409a8133199e 0x19611686431a26) (w 0x212154c5031345 0x172042c00f002a 0x1c8c14642ab8a06 0x6ea146c28311ae))) (q (q (w 0x6ee3ae8751138e 0xabe28e892d093d 0x1d603a80b10479 0xb4c43b8b3b0201) (w 0xa0456341018576 0x2bd443b8b3b02b2 0x176423983bb04b2 0x40430584410b3a)) (q (w 0x34f2080c54b0346 0x26a11ec3f90872 0x38cc2928589073a 0x16741878ceb08e2) (w 0x85411e84bf15ea 0x152c08083f906a6 0x26e4618085109a 0x17443a88a7b0c31)))))) (q (q (q (q (q (w 0xbc27e8cc910ee 0x1032080c1a3066a 0x3841ac8d1f1c96 0x22c408083f90872) (w 0x2c00988df006a 0x4e04d88e91186 0x17c43b81bb0b65 0x23d401782830872)) (q (w 0x237a11ec8c30203 0xac64588259806a 0x152c3ff82151679 0x38c12f42b7810a) (w 0x1d440dd89c710ee 0x23a401782830b66 0xd421588df056e 0xade46188f51162))) (q (q (w 0x99451b80c70edd 0x25e421c875d10ee 0xd7401782831992 0x168409042cb91d2) (w 0x38c2a582d30c16 0x1f1c03288de859f 0x34bc0088065824e 0x33cc21c807f0eba)) (q (w 0xfe447a889b005e 0x19459e407f8502 0x33cc21c875d1a3e 0xfe447a889b005e) (w 0xb3c43b807f0502 0xadc165854b042a 0x19d405240659186 0x2f439482bd0586)))) (q (q (q (w 0x2cf4197839116be 0x58423f8197085e 0xfb43e3407f83ce 0x58403f80c7050e) (w 0x1fe3f3842b07f2 0x144305854b0309 0x361c07181210b42 0x1aec0c9405185a6)) (q (w 0x33415788b10256 0x183c2ce8471167a 0x21439b82150c16 0x2f615c814c814b) (w 0x1a066c0f103f9 0xad40f9400784fe 0x146c5478988824f 0x1f40a380c4829b))) (q (q (w 0x5320c2c3f9018b 0x24c206bc0d70982 0x40c0a8846f055a 0x7f421280988207) (w 0xfe42e981d904ae 0x6c047414d8206 0x23a008c011002e 0x3e00c800f002a)) (q (w 0x21dc3f382c71afd 0x23a00ac90711d2 0x6a200bc07100ee 0x50a00cc1d503b6) (w 0x5a00dc1f90282 0x13bc4554071847e 0x21a4001886a8287 0x2ac20380448327))))) (q (q (q (q (w 0xbbc0118b40808b 0xa2c06780c90c6e 0x203c0228831133e 0x10ec22b8c1f08c6) (w 0x28dc116827f04ba 0x1d6c4b68a2d0eba 0x23da022c3d719e6 0xb0c0d84197838e)) (q (w 0x8046c341d5857a 0x7666c982d30ac2 0x7e61b381f3871e 0x7e411fcc3b0f41) (w 0x7e62d6875b12da 0x7ce45881f310cd 0x1efc02241f983f2 0x83401784630f86))) (q (q (w 0x1f9a0fcc1f90616 0x59c33042ad808a 0x7e20b3c339019e 0xaac18c41f988c2) (w 0x45430e83670557 0xaa43dd42af83f2 0x1b1c23182b78f8e 0x115c22f8c1f1706)) (q (w 0x159c175830f0386 0xf0c3e342b98c3a 0xae2165c29d0a06 0x1d6c4b687530e2a) (w 0x1d7413f86430596 0xabc70b8af719e6 0x88408a836d005e 0x6c0d4411583f2)))) (q (q (q (w 0x118408a401b83fa 0x1f9c15487de822b 0x4541824085810a 0x8c010899e83f3) (w 0xaaa011c02b1682 0x19ba155c61d100a 0x20142fa85030ac6 0x2b40548cbc855f)) (q (w 0xabc4618d5708b2 0x1f6c0b38c1f08ce 0x190c43f88bb0f6e 0x16b43ad896d0eba) (w 0xaac434827f0442 0x45445188b903f2 0xc52d40a9805e 0xc0d141158152))) (q (q (w 0xfc433241678ace 0x155c27e83a5072a 0x21fc45d87db183e 0x25b448c88a3066a) (w 0x22d42d687510eb6 0xbc05481151172 0x4561e6847a8153 0x82c09581590341)) (q (w 0x2d4446c8cc5161a 0x5a20fcc4f509ee 0x30a4305821d0402 0x27c30b85d303f6) (w 0x2a403e82270632 0x1a5c064828a813f 0x7145e0862f1062 0x30c23f837d0dae))))))) (q (q (q (q (q (q (w 0x1e943dd8457022a 0x1b9c3ae8643146e 0x9fc3a889c70ea6 0x1d6c4b6845f045a) (w 0xc642f084630b5a 0x1d043a889c703f2 0x1c54054807d0eb2 0x1a41b385ad0ea6)) (q (w 0x2a404f843b06ba 0x11bc008409f9c2e 0x15846c983188187 0x361c0718d1f02de) (w 0xb4c054843d1a12 0x1184213409f813e 0x1e4a04fc02f013e 0x7e63ad896d145e))) (q (q (w 0x2a41ae80690b5a 0x27c4134409f813e 0x5a409581590d2e 0x9fc03e843d0352) (w 0x28dc11080b1045a 0xd9c679875d0c86 0xe6a095c09f0152 0x1d4448c81a30072)) (q (w 0x68c031831719e6 0xe604f85670256 0x1f435280e30035 0x3c11080b10037) (w 0x75c06682428403 0x1f435281a91786 0xd6c11080750162 0x2c45bb8201019b)))) (q (q (q (w 0x3c02e80a900ea 0xe404f82210c3a 0x5a409187da8073 0x22d4679875100fa) (w 0x88405480b10256 0xe4434827f013e 0x17400d80cc8073 0x2ddc007803900ea)) (q (w 0x187405480b10442 0x36a00dc02f013e 0x8ac03e823b063a 0xe631581790692) (w 0x30ac04689b30359 0xd24115807d087a 0xb4c0bb8d86811b 0x12da04fc01b06ce))) (q (q (w 0x208c41f82eb0a66 0x10243ef40a98c2e 0x33605583ef0192 0x10ec01183d70715) (w 0x28b43ae864304ba 0x33cc3ac87410eb6 0x266c0248647019a 0x128c05482bb03f6)) (q (w 0x1b9c3ae8a3704fe 0x33cc3ac87410ea6 0x1d040a182ac8153 0x27c0548cf30eb2) (w 0x27e40d800f0036 0xc2a054c00f1c7d 0x6c0468461013e 0x169412b85da811b))))) (q (q (q (q (w 0x5dc0ce82d9075e 0x10da04fc61705a6 0x42046c461011a 0x152c30e8215016a) (w 0x152c30e8a9502ce 0x6c04682210452 0x7e4679408d805e 0x6c007809f10d2)) (q (w 0x67a04fc08d117e 0x2d616981771b0e 0x19aa04fc09f0631 0x3e416180d51b1a) (w 0x6e2066c919125e 0x1bb413740d5801e 0x6c04f8229001e 0x3c05a408d811a))) (q (q (w 0x236046802e813f 0x31c1978aa30c19 0x35fc3b784530576 0x2dba05ac75d146e) (w 0x117430c41238576 0x7643d7412b9b26 0x48c0b3c47108c6 0x54440f828c8247)) (q (w 0x1784007861703e6 0x48e0b38123011a 0xd0c1dc843d181d 0x304c4ff818906fe) (w 0x23400785ab02a2 0x7643c541518c2e 0x48c0a88471145e 0xa0c2da875b12da)))) (q (q (q (w 0x115c19f4123811a 0x118c3d28045022a 0x14cc1c885c70096 0xaec238883f0022) (w 0x35fc3b780b50c66 0x1d7451b85e102c2 0x1d6c4b68751138e 0x10a414185b506da)) (q (w 0x385c03181630c2e 0x23403181630246 0x7d42da40459036 0x1140d7808d0506) (w 0x28bc3d040458152 0x16d43ad896d008a 0x116230808d0506 0x7c410782c303d5))) (q (q (w 0x1d7451b875902b6 0x12e11682830b6a 0x11601780451035 0x8cc15e82c30cf5) (w 0xa0c0fc85b480c7 0x11404688bf005e 0x8b40c78058808b 0xa042d7875d0c86)) (q (w 0x4c43d98696816b 0x1dbc0b080c90012 0x57c32186751afe 0x2651b822d0502) (w 0x41208ac2ff02d9 0x41614985071bb6 0x1c1a085e51bb5 0x19ec0e680870d72)))))) (q (q (q (q (q (w 0x1dbc27e8d8d083a 0x34c02582df08d2 0x1d643a087511232 0x190c3c68a3716d6) (w 0x8b414185b10eba 0x140c1d987ae810f 0x2ecc00782f508c6 0x305402285670bea)) (q (w 0x54623082bb0247 0x30a055c0ab0cb1 0x18545c681c91836 0x23d415488d88187) (w 0xada0adc045001e 0x1d74321800f0786 0x11404682810b62 0x21423181d482cf))) (q (q (w 0x216022815b02ce 0x288c1448b8b0155 0x21409a81331006 0x190c33a825d0876) (w 0x16c43a987150eba 0x2340a880d90502 0x11400782b68157 0x56c20381f682b7)) (q (w 0x4b44cf8007015e 0x16c43a987150156 0x2ae0a8808d0502 0x2ac057c0c3009d) (w 0x1142b3839b0346 0x48a055c4610576 0xbd453940c388c2 0x2346bf8e1702a3)))) (q (q (q (w 0x28dc02280af008a 0x11840adc5ad0eba 0x21da061c0ab0186 0xb4c52c416785a6) (w 0x2520c7c0c302db 0x23a204ac44d0f0e 0x35fc022800f0912 0x16b43ae8a37011a)) (q (w 0x152c4ff8a72833b 0x159c2fa8bb3033a 0x1e6a0cec02f008a 0x3c18787370a4a) (w 0x2ecc2d6875b12da 0x4402285670bea 0x674238846f0c0e 0x30c0558461033b))) (q (q (w 0x1142b381a3031e 0x5b409140ab8006 0x56a091c4610187 0x1142b381a3033a) (w 0x8b43c6415b8006 0x236402388e282db 0x212023c4f509ee 0x1d7432180ab1ba6)) (q (w 0x21604682810b62 0x14cc2548597009e 0xaa4474814b014a 0x1d7433a800f090e) (w 0xa042d88751138e 0x2ecc00181a3011a 0xaec02285670bea 0x752027c12302b6))))) (q (q (q (q (w 0x4d423187e1038e 0x2ac11680850376 0xa042d8875d0c86 0x11c057808d0246) (w 0x2ac0ad82bb009e 0x1d444e387530e2a 0x23409182810b62 0xc02285670346)) (q (w 0xaec0a8404788c2 0x30c022804702b6 0x4cc020404788c2 0x13e21e810e8083) (w 0x21602382ab0089 0x22ec01780090fb5 0x4440e184170eba 0x159c023808d0bea))) (q (q (w 0x23411c85b5008a 0xbc540876e814b 0x1d7451b80470472 0x21a405288b5011a) (w 0x8e445c85b5010a 0xd8a042c047011a 0xc7c010832f0056 0x32409a8803097e)) (q (w 0x191c45b87db02b2 0xaec04a88a31336 0x183c02788c30b3a 0x187445d8b8919d6) (w 0x1142a5808d0472 0x28b43ae8643146e 0xbc4348cf30eb6 0x153c4514021808e)))) (q (q (q (w 0x3c23880110ffe 0x8430e854b042a 0x21a4679875b12da 0x11c0178045010a) (w 0x19c0c080508043 0x152c30e808d0042 0x2b6a010c045010a 0xe9c4c9402b8576)) (q (w 0x3e42398e5903d2 0x28dc06983bf05be 0x33cc3a889190eba 0x17640b684650fb6) (w 0xbd4220860b1186 0x1d7451b86430056 0x21fc45d802f19e6 0x152c04682390c3a))) (q (q (w 0x8445a8045010a 0xae0238869008e 0x564017867714c5 0x228c33a89191b16) (w 0x16742d0875d0ea2 0x182c45b85b10996 0xac169855d0372 0x2142a58021116a)) (q (w 0x8e4022861d001e 0x2f82010c08d008e 0x187416980511a12 0x11621c82548057) (w 0xa642178d47132d 0x10d41fc80e300fa 0x89c0a481a8808f 0x332c047404f80f6))))))))) (q (q (q (q (q (q (q (q (w 0x10e4699842d01ba 0x28ea028c02107f2 0x40c04c4067831a 0x21621c802080f7) (w 0x174c224861700f5 0x23a03dc00f07f2 0x25b411f408d817e 0x21dc67980958eb6)) (q (w 0x44010808500f6 0x216028847108de 0x112400786170299 0x11c423780110042) (w 0x3b4022409980a2 0x2640b3804581c6 0xd74010808504ba 0x2660ee808581ee))) (q (q (w 0x25b461d85e1129d 0x2ae2d880a58eb6 0x21604c827f010a 0xd7401082d30089) (w 0x26a40474045810a 0x189c010408581ce 0xa5423d4045808a 0x16d43ad896d06ba)) (q (w 0x8431380450506 0x4c11e88e88133 0x10145d980650136 0x4422487e70ace) (w 0x84028847108de 0x4e02280990bea 0x4c02282830155 0x22c2009c0210c4e)))) (q (q (q (w 0xfe421c807b018a 0x11c423780110042 0x2da2022c01300a2 0x348404740658026) (w 0x19403e8d470133 0x114010843904a6 0x1e242408098808b 0x21204dc43907f2)) (q (w 0x21dc0b380e30532 0x23a408085af0376 0x23d402282830136 0x4c458803511be) (w 0x11bc008843900f6 0x216010805108e2 0xac474807f10ed 0x237c04285670ffe))) (q (q (w 0xa0c00988b1006a 0x4421c807b008a 0x84028847108de 0x1534109407f801e) (w 0x1eea042c021006a 0xd404282a7046a 0x10e4009806900ca 0x5b400440138042)) (q (w 0x2de43ef88d710da 0x1d9c3ae864303fe 0x21614185af0ea6 0x15dc3dd81ef0f79) (w 0x21415282a70542 0xac2d78751138e 0x4c03280350ffe 0x114141841700fe))))) (q (q (q (q (w 0x11bc008843900f6 0x3c010805108e2 0x12fa009c0210c4e 0x27342d284330782) (w 0xd3c07181771aea 0x60c1c280168057 0x20c2022c22902ee 0x1dfa028c99f1c5a)) (q (w 0x25b423d846307b2 0x153a032c5ad0eb6 0x1942d6875b12da 0x5bc35440658616) (w 0x1fe48887a480f7 0x163c6a9408588d2 0x26e6e1853f0666 0x2ae29e820f1949))) (q (q (w 0x2be1258e2f0499 0x30e53a81b70dd1 0x42022c00f0089 0x16142ce8555051e) (w 0x1e2404740118b1a 0x4f2062c3f90172 0x4206ec7210eea 0x61a008cc3f0a36)) (q (w 0x692026c9e1009a 0x23ac43c88e108fe 0x168422e860a81cf 0x2f7a076c27504f2) (w 0x175400840f7843a 0x12cc1108c3f0446 0x132008c00f0c46 0x25b42e6850b03ca)))) (q (q (q (w 0x290c6488a750dfe 0x13629a847b12aa 0x96a07cc2250409 0x2f9c2478ccb04a6) (w 0x383420b88c107f2 0x24144ac81028203 0x20ec46e87e5036a 0x17c43a8b35045a)) (q (w 0x31417f808f11ce 0x332c20680a70172 0x23041fc8be7091e 0x3c47e8903082e) (w 0x347a081c1011c1a 0x332c2068e4b00de 0x1f1423188c117ce 0x105c61f859f0baa))) (q (q (w 0x69443a406f8c46 0xbfc473805f08fe 0x29c05c80c5011e 0x2f9c2478ccb081a) (w 0x383420b88c107f2 0x40c080806f11ba 0x132037cbd51206 0x14c0374101897a)) (q (w 0x9e403d82ea80df 0x5d413b407b801e 0xa84152867a8207 0x44600781c0821f) (w 0x2232091c00f0d51 0x3c35f413d801e 0x52e007884c8293 0x37020a6c00f1589)))))) (q (q (q (q (q (w 0x3c2504151801e 0x59e007850282b7 0x2d3a0c3c00f0965 0x3c09c418d801e) (w 0x63e00782968273 0xeca05dc00f0175 0x3c048419d801e 0x67e007819e8123)) (q (w 0x60a02ec00f00b9 0x3c09f4183801e 0x35e00780d6827f 0x7f20d2c00f04d5) (w 0x3c02341ad801e 0x103c66580c4801f 0x8b413e8cce808f 0x19b4019872c818b))) (q (q (w 0xd2421e80e30396 0xf1c08a40338902 0x11e1fc8046822b 0x4ea0d7c2c70fc9) (w 0x361c6d4834305ba 0x4ee071843d18be 0x65439685a30689 0x6561a4843d01c6)) (q (w 0x10f41f083430335 0x33c064862e8337 0x1c543be8056819f 0x6d61338699146e) (w 0xdfc24c83e1181d 0x13c41041b78996 0x27dc168821d15aa 0x5dc11584830b0e)))) (q (q (q (w 0x884311807a809f 0xfcc31d86d480f7 0x21d429e824b0492 0x8240868641083a) (w 0x1c2c37f86431232 0x239c532847b066e 0x234444b89051b6e 0x6e645783d700de)) (q (w 0x6ee27080a911cd 0x1bc46889030372 0x69c3cf41b9915e 0x1d0432089f911ba) (w 0x19d432189190d96 0x1c2c37f87030e0a 0xf5c03788d108f6 0x1f920dcc1b9115e))) (q (q (w 0x24d410488750406 0x239c23d86ff1232 0x23f41eb89051b6e 0x6ec457806f11a2) (w 0x22bc03788d11206 0x1e3c1aa41bb91fa 0xb042888579003e 0x278c0c082bb0fca)) (q (w 0x225c48289ab1cb2 0x246445788fd11e2 0x1c143a080a9126a 0x138423d88e70dfe) (w 0xcc40dc81bb166a 0xf5c03788d11206 0x8420dcc8fd115e 0x3fc23641bb84fa))))) (q (q (q (q (w 0x19741f881131326 0x1cec4df84d502ca 0x1f2c3be83d50e26 0x40470a81df0a6a) (w 0x225c473847f18d6 0x3fe163839b11e2 0x1dc437f8a2f0f3d 0x4063f282c711a2)) (q (w 0xba410e82e50291 0xeac05c892a8227 0x55c0ed8179003a 0x3484089817102d2) (w 0x1f409280350886 0x6e4115806f1206 0xd446e88fd01fe 0x4940dc87e511a2))) (q (q (w 0x2dba00ec06f1206 0x251c3fe82dd1cae 0x142c0e840ff8ba6 0x24144ac80fe8227) (w 0x6e401a801d0293 0x760378903024a 0x237447885190099 0x40c0c7404d806a)) (q (w 0x1e3c09c85a11c06 0x15bc2828d210756 0x1f4221879f07ba 0x1340a441038e76) (w 0x7443a813f11ce 0x6e401a88fd00fa 0x760378903024a 0x239c0d780a91209)))) (q (q (q (w 0x1a3448f876f04ce 0x2374116827d026a 0x240c09281b9006a 0x10a0a4c01d00de) (w 0x1e3c3cf83dd042e 0x239c29a81250332 0x1c543f884108087 0xa6c06e80b907fa)) (q (w 0x10c03c80730f1e 0x237422188e70312 0x1bc09288fd006a 0x169403040439206) (w 0x2264138834d0302 0x348409c878f0172 0xa1414d40618886 0x10c030807900e6))) (q (q (w 0x1bc48181250886 0x24144ac8e7681bb 0x740a4887501ba 0x240c09281b9006a) (w 0x30ec3cf401d80de 0x4e645787710dfe 0x3c407583af081d 0x21d4091807b02de)) (q (w 0x4e415d82c705d6 0x3ae3f282210c46 0x49c0ab800d04c1 0x6640e98156801b) (w 0x2c40d4800d04e6 0x17d4075844300fa 0x44110862311a2 0x20a075c06f024a))))))) (q (q (q (q (q (q (w 0x1bd4532872507a2 0x904198833508b6 0x20e4688897115e 0x6a40cc856302ad) (w 0x239c041807d0162 0x1f14075890502b6 0x494110801111ba 0x1f92008c56700de)) (q (w 0x2b412740838376 0x246439986410262 0x1c2c37f83350c86 0x1f141ec8c3b14ca) (w 0x159c44b88af0f3e 0x1f92056c06f11a2 0x1a3448f89350212 0xd446e827d026a))) (q (q (w 0x9ea075c06f024a 0xc6c1f483fb0846 0x17ba078c443028e 0xd7c05c808f0a8e) (w 0x24d4078878f01f6 0x2ea078c4431232 0x2c05f835b09a2 0x151c1a381168177)) (q (w 0x1e3c07d80b9011e 0x2ae45f683730176 0x204c66282ff0a0a 0x110c46880f10e26) (w 0x49401a88dd0266 0x226205dc8e700de 0x2fe03980f519c6 0x49422180bb00f2)))) (q (q (q (w 0x158c0c640bb80de 0x21d405d806101de 0x1bc09280ad01d6 0x1760b3805c815b) (w 0x1bdc46e80350481 0x2cd43b7869f07da 0x1f14473805d10ea 0x44056890502b6)) (q (w 0x240c092801d0c46 0x14dc508401d80de 0x2b62ba85730962 0x152c50580190b09) (w 0x330200cc61d0442 0x72075c3351b5e 0x95c0d6401d97aa 0x31c3f280d310ea))) (q (q (w 0x383c46840f19206 0x29ba093c06f01eb 0x49c43a81318412 0x23f41eb8db711ce) (w 0x23440788905115e 0xdd4473413980de 0x1ec37f82bb0412 0x34c3cf88751876)) (q (w 0x3c448281390fca 0x22bc00e80c71206 0x1ee5ea806f11a2 0x14d463589350205) (w 0x9e447e88e70576 0x21d40ba8075027e 0x1f9405c80d31132 0x241401a829901f6))))) (q (q (q (q (w 0xe6c07881251282 0x31c03788d11206 0x2f54078c07d06ba 0x7203dc01d00f6) (w 0x274a07ac06f01ea 0x14a4081c5f31b22 0x166c47e4139856a 0x2ac62a4149915e)) (q (w 0x1b2c3a082c1048e 0x1bfc3818705126a 0x1f9406580d10292 0x23c444b813911ba) (w 0x36dc473818d0386 0x23f403788d1120a 0x4aa055c0c7115e 0x2ac12b838f031a))) (q (q (w 0x31c48180f510ea 0x32e5ea807b003a 0x312447381190319 0x30ec37f893506be) (w 0x188c3cf806d07b2 0x3aa068c9051206 0x2f5406840eb87b2 0x22bc065812710ea)) (q (w 0x234400e80c700f6 0x1b407540f580de 0x5641ef879f11ce 0x48430c82d30b42) (w 0x49c43a80f50c3a 0x1bc46888af0196 0x32e03d801d018e 0x182075c2851131)))) (q (q (q (w 0x34c43a8043017e 0x4944a082990fca 0xd7406389030736 0x2f5403788d1120a) (w 0x10e065807b003a 0x54413c817b01d5 0x34c43a8563030e 0x4944a082990fca)) (q (w 0xd7406389030736 0x2f5403dc06f11a2 0x10e065801d0086 0x95c1c7818d01d9) (w 0x1f94069887505a6 0x31c468890312b2 0x740378bd50bea 0x17433940bf8086))) (q (q (w 0x1874468890302b6 0x7402180bf17aa 0x65c0d8401d80de 0x1a141d886fe8087) (w 0x33e4233845b08f6 0xb14061405d87ae 0xa8c02e846708b6 0x28ba05fc3d7053e)) (q (w 0x2fc3e240c38dfe 0x23f400e88f1112e 0x22bc482806f11a2 0x23447078010817f) (w 0x2fe05f8bd700de 0xf5c6db813111cd 0x234448288af11fa 0x188c07b81868197)))))) (q (q (q (q (q (w 0xa9c3e240eb9206 0x21d406580eb01db 0x1bc00e829d017e 0x23440418904817f) (w 0x32e05f808380de 0x1bfc02e853d0219 0x23c444b847b0f8a 0xf5c03788d1003a)) (q (w 0x21d405f80ab115e 0x240c48288fd0196 0x1bfa02ec01d01da 0xf6461d8c490e66) (w 0x1e3c3cf801f00da 0x22bc44b80d1018e 0x1740768567120a 0x7405f80cb10ea))) (q (q (w 0x2d9200fc06f11a2 0x7414e85f512b2 0x74076801f1206 0x15cc22d8cd8803f) (w 0x17610b83dd03c2 0x1bc482810111f9 0x239a036c01f01e2 0xd443a813f009a)) (q (w 0x1f40378903024a 0x23f4482806d003e 0x241406e801e809b 0xb1c0da406d809a) (w 0x21d459a822d01a6 0x2414026813300da 0x1f9446888fd112e 0x240c092803511ba)))) (q (q (q (w 0x240c4a3801f00de 0x74076801d053a 0x7c0788010809b 0x20c008c903009a) (w 0xb840778e0480db 0x2ec0448061068a 0x2414036887500f6 0x4400e829d022e)) (q (w 0xd74468839b1282 0x4940268623003e 0x21d2030c90300de 0xe3c28288e703ce) (w 0x440308b8102b6 0x4744a0811711ba 0x240c1cd81250c46 0x7414e806f11a2))) (q (q (w 0x3b4026801f06ba 0x1c40d94011803a 0x76114817704ee 0x6f400fc0b90119) (w 0x39b4126404d81f6 0x14c00840618492 0x1f9c10888768023 0x1164656868480a7)) (q (w 0x171415089d708ca 0x1be032801080db 0xa0c11680af1afd 0xacc47440718022) (w 0x1f1c00287b880f7 0x22656e80108107 0x2e540e787ef06c1 0x1a1405683930d6a))))) (q (q (q (q (w 0x961b280250dae 0x21e2046c1a311a9 0x2322055c86b0026 0x234a056c8eb0026) (w 0xc0a057c9070026 0x305a05cc4f509f2 0x4c3f440bb89ee 0x11446a40bf8fba)) (q (w 0x21da022c22901aa 0x12409740cb828a 0x8b415f819104ce 0x231a068c01104fe) (w 0x21aa06ac8e10026 0x15443440dd80aa 0x2ce05988ca81d7 0x15040ae8dd50bed))) (q (q (w 0x229400988b281db 0x1f2400987b881df 0x1c5c149806c81e3 0x1d643a0875d0cea) (w 0x17143a987670a1e 0x19d45d5804080db 0x1d4c38a875d0c86 0x4cc2d887511232)) (q (w 0x33c33d40f58022 0xd4c0a0808e81ef 0x5c10380310342 0xe140c685a50a8a) (w 0x9b40158d751b0e 0x44009817701c6 0x8ec18d80da8057 0x8ac03e83490b2a)))) (q (q (q (w 0x924097824a8063 0x2a605488d481b7 0x94c080c01f081d 0x2a4086c43907f2) (w 0x2a423480ae8153 0x2a600880f10022 0xa4057c0cd0fcd 0x9fc1b682490496)) (q (w 0x190c51b8751045a 0x442518cf30eba 0x8c05740cd9162 0x28dc3a8827f06da) (w 0x1d6c516875d0c86 0x133a057c01119e6 0x2ecc0a582eb1676 0x33414e80af11fe))) (q (q (w 0x33cc3ae8a3704ba 0x22c448380110946 0x2be00880a9000a 0x246451b8e250431) (w 0x92c12480290ea2 0x1d74321827f045a 0xa6234801119e6 0x34c497869d050d)) (q (w 0x33cc3ae8a3704fe 0x8b413f8e250022 0x1d4448c875d146e 0x3363d2801119e6) (w 0xa415082a508d2 0x2bc25184050152 0x2be05784690f7e 0x88400c87d70351)))))))) (q (q (q (q (q (w 0xa843df80cc8033 0x10142348029054a 0xa400c814e8053 0x2bc01a807d0456) (w 0x128c00880a9000a 0x67c3e44019880a 0x105c00c84690f5e 0x241c0cf88768153)) (q (w 0x4420b80050152 0x3e401540a98032 0x2ac04f804511aa 0x6600880190152) (w 0x4413f821106d5 0x97413f80530057 0x11600880050032 0x64008821f0f5d))) (q (q (w 0x21da029c469008a 0x140228053043e 0x1fa022c0110032 0x446798751126a) (w 0x20a029c4690032 0x1fe0088053021a 0x119c60f81ed02fd 0xb1c5b08a1d1396)) (q (w 0x1f7451b893512da 0x33cc3ae87510eb6 0x4413f836d114a 0x11403f810d0ace) (w 0x4203fc4a30032 0x11445288cf189e 0x6a203fc10d00fe 0x361108623001a)))) (q (q (q (w 0x1246d3853d02d5 0xb1c5b082c100ae 0x28dc38a89350fba 0x16bc3ae87530ea2) (w 0x232c469800d00d2 0xc403e822b118e 0x1fc1ae8443006a 0xdb412e827f00a6)) (q (w 0x4400c85f50946 0x1dc205400d808a 0x114114801d046e 0x21ac452852102ee) (w 0x434022800d0022 0x1f409f886a8033 0x3400c80350062 0x3cc462400d808a))) (q (q (w 0x6600680110042 0x33cc3a889350109 0x11600c80318022 0x6413f839b0909) (w 0x1b940088045001a 0x11408f81e3001a 0x41c6914045801a 0x30340888bb90712)) (q (w 0x88410382e5183a 0x3040d4817305c2 0x303c11d8c090076 0x8ac24083491366) (w 0x19421e803900fa 0x440068021008a 0x4fc11b804e8073 0x8dc03b85648077))))) (q (q (q (q (w 0x1ac45f8229003a 0x34008886902ee 0x4400180190072 0x840bb803a8033) (w 0x8ac03e8011001a 0x740c98010803b 0x1bbc01c800d0032 0x9b41b34019801a)) (q (w 0x3401c801900ca 0x665c8800d8022 0x2da00ec4fd0021 0x11a4679875b12da) (w 0xe623487b50022 0x22c419a801d0fcd 0x4400280190072 0x3bc627808c8033))) (q (q (w 0x23a200cc0110032 0x44002800d0052 0x8c423289928053 0x246472c82bd0676) (w 0xefc00e82c30e2a 0x1d4c3a8847f01a6 0x16c43dd87a50f7e 0x4413f836d08d2)) (q (w 0x116c1ca82f08073 0x190c48c896d1b1a 0x1d743a8875b003a 0x2cc12c87e70f8e) (w 0x14014803919e6 0xd4116801104fe 0x185c07f401d8032 0x1ee42b3846911a6)))) (q (q (q (w 0xd400e88d5011a 0x7c07d40198032 0x66409e804c803b 0x92014c07d0886) (w 0xf5c0be8a3d08ca 0x640ee402588b2 0x6a411188a68073 0x97c0ac81d71566)) (q (w 0x271c48c861902aa 0x88400885ad0ea2 0xb4c0ce86a5002e 0x2da201dc61d001a) (w 0x22c01d80c70112 0x143d4800d017a 0x22a022c0110072 0x28bc3c84049801a))) (q (q (w 0x25b40638089115a 0x12400885ad0eb6 0x13a4192803c8093 0x381410381410352) (w 0x5c0478049035a 0x37c35282d3003e 0x5e00680110b56 0x22cc48083350049)) (q (w 0x1140a1801711d6 0x1d9c4e38a2d0e82 0x1d443ad87590e2a 0x341b685ad0ea6) (w 0x5e0088039080a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,540425229171115893879144230902156354723871),(1,8120885333),(2,139102516093015),(3,544968543952085028),(4,71946919705895034814483257532501794847),(6,15502581800),(7,968391031363395624),(8,983093),(9,17114521721),(10,767599600444676240517840150569),(11,529902719493302388422563242024),(12,7896165799541241978920),(13,1148544363044741160),(14,972894627567829126),(15,14295408774),(16,17114497145),(17,812181757523940799511748059141),(19,15237582624166085320745),(20,70126184003809830262726696),(21,572025877991710773),(22,170161290184056315065168550072900196139026),(23,52),(24,69827377422389),(25,76775645023134058091569265),(26,15369674953),(27,896314743211597958),(29,42374030921590003991923034804105682984),(32,38094200269642665573419764360568516571852700033065),(33,7464233777429622964499173253431324),(35,127008090284245),(37,36574175255230310611492895),(40,2515318404380988484423327835979796),(42,9372085500763611988040),(43,7748761920290473484528563232473119),(44,51177732271744540592822693277680771078),(45,65289927318523849020047414),(46,33618507364138325461066647710854904133341432487953),(47,972895731307700359),(48,51177427936562260286586388410324459526),(49,65803073600790683045885125252559847428),(50,14228717689),(51,99136086501361509678260263),(52,16107044936),(54,62642445476902990159649574492022677545),(55,14228717621),(56,422001312775082679228696178615832218402836),(58,1085478023396909096),(61,1035945570361876582),(62,13490004008),(65,963887426568134684),(67,20771641885507840989070814168905752607),(68,463918595274350614),(70,117656200806486),(71,9798992004),(72,9408924972111030304968),(74,207274854285385),(75,1144030862041358423),(76,117111478435974),(77,115457101791183993473409080),(78,76775645023141755679858889),(80,1085478022256066600),(81,15237834833441799725129),(82,25301065801),(85,819724409534857270),(86,1035897191648772182),(88,132506789158952),(89,117656066662507),(90,2454434025279486026118708108435462),(91,23622918172),(92,1603406818850545705),(93,210015244755051),(95,69277353426974),(97,27649777681),(98,11363649243207575085076),(101,963870384137904182),(103,14647012062339440762884),(104,51513832133297966799181393326692859925),(106,1026889992394014806),(107,1153060609002889445),(108,4464494902046164852741),(109,6247190149987268002735899459903494),(110,628950012410815265625078300726),(111,140200014569512),(114,8486470648441458442281),(115,5152301560661082462976688659963924),(116,1139537163924963430),(117,628950012337028289330105876534),(118,14094924830806597034025),(119,900789202827526216),(120,69277353426972),(122,250090185171600730259655663657),(123,2150098843603716468584700600049668),(126,4686017978109652295711),(128,118761551708294),(129,1139540460714778774),(130,2329668619447824657382108450508367603404644019723043250217),(132,115463853326510728799313942),(134,14430150696),(135,14610384314609596538926),(137,1072090229902055976595097944076),(138,8855477605105496891461),(141,49187399172077680070286258318508105764),(143,16913170556),(145,16980091054),(148,968387732828618887),(154,11363649245956488470569),(157,77380624540854628348518566),(158,70125667436412475209220228),(161,202326247276651),(163,117112082866309),(166,8523395679932774531204),(167,138554572243065),(169,8458299659199629918006480000688169),(170,100616992293014),(175,93693817303195486557298695),(177,77078356016770753403199529),(182,93091900048576693099929641),(183,100617059360808),(186,100616522227752),(193,72846340889406145347780648),(194,118211795820584),(196,9150666052579048063017),(200,11363757331797856657444),(201,963886880704634934),(202,9372031483962671571127),(203,1657386790648520749),(204,70126184003809830262341765),(205,1085485721589456936),(210,42540448223627141565834398276957937799),(211,61151141169391593008353141873231339537),(212,1044931881580167208),(213,6752080354658409570391),(216,37480611392548597035008028),(219,72846304000437543226646726),(223,6287759928510736232138759754465301),(226,886458763679823073326479589383),(230,51509734987502575441508606129801043986),(233,77380624486820780614983845),(238,12214837302),(241,139102583947292),(251,1603336997245001773),(262,696350),(264,572004985190408223),(269,33853833920188962826453008),(272,16174686248),(279,11363757331797856657428),(282,534854476883409773871459901481),(290,38387859393793700508655647),(296,32039412209132636150792221),(297,972895731307307048),(306,69521204589672051367919750),(323,11437526291494960676886),(328,1032478867289171909012273487901),(329,7464659632430172943147501070180393),(332,117111478468741),(344,1135024212408041544),(352,210015244214303),(358,1139536064412590180),(367,93694961019345754533568543),(392,93089354384378223936118804),(393,11953940565911115702276),(396,2064596),(406,1026937276964839556),(435,14228570166),(438,67),(445,1144053407936053374),(458,2883661),(463,139102583947280),(468,139102583947349),(501,419245489656327940694835022077740082954246),(517,100615448461398),(574,1603406268692201508),(576,127008023060627),(582,17047478477),(595,13208364209366475923529),(602,11437553313092724973609),(637,1657386792527716400),(675,1139514621855711367),(676,193528408490057),(680,207272303837257),(714,1040449725718405255),(736,2576175541247500647363036500647989),(743,117655865049161),(764,8620969961438410917737639629439023),(767,1153060609606910013),(780,140200014823574),(791,1787965337157812228),(798,116558232870965),(801,3547445),(803,11437526295343385714710),(806,25637666923),(809,139102583947294),(812,2150098843603716459575852614696964),(819,3252519),(820,89462761406485872389701668),(826,3547433),(829,1783483730447679532),(830,500950149027229118445583048286155013980233),(836,13134568224769045602309),(843,11363739315200122454036),(850,17114259603),(853,27039163081117694591207198538888223282490434011142),(858,3252549),(889,14362320982),(893,1071983719068778662),(899,17047388286),(902,963850593599782998),(906,3416421),(918,9371918885175290282134),(928,3481969),(933,77380587593325485431103688),(934,881506399244252696448139075604),(938,61151141008452736484956076237912571952),(947,3416445),(951,93695551301644764466978838),(980,17046683773),(985,10920724715757725982725),(1033,13134545706772720951337),(1035,93696437038111870624899103),(1160,1720444885032951839),(1164,3383639),(1168,421971238626495623837783361260723659489286),(1175,93694961032856553415680031),(1178,3383679),(1206,3514721),(1207,1040449725517078678),(1212,8486470664937690030214),(1225,262470492037476332793191841836),(1229,4464391319804625461286),(1243,12618716929997757128759),(1249,140754468438125),(1251,3383655),(1253,210015244476478),(1287,11363464596172743024676),(1294,11437260579666835972134),(1302,3514697),(1307,3547447),(1328,1080933737073991735),(1342,14228103252),(1349,972895731307806868),(1350,117661972275286),(1359,1720444884832100455),(1395,69827377963070),(1399,8855473099851636269140),(1413,10920724719606218006533),(1444,15053052129185043718210),(1445,1130522268155822230),(1456,1720444884026318879),(1460,13422796872),(1461,93694961005834405560000519),(1464,8783169831047500055721520677691433),(1470,118211795820692),(1473,307042983687519092713074475052),(1489,14611406631725815054365),(1492,1157525168114761782),(1504,15089819494550180372486),(1509,141299526451350),(1540,574473094970082794893887996036),(1564,1071983720276877513),(1575,8121098313),(1580,8121098257),(1598,55313042283380487756636233),(1610,23622967313),(1634,1603340847884836900),(1639,93091014604860055328464916),(1657,206716306645045),(1673,93091014604860055328366597),(1680,14295834757),(1702,13134644792563807584292),(1727,11437445230550093045801),(1734,188022327271443),(1749,1603336999258267693),(1774,1720444885033148487),(1788,210015244214327),(1803,15435874389),(1811,15237834846087794270311),(1833,66528037380152),(1836,188022595969046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18640b7803b029d 0x241c4588089018e 0x3400b807b0196 0x5e00880050032) (w 0x1ea406f86a50131 0x9600c801703ba 0x32c01480b1029d 0x440028017004a)) (q (w 0x3ba00bc019001a 0x5c0468011189e 0x37c352870d1a42 0x6400b88d510d6) (w 0x5c01581dc802f 0x28dc40b87e68033 0x32c13f85af0eba 0x4400280170032))) (q (q (w 0x4405285ac8033 0x2da2012c00d1152 0x96008802518fa 0x1d40cc813d0039) (w 0x6ac034801d8162 0x110c03e84690f7a 0x44006802506ba 0x72012c019002e)) (q (w 0x28c458844300fa 0x16b40d5875111fe 0x1400c802500f6 0x6600b8011001a) (w 0x15442d7401d8de6 0x4413f8019114a 0x42409b80f6804b 0x1f7402c8d130582)))) (q (q (q (w 0x24d42fc81c50f72 0x1d6451b8643138e 0x11fc2d7875d0ea2 0x8b40128035118e) (w 0x5c008836d04fe 0x6400688c91196 0x642e788a4804b 0x2f2c4e140298022)) (q (w 0x1cec0ba85470ade 0x14d407d8e27003e 0x3484205403987ba 0x1f406e87950072) (w 0x32c014835d0886 0x232400e88d3004a 0x4400b85f50032 0x24644db4017801a))) (q (q (w 0x231443c8cf30ea2 0x4400680170036 0x4401581928033 0x194a00ec019002e) (w 0x47c065827f0422 0x5c0088019003a 0x5c00d80968033 0x29f200ec011001a)) (q (w 0x960088003002e 0x1542d680a30ea1 0x9408f807b0356 0x5c00d8019003a) (w 0x2a3400cc011001a 0x194c08f401b802e 0x47c1d488b4803b 0x5e00b80190036))))) (q (q (q (q (w 0x287403481590141 0x1d7451b82c7048a 0xd74008827f0b5e 0x61400b401980fa) (w 0x6c23187da8037 0x22e200cc0190f4a 0x6400d80259c2e 0x4340324019801a)) (q (w 0x4400b80190053 0x4c23188c48033 0x4400b841701e2 0x5a00cc0190036) (w 0x4400c8065021a 0xfe40a3805a8033 0x1f43d7846310d2 0xa400b8019087a))) (q (q (w 0x74a00cc011002e 0xdc0aa827505c6 0x60c0d4872d02de 0x3ec11080b10336) (w 0x30a00dc0e300fa 0xa63de877f1c4e 0xae0718bcb0275 0xac0b781230205)) (q (w 0x1cec461856f0a0a 0x2bbc713846907ba 0xa423188b90f26 0x3ec31e801b00d2) (w 0x6400780e300fa 0x3400b80110026 0x94c4bc401b86ba 0x4400d802980ca)))) (q (q (q (w 0x6e00c8017001a 0x6c00c800f0e0d 0xa400880170026 0x640088017001a) (w 0x10e421e8064801b 0x3600b800d0022 0x24842e6829f0521 0x57c13380b50192)) (q (w 0x1d4c1b6822d058e 0xa0c2d7875d146e 0x392007c011001a 0x3403c808f0902) (w 0x1e4240808e802f 0x6e31e80fa8033 0x10f40708073006a 0xae00787bc8053))) (q (q (w 0x1f84475803790de 0x244400780708073 0x1d743218a37001a 0x17fa01dc751126a) (w 0xfac28280151752 0x1ebc0998cc508d2 0x34141836d10da 0x1f7a01ec0110026)) (q (w 0x29c01e8b710076 0x1d4c38a864316fa 0x2d2c01f875d146e 0x24d407680290c9a) (w 0xa0c2d78751138e 0xd2c0708013001a 0x1cc00d8011087a 0x6e2b3843d01c2)))))) (q (q (q (q (q (w 0x6c06a8b710155 0x1d4c38a875d082e 0xa0c2d78751138e 0xe40148011001a) (w 0x16bc3a889350c9a 0x44009800d0506 0x204c013886c8037 0xdc3f04039801a)) (q (w 0x103c05380e70072 0xddc60482ff07f2 0xa400d80690312 0x2c039834b0c9a) (w 0x1c5421e835d0b56 0x16bc3a889350ea6 0x4400682830026 0xb1c10687da8037))) (q (q (w 0x16bc3ae8a371afe 0xd9c008800d0506 0xb1c3ef4029806a 0x341418d7f16e2) (w 0x1c543ae8a370022 0xde3a889c70ea6 0x118c434801f1515 0x21b440982ff0f5e)) (q (w 0x1c5421e8029006e 0x3414185af0ea6 0x9c3a8401f8022 0x4400682830b5e) (w 0x4b43348a0e804f 0x2fc055800902c2 0x19d420b801f11f2 0x4c2d7875d0c86)))) (q (q (q (w 0x7e008800d0506 0x21bc014c8e30055 0x6c00f87e111d6 0xcb200dc0110026) (w 0x12341e081291872 0x3842ca814d0e5a 0x2e1a4843d0016 0x1f7c25d813308f9)) (q (w 0x191c14382c702b2 0x1cb417f831d018e 0x3426581b706ee 0x1d4c38a875d146e) (w 0x12040478d210692 0x4c21e800b0032 0x1bec4b740198022 0x287429980c702b2))) (q (q (w 0xa0c1638b610212 0x7e1a48011001a 0x6c4021811503ed 0x1b423181bf057e) (w 0x1f7c3ed8135018a 0x190c20b836d003e 0x1d643a08751126a 0x1a43ae8a37096a)) (q (w 0x10f404e80b906ba 0x16bc3a987150026 0x6400680110506 0x348400682830b5e) (w 0x4c0058481011e 0x23c69083670022 0x4c00d800b0902 0x118c07840198022))))) (q (q (q (q (w 0x23c6908019118a 0x105c00d84810016 0x16a005c0110026 0xfe402f8299002e) (w 0x5e071825d087a 0xc6402a8e270049 0x2c00b80e306ba 0xa0c00985af0ea2)) (q (w 0x4c3838011001a 0x5e00580170022 0x5c0ca803300d1 0xd7400880130016) (w 0x31c0d282648017 0x34141876f006e 0x1d7451b80110026 0x5e00586230e96))) (q (q (w 0x16bc00b80290fc1 0x5e008800d0506 0x5a00cc00b00dd 0x28dc00a80190872) (w 0xa0c00985af0eba 0x16200ac011001a 0x57c00482c3025a 0x23ac6bf80f1017e)) (q (w 0x105c1b6801511f2 0x16bc3ae8643146e 0x4400682830026 0x5e0188015845a) (w 0x23e44758009017d 0x105c00a816d002e 0x4c2d7875d0c86 0x56008800d0506)))) (q (q (q (w 0x28dc6bf802714c1 0x3414185af0eba 0xac3f040178022 0x1d040058143002e) (w 0x3414185af0eb2 0x394a00bc0150022 0x4400988b30506 0x5c480800d0016)) (q (w 0x560088013002a 0x94420780a70621 0xa0c1b683f90f5e 0x10e44388011001a) (w 0x26c16080ed0032 0x24d44e3875d0c86 0x3414185af0ea2 0x219c008801310f2))) (q (q (w 0x543e9886f0016 0x36a009c439008e 0x14432380c90d56 0xb1c0af89110582) (w 0x24d43218675001e 0x28dc25a822d0ea2 0x3414185af0eba 0x4c00c40158022)) (q (w 0xfe402f81008027 0x4c005806f0872 0x1f7400287e68017 0x20a009c00b0022) (w 0x4400580b3001e 0x1a5c03086aa802f 0x666c681cd000e 0xdb449782df0586))))))) (q (q (q (q (q (q (w 0x19d451b800d0506 0x1d4448c875d0c86 0x8b4008800b0166 0x7e0b188d48037) (w 0x57c00b801b11a6 0x16bc3ae8a370016 0x1014008800d0506 0x37e400c4017845a)) (q (w 0x19d4141836d16d6 0x1d4449a89190c86 0x8b4008800b0166 0x1d7451b800d096a) (w 0x32c00b80128033 0x19f200bc00b0022 0x43c2f289930d6a 0x1d6c516836d0542))) (q (q (w 0x1d5200dc7590e82 0x5640c586b50626 0x283c06d828700c6 0x8c23284590036) (w 0x120c452804b07ae 0x1d6c51688c7006a 0x57c20287590e82 0x240568a37045a)) (q (w 0x232c3ae864302da 0x16bc3a889351222 0x2c008800d0506 0x13ec03382868013) (w 0x264c06788a5020a 0x110c22c8689072e 0x35340c8810f0bc6 0x31411a85070526)))) (q (q (q (w 0x28dc1b68133026a 0x1d4c3b387150cea 0x1d643a0875b145a 0x16bc3ae864302da) (w 0x232c008800d0506 0x11a4004401b8016 0x2c488808d0036 0xa0c2d78751126a)) (q (w 0x8ba004c011001a 0x44006828301a2 0x2c00487dc8037 0x10846ee85c08013) (w 0x18bc3d982631cb2 0x6c6c6867b005a 0x12d42348ae70176 0x24d448c867506da))) (q (q (w 0x2dac321816d0ea2 0x16bc3ae8a37045a 0x6e008800d0506 0x119410d8c951325) (w 0x363432c802d1616 0x21c16182871cb2 0xdb449780d305be 0x1d4448c8675146e)) (q (w 0x190c0b6875b12da 0x3414185af0eba 0x101400487a50022 0x244471402388d2) (w 0xd44558143094e 0x13dc27c88f90172 0x2c004801b0046 0x1d444e387530e2a))))) (q (q (q (q (w 0xa0c2d787590e82 0x5c2028011001a 0x2600b84690f5e 0x19641668dab000d) (w 0x3242c780d71242 0x191c2fd862301d2 0x233c06c8d7f1336 0x3f400a82c70582)) (q (w 0x1d7451b836d02be 0x1d4449a87530e2a 0x8b400682830b5e 0x47c1bd80b30326) (w 0x4400480210016 0x24005801c802b 0x2a3400ac015002f 0x231200ec00b0012))) (q (q (w 0x5400e80030036 0x2c00481930042 0x65c00340158022 0x2f0449086591692) (w 0x191c4e580510126 0xb1c00782c11336 0x1d4449a836d02be 0x5411687590e82)) (q (w 0x12d445a80d91196 0x240c9802111aa 0x2c2d7875d146e 0x5c008800d0506) (w 0x2c00488b508c2 0x231400d8018800f 0xa0c2d780070006 0x240c98021001a)))) (q (q (q (w 0x372003c0110016 0x16bc3ad896d0a92 0x4400682830bea 0x2c469800704ba) (w 0x46a004c00b011a 0x2a7c2fb86670ad6 0xc443a685930cf6 0x19d4003825d199e)) (q (w 0x1d4c38a875d0c86 0xa0c2d78751126a 0x3e00681330022 0x85c040810b0225) (w 0xb24007879500ba 0x232c1b682c100ae 0x24d43a987150eba 0x16bc3ac87410ea2))) (q (q (w 0x4400681330506 0x1e52007c0130016 0x16ac01a88a5034e 0x1d6c516875d0cea) (w 0xa0c2d787590e82 0x4e0058011001a 0x1ee4009800f0599 0x7c00588d30022)) (q (w 0x234c008800d0012 0x234a004c00b116a 0x2c004840503c6 0x1ee2004c00908c6) (w 0x2600484690016 0x1eec07a85e502a5 0xc3da8443006a 0x3414185af0ea6)))))) (q (q (q (w 0x4400580830012 0x16bc3ad896d016e 0x3e008800d0506 0xa8c0858b830e99) (w 0xe5422d83cf0082 0xdb415887a108f6 0x1d7432186750006 0x1d4448c87530e2a)) (q (w 0xa0c2d7875b12da 0x240078005001a 0x4e00784690022 0x440048005029d) (w 0x3c23480130ace 0xdb40008ba28027 0x1d7433a800704ba 0x1d6c4b687511232))) (q (q (w 0x2400682830b5e 0x2542d740018022 0x24002800d0506 0x3c23480110026) (w 0x78c00087da800b 0x1d4412e80eb0146 0x22ec00682830b5e 0x231400588c3000e)) (q (w 0x4400180050042 0x31641cf40018012 0x2400180011186 0x29f4008800b000a) (w 0x440048003000a 0x5e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h46 h47 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z3246⟩,⟨⟨Z261,Z4082,Z261,Z261⟩,Z1403,Z2511,Z3525⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,Z1723,(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨Z982,(R u101 Z1890 101),Z2901,(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1217 96),(R (R (R Z2195 u44 44) u47 47) u59 59),(R u96 Z3303 96)⟩,⟨⟨(R u65 Z447 65),Z4102,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,(R Z2593 u122 122),Z3579⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,Z2793,Z3786⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R u121 Z2941 121),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1288,Z2263,Z3337⟩,⟨⟨(R u76 Z501 76),Z4121,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1569,Z2674,Z3644⟩,⟨Z921,Z1788,Z2824,Z3829⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R (R Z3104 u92 92) u122 122),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z1355,(R u48 (R u46 Z2341 46) 48),Z3491⟩,⟨⟨(R u76 Z547 76),Z4147,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 (R u80 Z1640 80) 96),Z2690,Z3689⟩,⟨Z945,(R (R Z1839 u44 44) u52 52),Z2855,Z3868⟩,⟨Z1129,Z2043,Z3158,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,(R (R Z2141 u44 44) u58 58),(R Z3258 u123 123)⟩,⟨⟨(R Z323 u5 5),Z4088,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1449 21),(R (R Z2562 u52 52) u58 58),Z3545⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1728,Z2765,Z3763⟩,⟨Z989,(R u101 Z1895 101),Z2909,(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1226 96),Z2214,Z3317⟩,⟨⟨Z465,Z4107,Z465,Z465⟩,(R Z1524 u32 32),(R (R Z2616 u52 52) u59 59),Z3601⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,Z2797,Z3792⟩,⟨(R Z1041 u92 92),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1310 u58 58),Z2276,Z3390⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,Z1573,Z2678,Z3653⟩,⟨Z925,Z1799,Z2832,Z3835⟩,⟨(R u21 Z1080 21),(R u48 Z2016 48),(R u57 Z3112 57),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z154,Z4054,Z154,Z154⟩,(R Z1365 u59 59),(R u48 (R u46 Z2345 46) 48),Z3503⟩,⟨⟨(R Z564 u79 79),Z4152,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 (R u80 Z1652 80) 96),Z2694,Z3712⟩,⟨Z957,Z1848,Z2862,Z3875⟩,⟨(R u21 Z1140 21),Z2064,Z3193,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1194,(R Z2167 u122 122),(R Z3263 u123 123)⟩,⟨⟨(R Z374 u16 16),Z4093,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1470,Z2574,Z3568⟩,⟨Z741,Z1735,Z2769,Z3774⟩,⟨(R Z1012 u52 52),Z1905,(R u57 Z2924 57),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1245 57),(R Z2221 u123 123),Z3322⟩,⟨⟨Z479,Z4112,Z479,Z479⟩,(R u96 Z1537 96),Z2627,Z3612⟩,⟨Z897,Z1770,Z2804,Z3820⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1314 u58 58),(R u101 Z2316 101),Z3424⟩,⟨⟨Z530,Z4130,Z530,Z530⟩,(R u96 Z1584 96),Z2682,Z3660⟩,⟨Z929,Z1810,Z2840,Z3858⟩,⟨Z1102,(R u48 Z2022 48),Z3129,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4059,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1384,Z2425,Z3509⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4156,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2698,Z3718⟩,⟨Z968,Z1865,(R (R Z2881 u52 52) u64 64),Z3880⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R (R Z3209 u110 110) u122 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1203 u32 32),Z2185,Z3295⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),(R Z2588 u122 122),Z3574⟩,⟨Z830,Z1752,Z2778,Z3780⟩,⟨Z1016,(R u37 Z1911 37),(R u57 Z2928 57),(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),(R u76 Z2253 76),Z3328⟩,⟨⟨(R u76 Z489 76),Z4117,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1551 u78 78),(R Z2642 u123 123),Z3635⟩,⟨Z903,Z1775,Z2813,Z3825⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R Z3099 u122 122) u123 123),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1339 u122 122),(R u48 (R u46 Z2332 46) 48),Z3458⟩,⟨⟨(R Z534 u12 12),Z4142,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1597,Z2686,Z3666⟩,⟨Z936,Z1814,Z2850,Z3862⟩,⟨(R u85 Z1108 85),(R u48 Z2029 48),(R u121 Z3143 121),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4064,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2433 u79 79) u112 112),Z3519⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4160,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3724⟩,⟨Z972,Z1869,Z2887,Z3884⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),(R (R Z3233 u59 59) u64 64),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1169 85),Z2112,Z3247⟩,⟨⟨Z264,Z4083,Z264,Z264⟩,Z1409,(R u121 Z2516 121),Z3530⟩,⟨⟨(R Z643 u5 5),Z4165,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1724,(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨Z983,(R u101 Z1891 101),Z2906,(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1219 96),(R (R Z2196 u47 47) u59 59),(R u96 Z3305 96)⟩,⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,Z2594,Z3587⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2794,Z3787⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R u121 Z2942 121),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1294,(R u76 Z2264 76),Z3339⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,Z1570,Z2675,Z3645⟩,⟨Z922,Z1796,Z2826,Z3830⟩,⟨Z1076,(R u101 Z1999 101),Z3105,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1358,(R u48 (R u46 Z2342 46) 48),Z3495⟩,⟨⟨(R u76 Z548 76),Z4148,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u96 (R u80 Z1642 80) 96),Z2691,Z3703⟩,⟨Z946,(R (R Z1842 u44 44) u52 52),Z2856,Z3871⟩,⟨(R u21 Z1130 21),Z2049,(R u46 Z3168 46),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2152,(R Z3259 u123 123)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4089,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,(R u21 Z1452 21),(R (R Z2563 u52 52) u58 58),Z3551⟩,⟨(R u46 Z690 46),Z1729,Z2766,Z3764⟩,⟨Z990,(R u101 Z1896 101),Z2910,(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R Z2217 u123 123),Z3318⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R u96 Z1527 96),(R (R Z2618 u52 52) u59 59),Z3602⟩,⟨Z883,Z1762,Z2798,Z3810⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),Z3052,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1311 u58 58),(R u46 (R u37 Z2281 37) 46),Z3399⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,(R Z1574 u32 32),Z2679,Z3654⟩,⟨Z926,Z1800,Z2837,Z3840⟩,⟨(R u21 Z1081 21),Z2017,(R u57 Z3117 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z157,Z4055,Z157,Z157⟩,(R Z1366 u59 59),(R u46 Z2348 46),Z3505⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4153,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u96 (R Z1654 u92 92) 96),Z2695,Z3713⟩,⟨Z959,Z1853,Z2863,Z3876⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),(R (R Z3205 u110 110) u122 122),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,(R (R Z2168 u110 110) u122 122),Z3291⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),Z2580,Z3569⟩,⟨(R (R Z747 u16 16) u47 47),Z1737,Z2771,Z3775⟩,⟨(R Z1013 u52 52),(R u37 Z1906 37),(R u57 Z2925 57),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3323⟩,⟨⟨(R Z480 u12 12),Z4113,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1539 96),Z2630,Z3613⟩,⟨Z898,Z1771,Z2806,Z3821⟩,⟨(R u85 Z1060 85),(R Z1983 u47 47),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3427⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u96 Z1586 96),Z2683,Z3661⟩,⟨Z930,Z1811,Z2841,Z3859⟩,⟨(R u85 Z1103 85),Z2023,(R u121 Z3132 121),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4061,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2430 u79 79) u112 112),Z3512⟩,⟨⟨(R u76 Z600 76),Z4157,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2699,Z3719⟩,⟨Z969,Z1866,(R (R Z2884 u52 52) u64 64),Z3881⟩,⟨(R u21 Z1145 21),(R u57 Z2080 57),(R (R Z3210 u110 110) u122 122),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1206 u32 32),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u96 Z3297 96)⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1496,(R Z2589 u122 122),Z3575⟩,⟨(R u21 (R u1 Z836 1) 21),Z1753,Z2790,Z3782⟩,⟨Z1018,(R u46 (R u37 Z1913 37) 46),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),Z2257,Z3329⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,Z1553,(R Z2644 u123 123),Z3637⟩,⟨Z906,Z1782,Z2814,Z3826⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1340 u92 92) u122 122),(R u48 (R u46 Z2333 46) 48),Z3465⟩,⟨⟨(R u76 Z541 76),Z4144,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1605 u79 79),Z2687,Z3668⟩,⟨Z941,Z1817,Z2851,Z3863⟩,⟨(R u85 Z1109 85),Z2030,(R u121 Z3144 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z183,Z4079,Z183,Z183⟩,(R Z1393 u123 123),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z3521⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4161,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3746⟩,⟨Z979,Z1870,Z2888,Z3885⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),(R (R (R Z3234 u47 47) u59 59) u64 64),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3996,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1170 85),Z2117,Z3252⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,(R (R Z1415 u12 12) u32 32),Z2537,Z3534⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4166,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,Z1726,Z2753,Z3761⟩,⟨Z985,(R u101 Z1892 101),Z2907,(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1221,Z2203,(R u96 Z3308 96)⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,Z1518,Z2613,Z3591⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,Z2795,Z3789⟩,⟨(R Z1039 u92 92),(R Z1957 u110 110),(R u121 Z2943 121),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1296,(R u76 Z2265 76),Z3341⟩,⟨⟨(R Z510 u78 78),Z4123,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1571,Z2676,Z3651⟩,⟨Z923,Z1797,Z2829,Z3832⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u57 Z3106 57),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z147,Z4052,Z147,Z147⟩,(R Z1363 u59 59),(R u48 (R u46 Z2343 46) 48),Z3500⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,(R u96 (R u80 Z1646 80) 96),Z2692,Z3707⟩,⟨Z954,(R (R Z1843 u44 44) u52 52),Z2858,Z3873⟩,⟨(R u21 Z1131 21),(R (R Z2059 u72 72) u112 112),(R u46 Z3178 46),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1188,(R (R Z2164 u110 110) u122 122),(R Z3260 u123 123)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4090,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u21 Z1456 21),(R (R Z2565 u52 52) u58 58),Z3563⟩,⟨(R Z692 u16 16),Z1732,Z2767,Z3765⟩,⟨Z995,(R u101 Z1898 101),Z2911,(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1239 57),(R Z2219 u123 123),Z3319⟩,⟨⟨Z476,Z4110,Z476,Z476⟩,(R u96 Z1530 96),(R (R Z2619 u52 52) u59 59),Z3604⟩,⟨Z894,Z1763,Z2802,Z3816⟩,⟨(R u21 Z1045 21),(R u37 Z1970 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1312 u58 58),(R u46 (R u37 Z2284 37) 46),Z3412⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u96 Z1580 96),Z2680,Z3656⟩,⟨Z927,Z1801,Z2838,Z3841⟩,⟨(R u21 Z1083 21),(R u48 Z2019 48),(R u57 Z3118 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,(R Z1367 u59 59),(R u46 Z2354 46),Z3506⟩,⟨⟨(R u76 Z595 76),Z4154,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1659,Z2696,Z3715⟩,⟨Z962,Z1854,Z2875,Z3878⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R Z3206 u122 122),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1198,(R (R Z2169 u110 110) u122 122),Z3292⟩,⟨⟨(R u1 Z415 1),Z4096,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1481 85),Z2583,Z3570⟩,⟨(R (R Z748 u16 16) u47 47),Z1749,Z2774,Z3776⟩,⟨(R Z1014 u52 52),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1251 57),Z2251,Z3325⟩,⟨⟨(R Z481 u12 12),Z4114,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1541 96),Z2639,Z3620⟩,⟨Z899,Z1773,Z2811,Z3823⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1337 u92 92) u122 122),(R Z2325 u110 110),Z3430⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,(R u96 Z1588 96),Z2684,Z3663⟩,⟨Z932,Z1812,Z2842,Z3860⟩,⟨(R u85 Z1106 85),(R u48 Z2025 48),(R u121 Z3137 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z177,Z4062,Z177,Z177⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2431 u79 79) u112 112),Z3515⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4158,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3721⟩,⟨Z970,Z1867,(R (R Z2885 u52 52) u64 64),Z3882⟩,⟨Z1154,(R u57 Z2083 57),Z3211,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1213 96),(R (R (R Z2193 u44 44) u47 47) u59 59),(R u96 Z3299 96)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1500,(R Z2591 u122 122),Z3577⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,Z2791,Z3783⟩,⟨Z1019,(R u101 Z1932 101),(R u121 Z2939 121),(R Z3914 u72 72)⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u121 Z1274 121),(R u76 Z2258 76),Z3333⟩,⟨⟨(R u76 Z499 76),Z4119,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1565,(R Z2645 u123 123),Z3639⟩,⟨Z908,Z1785,Z2815,Z3827⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,(R u46 Z2336 46),Z3467⟩,⟨⟨(R u76 Z542 76),Z4145,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u80 Z1635 80) 96),Z2688,Z3670⟩,⟨Z943,Z1818,Z2852,Z3864⟩,⟨(R u85 Z1111 85),(R u48 Z2031 48),(R u121 Z3150 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4080,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1396,Z2488,Z3522⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z2889,Z3886⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),(R (R (R Z3236 u47 47) u59 59) u64 64),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1171 85),(R u46 Z2135 46),Z3257⟩,⟨⟨Z309,Z4087,Z309,Z309⟩,Z1447,Z2541,Z3540⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z4167,(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,Z1727,Z2764,Z3762⟩,⟨Z988,(R u101 Z1894 101),Z2908,(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4015,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1223 96),Z2205,(R Z3311 u112 112)⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,Z1519,(R (R Z2615 u52 52) u59 59),Z3598⟩,⟨(R u85 (R u65 Z873 65) 85),Z1760,Z2796,Z3791⟩,⟨(R Z1040 u92 92),Z1958,(R u121 Z2944 121),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4033,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1305,(R u76 Z2269 76),Z3351⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1572,Z2677,Z3652⟩,⟨Z924,Z1798,Z2830,Z3833⟩,⟨(R u21 Z1078 21),Z2011,(R u57 Z3111 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z151,Z4053,Z151,Z151⟩,(R Z1364 u59 59),(R u48 (R u46 Z2344 46) 48),Z3501⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,(R u96 (R u80 Z1648 80) 96),Z2693,Z3708⟩,⟨Z956,(R (R Z1844 u44 44) u52 52),Z2859,Z3874⟩,⟨(R u21 Z1133 21),(R (R Z2061 u72 72) u112 112),(R (R Z3180 u58 58) u64 64),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,(R (R Z2166 u110 110) u122 122),(R Z3262 u123 123)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4092,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,(R u21 Z1462 21),(R (R Z2567 u52 52) u58 58),Z3564⟩,⟨Z736,Z1734,Z2768,Z3773⟩,⟨(R Z1011 u52 52),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z3905 u72 72)⟩⟩,⟨⟨⟨Z61,Z4020,Z61,Z61⟩,(R u57 Z1242 57),(R Z2220 u123 123),Z3321⟩,⟨⟨Z478,Z4111,Z478,Z478⟩,Z1533,Z2626,Z3610⟩,⟨Z896,Z1765,Z2803,Z3817⟩,⟨(R u21 Z1053 21),(R u37 Z1971 37),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1313 u58 58),(R u101 Z2313 101),Z3415⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,(R u96 Z1583 96),Z2681,Z3658⟩,⟨Z928,Z1808,Z2839,Z3854⟩,⟨(R u21 Z1085 21),(R u48 Z2020 48),(R u57 Z3124 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4058,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1378,Z2420,Z3508⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4155,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u37 (R u1 Z1666 1) 37),Z2697,Z3716⟩,⟨Z967,Z1861,(R (R Z2880 u52 52) u64 64),Z3879⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R (R Z3207 u110 110) u122 122),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,Z2170,(R u96 Z3294 96)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1482 85),Z2586,Z3572⟩,⟨(R (R Z749 u16 16) u47 47),Z1750,Z2777,Z3778⟩,⟨(R Z1015 u52 52),(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57),(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1265 121),Z2252,Z3327⟩,⟨⟨(R u76 Z488 76),Z4116,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1544,(R Z2641 u123 123),Z3632⟩,⟨Z901,Z1774,Z2812,Z3824⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),Z3095,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1338 u92 92) u122 122),(R u48 (R u46 Z2330 46) 48),Z3449⟩,⟨⟨(R Z533 u12 12),Z4141,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1592,Z2685,Z3665⟩,⟨Z934,Z1813,Z2849,Z3861⟩,⟨(R u85 Z1107 85),(R u48 Z2028 48),(R u121 Z3138 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4063,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2432 u79 79) u112 112),Z3517⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4159,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3722⟩,⟨Z971,Z1868,Z2886,Z3883⟩,⟨(R u85 Z1156 85),Z2086,(R (R (R Z3232 u47 47) u59 59) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,Z1215,(R (R Z2194 u44 44) u59 59),Z3301⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1506,(R Z2592 u122 122),Z3578⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,Z2792,Z3784⟩,⟨Z1031,(R u101 Z1934 101),(R u121 Z2940 121),(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u121 Z1277 121),(R u76 Z2259 76),Z3335⟩,⟨⟨(R u76 Z500 76),Z4120,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1566,(R Z2646 u123 123),Z3641⟩,⟨Z920,Z1787,Z2823,Z3828⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,(R u48 (R u46 Z2340 46) 48),Z3488⟩,⟨⟨(R u76 Z546 76),Z4146,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 Z1636 96),Z2689,Z3680⟩,⟨Z944,Z1822,Z2853,Z3866⟩,⟨(R u85 Z1112 85),Z2034,Z3155,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4081,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1398,(R u57 Z2490 57),Z3524⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,Z1712,(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨Z981,(R u101 Z1889 101),Z2898,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),(R (R Z3237 u47 47) u59 59),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
