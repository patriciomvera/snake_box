import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 16040583343) (lf 9003002017000365523092) (lf 16712130743)) (node (lf 936845489248256136) (lf 7010591510958326464662) (lf 69825498701915) (lf 141304359002337)) (node (lf 102265051635858) (lf 8523341871) (lf 7047274597) (lf 3309875)) (node (lf 819750800968704134) (lf 6241755205) (lf 13503521126143398363182) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 139653278580836) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 2040021) (lf 8523833435)) (node (lf 46732801122323) (lf 4228358203) (lf 6510338141) (lf 3260675)) (node (lf 237585) (lf 6778691653) (lf 7584161833) (lf 3260747)) (node (lf 97318121824393) (lf 7449747535) (lf 62129856946225) (lf 1490998))) (node (node (lf 11208302727) (lf 12550856883) (lf 68725987057755) (lf 68727664771132)) (node (lf 14295408773) (lf 4094124085) (lf 486445941139456068) (lf 3293463)) (node (lf 99517413531813) (lf 5302181895) (lf 62129722662989) (lf 3162467)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 1007715) (lf 126455112319016))) (node (node (lf 9731907717) (lf 9002857885867424759956) (lf 123709890977949) (lf 69827176546398)) (node (lf 118209782145171) (lf 139100906021045) (lf 495453140528414790) (lf 3309861)) (node (lf 30239321546759) (lf 57179973926980) (lf 139104127590573) (lf 3252619)) (node (lf 4228259887) (lf 132505178579089) (lf 1859795) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 62125695688745) (lf 6308945942) (lf 16577781975)) (node (lf 3422724115) (lf 9076653869361651826838) (lf 69825364451415) (lf 141304224751857)) (node (lf 33537051025429) (lf 140200551866551) (lf 62129454243881) (lf 3326271)) (node (lf 26940786663461) (lf 14027432133) (lf 132507192058063) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 1080961229026328720) (lf 6376104027) (lf 17114833147)) (node (lf 46732801122309) (lf 4228341787) (lf 15101305041) (lf 3350935)) (node (lf 158336117080080) (lf 46734412128261) (lf 128108608659625) (lf 3211601)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 508967238012370992) (lf 1867876))) (node (node (lf 13355901063) (lf 33538661834789) (lf 53332555767885) (lf 141304224653501)) (node (lf 117110136283269) (lf 68723570860061) (lf 130307766132901) (lf 3244315)) (node (lf 125906229469349) (lf 56630687948871) (lf 68726792429645) (lf 3178861)) (node (lf 7315365933) (lf 62128917192783) (lf 2023669) (lf 139649252048936))) (node (node (lf 86321394720901) (lf 1499191) (lf 139103322218701) (lf 141304358985967)) (node (lf 1237129) (lf 139100905971869) (lf 128108608413863) (lf 3227943)) (node (lf 56628540137479) (lf 647245) (lf 1135039063399170220) (lf 3309947)) (node (lf 7449468967) (lf 14295916691) (lf 16980582645) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 7583703085) (lf 14430036119) (lf 17249018101)) (node (lf 10134659219) (lf 136901614297269) (lf 140202833862875) (lf 1157564759124345056)) (node (lf 6241624093) (lf 4228358193) (lf 66528037642341) (lf 3293509)) (node (lf 468400752277372964) (lf 14832738501) (lf 132507191861423) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187603) (lf 14967087323) (lf 17114816699)) (node (lf 12147925139) (lf 12685107379) (lf 194620404039779) (lf 3195157)) (node (lf 55528357437477) (lf 125907840311429) (lf 136905372803301) (lf 3277149)) (node (lf 483373) (lf 16040730831) (lf 132507192107217) (lf 2064508))) (node (node (lf 2751537159) (lf 32988906012692) (lf 68725987057693) (lf 9445872513900345000124)) (node (lf 1252030384766599174) (lf 8389107757) (lf 8707908163813707907236) (lf 3211553)) (node (lf 125906229436549) (lf 127008023044231) (lf 13429788191944442740780) (lf 3309933)) (node (lf 12684992677) (lf 62128917192781) (lf 2007219) (lf 123157382692916))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 121510330736797) (lf 9445881521099734106334)) (node (lf 101165137297544) (lf 1135011022429913244) (lf 9076870068535266394278) (lf 3162411)) (node (lf 100617059377319) (lf 1695949) (lf 62129856897103) (lf 98965710602256)) (node (lf 11879702695) (lf 981902380739747986) (lf 16980549861) (lf 117661971955796)))) (node (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 16711950551) (lf 2056315)) (node (lf 7748434236364146507923) (lf 12416622761) (lf 140202699579599) (lf 3187075)) (node (lf 990895282651873428) (lf 4161241136) (lf 66527500738601) (lf 3293511)) (node (lf 97318121824421) (lf 15906480269) (lf 140203773255855) (lf 138548935098396))) (node (node (lf 4764803079) (lf 11289668611578937106450) (lf 14698569883) (lf 68727731888189)) (node (lf 10537312389) (lf 12550824091) (lf 59930162520133) (lf 3326229)) (node (lf 55528894341157) (lf 125358017388676) (lf 1117024664621465828) (lf 3277151)) (node (lf 1532079) (lf 13893165199) (lf 8892402629997261095088) (lf 116559507521576))) (node (node (lf 9740061023700435124228) (lf 103916265447589) (lf 105180088500219139439820828) (lf 2089087)) (node (lf 14429642899) (lf 68723570810909) (lf 1892455) (lf 3178789)) (node (lf 1368103) (lf 7047012421) (lf 139104396091597) (lf 3260783)) (node (lf 15906218125) (lf 101553901350691461298487312) (lf 2023603) (lf 136351522422836))) (node (node (lf 97316510998665) (lf 34088551759894) (lf 8265136760400524181660) (lf 9445881518900173848766)) (node (lf 1270064576834273307) (lf 4228341815) (lf 9076870067985174806694) (lf 3309867)) (node (lf 127005875314855) (lf 1679437) (lf 69826438291535) (lf 123154966773776)) (node (lf 12819226791) (lf 6174711828) (lf 16443547829) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 16040452239) (lf 1761367) (lf 17114783975)) (node (lf 936845489248239752) (lf 9076653869361651925158) (lf 53332690001999) (lf 141304358969585)) (node (lf 119859250954395) (lf 69823216705591) (lf 57731273498665) (lf 3277117)) (node (lf 1035923583082487942) (lf 7315497029) (lf 13503584177088541343790) (lf 1277980))) (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 132503030833297) (lf 2040033) (lf 8523833403)) (node (lf 29139004465157) (lf 4094124083) (lf 6510338129) (lf 3293443)) (node (lf 6509797393) (lf 5704818693) (lf 8121032745) (lf 3293515)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 62129722695761) (lf 1736788))) (node (node (lf 13355786375) (lf 12282388627) (lf 68725718605909) (lf 68726725247036)) (node (lf 14295670933) (lf 8389107771) (lf 486445941139456036) (lf 3326231)) (node (lf 95119098552453) (lf 6912925767) (lf 62129722662957) (lf 3228003)) (node (lf 7315267629) (lf 1712209) (lf 1007667) (lf 131952670539816))) (node (node (lf 11342520453) (lf 9002839869819446395028) (lf 139103053766869) (lf 69827176546366)) (node (lf 118209782145159) (lf 139100906021021) (lf 495453140528414758) (lf 3326245)) (node (lf 56628540153895) (lf 57179302821896) (lf 130307497500845) (lf 3187075)) (node (lf 7449485359) (lf 132506252353681) (lf 1859763) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 7583703087) (lf 5839044630) (lf 16577781943)) (node (lf 1812127763) (lf 9076653868811560468630) (lf 69825364418639) (lf 141304224751841)) (node (lf 51131384569883) (lf 140200551833775) (lf 8121032807) (lf 3350935)) (node (lf 22542605918217) (lf 14832771277) (lf 132507192058031) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 136355548954736) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 8255152219) (lf 16980599003)) (node (lf 10182836931262867980292) (lf 8254906427) (lf 1153045214564942032) (lf 3178761)) (node (lf 1351717) (lf 55531042021381) (lf 136905372803303) (lf 3293521)) (node (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 508966138500743216) (lf 1884262))) (node (node (lf 13356032135) (lf 29140480991253) (lf 68725987057749) (lf 139104127525053)) (node (lf 1237015) (lf 4094074925) (lf 130307497435301) (lf 3293467)) (node (lf 125905424130181) (lf 56630687883271) (lf 68726792429613) (lf 3195245)) (node (lf 11879686309) (lf 62127843434513) (lf 2056437) (lf 100067638165556))) (node (node (lf 95118293082253) (lf 34638307680295) (lf 123709890863261) (lf 141304358953199)) (node (lf 1515671) (lf 139100905906333) (lf 127008828350631) (lf 3260711)) (node (lf 10846928735012546469894) (lf 745549) (lf 1135037413527748780) (lf 3342715)) (node (lf 4228243471) (lf 14698602707) (lf 16712114405) (lf 136351656640566)))) (node (node (node (node (lf 1409359877) (lf 131956428636256) (lf 1409359877) (lf 1409359877)) (lf 3288670225) (lf 122609976533143) (lf 17249018089)) (node (lf 10403111059) (lf 12416639145) (lf 140202833862871) (lf 1157564758855909600)) (node (lf 121508719730843) (lf 516157) (lf 7584161893) (lf 3342661)) (node (lf 468396903785332744) (lf 15906480325) (lf 140203773452495) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 14832853203) (lf 16846119099)) (node (lf 14295408787) (lf 12685107355) (lf 15504023779) (lf 3227925)) (node (lf 29139809902597) (lf 125908377182341) (lf 132506789388457) (lf 3293533)) (node (lf 163831125229612) (lf 14027448463) (lf 132507192107185) (lf 2080894))) (node (node (lf 1140924421) (lf 29140413874196) (lf 68725718556749) (lf 9445872513899808129212)) (node (lf 1252047976952643590) (lf 8389107741) (lf 9003056068993060733092) (lf 3244321)) (node (lf 810742502202318980) (lf 117661570228358) (lf 139104396091621) (lf 3342701)) (node (lf 11611185293) (lf 62127843418129) (lf 2056439) (lf 125356405981236))) (node (node (lf 113811198713999) (lf 34088551858214) (lf 139103053717661) (lf 9445881521099734106302)) (node (lf 1269787) (lf 1135011022429847708) (lf 8781695141208057757862) (lf 3195179)) (node (lf 96218610196615) (lf 1794253) (lf 62129856897071) (lf 100065222246416)) (node (lf 12819243183) (lf 1744981) (lf 16980549845) (lf 123159530176596)))) (node (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (lf 132503030849705) (lf 1843415) (lf 8523849851)) (node (lf 1220629) (lf 136901614280873) (lf 1008928926708973774) (lf 3195139)) (node (lf 990895282651873420) (lf 1613893) (lf 7047258153) (lf 3162443)) (node (lf 92919941079177) (lf 1695823) (lf 1080995317645164718) (lf 139648446742556))) (node (node (lf 2617434119) (lf 12282405043) (lf 9224371956933029675162) (lf 68726792364093)) (node (lf 12147990677) (lf 16845856923) (lf 59930162520101) (lf 3211543)) (node (lf 55528894275589) (lf 1630279) (lf 1117024664621465768) (lf 3293535)) (node (lf 12483674284) (lf 16040845519) (lf 9445818464107209818288) (lf 117659019165736))) (node (node (lf 9731907719) (lf 103915996881045) (lf 105181121531399715726917660) (lf 69827243663455)) (node (lf 12282159239) (lf 68723570745373) (lf 57731273252903) (lf 3195173)) (node (lf 30239724216359) (lf 4765294601) (lf 139104396091565) (lf 3285391)) (node (lf 8707709976289488437388) (lf 132506252353743) (lf 2056419) (lf 138550545711156))) (node (node (lf 792713258540826760) (lf 105015777091751) (lf 9298154428528259072156) (lf 9408965512754617893054)) (node (lf 102814874558611) (lf 8523341883) (lf 1908841) (lf 3326251)) (node (lf 127004935774343) (lf 5436448837) (lf 69826438291503) (lf 125353990062096)) (node (lf 11745419407) (lf 5704810516) (lf 16443416757) (lf 136353669906516))))) (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 1450033) (lf 52232641372183) (lf 17114783959)) (node (lf 1204243) (lf 9076653869361651925142) (lf 69825498701911) (lf 141304358969569)) (node (lf 119859250946194) (lf 69823216672815) (lf 66528037642343) (lf 3277119)) (node (lf 1035927981531652230) (lf 7315628109) (lf 13503584176538181550126) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 136354877866086) (lf 10000375941) (lf 10000375941)) (lf 132503030800529) (lf 136354475983060) (lf 8255135803)) (node (lf 46731190509573) (lf 8254890043) (lf 6510321745) (lf 3318163)) (node (lf 794653) (lf 6778560517) (lf 132506789404901) (lf 3342667)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 508967238281003088) (lf 1753174))) (node (node (lf 11208351879) (lf 12550824083) (lf 51133398294557) (lf 141304224768237)) (node (lf 99516339626117) (lf 33539064504349) (lf 468429893160960036) (lf 3162395)) (node (lf 125905692598437) (lf 5839052807) (lf 68727060930637) (lf 3309923)) (node (lf 4094009381) (lf 6510223439) (lf 811059) (lf 136350717116456))) (node (node (lf 11342585993) (lf 9002857884217955877012) (lf 121510733455517) (lf 69827176415294)) (node (lf 963870385950048390) (lf 103915996946589) (lf 468430992672604198) (lf 3162407)) (node (lf 56627600613383) (lf 57179973926920) (lf 139104127393965) (lf 3219847)) (node (lf 4228243495) (lf 1080987069898670284) (lf 1728691) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 51682885550102) (lf 16577650871)) (node (lf 3422740499) (lf 101717107974313) (lf 12913288357932669026382) (lf 141304224686305)) (node (lf 4093878293) (lf 105015844192430) (lf 66527500754985) (lf 3178821)) (node (lf 26940786647049) (lf 15906513101) (lf 140203907735759) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 8255168603) (lf 16980598971)) (node (lf 10182981046450943836164) (lf 4501284810151336230938) (lf 1859683) (lf 3211529)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 132506789404841) (lf 3178845)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 132507192107241) (lf 1966192))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 53332555767837) (lf 9445872513900345131228)) (node (lf 47832446984211) (lf 4094074909) (lf 9003074085041039229124) (lf 3326235)) (node (lf 99517413499013) (lf 12027736550504854511622) (lf 13429734148748914294828) (lf 3244397)) (node (lf 12685025453) (lf 6510223437) (lf 2007267) (lf 116560312827956))) (node (node (lf 112710479126669) (lf 34638307680279) (lf 139103322218653) (lf 141304358887615)) (node (lf 1220745) (lf 851282596235411612) (lf 131407143297191) (lf 3309863)) (node (lf 10847144907794660253702) (lf 745551) (lf 1957999) (lf 85771570872336)) (node (lf 7449600047) (lf 14430134419) (lf 16712114389) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 7583703081) (lf 9076798001593970114710) (lf 17249018041)) (node (lf 14161207443) (lf 136901614297257) (lf 140202833862863) (lf 1157563659344281824)) (node (lf 846763051944411276) (lf 516145) (lf 62129454227497) (lf 3162439)) (node (lf 468400752277372936) (lf 13758931085) (lf 140203773452463) (lf 131951865233436))) (node (node (lf 1543577607) (lf 3691405331) (lf 14832853147) (lf 2072701)) (node (lf 99516339626131) (lf 16845873339) (lf 15436906723) (lf 3277077)) (node (lf 55528894308389) (lf 125358554316997) (lf 136904835899561) (lf 3342685)) (node (lf 1433773) (lf 14966972615) (lf 9445818464107210014928) (lf 98967321215016))) (node (node (lf 2751537157) (lf 32988905898004) (lf 51132995575837) (lf 9335178535360133824700)) (node (lf 1252047979033059334) (lf 33538661785629) (lf 9003074083391570215076) (lf 3293473)) (node (lf 1026915284316102788) (lf 126458200121478) (lf 132507057823949) (lf 3211631)) (node (lf 15906218149) (lf 7584096337) (lf 2023651) (lf 126455917625396))) (node (node (lf 95667176464518) (lf 34088551858198) (lf 139103053652125) (lf 9445881521099733975230)) (node (lf 1270046982634954770) (lf 1135011022027194524) (lf 9076843046387410583718) (lf 3244331)) (node (lf 127005338443943) (lf 1794255) (lf 69826572574799) (lf 116557896908816)) (node (lf 11879702671) (lf 51132995510293) (lf 16980549813) (lf 125358553464916)))) (node (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 2040023) (lf 8389615707)) (node (lf 29139004465171) (lf 16711622837) (lf 1843297) (lf 3227907)) (node (lf 8117414155484147122316) (lf 5704884293) (lf 8121098345) (lf 3195211)) (node (lf 128104447402149) (lf 5436465223) (lf 1144046262788145326) (lf 1376296))) (node (node (lf 4764917767) (lf 12550840499) (lf 1810525) (lf 68727664902236)) (node (lf 14295474325) (lf 9224227824150620029082) (lf 55531981545509) (lf 3227927)) (node (lf 10773348923201055662084) (lf 5839118407) (lf 1941613) (lf 3318163)) (node (lf 1417261) (lf 14966972559) (lf 9445818464106941382832) (lf 123156577386536))) (node (node (lf 92918464454791) (lf 6936804533563976614036) (lf 105181121517887267174711324) (lf 69827243532351)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 56631493189671) (lf 3227941)) (node (lf 25841275035655) (lf 5436399625) (lf 132507057627309) (lf 3309935)) (node (lf 1433647) (lf 132505178595473) (lf 2056403) (lf 139650057355316))) (node (node (lf 936828446616682632) (lf 135802102669479) (lf 1826911) (lf 141304359002361)) (node (lf 120407060603027) (lf 4228309039) (lf 62129454243941) (lf 3227955)) (node (lf 127005875364007) (lf 6241787981) (lf 69826438094895) (lf 126453501706256)) (node (lf 16040452263) (lf 50583239688212) (lf 17114800375) (lf 138552693194836))))) (node (node (node (node (node (lf 141838207991812) (lf 131955757547606) (lf 141838207991812) (lf 141838207991812)) (lf 3288719401) (lf 6308945990) (lf 17114783927)) (node (lf 1543675923) (lf 9076626847213796245654) (lf 69825498701903) (lf 141304358904033)) (node (lf 1286173) (lf 11732696719070832541742) (lf 7584161895) (lf 3309887)) (node (lf 1384489) (lf 3984911095072614285324) (lf 140203907735783) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328744) (lf 1794139) (lf 13946306041455445753914)) (node (lf 46732801187861) (lf 4228341811) (lf 53332622934096) (lf 3326211)) (node (lf 794641) (lf 55531042086981) (lf 136904835916005) (lf 3178833)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 508967238281003056) (lf 1835104))) (node (node (lf 11208417415) (lf 1482805) (lf 68725718605853) (lf 141304224768221)) (node (lf 117110136348821) (lf 68723570860085) (lf 486445941139210276) (lf 3195163)) (node (lf 99517145063557) (lf 6912794631) (lf 68727060930605) (lf 3342691)) (node (lf 7315234853) (lf 7583965263) (lf 8188084274) (lf 138549740404776))) (node (node (lf 1155085) (lf 9002857885867424645268) (lf 139103053766813) (lf 69826371108926)) (node (lf 1237141) (lf 139100905971885) (lf 495453140528185382) (lf 3211559)) (node (lf 56628540203047) (lf 57179973910536) (lf 1080994217999302828) (lf 3277179)) (node (lf 3154436111) (lf 14698586323) (lf 9224480056518695862450) (lf 126456051843126)))) (node (node (node (node (lf 9798992004) (lf 125359358771296) (lf 9798992004) (lf 9798992004)) (lf 62125695672361) (lf 14967038151) (lf 2039929)) (node (lf 225194276496244755) (lf 12416639157) (lf 12913288357382577635406) (lf 141303956250849)) (node (lf 6241361941) (lf 139650796044462) (lf 7047274537) (lf 3227973)) (node (lf 216195324652584968) (lf 14027432077) (lf 140203907735727) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 139654083887216) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 549490837760466970) (lf 17114816731)) (node (lf 10537312403) (lf 12819341499) (lf 6913040483) (lf 3178773)) (node (lf 24741763391493) (lf 125908377247941) (lf 136904835915945) (lf 3244381)) (node (lf 385069) (lf 14966989007) (lf 141303419363565) (lf 2031736))) (node (node (lf 1122313) (lf 32988906012708) (lf 68725987057741) (lf 9445872513900345131196)) (node (lf 47832446984199) (lf 8389107765) (lf 9003074085041039229092) (lf 3178785)) (node (lf 125906229502117) (lf 127008023109831) (lf 13429788193594314162220) (lf 3260781)) (node (lf 15906250925) (lf 7583965261) (lf 2007251) (lf 117659824472116))) (node (node (lf 95118293049477) (lf 30239992635415) (lf 139103053717709) (lf 140203773386943)) (node (lf 1515657) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 3326247)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 69826572574823) (lf 1179664)) (node (lf 4058562945784431820814) (lf 14698569875) (lf 16712114357) (lf 139650191573046)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 7583703057) (lf 1761493) (lf 9445854497302812360888)) (node (lf 14161240211) (lf 16711622839) (lf 140202699612375) (lf 3162371)) (node (lf 990878240020267148) (lf 499761) (lf 8121032805) (lf 3211591)) (node (lf 468400752277356552) (lf 15906611405) (lf 131407143362735) (lf 136349911810076))) (node (node (lf 2617319431) (lf 3959840787) (lf 14967070875) (lf 68727732019293)) (node (lf 117110136283283) (lf 12819325083) (lf 1876069) (lf 3293461)) (node (lf 55528088969221) (lf 116561924366468) (lf 136905372803241) (lf 3211615)) (node (lf 1532077) (lf 16040714439) (lf 9445818464107210014896) (lf 100066832859176))) (node (node (lf 2751602697) (lf 101716973740197) (lf 68725718556701) (lf 9445872510601273245884)) (node (lf 12282159251) (lf 68723570810925) (lf 9003074085041038983332) (lf 3326241)) (node (lf 1026919682631049348) (lf 5436399685) (lf 132507057823917) (lf 3244399)) (node (lf 15906349229) (lf 7583965201) (lf 2023635) (lf 131953475846196))) (node (node (lf 113261375774854) (lf 30239925518358) (lf 9298167940976811344076) (lf 9445881521099197104318)) (node (lf 1270064574820999186) (lf 1564735) (lf 9076870068535266164902) (lf 3260715)) (node (lf 100616656707719) (lf 14631420108) (lf 69826572574767) (lf 117657408552976)) (node (lf 16040468655) (lf 6174711876) (lf 16443547861) (lf 126458065109076)))) (node (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 1843413) (lf 8389615675)) (node (lf 46731190509587) (lf 16711622825) (lf 53332690051153) (lf 3252619)) (node (lf 990895282651824268) (lf 6778626117) (lf 66528037642281) (lf 3244363)) (node (lf 101716705222823) (lf 6376005711) (lf 1974385) (lf 1474612))) (node (node (lf 4765048839) (lf 12148170899) (lf 53332555817045) (lf 68727664902204)) (node (lf 12147925125) (lf 1548349) (lf 59930162274341) (lf 3277079)) (node (lf 10773348927599370608644) (lf 6912860231) (lf 68727060930661) (lf 3342687)) (node (lf 3288703013) (lf 16040714383) (lf 9445818463007429755056) (lf 125355600674856))) (node (node (lf 11342520455) (lf 9002857885867424759972) (lf 139103322218715) (lf 69826438225983)) (node (lf 14429905047) (lf 103916399665309) (lf 61029808136231) (lf 3260709)) (node (lf 56628003282983) (lf 5436383241) (lf 139104127590605) (lf 3342703)) (node (lf 3288719399) (lf 132506252353741) (lf 2056371) (lf 116560447045686))) (node (node (lf 936845489248256140) (lf 100617327796375) (lf 53332690034775) (lf 141304359002353)) (node (lf 120409073885339) (lf 8523341879) (lf 66527500755045) (lf 3277107)) (node (lf 127005875298439) (lf 7315529805) (lf 13503584177088541540430) (lf 138548129792016)) (node (lf 12819226767) (lf 14832804037) (lf 16712130791) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a41ac343080d 0xa2241bc3490906 0x99a140c2810bb2 0xa1212ec25d0ba2) (w 0x51c12e42898476 0x186c3324839818a 0x7440e981149077 0xc8428984c6907b)) (q (w 0x172c329483f8a7e 0xd0c20646538cae 0x19cc0fe828a8caf 0xb8c17581bb0616) (w 0x173426b48418ca6 0x56c13944d189a2 0x1bd409e81b3060a 0x1a7434c869f0db2))) (q (q (w 0x13c226bc0070d2e 0x198a421c5d90bc6 0x177433848458ade 0xacc08248478bae) (w 0x9d2424c117023e 0x2136332884b8b86 0x1932427c22d04e9 0x214e2f988518c52)) (q (w 0x215605880bf001d 0x61242bc61b0c81 0x1baa42cc1f904f6 0x19f442846eb8eb6) (w 0x1f643ed87dd0bd2 0x1f6c2a987d290a3 0x174c326485b8fae 0x217e25784e090bb)))) (q (q (q (w 0x1d3a430c7650e39 0x18a4328474f8eb6 0xa6414e87c490c7 0x18a417386508f8b) (w 0x14142d448658d02 0x1ed414f87d890cf 0x18a432747c58f8a 0x21ae17f866490d3)) (q (w 0x203a436c68110c5 0x1d94363486f89fe 0x21c60a081ba8d8f 0x21ce3c380c30f15) (w 0x9ca43ac5d904c1 0x19520f3c1eb03ce 0x8b412941eb8732 0x17bc2f487da90ef))) (q (q (w 0x21ee2a9865290f3 0x193a352c6a50d81 0x1cf439146c18bbe 0x21f60d9836f0df2) (w 0x2dc43fc23f04c1 0xe9e1d384069103 0x1bea441c14104b9 0xa1237dc1b30d52)) (q (w 0x5dc14048858c0e 0x22262e284c4910f 0x222e17485f50ca1 0x1f3235ec7610d79) (w 0x1f3643980bb017a 0x1f2a439c5d1050d 0x1eda446c7b50526 0x22364468299051e))))) (q (q (q (q (w 0x344361c6a90d85 0x22460e581ba911f 0x224e23a85590ca5 0x22560bc860b09ed) (w 0x6ea44bc2e904c1 0x19f430b48998612 0xa6c30b489b8bfa 0x227e29e8652913b)) (q (w 0x1942450c6210cc9 0x181c14348a3887a 0x1be637c81b2914b 0x1932453c46d1115) (w 0x10ea420c8410ba2 0xa1a07ec3ef01fa 0x17d444b43ef8c1a 0x35c00748978476))) (q (q (w 0x1902455c0db1153 0x16e434848ad88a2 0x4943c648af8ad6 0xa5c14e87ca9163) (w 0x22d617f82729167 0x2e4057c0af001d 0x22e609a824e916f 0x22ee1b788610ea9)) (q (w 0x4ac0c848bd8b02 0x22d42e1886a917f 0x18a433848c1890a 0x1bd43b0869c9187) (w 0x7542b448c5800e 0x6b2463c4cd09a6 0x23262b481cf03aa 0x232e17082e70375)))) (q (q (q (w 0x14f431f48cd84c2 0x23464388262919f 0x93a469c333118d 0x170426148d5845a) (w 0x236611d826291af 0x20246dc485080d 0x157c26748dd809e 0x23862e2827291bf)) (q (w 0x6ea471c22d04e5 0x1da472c2e305d6 0x4d4262407783f6 0x1a9e35486a691cf) (w 0x6ea354c23f0131 0x9042f348e983a2 0xfdc18d84cc91d7 0x2d605a887e91db))) (q (q (w 0x64243fc839001e 0x23c628a88ef826a 0x20fa479c2410375 0x186c31e48f5826a) (w 0x23e617f88e291ef 0xfe247dc62b0bcd 0x131247ec44d014e 0x94247fc1350a36)) (q (w 0x15741bb4901859e 0x240e2de85b7075a 0x24162de81cf0b69 0x185c2e5840f0ce1) (w 0x103e2078678920f 0x15ae2da89050ad5 0x24260f8819f0301 0x89a485c6310375)))))) (q (q (q (q (q (w 0xf541b2419f833e 0x151c31f490d8a42 0x18fa488c2cf121f 0xc841fb49138b42) (w 0x22762f7889c922b 0x245e267853d0c79 0x1a7e34f869d000d 0x133248bc5eb122d)) (q (w 0x245c40149198bd6 0x1f4a48bc12b026a 0x1bec3af491b8642 0x247e19087e4923b) (w 0xa12490c3830c79 0xff2491c17d11e6 0x8ec12f49258136 0x24a611f800e924f))) (q (q (w 0x198a495c1750375 0x23140d9492d85ee 0x24be0a78926918b 0x6ca46cc29111b1) (w 0x170426046f58dea 0x24ce28d881a9263 0x6ea49ac71f06dd 0x24a249bc2e505be)) (q (w 0x24a61338261028e 0x23462ef82b511a1 0x24e6190851306c1 0x24ee33e86831059) (w 0x24ec4198689105d 0x24f60db830c9277 0xcda49fc563099d 0x8544784941805e)))) (q (q (q (w 0x251601582609287 0x249a4a3c1d104c1 0xa4414449498522 0x25362b084ce9297) (w 0x19924a7c31b07f5 0x254e45a89518b86 0x1a4aac44907ed 0x21fa34bc6990d2e)) (q (w 0x4d440f46998536 0x179a43fc5eb10f2 0x32c2064957812a 0x256e18d83f692b3) (w 0x1e224aec6290ce5 0xbec48e495f889a 0x198433281ed0b02 0x258e116827692c3))) (q (q (w 0x25960dd864511d5 0x5d414d88cb1251 0x8ec46649678bd2 0x54445748cd8302) (w 0x177c11f867b001e 0x17bc30b826104ba 0x5d449b8698915f 0xb3c31f46998bde)) (q (w 0x25ae035807e92d3 0x9444b6c5c30c81 0x1b163b186c492df 0x1f224b8c22300fd) (w 0xf924b9c7bb090a 0x25d603d808100da 0x25d44bbc1250f0d 0x243402780570ee2))))) (q (q (q (q (w 0x1f7446087cf069e 0x1a2433e81fb0fae 0x1f1448487db0302 0xa5c459829d053e) (w 0x12c19d860f02b2 0x236c3ee4771893a 0xcec3ed87cf0cfa 0x2043b94979883a)) (q (w 0x1edc486804f00ae 0x1e024bdc8c10fd2 0x243402780570102 0x25ee4bd893b0f92) (w 0x13c02b80810eed 0x25ec3dd8807121a 0x5f433e8689083a 0x5644b388cd03e2))) (q (q (w 0xd4c1dc83ad0676 0x23360258855083a 0x13c02b80810efd 0x6043e381f1121a) (w 0x25ee092879892cf 0x12c19d89670d32 0x1a64460893a8d33 0xfc234cc1590fda)) (q (w 0xad414485e701ae 0x9840e881bb055e 0x1a6411d817d11b2 0x25e442a88cd1016) (w 0xd4c1ba83ad0772 0x12c2ff8771083a 0x1a66210887909d6 0xed446188c10fb9)))) (q (q (q (w 0xa741a987db0f9e 0x1a6430b841d1166 0x13a402585ff02b2 0xfe234cc87909da) (w 0x23f43cc4771889a 0xaec3fe84770232 0x21e624e862d056a 0x19c440588db1065)) (q (w 0x202e2e586110bd2 0x1c466c0511219 0x1d843a4869d0a9e 0x1c6c38f81c90ec6) (w 0x11242e2836f049e 0x131c05080a9087e 0x146c1fd83f711fe 0x1f1c40f887f0642))) (q (q (w 0x1a762f485eb0ffa 0x1c7e190851b06c1 0x259243fc06100f9 0x2c267894d07e2) (w 0xcd619a8337005e 0x90400583f10bcd 0x19142b081bb02a6 0x1e42322c4cd09a6)) (q (w 0xf5438f493b91fa 0x1c7e47e87850f2a 0x1ddc4b2c0571219 0x24ea4b3c7bb100e) (w 0x6ec037871f8e3e 0x3c413f85e710f2 0x7e14b801f004a 0x191c2f382410209))))))) (q (q (q (q (q (q (w 0x239445b8115023e 0xfc400f871f0096 0xcd432286890016 0xe6c34e87b106e2) (w 0x12c1a983750676 0x91c0bc817d083a 0x17fc27484eb0d32 0x9607d830e803f)) (q (w 0x13c3d6890d0f39 0x22ac38f88b701e2 0x1a2419a8645003e 0xdc40be82470f62) (w 0xd4c1cd869d06ea 0x5e4275841d0096 0x13a42ff833b0d32 0x23c43fa401f852e))) (q (q (w 0xcd43fc8645042a 0x7c3fe87b90d12 0xdc41ba839b0d3a 0xcec0ac841d06a6) (w 0x5e40be82470096 0x17fc27484eb0d32 0xd4c1da880a803f 0x17fc00f8617083a)) (q (w 0x13b4274804b0676 0x17a43d8401f852e 0x7e210801e80df 0x1e940ac88c10f41) (w 0x9fe20e801f01f7 0x1eca19ac6890b79 0x25943c046458cfa 0x1f2419a8081105e)))) (q (q (q (w 0x230c14f890901de 0xee413f86450c2e 0x10741a983b5075a 0x13a4025833b0bfe) (w 0x1bc3d8801f09da 0x1be0538250803f 0x1e9213fc1591181 0xcec46d8335883a)) (q (w 0x1a6621087a28c8f 0xae615d82b90bcd 0x129a15dc6470f65 0x218439b464787aa) (w 0x21fa247c48f06de 0xacc177469d80d2 0x47c08b81cd0567 0x18444ab407f80fe))) (q (q (w 0x6ec48580f1048a 0x1a0c0f88079033e 0x1ea447a879c80f3 0x246403c808100ca) (w 0xcdc03f806b0ad2 0x18d445b869d001e 0x1e0c1f98683048e 0x18c0074079824a)) (q (w 0x11dc03c876e80ff 0xdc41ba83ad0772 0x18d424e804b06a6 0x13ac15d812707e6) (w 0x1eb400f85ff09d2 0x102a03cc2bb0d06 0x1e434c419f8196 0xbca03cc79f083a))))) (q (q (q (q (w 0x8fc03f424583a2 0x1dd215dc263035a 0x1fe44b2890d11ba 0x1f7c46087ff0d06) (w 0x7c40ba817d0f72 0x4943c5471f82b2 0xcec38f89370eeb 0x12c1a983b9075a)) (q (w 0x1e4210841d0fe2 0x7c40fc88ae8e3f 0x8ec0078181029a 0x24a412e8261047e) (w 0x14f4321414d8bde 0x19ec34885b90f03 0x1ee615f86350bbe 0x202e403883f1005))) (q (q (w 0xfc42f386190c81 0x21862f7844b0842 0xcdc0aa87811231 0x1ee413188610016) (w 0x6d40f881f902ea 0xdd42f7842109d6 0x53438f844b057e 0xd4c1b883b5075a)) (q (w 0x185403c8855083a 0x13a4276849d0c6a 0x1c7e00f85ff0096 0x179c491809507e1) (w 0x7440dd82b5055e 0x13ac2ff823b11b2 0x4943cd40958bde 0x1a0c45888db0f73)))) (q (q (q (w 0x7440e682ba90c3 0x1a4433d82af0376 0x2540c088d110c2 0xeb40a6871f126e) (w 0xd4c1b88375076a 0x108403c88550bde 0xcec2ff841d0c2a 0x127427684e90096)) (q (w 0xbd203cc01f0c6a 0x1eca04ac2f1036e 0xd4c1da867101f6 0xa7c30b85cb083a) (w 0x13a402585ff0302 0x1eea07dc07909da 0x236c3e7880b122e 0x112c20e833b0c36))) (q (q (w 0x20bc47a87c8829b 0x5360a687dd1042 0xeb4338856b0f46 0x10741a98371076a) (w 0x185c2e585eb0bde 0x17fc0bc82970842 0x13b427584e90096 0xaee03c801f0c6a)) (q (w 0x1214178c61b10d5 0x108413f87de85eb 0x9fc20e87f084ff 0xed41a9427f8842) (w 0x103e20786790ad7 0x9fe210827f0ffd 0x3bc04088db12cd 0x17bc0a64615883a)))))) (q (q (q (q (q (w 0x16f430a86170bd6 0x17fc20e8353075a 0x103c13f81fb0676 0x7c40ba804b03f2) (w 0x13b403c82bb01f6 0x7c2ff84e909d6 0x3ec0fc840f0f66 0x12c2ff80790576)) (q (w 0x108c40b401f89da 0x172c2b5867080f3 0x60207dc617120e 0x7e407d8297053e) (w 0x3ee0258079081e 0x5362f782910c2d 0x13b427485ff01f5 0x7c03c40fb803e))) (q (q (w 0x9fe1eb85aa80f3 0x1e4342801f0f4d 0x115c48a407981f6 0x94c2e284c281f7) (w 0x103e22b83f88577 0xe342db44e9814e 0x72c12f44eb8b7a 0x18560e7864f0bbe)) (q (w 0x185a342c56f0cc1 0x1c7e2ff852b0d1e 0x1eee0da81b7061d 0x17fc29384b309e9) (w 0x202e2ca81ba8f9f 0x215611d89451291 0x1352430c32107f5 0x115c32048798636)))) (q (q (q (w 0x8f40aa825e915f 0x12c14348d1836e 0x4ac12e48dd8092 0x241e1db859c91e3) (w 0x24262bc857b10f9 0xfea486c53d0c9d 0x36c0c149179236 0x24a6141828503e2)) (q (w 0x13e249dc53f0c7d 0x255e2b689458676 0x9124b2c53f098d 0x9161318261055e) (w 0xd9a4b3c0bb04b9 0x25f602b897987ae 0x26c32885df04c1 0x25fe1fb83fb087a))) (q (q (w 0x4ac2ef890d098d 0xa0a133c26704c2 0x26c478490d82fa 0x260e2a9864e9303) (w 0x26163fc856f0fed 0x22424c3c3430815 0x10c27a489183e6 0x262e20787829313)) (q (w 0x26362e685e304bd 0x263e2e685e304c5 0xd9a353c6a7000d 0x146440d499180ae) (w 0x5fc14349938a3e 0x265e1a184e6932b 0x2262187c2af061d 0x54413148998616))))) (q (q (q (q (w 0x7f414149998bf2 0x18a418586731337 0x7e4143499d8c0e 0x6ec4cfc23b0512) (w 0x138a4d0c5d30c5a 0x182c48649a3895e 0x26963058288921b 0xc3e144899f061d)) (q (w 0x3924a3c94704c5 0xa02072c00b0012 0x23c24d3c15905ee 0x15b433d48f1857e) (w 0x26ae17b82829353 0x47a4d6c8990511 0x12bc27249af804e 0x19524d9c3431363))) (q (q (w 0xc3c13049b58c32 0x181c4d6430f8476 0x26de2b78996935b 0x26e611d899d1195) (w 0x13ba4ddc6190bcd 0x186c33149bd8966 0x1fb41698788937f 0x19d42c7890a9383)) (q (w 0xb4c3c949c38cf2 0x176c26a49c5904e 0x174c33c49c78c9a 0xc8440f46778cee) (w 0x9c0e981548cf3 0x1de02280769393 0x252a4a4c5ef1291 0x17bc46c494b8c02)))) (q (q (q (w 0x536300814c91b3 0x237a432c5f510c9 0x17c44a648df8be2 0x21561488854929b) (w 0x271a4d9c5011365 0xb9c30a49c78be2 0x248e30589228c2b 0x234a1d3c48b074d)) (q (w 0x141c4db48d38bee 0x21063148840936f 0x99a4bfc5f512fd 0x1a8c00342678bea) (w 0x1a6e34d80068d47 0x6ca003c6a1000d 0x1bcc0d946a18de2 0x6ce37b81b28de3))) (q (q (w 0x8e2379c6fd0471 0x1c0411c46f78dfe 0x1bf638d836e8473 0xdba37fc71d06dd) (w 0x1c8c1b747018e42 0xdbe392836e8e37 0x12c238ec7430961 0x1d1425847218e8e)) (q (w 0x12c63a084b08e47 0x189a392c7670c4d 0x1da431347418ed6 0x1b963b186e48c4f) (w 0x1a8238ac7630e29 0x1d8c37e46a18ec6 0x12c63b184b08dfb 0x1b6a358c7650d61)))))))) (q (q (q (q (q (q (q (w 0x1d943a546db8eca 0x1a6e3b2869a8e87 0x1bfa378c7650de1 0x1d8435946ff8eca) (w 0x1b763b086dc8d67 0x1c3a374c7610dd1 0x1d84379470f8ec2 0x1c763b0871c8de7)) (q (w 0x1d6236fc75b0dbd 0x1d6c00347458eb6 0x6ce3ad81b2800f 0x1ada380c75b0e01) (w 0x1cf436546b78e7a 0x1b5639e86d48d97 0x1c62388c73d0e21 0x1cf439547198e7a))) (q (q (w 0x1cce39e87328e57 0x1a8a39dc73d0e75 0x1cf438d46a38e7a 0x1c2638587088e37) (w 0x1b32371c70b0dc5 0x1c2c37746cd8e16 0x1ae638586b88ddf 0x215236bc70b0dad)) (q (w 0x17d430a470b8bde 0x1cf649182808c2b 0x21023a3c52112f9 0x4d415d474b8c0e) (w 0x190c29e84d48577 0x1d6e09a84c68eb3 0x1d8609a8889049d 0x1d8e16682cf0f31)))) (q (q (q (w 0x1d96118822f1189 0x1d9e12a82510266 0x5e43b4c60b09e9 0x18b411082ec8ed7) (w 0x154c329864d0b7e 0xbca420c5330be2 0x98c267823d0aae 0x5242fc898f04ba)) (q (w 0xf7c2da48558a66 0x12541bb49238aaa 0x75c328497d8922 0x8a60f982289397) (w 0x22124e6c22d04a1 0x29c1fd49cf9132 0x85c29f827e93a3 0x27561a187d493a7))) (q (q (w 0x14b44ebc5870b6d 0x19d4100830c93b3 0x20824edc6291186 0x51c13149dd8642) (w 0x20824efc5f50476 0x145c3d449e18a2e 0x279628b87e493c7 0x22e213fc51d04fd)) (q (w 0x21aa4f3c93b0b86 0x7fc03d49e98c46 0xac12f49eb83e6 0x47a468c8d1047a) (w 0x18f24f6c25d1392 0xd9a4f7c4c30b82 0x59446249f187aa 0x18a433a49f382be))))) (q (q (q (q (w 0xac0ea815493eb 0x19442ef825f04c2 0x2344130402b8ca6 0x120445048d1847a) (w 0xf241e8836e93ef 0x22e04580f687a3 0x6524fcc1631345 0x1d442a849fb84e2)) (q (w 0x12841fc49fd8e36 0x280611a827493ff 0x280e28f85151039 0x27d2502c43f07ed) (w 0x10f444f4a078c0a 0x28263168650913f 0xb7616e81b30e05 0x1942381c16309c9))) (q (q (w 0x15bc2704a0b872e 0x170c1394a0d895e 0x28460b08276941f 0x1302509c43d07f1) (w 0x186c49d4a158a7e 0xe540148338942f 0x17ec063811f0802 0x286e30f86409433)) (q (w 0x78c33142c98592 0x78c3334a1d83c2 0x1d242a74a1f83c2 0x283c50e4a218dfa) (w 0x131a507c1e103be 0x1bf43934a238036 0x28960e1854e8e4f 0x230a513c67f1185)))) (q (q (q (w 0x19fc5034a298b0e 0x28b62e284e49457 0xfda517c1c10c85 0xb0c50d4a31864e) (w 0x28d601e84e49467 0x28de0f181df1345 0x138251cc4af0985 0xec51a4a3b8752)) (q (w 0x28f617b8272946b 0x130251fc5870b79 0x4dc5114a41895e 0xe041c284c69447) (w 0x9942ef86509487 0x291e37d8752948b 0x188c3324a49944a 0x1302526c2fb1497))) (q (q (w 0x17d45224a4f870a 0x294633f87ac948b 0x131a529c53d0c99 0x12ec2e34a558a96) (w 0x24c431f4a578c6e 0x296e017800e94b3 0x64a52ec63b098d 0x70c5174a5f8032)) (q (w 0x19ec2c38694945f 0xbdc3324a618cea 0x299609584c694c7 0x198a533c37b07ed) (w 0x11cc3c14a698c46 0x29b62c688c294d7 0x17d4173855b10d1 0x24b62b6892c94df)))))) (q (q (q (q (q (w 0x1dfe3b684730efd 0x17d4538c67f10c5 0x1c6c3a8854c94e7 0x160253bc1c914eb) (w 0xb444624a798ebe 0x29f630e864094f7 0x29fe103820d0df1 0x2a062c5817d09e1)) (q (w 0xc1a541c67f14dd 0x226433a47058e0a 0x29be314867f14de 0x10ba542ca4d10f9) (w 0x18b432a41098212 0x27e41d284e4950f 0x27e60b184af0a06 0x193a544c56d0cc1))) (q (q (w 0x1c2c0aa4a8b8c5a 0x2a3614885ef124e 0xd8a547c58b09ed 0x5740ca4a918636) (w 0x121c240871a9527 0x121c2408934952b 0x2a661748a44952f 0x2a6e34482e91125)) (q (w 0x24ca54ec67d10d1 0x10f41fb49338a42 0x2a863148651153f 0x19ea551c53f0b55) (w 0x177c1314aa5876e 0x2aa622587ec954f 0x18f2555c44b07ed 0xbfc4264aad8c3a)))) (q (q (q (w 0x13bc0fe8180909b 0x58c0c84aaf89ea 0x2ace100859a9563 0x1e2255aca0b1539) (w 0x2ade21e844d1116 0x47a55cc61b0cc1 0x11bc4294abb80da 0x26e45464abd8ab2)) (q (w 0x24dc1304a8d8522 0x7544a44abf818e 0x18a44dc8a8d0c9e 0x252614885ef0cfa) (w 0x2a364e485e504c9 0x28ea560c3b10b39 0x15242604a3b867e 0xe4c19c4ac3863e))) (q (q (w 0x2b1e0c281a6958b 0x2b2617e816704e5 0x1382565c16904ed 0x160a566c3a1073a) (w 0x4ac1314acf8eaa 0x13bc03c84f095a3 0xd4a03cc5fd0cb2 0x104e02483b50826)) (q (w 0x2b4e00386bf01a1 0x98256ac0cf02d9 0x15bc2d24ad78176 0x2b6e303895c95b3) (w 0x193256ec68d0c99 0x182c4ca4adf8aa6 0x2b8629f8a58932b 0x2b824c4c0411311))))) (q (q (q (q (w 0x14f42604ae1859e 0x2b962b7866695c7 0x134a573c50b0f81 0x251c0aa4ae9931e) (w 0x188c43e4aeb84c6 0x199c33283a50aee 0x17ec1304aed880e 0x155c0a784ce95df)) (q (w 0x2bce28e87c295e3 0x185a57ac5ff0c2d 0x13c257bc5ff0a56 0x133a00fc4ef003e) (w 0xd0c46d4af98966 0x2bf6298861695f7 0x1840784aff8d06 0x12cc48c4b018172))) (q (q (w 0x8044cd4b038a4e 0x1f3e0bf87ce9337 0x60a57ec68915f9 0x12cc00f4047808e) (w 0x185a0c1c5ff0a4e 0x2882582c5ff0a4e 0xe9c1d54b07838e 0xeae2ba833d074f)) (q (w 0x17ac2a9885d15f9 0x19d44cd890a90bb 0x1312584c8990cee 0x26c4a34b0b8642) (w 0x24be172892e961b 0xfe2587c0c51331 0x12cc2f34b118852 0xb3c4f34b138bd6)))) (q (q (q (w 0x2c560eb82f293cf 0x974130823f14b5 0x244c3314b178802 0x2c662b681829227) (w 0x1a3458dc3e30955 0xa640a4825c963b 0x180c2c38670963f 0x2c8e30d85c69643)) (q (w 0x1952592c4cb0801 0x982593c5f308e6 0x2bfa594c5ef053a 0xb3c49d4aff8bd6) (w 0x2cb617f86629657 0x133a597c2ff1089 0xcdc2694b318aa6 0x2cd617f82749667))) (q (q (w 0x10841f84b37845a 0x2cee12c84ce9673 0x2ace3388ab30ce9 0x58c4604b3d8bfa) (w 0x2cfe04d82509183 0x2b7a5a0c2cd04a1 0x8b42e34adf8be2 0x8fc1f680989687)) (q (w 0x2a2a06cc0d90162 0x7cc2dd4a8b8aa6 0x2d1e0ec8568968b 0x260a5a4c4b309a5) (w 0xbfc18c49838be2 0x1244317843a9697 0x243e168890e969b 0x16a25a7c1d70ad1))))))) (q (q (q (q (q (q (w 0xb3c3214b51842a 0x2d56167824e96a7 0x2d5e1f0806d0105 0x260a5acc2e910f5) (w 0x13425adc62905d2 0x17ac57e4b5d8256 0x2d7e29e85aa95fb 0xbdc18c4b618caa)) (q (w 0x2d9604d80f096c7 0x19325b3c68d10f5 0x17c431485530cfe 0x130421e8a5296d3) (w 0x17a4344861694a7 0x2db60bc828696d7 0x2dbe06185fb04c5 0x19525b8c52b16d5))) (q (q (w 0x17e41314b73887a 0x2c41314b758476 0x29b25bbc5f90292 0x1ba40b74a6d892a) (w 0x2dee0e9815296f3 0x1cae1ec872b0dd9 0x2dd25bec28d04c1 0x23125bfc28d0292)) (q (w 0x2b2413b82f9010e 0x12843324b8184e6 0x2e0e17f861b10ae 0x2e160a4823d04bd) (w 0x23942c5821b0b6d 0x86c0d54b878ca6 0x182c1414b8982ea 0x2e3630184ee9717)))) (q (q (q (w 0x2e3e1c2842906dd 0x13da475c60b11d5 0x21f25c8c5870c06 0x54a5c9c303060a) (w 0x24640e88b95805e 0x21ec32685db099e 0x5aa5cbc6890aa6 0x2e6627084e503d2)) (q (w 0x1dba5cdc4b30ed5 0x23945434b9d824e 0x2a43534b9f8376 0x2dc3544ba18142) (w 0x147441143e987d2 0x226456d46a98a16 0x75c15781ba95b7 0x9425d1c6510c9a))) (q (q (w 0xb6445647658eca 0xb5c32048ad8c36 0x8c400e8ad2974b 0xfd41288255045a) (w 0x2e6e2948b9a974f 0x1b740678a110279 0x2ea637c86f50d46 0x166a5d5c1c70c85)) (q (w 0x93a5d6c203077e 0x102a5d7c2d71756 0x2ec60678277007e 0x68a5d9c4850811) (w 0x2c341fc4bb5839a 0x2ede29f84c2961b 0x277e14680bf13bd 0x25325b9cb7307ed))))) (q (q (q (q (w 0x180c4ae4bb9829e 0xe0c1b04bbb8b0e 0x14dc3418616977b 0x2f061c98336977f) (w 0x2f0e33d85dd0829 0x2f1630d84850cc1 0x18fa5e3c44b07f1 0x5d45474bc98a9a)) (q (w 0x2f2e1ab84a6951f 0x13c45e6c3b706a5 0x36c02f80f0979f 0x2f4e5e7876a97a3) (w 0x159a5eac58700f1 0x10925ebc39903b2 0x185a5ecc3f30806 0x171a5edc601052e))) (q (q (w 0x173403c4bdd8c42 0x1a0c29585870c2e 0x2f562958bd497bf 0x2b6a44fc2bf113d) (w 0x194a5f0c55b0b0e 0xe645a34be38ab6 0x2a762f48a9c968f 0x2f7a5ddc67f1775)) (q (w 0x13fc4d84bdf8c06 0x268e27f89a29363 0x24ba00fc5ff003d 0x17c4545492f8bf2) (w 0x2c4e2ff8b129517 0x2d6a42ec68910b9 0x14b45c44b5b8cfe 0x2e162fc8b849713)))) (q (q (q (w 0x2a3a5bbc29916ed 0xa4c5e84a8f8a5a 0x283627e8a0c97a3 0x28e24e9c51313a5) (w 0x114c5184a3989fe 0x2ad63148ab497cb 0x2afa537c60714dd 0x17d40154abf8bf6)) (q (w 0x2c5e2fd8b168057 0x2e5a50ac5111429 0x122c1d54b978bd6 0x2c263038b088757) (w 0x2e1a530c60314c1 0x19f45504b878a5a 0x13cc2ea84f69543 0x13de2fe8afe89e7))) (q (q (w 0x2ad257fc23f16ed 0xdf45334ab58cfa 0x2dde2988b9694cf 0x2a821d5c3c70755) (w 0x13fc3be43c78bd2 0x4d443b4aa18ef6 0x10fc224836e972f 0x239e25788e697cf)) (q (w 0x2c925acc46d16b1 0x19443298a450bba 0x2c9606382e908e6 0x1774200802f1589) (w 0xba44458a450ca6 0x2fa62f98473018e 0x239a573c52315cd 0x227c3ad4beb89fe)))))) (q (q (q (q (q (w 0x145c44fc761122a 0x2f5e5eb811e97db 0x28d44624bef8ca6 0x93c0f082a1010e) (w 0x238c13b819104a6 0x93a5f8c163045a 0x8b45f881910382 0x4c1294bf182c6)) (q (w 0x171a5f8c22d17e2 0x33413686a70e42 0x102441d83450686 0xfdc1908323080e) (w 0x2fd609d825297e7 0x2c6a5fbc6811185 0xa5430b4b1b8d0e 0x284c3264bf98c02))) (q (q (w 0x2ff60b1827697f7 0x2ffe31584671115 0x194a600c53716d5 0xe444a04c038726) (w 0x1334603c4cf180b 0x2f9a604c55310ba 0x2454605c3fb1742 0x303e29b8bf8981b)) (q (w 0x304615082a304e5 0x1382470c8e109c5 0x30562578c138686 0x305e31486070bcd) (w 0x30662ad82e70ca5 0x306e22f846906ed 0x6a256bc29915ad 0x1f2260ec05f02ee)))) (q (q (q (w 0x1cdc2464c1f8a32 0x110c1fb4c218dfe 0x33411a82769847 0x114c49083f6984b) (w 0x190400d8a7a984f 0x161253dc3f907ee 0x1abc0554c2983d2 0xe7c1b24c2b8d2e)) (q (w 0x4fa616c33d080e 0x1b6409f4c2f837e 0x30ce24287b29863 0x145c40d4c358f4a) (w 0x19a42f34c378a3a 0x235c49d46698cd6 0x1dbc09187828cd7 0x180c40584f88247))) (q (q (w 0x235e1678b829017 0x30aa5c1c67d1185 0x12aa61cc0cd019e 0x16a261dc3df08d6) (w 0x27f261ec1df03d2 0x30fe2d285a90386 0x19025bec23b16f9 0xec0694c4185a2)) (q (w 0x1982621c27504e6 0x198a622c6210912 0x122c43e4c479096 0x17842004c498912) (w 0x10c424d4c4b8b9a 0x313e1678856989b 0x1dca404c4171011 0x10843fc4c5180ca))))) (q (q (q (q (w 0x303e3448c0e98a7 0x315635186ed02d9 0x315e3f284ff0fcd 0x1cc262cc2930fd9) (w 0xd1c2724c5b8e02 0x317e421828698bb 0x12cc0bc852909e1 0xa1c0b881ba98c3)) (q (w 0x318e2e985df0c5a 0x319609e86a30dc1 0x2fe430b85fd0fdd 0x1bd4374816a98cf) (w 0x303e2f48c0e98d3 0x2c2a635c3d50b51 0x17fc4144b0b895e 0x1a9c1b74c6d8bfa))) (q (q (w 0xd82638c39d18df 0x300a639c3c5067a 0x75c08f4c038722 0x24ac27941d983b2) (w 0x31de147899e98eb 0x116637e872d08b1 0x93c128801918c9 0x19841cf85a498f3)) (q (w 0x9342634c7b8aea 0x31f6190851707f6 0x122c63fc33d080d 0xd145d087209903) (w 0x6e41764c838686 0x4e41274c85836a 0x32261468926990f 0x24d2645c0871855)))) (q (q (q (w 0x1602646c48308fe 0x5c44794c8f83c6 0x2662479c281139e 0x19ea648c0bf051e) (w 0xb340374c939132 0x325618e8c6e80df 0x103c1fb80a5013e 0x2db264bc345067a)) (q (w 0x5644a24b6d8c16 0x32663058c60928b 0x13c2021c04306a5 0x12c2774c9b8a4a) (w 0x37c1434c9d89e2 0x186c2428bf2993f 0x32860b188e297e7 0x21f2651c61b1089))) (q (q (w 0x58c0ca4ca58a8e 0xa0c0238284994f 0x32a61a18360808f 0x13e4145833b12b1) (w 0xb419b49598c16 0x133c5ca84cc9957 0x32b60668408972b 0x98a657c0db06a5)) (q (w 0x7143784cb1851e 0x17046094cb38dce 0x6c050869e9827 0x21f265ac3f907ee) (w 0x8ec1414cb785fa 0x32ee20282789973 0x32f60e281c90985 0x32fe16082cb0df5))))))))) (q (q (q (q (q (q (q (q (w 0x27ce117823113e5 0x33060b18a2d1169 0x239a661c2d110f9 0x33c2054cc58642) (w 0x1b7437a4cc78696 0x1874221863c9993 0x58c51682729997 0x330465d8952945b)) (q (w 0x93a65dc16305fe 0x186c31f4ccd8256 0x328e17f8ca2999f 0x129a668c12b04a9) (w 0x21f2669c3d5090a 0x2eda66ac5430a82 0x13525dbc4af026a 0x11042534cd78256))) (q (q (w 0x336e225891499b3 0x9ca66ec22f049d 0x15e43304cdf8466 0x12242034ce1890e) (w 0x8340cb4ce38686 0x1c9c1ec4ce58262 0x4dc19584c48e4f 0x5941a589b099cf)) (q (w 0x33a61ce84069363 0x33ae37a81610d3d 0xc62676c2150b55 0x10a431e4cef842a) (w 0xb1c31f4cf18c3a 0xa341444cf38c3e 0x33de024835299eb 0x285267cc61b0d09)))) (q (q (q (w 0xc6250ac4af0642 0x3dc1564cfb8422 0x33fe18f836099fb 0x1b9a154c2a901f1) (w 0xdf42d54d018de2 0x3406680816c9a07 0x341618082fb0df1 0x15c18c8197025a)) (q (w 0xe941b74d078426 0x342e2e084e29a13 0x3092342c56f0d0a 0x33c34f4d0d82c6) (w 0x344617c86f49a1f 0x344e18c818911c5 0x34560f281ed09c5 0x1afa62ec16518b9))) (q (q (w 0xff268bcc43000e 0x7242d543fd8646 0x12bc5f881929a33 0x2a434f4bf1826a) (w 0x347622286fe9a37 0x347e1d4839f0b51 0x101c690c03d1915 0x150c6244d238812)) (q (w 0x197c2d485a714ce 0x65a692c2fb0602 0x65a693c013026e 0x43418c4d29803a) (w 0x22be16988ae821b 0x1a9a695c3a30815 0xd42054d2d819e 0x5941a58d2f832a))))) (q (q (q (q (w 0xc9c52783f68697 0x1a342368a98949f 0x138e2c184e29533 0x2ae2698c42b0b8d) (w 0x122c2038d33874a 0x1c04398845a9a6b 0x28a63058a289a6f 0x29a269cc36d08b5)) (q (w 0x34142458d3b991e 0x1bd269fc6f51a7b 0x198a69dc7571a76 0xdbc6478a4f0b82) (w 0x293c37f4d418ebe 0x160415687550b8a 0x1bec07b8a690c46 0x29f207bcd410d9a))) (q (q (w 0x3dc6104a7d8886 0x35062a5863e81ef 0x1a9c5f38a3106dd 0x58c6128c6e9a87) (w 0x351e15382389a8b 0x64c0cb81df02dd 0x352e01f81929a93 0x8e26a6c72d08b5)) (q (w 0x19826a7c13f0362 0x2d626a8c6550c32 0x208440b882f0d1a 0x1fa45ad87ee96b3) (w 0x2f225adc7e50f12 0x21f43a48bc98c3e 0x18fa6a9c4430dfa 0x6bc0b74d558c3e)))) (q (q (q (w 0x3524617813f032a 0x1bf46a98d4c9aaf 0x2f261618bc89a9b 0x198a6acc38307ed) (w 0x171a6adc62309be 0x1b846ab4d5d8c4e 0x357e34d86a30dce 0x12246b0c31d06dd)) (q (w 0x1e6a6b1c40b0746 0x6526b2c83316b2 0x9526b3c193185e 0x35ae09a8d69859a) (w 0x35b655c83a510f9 0xdba6b7c6a30471 0x1224245861b184e 0xb2c09c82549ae3))) (q (q (w 0x199c2158d089ae7 0x34263518d050cca 0x2ae441d81ed1ad9 0x35061688d409adb) (w 0x182c63b88cb0055 0xae3f78829051e 0x20ba6bac28f1359 0xae0158d778d1a)) (q (w 0x27b26bcc0b1001d 0x1ba46ab4d7b85ca 0x35f637e89350db2 0x225e05d828f112d) (w 0x35fe2e3826f1acd 0x1c8436c86ef1aad 0x10ac6be4d818962 0x357c0468d810b8e)))))) (q (q (q (q (q (w 0x1b842158d7e9afb 0x1a9c351836f0e42 0xd6c1a18d7d019a 0x35f601e8381067a) (w 0x2b7a452c28f1149 0x1f5c3408d7f8c52 0x1f443ed87dd0fa6 0x10241918d7c9b07)) (q (w 0xb0c6a64d7d880e 0x35526a6c44310fa 0x2f243784d858586 0x35243738bc98e86) (w 0x83410a8d4d0692 0x740cb819303be 0x31ba6c3c381002e 0xfea6c4c323067a))) (q (q (w 0x35f643083f91afa 0x21f2684c6a71a11 0x1bd26c5c34902be 0x225c3f74b7996f2) (w 0xa942e34d8d8f36 0x34a600b8d289b1f 0x2b926c8c8970f05 0x13d2342c685134e)) (q (w 0x14f453249a782fe 0x31ba522c653148a 0x2996052844508aa 0x65a52fc01314bd) (w 0x323a572c0130032 0x2b9410a820d123a 0xe940f48a651a46 0x32ec17f866712a6)))) (q (q (q (w 0x1024203803d010e 0xa3c3f64d93949a 0x29fc35280d09b2b 0x365e01e808715ca) (w 0x364c6cb810f1915 0x101c01e8d7d149a 0x8ec4524d938812 0x36663f688331b2f)) (q (w 0x110c19e872706cd 0x1a345224d9b88a6 0x1e6c4178b5905d2 0x29cc4094a45902e) (w 0x29143c182e910da 0x366c3d84a458bea 0x2b941098215148a 0x10f404d8d230026))) (q (q (w 0x43c5acc40707ea 0x91c6c9cd7d1b26 0x367601e8ad29b37 0x29fc0864d9f880e) (w 0x1a8c6cf8a4d05fe 0xfdc00d8c8b010e 0x1024203803d1b36 0x22826cdc2471afa)) (q (w 0xc746b38d8904e2 0xf435186e10642 0x9526d0c409080e 0x25426d1c12d0596) (w 0x94c12a81970622 0x2b4a6d2c017003a 0x34226d3c0a90142 0xfec6d183811b4a))))) (q (q (q (q (w 0x29fc1658b4a9a13 0x369634f86a30dea 0xdba6cdcd9b0f3d 0x199c33283a50c42) (w 0x36ae1ad81969b53 0x36a26d6c1c3032d 0xc4610383110df6 0x199c31083a51a6d)) (q (w 0x5bc0ca4daf8cca 0x1bd4374835b0686 0x1bc1888daf0602 0x362418188a08623) (w 0x21dc09a812d09ae 0x101c01e822d019a 0xfe41fd83810812 0x23e40ad8da49143))) (q (q (w 0x1024203803d149a 0x36966cd80a10152 0x357e00d83211abd 0x3686203835b1b41) (w 0xaec12a81c90a9d 0x4cc4504db1826a 0x367c20448a190ee 0x36ce2bb86669b3f)) (q (w 0x36d61ad83431a91 0x4d4116812d09ad 0xf4526831089af 0xfec1c08409080e) (w 0x35b2188c25107f2 0x9441888443058e 0x4cc0968d9f0462 0xfe41fd8381080e)))) (q (q (q (w 0x94c1188d088623 0x101c01e83111a13 0x369a188c3f90812 0x101c1888d6d807a) (w 0x369445043118812 0x2b4a188cd9b0622 0x35226cdc087014a 0x1afc37f86eb106e)) (q (w 0x281422480d10d76 0x4c00d801907ee 0x101c01e8d9b1a46 0xfda6cdc409010e) (w 0xf4645844d1b42 0x366c2048087080e 0x83c3ae8c8e9b43 0xe9431186fb0e36))) (q (q (w 0x112433386651b52 0x281450f827102c6 0x64572819307ee 0x366c6d080130036) (w 0xc4420384091afa 0x188c15086649b37 0x34140f486669b43 0x21f41ad8a1f032a)) (q (w 0x3684224843f0e36 0x367c1188251067a 0xfec2038133025a 0xf41fc8d0907f2) (w 0xf46d38409080e 0x334a50fc409080e 0x56c1d285810892 0x328447186671b52))))))) (q (q (q (q (q (q (w 0x22845d0875f05fe 0x101c01e8d9b143e 0x1fa2188c3110812 0x22863f7891f1afe) (w 0x206440d8be10e95 0x204a50fc8210f22 0x20bc3ca88e510da 0x287c2f889c70aa6)) (q (w 0x2e3250fc31b1142 0x2f8629285870966 0x342601e813315a5 0xf434d86e71b69) (w 0x5c18b81969b37 0xfec68482551b36 0x204a684c409080e 0x16ac50f882f0d02))) (q (q (w 0x14f42a9834306ae 0x10f43d485f109aa 0x10ac2e384ad0636 0xb3c09a812b0f62) (w 0x1bf250fc20703ba 0xe0422d872d067a 0x1bd41a1871c9b37 0x366c2158a1f0b8e)) (q (w 0x4d403782c1059e 0x1c6c3914a1f825a 0x369619e83431b3f 0xe046cd86390b8e) (w 0x369438d8d5c9b6f 0x1c8c2e34db9867a 0x94c50f82509b77 0xfec0658d090462)))) (q (q (q (w 0x35f4204840707f2 0x181c1454a1f8622 0x36f61c285509a13 0x36fe22984431269) (w 0x3706407846d0f21 0x135425988e50f25 0x370e2f885531306 0x3716409846d0f29)) (q (w 0x360a66ec2c719b9 0x360e188843d1b26 0x357e1a1835b1abd 0x287a69cc3691a71) (w 0x364e20484071ada 0x84c10a837d0e55 0x6457283671a92 0xfdc5328d230026))) (q (q (w 0x21c19e83431abe 0x1024203803d143e 0x1bbc0b7472b9b26 0x287e19e834306de) (w 0xe046c487231a61 0x21dc1fc83fb026a 0xd9a698c343045a 0xdf44718d938316)) (q (w 0x10ac3a0845b05f2 0x8b409a8c830b8e 0x1bd26e3c3f50e6a 0x7ba6e4c19102b6) (w 0x29fc17e815b03ce 0xc746c486251752 0x371c64183f70b8e 0xcf41a1857f1a62))))) (q (q (q (q (w 0x1bc353875f0d46 0x15fe0968135045a 0x1d025c0c1631701 0x1352152c42b054a) (w 0x1e0a6e5c5f10c96 0x21da6e6c7b108da 0x34c26e7c0a90266 0x27ea6e8cdcf0d46)) (q (w 0x8541fb831906b6 0x1a9c2bf824d1b8e 0x33c6e880a71b9e 0x29fc6e4457f819a) (w 0x8b412782cb0582 0x190c6ac836e93f7 0x9342bf8a7d1b7e 0x1a8c34f86a713f6))) (q (q (w 0x3340678dd11b9e 0x62c471457f867a 0x35866b083f69ab3 0xc6415582fd0de9) (w 0x4a439182130b8e 0x27ec167812d1702 0x190a6e3c6d3045a 0x35fc3d64dc98706)) (q (w 0x12cc3d54d7f8f62 0x372a6e8c9831b96 0x29941fb4dcb8966 0x24526e9c19706b6) (w 0x9c418c4dd594ca 0x29941fb835b1ace 0x1b846e9813f038a 0x18946c44dd38d46)))) (q (q (q (w 0x359c13785c714fe 0x360c1fb835b063a 0x1c8c6e986e1042a 0x348c19e86a30686) (w 0x101c188857f1afa 0x1cac20480cd019e 0x29f430e81088c4b 0x115c64b810988ae)) (q (w 0x15fc6be8d230c4a 0x1cac2048311080e 0x348c19e8dd48c4b 0x15fc6be80cd019e) (w 0xc443958409080e 0x170c31e46258c4a 0x2945ac879e992f 0x35f4312801b07ee))) (q (q (w 0xc4420484070afe 0xb046dc457f8e56 0x129c21f8ba70492 0xd6c1ab831d032e) (w 0xfda124c407007a 0x102401e82491816 0x2e9a124c407067a 0xf4605803d062e)) (q (w 0x2f2c1fb4625867a 0x942312c6250e57 0x36241188db91b1e 0x18941244b599b4a) (w 0x1caa124c409080e 0xc4420382490896 0x12941b342498afe 0x15fc2268d230026)))))) (q (q (q (q (q (w 0xc461248d7d07ea 0xfdc00d81251a45 0x101c00d8d208c4b 0x1892395c40907ee) (w 0x15fc1248d7d0622 0x1a7c4fd8ad28493 0x1024203803d0d46 0x4d443080a90142)) (q (w 0xc5c15643118492 0x1b940b782710116 0x289452487490d8a 0x8540e181df007a) (w 0x64c2e285c1095e 0x646938ce71446 0x11242268d230026 0x35f4124857f087e))) (q (q (w 0x22e20384090622 0x35f404586250afd 0x424638408b8622 0xfdc39584a70656) (w 0xf4045844b17ca 0x15fc2048087080e 0x22e1888d7d0492 0x1584303889913e9)) (q (w 0x18a456f864d0fd2 0x19fc40941098be2 0x8bc53f42498d02 0xc461a28b58855b) (w 0x2944084457f8816 0x11f43d886258f52 0x271a362c3f9087a 0x1a34372c2bf19a2)))) (q (q (q (w 0x21ea512c55316ce 0x335a372c5530dca 0x8c432a82530bb6 0x10f45d380d1057e) (w 0xd92528c5f10636 0x10145288b59806a 0x127c64686bd0afe 0x20bc2a98a25102e)) (q (w 0xc6c36288331042 0xfec588843d0702 0x10f4312457f87f2 0x2394329462588fa) (w 0x2fdc255858f0b62 0x206c3c88dc10c0e 0x1b16124880f0fca 0x289618e83451b11))) (q (q (w 0x15b42c784e11b85 0xf0c26a85bb095a 0x64c1b282050256 0x2b4c01d8035032a) (w 0x154c2f88629080a 0x1b9c1258db494a3 0xd14216869b0b8e 0x29442058a251906)) (q (w 0x29c18d80a10152 0x92436281091b8a 0x102a362c0a708fa 0xc6c33f8a51144a) (w 0x1b1423f87a90f5a 0x2a4053862507ee 0x22c2bf87b10142 0x1b1631583768c4b))))) (q (q (q (q (w 0x30ec2558add07b6 0x205a528c46d0d1a 0x17c42a98a51186a 0x20cc410882f0f36) (w 0x100c2bf80a70c4a 0x34e22bfc08b08fa 0xb343a884830e66 0x954521854f1442)) (q (w 0xfe415d8b111b46 0xe46a5454f826a 0x924190889e8c4b 0x1e8451487aa8e67) (w 0x323434f89b10cfe 0x11f433f889f064e 0x28405487330f5a 0x28a601a81928e67))) (q (q (w 0x22c2a787330f61 0x1a344ee889e8e67 0xec514489f896e 0x350c312c6250816) (w 0x227c40b848308fe 0x2843998833105e 0x15fc09a854f0152 0xab418c457f8116)) (q (w 0x1cc422d82cd00de 0xab638d87011a0a 0xfe41fd8da30702 0x93468383d88e03) (w 0x2894028862506ca 0x1c6c37f8ba10e52 0x4a2399c0a106de 0x341418c889f8426)))) (q (q (q (w 0x1cca514c12d049a 0x1b1456f4733863a 0x2c74255877b07b6 0x22c23e89910d1a) (w 0xdf43d383f7087a 0x1ccc1fb8d3706f2 0x12242458701014e 0x1eb42bf808b090a)) (q (w 0x9601280988d8b 0x28c204cc6c50f61 0x284353836f1486 0x4d42a786250152) (w 0x15fc244848b0132 0x42441740998116 0x12322a7c82d1036 0x16ac39b849f055a))) (q (q (w 0x368c1c089fd0dfe 0x347c1fc83fb1622 0xe0c2d542ad842a 0x34dc1c28d028aff) (w 0x19d415f8b628d8b 0x1e84314886d0c0e 0x37342f882150f66 0x9c5bd47018f4e)) (q (w 0x1e9c34087b28e67 0x1ea4053847d0e02 0x347c21486c48e03 0x1c0638087b08d8b) (w 0x15fe1e8857f06dd 0x128c2d5838313f9 0x15fc5d08625025a 0x11fc15682151a3e)))))))) (q (q (q (q (q (q (q (w 0x264625083f68aff 0xb2c18c457f8afe 0x16ac32f838313fa 0x28c610a8d1f16a2) (w 0x1b5c5d08a290c49 0x28c41bd836f0e36 0x1b1438083f70912 0x347c15680a70afe)) (q (w 0x26604c808b042a 0x1a9a156c05106c9 0x94c1958b8f0462 0x4d41fc83fb0576) (w 0xe8c569840a8577 0xaec19582310aff 0xaee09a83fb04a6 0x290c2148c8d08b5))) (q (q (w 0x1a7c39a832107ee 0x29c05480a11742 0x26409a86250576 0x33434b40998116) (w 0x116c6cd872d0816 0x33404747018702 0xea427387228e5b 0x34c41b7815b0b8e)) (q (w 0x1a9c26b8ba90e4a 0x42c39680070d46 0x2c445d88dcf058a 0xfec1c0822d04a2) (w 0x1c9643b812d07f2 0xc44518c0cd0815 0x1c042428c8d0d3e 0xfec58883810e4a)))) (q (q (q (w 0x8b45d88dcf07f2 0xbe46ac83648623 0x12343a083a3073e 0x171c514842d0e7e) (w 0x27ec0968b810e42 0x1a7c3518ba1014e 0xc4405086970d9e 0x1c066e7822d1762)) (q (w 0x1c842e382ab0e81 0xaae11688e309ce 0x1c0604c87010115 0x2f9c392c31d07ed) (w 0x1a7c6468ba10906 0x2ec46e783110142 0x2640458701045a 0x1a8c34f89fa8623))) (q (q (w 0xc4409a88770142 0x2641168dcf1762 0xdbc68f854c8133 0x1a9c10387490623) (w 0x4cc6d187670d2e 0x1c06128823104aa 0x21f40288a7f1525 0x81c35049fb8e36)) (q (w 0xec2a681950e92 0xea42058b51006a 0x27ee4fd83a3073e 0x170c117863f0e02) (w 0x1c061678da304a2 0x57c246890909cd 0x1bfc43e871d0e6e 0x62c1b24a29926a))))) (q (q (q (q (w 0x1c02528c72109ce 0x1c061fc8b1108a6 0x1b9c5698db50815 0x2a412586250d36) (w 0x15fc6df4a938142 0x28405486250d3e 0x92c54983f70aff 0xe0c1884a938e02)) (q (w 0x29fc53e8baf0c86 0xc463a982cf1466 0x326a5b1c42d0b8d 0x2d9e30184b30b0e) (w 0x2a45d086a30621 0x1c041fa8a930142 0x190c1c189fa96f7 0x4b41268a3314fa))) (q (q (w 0x1c041fa8b7b0c4a 0x102a4fdc08b0132 0x1afc5bdc3a301a2 0x2a45d0800706de) (w 0x1441b140078142 0x8546a94bcb868a 0x1232605c453040e 0x1cdc60583191a0a)) (q (w 0x10a4225871b0dfe 0x1b540944c0b88a6 0x1c743a64c3b8df2 0x35542e38c718a9a) (w 0x326e1038c3b0c3e 0xec0ca84e70426 0xea42058b51006a 0x112c60583a3073e)))) (q (q (q (w 0x31c431f4cd188a6 0x33440034c718b8e 0x114c2bf812d049a 0x2a4c4fd83f70852) (w 0x264274808b0e02 0xaec2bf89148e03 0x22c38081350c4a 0x1a9c52842bb8132)) (q (w 0x28a4066839f0752 0x18e46db85c70816 0x112c229812d058e 0xfec43b8b1104a2) (w 0x2ec46e784e907f2 0x58c273457f845a 0x13a42258dc68e03 0x15fc050869f0d46))) (q (q (w 0x27ee6e7822d1762 0x1a8c4fd831107ed 0x22c2bf80a11742 0x8b45d88dcf0132) (w 0x78447143118576 0x1a8c37c815b11de 0x93c05082c705ae 0x2ec4188813510ee)) (q (w 0x26415d822d1b9e 0x261c1ad8d568133 0x1a9c04682bb8816 0x12346ad840a8623) (w 0x1bfc39b86bb01a2 0x64c38d86ed1a92 0x5c11c8d470942 0x1bb41888003003a)))))) (q (q (q (q (q (w 0x2c4438d836f0dc2 0x8e61fc83fb0702 0x5c2bfc6eb1a91 0x34456986bf003a) (w 0xea420584e1011a 0xfec2e282390746 0x27ee3708d4e8473 0x1c6c1d1839f0559)) (q (w 0x14000862513f6 0xfec58883810472 0x8e604c808b07f2 0x2682156c3811841) (w 0x306456f87ef051e 0x205a084c1090a9e 0x2d4408482491aee 0x1e7c3d880cb0f52))) (q (q (w 0xe8c1cf83a90816 0x42621e847d055a 0x271c642862d11d1 0x216c2f886530c9a) (w 0x36d40cf42ad8fa6 0x2b7c4e3812b1342 0x1eb418d85531832 0x1ea43d0843d051e)) (q (w 0x41c18d843d055a 0xab634687ac833f 0x1c6c376819f1a6d 0xab43d3419f8702) (w 0x22c2458099033e 0x196c2b78dba833f 0x27f40e381968a9f 0x153c5a885a706be)))) (q (q (q (w 0x1ec22a7c71b042a 0x424245854f033e 0x22c58882390132 0x4261fc83fb0702) (w 0xe8c1cf8b590815 0x359c01d840a833f 0x1b841a2823980a2 0x153e000819f0e36)) (q (w 0xfec58883810212 0x27fc04c808b07f2 0xbdc08641098116 0x23a622a86c48cb7) (w 0x251c4d0c8ab1359 0x36542fc823b1332 0x1f6c40f87ed1066 0x1b8437682ba938f))) (q (q (w 0x29bc3d642bb810e 0x2b4c6af840a93f7 0x27ec3d04a518036 0x1ecc04d89c70f3e) (w 0x19d432d878293f7 0x1e8434086290c0e 0x18a43d38681114e 0x1e7c4fd82150f66)) (q (w 0x196e04d89c708fa 0x153c38d82bb14a1 0x133215dc01b063a 0x122c15d49fb8bb6) (w 0x27c5324a938912 0x4ac312878314cb 0x26c147889704c6 0x1e841fb823b0bea))))) (q (q (q (q (w 0x1e7c32d848b1526 0x2a4e56886248cb7 0x264045865b0f61 0x120c15d465b8212) (w 0x42432d899108fe 0x171a084c0990116 0x16545fb465b8cba 0x208c4658ad18c06)) (q (w 0x18a432887a915be 0x2b7c4094cd18bea 0x18a41248cd1101e 0x340e29284cc99a3) (w 0x20bc2598d078aa6 0x17d466888211052 0x348c10a8d1e9a47 0x11f41d183a90e02))) (q (q (w 0x2802698cc211a47 0x34f453f4a01819a 0x5c0cb820d042a 0xdbc3ae86a7003a) (w 0x2804245854f0e36 0xc6c69882ff1976 0x8d432d8a009a63 0x196c19186a68cb7)) (q (w 0x5c0c94d438e46 0x351e61286a7003a 0x10f45888d310f3d 0x34c61fc83fb0702) (w 0x1ec26a5cb511059 0x4346154d319a62 0xd9a6a7c21515ca 0x2d9c4164d538026)))) (q (q (q (w 0x102c01c8d669aab 0x1b6c34d80cf02c2 0x355e04c879e8db7 0xd5c4c38ced19a1) (w 0x18a42fa864d0a7a 0x9946e588229ab3 0x65c3d4812b1ba2 0x8cc1358a7f1a9e)) (q (w 0x1b642e38d670456 0x1a9c34b86a30e42 0x6c18d85f50136 0x1e0a6adc6810c52) (w 0x229c6ac8d5b013e 0x261c1a286290d02 0x14f466b4d5986b6 0x335e10a85ab032e))) (q (q (w 0x12cc66b8d07105d 0x1e9a66bc8291042 0x261c1ad8cd71ab2 0x17d423e840506ae) (w 0x353a1abc42d0636 0x1c8466885c704da 0x28f433b426d810e 0x1c04272856d0b8a)) (q (w 0x17544ed4a3d82c6 0xb8432587a909aa 0x29fc0c8812b04ca 0x171c115823304de) (w 0x1a0451e872104da 0xc6c2fa809b04d2 0x6c04386a30d4e 0x16ac0e3819099af))))))) (q (q (q (q (q (q (w 0x17141af82151702 0x28f42728d670492 0x135251ec01b02c6 0x9bc2af8a7f117e) (w 0x171c23c84b30466 0x28f4390826d1022 0x11f41f98cd7101e 0x1a9c18d85f50116)) (q (w 0x26461c81070d46 0x33c04386970db2 0xd5c3d9801b0816 0x2640458427085a) (w 0x9b418e8c2084db 0x306c3d3426d8116 0xc6c136839b1a46 0x22c04c81091a62))) (q (q (w 0x23a4610426d9aae 0x138a1abc429042a 0x9dc13c85c505fa 0x11546b2442782c6) (w 0xd5c2138cd11842 0x101424687390e8a 0x10a421e847d0746 0x1b6c0528a44884f)) (q (w 0x26c24683570e6e 0x102c0438429087a 0xd5e69883f7084e 0x1c045a88cd10f65) (w 0x109c1ab839f0752 0x11f413683f7087a 0x355c04580990212 0x9e40b086a684db)))) (q (q (q (w 0xd5e17f8a011ac6 0x434103820d1a7d 0x30e46a7869f0d46 0x1b6c3aa8357019e) (w 0x32ec17f8a010036 0x2b9410686f086af 0x29942c08c2b0eaa 0x8cc0b0815b1a9e)) (q (w 0xbfc13a8279188e 0x171c3118c3a884f 0x84c1378d3b0e3a 0x2b940c98207041a) (w 0x43c61c80130032 0xfdc21380cf1a9e 0xbfc5008cbb06ae 0x1ec2271cd310916))) (q (q (w 0x26408484e304da 0x12cc681426d8116 0x1d1631a826c89c7 0x22fe6128a5f0155) (w 0x23a600d81251855 0x264474831d0a9d 0x28f63a2808b08fe 0x102c17c831d1b71)) (q (w 0x28f406680891402 0x11fc24286350212 0x1d144c8808b0e8a 0x1d1404589ff0116) (w 0x1ad436f813e8e8b 0x27fe0e3813e9323 0x12c42e382a30ded 0x29f44ff86d90dbe))))) (q (q (q (q (w 0x42415d842d19e2 0x67c31280050036 0x3602258c08b0132 0x22420585c706b6) (w 0x6c04c8a51010e 0x26404582bb085a 0x21c56946f78962 0x12c437b8d2b147b)) (q (w 0x8e2258c01b0116 0x1ad437e86df0746 0x1400080ab0d5e 0x36945918c208473) (w 0x30ac20580890746 0x1a945bd46f7947a 0x352437386ed0dfe 0x1bdc00180130032))) (q (q (w 0x83c64746f78472 0x9ac5728c490cc6 0x196c2e38c2b0466 0x1c740b0815b0eba) (w 0x36fc35c88bf0e36 0x35c430d845708a6 0x9ae04584290132 0x1ae44c380870155)) (q (w 0x30ba32dc01b06de 0x1ad4312834b0dbe 0xd2e04c80ab1856 0x153c6a381631a85) (w 0x122404c8d710e36 0x1ad6229808b0916 0x11fc24180990575 0xd2a36fcaab0116)))) (q (q (q (w 0x5844744a459a1a 0x21f2474ca0104f2 0x2c8e5198c41184e 0xb440cb89ff0c85) (w 0x21f436e8a7f06b6 0x11fc2418c8d0e36 0xc4c3214b7b9466 0x23a417e8b7b0706)) (q (w 0x1b7c0928c390816 0x22c2258aab0036 0x153c52846df8132 0xfdc53e86430706) (w 0x22c04f845705a6 0x26440554a518132 0x261a4c8c0050c4a 0x2944258834b010e))) (q (q (w 0x30821a5c3f70036 0x322c258c40b0746 0x22c21486df0132 0x2f2435d4b7b88a6) (w 0xe8c2058b8181a2 0x81c10682151a9a 0x8e45bd800315ca 0x22c1a5842908a6)) (q (w 0xd2e52886df0132 0x4345bdc2710321 0x102c36c8a7f13fe 0x2ec41d186970d46) (w 0x190c39b85c3091a 0xb4c36d8a7d0c82 0x27c05284570592 0xd2c36f80990116)))))) (q (q (q (q (q (w 0x1c745b1848c9793 0x56c0d986f50e72 0x26446158089184a 0x264661c840b0746) (w 0x29f432183831841 0x28cc36f899105a2 0x30e420583a3148a 0x2f2404c83f70036)) (q (w 0x12c24c8c08b0696 0xd2c36f80991872 0x114c04584291792 0x1c742e34a459322) (w 0xb0c31c871d8dea 0x102c137c26f1936 0x8540b18d4d0746 0x297c103820d0426))) (q (q (w 0x26442298a4515ca 0xd2c36f808b1792 0x8e464589868697 0x294430d8c270dee) (w 0xd2c04c84890dbe 0x8546a642398116 0x8e45728207041a 0x1b7c04c82bb07ee)) (q (w 0x309c045848b0912 0x8e6528834b0c36 0xd5c65d826b07ed 0x22c1a5848b0472) (w 0x15c09442398132 0x360439086d704d7 0xd9215dc6390b8e 0xd5e36a834b84d6)))) (q (q (q (w 0xaec273815f0df2 0xea42058ad3011a 0x153c61083a3073e 0x30ea15dc2d10586) (w 0x9aa31cc2070426 0x65409f86e10daa 0x7945bc413f8322 0x187c31c8319027e)) (q (w 0x1b5c1a5413f98e2 0x170431f854d0ea6 0x1c1a09fc13f09c2 0x83418c830706ae) (w 0x23409f81b1035e 0xea42058b5115a6 0x153c61083a3073e 0x22c58880990576))) (q (q (w 0xfe4229840f178e 0x8545c0413f8472 0x65c2058207041a 0xc00e80171b0e) (w 0xfec2a7840f178e 0x8e458883f908a6 0x28a20d7c08b0132 0x65a15dc2c305a2)) (q (w 0x18fc10681c704d6 0x171c6d282bb1816 0x1b8c37786d70622 0x4fc245861b1ae2) (w 0xfec04c854f035e 0x103c5e3808b1622 0x4fe11c83f908a6 0x9aa0d7c2fd0df1))))) (q (q (q (q (w 0x103c36d8c2d0da2 0xe8c20580cd0132 0x2c441fd86b51842 0x8e41fc8453178e) (w 0x9ba15dc13f0116 0x64c103820d0426 0xaec00e8017032e 0xea4205870116a2)) (q (w 0x1ad461083a3073e 0x103c5e38b1107f6 0x8e409f83f908a6 0x494136413f8116) (w 0x2246dc4239827e 0xbe42058485144a 0x8e400d8c3911d2 0x22c23f83f907ee))) (q (q (w 0x4fc084809904da 0x3552137c3f7063a 0x58c6148827187e 0x1d74419881f02b2) (w 0x153c6a342bb8e36 0x1ae415d88bf07f6 0x9bc24f844917ce 0x120c242847f0472)) (q (w 0x1d1409f810904da 0x190a084c0990116 0x64209fc9ef11e2 0x65211ccd8b146e) (w 0x26fa136c03b006a 0x28740c881e903ca 0x12bc6a4426f8c36 0x4009801919ce)))) (q (q (w 0x8e437c42bb8156 0x18dc2a585c7046e 0x42211bc4af0986 0x574697423999b6) (w 0x1bf43508a7f0746 0x2ac61586af0d6e 0xd2e48a81088623 0x24dc1abc99b1925)) (q (w 0x98c12e85cb05ca 0x181c11d828f0176 0x1f4440b87e30f1e 0x18e619081088a9f) (w 0x12bc11b8a570981 0x46f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(15,9187550532977523703905),(18,5152252031876799858599500044206227),(21,2832539043856275095479312537019453123253289014),(33,117661570228361),(35,609136019573626447386241253544),(55,46732801359901),(59,13825794191),(60,9408961004756541432034),(63,92918531563654),(69,468426044132204585),(74,138551150149788),(76,4464580488033418518569),(87,86321663099012),(90,9002857885867424587923),(108,118209647952019),(114,117659959222405),(123,46079350778971377514756190248442093975898604987243467185294901266),(125,68726255427613),(126,9224371956933029240979),(132,4464580495180378578985),(134,34088081924117),(145,10470162529),(159,455616643811156758285089808476),(166,1153058409375260853),(193,1121527164602982497),(207,468426593887969287),(215,1819488887966720044),(217,220455974060076),(236,1067474069576982676),(243,30239925592079),(245,76473782561661419192287373),(276,1080968925809049744),(283,302320109819943217945798030305464079456809144384036883),(284,37783396443450692820705321),(290,623995531322313148935049543828),(292,1157565308946219104),(302,846777897163456660),(307,5192923313021008769889195006926916),(309,1297089471992528905),(310,468400752277250055),(311,4686036001853406519332),(319,544997684566949905),(320,855785096552431766),(324,9076653869361651949718),(338,15053110685878018875453),(340,1270064577169817627),(341,555361760671196353894436574677335617740838),(342,141304224555120),(345,1135011022027194523),(348,9076897086833086128283),(349,400217923974498900989919239969935930335250),(356,68725651234845),(366,37478951172067865758367772),(376,69827377741879),(378,572025878663061559),(391,628947897897719350262158770324),(392,9500820050563908160521928805949687465676602753028),(410,2039894),(421,4464580490782332067881),(427,5172633493307947737675368622317740),(439,224306412503116),(467,38387453479846891496267846),(469,69826572378191),(483,9408979025199410880580),(488,1837530776884428881),(500,959366236768223379),(503,7932928714643804045462),(510,50583239294981),(519,68725181227028),(521,14966907031),(531,1416238894520877100712518620396019516046483474),(556,29017651170518961356374044),(583,4649007398023202455628),(600,38084705520614419699695638),(616,1062977070777794724),(619,2576009637333004807194080471728132),(625,9003096605238333579460),(628,68725181423645),(629,9445818464106941358256),(633,1071984270166769830),(635,1148554810352246968),(679,554664239033938537583967895580),(693,122609909424262),(703,992859347341563968786670878726),(778,9445872477612233072813),(786,468422192754098183),(787,14905536733288342437946),(796,4464580488033418649641),(802,141304224751742),(803,62128917299292),(809,1153060608667254972),(811,56631157776406),(813,2089311044680208033121240285937685),(820,77682892848727232232439986),(821,37783101313563761207377956),(827,1153061708313116862),(828,1135032458745126981),(834,455617248347862551842549194846),(843,213856219611140),(844,2039892),(845,216055242866692),(846,936835043887792261),(847,218254266122244),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,131956831363177),(856,3219733),(857,3252501),(859,3318037),(860,3350805),(862,3252503),(864,9445872510601272983731),(865,3350807),(866,307043285734533586578026397724),(867,3219739),(869,3318043),(870,3350811),(874,3318049),(875,3350817),(878,3252517),(881,3350821),(882,633901773564567414845756317716),(884,3252519),(885,3285287),(887,3350823),(888,216057927548972),(889,14646976032994075500562),(890,217707194990636),(892,222105241501740),(893,224854020571180),(894,213861052039244),(895,216060075294796),(896,4058752127206894788649),(897,3837386691973973729321),(898,14757962747159199006766),(900,3350847),(901,1121499673590669445),(903,3252549),(904,3318085),(906,3187015),(908,3318087),(909,222657145061452),(910,36876001084429078507143212),(911,9187577559523090243768),(912,224307217989731),(913,222108194734179),(914,6174711885),(915,33853465129440271045066768),(917,28413151353713248478396437),(918,3209981194294503047187),(921,98967322140813),(925,3318111),(926,8523251547150365327510),(928,15053110685878018850874),(929,3219821),(931,62126970707985),(933,633902378470230605125892939926),(935,3285357),(940,604183958513249628683049336892),(941,3984965149812410720297),(944,3837377668281373466665),(945,138548934582325),(946,18135842856281024290144260),(947,18135842856281025699545094),(948,8560329705973257527462),(949,8560329705973257527465),(952,53332018438164),(954,116558702321748),(959,8154420226473410658320),(960,130300517253180),(988,139648446742625),(989,17047216301),(994,101712879058984),(998,81919253839900),(999,9187519006128649724039),(1028,136353737015382),(1029,77077544414117043620905126),(1050,6912983127),(1051,56631359103055),(1052,6936804533563372576901),(1053,69827377741886),(1054,779213455781740692),(1055,563012082606972964),(1056,5192923329040936262423041348542620),(1057,1071984270166614182),(1058,572024230469492798),(1059,1153061708313116883),(1060,8117549263472565567628),(1061,67624126308374),(1062,69825297047574),(1063,34088551882774),(1064,71334740735372763992096820),(1065,9445881522748330311893),(1066,623994626029900987564490457236),(1067,69827377725500),(1068,1035932930072174726),(1069,8744567407048492089396),(1070,9335174030110769250488),(1071,495453140528439366),(1072,6778691604),(1073,9445881522748867182780),(1074,9408979012007419617453),(1075,4464621033075656753200),(1076,9445881522748867313852),(1077,69827176415287),(1078,9408979022453115945148),(1079,8412724170455587283040),(1080,837769048171552933),(1081,9076901567341157204118),(1082,9113790554088039424148),(1083,30240126828564),(1084,9003074083391569952837),(1085,9445872508951536042172),(1086,3320765255823988736044),(1087,936828446616682629),(1088,9002970478057333629075),(1089,6936804533563641110676),(1090,9408695262688423854230),(1091,7010591510957722353799),(1092,468429891147554852),(1093,9445872513898734067869),(1094,101708449873960),(1095,1842001935952134150),(1096,105015844151461),(1097,9445872508949925167261),(1098,8781695141206178586793),(1099,139100503318685),(1100,140200551833772),(1101,9408979025203170181304),(1102,9445854497302006636713),(1103,1297089472529506332),(1104,5192923322692341292112161576362038),(1105,9445872513900344737885),(1106,9408663735841429176470),(1107,9445872513899069612189),(1108,100615448477828),(1109,12282159236),(1110,572025878662783005),(1111,68727664713757),(1112,117658213949526),(1113,136901613240372),(1114,69822679760934),(1115,10537312390),(1116,454896551270432809),(1117,201766424133708),(1118,33854018585810625662386222),(1120,4685936918815998140457),(1121,9445881522749001547998),(1122,2140029502323630850052),(1123,623995533130310267332200071364),(1124,623994324093810174514053849224),(1125,139100905971886),(1126,508960088904769543),(1127,130300517498940),(1128,73752887558569537844977832),(1129,623994323909329235074650570885),(1130,32989040255012),(1131,572025878662799413),(1132,1121496924677243028),(1133,69825498636358),(1134,9076694401758298259591),(1135,9335097462319832735908),(1136,4058752127206357917734),(1137,34088551882790),(1138,139100905914525),(1139,3837386693623106936873),(1141,75566866777478066511241399),(1142,73753182904656193364131925),(1143,3837377660034230853670),(1145,77076031591943567811354774),(1146,4612194980716322660393),(1147,69827377856604),(1148,69822679785510),(1149,76473634987712128990462130),(1150,53332018634781),(1151,454917442998018089),(1152,68723033915412),(1153,633898146676441616215547707565),(1154,9445818464106941382829),(1155,1144046262788087982),(1156,38387490413869084560539692),(1157,140204578291884),(1158,8523251547150365376687),(1159,68727664943149),(1160,563017031214342189),(1161,38388007008284184792236081),(1162,6778749013),(1163,1026919676791652372),(1164,9187541525778134745284),(1165,1026919676791791668),(1166,201764276387884),(1167,1026920776303419446),(1168,563017029805252677),(1169,77380144857964065217847501),(1170,81919790981188),(1171,9002857885867559002276),(1172,609136019573626447386241278120),(1173,1040433780048076967),(1174,131404458352762),(1175,8449437548707872874653),(1176,554002134774620228),(1177,131956697014313),(1178,217709342736460),(1179,103915996954781),(1180,508962288934977606),(1181,563017031214735420),(1182,105015575691437),(1183,73753035317191154129543332),(1184,116561924366501),(1185,508962286787174438),(1186,9076870067985173766183),(1187,9002839869819446468756),(1188,77078356174455570743861416),(1189,1121500773102297238),(1190,9335097462319832473764),(1191,13221142548),(1192,69825297104947),(1193,572008833883758630),(1194,53332018831428),(1195,9076838540034976899143),(1196,4827785482278566801817606686490711),(1197,13221199957),(1198,9445881522749001547966),(1199,6715317457704702353462),(1200,38387896282777701094899756),(1201,30240126844950),(1202,4612194982366663966756),(1203,846777897163456669),(1204,68727664902197),(1205,7674638263315883761806),(1206,68725651243059),(1207,563000534983155732),(1208,8892267487367984693388),(1209,9371909852130196578344),(1210,594278926303732229409510375560),(1211,98966516277300),(1212,508963937061052424),(1213,138548935098465),(1214,140202833862860),(1215,77380587354615461377122372),(1216,846777897162416149),(1217,9445872513900143747260),(1218,8855473099851636269140),(1219,6912925718),(1220,9076843046387410083975),(1221,85770296270868),(1222,1022420481855627428),(1223,1022418282630906004),(1225,1080989263015518249),(1226,8523224525002509566087),(1227,495453140528324646),(1228,8449437547608159715461),(1229,9076874545743393079471),(1230,77380661434325732129390767),(1231,9076626847213997645974),(1232,9408668240540769550468),(1233,544996034964398118),(1234,8523251547150365401238),(1235,74357498236005667501957255),(1236,9408965512753543889007),(1237,9076626847213796245567),(1238,9408668240540769550486),(1239,8117414159882394960005),(1240,4464575992130506661895),(1241,56631627538470),(1242,9335151509363249086587),(1243,572019281995948070),(1244,77380661434328480975610037),(1245,9076897086833086054523),(1246,9076870068535266418886),(1247,69827377872958),(1248,1135007172124975158),(1249,77380661402831873436532908),(1250,1135033560404377661),(1251,76167787439489185514700852),(1252,125355601207437),(1253,77380587633871627382128813),(1254,32989040254996),(1255,9408668240540568223894),(1256,46733808017437),(1257,68727060865041),(1258,1035926876180766772),(1259,77380661380311127192035504),(1260,77380661380311127124476073),(1261,77380661434359819607163062),(1262,1144039658134085701),(1263,1139511323186765957),(1264,1144039658134380649),(1265,15301812329),(1266,1026920778719633462),(1267,563012082606710825),(1268,69825297080375),(1269,860283745827127432),(1270,564567155771016743521914953876),(1272,508963939007627272),(1273,31131795439656287464644612),(1274,9445881522749001416894),(1275,69825498669118),(1276,463926292258414633),(1277,9261364533069216522436),(1278,37480722248671019093557292),(1279,10773389486384832880644),(1280,47832917008403),(1281,1117018059497611305),(1282,53332421550148),(1283,9445881522747390746814),(1284,9445872510600199241915),(1285,77380587633871627382005948),(1286,572019281996062790),(1287,69822679752751),(1288,247725470047715335),(1289,14831755284),(1290,4612231016111619743829),(1291,572025879736918076),(1292,68916889244808477129744541),(1293,68725651243067),(1294,69827176046639),(1295,222855504012169952133688647686),(1296,37480832969667857997201452),(1297,3984965149810598518789),(1298,3320805793169309999122),(1299,9408979023553701462238),(1301,9408979020803647135934),(1302,3837386676580274069545),(1303,68725651152941),(1304,47833453879315),(1305,8389361723),(1306,468430992672219143),(1308,544994935452770340),(1309,468430992672809039),(1310,243207025671061508),(1311,77380661380308928101482672),(1312,486445941273698372),(1313,468429892825489444),(1315,200664764760108),(1316,307042983687456031321362907180),(1317,69825297104955),(1318,8523595835),(1319,468429893161099341),(1321,5192923331761572236401782127566916),(1322,4612154448318535409700),(1323,4612176966318350024741),(1324,4612172464368527114300),(1325,108312969494662),(1326,37782769240639187515318308),(1327,468396903785209861),(1328,631425591586668718407550746814),(1329,105011884277854),(1330,3431477246561202905094),(1331,5704917069),(1332,69826370846779),(1333,139103053717532),(1334,77380661434359820882550991),(1335,9408979020803646873781),(1336,9408979022454189686972),(1337,9408979020803512697013),(1338,33853944789827131569438764),(1339,33853944789827131569438781),(1340,15053047628335000698926),(1341,309521885453427062334417944582),(1342,68725584339004),(1343,222105241526313),(1344,74357830281905344559374511),(1345,1148557009375109293),(1346,38386863166017186210103340),(1347,9335151509363249086651),(1348,131400163344478),(1349,9445872508951535780027),(1350,604183655728356383366185123981),(1351,9076883578782177681577),(1352,108308875231240),(1353,4949363559935925648426428241616903),(1354,1824027674583752780),(1355,1783495277937418316),(1356,76473450434678256271859860),(1357,9335174030109158318237),(1358,1148557009912430780),(1359,14831755332),(1360,8486529173794392449040),(1361,4612194982366664065072),(1362,77078245480477032680317118),(1363,9261364504478491115668),(1364,9297978721614351212598),(1365,68725986992196),(1366,68726725247067),(1367,609136625549358428175966994566),(1368,3837386668332997222436),(1369,633902378359595187678180262094),(1370,9408979025203169960124),(1371,5192923331759285186911614091829302),(1372,69827377872990),(1373,8117490733720443977873),(1374,9445881522748665798861),(1375,7859141737249454276765),(1376,1144046262788169902),(1377,563007134804754509),(1378,130307430326404),(1379,4706088535477877643381044008779910),(1380,56628540227631),(1381,463901001544548359),(1382,468430992672694351),(1383,14462814868921438027822),(1384,9408979015306290380975),(1385,243207025469734916),(1386,727939573918184966781059522583),(1387,9002857884217955917981),(1388,4685981960860727042128),(1389,9445881522748464226476),(1390,76473782561672966145056988),(1391,9445872513900143747292),(1392,4612194982366663966773),(1393,1067410293070250052),(1394,468400752277233669),(1395,126455112474729),(1396,604184865318294815096062640276),(1397,604183654732200676539210301572),(1398,314470925601283960756278640684),(1399,7859159753297432559764),(1400,73753367372096930460377261),(1401,1080956277666684968),(1402,9445854496202495418552),(1403,9445854496203099398328),(1404,9003074085041173471396),(1405,69825901371479),(1406,9335174032860353700024),(1407,125906229469331),(1408,828748653166469253),(1409,1121526065091354820),(1410,9445854496202428293304),(1411,37480832969667857997201445),(1412,77380661294714143680905388),(1413,468430992874053668),(1414,73751264213560905471590485),(1415,8449437547608159789189),(1416,52232909922324),(1417,9224493560170953719986),(1418,1135037410910355612),(1419,544758000333941088814342766726),(1420,1121523316177100897),(1421,9408924968812025708689),(1422,9335137992517187502225),(1423,1031427680908943508),(1424,9445881521099398504670),(1425,37783433282891796286390318),(1426,77380587606841781669765277),(1427,9335178530960543547549),(1428,1121499673456427156),(1429,563017031214735413),(1430,69827176546359),(1431,572024230469492791),(1432,76473561187228334476247204),(1433,604184865318429938479590047876),(1434,69822679760918),(1435,69822679785494),(1436,1121516168345706642),(1437,604186074354943536045479108789),(1438,633902378359608698477062373582),(1439,81917643235378),(1440,29140413816852),(1441,67076786413621),(1442,77380144857966262831538351),(1443,138554573168781),(1444,9003056070092773687460),(1445,69823015346224),(1446,9408852908469007302810),(1447,1135039063399170237),(1448,508967238012370985),(1449,68726725247029),(1450,68723033915428),(1451,8892253978219175354504),(1452,468418346409451527),(1453,626452672681483754541674840092),(1454,1062977070777794597),(1455,1067415241073754160),(1456,5132068673496107718019775329861680),(1458,101165137199125),(1459,1148550411634647206),(1460,1148557009375502556),(1461,9335174032860353724600),(1462,8523224525002509721750),(1463,959367887847833764),(1464,9335174032860353716408),(1465,76473782561670214143615044),(1466,8449437548707872800916),(1467,76473745654667421699965096),(1469,31434395847458016482066455),(1470,9002857885317668872340),(1471,1031424932129874068),(1473,9408979025203304448222),(1474,8449455565305607004329),(1475,633901773564598946092073427101),(1476,8892371076208741654664),(1477,8523251547150365376678),(1478,9408911461862038323398),(1479,1837528577726980174),(1480,9408924972660920205478),(1481,38386715538020300621275180),(1482,604186074354943536044875022504),(1483,454893802491289620),(1484,727940178971584252433408524294),(1485,1040457421293019305),(1486,1179745),(1487,76473561164703735578198173),(1488,1842018980395655174),(1489,77380587633871626241040558),(1490,563017029805056045),(1491,28110661563314022130049030),(1492,16617114660564635238629881849370001412),(1493,563000534983090213),(1494,131957436235919),(1495,563000534513369133),(1496,47832447205383),(1497,69825498636310),(1498,57128534157826009028919432),(1499,37783101295548812942024745),(1500,9335097462319832539309),(1501,1148557009375518910),(1502,490949539357368390),(1503,77078208587000982170697897),(1504,130306356584580),(1505,631423777755100336306609701014),(1506,572025879535558743),(1507,68725986992148),(1509,468422194566078471),(1510,131406002446470),(1511,609136625549358436973200851078),(1512,100616656552071),(1513,4990047236500344315675665480597638),(1514,1148554810352263394),(1515,72544293960510362747117716),(1516,136354474942549),(1517,1153058410180968631),(1518,69825565777970),(1519,1148554810352263352),(1520,1148550411634647238),(1521,9445872508950931800237),(1522,68726255427661),(1523,1837521980522930254),(1524,9445872501803636400285),(1525,4464575992129231691817),(1526,633901769136772302177535696937),(1527,633901773527669423098173825172),(1528,31435871794153345201283110),(1529,38388006895682650913808439),(1530,454892702778163205),(1531,9408979023553500029150),(1532,9445854496202495025321),(1533,77380587633871627313913876),(1534,463901001544704022),(1535,1153060607526084765),(1536,9335174032860353331369),(1537,1153060606586691772),(1538,121510263562405),(1539,604186074354943536047626813637),(1540,5132066197616804108732484799856824),(1542,30528955996468540158156806),(1543,1139547611097129129),(1544,33539064520742),(1545,554003234286264407),(1546,495453140528439383),(1547,77078356151936474907336882),(1548,9445872508950931742893),(1549,139103322218702),(1550,8560118013149324804231),(1551,9371702663459204046949),(1552,4649011904371877331020),(1553,68725584339012),(1554,47832447107091),(1555,68727664713805),(1556,13503584176538181550119),(1557,1918587496001439842308),(1558,57180443762696),(1560,14315123789751604518916),(1561,139644487065687),(1562,139652338819167),(1563,131956697145449),(1564,26296165952668867930267652),(1566,508963937866604583),(1567,2515298598550983041090666382344268),(1568,68727664771117),(1569,10256777048639016419346),(1570,69826371084375),(1571,572017629976780822),(1572,38386900045993434027507756),(1573,1022438075987951764),(1574,1008928926910300366),(1575,69827377725493),(1576,819748050108334096),(1577,136905304703060),(1578,30829305680793252013326340),(1579,8486529194685113376822),(1580,1135008822265348150),(1581,191870819483724),(1582,468430992672366599),(1583,609138438975003848568770707606),(1584,9076870067985376010409),(1585,76473819184913245789298838),(1586,30224768984008543076139012),(1587,633900564749441755664700391478),(1588,17531416839961858464342022),(1589,508967238012510256),(1590,136905774579814),(1591,3320765255821304053764),(1593,468427693399597124),(1594,71939646596761015184359593),(1595,1107986125795221654),(1596,247606143699950350403966746630),(1597,4686022496006420889679),(1598,4464598510128509460533),(1599,6308945999),(1600,8523538511),(1601,30226798337552225449451541),(1602,103915929854108),(1603,454896551270432813),(1604,9002857885317668872356),(1605,1918587497101152796676),(1606,1783478785128718412),(1607,13503521126143398363185),(1608,1031424932129947781),(1609,77078245480485829779841196),(1610,27203967239140392348729348),(1611,68726725247027),(1612,1071983720276615337),(1614,9076870068535266394247),(1615,9076766459352336187558),(1616,463904850171043881),(1617,572025879736934455),(1618,309519165997544756920166334510),(1619,3837386668332997222408),(1620,468430991934488644),(1621,116561924366485),(1622,51682885427219),(1623,963883583311110295),(1624,9002835366219819024532),(1625,1328595429071634469),(1626,1787979635305652230),(1627,27203708975712865310138412),(1628,9076653869361651949734),(1629,4685941425714160394281),(1630,468429893160902701),(1631,224854221955118),(1632,4685941425713019543593),(1633,37782252628212985899728942),(1634,3837386693624247787561),(1635,56630687752199),(1636,161082346160172),(1637,68726725238869),(1638,90713736257586),(1639,69827377856572),(1641,572019281593335895),(1642,34156176249234388490338350),(1644,563003286044237904),(1645,68726255525973),(1646,68723436593188),(1647,34088820334630),(1648,572024229798355023),(1649,69825901322327),(1650,468429889603969032),(1651,3837377684775725506565),(1652,51682885640271),(1653,143617668984422448746939432964),(1654,508966138500743209),(1655,62126568210473),(1656,68726725271643),(1657,68726724976693),(1658,9076653868811761819798),(1659,117661570228375),(1660,572025879736934494),(1661,62126568210477),(1662,5719941592802475300182913255178258),(1663,468429891953074246),(1664,30829748429675369062522886),(1666,222109872152620),(1668,9408695262138332397718),(1669,554003234286264358),(1671,14647106637931078631428),(1672,1783460090746355756),(1673,2287666511357753499685),(1674,468430992672546863),(1675,25994192765705135744663556),(1676,4169432579004164341805),(1677,14647097629632178044934),(1678,14499559723435532320797),(1679,508963938873499696),(1680,2619671861042086060036),(1682,2576145825548438619956475047960624),(1683,3837377657284981858309),(1684,468412297619251205),(1686,15089828495700107870212),(1689,572025878461669447),(1690,69827377684559),(1691,37480242601799905253621788),(1692,12839492374438441771036),(1694,67133437463523811758016901513461768236),(1696,68727664844845),(1698,2089311044680208033113542966165508),(1701,76171181631383852504711209),(1704,626471413061253009550160543838),(1705,468418346275217413),(1710,122106156919084357356306482),(1712,1837519231542534222),(1716,29139474292756),(1717,454892702174257172),(1718,3136266277794537988117),(1719,17531416866987303042596868),(1720,15053115190025522962517),(1721,55528894341140),(1722,1148518522441531542),(1724,99515802632324),(1725,564567155623429275735309918356),(1727,9445881509553116250224),(1730,8389492795),(1732,222855504344233872805989597190),(1734,9372085499664435429404),(1736,139100503318556),(1737,3837283092687923503141),(1739,1148518522441482390),(1740,76169005104756330836492342),(1741,307038147393944828785136803868),(1742,319785261900906500),(1743,3763586205431351590988),(1744,69825297096763),(1745,29140078370836),(1747,3136189716049103593478),(1748,15053115172981817532478),(1749,3837242560841502760996),(1750,4021858607171692167176),(1751,2576173057811192995662985037332508),(1752,7383104138712711135507270292807700),(1753,572019281391763503),(1758,13429788191944442880044),(1759,1783494178157273166),(1764,563000536124137532),(1766,123709890199580),(1767,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64418c81e5143d 0x10a404384b08d6b 0x1acc37482ba8963 0x4c2bf86be8577) (w 0x15fe3128c2b01a2 0xec01a889f0329 0x217c2bf80191856 0x36fc1d183a90816)) (q (w 0xfec25882bb0da6 0x4245f280990c72 0x12c6045834b0472 0x18ec6248d3d0d69) (w 0x131c137854b0a7e 0x10a4245871b0eba 0x7a4135819484df 0x198c161887d14fe))) (q (q (w 0x4c452b8d0514b2 0x224205823704de 0x1431c83fb010e 0x122c38d861b0472) (w 0xd2c214810917ca 0x22c2588d710dae 0x18fc16186f2846f 0x189425e84bf0b8e)) (q (w 0xaec1fd832b0d3e 0x122c30d8935046e 0x22c1a584290962 0x3ec0848be50132) (w 0x2e4c61042378212 0x8e40988a548473 0x280420583a30642 0x42411b8be5019a)))) (q (q (q (w 0x9ae04584290896 0x2f94045823901ed 0x1bc207bc109046e 0x4a436886c719fa) (w 0x3dc1d1840b04e2 0x349c52f82070426 0x18942e284af1856 0x10a42258099098a)) (q (w 0xfec13584570116 0x152c31b82370c72 0xd2c31d81090a7e 0x295c119831081ef) (w 0x2642a580f70032 0x115c045842917ca 0x18e41fd834b04d6 0xc4207bc109046e))) (q (q (w 0x296451182c305a2 0x9ac31c83fb01ee 0x22c1a5842908ae 0x3de0848be50132) (w 0xfea11bc23b1961 0x339c6a2423994ca 0x12bc4fc89b1149e 0x7642b3426b8212)) (q (w 0x47c53986550732 0x22c250834a84df 0x324c4cd88ca8577 0x181c314894704c2) (w 0x1f8c40b823b051e 0x15bc5a843118bea 0x15fe07b87b08963 0x1f9c257891f0981))))) (q (q (q (q (w 0xb8429e89db0c06 0x1a04314886d0c9a 0x10f425b847d0fde 0x21946ba46b58bea) (w 0x2d4442f80cb0056 0xe8c1cf83a90816 0x2c22015c4b7030e 0xa3c11d868110ca)) (q (w 0x26c5498a648d7f 0x1afc6c686c790c2 0x1ad411d828f0056 0x4242bf85f50f4e) (w 0x11f415d834b087a 0xae04c879f0116 0x85469281110631 0x1e2454c87e88d6b))) (q (q (w 0xfec676809b046e 0xc9c53383850256 0x8de2fa8d371486 0x1ad608486b50115) (w 0x1b463b98b1d0fd1 0x1b4411d828f0d8d 0x1e9c11b81210d6a 0x3dc084847d0bea)) (q (w 0xd2c214843d0576 0x15fc015808b0916 0x9ba015c0990f3e 0x8de17486290bea) (w 0xb843d5860313b5 0x1ecc2fa868110da 0x10a413582bb0f4e 0x9a42bf834b087a)))) (q (q (q (w 0x1e7c045847d0056 0x64521426b8132 0x109c0878d371872 0x280431c83f707f6) (w 0x122424582ff1976 0x22c15d802b04d6 0xae07b81090132 0x2ec2045c53f027d)) (q (w 0xe7c1b04099845a 0x2645d040f78746 0x14cc2fc8ae88213 0x155c267413f8292) (w 0x31e2135c533028a 0x155c268426f975e 0x1d6215dc533028a 0x17e412e898f057e))) (q (q (w 0x15cc273434b8292 0x109e641872302ce 0xdae1b4836b0919 0x15fe2fa89b916f9) (w 0x18e62ec823d13b5 0x1ad62bf85f504c2 0x17c45fb85b117dd 0x18a432886530b92)) (q (w 0x2db42cd46c78956 0x194c1d885b101ce 0x172443a46d18956 0xbf432d816c8daf) (w 0x2ac0028a01184a 0x120c64686b30dd2 0x196e092801b08fe 0x2f62018c0690061)))))) (q (q (q (q (q (w 0x1b7e24e86db8c1e 0x1b74379c4bf0279 0x170c646824f175e 0xb3c32186410706) (w 0x1f2c5a987ec8def 0x190c189884a8e0f 0xac3ce4745984e 0xac32d87a08eb3)) (q (w 0x196e12383f907ee 0xd2e3f6834b0fc9 0x1d161fb83830e89 0x196e1fb831d0cb5) (w 0x2dfc425c9150f51 0x26c3ac865b10cb 0x170c127465b87f2 0x1e7c37b87b090eb))) (q (q (w 0xfdc00d802b0cb6 0x30e43a2465b87f2 0xd2c25b891e8def 0xfe404d802b0f6e) (w 0x30b21a5c3f70636 0x1a5c355812100b2 0x102c0438c39019e 0x6c123802b0746)) (q (w 0x9e23a2c3f907ee 0x1abc01f86a105fa 0x1c8244fc0ab1856 0xbf425c84dd0df6) (w 0x2245008c250b8e 0xb4c61c840b113e 0x10b46788a7d1882 0x28cc1a587451842)))) (q (q (q (w 0xfdc00d82470cb6 0x1bda1a5c7b107f2 0xe0c00d864305a6 0x1c941a544b987ee) (w 0xd2c14c87588697 0x1bde2948b488697 0x134427085290fcd 0x30843f283a30752)) (q (w 0x1704127812b097e 0x14f43208a7d0b86 0x1edc3e58707059e 0xfdc18d865b0056) (w 0x12fc63c47458696 0x2d4c1678baf049e 0xfe40508099045a 0xac3a2879f07ee))) (q (q (w 0x2d4c25c47458696 0xfe43a283830e0e 0xc6225cc34b07ee 0x1c1e1278c79037e) (w 0x1bd42e381670e45 0x1c1c16082cb0c4e 0x19e425b82ab04e2 0x30841d183a90816)) (q (w 0xdac351869f0056 0x5b2155c73f045a 0x9dc17e84dd89ba 0x160a313c40504ea) (w 0x9c4273812904fe 0x31e438381bf038e 0x1be213fc22d049e 0x9fc3a2c2c10596))))) (q (q (q (q (w 0x19e425b87231592 0x10b42e386270816 0x1b4c37682ab06da 0x8b43af869f0d46) (w 0x29c05081090132 0xac25c87ed0fb6 0xfe41fb801b0cb6 0x22ac4e742ab8696)) (q (w 0x1efc5ba8999029e 0x26c01587c9122a 0xaac147823b07f2 0xaac1fc809b10ca) (w 0x12e643a86408697 0x67c61044bf897e 0xb3c1c18a7d000e 0xd2c3cf419f96a6))) (q (q (w 0x196c1fc83f7033e 0xfe20cfc2ab04d2 0x67c3d842ab8136 0x14cc2a984d0833f) (w 0x189c17c8d5c8697 0x140448a010816 0x102a32dc0ab1872 0x4943c446d3868a)) (q (w 0x219625784c48fb7 0x21d62fa863904c5 0x192426a489f8292 0x52458f889f131e) (w 0x1ecc3d482990bea 0xc6c04d847d0eb2 0x67c48a83f907ee 0x18a43038356913f)))) (q (q (q (w 0x251c4658c3506af 0x100c1fc809b04c2 0xa3c11d85f508fa 0x1a045868b08917f) (w 0x17d401587c90f7a 0x15fa474c28f0476 0xaac13483110d02 0x2082188c8e9051e)) (q (w 0xaac5bf88f1922a 0x227c45f88e90622 0x159a188c19f08fa 0x47c32a806b00da) (w 0x1ba4084865a913f 0x323438d836f0d66 0x22fe18e847f0906 0x6c31a802b020e))) (q (q (w 0x67c3d083f907ee 0x25dc47e88be91d3 0x18d401587a111d2 0xfe41fb801b033e) (w 0x85c02c48bf8622 0x85e0158d1f185a 0x2e8c2d2856d0ced 0x193464283c30a7a)) (q (w 0x1a04314886d0956 0x1b4e06786d291d3 0x1bd2188c3110f3d 0x102c13f82c10596) (w 0x171c3138723084e 0xac10b8c21085a 0xdac34f875f014e 0x1aac11681090e7e))))))) (q (q (q (q (q (q (w 0x1a8c37686970d9e 0x35fa10bc0a10132 0x333213fc63508da 0x1e544c1834b057e) (w 0x85c12487a704fe 0xc4411680a70eb2 0x22fc3d0884b096e 0x6c18d819f0c52)) (q (w 0x85e3d983f907ee 0xfda13fc8e50d8d 0x119c1bb436b9236 0x156c4498653084f) (w 0x1e3c44c858d11ca 0x92618582491026 0x18d43c18dcd04fd 0x181c34089f50616))) (q (q (w 0x26c18880a70f4e 0x67c23e86df07f2 0x12840cfc7b3042e 0xc461ab88ca842f) (w 0x1bac1fd8d530cb5 0x1cdc39c873b0d62 0x1234229837d0702 0x67c214802b1842)) (q (w 0x30b21abc2170f42 0x10b614c80f1009e 0x102c06580bb0eb2 0xd5e1ab87830746) (w 0x102c065842d0f39 0x2d32216c02b0746 0x4044ed83770bae 0x1944255838d05c2)))) (q (q (q (w 0x18a42fa86810c9a 0x1e9c21680b10f62 0x115c22a8c210736 0x10f423e8357020e) (w 0xd5e10b819f0852 0x10b62fc81490ded 0x189e0a081471341 0x17d464482e70621)) (q (w 0x189c2a78457102a 0x67c23e802b0f7a 0xa3c11d8269042e 0x24bc6bd42e786ae) (w 0x28540be87c08623 0x1f0c3df89ed126e 0x22ac1418687161e 0xc444d688991612))) (q (q (w 0x8ec01587850176 0x220a2a7c607051e 0x189e1858899126e 0x5c449b8839001d) (w 0x189c67a828301ae 0x2f4405d86070476 0x97232dc28f0176 0x5dc45246b1976a)) (q (w 0x50403186b08d8f 0xa0c06b8899001e 0x1ac6303823b114a 0x5640bc89b30f25) (w 0x2dfc5e887910d62 0x3c06d86c68d9f 0x1b3c375c0b1017e 0x11f422b854f0cb6))))) (q (q (q (q (w 0xa3c11d819f087a 0x1f1a2a7c2e706ae 0x209a367c02b0d7e 0x1cde0ac81791366) (w 0x9a44e38bd10d62 0x1b3c35f86eb051e 0xd5c11d82e70a9e 0x1e7c0cf843d08fa)) (q (w 0x9fe340827e85cf 0x17445fb88e50da2 0x18a433a830b1746 0xd5e14986070d02) (w 0x6ea2a7c0db110d 0x1cb2358c21b0442 0x7434f8a010552 0x8b4084825307f6))) (q (q (w 0x1e9a154c6cd0132 0x2e841fd4217842e 0x12341c0873f0d7f 0x1cba246c4291842) (w 0x123469c87350552 0x4f2154c0990852 0xfd407b448d8db2 0xfec5ac8ba681ef)) (q (w 0xe8c1cf840b01ee 0x85c24e84291842 0xb9c167819f08a6 0x1d3c6de85a48d9f) (w 0x1b1439883a90422 0x2284190845b1a6e 0x1fb4214843d0702 0x9fc56887e688b7)))) (q (q (q (w 0xfec1b0809b0686 0x1a0425583c308b6 0x10f423e86cf0fda 0x9fe0cf8217093a) (w 0x17145b684e10f55 0xa4c07b82510456 0xea420580cb0f3a 0x10a40158c210746)) (q (w 0x114c13f8217093a 0x3de17382cf033e 0x3dc3d883570f39 0x10f423e802b04fe) (w 0x3de3c1819f042e 0x228448f85f111d1 0x1eaa13fc7ed0d02 0x102c27080cb16da))) (q (q (w 0xa4c61083a30752 0x8ac2e2875904fe 0x115c22a89d100de 0x10f423e80f7020e) (w 0xb9c123819f0852 0x171a07bc217093a 0x1b3c154427f89ba 0x3dc10b849d033e)) (q (w 0x12f409e421785ce 0x1a5c3a086d90b8e 0x42c16a872d0d4e 0x9441fd801d058a) (w 0x85c053845710ee 0xb9c07b8099045a 0x3de0cf84290056 0x42e2fc81491911)))))) (q (q (q (q (q (w 0x227a07bc0f70f65 0x98412e85df0292 0x126a0cfc5f505d2 0x85e4fa895d0776) (w 0x1d2a154c89911e5 0xa942e342c58ab6 0x9445fa86a7097a 0xb12152c3fb04a6)) (q (w 0x183c21242c58cfe 0xb9e30e842e85ab 0x19041c1861d1b11 0x21c39582d30c86) (w 0x101c01e83f907ee 0x6842de43578812 0x3c429685871722 0xd0c1b387e70786))) (q (q (w 0x1e4a0d0c6870676 0x8ec32d8b6d0686 0x3c41eb8c5088b7 0x116c0d083670fd2) (w 0x1e1418889ac8343 0x322c00981a10f6e 0x10f401e809b07ea 0x32c015888d08ae)) (q (w 0x26b405d83108343 0x13ba24dc7b70f0a 0x24dc30185950a52 0x52458f87e7131e) (w 0x116c48f87890686 0x116e015849b0676 0x1e24007823b0d8d 0x116c05d80b1017e)))) (q (q (q (w 0x22340d083fb0936 0x115c21e80cb0056 0x2e440cd898e8343 0x1eac2968587171a) (w 0x3c419d87ad0686 0x2bfc007419b8196 0x17c03280630ef6 0x66c4b2897908b7)) (q (w 0xf41fa8c8b0032 0x32c078804f08ae 0x66c6c483fa8337 0x3342218453007a) (w 0x2ec3c1419b8342 0x66e22b87590336 0x1b6c0cd82990f39 0xd5c20484070056))) (q (q (w 0x4fc48f419b8f3e 0x134a09fc31b0fd2 0xd5e4c781a18a52 0xd0c4c781a1104d) (w 0xc6c33c85f90292 0x5241ab87aa8343 0x6842fa884b0686 0x26c18d879d0532)) (q (w 0xac1fc83f7080e 0x101a0d0c0f70336 0x6843cf435793aa 0x267c5d182888343) (w 0x18a42fa86810196 0x1edc3e384090c0e 0x5dc007449b8056 0x271c39b8d9889bb))))) (q (q (q (q (w 0x15fc3d044e18fda 0x10f424d84e10d02 0x6843d384090196 0x223407b86df0336) (w 0x13746cc44e18056 0xcec203457f8fda 0x68c0fa804d0b4b 0x232c007805f02e6)) (q (w 0x15fc2fa886d04b6 0x32c27080b1017e 0xac446849b0812 0x66c0d087a7087a) (w 0x8e2026c0f70dbe 0x1154222833d1b12 0x18a445387830473 0x33c20387b10d02))) (q (q (w 0x1e9c0268409019a 0x68407b86df0336 0x8c4512404d8f3e 0x66e53e825107f6) (w 0x21b20d0c2cb190d 0x2e6c413425b8be2 0x90c5b644458cf2 0x28946df83f688ab)) (q (w 0x284054869f067a 0xf41678a7d0336 0x13d40ba88e48337 0x17c429484b310da) (w 0x16da24dc60308da 0x138629685870442 0x4645f782b71775 0x238a08cc8e50376)))) (q (q (q (w 0x15fe0b686f905f2 0x464329855b17dd 0x6842bf81dd11ca 0x8b43d5849b0f52) (w 0x1ec41a1846d0d02 0x1a6c37386a30676 0x1e74050803d0152 0x35b404d802b0336)) (q (w 0x3dc20486db080e 0x1340538783009a 0x126e14987a08233 0x96a222c4450fd9) (w 0x10f45d387a9057e 0xcec1a18321088a 0x1d641fd83f9007a 0x3dc20484070336))) (q (q (w 0x96e02681190db6 0xa9400e82cb18c9 0x8b4066887704a2 0x4641fc83fb04b6) (w 0x1024203803d0336 0x13607b802b009a 0x16a207bc44d0f35 0x8ec5b641198ae6)) (q (w 0x13602687b28337 0x1daa12dc0cb0811 0x5b2152cb6d0bc6 0x177c0f5444583ca) (w 0x9840cf814100e2 0x20e42fa825d023e 0x133c15f88ce833f 0x1974182827e83d7)))))))) (q (q (q (q (q (q (q (w 0x358213fc27504ee 0x29404f8a650d4e 0x5cc02f81a28ae7 0x216c29985b68aff) (w 0x5b232dc7d70fa6 0x182c63b46c783d2 0x8e410886c48d9f 0x35c4194858107ee)) (q (w 0x1bfc34d86f10ebe 0xfc0b686e70dde 0x9e426f81e90466 0x8e62058c4704ea) (w 0xc8c1fd801306c5 0x1b6e1918c948da3 0x16041fd83cf1aa5 0x1bfc34d875f0652))) (q (q (w 0x7a40b686e70dde 0x254c31083a509be 0xbfc43580cd0cce 0x1024203803d0056) (w 0x1a344bf4329809a 0xf3e174846d033e 0x8e236fcb7f0f51 0x122c24484850056)) (q (w 0x8e602682ff1402 0x17e412e898f03d5 0x15342bb866283d7 0x2c8c47b83211a0a) (w 0x1c6c3a883f51882 0x13e2375c61b184e 0x182c0bc8283125a 0x2242e384ad0f56)))) (q (q (q (w 0x22a40cd472b8476 0x1cac05580110f56 0xcec4c387a117a2 0x1cae30d82990816) (w 0x21c06880010155 0x1bac1fb84570e56 0x1ae424584890eb2 0x1bae0268d710d86)) (q (w 0x1f9c0a4852903d5 0xc844c386df123e 0xf5c09f41eb8532 0xc841b286df08b6) (w 0x1014078804f0532 0x1bac1fd81eb0196 0x1d6414c804d0c36 0x7ae6c887b0827f))) (q (q (w 0x7ac3c483cf0fd9 0x183c20183f3084a 0xd41b141eb8532 0x29941e7c3450816) (w 0x13424583f503d6 0x1e8209fc13f0eb2 0x1d6422dc3210dbe 0xfea09fc13f07ee)) (q (w 0x1d6409f845b88b6 0x232c0f981a2827f 0x42c02f854f02ee 0x1ec43d4800f0292) (w 0x42e05f80b10532 0x1b7e0bd85290351 0x139c422830102d5 0xd0c5cc856f0b82))))) (q (q (q (q (w 0xd2c3f486df0fce 0x3c0a4803300be 0xc84085891f0fda 0x2fc05882990056) (w 0x5ae04d83fb0636 0xe0438d86ed1316 0x26c05d83f907f6 0x1342458489027e)) (q (w 0x15cc61c413f8eb2 0x280436d86d107f6 0x1014067804d05fe 0x1224245813f0472) (w 0x36fc53d413f809a 0x20ec06883010d7a 0x101c01e8a4d0c36 0x7aa068c04d0812))) (q (q (w 0x1d645698323014a 0x21c0688407007a 0x4fc0268c810812 0x1b9a068c75908b6) (w 0x42c0b587891a3a 0xe0405d8c811316 0x26c1fd832107f2 0x3463ac80d1009a)) (q (w 0x342085c72117b9 0x3463cf813f0652 0x182c5cd890718c1 0x81436287ac827f) (w 0x4ac0d481a30a5a 0x5e45cd87a91486 0xd9c19d804f0f56 0x35c41be840b130e)))) (q (q (q (w 0x29c5d080071b4e 0x121406883cf07f6 0x1e84149804d0912 0x323c18c400787ee) (w 0x1c3ce416b8cc6 0x71c09e40078056 0x7ae16782550c7e 0x197c1b285a707b1)) (q (w 0x102c18c80350242 0x1b6c51281c7037e 0x1bc12a8231027a 0x1214068802b059a) (w 0x1b8c37f872907ea 0x122c244838106de 0x34dc1908323009a 0xf3e5cd87aa8473))) (q (q (w 0xf6620589870676 0xac191832103d5 0xfd4026861b01a2 0x12241c0836f0dc6) (w 0x8e20f5c04d0916 0x121424483810916 0xc620f5c04d03d6 0x7ac0034239943a)) (q (w 0x344627804c83d7 0xf6606583d888b7 0xf0c1eb82ad0955 0x13c03283650ede) (w 0x29c5b28a251b9a 0x1ec406883f90142 0x7ac22d884b07b2 0x1c026848908fa)))))) (q (q (q (q (q (w 0x13424287a70526 0x7437940078f42 0xb3c31f8255038e 0xab62bb85a683d7) (w 0x1e01580070f39 0x284054869f1b7d 0x7aa1ebc3fb07ee 0x186c1fa8dbf0dba)) (q (w 0xf455c83a507ae 0x2a446241eb880e 0xfe45d28da10142 0xf40f681eb10ae) (w 0x20ec20484071572 0x344026802b0c36 0xf451e41eb800e 0x116e6b6840687af))) (q (q (w 0x1c068840907f6 0x197e5478ba28ae7 0x1c72152c52d0549 0x2e9c56982cb0462) (w 0x36bc6cd83010c42 0xc8c526803d0702 0x2e9a362c3430642 0x17c44fd46df859a)) (q (w 0x1bae56f85330aa6 0x134362803d0dbd 0x3440038409080e 0x8c409e82528d8b) (w 0x2e9c56986e30596 0x34401586c517ce 0xc8c204803d07ea 0x101c0268c810642)))) (q (q (q (w 0x7ae2b981eb000e 0x199c2e1831304a1 0x7540dd45738cc2 0x1c22d84088d8b) (w 0x1e06881eb07f2 0x94c12881c50279 0x1c8463e8c8683d7 0xc0c3788b8f0b8e)) (q (w 0x1b9c37781e50cba 0xd0c13f827704ea 0x9fe245822d080a 0xdbc1bec37d06c1) (w 0x1b4406686a70db6 0x264015827f0816 0x122c24480d1000e 0x1b1c333402b809a))) (q (q (w 0x1a9c085427f91c6 0x42e19183210db6 0xae003802b0651 0x134244848b0db5) (w 0xfe4050809907ee 0xca406880070056 0x108c3d74007800e 0x14bc5e784f48057)) (q (w 0x34648384f0809b 0x1c242802b0f4d 0x116e00387ae8653 0x197640f86790989) (w 0x1b1e009801b13e1 0x267a368c47d1351 0x236449b81471156 0x180411d80bb15ae))))) (q (q (q (q (w 0x22aa36fc45b0bde 0x39c22d88d9028e 0x98446582448de7 0x2fc26e8286848b) (w 0x18044cf82450162 0x1bcc11d85ef1296 0x9163cf845b0dbe 0x88426ec0430355)) (q (w 0x80448383b70376 0xa0429788430ed6 0x180414382410bc6 0x1bce2978af48dbf) (w 0x1f6238ec1451299 0x1c1228295051a 0x1ca62c584f0848b 0x14fc49d83211261))) (q (q (w 0x1cb610d81ac8e57 0x16ea397c1250f2d 0x232c325821b0b22 0x192e17489668b23) (w 0x133a398c68d15bd 0x6ea39ac5530a66 0x25340dd47378ac2 0x7c44658b85131a)) (q (w 0x283239cc1a9035a 0x108c22d473b8686 0x1fb466d87e28e7f 0x1cb23a0c73f048a) (w 0x112c5f9472d8a6e 0x1cfc3a7c7a70e97 0x165403c47598e82 0x290440847978a5e)))) (q (q (q (w 0x2efc409853f0f2e 0xc845558321102e 0x176412e8937131e 0x116c05d85ef04c6) (w 0x2efc41f88128fb3 0x336c2f788170bfa 0x116c3ac87d90256 0x3ec3c747598e7e)) (q (w 0x1f6602f800e81f7 0x20e629b86b1035a 0x1cfc3ac8cdb01f5 0x1d6603187d881f7) (w 0x227457d852f104d 0x8fc3ac872d0d22 0x97413189370bb2 0x196405d88150bde))) (q (q (w 0x20fe242886a8fb3 0x12dc41f85c10cb9 0x1f6640a87d90256 0x24da41fc0191871) (w 0x211612e898f0f2e 0x24dc0dd823d15ad 0x1e5c256865c9097 0x211409581411096)) (q (w 0x20b41ea8ca9104e 0x1f6441985fd177e 0x12dc33c85ef0176 0x3ec40a897b102a) (w 0x3ee22d873f0e82 0x1f8c267844b0f01 0x2c7c211898f057e 0x17bc3f285350292))))))) (q (q (q (q (q (q (w 0xe4c2b4465d8176 0x13dc3a0c4d3099e 0x1f6640788170a6a 0x1cb641c80630e59) (w 0x20e610c81270ef5 0x7e433986130359 0x3c03181a303fa 0x177c41088390afe)) (q (w 0x24dc13185d9047e 0x15fe2f780bb04ba 0x1cb42bf85350e81 0xb7c172823f0fb2) (w 0x9744c78263126e 0x1ea22bfc5ef0176 0x108c3a7857f0292 0x3ec22d82450cba))) (q (q (w 0x133c11e8b148aff 0x17bc58f898f04c6 0x203a32ec1490a6a 0x1cb63c88423024a) (w 0x2f0426747418cba 0x2f1c207878e8e9f 0x15fc3a0809b0846 0x9722bfc45b01f6)) (q (w 0x20523a0c0bb126e 0x197404d84230ee2 0x6a40f887410f32 0x52457f8759035a) (w 0x3ec2bf881f0a6a 0x4943f140fb88b6 0x1cec409457f8f12 0x4943c9465d9022)))) (q (q (q (w 0x197424288350e77 0x19f4571864c8cbb 0x1f6621e89148ee3 0x205c19084af0ee2) (w 0x17bc13185df1022 0x11343b8879a9073 0x1cec2578915087a 0x197632e88390642)) (q (w 0x177c32585370a5e 0x14de2f782630846 0x5d40d4805f0099 0x108c29b8b6b0cba) (w 0x98c46585d90bbe 0x17bc201825d131e 0x1cec40845378c96 0x1dc604d88608cbb))) (q (q (w 0x192c39645378a6e 0x17c0d545378a6e 0x13c402681f783ee 0x212c56b81750bc6) (w 0x14bc2bf872d85d2 0x100c48f88650fce 0x1df241cc4230bde 0x184c0d58219024e)) (q (w 0x3c133817300be 0xba44258ad7047e 0x5042f788110cba 0x116c5858321028e) (w 0x2a72422c12b01f6 0x21122b3cab50ace 0x116c07d85370846 0x5042f7872c908b))))) (q (q (q (q (w 0x12b4262472d8a5e 0x212e1908403009a 0x6ac10c81210ef1 0x24ac297884b00be) (w 0x50409582e11196 0x108c201872d0f1e 0x3c0fb88428243 0x8f411f81bb1256)) (q (w 0x5042f7812104c2 0x1e52090c52f028e 0x150c57641f7824a 0x112421f82ff098e) (w 0x7dc48a84850642 0x300409087b90256 0x17bc29786170cfa 0x20e442284030e5a))) (q (q (w 0x3ec29b81410256 0x2042090c24508b6 0x2c2c3c98423024a 0xba422d85ff0256) (w 0x14dc09080fb0dae 0x1ea43b8845b01f6 0x263c32484ce8243 0x52439c424584ba)) (q (w 0x2bfc396c7590a6f 0x3ec22d81210a6a 0x48650e82ac81f7 0x2f0239cc2e904cd) (w 0xb626984cf005a 0x1d662ea85d904c6 0x21c23b8c3011075 0x20e6130825d047a)))) (q (q (q (w 0x15146524845926e 0x13400481569097 0x17240d481ab0396 0x3ec3cf485b8b9a) (w 0x21c62f4889a81f7 0x3152441ca5307ed 0x61c3e24887987a 0x231a07dc00701f6)) (q (w 0x108c3f147c5866e 0x16461ed85909137 0x14d40a487591139 0x2bfc299872c913f) (w 0x164c3018bf68e5b 0x229625987349143 0x1ce2453c23d0375 0x7e433b47398176))) (q (q (w 0x232c358858f0356 0x1ad614c86b505c2 0x227e2f7829b113d 0x2394358858f0cb5) (w 0x196e2cf863505c6 0x171c1fd824b0989 0xedc35884dc8497 0x2db415282411086)) (q (w 0xc0411c42a582f2 0x1376167872a8473 0x22a65a983f504a1 0x8b429f82cf15c2) (w 0x233e2b684f2917f 0xd4a474c1790dbd 0x33438348f38b26 0xb3c17f8b37019e)))))) (q (q (q (q (q (w 0x5e4026492d845a 0x24be30084b3009b 0x134a498c01d07f5 0x1eca49dc5c90baa) (w 0x252e3d3844b10ae 0x20824a6c8570fdd 0x25343a5896799b6 0x252a4a6c44b059e)) (q (w 0x252e07d82cf0d06 0xb3c3d4872b0f59 0x252e4a5897981f6 0x1f8c40788bf1025) (w 0x116c39f894a917f 0x25ee2258c4e9297 0x171c12784bb0c7d 0x203c40b822d0c36))) (q (q (w 0x210a4bfc2cf0fc6 0x5e45b682810cda 0x22fe45f80fa9317 0x1ec24c8c8dd001d) (w 0x14bc4c5494b9296 0x266e17c8cb69333 0x23224cfc73f0f4d 0x3c464c39300c6)) (q (w 0x178c12184d3099e 0x12b427249a1983a 0x2aac18d84d309cb 0xaa40a287ab0686) (w 0x5144d0828702b2 0x1ecc27b82a91332 0xa5430085eb0a6a 0x25ec22d894b07b2)))) (q (q (q (w 0x612154c0fb133e 0x25ec3f743d983e2 0x261c067826e9343 0x28411681870f56) (w 0x3ec22582cf12de 0x12dc369826e9353 0x25bc050822d059e 0x3ec16781870f42)) (q (w 0x252c154899f0896 0x291c2a6426f8f62 0x18de31b84c08553 0x10a4a5c3df066d) (w 0x1804026499f87b6 0x14d42f58bf8809b 0x1344c4885a938f 0x1734300829502f2))) (q (q (w 0x271c14a852f0de6 0x12bc31b824a90b7 0xc8442d87ab122a 0x9bc07d82470806) (w 0x116c4e387a908b6 0x13c1b1463784de 0xd0c06583fb16ca 0x204414f8321130e)) (q (w 0x22fa42dc45b19b6 0x3ec14f897f17be 0xa7c5ef48bf896e 0x216c66d88be92ff) (w 0x24b440b485b88b6 0x17ac14f86170bfa 0x61c40787e30a6a 0x14d42f58616917f))))) (q (q (q (q (w 0x1f9414f85fd125b 0x216c45f89a91342 0x268607d826f08b6 0x17ac4a68bdf12f1) (w 0x22fc4d0829f0de6 0x3ec137845b10b6 0x9be3d886370e7e 0x233a31bc423101d)) (q (w 0xbfc13f473f8676 0x231213fc69b0dce 0x6ba42dc2f905fa 0x176c39a41af85f2) (w 0x318a45fc5f10e62 0x154c56e88bf028a 0x29c50948cf8be2 0xf7c1bb494d8c9a))) (q (q (w 0x18ac4d0c3db12f3 0x1e9a398c7311082 0x210622d826f0d16 0x116c420867d1865) (w 0x271e20489a984de 0x100c57d88e90f55 0x27be3d0829f0196 0x27ba474c29511d1)) (q (w 0x2104137845b0cfa 0x9bc33e87b3138e 0x2bec13f49ef88b6 0x26a44e380cf019a) (w 0x2a40c389ef1082 0x9fa4fcc3fb01f6 0x61c57d89f90646 0x33406789a91082)))) (q (q (q (w 0x1ecc07d89ef138e 0x9fe22d826f0cfa 0xa7c37984231021 0x26a621187a69083) (w 0x9bc41a85e91081 0xca6194827f08b6 0xca4420cafb0f55 0x17a413f829f0de6)) (q (w 0x1bca194c26f08b6 0x186444149c7853e 0x92e19084af0496 0x92a4f7c8e50ca1) (w 0x271c414424b8bd2 0xa7c37987aa938f 0x9bc22d827f0bd2 0xca619487b28de7))) (q (q (w 0x17f414f892d0f51 0x9bc37983290496 0x3ee13f845b01f6 0x135a125ccb302d9) (w 0x108c3de426f8266 0x2f9c08583f684ff 0xed41d684aa8217 0x116e01381148653)) (q (w 0x206226bc2ff1941 0x1fa2379c52b0a62 0x27d2496c7e50a62 0x27d631486730776) (w 0x1f54133c32104cd 0x1f424fcc52b0de6 0x1b02506c34311b6 0x17a412e8b290992))))))))) (q (q (q (q (q (q (q (q (w 0xdd42188b3c8993 0x194426480bb08f2 0x18a414e85e9156a 0x15b438044798a4e) (w 0x1b061a186290ce6 0x2542380cbcd155d 0x30224a8c22b1356 0x33c20449ab8bd2)) (q (w 0x287e2f88b30942b 0x13c2511cc1f1041 0x5244524a258b2a 0x176c47648a58bf2) (w 0x154c43d8983087a 0x34427a48ed8be2 0x28a621e86e481a3 0x2892270c55b09c1))) (q (q (w 0x289630181bb1256 0x18b400f858b0375 0xdda51bc55b0bb6 0x156c0dd4a458b12) (w 0x194c51b8650948f 0x182c62f4a4f887a 0x172c07f843a94a3 0x7c42db443b8b9e)) (q (w 0xbac2c78ada94a7 0x7f45294a5591ca 0x16b62d68ada94a7 0x2c0a532c1cb0b7d) (w 0x299e29884b3180e 0x260c5ca81d1099d 0x154c2f885d30baa 0x133a539c5310d12)))) (q (q (q (w 0x133a532cb9514ca 0x19520e5cb950396 0x1cfa53dc62b08ce 0x156c2d64a9382b2) (w 0x20843148bfb0b5b 0x2a6634485e910c2 0x2abe4108cc51051 0x2a7255ac47d1069)) (q (w 0x17a43448bdb0b5a 0x16b634485ac95a3 0x10f452a89150f21 0x18a456885ad0c9a) (w 0x13ec54c80a7155e 0x17a43448bdb0a56 0x2b4641a87aa9533 0x2f6c29588411531))) (q (q (w 0x214254cc5e90d12 0xdac3ee843d0b5a 0x14ac54c87d5141a 0x1a242f4863517b6) (w 0x21843d445ad893a 0x228e451891490a3 0x2a6634485e9146e 0x224c522ca45003d)) (q (w 0x193c3cd85db0c56 0x17a43d48a9910d2 0x2a6642880a70d12 0x2454557843d10c5) (w 0x1a242f487a90a36 0x131a54cca9910c7 0x2abe28d81350642 0x1ea428d83210ec1))))) (q (q (q (q (w 0x14ac4314add857e 0x194a431cadd1532 0x1f66557853d0fb2 0x2e840854a998d12) (w 0x119c1bb839b07f2 0x136451b8651087a 0x12141168a150bd2 0x1a2409287911126)) (q (w 0x2912085cbb3019a 0x42c3278a7b0bb6 0x1e4444988c11032 0x1a242f48a990fca) (w 0x1bca085c863024a 0x42c3ec892d1182 0x2b7443186890b3e 0x14ac52789148217))) (q (q (w 0xf1c3ee8a0d0faa 0x1f4c24e86890bd2 0x2b8c2db43c79236 0x245c41f89868de7) (w 0x1f541b58b0b089a 0xdae3e9851b0f96 0x7c2ed84ad1105 0x4943c388e50b16)) (q (w 0x146c1e3836b0a56 0x16b408587d31236 0x6ea085c6890bd2 0xdae2ed862d1502) (w 0xf1e2f486291145 0x26a22d6c2bf0ec1 0x300c4a0410b8216 0x260c2ed8919099e)))) (q (q (q (w 0x14c42a986890bd2 0xddc1d785b48fa7 0x11d423389db0b1e 0x1fbc3c488e505c6) (w 0x139426647d98aa6 0x154c3ec816312b6 0x1a242f48531087a 0x23043d044e5814e)) (q (w 0x143c1a183f909ca 0x14c421e8bdb0f56 0xfcc3e986890bd2 0x154c5bb8a671352) (w 0x1e7c1f98a730bd2 0x3032085c79d0216 0xc8428d8c731796 0x42e08587ae89cb))) (q (q (w 0x239241fc52515f1 0x2b6a431cadb0b2a 0xbac43148838b2a 0x228e092879090c7) (w 0x20c03e81f5044d 0x89e351874483eb 0x1cda48bc15b1285 0x11d432647378c5a)) (q (w 0xc043b3491b8abe 0x250617f87a0925b 0x23e2506c26f049d 0x15b45a84a1582b6) (w 0x2082522c183146f 0x16b41e344e589ca 0x13943d485210642 0x2b441ea8521148a)))))) (q (q (q (q (q (w 0x28dc5c143c78f5a 0x148423e8c330bfa 0x1e741e387ad07aa 0x1be116806e878f) (w 0x239432887370ca5 0xf1e1e389a889cb 0x2f6c2b689410ccd 0x214424285270306)) (q (w 0xf1c3d388410bd2 0x6ec2b286528b5b 0x108c2d6456591ca 0x2e841a288da8b5b) (w 0x112421f83ab06de 0x1eb439bc7a719a6 0xf1e21185ad078e 0x8542d6c52118d5))) (q (q (w 0x15b40c188509083 0x1e9c57d87ab1082 0x1eb439b868b0c8a 0x1e741e3868b0c8a) (w 0x1a2e1908366878f 0x42e08583c70f3d 0x4b412743c78f5e 0x25c21c83f08e6f)) (q (w 0x90447582bd012f 0x10e60288194857b 0x153a420c23b1921 0xa340cd454f8526) (w 0x25061498c1c8337 0x239a522c68114d9 0x17e459248e78a06 0x1cd62f88734949f)))) (q (q (q (w 0x246a533c60b1501 0x70c524491b8be2 0x29b62868ca69493 0x3312539c6071925) (w 0x13f45db451b8a36 0x159e2f4856689fb 0x1cb24ccc2951331 0x19fc52a472d8532)) (q (w 0x13962f884e494ab 0x189a31cc23b0c71 0x17243ac4627851a 0x26ae29889aa8eb3) (w 0x196a0cfc2e9033d 0x14b4152465b8cfe 0x16463468590854b 0x2d62fa82e90169))) (q (q (w 0x132c58b80091589 0x177c32a85e50802 0x9742fa847304c2 0x2fa2265c2e9018e) (w 0x140460a45e5949e 0x196e174865a949f 0x2fb2045c5110115 0x17fc5b84a818642)) (q (w 0x2a740ea85669533 0x21c22b3c2e90c96 0xfea557c527053a 0x148451b49dd93ba) (w 0x205c41783d50306 0x277414e84231532 0x2a64430881a93bb 0x21844514a37853a))))) (q (q (q (q (w 0x2b76430880e958b 0x108c2b38ac5958a 0x2abc51b859f053a 0xa745ef49dd93ba) (w 0x9fc0928784946f 0x1f0c289829d0e72 0x9fe33e8321146e 0x1f2413f8aaf0f7d)) (q (w 0x2a7213fc10b13ba 0x25244dc88990ac2 0xa4433e899d008e 0x20d2023c23b0c02) (w 0x108c40b8291986a 0x42c20180471052 0x2ec36b404784fe 0x17544d546d785d2))) (q (q (w 0x11f44ed478595fa 0x13dc23c82e1106a 0x1f8c55b89150fca 0x1f9c459842310e2) (w 0x18a42fe824707e6 0x218440c47c38cfa 0x11e4174873a9167 0x21c440888b309ee)) (q (w 0x19f41f9829d0846 0x80455a88c29167 0x1ea427b84791196 0x1274360829d10e2) (w 0x143c33e85fd07e6 0x1f0c4d488b310c2 0x9fc023879d0f66 0x7dc40940478216)))) (q (q (q (w 0x11e6092878284ff 0x1e84360c7a7112e 0x230440747c38846 0x2dac27d89f904ce) (w 0x91c17480bb0dae 0xfcc14e87850d12 0xa743c28ac504cf 0x15435346d787e6)) (q (w 0xc8448a89f117ce 0x5540ea864e9167 0x3c400f80210c26 0x2ecc33380cb0ada) (w 0x2b7417f85e9090a 0x192c59485df0bc6 0x1f0c14e82e90176 0x33445988a28c27))) (q (q (w 0x2b741d58bb3019e 0x1b5c499861304fe 0x2c6433343ab8f86 0xeac309c7a7090a) (w 0x208a1d5c7c305fe 0x1eaa327c8131182 0x58c4db48239182 0xeac32788231022)) (q (w 0x1e7421187c30dae 0xa7c023c10b008e 0x194c3168a468757 0x3ea327c8e50ca2) (w 0x24ba36bc82f0a26 0x3ea3e1c8e901b6 0x23a643888b389f6 0x11c14f88710f65))))))) (q (q (q (q (q (q (w 0x1eb2438c0471166 0x1eaa497c3f30f0a 0x141c20186590f86 0xa7c43087a9125e) (w 0x20623e1c0fb0f42 0xfcc3d68a990f0a 0x1e1446d8636925f 0x236c409463787e6)) (q (w 0x218449783430c6e 0x24be4a786f68c6f 0xc8c34b86d903d5 0x102406780cd07f6) (w 0x1e7c2428187045a 0x24bc095825283d7 0x203c3e88811045a 0xeac31b850703d6))) (q (q (w 0x21c443087c30bd2 0x108c02380fb008e 0x14046368c0083d7 0x9121d5c0fb0dae) (w 0x14dc0a4889f01da 0x2082076c29b0bd2 0x3b442842458756 0x11c0f588b307e6)) (q (w 0x174c2ef828a808f 0x7ae2ed865481db 0x2e6c15283b719ed 0x11c3d7429b9932) (w 0xc6c4fd8654808f 0x282c43442a5887a 0x21a446886c48757 0xa3c4ce89b904be)))) (q (q (q (w 0x1b1628481908c6f 0x18da36bc91d0b09 0x42a31bc5f50476 0x1ce44af46c18d82) (w 0x1f9448f850f122a 0x230439d47398fce 0x2a64344873904ce 0x99e1f9829d0f0a)) (q (w 0x121413388350f81 0x1eb2133c29d1532 0x10f425387c387aa 0x177c0aa81d50caa) (w 0x192c6458b290022 0x17a404d810705d2 0x756067829d048e 0x49434580551915))) (q (q (w 0x75413f88a307aa 0x102406782471266 0x1e7413387a1090a 0xbfc309882283ab) (w 0x1ecc0ea879d0f42 0x11c08586c10f4e 0x16341bb410b8f5e 0x11f433e85fd1186)) (q (w 0x19f45ff8a9b0812 0x5540088c3883ab 0x91c083864b03aa 0x2c2a008c29d1506) (w 0x1e443c98c390032 0x17d417088d083ab 0x1ea4226891484cf 0x102412381d504ff))))) (q (q (q (q (w 0x1ce400889db08fa 0x17f430b84fb1532 0x99c33e85f50c6e 0x9fc3c14011853a) (w 0x4614e80110ace 0x75633e85fd13b5 0x26e40ea847d15a1 0x44264852705c2)) (q (w 0x11c04d829d0c2e 0x19f42fe83c70bea 0x463d7879d0216 0x1e9a085c1f916cd) (w 0x1e4a008c4230022 0x45a0eac7d5014e 0x443d74267886e 0x1e14283882e8023))) (q (q (w 0xfcc4e3824501f6 0xa7c474829f0bd2 0x1dba122c0110c8a 0x49c06580f100ca) (w 0x443d3829f1766 0x108c12280470136 0x82c37d40118f5e 0x232c41c40478422)) (q (w 0x91648d897c8423 0x13ec1fd82a507f1 0x2eea13fc011000e 0x1efa152ca831132) (w 0x2bca1e3c5230a2e 0xf1c00344378a46 0x2a4c33344c98022 0x159e24288db12a6)))) (q (q (q (w 0x1c2fec5230f91 0xe944b046138022 0x186424288db1aa2 0x17c45b946178caa) (w 0xe2419b46378aa6 0x4421b80068c8b 0x11f42d28b8c886f 0x19f617f85668b4b)) (q (w 0x13ec0e589d70c25 0x154c2f88011000e 0x18da345c4c90966 0xc6c5dc88cb06d6) (w 0x182c2a985f1099a 0x1a2a1b5c4b314ce 0x1ca2309c6130cfe 0x10f45298adf0ba6))) (q (q (w 0xc6c47683f71196 0x154c2f884b3099a 0x1a2e29187bc8c6f 0x184c31b867f0bf9) (w 0x1324008800709f6 0x184e008800715ce 0x6f40e886170d15 0x10f441f84d90b3e)) (q (w 0x12cc266831b07ee 0x13ec26485530be2 0x185e0088613000e 0xdac33e85230f6d) (w 0x4400384fb0992 0x12cc30b8b950d16 0x17c4008800709f6 0x2b9c30984c90aa6)))))) (q (q (q (q (q (w 0x2e521b5c011000e 0x184e259883f03a2 0x154c2f884fb15ce 0x185c31b8ae68c2f) (w 0x13241b5868d11da 0x10dc008800709f6 0x2eec270889886d7 0x240c51244378cfe)) (q (w 0x169459044c98d62 0x1ecc314867f0b0e 0x1386008800709f6 0x2e8c21e835907ed) (w 0x11f4203833b151e 0x1ecc33f8bbb1642 0x13842ea85db0b9a 0x1386008836b000e))) (q (q (w 0x442d2c9e1000d 0x208427f88288c2f 0x1a2e43788108c6f 0x1b060088517000d) (w 0x199a39cc50b1031 0x178c2b6828b05ee 0xcec06584f509e6 0x121430588db0812)) (q (w 0x1f2c33e87d08f0b 0x1b0636087a88f7f 0x19f446d8d9d0811 0x2da43d947cb890a) (w 0x2d9c0cc89d89047 0x154c2f8883f0cfe 0x1e9c27d87ca9073 0x1c1fd80a10152)))) (q (q (q (w 0x21c6149829a90df 0x100c270886f0f7e 0x12cc266831b06d6 0x13ec36085f10aa6) (w 0x2e1a270c011000e 0x1efe346855308da 0x1efc3988469066d 0x13340a584e10d1a)) (q (w 0x13ec1f984b3107e 0x17c41b58011000e 0x2f9a270c6c10aa6 0x20a43f788370212) (w 0xfec1fb843d16d2 0x89a084c4e10d82 0x2b2412780a10152 0x1fbc11688770132))) (q (q (w 0x23543ec47319052 0x19fc5b48869057e 0x133409585d50e62 0x23f4084831b0696) (w 0x17c41b5800709f6 0x4427086c10aa6 0x1cc666687348213 0x19fc4348a550f05)) (q (w 0x154c2f888fd0f66 0x25343c747bf8d82 0x18a433f886914aa 0x154c2f887bf102e) (w 0x4243d347bf8d82 0x196c4bb41098f7e 0x1f743e8867f10d2 0x154c2f884b70212))))) (q (q (q (q (w 0xfea084c36b0d82 0x102401e8da706b2 0x44003848511b6 0x954095834a8cb7) (w 0x9fc1fd82bf0636 0x9fe2a985f106d6 0xd2e134865b0f4d 0x199c26d81e918a9)) (q (w 0x213401e82ff11f2 0x1c24288db0cb6 0x196e008836b030e 0x2640b382270e0d) (w 0x1f8c17f88f9045a 0x2a41a5865b1022 0xdac0c3827f0142 0x42427086c1096e))) (q (q (w 0x29141bb41098f3e 0x2da4303845f08d2 0x44003850b1052 0x59e08484e10d82) (w 0x1cc41bb85d51489 0x8b422f8469057e 0x20a43f38b6910d2 0x142c34685530be2)) (q (w 0x1b041b5800702ce 0x59e008810909c2 0x1bac5e880d714b5 0x11b414988bf119e) (w 0x142c04d868d03aa 0x8b404c870683ab 0x142c3f3409985fe 0xafc0ea80990697)))) (q (q (q (w 0x59c13f80a111da 0x61c008800709f6 0x138436084b706d6 0x1f5204cc1090d1a) (w 0x138404c81098a16 0x211204cc011000e 0xcec32f41678176 0xdac1fc8407087a)) (q (w 0x180c5dd80990bea 0x18a433f8b2108fa 0x8420eac0110b4a 0xed402142118bea) (w 0xa641088b89151e 0x26c04c836b0806 0x180c314867f1642 0x1e0a021c1d50c2e))) (q (q (w 0x18a421e844d1116 0x19435a41d58cfe 0x129c093847d1542 0x86c2c785bd0786) (w 0xfe404d82990422 0x18dc33f868b03aa 0x4400384fb0086 0x22aa021c09906d6)) (q (w 0x2641b5819b13be 0x9fe28b880e83ab 0x1c27d867d13c9 0x1c0ea827f0022) (w 0x1e420eac0110086 0x49444b865d09fe 0x26400880070d16 0x136c3d5427f83aa)))))))) (q (q (q (q (q (q (w 0x315c17f895311b6 0x754345848504fe 0x1cb400880070086 0x6ea021c09906d6) (w 0x7562fa88cb1412 0x16f213fc5170e71 0x162c5c48c75133e 0x7540dcc1b90436)) (q (w 0x13ec2018a131832 0x26414c80430d1a 0x756008800706d6 0x26c10881b50371) (w 0x100c14c827f03aa 0xdac008800709f6 0x6e6021868d0132 0x176c4c1859106ed))) (q (q (w 0x22fc39a845f08d2 0x10c34681b90292 0x1942021c36b0132 0x4fa04cc5db0b9a) (w 0x14743f4413f8402 0x75628e87ac8373 0x1c28e80430f59 0x4ec3b240118022)) (q (w 0x5ba021cd7304aa 0xcec5484211806e 0x18a44e5885286d7 0x8ac14543c38be6) (w 0x11a609986a288bf 0x5e414a89990dbd 0x134024876a89b7 0x6cc382404d8a5e)))) (q (q (q (w 0x7ce0f981ba8367 0x13860bc860b17a5 0x11be231846f06ed 0x130a2c8ca6b0ca1) (w 0x176c5d145a59492 0x4fe09f8c988c2f 0x222232dc7450085 0x4ee09d8bf5064a)) (q (w 0x2d8232ec231011d 0x94232fc2bf062e 0xf54676468b845e 0x9dc01f840c8d1b) (w 0x2b5447c46b5819e 0x11cc4f746c1966e 0xedc1bb46df8be6 0x24ac19784f509e2))) (q (q (w 0x1774316862b0802 0x14a425985f30ba6 0x186454489588ba7 0x186453185db0bbe) (w 0xcbe19783768dd7 0x1e12382c17d0c9d 0x1cd6296873182f2 0xcb239cc0490501)) (q (w 0x1c14375470d8e1a 0x2ea2375c4730ca2 0x2fe2382c135025a 0x1c1226dc52f09b6) (w 0x220c36f4705845a 0x1efe31484730786 0x224a07ec0fd06ed 0x4b437a47d194aa))))) (q (q (q (q (w 0x1ba436047d9849e 0xf5c20346c18dea 0x5b21ebc4890812 0x4341278a0f0312) (w 0x1abc37380ad059a 0xbfc11686970d36 0x1abc056410d91f2 0x6412741898d2e)) (q (w 0xd1446648458312 0x220e51e840890df 0x220a444c52115c9 0x854444848510de) (w 0x56439f88da9113 0xbfc24288b50cce 0x368c49683189117 0x22ce4ab8406913f))) (q (q (w 0x115614980d708a9 0x199a45fc41f0f4d 0x1eec11448b39166 0x23360678a108453) (w 0xf5c640862518dd 0x954118801b063e 0x148c09a88b90ec2 0xf5e37d8a78863f)) (q (w 0x273412780190219 0x22fc3d1410d845a 0x21e2468c011119f 0x17c441f48798a7a) (w 0x2f42398bee91d3 0x240e11688b891db 0x184e2a985250c25 0x12d417682b10bcd)))) (q (q (q (w 0x118c1f38b690786 0x18a42f98bbb042e 0x156c0e685ba8563 0x24ae16687888787) (w 0x163c32886df0561 0x17cc10b895d08c6 0xebc1e142178c52 0xebe0da893c8563)) (q (w 0x1d6a1ffc3ff1231 0x177429e84010636 0x1b9236fc6510ca6 0x1b962f984010136) (w 0x181c56d82b11185 0x124459042b18b1a 0x24be0b189b2925b 0x2cea374c6e90ead))) (q (q (w 0x217443d8b770bb6 0x14c6298855315be 0x2fc23abc4951141 0x28ec2c1485d82c6) (w 0x293c41a875502be 0x22400d869b1366 0x21a415f88b904aa 0x26c45f58a390a7a)) (q (w 0x1e742578659026a 0x1ea426c8ae70b3e 0x11cc3c940898be6 0x22e415f82cd0ca2) (w 0x1642450c5f30f82 0x1e7445c82bf059a 0x8b43d486290be6 0xddc15888688b23)))))) (q (q (q (q (q (w 0x305c26183e70a7a 0x1f9c09a822b0b8a 0x12d457387c11142 0x1f0655e86290be6) (w 0x156c2398adb1255 0x17cc15f88690ca2 0x1894351455b8c52 0x8bc118801b14fe)) (q (w 0x4d445c876104aa 0xc643ce88a18a32 0x2eec2c382f70ab6 0x156e04485910f82) (w 0x20643f287bf1145 0x2242c8855b101e 0x156e2f284788113 0x2243d385918f3e))) (q (q (w 0x100c4b988348113 0x1efe27f885d0f7a 0xb343cd84730dbd 0x2e5c45c809b057e) (w 0x8b42f987c91446 0xe940f483d68dbf 0x23e4526866711b6 0x68436f848505fe)) (q (w 0x1eca36fc22d0f7e 0x1bac3c147bf95f6 0xc7c15f85f30f42 0x1e7409284850f56) (w 0x167c36f87bf0f66 0x16443d488d10112 0x1bc402a8ce48113 0x7a42c087550d36)))) (q (q (q (w 0x33c33389531902 0x24bc42682ff195a 0x2243d3431f949a 0x1b7e57288828113) (w 0x233465683031419 0x292c13746eb845a 0x32b4375824f119a 0xa4441446eb845a)) (q (w 0xf743b747bf8806 0x139410e876e8f83 0x1f041e185bb05da 0x1214330856d024e) (w 0x184c372832f0f7e 0x154c5b485f3048e 0x18ac31686190bba 0x156c3cf887b15be))) (q (q (w 0xbb40928a6a85db 0x6ea044c7a70112 0x1894569421d843a 0x95411884090036) (w 0x1bac3b081351172 0x206c45087d685db 0x14f4346432f842a 0x156e2f287828787)) (q (w 0x194a315c8ed0f35 0x32b40c443c38786 0x1ad4234824e8c5b 0x11a60d78cad045a) (w 0x1cda044c0890f59 0x1e82234c469045a 0x169c2b6895d0c0e 0x8543d988530a7a))))) (q (q (q (w 0xc6417b846914d6 0x11a63cf82150a3e 0x2d442b686770f65 0x494234847d0946) (w 0x85428f831905ee 0x11a6092855b057e 0x8544378889113d 0x1e7410a84691696)) (q (w 0x156c3cf82bf0112 0x7b40d94469824a 0x29ac28f83c28ab7 0x11a4044879d024a) (w 0xf0e06184008113 0x8da044c0890f4d 0x47a11bc473018e 0x1172200ca19151a))) (q (w 0x8bc45c445d98b6 0x15419289f088d3 0x11cc5eb8b268b4f 0x10246568d2c8dcb) (w 0x65c01b86de8dd7 0xde09a8db111de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(8,16979255381),(15,9187550532977523703905),(18,5152252031876799858599500044206227),(21,1843320),(22,73753035317191154599231637),(24,59243416400319521383055493),(27,4058904424797867758917281456288208711921827881),(33,3726512548007116963846),(35,224857711657009),(38,75264155684703895750516887),(55,46732935602205),(59,13825794191),(60,9408961004756541432034),(63,92918531563654),(68,77380587516760990008942679),(69,455616643811156765432519368796),(74,138551150149788),(75,117661972979867),(76,1153060608063275196),(87,86321663099012),(90,1139511872942481555),(104,628947897750361596845895303334),(108,118209647952019),(114,117659959222405),(118,1130507972356915350),(123,9371648620262064889941),(125,92915712581717),(126,75566055071188231870718099),(132,1035926878462746676),(133,9408924972111030116527),(134,314467600686210013469306142726),(140,4169432591649823129647),(144,4686022496006420889647),(145,10470162529),(157,468429890140667909),(159,76775645023141754001875113),(166,1153058409375260853),(179,9002839869819178000541),(181,906210496653181138926179958844),(193,1121527164602982497),(196,3099179116718851145732),(205,1040432131384615062),(207,626470203544975451130223108244),(208,55528894382125),(215,222105577119788),(217,4648863265240792809516),(220,1080963974248079414),(229,604186074354943536044875063464),(234,16107118697),(236,1067474069576982676),(243,30239925592079),(245,9335151509363719110844),(249,105015844151468),(250,72543223797123918272233608),(251,131951865233505),(264,10847144912193109417993),(267,42540468506038256817528218777825034420),(270,1085469776657350801),(275,2250741493062791380996),(276,1144046259566682256),(283,9408979013656217297053),(284,69827176136751),(290,633902378470293660471297564829),(292,5172640918832637084132904761294876),(293,252558206272996199300352745478),(301,10134208599),(302,846777897163456660),(307,8228238769199542075532),(309,9003096601389706879145),(310,468400752277250055),(311,314454301432251563378183651334),(319,126459139006569),(320,855785096552431766),(324,9076653869361651949718),(328,1144031960009285719),(333,72846304058985436350439593),(338,9408979020804250853557),(340,33853944789819433645621292),(341,9999974485),(342,4685981960860726591535),(344,77380661434357069821485239),(345,1135011022027194523),(348,9076897086833086128283),(349,1085493417432424617),(350,41543324348218522390642658449754120375),(354,631425893485956101556803969174),(356,68725651234845),(362,123159665344633),(366,37478951172067865758367772),(371,563001636642578458),(374,314468205776462259270004940841),(376,69827377741879),(378,572025878663061559),(391,628947897897719350262158770324),(392,544749234625593171526932471956),(399,314470623738813482018105909289),(404,1153045214430617799),(407,594280134270073415737671032873),(410,2039894),(421,1035927977974374454),(427,1035926876650659892),(437,109414628261896),(439,224306412503116),(446,468425493705179204),(467,38387453479846891496267846),(469,77380661434362020106969276),(471,12819284141),(481,9003002017000365523125),(483,125355600846953),(487,1031433178601300070),(488,1837530776884428881),(491,33854018585804027250196524),(492,1035927981732978822),(500,959366236768223379),(503,7932928714643804045462),(510,50583239294981),(511,75264340179174479833571541),(512,4949472510447700955404735215804564),(519,68725181227028),(521,14966907031),(531,1139532215585702045),(534,1040457421158785193),(539,9408979020804250853545),(540,468400752277372935),(541,9039904516195933970589),(546,10847144917140509089798),(554,127005875314835),(556,29017651170518961356374044),(557,6936718951975306297477),(558,37480131907821365579317276),(559,9076653868810755031091),(564,454896551673110569),(567,139103053717710),(572,1278049),(582,14315123785353289572356),(583,4649007398023202455628),(589,12416524342),(600,4685981958661636489257),(604,563000534983155748),(607,37782953708079374922121269),(612,348491517758056674844917771386238482727081),(613,1139527816062607517),(616,1062977070777794724),(619,572013781216305193),(621,75264635322567810335711382),(622,4612194982366664106037),(624,70126220951341721758015622),(625,9003096605238333579460),(626,9445872502353861918877),(628,68725181423645),(629,9445818464106941358256),(633,1071984270166769830),(635,1148554810352246968),(638,4612194981816908029993),(653,463926292661051433),(664,633901773859782885566607753384),(667,76473118411300978417803400),(679,104465886945415),(685,4649079440771954163756),(690,77380587498742194661343389),(691,70126220505421030774784055),(693,122609909424262),(697,572017632124248084),(703,123157517402166),(712,1153060607122743348),(722,20605305822063862181305002000046735396),(723,4169432590551452295173),(726,508967237542346793),(745,5132071145447509560596275303620756),(754,1153060607123431581),(766,1144006672785547369),(777,626471413245770012427306827944),(778,9445872477612233072813),(779,77380587606840682627981486),(786,468422192754098183),(787,77076068480927015890034836),(789,5192925808548198156428646615597084),(790,232759024621528827622867386372),(795,9371981942711529709673),(796,9445881522747390468275),(802,116562259910788),(803,62128917299292),(805,1139511872942538909),(807,77380587606848379209236637),(809,1153060608667254972),(811,56631157776406),(813,14905424104259827433478),(814,238705075378356243),(815,626473226745130295440045637693),(820,77682892848727232232439986),(821,37783101313563761207377956),(827,1153061708313116862),(828,1135032458745126981),(830,8560329651540653170743),(834,455617248347862551842549194846),(837,32989308690452),(838,508966138500882473),(843,213856219611140),(844,2039892),(845,216055242866692),(846,936835043887792261),(847,218254266122244),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,131956831363177),(856,132503634845865),(857,3252501),(858,423386197420032007),(859,3318037),(860,3350805),(862,3252503),(863,1842018981402550278),(864,2576118585728053008075234843394088),(865,3350807),(866,4169428057811008667684),(867,508963939007242245),(869,3318043),(870,3350811),(871,1040432131384664214),(872,9408965512751395758175),(873,5838921735),(874,3318049),(875,38085258954455229361668140),(877,3320796782121629925382),(878,3252517),(879,257519941138096730560994123782),(881,3350821),(882,626473226597592426628607352980),(884,3006759),(885,1842023930479960068),(887,3350823),(888,216057927548972),(889,5192893617573409530834350634713156),(890,217707194990636),(891,9003051565391419875492),(892,222105241501740),(893,224854020571180),(894,213861052039244),(895,216060075294796),(896,4990064567963310287404147288637574),(897,3837386691973973729321),(898,1764713253186938012756388855562244),(899,247606748421128088847904817158),(900,3350847),(901,1121499673590669445),(902,14315123807345938309124),(903,3252549),(904,3318085),(906,3187015),(908,3318087),(909,222657145061452),(910,9335097462319832473769),(911,9187577559523090243768),(912,224307217989731),(913,222108194734179),(914,6174711885),(915,33853465129440271045066768),(916,74357830281905344559308966),(917,4612194982366664106044),(918,1139543212245295273),(919,136349911810145),(920,70126220757662195010773079),(921,98967322140813),(922,72846303851795110653861975),(923,270245118056177705),(924,7342659926432953974919),(925,126454307012705),(926,8523251547150365327510),(927,1044962118283944007),(928,828761848916770973),(929,3219821),(930,222105442885678),(931,62126970707985),(933,4686035998007800537143),(935,604184865318429938479120285828),(939,1148557008704381135),(940,74659729681894428019957924),(941,3984965149812410720297),(944,3837377668281373466665),(945,138548934582325),(946,18135842856281024290144260),(947,18135842856281025699545094),(948,8560329705973257527462),(949,8560329705973257527465),(952,69827377741871),(954,116558702321748),(959,8154420226473410658320),(960,130300517253180),(962,70126220757660545743331415),(971,9408961000907847622825),(988,139648446742625),(989,17047216301),(993,16106922065),(994,5111771407403501709985383521550468),(997,70126220505421030774423556),(998,81919253839900),(999,9187519006128649724039),(1000,77380661434357069687218333),(1001,9335174030110769184956),(1004,119685870012375052243550249),(1005,100066027905078),(1028,136353737015382),(1029,77077544414117043620905126),(1041,1139543212245614718),(1050,6912983127),(1051,56631359103055),(1052,9408979020804251230377),(1053,69827377741886),(1054,779213455781740692),(1055,9003096605238333579428),(1056,125906363785349),(1057,1071984270166614182),(1058,207992062442818172809826680838),(1059,1153061708313116883),(1060,8117549263472565567628),(1061,37783101318059662709833774),(1062,69825297047574),(1063,34088551882774),(1064,15301517332),(1066,623994626029900987564490457236),(1067,69827377725500),(1068,1035932930072174726),(1069,2324537475457372700676),(1070,3837386693622234521641),(1071,495453140528439366),(1072,6778691604),(1073,77380661434351571055337629),(1074,468430992873914404),(1075,4464621033075656753200),(1076,9445881522748867313852),(1077,69827176415287),(1078,9408979022453115945148),(1080,8892371100950370640041),(1081,9076901567341157204118),(1082,5192928284427612446227116366004372),(1083,30240126828564),(1084,9003042556540749717573),(1086,3320765255823988736044),(1087,936828446616682629),(1088,9002970478057333629075),(1089,3468379728713200222212),(1090,9408695262688423854230),(1091,2292169807571370176393482675994628),(1093,70126220505421030774726706),(1094,101708449873960),(1095,1842001935952134150),(1096,105015844151461),(1097,9445872508949925167261),(1098,8781695141206178586793),(1099,139100503318685),(1100,140200551833772),(1101,136901412257846),(1102,9445854497302006636713),(1105,125354795368545),(1106,9335137995816191828137),(1107,99517816225964),(1108,37782916742520988477333554),(1109,12282159236),(1110,572025878662783005),(1111,68727664713757),(1112,117658213949526),(1113,609136323133165828765366542398),(1114,69822679760934),(1115,10537312390),(1116,454896551270432809),(1117,201766424133708),(1118,33854018585810625662386222),(1119,1744992),(1120,4685936918815998140457),(1121,9445881522749001547998),(1122,2140029502323630850052),(1123,623995533130310267332200071364),(1124,623994324093810170665763152005),(1125,139100905971886),(1126,391843407506776071),(1127,786516),(1128,16979329111),(1129,623994323909329235074650570885),(1130,32989040255012),(1131,572025878662799413),(1132,1121496924677243028),(1133,69825498636358),(1134,9076694401758298259591),(1135,9335097462319832735908),(1136,4058752127206357917734),(1137,34088551882790),(1138,139100905914525),(1139,463926291520200745),(1140,9335137998565105508516),(1141,75566866777478066511241399),(1144,1144039658134143061),(1145,9408915964910768808070),(1146,4612194980716322660393),(1147,69827377856604),(1148,69822679785510),(1149,76473634987712128990462130),(1150,53332018634781),(1151,454917442998018089),(1152,68723033915412),(1153,454896551404675113),(1154,9445818464106941382829),(1155,1144046262788087982),(1156,38387490413869084560539692),(1157,140204578291884),(1158,8523251547150365376687),(1159,68727664943149),(1160,563017031214342189),(1161,38388007008284184792236081),(1162,6778749013),(1163,4169419054460850004009),(1164,9187541525778134745284),(1165,9445872513899338244253),(1166,201764276387884),(1167,1026920776303419446),(1168,563017029805252677),(1169,77380144857964065217847501),(1170,81919790981188),(1171,9002857885867559002276),(1172,609136019573626447386241278120),(1174,77380661420846272550281435),(1176,46731727372293),(1178,217709342736460),(1179,103915996954781),(1180,508962288934977606),(1181,1112516666678870180),(1183,73753035317191154129543332),(1184,1044935730206638215),(1185,508962286787174438),(1186,9076870067985173766183),(1187,9002839869819446468756),(1188,77078356174455570743861416),(1189,8892344070006422151300),(1191,13221142548),(1192,74355727132368819156926515),(1193,572008833883758630),(1194,53332018831428),(1195,9076838540034976899143),(1197,13221199957),(1198,9445881522749001547966),(1200,38387896282777701094899756),(1201,30240126844950),(1202,4612194982366663966756),(1203,9371972879437114646613),(1204,68727664902197),(1205,7674638263315883761806),(1206,68725651243059),(1207,563000534983155732),(1208,8892267487367984693388),(1210,594278926303732229409510375560),(1212,1085491219885859022),(1213,572025878663045173),(1214,140202833862860),(1215,1148554810352263337),(1216,846777897162416149),(1217,9445872513900143747260),(1218,8855473099851636269140),(1219,6912925718),(1220,9076843046387410083975),(1221,636378257774015576790543966358),(1222,1022420481855627428),(1223,1022418282630906004),(1224,74356280539203979342659716),(1225,1080989263015518249),(1226,8523224525002509566087),(1227,495453140528324646),(1228,77682892871240829436764310),(1229,3320765255824324354092),(1232,132506252427473),(1233,544996034964398118),(1234,8523251547150365401238),(1235,74357498236005667501957255),(1236,2039904),(1238,9408668240540769550486),(1239,8117414159882394960005),(1241,56631627538470),(1242,9335151509363249086587),(1245,9076897086833086054523),(1246,9076870068535266418886),(1247,69827377872958),(1248,1135007172124975158),(1249,77380661402831873436532908),(1250,1135033560404377661),(1252,125355601207437),(1254,32989040254996),(1255,9408668240540568223894),(1256,46733808017437),(1257,68727060865041),(1258,1035926876180766772),(1261,77380661434359819607163062),(1264,1144039658134380649),(1265,15301812329),(1267,563012082606710825),(1268,69825297080375),(1269,860283745827127432),(1270,564567155771016743521914953876),(1272,508963939007627272),(1273,31131795439656287464644612),(1274,9445881522749001294014),(1275,69825498669118),(1278,37480722248671019093557292),(1279,10773389486384832880644),(1280,47832917008403),(1281,1117018059497611305),(1282,53332421550148),(1283,9445881522747390746814),(1287,69822679752751),(1290,571987392802971689),(1291,572025879736918076),(1293,68725651243067),(1294,69827176046639),(1295,9335137996365948010660),(1296,37480832969667857997201452),(1298,77077581330138582339649705),(1299,9408979023553701462238),(1300,633901773564567401644704571412),(1301,9408979020803647135934),(1302,3837386676580274069545),(1303,68725651152941),(1304,47833453879315),(1305,8389361723),(1306,468430992672219143),(1309,468430992672809039),(1310,243207025671061508),(1311,77380661380308928101482672),(1312,486445941273698372),(1313,468429892825489444),(1318,8523595835),(1319,60480052568151),(1320,71939646596753318401589398),(1322,9408979020801432281245),(1323,4612176966318350024741),(1324,4612172464368527114300),(1325,108312969494662),(1326,37782769240639187515318308),(1327,468396903785209861),(1328,631425591586668718407550746814),(1330,42540245369819033059736523455644205224),(1331,8892375605650314944687),(1332,69826370846779),(1334,4464575966839121977352),(1335,9408979020803646873781),(1336,9408979022454189686972),(1337,9408965508355497320620),(1338,33853944789827131569438764),(1339,33853944789827131569438781),(1341,9335151509363181977757),(1342,68725584339004),(1343,222105241526313),(1344,77380587052828650168033321),(1345,1148557009375109293),(1346,38386863166017186210103340),(1347,9335151509363249086651),(1349,9445872508951535780027),(1354,1824027674583752780),(1355,1783495277937418316),(1359,14831755332),(1361,4612194982366664065072),(1362,77078245480477032680317118),(1363,9261364504478491115668),(1364,9297978721614351212598),(1365,68725986992196),(1366,68726725247067),(1368,3837386668332997222436),(1369,633902378359595187678180262094),(1372,69827377872990),(1373,8117490733720443977873),(1374,9445881522748665798861),(1375,7859141737249454276765),(1376,1144046262788169902),(1377,563007134804754509),(1379,4706088535477877643381044008779910),(1380,56628540227631),(1381,463901001544548359),(1382,468430992672694351),(1383,14462814868921438027822),(1387,9002857884217955917981),(1388,4685981960860727042128),(1393,1067410293070250052),(1394,468400752277233669),(1395,126455112474729),(1397,604183654732200676539210301572),(1399,7859159753297432559764),(1400,73753367372096930460377261),(1402,9445854496202495418552),(1403,9445854496203099398328),(1405,69825901371479),(1408,828748653166469253),(1409,1121526065091354820),(1410,9445854496202428293304),(1411,37480832969667857997201445),(1416,52232909922324),(1417,9224493560170953719986),(1421,9408924968812025708689),(1423,1031427680908943508),(1424,9445881521099398504670),(1427,9335178530960543547549),(1429,563017031214735413),(1430,69827176546359),(1431,572024230469492791),(1433,604184865318429938479590047876),(1434,69822679760918),(1435,69822679785494),(1436,1121516168345706642),(1439,81917643235378),(1440,29140413816852),(1441,67076786413621),(1442,77380144857966262831538351),(1443,138554573168781),(1445,69823015346224),(1446,9408852908469007302810),(1447,1135039063399170237),(1448,508967238012370985),(1449,68726725247029),(1450,68723033915428),(1451,8892253978219175354504),(1452,468418346409451527),(1453,626452672681483754541674840092),(1454,1062977070777794597),(1455,1067415241073754160),(1459,1148550411634647206),(1460,1148557009375502556),(1462,8523224525002509721750),(1463,959367887847833764),(1466,8449437548707872800916),(1469,31434395847458016482066455),(1474,8449455565305607004329),(1477,8523251547150365376678),(1478,9408911461862038323398),(1481,38386715538020300621275180),(1482,604186074354943536044875022504),(1483,454893802491289620),(1485,1040457421293019305),(1486,1179745),(1487,76473561164703735578198173),(1488,1842018980395655174),(1489,77380587633871626241040558),(1490,563017029805056045),(1493,563000534983090213),(1494,131957436235919),(1495,563000534513369133),(1496,47832447205383),(1501,1148557009375518910),(1502,490949539357368390),(1505,631423777755100336306609701014),(1506,572025879535558743),(1507,68725986992148),(1509,468422194566078471),(1512,100616656552071),(1514,1148554810352263394),(1515,72544293960510362747117716),(1519,1148554810352263352),(1520,1148550411634647238),(1521,9445872508950931800237),(1522,68726255427661),(1523,1837521980522930254),(1532,9445854496202495025321),(1534,463901001544704022),(1538,121510263562405),(1543,1139547611097129129),(1544,33539064520742),(1545,554003234286264407),(1549,139103322218702),(1553,68725584339012),(1554,47832447107091),(1555,68727664713805),(1556,13503584176538181550119),(1560,14315123789751604518916),(1561,139644487065687),(1562,139652338819167),(1563,131956697145449),(1566,508963937866604583),(1567,2515298598550983041090666382344268),(1568,68727664771117),(1569,10256777048639016419346),(1570,69826371084375),(1572,38386900045993434027507756),(1573,1022438075987951764),(1574,1008928926910300366),(1575,69827377725493),(1577,136905304703060),(1578,30829305680793252013326340),(1580,1135008822265348150),(1582,468430992672366599),(1587,633900564749441755664700391478),(1588,17531416839961858464342022),(1589,508967238012510256),(1593,468427693399597124),(1595,1107986125795221654),(1596,247606143699950350403966746630),(1597,4686022496006420889679),(1599,6308945999),(1600,8523538511),(1605,1918587497101152796676),(1606,1783478785128718412),(1607,13503521126143398363185),(1611,68726725247027),(1612,1071983720276615337),(1614,9076870068535266394247),(1615,9076766459352336187558),(1616,463904850171043881),(1617,572025879736934455),(1619,3837386668332997222408),(1620,468430991934488644),(1621,116561924366485),(1622,51682885427219),(1623,963883583311110295),(1626,1787979635305652230),(1628,9076653869361651949734),(1629,4685941425714160394281),(1630,468429893160902701),(1631,224854221955118),(1632,4685941425713019543593),(1633,37782252628212985899728942),(1635,56630687752199),(1636,161082346160172),(1637,68726725238869),(1639,69827377856572),(1642,34156176249234388490338350),(1644,563003286044237904),(1645,68726255525973),(1646,68723436593188),(1647,34088820334630),(1648,572024229798355023),(1649,69825901322327),(1650,468429889603969032),(1652,51682885640271),(1653,143617668984422448746939432964),(1654,508966138500743209),(1655,62126568210473),(1656,68726725271643),(1657,68726724976693),(1660,572025879736934494),(1661,62126568210477),(1663,468429891953074246),(1664,30829748429675369062522886),(1668,9408695262138332397718),(1669,554003234286264358),(1671,14647106637931078631428),(1672,1783460090746355756),(1673,2287666511357753499685),(1674,468430992672546863),(1675,25994192765705135744663556),(1676,4169432579004164341805),(1677,14647097629632178044934),(1679,508963938873499696),(1680,2619671861042086060036),(1684,468412297619251205),(1689,572025878461669447),(1690,69827377684559),(1696,68727664844845),(1701,76171181631383852504711209),(1716,29139474292756),(1717,454892702174257172),(1719,17531416866987303042596868),(1722,1148518522441531542),(1724,99515802632324),(1730,8389492795),(1737,3837283092687923503141),(1739,1148518522441482390),(1743,3763586205431351590988),(1744,69825297096763),(1745,29140078370836),(1748,15053115172981817532478),(1749,3837242560841502760996),(1750,4021858607171692167176),(1753,572019281391763503),(1758,13429788191944442880044),(1759,1783494178157273166),(1764,563000536124137532),(1767,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c17484730801 0x29fc01b87cd0f3e 0x1d243d98a4d063e 0x4431a86fd0e36) (w 0x4943ce85190be6 0x1274044867f0b3e 0xc7e33f87b2806f 0x1d7c0c886ef0421)) (q (w 0x25842c0813119ca 0x4dc6b7421190d6 0x137c2e38191011a 0xc4c1768211095e) (w 0x1024203803d062a 0x27dc622830110d6 0xdc18f8a4d0c42 0x1e7428c849d0112))) (q (q (w 0x12bc4b040378b3e 0x1304098c1310b82 0x4de1c28a430702 0xdec2608131098d) (w 0xc7c09b84a706fe 0x167c3ce8519006e 0xde63f849d0112 0xcbc09a8dab0ec1)) (q (w 0x1b9411b82bf0fae 0x18a428c8795017a 0x171c25d81908263 0x1bbc37582a702de) (w 0x16143aa875f0de2 0xf428c85a70686 0x150c0f684070812 0x197c5a88ced0632)))) (q (q (q (w 0x10ac2038131042a 0x17cc008863508ba 0x10f431486590a32 0x8dc3eb4137894e) (w 0xe04676875b0f2a 0x14642538137070a 0x22430786930f86 0x1e740928037093a)) (q (w 0x4c60988406826f 0x4c45a883a5080d 0x1a4c09b83c50a32 0x2243078125006e) (w 0x30d201bc79d093a 0x11a2098c4030cfe 0x250c61e8cd50e8a 0x8dc3cf413799da))) (q (q (w 0x1c6c3d681370f06 0x183c349847f0906 0x146401b81250262 0x4de3ce849d0112) (w 0x4dc3d6854119d9 0x1e7428c80370262 0xdc251849d0112 0x2f437240378f52)) (q (w 0x19840f68580826f 0x8de05e87828423 0x3a153cc7f08b9 0xccc042878502fe) (w 0x19f426687cb0f12 0x1e6c3c985250966 0x5fc3c242ed8686 0x133404287a114b6))))) (q (q (q (q (w 0x12cc41f87cb0cfa 0x1543d987ab0a4a 0xe041b083670686 0x4431a84a7054e) (w 0x154c3ce81250be6 0x1274044867f006e 0x4ac41f87aa810b 0x1ecc5268a7f032e)) (q (w 0x154c2f9834306ba 0xf141e6871b080e 0x19fc01b879d010a 0x65a042c49d0112) (w 0x258402a8315025e 0x4943cd82ed0cca 0x4be41a840706da 0x20fc3f3889713a9))) (q (q (w 0x1bbc0b781910256 0x1b7c2c08da30ebe 0x21ac4b08301062a 0x17cc09786650cc2) (w 0xf441a836d0aa6 0x1ecc31084070812 0x19fc3ce8037010a 0x2163d6849d0112)) (q (w 0x6c40e38b7b060d 0x1d7c3a187091b7a 0x102441a85850eaa 0xa9c18c836d03da) (w 0x33b421e83850cbe 0x18d41ea8c6b094e 0x18a410a81250022 0x183c2cf86930cb2)))) (q (q (q (w 0x1e74042849d0112 0x2162f98037096e 0xbac174853b1729 0x19ec59385d50c06) (w 0xc642b6853d05ee 0x8545a88ced0cbe 0x1e0c239879d0f5a 0x1a4c314847d0be6)) (q (w 0x49404284a30262 0x1274044860f006e 0xdc291879c806f 0x44408789cc806f) (w 0xafc4228042810b 0x11cc327865103ba 0x17cc3d481250f06 0x1ad465680110c52))) (q (q (w 0x16443d9867f045a 0x7a43604043863e 0x23e417f82cb0cce 0x1602044ca4d021a) (w 0x20d4640816d0dd2 0x254c33380cf03d2 0xdc0c382ff109a 0x85a021c0430b3e)) (q (w 0x4363d987a10c0e 0x1e0c18584730c9d 0x19fc2f987a1021a 0x100c12381250f66) (w 0x1642086c043093a 0x43608687b30cfe 0x3c43d580cb0cad 0x1941498735017a)))))) (q (q (q (q (q (w 0x4945ce87a10f06 0x1e8439a87aa8223 0x10c01b810d106a 0x43636381888087) (w 0x197c31486930c55 0x444e68089057e 0x61c24e860f0be6 0x129c21e8cad006e)) (q (w 0xa640cf8782825f 0xd14086812f0f3e 0x32b400884070686 0x1eb41ea84a7087a) (w 0x4c601b8043024a 0x4bc3518ac90cb5 0x1e4411680330276 0x2cc05e87cd001e))) (q (q (w 0xf54098809b0182 0x4465681250f5a 0x126c01b40438086 0x19412d80f08167) (w 0x8dc01b80b3173a 0x222021c043024a 0x8b435a8cad106a 0x89433f85bc8167)) (q (w 0x1dfc3cd83dd0b1a 0x18d4411847308de 0x159c1ab40c18a66 0x49c06082ff0166) (w 0x61c00885330e5a 0x2ce0928043006e 0x18a429e86930ca5 0xafc18b865f0b56)))) (q (q (q (w 0x43425389cd087a 0x8b435a87ad07aa 0x127430785f30022 0x30609280b3195a) (w 0x11cc086c299033d 0x14da097c7950fae 0x1e4c03282990a52 0x1e7a098c76d0f0e)) (q (w 0x101c1a18131021a 0x4bc1ea84a7087a 0x2cc09380c10f9a 0x10c01b8011024a) (w 0xd0c1e787a08167 0xdc05984070676 0x33468740438086 0x1bfc0f48ace8167))) (q (q (w 0xcb2060ca4f1366 0x4361b28361002e 0x10141a18c2904ed 0x1c3c3aa8c3f021a) (w 0x120c2428c8d0dfe 0x1bc2097c3d508fe 0x1c3c646413185f2 0x33fc060413b821a)) (q (w 0x19fc59087ab0686 0x69a0b7c6290b3e 0x13644d9853902b2 0x28040678188833f) (w 0x165433d82f704ea 0x4ac0cf87ab0c06 0x273412782190032 0x2f4372865f11ca))))) (q (q (q (q (w 0x2e743c1806508e6 0x1ea40b787ad024a 0xdc30785f30022 0x11fc241848508fa) (w 0x8b431480430946 0xa642658782833f 0xdc10bc79f024a 0x28c40c4419f833e)) (q (w 0x47a11bc343198e 0x28941c382e300ce 0x133c38e831b0a7a 0x1eac25985290dee) (w 0x93c00c812b046e 0x1eb4097865f139a 0x1e0c23980bd16d2 0x17cc0088635024a))) (q (q (w 0x10c25084a3006e 0x8b40cf84b70c52 0x1ab4518869a80cf 0xd841b2801700b2) (w 0x85a00bc343198e 0x10c619803700ce 0x1664101897480cf 0xbac4728a730432)) (q (w 0x2e743c1813700ca 0x12743d087a902de 0x121423e81250c52 0x4be251847f0906) (w 0x3c199814b0061 0x2f4403280f101ae 0x2f43d08b9d0526 0xdc09781250f06)))) (q (q (q (w 0x100c61a80670086 0xe2426640438086 0x2c9a033c3e5071a 0xb343cd84730ba6) (w 0x222c127809b057e 0x12cc38e822d10ee 0x4be01b804309f6 0x22209bc5d513e9)) (q (w 0x20a424286b5195a 0x1f54239822d16d2 0xdc0c380110f26 0x10c13f81250a16) (w 0xdc13f834b0e5a 0x278c02140898086 0x4bc33e87dc82df 0x20e42a9883f0256))) (q (q (w 0x13ec01b85f302de 0x4be04487a10086 0x132c0cfc5170f21 0x22409788a50532) (w 0x2260218037024a 0x1e52097c51d105d 0x2240ea42038a3a 0x9fc02140898086)) (q (w 0x21a4158846e842f 0x154c2f9867f16d2 0x96e2858828846f 0x22401b82690221) (w 0x85c11b825b090a 0x2782088c0430112 0x10dc02184fb0e62 0x21c401b80890222))))))) (q (q (q (q (q (q (w 0x22401b84030222 0x44435480428223 0x153c44c813e842f 0x12cc1db871d06a6) (w 0x85c0b78c991736 0x10c27d80890222 0x107c3d38403006e 0x1ac17581da806f)) (q (w 0x13c402583528087 0x182c65c408989de 0x622088c179051a 0xdc3d7413f810e) (w 0x166a0edc42102df 0x10540fe84ed076e 0x19d433b85dd01da 0x10d423b40ed8c0e))) (q (q (w 0x47c08a838b0952 0x21cc63342178106 0x5e429782951332 0xa043368af4846f) (w 0x1902146c8430ba2 0x16244de42a78896 0xb8e0ad8cea8563 0x622175c53d12d1)) (q (w 0x1a7c49a8dbf088e 0xc1e1c1854c85db 0xd4a18fc39f080d 0xa1c2c4841111ba) (w 0x602197c4f109ea 0xcce27884ef0096 0x29021a2c41f0f45 0x15d433343578642)))) (q (q (q (w 0x141c654435d890e 0x164c1a78b8c86db 0x2f842b58676870f 0x1cfc20343898d0e) (w 0x18a4349438d9572 0x69a1dbc6530caa 0xf3e0a584d30046 0x17fc259852709dd)) (q (w 0x2f840258b668803 0x10ae16b8736880b 0xdba21bc62d1105 0x443ef44478882) (w 0x1d4c2a8445d8fc2 0x149c26944698df6 0x1cf41008a5088df 0xc62239c1b502fa))) (q (q (w 0xbac268449b859e 0x954128812b0b86 0x250403f42eb859e 0x115414981790352) (w 0x4401b87f280ff 0x130621083368977 0x101a266c55311d1 0xe041be44ed8852)) (q (w 0x2b3419f836086fb 0x14de00d89f28a33 0x1506314867f1305 0x29c432a855f17ad) (w 0x2a468b454388ea 0x21f22a7c22d0142 0x28468d45518746 0x15ae1818a688abf))))) (q (q (q (q (w 0x2d2a2c0c4411559 0x161630d82ff1226 0x1c92194c32906a5 0x7f42ce458988a6) (w 0x129a0fec4f509de 0x33c420344ef8896 0xf5423f84a68b23 0xf0e2fd83c28b27)) (q (w 0x18bc31884c91719 0x2c842c3852d0bb6 0x30c57744c98d0e 0x166e4b688b88b33) (w 0x442d3c44b1065 0x17762d78b028ba7 0x258a158c34f0561 0xecc03d45f382c6))) (q (q (w 0x85436243b38106 0x126e10a849a8c57 0x452316c4b30ed1 0x412048c0910126) (w 0x151c3214093886a 0x8b45aa410585b6 0xc7e1ce831e85b7 0x45e08b82b3023d)) (q (w 0x28a2159c37b0659 0xdee1fd83f90636 0xe762f584b308dd 0x6ea237c687147d) (w 0x241c528464f8402 0x193a328c41108e6 0xabc2df85bd03ae 0x133c46484d28c9f)))) (q (q (q (w 0x25c15c46578296 0xae611982e2812f 0x83e290820f0b55 0xca232dc5eb1609) (w 0x12cc20084f10096 0xac2200c5ff0a4e 0x155427142b18c12 0x2f8420283528cfb)) (q (w 0x1b16387810c8d83 0x2b2a363c06100f5 0x181451346df946a 0x1ba62c684990dcb) (w 0xac2375c31d12a9 0x84433242b18a4a 0x19841d283608423 0xd32378c487078a))) (q (q (w 0x1bde1b083670072 0x1c2624383c5094d 0x183412180e1050d 0x7b46d08cc28e1f) (w 0x1c7630d86651572 0x2af2392c62f1565 0x804461472d8cfe 0x1cc631486751746)) (q (w 0x167239ac2b703e5 0x53c5ba459d8402 0x1cde1478d750162 0x1cf60148395066d) (w 0x16f433886310d61 0xabc0e681f28d63 0x243c2e1842a83e7 0x13cc209828a8e7f)))))) (q (q (q (q (q (w 0x182c29681791086 0xd4c1da8aa48517 0x1d6e2fc8af08e87 0x1da63058351134d) (w 0x26523b6c3eb11f5 0x8ec147877f81b6 0x1e1c420800e8f0f 0x35c39b830e8f0f)) (q (w 0x1e1c2fc860b051e 0x251c4e7830e8e6f 0x2c43c347898476 0x1d8c12747378e6e) (w 0x1e1e09187a68ec7 0xa5c293828d11b9 0xa36024817f0c16 0xe561cc83951605))) (q (q (w 0x22f2173c44305cd 0x78c2d083a90852 0xe1418c86650cc6 0xb3c42b861b12d2) (w 0x168612088908733 0x154c2718c050999 0x1f062e188b48f7f 0x21542788175126d)) (q (w 0x5240168759163e 0x14b414c84b30bf2 0x5ac1c288ba8f87 0x10a430d88570c7e) (w 0x20ec1d4861b0c82 0x111413b416b937e 0x1a04398442984ea 0x2472222c46d0be2)))) (q (q (q (w 0x18fa3e4cc8f141e 0x70e16883190386 0xdf447b837f1779 0x1f3662484068f97) (w 0x22023eac1ed1571 0x173430b47d78bf6 0x159623a85648c2f 0x14c2309c5f10c25)) (q (w 0x7cc32745318bd6 0x150e31485428c9f 0xe2211bc5ff046d 0x140c42e4389880a) (w 0xcbe305832e8a07 0xbaa3eec50b104d 0xbae00384fb129e 0x2d4c25c853d16b9))) (q (q (w 0x208e167831b07ea 0x1ccc08b81d1023d 0x2d1c0ec811683a3 0x32c22f85c683b3) (w 0x186c4df840b05ee 0x117c6138d9e88bf 0x101c2458c450c36 0x13c40f88332880f)) (q (w 0x18bc49643338b72 0x22644e1445f8d0e 0x7c427847338c0e 0x20e630185db1216) (w 0x161c22f89a11209 0x19d2420c68709f6 0x6b40c2885904fa 0x8c3178491034e))))) (q (q (q (q (w 0xf7c19b800906ee 0xaec0a285bf07b6 0x2b9c13f82210aae 0x1a1c27d81b51082) (w 0xa2c1c483c684fb 0x142c3d5428b8b0e 0x100c39988990516 0xfcc003827d0d0e)) (q (w 0x1eac28580068517 0xaec36089e28577 0xe260038403092a 0x19dc1e3810b1215) (w 0x1a1c2c384c91642 0xf1e1ed83c08217 0x16f42aa81991665 0x12a45a641998b6a))) (q (q (w 0xf1c0cc83df06ee 0xadc33885c90baa 0x242c004804b008a 0xfcc0fc81850376) (w 0x1163438677108e 0x8b400884610ec5 0x21dc04d811e8097 0x2d3415b82ef0202)) (q (w 0x4ac0a481090096 0x1c431786711276 0xf7c1f18377066e 0x2b9c27d801107b6) (w 0xa2c085834b04fe 0xe243438677108e 0x341f9800704fa 0x12c5a641018012)))) (q (q (q (w 0x21dc04d8114830b 0x61425583f308f6 0x134c09581490212 0x17242ea833700e2) (w 0x193c2aa82250e6a 0x4042da85bd0d62 0x2b9c27d80110012 0xa2c085834b04fe)) (q (w 0xe243438677108e 0x4061f9800704fa 0x16f40ff822500e9 0x1d8a03ac3db0782) (w 0x3f20c2c22d0022 0x42400781850096 0x2b9c09581490296 0x1c1bb834b04fe))) (q (q (w 0x1cd454f8b4c81fb 0x134c18d8337079e 0x19c42e485d501fa 0x248c03a83770c5e) (w 0x211c022810106aa 0x1a1c27d84030cee 0xe24085827f15ce 0x1c14583f304fa)) (q (w 0x1d62858792808b 0x1d400884e90f61 0x1cf408e40fd800e 0x2d342f0802d09a6) (w 0xabc15b84610876 0x42414c8b848203 0x2b9c27d810101fa 0x42c2c6837704fe)))))))) (q (q (q (q (q (q (q (w 0x163c0dd82af0712 0x1c1f9827d008a 0x2c6c038811a8203 0x52c08480fd0096) (w 0xabc080812b0292 0xd2c13f8ae7056e 0xddc2c781bb0516 0xe2408580450b1a)) (q (w 0x12e00383f304fa 0x1d2038c0ff01f9 0x2d342308877014e 0x4ac0a4810900e2) (w 0xa2c1a5827f15ce 0x16341bb858f0376 0x270c2eb810b008a 0xe241f9827d0096))) (q (q (w 0x2b1a038c687000e 0xcdc01185b30012 0x1754038893b099e 0x13ec02589c30b92) (w 0x9fc573828b0d0e 0xfcc13e83890216 0x116022858f000e 0x11434383df0955)) (q (w 0x29c43b404b8712 0x134409581490212 0x12c235839100ea 0x9fc1a580450aaa) (w 0xa2c1c4810b15ce 0x1c27d83f304fa 0x12e28e882c808b 0x116003804503a9)))) (q (q (q (w 0x1d3a038cd9f0b8d 0x12cc2fc842d0292 0x3fe0ea800681fb 0x12241b786db0d7d) (w 0x13ec1c68c271a6a 0x40611885c3000e 0x4043f68c590535 0x5ec01980110806)) (q (w 0x100c43887ee8203 0x15b42038c588213 0x326414d860b0676 0x136400884031736) (w 0x122438d410b896e 0x171c3918c81071a 0x1fb408dc61b184e 0x4408481010216))) (q (q (w 0x136407f800709f6 0x46a080c17b096e 0x42626c800709f6 0x424085c0110f61) (w 0x404116817b096e 0x1e7c02287b3008a 0x1c27d83f301fa 0x63c3ce41018012)) (q (w 0x42634f80190026 0xf5c3e4893503d2 0x136417f8b2d0386 0x1c4119861b0066) (w 0xe3469a8c270912 0x136400384fb0c36 0x1f1a08dc2ff1402 0x167c08d411d8a46))))) (q (q (q (q (w 0x1c008811d01fe 0x42208dc101096e 0x122411989350f92 0xbc459681c3116a) (w 0x46c0ac8c2505fe 0xcc26c80ff0b3e 0x47469a861b184e 0x42600380110202)) (q (w 0x110c03882350db5 0x136408483fb07f2 0x186c61384b70066 0x44080811d1a6a) (w 0x1cdc3da4109800e 0x47208dc5230f6e 0x1c08d801105d6 0x844244836e8297))) (q (q (w 0x46c0a58ba10ebe 0x186c6138d350212 0xcc26c80ff0b3e 0x1c0088101023a) (w 0x11400381010bfa 0x1532080c00713c6 0xbb43a988f7174a 0x186c05480a11742)) (q (w 0x46e4f180068213 0x102c038808d0db5 0xfec1fc83590886 0x1c60038517184e) (w 0x13ec20184e10f41 0x46c2598101000e 0x1b4c00385230f3a 0x34d430d80708203)))) (q (q (q (w 0x8c2d981ac80e3 0x52407e87c3099e 0x47625985f9085a 0x1e7a022c0450f65) (w 0xa64038c0710212 0x42630d8c271a6a 0xfcc084811d00e1 0x13642cf84fb0022)) (q (w 0x309c69a8007096e 0x1c291879d0c36 0x3fc08d8101008a 0x11615d80110f62) (w 0xb5c66781c711a9 0x203c473881080e3 0x40600887f481ff 0xa8413a41099006))) (q (q (w 0x1914199411d8546 0x12cc30481510292 0x17e429284e3107e 0x4401b87f68297) (w 0x6161d18d3282f7 0x63e1d0839f1571 0x178c120826b0375 0x7940f684e68333)) (q (w 0xd94159836284d7 0xa2e0bc832e84fb 0x2a9a14dcda313f9 0xe941b242a38b96) (w 0xaee11d83ee8567 0xbae2a58cbd199d 0x16a2176c4850ee1 0x872177c4a70da2)))))) (q (q (q (q (q (w 0xdd423b421d8446 0x1714381422386e2 0x10445cd432f97fa 0x8de32c8269046e) (w 0x662199c06b12e1 0x9a444641998ba2 0x23aa1acc18706ab 0x1a521c4c1bb1216)) (q (w 0xc7c1b7438d8c52 0x129c1bf863c8723 0xbf4350439f889e 0x83e2a3820e8743) (w 0x23121bac3750e49 0xe04490409f813e 0x58c3e086628703 0x145434643a385fe))) (q (q (w 0x15d44fb8cd48783 0x8b445c82c10b5a 0xf0410a891705fe 0xd461a8880a8783) (w 0xf1e25985250eb5 0xf3e301862f0ce9 0x1e221edc44d0ff9 0xf8e2e785d7051e)) (q (w 0x2b450082fd1a21 0x4f437086dd0d6e 0x1ad421b43ef8032 0x40601b8100880f) (w 0x16a2205cd1311a9 0xae2216c36112ae 0xa3c5b742b9846a 0x35e457544438476)))) (q (q (q (w 0xdd624b8374889b 0x1c441d839f1725 0x283c0f740718c36 0xdc00887f883df) (w 0x11ae1638a1a88c3 0x124640680450ffd 0x12563c680450f15 0x952264ccf310f9)) (q (w 0x11443c544e1838e 0x5ec40244e78896 0x12ee25d88008b1b 0x252a080c1011005) (w 0x149c07e45b3805e 0xa540cc828a81fb 0x666259852714ce 0xa2e0bf87390f9d))) (q (q (w 0x24642dac31b1555 0x7c14b865b0b5e 0x1ec434c84b30a4e 0x16fe1f986988b5f) (w 0xa5c14686910cb5 0xa362d7849d0f9e 0x196c142866d0d21 0x12742ff829701ae)) (q (w 0x90c29384b3003e 0x7e2d7828d001e 0x2e52142c04d09b5 0x2ce41c4428d8ad2) (w 0x2c0c2b185eb03fa 0xd4c27a817d0662 0x149c2ff800906e2 0x10741b985af0966))))) (q (q (q (q (w 0xf920fec01f0016 0x2aac3d143898762 0x231c469831b0f62 0x149c25985eb03fa) (w 0x194200fc01f0b5e 0x5e45cd8285046e 0x149c25985eb052a 0x8de00887a483fb)) (q (w 0x7c20e83b18f46 0x1f4a00fc4210f42 0xf9639b8c0f0c26 0x205226dc5c312d1) (w 0xe5c0ec45af8846 0x1cdc2f58b03118e 0x22122e7c5270966 0x1756455800f0486))) (q (q (w 0x75c10b87470ef1 0x8c14684cf039e 0x1cf42ea8331005e 0xa2c45b85cf0636) (w 0x13a403c878f0cda 0x196c3de88130d22 0xa5c21184210f46 0x149c25985eb0b5e)) (q (w 0x1e8400f87370f3e 0x1e8c00888008047 0x107401184230842 0xffc1f24023803e) (w 0x12cc34485530a62 0x186c4b4402f8a4e 0xaf203cc79f102e 0x108c03c41cf8c66)))) (q (q (q (w 0x2f5439b8b030a7a 0x1e601785af0966 0x75e26785b314c9 0x106425485b10801) (w 0x9ec0e742178d1e 0x2541dd84f506ee 0x45c25584010652 0x149c25985eb0bfe)) (q (w 0x1c7c01780090e6e 0x155419b8cab0e7a 0x75c2ab81bb042e 0x149c53387370d1e) (w 0x2562f584b30832 0x73e31984331625 0x11ec47582b50229 0x25c04a81cf07e2))) (q (q (w 0x32ac19b82410016 0x75c2ab85550376 0x17fc20c868f0e7a 0x149c53387370bd6) (w 0x74204ac02f0966 0x14f426783fb0136 0x186c29385eb12d2 0x313c21e84e90f1e)) (q (w 0x12cc5ea88170fe6 0x1e418d85bf012a 0x1cdc3cf802f0b5e 0x7e00f87a10046) (w 0x1e8400f819903f9 0x2db4208804c803f 0x14bc2e685d10ed6 0x10441424023852a))))))) (q (q (q (q (q (q (w 0xa0c017c5e30ed6 0xa542ff898b0cda 0x1362978bf902f2 0x17fc141802f0501) (w 0xbe2978179052a 0x3c114802710fd 0x115407480db0356 0x1dac2f18b6d00fe)) (q (w 0x16744838ac1077e 0x5e414a804d0402 0x136011802f0a5e 0x6ac013807d0451) (w 0x1fc22a80e91322 0xbc14a85ff02f2 0x10441a983b9075a 0x8e024852f0046))) (q (q (w 0x1fa013c455001d 0x8c53980270286 0x210c20980490bb6 0x13444a84f114a2) (w 0x14bc2ff829502f2 0x1f7c07d87e08047 0x1fa42898421083a 0x8e00f80230fca)) (q (w 0x1f82013c38f0711 0x279c3cf402f883a 0x4466d87b0809b 0xbc44d801f0fca) (w 0xbc21087de805f 0x22ac4ca800e805f 0x1e611d80bf0162 0x94203ec2d10df5)))) (q (q (q (w 0x443c6407f89b6 0xc2c48640958f16 0x50e14b802e812f 0x1e606f80790f11) (w 0x66600881db0f45 0x23d40e7c2370f61 0x1eb420e86990f52 0x746011879d003e)) (q (w 0x112c15f885711e1 0x66422687b10e16 0x8ec2f7877f0f46 0x75e3cf84210f4a) (w 0x8ec2f782ab04c1 0x7f415f864283fb 0x1ec43d4844b0a7e 0x1e7c0eb89490d32))) (q (q (w 0x7c0a1841d03a2 0x50e3d6802f0046 0x4ac0e8c53f0cd5 0x1c2c05f82bf11b2) (w 0x17bc28a877f089a 0x75e3de823b101e 0x205400881db0fe5 0x17bc03c880103ae)) (q (w 0x1ef4407804d0bfe 0x4420e8800809b 0x1fca026c04d102a 0xbc3d6804d0842) (w 0x50c211801f0046 0x13604981148047 0x8e01782970045 0x7c3d1897b12cd))))) (q (q (q (q (w 0x2f54017814d0f3e 0x8c29589a90b9a 0x1e62f485ed0f62 0xbc03c829715ed) (w 0xcf43e6402f8046 0x1a243d8407992c2 0x1ea2011c023005e 0x50e3d1802f99b6)) (q (w 0x8c4d4801f0842 0x8e1168900803f 0x5360088bc70f61 0x1e7a0ebc47f0811) (w 0x178c3cb41db853a 0x80648a881a83fb 0x196c225829f17be 0x195c07e4217853e))) (q (q (w 0x3f6308852f0966 0x85e10b86830f59 0x85e10b897f18a5 0x129a114c9110991) (w 0x12e409e86dd191a 0x112c167896f0152 0x151c29f85450b46 0x112c0c3864301f6)) (q (w 0x215c3d98217059e 0x3ee34c844b059e 0x1ecc5ef80fd005d 0x18d414f83f310ae) (w 0x1e7c44e86990896 0x14bc2ff89a901f6 0x59c0fe8ad6842f 0x2f7c07e89150f22)))) (q (q (q (w 0xfcc00f874b0f66 0x1a642258635053e 0x14bc2ff889d0bde 0x1e7c10b82bf05a6) (w 0x3ee3d289a901f6 0x94c07ec03b0a9d 0x8b417f8b3711f2 0x1a6407d81ce82cf)) (q (w 0x3f413940fb883a 0x1b5a07ec22d04ea 0x9e20fec2ff05fa 0x102a10bc2750572) (w 0x158c0e54237859e 0x24fa041c1f50106 0x13041ce41cb829e 0x53c16d879e83eb))) (q (q (w 0x1f1213dc12b003e 0x196c21083370bba 0x7d413d8153053a 0x12cc2f5863501f6) (w 0x54e4d481830a4e 0x7d62ca88a70cd1 0xe5407d80831739 0x12742f5837100ce)) (q (w 0x19e25985271352 0x1a441f881cb03e9 0x19c14e865b0842 0x244c4815306e6) (w 0x9a42ff8701001a 0x18d424e80fb003e 0x60c29384b30bd6 0xbd43d940099352)))))) (q (q (q (q (q (w 0x7c4d484b317aa 0x263d287a90012 0x242108cdb0f45 0x263d8841d1352) (w 0x22006c4751091 0x2620e87a50332 0x21844b282bf1301 0x7e28983210e56)) (q (w 0x325a033cc1105b9 0x20e13a82170a8e 0xdda07dc5751095 0x3420a9c46708ea) (w 0x13640ac8d0103ba 0x66637e870c8307 0x8b442b810f04a1 0x22a452c41cb85a6))) (q (q (w 0x9ee0b1862a83eb 0x24d2142c2f90741 0x2ec434f8c790a92 0x190c30e809d0146) (w 0xb645d78641139a 0x120c253428b845a 0x33a4145428d8792 0xa9c53b88f6852b)) (q (w 0x120430d844b0f96 0x31c3cf429d890e 0x163c5a28672818f 0x2ee05d879e856b) (w 0x1e7a15cc2cf12dd 0x28742d4423f847e 0xb943cf42bd8aee 0x5060a0879e85b3)))) (q (q (q (w 0x1e7a12fc25f0f3d 0xa243cf426384c6 0x986130879e8513 0x1e7a061c0c30f3d) (w 0x9743cf426584ca 0x316062879e84bb 0x1e7a058c0b10f3d 0x2fc3cf40b7816e)) (q (w 0x326064879e817f 0x1e7a172c5ef0f3d 0x17ec3cf430b8bea 0xcde2fc879e8663) (w 0x1e7a14cc2990f3d 0xa3c3cf4147828e 0x8ee11d879e851f 0x1e7a12bc2570f3d))) (q (q (w 0xb7c3cf423d847a 0xb86170879e85bf 0x1e7a0a4c1490f3d 0x5443cf414f829e) (w 0x55e123815682a3 0x1e7a12cc2590f3d 0x249c3cf42e985d2 0xdc649b879e86a7)) (q (w 0x1e7a1c4c6150f3d 0x232c3cf438f928e 0xc3e187879e872b 0x1e7a1cec9ad0f3d) (w 0x263c3cf43a1931a 0xefe537879e8777 0x1e7a1e4ca830f3d 0x27b43cf43e5957e))))) (q (q (q (q (w 0x36606c879e87e3 0x1e7a1ffcb6f0f3d 0x2dd43cf43e987d2 0x10462f2879e8803) (w 0x1e7a209cc770f3d 0x225c3cf441996b6 0x11366ba879e8867 0x1e7a22acd970f3d)) (q (w 0x26943cf408b8116 0x11ee31c879e88eb 0x1e7a0cdc19b0f3d 0xc443cf44a98d9e) (w 0x12ae313879e8623 0x1e7a260c7410f3d 0x21d43cf44c98eb2 0x13a6325879e89b7))) (q (q (w 0x1e7a265c4cb0f3d 0xa943cf40b5816a 0x446088879e854b 0x45a293c5990f3d) (w 0xf0c3cf4117848e 0x14ae3eb879e8787 0x1e7a297c7890f3d 0x1cdc3cf45318eb6)) (q (w 0x76612381d88aab 0x1e7a0a5c14b0f3d 0xa8c3cf42478576 0xaee221879e8547) (w 0x1e7a1f1c3e30f3d 0x7c3cf43c7878e 0xcae19583fa803f 0x110e3fd80090fed)))) (q (q (q (w 0x31ec66581210451 0x14445f2861b0a7e 0x2a449882548243 0x6544a283648453) (w 0xc605c80308aaf 0x180c33d838d0ced 0xa2e228828a871b 0xa2c2418295094d)) (q (w 0x44402428b88a2 0x12ac08842958886 0x8f416f82648223 0x11461dd84d285bf) (w 0x1a8a03ec2c300f9 0x27fa255c2e30872 0x151e29f85471992 0x181431784970ce1))) (q (q (w 0x17242ec82628ac7 0x136026811e8b33 0x24522cec12d1b59 0x15322d1c32114ba) (w 0xa1424645af870a 0x2a407e88d5091b 0x25740f985b68b63 0xae44118aaa83e7)) (q (w 0x2ec13045b38896 0x7b447145bf85d2 0x8242d485c983d2 0x8d406945a98a3e) (w 0x28b445a8279007a 0xf5c35e81630a1a 0x16ba2e7c2ff0dea 0x6c466e8cf3026a))))))))) (q (q (q (q (q (q (q (q (w 0x46610481188b5f 0x1c721f3c3e706ed 0x1e0426845d5873e 0x176629e88f68baf) (w 0x1a9a2eec8990ce5 0x1f544fb45e58072 0x1d4453a86a1152a 0x18ec2a687090e92)) (q (w 0x17ae2388aba8bd3 0x17a22f6c2c10d15 0x23dc1cf82a10392 0x186c41d82a70896) (w 0x17a61808db28543 0x2352277c3d509dd 0x37407841bf837e 0xd822f7c05b01bb))) (q (q (w 0xdea2fac31d079a 0x77c685437b814e 0x38420a41df943a 0x213a070c60d07da) (w 0x16c21f6c8e30076 0xb3c15c822d175e 0x129c1058d1e8b63 0x1bf43a983c50a9a)) (q (w 0x4f436c86e30d42 0x12e43758b5309f6 0xa9c30e861f0b66 0xae405482cf096e) (w 0x82c2e18bae8417 0x42a105c2cf054e 0x2494132454d85ea 0x2d4c25f8aaa8bf3)))) (q (q (q (w 0x16225fc44b059e 0x28434d86ad024e 0xd8401c88610bf7 0xcaa289c51307aa) (w 0xe42fd432b8152 0x17ee1ea89f106c2 0x18642e08ae30ca9 0x28842e086f08bfb)) (q (w 0x10e2262c4c7098a 0x12ac37c44398a46 0x17fe20f83b08957 0x4c2308c3ed18a9) (w 0x10a442786e705fa 0x161168005010e 0x4c617e82f90955 0x1b12075c0eb0829))) (q (q (w 0xe9a20ac9350e4e 0x63e0c785790916 0xb0c51983f50d15 0xd5e2808356874f) (w 0xd9c1b080130bc9 0xe6617f83988853 0x1e62280caa90fbd 0x20321edc4e707b6)) (q (w 0x13d22f2c7ff0022 0x1fba27ac4f111e6 0x26ea309c7ed11ee 0x2184401461587d6) (w 0x6b60d6879c8c3b 0x17362e685e304c1 0x98a0a4c1490f39 0x1ffa313c0b1047e))))) (q (q (q (q (w 0x18ae42b8821122a 0x1ffc3fc898518d5 0x18e606f84128c67 0x27e08282c9013d) (w 0x982082c4851075 0x1f92164c5cb0bbe 0x191640788210a9a 0x1eba221cafb0885)) (q (w 0x147c003464b808a 0x194628280068c9f 0x1e7202fc05f0f39 0x37c22641a98352) (w 0x10c41cb83768caf 0x10c62a28ad8872f 0xfb409fc019027d 0xdc2334c84f0cb7))) (q (q (w 0xd6411d828302e2 0x3c03486c686b3 0xa0c06d80d703f6 0x22641ce83591252) (w 0x181c11d82d906e2 0xcdc0a140db851e 0x8ec06d82610a4e 0x1ec405d876f051e)) (q (w 0x49409387830866 0x1ac048804c81b7 0x1e92026c1b705b2 0x192c3d140918836) (w 0x106c20f84230f4a 0x36c0fdc7a70287 0xa0e022834484c3 0x2416cc7af0f4a)))) (q (q (q (w 0x24a1acc0df04c2 0x313408a8a610612 0xb241f882231392 0x4441b883e50982) (w 0x35c21980bb012e 0x1554004823b051e 0x25e1ac80df04c2 0xd64088c4790f4d)) (q (w 0x2e743d34097812e 0x11dc1c5896b0593 0x20f4111843500ee 0xf9426083111122) (w 0x8ec08884330176 0x11d422a84a90336 0x25c22681b7051e 0x106c16c409784c2))) (q (q (w 0x25e13080970012 0x1e9c3d28c350811 0x50c04b80cb01be 0x104c26087868337) (w 0x3c403080210b32 0x66c0a1828f017e 0xb94300830e8043 0xb6605d84788447)) (q (w 0x65a172c47903f5 0x1e745738105062a 0xc3e02780650f4a 0xc3c3be8afb0eed) (w 0x10cc3d880f1024e 0xaec09587b3082e 0xb9411d83e50952 0xb6414780970336)))))) (q (q (q (q (q (w 0xb6411187af03f6 0x25c147819b03f6 0xa24012800e8577 0x16c212860d0826) (w 0x88c1f180f10476 0xb9415d82c9051e 0x50c04b81fb05b2 0x1252010c0210336)) (q (w 0xe5a012c78d006e 0x19fc1df886913ea 0xc2c303889914e2 0x18a41d540978792) (w 0x1f8401b845c8337 0x361b9800c83f7 0xfe2111c3170815 0x163414a428981fa))) (q (q (w 0xa563028374851f 0x16fa018c0610061 0x17c43df42bb8616 0xb9630385dc85b3) (w 0x114208cc5090231 0x24530430f866e 0xd6600487ae8623 0xe320efc1e303bd)) (q (w 0x15dc07d41e38012 0xdce167807e81f7 0x8e21bac60309e9 0x19fc0f942398c36) (w 0x63e1a4818e83e7 0x1e721a4c1330e09 0x87c3ce429f853e 0x886110879c843f)))) (q (q (q (w 0x1e720a0c1410f39 0x14cc3ce438d8a6a 0xefe294879c8757 0x1e721f1c52d0f39) (w 0x86c3ce4225844a 0x86610c879c8437 0x1e72032c0650f39 0x1743ce406380c6)) (q (w 0x51e0a3879c80bb 0x1e72149c2930f39 0x5cc3ce417182e2 0x5d60ba879c82e7) (w 0x1e720bcc1790f39 0x6743ce4145828a 0x5de0bb879c833b 0x1e7214cc2990f39))) (q (q (w 0x68c3ce41a5834a 0x6ae0d5879c8347 0x6020d3c1a70f39 0x61c0aa4181830e) (w 0x61e0c3853a82ab 0xfc616b859d199d 0x10ce19b814909a5 0x13520fcc1f90301)) (q (w 0x1c3c00744358bee 0x327a226c29300c6 0x992228c60d0526 0x5dc007445d8662) (w 0x127c15e887c88eb 0xaf630d844f090e 0x11de110821b0375 0xe94635831704a1))))) (q (q (q (q (w 0x1a6c38a8231069a 0xe402c86ad0d56 0x4f202cc3d506ce 0x1a8406986d90006) (w 0x1d1416082cb0d4a 0x9d40b4825104a6 0xe116827301fa 0x1f420b4c44b16a5)) (q (w 0x312c21a42738cfe 0xbdc2f188b2869b 0x10240658281050e 0xa0221ac60b02f2) (w 0x33ea243c17701c6 0x5e422844a98596 0x4ac10281a289ab 0x149e11282c889eb))) (q (q (w 0x11440d5824108ed 0x59c0a445298526 0x51c12e452d8256 0x5e42264533817e) (w 0x6b41ec81a8889b 0xa1c2d081aa87b3 0x5c40dd45358502 0x273c44c82410502)) (q (w 0x90611081ac82e3 0x1002140c0550329 0x16140b544018292 0xf8c0d5453b85fe) (w 0x6c43b459982f2 0xb1c1a4401d803a 0x1a2a2cec877139a 0x242c53945a1858e)))) (q (q (q (w 0x29fc0d78cde8b7f 0x2d9c40845dd841a 0x18b2300c15902c6 0x6a2335c179077e) (w 0x15ec4df45358a6a 0x34542a8466d8602 0x2424331885f1572 0x130a2a8c61b095e)) (q (w 0xdda261c54b0272 0xe2c15a4663892e 0x15640cd864d072a 0x12d20cdc30b0c52) (w 0x1db450382af1516 0x125c590847b13b6 0xf2432b819b06ee 0x181437486290616))) (q (q (w 0x35aa157c8150976 0x3fc45c89a30a6e 0xad61668811101e 0x2da41bd84630fe5) (w 0x1ccc12481bd056a 0xbdc4088ca10fc6 0x158c5038b210ada 0x18a425d859f092e)) (q (w 0x4d41bd880e8493 0x1cb43f980a71ad2 0x12ec374824906ee 0x1f8c481880e814f) (w 0x224c139891b057e 0x9241bb80a70f1e 0x12ec3748629055e 0x10ec39840a7902a))))))) (q (q (q (q (q (q (w 0x181424b846713b6 0xabe2a084b48493 0xd5c4328519160d 0x5040d642b5895e) (w 0x1060b980410376 0xd5e1f181750e51 0x1bca1bdc16311c1 0x162c1ab821b095a)) (q (w 0x2f8c399438b87c6 0x154c2aa814a8793 0x11bc48288388877 0x1040d244638b0e) (w 0xf7c2ae85ba8083 0x204013807a834b 0x15b45d68867040a 0x87c0218478804f))) (q (q (w 0x5143d381710592 0xa4c06f81710ac2 0x183c34a85390f42 0x15840a284ce8087) (w 0x18c00741458be2 0x1ea237c05f07bf 0x6ac0e983b300ee 0x1ee032821f035a)) (q (w 0xa4c06f81710592 0x1a541d887a10086 0x5041a940438c1e 0x37c209839d072a) (w 0xd4e14c830b0c0a 0x2c606b80b10a5d 0x14bc22a80bf08e9 0x2c614c86070162)))) (q (q (q (w 0x1760bb805d0345 0xd540bb80e3048d 0x1ac1d98376817f 0xb242b28065043e) (w 0x5c40db81b508f2 0xa543d0829301be 0x38e1d887a70086 0x140466d820b0fc9)) (q (w 0x87e3ef81a38fda 0x1ec429c844b0415 0x5c430782c900f6 0x87c3d1829301be) (w 0x200a03dc7a701c6 0x1c22584bf0416 0x1ec435487a30417 0x1ee071807b0f4e))) (q (q (w 0x18c29981cd0359 0x14e408180d9001e 0x6dc0a083370982 0x195c31c80bf0162) (w 0x1e84302829901be 0x1ec021860f052a 0x1f7c00387e08087 0x1ec0218021017f)) (q (w 0x11c1b740438d52 0xc26f8938808f 0xc5c1898c6b11c6 0x1ee1168ac907aa) (w 0xbbc06cc3f50bf5 0x8a407e82f7062a 0x1eac1ea807b139a 0x1aa430284030f5a))))) (q (q (q (q (w 0x2184001407b8c52 0xe07e822d1592 0x10a203dc07b0f45 0x3462071c0a107ea) (w 0x1ec02141038382 0x12fc22585b080f7 0x100c0e6c7b10383 0x10e021807b0f46)) (q (w 0x1ee054801d07f5 0x5a021c0430f4d 0x10c212421f824e 0xba43c140438c1e) (w 0xbbc29e843d076e 0x183c17b83150b56 0xf5418586290c0a 0x14cc0074247824a))) (q (q (w 0x2ec17480b50bde 0x49414c87830ede 0x19c214ac7b1024e 0x19401381490546) (w 0x1e0c3b787a90176 0x11f409282990f56 0x336c30283d509de 0x18d434a87ad024e)) (q (w 0x1c3d2860f052a 0x1e9c02187a30d52 0x19d430c82a6804f 0xaba021c2f70626) (w 0x11ec4ed85e705c2 0x66c1bb849707d6 0x1ba418583530cfe 0x6b214ac6050c52)))) (q (q (q (w 0xeac0a4822500ca 0xa8e66d87e50ee6 0x11e413984270589 0x1e8414980df02e2) (w 0x1d32157c7a50dd2 0x2aac183813d0dba 0x12fc22582290972 0x6f43d882cf02d2)) (q (w 0xa4c2cf80df02e2 0x4f410587b0827b 0x36c151413d8346 0xabc09e87b10532) (w 0x36e0138007024e 0xcdc20080e70161 0x16cc3ee40b18526 0x39c00882ae81cf))) (q (q (w 0x13ec13f834b0162 0xdda058c02701b6 0x239423c40db96ae 0x154c2a081f30b1e) (w 0x36a073c6050756 0x1df40278249044a 0x129415a83670f26 0x19fc31a859f0892)) (q (w 0x281448a83210dd2 0x49c13487a90642 0x9c3d280e7024a 0x73206dc0b1000e) (w 0x39e06d80b1000e 0xeac0a485b5061d 0x5c614c87a9027b 0x5c40d1c09b178d)))))) (q (q (q (q (q (w 0x36c07387b119b6 0x4dc1bb40db804e 0x246c2338a1f05ee 0x273403a812b01fa) (w 0x18a427d806f11aa 0xafc5b4867f0022 0x1e92073c27f0a82 0x39e00880e7052a)) (q (w 0x16cc14c81a30279 0x13ec13f80e70fba 0x9e01380b101b6 0x86c02083df0359) (w 0xeac05d84c105be 0x52414c83370c4e 0x1e9c01387a28083 0x1a041228444804f))) (q (q (w 0x11404840b18c52 0x1143d24027804e 0x2b2436f809e81b7 0x27e05285c30b82) (w 0x21da013c0270f45 0x744f880150026 0x125c23383c88027 0x1ba41398a5506ee)) (q (w 0xaa41b9401d8cfe 0x1c3d240a58b42 0x4de2508bae81cf 0x101a09ec54916a5) (w 0x6411683ef026e 0x1db209bc02305b6 0x504120417188f6 0x22bc04f840e8347)))) (q (q (q (w 0x178c2fc409f88ae 0xcdc26884cf0636 0xc6c2eb41cd8a7a 0x82e16981f387ee) (w 0x732120c21b0359 0x144c4f841cd857e 0x1f8c3f2891f0656 0x17ec02c42458fd2)) (q (w 0x1ec1ea83211272 0x1ee3d681270f52 0xe4050885b01f9 0xc8449c886113e2) (w 0xe60d084030026 0xefc20184d900f5 0xd9a124c7a709f6 0x4c1ea83210a26))) (q (q (w 0xefc124824484e7 0x1dc0d3424589f6 0x235403289750256 0xf540a9865f173a) (w 0x1ec43c186290be2 0x2e7a03bc06f0b66 0x16ac5ce853d0432 0x17c40a283d502a6)) (q (w 0x1bc2d987b10f06 0x12cc1c38077040a 0x1eb401382450f42 0x8b401c407783aa) (w 0x30dc03d403987aa 0x1e8420184d900ee 0x2fa03bc7a7004e 0x16cc0e7407b8372))))) (q (q (q (q (w 0x69e03b8027077e 0x1c40382731005 0x1e9c03d81a7186e 0x113429a407780ee) (w 0x1da40bc80df0526 0x180c0d3c3bf0966 0x24e404d80588373 0xcac19083d501e2)) (q (w 0x11bc3d681270f52 0x100c06f82930e1e 0x5e426c81b9186e 0x16603b87a7004e) (w 0x262402482930a69 0x12cc1df862d06ea 0x39a024c1790c06 0x1dc02c8049186e))) (q (q (w 0xfb463c4059804e 0x6e620d805880ef 0x1da0eaca5707ed 0x1cf408b81bd091a) (w 0x28421e81d909a2 0x4ac1148b3f03e6 0x1ec416d82cf0046 0x180c25b83bf0162)) (q (w 0x1bc24a822d004e 0x1de0dc805900f6 0x200c2ff84dd0f61 0x6e4403851d00ee) (w 0x9a03bc059008a 0x2e445540b18092 0x1744149828717ae 0x306c431886d0ca6)))) (q (q (q (w 0x274434080250eae 0x200c26e83210f62 0x6e4403851d0162 0x164022807702f2) (w 0x2da2012c0270c06 0x16cc3d3405985b2 0x9402c83e30f62 0x210c2284077804e)) (q (w 0x149c27540b182f2 0x1ba433f856306ee 0x9c1f185870f62 0x247c28083f68173) (w 0x296208bc6350fc6 0x203c190851703aa 0xb3c11682db0382 0x6e405881168373))) (q (q (w 0xf8c2c380770172 0x1de2018027004a 0xf741cb86170111 0x1ddc11285bd0b6e) (w 0xc8428b838b024e 0x2eec46180591006 0x42c3d888010cfe 0x9c1f185870c06)) (q (w 0x2c61f185b28113 0xc2423784770b31 0xa4c5288b8b01ae 0x161c1f181791086) (w 0x9c05881170173 0x2ebc24640d78112 0x1c5d885170e0e 0x8b416d80a10152)))))))) (q (q (q (q (q (q (q (w 0x2c406b82b90372 0x22416787a70896 0x1de03b8025004e 0x176c231838712f1) (w 0x117c34384931642 0x25f411081a48113 0x13c42ed867105ca 0xf8c2c3860302f2)) (q (w 0x10f419440b18d0e 0x1a1c2028be103e6 0x145c0ea81f481af 0x4ac06b88030642) (w 0x17fc3d882cf05b6 0x1f841168089008a 0x1dc04480450162 0x96013802507c6))) (q (q (w 0x1de00983d5110d 0x5040ce8351001d 0x13a429985cd047a 0xba405d82bb016a) (w 0x9c2bf80898532 0x972058c02506a6 0x524267802d0c92 0x327206bc30b0966)) (q (w 0x50400781bb0b2a 0x13a429985cd047a 0xba405d82bb016a 0x15fc08bc2990c06) (w 0x9c3d883530162 0x336c3f240b1804a 0x13520cec7e30283 0x2d3c12e41a58476)))) (q (q (q (w 0x133c269802d0726 0x12cc1df8149066e 0xa640d2819d0373 0x2c401280270c6a) (w 0xcdc4ad84d28163 0xdda0cec4b30292 0x1ba433f819b0ac6 0x6ec11e8262837b)) (q (w 0x52419b8357005a 0x7561f184b3078e 0xa640d287e30282 0x180c2c381bd0f62) (w 0x2c601380250162 0xb446f866309b5 0xefc0a480d7070e 0x97a016c30b0966))) (q (q (w 0x22423c40d7847a 0x50601380250f62 0x1e3c430810f1229 0x2240a0810f901e) (w 0x9a414c87b1005a 0x22601380250162 0x9c012811708f1 0xb40448117021e)) (q (w 0x9401382990f62 0x672016c0b104d2 0x22c3d44089877e 0x228a087c2990176) (w 0x804225810f19b6 0x9401380890896 0xf3a087c02d0896 0x6d40db8497061a))))) (q (q (q (q (w 0xe1c1c9856906ee 0x52419b84cf0866 0x9401384b3077e 0xb431a869504d2) (w 0x7a058c0b10c1e 0x94058880f0532 0x7e0878813005a 0x161c016c1bd0f61)) (q (w 0x22401740b18c06 0x7c01280b10896 0x5d40d5401f804e 0x1e9a058c3e30436) (w 0xec43d8401f803e 0x200a08bc01f021f 0x112c044811b19b6 0x45c00f8027004a))) (q (q (w 0x9620d801f8f4e 0x1e8c01280db003d 0x19a414286ae803f 0x4e40028019015a) (w 0x961c98b4e800b 0x32d208bc1650871 0x15c465f86f517ce 0x16b41ea81170232)) (q (w 0x12a43d582c1042a 0x18a433d82f719de 0x46e10a85ad0ada 0x27f449a855f1b45) (w 0x112428d81170ae2 0x11f425387ab087e 0xf542d685ab0236 0x148c3028635042a)))) (q (q (q (w 0x1e9400f87a70f5a 0x16cc3d440118022 0x61c3d587b109fa 0x4400f87ad0c1e) (w 0xda436b40118f4e 0x13bc3d8411b88d2 0x2841fc413988fa 0x61e20d80108283)) (q (w 0x460c380db0021 0x347c0c881e90dad 0x16b43d341878b5a 0x33bc17b81e30ada) (w 0x26c428419d842a 0x6961db811f0be2 0x129c0c3824d07f1 0x1dbc03581a5087a))) (q (q (w 0x14f45398783024e 0xf542d68ced0ada 0x4426c86590c1e 0x7c10a86290a3e) (w 0xb3416082cb057e 0x1e84008819d0f4e 0x26c0064187803e 0x36115824304a2)) (q (w 0x5fc47288b71575 0x1b40068d0902fa 0x366778b9d05ee 0x33b4036853d0349) (w 0x1e0c30783d5173a 0x26e28f87a711fa 0x1e0c0a9800d057e 0x7c00887a711fa)))))) (q (q (q (q (q (w 0x125c1bb87a101be 0x363d881870932 0x126c34a82f701d9 0x3b606f860f0c6a) (w 0x1e9a0bfc55f0ec9 0x3407686350272 0x33b2006c01f0f42 0xb2c16085a90236)) (q (w 0xe40ce83d50b5a 0x3400884d90cb2 0x1e9c00f851f042a 0x1a5402187a68073) (w 0x183c01c86350936 0x4600f80110c06 0x93c17c812d08d1 0x33b415f8cef1172))) (q (q (w 0x8b41ea809b0b52 0x1e0c0a9851f06f2 0x12641bb806f0f62 0xe63d3801f092e) (w 0x126c05080a90261 0x4401c80230856 0x8b400f851f042a 0xfd46c9400d801a)) (q (w 0x187c1534011849e 0x343d64039858e 0x193c3d2400d8836 0x3b6006801f0137) (w 0x204c27d85b31325 0x201c02280070216 0x3600f800d01da 0x4940e3806719dd)))) (q (q (q (w 0xf5408c8ced048e 0x147c3d5827b02c6 0x1ec400f80210f42 0x1e82033c7a7001a) (w 0x46e00680ed8042 0x14413c8c8b07f1 0x13e42ab815900aa 0x178407585cc8263)) (q (w 0x10f424c834f0262 0x150c53d865506ee 0x91c29e82e90176 0x33b42b6812508f2) (w 0x18a430283d518d6 0x1ec428f82150616 0x34033811b003e 0x322c5e340678f4e))) (q (q (w 0x20c1368c8a81d7 0x4940218bc715ca 0x112c28f8605042a 0x308c43c8cca8087) (w 0x1a5402180ec8237 0x18d400f800d0c1e 0x18d409c400d80ce 0x992006c067001a)) (q (w 0x1e9a021c0c5135e 0x363d6841b001a 0xff2033c01f0136 0x8d42e3409b95ca) (w 0x4c62918006818b 0x7c0068067100e 0x2b943b3400d8f46 0x148c00f40678002))))) (q (q (q (q (w 0x1e8400e87828273 0x4940a9c7a50f62 0x42c0c3c00d0f4e 0x79421c8696833b) (w 0x4b418381b30e92 0x12e425f83a702d2 0x25bc05480a107ee 0x167c32c82cf0896)) (q (w 0x1e9c0ce801f001a 0xc4c0bf40a981da 0xd40c8812d0dea 0xbe453685f302c6) (w 0x1ec20cecdcf05fa 0x7c0ce87ab1776 0x67605482f7001a 0x28ac374819b0cc5))) (q (q (w 0x1ec40d2c6050cfe 0xbdc0068139033a 0x6761c182a88273 0x12fc0b48aab0856) (w 0xa1461841ab845a 0x6cc1688baa8367 0x29b40b18191002a 0x2aac1838642836b)) (q (w 0x1d2418981d98896 0x2d9c3d441e3850a 0x71c0c881590f56 0x6d40f182d10c86) (w 0xbf409c81ab0896 0x342cf80a905f2 0x148c09c8cdb003e 0x7c29180e7003e)))) (q (q (q (w 0x8d404382768153 0x2f1c00d8aaa81cf 0x18fc22982a88037 0x2a43d341398c82) (w 0x1143d2841b0153 0xb3c07640a98152 0x2a418c8187036b 0x32843d54187800e)) (q (w 0x343d88bbb034a 0x3aa0e3c01f0152 0x112c04d8a6d006a 0x14f40a5802e81d7) (w 0x161c18886190c7a 0x26c10b80eb0f56 0x18d4134800d0896 0xc640e382d3059e))) (q (q (w 0x78e0c380a9003e 0x15b419d80cb1785 0x58c1bd8a2d04f2 0x180440741e58c0a) (w 0x9920c8c1910b46 0x177c0c8812b0176 0x79440883110b96 0xafc00681e30f1e)) (q (w 0x71c16982cf0c6a 0x61c054801f0632 0x56c0738c428323 0x21f43618bc7192e) (w 0x336c1e2836f14ea 0x1b408a80f305ce 0x112c23c84a70176 0xb0c16782bf000e))))))) (q (q (q (w 0x1e9c1bc82c90632 0x11f424c849706ee 0x342cf81c70322 0x1b60c3801f0152) (w 0x238c01c814105c5 0x7423c40f38896 0x343d387b10f42 0x4560da8318803b)) (q (w 0x720c3c0510db5 0x1eaa00ec0a9022a 0x1b94590856d06f6 0x3433f8629003e) (w 0x11e44498376822b 0x19fc3748115092e 0x10140fc4115801a 0x1eac017819196ce))) (q (w 0x494134800d01d6 0xafc08a87b1059e 0x85c054801f0632 0x4543d8844b0136) (w 0x7c18c82bf00da 0xec01d0152 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31133013077897436169936936),(2,2069055868849877622526242940223509),(3,66527433515093),(4,2040039),(6,140203840405625),(8,17281850419771033361853865310298628117),(9,4169432588349610565637),(11,31435871731116694447652880),(13,68725986992133),(14,42373686157773705848717401314583511084),(15,140201960611880),(16,1499188),(17,68723168157716),(18,1135039063399112893),(19,1148544363044741160),(21,1843320),(22,77078097884015241496330292),(24,882795697455374469),(27,139102516093015),(28,563003285439995957),(32,1085493414814187560),(33,73752592410659408877494324),(34,123703179010133),(35,4169369527510876241969),(36,9408879935014238085160),(37,1135039055815188585),(38,6383280597668063223860),(44,9408979020804251230420),(46,55617340003327623834951720),(47,9195020328),(49,9195003944),(50,9731907624),(51,257509664014224386503685251077),(55,46732935602205),(56,314474552489441285133971152949),(58,1035913684323213340),(59,18777455063629802973214156958652841990),(60,21103969164386584862844754078277681196),(61,8855401042261289410614),(62,224858516987950),(63,563009331076177940),(65,309519165370229344977742381060),(66,51130982113309),(68,8523427136951720247336),(69,455606669324576698553827295284),(72,1843286),(73,121508518387858),(74,1139528367697264668),(75,9408979020801365172276),(76,1153060608063275196),(77,3837337145229770563589),(79,37783101295548811868299293),(82,309518863433985395795408814100),(83,633902378027454651380615872553),(84,9408794307239032119344),(87,86321663099012),(88,8892371076208741384232),(89,1787976884513071108),(90,1139511871331786804),(91,117107988783156),(92,1148550411634270248),(93,10537312308),(95,7896161326732369788982),(96,311994743623349231121865490508),(97,14295408692),(98,67076786413587),(99,117108525670452),(100,117107988668468),(104,628947897750361596845895303334),(107,9002857887516893413428),(108,2292169806060692719890793945538564),(109,123709420413013),(110,968375084887638151),(112,999917328065290387),(113,123616502397244664659222549),(114,117659959222405),(115,30239120072723),(118,442420),(121,2535541386516041477569866304397316),(123,9371648620262064889941),(125,38388006967750691788636218),(126,3173222820734921252885),(127,69521647351997886754103337),(128,1139536064412590180),(129,508963937866719277),(130,572025878663061566),(132,1139536064413335652),(133,8322211925),(134,97926828761958442332684358),(135,14363033724),(136,1835164),(138,42374274347652214219099966704712138807),(139,544992182982221831),(140,508963388110790697),(141,73752924623181822760280149),(142,33539064520726),(144,38388007003780587782316085),(145,10470162529),(151,1144046255204147305),(152,66526292647977),(155,2535548817783977116504578010185756),(156,2535603291679657116643798167175212),(157,2109618216107587199033608698953798),(158,563005484933161013),(159,3099219652964123844614),(160,50583239565331),(161,225),(162,9335097462319832473640),(163,90718635196456),(164,125905154768936),(165,4888650045273899197649841059971124),(166,53332153114644),(167,125905692565556),(168,125905155432500),(169,9408924913277560340508),(170,1026915284114505769),(171,1026915284114505781),(179,4685860351023115575332),(180,563009333559468085),(181,4686036006255144190012),(183,139104865656919),(184,42540468506038256928217694817786454068),(185,96218475716648),(186,127005338427432),(187,100616522227752),(188,127005875298344),(189,1139537157682937943),(191,982950083080106754056984248324),(192,819750800901324841),(193,345767763420896643920313983711795510304774),(194,69827377619015),(195,27203967239140393892331529),(196,3099179116718851145732),(199,572025879065714767),(200,77077913371533558714646569),(204,30226466282644251840389124),(205,77380661434359820882386996),(206,33853944789815585354924076),(207,1026906485068472348),(208,55528894382125),(209,72846340749789057327202344),(210,9408979020803177168948),(211,9076838541687533264936),(212,8560118003803140194344),(213,2535578528344846061561290439376937),(214,8560118009300698333224),(215,222105577119788),(217,30225470027845586531950596),(220,623994323872435739228702670888),(222,77078356160951922378596404),(223,270246217769164845),(224,37782510918663762252046376),(225,68727664525357),(229,572025875844210717),(230,574473395282612384192801513524),(231,14362312789),(232,4612194982366663901220),(234,609139345632466079587206856744),(235,53332421566486),(236,901258131664140883093967306796),(237,16711622708),(239,572014334193311791),(243,30239925592079),(245,9335151509363719110844),(247,38387453335714109019439118),(251,131951865233505),(253,1139528365683712054),(254,33551454981412405790564396),(257,1080949680596918300),(261,70126146885093315647807517),(263,563012081197359145),(264,110621398517234025747955790),(267,2287643987311497232388),(270,132503634845841),(271,31435871776156540689899560),(273,279253417023905833),(274,132503030603816),(275,2250741493062791380996),(276,46733271146501),(283,562984041973194793),(284,69827377463343),(286,12550823988),(287,12013690932),(288,72846340749790158718566440),(293,252558206272996199300352745478),(299,101716839407668),(300,103916265316404),(301,1144040757646008425),(302,846777896022474804),(304,140203169079348),(305,9002839868169239298100),(306,9002857882567748780084),(307,8228238769199542075532),(309,468430990793498671),(311,314454301432251563378183651334),(317,508963386433019940),(318,97926828761958441661038596),(319,126459139006569),(320,468400752277372933),(321,15100485719),(324,3394588265863916740661),(325,37782510923150869070675997),(326,508960090381541455),(327,1139537163924963430),(328,1144031960009285719),(329,12416639016),(332,12415565864),(333,2515288692007837601090940189351956),(334,2576175538527343811300269599924294),(335,16711622696),(336,38388006963241044042039381),(338,9408979020804250853428),(339,563017030140862524),(340,33853944789819433645621292),(341,9999974485),(342,4685981960860726591535),(344,1085494519158989007),(345,499956738612125704),(348,68725651185684),(350,21104030014091880470053096371689832492),(356,1835152),(362,123159665344633),(364,9335137995816192155860),(365,68723168157732),(366,37478951172067865758367772),(367,9002853371271070253108),(372,139100905775156),(373,4686036001857030864941),(374,572025878663061551),(376,69827377741879),(378,572025878663061559),(389,16980549684),(392,77078319285472674971369662),(399,5839134799),(407,3837386676579804192790),(408,16443416628),(409,8892267487368790024334),(410,2039894),(411,16443547700),(418,1843284),(420,215419098289421144135301373970),(422,71335072956957909446852756),(427,9076883578784056729640),(428,1892472),(430,572019281593229374),(437,109414628261896),(438,508963388580823108),(439,224306412503116),(440,103915527053364),(446,57180846399558),(448,68727664648261),(452,9445872477611964604468),(454,136904835899432),(455,9002839868169843277876),(456,1837518131829547084),(458,139100905914420),(460,572025878998343733),(463,563017030140936269),(464,1022420481855488052),(465,572017632728244265),(467,562996687296487477),(469,132506789388328),(471,12819284141),(472,16980295892),(473,932341889620869256),(477,1022418281489924148),(479,128108608659496),(480,38387564191842027025375273),(481,990909030104334388),(483,1085494519158644788),(488,1837530776884428881),(491,33854018585804027250196524),(492,574473698252265853157117050920),(493,1135023664799686749),(497,132506789404712),(498,7859141735599918260276),(499,117112150016204),(500,959351393092788276),(502,34088551882759),(504,38388006927186405009727496),(511,959367887646392372),(514,1148550411634647175),(515,232759024621528839717965176836),(517,279256165937225769),(520,1153060607123234868),(522,18611301559204627391916473960549105680),(524,626452670652278849438684184604),(533,562979093835259945),(534,4990044759106894406200985020563504),(536,38388006967746843095203917),(538,69822255308792517060386856),(539,28412966872730374338822148),(540,544961945942671367),(541,626470506440724837014913581108),(545,7821991510382733877332),(547,15053106167432971141196),(556,29017651170518961356374044),(557,6936718951975306297477),(558,7859159749997756579892),(560,1139542655241158743),(565,68725651234869),(569,8560329682882506645654),(572,1278049),(579,7932955736791659372584),(583,4649007398023202455628),(584,9371959417022582866041),(589,563012079989465129),(597,2109514216448831942524404567785476),(600,4685981958661636489257),(604,563000534983155748),(607,563005485268770869),(608,828757999954927668),(609,4612154448320548741165),(610,172884047701658803301538775149482541940772),(612,74659729681894428019818548),(613,1139527816062410804),(614,1139543212379906212),(619,572013781216305193),(624,490925348289355796),(625,9003096605238333579460),(626,9445872502353861918877),(627,954848891298914397),(628,1139511871801630772),(630,51133398310982),(631,563012082338611285),(633,1071984270166769830),(634,6789149491433337847845),(635,1148554810352246968),(640,9298113876332685008950),(641,463926290647785513),(660,72846340889406145347780648),(661,959370087072161844),(662,69217091170486281784713256),(664,8892375604550803234868),(665,846777893941313576),(669,572025878998384695),(672,1148557009375502524),(675,309519165997400627436425879556),(678,572010484829167671),(679,25995041347460474903633926),(680,2576175536109455283082613892792364),(682,127008962437172),(683,4990062091780815244786372289306632),(685,4649079440771954163756),(687,1787975784867209222),(689,1153061708313092311),(691,70126220505421030774784055),(693,69826370822199),(697,572017632124248084),(704,68726725288027),(706,572025879736582199),(708,8389304397),(710,1139537163924217958),(712,563009333156831302),(713,508960090381574231),(717,4612140932571314167849),(718,309511305987302251089151295506),(720,68723436593172),(722,20605305822063862181305002000046735396),(723,9372080965826292457557),(724,36574175367821401210085417),(726,508967237542346793),(727,110016861775403971802210345),(729,8560320643241886785589),(730,108310284738645),(735,9408911456361258533036),(740,61026586763311),(743,172883549241177710584463487589288732098601),(745,9371513496330056687701),(746,314474553411792001818159595581),(748,130300651741276),(750,1819484489316114470),(754,1144053407936053374),(756,69826572435503),(757,7859236316688510255249),(758,3959857172),(762,468427693265363014),(766,626471412470813048267707555908),(776,2068959300762027352157247196250116),(777,9372080996613356224566),(778,74357940935341591244456059),(782,1026938368556703764),(786,468422192754098183),(787,1098979475155214388),(789,9371972926716114599996),(793,628946083992607151607748657200),(795,9371981942711529709673),(802,76775202269732942950096981),(803,62128917299292),(805,136354542051413),(807,544997683157966889),(808,544997684231725141),(809,1153060608667254972),(813,207992666979528472166406479893),(814,238705075378356243),(815,626473226745130295440045637693),(820,25389729855899471700000789),(821,1040457421293019176),(822,69827377815599),(828,1135032458745126981),(830,9003096602489420095684),(834,455617248347862551842549194846),(844,2039892),(845,216055242866692),(846,936835043887792261),(847,218254266122244),(848,213858904293420),(849,222652312633348),(850,3318039),(852,131956831363177),(857,3252501),(860,3350805),(864,9408924972111030304974),(865,3350807),(869,3318043),(870,3350811),(873,5838921735),(874,3318049),(875,38085258954455229361668140),(877,3320796782121629925382),(884,1148557009375387855),(885,6510256205),(887,3350823),(888,4686022491057880162372),(890,217707194990636),(891,98531291680774055686422596),(892,222105241501740),(893,224854020571180),(895,216060075294796),(897,3837386691973973729321),(900,69825498677327),(904,3318085),(908,3318087),(909,222657145061452),(912,224307217989731),(919,136349911810145),(925,126454307012705),(927,563012079385419817),(929,77078245480472634096861318),(930,222105442885678),(944,3837377668281373466665),(954,116558702321748),(962,70126220757660545743331415),(988,139648446742625),(989,17047216301),(997,572025879132741702),(1004,119685870012375052243550249),(1005,100066027905078),(1006,1135033558257049705),(1028,136353737015382),(1050,6912983127),(1051,56631359103055),(1052,77078282337941882249027756),(1053,69827377741886),(1055,9003096605238333579428),(1061,37783101318059662709833774),(1067,69827377725500),(1072,6778691604),(1083,30240126828564),(1086,3320765255823988736044),(1095,1842001935952134150),(1110,572025878662783005),(1112,117658213949526),(1114,69822679760934),(1116,454896551270432809),(1118,33854018585810625662386222),(1119,1744992),(1120,4685936918815998140457),(1126,391843407506776071),(1127,786516),(1128,16979329111),(1130,32989040255012),(1131,572025878662799413),(1133,69825498636358),(1137,34088551882790),(1139,463926291520200745),(1147,69827377856604),(1148,69822679785510),(1150,53332018634781),(1151,454917442998018089),(1156,38387490413869084560539692),(1162,6778749013),(1178,217709342736460),(1192,74355727132368819156926515),(1193,572008833883758630),(1200,38387896282777701094899756),(1201,30240126844950),(1207,563000534983155732),(1213,572025878663045173),(1219,6912925718),(1227,495453140528324646),(1229,3320765255824324354092),(1236,2039904),(1241,56631627538470),(1242,9335151509363249086587),(1247,69827377872958),(1248,1135007172124975158),(1250,1135033560404377661),(1254,32989040254996),(1257,68727060865041),(1264,1144039658134380649),(1265,15301812329),(1268,69825297080375),(1269,860283745827127432),(1272,508963939007627272),(1273,31131795439656287464644612),(1275,69825498669118),(1278,37480722248671019093557292),(1280,47832917008403),(1281,1117018059497611305),(1282,53332421550148),(1290,571987392802971689),(1291,572025879736918076),(1295,9335137996365948010660),(1302,3837386676580274069545),(1303,68725651152941),(1305,8389361723),(1306,468430992672219143),(1309,468430992672809039),(1310,243207025671061508),(1313,468429892825489444),(1318,8523595835),(1319,60480052568151),(1322,9408979020801432281245),(1327,468396903785209861),(1334,4464575966839121977352),(1338,33853944789827131569438764),(1342,68725584339004),(1343,222105241526313),(1344,77380587052828650168033321),(1346,38386863166017186210103340),(1347,9335151509363249086651),(1354,1824027674583752780),(1355,1783495277937418316),(1361,4612194982366664065072),(1365,68725986992196),(1368,3837386668332997222436),(1377,563007134804754509),(1380,56628540227631),(1394,468400752277233669),(1405,69825901371479),(1408,828748653166469253),(1416,52232909922324),(1427,9335178530960543547549),(1429,563017031214735413),(1430,69827176546359),(1431,572024230469492791),(1434,69822679760918),(1435,69822679785494),(1440,29140413816852),(1441,67076786413621),(1445,69823015346224),(1448,508967238012370985),(1449,68726725247029),(1450,68723033915428),(1451,8892253978219175354504),(1452,468418346409451527),(1455,1067415241073754160),(1459,1148550411634647206),(1483,454893802491289620),(1486,1179745),(1487,76473561164703735578198173),(1488,1842018980395655174),(1495,563000534513369133),(1501,1148557009375518910),(1506,572025879535558743),(1507,68725986992148),(1509,468422194566078471),(1520,1148550411634647238),(1523,1837521980522930254),(1544,33539064520742),(1545,554003234286264407),(1555,68727664713805),(1563,131956697145449),(1566,508963937866604583),(1567,2515298598550983041090666382344268),(1568,68727664771117),(1572,38386900045993434027507756),(1573,1022438075987951764),(1582,468430992672366599),(1588,17531416839961858464342022),(1589,508967238012510256),(1593,468427693399597124),(1597,4686022496006420889679),(1599,6308945999),(1605,1918587497101152796676),(1616,463904850171043881),(1617,572025879736934455),(1619,3837386668332997222408),(1622,51682885427219),(1623,963883583311110295),(1626,1787979635305652230),(1629,4685941425714160394281),(1631,224854221955118),(1632,4685941425713019543593),(1635,56630687752199),(1639,69827377856572),(1644,563003286044237904),(1645,68726255525973),(1646,68723436593188),(1647,34088820334630),(1648,572024229798355023),(1649,69825901322327),(1654,508966138500743209),(1655,62126568210473),(1657,68726724976693),(1660,572025879736934494),(1664,30829748429675369062522886),(1669,554003234286264358),(1675,25994192765705135744663556),(1680,2619671861042086060036),(1684,468412297619251205),(1690,69827377684559),(1696,68727664844845),(1701,76171181631383852504711209),(1730,8389492795),(1745,29140078370836),(1748,15053115172981817532478),(1764,563000536124137532),(1767,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbe053867f1029 0x1c3d2801d0f4d 0x1e9408a87a0803b 0xb2c01780210f62) (w 0x7c18c82bf05a2 0x7400380a9001a 0x1b6116842a803b 0x1c3d2841b0039)) (q (w 0x1f8200ec01f0a46 0x29e08587b1054a 0xbc054c8fd02a5 0x3ae006801f000e) (w 0x5a45558a330339 0xcfc1b141158896 0x33741c28a75031a 0x8346c28a33074e))) (q (q (w 0x31720a9c2cf14fa 0x1bd409c817f0b82 0x8a4106820702a6 0x167c08a8811059e) (w 0x3ac1068207096e 0x3ae00f801d001a 0x19643f681250831 0xbc13084b70b3e)) (q (w 0x456075801f001a 0x1a843a4831703b1 0x1f8a09cc44b1466 0x3ac08a813904c2) (w 0x167c00f8207041a 0x3ae25b801d001a 0x171411783270b49 0x45609a88b90ec2)))) (q (q (q (w 0x54e00380a90019 0x6f41bb866f02e1 0x1ba40d2830b0336 0x54c0b4c7b10cfe) (w 0x1814006801f005e 0x3b20a9c0eb096a 0x8341038139097e 0x166c1fa825481db)) (q (w 0x203c16780ff026a 0x54c07687e304c2 0x74006859f003e 0xc5c08a40eb81d6) (w 0x42404b820701ff 0x4943c68a550a82 0x342cf801d0f62 0x98204bc01f000e))) (q (q (w 0x83404b8139097e 0x3ac05f8801040e 0x342cf801f000e 0x25e00f8523003a) (w 0x7c00e83151941 0x163c1ca40eb8f56 0x1ec43028541037a 0x1ea2075c00d01d6)) (q (w 0x5a400f87ab0a06 0x3430280eb096a 0x6aa04bc09705aa 0x373c01c80f303c2) (w 0x4e2075c44b145e 0x112c517820719b6 0x7c006859f003a 0x4e204bc0970f4e))))) (q (q (q (q (w 0x3ce2258a2f040e 0x1643f680a90aa9 0x1660038097001a 0x16ec1f08a810ef5) (w 0x1ba42b183770ab2 0x74102801f0cfe 0x207a054c00d0b0e 0x25c10980a901fe)) (q (w 0x81c006859f00b2 0x180c016801d003e 0xb600680970b0e 0x29c401867f1501) (w 0x7c02c802d0f62 0xbc003800d012e 0x88a016c00d003e 0x180c5dd81bd05ee))) (q (q (w 0x7400687b10b0e 0x1e9400f802d012e 0x3b400f402d800e 0xb400e800d0b3e) (w 0x2ac0438216805f 0xc540928bc70036 0x81c51986f50d66 0x3ac00dc44b145e)) (q (w 0x342cf801f005e 0x148c3d3802d003a 0x36c20d801d803e 0xb6a00ec7a3003a) (w 0x105c00e401f8cd2 0x7e00f8022805b 0x33ca017c7110219 0x1c4a02cc1b114ea)))) (q (q (q (w 0x23f43cd40978d72 0x3dc3ff40a78ffe 0x2ae47e87948153 0x36e14980df01e1) (w 0x55a075c2ff0511 0x1eca076c5290756 0x2d7c32940f7805a 0x94207fc2bf062e)) (q (w 0x1eac06c817912a2 0xa4c06f86850452 0x1ec43d080ff0c1a 0x1284252843d0f5a) (w 0x2c0405780da81b3 0x362057c29300ca 0x183c016869312f6 0x92c4e640d9893a))) (q (q (w 0x199c07e80030b92 0x59c47c82ff0076 0xe526822d166a 0x5dc02e87bb01d9) (w 0x37c58080af090e 0x1e8403282250526 0xc06c802d0ede 0xe09384030942)) (q (w 0x1e8403282ab01b5 0x49c20180eb0ede 0x1bda001c0f70006 0x94c38c8721097a) (w 0x21c37686ef0b8e 0x15ac2b7807702da 0xee61e822d0c46 0xe23c80030f45)))))) (q (q (q (q (q (w 0x278c3d58609034d 0x176001850b0f42 0x154c0a28357173d 0x12cc41982d90be2) (w 0x4bc4f081c10c12 0x13ec016840304b6 0x60a057c05d0006 0x1aa402580990c12)) (q (w 0x13ec016860f0d26 0x154c0f58a1e8097 0x13ec13f87dd0be2 0x7a425085728133) (w 0x12c04c84d91a02 0x4ac0e282bf0582 0x3f40b3843d139a 0x235c47c83ed0512))) (q (q (w 0x127420180af05fe 0x29a025c05d0006 0x133204cc04b005a 0x67c03a87990a5a) (w 0x26403788d70406 0xc02e804b0806 0xf5425840038f46 0x3dc00187ad0f56)) (q (w 0x1763498a808097 0x1be5a8855b0935 0x10b42ba83f50535 0x12dc10a8ced16a2) (w 0x1124272817d0966 0xf54304843d087e 0x8542ab40758c6a 0x30fc65a856d00a2)))) (q (q (q (w 0x129c3758481152e 0xf5425984b70e12 0x183c34980748133 0x182404c849d005a) (w 0xc07b87a10c6a 0x38c14d40758096 0x2645f3843f0892 0x352c67680998aea)) (q (w 0x1d44bd83d5096e 0x3dc02586090006 0x1bc45f340758f5a 0x23fc48a80e30b82) (w 0x2a043d440af90c2 0x1274016860f0d26 0x2ba06cc00300ea 0x3644bd881f0cf2))) (q (q (w 0x1d407b800307aa 0x1d840e484c4815f 0x245452184c7140a 0x206c66d81350642) (w 0x1d407b8003015e 0x2be0718da280eb 0xf54676809916a1 0x29c304897b096e)) (q (w 0xb4001804b00ea 0x12c02e87908097 0x29c47e897b0f32 0xc24e802d0c1e) (w 0x12e03a80ab00ea 0x15e448480af17cd 0x342a02ec449087e 0x15cc18985c30022))))) (q (q (q (q (w 0x129402e86670cc2 0xd92008c4a1149a 0xfda02ec361030e 0x128c02e83470db6) (w 0x1d638481410902 0x24d453f81171969 0x32d436440998e36 0x10bc18a80f5022e)) (q (w 0xf3404c862113ee 0x1c2403a8a4d094e 0x23a03ac0110282 0x170c21c86db01aa) (w 0x84437b887d03d2 0x1c5c07c8da30ae6 0x1b0c071875d14fe 0x2f9c38d86ff0d9a))) (q (q (w 0x12945268449087e 0x3e432e408f8942 0x1a94365869f01aa 0x1be437a832300a2) (w 0xe942be836106ca 0x1f6204ccda30ae6 0x170c18083130abe 0xd843788da90682)) (q (w 0x23c04c83f501c6 0x11242508a4d094a 0x4ac018408f887e 0xcc01f800f0326) (w 0xfdc18d86db06b6 0x128c02e833b01c2 0x2a12018c47d0902 0x1440ae8197025a)))) (q (q (q (w 0x24d453f8cb50872 0x65a019ca4d0e36 0x258418a835f025a 0xcc31089f7140a) (w 0x1c2401884a7079a 0x1d45ce808f0282 0x12c2cf84030006 0xc63d080f7020e)) (q (w 0xce02881650325 0xc601888fd0f05 0xbe4050812d0955 0xafc67789cd11aa) (w 0x16ac2d4853d0ca6 0x20bc41983d5042a 0x1a4c225843d1b9e 0xd9201fc49d0c1e))) (q (q (w 0x62c65f8da9094a 0x23e425081670816 0x100c01f8a1505fe 0xaca01fc449005a) (w 0x199c0c588bd094a 0x23e425081670022 0x167c07b8a1505fe 0xc40018403007e)) (q (w 0x3da008c449087e 0xc4008840301d6 0x102c1f682268023 0xaa2018ca1505fe) (w 0x16b201fc42b1172 0x1bc2025c5770412 0x4cc53a8711065a 0x16bc66e88b90ea2))))))) (q (q (q (q (q (q (w 0x6c41178cf3058e 0x176220844f0c36 0x1eaa03ac3bf099d 0x10743d7408f8012) (w 0x20b422587f88133 0x29e2d387fe8143 0xc140f38c3d03dd 0x11c423283768157)) (q (w 0x2740518d16815f 0x4b40ec409d845a 0x77c0ca40a38972 0xf4421840d582be) (w 0x1d206cc481152a 0x13c203ac4b30bee 0x36e2598179077e 0x85a06fc2930869))) (q (q (w 0x143c65340b38166 0x27f410482ac81c3 0x3ae21087ae81c7 0x43a047c08f0f5d) (w 0x261a076c0eb0132 0xdbc0a68ba116b2 0x20d418e847f0906 0xf543d1844b07ee)) (q (w 0x3b407585070686 0x23c04c87a50f4e 0x3d607587a281db 0x1d4c25f8baf03b1) (w 0xb3c1168cc71742 0xac07687ac81f3 0x3b624f813a8057 0x42613a81d71335)))) (q (q (q (w 0x30623f84830181 0x2441480f90571 0x112c015859f0f5e 0x2643d2854d0216) (w 0x3e440c411581ea 0xac2cf87af0012 0x2643d2810b0896 0x45427b82b9122a)) (q (w 0x112c01587af053e 0x3d404c87a50216 0x1d3448a80a281f3 0x1b4c16782b90abe) (w 0x112c015859f01f2 0x3d404c87a50216 0x1e94148808e8147 0xa5c3d0408f8132))) (q (q (w 0x28c01587af09ee 0x112c48a87a9011e 0x2643d280f50216 0x2aa015c7af1352) (w 0x33e2047c22d0b92 0x182c06d409981b2 0x2ae2c688268147 0x43206cc4410b25)) (q (w 0x38c43e40db867a 0x1fcc00187f081c7 0xb43f740f58056 0xb440240f98fc2) (w 0x5e43c241159052 0xb5c2a58cce822f 0x13cc1b58c4a825b 0x3dc3d2412f89e2))))) (q (q (q (q (w 0x4ce0fd87ec81ef 0x1fe16b84e100fd 0x2d2a07ec2ff01f9 0x1e209cc2cb037e) (w 0x9d203cc61b1892 0x8b41818cdd0cb6 0xfb407e813e8283 0x2cdc0e5802311aa)) (q (w 0x130a07ec2cf05fe 0x3b441a4145895e 0x1c1a1896f01db 0x12e20a6c02b0a16) (w 0x1c1a1813f01da 0x261c0a6802b0a16 0x113c6e4836081db 0x1742354153879a))) (q (q (w 0x1e202ec02b0a46 0x215c11c82fb070a 0x1be20abc16b199e 0x148c00382ed00ba) (w 0x35443e405d8056 0x1f2c20a805900ae 0x154202cc02b0a46 0x17402c813519ba)) (q (w 0x338c0c787cb0e36 0xd0c0158523000e 0x4342c8839080b3 0xd0c01580070552) (w 0xba02ec6fb0e26 0x16bc53a8751063e 0x11ac679837d09da 0xd0c0158523000e)))) (q (q (q (w 0x236c02b8414805f 0x1f2c02c814507e2 0x148c0038ce3031e 0xc6202bc3430056) (w 0x304a02cc20704d6 0xdf43af86410b06 0xbc02e86fb06d2 0x15c1a1802b0a46)) (q (w 0x22e419289f2805f 0xbe01788e71366 0x200a02bc61111c5 0x179202ec821005a) (w 0xaf447b40d5803a 0x26fc41d89f701f6 0x51600e87fe821b 0x26601585050131))) (q (q (w 0xaa0aec44f088d 0x14f41a641218242 0x3374679843d0256 0x1fc052415f88d6) (w 0x29623f8cd880ff 0x2d020b2c41f0039 0xbfc1f6822d013a 0x24604887a6813b)) (q (w 0x11ca0b4c61b1655 0x19ac0688597195e 0xa4c30581790146 0x233a051c4b3077e) (w 0xac04887a7008a 0x24605c87b2808b 0x1dbc3d889d30f51 0x12602480a28173)))))) (q (q (q (q (q (w 0x122051c4170f49 0x28c20187a10122 0x12408b87a08093 0x1260518045077e) (w 0x74403284f51545 0x1eb405c82cf07aa 0xac61b87b10f52 0x1e84149809102f2)) (q (w 0xac0518037008a 0x5a40ab40918092 0x1f9409982cf025a 0x124048848501be) (w 0x28c26c80450806 0xa2c09b40498056 0xb6c1458023000a 0xdc3d88005808a))) (q (q (w 0x12401583f309b2 0x942048c02b01ee 0x20b2068c24f027e 0x254c27d83e300ee) (w 0x12142b380cd019e 0x28c01b8b3705ea 0x1364022809105fe 0x101a024c0490056)) (q (w 0x8b4128824f0032 0x16cc48a86448033 0x127417a87ff014e 0x18d40158269003a) (w 0x1de02480450f4a 0x59c09584cd0c39 0x159c1f680f50a9e 0x1dc3d885e505fe)))) (q (q (q (w 0x11424e801d07c6 0x18aa048c02b0092 0xe6416783bf014e 0x11400e863500ee) (w 0x1de015804909b2 0x147400985e900ad 0x11423084851402 0x21f2009c2ff0056)) (q (w 0xd7401d8449011e 0x201c144851d07aa 0xfb44fb801301ea 0xbfc09c8b37116a) (w 0x24403b87b10bca 0x11424e822d003a 0xc015804909b2 0x4e01580450092))) (q (q (w 0x4c06f897b0fbd 0x4e02284850092 0x12401dc01d0f65 0x4c3d840578056) (w 0x1241d887a500ae 0xac02280490006 0x1c6c0ae813c8027 0x6bc241847f0df6)) (q (w 0xb3c00f801905f2 0x8b456481370342 0x161f980050516 0x2ac41a84a3043d) (w 0xdc00980050fba 0x163d288bf0056 0x31a200fc0130f55 0x261c51a80d1045e))))) (q (q (q (q (w 0x130c52789b303d2 0x49416783f3095e 0x9f404b80ac8093 0x60438001006a) (w 0x261c0a9814d01da 0xb3c1f980490686 0x7c015850b024a 0x1ec2002c8bf000a)) (q (w 0x14015801f806e 0x21422c40058f4a 0x20ec1c2848b0912 0xbfc1678ccf10ae) (w 0x13ec2d98636806b 0x1244003810b0f4e 0x4c00280270ffe 0xa9c3d140138056))) (q (q (w 0x4c30d8005059e 0x1e94002810f008a 0x12009c417000b 0xe009802b0006) (w 0x14001841b0f4d 0x105c00887a28007 0x148c20d87a70056 0x1e92002c02b0006)) (q (w 0x140158011803e 0xaa00fc8d70027 0xe0c1b3402781ee 0x4240c58b5306fe) (w 0x1bec241896302ba 0xbf417c8019027e 0xb3c0118b55024a 0x8b4466806d046e)))) (q (q (q (w 0xfcc00f80270006 0x223c0ae40198026 0x102446d8d35007a 0x110407d803f0462) (w 0x215c667839f05f6 0x186c0828bc5090a 0x7e167800305da 0x8c419286250311)) (q (w 0x4d445c876104aa 0x643d040238006 0x5042d04019917e 0x10340c28070804f) (w 0x1a7c52f827103ae 0x9c65686f50b3a 0x28544568105090a 0xc11688cd00da))) (q (q (w 0xa3c09584cc804f 0x179400184d702ce 0x143f8802b003a 0x4d40b3403d8f62) (w 0x1fc4403803d0202 0x742f280bf0006 0x6400287b10056 0xf5c1d288da807b)) (q (w 0x135c17f89e90cce 0x285401e84850272 0x7400187b10bca 0x1400c87a7017e) (w 0x3f4406403d8056 0x6405f803d003a 0x1ffa01fc02b000a 0xf401f8007004e)))))))) (q (q (q (q (q (q (q (w 0x6405f801d0f4e 0x1e92013c02b000a 0x1ec4468803d800a 0x2fa01fc027093a) (w 0x74013849101fa 0xfc002802b0032 0x1140038034808b 0x9c24e8491007e)) (q (w 0x1400c80bf003a 0x112407140278056 0x27dc1ae82890582 0x4e417f83c10816) (w 0x1e9c01380bf0006 0x6400e880d0fe2 0x2d0a01ac0050056 0x1be437d80990e42))) (q (q (w 0x1b430d80390242 0x1fc44068a15006a 0x9c05f801d0006 0xac00280190f4e) (w 0xc45728876806b 0x27a46568349042a 0x193c3ff8a15090a 0x7400187a7006a)) (q (w 0xac0028019017e 0xf2c0714031804e 0x1864310865f07a6 0x1c842f880c50252) (w 0x21dc5cb826f0202 0x11b437a86d50abe 0x2541608cbf0e8a 0x2743d881610816)))) (q (q (q (w 0x4e426b88f905fe 0x127401387f101fa 0x740188491142a 0xc0028019017e) (w 0x193c3d140318056 0xac0018031004e 0x451e40198032 0xbc03f820d15ca)) (q (w 0xd0c4c3805902a6 0xb3c003801904d2 0x60158003007a 0xed41dc83330b7d) (w 0x2d9c5f083dd02fa 0x1ecc3d585870d82 0x12dc00087ad000a 0x9a43d38013003e))) (q (q (w 0x6164803d0032 0x1c00080230f51 0xac01e8013059e 0x1c01140018f06) (w 0x16167802b007a 0x128418d8bcb086d 0x17b4519815f00ce 0xf54635806f03da)) (q (w 0x9a400f8007017a 0x126c39f82150032 0xac01e87a70002 0x11e400982cf0006) (w 0x4c00287a90f4e 0x107c3d38125083e 0x293c67189088003 0x1c00087a2800b))))) (q (q (q (q (w 0xc291802b007a 0xa0434d40018056 0x34c2e786bb041a 0x9e41a38233011a) (w 0x58c660857b116a 0xbfc29183a30af2 0x4620b80108007 0x196434984111161)) (q (w 0x2c9a009c001093a 0x18a4458800105d2 0x33b429e8013101a 0x201c291860f07aa) (w 0x440754013806e 0x6600080208023 0xeac020853105e5 0xbd4008401f8002))) (q (q (w 0x134a010c0a3117e 0xcdc1df8075004a 0x40a480110c6a 0x8f400f87ac8047) (w 0xeec12e863507fe 0x4414c80c30292 0x14c0cc40258002 0xdb400b815306ca)) (q (w 0x1eac1ea8343106e 0x12dc354802501b2 0x1e9c15f87a507e6 0x7c0118417083e) (w 0x4431a83ff047a 0x30c0a483bb04ba 0x7e3d780010532 0x542a381b319bd)))) (q (q (q (w 0x58c13d811914da 0x54a00ac001042a 0x1d543af86ff00fa 0x11fc51682fd0b06) (w 0x20d41a189970906 0x572011c52302c6 0x14f431f863d00fa 0x186441c81dd0b72)) (q (w 0xe6c1d687430302 0x10140c886030b0e 0xf1c3608be116ce 0x1eac3d980010a4a) (w 0x3dc20182690046 0x2ca012c59f0022 0x24d438d8055035e 0x31fa013cc7313e2))) (q (q (w 0x9c69481990906 0x3641078ced0a8a 0x12dc3d6821507aa 0x3dc291802507e6) (w 0x22fc0088021003e 0x17041c040118f5e 0x20d41b687030276 0x36a00fc3d50686)) (q (w 0x6bc0fe85450e22 0xbe41078b5119da 0x8fc05b82628043 0x443d040258002) (w 0xcba008c4210032 0x73447b402b8686 0xc60008298805f 0x17c0d682250245)))))) (q (q (q (q (q (w 0x402083ab0292 0x3c03183d8806b 0xf6105879a8073 0x13240ea80350071) (w 0x52400883370c4e 0xd601880010756 0x5cc1ca80d70375 0x17c0d681a90712)) (q (w 0x5d41ca403f8002 0xe403185330352 0x4313803f001e 0x15bc3758c3e807f) (w 0x1cec022c3d506ba 0x1f6c17f89f703ee 0x1ee400884b70eea 0x13a401f84fb077e))) (q (q (w 0xc40a483370f62 0x424e80350d26 0x40178856807f 0x20bc04f879a805f) (w 0xbc024c0f9022a 0x4427386a90c66 0x8140b984c10e5e 0xe402f81ad0352)) (q (w 0x6e40a483370c4e 0xbe00080110c6a 0x215c28085850141 0x170451d40538c6a) (w 0x190432186471096 0x454417811b1466 0xafc02987ff014e 0x13041dd825d03ba)))) (q (q (q (w 0x18d400883370176 0x2cbc0fb40578002 0x186c42b89c1138a 0x1243ff40598c6a) (w 0x4402b84e700b2 0x20ac65188248093 0x13ec02487eb1062 0xfc31a81b9005e)) (q (w 0xd401881490022 0x343d7402f8002 0x3601a802f0022 0x1fda017c50d1561) (w 0x173a01ac7ff0006 0xe8c3368c4119c2 0x112c07b8a330c36 0x442cf87b1006a))) (q (q (w 0xfe46908216807f 0x26c1688049853a 0x45429d82ff05e2 0xd4225801b007e) (w 0x4942cf84b70a46 0x6e00080110f62 0x15b40a584a10bb1 0x4430d82f1165a)) (q (w 0x185431e403f8002 0x134c29e837704ae 0x29c2da84e30cfa 0xac4292803f0ffe) (w 0xcdc00d84b30c12 0x15e00080110f62 0xb442408c2714e9 0x215c384861b0542))))) (q (q (q (q (w 0x1f7c28080f90c26 0x167c00884b700ae 0x15e00687af0f62 0x1eaa02cc9b51659) (w 0x162033c59f0006 0x10ec266856d04b2 0x154c19b806705b2 0x6ea02cc0010022)) (q (w 0x16407b4067950e 0x3402b87af0f42 0x16600e87ae80af 0x3da02bc0570022) (w 0x743d8801b007e 0xc07b401b8022 0x20fc274873b0b3e 0xfe0008553066e))) (q (q (w 0x2ec05a80dd001d 0x39c1fc406d8002 0x2a401980550d46 0x1774027806d0006) (w 0xd40b1802f0326 0xe3d58523003a 0x10ec2c5839500cd 0x53c0a8800305b2)) (q (w 0x6c2a9803f0256 0x4008859f066e 0x3402b87af0f42 0x26c02440038f4a) (w 0x4343fc80a101e6 0xbc402981c30586 0x49425b82ff0c36 0x400885230f62)))) (q (q (q (w 0x20c21c8c8a8037 0x2c4436b81fd02b6 0x33b4107848f002a 0x13bc2c4809b0752) (w 0x8542d68a3307aa 0x6c3ff882f014e 0x7425b87b1024a 0x5600080110a46)) (q (w 0x10b200dc0110f45 0x182418e8c1102b2 0x1eac4fe82dd0966 0x33bc1ae8ced0206) (w 0xf540258045042a 0xbfc4fb84b70f5a 0x34841fc402f8002 0x10f42fa811d0136))) (q (q (w 0x40c07f89fd05ba 0x18d41ea804b19da 0xba019c001042a 0x6c2918635020e) (w 0xbe0068003002a 0xce677835d0065 0x6c01781250f2a 0x5424e8693096e)) (q (w 0x3429182ff13ee 0x3dc0018011003a 0x4944fb8032805f 0x3543f8880705fe) (w 0x12dc2918015005e 0x4400e8693001a 0x1ebc3d0849d0006 0x17c12083948007))))))) (q (q (q (q (q (q (w 0x133450f80390742 0x52419b86270756 0xbd43ed400d8002 0x5401e87fe802b) (w 0x10400687b107b6 0x740a483ab0062 0x3600080030022 0xbfc65d856702f5)) (q (w 0x2304291817b0a4a 0x2fa00ac2f50f62 0x100c00880150a46 0x5409887fe802b) (w 0xc008801d001a 0x42c2748774801b 0xa640a480110f62 0xbd403d40158002))) (q (q (w 0x562018011002a 0x174c32880891051 0x7400a87ff105e 0xb7200ac0010022) (w 0x2d2c4f483d50206 0x8544a9815b024a 0xbfc3d884610a3e 0xbe000848505ea)) (q (w 0xce3ef864f0fd1 0xbc3ff864f105d 0xc00680150066 0x1b6a001c011003a) (w 0x120c23f8051019a 0x20d4070802b07ee 0x36290810b0896 0x1eca001c0030f5d)))) (q (q (q (w 0x1e9400d84f70a9a 0x400181db083a 0x1f9c57d87ee8023 0x10743d284f70022) (w 0x4001800903b6 0x343d540118f5a 0x7c42608478801b 0xe402f81ad0352)) (q (w 0xcdc0a4838d0c4e 0x400181db0012 0x107400687a4802b 0xc0048015042a) (w 0xe3d0801b0022 0x992006c00104c5 0x412e40118002 0xae00080c6802b))) (q (q (w 0x8fa017c0010191 0x418540338002 0xe60008330806b 0x8f201ec00104ad) (w 0x412c403f8002 0x11600082e88083 0xe3a024c00106e1 0x41f2404b8002)) (q (w 0x14e00083e880a3 0xf0a02ac0010115 0x429540578002 0x1b600084ca80cf) (w 0xb7a037c0010185 0x402640718002 0x1d60008146809b 0x117203bc0010345))))) (q (q (q (q (w 0x4021407b8002 0xe00187a68003 0x106c3d284230c95 0x6ea001c0030036) (w 0xcc007401b807e 0xfe0a287fa8067 0x1e8a001c0190005 0x11423c40438146)) (q (w 0x12842fe8664808b 0x11448a8035087a 0x1ea419082ff0f62 0x1ea43d08cdb0006) (w 0x278a01ac0430006 0x1ebc3d380350006 0x1d400a40358032 0x56033800f005e))) (q (q (w 0x1ea2017c41d0069 0xbc3d240358006 0x10e00c87a0805f 0x142022c2f5005d) (w 0xf8c05880770036 0xbac1cf80048037 0x13fc257883b05f6 0x1f92002c61b090a)) (q (w 0x1f9a028c0030032 0xba033c019106a 0x42c3d187b102de 0x350403c4075805e) (w 0xe7c00c87e5000a 0x121417a82ed149a 0x1ebc001861b005e 0x12c0aa400580ea)))) (q (q (q (w 0x1de21080048097 0x12143d1854d00cd 0x1dc0028009005e 0x1160228074800b) (w 0x31ec50b85810ba9 0x14fc30d84850a22 0x19c1ac882480cf 0x114242805119f2)) (q (w 0x1603a8005005e 0x153422140458842 0x114002860f005e 0x116c0aa40058086) (w 0x1600287a6805f 0x107c00240438836 0x10e02187a4808b 0x19e02182830009))) (q (q (w 0x1fec021864b0009 0x552021c067008a 0x47c000807b03a6 0x6001802b0072) (w 0x46001802f0021 0x36001804b0019 0x1602184230009 0xc420f806d0221)) (q (w 0x1ebc002803b0f62 0xbe00280f68057 0x30441a403b8f5e 0x2b0c093801707aa) (w 0x22fc00284ff095e 0xec003803f0056 0x1e84002803509fe 0x1eca003c0190f5e)))))) (q (q (q (q (q (w 0x278c0974017800a 0x3a402981750226 0x17c00a800f0092 0x161c00d804f00c6) (w 0x74037803107c6 0x103200ac0030c06 0x11c0658483067a 0x194551844f01e2)) (q (w 0xf5406c80551b0a 0x1ea43d6853f0172 0x540018c370062 0x1bc3d880070f56) (w 0x5c00e802f006e 0x5c00e88bf0f06 0x4940b287a6800f 0x1e3d78017000e))) (q (q (w 0x1a640034015866a 0x112c48a80348037 0x543d3810b003b 0x1e00384230036) (w 0xc4200ac02d0f49 0x18bc19c802904ce 0x2bc1bb83e700ae 0x6ea00dc00300de)) (q (w 0xecc040806b00e6 0x8745ab801b07ba 0x16c012800e8053 0x3e01c80ef00c2) (w 0xf7405783e700ad 0x7fc03480810672 0x2d5c014830d13d6 0xe4038821d001e)))) (q (q (q (w 0x1a72007c00300de 0xc4400d83bd07ba 0x6dc31885eb02aa 0x1bc07880290082) (w 0x3200dc003000e 0x3bc030805b0066 0x2c049400d800e 0x440008155056e)) (q (w 0x6c01e8041075e 0x1c037803901e2 0x1340aa40018006 0x3c006800101ca) (w 0x1eac03781270ede 0xb401c80230f06 0x5401b87b1024a 0x1400180070f4e))) (q (q (w 0x6407580170f42 0x61a287ad0f46 0x145428480091031 0x2600180071406) (w 0x14001805d1039 0x1c01680128017 0x5bc2cf87b11012 0x1ec400087a7002e)) (q (w 0x2a8c005400d8842 0x1e9c1ea82150012 0xa340cc400b800e 0x9c6778d290c76) (w 0x1f9400f85450042 0x2941078aa30b56 0x41ea82150012 0x340058003000e))))) (q (q (w 0x142001c0010f4e 0xf5410a80091546 0xc13480070002 0x1e8c210800d0f4e) (w 0x1420f803e8003 0xfcc000c6990002 0xc02c80168007 0x743d34003883a)) (w 0x50c0008003039e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h36 h41 h44 h58 h59 h64 h76 h79 h108 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2168,(R u121 Z3029 121)⟩,⟨(R Z404 u80 80),Z1388,Z2385,Z3293⟩,⟨(R (R Z665 u69 69) u79 79),(R u32 Z1562 32),(R u36 Z2650 36),Z3560⟩,⟨(R Z983 u81 81),(R u37 Z1910 37),(R Z2829 u53 53),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R u108 (R u76 Z2265 76) 108),(R u57 Z3117 57)⟩,⟨Z469,(R u21 Z1449 21),(R u16 Z2439 16),Z3323⟩,⟨(R u32 (R u16 Z791 16) 32),(R u36 Z1726 36),(R u36 Z2666 36),Z3666⟩,⟨Z1021,(R u37 Z1961 37),Z2863,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),Z2332,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z500 76),(R u32 Z1501 32),(R (R Z2562 u58 58) u178 178),Z3428⟩,⟨Z920,(R u36 Z1772 36),Z2765,Z3765⟩,⟨(R u21 Z1078 21),Z2009,(R u57 Z2923 57),Z4027⟩⟩,⟨⟨(R u76 Z178 76),Z1337,Z2359,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z554,Z1533,(R (R Z2615 u59 59) u179 179),Z3495⟩,⟨Z944,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2797,Z3854⟩,⟨(R u21 Z1131 21),Z2053,(R u121 Z2942 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1189,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u1 Z414 1),Z1392,Z2394,Z3301⟩,⟨Z677,Z1592,Z2654,Z3612⟩,⟨Z990,(R u101 Z1932 101),Z2838,Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1232 u96 96),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨Z479,(R u21 Z1461 21),(R u108 Z2472 108),Z3328⟩,⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z1730,Z2677,Z3690⟩,⟨Z1039,(R u37 Z1972 37),(R (R Z2884 u64 64) u184 184),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1293,Z2340,Z3199⟩,⟨Z505,Z1510,Z2580,Z3445⟩,⟨Z924,Z1782,Z2770,Z3810⟩,⟨(R u21 Z1085 21),Z2019,(R u121 Z2930 121),Z4033⟩⟩,⟨⟨Z284,Z1341,Z2369,Z3239⟩,⟨(R u108 (R u76 Z600 76) 108),Z1545,Z2630,Z3501⟩,⟨Z956,(R u37 Z1873 37),(R Z2803 u117 117),Z3871⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),(R u121 Z2973 121),Z4061⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u32 Z1197 32),(R u108 Z2205 108),(R u108 Z3090 108)⟩,⟨(R u65 Z434 65),Z1424,Z2411,(R Z3314 u96 96)⟩,⟨(R u16 Z687 16),(R u32 Z1608 32),Z2658,Z3639⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),Z2842,Z3953⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,(R u57 Z1245 57),(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨(R u76 Z488 76),(R u85 Z1478 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3413⟩,⟨Z896,Z1757,Z2684,Z3746⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),Z2888,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2345,Z3207⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1515 32),Z2590,Z3470⟩,⟨Z929,Z1811,(R Z2778 u53 53),Z3816⟩,⟨(R u85 Z1107 85),Z2025,(R u121 Z2934 121),Z4041⟩⟩,⟨⟨(R Z296 u69 69),Z1358,Z2373,Z3258⟩,⟨(R (R u76 Z612 76) u80 80),(R Z1549 u96 96),Z2642,Z3517⟩,⟨Z967,(R u101 Z1889 101),Z2812,Z3901⟩,⟨(R u85 Z1156 85),(R Z2112 u97 97),(R u121 Z2977 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1214,(R u108 Z2255 108),Z3105⟩,⟨Z455,(R u76 Z1434 76),Z2425,Z3318⟩,⟨(R Z720 u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2662,Z3649⟩,⟨Z1016,(R u101 Z1941 101),Z2852,Z3959⟩⟩,⟨⟨(R u1 Z92 1),(R Z1256 u17 17),(R u101 Z2320 101),Z3168⟩,⟨(R u76 Z496 76),(R u85 Z1490 85),Z2547,Z3420⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),(R Z2694 u100 100),Z3754⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z2908,Z4023⟩⟩,⟨⟨(R Z162 u12 12),Z1325,Z2351,Z3211⟩,⟨(R u76 Z542 76),Z1519,Z2594,Z3488⟩,⟨Z936,(R u36 Z1821 36),Z2793,Z3822⟩,⟨(R u85 Z1112 85),Z2035,(R u121 Z2938 121),Z4047⟩⟩,⟨⟨Z391,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2377,Z3262⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1554 32),Z2646,Z3524⟩,⟨Z971,Z1905,Z2823,Z3909⟩,⟨(R u85 Z1166 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2981 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2170,(R u121 Z3036 121)⟩,⟨(R Z405 u80 80),Z1389,Z2387,Z3295⟩,⟨(R (R Z668 u69 69) u79 79),Z1566,Z2651,Z3602⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R Z2830 u53 53),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1224,(R u108 (R u76 Z2268 76) 108),(R u57 Z3118 57)⟩,⟨Z476,(R u21 Z1452 21),(R u16 Z2444 16),Z3325⟩,⟨(R u16 Z792 16),(R u36 Z1727 36),(R u36 Z2667 36),Z3668⟩,⟨Z1036,(R u37 Z1969 37),Z2871,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),Z2335,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z501 76),(R u32 Z1504 32),(R (R Z2563 u58 58) u178 178),Z3430⟩,⟨Z921,(R u36 Z1773 36),Z2766,Z3769⟩,⟨(R u21 Z1080 21),Z2011,(R u57 Z2925 57),Z4030⟩⟩,⟨⟨(R u76 Z181 76),Z1338,Z2361,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z558,Z1536,(R (R Z2616 u59 59) u179 179),Z3496⟩,⟨Z945,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2798,Z3866⟩,⟨(R u21 Z1133 21),Z2057,(R u121 Z2943 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1191 32),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u1 Z417 1),Z1393,Z2399,Z3302⟩,⟨Z681,Z1597,(R u36 Z2655 36),Z3613⟩,⟨Z992,(R u101 Z1933 101),Z2839,Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4162,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨(R Z480 u12 12),(R u21 Z1462 21),(R Z2485 u80 80),Z3351⟩,⟨Z883,Z1732,Z2678,Z3694⟩,⟨Z1040,(R Z1983 u167 167),(R (R Z2885 u64 64) u184 184),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1296,Z2341,Z3204⟩,⟨Z512,(R u32 Z1511 32),Z2586,Z3447⟩,⟨Z925,Z1785,Z2771,Z3811⟩,⟨(R u85 Z1103 85),Z2021,(R u121 Z2931 121),Z4034⟩⟩,⟨⟨Z287,Z1352,Z2370,Z3242⟩,⟨(R u108 (R u76 Z601 76) 108),Z1546,Z2636,Z3503⟩,⟨(R Z957 u17 17),(R u37 Z1875 37),(R Z2804 u117 117),Z3872⟩,⟨(R u21 Z1143 21),(R u121 Z2102 121),(R u121 Z2974 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4137,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1199 32),Z2214,(R u108 Z3095 108)⟩,⟨(R u65 Z443 65),(R u76 Z1428 76),Z2414,(R Z3315 u96 96)⟩,⟨Z707,(R u32 (R u16 Z1609 16) 32),(R u36 Z2659 36),Z3641⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),Z2849,Z3954⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R u57 Z1248 57),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨(R u76 Z489 76),(R u85 Z1481 85),(R u121 Z2516 121),Z3415⟩,⟨Z897,Z1758,Z2686,Z3747⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1988 101),Z2889,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3208⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1516 32),Z2591,Z3471⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),Z2790,Z3817⟩,⟨(R u85 Z1108 85),Z2027,(R u121 Z2935 121),Z4042⟩⟩,⟨⟨Z336,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2374,Z3259⟩,⟨Z618,(R Z1550 u96 96),Z2643,Z3519⟩,⟨Z968,(R u101 Z1891 101),Z2813,Z3902⟩,⟨(R u85 Z1157 85),Z2117,(R u121 Z2978 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4144,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1215,(R u108 (R u76 Z2256 76) 108),(R u57 Z3106 57)⟩,⟨Z459,Z1435,(R Z2430 u79 79),Z3319⟩,⟨(R Z721 u80 80),Z1712,(R u36 Z2663 36),Z3661⟩,⟨Z1018,Z1958,(R Z2855 u117 117),Z3960⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),Z2325,Z3178⟩,⟨(R u76 Z497 76),(R u85 Z1493 85),Z2548,Z3424⟩,⟨Z903,Z1765,(R Z2698 u100 100),Z3755⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),Z2909,Z4024⟩⟩,⟨⟨(R u76 Z172 76),Z1331,Z2353,Z3225⟩,⟨(R u76 Z546 76),Z1520,Z2604,Z3489⟩,⟨Z941,(R u36 Z1822 36),Z2794,Z3823⟩,⟨Z1128,Z2045,(R u121 Z2939 121),Z4048⟩⟩,⟨⟨(R Z400 u80 80),Z1372,Z2380,Z3263⟩,⟨Z650,(R u32 Z1557 32),Z2647,Z3525⟩,⟨Z972,(R u37 Z1906 37),Z2824,Z3910⟩,⟨(R u85 Z1167 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2982 121),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2188,(R u121 Z3037 121)⟩,⟨Z406,Z1390,Z2388,Z3296⟩,⟨(R (R Z670 u69 69) u79 79),Z1571,Z2652,Z3610⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R Z2832 u53 53),Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1227,(R u108 (R Z2270 u100 100) 108),(R u57 Z3124 57)⟩,⟨Z477,(R u21 Z1456 21),(R u16 Z2450 16),Z3326⟩,⟨(R u32 (R u16 Z793 16) 32),(R u36 Z1728 36),Z2674,Z3670⟩,⟨Z1037,(R u37 Z1970 37),(R (R Z2880 u64 64) u184 184),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),Z2336,Z3186⟩,⟨Z502,Z1506,(R (R Z2565 u58 58) u178 178),Z3441⟩,⟨Z922,(R u36 Z1774 36),Z2767,Z3773⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),(R u57 Z2927 57),Z4031⟩⟩,⟨⟨(R u76 Z184 76),Z1339,Z2362,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u79 79),Z1543,(R (R Z2618 u59 59) u179 179),Z3498⟩,⟨Z946,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2799,Z3868⟩,⟨(R u21 Z1140 21),(R Z2058 u100 100),(R u121 Z2944 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1193 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R u1 Z420 1),Z1422,(R Z2406 u15 15),Z3304⟩,⟨(R u16 Z683 16),(R (R Z1600 u79 79) u96 96),Z2656,Z3632⟩,⟨Z1001,(R u101 Z1934 101),Z2840,Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4163,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),(R u37 Z2290 37),(R u121 Z3138 121)⟩,⟨(R Z481 u12 12),(R Z1470 u157 157),Z2488,Z3352⟩,⟨Z894,(R Z1737 u33 33),Z2680,Z3742⟩,⟨Z1041,(R u101 Z1985 101),Z2886,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1305,Z2342,Z3205⟩,⟨Z528,(R u32 Z1512 32),Z2588,Z3449⟩,⟨Z926,(R Z1791 u33 33),(R Z2776 u53 53),Z3813⟩,⟨(R u85 Z1104 85),(R u36 Z2022 36),(R u121 Z2932 121),Z4039⟩⟩,⟨⟨Z288,Z1353,Z2371,Z3246⟩,⟨(R u108 (R u76 Z606 76) 108),(R Z1547 u96 96),Z2639,Z3505⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),Z2806,Z3896⟩,⟨(R u21 Z1144 21),(R u121 Z2106 121),(R u121 Z2975 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1200 32),Z2222,(R u108 Z3097 108)⟩,⟨(R u65 Z447 65),Z1429,Z2416,(R Z3316 u96 96)⟩,⟨(R Z718 u80 80),(R u32 (R u16 Z1614 16) 32),Z2660,Z3642⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),Z2850,Z3957⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),(R u101 Z2311 101),Z3158⟩,⟨Z491,(R u85 Z1482 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3417⟩,⟨Z898,(R (R Z1759 u97 97) u100 100),Z2688,Z3749⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z2906,Z4017⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2347,Z3209⟩,⟨(R (R Z537 u12 12) u15 15),Z1517,Z2592,Z3473⟩,⟨(R Z932 u81 81),(R (R Z1815 u97 97) u100 100),Z2791,Z3820⟩,⟨(R u85 Z1109 85),(R u36 Z2028 36),(R u121 Z2936 121),Z4043⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2375,Z3260⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1552 u96 96),Z2644,Z3521⟩,⟨Z969,(R u101 Z1895 101),Z2814,Z3907⟩,⟨(R u85 Z1158 85),Z2135,(R u121 Z2979 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,(R u108 (R u76 Z2259 76) 108),(R u57 Z3111 57)⟩,⟨Z465,(R u76 Z1436 76),Z2435,Z3321⟩,⟨Z722,(R u36 Z1723 36),(R u36 Z2664 36),Z3663⟩,⟨Z1019,(R u37 Z1959 37),(R Z2856 u117 117),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2329,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z498 76),Z1496,Z2551,Z3425⟩,⟨(R Z906 u17 17),(R u36 Z1770 36),Z2753,Z3756⟩,⟨Z1076,(R u101 Z1999 101),Z2910,Z4025⟩⟩,⟨⟨Z173,Z1335,Z2354,Z3227⟩,⟨(R u76 Z547 76),Z1525,Z2610,Z3491⟩,⟨Z942,(R u36 Z1825 36),Z2795,Z3824⟩,⟨Z1129,Z2047,(R u121 Z2940 121),Z4049⟩⟩,⟨⟨(R Z401 u80 80),Z1376,Z2382,Z3291⟩,⟨Z651,(R u32 Z1558 32),Z2648,Z3557⟩,⟨Z980,(R u37 Z1907 37),Z2826,Z3911⟩,⟨(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3026 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4129,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u32 Z1187 32),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R u1 Z408 1),Z1391,Z2390,Z3298⟩,⟨Z671,(R Z1579 u15 15),(R u36 Z2653 36),Z3611⟩,⟨Z989,(R Z1931 u166 166),Z2837,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1230 u96 96),Z2276,(R Z3129 u53 53)⟩,⟨Z478,(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u32 (R u16 Z797 16) 32),Z1729,Z2675,Z3689⟩,⟨Z1038,(R u37 Z1971 37),(R (R Z2881 u64 64) u184 184),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2339,Z3187⟩,⟨Z504,Z1507,(R (R Z2567 u58 58) u178 178),Z3443⟩,⟨Z923,(R u36 Z1775 36),Z2768,Z3774⟩,⟨(R u21 Z1083 21),(R u36 Z2017 36),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4032⟩⟩,⟨⟨Z247,Z1340,Z2365,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z595 76) 108),Z1544,(R (R Z2619 u59 59) u179 179),Z3500⟩,⟨Z954,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2802 u117 117),Z3870⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),(R u121 Z2945 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4133,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1195,(R u108 Z2201 108),Z3052⟩,⟨(R (R Z429 u41 41) u137 137),(R u76 Z1423 76),(R Z2408 u15 15),Z3307⟩,⟨(R u16 Z684 16),(R (R Z1603 u79 79) u96 96),(R u36 Z2657 36),Z3635⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1935 101),Z2841,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R (R Z2299 u41 41) u173 173),(R u121 Z3143 121)⟩,⟨(R u76 Z486 76),(R u85 Z1475 85),(R u57 Z2490 57),Z3412⟩,⟨Z895,Z1755,Z2682,Z3745⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),Z2887,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,Z3206⟩,⟨Z532,(R u32 Z1513 32),Z2589,Z3469⟩,⟨Z927,Z1808,(R Z2777 u53 53),Z3814⟩,⟨(R u85 Z1106 85),(R u36 Z2023 36),(R u121 Z2933 121),Z4040⟩⟩,⟨⟨Z290,Z1355,Z2372,Z3257⟩,⟨(R u108 (R u76 Z611 76) 108),(R Z1548 u96 96),Z2641,Z3506⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1154 u151 151),(R u121 Z2109 121),(R u121 Z2976 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1202 32),(R u108 (R u76 Z2253 76) 108),Z3100⟩,⟨(R u65 Z450 65),(R u76 Z1430 76),Z2420,Z3317⟩,⟨(R Z719 u80 80),(R u32 (R u16 Z1620 16) 32),(R u36 Z2661 36),Z3644⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),Z2851,Z3958⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1254 57),(R u101 Z2317 101),Z3166⟩,⟨Z495,(R u85 Z1487 85),Z2541,Z3418⟩,⟨Z899,(R (R Z1760 u97 97) u100 100),Z2691,Z3752⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),Z2907,Z4018⟩⟩,⟨⟨(R u36 Z160 36),Z1316,Z2348,Z3210⟩,⟨(R u76 Z541 76),Z1518,Z2593,Z3475⟩,⟨(R Z934 u81 81),(R u36 Z1819 36),Z2792,Z3821⟩,⟨(R u85 Z1111 85),(R u36 Z2030 36),(R u121 Z2937 121),Z4046⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2376,Z3261⟩,⟨(R (R Z640 u5 5) u15 15),Z1553,Z2645,Z3522⟩,⟨Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815,Z3908⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z2980 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,(R u108 (R u76 Z2262 76) 108),(R u57 Z3112 57)⟩,⟨Z466,(R u76 Z1440 76),Z2437,Z3322⟩,⟨(R Z723 u80 80),(R u36 Z1724 36),Z2665,Z3665⟩,⟨Z1020,(R u37 Z1960 37),Z2859,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2330,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z499 76),Z1500,Z2560,Z3427⟩,⟨(R Z908 u17 17),(R u36 Z1771 36),Z2764,Z3757⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),Z2911,Z4026⟩⟩,⟨⟨(R u76 Z175 76),Z1336,Z2358,Z3231⟩,⟨(R u76 Z548 76),Z1532,Z2613,Z3493⟩,⟨Z943,(R u36 Z1831 36),Z2796,Z3825⟩,⟨(R u21 Z1130 21),Z2051,(R u121 Z2941 121),Z4054⟩⟩,⟨⟨(R Z403 u80 80),Z1381,Z2383,Z3292⟩,⟨Z654,(R u32 Z1560 32),Z2649,Z3559⟩,⟨Z982,(R u37 Z1908 37),(R Z2827 u53 53),Z3916⟩,⟨(R u85 Z1169 85),(R u108 Z2154 108),(R u121 Z3027 121),Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
