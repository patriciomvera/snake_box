import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s1561270 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131953475846196) (lf 548871) (lf 548871)) (lf 11745419407) (lf 14430134419) (lf 1139548160517701820)) (node (node (lf 9961593105863934074886) (lf 16107159664) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16845856923) (lf 51132995575837) (lf 3522869)) (node (lf 10404369013426366930962) (lf 118211393167559) (lf 107598678058756990325784612) (lf 3457381)) (node (lf 2751782919) (lf 1695823) (lf 13577312605488242360368) (lf 10470015004))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 119311307415701) (lf 3227907)) (node (lf 1204243) (lf 851282596235411612) (lf 139103053652125) (lf 3178821)) (node (lf 8117414157133615939724) (lf 12101532530700077023300) (lf 130857051930790) (lf 3506545)) (node (lf 10920940892388331929608) (lf 13893165199) (lf 1007735) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 11363716799950764785684) (lf 122610110881991) (lf 3277077)) (node (lf 1946329093) (lf 1630403) (lf 123710025195735) (lf 3244363)) (node (lf 123156108132508) (lf 972891882211803272) (lf 62129722662957) (lf 9663963152)) (node (lf 1433773) (lf 62127843385361) (lf 1728691) (lf 876579))) (node (node (node (lf 92918464454791) (lf 15772418144) (lf 92918464454791) (lf 92918464454791)) (lf 170432221560870) (lf 1008925627905638600) (lf 3309863)) (node (lf 810733704834072708) (lf 112713432342661) (lf 141302345490653) (lf 3490135)) (node (lf 55528894341157) (lf 7315529805) (lf 69826572574767) (lf 86871887822876)) (node (lf 11879686285) (lf 123709085524113) (lf 16980599003) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 64327672045637) (lf 1720444884832141406)) (node (lf 927837190414786694) (lf 4094124061) (lf 139103322218715) (lf 3473719)) (node (lf 120407060603027) (lf 13490512007) (lf 130307497435301) (lf 3178861)) (node (lf 11342766215) (lf 5436465167) (lf 141303419363505) (lf 10603749406))) (node (node (node (lf 11074117765) (lf 1032259) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 972894631594852500) (lf 3326211)) (node (lf 10403094675) (lf 12819218590) (lf 53332690034775) (lf 3211591)) (node (lf 157236471259162) (lf 12101532530700077006856) (lf 62129453998121) (lf 3252619)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 1007715) (lf 1335363))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 101716973740181) (lf 999917878962176150) (lf 3473689)) (node (lf 5704425477) (lf 46734412161093) (lf 123710025097375) (lf 3391821)) (node (lf 319523) (lf 1695949) (lf 132507057823949) (lf 9664225296)) (node (lf 1925295) (lf 132505178595529) (lf 7852433461) (lf 16107044899))) (node (node (node (lf 110510650499205) (lf 15301697636) (lf 110510650499205) (lf 110510650499205)) (lf 170432221560870) (lf 14832853203) (lf 3457321)) (node (lf 86871553228934) (lf 125908377247941) (lf 141302345474257) (lf 3277149)) (node (lf 125905692598437) (lf 100344827939109294114897932) (lf 132507191861423) (lf 98966515908636)) (node (lf 15906218149) (lf 8265082710607389065360) (lf 141304224768237) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 7583703085) (lf 12544308438262509879316) (lf 17249050865)) (node (lf 88520417992841) (lf 11658617006051033448476) (lf 123709890928845) (lf 3350935)) (node (lf 51129237069845) (lf 7896134315035445444742) (lf 16040878279) (lf 3285391)) (node (lf 26940786663461) (lf 7449862223) (lf 1153054011731837104) (lf 123155906297886))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 417811) (lf 65427317907527) (lf 3482023)) (node (lf 14161207443) (lf 2621488) (lf 69825498701911) (lf 3375433)) (node (lf 8191210140627843104918) (lf 114912455614601) (lf 876643) (lf 3416479)) (node (lf 828759099802173604) (lf 62128917192783) (lf 811059) (lf 14227767331))) (node (node (node (lf 2751537157) (lf 125358687682646) (lf 2751537157) (lf 2751537157)) (lf 101716973625493) (lf 119311441764553) (lf 3326235)) (node (lf 83418980840616371454885892) (lf 55530236715013) (lf 1008928926708908190) (lf 3391829)) (node (lf 1368227) (lf 1695939) (lf 139104127590605) (lf 117657408552976)) (node (lf 4094042157) (lf 132505178595473) (lf 17248755897) (lf 1032227))) (node (node (node (lf 86321394720901) (lf 15301853284) (lf 86321394720901) (lf 86321394720901)) (lf 4094124083) (lf 14967070875) (lf 3195179)) (node (lf 2293780) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 3440993)) (node (lf 125906229502117) (lf 14027432077) (lf 62129856946257) (lf 116558702215196)) (node (lf 1433647) (lf 6107603027) (lf 139105067180221) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 7583703057) (lf 121510330785989) (lf 141304157569248)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 139103322218653) (lf 3473729)) (node (lf 88521223397525) (lf 57729259986953) (lf 15973761222) (lf 3408241)) (node (lf 57727649128487) (lf 14966989007) (lf 974965) (lf 16912728094))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (lf 837768498751226002) (lf 1540295949585891398) (lf 3211529)) (node (lf 1946329107) (lf 581699) (lf 69825364451415) (lf 3490121)) (node (lf 88521357631633) (lf 972891882211819716) (lf 1925347) (lf 3441023)) (node (lf 828759099802157192) (lf 62128917192781) (lf 2056403) (lf 15033172003))) (node (node (node (lf 4899086345) (lf 16913186902) (lf 4899086345) (lf 4899086345)) (lf 828761849185206420) (lf 123709622493385) (lf 3178789)) (node (lf 99516339626117) (lf 97926090784102505085681668) (lf 193520556818524) (lf 3359063)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 15771762704)) (node (lf 7315234853) (lf 132506252353741) (lf 17181638840) (lf 13087604776))) (node (node (node (lf 112711552868493) (lf 2064619) (lf 112711552868493) (lf 112711552868493)) (lf 12819325107) (lf 53332555816989) (lf 3326251)) (node (lf 17044376608787) (lf 47834058006599) (lf 1876069) (lf 3539297)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 62129722695729) (lf 10469859356)) (node (lf 11879702695) (lf 14430150867) (lf 139104127525053) (lf 123157382692916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912908340) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 14698569875) (lf 1153060608667254972)) (node (node (lf 87420906365063) (lf 2064510) (lf 87420906365063) (lf 87420906365063)) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 3359031)) (node (lf 87421711769747) (lf 13893181639) (lf 107598678076771388835266596) (lf 3506533)) (node (lf 10846892702916925472774) (lf 5436465223) (lf 13577312604388730732592) (lf 10603487262))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 121510330671253) (lf 3252619)) (node (lf 1812111379) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 3227973)) (node (lf 8117414155484147122316) (lf 12101424440460528091144) (lf 62129454227529) (lf 3539313)) (node (lf 10920940892388331913224) (lf 16040845519) (lf 974947) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 11363716796102272647188) (lf 119311441649815) (lf 3375385)) (node (lf 3557007381) (lf 1728707) (lf 123710025195679) (lf 3260747)) (node (lf 123156108116112) (lf 647245) (lf 13429734148749316948012) (lf 10939924496)) (node (lf 1532077) (lf 62128917192721) (lf 137454121795762) (lf 1925155))) (node (node (node (lf 110510650499207) (lf 131956428636256) (lf 110510650499207) (lf 110510650499207)) (lf 20804714546) (lf 6376104027) (lf 3375401)) (node (lf 954848892909928580) (lf 125908377215173) (lf 123710025179345) (lf 3539287)) (node (lf 55528894275589) (lf 6241755205) (lf 13503521126143666798638) (lf 10469269532)) (node (lf 15906250925) (lf 132505178546321) (lf 16980598971) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 51132995510293) (lf 1720444884832075870)) (node (lf 927837191354310790) (lf 4094074925) (lf 139103053766869) (lf 3506487)) (node (lf 981886983952621714) (lf 14430101703) (lf 129757741859012) (lf 3309933)) (node (lf 11745419399) (lf 6375989319) (lf 141303419347153) (lf 109961766567966))) (node (node (node (lf 13221601413) (lf 1597566) (lf 13221601413) (lf 13221601413)) (lf 434227) (lf 990909030104334484) (lf 3350935)) (node (lf 12013707411) (lf 21475328048) (lf 69825498701915) (lf 3227975)) (node (lf 157236471259150) (lf 114912455614661) (lf 1621353596925313064) (lf 3449251)) (node (lf 101716168335497) (lf 1712209) (lf 1007699) (lf 1597603))) (node (node (node (lf 2751537159) (lf 16913170516) (lf 2751537159) (lf 2751537159)) (lf 103915996995749) (lf 972895731106496662) (lf 3490073)) (node (lf 5704687637) (lf 55530505183301) (lf 122610245099679) (lf 3359055)) (node (lf 417827) (lf 1679555) (lf 132507057823917) (lf 13087408144)) (node (lf 1532067) (lf 114912858284177) (lf 8523800663) (lf 16107462768))) (node (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 12416622761) (lf 16846135515) (lf 3506473)) (node (lf 117657878806662) (lf 117111747289221) (lf 8302034753247350751392) (lf 3318163)) (node (lf 99517145063557) (lf 14027432133) (lf 16040714415) (lf 10469531676)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 141304224768221) (lf 16912810024)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 3288670225) (lf 12544308434414017740820) (lf 17249050849)) (node (lf 97317584773263) (lf 103916399665309) (lf 139103322218709) (lf 3375425)) (node (lf 51131384569883) (lf 1646665) (lf 16040878247) (lf 3309935)) (node (lf 22542605918217) (lf 7449731087) (lf 1085498367919390896) (lf 125354929586206))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 12550840499) (lf 12618104422856248672326) (lf 3514795)) (node (lf 12013756563) (lf 21475328048) (lf 53332690001951) (lf 3408201)) (node (lf 8191210140627843104910) (lf 119311039013061) (lf 1007723) (lf 3359103)) (node (lf 792726454291169416) (lf 53331750395977) (lf 679987) (lf 14228414548))) (node (node (node (lf 4899020805) (lf 14362173526) (lf 4899020805) (lf 4899020805)) (lf 103915996881045) (lf 14564384981) (lf 3359007)) (node (lf 99516339626131) (lf 55531042086981) (lf 1843297) (lf 3473749)) (node (lf 1466531) (lf 1794255) (lf 139104127590573) (lf 123154966773776)) (node (lf 3288702989) (lf 123709085556937) (lf 2097368) (lf 1335422))) (node (node (node (lf 112709673787525) (lf 16107044971) (lf 112709673787525) (lf 112709673787525)) (lf 4094124059) (lf 9224371956933029675162) (lf 3244331)) (node (lf 18790645768) (lf 8412634141899923931268) (lf 1859683) (lf 3473761)) (node (lf 125906229436549) (lf 14832738501) (lf 62129856946225) (lf 117658213859356)) (node (lf 3288719399) (lf 5704933395) (lf 141304224653533) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 876611) (lf 1409359877) (lf 1409359877)) (lf 97318524493969) (lf 117112149942421) (lf 3162371)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 139103053717709) (lf 3506497)) (node (lf 121506840682637) (lf 57729796874309) (lf 15973761190) (lf 3441009)) (node (lf 10920688686960707141640) (lf 16040730831) (lf 1007733) (lf 10604232734))) (node (node (node (lf 10134560903) (lf 16913072200) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 1540295950055694406) (lf 3293455)) (node (lf 3556941843) (lf 680003) (lf 52232909938719) (lf 3539273)) (node (lf 123705863954589) (lf 936859236700815496) (lf 2056427) (lf 3506559)) (node (lf 385069) (lf 53331750395921) (lf 2056371) (lf 15033720928))) (node (node (node (lf 40134926016521) (lf 14362329174) (lf 40134926016521) (lf 40134926016521)) (lf 846776247694688404) (lf 15101272277) (lf 3309861)) (node (lf 117108525670533) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3408215)) (node (lf 55528357437477) (lf 1679437) (lf 9298226494919463764140) (lf 131951059927056)) (node (lf 7315365933) (lf 123709085556881) (lf 2056315) (lf 109962437656616))) (node (node (node (lf 918828891648401540) (lf 1032299) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325083) (lf 53332555767885) (lf 3375413)) (node (lf 32437673631771) (lf 47833655336967) (lf 59930162274341) (lf 3342691)) (node (lf 8412526040113556504708) (lf 14832738445) (lf 13577312605488510992464) (lf 15771861020)) (node (lf 11879702671) (lf 14698586323) (lf 1153060609606910172) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 12080627764) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 8043744303020015894674) (lf 14093884496544902529118)) (node (lf 96217938927759) (lf 1548349) (lf 12839352759550854397980) (lf 3408183)) (node (lf 102815008792731) (lf 14430052551) (lf 107598678076773038304034852) (lf 3539301)) (node (lf 96218610196615) (lf 6376005711) (lf 141303419363565) (lf 92369580261406))) (node (node (node (lf 13221568645) (lf 2064451) (lf 13221568645) (lf 13221568645)) (lf 132503030800529) (lf 990910679573217476) (lf 3260675)) (node (lf 10109185075051814354963) (lf 12819316910) (lf 9298167940976811278492) (lf 3260741)) (node (lf 8117414157133615890572) (lf 12101532526851584983048) (lf 62129454227497) (lf 3359091)) (node (lf 97318121824421) (lf 14966972559) (lf 974931) (lf 548899))) (node (node (node (lf 13355901063) (lf 14227955796) (lf 13355901063) (lf 13355901063)) (lf 103916265447603) (lf 118211661586583) (lf 3408153)) (node (lf 5704491029) (lf 1859779) (lf 123710025162959) (lf 3293515)) (node (lf 1335331) (lf 745551) (lf 13429720636300764741676) (lf 92368640737296)) (node (lf 1433763) (lf 101553901283135817486237712) (lf 7852564565) (lf 1335403))) (node (node (node (lf 110512261111943) (lf 16913268832) (lf 110512261111943) (lf 110512261111943)) (lf 170432221560870) (lf 6376087635) (lf 3408169)) (node (lf 118208171532435) (lf 117111478853765) (lf 123709890961617) (lf 3178845)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 16175194319) (lf 10940022812)) (node (lf 12684992677) (lf 132506252353681) (lf 16846119099) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 7583703087) (lf 12544308438262509879364) (lf 1720444884563640414)) (node (lf 10035389090457605734408) (lf 4094074909) (lf 121510733455517) (lf 3522871)) (node (lf 1286173) (lf 13893165191) (lf 129757741858980) (lf 3211631)) (node (lf 783718705347707014) (lf 7449731143) (lf 141303419347121) (lf 116558836432926))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 990910679573102740) (lf 3416479)) (node (lf 10403111059) (lf 21475328048) (lf 53332690034719) (lf 3293511)) (node (lf 7010483411371519295630) (lf 110514274869385) (lf 893035) (lf 3187075)) (node (lf 101716705222821) (lf 53331750412361) (lf 1007667) (lf 13422362659))) (node (node (node (lf 4899020807) (lf 14228111444) (lf 4899020807) (lf 4899020807)) (lf 103916265447589) (lf 999917878962077846) (lf 3522841)) (node (lf 46732801187861) (lf 55531042054213) (lf 122609976598687) (lf 3178833)) (node (lf 811043) (lf 1794253) (lf 139104396091597) (lf 109960827043856)) (node (lf 1925307) (lf 132506252353743) (lf 1040503) (lf 2064419))) (node (node (node (lf 110512261177481) (lf 131956697071716) (lf 110512261177481) (lf 110512261177481)) (lf 12416614568) (lf 14967070931) (lf 3522857)) (node (lf 18790645768) (lf 125907840311429) (lf 9445746397716005191840) (lf 3375457)) (node (lf 125906229469349) (lf 14832771277) (lf 1080995317913600174) (lf 13087506460)) (node (lf 15906218125) (lf 1728595) (lf 141304224768189) (lf 11275321384)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 7583703081) (lf 12544308438262509764628) (lf 141304224686305)) (node (lf 114910844559503) (lf 139100906021045) (lf 123709890928797) (lf 3408193)) (node (lf 51131384569877) (lf 40136939708425) (lf 15235342503) (lf 3342703)) (node (lf 57727112241189) (lf 100949364644900102929432590) (lf 1153054011731607728) (lf 10604077086))) (node (node (node (lf 4764803079) (lf 13422649416) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 1540282755446358086) (lf 3547567)) (node (lf 7748434236364146507923) (lf 1597507) (lf 69825498701903) (lf 3424585)) (node (lf 8191210140627843072142) (lf 114912455598217) (lf 1941739) (lf 3383707)) (node (lf 828755251310133384) (lf 62127843418185) (lf 111830139851395718072385586) (lf 14362001443))) (node (node (node (lf 40134925950981) (lf 15772336214) (lf 40134925950981) (lf 40134925950981)) (lf 846777897163571364) (lf 15101272279) (lf 3490079)) (node (lf 117108525670547) (lf 46734412128261) (lf 1585320401457348688) (lf 3490133)) (node (lf 1859747) (lf 1925327) (lf 139104127393965) (lf 125353990062096)) (node (lf 7315267629) (lf 132505178579145) (lf 2097336) (lf 98967321215016))) (node (node (node (lf 95118293082253) (lf 16108052592) (lf 95118293082253) (lf 95118293082253)) (lf 12685107379) (lf 1810525) (lf 3260715)) (node (lf 2293768) (lf 8412670172895966150788) (lf 13060772240729089523746) (lf 3490145)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 62129856913457) (lf 123155772080156)) (node (lf 7449485359) (lf 6107619411) (lf 141304224653501) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 121510599237829) (lf 3187075)) (node (lf 7674638256168252850312) (lf 139100905971869) (lf 121510330736797) (lf 3522881)) (node (lf 121506572181645) (lf 44535120437257) (lf 15168225446) (lf 3457393)) (node (lf 10920940892388331929636) (lf 14966972615) (lf 958547) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 13422805064) (lf 11208302727) (lf 11208302727)) (lf 11363464594523139899412) (lf 12618104422856248672326) (lf 3457297)) (node (lf 5704425491) (lf 811075) (lf 69825364418639) (lf 3162443)) (node (lf 123705863954577) (lf 972888033719779464) (lf 1941613) (lf 3539327)) (node (lf 368675) (lf 62128917192777) (lf 1859795) (lf 15301640227))) (node (node (node (lf 4899282953) (lf 125359358771296) (lf 4899282953) (lf 4899282953)) (lf 846777897163456660) (lf 14564368585) (lf 3211559)) (node (lf 117110136348821) (lf 117111747322053) (lf 193520556818512) (lf 3424599)) (node (lf 55528894308389) (lf 5436448837) (lf 1957999) (lf 16912613392)) (node (lf 11879686309) (lf 132505178579089) (lf 8523833435) (lf 116559507521576))) (node (node (node (lf 918828892453707908) (lf 1925246) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845889723) (lf 53332555767837) (lf 3391797)) (node (lf 50029859676187) (lf 12027628456416746422278) (lf 107598678076773038304280644) (lf 3375461)) (node (lf 1368103) (lf 15906480269) (lf 13577312605488510992432) (lf 131951865233436)) (node (lf 16040468655) (lf 14295916691) (lf 1153060609606910140) (lf 12080472116))))) (node (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 1744981) (lf 1720444884832141422)) (node (lf 113810124972175) (lf 4094124085) (lf 123709890978005) (lf 3424567)) (node (lf 120407194837147) (lf 118210990497927) (lf 125909316706469) (lf 3228009)) (node (lf 11745435815) (lf 7449747535) (lf 141303419363537) (lf 98966650126366))) (node (node (node (lf 10000375941) (lf 2064579) (lf 10000375941) (lf 10000375941)) (lf 1080961229026328744) (lf 990910679573217428) (lf 3293443)) (node (lf 10134659219) (lf 12819316894) (lf 1826911) (lf 3342661)) (node (lf 1302559) (lf 12101532530700077023240) (lf 57731139051561) (lf 3539315)) (node (lf 101716168335525) (lf 16040714383) (lf 974899) (lf 1597475))) (node (node (node (lf 13356032135) (lf 15772319828) (lf 13356032135) (lf 13356032135)) (lf 101716973740197) (lf 999917878962176198) (lf 3424537)) (node (lf 3556941829) (lf 1613893) (lf 123710025162911) (lf 3342667)) (node (lf 303139) (lf 12175328519692063703106) (lf 139104396091621) (lf 98965710602256)) (node (lf 1532079) (lf 123709085573321) (lf 7852564533) (lf 1925283))) (node (node (node (lf 92918464454789) (lf 15033417824) (lf 92918464454789) (lf 92918464454789)) (lf 20804714534) (lf 14967087323) (lf 3424553)) (node (lf 118208171532423) (lf 125907571875973) (lf 123709890961569) (lf 3244381)) (node (lf 99517413531813) (lf 7315628109) (lf 16175194287) (lf 92369446043676)) (node (lf 11611185293) (lf 8855446076609906966728) (lf 1135045110511911098) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 3288703017) (lf 12544200348022960848916) (lf 14093884496544902529118)) (node (lf 114908697059469) (lf 4094009373) (lf 139103053766813) (lf 3277117)) (node (lf 33537051025429) (lf 14430036103) (lf 125909249589412) (lf 3244399)) (node (lf 1384489) (lf 5302181903) (lf 1153054011731837136) (lf 117658348077086))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 483379) (lf 1761367) (lf 3449251)) (node (lf 12013723795) (lf 2621500) (lf 53332690001999) (lf 3342663)) (node (lf 8191075032088930599054) (lf 119311039013063) (lf 909419) (lf 3219847)) (node (lf 101716168319113) (lf 62127843434569) (lf 811091) (lf 13423108168))) (node (node (node (lf 40134925950983) (lf 123159664394326) (lf 40134925950983) (lf 40134925950983)) (lf 103916265447573) (lf 999917328870719638) (lf 3162395)) (node (lf 46732801122309) (lf 46734143692805) (lf 1008928926708973774) (lf 3375445)) (node (lf 1351843) (lf 1925325) (lf 139104396091565) (lf 116557896908816)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 974935) (lf 2064547))) (node (node (node (lf 900812293645844612) (lf 16913301604) (lf 900812293645844612) (lf 900812293645844612)) (lf 1531963) (lf 16846151899) (lf 3162411)) (node (lf 18790645768) (lf 125908377182341) (lf 9445746397716005126304) (lf 3408225)) (node (lf 125905424130181) (lf 15906513101) (lf 1974385) (lf 109961632350236)) (node (lf 8707709976289488437388) (lf 5839167571) (lf 139105067180253) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695639569) (lf 119311307530437) (lf 17248952545)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 139103322218701) (lf 3440961)) (node (lf 51131384569869) (lf 44535120453641) (lf 16040648871) (lf 3375473)) (node (lf 26940786663433) (lf 14027448519) (lf 1153054011597390000) (lf 131951999451166))) (node (node (node (lf 2617368583) (lf 15772221512) (lf 2617368583) (lf 2617368583)) (lf 12550824083) (lf 1540295950055694418) (lf 3383707)) (node (lf 1220629) (lf 565315) (lf 69825498701855) (lf 3457353)) (node (lf 8191210140077751713934) (lf 119310502109321) (lf 1958123) (lf 3408255)) (node (lf 828759099802173576) (lf 44535388905489) (lf 2056419) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 131955757547606) (lf 2751602697) (lf 2751602697)) (lf 846777897163571348) (lf 14564384969) (lf 3522847)) (node (lf 117110136283283) (lf 55531042021381) (lf 1585320401457348688) (lf 3539285)) (node (lf 1351717) (lf 1794243) (lf 8855504637150434525356) (lf 9664552976)) (node (lf 4094009381) (lf 114912724066449) (lf 1769656) (lf 11274838056))) (node (node (node (lf 112710479126669) (lf 2064491) (lf 112710479126669) (lf 112710479126669)) (lf 16845873339) (lf 53332555817045) (lf 3309867)) (node (lf 18790645768) (lf 1630279) (lf 1876195) (lf 3514795)) (node (lf 8412526040113757855906) (lf 13758931085) (lf 62129856716849) (lf 125354795368476)) (node (lf 7449468967) (lf 5839151123) (lf 141304224522429) (lf 117659824472116)))) (node (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 121510599237781) (lf 3195139)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 139103053717661) (lf 3547567)) (node (lf 8117414157133615939732) (lf 57729259970569) (lf 15973531814) (lf 3482023)) (node (lf 10920940888539839889416) (lf 16040714439) (lf 958515) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 11363716799950764785700) (lf 119311441748167) (lf 3522835)) (node (lf 46732801122323) (lf 1614019) (lf 69825364418591) (lf 3195211)) (node (lf 123705863938193) (lf 972891882211819656) (lf 62129722662989) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 1859763) (lf 15302156388))) (node (node (node (lf 79791760605864921497911300) (lf 15033262176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 20804157478) (lf 15101272265) (lf 3227943)) (node (lf 117110136283269) (lf 125907840344261) (lf 193520556802128) (lf 3473751)) (node (lf 55528088969221) (lf 6241787981) (lf 69826572574799) (lf 9664708624)) (node (lf 12685025453) (lf 132506252353737) (lf 8523833403) (lf 117659019165736))) (node (node (node (lf 1171471) (lf 16913399920) (lf 1171471) (lf 1171471)) (lf 12550824091) (lf 53332555702301) (lf 3506485)) (node (lf 10404369013426501156891) (lf 12027664488512300269574) (lf 107598678076773038304280612) (lf 3391845)) (node (lf 3154452519) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 16912711708)) (node (lf 12819226791) (lf 14698602707) (lf 1153060609606779068) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c442c72b0de1 0x222607884d9110f 0x222e06c816b04b9 0x1822446c3ef086d) (w 0x1bfa447c5a50b56 0x141438c88918e62 0x169421a48938b06 0x18dc36c84358876)) (q (w 0x225607a843b8c86 0x12cc21a48978966 0x172406582409133 0x1cd436c489b8456) (w 0x1a0a44fc6b1113b 0x228e32188a18e6a 0x8ac452c0f104c6 0x48a454c0cb114f))) (q (q (w 0x222455c37706e6 0x16fc28d48ad840e 0x22c644e8642915f 0x22ce30485ad04c5) (w 0x18bc31987390d16 0xd6245ac6dd0dc2 0x10da261c4c90986 0x5a264c5a70b66)) (q (w 0x1094213802f01aa 0x22e61158262916f 0x10da45dc7350e65 0x22f61f784bf116a) (w 0xb9421448bf8b9a 0x30c12048c181be 0x230e2d9859d051a 0x200440185470ff5)))) (q (q (q (w 0x231e13585d6918b 0x23263f9845d0fe9 0x232e36c87350d9d 0x1bb2466c7310d29) (w 0x234639988cf8e6a 0x232c20948d389ba 0x18dc39285b491ab 0x235e450867a8e4b)) (q (w 0x1b4246cc5af0a01 0x237637788db8e62 0x147246fc8cf0db1 0x1bdc37a48e1860a) (w 0x1374471c69b0deb 0xaac466867c91cb 0x239e182844a8557 0x10cc474c5ab0c09))) (q (q (w 0x23b616e842491d7 0x1a4a477c7350d25 0x23ce13088f19142 0x59c0e748f58562) (w 0x23e616e842c91ef 0x142a47dc37d0c01 0x14f430048fd8be6 0x8ac11e48ff88ea)) (q (w 0x240639a8716847b 0x240e23c847f068d 0x1372482c5470c05 0x1bac36249078dda) (w 0x24260df83470cee 0x35c485c23504ad 0x243e06b8016921b 0xe3e1c7839311d5))))) (q (q (q (q (w 0x103e207859d0829 0x19e60df862b0cf1 0x223c21948eb8d8e 0x244e14e85fe9223) (w 0xd6248ac49f084d 0xac248bc48d093a 0xcfa48cc4dd11c6 0x19f248dc33d06d6)) (q (w 0x1534301491d8e62 0x1bdc33f491f8942 0x90c491c6d51243 0x172411589258826) (w 0x1c0438f86d2924f 0x24ae28084131253 0x112a496c8dd09bd 0xa7412b492f860e))) (q (q (w 0x23be47787329263 0x1b5220ac92d0829 0x9ac2ea46d58dee 0x53c0a881b49267) (w 0x24de29e8602926b 0x11ca49cc5dd0c11 0x123c1ac493b8bc2 0x24fe2d98412927b)) (q (w 0x1cca33bc677037d 0x6240db49019202 0x250e24c89129283 0x2516233837306b1) (w 0x426201810908e5 0x1a124a3c88f086d 0xc0c41749498c5a 0x71c11c494b8616)))) (q (q (q (w 0x253e2e68266929b 0x18dc41e89518d06 0xaba4a9c2410cf6 0x1734132895591e2) (w 0xd64245883a92af 0x20dc213842906e6 0x8ac146895292b3 0x1fcc28788330b8e)) (q (w 0xbc06f802d0ede 0x2dc053801701b6 0x5f40a8844912b2 0x245c45b495387f2) (w 0x243e06f890e922f 0x119c1ac849b1075 0xaac11e4959906e 0x73a4adc15d042a))) (q (q (w 0x61c0d481a703de 0x20e4146895b0fb6 0x20ec30885e30bda 0xba41ba83771066) (w 0x1fcc2e1846f06b2 0xbc00b80d70156 0x25642138425016e 0x174c4a989170ede)) (q (w 0xc4441683f90bae 0x11c0a882c1106e 0x1a5415749538a2a 0x9044acc67d0c5a) (w 0x25762e3822b12b7 0x10b41fd837906b1 0x7a40ba802d0852 0xb8c285850f034e)))))) (q (q (q (q (q (w 0x30c146895d10a2 0x175c42a81510fee 0xd04011825a86f3 0x10b424d836d0546) (w 0xff41ac801705ba 0x170a4aec5c107f6 0xd6411a895f88d6 0x109c17282dd002e)) (q (w 0x2576487895d0852 0x9ac0c681c1038e 0x21540a8810d06f2 0x36c21643798bae) (w 0xd6400b849d05ba 0x258648b83fb07fa 0x23e24b1c3790ee6 0x23e61fd8359093a))) (q (q (w 0x25962ad85930c31 0x25162148945084d 0x7240e3846f0bcd 0xbbc175896492cf) (w 0x39400b80df0852 0x99a4b4c3f90582 0x25ae34986370d06 0x19924b6c5cd0562)) (q (w 0x1cac34b496f8e62 0xdd42ac49718cce 0xe7423884ce92e7 0x109a096c135025a) (w 0x143a4bac5c30bd6 0x17942e1497785c6 0x245c06e88f892f3 0x6340e081c712ba)))) (q (q (q (w 0x11742eb815104d6 0xc441fc891691f3 0x257602381510582 0x18cc39c86e11221) (w 0x984343868b0c5e 0x1b72488c5cf0962 0x182421987390e56 0x12c448885ad0b66)) (q (w 0x1cac35a46dd8b9a 0xc9c4bdc6f11223 0x1cac343497d89ba 0x9844bfc7390d0f) (w 0x1ca431049818c12 0x143c0f485589307 0x7a40dc49858a16 0x9724c3c55903c6))) (q (q (w 0x143428785f50842 0xa6c0e7498982da 0x17042fb842a9317 0x1b724c6c25904ba) (w 0x26460be898f85ee 0x262a4c9c72b0ccd 0x260c360498b852a 0x1a0a4c1c3470006)) (q (w 0x12cc13484dd119e 0x233e47b825884d3 0x23de31b868304c9 0x10ca4cac7290d81) (w 0x1aca219c5cb0962 0x255a4cbc6d10e62 0x173447a4999851a 0x11ca4cec17d1337))))) (q (q (q (q (w 0x73a4cfc107091e 0x173413049a18466 0x26962a8850a9347 0x170a4d3c5510a19) (w 0x26ae11b89a98bc6 0xbb40b48017039e 0x26b62a8850b0a1a 0x9824d7c5b104c1)) (q (w 0x4e409a49b18456 0x26d62e689b09367 0x26de14b829f039d 0xdfa49ec4a11279) (w 0x73c00b8555005e 0x41c08280a906b2 0x24f44db81250242 0x5c2f081089373))) (q (q (w 0x26e403b807106b2 0x26ee09c89b9927a 0x73c00b802d03dd 0x49409085e30152) (w 0xdbc1b880950c02 0x22c4db89b907ce 0x24f40a882010112 0x2a60ae8500812b)) (q (w 0x13741b8c8d10c11 0x9ec15249b9896e 0x18a24dec135025e 0xa1412e46298c56) (w 0x78c2c689728c57 0x5b428681b90a1e 0x16cc130458d84d6 0x10342d784fc92e7)))) (q (q (q (w 0x26fe31686d10dfe 0x11c4e0c1510319 0x2716163850a9387 0x1a2c4e3c6f70dc1) (w 0x272e123826c9393 0x242a4e6c0ad01d5 0x222c00b890b81a6 0x14940ae819c939f)) (q (w 0x274e2f085c293a3 0x73a236c4cf08da 0x17842f183590aaa 0x24f44db86030bfe) (w 0x275e0c3826c93ab 0x137a4ecc8e3055d 0x114c2e949db877a 0x277e09c809c93bb))) (q (q (w 0x21224f0c2150561 0x278e22e832f0b2a 0x27960fc81a90319 0x18cc33582150341) (w 0x14a41de83270d72 0x215c4f4c05d13cf 0x9924f5c5950fbe 0x8ac21a89c99392)) (q (w 0x27be31a86ba93db 0x27c62e584b113d9 0x22024f9c6f70d71 0x277c3c049f5931e) (w 0x18d432649f78ebe 0x10324fcc0f70c9b 0x3143b449fb859a 0x188c310800293fb))))))) (q (q (q (q (q (q (w 0x188e4b786d08c43 0xb34293840f033e 0x1f8c4f4886c92df 0x2806293832493ff) (w 0x1034501c5a512e5 0x18dc31686830da2 0x1f6c4f08838940b 0x1b744f087de940f)) (q (w 0x282e2d682649413 0x3d2506c36b05e1 0xc45064a0f8c8a 0x28461ff8978941b) (w 0x1fea500c05d1401 0x3c2509c7f3059a 0x1a0c50ac6370c86 0x254631b8950942f))) (q (q (w 0x2866163850f1425 0x1dba50dc17d129d 0x286a50ec76700ba 0x288631b8a1f8d06) (w 0x199e26f88850ccd 0x1a32336c6350cd9 0x8d400b48858c6a 0x289612b888b1447)) (q (w 0xc9a513c187039d 0x174514c3bd0a52 0x32c11582429457 0x1a0631a8680945b) (w 0x28be16b82cf1065 0x143c012837505e1 0x28c60b6858d0a1a 0x66a519c97b09bd)))) (q (q (q (w 0x84c1df819b8cce 0x199e02e89e70eb6 0x85402b83c30335 0x66e33388390e9a) (w 0x200251ac05d01e9 0x6fa4f3c05d13ce 0x149c43646738ce6 0x1745148325146f)) (q (w 0x1b0636083469473 0xa4e14c8293039d 0x288a14cc26b144a 0x288e12e825702d6) (w 0x14ec2dd8277119d 0xef402e87e884ef 0x1c7638f871c919f 0x137c2c18a258de6))) (q (q (w 0x137c4bd83209477 0x28f61de82cd0a46 0x148c1904a3f8fc6 0x18444404a41859a) (w 0x28f441e4a439106 0x1652522c8711486 0x1fb2523c15113ca 0x1ad449983210a4e)) (q (w 0x1bc4065862f100a 0xb342e284df082a 0x22041d58a469493 0x21c42ea8a3d1492) (w 0x11c17b8a45107a 0x29262dd825a948b 0x2014525c29d1226 0x67c05b80cb02ae))))) (q (q (q (q (w 0x18cc324866b01ee 0xc9435b86b90c62 0x61c3f6805d0a4e 0x21c43c082cd13aa) (w 0xbdc160888310fa 0x11f423a817d02a2 0x9842d284128d73 0x18dc31686830da2)) (q (w 0x11ca526c6b10d66 0x1ae441e4a4f820e 0x1faa35cc30b060a 0x32c02e880304d6) (w 0x288a528c0f101ea 0x32c4028a5384d6 0x16cc5264a55816e 0x61c4db8a550826))) (q (q (w 0x220c43e87810fda 0x1acc31686d113d2 0xb0416683bd1482 0x11c0be815105ee) (w 0x21c441e8a430b8a 0x145c522847d0d72 0x10044d546b9860a 0x5bc0b48017039e)) (q (w 0x1e0423e84149357 0x9fc40281230b92 0xbc01585c30466 0x73c1ac82f107fe) (w 0x154c2a882c714aa 0x143c2fa85f30bd2 0x1fb40c389ab0a1a 0x21f441e83bd13d2)))) (q (q (q (w 0x54417b82c11486 0xc1428a804702fa 0x101c35c88830616 0x22041de8414948b) (w 0x32c2a382c708fa 0x143428787810b92 0x24cc0d389d5100a 0x21f42ea8151030e)) (q (w 0x151c4f4888094ab 0x295e0be82f70a1a 0x296633e87310c89 0x28342854a5b81ee) (w 0x27a44408a470a8e 0x175452a87ed14ae 0x1ae44418a45107a 0x11c0be82f70582))) (q (q (w 0xc1420385150a2e 0x7940ba46b98616 0xbc41b98603049a 0x272a506c50b0062) (w 0x26c33349cb834e 0x180c2c8847506da 0x141444886b28ccf 0xb342938a39148b)) (q (w 0x14f42a6886d0b8a 0x5e401180290cce 0x2832333c9e902ae 0x148c4494a558aa2) (w 0x1d143f482190786 0x1714166809b0cce 0x27fc10081f90046 0xdf41b781cf02f2)))))) (q (q (q (q (q (w 0x14f42aa854d0be2 0x14ec0ab817d02a2 0x3144b746678bc6 0x28f43f4877d00ba) (w 0x24f41b6858f13fe 0x224e17b82c108ea 0x295e12681e502ed 0x295433388930c06)) (q (w 0x170c2f0853b06b2 0x54417b82c11396 0x69c0ab840702fa 0x25c450346678baa) (w 0x20e42928215033a 0x29542a688331127 0x272c2e185e106b2 0x20dc0ab817d02a2))) (q (q (w 0x29562ea81a70fb6 0x128c1b6858f1125 0x17f430185e1127a 0x29545068a571066) (w 0x69c33388370fb6 0xb042e985d5087e 0x145c0be815109a6 0xc2c18284070a2a)) (q (w 0x8544e844a382ae 0x1aec336819e8ccf 0x90a449ca390a4e 0x19f633e86d1127e) (w 0x32c07b86450c5a 0x274602e89e70b92 0x25b233ec5c90cf9 0x279e3ed8839042a)))) (q (q (q (w 0xdac1bb806f0135 0x27cc1904a0d8062 0x67c1d5866b059a 0x8c01485270136) (w 0x2834285817913fe 0x27a44b682130eb6 0xbdc0ab89e700ba 0x11f409c87668cd7)) (q (w 0x8c0148a3d012e 0x2834285817913fe 0x26e410c87850e8a 0x1fa41de85cd12da) (w 0x8040fc89e70cd6 0x17841ac818d0382 0xb042e1853b0bb6 0xc2c28a804702a2))) (q (q (w 0x18440d389cb0d72 0xbdc0be83050946 0x28fe51f87da8cd7 0x104452ac0c50edd) (w 0x1cc441b86d1127a 0x1714292819d0cca 0x28fc4f482151066 0x297623a82f70582)) (q (w 0x25bc52fc0c50ef9 0x21d4436805d127a 0x11d452e88390fd2 0xc42858a570c02) (w 0xfb42dc8401002e 0x11c0a882c10cd6 0x18440d3830b0a2a 0x5f418281570946))))) (q (q (q (q (w 0x25be44886648cd7 0xb34293819f0a0a 0x1fa4436805d0b8a 0x29145204a579072) (w 0xef42e282cd0a46 0x18d43914a4593fe 0x14941e1869d0b06 0x20cc3a68a07042a)) (q (w 0x26c52b8a450fb6 0xdbc0c6820103f2 0xd6401180290aa2 0x170c20083ff002e) (w 0x19ac29a853d0bd2 0xbdc16081a71396 0x1454023817d02a2 0x18440ab830b060a))) (q (q (w 0x1734479466b8946 0x272e11488f3940e 0x29160be85e90b86 0x5e24e5c17d1395) (w 0x2dc0168413138a 0x18b43f986d104ae 0x1a542cf85b30456 0x63450388f30382)) (q (w 0x29144e585c30bda 0x23ce308817d02a2 0x283400b81030285 0xb412b49cb8062) (w 0x272c285817902ee 0xd643c28135026e 0x17a42f685e11372 0x1f9c26985c30bb6)))) (q (q (q (w 0x1d9c4d9878482ef 0x86423e84b70e8a 0x1bb415884df09ba 0x98434186370d26) (w 0x7e42e681770452 0x6340e0820103fe 0x1ba0bbc17d02a2 0x27a40bb49b38046)) (q (w 0xef4220817d05ee 0x175c221843f11e6 0xc2c35c84a30cd6 0xb040238515060a) (w 0x23ce0f2825682ef 0x1744ff82cd1125 0x6344a685c29127 0xc428581730bd2))) (q (q (w 0x27124a6c151000e 0x224c0ba89d103d2 0x11f40cd49b982ae 0x7e40698a0d0efa) (w 0x142c12b83590402 0x17a42f685e1031a 0x5c4dc82350b86 0x1fa443a8893129a)) (q (w 0xbdc16081771072 0x1454023817d02a2 0x18440ab830b060a 0x19ac2eb843f0946) (w 0x8d44d481ce82ef 0x252433e489382ce 0x200433ec0cb1362 0x173443682cd1126)))))))) (q (q (q (q (q (q (q (w 0x54441c88751356 0x25260c3815702fa 0x1bfc28085a3135d 0x1acc31b862d0d06) (w 0x17142918a410d62 0x1fec2e6867c8b47 0x235c13045a38b46 0x17241158a2d0b9a)) (q (w 0x5f42d18a130cfb 0x19f43f945a3877a 0x14d4178850a8dff 0x1bfa4a6c9ab069e) (w 0x170a2d1c17d0b46 0x168c11a88930a76 0xb0400b8949129a 0x1454023815105ee))) (q (q (w 0x61c0ab8305080e 0x168c33e88008dff 0x5dc37f816b02de 0x184433585d7087e) (w 0x5f417b81570946 0x90a0bbc6b9060a 0x22a2251c5c90196 0x174422445a38b9a)) (q (w 0x137423a84a70bfe 0x19ae2e085bb09be 0x105233ec5a30d71 0x151c4628a130b8a) (w 0x16441d5847d018a 0x27540d48a470ed2 0x1ffc40086110baa 0x11c0a882c10cfa)))) (q (q (q (w 0x61c18583050a2e 0x8a414282548cfb 0x1a0c34b8261055e 0x190c32386370c5e) (w 0xa743be46ff8b9a 0x252605b80c51446 0x73c2f182330b85 0x1640dc875b0442)) (q (w 0x1bfc4a480f70092 0x175c41c8875087e 0x19f4499826b0c22 0x11c0be81510582) (w 0x5dc35c83050a2a 0x17b42e1467d830e 0xa144ab494984aa 0x6e24d4c17d129b))) (q (q (w 0x267451182090042 0x11c0a882c11352 0x25241148235002e 0x267602381510582) (w 0x1ada04ac0951379 0x26ae32489a98e3e 0x6e204ac1390129 0x1dda048c0930122)) (q (w 0xc8c23e82c70a1e 0x1bc41de8a4109be 0x18c435b86470c5e 0x26d43f940938c92) (w 0x190c31b86830126 0x18c606589fc8127 0x24e318809301ed 0x170c13f82790261))))) (q (q (q (q (w 0x6e411081cf0bc6 0x25404880930092 0x15bc0be84d30112 0xbdc0a882c1008e) (w 0x9fc13c81368113 0x8e2048c5e30b86 0x8ac52640b38166 0x17141668a410196)) (q (w 0x1d343aa8747077a 0x88403c81ee8d6f 0x178428683590d6e 0x2cc2e185e90bda) (w 0x24415281cf026e 0x2674160817d0112 0x7ba03cc2f702a2 0x12404989b700ea))) (q (q (w 0x23d2044c2210372 0x6e4048c5cd0412 0x8a411b801700ce 0x2240e785e30b86) (w 0x26a044c2f70582 0xdf41b780670122 0x70c11b8557002e 0x8a42b7817d02a2)) (q (w 0x1554239835880cf 0x170c03381cf0166 0xb0404485f30bd2 0x22c28a817d02a2) (w 0x73a033c047030e 0x154c23985c304fe 0x14341ac85f30bd2 0x19c35b4089935a)))) (q (q (q (w 0x11c0be80790112 0x14540c3899d0582 0x1ffa033c2f702a2 0x14544ce80670b46) (w 0x1ffc115899a80cf 0x18bc35a8a4080f3 0x8ac34b87f30ff6 0x224048c99b0562)) (q (w 0x19c10c83c300f2 0x1104221843f133a 0x54417b82c10bae 0xc1428a804702fa) (w 0x2902033c1870616 0x1fec34683bd13de 0x173445482670fe6 0x143429a808880f3))) (q (q (w 0x22617b82c100f2 0x5f417b850f00f1 0x28f423e876880f3 0x27c3fd808b0272) (w 0x1e41b582ed0136 0x54400b82f700e6 0x1ce3f982c1008e 0x1d1c10c89a70121)) (q (w 0x1fcc1ac83bd00e6 0x5f417b85a30ffe 0x265c20940738582 0x10041ff807280f3) (w 0x11c0be81510112 0x61c18583050a2a 0x2262d187f280e7 0x984045c5ad0c11)))))) (q (q (q (q (q (w 0x18dc048c6830e66 0x173426e86ed0127 0x22435bc3bd03df 0x1cc253830502fa) (w 0x19c0d481ab04d6 0x19e35c867d02ee 0x275411589990edd 0x5f40a888370fe6)) (q (w 0x11f4496840e80e7 0x18c42d18a190ed2 0x8ac4a64089877a 0x14d429d87ff0bfa) (w 0x24cc039808913aa 0xb040c3867d00ce 0xc1428a817d02a2 0x19e0bb86b90616))) (q (q (w 0x96c10c82291335 0x4dc09c81190e8a 0x1c40924073826a 0x86406c87450272) (w 0x1cc072896d002e 0x1e142d187d5053a 0xb044f481ef096e 0x96a039c3bd05ee)) (q (w 0x24f403940898452 0x1b4420740738582 0x143c37782c70c5a 0x11f40628a3f09be) (w 0x19f61de89e90ece 0x1ca3ffc6970561 0x8040ff81ef094e 0x27a433e87e7031a)))) (q (q (q (w 0x11c0be815105ee 0xef418583050a2a 0x1ce03381770d72 0x19f602e80590e89) (w 0x279a47ac5530a19 0x1cc35c856f02fa 0x1be2039c067060a 0xa14346866b0c6a)) (q (w 0x8a42e6895704c2 0x15341ac85e10b86 0x6340fc85910c6b 0x291c1d5817d02a2) (w 0x10fc41b86110baa 0x20e430885d30886 0x145428b80470582 0x3da335c30b060a))) (q (q (w 0x1a3606589b11146 0x8a405b862b12ad 0x200437f894901ee 0x1fa42e6805d0d1a) (w 0x18ae0be85d50c22 0x3143be893d1495 0x2544321468d816e 0x174136868d01ee)) (q (w 0xeac31a468d8fd2 0x1a3452386358b22 0x5f416084430ba2 0x7e40e4830b0a2e) (w 0x18ac0238151031a 0x5dc03380730cd6 0x242315c5150d72 0x228c07a40918b9a))))) (q (q (q (q (w 0x173402e82670d1b 0x18ac2e986110fd2 0x1cc35c866b02fa 0x2544358462b80ce) (w 0x27fc3f482cd1472 0xd642e989a70c22 0x72431583ff087e 0x19c039866b031a)) (q (w 0x54417b82c102ee 0xc2c28a804702fa 0x236c32240678d72 0x5de07b841300e7) (w 0x186e30e861b0005 0xa1405b8a5104ad 0x18ae11588030452 0xb343f58a3110dd))) (q (q (w 0x18ac07b841300ba 0x167c2d9822b1006 0x18ae43c883b080e 0x3dc18d840b09bd) (w 0x28c43f5805d033e 0x143c0ab84a31006 0x101c16382cd10de 0x1faa18dc8791076)) (q (w 0x101c518866b946a 0x1faa37fc8791076 0x1bfc4378a0114a6 0x54417b82c1016e) (w 0x273a37fc83b008e 0x1fac3bf892d84d6 0x3dc207805d08fa 0x11c0a882c10dfe)))) (q (q (q (w 0x22a440146ff9076 0xb0418d86ff127b 0xa1431585cd02fa 0x1ac436786ed055e) (w 0x190c331867b0d26 0x14541608a1f0c6e 0x4ba18dc6b9060a 0x48404785d30886)) (q (w 0x1e643bf8139020e 0x129c25b847508fa 0x7bc26f83e906b2 0x16442ca83ab06de) (w 0xac41578209050a 0x134c16086930dda 0x5f418d8a2110f2 0x21fc18583050a2e))) (q (q (w 0x9ac49e408f8d72 0x18644f485d50fd6 0x20ec0be84d305ee 0x1734047856f060a) (w 0xaca033c0670d72 0x1a2c133408f8d2a 0xc6e21c86e10c66 0x5f417b83e98b9e)) (q (w 0x18ae033885907de 0x1924334c71f0cd1 0x3c445884388d73 0xbdc37fc3ef0b9e) (w 0x272421c493d8196 0x25462e7822b129b 0x3c21f4c3ef07d1 0x2666208896d80e6))))))) (q (q (q (q (q (q (w 0x26760a3814b0945 0x6324d6c69513c1 0x47a14cc1510532 0x41c1ac49af939a) (w 0x271639586469373 0x273607889cb8d2e 0x168c42d49cf8562 0x1b74402493d927a)) (q (w 0x27460be82f70fee 0x3d24f3c6dd0f01 0x40c07549ef8092 0x11b409c8133025a) (w 0x99402b82290ebe 0x18cc321868b01ea 0x10e436c86e10c6e 0x1e6c3f685cf0606))) (q (q (w 0x134c17b898f107a 0x1a2c2e7826688db 0x18ce44c86e10c66 0x11b452189e90fd9) (w 0x8040ff8633131e 0x279c14e892d031a 0x5f40a882f70582 0x24f44e88515008e)) (q (w 0x7fe1f780670c56 0x7fc236c0c50dfd 0x15dc26f41ff85ee 0x18b434a86ef0562) (w 0x16b420886070da2 0x5f42e682610b3e 0x19c0ff885710b6 0x31423e862b0c22)))) (q (q (q (w 0x5f450187330d06 0x18b60628a150d06 0x24b42e6896b1411 0x215c3168773053a) (w 0x24f44e881ff10b6 0x54417b82c10c22 0x19c315804702fa 0x18ae0a889e483ff)) (q (w 0x97a316c8cd0da1 0x10e212fc2670b4e 0x216c1f782678b9e 0xbdc34186d91436) (w 0x9ac3fb463380ce 0x1b7442b85a31412 0x1b441f4885a8da3 0xcbc023862b0b2a))) (q (q (w 0x134c20385d308c2 0x18cc31b86930a2e 0x5f403381ff0baa 0x1174188406785ee) (w 0xcbe160883f03ff 0xe5c18589eb1295 0x18d42ca43e985ee 0x21343ee89e91092)) (q (w 0x2774221843f105a 0xb041f4832f060a 0x145c023817d05ee 0x174c2ea80670a2a) (w 0x11744c8884c8c67 0x1fb44f4883c8c6b 0x1b460be82f71322 0xc441cb859513ea))))) (q (q (q (q (w 0x61c319842f0c6a 0x5f416081c903f2 0x174c0338517008e 0x18d602980f68c67) (w 0x11c0a886330319 0x278c1cb83108dc3 0x2336160856f0b2a 0x173c4f684b11101)) (q (w 0x10bc46682f71002 0x1644fb493d8ba6 0x190c33d80f51186 0x9a4341879b0c6e) (w 0x254411583bd04ca 0x1b74402883d0b9e 0xb0418883a1072e 0x2132134c42f05ee))) (q (q (w 0x24f4134845d0dba 0x1b8413581a90356 0x145c023817d05ee 0x9a62ea85d300ce) (w 0x1b86182845d107d 0x21344ab828d0ee1 0xc2c49ec22b13aa 0xb0442384610fea)) (q (w 0x18cc0be815109a6 0x19c2e982690dc2 0x1e3a4b5c5d504d6 0x12dc3a8877313be) (w 0x255c0f78219051a 0x8ac1de885b1336 0x1fdc41783a1072e 0x5f44b58453065e)))) (q (q (q (w 0x174c13486e1008e 0x6ac0d4826b00ce 0x233442b432f8baa 0x211c49e87f492d7) (w 0xcbc4b5830b13ba 0x544160826b0352 0x19c28b804702fa 0x9a431985d50ba6)) (q (w 0x11c0a88633031a 0x26ec1ad83e684d3 0x12dc372878d090a 0x137c30e84a70956) (w 0xef4376866f03de 0x18dc3b881bf0e9e 0xa1c10c820d12a6 0xc2c341828b051a))) (q (q (w 0x9844ab899b060a 0x17341158187107e 0xbdc160826d0dba 0x11c0be815109a6) (w 0x213442388450f62 0x9a42e886111092 0x20b2197c0670fea 0x1b744f4883f060a)) (q (w 0xbdc197826b0fba 0x1844424884d02fa 0x23aa197c06704d2 0x24b43b889030512) (w 0x137c108820d050a 0x1a4c37682b1055e 0x1876422880b0f62 0x2524449816b002d)))))) (q (q (q (q (q (w 0x18dc34182610452 0x7bc0c384b50c3a 0x10fc4f483bd0fba 0x1734370883f105a) (w 0x54417b82c10dba 0x211c28a804702fa 0x9a43088849109a 0x187619785d700ce)) (q (w 0x1e32319c11509b1 0x7bc0c38095096e 0xef43b887dd0e9e 0x110c14682150432) (w 0x266c416830b0882 0x8ac370883f12ae 0x175c30e87f50dba 0x211c4268849065e))) (q (q (w 0x5f426982f70582 0x9a43088067008e 0x4e44f7809c812b 0x18dc3b987510c86) (w 0x1a0c14682090432 0x8ac4d889571336 0x1e3c1d083970b9a 0xb0418887f710ae)) (q (w 0x12dc258804702fa 0x2dc23a8426865f 0x190c37680f109be 0x8e40e683588c3b) (w 0xdcc057848b039b 0x19be2148975084e 0x126c24581cd0b85 0x5c01784250bd6)))) (q (q (q (w 0xfe4224866f014e 0x544160830b08a6 0x1dca0e6c515008e 0x11744b1437986f2) (w 0x73442a832f0606 0x145402381510582 0xcbe25884a70c22 0x20ba337c3f90891)) (q (w 0x1b8642b87df13d2 0x1372449c6dd10a9 0x263c1bc48eb8aee 0xc14181889312c2) (w 0x5f40a882f70582 0x1df21bcc515008e 0x1fca481c76f0d6e 0xabc1468801077a))) (q (q (w 0x2440f786370d26 0x5f4308832f1206 0x20bc35b88568123 0x127c45b83f90d6f) (w 0x5f40a882c10122 0xde41978611008e 0x2540be82f70dba 0x1b7435b409184d2)) (q (w 0x244229845d05ee 0x9a4308817d065e 0x191c0784091812a 0xde6378832f8c5e) (w 0x30c1de86b789ba 0x24b62e789ec9207 0x20f44ae89030f01 0x216c182830b08a6))))) (q (q (q (q (w 0x21f40be82f7125a 0x26dc4d789bc9207 0x1fb43af81870272 0xc444f480590742) (w 0x127c45b845d107a 0x3d446180b70f02 0x18dc321867b01e2 0x9941f6879b0d06)) (q (w 0x216c2e789510966 0x8ac48184a7039a 0x5f40a882f70582 0x20145218095008e) (w 0x246134809110fa 0x61c135898b1445 0xc0c47c41cd82a2 0x1fb44f4883d116f))) (q (q (w 0xbdc521887d039a 0x11c487851502fa 0x22da47cc2c102a2 0x22de28a80470582) (w 0x109c1b9848b06b1 0xc4422983f90852 0x1b7437049038582 0xbdc45b89030616)) (q (w 0x11c487861102fa 0x24447c82c102a2 0x1b760c78269012a 0x63249ec45d0bad) (w 0x5440c786dd0392 0x12c40f746dd808e 0x240c1de830b0dc2 0x1f9c3f488b70fb6)))) (q (q (q (w 0x11c487817d05ee 0x224a0f7c2c102a2 0x9ac0e685d708a6 0x243c47c86dd03de) (w 0x9a430880950122 0x5f40a882f70582 0x9400b4091808e 0x6e42e082350856)) (q (w 0x288c0b381df04b2 0xff400b4095921e 0x243c12c85c302d6 0xa6425280951342) (w 0xc441a4835306aa 0x175c13b845308ba 0x14540c3826b1446 0xb040a88047121e))) (q (q (w 0x7364b98438812b 0x134c04880950fd5 0xd4c04885e683df 0x9a602382c10622) (w 0x21fa13bc2ef0a1d 0x164c37082998da2 0xff400b82770ab6 0x91412682690b86)) (q (w 0x145428b817d05ee 0x134c048809502a2 0xd240fc81c70382 0x22dc1608311072e) (w 0x2592122c0470392 0x9a611a801704ee 0xd2448784d304b2 0x17541608311072e))))))))) (q (q (q (q (q (q (q (q (w 0x1b460b9896486ab 0x170c1fe86dd802e 0xb0418883970692 0x9141aa824b0baa) (w 0x7040e481f9116e 0x145c28a809109a6 0x732122c151008e 0x7362e786830db2)) (q (w 0x71c04885e70489 0x22dc160831106a6 0xa8a122c0470392 0xc2c22983f9122e) (w 0x11c0a882c1048a 0x7240e381c10122 0x137c1d58968848b 0x18bc11a86f101d2))) (q (q (w 0x3d423586470b86 0x17423a837306b2 0x254c21384290892 0x277422983f9128a) (w 0x145428b84d30616 0x11c487809100ce 0x7040f782c102a2 0xa8e0e488b703f2)) (q (w 0x17441f488cd0531 0x244033851702fa 0xa6602382c10622 0x96c1aac031002d) (w 0x109c21685c107fa 0xd5421543e9921e 0x95c12e85c1046a 0x11c48783e90532)))) (q (q (q (w 0x24404a82c102a2 0x72445b81f909a6 0x1b721aac2a3048a 0x175412b825d046a) (w 0x9a6123826887d3 0x66c04e811b0135 0xff421485090b26 0x26cc368801702f2)) (q (w 0x174c134825b02ae 0x11d425283e90532 0x145c0be82f706aa 0x2540a8890f0a2a) (w 0x7040f784d30122 0xd2412281f90402 0xa8c188839706a6 0x11c0e488b70582))) (q (q (w 0x66e4e580f48237 0x46c0c641c98566 0x11c0a884d3012a 0x244033884b0122) (w 0x46e34982b0812b 0x67a0f7c0c701ed 0x212a122c15d0a4e 0x1dfa033c0670122)) (q (w 0x255c43c828d122e 0x5f40a882c10456 0xc2c1fc8453008e 0x2162134c0670122) (w 0x40c08f429993e2 0x24413482988547 0x2582134c2f702fa 0x544160831108ba))))) (q (q (q (q (w 0x1cb43274355808e 0xc14229895c87d3 0xfe430e435586aa 0x192c49082408c5f) (w 0x1a0c13280f10b32 0x18bc14680c30c6e 0x20ec1aa83bd0efe 0x5f4182830b08a6)) (q (w 0x24443c822b00ce 0x1c428682f28c5f 0x10ac04e8099034a 0x174423a8139130e) (w 0x187426f87eb0eba 0x20ec1de89e900b2 0xd241d083970606 0x2dc024877f06aa))) (q (q (w 0x1bb407880f51186 0x1e6431b86430cf6 0x24b425983ed039a 0x15bc317885912a2) (w 0xbdc16088791486 0x19c048851502fa 0x237c26e41a584d2 0x26ac07a4269886a)) (q (w 0x1e2c02e878486ab 0x1f7c25887ec8a2b 0x5f414c88828c3b 0x24417b830b1006) (w 0x27740ff4299812a 0x1be20ffc2c10ba6 0x18be26c80b713f2 0x25404881a51005)))) (q (q (q (w 0x11c033829903fe 0x24647184de80cf 0x260204ac47d0efd 0x1cd433141a58b9a) (w 0x18442ca42998d06 0x191e1fe89148c6f 0x170a327c5cf1299 0x2542140c28104fe)) (q (w 0x18b4158468387de 0xac4478825e8c5b 0x1b6622f85d28da3 0x213236ec4550ba5) (w 0x115422d885b0d06 0x682341c2f70ba6 0x220433182150a52 0xe5c0e685950e6a))) (q (q (w 0x17422a885b0622 0x6343f685d303f2 0x54434188051266 0x1b6441e82c105ee) (w 0x19c0be804710ce 0xe844dc418d8a2e 0xb0426181350262 0x219c30988828263)) (q (w 0x14320c6c18d00ce 0xaca0e6c50f06ea 0x11842eb43a1939a 0x145e39a86fc8987) (w 0x253a341c4530bad 0xc0c230468d8d1a 0x1740d046e18616 0x272449c5290fcf)))))) (q (q (q (q (q (w 0x3f448448b7810a 0x145c39940fb81f6 0x1cce30b85d48a2f 0xca2466c4f70a39) (w 0x131422348e3932e 0x243e200844a91f3 0x171416688d90825 0x22344658410922f)) (q (w 0x17402b874c9243 0x25162e28412925b 0x15b24a4c45f0bad 0x227c192494d873e) (w 0x254e22a85d692a3 0x13f2395c72b0e35 0x284c20949299252 0x14124aec31307de))) (q (q (w 0x1c7c3804961863a 0x160c39586b48e03 0x16e02d83c10652 0x2dc2ff85bb04ad) (w 0x1ad6206841308ea 0x1cae0be82f70a39 0x14024b1c1050505 0x157428c4965858e)) (q (w 0x25ae2a385fc92d3 0x9524b9c03f0a39 0xf0419449818b7e 0x263e2df82588783) (w 0x272314c6290005 0xc2419f49918106 0x23ce4798258932f 0x1d6a03cc0790649)))) (q (q (q (w 0x1a724d0c2150426 0x21c1d4469d8d3e 0x26ce27b8518935f 0xc9a490c3ef1241) (w 0x1a7c32b49b9913e 0x176622f85d88caf 0xb6c1a389950d45 0x20ec166886e8d47)) (q (w 0xa40f38178932b 0x22b61d388ac83cf 0x8e20f3c14f03cd 0x14ec2f3423982a6) (w 0xc4616083108bcf 0xbd2202c2c30809 0xafc17842f5857e 0xbce15f82f285e3))) (q (q (w 0x155a2b6c5370ad9 0x14d42ac45578a6a 0x156e29a855a8ab3 0x5d20bcc14f02f1) (w 0x53c0bd4175829e 0x2ce13f80b282f7 0x151213fc5371299 0x14b42a145458a5a)) (q (w 0x60e0a481828a87 0xbfa16dc2b705b5 0xae417e42ff8572 0x5960a3816485fb) (w 0x158a16cc2b705b1 0x14c427a45638a5e 0x2536032894089eb 0x18224ddc5c91459))))) (q (q (q (q (w 0x115c2eb49cd8b9a 0x22d62e688b493a3 0x4c24c3c535130d 0x12f41c741318276) (w 0x16e10b805a871f 0xa10bc6270005 0x1894001461f8c3e 0x29631f80a48007)) (q (w 0x6fa312c671037d 0x1af41a341bf8cea 0x18fe35f83468c4f 0xd1a338c6c3068d) (w 0x1b1c1a346758d8a 0xda63648368868f 0x13d21cac6cb0729 0x1c9c2da44f58df6))) (q (q (w 0x194e39a86528b6b 0xda21cac7350729 0x1c7c31e43698e62 0x192e37b864a8c7b) (w 0x29232ac6f70ca9 0x1cb431340a58d3e 0x187e397861e8c4f 0x18fa312c72f0c49)) (q (w 0x1ca432f463f8e5e 0x1a7e39486aa8cbf 0x1a92355c7290e0d 0x1c4400146a58e22) (w 0x6fe38881be8007 0x18ea338c7110ce1 0x1bac356463b8dd6 0x85e37582168d5b)))) (q (q (q (w 0x194233ac6eb0ce9 0xd4400b46518d22 0xb0e161801686a3 0x5a15fc2bf002d) (w 0x207c00b46918f4e 0xad615a80168d7b 0x5a160c2c1002d 0xd2c00b42c5858a)) (q (w 0xd5e1ab80168697 0x5a35fc7d9002d 0x202400b46c39032 0x1b1e40680168d8b) (w 0x5a364c827002d 0x208c00b46cb9056 0x1bde40880168dd7 0x5a37dc815002d))) (q (q (w 0x1d2c00b47078fe2 0x5e3b680168e23 0xd6200ac01506b1 0x2c1ac471f8f56) (w 0x4600883588017 0x2ca1acc7c70e3d 0x51434840b382a6 0x1a463e286bc828b)) (q (w 0xb1215ac7a90569 0x53427a42c582aa 0x1af63cf86be89eb 0x1b1235fc7bf0d85) (w 0x1ecc36346c38f5e 0x1b1e3e786c88d8b 0x1baa364c7d30d95 0x1edc37b46cb8f96))))))) (q (q (q (q (q (q (w 0x1bde3dd86fa8dd7 0x1c4237dc7a30e0d 0x1d9400b47078e86 0xe3e2e5838e802f) (w 0x1dfa02dc52900b5 0x22141314711851a 0xa82393c73d0e3f 0x17ec2cb85e30446)) (q (w 0x17fa394c5470c06 0x962396c55703d6 0x2422397c16d046a 0x140429681d506ca) (w 0xb3441e473189fe 0x5ac12c473590e2 0x1cb639685fa8e87 0x22323a5c2c709f9))) (q (q (w 0x8a4131476d916a 0x1e9e01682548f3f 0x1eae1f983f11305 0xca23e2c0c5081d) (w 0x31420a47c7877a 0x1cc20747d988fa 0x314404c0f70fe3 0x28cc194480d88fa)) (q (w 0x14fc1dc8a3a9023 0x20660ab8500902b 0x90240fc1e90aad 0x208e48e88db127e) (w 0xd1a413c4ab1271 0x18021d8c3b10772 0x1dc12d85570b76 0x20ae09281e700ea)))) (q (q (q (w 0x3da49cc19704bd 0x12b426c493f8182 0x260e10a82b2895b 0x15f6296852f0af9) (w 0x6760a481470339 0x178426583ff133d 0x27563268722933f 0x8d420080e50169)) (q (w 0x96a081c0d30206 0x15123cfc0b70f3e 0x3c22a2c6750e16 0x12c314470b817a) (w 0x1c2c07a89df80a2 0x278e25a83468e17 0xec426f84dd08f6 0x13624f3c70b13cb))) (q (q (w 0x11dc255882711a2 0x14fc2af834691a3 0x1c744f4c5830b02 0x1c2c4f383b10de6) (w 0x19e4117826293d7 0x68c0d0815b02fe 0x27be118826293db 0x277e4f789df13d9)) (q (w 0x228437889e50cd2 0x27ac3218649138a 0x27b625584d893cb 0x11dc25649f188ee) (w 0x22ec4478410895b 0x136437786ed11b6 0x16cc2d2826293eb 0x190c46d88a10822))))) (q (q (q (q (w 0x98a4fbc0f10c8a 0x27144f549fd8b66 0x17fa4f5c8d10d2e 0x6fc34749ff8bc6) (w 0x11ec40a41bf8522 0x209c1d889e88523 0xc320468f93be 0x190632680f48007)) (q (w 0xac240ac47913d9 0x12dc30649e98d3a 0x280e4ef834693db 0x277e442866d13bd) (w 0x173422384a71165 0x127c06e84269413 0x285624d88ec941b 0x85a50cc0df084d))) (q (q (w 0x13ec2c14a1b8172 0xef419484fb8346 0xb341944a1f80ba 0x443644a2180ba) (w 0x27a511c87d0016 0x2642516c07100d2 0x14f42bd499180c6 0x28ce1dc84de9463)) (q (w 0x1ef251cc04b01e9 0x28f60a3814d09fe 0x111a51fc3050edd 0x29161fc8451060a) (w 0x3ea523c93901e9 0x4ac09489ed0726 0x1a2c34386550e72 0x190a07dc4b70b9a)))) (q (q (q (w 0x3b430483939176 0x253c13181970b5a 0x11fc21380b701f6 0x3ee25b85cd08ea) (w 0x2214459c8bb1165 0x1372526c6f90dda 0xec41a385810722 0x2dc2134a518afa)) (q (w 0x24be073892e94a7 0x10320fac1f50c0d 0x181a52bc2bb056e 0x28e252ec5330a5e) (w 0x1c242a14a618c9a 0x7560ea852d0c4e 0x7d60f98a0b03e9 0xf161e286270d99))) (q (q (w 0x11222a1ca0d0f01 0x2802366c3f908a2 0x13fa384c2b9056e 0x80c4c54a0b8a62) (w 0x67a531c1510a6e 0x342532c149028e 0x32407b40038006 0x1eaa533c05101a3)) (q (w 0x295c208840f05a6 0x3dc02e82d894af 0xb6631480030d4e 0x1212353c5b104c5) (w 0x188437480bd0172 0x17fa534c6c10ce2 0x752535c25b0b76 0x14bc30241d586ce)))))) (q (q (q (q (q (w 0xc1428c4a6d8a66 0x29c629e85fa94df 0x12d426e83870c09 0x282e2968a0a94e7) (w 0xafa1c4c38909b9 0x1440d14a758062 0x11444734a7782be 0x1ae40d14a7987f2)) (q (w 0x53c53a4a7b81ee 0x29f60ab850494eb 0xd761ae8361137d 0x29fe296853109f9) (w 0x1292540c5df0c0d 0xea2541c42906e6 0x21c1e885650616 0x5416043a9899a))) (q (q (w 0x2a1638a856287a3 0x2a1e17f869f0d81 0x3d2544c00b0d7d 0x83c33b4a8b910e) (w 0x443754a8d8416 0x2a3e42a80150016 0x25ee26e897b0651 0x22ec548c5630c15)) (q (w 0x27143ff4a938d26 0xac44b881a0952b 0x2a5e34e82ae92e3 0x3d254cc17f12e1) (w 0x66c1574a9b938a 0x2a7e442825e953b 0x12141448a93055d 0x242438686e50bbe)))) (q (q (q (w 0xac2549c63f0c4e 0x2a8e02e8aa18336 0x242438685df1521 0x1a5c157470d8c7e) (w 0x19343854a91938a 0x1c341a38a930e7a 0x280a386c20f0416 0x3da501c8a11326)) (q (w 0x168430549cb9396 0x182e45d85a18c1a 0x183615888ef0b41 0x27bc14482171519) (w 0x1b5c34e8885055e 0x1714028804b14ae 0x83c07d4a93818a 0x228445940fb8416))) (q (q (w 0x2a9615886931167 0x158a553c2d10649 0x204307863b0e26 0x98c01b817f0b5a) (w 0x228445d812b129e 0x173407a86430ca6 0x146410181ce806f 0x153c2db85e30a3a)) (q (w 0xcfa040c6030bfe 0xdcc179460f860a 0x35c31dc4270852 0x178c2fe4aa9800e) (w 0x20ec30889dc9557 0xc2c00a86c2955b 0x2042a685e1061e 0x20dc3d786030bfe))))) (q (q (q (q (w 0xac40cb894e8f5f 0xf120cbc69d110a 0x13744f6847b070e 0x65c37c873d09b2) (w 0x20f42e684b711a2 0x15c2b7818f0a2a 0xf1602e8807106a 0x1c2c4a7c8a313dd)) (q (w 0x2abe36083470c42 0x267c00580110d85 0x295a558c8370206 0x1440628a930c5a) (w 0x2ac2316c5c50096 0x11ec3168a1d0752 0x12d42558aaf06b6 0x24b40258051031e))) (q (q (w 0x17440388350f5a 0x15345584a578b9a 0x2abc14e83810c06 0x11d423e847b143a) (w 0x1eb40258051031e 0x287602e8807106a 0x1a7444289390561 0x234450e84d90df2)) (q (w 0x184441e85cd14ae 0x2ab441683c51076 0x147a1e2c05d1066 0x184443749398ace) (w 0x295e4e582b0943b 0x17f2549c6b9033d 0x2ace0e7898b0a9e 0x1124223804501d1)))) (q (q (q (w 0x2ad61fc84531552 0xac42ae82090c6d 0x271445d86970b42 0x25ec1d580f50c86) (w 0xb1c1924ab7896e 0x37c4d484291573 0xbdc07a82c10c92 0x2aa4224844701ce)) (q (w 0x29d255dc3f908a6 0x2c1794abd8022 0x109c2148373157f 0x1f4c2938aba9583) (w 0xadc3984ac3907a 0x6640c88a730a02 0x16b42d8822f02fe 0x209c158814b0b3e))) (q (q (w 0x2b0c2e6826304be 0x22843228891156a 0x1bc434b86431176 0xac2398c0f5138a) (w 0x20cc55d825f0332 0x228455a87310f7e 0x3d44e286970c86 0x12d425586748e63)) (q (w 0x2a661058a9894e7 0x228e07a88a304bd 0x2b0e25a84ab0d81 0x3d2562c73d0c0d) (w 0xb624a7c621129e 0xabc4f780f70c66 0x1a74442864d0dea 0x25f216cc73d0e76)))))))) (q (q (q (q (q (q (q (w 0x1684360838d075a 0x253c56182d9104e 0x173429382d10596 0x22ec5408a8c85b3) (w 0x280435d86b113be 0x1c4c34f856305fe 0x149c5398ac3068e 0x18ce25584b50b9a)) (q (w 0xecc389c3550651 0xb642938a990c66 0x6fa4efc8a30302 0x9bc37a8909102a) (w 0x159c2d081cf0e76 0x165c2ca854f0aba 0xabc15881d10412 0x13643868aa284df))) (q (q (w 0x1a6c45d86f5104e 0xeb41d9826f0d26 0xb644ef897b0756 0x2a644efc8a30302) (w 0x21342e6884b0c22 0x211c422880b0a4e 0x20b43d988430f62 0x1cc62b7823b0e62)) (q (w 0x1cc2546cabb1569 0xb4c5574731878a 0x11d44044aa385ae 0x6600c80c90f5e) (w 0x2ac400c835b155d 0x252c28f4019853a 0x643b747af8aca 0x12d43c58aa3101a)))) (q (q (q (w 0x201c41a87ad096e 0xe2409540198b9a 0x190c4e286530de2 0x247c558438981ea) (w 0x3144fa494b853a 0x84c3ff49f588fa 0xe2407a8037138a 0x1dbc4a5878b006f)) (q (w 0x15bc308801913ea 0x20ec2e688d10b8a 0x228c0be81810f5e 0x1abc17f4019907a) (w 0x29944b785008713 0x1c323d7c147029a 0x11ec319897b075a 0x171429382cd0f5e))) (q (q (w 0xecc0648aae8e1b 0x23444088809075a 0xeb4501496f8b9a 0xac44bd86930d2e) (w 0x25bc23d870d0c66 0xb343d785cd11a2 0x288a319c5c50a4e 0xc2c2f0870d802a)) (q (w 0x21f43e980811226 0x1c32501c29d123e 0x26a4500470d90fa 0x1aa420682ff0da6) (w 0x2f4064861f0f56 0x204440483ad0766 0x220c3c08a0308ea 0x20342b786331486))))) (q (q (q (q (w 0x1ebc451818102fe 0x1ebe2e28527059a 0x21f62b2830b0a3d 0x224415881910a01) (w 0x1c2435d86b30d3a 0x228c3d78a03857a 0x1ebe29382cd0b8a 0x21ec532c5cd0c0d)) (q (w 0x14bc53f86fd1176 0x149c16687af0a66 0x2a2200cc5c50032 0x1bb23d7c86b0022) (w 0x25f426e838d0c16 0x253c5578ac3075a 0x17344688a2f0592 0x40c18587ae929f))) (q (q (w 0x1e4c48f80810bc2 0x184455b829d1226 0x25bc3bb847510de 0x21ac3df894f101a) (w 0x20cc40b87bd10d2 0x1e4c0cc8aa08f27 0x64451818110e2 0x18ba00cc3c50e62)) (q (w 0x114c212842908ea 0x1734049462f87f2 0xfe422984268127 0x15bc52189dc8e63) (w 0x1cf42d047af909a 0x3d432685630f7f 0x1c3e17f869f0e1e 0x83c2ef8115037d)))) (q (q (q (w 0x3dc3048a6d09b2 0x22ec37982b1055e 0x1ac44d4869d0c9a 0xeb43878a010d76) (w 0xb1c387c52712f6 0x15bc11d862f155a 0x15742d0486b894e 0x1a4c28f88bb129f)) (q (w 0xecc2e9826f0882 0x25ec30883ab075a 0x202c29382d91096 0x20b43d98847108a) (w 0x1ebc2e6823b10d6 0x5240be817f0302 0x174a137c4a71146 0x9bc4218453143a))) (q (q (w 0x1412137c019078a 0x13640c8847703aa 0x224434b86f10562 0x20a407a8645138a) (w 0xb34293897b075a 0x228c2e284a7107a 0x135a0c8c8710ade 0x252a0eac47b0766)) (q (w 0x20ec3b784cd0c22 0xb6625389f50f16 0x29b23d7c5271405 0x1ebc3198a7f0a2e) (w 0x171416c82cd0a4e 0x15bc25380370b9a 0x2aba16cc18102fe 0x299c26e81d5075a)))))) (q (q (q (q (q (w 0x1a5c34d89c50dea 0x20cc3c981990562 0x60416c8869102e 0x173446888a30292) (w 0x247a0c8c4a70322 0x9ba0ccc611053a 0x661e280190322 0x28ac3e58abb0f2d)) (q (w 0xbdc07a86491352 0x6461fc8453088e 0x3d20eac529146d 0xc2c481426f8d72) (w 0x1b0c06f883b05b3 0x20dc2238449008a 0x114c1fc8aa900ba 0x1a5c05b832e878b))) (q (q (w 0x132c2668a071582 0x17441b818f0a2a 0x28c001432f87f2 0x4a407884d90222) (w 0x1a6c32989c50dea 0xcbc15886930d2e 0x20b422983c5094e 0x1eb402580510476)) (q (w 0x17441c8215100e 0x17344f58a06865f 0x201c41a87ad031e 0x20f441c8525042a) (w 0xcbe02e8833065e 0xcbc0c7819b140d 0x18cc0c088a28337 0x208454c8881078b)))) (q (q (q (w 0x2a34424851590e6 0x18ce0ea886d0f96 0x75455a81270321 0x244438e8a1e8323) (w 0xac434b86991326 0x1e4e10a88430d73 0x276a35cc2150d71 0x1bd407b83290816)) (q (w 0x1a5c34d89c51222 0x8543c982b1077a 0xcbc0c881d50c66 0x1c3a0c8c0190336) (w 0x2afc17586cb0066 0xdc3cb84cb099a 0x18bc16388810b9a 0x129c0ea823b1532))) (q (q (w 0x2aa443a87c910da 0x145442483f908a6 0x66c0ea832f10da 0x2462197c1910032) (w 0x129c19783bd042a 0x6600c819b0322 0x2aba0c8c39707cd 0x66e4f884d908f6)) (q (w 0xcbe0a9814f04a9 0x14721f3c88709b9 0x3d228ac44f0b7a 0xc3c22543e787ce) (w 0x37c00b462f81ce 0x39c3b0463381ba 0xf42387c0dd0c66 0x1e621e8c301060e))))) (q (q (q (q (w 0xfe450447618c22 0x209c4f383050f1a 0x228445d89c50dea 0xac434986970d36) (w 0x1e5c10a879b0b9a 0x1e543c484570ec2 0x15bc52147618f06 0xdc024860e8f07)) (q (w 0x1d72307c4b70ade 0x18443c1860f07c6 0x183e00c876108ae 0x21d400a80110d95) (w 0x134c2a186188f13 0x28222a1c3f908ae 0x1a4c45088bb147e 0x28343be82150562))) (q (q (w 0x134c1fc85430c32 0x29422a1c4570626 0x1c7437a870b095a 0x1a5c34c869b138a) (w 0x149410a82b10522 0x220441487d110e2 0xe1c4f64291909a 0x1be439e819b09ba)) (q (w 0xdc028804b032e 0x208443987c91092 0x2a920cdc5cd096e 0x173425b819b042a) (w 0x234429289e48337 0x66c14844ad8b9a 0x1d8430785430337 0x228413142918032)))) (q (q (q (w 0x65c37c45438d26 0xde25b803709b2 0x65c094810f01d9 0x1734459410f8cae) (w 0x158e1c38562832f 0x3ec33c84db0e2a 0x1bb443b87cd104a 0xac4105828f0512)) (q (w 0x43c39e85cd13da 0x65c3218693055e 0x15bc3088783096e 0x1e4e06b82c08c1f) (w 0x136c38a856313d9 0x82c07d86790e7a 0xac4144828f021e 0x1a4c32186ed055e))) (q (q (w 0x220425b85cd032e 0x3ee41088730f92 0x157431483b10b01 0x4a428f80fd01f2) (w 0x20a452284a7060a 0x12dc0cb40f98afa 0x149453b80f881fb 0x5f40c080fd10e2)) (q (w 0x264c38e825f0292 0x1a5c34c86531142 0x3ec10a82b10d26 0x173452640f987f2) (w 0xfe430780f881f7 0x27d207cc76108ae 0x12dc42580fd8b8a 0x66c3088783143a))))))) (q (q (q (w 0x643b0829101f2 0x43e1fc88c081f3 0x66e1eb82e10681 0xa4618084cd088d) (w 0x112c23882dd07a1 0x39405a84290d9a 0x43c1fc823501ae 0x158e031833e85c3)) (q (w 0x183e48d82f50679 0x10a416e8359057d 0x112c26580e50e1e 0xa440878127088e) (w 0x35c319412787f2 0xb0424683588c67 0x1dec170470f802e 0x1c3a38ac0130206))) (w 0x18cc214873105ba 0xfe4148810f024e 0x93c4570e2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1703885830509216145507382959587332),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(12,68916704718804995852124201),(27,4685977451212979904543),(45,4169450589554852831249),(51,13356032097),(57,2793753),(60,2353017031244464389915278764572680),(64,633901773564589932844028493986),(68,846776246755033139),(69,1720444884563509299),(71,27917778992),(72,176478126571600),(73,227057674731558),(74,1134992874514653269),(82,15975249690491451768851),(84,881448370657337264748827680809),(89,12081062043),(104,153937332207621),(124,5213143833782834669622871789477904),(125,23690469470),(126,4685927911617213407261),(129,968373436358566035),(132,9224371956933029240979),(135,7969961830873889677445),(141,3375152),(147,64987622022584759984635932),(150,554661822473859659052858130574),(152,579423947990079194407487381654),(162,80273342496803),(178,10773132750418941878276),(186,810742502202318980),(187,4280027476153482772488),(188,1026915284316102788),(189,1026919682631049348),(193,1324083581899038726),(198,13356032126),(200,8855446076609772716231),(203,27717001310),(204,1139543210634682525),(205,7969916788276787740805),(206,1333122667527872547),(210,572024229193990182),(223,262461726587306266396180365340),(228,4026925064),(230,125909249663140),(234,1080989261941514281),(243,125355601207437),(247,153935184723973),(250,14094708658025489899567),(255,1153038616421261446),(267,14942159955973048942596),(284,102266662445202),(286,1387141674136010772),(290,89464237222577360865640456),(303,2539558),(307,188022327492678),(308,436900846740570182),(311,2433032),(315,1031448573777313925),(319,131957435981998),(320,124258908332187),(328,7969961829225025052831),(329,8633927506343123763357),(332,2548009),(337,66497856775239681491239059),(341,20737130544),(346,80273342496835),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,124804368744580),(364,626468389971909203285932933254),(365,11953940561512800755716),(368,4746618702339084186067173408759955),(376,954875284611965060),(377,1026932878649892996),(378,1026937276964839556),(382,1468216364308684806),(383,1468220762757849094),(392,963883583378350214),(397,531472590289027110),(407,103366442524835),(419,15053020595190753755202),(421,923326993851793540),(424,932334193106534532),(426,2695176),(427,986377388634980484),(428,119860593524899),(430,1032477055450153654989127032909),(436,126034501605920164077404172),(440,1589840495638397022),(444,2891796),(452,1837515932202229766),(455,14094852773211485626383),(457,3137817),(458,124825649582289029129879566),(464,4026925076),(468,1085485721589112977),(472,123314603042287727034376258),(480,99136086640974748669059080),(482,1416249784221394857625616499586342056962105352),(488,579421832775745762476176982148),(499,53332622835720),(500,3186971),(514,981902380739747986),(519,1531274456545656852),(522,35062427851552446051024916),(537,12618144956902162448454),(538,188022797295686),(541,154487692648518),(566,47834460635165),(593,1387155418031472676),(598,21103786607844569405602923341706240034),(609,1008923978503880888),(612,188022797295667),(634,224307083763778),(637,61150491679154695724429164440912732168),(650,999917328065151126),(651,3137893),(673,21542912050),(674,269902968788186869195566759980),(683,1080994217999302828),(684,1135039063399170220),(685,1135037413527748780),(689,7969930299079226695815),(694,131957436039342),(702,1657386792460812336),(710,636377351153428858003856367752),(720,210015244632158),(721,8523522101),(730,130568490055422470280331314),(748,140752589496504),(755,138555311210682),(773,227057674862686),(774,69826371108912),(775,68916741666347340694356100),(781,14351864145614343290884),(782,963862685744357416),(783,14499438098204019703812),(784,14647012050793696116740),(785,2793769),(786,14499618255385133416482),(787,14352044320389790793794),(788,15089733908562725355524),(789,101716705206406),(790,160630891506378281518627669087083458437129),(791,972895731106177159),(792,98966516178965),(794,153936526999557),(795,1139543212849496240),(797,68916741670855888258367620),(798,3481873),(799,14499618272979467206722),(800,3547144),(803,9335025395925070807187),(805,3514649),(806,3547417),(807,391858252256002086),(808,3350811),(809,3383583),(810,3514655),(811,3547423),(815,3252519),(819,10920981453922841731110),(820,3481897),(821,153948540698697),(822,3547433),(823,999917878962200726),(824,14794766178158820032578),(825,14610298719827390726178),(826,14942340130748496445506),(827,14905446625006743552034),(828,15089914065743839068194),(830,92368641007625),(832,3547445),(833,14430150840),(835,3449143),(838,8523137032),(839,2341928585055472421434467896337781309218079756713367773218),(840,80273342496875),(846,3547457),(847,3252551),(849,2150183033198643116711202311913476),(850,3285317),(851,20804714595),(853,3252585),(854,3318087),(858,56497382744171945607181671663460302916),(859,53332622835732),(860,4169432590551452557353),(862,756685010740740136),(863,1026900988382969956),(864,14610298737421724516418),(865,900800198816596040),(866,954843394345042004),(867,138548264091780),(868,80273342496894),(869,1080944183911415920),(870,999917329072070806),(872,393254),(874,3514709),(876,17181712585),(878,17181712599),(880,1008925627771379911),(885,963850593599782998),(890,3514721),(891,1008886589873487968),(893,810728206269186100),(895,47834460635156),(896,3481957),(899,657604719426961424),(900,1477236208014221353),(901,15090697706923750662178),(902,119860593524862),(904,138548934582325),(905,468418346611146760),(910,3481969),(911,29059104818),(914,124826092412252981700476978),(915,25703661618),(916,5192923329040936262423041348542620),(917,15167184935),(918,77380587633869427754893516),(919,8449437547607555735699),(920,120960709206164),(921,16175079608),(922,1026930674659663941),(929,6789217068525546537093),(933,107601666485343975495213154),(950,572022030171037781),(961,17248952446),(964,8855419053362740494448),(969,64382642513860942950875268),(975,11437828101946676789269),(979,6936804533563976491141),(981,2150145892881844370974053398265860),(991,237503035326558),(994,1531274456545656861),(995,99136086640987943144554504),(1004,4280081520999084359709),(1011,10920940906132697063462),(1016,1265562078530797588),(1023,3440688),(1028,414377899525832712),(1030,436895897662758920),(1032,31435650392705809278074888),(1034,1585336894333083677),(1036,107600485893721058859302980),(1039,1080994217999302821),(1041,126034796722293547827896340),(1043,1720444884563533915),(1045,344405636788797412577180640848649682845841),(1086,132505581248678),(1090,3547447),(1092,53332622934036),(1093,6936804533563372576901),(1094,1540295950055694421),(1095,210015244501075),(1096,3416421),(1097,10920981438529343397926),(1098,51682885550088),(1099,436896997308620808),(1100,1540284404713701407),(1101,169330495422517),(1102,3383639),(1103,2810185),(1104,3383607),(1105,311304),(1106,7919255572),(1107,7919280148),(1108,7919542325),(1109,7564052382712138514580),(1110,131401304367238),(1111,15973376166),(1112,2810137),(1114,23019380830),(1115,62870636662092569238446216),(1116,20804714549),(1117,3383679),(1118,572022029701259295),(1119,69824827531295),(1120,7969952822025367494789),(1121,169330361147421),(1122,1067452075250319412),(1123,14496997545),(1124,977380080823631924),(1125,2810197),(1126,15369552038),(1127,8855193813449733382153),(1128,572022030372397141),(1129,210562987049040),(1130,12654988898856275050516),(1131,2548021),(1132,107598678058756989319151652),(1133,3416405),(1134,2892117),(1135,2892119),(1136,124259243991206),(1137,12581147876616525348872),(1138,176478126587984),(1139,972895731106521238),(1140,14093884494345342271571),(1141,12987016795678822875185),(1142,8117540287063797637321),(1143,3137857),(1144,2629943),(1145,828761849185280148),(1146,1139536614974136484),(1147,227057070391334),(1148,8302007728900404797638),(1149,9335178522163913654413),(1150,9482765990501684060356),(1151,1139548157295566941),(1152,3137905),(1154,9445872508951536042172),(1155,226505905651792),(1156,2150158270771006118241827568320546),(1157,846777897163399315),(1158,959370087072440467),(1159,972895730300797075),(1160,3449161),(1161,9445872513898734067869),(1162,9335025395928627650708),(1163,881516070503235676836121051156),(1165,972890232944377992),(1166,3416373),(1168,35667591746645609616678932),(1169,2793781),(1170,287227781813447336650000859156),(1171,3136315825087020564500),(1172,103065206253218178899132484),(1173,2353017036080758018233946767392788),(1174,109960826789897),(1175,7969961829224622055559),(1176,9334881263146218266772),(1177,17181352105),(1178,101166412488840),(1179,1153060607593250925),(1180,132504440135846),(1181,9335052421375286984858),(1182,14295834808),(1183,153933574111237),(1184,828759099801927815),(1185,9445872513899069612189),(1186,12544240880419607183380),(1187,14094852773213566124119),(1188,15101141176),(1190,905324691983769735),(1191,210022760964190),(1192,12654934849062871531528),(1193,15101255864),(1194,2547772),(1195,69823015305254),(1196,2531388),(1197,522450545680990228),(1198,6896583820305423996690734640431124),(1199,1017935026519163058),(1200,7220825053633943386419414843031561),(1201,75564874335441879278280861),(1202,107601666485341776270606372),(1203,138555311251631),(1204,15168225391),(1205,9445872513900143747260),(1206,2793492),(1208,468400752277372936),(1209,124255955132551),(1210,636377653089677302541762052244),(1211,1031448573777617060),(1212,1017933926403367090),(1215,3137847),(1216,1022420481855627428),(1217,175929444237353),(1218,76171182126845240645615812),(1219,76171182140342292813521032),(1220,5213205735017699780030608983892137),(1221,9335106447525834768546),(1222,636377652609971868687901425812),(1223,1022418282630906004),(1224,62871559003799854343397511),(1225,3449129),(1226,1135032463845400645),(1227,972891882211311751),(1228,522468140014780436),(1229,69822344200230),(1230,169330495365155),(1231,1139531116677685405),(1232,131951059410985),(1233,170432825540646),(1234,1139536614974398660),(1235,1139536614974398628),(1236,3481929),(1237,2695449),(1238,27918213161),(1239,71939277558301698171330705),(1240,170432221585446),(1241,15973785798),(1242,170432825565222),(1243,9335106447525364908189),(1244,12654934852911363571720),(1245,169330495365156),(1246,8191138083033805144206),(1247,1032477055597741123325957677124),(1248,95668787273862),(1249,109413085282471),(1250,3449113),(1251,3514711),(1252,188574163419174),(1253,21542109192),(1254,210015244730462),(1255,393236),(1256,14430052536),(1257,1139534965237235890),(1258,3023129),(1259,101716906598567),(1260,2891836),(1261,1585329197751697481),(1262,17181630677),(1263,474341621745465043048506457696659287797635330247291970894474010794481752660525064),(1264,21475762217),(1265,1010197459362789713817104908354),(1268,3547184),(1270,14093884494345342296095),(1271,20804714515),(1272,1585336894333083733),(1273,3514697),(1274,4685995465611623964701),(1275,63777849122836),(1276,29058301960),(1277,102762974766782726070222921),(1278,20804714579),(1279,1153060607593251003),(1280,12101519016052702871593),(1282,126045754227898115567419430),(1285,13134604256868827963428),(1286,9335025395928627847325),(1287,3407880),(1288,1017933926738911410),(1289,8412616116498780954676),(1290,9335025395928628043977),(1291,2547732),(1292,8117540287063797440645),(1293,122406174359337265258348548),(1296,99135754586077220890550313),(1297,981897982155833470),(1298,3023201),(1299,8633913990596103823522),(1300,99136086609449551411879944),(1301,12101573072442572193833),(1302,62871559003799854209179781),(1304,13577871053491706593360),(1305,1585329197751697485),(1306,18791079977),(1308,18790817799),(1309,34156139369260889183748144),(1310,13135108664975164244003),(1311,968383331761192988),(1312,99136086627470547662479430),(1313,17248010352),(1314,122060220833993),(1315,170443093188649),(1316,1130506872711053460),(1317,77380587498728999045275796),(1319,75566055071195379098968221),(1321,990910679573217301),(1322,900805693085909013),(1323,3221389320),(1324,2531609),(1325,20736802824),(1326,210015244697707),(1327,1080949679992774677),(1328,29058473991),(1329,1139542110049312935),(1330,210015244730478),(1331,153937332477957),(1332,17614157431096058850378160866198601732),(1333,77380587498732848476881044),(1334,1720444884563615838),(1335,130857052070089),(1336,1153060609606778989),(1337,122408425186410819356295234),(1338,108312969494662),(1339,10920940921525859852293),(1340,118211795820694),(1341,3837138962656104972296),(1342,107600485893723258083909700),(1343,13134604256868827963460),(1344,1720444884563640379),(1345,5111721884059016084216892993274004),(1346,1837530228068040750),(1347,262470492332633250670230126598),(1349,2891784),(1351,981902380337037398),(1352,2302012),(1353,10367538566328553340936),(1354,2302000),(1355,3547196),(1356,57177759096840),(1357,3448840),(1358,491528),(1359,3547174),(1360,393224),(1361,160630891506373329758470541090527109201926),(1363,99135754586070623149162501),(1364,68916741670855888258637971),(1365,1153060608666992827),(1369,5192923331761462141452026243301538),(1372,12101951378659562012680),(1374,70730204155725630730969234),(1376,4746648413806832134428326526255252),(1377,119688342092277903713206338),(1378,1945624866200666222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561270,get4 s1561270 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561270 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85436586110d8d 0x1b240cb86930562 0x111c22584a701ca 0x11c41a784a48c67) (w 0x2d417087310d9a 0x4c11a80d701ca 0x43408784d30d8e 0x115c1fc892f024e)) (q (w 0x54c4e98358824f 0x25d21a7c2c50582 0x8d406b82e10a72 0x49c50a834f0026) (w 0x43c148892f0c66 0x1472087c45707f2 0xf8c19c82bf02a2 0x246a093c707058a))) (q (q (w 0x1d6400542e180d2 0x1c3e19f891b07c6 0x1d7c38ac1970c85 0x1c3c024806901ea) (w 0xa4422384a70996 0x146410189c08e1f 0x1d862de87598a3a 0x49e0c781270e1e)) (q (w 0x1a4436582150959 0x1afc3648145056a 0x132c22346bf8d8a 0x1c3e29c85bd0016) (w 0x111c25380fb09b9 0x1d5c4d084ac8f2f 0x1d6c3aa84ad8e92 0x1a40cd47578e82)))) (q (q (q (w 0x1ebe031891a8337 0x20de006875f1446 0x211c3a787af0021 0x18c1f1833e8f5f) (w 0x221e308875d10d7 0x221c30780630ead 0xffc26688370f5e 0xc1c073892f089a)) (q (w 0x18ca183c457000a 0x49c003860f8802 0x49e182830708ae 0x1d62307c60f0d7d) (w 0x66c19f83cb0e1e 0x1d7a0cdc18f00d2 0x1d6c3aa874f095a 0x66c30744ad8e82))) (q (q (w 0x49c256830508ae 0x6407c810f060e 0xcfc012833881f3 0x49e17a8338821f) (w 0x2a820cdc1970235 0x12b6109830780ae 0x12dc30640f981f2 0x18ce06b84288c1f)) (q (w 0x95a35fc8dd0821 0x22ec303470f8f4e 0x115c07c85d28e83 0x11ac2f340198032) (w 0x1d5620082c281f3 0x1d5e06e829304ad 0x1ed43db885513bd 0x21642b78853101e))))) (q (q (q (q (w 0x149c02e8a990b9a 0x184454c83c510a2 0x214c407823b10b2 0x2144417852700ba) (w 0xf162b7801910b6 0x149c1e286b910ad 0xf1600c8851105e 0x216235cc6190ba5)) (q (w 0x11742e947a78032 0x1c2c1048a948f5f 0xf242b483470c6e 0x153c54781cf0702) (w 0x244c30185e30bc2 0x11dc3b98199053a 0x1ebc41f847d08f6 0x1ed43db885508ea))) (q (q (w 0x1c2e3088853101e 0x1eba41bc2f7067d 0x15a455948878c22 0x17bc2478233151e) (w 0x1edc42a8a6b04b6 0x1baa42ac29d0a9a 0x5e442a80d31322 0x153c1f18139145a)) (q (w 0x228c0c08aa290ab 0x27d425a862d101a 0x165c31b88550ee6 0x824109875107c6) (w 0x214c40787b5031e 0x234442885c50c22 0x1e3c2e68887107e 0x1e9c385885b006e)))) (q (q (q (w 0xde00c856f078a 0x16bc4cd81950a05 0xd741b0840d0b66 0x188425a8ac31546) (w 0x299c51c84d909be 0x22444e286f513de 0x1a5c34d88a111b6 0xdc15886930d2a)) (q (w 0x171442d85cd11a2 0x1ed43858887107e 0x644288853101e 0x1a3a01bc7a7078a) (w 0x228445d89930e3a 0xac434986970d32 0x149410a885b0b9a 0x203c3da803710ae))) (q (q (w 0xde00c885110a6 0x13720cac39b0ad9 0xd861d683210716 0xf16339865f0305) (w 0xbca281c2f7088d 0x13417f462d86ea 0xbdc191465f8642 0x197e32f83288d1f)) (q (w 0xae415b8321100d 0x7660ec81648e17 0x14643d3c18d0a35 0x22ce171817890ab) (w 0xaa246ec3bf09b9 0x1f2153c2a7038e 0x784013837b023a 0x170a013c099013a)))))) (q (q (q (q (q (w 0x151c2fd411d880a 0xdee01e89728553 0x240e26c88df086d 0x137a48cc3c30b05) (w 0x22ca48fc581144a 0x263c28748b385ca 0x186c35082da9297 0x152c0b8850c92df)) (q (w 0x1464033851a92e7 0x25f62ae851a92f7 0x17524c8c5c513f5 0x13dc28649df8c22) (w 0x279e27b850a93cb 0x115c3ed49eb8a7a 0x1174459842c93eb 0x1f1616687c49167))) (q (q (w 0x25ea1b8c37109b1 0x280e2ae89fb89ee 0x157c17c838f0729 0x15ea1c7c8bb113a) (w 0x172c49043959202 0x19be229866e9243 0xc9a503c0590781 0x44c0944a098d62)) (q (w 0x287649484128227 0x240a50fc2cd081d 0x11942084a2387ea 0x52c130446588c6) (w 0x1643a44a258292 0xae41d583e50646 0x13dc2e14a2d856e 0x28de32580f0945f)))) (q (q (q (w 0x109a526c05d1019 0x3c2528c425005e 0x31423e87f18fe2 0x95c11a8a749513) (w 0x173c45c4a7584ba 0x29d653a842a951b 0x9ac07a805d0fad 0x2a660be81b4952b)) (q (w 0x103a551c6131049 0x22d2552c0c508fa 0x10e44148aad8962 0x204c2e782b90576) (w 0xaec15c8438955f 0x11f426c4ab18b9e 0x248c1204ab38962 0x36c172842c956b))) (q (q (w 0x18541f284ee956f 0xf7e1ef88069577 0x97255fc3030a31 0x3341204ac782da) (w 0x2b2e284842a9593 0x1802566c3050679 0x43c0934acf893e 0xf7e51683de824f)) (q (w 0xaec15c8aad0865 0x28b40b98036945b 0x364135825b0fae 0x2a2387c29d0e1e) (w 0x1f5a054c2bd056e 0x5f40c982090366 0x12441489b50562 0x1a74442864d01ee))))) (q (q (q (q (w 0x104c49386d702ae 0x172415b82bb0196 0x250a568c7ef145b 0x1a0438249438c26) (w 0x112a56ac24315a7 0x1bfa56bc449073a 0x127c3984ad98196 0x109c1b9842895b7)) (q (w 0x2a0e541842695bb 0x246a2a1c543055d 0x10145174adf860a 0x2b8e30b85d295c3) (w 0x27a2572c9e90e09 0xae421e4ae7842a 0x32c46a443d8576 0x116c407880b1562))) (q (q (w 0x235615b82bb08aa 0x2a6054815d15a9 0x2b5622380450891 0x10bc22a80191025) (w 0x8ac06580a895d3 0x205c2e28ae90fde 0x2ba606584128153 0x2b52568c93315a1)) (q (w 0x1a2a575c3f908a6 0x2bb613181290caa 0x15b2577c6111265 0x147428c818b0746) (w 0x2b4656887d695e3 0x11341cc83ff0021 0x115c19f891b0896 0x2b8a579c03d0086)))) (q (q (q (w 0x18444124af588aa 0x209257cc5d315ef 0x2bf63f78afb95de 0x2bc2551caa30ba5) (w 0x10c22a844d15ea 0x1432578c30f0a3a 0x10c2254af58a8e 0x114c054880a95ff)) (q (w 0x2c062ae851e8153 0x174192889f0871 0xae413587d70a52 0x2c0e2e782b70576) (w 0x1ad2276c13b09d9 0x3143b5829d152a 0xaec46a87ef0826 0x1b8c3268825056e))) (q (q (w 0x204c55886db11b6 0xaec2e48ae88d6b 0x93428648d5856e 0x2ba602c80f4952b) (w 0x11461fc84511429 0x2aaa50ac3fd084d 0x13dc2874aab8a8e 0x2c1e4b58816960b)) (q (w 0xadc15d8ab50825 0x84410a83c4956b 0x6000881b0f4a 0x14821e2c17d04bd) (w 0x184c2e9452182fa 0x16dc0ee88f49037 0x262c55585fd039e 0x151c2c7859703fa))))))) (q (q (q (q (q (q (w 0x184c40e87a907be 0x208458185d483bb 0x1ad42e2881703ba 0x23543f788250c26) (w 0x1b6c36f88db1352 0x202c40385cf0872 0x115422d845f101e 0xaec15c84d31546)) (q (w 0x9a4258882883bb 0x204c15c8807077a 0x2b6440543df83ba 0x24cc2e987ef08ba) (w 0x1b8a1efc3df0572 0xf7c3eb8ab115ce 0x1ad610a858087bf 0x27cc39089fb0aba))) (q (q (w 0xae42948a2b0152 0x204c22b8807077a 0x174c4058ad103ba 0x2a61ef880f13ba) (w 0x1d621efc1dd155d 0x6427b88cd15e6 0x204c40e826b0fae 0x66407830503ba)) (q (w 0x13742bb88850f7d 0x129c07d819b04c6 0x8ac516880b148a 0x77440980190fde) (w 0x203c4e888290b9a 0x2bcc28e401987be 0x268a3d4c3050eb2 0x16042d6820d0002)))) (q (q (q (w 0x62e686071502 0x1fbc405826b0d05 0x1f5c27e85c70b8a 0xaf415b82150ae6) (w 0x15744fd881713d2 0x22ec4f987210002 0x224435d88850d62 0x201c1de870b0d66)) (q (w 0x20a400c81dd1026 0x972000c3df101e 0x269c17885f5005e 0x5b4341850f0a1a) (w 0x2dc16c402f84d6 0x129c078844715aa 0x2214325873d0b42 0x114c2e682630d16))) (q (q (w 0x234c2d045f587f2 0x28b42fa880a8e17 0x157401787ef0456 0x1f5c40b84f713f6) (w 0x201c00085290a46 0x207441288290032 0x203c05481dd1026 0x13dc3d4400187be)) (q (w 0x457c88208033 0x2bdc4ee40a988ae 0x1efe30885d28beb 0x2a605483df101d) (w 0x209240bc42104b1 0x26a42ed8709160e 0x1b3c36982850e4a 0x32c2e488d5156a))))) (q (q (q (q (w 0x173415e82bb0456 0x207614e89048e13 0xbc2469c29d1049 0x16dc2dd850b0e1e) (w 0x20942a3819912d6 0x1c243f7803711a6 0x20343b580011042 0xf7c40789dd1016)) (q (w 0x1740ee8813056e 0x2bdc41480a9100e 0x2bf20eec0011042 0x17d4407470991aa) (w 0xf7e000882107be 0x1b5c32680cb01ed 0x20841ef880b0e12 0x2bf40ee87d70002))) (q (q (w 0x441081dd0fae 0x5f44d188288beb 0x8ac4dd81570366 0x1d241128afb0fde) (w 0x1a042fa804900b2 0x202c38486d7110a 0x201c0ee87d707be 0x600088210152)) (q (w 0xcfa054c2e30671 0x12cc26c41dd8606 0x17d60c481b487bf 0x143a384c3ff0891) (w 0x29c2387c4f702de 0x13423a4c4fd08ea 0x1084287476b869a 0x43c1ba82f4900f)))) (q (q (q (w 0x32c078480b8672 0x234e26482649027 0x4400580150d89 0xc3c3aa48d5908e) (w 0x15b23aac44d0892 0x8cc12a4a2d83fa 0x8742c84a7182da 0x2a8e30189b70ace)) (q (w 0x2abe0c3821d036d 0x5d2558c45b0ba5 0x142c0f28ab58062 0x24142fd85b70a1a) (w 0x26ba568c6110a8e 0x166413149af8796 0x33c31445998b3e 0xf4c0084ad9817e))) (q (q (w 0x13241314ae7878e 0x2bce44e88a10b9e 0x1e2643a800b0f11 0x21d605582490471) (w 0x1f42476c49111d9 0x12c44a34af78b9a 0x271c39e87d115f3 0x1f4257dc68b110a)) (q (w 0x223257ec88d0962 0xcf2581c68b138e 0x2a440784b0785ca 0x15c1098a569523) (w 0x1d0e06f874294af 0x51c584c2cd0a01 0x23a421b414d829a 0x67610a819c91d3)))))) (q (q (q (q (q (w 0xbc2585c54713c9 0x1434285849702e6 0x13dc48285471562 0x14a429387c90f7a) (w 0x1754135879d0f5a 0x2c3630986d90c26 0x1ef2587c6130db1 0x14a429387c91616)) (q (w 0x2c341268b0f0f5a 0x184c2ea826b0f3a 0x22844d187d0961b 0x52c0a4819f0cc6) (w 0x9ac3ce8b0d028e 0x1eb2586c6130baa 0x1e74586805d0db2 0x2c3630985d504d6))) (q (q (w 0x228a588c17111e9 0x1ed422b87ad00ba 0x174c499879d0292 0x117457e87b09627) (w 0x271c07a805d0f5a 0x173c132868b0c96 0x52c0a485d31626 0x24cc3ce8b0d0f72)) (q (w 0x170c288844e95fb 0x2c4e0b989a68a23 0x9ac3e4819d0f39 0x2bf434486690c22) (w 0x2c5627b8a6e833b 0x52c0a4819d1345 0x1a245124b178fa2 0x276c23d85449633)))) (q (q (q (w 0x15ec34187b1029a 0x1ed44e887ad077a 0x168441384b1096a 0x1a2c44286f50e7a) (w 0x2c64380871d1346 0x1e940de814b0292 0x1f2458687b90f82 0x46a0a6cafd0c22)) (q (w 0x5244cd41bd9142 0x1f2451e85730296 0x15744fd8afd0c22 0x53658687b9029a) (w 0x53438288851449 0x22ba0a6c7d1162e 0x23c451247a583fa 0x37c16c47c18562))) (q (q (w 0xfe45548145088e 0x17143d8845315d6 0x27442ae89fb0f7a 0x12c439e87b50c0e) (w 0x28940d28885094e 0x1ee43e1814b0292 0x5343e8859b161a 0x5340ce8a24829b)) (q (w 0x1ef427b802e829b 0x1f244e887ad0a46 0x6761358afd0c22 0x1ee40ce8af90f69) (w 0x1cf434589c7161a 0x5240a589a3110a 0x8543e0414d829a 0x18443e4814d0f3a))))) (q (q (q (q (w 0x53657b87d115fa 0x940cec37505e1 0x5360a687cc85b3 0x137a3cecafb1449) (w 0x61c49c47ad877e 0x1f061cf83108f7b 0x26d43e847c38a36 0x1f260a687a10292)) (q (w 0x51c4dd88d71449 0x155a457c14d0f42 0x28ca0f6c37d03da 0x26743d0437d88f6) (w 0x184c55848d7829a 0x1f3445787b111e3 0x24e620e89e6915f 0x1e76457879d0f71))) (q (q (w 0x69448e859b0485 0x52c0a489a30d0a 0x51e0a687a1028e 0x12123dcc21b116d) (w 0x173c3ce48af86be 0x5142538aea8f3b 0x294405b80d5028e 0xa343b1849f0e62)) (q (w 0x52c0a487cd12ae 0x114c1fc814d0f42 0x5163e8879d0f6a 0x51e33d88a10f91) (w 0x51c0a288d70f61 0x51e01882f0828b 0x2b7a0a4c2bd09e9 0x17344f6414b88ae)))) (q (q (q (w 0xaf62e78262829b 0x288227ac5c91045 0x14b42a247638a4e 0x1e762e289be8a8b) (w 0x7d21aec5c506b9 0x12f41c741f58b9a 0x1e862e788d2871f 0x2aa23d8c5cb11d1)) (q (w 0xd7c1ae47b587fa 0xe3e1d7838e86bb 0x4823e4c0a7121d 0xd1a3e6c37306ee) (w 0x286a3e8c47708f6 0x2072411c1450182 0x16e4565481d8932 0x127c2ff860314d6))) (q (q (w 0x2af245bc0dd053a 0x16542b488d3802a 0x155c17981ad0666 0x73c018837502f2) (w 0x7a4213842b04ae 0x16ec2f185e1029e 0x29ac301853b0b72 0x127c06e829d1226)) (q (w 0x7b60f681248667 0x10320b1c1630485 0xfbc16688d791c6 0x23a60a2896e91c7) (w 0x494003813b0215 0x243e0f381790246 0x244e2f0848f1225 0x1e824b7c3750c05)))))))) (q (q (q (q (q (q (q (w 0x99a4cec8a1113a 0xdcc0a349bf9162 0x2b4c28049ed8a1a 0x223250dc5c70486) (w 0x982458c0f11162 0xa6c301426184e2 0x227c133429b8a9e 0xb2c29f84fc913f)) (q (w 0x1e4a2cec5af0b3a 0x8c4132479381be 0x12dc259885a9443 0x1e3c258879a944b) (w 0xefc3ad478f944a 0x12fc4a34a25877a 0x28f624c86009467 0x2aa60f981f70b01))) (q (q (w 0x13fc1b285411211 0x10da1b2c1450a02 0x1abc17e44bb8976 0x2b2e2de842a957b) (w 0x2b4e26e835f09b1 0x187a30dc1450c35 0x5143d5461f828a 0x18a60a286288f57)) (q (w 0x85a310c1450c41 0x51433b4217828a 0x19e60a286788cef 0x1892339c1450ce5) (w 0x5144844625828a 0x6fe0a281be9213 0xa534c14514d1 0x51456c4003828a)))) (q (q (q (w 0x13dc4f689e6828b 0x169c04549ed8a8e 0x212c30888488117 0x166c045895a8b4f) (w 0x60a56cc4b70c12 0x1ba256fc2170cc2 0x4440944af78ce2 0x2fc08081288223)) (q (w 0x19443728111115e 0x2b4c1c383470c4e 0x194c29784d909ba 0x40634d86f50d26) (w 0x402088c2170ced 0x177c56c82af0002 0x12dc2d088270c12 0x2a5c39e41018b9a))) (q (q (w 0xd1a080c1010253 0x42c0914387828a 0xa6003802d0052 0x22c2085c3bd0b01) (w 0x4437b41238b9e 0x194643080150016 0xc82329c629068d 0x25ba457c3ad05f2)) (q (w 0x574121496f86e6 0x6dc01181b0952f 0x2b6606187708047 0x147c513c151144d) (w 0xbec0a2814895f3 0x624187851c8293 0x12bc25486c095f7 0x17241468ac895fb))))) (q (q (q (q (w 0x2c3616486529593 0x2c5e2db85bf0505 0x2c6629c853712f5 0x2c6e28581470a19) (w 0x146258ec03f0621 0xbf258fc51b008e 0x17f2590c6c10d3e 0x2af2591c5350a76)) (q (w 0x25ec3284abd8c52 0x143455a850a964b 0x2c9e258819a956b 0x2ca62588aad0869) (w 0x99a595c2f71481 0x117c1884b2d93fa 0x76c27f4b2f88aa 0x1740d141db83ae))) (q (q (w 0x2bfe0238afe89ff 0x3c2598c97b10c1 0x1264423877b018a 0x271458c88610926) (w 0x2c8c14282af0d2e 0x21e429d85350bf6 0x14ee4aa8a8c8a6b 0x2ab426487270b41)) (q (w 0x84448447278962 0x211e29f8a3a8ef7 0x14e429b86131661 0x5f44da45358a6a) (w 0x241a29cc51b0a6f 0x14d443c4861877a 0xef425884d48a6b 0x241e06584f490f3)))) (q (q (q (w 0x2422014c02902f1 0xaca4aac5410a7e 0xed42c149cb9396 0x2c8e25884349633) (w 0x76628081d909f9 0x2cc606582cd09e9 0x2cce0ad820f0345 0x2cd60af82d70a01)) (q (w 0xd7629f835d0b05 0x188259bc05d0651 0x137a59cc6730302 0x189432e4b3b88f6) (w 0x19761af85828c4b 0x17ea312c6250305 0xb3446c4b3d88ea 0x2cfe0bd81b291b3))) (q (q (w 0xbf401a80390341 0xe441c2858085fb 0x185424c8a4a8723 0x19c437484829497) (w 0x2d606980b48ce3 0x20720cfc039033d 0xc54351481d8c2a 0x10e4079838b003a)) (q (w 0x104c1b1888d08ca 0x194a18ac3ef0822 0x29f2232c2cf05f2 0x1a8e3018a6b0a7a) (w 0xe361c1838d0af5 0x11940a485dd0e49 0x2fc1f782cd0592 0x1a9417c82da8293)))))) (q (q (q (q (q (w 0x120c37286e90c4e 0x12643b7448386c6 0xd8c47446279062 0x1192352c4110826) (w 0x67a232c2c905f6 0x19720cfc439006a 0xe44231867106ce 0xbec02783248cbb)) (q (w 0x1ba62db850a8dcb 0xaba392c55302e9 0x23144f34115822a 0x14d40e74a7d8ff6) (w 0x163629a858c839f 0xa4a4dbc535136d 0x14d44c242938a6a 0x4c629a8130930b))) (q (q (w 0x2a4c5c5351315 0x14d4008400b8a6a 0x5629a80148023 0x2b02040c5350101) (w 0x14d43ab4ac18a6a 0xf4629a83d08eaf 0x2a8a3d4c5350f51 0x14d400c4aa38a6a)) (q (w 0x2b9e29a8ae68033 0x2be2469c53511a5 0x14d45134af98a6a 0x289e00586fa8a6b) (w 0x1b1a5a0c2150b05 0x2b9c0058b43802a 0x1c32573c3d3078e 0xc821e3c3d3078e)))) (q (q (q (w 0x289a1c2c38b070a 0x14321e9c0150022 0x1af22a5c1690a96 0x10e2513c00b002a) (w 0x445a14b45806a 0xa2c33b4b438016 0x32c3fc4b47850e 0x2d2e17d84389693)) (q (w 0x54e0a9814f04b1 0x1fea5a6c0cb1001 0x1dc2ab4b4f8196 0x2d46092860100ea) (w 0x2c125a9c225036d 0x88c0e74b5582da 0x2d5e0d98223843a 0x47c03a8105039d))) (q (q (w 0x2d42082c9b7024a 0x95c12e85bb02da 0x4400b411f853a 0x180a00bc00b002a) (w 0x5b44a541e583ca 0xa2c0b0823e9297 0x289e0088a2682c3 0x59c03d85bb11f5)) (q (w 0x9740928257023e 0x178c0e7407b9116 0xb3e1678b0c823f 0x23ee05e80c90c51) (w 0x1ba2586c5610c0d 0x1372374c2a90a8e 0x1f0c28e4b518756 0x2d6613f851a8f87))))) (q (q (q (q (w 0x14025adc0c50f01 0x1dd25aec86f132a 0xd8c3384b5f818a 0x2acc23e86be96c3) (w 0xb0c2e146bf87de 0x8740114ab3858a 0x2d9658e81b696c7 0x23d25b3c6130ba9)) (q (w 0x159c28d416982d2 0xfbc4b6841296d3 0x8740c281b692db 0x18541f284f0830b) (w 0x2dae169867089e3 0x2db62588aad1119 0x236c32589c70629 0x28225b7c6850d16))) (q (q (w 0xaa21c7c38f05f2 0x154c0e74a098c2a 0x260447a81ce96e3 0x6e40fc898b14e2) (w 0x18642ea4a71836a 0x6760ce850c96e7 0x181a5bac69d0e45 0x237c219497d92fa)) (q (w 0x24d4538443390f2 0x86c0d8493582da 0x172c2a14a71830e 0x97412c82850452) (w 0x97c0248a9896ef 0x1b5c326888501e6 0x17141f782cd0826 0x21bc5bb80b71076)))) (q (q (q (w 0x28762e28a1c9533 0x60a54cca991105 0x221438c825f1552 0xed428287051122) (w 0x12e433083470a7e 0x223447d821705f2 0x17141f78b4b04ce 0x32405e85cf059a)) (q (w 0x98c2d88b5c8a0b 0x1b8c36d88851122 0x1b5c2d8871e9553 0x1414209892b16bb) (w 0x173c43f88831552 0x40c783ef059a 0x14162e28a9902ae 0x20ea54cc68504c5))) (q (q (w 0x158456f45058a0a 0x2d2c554c60700a6 0x193444e88bb01e6 0x2dde2e786d70d9e) (w 0x21ba4fcc9f90dc5 0x10bc26187330a0a 0x2d9c2614505880e 0x25b25bcc42f080e)) (q (w 0x16b45bb4b7b818a 0x173c4f7826304be 0x14125bbc6d7110a 0xb64286450596f2) (w 0x13dc5aa85d50b1a 0x1184309840702da 0x101c28285d71266 0x14164a482d9885e))))))) (q (q (q (q (q (q (w 0xcea2fac0650be9 0x6541a48b7985ea 0xc2428f81fd145a 0x2df60328189129a) (w 0x9741198167039d 0x2e061498b7f84ae 0x2e0e51b868b13dd 0x2db44324b858c52)) (q (w 0x2df437b4b878b96 0x2e1e2828b869713 0x2e2e37b8033042d 0x2e3610d8187036d) (w 0x99a5c3cb871105 0x277c5be4b8f85ee 0x222c48586f71723 0x2db42038b5f053a))) (q (q (w 0x242c5c44b938b96 0x228a5c4c29d1116 0x2c8401a8b958072 0x2e243ba846d0902) (w 0x2e5e189840713be 0x287616983671439 0x12f425c8b971331 0xfbc42e85c50eda)) (q (w 0x48a5cbc5cb0002 0x2e4c5cb8b998962 0x242c5c886c89727 0x3143c0829d1116) (w 0xcc5c24b91880e 0xa74445890b0d92 0x11f416b87d10f02 0x48c4cc896d095e)))) (q (q (q (w 0x219c2e285cf1722 0x41f78b9310e2 0x141616c8505170e 0x2a422ecc6130bb1) (w 0x95405b8a91850a 0x5b437b82350e5e 0x252c39782be970b 0x34c3c0472f82a6)) (q (w 0x252e2e78b6d0d92 0x38c11a8a9104a9 0x2dc203894b021a 0x1ac2ec8b850e5e) (w 0x5b45c3893500ca 0x1f0a071c2d90a0a 0x15b428c42d986f6 0x14163e18311030e))) (q (q (w 0xac2397c9290819 0x13dc4c2492996ea 0x2d9c07188029297 0x2dd64ef88009523) (w 0x27ec4f3855d1461 0x17143a4840c9463 0x2e1e2e78b6c8e93 0x2a443fc8b91900a)) (q (w 0x2a4613580e381c6 0xfbc4c888cb1695 0x10345ae85009197 0xe412f4b5d8b8a) (w 0xbe444f83848073 0x16410c8aa0870b 0x2e4e10682b0913f 0x16625cbca170b31))))) (q (q (q (q (w 0x25425cdc6431142 0x2e762e78b4b05f6 0xbe44a8c95104cd 0xfbc5ce88fb068e) (w 0x60c0dd8164973f 0x196c330825f16ba 0x1b4c10b88850e02 0xb344c888cb0dae)) (q (w 0x14120ddc5cf07de 0x1cb42db85e10022 0x4fc55d84ef079e 0xd7c38980590e8e) (w 0x118c1c2867106b6 0x10bc00083ef094e 0x11d43fc88030c26 0x102c54880c50c62))) (q (q (w 0x1db440245058626 0x1fca5aec5cf1197 0x2d742828ba18db2 0x2a443fc88030c26) (w 0x98c2d88a1c8a0b 0x118c1c288850ce2 0x25745bd8b5d0dae 0x17142e783ef059a)) (q (w 0x42828ba10ff6 0x2a443fc88030c26 0x3240dd8ba08a0b 0x2664309818f017a) (w 0x41f788030a0a 0x2a443fd85c50ff2 0x141644e8b8e8377 0x2d624aec2f11309)))) (q (q (q (w 0x60c27b88cd03e2 0x26ca0c1c25f02fa 0xc842bd82f70aba 0x60c34489a90e3a) (w 0x85c55d86611002 0x1c4c02c804d0e8e 0x173c45e87870276 0x63c06480bd0c62)) (q (w 0xd9c1af88050307 0x129c23183850ce2 0x200c23a87f907de 0x2a4406280010376) (w 0x2a442e788cb0816 0x3c45cd896c86cf 0x11b44f78464870b 0xb24204867116de))) (q (q (w 0x13e42e784bd070a 0xd9c465880508c6 0x2a4400081bb0b9e 0x1fe440186131742) (w 0x5bc17843679522 0x16dc285850d06d6 0x1344dc43858bf6 0x60c23282cf04ce)) (q (w 0x13bc1d583850a7a 0x18c405e84990276 0xc4c0dd800107de 0x22f43c384b9097a) (w 0x101c2e7876d094e 0x2a443fc88030c26 0xbdc4e382668307 0x69c2cc88cd0d16)))))) (q (q (q (q (q (w 0x13dc5bb850f0822 0x41f782c714fa 0x38c1b381bb09f2 0x1fc40c18a91031e) (w 0x2332071c3670306 0x97c133817d05ee 0x1b5c3678885113a 0x2a4407188048307)) (q (w 0x6ee24c84ec81c7 0x6ec3188b971331 0x1e1c25388030c26 0x117c40288bd0eda) (w 0x173c1f780e30fe6 0x38e1b38a910ff2 0x173c0718b6d1009 0x14d45b440e39522))) (q (q (w 0x16dc2f181bb839e 0x122424b83d286cf 0x13b645480e28813 0x227432586d50629) (w 0x2a3218ac67b0cfe 0x33435f46619142 0x173c27640cd8b92 0x1afe0be826489db)) (q (w 0x130a45ec5cf1151 0xb1c4f544c38626 0x8644e548cb8af6 0x12cc45849b980b2) (w 0x53c0a881b09397 0x287617b8b0093d7 0x12cc548cb030579 0x6f60de82629577)))) (q (q (q (w 0x8641584b018456 0x104c5b584109607 0x172448e88db1592 0x10e400f848296bb) (w 0x2b2412184130822 0x1a2c48e88db138e 0x17241f782630d0a 0x1c742c1401f8456)) (q (w 0x88410d81ce8487 0xf0c4728b028443 0x23961d884dc8907 0x191436d8b4501e5) (w 0x104c5b084109593 0x12e45ae8a98968b 0x2a6611583ef097a 0x7e2e784b9003d))) (q (q (w 0x2bd650485b715e9 0x22c62e584bf1161 0x17841e683d911a5 0x282457a87290dd2) (w 0x8ac2e78a90879b 0x282623e89988e53 0x20200fca99003d 0x19c254cc7bd136e)) (q (w 0xa842ff4af5876a 0x440e381310bc2 0xc3413f8205008a 0x69c466851b0f86) (w 0x279c28785530aa2 0x104c20882c708ea 0x13dc2ea83ef085e 0x236c44887488263))))) (q (q (q (q (w 0x1d264e484368543 0x17240ae82cd1249 0x5f417b864e924b 0x13ba327c51b0a32) (w 0x26f24e4c39d072e 0x2d762b583a3074e 0x814103812d1199 0x90a096c56d0406)) (q (w 0x16c449242438a7a 0x2d7409649259256 0x1f063e08758825b 0x22325b0c2031199) (w 0xb3449249f993f2 0xb3a492c5c902ba 0xfa407f4b6b856e 0x294350824104e6))) (q (q (w 0x104c35282db045a 0x174028804b11b6 0x11ec23b86e30db6 0x248421b89f9062a) (w 0x272c25885c907de 0x2922052c0cb0b96 0x159428f40ff83ce 0x1401e8b7883cf)) (q (w 0x9ce2db85fe845b 0x163a16dc5650b29 0x6043a443158aca 0x142c392850e87d3) (w 0xb9c0b9850e8d43 0x1c96021851c8d4b 0x1472173c2e70e1d 0x21c04c470f96b2)))) (q (q (q (w 0x2c00886c28e93 0x296411e4921802a 0x249629389249397 0x22444c884750d45) (w 0x292616685c511b6 0x26920f3c30303cd 0xf2416d49a585be 0x2db62a6859685b7)) (q (w 0x1c325bcc26d0ba9 0x153c0e74b8f8aca 0x2e5e3088b788a9f 0x164255fc565157d) (w 0x16462b38b6903f2 0x255c15788ef0115 0x23be00281748117 0x2e6e2f0848f0c01))) (q (q (w 0x102250ec17d1439 0xc562fc84e5062a 0x142c286896f028d 0x151c308896b0b6e) (w 0x19b444e819e828f 0x21c3864145828a 0x78c0908097020e 0x21e09c855700ea)) (q (w 0x27c04c81fb044d 0x21c1eb80770aaa 0x1d43a440878272 0x4e40ca81cf0ada) (w 0x2741eb870c80eb 0x1d410381fd0ad6 0x18042db85e312f6 0x1f4c09c80871736))))))))) (q (q (q (q (q (q (q (q (w 0x29b428b8a0a810f 0x29dc3118412812f 0xa644d8409f85ae 0x8fa090c17f0cce) (w 0xfa410b8b470556 0x57410a85c907de 0x4862e781210456 0x290c10a85cf1601)) (q (w 0x57404b812083f7 0x12c42e485cb0a4a 0x25e06780bf0002 0x1db2067c5e316e1) (w 0x22f440241218b96 0x8fe36c87f8844f 0x8fa16bc215164d 0x22f43f98227170e))) (q (q (w 0x184c5c387f8847f 0x8fe45e823f100a 0x1cb21f4c0050f81 0x33c301440986de) (w 0x17ea067c9b70bfe 0xbc435044098812 0x224a28bc00509cb 0xbdc33688cd02fa)) (q (w 0x14a420980790dae 0x79447a407980ba 0x8ac0a441e58aa6 0x1bb417d88db081a) (w 0xfbc43c84330dde 0x52600085cb0b92 0x11dc37288af070d 0x28a21c3c40b08f6)))) (q (q (q (w 0x12a41678465009e 0xe1c20684d5095e 0x1c8446d89110dea 0x17241f787190e36) (w 0x2fe05f83bd0a52 0xfbc49280cd0149 0x2d34439882110c6 0x2965bc81fb0c26)) (q (w 0xb1c287815714f5 0x14a42e4805d00f2 0x184c42e84f7042a 0xfbc0fd8b87124a) (w 0x1ac40ac814480f3 0x157c2a283470d76 0x160c23d8477070e 0xfbc05f81490d6a))) (q (q (w 0x410a85290b96 0x15f204bc097077a 0x12c404b8a6d1202 0x2d2410a85290b96) (w 0x184c0fd80a500f2 0x8345a3407996f2 0x1f845cc87ec812f 0x32c03c8b790c26)) (q (w 0x296579864280f3 0x2a4436d85b10541 0x173c16683ef111a 0x2e5c03c8804817f) (w 0x126406740cd847e 0x1fe43098b78819f 0x223203cc079170e 0x27cc44e87210cba))))) (q (q (q (q (w 0x14a43b188e30d62 0x31402e85c5042a 0x8fc03c80cc828b 0x1dc1bf4079972e) (w 0x154416f84a107ae 0x8ac155824080ef 0x526291859c819b 0x27ba0acc5cf1441)) (q (w 0x173445c41fb8b9e 0xaae15d87aa8543 0x58a15dc3f50975 0xadc47441638b8e) (w 0xb3e15c8abc856f 0x5821bfc5c51669 0x173c5a541618b8e 0x54e0a98b80870f))) (q (q (w 0x238a1fac32f16fd 0x172c51944338b8a 0x135615c8b208977 0x255215cc2b908c9) (w 0x171449544658a5a 0x1ee14e807a8a5b 0xe3a2a2c5c50e5d 0x15f432e438f875e)) (q (w 0xd9650583648aab 0x155a2bec29d1215 0xdd41798337030a 0xcbc11981cf084e) (w 0x29d400281e902f2 0x18042e0842b0a12 0x97424f82570b76 0xcca0bcc29d01ba)))) (q (q (q (w 0x17343934185916e 0xcce4ef8880865f 0xc0c04084751331 0x290c0cc89130e1a) (w 0x20f43e983ef1102 0x1a7c17e459d853a 0x1924169866915fa 0x3c437f896d095e)) (q (w 0x149410a85c50246 0x28242ce878085fb 0x1714587886705fa 0xfbc438883d10f6) (w 0x8b431542fd8002 0x167c16a896c845b 0x56413284d5059e 0x23343ac817d0066))) (q (q (w 0x12a432182f71142 0x48c07886ff095e 0x21ec2e78b0f10ce 0x1fb417e84f7107a) (w 0xb5602e80f282b3 0x171420986d70c9a 0xc4c1f788710e6a 0x85444942fd82b2)) (q (w 0x5f453181471102 0x99c17b88cd0a32 0x190c324889d0cd2 0xbf427b831305aa) (w 0x5660ac83ef080e 0x1fb217ec2cd1289 0x25aa0acc07902b2 0xb6a2cec547152a)))))) (q (q (q (q (q (w 0xf2418181e7045a 0x2c3c48981990ca2 0x1352116c9df0c22 0x190c25c88a10072) (w 0x3c4091838b05a6 0xe62e2846d16f6 0x2b240fd82cf04cd 0x1b3c46d8885113a)) (q (w 0x12f404f8b450dae 0x48410a85250972 0xe43ba822d10c6 0xfbc203885d0b8a) (w 0x2c3c42f80010b96 0xb7c469409f970e 0x2afc4f389e50bc2 0x18444ef85470b3a))) (q (q (w 0x10c09642d389ee 0xc0c4d788cd0eb2 0x10c097412d89ee 0xd5c1848083119a) (w 0x178424781070212 0x1dc09c812d0ca2 0x273a03bcb0f0f76 0x27c1698863042a)) (q (w 0x19c2041cb87161e 0x7f40e7409f88c6 0x2482083c5970b1e 0x129c277836f079e) (w 0x180c52b81210e9a 0x189c14e89130276 0x184c458878b0ede 0x1352084cb871062)))) (q (q (q (w 0x2dec4cc818106c6 0x12e4450859904be 0x3c4091838b0c86 0x20c41a810908da) (w 0x2c44083408387de 0x1e2083c5b70792 0x1f82041c1590106 0x20c3ed8b87161e)) (q (w 0x9344f2408382b2 0x21a2084c547028e 0x104c17b82b9119a 0x7ec2cc826702fa) (w 0x228444e82fd04be 0x191432184b911b6 0xfbc02e82d513f2 0x67c5b5412d8b96))) (q (q (w 0x2214336889d03f6 0x67e1f787230e2e 0x22740fd838716d5 0xc740d186631142) (w 0x14f40ab819f1682 0xfbc163850b0a1e 0x1f820cfc2150a52 0x25b215cc12d1732)) (q (w 0x1f8a169c2cd0b8a 0x101c4ef82d30212 0x289a084c12d0626 0x180c2778551079e) (w 0xb4e14e84991226 0x190c46688a10789 0x1d9c23680f105ee 0x129c3a2813d05a6))))) (q (q (q (q (w 0xbf4090889f0fc6 0x184c3eb83ef16ee 0x1fa445f87850572 0x564041812d0212) (w 0x178c2a7408380f2 0x4264db85ff0c06 0x221429985310b69 0x17243948a8d003e)) (q (w 0x42e583ef0456 0x2c3c3f9401f970e 0x89c5c3801f0ff2 0x5661358332825b) (w 0xa742be888b0d91 0x17140198a090f02 0x21ec0c7852b09aa 0x9ac41e85d910ce))) (q (q (w 0x5641be8afd0d56 0x19341c584a90df2 0xfbc07886ff0246 0x8ec43d80e30002) (w 0x9ac41e85d910ce 0x1dd2091c083025a 0x101c42e80391712 0x2e1201ccb8710be)) (q (w 0xe449a806500d6 0x2e1c13585d915de 0x56630989328073 0x48c5c380391062) (w 0x13b201cc083025a 0x1c04133831914fe 0x5dc36786d3113a 0xfbc16685c505fa)))) (q (q (q (w 0x4b602c80f68247 0x5de1c2821d0b2d 0x8143dc84e30269 0x233428d837b008a) (w 0x13dc0c380850f86 0x2a8c1e64045827a 0x184c3d185d3062a 0x1fec4628801028e)) (q (w 0x22142ae8ac48573 0x167c2cd85990c9e 0x13dc15c856f0262 0x1fe43c381830c26) (w 0x48c5c388b10ff6 0xc4c1f78407003e 0x20c01c82270b96 0x101c21784c2803f))) (q (q (w 0xe400f815904d6 0x253c28c401f8106 0x20e02488368073 0x10e41ae818109a9) (w 0x228444e871d04be 0xfbc34986950d32 0x48425c84bd0a4a 0x10e40c082ce8247)) (q (w 0x163c2b3898a8263 0x5cc17883d912de 0x185427b89e50a16 0x23dc32141598a8e) (w 0xb6c0fc89c08307 0x1400581f983ce 0xae65c3870c844f 0x79c0fc803d0675))))))) (q (q (q (q (q (q (w 0xf2411382f50dc2 0x101c0cc89130572 0x2e1c3c041f98c22 0x15a40e74227818a) (w 0xb6e2db858f1622 0x25ac2a38aab020d 0x66448981f90572 0x41e3088227053a)) (q (w 0xb6a0fcc4070459 0x7e42a3896b1556 0x66448986510792 0x18440838b5f053a) (w 0x1eec5c387d2820f 0x22443514107820e 0x240c36d84750816 0x171405b83ef086e))) (q (q (w 0xec4423834683f3 0x12c550422d8fa2 0x12a411682db91f6 0x173c29281f9095e) (w 0x8cc08e41f9842a 0x1d640e7800d0bc6 0x269415c86e10ad6 0x10bc27b89fb1622)) (q (w 0x21c448987d3080e 0x21ec44085d103f2 0x4113829d0fda 0xae208ec107170e) (w 0x1d424784a10ad6 0x12402b875f010e 0x1f4c113897b1542 0x2e1c44087ed042a)))) (q (q (q (w 0x2aec3cd8227053a 0x2332043cb870b9e 0x1b240fcc3090316 0x21c0b88173039e) (w 0x97411485bf0466 0x1f4c08e890b04ae 0x2dc113829d170e 0x48c1584087820e)) (q (w 0x173c42f831310ba 0x47643187e1042a 0x2334091c17d1145 0x19443a986e100ae) (w 0x13dc35289a500ee 0x1744489811d0fc2 0x22fc3c88407085e 0x89e4338121094e))) (q (q (w 0x89c12b82290379 0x218c2e7829d042a 0x41c0438b5f0fc2 0xc4c00f80b7047e) (w 0x11dc37688e4810f 0xfbc21b8903113a 0x12bc254822c820f 0x173c29282db020e)) (q (w 0x298447d4227842a 0xfbc21b81070dc6 0x237c1be41078b9e 0x23ec167834704ce) (w 0x8b605e80c907de 0x28e43ac85050c85 0xfbc27b822d0066 0x21ec08384a9095e))))) (q (q (q (q (w 0x89c43880010fda 0x2e1c3f6887b1102 0x41e00083130f7e 0x1d4c27b86a500ed) (w 0x1e44253811d060e 0x218c45f8121042a 0x2d7c3f088670f7e 0xc4c043823f020e)) (q (w 0x276a03bc01f085e 0x1c4c326840b0df2 0x14a402e83bd01ea 0x2e1c3f6883d1102) (w 0x10bc20384610f7e 0x2e7c1da8432810f 0x217441582cd08ea 0xa7402e885f016e))) (q (q (w 0x41e3f088630a52 0x1c842cc85550819 0x1acc4f9888511b6 0x2e7c1da8b370d76) (w 0x41c27b811d833e 0x1e4425c87530272 0x227c10a8529071e 0x1efc43188bf0242)) (q (w 0x219c062805d0b96 0x20c442f8b5f0fc2 0x1e42308001010e 0xfbc203842f00ee) (w 0x3143b24077803e 0xf0c0488b02810f 0x178c0f4890e8123 0xa74489860314d6)))) (q (q (q (w 0x184c083c4991286 0x1a143538544833f 0x17f452484750a7a 0x1cfa113c2cd0bfe) (w 0xeac1db8595043e 0x89c4c585670e26 0x2fc25e84b90d82 0x42e7861307de)) (q (w 0x19ca05fc2cd0ef2 0x98c599817f045e 0x87e342866504be 0x29244c585f10b21) (w 0x188405f85b7043e 0x1ddc29382cd173a 0x31405e805d0ef2 0x184c05b83ef0192))) (q (q (w 0x2e7205fc0010b9e 0xed40a2421f809e 0x48447d84b9068e 0x1df4166838f043e) (w 0x31402e87790eee 0x75400085cf07de 0x87e0628766828b 0x295426980bf0289)) (q (w 0x87c04386130db2 0x67c5ad80b7033e 0x1e403b801f016e 0x1c342b58854817f) (w 0xe5c09d84ee828b 0x48428c878b094e 0x67e490856b117e 0x89e2b581230a35)))))) (q (q (q (q (q (w 0x4400a834f0eb1 0x5140cf805d044e 0x16dc48984990c26 0x67e30989430b72) (w 0x1e14253813d05a5 0x227c45f81210e8a 0x67c3f687db0fd2 0x5cc36c8551019e)) (q (w 0xa745358603029e 0x67e3098499103a 0x4841c784b90239 0x13dc3be82150a52) (w 0x2c3c52a805d02b2 0xfbc20380c50ef2 0x21c00085cf09a6 0x2dc0cf8b5b043e))) (q (q (w 0x2fc03c8077003e 0x49407f8a3c80ef 0x185414e849903da 0x32c5c84079820e) (w 0x2c3c043c01f1692 0x1d1c3268ae8817f 0x18dc13383e50dc6 0x8743de856705ee)) (q (w 0x2d3c2918b4d0212 0x1e8c318849907de 0x184c03b87fd01c6 0x32c05f87f3010e) (w 0x23140bb40e3803e 0x13e424c8407169a 0x184c31887a3019e 0x1e1c022874681ff)))) (q (q (q (w 0x3fc45f889f0ba6 0x1fcc07180cf100a 0x10bc06587a3017e 0x18c4043861300ee) (w 0x1dc5778087803e 0x1b240b68b7c817f 0xa742be888b04ba 0x7c05b840716b6)) (q (w 0x33e03b808704d6 0x2d7c14e8ac71711 0x7c05b8407170e 0x1dc04380cf04d6) (w 0x2e1c41e401f817e 0x10bc261801f1062 0x1dc043826b080e 0x1dc043826b16ce))) (q (q (w 0x1de4c583f4803f 0x6fa043c8850541 0x27fc0e740bf841e 0x2c7457c40cf9316) (w 0x38e0e38567155e 0x4400a800b0589 0x41e39e888e81ff 0x219c42686151561)) (q (w 0x56621d80f0823b 0x21720bbcb0f1081 0x2ae20cfc84311e2 0x35432341ed85ee) (w 0x89e3d78176843f 0xac2116c5670b29 0x49204bc2af012e 0x2352038c07101b6))))) (q (q (q (q (w 0x25da092c489092e 0x7a40bd423f89ee 0x12c408384368573 0x70459f41078b96) (w 0x13dc0b78276859f 0x124c24c877085a7 0x8941f2822c85b7 0x19da116c6150212)) (q (w 0x1ec2183c289051e 0xc56591899d143a 0xa82151c0d50545 0x2d6446643199142) (w 0x1984321431d89ee 0xc5219dc0f10667 0xc56258889d1176 0x1fe40788643100a))) (q (q (w 0x7c19d87f511e2 0xd3e2e38a968677 0x332113c2271061 0x25f2066c28b0422) (w 0xafa1aec5b70bb6 0xba41ac8011002a 0xbec44a436f85de 0x172c4a342fb809a)) (q (w 0x17841fd8a4e870b 0x140ff4387893e 0x18dc565839705e6 0x8745b4854d0a8e) (w 0x20e4292883283ff 0xd64160438f83aa 0xb9416e83fd07f6 0xd0421383030612)))) (q (q (q (w 0xb0a1d8c45d067e 0xff428e837b02a2 0x10b4012832d0b7a 0xec622e83b1084e) (w 0x2d1c03882a31715 0x14ec09c885f050a 0x1d4c09c810503e2 0x2ec06380b7113e)) (q (w 0x1dd424f87bb0002 0x1cf425d87910186 0xa8434589c7110a 0x193c1cd865080e3) (w 0x10b41f685bd05ba 0x20c422e83b1122a 0xe14253838700e2 0x271c39e84bb0f22))) (q (q (w 0x2dc150868b110a 0x30c3ba849f0456 0x9b449e40718676 0x23c403888628547) (w 0xcbc4758b2680e3 0x25fc1c243878962 0x12c41508aad0787 0x7fa038c071079b)) (q (w 0x11745518a99030e 0x127c08485670f7e 0x1eec0ffc26d0c22 0x1efc22d89df0eea) (w 0x30c05b8071079a 0xd7420440718676 0x4142778187008a 0x12ec1c2878d094e)))))))) (q (q (q (q (q (q (q (w 0x1d3c4e3873d027e 0xa8444f868b110a 0x1ecc2e5842f0ba6 0x7c41686131092) (w 0x5dc30982db16f2 0x30c3b880b71082 0xf34038801f0676 0x1d3c3258ae8808b)) (q (w 0x9b4150822d0d16 0x5dc16d882d0f66 0x277c1e687711082 0x30c00f8071008a) (w 0x14a459b40458676 0xc54376838680e3 0x1fd447887f902ef 0x1e8c0ff422d803e))) (q (q (w 0x8b44008b75016e 0x7c02287f50676 0x20541d68a6885b7 0x1bb426e84d915a6) (w 0x1da4060831505f6 0x20043df88c905b6 0x12c43f787fd045a 0x7c3fa88f10ff2)) (q (w 0x2b7a022c0450676 0xe0c53440c1809a 0x3d426e8ad3006a 0x1e6c44c82bb07be) (w 0x10bc43d88290f1e 0x7c45a3853a845b 0x85c3af8139020a 0x21ec3e9804d00b2)))) (q (q (q (w 0xccc07a41059052 0x5140ca4105820a 0x16f41fd82dd0c9e 0xec448a842d07da) (w 0x127c082883d08ba 0x2dc05d80c70456 0x11419d80c30f02 0x5160ff89de820b)) (q (w 0x192c4e386f50459 0x7fc34582bc83ff 0x173c1158145020a 0x11443387d30f02) (w 0x2dc47880c70186 0x5543e141058676 0x21320a2c00f02a2 0x416022801f020a))) (q (q (w 0x7fe245849b07a5 0x11602281051009 0x1d12116c3f7086d 0x1fa215dc2150432) (w 0x4215ec2bb1342 0x2a1216dc36b0736 0xfec21242fb8cf2 0x2bb219dc48b0667)) (q (w 0x3da051c2310146 0xd5419343859396 0xa34061895a864f 0x178415443558456) (w 0x279c2b2841d06de 0xe1e3df854713f6 0x1d7a1ecc6bf0a39 0xb4428043df80b2))))) (q (q (q (q (w 0x19421f2c52702be 0x442204c48b0936 0x29c0704111845e 0x2b442db8a9481c3) (w 0x151c15489df120a 0x10ce2a389390817 0x3c21acc3590585 0xbdc59640a5814a)) (q (w 0x190c28f88a1113a 0x173c45180f502fa 0x10ee14d80ce8873 0x33c15781f1060d) (w 0x11d423c86750536 0x137426c8ad3075a 0x12ee18382ae88db 0xecc261c47f09bd))) (q (q (w 0x82e10582b089ab 0x135433a84e38976 0x1e0423684af0952 0xc1a236c87b0fa6) (w 0xee426144ef841a 0x141657b84848773 0x15602a82d10f8d 0x1c32168c051127d)) (q (w 0xc1a1ebc3d70796 0x14ae33a82af1726 0x7721ecc2f707b1 0x2d1c15741dd8796) (w 0xee429545318cea 0x137418b84348a67 0x29a229dc4d515fa 0x2b4c21a838308f2)))) (q (q (q (w 0x130a2a2c4dd09b2 0x17c2a28afd0776 0x188430f86390a76 0xa02fc01b0172) (w 0x6c01a805f07ee 0x3d40788437086a 0x22d4321852f087a 0x12c418a832f01f6)) (q (w 0xeee0298aa680bf 0xfde07888230975 0x96a21bc1db037d 0x85a21ec601103e) (w 0x10ea25dc8230c6a 0x96a0e5c1cb038e 0x7f40d944c38a12 0x193444e81068a13))) (q (q (w 0x8b2083c0f50c86 0x12c42718217155a 0x151602e8106845b 0x17e2e5823b00bd) (w 0x3d401a82d10459 0xc5459486930c86 0x17c2a288350ede 0x1140008185003e)) (q (w 0x10ea02fc5cb0c22 0x10e42b285670812 0x89c3dd87e100ba 0x1844022801f00be) (w 0x47600f811c80bf 0x193434d86f908d9 0x20f402e80f50c96 0x402f811d0fda)))))) (q (q (q (q (q (w 0x17e3088045030a 0xef410a84fb0f8d 0x7544388881023b 0x75638e89a90cd2) (w 0x1c744d486690239 0x3d40ea8648823b 0x137418a86ec83ab 0xb5c2a28838844f)) (q (w 0xb4610a8aa0845b 0x20c43f0805d10c6 0x752204c05f05af 0xdd421e41d5845a) (w 0x10b42dc85c1159e 0x5e414e85d1141a 0x1fb221ec49f01ba 0x89a083c1d5020e))) (q (q (w 0x17446787ed0c3a 0x20f2083c42f020e 0x102408387db045a 0x41e478805f80be) (w 0xb3450d85b30a59 0x206a113c15d0a4e 0x15944d9422d88aa 0x13ee23e88448813)) (q (w 0x2ce21c3c611070d 0x1574306452d82fe 0x219430b887e8a8b 0x153e294810a8a8f) (w 0x15a628d89c30a31 0x1fda152c2050549 0x20b22c7c7f5003e 0xb0a2c8c74f00b2)))) (q (q (q (w 0x7c46a410f821e 0x1745454595951e 0x12d42af85a08b6b 0x3dc00e840e8b97) (w 0x236c37c864d0192 0x6c078401d8dde 0x940d9401b81ea 0x111a2ecc16f0a1e)) (q (w 0x1e322f8c2c10586 0x944c345f98202 0x156e2ad85928c3b 0xbf22c9c0370fbd) (w 0x1472113c2270b5e 0x1c3a30fc15102aa 0x7140a8c15502a2 0x189e02782aa8c47))) (q (q (w 0x18d60aa814f0a19 0x732281c4a70a05 0x1ad231bc155029e 0x191e10a86399252) (w 0x54232ec9290215 0x89a0a8c1c50ade 0x248c4dd41c58196 0xc420e2c15d038a)) (q (w 0x17436142279392 0x198e49b84fc8cc3 0xcf2333c455088d 0x1574290467580da) (w 0xb04162860d0126 0x24e158869302a2 0x17c422b866101e9 0x1a5c4e28093094e))))) (q (q (q (q (w 0x1b240a882150562 0x3d400d80c08a43 0x22ec4e28b0d04be 0x1a5c2d682311142) (w 0x173415881bd0d26 0x98c02681108183 0x1a1c07a801b13de 0x2dc50b4111938a)) (q (w 0x4e4117807b04c6 0x276c00b81bf08ea 0x1a5c37882af0a66 0x304108820d0222) (w 0x1c1c37d826b0d8e 0x1b0c362889f1152 0x115c22984ab096a 0x113c2f8865101d2))) (q (q (w 0x1a442b784a70cce 0xd441608357056a 0x17340a882c30696 0x5e29086bd0d92) (w 0x54416082c50071 0x248422b86748073 0x1c1c01c87390222 0x24c10c8211041a)) (q (w 0x173429086bd002e 0xafc1ab82b50d22 0x5441a583510582 0x32410b40178d92) (w 0x80c2b64039817a 0x10a203dc51d0a32 0x15bc03d409388a6 0x5441a882c1058a)))) (q (q (q (w 0x12ae22e8424856b 0xbf2290c2c50eb1 0x1ce1f782d500e6 0xfde34e864d07ed) (w 0x213420587af020d 0x220c022801f1266 0x2a1a330c56f1486 0x29043e3838d006a)) (q (w 0xb3423d8477077a 0x1e2400582b4806b 0x19d61818126871b 0x6f2343c01f1105) (w 0x12bc3d041bd8462 0x1a6c53b852b0a5a 0xa3c450889d0cd2 0x190c324864b0512))) (q (q (w 0x149410a80f10742 0x1d6416d897a851f 0xec42de83fb0656 0xa3c05b8427085a) (w 0x1e0423c847f037a 0x1efc521843d042a 0x11d4414887b0f5e 0x173c22e87ed10e2)) (q (w 0x213444184d300be 0x17b412b41bd8d0e 0x2364206428f8b76 0xe862e288db1122) (w 0x3c430082430c91 0xa542f180b7083e 0x186429183bd00ee 0x824110821b1102))))))) (q (q (q (q (q (w 0x9ac3e981b716a6 0x116c433845d107a 0x90e03b86188443 0x25022f6c2851539) (w 0x1bd429d468780c2 0x1e0412f868b138e 0x2abc310817d0eae 0x1240268053036e)) (q (w 0x1a1c36480a10bda 0x21ec3e98881044a 0x9ac3af885b1052 0x17b2050c83d10ce) (w 0x90c0c382210092 0x94c12580a10ade 0x5b4438816b0fa6 0x231c229845b08ba))) (q (q (w 0x2863af826b0baa 0x1b2403081890441 0x5ac3af80a1121a 0x1754463816d10e2) (w 0x1e941fa406184d6 0x45c0e440a184ae 0x18f437c808d09be 0x3bc3c086490c9a)) (q (w 0x82405080b701ba 0x14cc521408d84d6 0x1be446e84a9095e 0x1e04325864d0d36) (w 0x21ec05b80dd01de 0x6da050c0591052 0x16fc0c3837b011a 0x243412b83f50d92)))) (q (q (q (w 0x16405085ed04d6 0x216c2ea8061077e 0x116c229883d10ce 0x9ac0b588c708ba) (w 0xaba030c805109a 0x1742f6408d850a 0x9342eb845d107a 0x116c2eb40a18fda)) (q (w 0x5f454980f081df 0x28ac3308880822f 0x233402f88828443 0x19244d4822105ee) (w 0x174433811701e2 0x279a08bc7ed107a 0x21c444089fb0b0a 0x45c29385290baa))) (q (q (w 0x2dc20f842104a2 0x117441e87ed02ae 0x114c42d845b10ce 0x17445558882822f) (w 0x159c0e7823304ae 0x21c4440817113f6 0x219c3e985270a52 0x88622e883d08b6)) (q (w 0x1a6c37c846d1105 0x174407a864b0c9a 0x90e086805d1052 0x15bc1218a430ba9) (w 0x114c42d845b10ce 0x90e3f6845d107a 0xef43238a0303a9 0x219c11082431102))))) (w 0x174229885b08b6 0x45c3f6845d107a 0x22f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,968354193227153521),(12,125908511432872),(13,2293765),(14,194069977014277),(15,16979255381),(17,828759099802173573),(19,66800826099900788803485832),(20,37887460549781589250162963966414012573),(23,636377653200402804079133630633),(26,33618195134648902717280184904205204275170464309314),(27,1026920227353051177),(28,1824004582758588422),(34,16980017239),(42,812122821762991257833175326725),(45,4169450589554852831249),(47,76472970814846334798200919),(48,761199055191310388),(51,13356032097),(56,12101573063096723341353),(57,3726634162791054123028),(58,4868370096436650122207210983530632),(59,76471347307691621823561876),(60,626466576951970530033482834068),(61,131956563624134),(64,77380587593326033978753186),(65,972891882210779145),(67,29059178549),(68,846776246755033139),(69,69825297088550),(70,2621629),(71,27917778992),(72,62128917282833),(73,968391031967482004),(74,1134992874514653269),(75,1819630178902294581),(79,262472306053471621035021844508),(80,7859164255246919966846),(81,531476435156770835),(82,6308945940),(84,8449581680390435315910),(89,12081062043),(90,63475284052849770200481939),(95,262461726587306268045582082076),(96,4685981941616722968616),(102,522479682739085332),(103,77380587498728999716487330),(104,153937332207621),(112,810733704968315012),(113,596751784067862054622849237161),(119,15101239480),(124,138555311235258),(125,23690469470),(126,4685927911617213407261),(127,124809201172684),(128,572010483016966175),(129,968373436358566035),(130,139100301221941),(131,9335079439123485098071),(132,77380587593326032367927453),(133,111225344864159682557190192),(135,534853875483019817496186339462),(136,127243796423462813197254700),(137,10551960999658220937245),(138,175928101806101),(139,537330359286540533927169212445),(141,3375152),(142,1052283189384355031163605426184),(143,1139548706112372898),(144,69825297309781),(145,1368072),(146,9335065932723455115348),(147,68916741666351189388239046),(148,3137596),(150,153936526999569),(152,56826890359564737156722402547632062468),(162,14362935459),(163,9335137994715539505340),(164,13134590742770001485897),(165,118211258949768),(166,1720444884026662943),(168,1335409),(169,6789217066326523355284),(172,51682885550100),(176,1387164214124494893),(177,11363649242107861958661),(178,10773132750418941878276),(180,1139536614974136489),(186,810742502202318980),(187,69826572460119),(188,1139527816062607517),(189,1026919682631049348),(193,154489302958118),(194,1153060607123431581),(198,13356032126),(200,8855446076609772716231),(202,131957436063918),(203,27717001310),(204,1139543210634682525),(205,8523595824),(206,69219342056131922356371588),(207,1139536056761974868),(210,572024229193990182),(221,8892348559309915103394),(222,68915450196062558957051991),(223,32038784983802034472189980),(226,454910296507981865),(228,4026925064),(229,9445872508950931792053),(230,125909249663140),(231,102266259734690),(236,59156568563266547544185103954687098884),(237,107598678058756990325727277),(238,972891332455571592),(242,9445872502354264948909),(243,132505044328614),(246,12101960436988187844616),(247,153935184723973),(250,1720545490481061935),(252,125907571695751),(253,20804460563),(255,9335047913926496256052),(261,21475221545),(267,1823994134176776196),(271,1139529467276009619),(273,1085469776657326242),(275,633893310308999296356407574662),(278,16980386007),(284,102266662445202),(286,1387141674136010772),(287,125908377215140),(290,89464237222577360865640456),(303,2539558),(304,1396180759765016614),(307,188022327492678),(308,436900846740570182),(311,2433032),(313,1153060608063275196),(315,1031448573777313925),(319,131957435981998),(320,124258908332187),(327,9482766002593493065876),(328,7969961829225025052831),(329,851279847053607069),(332,2548009),(333,9445872508950931742893),(336,20804788277),(337,117111478714536),(338,16040583354),(339,1564830),(340,9445872513900143747292),(341,32039670540121858879045636),(346,80273342496881),(347,30225949719762040749342724),(348,1067478468093321348),(349,92368641335345),(350,131952670801969),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,124804368744580),(359,564555066070058200467288162436),(360,7583637512),(361,125908376952965),(362,153936527171604),(363,1080987069294379104),(364,1017931176953036937),(365,1076480171736342663),(368,7969916788280344584325),(371,125907571646597),(376,954875284611965060),(377,1026932878649892996),(378,1026937276964839556),(381,33854018603818425759678508),(382,12544240880419607224340),(383,1468220762757849094),(387,1819512527667970077),(392,963883583378350214),(394,227057674756183),(396,27717001269),(397,531472590289027110),(398,131956764688550),(403,468418346611163144),(407,69826371133527),(409,990912329042010308),(413,1139531116745236676),(419,15053020595190753755202),(421,923326993851793540),(423,11363649242107862130708),(424,932334193106534532),(426,7785062429),(427,986377388634980484),(428,65894242622850078675615876),(430,1720513057505927286),(432,106397573658627413702680644),(434,3969690555134157295794631275832246199942234148),(435,9335183037306198368418),(436,126034501605920164077404172),(439,1031444175731146949),(440,4686022498754461679708),(444,2891796),(445,15167725703),(446,1585329197751640141),(447,107598235323386772274356229),(450,270245117116448776),(451,1139543212245557345),(452,1837515932202229766),(454,8855419053362740609158),(455,1080989268317118505),(456,13577312602189103489072),(457,3137817),(458,14130714927699797540944),(464,1032473428561973810413603160100),(468,1085485721589112977),(472,990909029970157716),(476,1585329197751574557),(477,12101532542244949114885),(480,99136086640974748669059080),(481,1540402055142424663),(482,2539687),(483,1013429776953188478),(486,69825498636341),(488,65894390187793823386845316),(489,981897982156111924),(491,981899631221940350),(492,1396240137218220082),(495,79173293514761),(498,107598678045244540498288645),(499,53332622835720),(500,8818561598410118725765),(506,6936804533563708219540),(507,15975357785679943933958),(514,981902380739747986),(516,132506520772806),(517,9445872508951536042152),(519,1531274456545656852),(522,35062427851552446051024916),(537,77380587593330983056351400),(538,188022797295686),(539,484581366451548193296243752080099982557212),(540,15972622344),(541,77380587593326032837787810),(542,77682819043730490698145949),(552,1139528917520589001),(562,279807395833728110513388732462),(577,62128917299217),(593,1387155418031472676),(597,990909030104375492),(598,335889),(605,122414069741461539915972614),(609,71637304308265030409142420),(612,188022797295667),(618,1585320400316342301),(625,1819630178432000029),(626,5132016674573996467982646822371460),(630,761166618121920597),(631,14905478176593420886045),(632,76473450434699700238286993),(634,15384967400829514850324),(637,954821951384952861),(639,10920940906132697063460),(641,972895731105652807),(642,262471399174598936929398964252),(644,8818331890087829471368),(648,75566682269498885455364246),(650,999917328065151126),(651,5132016674573996467982646822371463),(656,891805094995083396),(661,792315781208162599688567537693),(662,262463237744544753136515039236),(664,792313664997628419433094881326),(665,7140200496266596183360915615793181),(666,102266125492391),(667,170435510526005),(668,1396246741536202805),(673,7919337522),(674,131400163115056),(675,141304156520544),(677,1085493419445690537),(679,111225344864155832655675433),(682,7464206540028306724690322772066332),(683,1080994217999302828),(684,1135039063399170220),(685,623994626362140554120622637228),(689,7969930299079226695815),(692,130857051734184),(694,131957436039342),(702,1139511872942481555),(710,77682782100701645718757512),(711,1139528367697461300),(712,954873081829687305),(713,8412679167448890220630),(714,9335034403677772824780),(716,2539637),(718,633901773896662856317873365173),(720,210015244632158),(721,8523522101),(723,141301472165972),(730,23690027049),(741,1720444884227989583),(748,8449626696043126374533),(755,138555311210682),(758,1548296),(760,67103352950414751847989380),(762,905324691513966727),(764,64078898182713123105374261),(773,227057674862686),(774,69826371108912),(775,572017632325533727),(781,1751936540138848260),(782,623994324093684069876196778117),(783,1622179),(784,1787965337157812228),(785,1966243),(786,32038674249289998237229062),(787,2150145892881844370977902158749700),(788,1842008532686258180),(789,101716705206406),(790,1067478469435760772),(791,972895731106177159),(792,98966516178965),(793,7969952822025031950483),(794,15839568035),(795,15369609379),(796,4169459613797343166505),(797,68916741670855888258367620),(799,14499618272979467206722),(800,3547144),(805,3514649),(806,3547417),(807,1071980961967259698),(808,1008926177124515936),(809,262470492037476332790507159556),(810,3514655),(811,3547423),(814,4169459613798484222000),(815,812187197062818173496804843588),(817,59155838735751448906827414835320078404),(819,1013431976379171014),(820,3481897),(821,153948540698697),(822,3547433),(823,122060220833942),(824,262472305979671133941301526556),(825,1783483730447679532),(826,68916741666351189589590217),(827,1819512527466643500),(828,1842030525603495980),(830,92368641007625),(832,3547445),(833,14430150840),(835,828759099802001543),(838,8523137032),(839,12101960372664677203976),(846,3547457),(850,1031448572972146821),(854,3318087),(858,13577312605488242360361),(859,53332622835732),(860,138554573062360),(862,756685010740740136),(864,14610298737421724516418),(867,138548264091780),(868,80273342496894),(869,1080944183911415920),(870,999917329072070806),(872,393254),(874,3514709),(876,17181712585),(878,17181712599),(880,1008925627771379911),(884,9445872508951536042180),(885,963850593599782998),(890,3514721),(891,1008886589873487968),(893,810728206269186100),(896,3481957),(900,999919528296767638),(901,572017632325910608),(902,119860593524862),(903,131956563361958),(904,138548934582325),(905,468418346611146760),(906,18858631262),(910,3481969),(911,29059104818),(914,124258102730887),(917,15167184935),(920,120960709206164),(921,16175079608),(922,1026930674659663941),(928,1860056473280626798),(929,7859141737249454235781),(933,107601666485343975495213154),(938,8191327264454925795460),(939,64382089111547529435299997),(940,124258102870150),(944,116011765661830),(945,12101519022650443767849),(949,1008928925903593630),(957,2292174755704676234238832587186222),(961,17248952446),(969,7859209291242790887558),(971,65289927305006452463902800),(974,126034501659974905484714052),(975,11437828101946676789269),(979,130857051938942),(980,124259243991208),(982,1585320401322975249),(983,17181614281),(986,8412688192242479177875),(990,132504440135849),(991,16980517080),(992,8818561598410118725766),(993,1017931176953036934),(994,12544240884268099248157),(995,99136086640987943144554504),(996,972895730300788883),(998,7564052382712339865754),(1000,123314344747336099095494722),(1004,4280081520999084359709),(1011,10920940906132697063462),(1016,50583239688212),(1023,3440688),(1027,8449626718586067517589),(1028,414377899525832712),(1029,71637267500358471861739718),(1030,436895897662758920),(1032,31435650392705809278074888),(1033,18791178293),(1034,1585336894333083677),(1035,65592084914379326806704292),(1036,107600485893721058859302980),(1037,16980386008),(1041,1823994134915096582),(1043,1720444884563533915),(1072,1855545175393943625),(1077,8892303531561723240583),(1082,102266997989525),(1086,132505581248678),(1090,3547447),(1091,139104395894985),(1092,53332622934036),(1093,6936804533563372576901),(1094,1540295950055694421),(1096,3416421),(1097,10920981438529343397926),(1099,436896997308620808),(1101,169330495422517),(1102,3383639),(1103,7583899665),(1104,3383607),(1105,311304),(1106,7919255572),(1107,7919280148),(1108,7919542325),(1109,7564052382712138514580),(1110,131401304367238),(1113,66498779297098099254927508),(1117,3383679),(1118,5839167541),(1119,69824827531295),(1120,7969952822025367494789),(1121,169330361147421),(1123,14496997545),(1124,977380080823631924),(1125,111229624522298881059979333),(1126,15369552038),(1128,572022030372397141),(1130,981901280825409620),(1131,2353017033360195295243216618029064),(1133,3416405),(1136,124259243991206),(1139,972895731106521238),(1141,12987016795678822875185),(1142,8302007727800893153481),(1143,810742502202318983),(1144,16980386005),(1145,828761849185280148),(1146,1139536614974136484),(1148,8302007728900404797638),(1149,1842018981268070406),(1150,9482765990501684060356),(1151,1139548157295566941),(1153,4353868502242530353234),(1155,1878047778421571637),(1156,262470492037476332793191841836),(1157,846777897163399315),(1158,959370087072440467),(1160,3449161),(1161,1153060607526084765),(1162,9335025395928627650708),(1163,881516070503235676836121051156),(1164,111225344855152483302244369),(1165,972890232944377992),(1166,3416373),(1167,34156213156237184021954608),(1171,3136315825087020564500),(1172,3022896),(1174,109960826789897),(1175,7969961829224622055559),(1176,9334881263146218266772),(1177,17181352105),(1178,9335083926778918805640),(1181,9335052421375286984858),(1182,14295834808),(1188,15101141176),(1189,1135039062862299332),(1190,905324691983769735),(1192,31435281412784490321313800),(1193,15101255864),(1195,69823015305254),(1196,2531388),(1197,522450545680990228),(1198,623994323798635252136325742724),(1199,1017935026519163058),(1200,7220825053633943386419414843031561),(1201,75564874335441879278280861),(1202,107601666485341776270606372),(1203,138555311251631),(1204,15168225391),(1208,468400752277372936),(1209,1085493419445756077),(1210,636377653089677302541762052244),(1212,1017933926403367090),(1213,15973761121),(1215,3137847),(1216,1022420481855627428),(1217,175929444237353),(1218,9298240002969432588484),(1220,5213205735017699780030608983892137),(1221,1139514621721690274),(1222,636377652609971868687901425812),(1223,1022418282630906004),(1224,12544240884268099321929),(1225,3449129),(1226,1135032463845400645),(1227,972891882211311751),(1229,69822344200230),(1230,227055460081702),(1231,1139531116677685405),(1232,131951059410985),(1233,170432825540646),(1234,1139536614974398665),(1235,1139536614974398628),(1236,3481929),(1237,2695449),(1238,27918213161),(1241,15973785798),(1242,170432825565222),(1243,1139514621251829917),(1244,508946894093975569),(1245,169330495365156),(1246,8191138083033805144206),(1247,154487222845510),(1248,95668787273862),(1250,3449113),(1251,3514711),(1254,210015244730462),(1255,393236),(1256,14430052536),(1257,1139534965237235890),(1258,3023129),(1259,101716906598567),(1260,2891836),(1261,1585329197751697481),(1262,17181630677),(1263,16980517048),(1264,21475762217),(1265,1010197459362789713817104908354),(1266,15839568036),(1267,15839568068),(1268,3547184),(1269,101166882300067),(1270,9335137994716143583432),(1271,20804714515),(1272,1585336894333083733),(1273,3514697),(1274,977399327914262568),(1275,63777849122836),(1277,15973785697),(1278,20804714579),(1280,12101519016052702871593),(1281,15368839265),(1282,126045754227898115567419430),(1283,12101573076290862874641),(1287,3407880),(1288,1017933926738911410),(1289,8412616116498780954676),(1290,990910679572709523),(1292,8117540287063797440645),(1293,257522057164172478927826354196),(1295,12544240884268099248148),(1297,4353868502242530386007),(1298,1080943081916342345),(1299,981897982156013608),(1302,131957436039345),(1303,137454323122354),(1304,111229624896099299399311440),(1306,18791079977),(1307,3514388),(1308,18790817799),(1309,34156139369260889183748144),(1311,968383331761192988),(1312,99136086627470547662479430),(1313,17248010352),(1314,122060220833993),(1315,170443093188649),(1317,76473450434678256271859860),(1318,3579051196404717658141),(1320,990910679573217413),(1321,990910679573217301),(1322,900805693085909013),(1324,2531609),(1325,20736802824),(1326,210015244697707),(1327,1080949679992774677),(1330,210015244730478),(1331,153937332477957),(1332,2150165702038093121384051967574020),(1335,130857052070089),(1336,828758550046343313),(1337,122408425186410819356295234),(1339,10920940921525859852293),(1340,118211795820694),(1342,882804490528129076),(1344,1720444884563640379),(1345,623989487689483388551901184148),(1348,53332018757661),(1351,981902380337037398),(1356,633901773564526870352671031453),(1357,3448840),(1359,3547174),(1361,633901773564598940041336864925),(1362,1531277205324726301),(1364,4259615216634865396622473753123788096901554182),(1366,188574767784023),(1367,1085468677011480712),(1368,17181712597),(1369,9224173766658688598148),(1370,8707894651362471149736),(1371,8117540287063193264261),(1375,132506319446217),(1376,564566552341255224669725327508),(1377,119688342092277903713206338),(1381,1022438075987951764),(1382,972895730502500488),(1383,9335178530960543547549),(1384,9335137994716076212392),(1385,193520556818509),(1386,999917878962176135),(1387,972895731106570390),(1388,954848888547090453),(1389,1139528917520195732),(1390,972894631594926228),(1391,19948973304261589440970756),(1392,75566313316602463133253778),(1393,16175079640),(1394,2924592),(1395,1135030815786934473),(1396,18791079953),(1397,122060220833927),(1400,124259915194503),(1401,27716730967),(1402,18777495613592522170709033767429226524),(1404,1071965575448985769),(1405,124259243729031),(1406,119687567288493311217205314),(1407,972895731106242695),(1409,21475762193),(1410,15369535652),(1411,7969952817077363474565),(1412,881448370657337264749968695332),(1413,139104396026020),(1415,16980385993),(1416,1139536614974202029),(1417,9335083949870273699973),(1418,130857253396681),(1419,1022421581635739802),(1420,111225344855152481960271920),(1421,8707894651364618895560),(1422,963883583378350217),(1423,15973761159),(1426,8781668115761466032332),(1427,69825498636336),(1428,69825498636358),(1429,99139259521503217662427209),(1430,1540401504782573638),(1431,1013429226996031622),(1432,15385039467770274086965),(1433,10920940921525658525704),(1437,1585320400853270605),(1438,1153060609606910045),(1440,13577312604388730732585),(1441,138553096519884),(1448,193528073035870),(1450,125907236200617),(1451,72844643581776435227148424),(1453,85770363379733),(1454,1076474121133744278),(1455,1008892084881104917),(1456,131407009071279),(1457,8892159402078050238597),(1458,529900603873446858035872211110),(1460,132506319184038),(1462,9445872508950126633136),(1463,6308121575647700780568141032341524),(1465,138554573062328),(1468,17181343912),(1469,522465391235596317),(1473,7919009811),(1475,69825498636373),(1478,828758550046187656),(1479,1085498916467212414),(1482,4764794887),(1485,1139540462795194525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561270 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8540d1c26f0345 0x20f402e88810a52 0x61444141d588ba 0x277c44142218ba2) (w 0x45c3c081d50442 0xf9a08bc7ed02ae 0x85c27141d580ba 0x28c51c801b0006)) (q (w 0x2bcc05286930c86 0x20a443d85cf0966 0x28e18584088007 0x25d4235861906de) (w 0x10a428385d30b86 0x216c01b873107f2 0x134c3f6884d0006 0xe4028251048e))) (q (q (w 0x40c2668aeb0d91 0x25d42358a8306de 0x10a428385d30b86 0xdc39883f902e6) (w 0x29626987ed10b6 0x157452182150a9d 0x19244fd85d30e3a 0xc4c02e805f01ea)) (q (w 0x22ca02fc4d30fda 0x5c417184f711fa 0x12bc29542178f5e 0x1be426c83b90952) (w 0x886325864d0d36 0x1bd426c83b915f9 0x208c31084e30d36 0x14411080f10172)))) (q (q (q (w 0x14943c081a30096 0x85c438843d037a 0x1ebc3df8a43042a 0x1fb40ab882910f6) (w 0x294441805f107a 0x91c12880030f36 0xe4268805022e 0x28400181170bad)) (q (w 0xe426880500c2 0x219c025c8f11105 0x142a001c84d0006 0xeb413440518a92) (w 0x60c07a405f895e 0x2861fc809280c3 0x112052c04510b5 0x39c36441178476))) (q (q (w 0xb404941bd81ca 0x15b2016c3f90062 0x5ec1d180318382 0x2bfc18788cd0a3e) (w 0xb410f86c915d6 0x45c42d845307f2 0x292016c23b0c22 0x220c11d802d13ba)) (q (w 0xa344ac823c805b 0xb43c080c302ae 0xdba001c84d0006 0x1d542258467073a) (w 0xe8c223402d87f2 0xe8c22640938a32 0x13407a40a5873e 0x5ee3928758822f))))) (q (q (q (q (w 0x85e02e826f0489 0x88624e848d0015 0x1d7a11ec30b11f1 0xff431942438136) (w 0xa142d78662848b 0x236c44889070826 0xebc57a424b8b92 0x9a6260870884a7)) (q (w 0x109a137c58b0681 0x1efa1cec3fd01ae 0x1e9c4d943e788ae 0x151c2e9441f89ee) (w 0x82c539867688db 0xd241a984a4895f 0x12ce0728786894b 0xc14271c0450fed))) (q (q (w 0x12dc259866e8a0f 0x1bec402870b094e 0x1142ae87f715f6 0x1f544fd84f705a6) (w 0xef429185290ff6 0xf44180800a8967 0x10c058810e8603 0x1ec05280930736)) (q (w 0x115c4fd84f7119a 0xe6c33a40a5860a 0x2c628c807b0692 0xf4a087c4f704ed) (w 0xf46233839906da 0x147c10c85451009 0x1a0c03681ab0e8e 0x1cac21a453b860a)))) (q (q (q (w 0x5a221ac89d133a 0x11a4517416989ee 0x151625b819a88d3 0x1b419f80fb16a1) (w 0x85410c87d50e8e 0x200422b83050a8a 0x1fcc203858f07ce 0x153e40284b71006)) (q (w 0xf4c15a82e10e8d 0x129c26580e50906 0x111c225892f0522 0xc1405280b10b7a) (w 0xf9c40084570f46 0x200c3f984070b1e 0x1fe2052c54f0f0e 0x1fcc40180a5161e))) (q (q (w 0x132c180844a814b 0xb861fc84510d9a 0x200c58785450ff1 0x1fca225c7f3100a) (w 0x120e05287f50546 0x3940ff8a510df5 0x1e8c170892f0522 0x7a40d9429187f2)) (q (w 0xd5c5cd81890aae 0x1cc426880a701c2 0xcf41e8839905ca 0x112c29d833f0412) (w 0x13e42838a4514f2 0xf9c40084510f46 0x65c34982af050a 0x23241488787096e)))))) (q (q (q (q (q (w 0x200c47887f9100a 0x2943fa87f30906 0xcec180833c81c3 0x38403687fb05c6) (w 0x65c3498b030e8e 0x1fe41488787096e 0xf9c22888f11002 0x1fd440288030f46)) (q (w 0x1fcc05288c90906 0x200a052c80309c6 0xfdc37c40e1808a 0x276c3b4820d009a) (w 0x11d424f80c1064e 0x39417b82c114a2 0x2b5433784470f0e 0x1e8c38584a7096e))) (q (q (w 0x201440187fd0fde 0x3843fb83f908a6 0x1c4a148c0a5077a 0x284a170c3bf00b2) (w 0x29a2180c2c70dd2 0x6c07a80f1009a 0x2b4c32183ad06af 0x3ec0cb84dd09b2)) (q (w 0xf745b643ad896e 0x1bb42ae874087a3 0x16dc2ed89db12f6 0xf7630185fd08ea) (w 0x1bd41ae8b3d09bd 0x14d4349869b1176 0xa1414f8297055e 0x1fea1eec3bd07ba)))) (q (q (q (w 0xef44fd851f1656 0x1dec2bf43e78fea 0xdf41f3855d1502 0x244438e86f50b96) (w 0x1a5c34c869b1176 0xabc29a81f10d26 0xa140f589b7052e 0xef43fe87ef0f46)) (q (w 0xf7429e87f511a2 0x3843fb89dd0b9a 0x112e4018805014a 0x1fec1ae85230729) (w 0xf4c25085510bfe 0xe5629e855d0ad6 0x25ec2ab84a104e5 0xd242ab445193f6))) (q (q (w 0x9fc2b688cd0907 0x2944028803072a 0x26c3a343959002 0x2c1404882f10056) (w 0xe9c2ff855708ea 0x1ec0ca85e30692 0x6ac0d481a70a6a 0xe542898067030e)) (q (w 0x1e1c4cf83bd08a2 0x17543fa88d1075a 0x17341ee87ef0ffa 0x3843fb831313ba) (w 0x112c4018805014a 0xb843a343959002 0x70c0e087a300ea 0x13f454f870480eb))))) (q (q (q (q (w 0x6ac03a897b09e6 0x1714509853d02fa 0xe542a987fb0a46 0xeb43c3880107ba) (w 0x17543fa85cd11a2 0x2014052831313ba 0x1fdc40187ef0ffa 0x124389407581c2)) (q (w 0x1d4170c1b30387 0x78c3fd8a130a46 0xf741ca81e90aa6 0x1fd42e68801077a) (w 0x3843fb89dd1006 0x1d640280a50626 0x18c423e837913b5 0x27743fa80750ed2))) (q (q (w 0x200407087f7014a 0x78e18f8a3080eb 0x3dc55282c71426 0x1bcc32688db0e3a) (w 0x11f44ed86f90dde 0x2941de83130c62 0x1334074431f8ed2 0x147c3e4804306f3)) (q (w 0x7fc1858ad7088e 0x114c40180a1084a 0x209c29941ff87f2 0x26a434e88bb0de6) (w 0xbdc19086bb0d62 0x157c0ff82c70f2e 0x12cc2e682910aba 0xc7c3fa845307f2)))) (q (q (q (w 0x20140c787fd0fde 0xef407087f71006 0x7fe4008769014a 0x197410481c3036d) (w 0x1fec509855d0a46 0xef418988cd0a3e 0x172c53441c3814a 0x1cf407884df06fa)) (q (w 0x134029864b0dea 0x97c451868b110a 0xa462e688d1077a 0x984108820d037d) (w 0x1a7444282b1055e 0x1ff43f78290863f 0x81c05981368523 0xd7413f8511040a))) (q (q (w 0x29435d873d07ce 0x173440080e10fee 0x14c0684321900a 0x27bc08b820d15be) (w 0x1a74442864d0562 0x1104221843f0642 0x1e1c148817d0386 0x1fd42e688d1075a)) (q (w 0x1ff43f784530ba2 0x3843fb8805031e 0x1d603a80a51002 0x45c106801b15bd) (w 0x193418f82b113de 0x1ff43f7869d110a 0x434400818f014a 0x6e40285cd03fe))))))) (q (q (q (q (q (q (w 0x87c5758a510569 0x3942f840d187f2 0x150a0e1c75501ce 0x2a0430385ad037e) (w 0x15741f3431f8b9a 0x844106831f02fa 0x3443fa82910182 0x137426f84a708ea)) (q (w 0x6c35d86f90e7a 0x1fbc0ff810d00ea 0x200c402818f0ffa 0x20041de80e10fee) (w 0xf441e9401b814a 0x1a3c54c40758752 0xefc26f84750602 0x1aec18987a300b2))) (q (q (w 0x89403a40c18df2 0x16432080c080eb 0x200c4cf80750e8e 0x1f141638a7c80eb) (w 0xc1a060c47d154a 0x135426c81f514e6 0x22ec37782b1055e 0x1b3c46d869d110a)) (q (w 0x1da423e80c10dae 0x23441d6878700ea 0x18444ee87f50b9a 0x1ff43f7801b0ade) (w 0x1fdc05288051006 0xbdc193401b81c2 0x1d61fc8453088e 0xef403a84a703a9)))) (q (q (q (w 0x29402e88010a52 0x3843fb801b0faa 0x264431387c680eb 0x15418987fd1426) (w 0x1fd202ac5290ff6 0x14fc02a807580ea 0x236c48889fb0ff6 0x1bbc378855d0abe)) (q (w 0x201426f891f1476 0xef400d87d50a52 0x200410a80a51002 0x18e202ac01b0faa) (w 0x85405283bd0a52 0xbfa060c01b0faa 0x14a452087c7009e 0x177c4e6404f877a))) (q (q (w 0x7fe4f486ba81a3 0x284c31f86a9009d 0x1ff43f7847708f6 0x7fc03a87fb0626) (w 0x3042ae855f13f6 0x294070880500aa 0x6c3ea8801042a 0x184400d8b78809f)) (q (w 0x1fda00dc803009e 0x1fe430980450dba 0x187200dc8030036 0x5bc286850f06ea) (w 0x156117852c809f 0x16cc51c81810305 0xc1405840758b4a 0x1abc17f8322814b))))) (q (q (q (q (w 0x146c02382268183 0x38636c84f71366 0x146428d80470c55 0x112423785c28307) (w 0x170a055c0a70156 0x10a4235802d015e 0x13dc1fc80ab084e 0x2ae2a489e6805b)) (q (w 0x7fe029804d0c41 0x111a113c55d14c9 0x2992148c45307f2 0xc145b043018b56) (w 0xd243b543078ada 0xc8627b8afa863f 0xe5606482ab0819 0x2bac33780a70581))) (q (q (w 0xc7c17943ad8522 0xf4625b84d8877f 0x114c52883ad0e61 0x8142b643d387f2) (w 0xac1bb82f087bb 0x14741968b0487cf 0xcb627b81ab035e 0x38c1a483970ab5)) (q (w 0x16fc3ab821d0f7a 0x9ac49e868312f6 0x876201895e81c7 0x96a224c40312f1) (w 0x5c60b8850d03d6 0x53c0a88b0b0f95 0x1b2a0f5c7cf02a3 0xffc4e9444b856a)))) (q (q (q (w 0x11ae25f860c88a3 0x11be06980d90895 0x12ce3ee801f0fbd 0x179a25fc36f0a15) (w 0xcf2265c27f038e 0xbf226ac2c1057e 0x196c30d803907e6 0xe602680530cb2)) (q (w 0x18fc47d83f10825 0x103a1f9c6a90d5e 0xfbc18d4395872a 0x49624981248637) (w 0x2a222cc45911d9 0x173454040a988ba 0x141e2e28b0889c7 0xbea049c30b0125))) (q (q (w 0xbe402f42fb8a5e 0xe8616683a080bf 0xf62040c61f0101 0x149c08e43d98862) (w 0x92e065824a823b 0x193a218c0cb1005 0xb7c055450b8456 0x2d540b6819c85bf)) (q (w 0x12dc385419d89ee 0x15ac0ca83388a1f 0x3d2289c97b0606 0xecc59d452f83fe) (w 0x11ec23b83568a77 0x14fe47d80f086af 0x98a2a2c0f5009a 0x13dc470427184e2)))))) (q (q (q (q (q (w 0x43e0b9810e8a93 0x144008830d0811 0x4a4532405189ee 0x35606a8a148253) (w 0xf0a204c5b513b5 0xa8434589c7094e 0x4fc04c43c39006 0x164120875d0e22)) (q (w 0x21bc07685c70092 0xddc1b580b71076 0x1094213845905d2 0x16622a83f90922) (w 0x164120c8a91095 0x192c32a812b00fe 0x2d0c342868b123a 0x130426282a10f32))) (q (q (w 0x8ac2e684a7098e 0x1fe115854280b3 0xa82095cab11095 0x200c21885c916de) (w 0xdde0ab89ba85d3 0x13dc027819d05d1 0x220c2e7852310de 0x209443b856f09da)) (q (w 0x212c4a4883b0fd6 0x1ccc43f404f90b2 0x16b4532404f809e 0x254c077804e85d3) (w 0x12543888542809f 0x16411587cf07a6 0x220c2e6826b1006 0x200c12087eb009e)))) (q (q (q (w 0x13c44185cd04d6 0x294c07840598fd6 0xf6c1e78b4307f6 0x125409f845b09d6) (w 0x150c40987111096 0x173c13588030456 0x1fac027805910b2 0x22843498b030eba)) (q (w 0x200c150868b0c96 0x16442c826b0786 0x3be44187eb009e 0x3bc26985470255) (w 0x200c02c8859117a 0x13e3f5804f04d6 0x17144c88b7b013d 0x209443b886f132a))) (q (q (w 0x21ba02cc3ef0626 0x18a417b83e5119a 0x16c42d9834704ce 0x98c2cc84b9097a) (w 0x228444e8af303f6 0x190c0be81811122 0x21dc07a88a30c8a 0x27e02e85cf104a)) (q (w 0x3be441804f06b6 0x4ae02783b5013d 0x27e165809f009d 0x21ba0fdc05d0e25) (w 0x7ec163809f1296 0x2b8c43f85290256 0x3d204fc04f01de 0x89c28d40ef8c96))))) (q (q (q (q (w 0x98c12f85ad02fa 0x13dc077868b0e76 0x224428340ef8b9e 0x14b4599815b0cca) (w 0x98c12f85b1045e 0xd7c02c412b8a4e 0x271c4c88763111a 0x1a2434588db1352)) (q (w 0x2f417c812b0d0a 0x149c03989510192 0xfbc077886f132a 0x27c22d884b00ba) (w 0x13c269882510ee 0x220c02cc3130b9e 0x27e2488b4280e7 0xec421383fb15cd))) (q (q (w 0x157417440ef88b6 0x228445d851f04c6 0xac4368869302fa 0x121c2488b430606) (w 0x20ec02782150b9a 0x64c1b2415b80b2 0x12e407684f3045e 0x147413185990722)) (q (w 0x65c44889c50e3a 0x1a640be817f1142 0x149434986950d2e 0xc2443782b10da2) (w 0x37c12886c7047e 0x56c1ce80ef016e 0x63c136845b104a 0x20ec02782150b9a)))) (q (q (q (w 0x121c04f40ef80b2 0x8f40cb84a707a6 0x21641fc82b10d26 0x116c3e7821501de) (w 0x151c558409f809e 0x27e441809f09a6 0x20ec02c868310b1 0x16604f8883127a)) (q (w 0x16f433384a70335 0x13c0c787a9060a 0x27bc5338130813f 0x1a2432486df04be) (w 0x2b409940ef87de 0x21410286c7026a 0x147418e851b0612 0x2d72042c4f7027a))) (q (q (w 0xbdc03d851902f6 0x1a94042817d0636 0x212c027818f09ee 0x682042c13d00b2) (w 0x49a041c31b0106 0x10da056c33906e6 0xab413182710b62 0x1b8c34e888507ee)) (q (w 0x5fc05682f704ce 0x171429280830302 0x19a4380808510de 0x4f41f084eb01de) (w 0x1e643ae84a7097a 0xfbc45f84ad0242 0x27c13688590476 0x209443b85cd1292)))))))) (q (q (q (q (q (q (q (w 0xc4c02c884b031e 0x13c10a856f08be 0x134c22f846d1106 0x21651a804e8107) (w 0x21204fc3f305fd 0x216041883b0c96 0x2b6449829904bd 0x115457189e110fd)) (q (w 0x1cc42c80850d36 0x13e02780831076 0x199446d8891122d 0x220a039c52709fe) (w 0x20e0278865170e 0x1d641a4800512b9 0x1d62042c4f700f6 0x13c43240ef8622))) (q (q (w 0xe0c1bf82aa8243 0x1d8c50085af00ea 0x236c44889a905fa 0x202432286490902) (w 0x174166852701ee 0xbf438f86d680eb 0x149c27e85b10b5e 0x180c29e82cd0b8a)) (q (w 0x214c03a8773053a 0x4c62e681c50fee 0xe0c1af83f10ce1 0x1d8c500840f05fa) (w 0x4c438189f30daa 0x1d43b9849910b6 0x214c40788590c26 0x101c23084d3059a)))) (q (q (q (w 0x17432041318626 0x244c14d8028826b 0x215c30a8a4b0396 0x4ec09f87510782) (w 0x1aec427849900f2 0x1dcc09a8037053a 0x2dc06580c50fee 0xb3429384f9031e)) (q (w 0xedc338402980ba 0x1d8c50083f10706 0x192446d89a905fa 0xb3407b88090c8a) (w 0x214c40784d300ba 0x4ee42c810d0052 0x57c1c1835f0555 0x1d8c50082fd081e))) (q (q (w 0x85435d86d700e6 0x215c2378033026a 0x1d4409f807909e2 0x12640e287f70276) (w 0xb3427c818f10a6 0x1ce42c80290262 0x213c03980750ee5 0x214c42c8029006e)) (q (w 0xa60e287f709f2 0x158a039c8fb0711 0x227459640798612 0x2c12098c5cf1142) (w 0x5f40ab88cd03da 0x24444c981a109fe 0xeb431d413580ba 0x4d438d413b87f2))))) (q (q (q (q (w 0xef44fd855d0d6a 0x258209ec529042a 0x1504159858303ae 0x16bc0ec415b8422) (w 0x3dc17e80530072 0x5fe1b0835682bf 0xa0a0b2c03902c9 0x125c54741938bca)) (q (w 0x13dc4b9419b8912 0x2604403825c8343 0x10ac22e82f28397 0x13242a141d7884e) (w 0x7b62e68aad0962 0x1520fdc9d913b5 0x20c42540558462 0x27743ef422790b2))) (q (q (w 0x16ac1b8422f8fba 0x27f2118c4b11206 0x18c456c4241910a 0xf443c642678036) (w 0x8e42284299909a 0xd9c4f682a88537 0x27b420542a982d2 0x14340b98ab4855b)) (q (w 0xd244c2855905e2 0x14640e0818b0622 0xace27b85690a36 0xef429488cb0f8d) (w 0xba627b897b0aba 0x28ba179c4490029 0x115c56642f98806 0x1d3c02d882c8637)))) (q (q (q (w 0x2a18ec7dd1092 0x184c42742ed85da 0x7c427435f808a 0xd9e2f2846886cb) (w 0x15f414e888b002d 0x29cc04b401784d6 0x4743248a3486e3 0xad21b9c05d023b)) (q (w 0x5ea06acab701aa 0x131411e844d0b7a 0xdc13642b58616 0x1dc400f877286ff) (w 0x20fc0e2882e8713 0x2921c8c4b310a2 0x140c19340a588ae 0xd3a0eac05d03aa))) (q (q (w 0x16f4473434f94b6 0xede4488964875b 0x1fb443881c51079 0xf062b380e2838b) (w 0xf0e01f879304d9 0xf3e24784a111a9 0x29421e8c8970f31 0xdec36442218442)) (q (w 0xf9600f808287b7 0x161c0ca43ef90b6 0x80c01e83f3867e 0xfde27b88cd0eb2) (w 0x1cd40558b8f083d 0x1c14d40ab858e 0x2ad42a884e50e1a 0x13dc0e081c70ad6)))))) (q (q (q (q (q (w 0x1d641a485168537 0x102e27b827f0ada 0x102c215c6110559 0xfbc203841f0536) (w 0x8ec0c78883038a 0x115440d804e838b 0x5fa218c3ef0537 0x1c8432689110dea)) (q (w 0x5fe00087230e36 0x174453889b90ebd 0x17ec0ab8285136e 0x13cc2db8a1b0c02) (w 0x160c2ae853d12f6 0x11d43c0817f0216 0xb3429184150fb2 0x1724115887b0fa6))) (q (q (w 0x22a2085c0cb077a 0xb1c0ab89270b4a 0x13dc06589e70a1a 0xef4494857e886f) (w 0x112429e84368893 0x42c438841f0aba 0x220c2188867107a 0x90a085c1c50fda)) (q (w 0x9fc3258207025a 0xbc4466867f06d6 0x6b40d381af1376 0x14341f3815702de) (w 0x20f420384f713ce 0x4b60e287ed0196 0x148c20a817f0b01 0x157409688710e6a)))) (q (q (q (w 0x20f41de85c910f6 0x10c443380cb0ade 0x23a085c10b0bae 0x11d430082851662) (w 0x21c439a85b7082a 0x172408589fb12f6 0x219c065883d077a 0x160a047c8830862)) (q (w 0x1cd4291841502fe 0x11242ae89fb10e2 0xef4065808f0a7a 0x20f443d843110ce) (w 0x27cc01a408f8b92 0x105427e817f0e06 0x21c439a84f30a46 0x21ec00089fb12f6))) (q (q (w 0xef42e483ef085e 0x15ea01ac0cb107a 0xb34291841502fe 0x1764178410b877a) (w 0x1ec58289a7031a 0x14c44dd838102ae 0x11dc51b869b0cfe 0x1fb4203800108f6)) (q (w 0x834104856f038a 0x21c427b8883011e 0x32c01a855d0216 0x4b643d883d0b92) (w 0xb1c34083771609 0x4b44ed84150df2 0xd42ae810b10e2 0x20f41de85c910f6))))) (q (q (q (q (w 0x279c39a40358196 0x61c170412d858e 0x26ec1c081570ada 0x28dc34d867f0a62) (w 0x11ec2b7887b0002 0x32c2e4841508ee 0x1acc595417f877a 0xa5c14f8b3115f2)) (q (w 0x21c42db8601050a 0x1e040bf89fb12f6 0x4b420a87d908ea 0x220c01a853d0af2) (w 0x7143f685c90196 0xef4047820d0412 0xa6c4334035907a 0x2da201ac3ef006a))) (q (q (w 0x5fe139808f830e 0x1e043f884750212 0x32c3e98285051a 0x2cc432280f0831b) (w 0xaa44388735031a 0x1f4c06588831486 0x1fb401a8881080e 0x220201ac83d038a)) (q (w 0x220a0c6c867027a 0x6342b38293028e 0x107c41e84070fa6 0x6c1f7842f006e) (w 0x51e2188867006a 0x2dc08588ff0829 0x147c2e282570aba 0x21c439a85b70b7e)))) (q (q (q (w 0xc840c48afb061e 0x18641de8017053a 0x20f41f7887b1102 0xd400d893304d6) (w 0x10c443381470fda 0xd400d89330f06 0x1632085c1470fda 0x6745aa802f004a)) (q (w 0x22020a3c4f71266 0x6b620f858505d2 0x159c0558a11039d 0x6b42ea8247031a) (w 0x2c140f489a90e3a 0x3dc163812d0c92 0x51c3f6805d101a 0x101c3e984f7083e))) (q (q (w 0x20f401a801b07de 0x219c085878116b6 0x276c52140ab8862 0x1bbc01b87ed1266) (w 0x2ac43887c511b6 0x219c085878108fa 0x20f401a801b0862 0x180201ac3ef085e)) (q (w 0x2ae23a83ab1016 0x226c26c84dd050a 0x1914326891d0df2 0x186422384a71026) (w 0x1e0c05285b70b7a 0x6c2698305080e 0xfbc01a8457118e 0xfbc01a84570ba6))))))) (q (q (q (q (q (q (w 0x219c5878882814b 0x1fb2052c035014a 0x2744218886706fe 0xfbc01a842f014a) (w 0xcb40c383f2814b 0x175c00c810b8a92 0xc14052841f0ba6 0xd61f7803508ae)) (q (w 0x6cc28f8b571459 0xa140c48afb162e 0x2dc3e4895b09aa 0xa9c23384710e62) (w 0xb941cc81bd0e1a 0x1f4c18d814b067e 0x231c00d85c70456 0xc11f887108ba))) (q (q (w 0xd44268a79148a 0x119c38640a5860a 0x1f241d1842715ba 0x1ac0d586c90a3e) (w 0xfe418280a500ca 0x213422e893d148a 0xdb419c40a5806a 0x114441412d85ba)) (q (w 0x2940d7c85b035b 0xd4426845d118e 0x6f61ce826c814b 0x71602b82130391) (w 0x2940de85f71105 0x21343d7893d08ba 0x35c12d41bd806a 0x29415141e9846a)))) (q (q (q (w 0x213400181bd03d2 0x18c36441bd806a 0x57450d406380d2 0x27545a0415d8456) (w 0x93c300853d01e2 0x109c05b815d0036 0x14942db84f30916 0xb1c03d83fb0c32)) (q (w 0xf2c1eb83e11102 0x1e4435833d0756 0x24f43d7845d0612 0x2134001823f10e2) (w 0x57605287ed006a 0xf5c1f0833b0c31 0x1354172834107c6 0x11743d787d302ba))) (q (q (w 0x5760de8035109a 0x90e21680df04d9 0xdb4386833b1105 0xc2418184d50486) (w 0xa5e3e98341067a 0x147c0be805712e1 0x290c1f585250736 0xc11f8871110e)) (q (w 0xcfc16e87ed0426 0xa5c17284d50612 0x6f43d7893d014a 0xd4426845d0fa6) (w 0x15e441815d0ebe 0x213402b8b0f00b1 0xccc1e34057806a 0xb0a02cc45d09d2))))) (q (q (q (q (w 0x12ac12185bd06f6 0x1b220aec45d127a 0x147c214803d0042 0xfac289839b0b7a) (w 0x5741b68883110e 0xcc419a805910ce 0x213422e87af0fa6 0x6f402b8063006a)) (q (w 0xa140e24021814a 0x1704136805984b6 0x1f4c19c83c30852 0x213422e893d0006) (w 0x1d7c05287ed006a 0x840de805700c6 0xc211805882bb 0x24f4052826d0fda))) (q (q (w 0x18c3af837b0b7e 0x21340ae82e50d92 0x16602b81bd006a 0x1494433853d1231) (w 0x220c5218b0f0c02 0x93c07686490e3a 0x16dc02c83b1016e 0xb94364837b04da)) (q (w 0x1d7c109802102ba 0x6f402b804900c6 0x8fc43880a50fda 0x213400187af127a) (w 0xe3c3e34021806a 0x20f402e8881031a 0x174a02bc8670042 0x15c02cc56f1486)))) (q (q (q (w 0x17407b86491352 0x18e05b8021107a 0x216c1e984a70d6d 0x220c5218105077a) (w 0x1fb446385d30036 0x1f4c05b842100c6 0x8441e8035109a 0x6ca031c867058e)) (q (w 0xbac161818906f6 0x142c30c8589171e 0xff41fd801b008a 0x231c2e983ed0b7a) (w 0x216c00187d3084e 0xd442680630e62 0x8941ef81c8808b 0x5f403040a58412))) (q (q (w 0x1860dc81b10092 0xf6a0aec23b0359 0x77c29a418d804a 0x8d40c681b50372) (w 0x263c12c825d0466 0xc2e8815d0036 0x24cc0d6418d806a 0x1fb4022818d037b)) (q (w 0x2134031873110b6 0x1cc40d74045806a 0x63601a884d00c6 0x1704046c08d04b5) (w 0x3d4325869b084e 0xc010883d00ba 0x2220d7c035109a 0x280415783d9050a)))))) (q (q (q (q (q (w 0x2284163836f10e2 0x192c34d86491352 0x17407a8643086a 0x179451740898aca) (w 0x75c0d081cf0466 0x159c0028089069a 0x63c3e9897b0f82 0x216c0018021107a)) (q (w 0x21340d784170e62 0x16fc0464089806a 0x3d4325869b0112 0xc010883d00ba) (w 0x19244d48057006a 0x1140c6805d01ea 0x8441e886700c6 0x41c4414045858e))) (q (q (w 0xd4025884c80af 0x8f45604045808a 0xde4148404b890e 0x2b04031c30b15ae) (w 0x1c02586190916 0x84211863b000a 0x2134022841d0832 0x231c0d6404b806a)) (q (w 0x2134022841d0113 0x12c42d8057006a 0x12e01a884d0042 0x13dc28685f31105) (w 0x11401a80030096 0x2134022841d0ba6 0x11420e8059006a 0x1432022c035109a)))) (q (q (q (w 0x114c212404b8b0a 0x63c02b405987f2 0x216c0de87ec811b 0x23401a884d13ba) (w 0x8442689dd10b6 0xd40018045160a 0x11d405b8888811b 0x1642708867094e)) (q (w 0x213402280a1011a 0x843e9813b006a 0x114c0228003160a 0xd5209dc035109a) (w 0xc58288710b8e 0x37c00d80db0f02 0x213402280a10276 0x22442d40a1806a))) (q (q (w 0x2c1442680570142 0x216c01a8003008a 0x15a044c0210142 0x28442d884d0042) (w 0xd40018045160a 0x8cc111806080af 0x6240d840618452 0xa1406b86c9014a)) (q (w 0x18412a82590e86 0x11e429940618fa6 0x193434d86f913b6 0x1e0405b80f10c96) (w 0x220430c843d131a 0x57402f801b00c2 0x8441e887b0002 0x173c0018045160a))))) (q (q (q (q (w 0x116c433808d0ba2 0x216c01a884d0112 0xcfa001c0570142 0xd628f802185b6) (w 0x1940c48045867a 0x72a02bc0d50612 0x25fc150406182da 0x111c25385a10113)) (q (w 0x28645d8a64811b 0x28ba052c55d0119 0x103206dc5e3046e 0x146a09dc73d0602) (w 0x57629a81cf0a12 0x1a1444288db0275 0x147a09dc5c9136a 0x2961828457014a))) (q (q (w 0xfda0c6c3651081 0x174c27b856904fe 0x98c02a825e835b 0x15b42b440558002) (w 0x21020d8c1c1035f 0x2c620dec107003e 0x157c0ed890908ca 0x166c2d485dd0ac2)) (q (w 0x406886090b42 0x15ac20541c58b9a 0x76e2c2861883af 0x147a0efc37b132d) (w 0xeb43d44223878a 0x39418f422588ae 0x2b440184229888e 0xb343ee4031956a)))) (q (q (q (w 0xf34001423d8fb6 0x65c10a811a84ab 0x184c08dc03710c6 0x10bc00187bf0ba6) (w 0x16f422384a70032 0x96618288c70f52 0x3ec26c80ab09b9 0x184c14e82590fc2)) (q (w 0x16dc00c80030ba6 0x1ea42de8447094e 0x1d9a055c305118e 0x1f843f187dd01fa) (w 0x111c25380ab0236 0x643d483050b7a 0x174c30988c7085e 0x23aa055c0030f7e))) (q (q (w 0x2c9c2d380fd81f6 0x46e00f84b1065e 0x112c2f0823505f1 0x26940fc856b0b2a) (w 0x13dc4fd86a5035a 0x2ac0c687bf118e 0xda0d6c5d30c26 0x12cc0c681ad0236)) (q (w 0x231c30980030156 0x6c11380ab8ba6 0x6b61fb89b28237 0x2ac0fcc0370fd5) (w 0x4844638019085e 0x2ae00d80ab0236 0x190a08dc2bd0da1 0x2c3c02740a18142))))))))) (q (q (q (q (q (q (q (q (w 0x4841e8885884b3 0x2c24d861884b7 0x231c16187590606 0xff41fd85bd0ba6) (w 0xdec19e425d8c46 0x161c59242978612 0x2c1ac429b87aa 0x22b44de825a8017)) (q (w 0x1b1c02480690286 0x484075897b0ace 0xa6c1a0800b093a 0xbdc18187bf099e) (w 0x106414b875904ba 0x16f41fd83f907fa 0x1f4a034c5d3118e 0x3ae37b86eb1652))) (q (q (w 0xbdc21482450f26 0xbdc07582c084b7 0x164c594800281d7 0x542458121118e) (w 0x96c16e82e301d6 0xbdc18183050612 0x48212dc0691182 0x1664280425d8916)) (q (w 0x1a4c34a88a11122 0x85429281570562 0x221c2fb886303d2 0x13cc16385d3094a) (w 0x5412d800d0eb2 0x1f84171885d04ba 0x7a612282dd118e 0x7a60f4849f0241)))) (q (q (q (w 0x3440e8857705f5 0x1b4404581f1029a 0x5f44e0873d09b6 0xc28f888501f6) (w 0x541c083a30446 0x39425384670f0a 0xdc3ef8225148a 0xb740068475118e)) (q (w 0x8c2045c24505c6 0x39600180d18b9e 0x394045414d88ea 0x22e12d847503d2) (w 0x119c28f80210635 0x8945228aff0076 0x6b401b87df0d7a 0x53446085d3118e))) (q (q (w 0x964045825b00d2 0x46a010c01b0156 0xf241cd851f02fa 0x5361b680110796) (w 0x127c3c8814316b9 0x1574001861908d6 0x89428f81e7109e 0xec01e80110426)) (q (w 0x1e419f82dd0ea6 0x9743f0814d0672 0x96c04580210dee 0x174c46380691182) (w 0x8612c80ab0036 0x13f40be859f1335 0x1a542b688910a3e 0x14f42ab82b10382))))) (q (q (q (q (w 0x180410a852509e6 0x221c2f0886300f6 0x2174184812110ce 0xb1c17182bf049e) (w 0xfec19988c1084e 0x1eec1ce8353069a 0x1a646387e10bae 0x2bfc02c803b0069)) (q (w 0x11201ac3f9044a 0x1e42021c03b0086 0x26844de800308d6 0x79c2b583a70286) (w 0x37400880790746 0x109421382dd05b6 0x147428f85bd0aba 0x231c01a884f0fc2))) (q (q (w 0x46a01ac0690086 0x246c00883c903ba 0xd40be803d067e 0x230201ac069118e) (w 0xd43ac86f70b7a 0x90a01ac39d118e 0xc2401a404385ca 0x175c021839d0dee)) (q (w 0xc540014035918e 0x3c4034c643008b 0x1462045c0b700f3 0x10b42de83fb05b6) (w 0x22c01b4143884e 0x1cf432b81128117 0x1a4c2d084db055e 0xc0cb855d01f6)))) (q (q (q (w 0x2bfc25387850a3e 0x1f7c1fc8a45125e 0x8fc045876700f2 0x50c05b825101ba) (w 0x22e2eb88c70756 0x1f7a07dc32f0005 0x3ec01b407980f2 0x147c2ae88c700f2)) (q (w 0xec01e80b7044a 0x22c054833f0762 0xe742908035118e 0xd646385d70086) (w 0xd4182830901d5 0x964010839d0086 0x6c46385d70156 0x161431a80368043))) (q (q (w 0x174c0a2851b085e 0xb1422582c100ce 0xd646386f70d7a 0x217402e852712a1) (w 0xf63f08831109e 0xb1c177839f12f6 0x16f41fc842d0622 0xd450c80df07da)) (q (w 0xd61ce88c705ee 0xd446387611431 0xe7446380350a42 0x18bc1df8058806b) (w 0x14021c3f90522 0x213c0de812080f3 0x28d441d408b918e 0x2a600183150c86)))))) (q (q (q (q (q (w 0x1fac4638593020e 0x2ae4638593020e 0xd400280430116 0x14342f481da8087) (w 0x109c1248251145e 0x22e27b85d70ba6 0x44e2b2836f00a1 0x50e2e0841b0985)) (q (w 0x53621682511609 0x186414a81430c01 0x53420d8171039e 0x16e42e083fb0226) (w 0x26cc466818b0116 0x175c2e9804309ee 0x532007c035001e 0xf2021c5d706de))) (q (q (w 0xfec02182c70156 0xbdc01a830f061a 0xf646383ed001e 0x20c442789bf05a9) (w 0x10b405b80ab0fc2 0xfb41fd8043007a 0xc3c18682f7118e 0x280201ec035001e)) (q (w 0x20c442e82d51356 0xbdc46380ab0fc2 0xb1c01a800f061e 0xf421380b7084a) (w 0x13dc045851a8087 0x3c023803d0086 0x4fc08d400f806a 0x134c4788120806b)))) (q (q (q (w 0xc3c28f400f801e 0x3a021c55d007b 0x482007c01b0042 0x1f2023c4d30926) (w 0x22e04e809903c2 0x1d6c57481310c85 0xe3204ec83910ae 0x164c42740ab8022)) (q (w 0x484204887e8263 0x273a09fc7eb1076 0x3b20a1c7e90576 0x2dc0a1892d0e2a) (w 0x1401d863b004e 0xe94266814101d2 0xa4400184a70732 0x2ac1fc830b15ae))) (q (q (w 0x41c245849b0262 0x11c23a87b5027e 0x91c5174027918e 0x17cc4f3850d0832) (w 0x174c30c84f70bd6 0xd9a013c047004e 0x279425f81cf048e 0x13dc2b385850c6a)) (q (w 0x27ec09040ed8342 0x7e209fc4a501da 0x4fc090814181a2 0x9c3df85d30006) (w 0x3c02384750bae 0x9e00d88c70042 0x48400188c70281 0x3e4517413f88ea))))) (q (q (q (q (w 0x1bdc0e3823507fa 0x19442b28b1f0ad2 0x3b207cc4f7021e 0x4fc07c89fb0aca) (w 0x11c46385d30bae 0x3e602e82d081db 0x123424e80ed0d71 0x3c0238027093e)) (q (w 0x10bc0fc400f8036 0x260c2aa81c4804f 0x27cc34e88bb0e42 0x85400086bb0d62) (w 0x6042d881a4808f 0x1cc27e85dd08c6 0x1d8c500857104a6 0xb3400080c5008e))) (q (q (w 0x157c4d688910b8a 0xfc40a4867081db 0x157c076841300ea 0x236c2e282cd0002) (w 0x4aa076c9ad1122 0x1cf406480bd110a 0x17741f8860705fa 0x32602e85cd0002)) (q (w 0x402382530ec5 0x1d2023c9ad1122 0x3240238075818a 0x21744d688db01da) (w 0x217c3f0883110c6 0x56c0b240479082 0x236c44883a10e3a 0x1bcc00e88110d3a)))) (q (q (q (w 0x17141de86f90dde 0x1f743f4823d13b6 0x1aea00ec7e10fb6 0x17343b188d70482) (w 0x32602e85c5059a 0xe54056c1810159 0x2ccc53b805481db 0x173436b88850cda)) (q (w 0xebc076821500ba 0x171410a80c9076a 0x217c4188863059a 0x400e80371082) (w 0x1f8a00ec42f0036 0x1ca02ac85d006e 0x28040c08073875e 0x26a407987e70ec6))) (q (q (w 0x1b5c369864d0cda 0x85402e82cd0002 0x212408e88428193 0x20b2076c05d07ca) (w 0x482076c0ed07ca 0x43e269882f045a 0x283a055c0150155 0xfa44ae411d80ba)) (q (w 0x20a095c4f70566 0x4fe3ee87df0966 0x5064178b871059 0x4c6098813d10ad) (w 0x7c076813d1091 0x63400181410262 0x84007813f0d72 0x2122076c01b118e))))))) (q (q (q (q (q (q (w 0x206c11340f981f2 0x20c2076c00f01da 0x231c3ed8037021e 0x4c60bd844c821f) (w 0x4fe0b982ed1609 0x19244d48a250645 0x16c3a9414181ea 0x19f40a087e110c6)) (q (w 0x259c26585688283 0x1d5411a8401145e 0x188c134813f0896 0x13dc57888c7056a) (w 0x179c0e385688287 0x8d41a68a2f0996 0x21427b844b12ba 0xd340d885588293))) (q (q (w 0x5240b9813f0a1a 0xad45788143088a 0x231c27b8619010a 0x148c3f141438ba6) (w 0x4820a4c38f0fd2 0x3b40a18027804e 0x6c4638021001e 0x1b042af870a8287)) (q (w 0x2f45c1414d9586 0x534000871303fe 0x8f423d8477077a 0xdc3f287dd0fd2) (w 0x40a4801d008e 0x6c21780550b9a 0x231c0078021021e 0x174c30980ed085e)))) (q (q (q (w 0x760a180030036 0x299c51c837d0ca5 0x271437a84b513de 0x1a5c34d860d1142) (w 0x2344158855d0d26 0x20b4418821513f6 0x441a87db1072 0x83c25740bd8b9a)) (q (w 0x1a6c27185a10562 0x4321864b1176 0x2fa0a4ca35021f 0xac4157820b09c6) (w 0x1bb4526869d1176 0x52429d82c90df2 0x4f42ae88731092 0x184c00e80bd13f6))) (q (q (w 0x231c010800f0ba6 0x2fe0a180030036 0x14a410a81350ffd 0x2fc0a6c863026b) (w 0x174c309801d017a 0x6c4638021001e 0x50205fc1430006 0xb1c1f380250136)) (q (w 0x64451682070a7a 0xc2c13f850d160a 0x4c40b98b1305ee 0x143c25387850386) (w 0xef44fd855d0e16 0x188c05f87e90fc2 0x7405e84f701da 0x174c0a186130006))))) (q (q (q (q (w 0x6c4638021001e 0x3c0138226803b 0x6c00e88c70f7e 0x1e143ca8148804f) (w 0x70c1ad878b017f 0x27940a7817305e2 0x12dc2ae858513ce 0x174c00188c713f6)) (q (w 0x3b63df8121094e 0x291a098c7bf0241 0x183439e88850c9a 0x27ec2ae87eb0b42) (w 0x231c3df80ed0262 0x1efc01382270006 0x6c010800f003a 0x9ac1568120801f))) (q (q (w 0x118400d87330c2e 0x13dc0e6401d801e 0x28bc26580848043 0xd342028021048e) (w 0x9ac3e0800d0256 0x934301402789ee 0x2164d38551092e 0x17fc2b585e10b29)) (q (w 0x17bc57040cf819e 0x91c12680cf0912 0x2141788b0513ce 0x3400280271622) (w 0x9ac0a284f70f82 0x139c045811a804f 0x14a4417408b8932 0x268404e843912e2)))) (q (q (q (w 0xd403e809b125a 0xd404580e0806b 0x2c44259818300de 0x8040be82f7010a) (w 0x2cbc1cb85690a36 0xacc4d984f7163e 0x3c23085d1004e 0x1d4201ac01b04d6)) (q (w 0x7c42b882f00b6 0xf9c012809b063a 0x1434582853d058e 0x8041cb803502e6) (w 0x146c0c184b3165e 0xacc4d98b1f0ad2 0x6c13585d1004e 0x9e007846109ee))) (q (q (w 0x175401ac6130241 0x3c230801d004e 0x213c0c68082803b 0x7422f8841004f) (w 0x10ac0a6401d801e 0x51c41887e10242 0x6c00e845508ae 0x1e7c207401d801e)) (q (w 0xc0ab85cd008e 0x221433688db09fe 0xb3421786bb0d66 0xa7443182150a46) (w 0x20c43f080750eea 0x217442f884108ae 0x6c0078455003a 0x16e29180c8808f)))))) (q (q (q (q (q (w 0xed402d80ad013d 0x11c50087630706 0x10bc00087e1042a 0x210416685c510be) (w 0x217422b883110c6 0x11e00e800f08aa 0x1154418804d1729 0x3ca02dc00f08ae)) (q (w 0x2992037c32900e6 0x7642d484f312d2 0x1cf403780530072 0x1a2c44288910c96) (w 0x1714000825f0d0a 0x10bc17b8523059a 0x98c4bf8a648073 0x1ce2e685b30b56))) (q (q (w 0x104c05b893116bd 0x147c2df855d00e6 0x171401c817d0a3a 0x63c22b8831059a) (w 0xbdc00d800304d6 0x3c22a886300b6 0x1bc2d68aa88073 0x27bc000825f04c6)) (q (w 0x221432688bb0b9a 0x10bc01c86d70d9e 0x115c4188523059a 0x218c02d8003031e) (w 0x57a01cc00f08aa 0x193416685c516be 0x1acc44888db0d76 0x13cc40c898080b7)))) (q (q (q (w 0x16c14e801715f6 0x171400086b31122 0x11544188523059a 0x9ac0c7800f08ae) (w 0x13cc40c405b8036 0x1be0c48afb036a 0xabc4f784bb09dd 0x1a74442864d0562)) (q (w 0x2d7c3ba82fd0dae 0x2b9203ec85f0002 0x5c343806f0412 0xed41d782ab00fa) (w 0x29041dd8049009a 0x281c01c8753064a 0x9ac00185cd00b6 0x6c4318523008e))) (q (q (w 0x210416685c510be 0x115442e84571062 0x47201cc01d001e 0x16dc2fe853d0f3a) (w 0x1594040851908ea 0x66448986510dc2 0x149c03a8775053a 0x277c308826b0fc2)) (q (w 0xb3442f801b0072 0x217422b88311082 0xe60078455003a 0x482023c1230a3d) (w 0x9e01380398072 0x20bc01489330fbd 0x6c0908613003e 0x2142014c00f08be))))) (q (q (q (q (w 0x74013802907ca 0x49421d401d8072 0x48421c85650ace 0x20fc3d9801b0c2e) (w 0x210422f882d00ba 0x117c41680f9001e 0x24ca013c00f1082 0x210401387dd006a)) (q (w 0x7600d8039003a 0x5b40dd8275102d 0x13dc0d0806116aa 0x9ac2198106804f) (w 0x218c09089df0c22 0x114c427845d0036 0xa6007801d08b6 0x9ac3f08135020d))) (q (q (w 0x213c22e88310036 0x3c00e845b08a6 0xa140e540358052 0x8540d181c902ae) (w 0x1f84083805d0a52 0x114c427845d1062 0x116c00d80350052 0x262201cc00f003a)) (q (w 0x624387404d89ee 0x37c06b89810896 0x16e53880771316 0x86c4e780b700ed) (w 0x167c1db40618412 0x150c56584f30d2a 0xa142fb85c3055e 0xff406b890d051e)))) (q (q (q (w 0x184343844b046a 0x148c02d815702d6 0x227c3a9804d033e 0x6c01a80391266) (w 0x117441887bb080e 0x116c229884f0b9e 0xa42b7800f003a 0xd42b78b72806b)) (q (w 0xa4007801d08b6 0xd413582d6806b 0x116c22e80290ade 0x76007801b003a) (w 0x114014c6430cd5 0x10bc2308185006b 0xc4c00e84d3001e 0x11400e40398036))) (q (q (w 0x17440bc8034808b 0x10bc230801b0072 0xc4c00e84d3001e 0x5e42e88184806b) (w 0x186401383c08073 0x24cc0a981450382 0x118401c80dd04d6 0xc4c00e84d3085e)) (q (w 0x9e01a801b001e 0xfec11982810325 0x159c0898293039e 0x13dc0d089fb0f82) (w 0x6c22987b70b26 0x181201ac01d001e 0x4e433e80f70726 0x22ac25384d1016e)))))))) (q (q (q (q (q (w 0xa0422785db0f9a 0xa4c2ae85cd0b86 0x2844051801100a2 0x6c0d081cf0466) (w 0xc3c0bd89fb0ace 0x74269800f08c2 0x1a3202dc4f70626 0x18608c80990cfa)) (q (w 0x165c104860f017d 0xa0c03082570ba2 0x10402d85b912c6 0xdd41b5835b02fa) (w 0xdec00888cd07ce 0x1574051830f00a2 0x11841198a110526 0x134c0078027006a))) (q (q (w 0x6c0d081cf0626 0x13dc00e89fb0ace 0xb0414080b48083 0x1043ac843f0886) (w 0x73c1198a11027e 0x28c00d81a109ee 0x3c013803508c2 0x27ec2b3831309a6)) (q (w 0xbc45824041803a 0x104004814f0c6e 0x7e41898027006a 0x26013801d0036) (w 0x1063228a050c85 0x74c0fa8261037d 0xda445d82b1055e 0x1bbc376869d110a)))) (q (q (q (w 0xd1c29d83b30df2 0x17f429e80410a8a 0x14640be84750b6e 0x1b842b2887d0102) (w 0x23442e2823d0702 0x1f8c1178a270fca 0xa740cc8913006e 0x1184004842b0c22)) (q (w 0x3c00d8001006a 0x434189801d09a6 0x6fa004c5cd004e 0x834108857509c6) (w 0x1a7448882b10cbe 0xd1c37c86f10592 0x15144ed81fb0d5e 0x1734468800106ae))) (q (q (w 0x242201ac5cb077a 0x14ec106821104e2 0x1a6c37c82b1055e 0x172c01a864b0c9a) (w 0x234400088a11176 0x278c26e40358b9a 0x190c37685450a76 0x1fa446883bd006a)) (q (w 0x173400087e50fba 0x151451c80c08083 0x1be4378864d1222 0xd0c29d83b30592) (w 0x157443988490292 0xdc02e89fb027a 0x7400d80010082 0x3c00d80390083))))) (w 0x51821a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,126),(4,72844791151220474990108724),(5,8043730788922128744582),(7,1769524),(8,119860593524871),(10,119860593524883),(11,76472491005821442231156849),(12,125908511432872),(13,1474612),(14,786484),(15,16979255381),(16,15369609380),(17,828759099802173573),(19,86317501849652),(20,226516308131913),(22,567042734651289897722386210948),(23,636377653200402804079133630633),(24,5132041436397724013013412529733800),(26,68623971428222434692574317189968330780),(27,1026920227353051177),(28,1139530017032020125),(30,130856313471111),(32,594275298124100120500823818268),(33,118208641163375),(34,27716673588),(35,15973531656),(37,9482711952803915120804),(38,636377653200362270581901926569),(39,2064609),(40,626470201626392440582106062900),(42,8412724203445163950166),(43,544759511712689135321053634673),(44,120960709206212),(47,53332153065545),(49,65289927318523853784891526),(51,13356032097),(52,18858385495),(56,12101573063096723341353),(57,8523726931),(60,4624944053269070747658606532411527),(61,131956563624134),(63,7919337525),(64,9445872508950931882172),(67,29059178549),(68,25703735349),(70,65289927305006452464009269),(71,132506319184041),(72,62128917282833),(73,1017932277471658191),(74,1134992874514653269),(75,1819630178902294581),(80,154489907527790),(81,132506520838351),(82,7933045818128914702389),(84,1135017063770415145),(85,131956026753228),(88,72543961910107639308165318),(89,12081062043),(94,594280438125251687577151332424),(102,522479682739085332),(104,69825498677335),(106,66498890031621679220834417),(109,1139536613900509331),(113,343044673677457042470742916329455033229409),(114,6510313559),(117,8265105224753342365828),(119,8338892204900095426694),(125,7382769751),(126,4685981962509524647985),(127,124809201172684),(128,572010483016966175),(129,968373436358566035),(130,139100301221941),(131,9335079439123485098071),(132,77380587593326032367927453),(133,5213171072696230845487642232430761),(135,84931724796376661386428457),(136,127243796423462813197254700),(138,175928101806101),(139,18791079943),(143,1139548706112372898),(144,2064480),(147,68916741666351189388239046),(148,69827176546364),(150,8154433775210881163462),(157,38387453470838591924379686),(158,1031386443584970793),(163,8449577176240515096745),(164,38387453533895584314368041),(165,118211258949768),(168,16980418723),(169,6789217066326523355284),(172,51682885550100),(174,68311171771734023971553416),(176,1387164214124494893),(177,11363649242107861958661),(180,139103590260905),(186,810742502202318980),(187,69826572460119),(189,124258102870167),(191,77380587593326033307558057),(202,131957436063918),(203,27717001310),(204,1139543210634682525),(205,9335065932723589333078),(206,8449563658843288051844),(208,132506520559789),(215,1080988169208709288),(221,8892348559309915103394),(225,8191327264454925869188),(231,102266259734690),(234,534855084482189503725503586345),(235,5132043913184496885427392197591208),(239,1017932277001822343),(241,7464493769923341982349129410977801),(242,9445872502354264948909),(245,1876131),(246,69825498636348),(247,153935184723973),(253,508960090381426748),(255,1787969188669833225),(267,454903698095939622),(270,1017935026518900883),(271,1139529467276009619),(272,7969952822025702842501),(275,16913187028),(276,554662427527155373460327424147),(284,102266662445202),(286,7822320299544079278120),(287,125908377215140),(293,8458398706495535807934371929292853),(298,6510272565),(307,116560313417749),(311,77682376308355324911845512),(313,1153060608063275196),(315,1031448573777313925),(319,131957435981998),(320,124258908332187),(332,12987462677880455790676),(336,20804788277),(338,16040583354),(339,1564830),(340,633901773564567410447979192482),(342,77380587593330982720700584),(347,30225949719762040749342724),(348,1067478468093321348),(351,887298196832829572),(354,124804368744580),(359,564555066070058200467288162436),(361,125908376952965),(364,1017931176953036937),(367,132506520756425),(371,125907571646597),(377,8338856175002692501651),(378,1026937276964839556),(382,12544240880419607224340),(383,1468220762757849094),(387,8855513641600037798089),(392,963883583378350214),(394,227057674756183),(396,27717001269),(397,118210990473352),(400,125908511170695),(403,468418346611163144),(406,1031434828002959497),(413,1139531116745236676),(421,923326993851793540),(423,3726481021160122384392),(424,932334193106534532),(426,7785062429),(427,693278462113119973416117018690),(430,1720513057505927286),(431,1157564206817902688),(432,106397573658627413702680644),(439,1031444175731146949),(440,6490685544094578573011241157541941),(441,508962289740226601),(446,1585329197751640141),(450,270245117116448776),(451,1139543212245557345),(452,1139528367697264668),(456,626466576546281789593043517493),(458,6896306499370610955911932102082566),(468,1085485721589112977),(476,1585329197751574557),(487,9335047913376740253780),(489,999920077985456290),(494,131957436039359),(499,116561655931021),(506,6936804533563708219540),(519,1531274456545656852),(533,9335137994715539505320),(540,15972622344),(549,131951194325124),(552,1139534965237276850),(567,1080963426908545158),(577,1080994217999327404),(593,1387155418031472676),(597,990909030104375492),(607,8707894651365021622478),(618,65289410579971019784634500),(625,210015244632123),(626,5132016674573996467982646822371460),(634,15384967400829514850324),(637,954821951384952861),(642,262471399174598936929398964252),(647,572017632325795871),(648,75566682269498885455364246),(650,999917328065151126),(661,792315781208162599688567537693),(663,1788082988593463314),(666,102266125492391),(667,170435510526005),(668,1396246741536202805),(671,1842126184927215622),(677,1085493419445690537),(683,1080994217999302828),(694,131957436039342),(702,1139511872942481555),(712,954873081829687305),(713,8412679167448890220630),(714,9335034403677772824780),(718,633901773896662856317873365173),(720,210015244632158),(721,8523522101),(723,141301472165972),(741,1720444884227989583),(748,8449626696043126374533),(758,1548296),(762,905324691513966727),(764,64078898182713123105374261),(773,227057674862686),(774,69826371108912),(783,1622179),(784,1787965337157812228),(785,1966243),(786,32038674249289998237229062),(788,1842008532686258180),(789,101716705206406),(790,1067478469435760772),(797,68916741670855888258367620),(805,3514649),(806,3547417),(814,4169459613798484222000),(815,812187197062818173496804843588),(825,1783483730447679532),(828,1842030525603495980),(830,92368641007625),(832,3547445),(846,3547457),(854,3318087),(864,14610298737421724516418),(867,138548264091780),(880,1008925627771379911),(885,963850593599782998),(890,3514721),(891,1008886589873487968),(901,572017632325910608),(903,131956563361958),(904,138548934582325),(905,468418346611146760),(910,3481969),(920,120960709206164),(933,107601666485343975495213154),(982,1585320401322975249),(990,132504440135849),(991,16980517080),(993,1017931176953036934),(1000,123314344747336099095494722),(1016,50583239688212),(1030,436895897662758920),(1032,31435650392705809278074888),(1034,1585336894333083677),(1037,16980386008),(1043,1720444884563533915),(1072,1855545175393943625),(1082,102266997989525),(1086,132505581248678),(1090,3547447),(1093,6936804533563372576901),(1101,169330495422517),(1104,3383607),(1105,311304),(1106,7919255572),(1107,7919280148),(1108,7919542325),(1117,3383679),(1121,169330361147421),(1126,15369552038),(1130,981901280825409620),(1133,3416405),(1136,124259243991206),(1139,972895731106521238),(1143,810742502202318983),(1145,828761849185280148),(1146,1139536614974136484),(1156,262470492037476332793191841836),(1157,846777897163399315),(1161,1153060607526084765),(1162,9335025395928627650708),(1166,3416373),(1176,9334881263146218266772),(1177,17181352105),(1178,9335083926778918805640),(1181,9335052421375286984858),(1182,14295834808),(1190,905324691983769735),(1195,69823015305254),(1197,522450545680990228),(1213,15973761121),(1216,1022420481855627428),(1221,1139514621721690274),(1223,1022418282630906004),(1229,69822344200230),(1231,1139531116677685405),(1233,170432825540646),(1234,1139536614974398665),(1236,3481929),(1241,15973785798),(1242,170432825565222),(1245,169330495365156),(1248,95668787273862),(1250,3449113),(1255,393236),(1256,14430052536),(1259,101716906598567),(1261,1585329197751697481),(1263,16980517048),(1267,15839568068),(1269,101166882300067),(1270,9335137994716143583432),(1271,20804714515),(1272,1585336894333083733),(1274,977399327914262568),(1275,63777849122836),(1277,15973785697),(1281,15368839265),(1288,1017933926738911410),(1295,12544240884268099248148),(1297,4353868502242530386007),(1299,981897982156013608),(1302,131957436039345),(1303,137454323122354),(1306,18791079977),(1308,18790817799),(1311,968383331761192988),(1314,122060220833993),(1320,990910679573217413),(1322,900805693085909013),(1324,2531609),(1326,210015244697707),(1327,1080949679992774677),(1330,210015244730478),(1331,153937332477957),(1335,130857052070089),(1348,53332018757661),(1351,981902380337037398),(1357,3448840),(1361,633901773564598940041336864925),(1367,1085468677011480712),(1369,9224173766658688598148),(1370,8707894651362471149736),(1371,8117540287063193264261),(1375,132506319446217),(1383,9335178530960543547549),(1389,1139528917520195732),(1390,972894631594926228),(1401,27716730967),(1405,124259243729031),(1407,972895731106242695),(1410,15369535652),(1411,7969952817077363474565),(1418,130857253396681),(1421,8707894651364618895560),(1422,963883583378350217),(1428,69825498636358),(1432,15385039467770274086965),(1450,125907236200617),(1457,8892159402078050238597),(1458,529900603873446858035872211110),(1478,828758550046187656),(1485,1139540462795194525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561270 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6c01b813d10fd 0x2402887eb003a 0x242a004c003004e 0x12401f82c50bda) (w 0x1ef40478aaf16c6 0x2400d826b030e 0xb140c4803c804f 0x129c305403d92f6)) (q (w 0xec07b85150c86 0x62418781b70092 0x15742c486c70077 0x3640698461007a) (w 0x9c0a980b701ba 0x24cc18984d3001e 0xc00d826b13be 0x27ea013c01d0012))) (q (q (w 0x7427b816d0096 0x118201fc01b1266 0x12e06e846f15f6 0x112a028c29d0c31) (w 0x2c7430c830f0afa 0x15ac011851d036e 0x12c0a9818703fa 0x12e02882568047)) (q (w 0xc01d8209139d 0x2dc06e846f08c2 0x157401185bf0096 0x9ac18984d3001e) (w 0x9c004801b1266 0xf42304051803a 0x6c06e80d901a6 0x16e00e84d3001e)))) (q (q (q (w 0x1864bd85bf0096 0xc4c00e84d300a2 0x2400d893304d6 0x39c2884009804e) (w 0x15b423782a70746 0x16fc2db82050096 0x40c01e40278b7a 0x23cc071816b08c2)) (q (w 0x16c2df8155131e 0x74269800f12f6 0xfc00d826b13be 0x118401d8ab28097) (w 0x2dc06e80d901a6 0x54c4f5823304fa 0x15742b38589054a 0x3c00182a70096))) (q (q (w 0x9ac004831309a6 0x12e00e801b1266 0x54c01380dd08c1 0x12c03082050046) (w 0x3c00d826b1266 0x24189801d09a6 0x10bc0208002804f 0x74269800f08c2)) (q (w 0x106013810d0626 0x164c21c805d0fd5 0x27ec02084530072 0x9c00e800f0036) (w 0x114c07d85928097 0x9c00e800f0082 0x228a020c01b0aba 0x5f409781390cfa))))) (q (q (q (q (w 0x9ec1d383a302f6 0xa941ee827f0e1e 0x81402084f7054e 0x10601380090096) (w 0x28bc17980110015 0x8cc13e8a1106b6 0x27ec2ae82a50292 0x216401b80a309ee)) (q (w 0x2400d87eb10ee 0x740018041004e 0xea433e80468017 0xdc51386e10aca) (w 0xe4156891308c2 0x6c00586110332 0xc4c00e84d3001e 0x240138041054e))) (q (q (w 0x2bcc01c80288013 0x2421784b108c2 0x3c00d80270006 0x26189801d09a6) (w 0x2e00e80691469 0x3c407a80b903fd 0x436080450c86 0x4600487670fca)) (q (w 0x9e25484791445 0x9c008847f01c9 0x173c005876700be 0x2162005c01d0012) (w 0x1f7c09e8857070e 0x6c230800b0b26 0xc4c00e84d3001e 0x203416481488017)))) (q (q (q (w 0x1743bf88771096 0x27ec2ae80090006 0x5240014011803a 0x21cc3be880d0592) (w 0xc4c008842b1092 0x17400784530012 0xdc09e89fb0aba 0x7400d800b085e)) (q (w 0x9e21587ea8023 0x9c02a823d1511 0x10bc18984d30036 0x1f7400e80090ece) (w 0x3c00584530022 0x15416381e2804f 0x1c7407b8a1f081e 0x1bbc379864d11b6))) (q (q (w 0x1fa41de89db0df2 0x10bc269801b004e 0x1d9c062801d08fa 0x114c00887dd0012) (w 0x1fc2005c00f0016 0x3143bf4011859a 0x9e43780950022 0x3d426e83171651)) (q (w 0xc5425886430dda 0x9c2d3845310b2 0x15bc01f89df0006 0x9ac00e8009001e) (w 0x9e005801b1266 0xa618a84b110c1 0x1a4c321811501e1 0x14aa01cc31501a2)))))) (q (q (q (q (q (w 0xee426e8815096a 0xfe00086930dda 0xb2c33981ff1021 0x844106828908fe) (w 0x415882af0a56 0x172c45089ef0a46 0xef401f88bb104e 0x14bc36040418b9a)) (q (w 0x1a6c4e286f50772 0x172c41380410d2e 0xfc45088bb13de 0x21444298857077a) (w 0xe62e680010072 0xe43b980290ef9 0xd841ab89da8053 0x148c32186b10dda))) (q (q (w 0x1de43bb8035059a 0xd600087710efa 0x1bb401f84fb13b5 0x7fc54d4039877a) (w 0x210c02086c10d2e 0x276c1dc847d108a 0x172c45089ef0002 0x173401c88bb104e)) (q (w 0x29740008110807f 0x1a741588211041a 0x22ec01f86f90de2 0x4201cc5cd0072) (w 0x21b42d38a5f08fa 0x114c21780350072 0x24cc01380030052 0x74004800b0036)))) (q (q (q (w 0xbc2304009801e 0x186400484f7009a 0xc4c00e84d3001e 0x2c00d893304d6) (w 0x11744244009804e 0x117441d400b9072 0x212c004800f0023 0x9e00d826b13be)) (q (w 0x11d417b82850101 0xc0688b2903da 0x115c41f884b0b4e 0x24005801d105a) (w 0xe1c0834029801e 0x114c3ed882f0152 0x9c00e802908ba 0x2e00780090016))) (q (q (w 0x6c2c9803713e9 0x9e004801d001e 0xa641c845710ad 0x6842ce8567023d) (w 0x9c27b89fb03d6 0xa44ef861104d6 0x74007801b003e 0x20ea014c00b0012)) (q (w 0xa4017c22708ae 0x2c0078009080e 0x1174229882e8017 0x214c22b88348053) (w 0x451c853e806b 0x1f6c22b87de806f 0x20b422b883e8073 0x138c484403f8052))))) (q (q (q (q (w 0x172c108820d0aee 0x27c41be84df0562 0x1cdc37786950002 0x2c00e80030083) (w 0x101c017801f006a 0xa022c00f0012 0x742698027017a 0xbc00f800b0ade)) (q (w 0x3c22b8009080e 0x29540398410808f 0x134c4bd855d0046 0x24cc135800b0ade) (w 0x171400d8003003a 0x3c004804511b6 0x2dc4988a548047 0x8c2df89f7008b))) (q (q (w 0x9ac0a388330b8a 0x101c017801b008e 0x8e00784570012 0xdf42cd82b70729) (w 0x27bc5328a3914ce 0x228445d89c50dea 0x1a4c34b869b096a 0x8542ae82b10c1a)) (q (w 0x9c01c84f913f6 0xd402088db0b9a 0x24203802f003e 0x11e007801d0016) (w 0x10442d985cd1149 0x2e344c583f5016e 0x1b449a88510b8a 0x236c0488751008e)))) (q (q (q (w 0x188c2e880030082 0x2c41780350ade 0x101c017801f0036 0x74011800f0012) (w 0x24cc0238002803f 0xfa00fc01b003e 0x74007801f01ca 0xdc3e8401f8012)) (q (w 0x854087860d096a 0xe423d89fb0aba 0x5dc01a803f004e 0x7c004800f0002) (w 0x672011c01d0016 0x24d45aa8025066e 0x155c1a48a2c804f 0x180402281670076))) (q (q (w 0xf42db85bf1302 0x15f400b888b15f6 0x134c230876f053a 0x11f400584750ade) (w 0x9c00f801d007e 0x8c13580090052 0x180200bc01b001e 0x147c2db8a2d0906)) (q (w 0x253418481670a3a 0x222c22581890bea 0x115c1c4829d0afa 0x11f423a800b0ade) (w 0x9c00f801d007e 0x3c13580090052 0x157401e40278036 0x5c14e857d1116))))))) (q (q (q (q (q (q (w 0x11f401384610ede 0x134c0078029007e 0x9ac00f8009003a 0x740bb801b0046) (w 0x44017400b8016 0x4400580028023 0xfa004c00f0012 0x2411d81051152)) (q (w 0x19ea005c0030b9a 0x168c001400f8632 0x6e1508008802f 0x760f981f70cb9) (w 0x148c42b808f0211 0x11d413983890496 0xbf420782851186 0xe4406582cd1662))) (q (q (w 0xd7c427845b107e 0x21443db800b0626 0x2474004823b020a 0x5fc136401f91b6) (w 0x8ec4ef86110212 0xd8c32f40238012 0x172c3568505004f 0xef4291809713b6)) (q (w 0xa1424f802310ae 0xd5415788270ee6 0x41442987b70002 0x173400485c70476) (w 0xc4c2698461080e 0x1a4c39e801f0016 0x228444289a90dea 0x6c34286890d16)))) (q (q (q (w 0x2411d810510a2 0x3c44d401b8006 0x16542f085ff050a 0x11840018613107e) (w 0x8ec082800b0626 0xe7c29c400f8012 0x7c29b88cc803f 0xa1444d867b1142)) (q (w 0x41441f84f70bfe 0x146a014c0090476 0x178c0e7856b13ae 0x17543db800f0052) (w 0xc27b861303ca 0x6c005831308c2 0x3e004823b020a 0xa1427a873706b9))) (q (q (w 0x180c2fd81a7058e 0x15440108ab513ce 0x79400185cd001e 0x41441f80cb09ee) (w 0x184c2ea80090476 0x6c005831308c2 0xa627b8b1a801f 0x233428c81a703ad)) (q (w 0x26ec33d88a1003e 0x41441f84f702ae 0x1b5a00fc0090476 0x2c14163840f010e) (w 0x27b40cd8003003e 0x184c2ea800f08ea 0x41441f84610196 0x2c18980090476))))) (q (q (q (q (w 0x23bc4e0400f8036 0x175400fc8cd034e 0x154c2f9839f0ad6 0x126c4f38b05151e) (w 0x213c4fd841d0916 0x8ec082800f08b6 0x7a017c01b0012 0x2411d839f0ad6)) (q (w 0x1416980ee803f 0x1784517403589ee 0x1544547403787f6 0xde11c8037097e) (w 0x1f0c006856d038e 0x7c01a8175034e 0x8ec08285d503ca 0x2d9201ac4f70012))) (q (q (w 0x15b4516807b0406 0xee1fe80da8073 0x23340e7818906a2 0x5bc01c839f0ad6) (w 0x174409e87df02d2 0x1edc0058313006a 0xe1c42b89fb09ee 0x3c00d845b109e)) (q (w 0xbc004823b020a 0x26a403887de805f 0x26d415f86890312 0x23340e7817d01b6) (w 0x1edc1cf856b0006 0xe1c42b83bd13f6 0x41422d884f0016 0x23d413b80090476)))) (q (q (q (w 0x2c1420b82c709ee 0xd6007801b005e 0x8ec082813d0fbd 0x71c2b640398012) (w 0x14d416c815c807b 0x23d401a8039007a 0x27ec1c38857005e 0x13dc007845b109e)) (q (w 0x8ec08287b70036 0x3e00583130012 0x11042a985351199 0xd3449d802909ca) (w 0x3c229800b0626 0x1c05985c109ee 0x6e004823b0472 0x1241c280cb0bf1))) (q (q (w 0x81c22081b7026e 0x17440b48535050a 0x15b451683dd00f6 0xc430081570006) (w 0x2ac2a880210bf6 0x2cc11c80af0036 0x114c004823b0b76 0x6e4fd84f7001e)) (q (w 0xa1c08b88450c49 0xabc4d184a303a2 0x1a7444286810562 0x2841158a650e7a) (w 0x7c421f8a2f0bb6 0xc2b6807b031e 0x1544010803102ae 0x8ec00d84510156)))))) (q (q (q (q (q (w 0x27ec2ae84530012 0x6e007800b09ee 0xbe24784a10155 0x21243b8828d03f5) (w 0x11d400580030b46 0x114c004801b005e 0xaa4156401b801e 0x114c00583130c22)) (q (w 0x2102018c151001e 0x114c018801b002e 0x6e004800f08aa 0xd60e384f7035d) (w 0xbc2e483550ee9 0x11044fd84731082 0xffc140807b0ada 0x13dc22984550012))) (q (q (w 0xc400d85e3038e 0x100406d402f801e 0x844f3816f057e 0xc8401780ab0aa2) (w 0x544007801b006a 0x17440dc401b8062 0x266c14282090bfe 0x73c2f1822b12ae)) (q (w 0xa42a981510406 0x5bc58280250692 0x5f419084010896 0x14640eb8003119a) (w 0xc4c27b84550dc2 0x8ec00784530016 0x86018801b0012 0x266c42482190e9d)))) (q (q (q (w 0x1754315809b0276 0x9401084750be6 0x5bc58282c707ce 0xa411584010896) (w 0x23340be80030692 0xc841d3839b0aba 0x1154370851903ae 0xc4005831309ee)) (q (w 0x6c004823b08a6 0x4e42c84021801e 0x3c407a80cb04ce 0x994099868b0c96) (w 0x28bc227827901d2 0x178c010828101b6 0xe9c2e681cf0642 0x5f410181d70746))) (q (q (w 0x233428c80030aa6 0x6c1a486e10052 0x8ec27b81510062 0x2c18980090456) (w 0x6e007845308aa 0xdc42e586af004d 0x1cf433c89db09ba 0x8344d486f50d26)) (q (w 0x228444282870516 0x255c4cd86890d16 0xef41158001136a 0x9614386248043) (w 0x1a4c0b08117055e 0x1a2c450891d0c96 0x9e00e82a10d0a 0x8ac0c780298042))))) (q (q (q (q (w 0x2114004823b020a 0x6c421800b0a46 0x3c22a84531082 0xbc1b987dc805f) (w 0x1154420800b1092 0x3c229801b1086 0x1eb41d4874e805f 0x8c23a83cf0532)) (q (w 0x255c1aa82850ee2 0x21042e387b30456 0x26d434586f508aa 0xbc005801b1086) (w 0x2e004800f08a6 0x40446a899f0f19 0x8c55182850a9a 0x9b41aa8771079e))) (q (q (w 0x1ecc22a88410476 0x114c00d88430b8e 0x21f430889df0012 0x3c017800b02fa) (w 0x58a005c0090b46 0x3e02981ef14b2 0xa00dc05d069d 0x31c007400b8016)) (q (w 0x4140148002801f 0x212429188450476 0x24115800b0f7e 0xa60c082168047) (w 0xd141c5848509ad 0x193417f82cb0df2 0x17451a83270e26 0x188431486e70d5e)))) (q (q (q (w 0x8c00d80bb0052 0x4141158001001e 0xef408680090476 0x2c3df88490a46) (w 0x129c07e899a8003 0x294046844702fa 0xc1405880030b7a 0x13e41158001105a)) (q (w 0x2411d8105107e 0x600587bf1092 0xafc2d08aff0085 0xf4c02c8a51094e) (w 0x2c3df862307f2 0xae45cd400f8006 0x1b402b81890366 0x8e24f8ab701aa))) (q (q (w 0x8c41785230041 0x85410c87df0ea2 0x1cf4007885310ae 0x266c14288850412) (w 0x8ac00189571346 0x1efc004823b020a 0x127c005821f09f2 0xa600585d28047)) (q (w 0x6c4ad801d0049 0x215c41780cd0a46 0x16405b801b90a6 0x8ec082822b085a) (w 0x242e3800b0f7e 0x6c1878078803b 0x2b3c2dc8915016e 0x112c019801d0c5a)))))))) (q (q (q (q (q (q (w 0x1efc11d81050456 0x87c26980090b8e 0x13e4011849f0016 0x16f41fc87c28037) (w 0x76005800514a2 0x6c14285cd00fd 0xc24f8009003a 0xb3a00dc02302fa)) (q (w 0xcfc28f819503fa 0x9b422580650612 0x5f400d893d156e 0x1efc004823b0046) (w 0x13e424f800b043e 0x126c05540018002 0xd543b9401b8916 0x840ea8026803b))) (q (q (w 0x8611583bd0a46 0x13cc2b985750e95 0x29bc37e899b067a 0x15740cb817d0356) (w 0x234052826d094e 0x1dbc51f893d148a 0xd543bc877d0042 0xc00e83f90456)) (q (w 0x2c3df85c70002 0x76004823b020a 0x400e83550ee1 0x2102000c0090b8e) (w 0x76000800b1036 0x87c24f8089001d 0xd7c00183550eea 0x400e80290c26)))) (q (q (q (w 0x2c004823b0b8e 0x3e016836e8003 0xc8416980590dee 0x175c049826d0036) (w 0xd7c42e83f909ee 0x2411d80290c26 0x7600587bf0c46 0x173400480c3114d)) (q (w 0x2b6c05b88a68043 0x21442e680210eee 0xc004823b020a 0xcec18d8a8e8043) (w 0xb8c4d2832d003e 0x2411d8105047e 0x5a400585d709ee 0x71c00680368047))) (q (q (w 0x13dc03d856d0622 0x62401d86ea801b 0x342b5870f039e 0x188c004823b020a) (w 0x5a427b800b0f7e 0x162006c02305a6 0xc8400d844b001e 0xb4c00683f90126)) (q (w 0x13dc2eb89fb04da 0x2411d801d0042 0x3600587bf0c46 0x143c25381c30f19) (w 0x176441683bd0e16 0x1ec516830700ce 0x2124082883f0c46 0x8ec13684f70f7e))))) (q (q (q (q (w 0x157400185d70012 0x2c40d884113f6 0x3e000800d1086 0x192c04d859101e9) (w 0x1a2c225802b067e 0x100458281ab0352 0xe9c00f88cd0542 0x3c18580930736)) (q (w 0x9b44fd81690642 0x175c40d88410006 0x3441f884309ee 0x2411d81050002) (w 0x22000c00b0f7e 0x6000800b802e 0xc1400c810b1629 0x1862006c5d30bae))) (q (q (w 0x662e9800f8002 0xcb42e9826f13cd 0x175c004823b04da 0xcac2c389b28037) (w 0x7e11b82f2803b 0xcfc07580130376 0x152c00d801d03be 0x2afc136832d05ce)) (q (w 0x174c006801905be 0x2411d84f70bae 0x4840688858801b 0xc000842708ea) (w 0x216425881588027 0x4c05b81210033 0x100c00082f7060a 0x161c19f40138006)))) (q (q (q (w 0x4c28c851d0356 0x174c004823b04da 0x3417a800f0bae 0x3e00a80070ba6) (w 0x12ac21488750439 0x89a009c4030bae 0x6ac18d401b8002 0x8ec136801b11c2)) (q (w 0x7c00780130012 0x49a007c5d7002a 0x6a009c5190b0e 0x430c8013060a) (w 0x1862006c5d3001a 0x482009c0010b0e 0xb941a0801312f6 0xc1418480eb00d6))) (q (q (w 0x9b400785d30002 0x342eb80090476 0x6ac58384d48027 0x4c30f851d0312) (w 0x8ec007826d001a 0x1862006c5d70012 0x42e9800d157e 0x5c000884a801b)) (q (w 0x6ac136400f8012 0xe8c1cc851f067e 0x111c2eb80090476 0x2bfc0524013860a) (w 0x16452880a7057e 0x3fc23380030e62 0xc1447384470026 0x4e2de81550012)))))) (q (q (q (q (w 0x4c090825510b1 0x4004800d001e 0xc1400c8002801b 0x12ac05b812d05ee) (w 0xb74000812115ba 0x157407d400f801a 0x16f41fc897b10b2 0x3e0008121001e)) (q (w 0xd2c2de822911cd 0x6ac035806511c2 0x3c11383050296 0x43e7800d0bae) (w 0x274449e8226801b 0x2411d800d04da 0x44000804f0002 0x482006c3130002))) (q (q (w 0x280c437400f8002 0xd542cd85c70252 0x43400780030e22 0x12fa007c0010012) (w 0xc843638585005a 0x13dc16989fb0146 0x9b42e980010f9e 0x114c2eb80090476)) (q (w 0x1403182208023 0x161fc8453000e 0x190c45082a10005 0x2431d80b701e2) (w 0x141fc8453001a 0x174c00886188007 0x134c00084530006 0xc005884a8007)))) (q (w 0x48400780010efe 0x442c40038002 0x95400440038006 0x81210006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h16 h27 h28 h31 h32 h44 h62 h64 h115 h116 h122 h124 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561270 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4046,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨⟨(R Z323 u5 5),(R Z4164 u127 127),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1493 85),Z2347,Z3570⟩,⟨(R Z643 u5 5),Z1796,Z2565,Z3780⟩,⟨(R u27 Z944 27),Z1958,(R Z2884 u64 64),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,Z2158,Z3321⟩,⟨Z406,(R Z1547 u96 96),Z2375,Z3632⟩,⟨Z721,(R Z1839 u44 44),(R (R u115 Z2646 115) u123 123),Z3831⟩,⟨(R Z1014 u28 28),(R u101 Z1997 101),(R u57 Z2919 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1311 u28 28),Z2201,Z3417⟩,⟨(R u12 Z470 12),(R u101 (R u65 Z1698 65) 101),Z2409,Z3665⟩,⟨(R (R Z826 u76 76) u96 96),(R Z1870 u116 116),Z2766,Z3898⟩,⟨(R u85 Z1060 85),Z2030,(R u121 Z2944 121),Z4005⟩⟩,⟨⟨⟨Z173,Z4136,Z173,Z173⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),(R Z2271 u76 76),Z3505⟩,⟨(R Z506 u76 76),Z1751,Z2464,Z3722⟩,⟨Z901,(R u37 Z1908 37),Z2815,Z3940⟩,⟨(R u85 Z1105 85),Z2055,(R u121 Z3137 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,Z2134,(R (R Z3234 u31 31) u64 64)⟩,⟨(R Z349 u69 69),(R u32 Z1503 32),Z2358,Z3577⟩,⟨Z651,(R u115 Z1801 115),Z2586,Z3810⟩,⟨(R u115 Z972 115),(R u37 Z1962 37),Z2894,Z3967⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4101 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,(R Z2167 u122 122),Z3327⟩,⟨(R u65 Z437 65),(R (R (R Z1604 u91 91) u96 96) u127 127),Z2383,Z3644⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),(R Z1844 u44 44),Z2666,Z3854⟩,⟨Z1020,Z2009,(R u57 Z2923 57),Z3991⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1317,(R Z2219 u123 123),Z3436⟩,⟨(R u12 Z474 12),Z1723,Z2417,Z3672⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2791,Z3904⟩,⟨(R u85 Z1068 85),Z2043,(R u57 Z2956 57),Z4009⟩⟩,⟨⟨⟨Z180,Z4142,Z180,Z180⟩,(R (R u27 (R Z1367 u11 11) 27) u31 31),(R u101 Z2307 101),Z3512⟩,⟨(R (R Z559 u76 76) u91 91),Z1755,Z2475,Z3746⟩,⟨Z922,Z1931,Z2842,Z3944⟩,⟨(R u85 Z1109 85),Z2059,Z3186,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1197 32),(R Z2140 u44 44),(R u124 Z3301 124)⟩,⟨Z384,(R Z1525 u62 62),Z2366,Z3613⟩,⟨Z678,Z1813,(R u115 Z2632 115),Z3823⟩,⟨Z990,(R u37 Z1972 37),(R Z2907 u116 116),Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2187,Z3335⟩,⟨(R u65 Z447 65),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2388,Z3652⟩,⟨Z773,Z1851,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R Z1037 u116 116),Z2019,(R u57 Z2927 57),Z3995⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4125,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1328,Z2251,Z3449⟩,⟨Z484,Z1728,(R Z2432 u127 127),Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2796,Z3908⟩,⟨(R u21 Z1078 21),Z2047,(R u124 Z3097 124),(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z284,(R Z4147 u127 127),Z284,Z284⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3519⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1760,Z2487,Z3760⟩,⟨Z927,(R u101 Z1935 101),Z2862,Z3950⟩,⟨Z1129,(R u57 Z2070 57),Z3193,Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u32 Z1202 32),Z2148,(R (R Z3314 u96 96) u127 127)⟩,⟨Z401,Z1543,Z2371,Z3617⟩,⟨Z698,Z1828,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3827⟩,⟨Z996,(R u101 Z1986 101),(R u57 Z2914 57),(R Z3979 u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1282 u91 91),(R (R Z2194 u11 11) u44 44),Z3352⟩,⟨(R u12 Z460 12),(R u37 (R u1 Z1672 1) 37),Z2394,Z3658⟩,⟨Z805,(R Z1865 u116 116),(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R Z1041 u116 116),Z2025,(R u121 Z2940 121),Z3999⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4131 u62 62),(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1338 u122 122),Z2260,Z3488⟩,⟨Z502,Z1734,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),Z2803,Z3913⟩,⟨(R u21 Z1083 21),Z2051,(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4021⟩⟩,⟨⟨⟨Z289,(R Z4159 u62 62),Z289,Z289⟩,(R u85 Z1484 85),Z2333,Z3525⟩,⟨Z619,Z1770,Z2541,Z3764⟩,⟨Z932,(R u101 Z1939 101),Z2872,Z3955⟩,⟨(R u85 Z1156 85),(R u121 Z2093 121),Z3204,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4048 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨⟨Z331,(R (R Z4167 u62 62) u127 127),Z331,Z331⟩,Z1496,(R Z2353 u62 62),Z3572⟩,⟨Z645,(R u115 Z1797 115),Z2566,Z3782⟩,⟨(R Z959 u51 51),(R u37 Z1959 37),(R Z2885 u64 64),Z3961⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2161,Z3322⟩,⟨(R u1 Z411 1),(R Z1550 u96 96),Z2377,Z3635⟩,⟨Z722,(R Z1840 u44 44),Z2659,Z3832⟩,⟨(R Z1015 u28 28),(R u101 Z1998 101),(R u57 Z2920 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1312 u28 28),Z2205,Z3432⟩,⟨(R u12 Z471 12),(R u101 (R u65 Z1703 65) 101),Z2412,Z3666⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 Z1873 37),(R Z2777 u62 62),Z3899⟩,⟨(R u85 Z1062 85),Z2031,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4006⟩⟩,⟨⟨⟨Z174,Z4137,Z174,Z174⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31),(R u37 Z2278 37),Z3508⟩,⟨(R Z507 u76 76),Z1752,Z2466,Z3724⟩,⟨Z903,(R u37 Z1910 37),(R Z2829 u51 51),Z3941⟩,⟨(R u85 Z1106 85),Z2056,(R u121 Z3138 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1187 32),Z2135,(R (R Z3235 u31 31) u64 64)⟩,⟨(R Z352 u69 69),(R u32 Z1511 32),Z2361,Z3578⟩,⟨(R Z670 u69 69),(R u115 Z1808 115),(R (R Z2588 u116 116) u122 122),Z3816⟩,⟨(R u115 Z981 115),(R u37 Z1969 37),Z2899,Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4102 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2168 u122 122),Z3328⟩,⟨(R u65 Z440 65),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2385,Z3645⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),Z1845,(R (R Z2671 u51 51) u60 60),Z3861⟩,⟨Z1023,Z2011,(R u57 Z2924 57),Z3992⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4122 u62 62),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1319,(R Z2220 u123 123),Z3437⟩,⟨(R u12 Z475 12),Z1724,Z2421,Z3680⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2792,Z3905⟩,⟨(R u85 Z1069 85),Z2044,(R u57 Z3011 57),Z4010⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,(R u124 Z1435 124),(R u101 Z2310 101),Z3514⟩,⟨(R (R Z562 u76 76) u91 91),Z1756,Z2483,Z3756⟩,⟨Z923,(R u101 Z1932 101),(R u115 Z2851 115),Z3947⟩,⟨(R u85 Z1111 85),Z2061,Z3187,(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1199 32),(R Z2141 u44 44),(R u124 Z3302 124)⟩,⟨Z387,Z1532,Z2367,Z3614⟩,⟨Z681,Z1818,(R u115 Z2633 115),Z3824⟩,⟨Z992,(R u37 Z1974 37),(R Z2908 u116 116),Z3973⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R u121 Z1268 121),(R Z2191 u44 44),Z3337⟩,⟨(R u65 Z449 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2389,Z3653⟩,⟨Z774,Z1855,(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R Z1038 u116 116),Z2022,(R u57 Z2928 57),Z3996⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4127,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1331,(R u124 Z2252 124),Z3460⟩,⟨Z491,Z1729,Z2435,Z3712⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z2797,Z3909⟩,⟨(R u21 Z1079 21),Z2048,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z286,Z4154,Z286,Z286⟩,(R u21 Z1455 21),Z2325,Z3521⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1761,Z2488,Z3761⟩,⟨Z929,(R u101 Z1936 101),Z2863,Z3951⟩,⟨(R u21 Z1130 21),(R u57 Z2074 57),Z3198,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4091,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1214,Z2152,Z3317⟩,⟨Z402,Z1544,Z2372,Z3618⟩,⟨Z712,Z1830,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3828⟩,⟨(R Z1010 u28 28),(R u101 Z1987 101),(R u57 Z2915 57),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,(R (R Z2195 u11 11) u44 44),Z3388⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1677 1) 37),Z2395,Z3660⟩,⟨Z807,(R Z1867 u116 116),(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R u21 Z1044 21),Z2026,(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨Z160,(R Z4132 u127 127),Z160,Z160⟩,(R Z1339 u122 122),(R u124 Z2261 124),Z3495⟩,⟨Z503,Z1735,(R (R Z2459 u16 16) u64 64),Z3718⟩,⟨Z896,Z1905,Z2804,Z3914⟩,⟨(R u21 Z1085 21),Z2052,Z3105,Z4022⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4160 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1487 85),Z2340,Z3563⟩,⟨Z621,Z1774,Z2560,Z3774⟩,⟨Z934,(R u101 Z1940 101),(R Z2880 u64 64),Z3956⟩,⟨(R u85 Z1158 85),(R u121 Z2096 121),(R Z3205 u122 122),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4049 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2112,(R Z3232 u64 64)⟩,⟨Z334,Z1500,(R Z2354 u62 62),Z3574⟩,⟨Z647,(R u115 Z1799 115),Z2567,Z3783⟩,⟨Z968,(R u37 Z1960 37),Z2887,Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4099 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1227,(R Z2164 u122 122),Z3323⟩,⟨(R Z429 u11 11),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2379,Z3637⟩,⟨Z723,(R Z1842 u44 44),Z2660,Z3833⟩,⟨Z1016,(R u101 Z1999 101),(R u57 Z2921 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1315,Z2211,Z3433⟩,⟨(R u12 Z472 12),(R u101 (R u65 Z1704 65) 101),Z2413,Z3668⟩,⟨Z830,(R u37 Z1879 37),(R Z2778 u62 62),Z3900⟩,⟨(R u85 Z1065 85),Z2034,(R u57 Z2954 57),Z4007⟩⟩,⟨⟨⟨Z177,(R Z4139 u62 62),Z177,Z177⟩,(R (R u27 (R Z1365 u11 11) 27) u28 28),(R u37 Z2287 37),Z3509⟩,⟨Z551,Z1753,Z2472,Z3742⟩,⟨Z904,(R u37 Z1911 37),(R u115 Z2838 115),Z3942⟩,⟨(R u85 Z1107 85),Z2057,(R u121 Z3150 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1191 32),(R Z2138 u44 44),(R (R Z3236 u31 31) u64 64)⟩,⟨(R Z379 u16 16),(R u32 Z1512 32),Z2362,Z3579⟩,⟨Z671,(R u115 Z1810 115),(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),Z2900,Z3970⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),(R Z2169 u122 122),Z3331⟩,⟨(R u65 Z443 65),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2386,Z3649⟩,⟨Z771,Z1848,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z1026,Z2016,(R u57 Z2925 57),Z3993⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4123 u127 127),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1325,(R Z2221 u123 123),Z3439⟩,⟨Z478,Z1726,Z2426,Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2793,Z3906⟩,⟨(R u85 Z1073 85),Z2045,(R u57 (R u27 Z3012 27) 57),(R Z4013 u62 62)⟩⟩,⟨⟨⟨Z186,Z4144,Z186,Z186⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),(R u101 Z2313 101),Z3515⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1757,Z2484,Z3758⟩,⟨Z924,(R u101 Z1933 101),(R Z2856 u127 127),Z3948⟩,⟨(R u85 Z1112 85),Z2064,Z3188,(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1200 32),(R Z2143 u44 44),Z3304⟩,⟨Z389,Z1533,Z2368,Z3615⟩,⟨Z690,Z1822,(R u115 Z2636 115),Z3825⟩,⟨Z993,Z1983,(R Z2910 u116 116),Z3975⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),(R (R Z2192 u11 11) u44 44),Z3339⟩,⟨Z455,Z1659,Z2390,Z3654⟩,⟨Z775,Z1857,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R Z1039 u116 116),Z2023,(R u57 Z2929 57),Z3997⟩⟩,⟨⟨⟨Z157,Z4128,Z157,Z157⟩,(R Z1336 u122 122),(R u124 Z2255 124),Z3465⟩,⟨Z492,Z1730,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2799,Z3910⟩,⟨(R u21 Z1080 21),Z2049,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4017⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R u85 Z1478 85),Z2329,Z3522⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1763,(R Z2511 u51 51),Z3762⟩,⟨Z930,(R u101 Z1937 101),Z2866,Z3952⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z3199,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,Z2154,Z3318⟩,⟨Z404,Z1545,Z2373,Z3619⟩,⟨Z715,Z1831,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3829⟩,⟨(R Z1011 u28 28),(R u101 Z1995 101),(R u57 Z2917 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4113 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1309 u28 28),(R Z2196 u11 11),Z3395⟩,⟨(R u12 Z463 12),(R u37 (R u1 Z1678 1) 37),Z2399,Z3661⟩,⟨Z812,(R Z1868 u116 116),Z2753,Z3886⟩,⟨(R u21 Z1045 21),Z2028,(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4133,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1340 u122 122),(R u124 Z2263 124),Z3500⟩,⟨Z504,Z1749,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3719⟩,⟨Z898,(R u37 Z1906 37),Z2806,(R Z3916 u62 62)⟩,⟨(R u85 Z1103 85),Z2053,(R u57 Z3117 57),Z4023⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4161 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1488 85),Z2342,Z3564⟩,⟨Z622,(R Z1788 u51 51),Z2562,Z3775⟩,⟨Z936,(R u101 Z1941 101),(R Z2881 u64 64),Z3957⟩,⟨(R u85 Z1159 85),(R u121 Z2100 121),(R Z3206 u122 122),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2117,(R (R Z3233 u31 31) u64 64)⟩,⟨Z335,(R u32 Z1501 32),Z2356,Z3575⟩,⟨Z648,Z1800,Z2577,Z3795⟩,⟨(R u115 Z969 115),(R u37 Z1961 37),Z2893,Z3964⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1230 u96 96),(R Z2166 u122 122),Z3325⟩,⟨(R u65 Z434 65),(R (R (R Z1602 u91 91) u96 96) u127 127),Z2382,Z3641⟩,⟨Z724,(R Z1843 u44 44),Z2663,Z3841⟩,⟨Z1017,(R u101 Z2000 101),(R u57 Z2922 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1316,(R Z2217 u123 123),Z3434⟩,⟨(R u12 Z473 12),Z1712,Z2415,Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2790,Z3901⟩,⟨(R u85 Z1066 85),Z2042,(R u57 Z2955 57),Z4008⟩⟩,⟨⟨⟨Z179,(R Z4140 u127 127),Z179,Z179⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31),(R u101 Z2304 101),Z3510⟩,⟨Z556,Z1754,Z2474,Z3745⟩,⟨Z920,(R u37 Z1913 37),(R u115 Z2839 115),Z3943⟩,⟨(R u85 Z1108 85),Z2058,(R Z3155 u127 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1193 32),(R Z2139 u44 44),(R Z3237 u31 31)⟩,⟨Z383,(R u32 Z1514 32),Z2365,Z3602⟩,⟨Z677,(R u115 Z1811 115),(R (R Z2591 u116 116) u122 122),Z3821⟩,⟨Z989,(R u37 Z1971 37),(R Z2906 u116 116),Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2170,Z3333⟩,⟨(R u65 Z446 65),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2387,Z3651⟩,⟨Z772,Z1849,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z1029,Z2017,(R u57 Z2926 57),Z3994⟩⟩,⟨⟨⟨Z151,Z4124,Z151,Z151⟩,Z1326,(R Z2222 u123 123),Z3441⟩,⟨Z479,Z1727,(R Z2429 u127 127),Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2794,Z3907⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,(R u57 (R u27 Z3015 27) 57),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4146 u62 62),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1447,(R u101 Z2316 101),Z3517⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1758,Z2485,Z3759⟩,⟨Z925,(R u101 Z1934 101),Z2859,Z3949⟩,⟨Z1128,(R u57 Z2067 57),Z3192,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1201,Z2145,(R u124 Z3307 124)⟩,⟨Z400,Z1536,Z2369,Z3616⟩,⟨Z691,Z1825,(R u115 Z2639 115),Z3826⟩,⟨Z995,(R u101 Z1985 101),(R Z2911 u116 116),Z3977⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 Z1280 121),(R (R Z2193 u11 11) u44 44),Z3341⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),Z2392,Z3656⟩,⟨Z776,Z1859,(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R Z1040 u116 116),Z2024,(R u121 Z2939 121),Z3998⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4129,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1337 u122 122),(R u124 Z2257 124),Z3467⟩,⟨Z495,Z1732,(R (R Z2457 u16 16) u44 44),Z3715⟩,⟨Z883,(R u101 Z1898 101),Z2802,Z3912⟩,⟨(R u21 Z1081 21),Z2050,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4020⟩⟩,⟨⟨⟨Z288,(R Z4158 u62 62),Z288,Z288⟩,(R u85 Z1482 85),Z2330,Z3524⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1765,(R u121 (R u115 Z2516 115) 121),Z3763⟩,⟨Z931,(R u101 Z1938 101),Z2869,Z3953⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),Z3200,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,Z2156,Z3319⟩,⟨Z405,Z1546,Z2374,Z3620⟩,⟨Z720,Z1834,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3830⟩,⟨(R Z1013 u28 28),(R u101 Z1996 101),(R u57 Z2918 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1310 u28 28),Z2198,Z3410⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z2401,Z3663⟩,⟨Z818,(R Z1869 u116 116),Z2765,Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R u121 Z2943 121),Z4002⟩⟩,⟨⟨⟨Z164,Z4135,Z164,Z164⟩,(R (R (R u27 (R Z1362 u11 11) 27) u28 28) u31 31),(R u124 Z2266 124),Z3501⟩,⟨Z505,Z1750,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3721⟩,⟨Z899,(R u37 Z1907 37),Z2814,(R Z3917 u127 127)⟩,⟨(R u85 Z1104 85),Z2054,(R u57 Z3118 57),Z4024⟩⟩,⟨⟨⟨Z300,(R Z4163 u62 62),Z300,Z300⟩,(R u85 Z1490 85),Z2344,Z3569⟩,⟨(R Z642 u5 5),(R Z1791 u51 51),Z2563,Z3776⟩,⟨(R u27 Z941 27),Z1957,(R Z2883 u64 64),(R Z3959 u62 62)⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R Z3207 u122 122),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
