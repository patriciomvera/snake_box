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
private def s1562335 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772319828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849705) (lf 999917878962176150) (lf 3375385)) (node (lf 112710479126669) (lf 139100905971869) (lf 141302345490641) (lf 3260747)) (node (lf 103914386186381) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 3359103)) (node (lf 783718705347707014) (lf 16040714383) (lf 17248755897) (lf 15301640227))) (node (node (node (lf 4630814725) (lf 1835134) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 6376087635) (lf 3424553)) (node (lf 936845489248256136) (lf 1630403) (lf 107598678076773038304280612) (lf 3408215)) (node (lf 122606218076303) (lf 745549) (lf 62129856716849) (lf 15302000740)) (node (lf 828759099802173576) (lf 123709085556881) (lf 2072701) (lf 15033761832))) (node (node (lf 10134560903) (lf 20804157478) (lf 139103053766869) (lf 3359031)) (node (lf 46732801122323) (lf 125908377215173) (lf 130857051930790) (lf 3506533)) (node (lf 1368227) (lf 6241755205) (lf 1153054011597390000) (lf 16107405424)) (node (lf 7315234853) (lf 14430134419) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 4899282953) (lf 16845889723) (lf 69825364451415) (lf 3547567)) (node (lf 86871553228934) (lf 118211393167559) (lf 62129722662989) (lf 3359091)) (node (lf 125905424130181) (lf 5436465223) (lf 2056419) (lf 1294462)) (node (lf 12819243183) (lf 990910679573217428) (lf 3227907) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 15034138710) (lf 1597573) (lf 1597573)) (lf 132503030833297) (lf 123709622509781) (lf 3490073)) (node (lf 113809185431687) (lf 1135011022429913244) (lf 141302345441489) (lf 3359055)) (node (lf 121508719730837) (lf 12101532530700077006856) (lf 13503521126143666798638) (lf 3506559)) (node (lf 10920940892388331929636) (lf 62127843418185) (lf 1769656) (lf 16107044899))) (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 11363716796102272647188) (lf 16846151899) (lf 3162411)) (node (lf 10134659219) (lf 46734412161093) (lf 130307497435301) (lf 3539287)) (node (lf 122608365592719) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 1294492)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 14020088513050675216444) (lf 138549740404776))) (node (node (lf 13355835527) (lf 20804714534) (lf 139103322218709) (lf 3506487)) (node (lf 46732801122309) (lf 117111747289221) (lf 62129453998121) (lf 3309929)) (node (lf 55528357437477) (lf 14027432133) (lf 958515) (lf 1335454)) (node (lf 11879686285) (lf 51132995510293) (lf 1720444884832141422) (lf 14227767363))) (node (node (lf 110512261111943) (lf 1548349) (lf 123710025195735) (lf 3211591)) (node (lf 172041) (lf 13490512007) (lf 68726792429645) (lf 3539315)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 1859763) (lf 12080930868)) (node (lf 11745419407) (lf 1761367) (lf 3326211) (lf 116561655005256)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 434227) (lf 14564384969) (lf 3178789)) (node (lf 113810124955783) (lf 499761) (lf 1153045214564909264) (lf 3342673)) (node (lf 990895282651873428) (lf 119311039013061) (lf 132507191861423) (lf 1179683)) (node (lf 101716168335525) (lf 114912858284177) (lf 8389615707) (lf 1032227))) (node (node (node (lf 13221666949) (lf 16912449643) (lf 13221666949) (lf 13221666949)) (lf 99517816152213) (lf 1810525) (lf 3309867)) (node (lf 10403111059) (lf 55530236715013) (lf 1062975421309026468) (lf 3318163)) (node (lf 999903581552459918) (lf 1695939) (lf 141303419363505) (lf 1278019)) (node (lf 1433763) (lf 5839167571) (lf 139105067180253) (lf 109963242962996))) (node (node (lf 7305658333200028598407) (lf 4094124083) (lf 139103322218653) (lf 3277117)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 876643) (lf 3342703)) (node (lf 55528894275589) (lf 14832738501) (lf 974899) (lf 1597598)) (node (lf 15906218149) (lf 12544308434414017740820) (lf 17249050865) (lf 1835075))) (node (node (lf 110512261177481) (lf 8389107765) (lf 123710025097375) (lf 3408201)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 132507057823949) (lf 3219847)) (node (lf 3154452519) (lf 100949364644900102929432590) (lf 8389566549) (lf 13422362659)) (node (lf 1450033) (lf 1540295950055694418) (lf 3482023) (lf 13422649416)))) (node (node (node (node (lf 1409359877) (lf 1835115) (lf 1409359877) (lf 1409359877)) (lf 12550840499) (lf 15101272265) (lf 3309863)) (node (lf 792713258540826760) (lf 581699) (lf 1876195) (lf 3473749)) (node (lf 87421577519247) (lf 972888033719779464) (lf 62129856946257) (lf 13422952520)) (node (lf 101716168319113) (lf 123709085556937) (lf 16980599003) (lf 13087604776))) (node (node (node (lf 2617319431) (lf 138554572243056) (lf 2617319431) (lf 2617319431)) (lf 846777897163571348) (lf 12839492372788973043788) (lf 3424565)) (node (lf 7748434236364146507923) (lf 97926681079912863791333380) (lf 15973761222) (lf 3375461)) (node (lf 319523) (lf 1053962173398220994) (lf 1153054011731837136) (lf 1835164)) (node (lf 1417261) (lf 14430150867) (lf 141304224522429) (lf 125356405981236))) (node (node (lf 40134925950983) (lf 12685107355) (lf 139103053652125) (lf 3440961)) (node (lf 117110136283269) (lf 47834058006599) (lf 1925347) (lf 3457393)) (node (lf 99517413531813) (lf 14832738445) (lf 811091) (lf 15302115428)) (node (lf 3288719399) (lf 117112149942421) (lf 141304157569248) (lf 876611))) (node (node (lf 900812294115631236) (lf 139100906021045) (lf 1008928926708908190) (lf 3539273)) (node (lf 120407060603027) (lf 40136939708425) (lf 139104127590605) (lf 3441021)) (node (lf 96218610196615) (lf 14966972615) (lf 7852433461) (lf 14362001443)) (node (lf 3288703017) (lf 122610110881991) (lf 3227913) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 131955623329876) (lf 1106053) (lf 1106053)) (lf 132503030849681) (lf 972895731106496662) (lf 3408153)) (node (lf 112710479093893) (lf 139100905906333) (lf 123709890961617) (lf 3293515)) (node (lf 121508719730843) (lf 12101424440460528091144) (lf 1957999) (lf 3383707)) (node (lf 1384489) (lf 8781650092566125265038) (lf 2097368) (lf 15302156388))) (node (node (node (lf 9463472261) (lf 15301697636) (lf 9463472261) (lf 9463472261)) (lf 11363464594523139899412) (lf 6376087579) (lf 3457321)) (node (lf 936845489248239752) (lf 1728707) (lf 107598678058756990325784612) (lf 3424599)) (node (lf 105014031999119) (lf 647235) (lf 62129722695729) (lf 16107307120)) (node (lf 828759099802157192) (lf 132506252353737) (lf 68726792364093) (lf 125355600674856))) (node (node (lf 11208302727) (lf 170432221560870) (lf 121510733455517) (lf 3408183)) (node (lf 3556941829) (lf 117111478853765) (lf 62129454227529) (lf 3539301)) (node (lf 1466531) (lf 7315497029) (lf 974965) (lf 16912711804)) (node (lf 7315365933) (lf 14698569875) (lf 1139548160517701820) (lf 12080627764))) (node (node (lf 9740205152082650513412) (lf 12550824091) (lf 69825364418639) (lf 3227973)) (node (lf 117658348609682) (lf 13893181639) (lf 62129722662957) (lf 3391859)) (node (lf 125906229502117) (lf 6376005711) (lf 2056403) (lf 11274616867)) (node (lf 11879702671) (lf 972894631594852500) (lf 3252619) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 132503030800529) (lf 14564384981) (lf 3522841)) (node (lf 96217938927759) (lf 1135011022429847708) (lf 1013431976714764496) (lf 3178833)) (node (lf 121508719730829) (lf 114912455614661) (lf 13503584176538449985582) (lf 3539327)) (node (lf 10920940888539839889416) (lf 1513271052884099148) (lf 17181638840) (lf 16107462768))) (node (node (node (lf 11074117765) (lf 15301853284) (lf 11074117765) (lf 11074117765)) (lf 103916265447603) (lf 14967070875) (lf 3195179)) (node (lf 10403094675) (lf 55530505183301) (lf 129757741859012) (lf 3178845)) (node (lf 855771350710796430) (lf 1695949) (lf 13577312604388730732592) (lf 1335452)) (node (lf 1433773) (lf 8855378520966094717072) (lf 114852565098911132447113276) (lf 11275321384))) (node (node (lf 11208417415) (lf 170432221560870) (lf 123709890928797) (lf 3522871)) (node (lf 10182981059645083369476) (lf 125907840311429) (lf 1621357445551554600) (lf 3309933)) (node (lf 55528894308389) (lf 14832771277) (lf 1007735) (lf 11275583528)) (node (lf 15906250925) (lf 12544308438262509879364) (lf 1720444884832141406) (lf 14228676692))) (node (node (lf 92918464454789) (lf 4094124085) (lf 123710025195679) (lf 3227975)) (node (lf 18790645768) (lf 14430101703) (lf 68726792429613) (lf 3252619)) (node (lf 8412526037914533249156) (lf 5302181903) (lf 1728691) (lf 548899)) (node (lf 16040452263) (lf 65427317907527) (lf 3350935) (lf 117661166649416)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 123709622493385) (lf 3309861)) (node (lf 113811198828687) (lf 21475328048) (lf 1153045214430691536) (lf 3375445)) (node (lf 990895282651873420) (lf 119310502109321) (lf 16040714415) (lf 11275468840)) (node (lf 101716705222823) (lf 132506252353743) (lf 8389615675) (lf 1335422))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 103916265447589) (lf 68725718605909) (lf 3326251)) (node (lf 12013723795) (lf 55531042086981) (lf 16040878247) (lf 3342687)) (node (lf 999903581552427150) (lf 1794255) (lf 141303419347153) (lf 13423050824)) (node (lf 1532079) (lf 6107603027) (lf 139105067180221) (lf 116560312827956))) (node (node (lf 1122313) (lf 11585104750433446281242) (lf 139103053717709) (lf 3350935)) (node (lf 99516339626117) (lf 8412670170696942895236) (lf 1007723) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 15906480325) (lf 1007715) (lf 14228373588)) (node (lf 15906349229) (lf 12544308438262509764628) (lf 17249050849) (lf 1835203))) (node (node (lf 756683911430455428) (lf 8389107757) (lf 122610245099679) (lf 3424585)) (node (lf 102815008792731) (lf 1646665) (lf 132507057823917) (lf 3375485)) (node (lf 2751782919) (lf 14027448519) (lf 8389566517) (lf 13423108168)) (node (lf 3288719401) (lf 1540295949585891398) (lf 3514795) (lf 131954818023496)))) (node (node (node (node (lf 4630585349) (lf 1925344) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 1008925627905638600) (lf 3326247)) (node (lf 936828446616682632) (lf 680003) (lf 1876069) (lf 3490133)) (node (lf 105014032031895) (lf 972891882211819656) (lf 62129856946225) (lf 14228258900)) (node (lf 828759099802173604) (lf 132505178579145) (lf 16980598971) (lf 109962437656616))) (node (node (node (lf 4764803079) (lf 16107159664) (lf 4764803079) (lf 4764803079)) (lf 828761849185206420) (lf 123709890978005) (lf 3473717)) (node (lf 1220629) (lf 117111747322053) (lf 15973761190) (lf 3391845)) (node (lf 417827) (lf 1679437) (lf 1153054011731837104) (lf 15302099044)) (node (lf 3288703013) (lf 14698586323) (lf 139104127525053) (lf 12080472116))) (node (node (lf 2751537157) (lf 16845873339) (lf 9298167940976811344076) (lf 3473729)) (node (lf 954862087049461892) (lf 47833655336967) (lf 2056427) (lf 3482023)) (node (lf 125905692598437) (lf 15906480269) (lf 811059) (lf 1294443)) (node (lf 7449485359) (lf 121510599237829) (lf 3162371) (lf 1925187))) (node (node (lf 1155085) (lf 139100906021021) (lf 141302345490653) (lf 3162443)) (node (lf 981886983818403986) (lf 44535120453641) (lf 139104127590573) (lf 3473789)) (node (lf 11745435815) (lf 16040714439) (lf 8523800663) (lf 14362632278)) (node (lf 7583703085) (lf 119311441649815) (lf 3391763) (lf 15034122324))))) (node (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 97318390276241) (lf 999917878962077846) (lf 3424537)) (node (lf 918828892453707908) (lf 851282596235411612) (lf 141302345474265) (lf 3342667)) (node (lf 103914386137229) (lf 12101532526851584983048) (lf 69826572574799) (lf 3408255)) (node (lf 22542605918217) (lf 1712209) (lf 2097336) (lf 1925155))) (node (node (node (lf 10000343173) (lf 15772450916) (lf 10000343173) (lf 10000343173)) (lf 11363716799950764785700) (lf 14967087323) (lf 3506473)) (node (lf 1204243) (lf 1859779) (lf 107598678076771388835266596) (lf 3473751)) (node (lf 122606218043535) (lf 745551) (lf 13577312605488510992464) (lf 16912613500)) (node (lf 385069) (lf 123709085524113) (lf 14020088513050675347548) (lf 11275165736))) (node (node (lf 13355786375) (lf 20804714546) (lf 139103053766813) (lf 3424567)) (node (lf 5704425477) (lf 125907571875973) (lf 62129454227497) (lf 3211625)) (node (lf 1859747) (lf 7315628109) (lf 1007733) (lf 1278078)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 1153060608667254972) (lf 13422362691))) (node (node (lf 92918464454791) (lf 16845856923) (lf 1576312102422495310) (lf 3260741)) (node (lf 117657878806662) (lf 14430052551) (lf 68727060930637) (lf 3424627)) (node (lf 125906229436549) (lf 7449747535) (lf 2056371) (lf 11275624488)) (node (lf 16040468655) (lf 990909030104334484) (lf 3260675) (lf 1032259)))) (node (node (node (node (lf 1335431) (lf 14362173526) (lf 1335431) (lf 1335431)) (lf 1080961229026328744) (lf 123709622509769) (lf 3244315)) (node (lf 113810124972175) (lf 1135011022027194524) (lf 1153045214564942040) (lf 3211601)) (node (lf 846763051944411276) (lf 110514274869385) (lf 16175194319) (lf 1278096)) (node (lf 10920940892388331929608) (lf 123709085573321) (lf 2056315) (lf 16912449571))) (node (node (node (lf 13221601413) (lf 16107044971) (lf 13221601413) (lf 13221601413)) (lf 101716973740197) (lf 14698569883) (lf 3244331)) (node (lf 12013707411) (lf 55531042054213) (lf 129757741858980) (lf 3277149)) (node (lf 999886538786652302) (lf 1679555) (lf 141303419363565) (lf 11275567144)) (node (lf 1532077) (lf 8855446076609906966672) (lf 14020088509751603462204) (lf 12080144436))) (node (node (lf 13355901063) (lf 12416622761) (lf 139103322218701) (lf 3359035)) (node (lf 99516339626131) (lf 125908377182341) (lf 893035) (lf 3211631)) (node (lf 55528088969221) (lf 15906513101) (lf 974947) (lf 12080889908)) (node (lf 12684992677) (lf 12544200348022960848916) (lf 1720444884832075870) (lf 14362001475))) (node (node (lf 110510650499205) (lf 8389107771) (lf 123710025162959) (lf 3342663)) (node (lf 155037179535378) (lf 13893165191) (lf 110016382146554406048989228) (lf 3449251)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 137454121795762) (lf 1335363)) (node (lf 16040583343) (lf 12618104422856248672326) (lf 3416479) (lf 15034024008)))) (node (node (node (node (lf 873787397950718084) (lf 14362329174) (lf 873787397950718084) (lf 873787397950718084)) (lf 483379) (lf 15101272277) (lf 3326245)) (node (lf 114908697043081) (lf 1597507) (lf 1859683) (lf 3391829)) (node (lf 8117414155484147122316) (lf 972891882211819716) (lf 1080995317913600174) (lf 12080775220)) (node (lf 101716168335497) (lf 123709085573265) (lf 8523833435) (lf 98967321215016))) (node (node (node (lf 7231862348606289805445) (lf 1032299) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716973625493) (lf 68725718556749) (lf 3375413)) (node (lf 12013756563) (lf 55531042021381) (lf 15235342503) (lf 3514795)) (node (lf 8191210140077751713934) (lf 1925327) (lf 141303419347121) (lf 14228357204)) (node (lf 1925295) (lf 5704933395) (lf 141304224653533) (lf 117659824472116))) (node (node (lf 2751537159) (lf 12819341499) (lf 121510330736797) (lf 3375425)) (node (lf 117108525670533) (lf 8412670172895966150788) (lf 1941739) (lf 3408241)) (node (lf 88255274378863047984037892) (lf 13758931085) (lf 1007699) (lf 14362591318)) (node (lf 15906218125) (lf 121510330785989) (lf 141304224686305) (lf 15301640259))) (node (node (lf 900812293645844612) (lf 11658900734477227950124) (lf 122609976598687) (lf 3457353)) (node (lf 120407194837147) (lf 44535120453701) (lf 139104396091597) (lf 3391869)) (node (lf 3154436103) (lf 14966989007) (lf 7852564565) (lf 14227767331)) (node (lf 62125695688745) (lf 1540295950055694406) (lf 3547567) (lf 138551887888456)))) (node (node (node (node (lf 2483200005) (lf 16107962480) (lf 2483200005) (lf 2483200005)) (lf 12550824083) (lf 1794139) (lf 3375401)) (node (lf 7674638247921714299016) (lf 811075) (lf 57731139018789) (lf 3539285)) (node (lf 122606218076311) (lf 972891882211803272) (lf 62129856913489) (lf 14362476630)) (node (lf 792726454291169416) (lf 114912724066449) (lf 16846119099) (lf 116559507521576))) (node (node (node (lf 4765048839) (lf 16912466044) (lf 4765048839) (lf 4765048839)) (lf 846776247694688404) (lf 139103322218715) (lf 3506485)) (node (lf 3556941843) (lf 125907840344261) (lf 15168225446) (lf 3424613)) (node (lf 811043) (lf 5436448837) (lf 1085498367919390896) (lf 1278059)) (node (lf 7315267629) (lf 14295916691) (lf 1153060609606910172) (lf 15772057652))) (node (node (lf 4899020805) (lf 12819325107) (lf 9298154428528259072156) (lf 3506497)) (node (lf 118208171532435) (lf 12027628456416746422278) (lf 1941613) (lf 3506545)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 679987) (lf 16107421808)) (node (lf 7449468967) (lf 119311307415701) (lf 3187075) (lf 16107044931))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 123710025179345) (lf 3195211)) (node (lf 981886983952621714) (lf 57729259986953) (lf 8855504637150434525356) (lf 3506557)) (node (lf 11342766215) (lf 13893165199) (lf 1040503) (lf 1835043)) (node (lf 7583703081) (lf 118211661586583) (lf 3277077) (lf 125358553464916))))) (node (node (node (node (node (lf 1335429) (lf 14228111444) (lf 1335429) (lf 1335429)) (lf 132503030833321) (lf 999917328870719638) (lf 3473689)) (node (lf 87420906365063) (lf 1135011022429913260) (lf 141302345474257) (lf 3440973)) (node (lf 121506572181645) (lf 12101532530700077023240) (lf 69826572574767) (lf 3441023)) (node (lf 10920688686960707141640) (lf 62127843434569) (lf 17181638840) (lf 1925283))) (node (node (node (lf 11074084997) (lf 131956697071716) (lf 11074084997) (lf 11074084997)) (lf 11363716799950764785684) (lf 16846135515) (lf 3522857)) (node (lf 10109185075051814354963) (lf 1613893) (lf 107598678076773038304034852) (lf 3490135)) (node (lf 122608365592727) (lf 745539) (lf 13577312605488510992432) (lf 1179774)) (node (lf 483375) (lf 132505178546321) (lf 14020088513050675347516) (lf 131952670539816))) (node (node (lf 11208351879) (lf 170432221560870) (lf 123709890928845) (lf 3473719)) (node (lf 5704687637) (lf 125908377247941) (lf 57731139051561) (lf 3228009)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 958547) (lf 1294371)) (node (lf 12685025453) (lf 1744981) (lf 14093884496544902529118) (lf 13423370312))) (node (node (lf 110510650499207) (lf 9224227824150620029082) (lf 1576329145188302926) (lf 3293509)) (node (lf 117658348609670) (lf 118210990497927) (lf 68727060930605) (lf 3506547)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 1859795) (lf 12080021539)) (node (lf 12819226791) (lf 990910679573102740) (lf 3293443) (lf 1597566)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 15101272279) (lf 3277083)) (node (lf 113811198713999) (lf 12819316910) (lf 1153045214564942032) (lf 3260753)) (node (lf 990878240020267148) (lf 119310502125705) (lf 16175194287) (lf 1294480)) (node (lf 10920940892388331913224) (lf 132505178595529) (lf 8523849851) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 16108052592) (lf 11074183301) (lf 11074183301)) (lf 101716973740181) (lf 9224371956933029675162) (lf 3260715)) (node (lf 14161191059) (lf 46734143692805) (lf 125909249589412) (lf 3211615)) (node (lf 999903581552459926) (lf 1794253) (lf 141303419363537) (lf 12080873524)) (node (lf 1925293) (lf 1728595) (lf 141304224768237) (lf 13087703092))) (node (node (lf 13356032135) (lf 12416614568) (lf 123709890863261) (lf 3522875)) (node (lf 117108525670547) (lf 7822338331541218279556) (lf 909419) (lf 3285391)) (node (lf 55528894341157) (lf 14027432077) (lf 974931) (lf 1294403)) (node (lf 11611185293) (lf 12544308438262509879316) (lf 1720444884563640414) (lf 14362894422))) (node (node (lf 110512261111941) (lf 4094074925) (lf 123710025162911) (lf 3375433)) (node (lf 155037179789339) (lf 14430036103) (lf 139104396091621) (lf 3187075)) (node (lf 1368103) (lf 7449731087) (lf 8389566565) (lf 1597603)) (node (lf 16040452239) (lf 1540282755446358086) (lf 3449251) (lf 125357748158536)))) (node (node (node (node (lf 1089541) (lf 15302656100) (lf 1089541) (lf 1089541)) (lf 417811) (lf 14564368585) (lf 3211559)) (node (lf 114910844559501) (lf 565315) (lf 13060772240729089523746) (lf 3424597)) (node (lf 990895282651824268) (lf 936859236700815496) (lf 1974385) (lf 1179715)) (node (lf 101716705222821) (lf 132505178595473) (lf 8523833403) (lf 11274838056))) (node (node (node (lf 1105927) (lf 1925246) (lf 1105927) (lf 1105927)) (lf 846777897163571364) (lf 1567320846287716428) (lf 3391797)) (node (lf 14161240211) (lf 97926090784102505085681668) (lf 16040648871) (lf 3309923)) (node (lf 303139) (lf 1794243) (lf 141303419117745) (lf 14362574934)) (node (lf 1053944579064430754) (lf 5839151123) (lf 141304224653501) (lf 15033860148))) (node (node (lf 4899020807) (lf 12685107379) (lf 139103053717661) (lf 3408193)) (node (lf 117110136348821) (lf 1630279) (lf 1958123) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 15906611405) (lf 1007667) (lf 1835166)) (node (lf 1433647) (lf 121510330785941) (lf 17248952545) (lf 15302418532))) (node (node (lf 900812294115631238) (lf 103916399665309) (lf 1008928926708973774) (lf 3490121)) (node (lf 102814874558611) (lf 57729259987013) (lf 139104396091565) (lf 3416479)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 7852564533) (lf 14228414548)) (node (lf 7583703087) (lf 12618104422856248672326) (lf 3383707) (lf 13422805064)))) (node (node (node (node (lf 4630683653) (lf 16913268860) (lf 4630683653) (lf 4630683653)) (lf 837768498751226002) (lf 6376104027) (lf 3408169)) (node (lf 936845489248256140) (lf 1614019) (lf 107598678076773038304280644) (lf 3359063)) (node (lf 105014032031887) (lf 630851) (lf 62129856913457) (lf 1835152)) (node (lf 828755251310133384) (lf 132506252353741) (lf 1135045110511911098) (lf 117659019165736))) (node (node (lf 9597689991) (lf 846777897163456660) (lf 123709890977949) (lf 3522869)) (node (lf 5704425491) (lf 112713432342661) (lf 15973531814) (lf 3457381)) (node (lf 1351843) (lf 6241787981) (lf 1153054011731607728) (lf 1925276)) (node (lf 4094009381) (lf 14698602707) (lf 1153060609606910140) (lf 131953475846196))) (node (node (lf 40134925950981) (lf 12819325083) (lf 1826911) (lf 3522881)) (node (lf 118208171532423) (lf 12027664488512300269574) (lf 68727060930661) (lf 3539313)) (node (lf 125906229469349) (lf 1695823) (lf 111830139851395718072385586) (lf 16912728188)) (node (lf 11879702695) (lf 990910679573217476) (lf 3195139) (lf 16107724912))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 141302345490649) (lf 3244363)) (node (lf 86322065875085) (lf 44535120437257) (lf 9298240007368015970476) (lf 3539325)) (node (lf 11745419399) (lf 16040845519) (lf 974935) (lf 1835171)) (node (lf 97318524493969) (lf 999917878962176198) (lf 3293461) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe069815d047d 0x15f4420c58f0b95 0x21161d883f09087 0x211e0e681cf0219) (w 0x21262d285550795 0x17bc2f886f90d32 0x130c25386bd0d7e 0x172a2f8c4df055a)) (q (w 0xe0a425c54f0aaa 0x3f42388133009a 0x21360d981e103ca 0x1b54427c6f70d75) (w 0xfd42a783ee90a3 0xfd6063822687df 0x1a7a429c2110af2 0x215e33788558e06))) (q (q (w 0x1bd242cc7030c81 0xd4408a46f58dee 0x16c000485b86aa 0x15a425d485d80aa) (w 0x45c12c80fc90bf 0x21543004861821e 0x172c2ab824490c7 0x17bc2f987070c92)) (q (w 0xce2432c6a30d4e 0xfc2433c47108d6 0x52434c5510aba 0xf7c1f08031019e) (w 0x21b6108824490d7 0x1c02437c3b1079d 0xb0c1f148718e06 0x1b5243ac0d910e7)))) (q (q (q (w 0x13bc3dc48778dea 0x162243cc7bf0f82 0x57c0cf487b849a 0x1a7c381869290fb) (w 0x220637b865690ff 0xf42441c6f10cf9 0x1b842af488590fe 0x1bb431c46e18bee)) (q (w 0x222642c8634910f 0x1a52445c5590945 0x17dc31a488d8dee 0x224617284bc911f) (w 0x100a440c8810c6d 0x1bb434b489385ca 0x225e2378400912b 0x22661f685550b8d))) (q (q (w 0x14244dc2bb07bd 0x216432a489d82fa 0x228615d83e6913f 0x1b4a111c2110445) (w 0x13bc2e248a38e06 0x18c43588682914b 0x8e2453c1a90652 0x34400a48a98436)) (q (w 0xdac1b788989157 0xf342a383d286d7 0x6a42f5863286df 0xf4e1dc83e0879b) (w 0x1702319c55b0945 0x115c1f048998502 0x110c22a8338915b 0xc641a4831a915f))))) (q (q (q (q (w 0x22ce37b86369163 0x22d622c84f50b89 0x22de34d86b50c79 0x84445cc3d10452) (w 0x1b6c34c48bb8af2 0x128c1e888bd8d7e 0x23061738402917f 0x22e2461c6b50d35)) (q (w 0x9342c248c58af2 0x4fc0a0819e918f 0x232e26e85c49193 0xf42466c599085d) (w 0x18c40d448cf8aba 0x228e45187008c63 0x5f40d048d18b92 0x2356228889891a7))) (q (q (w 0x235e1e180f9085d 0x52425c84b07e1 0x1faa3a4c7490ea2 0x1be23a8c2eb05c6) (w 0x21aa443c227110e 0x1bb437c486b915e 0x22ae06c88aa915f 0xa2c18e80270479)) (q (w 0xaec1f384530696 0xeec1de8339002a 0x109c2b644538ad6 0x5419c821b11b3) (w 0xf8c1f082c30576 0xf9a229c8ab08a6 0x5422a82bb01aa 0x21ac1dd83bd0672)))) (q (q (q (w 0x237622a88a091b7 0x167a46fc3bb0672 0x23860da81b30852 0x16a412188590de5) (w 0x172a471c58f0afa 0x1bdc30f48e588be 0x624474c63711cf 0x52c0fe84c5044a)) (q (w 0x23b61a984fe91d7 0x4ac1bc842b08ed 0xb04257442b8266 0x23be2ce856c88ef) (w 0x237a478c5f50dfd 0x6cc229886b01ae 0x50412681810356 0x1b32229c4170b12))) (q (q (w 0x237e28483291106 0xa8417883b910d5 0x1622435c04f0282 0x23d60c188f3849e) (w 0x19ca47bc6ed0d45 0x23c42d348f98dda 0x1bb432248f18c96 0x90c47dc7070c8b)) (q (w 0x1bac2f048fd8b96 0x12bc0e884fe91ff 0x7440d149018956 0x6da481c4ff0396) (w 0x1bb4310490584fe 0x241613c8904920f 0xca400088ff0cfd 0x242637985a691ff)))))) (q (q (q (q (q (w 0x242e2fb8641048d 0x892486c2cd1201 0x1bac33f490f8422 0x244e13485a69223) (w 0x245634a86f70ce1 0x10ba48bc06b0345 0x90a48cc0f5088a 0x13e4256491b8afa)) (q (w 0x247e1088242923b 0xa0c0db49218afa 0x97c147427b84f6 0x17a212fc133025a) (w 0x86c05c42838bd6 0x72c29a88ec8bd3 0x57c25681a3095e 0x157412145eb849a))) (q (q (w 0x248e2ac849e91db 0x17b434a86bb0796 0x24960a081808bdb 0x1ad43534927809e) (w 0xc72495c6491253 0x334454492d80da 0x24be41f80151153 0x24c6262814b0311)) (q (w 0x1a8c2f787071081 0x1a8e1d8857b07da 0x23962be858f11c9 0x93a499c5990ad9) (w 0x163c2d4493582f6 0x24e637985a8926f 0x24ee31e827110a5 0x1a5c2f786f90b49)))) (q (q (q (w 0x14e249fc3cf127b 0x160a4a0c53f0396 0x250428049438816 0x64c0c049418a72) (w 0x24ac123419383be 0x25162fa86789257 0x19da4a3c4e70b4d 0x252e31289498d6a)) (q (w 0x182a4a6c51b0b4d 0xab41e5460b8bea 0x254644a86f8929f 0x137415385a506de) (w 0x254e2b884ad095e 0x1a6c2d48555079d 0x18f42f785f30df2 0x9c442989558c72))) (q (q (w 0x178400049578ae2 0x15c44aa45e38bc6 0x17bc34b83ce92ab 0x16a411386f90aba) (w 0x1a522f7c57112aa 0xd34280469591ce 0xc1234bc53b0a7e 0x137c3f948e7898e)) (q (w 0x155c12349598fde 0x25761df88ee92b7 0x1ee2473c06111cd 0x16924afc7b1055a) (w 0x17d431349618686 0x192e2fa864a92c7 0x8a24b2c17b036d 0x18fa4b3c0c70422))))) (q (q (q (q (w 0x255411345f58bea 0x255606389568c7f 0x6a231fc5710c7d 0x15542d249578c5a) (w 0x15c434986f3079e 0x155c2ae893e92d3 0x154c24f496b8ae2 0x25be263882692db)) (q (w 0x6da33fc67f0651 0x1b624b8c27d04ee 0x130c18046d98db6 0x3d42174973855a) (w 0x24c60fe893092eb 0x1d24bbc84f0c3d 0x73411c4979804e 0x15e4063822892f7))) (q (q (w 0x19d636d867492fb 0x31c397497f8c0e 0x2d605a821e9303 0x172a4c1c91507a1) (w 0x190438082430aae 0x13ec25649858bee 0x26264468602930f 0x176e2ee85db0001)) (q (w 0x9222eec24d125d 0xfcc35385f30c92 0x1a9e42a86348be7 0x181c497c6db0c45) (w 0x263649583f29317 0x25f24c7c57f0422 0x15b24bec1370276 0x3d419c49918786)))) (q (q (q (w 0x181637686049327 0x9020c9c1410325 0xfca120c2490aa2 0x105c17842498afe) (w 0x265e1dc8400932b 0x13c15082e308a5 0x105c2c44453896a 0x23b647683f29333)) (q (w 0x23b24cdc2cd095d 0x1a7e2bf86410d3e 0xef411e80330029 0x22ac1f083e70ad6) (w 0x17de2fb869e933b 0x5040bd89710bb9 0x267e13885a68bbb 0x236a4d0c0f10221))) (q (q (w 0x50415082f1082e 0x102c43548db809e 0xf9a435c8db05ca 0x250c4ca48db859a) (w 0x129a4cac2a10b06 0x23f24d1c6b50d82 0x1c0c30e48fd8afa 0x174429f46418c82)) (q (w 0x269e1de88ac934b 0x26324d4c0f50221 0x2ac096498d8afe 0x26b626f85a49357) (w 0x99613282630ad9 0x220e19488830d5d 0x1bea4d7c259050d 0x155c31185a70db6))))))) (q (q (q (q (q (q (w 0x9c42b988eb1262 0x1bf44d6462389be 0xa240d6828c91d7 0x171c4518526835b) (w 0x263a0fac50703ea 0x222411342898762 0x171e44f8240851b 0x169a44fc4190b05)) (q (w 0x103c2c14887910e 0x205414488069363 0x160c144c40f082a 0x13240c649b385ae) (w 0x1c0c41d861d03fa 0xbc41b9869f0a7e 0x77c030840f102a 0x231c0c087ab0b06))) (q (q (w 0xb5c0a089b30f86 0x208444f87f70542 0x12de25b816f009e 0xbc4153832b1201) (w 0xa8416b840f060a 0x4bc1be89929367 0x219e15088670266 0x23ca4c9c46f0915)) (q (w 0x189435a86771366 0x1fdc03084c9031a 0x7f41108837009e 0x20f43d586231056) (w 0x23ca311c16f1076 0x12d431189b58832 0x20842e982210bae 0x12b44154623896e)))) (q (q (q (w 0x20524dbc4dd09be 0xf8417583af131e 0x201c3a2844b10d6 0x5bc11388530176) (w 0x9c42b9883705ae 0x12dc41085d3107a 0x152c48f498f8422 0x1bb432186f90b4e)) (q (w 0x263c31b86390dee 0x5bc2c48191136e 0x15cc2eb883b096a 0x20842e9883d04e2) (w 0x5bc1448623096e 0x12b2144c82105ae 0xc12311c4af06a6 0x184156818d1296))) (q (q (w 0x20541d8898c8c6f 0xb5c31b87f705ca 0x252e15383e68c73 0x16b42a98431093e) (w 0x1bdc37c86bb0b4e 0x634310861f0dda 0x114c45587f700c2 0x13c150814102de)) (q (w 0x137c2b781fd106e 0x20ec26285d3107a 0x1eac25b88210bae 0xa243e18589049a) (w 0x20542fb86f288a7 0x1fdc2ab82e50b4e 0x114c40386370c72 0x15bc0fe82d702de))))) (q (q (q (q (w 0x13142e9883d09be 0x12dc41085d71076 0x1f0c2c4824d0f56 0x17dc30e44538512) (w 0xb9442e8815031a 0x18dc31c87f7042e 0x16b63f2879105ae 0x16b4403844b1339)) (q (w 0x1d1431686eb0bc2 0x9a413682730352 0xa840b784c508a6 0x174c41e8791106a) (w 0x13c0a0818103ae 0x162412687ab03fa 0x175c41d82890f86 0x1d12229c4b71042))) (q (q (w 0xdcc24545ad8896 0x1d14435844b06f2 0x24022fbc821106e 0xa9c393809f0102) (w 0x19dc1838305070a 0x1840c686250d6a 0x18e641d81fd106e 0x12ac1d2830d0141)) (q (w 0x1bcc2d384dd0e4e 0x263434f85570e06 0xb5c17288150762 0x18e43a246bb8ae2) (w 0xb5c35d87f70992 0x149a31cc83b107a 0xe1c255850b09ba 0x19dc1828307054e)))) (q (q (q (w 0x189437686b50dae 0x184264818d0c42 0x3ac06281568a17 0x2174300861d030e) (w 0x263434f82170e06 0x1fdc17288150762 0x184436685e10a16 0x18b437786f10dd6)) (q (w 0x9cc0d486290c56 0x17dc403863904da 0x7a40fe84531056 0x9340c087ab03ae) (w 0x5040b785890326 0x20d425a804f05ae 0x174c41e87e50f22 0x1f0c25b85d71076))) (q (q (w 0x26ca229c8210512 0x6344158627128a 0x7f403084c90c6e 0x201c41d883705ae) (w 0x142e20c87f7082a 0x142c3d585dd0e89 0x5bc14487c308a6 0x20dc25a804f0542)) (q (w 0x12dc41085d70ba6 0x114e09987568513 0x128225bc41b0b11 0x102c2c4450b8ab6) (w 0xbac171841a8bbb 0x17de030818c8bc3 0x234429346218992 0x18a604580a08c4f)))))) (q (q (q (q (q (w 0x161a316c8a30a51 0x175c2c24587882a 0x18e624c84bc8c6f 0x1af233bc9150611) (w 0x129c2d3869f915e 0x1b3623683fe8d77 0x21761df846907fd 0xf42435c3c10805)) (q (w 0x222e2ba82ad1116 0x22ae422887f079d 0xf42457c0610e31 0x10642c448d18aea) (w 0x25160a3823e922b 0xc124c7c37b0a29 0x103c2c4499d90ae 0x26de37686d69367))) (q (q (w 0x1af24dcc6d30a51 0x22f424f46bd8dda 0x1c064478700917b 0xbcc1d8895f07a1) (w 0x26ee26f85a6911f 0x1aee15684df0d75 0x1a6e26f89a30d35 0x16ae253869f0b55)) (q (w 0x19ca35fc6db0d7d 0x2ec4a24673936e 0x159411c46db84d2 0xf4421880bb0b82) (w 0xb5c25e49458796 0x3cc13349a382de 0x26de204899684cf 0x6060f3804b0301)))) (q (q (q (w 0x12f24dec4ef0b7d 0x21dc29549bf808a 0x24f41e548778b4a 0x27062b48236927b) (w 0x21da141c2830001 0xe9405048778b1e 0xa2e0d9828a9387 0xc6a4e2c1650475)) (q (w 0x25ec11d49c785d2 0x260e4c1830492f7 0x197a4e4c1fd0e45 0xac08b465f8cc2) (w 0x273604683829397 0x38e073800b01c5 0xf42073c5710d75 0xbe41e8469b8d36))) (q (q (w 0x273e24c84b88d77 0xc52455c3b11155 0x215c18349d1854e 0x39e2c780e693a7) (w 0x13024eac4190b15 0x244433149d78ac2 0x20a2331c2b90652 0x5a2488c7f5055a)) (q (w 0x6020e7c02b039e 0x4fc0e741818282 0x87e0a1821e839f 0xbc22cfc4db0b3d) (w 0xa8c1e242f18542 0xb5614f82d4878b 0xb42167c29f059d 0xa7c16942d1853e))))) (q (q (q (q (w 0x145626b851485a7 0x13fa27ec4d509f9 0x135428044ff89aa 0x5a609f81688a03) (w 0x5aa0b3c13f02cd 0x4fc0b6416b827e 0x2d613180b482db 0x13b24c7c4d7131d)) (q (w 0x4e40bb44ed899a 0xae614b82b882ef 0xb7216fc29905bd 0x4dc0a942dd8532) (w 0xade14b82b682a7 0x125a284c4cf0a11 0x4dc0aa449789a2 0x55e09b815682ab))) (q (q (w 0x259a4ecc06911a5 0x15f42e549678af2 0x2776208858893b7 0x240a432c57d10c9) (w 0x130c073490389aa 0x17c62b785f081cf 0x24fa1b5c46306d5 0x15bc2d5493f8ae2)) (q (w 0x21360f1884c8b57 0x22f3c5e70001 0x179400045df8bbe 0x29e2fd80a68003) (w 0x6a22f2c62b0351 0x193412941a98c5e 0x94e32782528bf7 0xca2315c67b0651)))) (q (q (q (w 0x1a04194462f8cfa 0x193e34183288c9b 0xd1a194c6850651 0x1a241b843478d0e) (w 0x125e35b849686e3 0x157a33dc6e30abd 0x1ba42af467d8dca 0x157e373855e8d03)) (q (w 0xdc22fdc7030bf5 0x1bdc05343718e06 0x19ee37b867a814f 0x182233ec6ed0cf9) (w 0x198412946098d6a 0x18ae377862a84a7 0x17922efc6f10bbd 0x1bc431745e58de2))) (q (q (w 0x17e637585f88c5f 0x1b1a330c6eb0cd5 0x1b3c332466b8dd6 0x1a0e367868e8ccb) (w 0x6a2000c6cf0001 0x1b3c32641a98d9e 0x17fe35885fe8c9b 0x179a333c6b10ccd)) (q (w 0x1ac432745e78d62 0x185632986148c9f 0x5230dc6530c35 0xa8c00a43318662) (w 0xa7e14f80148547 0x5214ac2950029 0xa9400a42a18542 0xcb61968014854b)))))))) (q (q (q (q (q (q (q (w 0x5219bc3370029 0x1f5c00a46538f32 0x1a1e3e380148d0b 0x52344c7cb0029) (w 0x1f9c00a468f8fc6 0x1ad63ef80148d63 0x5235bc7cf0029 0x1ebc00a46c78fa6)) (q (w 0x4e0098338802b 0xce2367c76f0671 0x3c19c40098012 0xce63c386ce801f) (w 0xa5205ac1430169 0x51415242958eda 0x125e09e8496854b 0x1a12329c7650ca5))) (q (q (w 0x1dcc34346858f06 0x1a263bb86888d0f 0x1ac2347c78f0d1d 0x1e2c35a46b18f26) (w 0x1ade3bd86b68d6b 0x52363c77f0d8d 0x15ec1b540158ed2 0x1b3e005884c86d7)) (q (w 0x18ce0a586330449 0xf9c1de82c30545 0x5a2371c44907c2 0x1b9611d897b004e) (w 0x15dc459884f0c65 0x1b9e42784a08c67 0x17d435e850b0449 0x137c2d386ff0df2)))) (q (q (q (w 0x1ba62b9814b098a 0x912375c56f1375 0x1bbe38586ed8c96 0x15042cd82070509) (w 0x81e27785c50b7a 0x1bc627e81d30b81 0x1bde0af821b0475 0x1c0e41582ad0fed)) (q (w 0x16f23b2c2710e5d 0x219442246f18de2 0x1dce35f84a08edf 0x1ba411285530c76) (w 0x137c0a58577098a 0x912374c6e90aae 0x7bc04c4787841e 0x1ebe01782368f33))) (q (q (w 0x1bd425085530b49 0x23fa3e3c56f109e 0x9123e5c3b50766 0x233c113450b8a16) (w 0x18fa3e7c8b3111a 0x6222f7c5ef0aae 0x15942e1463f82de 0x1fc040823d09fa)) (q (w 0x149a3e9c117039e 0x6223ebc4cd099e 0x24623efc139026e 0x1f8e2cc8473077e) (w 0x86c1e080dd0171 0x8f23f3c0cd01e2 0x9123c3c0bb0f0e 0x153c122484d842e))))) (q (q (q (q (w 0x23fe2ae8244919f 0x194248cc59b0b81 0x17f20d4c2750352 0x36414a40018002) (w 0x3641f0427581a2 0x18415683088bfb 0x2400786b08ca3 0x1fc04c497b906e)) (q (w 0x137c24f49bb810e 0xa5c14e87d50fc2 0x134c2d3883093bf 0x163c37549e1899a) (w 0x279640287fd13c7 0xb424f3c0bb07c1 0x45c1f28355005a 0x37c46049e981ae))) (q (q (w 0x27ae2c985a89183 0xf2a4f6c1db0b91 0x27b24f7c29b052e 0x129a4adc1d912b6) (w 0x18ac345401f803e 0x135c0f589048d17 0x76412049f18282 0x13a415985ec93e7)) (q (w 0x27ae13689ea93eb 0x13a419e896d0b49 0x600080ca93ef 0xada4fcc55b0489) (w 0x53400f42b7867a 0x1ab405f8438803f 0x10e633f864d0bc6 0x27ee11e85650b81)))) (q (q (q (w 0x12e24fec345093d 0x13742de49ff85ca 0x25b64b685a69403 0x1a12501c033053d) (w 0x28160048013001e 0x281e0a6805b031d 0x129a501c13f1405 0x134424f4a09828e)) (q (w 0x165c2e44a0b899a 0x2341cb809e941b 0x14341758382941f 0x284623a808d072e) (w 0x13b2509c0130541 0x1422276c64f0d96 0x198433f45098da2 0x7cc0fc86308d97))) (q (q (w 0x2400786b683e7 0x12e2368c80f0026 0xecc1e54a158ace 0x173c2a585cc942f) (w 0x17362cd85c28a97 0x127a2e7c2b10609 0xcf42d2869f8d3e 0x6da50cc56f09d2)) (q (w 0x166c25e84b903d6 0x17142e084f70ac2 0xf8c1a882d09437 0x140688a1d87c2) (w 0x28862cd85be943f 0xc12511c50f097d 0x13ac2d54a25854e 0x280a2d5c14904e6)))))) (q (q (q (q (q (w 0x241684a27801e 0xf841f183511453 0x28b638585c89457 0x25ea517c66d05bd) (w 0x17224bdc8370026 0x15f44c24a318afa 0xee420583e0930b 0x21c4281854a9467)) (q (w 0x174414088b4946b 0x25be264896e916b 0x28de0a1813f046d 0xb9e17082e71425) (w 0x284e11e81cf0219 0x1ad251cc203013d 0x28ee4178013001e 0x195451ec8590489))) (q (q (w 0x290615f831c947f 0xc62521c0670635 0xce2522c8b105aa 0xa9415081431266) (w 0x12e40f58924948f 0x292e2b38a49897a 0x293618d852f097d 0xc52527c3750635)) (q (w 0xc52528c31b0052 0x3441f14a5385aa 0x1ebe3d7823894ab 0xa8a52bc4270b3d) (w 0x17642c14a598782 0x297620b858294b7 0x145252fc2d70635 0x13a424f4a6186ee)))) (q (q (q (w 0x1f22531c56f0556 0x5f40ce49ef93de 0x1b0446183ca94cb 0x13a4159884894cf) (w 0x29a637a888d0ade 0x8e0508023013d 0x12ea49ec4e91279 0x241504a6b8512)) (q (w 0xf8c223843b0152 0x1c12536c04d07be 0x163c3134a6f8cf6 0x11241f3462789be) (w 0x29ce27785bc94e3 0x12644dfc043137d 0x13cc0b184ac94eb 0x29e628184ba94ef))) (q (q (w 0x16124a7c575129d 0x12642564a7b8ba2 0x29fe24c84aa94fb 0x249404581df0131) (w 0xb641b583709503 0xdae43888550a0a 0xdc620882e50629 0xf7a4cbc40b132d)) (q (w 0xf4a541c4130582 0x19bc18343d38812 0x2a1e45e83d0950b 0xf3a544c92307a1) (w 0x90a210c41f0842 0x1c5a121c1390276 0x12642b64a8b8752 0x1ba613886e8951b))))) (q (q (q (q (w 0x2a3e1ef803107c1 0x8fc11c821b1405 0x1cc407a874e9523 0x2a562bf886c9527) (w 0x2a663548a978c96 0x2a441f24a9b87e6 0x2a760b7819e9523 0x9d620a827507c1)) (q (w 0x18424783850605 0xa6412685810f2e 0x175c3ee4a9f852e 0xc141c284c9091e) (w 0xa5c14c80610606 0x163c28e85c89543 0x174c3f287dd0fc2 0xc141c2848f0bae))) (q (q (w 0x147614b82990606 0x26343ea816f10f9 0x3a41e885490aea 0x2a843cb851d00a6) (w 0x19d4350888d052e 0xfcc49487090d4a 0x14762bf82990536 0x1bcc149894d0b91)) (q (w 0x19ec37086570e0a 0xa7414d821104e2 0xa641f9487d8b1e 0x1f324a6c57f0536) (w 0xb0c1f34aa387e6 0xea42474aa581aa 0x12e2554c5d5154f 0x57c11f4aab85c6)))) (q (q (q (w 0x2abe1668a28955b 0x84413886e11271 0xa52370c29d0536 0xe4c49cc0130012) (w 0x2ace24c8a489563 0x2ac255ac1d102cd 0x12a41f24ab1873e 0x2ae616083e2956f)) (q (w 0x294a55dc2e50631 0x35414a4a5394a2 0xd3455740ab8156 0x124c3718a7108e2) (w 0x3f407d80ab091a 0x158c2e085bd04b2 0x174c20a8449151e 0x1f4414a87db0eda))) (q (q (w 0x11c41a680088157 0x230c1e846e38926 0xa6c06388530c7a 0xa043d68579052e) (w 0x966134825901f6 0x8f2371c6e30919 0xf443d680bb1396 0x223412285490422)) (q (w 0x253435486a10c96 0x3f4371840f0f9a 0x17043f2859b0afa 0xa6c3ed84510b8a) (w 0x1cc412c85d3052e 0x2a4c05587c90fa2 0x174c46a40ab852a 0x3ec2b287d101fb))))))) (q (q (q (q (q (q (w 0x2a4c05580b504c6 0x9661ca84908157 0x100a131c5f50d85 0x1d3a371c40106f2) (w 0x225a4e5c73101e2 0x272c0554897881e 0x272e17288b08157 0x2ac2538c3c51519)) (q (w 0x10c42458aaf8fb6 0x15cc43e86e10fba 0x210a370c58f0afa 0x1f942be858f14de) (w 0x84414e829b08be 0x3a41824ab18ae6 0x1a94446867507a2 0x1f141f685710d42))) (q (q (w 0x105420c87cd0f92 0xa5c14d8299081e 0x175c22f85830afa 0x27bc218848e957b) (w 0xfcc2b886a1111a 0x103c20a87cd0f92 0x160a55fc29b0532 0x2af455f8ac18bae)) (q (w 0x2abe2be85d7155e 0x3c454f89c50529 0x10c405d87310f5a 0xf444ef820f0422) (w 0x213c33d867513de 0x1d3c35086a5111a 0x1f243e283f30ae2 0x103c20a84190f9a)))) (q (q (q (w 0xa7414b829b0532 0x27163f0858f0afa 0x10c42454abd8b12 0x14ac2d28385157f) (w 0x213c35f86d50df6 0x1f542b784df13be 0x10c44a949df8fc2 0x266c3c381170f92)) (q (w 0xa540b280d300fa 0x1cc43a7871701e2 0x197c325829304d2 0x3924a9c58f0afa) (w 0x1abc099846507d2 0x1cc42f2874f01e2 0xc8c149827304da 0x1f8419387d90ed6))) (q (q (w 0x7a40f385c70156 0x141c25d816f124a 0x1c2c4ed85c90a06 0x7f44ef849912a6) (w 0x1b843d6824d0f2e 0x2abc3ee89c5157a 0x1f842c78a930fa2 0x1f322e3c0ab0afa)) (q (w 0x23dc3a7846f07ee 0xa6c14c88430e0e 0x117c1fbc7e10afa 0x1f662078aa28ed7) (w 0x2ac3e8876b0b8d 0x84446387ac8b8f 0x1324350867b0f2e 0x1f243e283ed0ae2))))) (q (q (q (q (w 0x103c20a84190f9a 0xa7414d82990b16 0xfb423f858887db 0xfb622f858f0afa) (w 0x1f542c5c49912a5 0x1e5c4a9c1fd098a 0x210c3d6870b049a 0xfb61f6845f1562)) (q (w 0x1f6614d82990fb1 0x1c2442149c58b06 0x1f742eb89c51252 0xfb62be845f07da) (w 0xa6c10885730abd 0x27162c7857d053a 0x27bc3e28431153d 0x1f7254fc4150832))) (q (q (w 0x1e5c54f8ac112a6 0x223435483ed049a 0x1eb435286750d42 0x1e5a4a9c929138a) (w 0x8ec14a8aa102ba 0x1d3c39880bb01e2 0x27bc3e283d10862 0x162420a84190f92)) (q (w 0xa6c33d820f12a6 0x163c2be829d052e 0x1a9433a86a1111a 0xfb449489c50f5a) (w 0x1f740fe858a92a7 0x16241268ac10f2e 0x15bc3e487d5082a 0x27143d689530ae2)))) (q (q (q (w 0x1f322c5c6a91252 0x126452482e5129a 0x131426487d50f8a 0x93456087970fba) (w 0x1f842e3858b0fb2 0x16243e8857d0156 0x1f842e3858b0fb2 0x254e3e8857d0156)) (q (w 0x1f644a986e10f59 0x15f42e383ed0b16 0x1f4405587e11526 0x253406388848157) (w 0x103c20a87cd0f92 0x1f921f6c2970536 0x13420040ab8156 0x31c1e8458b87fe))) (q (q (w 0xee4205858a8b8f 0x1f662e888c68dc3 0x12e40bf837f0a29 0xefc0074885897a) (w 0x22c4201840506ea 0x10c02584110636 0x2a4e2078ac092a7 0x162c2e9876b0fc9)) (q (w 0x159c3e8840f0b06 0x101454988849543 0xbbc25e804b081e 0x2abe27784ac9547) (w 0x2ac5508aa30fa1 0x2ac602584029543 0x214624f88510a49 0x21f24e2c9c50f59)))))) (q (q (q (q (q (w 0x1dac4ef487d8ae6 0x1f842c787d5098a 0x298418d476b83fa 0x26fc25c817f13bf) (w 0x1e5c3b584990c72 0x1f941748915049a 0x215c1f94abd8fba 0x1e5c2648061060a)) (q (w 0xa5c14d8299049a 0x1f142c48ac38afe 0x1f7443e87ad157a 0x1f442e985d70fc2) (w 0x2ac2c187e50afe 0x1f42055caa10f9a 0x2a7a562c57107da 0x1c242c28a9f91ca))) (q (q (w 0x1a94494888d0cea 0x1eb42b8894d0d42 0x1f243e6841b158a 0x3a41c58302958f) (w 0xa0434189451586 0xf2c21b87310d5a 0xa641f687ad07a2 0xc7c14b829b0646)) (q (w 0x1a8444687e1064e 0x1f444a686a50cea 0xc7c2a48244863f 0x2b1c4a686a90c96) (w 0x1f143e6857f0f92 0xc8c20a87d08647 0xa6c2bc85c68647 0x10643e84327852e)))) (q (q (q (w 0x1eb2191c7e50646 0x1f143f08ac50a3a 0x10642e984850f92 0x16043e8841508fe) (w 0x2a843e680ab0646 0xc8e11984ac8157 0x19ea1f6c64b1235 0xe6424545c78422)) (q (w 0x10c422589ee8d07 0x253616083e6928b 0x24e24f7c3bd07c1 0x13bc5104939801e) (w 0x24e63ed89389443 0x12ba550c1d509fd 0x11c42454ac58932 0x11c42358938958f))) (q (q (w 0x1f742be887c9593 0x174c2eb87e50fc2 0x174c1fb87e490fb 0x44a1fbc45f0b06) (w 0x9cc4a34acb8102 0x2b36227848a928f 0x12ec567c16f0481 0xfdc566873095a3)) (q (w 0x2b26564874e87ef 0x2aca569c1d309fd 0x1f143b58abd05c6 0x16241268ac30f2e) (w 0x1f9443e87ad0fba 0x2ace2c185d30bae 0x15b4213c4270915 0xb1414a821b0786))))) (q (q (q (q (w 0x2b0c49c87c5157a 0x1f6c24c89011566 0x162412687970ed6 0x21f43d687dd1592) (w 0x174c1fb85d70fca 0x109c49c42958b06 0x12645518a4905d6 0x162412687970ed6)) (q (w 0x175c43e87ad0fba 0x174c56482950f9a 0x109e1fb85830fca 0x10bc559c43f0e61) (w 0xbac49c83bf084e 0xa543e68aa31492 0x9343cb876b0932 0x1f743d68ac90b12))) (q (q (w 0x174c2eb887d0fca 0xa5605583f70b06 0x175c14981fd0fb9 0x1cc4088848d04d2) (w 0xa6c2b883d10176 0x223433c865f0156 0xa541c283030ce2 0xfde0308299052e)) (q (w 0xeec13a89c50fc9 0xc0c4a483f70f92 0x18455982970532 0x162a13ac295070a) (w 0x215c18143f7877e 0xfdc3e6857f07e6 0xa6c14c806104ea 0x1f1414a8385052e)))) (q (q (q (w 0x2af41858a4884eb 0x1f94127876b1202 0x9d41d187dd0b12 0x16840c182950fb6) (w 0xc0e0b784c084eb 0xfde49c83950e2d 0x160a13ac29504ea 0x15842b3842f090e)) (q (w 0xa541fb80ab04ea 0x9d62e985828157 0x1d3a055c0ab0fc2 0x2ac1ba893908d6) (w 0x21ec3d640ab852a 0x2ac3cb858310fa 0x2ac1d087168157 0x11fc28e40ab852a))) (q (q (w 0xc9c3d684190f8a 0xa6c1f986a1111a 0x103c3e6857f0532 0x2b0c2c284150f92) (w 0xc9c3d684190f8a 0x1a844468731128a 0x15fc14c829b07e6 0x1f842b8840f0f9a)) (q (w 0x1f9214ac4150f92 0xa543ee8637153e 0x1a9433a87e10ae2 0xc9c3d689290e12) (w 0xa6c1f986a1111a 0x103c3e6857f0532 0xa5605584150f92 0x6dc2b081c5130d))))))))) (q (q (q (q (q (q (q (q (w 0x7944828a210b7e 0x2a2c27785390a82 0xfde2e987db0eda 0xfdc3ee8ac30b09) (w 0x174c18f85750faa 0xc9c3d682950b42 0x15fc1f986a1111a 0x10643e687c90f8a)) (q (w 0xa64055840f082a 0x7f429440ab8536 0xc7e1388224852b 0xb9452489530979) (w 0x16dc018823e864f 0x12bc256891d059e 0xfde126815f0bba 0x160a213c499064d))) (q (q (w 0xf7411d451d8ba2 0x1cc64c480ea8e2f 0x67a055c0ab0fa1 0xefc200474f82fa) (w 0x12bc55a84aa8ed7 0x584257476d8ace 0x10c450047c98932 0xcbc23c47db893e)) (q (w 0xf761ee84ae88f3 0x1a223eec869048d 0x200400780090026 0x10041778a588d13) (w 0x21c44e487d880a 0x204087489d85de 0x79428a4939889e 0x57c10c8236928b)))) (q (q (q (w 0x143c100853a92a7 0x6824e2c5c504f6 0x160a500c17b0402 0xcc0b34a59882a) (w 0x12b425581cd1517 0x13bc45285bd0ac2 0xe444e64a9f8ba2 0x15242a18244939b)) (q (w 0x6dc13d85cc8a87 0x30406482828b9b 0x26ae05489aa9567 0x2ad61c68399001d) (w 0x21642bf88690489 0x2451d4abd90aa 0x8bc10f4a3b905e 0x192c34e40ad815a))) (q (q (w 0x226e223889a9587 0xa1e0d581b3050d 0x1f7a564c57d0f21 0x7f4262891b0c82) (w 0x4e42eb87890f22 0x9343b1877d0276 0x15c42c786808fbf 0x174c325878d0f22)) (q (w 0x4ec09c841b048e 0xf1c2bf83e9027a 0x4ec18f4ad58762 0x24a4422431f826e) (w 0xb0c18c4ad78c92 0xc7e2b9831e95b3 0x29f256dc2ad0945 0x5941674add89de))))) (q (q (q (q (w 0x12b4255844d15bf 0x126445284ef14b2 0x132426387890f02 0x161412687630ee2) (w 0x2b862e9889f0ba6 0x1e02571c5d3113d 0x1324263878915ba 0x2b841198ae30ee2)) (q (w 0x174c2c2824d0ec6 0x216448d879095c3 0x4ec09c818b0c3a 0x9343b18ae1026e) (w 0x1dc2570c5d30b0a 0x1d8c5708061113e 0x2b862e98585049a 0x1df2572c163130d))) (q (q (w 0x19444e4ae195c2 0x2b9e4428a48913b 0x18824ffc49913fd 0x109c3238771125e) (w 0x1e443c081fd1236 0x160c54987df0f12 0x1d8c3c2813b0272 0x17223c2c40f049a)) (q (w 0x4e42c7891b11f6 0x2ba6570878d0276 0xb3a3c2c7850ef9 0x2bb60148aeb86a6) (w 0x1e163c289b30ef9 0x162420a8ad50ee9 0x1e143bc8585122a 0x64c04589c295ab)))) (q (q (q (w 0x1dc40278711124a 0x188425d84b900a6 0x7f43a38503030e 0x1e443c4849915d2) (w 0x4dc3ef85d70f02 0x191c497824d0ec6 0x4e45648ad5048e 0xec433d47118276)) (q (w 0x4f609e813b0ae2 0x163c09e8a590ee9 0x91c3218ae10f1a 0x4e456487850ef2) (w 0x4ee3c887110276 0x1df209ec6e70c3d 0x5ec511413b8276 0x1c461bd82f08dcf))) (q (q (w 0x22cc18f47478976 0x12f218fc13b0ece 0x1e423b1c17d05d2 0x4ec3b387719242) (w 0x1e0609c831f0c86 0x1dc23c2c34d0955 0x1dc609d87670272 0x4dc4b388890485)) (q (w 0x13f209bc13b0ece 0x1d9a121c35b03aa 0x17023c4c13b12fa 0x174c52c47df88a2) (w 0x1e3409b877512fb 0xf6c53f41378f02 0x4de09b877c87b7 0x4da3c0c1ff0c51)))))) (q (q (q (q (q (w 0x174c3be41378afe 0x2484321831f0f1a 0x250c09d87670272 0x4de3c881370ef2) (w 0x4e631a88590ee1 0x4e409b87890ee9 0x4e601982ce826f 0x2d407a859f0ad9)) (q (w 0xa7424b40b584ca 0xa761ad8aa08277 0x227218fc4111395 0x15fc122449781be) (w 0x1d9e21a8a688adb 0x1f3a367c3330d9d 0x131c32847718af2 0x17b62ba85ec8ca3))) (q (q (w 0x28623bac57113e9 0x15f44ad4779867e 0x1e262b7896c8efb 0xdaa3c6c56f13ed) (w 0x15fc3ee436b88c6 0x1dc00180788f23 0x1e61de8a1e80ef 0x1e323bac4350ee9)) (q (w 0xe1c1b5478d867e 0xc640188a4486d7 0x1f76054886a8f9f 0x17144fd8563156d) (w 0x35c14084570b82 0x22760098a2690d7 0x65c188853f0a22 0xd4c0b484fd05a2)))) (q (q (q (w 0xf9411c81b70066 0x166409f81d107c2 0x136c2b185650b36 0xa0444c89fb0b8a) (w 0x45a4adc45701ae 0x8a2121c5c50486 0x19dc1e5496d82a2 0x270e1d882ad0cef)) (q (w 0x45a4e5c8b70445 0x111444c49f5839e 0xd4c2e248998b32 0x216442a879093ef) (w 0x218e43182488f23 0x286625683510271 0x15dc11482630945 0x287e0f28a6084c7))) (q (q (w 0x1712502c8251409 0x119a13fc4f704fe 0x20d4357c62f0d5e 0x215c12447e58fca) (w 0x288e270849e90af 0x289e2ac85470556 0x223421a89610795 0x113c24749618dea)) (q (w 0x7742944a69873e 0x9cc2d441d983b2 0x84451f82929543 0x37443e4a3f8afa) (w 0x2ade008800508de 0x2172316c62d0a95 0x19b416e4ac985ca 0x118423188a695ab))))) (q (q (q (q (w 0x197c1494ae1826e 0xfd2577c6ff15d3 0xe5400442138426 0x159c1f243f58742) (w 0x176e09b85da95e3 0x1f2a2efc1370bbd 0x4dc14147cb826e 0x178e09b85e28507)) (q (w 0x18c22f3c1370bcd 0x4dc1e64631826e 0x255e09b8956879b 0x229a2f2c1370bc9) (w 0x4dc0f948a7826e 0x6a609b81a883e7 0x221cc1370871 0x4dc5594001826e))) (q (q (w 0x126450c8a7e826f 0xaac24f4ab389de 0x18640bb4af3914e 0x179c3094af58bce) (w 0x3c363415582aa 0x2bde40d80130012 0x27da57cc2830651 0x74c08b49f786a2)) (q (w 0x5044b24afb83aa 0x55257ec4bf12cb 0x5561128227003a 0x2bfe0be82ef0979) (w 0x1302580c2a915f1 0x4e42564b03924a 0x1141784b058956 0x12ec02784b8960f)))) (q (q (q (w 0x2c2e26c84d71613 0x2c3633f866105b9 0x3aa587c0c701d5 0x139c4534b118c16) (w 0x63c474822489cf 0x2b561418ad49627 0x2a2e2568a8b0955 0x6be26c84d5035e)) (q (w 0x8f258ac04b1249 0x12412f4b1784d2 0x23fc1244b19809a 0x103c20c82f09637) (w 0x2c7e038831c963b 0x70e0df81c30941 0xf9a440c8810525 0x10cc2d24b2181ae))) (q (q (w 0x1840c74b238b22 0x2ac60278ab0964b 0x2c9e26c84d50959 0x2ca625d8b0b1249) (w 0x1cfa407c9b1101d 0x20cc2de881b08a2 0x2ca226ac4d509b6 0x6d626c81b509ae)) (q (w 0x9c44298a591001 0x135440d824d0f7a 0x216454a880e89ab 0x1ef440d84d50c6a) (w 0x13562c281b5049a 0x206a26dc1fb114d 0x248239fc4d50ba6 0x203e25d880182de))))))) (q (q (q (q (q (q (w 0x1bfc32584d909ae 0x2c2c58e84b89653 0x206c26c833509ae 0x9340da43358b12) (w 0x2ca437541b5866a 0x163c0da87bd04e2 0x20bc39f8833106e 0x135626a881b0bae)) (q (w 0x6d40d781910975 0xcd426a8825164e 0x1dc20d7c4d909ae 0x138445341b5818e) (w 0x21a4377433589c6 0x13562bd884310ca 0x169426bc951129d 0x138e1c4852a89b3))) (q (q (w 0x1dc2377caef0dd5 0x122a39fc0c7055a 0x285a3dec46f0812 0x63a40dc2ad0866) (w 0xe2a0fcc14903f2 0x20961b0868b8d16 0x264a417c1dd0799 0x1841844833881a)) (q (w 0x255c0b985e2906f 0x264e0fe829290cb 0x285e2c8841f0b49 0x2c2e13981fb0525) (w 0xe601d803911d9 0x85430bc5e50c2d 0xcfc29548ed82ee 0x185e30b8176964f)))) (q (q (q (w 0x236a594c3b112c1 0x5b40ce48db81aa 0x2cb602a80ea9657 0xb7401d803d0319) (w 0xdb41b18528965f 0x34c06686849663 0x23562ea88d49667 0x27f615989fd0795)) (q (w 0x2cd632686ad086d 0x169a59bc44f022d 0xf40c54b3989d6 0x2cf62c985a69677) (w 0xd9c00d82f90cc5 0x211421083f301d6 0xec41e783d10682 0xbe655487be8037))) (q (q (w 0x118c2c78b290651 0xb641944b3f88c2 0x18e01d80629683 0x2cf259cc2731671) (w 0xb6457c4b4384da 0x13745044b45855e 0x63a504c5c513f6 0x149200cc019003a)) (q (w 0x172a1b4c36106d2 0x16541944b478b2e 0x199416c82b89693 0x10dc35586ad0c56) (w 0x10cc33f42b98682 0x11443994437886a 0xb6c5a2462b8fda 0xec59d46658552))))) (q (q (q (q (w 0xd1459346ab87e6 0x1ab6598841f166a 0x2c9e16d80590609 0x59a59dc5610955) (w 0x21e453f4b4589f6 0x6bc0db4b4b8f72 0x24360d7890c836f 0x1a5a2f5c1af0bd5)) (q (w 0x6bc13d4697835e 0x25c60d7897084f7 0x219a480c1af1201 0x6bc4a04867835e) (w 0x24160d789049283 0x3a004c1af0011 0x6bc009400f835e 0x286e0d78a1a8027))) (q (q (w 0x28a2515c1af1455 0x6bc5364a29835e 0xb9e0d782e694db 0x2712193c1af064d) (w 0x6bc21349c5835e 0x2ad60d78ab4884f 0xfd22e6c1af0b99 0x6bc44e43f5835e)) (q (w 0x2bf60d78afc913b 0x55a0d7c1af12c9 0x2400a41578382 0x25960fe852a8383) (w 0x245a6c0130d1d 0x2d3e1cc838d156a 0x2d461cc838d12f5 0xc025a9c2d707e5)))) (q (q (q (w 0x7021b1c36706c6 0x12b20e0c013001e 0x194a279c15b09e6 0xfca329c0090026) (w 0x155c1124b558076 0x240078b4c96af 0x5540dd8292969b 0x9bc3184155844a)) (q (w 0x31c3db41bb84d6 0x2d5e5ab85a896b3 0x8ea5adc2db07e5 0x12420a1c143027e) (w 0x31c3df4b5d874a 0x2d8606387b896bf 0x2b125b1c4df094d 0x7fc04c4b6582be))) (q (q (w 0x43c08b811904f6 0x3cc0db4b6780fa 0x9ec08b811100fe 0x7360e685c496d3) (w 0x14fa5b5c34d062d 0x3c3294b6d8746 0x2dbe05480148ca7 0xa0a580c2af1601)) (q (w 0x6a5b8c0bf018a 0x4ca5b9c3d1055a 0x141c2e44b7583da 0x2de619f830896ef) (w 0x2dee2ea8393091d 0x149a5bec9ed0525 0x178c21b4b7f8a0e 0x29cc2778b3a9703)))))) (q (q (q (q (q (w 0x1d1e3a384bc9677 0x18dc5c1c98f0975 0x24442514b85897a 0xd0459a4b879052) (w 0x2e2629b85d88683 0x16123efc5d30fbd 0x56c4c34b8b8ba6 0xf445ad8b70971b)) (q (w 0x19244468b3f1252 0x12ea59fc3b10c86 0x1cc41e84b8f8a1e 0x67c05d80530e63) (w 0xd8c3574b91847e 0x10cc42a8949108a 0x17c435c86c1086a 0x6da5c9c2ad16c6))) (q (q (w 0x5e40d040f781ee 0xea424941798402 0xacc59a41a18baa 0x2dee2388b7a972b) (w 0x223430489290035 0x26ea5cbc6430c92 0xb6454249bb80ca 0x17545394a8586d6)) (q (w 0x2e6e27d81b69733 0x6da5cec1e10265 0xba43e74b9f930e 0x254c4e08b9e8f9f) (w 0x67c0d181df120a 0x135e26b85a88347 0x12b24a9c5d90b09 0x299c2514b9f95d6)))) (q (q (q (w 0x29e42e44a678aea 0x57c46481a29743 0x1bac37686fe8347 0x7fc0cd48c98b1e) (w 0x2cfc1224ba382f6 0x2e962bd883909aa 0x54c0d281770495 0xf4430a861b003a)) (q (w 0xdac44a8b5b0652 0x10d4219864b10aa 0x135c37f86f30df2 0xec42c780e70dd6) (w 0x92e15685750af6 0x11840748b790871 0x92442280c505b2 0x24a44a783d116b6))) (q (q (w 0x191c324888d0cea 0x2e9412582450c86 0x15d42bd83b1055a 0x1fd446487f28497) (w 0x8ec134820f0496 0x2a72125c57b047e 0x192c075824100a6 0xab41e8869d0c16)) (q (w 0x1c6221cc5750762 0x1a1c0be819f00ca 0x10e439980cd01a6 0x2ac0c1824b0176) (w 0xf242d4424b8c6e 0x190c5cb8b3f0dea 0x8ec134820f048a 0x163c2b8857b047e))))) (q (q (q (q (w 0x25c40f284be8477 0x1d3c11b819b008a 0x904599820f02de 0x2ec5cb873b048a) (w 0x1e0c2b884d50476 0x15ec12587ef1052 0x15d4543419b8156 0x1e4c4b887448477)) (q (w 0xf4456182468497 0x2e4405d820f02de 0x2e8c125823f046e 0x15d42bf87030e4e) (w 0x12dc0cd882b0762 0x178a0cdc3e9078e 0x1ae421b885516b6 0x13542518a6708c6))) (q (q (w 0x15d41d88ba50ab6 0x31405f857f055a 0x92e5b88328846f 0x10cc42a836b16b6) (w 0x2d8c2f886b9086a 0xab42ba83b1046e 0x2d8c5d242378afe 0x22fc34c855b0d7e)) (q (w 0x2ac1d8823707a2 0x20ea21cc2ad0aea 0x15d405584391726 0x7640bb44398afe) (w 0x213c32586d50482 0x13841c484a70d86 0xb6423086190652 0x9244228b710bce)))) (q (q (q (w 0xab42ba83b116b6 0x76606280bf0afe 0x213c122855b170d 0x129e35486a10c96) (w 0x1a7426bc55b0dd9 0x7641e888bf0b53 0x10e441c883d094e 0x60c1d882ad0afe)) (q (w 0x15d40cd81470156 0x10e601e8ad483b3 0x215412084a78492 0x17c636186b90c96) (w 0x1f1c30dc6430489 0x2d8c25083c90ab6 0xec405f80c50be2 0x1a6a2f8c57f0aea))) (q (q (w 0x18c124469b8aea 0x18e304892901d6 0x18c32486c10a15 0x10dc2fc869b056a) (w 0x135423185f1127e 0x15d40c183b10b1e 0x1fcc4ac87f70afe 0x51c05581d90fea)) (q (w 0x15c4ce40638336 0x75c57a8b5b05b6 0x914107823912e2 0x15fc1d88b3f0482) (w 0x5d457041d98ae2 0x1bd4585824113d6 0x1aa4350865f0c96 0xaa43328b010492)))))))) (q (q (q (q (q (q (q (w 0x118c23081d90792 0x2fc062873b09aa 0x15c40c183b10176 0x1742838af482eb) (w 0x21c40758b5b0b92 0x1a74349860b10aa 0x2c4435441d98afe 0x2c0412480570a17)) (q (w 0x21340ec83d10cca 0x2e5c23184610482 0x15fc0c183b109aa 0x20ac0ba858f0ae2) (w 0x18c3f78829104e 0x66c09f80ab0c6e 0x18e1e383e9096e 0xfa41e38b8b096d))) (q (q (w 0x9042ab81d882eb 0x192c2bf884d048a 0x5d4031419b8d3a 0x17ac57684ac80c7) (w 0x57c24c8b650b0a 0x12b40188aea82eb 0xf1c0ba41d9895e 0x1624463841b0ba6)) (q (w 0x18e1f483c700c6 0x165c10a8a6f1419 0x17c648a806282eb 0xcac2fcc2d5062d) (w 0x12fc0f2894514c2 0x1a40be89d905d2 0x280418786e68e9f 0x8640ac81b6861f)))) (q (q (q (w 0x25c40acc239047e 0xc3e18785888f8f 0x27641748531097d 0x20fc06686c702fa) (w 0x161418789710f8e 0xc3e4a987390efe 0x18a464c74f0d8d 0x179a187c5f1061e)) (q (w 0x26ea4ecc6c7006e 0xb5c12449bb840a 0x1b1c53d874e94cf 0x1ce4140883f1152) (w 0x22a4464474f878e 0x1ce4464c281107e 0xacc1a2823a94df 0x17c43a7830e950f))) (q (q (w 0xc4c2f545f180c6 0x139e27284e68e9f 0x1ce254ec5d313a9 0x1bde36386f7019a) (w 0x68c034806f153a 0x18e03185f1061e 0x15fc26a8b3f0481 0x67c0b7830f8ae2)) (q (w 0x10fc2278012833f 0x1efc11b869a8be3 0x2ac0cf81470c6e 0x18c1d887c10f86) (w 0x1bec4898110833f 0x127c11d86bf0176 0x91400a855b01e2 0x1c5459f806500d6))))) (q (q (q (q (w 0x121426f84d50e5e 0x18dc2c285890f7e 0x1f0c2c7874d033e 0x257c2bf80ab0f6e) (w 0x1f042b887b10f72 0x2dd20cfc3b100c6 0x1d1c25d804d0092 0x5bc24c8639170a)) (q (w 0x1ec405583e9061e 0x1f0c26a845f0e9a 0x145425c423780c6 0x8ee3a382f102f6) (w 0x2c045b88b971099 0x2404195823b006e 0xaa419486370932 0x118c2308237054e))) (q (q (w 0x15fc05583e909aa 0x126c3d887c10ae2 0x12dc031819f0f86 0xf2a0cfc3e9078e) (w 0x154c4754237917a 0x15c41e582371186 0xe9438a469b89be 0xec455f869a917b)) (q (w 0xc7403887148d37 0x106445e869b054e 0x1edc48a819e8d37 0xf2a0cfcb8b00c6) (w 0x1eda3edc5750fb6 0xf42031c063033e 0x2c320cfc3b10336 0x9242ad803d1446)))) (q (q (q (w 0x215435f8241048a 0x1a7434986990c96 0x22f62ba83b10796 0x2d6a475c24d00c5) (w 0x21fe1d8894f10fe 0x15d41e585a90945 0xb6442b83628b53 0x16941a1866290af)) (q (w 0x1a7437f83438796 0xa4435646638ae2 0x2d6c16d899c9227 0x26741244a238afe) (w 0x2dc419482d9133b 0x3a455fc3b11446 0x2bae1e48433086a 0x117c576c4d50f85))) (q (q (w 0x106438a83a50916 0x2ac5758b118f62 0x2cce21888eb0f6e 0x2d6c42b805d1701) (w 0x215455e884d01d6 0x1a74349864b0c16 0x15fc1d882ad111e 0x2ccc58887b90aea)) (q (w 0x23ac3db80ab0862 0x5dc0d281529667 0x184c30c82410b52 0x1a642f3864b0d7e) (w 0xab44a7887f0d3a 0x1efa0bbc57f0762 0xe9434d84910bae 0x117c2d4c4190e2a)))))) (q (q (q (q (q (w 0x2fc06281770f62 0x23ac3db81830156 0x5da30cc8eb15da 0x1ec442680eb00ba) (w 0x1a742d4864b0c16 0x186445583cf08be 0x15fc05583b11666 0x1ee42ba87b70306)) (q (w 0x3c11d45a991d6 0xe5437885610b32 0x174c24787150752 0x2cd419d86198f82) (w 0xec422f841f10ae 0x10c43db83e90156 0x1a6e17983c911d6 0x15fc43fc76f0f85))) (q (q (w 0x2cfe44f87b09667 0x1f042e98b330d36 0x1a6e47587b70b52 0x2cd4122855b150d) (w 0x1a7420f88570c96 0xec4156888f1666 0x2cfc3dc85750afe 0x1f042e980ab0d36)) (q (w 0x1a6e47587b70b52 0x2fc0628177167d 0x1ec20bbc5d30306 0x1efc1d287c30336) (w 0x1c542288aa9091e 0x22ac1e7845f0e5e 0x1f042e9869b02ee 0x15fc05583b10b52)))) (q (q (q (w 0x1ee42ba87b70306 0x2154533417791d6 0xf4434985a98c72 0x1f0a34dc5710762) (w 0x3ac02b8b0108c6 0x199412486a90c16 0x2bb40b783b10d36 0x2bac5cb884d0482)) (q (w 0x10cc2b8849b0afe 0x1a6e21887b71622 0x29e2455c2cf1201 0x8ec36e852502fa) (w 0xe5424c89490f7e 0x3a438a83091552 0x174c24782f307d2 0x299e28189ce8477))) (q (q (w 0x1b64180852505ae 0x8ea543c6470cea 0x215c59a8345067e 0x1edc1d8845f083e) (w 0x5dc34d87c10862 0x21fc1e488eb0156 0x67a1e4c8eb0afe 0x1efc543819f8a86)) (q (w 0x1c541c283451552 0x174c218848f166a 0x117c3db869b0f82 0x2cd242bc463083e) (w 0x1a6c23188570552 0xf2443f87c3083e 0x60c05581770afe 0x1f042e98b3f11d6))))) (q (q (q (q (w 0x1edc05581770d36 0x5bc2d443c991d6 0xec41e5830f0d26 0xdc5b8430f8ae2) (w 0x13740c8893f0e8e 0xca424c8a7f095e 0x163c18782a70552 0xf240bb80ab0762)) (q (w 0x1dbc230846305e6 0xc3e1f480630afe 0x12b41a48161059d 0x16a62de85610956) (w 0x2c04124805713a5 0x16a426e823b0cca 0x2fc228848f070a 0x5dc05583b11302))) (q (q (w 0x117c230846305e6 0x174c1e3857f0ede 0x23ac3db830f0f82 0x1c540cf82f88477) (w 0x117c1b7869d0c96 0x9220cfc57f0ede 0x18e432482d71252 0x12bc1e781910a86)) (q (w 0xa9c5a584990336 0x5dc24d80ab0762 0xc3c0c180630792 0x1cba031c23b11d6) (w 0x8ec031819f08a2 0x60c055830f0f82 0x18e1e488eb0f6e 0x5bc0cfc2d70c71)))) (q (q (q (w 0x215411dc2410492 0xbe634e86930c96 0x18e47580630f85 0xd0a187c855094d) (w 0x90418786f30d26 0x2fc06286630c96 0x1dbc23084630762 0xc3e2c785710afe)) (q (w 0xe940388a5f0491 0xf3c349871510aa 0x1ec41d88571061e 0xd0e228848c861f) (w 0xc3c3e085d30e5e 0x10643e1876f08be 0x15fc05580630f62 0x23ac0bb849b0f6e))) (q (q (w 0xab411b40638792 0x6dc0d78b8e82ef 0xf262b0859b061f 0x129e21e844d0381) (w 0x1a8a2d4c1511175 0x2dfa331c46305b2 0x31c031469b83ee 0x214c4448a948d47)) (q (w 0xf3a42bc06304e2 0x223436c88531226 0x1dbc32186471166 0x15e41d880c7152a) (w 0x175c41c87e100c6 0x21fe42b883d0af6 0x1724149851b133d 0x17d443886570dfe))))))) (q (q (q (q (q (q (w 0x222611386351166 0x2be245dcb971529 0x17d40aa48eb85b6 0x22541e541558cbe) (w 0x1824461801a9227 0x6e31a863d10aa 0x10e24e9c60301d5 0xfcc422824706ce)) (q (w 0x216454a44398762 0x2bae42b881e950f 0x72c27f487f90fe 0x5560aa870a8397) (w 0x229a576c16f048d 0x12da57cc4350866 0x2a5c34e44b785e6 0x15e41d882ad07a2))) (q (q (w 0x2d743924a97818e 0x20f42bf876f08be 0x2a5c45d4b118832 0x15fc58887f51177) (w 0x15e406388570fc2 0x215e575887f00c6 0xf3a43fcad70ad9 0x15e444683d1172a)) (q (w 0xfcc01082b8952f 0x24a411483d1079e 0x190c32488b3111a 0x8442bc83b1048a) (w 0xae615a85a88043 0x180c3508b5501d5 0xf441a083ce8b53 0x118454b861a8683)))) (q (q (q (w 0x186e10883b108c6 0x862bf84610041 0x2a5e5cc8561155d 0x16641c9839f1139) (w 0x2e6454b82071676 0x8442bf887e840f 0x186e30d80208727 0x1f442d08063018e)) (q (w 0x215c2e988210af6 0x286a54bc0630726 0x2cd250dc6e704f6 0x186c1c94aaf8712) (w 0x1a8c2bd85a100c6 0x14aa351c8570156 0xa142e04ad78522 0x3c0d988670b32))) (q (q (w 0xbb44c781ed009a 0x64431c84bb0e8e 0x29fc25784fb09f2 0xf441e782a70862) (w 0x12642c283b107d2 0x223442787da850b 0x106445d87f68fb7 0x31c05585790686)) (q (w 0x15fc3a2839308be 0x18c35183439042 0xb3a351ca9710ae 0x2b1448e87470006) (w 0x259c123814702de 0x22ee49583f090af 0x15e40a582ad1171 0x5bc16b898c9173))))) (q (q (q (q (w 0x123a495c4bb0972 0x97a4c6c37906e6 0x2bae289837f0702 0x7b40f7842b0c71) (w 0x22e2215c51503d6 0x10aa45cc8bf0ab6 0x1c44524442b95d6 0x2c460f586388e23)) (q (w 0x22e2285c50b1089 0x22e62bc814b055a 0x211a14bc2971601 0x15e42e3484781e2) (w 0x2c0628684be8b8f 0x17e600180430bf1 0x215a599c5610b81 0xfa41e38b970036))) (q (q (w 0x84406385790932 0x143429f401b8afe 0x2cee286853890af 0x12ba59fc1731175) (w 0x12ba5a2c4ab168a 0x12f25a5c2c502ca 0xb143e44b558096 0x1f265c184bc858b)) (q (w 0x4c004800f0d0d 0x171e2e387ba8d0f 0x282245cc4c71171 0x2234427894f0862) (w 0x2c02504c2ad0aea 0xe3c42b4b0185c6 0x1f3e03487ce90af 0x25ea5aec24f0b09)))) (q (q (q (w 0x13dc0db4b758a1a 0x18a6101862889ef 0x2aaa5bcc5d116b9 0x77c29d4aab8a1a) (w 0x15020efc50f171e 0x2a2c2568311038a 0x160c50c849914fe 0x59a0e2c49914fe)) (q (w 0x21c44ed43118006 0x120c59d84a68a77 0x27dc09c44a78b76 0x26f42b084ab095a) (w 0xa4a09cc4ef0ba2 0x8322a0c6330cae 0x78e051809b03c6 0xf422ddc5d31041))) (q (q (w 0xad615a8a070d2a 0xa4c0b885e70375 0x195c490884d0d56 0x22cc42c8855125e) (w 0xae411486350c76 0x15ec2bc83b10422 0x20640fe84c50296 0x208440e88170fa2)) (q (w 0xae65ae85d316f2 0x18ce4988641123d 0x2204112463b82e2 0xec459f85e70376) (w 0x8440a581fd0af2 0x2064055857f0c76 0xacc2a042258ba6 0x4dc2f383290376)))))) (q (q (q (q (q (w 0x4de05580c10192 0x18ec09b81730c65 0x118426281fd0af6 0x2d7c40c822508c6) (w 0x2d8406080c90ba6 0x2d745bc82b90b76 0x3065ae85d30f42 0x2082064c59b1735)) (q (w 0x16ec12787f713aa 0xddc1b984b8826f 0xae62bd876e844b 0x16843e888190042) (w 0x2922010c5d30936 0x31c010454185ae 0x86060813716ba 0x843d8889f0f6d))) (q (q (w 0x3042e987b68183 0xc38840218042 0x4de1a686f08183 0x9ec2e080c90b89) (w 0x4de09b85bc8193 0xc2ddc2cf1689 0x18e40b786208c67 0x260c34e82d712c6)) (q (w 0x18ee03084c907a2 0x73627d81cd130d 0x1a565ae85d31039 0x16d4015802f022d) (w 0x29fc2578b450b6e 0x15e431d82a70e72 0x174c40b849903fa 0x26e2015c3b11172)))) (q (q (q (w 0xdae1c3836b0a0a 0x174c34a8b590055 0xa9c5a2402b96ba 0x2d742e987a08b6b) (w 0x156c3ed402b8056 0xec4422887f0d42 0x3222dbc57f055a 0x174c5ae463b88a2)) (q (w 0x2112015c02b0f6e 0x252442a86dd0d5a 0x132432889c30cde 0x1a56030857503fa) (w 0xae5bc802b0041 0x11641ce808106b9 0x1882378c4f9057a 0x10b41e2476f92c6))) (q (q (w 0x220411340b7816e 0x1034564442d8422 0x1f6e2618a268fa3 0x21b243fc57f1099) (w 0xa6c3e5486d8afa 0x1f2e2bb896c8537 0x2b52109c5790425 0x15d440d48818532)) (q (w 0x22e62b78b629037 0x26b248fc573133d 0x15fc5ad49318ade 0x50e0a187c692db) (w 0x270a0acca3702b1 0x15c44b047c78aea 0x260e2b88b2892c3 0x19924c3c2991619))))) (q (q (q (q (w 0x133427342998532 0xcd6266833489cf 0xe2332c575117d 0x15d44fe40398afe) (w 0x8de2ba8236917f 0x22ea4cfc3871509 0x1f5c35648bb8afe 0x1e0038b668d5b)) (q (w 0x22a221cc0ab0871 0x5e427e47d78502 0xf841a982d10626 0x5a451b8219036e) (w 0x12a4548800303a2 0x15942e1856b07ca 0x35c11f84570472 0x174c2c341798502))) (q (q (w 0x1596435895a83a3 0x10e20bac57d02e9 0x2b8c41044398afe 0x17e40c945878fee) (w 0x21ae03080ea8bf3 0x26b634e895b8c16 0x1c0c2ba89b987a2 0x161c17983b11056)) (q (w 0x20ec0fe86209387 0x12e40b789f10272 0x24bc12482d70c72 0x21ac300860710aa) (w 0xf1c4e1849905e6 0x23422c3c5870762 0x161c3d548d1855a 0xc8c4de45878056)))) (q (q (w 0x17e442b49c389de 0x2bdc1c782e31602 0x17445718899116a 0x220412445f994f6) (w 0x192c42a85a910fe 0xd0434e8693111a 0x13142308463056a 0x17e440e82b903fa)) (q (w 0x168440b85750e72 0x2ac2bd83b1078e 0x227215acae31032 0x29fc53e8599057a) (w 0x29ec27789c31556 0x10aa1a0c4990ba2 0x273431c8a490096 0x215c49905c6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(3,42041297915282561720822145164371886213),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(12,10920940892388331790341),(13,5132016666712067462307440732160053),(15,881448370804924729784841445381),(16,9334863241594775707720),(17,936845489248256133),(21,1139509673046237269),(28,1540401502701559815),(49,6235476935654773530676),(59,109962438246537),(60,8412688192242479177875),(83,15384953880132746117139),(85,67),(86,102266997989525),(90,76170665509897843189719195),(91,117661972979867),(96,8818561598410118725765),(100,77380587539282836839481501),(113,14362591383),(115,314474553079768617940953825316),(123,6420241645857810899091),(126,1139548159779184797),(155,77380587633869427754893521),(156,9335137994715539505340),(157,27112800355),(158,89767022237457257977364516),(161,6789217066326523355284),(169,10773132750418941878276),(170,63639143305324828355986644369150197766),(171,10773389486384832880644),(172,6936804533563708219540),(179,810742502202318980),(180,1026915284316102788),(181,1026919682362613892),(182,1026919682631049348),(186,4685995472758717956155),(187,2353026940507877405003853953908809),(188,1139527816062607517),(192,105014636109975),(201,101716705206406),(205,6916616145770562608073242761822228),(207,15369289799),(208,9335137992517053251729),(209,9335083926778918805640),(212,37480611392548597437677612),(214,138551150149788),(215,102266125492391),(218,1878047778421571637),(219,102266259734690),(221,1819512527668027438),(224,981897982156111924),(225,107598678058756990325727277),(226,633898146602641130771967279272),(229,1135039063399170225),(230,9445872502354264948909),(231,125355601207437),(232,139103322153144),(236,8449626715836416032917),(239,1153054011597537455),(241,72543223797123918272233608),(249,1819512527466668073),(250,2576168112700828905866535981408297),(252,10920940921525658525704),(259,5192923329040936284947636555161756),(265,1387155418501308469),(271,102266662445202),(273,1387141674136010772),(274,15168315599),(283,267426484283635825972804730948),(285,1540401512231657554),(288,2539558),(289,633901773527669423098173825172),(292,188022327492678),(293,262470492295739762522475110406),(297,15975429839976319565850),(300,9445746397715736682641),(303,999894785459404942),(305,257522057164172478927826354196),(306,124258908332187),(307,75564874335441879278280861),(314,16980386008),(317,1139514621251829917),(319,9445872508950931742893),(321,1842008532686258180),(322,254441591874131851187672059700229309170437996661088276),(323,138551150149807),(324,13356032126),(325,1135011021691650204),(326,11474397264393022095380),(330,13577312605488242360361),(331,262470492295739760873408970758),(332,262470492369558262365773406226),(333,32039670540121858879045636),(334,138554573168781),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(346,42041460253794201433364845358146199572),(347,11953868506667541897220),(348,69825297309781),(354,125907571646597),(359,954875284611965060),(360,1026932878649892996),(361,1026937276696404100),(362,1026937276964839556),(366,1468216364308684806),(367,1468220762757849094),(371,65894390187793823386845316),(376,963883583378350214),(380,187482101178450),(385,130857051930663),(391,8892348559309915103394),(392,810742502202318983),(399,118211258949768),(401,8707894651363075236021),(403,124259243991208),(404,15053020595190753755202),(406,923326993851793540),(408,932334193106534532),(410,279807395833728110513388732462),(411,986377388634980484),(412,119860593524899),(416,1139543212245459125),(417,77380587075349397218435125),(419,126941195970631135958433804),(433,12101532538946816909380),(436,13577312604388730724423),(437,38387564205347329960124464),(439,1531274456545656852),(440,118211460276420),(457,51682885673013),(482,981902380739747986),(484,9335183037306198368418),(486,1842030525603495980),(489,1013430876867567764),(493,1062975420973654229),(494,8449626718586067517589),(502,238052790648870),(503,188022797295686),(506,1013429776952729733),(507,636377653200402804079133630633),(528,12544308439912179998740),(531,125908511432872),(533,39881485100010953298619089985706647697),(534,522450545680973844),(539,119688268305299409180672066),(540,846844681832336556171603361796),(553,1008928375073587342),(571,1031448573777617060),(572,1008928925903593630),(587,968366839288701063),(595,5192923329040788692978999705894964),(603,1008923978503749705),(618,69827377741911),(619,29059104867),(620,2535603292888878156238794730913865),(621,2292174755704676234238832587186222),(625,111225344855152481960271920),(627,309519165997544756919495245870),(630,2271899778577775274351287710793772),(633,1085493419445690537),(635,9335137999111840972962),(638,1080994217999302828),(639,1135039063399170220),(640,1135037413527748780),(644,1837530228068040750),(645,4353854987594887233544),(650,131957436039342),(654,16980517080),(669,227057674960990),(672,124256089325639),(673,2539637),(677,210015244632158),(687,129359564235807841105625138),(690,1153060607123431581),(694,20804460594),(707,9334809175309503078420),(709,999917878962176135),(719,138555311210682),(725,309521885896220996390659399721),(726,123709890928766),(730,76473007717323537382408261),(731,5192923331756407134546495542042697),(733,5132016674573996467982646822371460),(739,1032496398927426845150341144658),(742,76473265944715673285705885),(743,99135754586070623149162501),(749,1751936540138848260),(750,14430150840),(751,1769950938648330244),(752,1008925627771379911),(753,1787965337157812228),(754,1769972931565568044),(755,1823994134176776196),(756,7748447747163028619411),(757,77682782100701645718757512),(758,126034501659974905484714052),(759,4612100396326377136148),(760,1013431426018943123),(761,531472590289027110),(762,3547445),(763,10920940906132697063462),(764,76473450448206100067426461),(765,15237560077027937501210),(766,8117540287063797440645),(767,3318037),(770,3449113),(772,3514649),(773,3547417),(778,3350821),(779,32038674249289998237229062),(780,310374907672517019750537984772215600545844),(781,21104009744062281600323272996502806548),(784,10920981438529343397926),(785,125909249663140),(787,314474553264290115619553845296),(788,8892267488468435869832),(789,139103053611080),(790,38387564232378274579873840),(791,14499618272979467206722),(792,1819512527466643500),(793,5132016674573996467982646822371463),(795,16175079608),(796,15369552038),(797,77380587539285585618550941),(799,10921224649951651635236),(800,2548009),(802,3449143),(805,3547447),(806,14794766178158820032578),(807,14942340130748496445506),(808,12101519022650443767849),(809,981897982156013608),(815,3547457),(816,3252551),(817,4686035992510108131401),(818,257522057164249056065618214932),(819,3318085),(821,3252585),(825,3023177),(826,3481929),(827,2353017033360195295243216618029064),(829,126035018231867610875183154),(830,127243944051482240049889330),(831,14610298737421724516418),(832,130568490055422470280331314),(833,8302034753247350726857),(834,1026900988382969956),(835,981897982156275784),(836,981901280825409620),(837,33853834064321745236099138),(839,1134987379439861884),(842,168799662397898064416513456552779992023081),(843,77380550699847784177467564),(845,13577375657532561621039),(847,115154464449364470646194244),(849,761166618121920597),(851,2810165),(853,6937316980619277223369842771656711),(854,911161349783880523082820501552),(855,38085074455495893286748226),(856,80273342496894),(858,1080944183911415920),(859,963850593599782998),(861,841834288699143239014478413833),(862,3449189),(863,3481957),(867,123155101302916),(869,12064648055249806393410),(870,8302007728900404797638),(871,68009752131199995640766599),(872,981902380337037398),(876,3481969),(877,828761841332428821),(880,122060220833927),(881,972895731106570390),(882,68915560935102388437680265),(883,132504440135849),(884,563012082606710825),(885,14020088513050473963580),(886,29059104818),(887,4612235519711112560688),(888,9335083938325132976273),(890,3416445),(891,69219268143044390712033412),(896,3137845),(897,1026930674659663941),(904,8818561598410118725766),(907,65592084914379326806704292),(920,4280027476153482772488),(927,15385039467770274086965),(931,1017931176953036934),(932,86871217586308),(935,5213203259137621209263462988292265),(936,113812808843336),(945,124258304204935),(946,98966516506685),(947,1878069770868924493),(949,999919528296767638),(950,8449559153044570308740),(951,15975389314725760540710),(952,15384967400829514850324),(953,128452648465125391567962148),(954,15385147564608570695757),(956,37783433336941040001228877),(958,1720545490481061935),(960,7674633757517367353480),(962,1031448573509214404),(963,11437828101946676789269),(964,940942028867007175288410374204),(966,114861087508177387602452557),(968,227055460081702),(972,8818336396984582242440),(983,846777897163571333),(990,8302025743299115614367),(995,257522056942897136030431387656),(996,131956563361958),(997,11363649242107861958661),(999,68916741666347338748305543),(1000,123709756727497),(1001,42041703709569996652487871197143531665),(1003,1139511872942481555),(1004,139104395632809),(1005,13134590742770001485897),(1006,972895730300788883),(1007,1139548159779242141),(1009,1139531116677685405),(1010,567505785891438668),(1011,968373436358566035),(1024,170435510526005),(1031,1396246741536202805),(1037,12544348975607361216585),(1042,33853834064321745101840450),(1047,15089936610131060293671),(1049,8302025743298780012703),(1051,12101532530700077006889),(1055,6936804533563372576901),(1056,1720444885033467998),(1057,210015244755038),(1058,1540295950055694421),(1059,6383316630863732703379),(1060,940937193163764747767149928516),(1061,14094852773213566124119),(1062,20804714515),(1063,3416421),(1064,2353039321721917269672125079879748),(1065,169330495422517),(1066,3383639),(1068,3383607),(1069,7564052382712138514580),(1070,1013430327178879174),(1071,15973376166),(1072,66498963570875804693971084),(1073,154487222845510),(1074,2150098843603384418182525842767876),(1075,68009604521225754697244822),(1076,188022797295667),(1077,153936527171604),(1078,20804788277),(1079,12544308438262644121620),(1080,3383679),(1081,7969952822025367224453),(1082,7969952822025367494789),(1083,2576175539736601708340870654853168),(1084,8744567407048492089396),(1085,14496997545),(1086,8191327264454925795460),(1087,20804460563),(1088,2878016373705731522564),(1089,12950091770787864870978),(1090,1080988170349756551),(1091,309521886338974361763887595540),(1092,21104030036379033118615913971816218644),(1093,881516070503235676836121051156),(1094,3416405),(1095,6896583820305423996690734640431124),(1096,124259243991206),(1097,972895731106521238),(1098,3449173),(1099,1013428127752511638),(1100,1153060607526084765),(1101,8302007727800893153481),(1103,17181712585),(1104,8117540287063462060180),(1105,3137905),(1106,9445872508951536042172),(1107,262470492037476332793191841836),(1108,846777897163399315),(1109,623994323798635252136325742724),(1110,9335025395928627650708),(1111,109960826789897),(1112,972890232944377992),(1113,3416373),(1114,1139543210634682525),(1115,2793781),(1116,107599010140684363212816420),(1117,423386199231971366),(1118,10779834711716131589133962964271855381330780520514),(1119,881516070503235683983752314957),(1120,7969961829224622055559),(1121,3514709),(1122,25692699239112873404039188),(1123,17181352105),(1124,42041703709571206463841282154627932317),(1125,1153060607593250925),(1126,9335052421375286984858),(1127,20804427826),(1128,12544240880419607224340),(1129,828759099801927815),(1130,9335178533710127866013),(1131,9224371956933029240979),(1132,1017935026519163058),(1133,8449599696438547423365),(1134,7969952819276588228756),(1135,277332120402534598015944507438),(1136,138555311251631),(1137,38388006981251042021621798),(1138,210021687222397),(1139,12101519016052702871593),(1140,2531625),(1141,17614096576439607659686152916426702852),(1142,32038415994872966303506438),(1143,1017933926403367090),(1144,11474437830878757224508),(1145,14496989352),(1146,14496989225),(1147,3449175),(1148,3449161),(1149,3137847),(1150,572024229193990182),(1151,20804714579),(1152,9298240002969432588484),(1153,76171182140342292813521032),(1154,1139514621721690274),(1155,3449129),(1156,15200680133768086650940),(1157,227057070391334),(1158,76171182104325592368906373),(1159,1387172460931489828),(1160,9298185943824139460677),(1161,15532680978203457241156),(1162,15101141176),(1163,6789194545579271790725),(1164,1153060607593251003),(1165,170432825540646),(1166,1139536614974398628),(1167,1711436586065690677),(1168,170432825565222),(1169,107598678076773038304157764),(1170,95668787273862),(1171,109413085282471),(1172,3514711),(1173,1071980961967259698),(1174,7969930299079092478085),(1175,3481897),(1176,14020088513050473963612),(1177,1139534965237235890),(1178,101716906598567),(1179,14020097521899197399100),(1180,8301958157414907936913),(1181,235303877648437),(1182,2535603292888619861285517658792004),(1183,37783433354950489835978772),(1184,77380550699847784177729740),(1185,17181630677),(1186,131957436039345),(1187,14020088513050675388461),(1188,3514697),(1189,990910679572709445),(1190,8449599696438547783828),(1191,12544240884268099321929),(1192,3121493),(1193,138554573062328),(1194,68725651447861),(1195,1783483730447679532),(1196,8855464086055177527368),(1197,238049166696468),(1198,1017933926738911410),(1199,8412616116498780954676),(1200,15385147574503101579341),(1201,3547433),(1202,13577312604388730732585),(1203,169330495365156),(1204,15200680126069894455316),(1205,4612172457770383466516),(1206,1540278906820042759),(1207,1080989261941514281),(1208,851279847053607069),(1209,99136086627470547662479430),(1210,75566055071195379098968221),(1211,2924841),(1212,900812295524917382),(1213,119860593524862),(1214,16980386005),(1215,2695449),(1216,98966516178965),(1217,15385147574503235821645),(1218,227057674731558),(1219,32039854985043498058178566),(1220,2793753),(1221,2433305),(1222,1153045214430617799),(1223,131957435981998),(1224,1126024166354862227),(1225,175929444237353),(1226,1153038616421261446),(1227,122060220833942),(1228,14295834808),(1229,1031448573777313925),(1230,31435281412784490321313800),(1231,38387564205347329960124424),(1232,8117414156583860076691),(1233,15167184935),(1234,1139543212849496240),(1235,9335025395925070807187),(1236,8117553784115361456276),(1237,999886538451083406),(1238,187471631818772),(1239,1135011022027194523),(1240,17181712599),(1241,15101255864),(1242,123708548481192),(1243,1013431976379195542),(1244,35061985084652082872786964),(1245,6383334645262242160775),(1246,9445872513900143747260),(1247,15167725703),(1248,1022420481855627428),(1250,633901773564598940041336864925),(1251,972891882211311751),(1252,131951059410985),(1253,1535760461839237140),(1255,15973785798),(1256,972891882211819589),(1257,27917451272),(1259,138004682817702),(1260,122412004034924343610982404),(1261,210015244730462),(1262,14430052536),(1263,72544367693433017367642248),(1264,1711506404651393084),(1265,14020097521898996146236),(1266,940910600596194861120471334972),(1267,990910679573217301),(1268,564567156693471051244407005341),(1269,1711436585662906427),(1270,14093884496544902029359),(1271,990910679572709523),(1273,20804149295),(1274,68916889132195395157598356),(1275,1153060606586691772),(1276,20804714595),(1277,77380587498732848476881044),(1279,130857253396681),(1280,1085468677011480712),(1281,108312969494662),(1282,1026940575633997924),(1283,10920940921525859852293),(1284,567633528451905624252839729501815465197641),(1285,13134604256868827963460),(1286,1720444884563640379),(1287,8892262985418564313228),(1288,1085485721589112977),(1289,564557484106178380711255556244),(1290,15973638342),(1291,14020088509751603486811),(1293,633901773564526870352671031453),(1294,68916741670855888258367620),(1295,131957436063921),(1296,9445872508951535780027),(1297,31435281412784490186604551),(1298,12101951378659562012680),(1300,8412697195593711812805),(1301,564566552341255224669725327508),(1302,1945624866200666222),(1303,1837515932202229766),(1304,210015244730478),(1305,120960709206164),(1306,227065191194718),(1308,8892267488467496321164),(1309,1080983771162443888),(1310,27716927538),(1311,69823015329840),(1312,7969930301278451204229),(1313,7969930299079226695815),(1314,68916741666347340694356100),(1315,626461136084909589234153734276),(1316,124258102870150),(1317,116011765661830),(1318,77682376213771486198284424),(1319,8228220748206916026504),(1320,972891882211819653),(1321,68916741666351189388239046),(1322,7969952822025031950483),(1323,138555311235258),(1324,17181712597),(1325,138554573062360),(1326,17181614281),(1327,972891882211311687),(1328,131957436063918),(1329,107599010100150317097787465),(1330,792726454156722311),(1331,15369551983),(1332,9445818456959444689053),(1333,130857051938942),(1334,4564077015301645584507787325751447),(1335,5132043909859766414043125263016105),(1336,75566313316602463133253778),(1337,9445872513900143747292),(1338,15369052295),(1339,1085493419445756077),(1340,15167963247),(1341,16980517048),(1342,15839568036),(1343,15839568068),(1344,50781046352487109069176966),(1345,8449622216635707965641),(1347,27716673589),(1348,7221379653189542463486212480466964),(1349,8707894651362471149736),(1350,137454323122354),(1351,990910679573217413),(1353,16175079639),(1354,20804460597),(1355,9482387620504831451221),(1356,23019053109),(1357,531472590289027125),(1358,139103322054840),(1359,9335137994716076212392),(1360,14020088513050675216429),(1361,124259915194503),(1362,8117540287063193264261),(1363,9445818456959444811921),(1364,9335137992517187502225),(1365,132506319446217),(1366,8449455563656138137748),(1367,2515298597341651348065471387213890),(1368,972895731106242695),(1369,9335137994716143583432),(1370,1013429776953188487),(1371,1013428677843869843),(1372,8449581680390569533588),(1373,972895730502500488),(1374,27716730967),(1375,144297005364055404002782478076172866592776),(1376,16175079640),(1377,2793783),(1378,15369535652),(1379,8302025743848535875743),(1381,8117490733720444027025),(1382,8302034751047790600349),(1383,2539687),(1384,20805697762),(1385,1135039063399170237),(1387,13577312604388730732605),(1388,7969952817077363474565),(1389,881448370657337264749968695332),(1390,139104396026020),(1391,69218825511269061470101669),(1392,2576128491667288936085707345477676),(1393,16980385993),(1394,1139536614974202029),(1395,1080988170349756584),(1396,29058629680),(1397,131405532356758),(1398,170435510452274),(1399,25568968752),(1400,1022438075987951764),(1401,266401423530833523479219857332663364526229284976967724),(1402,19948973304261589440970756),(1403,123159933731020),(1404,2535563671855448907461402672087084),(1405,1067474069576982676),(1406,1071965575448985769),(1407,124259243729031),(1408,132505044328614),(1409,8781668101464861769862),(1410,8707894651364618895560),(1411,963883583378350217),(1412,15973761159),(1413,175930249977901),(1415,153937332576264),(1416,131407009071279),(1417,2353017023687608002572683399430152),(1418,95668787273879),(1419,815249400095998013),(1420,999908530361458823),(1421,1540401504782573638),(1422,1013429226996031622),(1423,7969930299079092674705),(1424,8117540287062857916573),(1425,14020088509751603454037),(1426,10920940906132697063460),(1427,99135754523020228232028167),(1429,564555066070044689668406050948),(1430,153934379515911),(1431,807226369961993509482862608425),(1432,13577312602189103489072),(1433,1153060608063275196),(1434,37480611536681379444654146),(1435,8301958174457539494028),(1436,14020088513050675290157),(1438,14020088509751603200059),(1440,1010191111911895880212456988738),(1441,1711436585663037499),(1443,1720444884563509307),(1444,123315119627687931564097602),(1445,1031448572972146821),(1446,1135026966690889852),(1447,9298172442926567202940),(1448,1013429776953188478),(1449,1540340481887232082),(1450,124258102730887),(1451,940927521757207821935511511076),(1452,123157382602773),(1454,17181343912),(1455,1080962874132307989),(1456,1026919677798555669),(1458,125907236200617),(1460,626464157218677831915835392145),(1461,8744680039376146169992),(1462,9445818464106471563440),(1463,6641507992001781465140),(1464,1842018981268070406),(1465,3813890259493122497552333321376581236145274900),(1466,1085498916467212414),(1467,14093884496544902553647),(1469,9335137992517053178015),(1470,115464222261428491102158895),(1471,111225861386506744799559727),(1473,1080988168738947238),(1476,1157563657733415089),(1477,16980385976),(1478,1139536614974136489),(1479,132506319184038),(1483,6308121575647700780568141032341524),(1486,8191151602079024464014),(1487,69219342056131922356371588),(1488,14094330377097872097398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562335,get4 s1562335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c31c804b0259 0x3d446b833705d2 0x10ac57b8599088a 0x10ae571877f0de2) (w 0xae438f845f0e72 0xad424c8b4b0682 0xad61f48ae30eae 0xc6a1a0c41f1669)) (q (w 0xe5434345a9874a 0x1c6422f848f069a 0xa0444c85c50572 0x1fb42e987330c56) (w 0xad62c3802b056a 0xad43cd8ae30f41 0x18ae44688d0856b 0xb5c14c86391045))) (q (q (w 0x150c124816f07a2 0x2154468824110fe 0x1804230888d10b2 0x184435850b0c06) (w 0xa5a285c57b0762 0x258c42a887f0d56 0xec436f86d30c96 0x21fc4b682968d0f)) (q (w 0x63c30e885910aa 0x51c343896505fe 0xa9c25584af09ba 0xbfe0fe84c90762) (w 0x194a343c50b0f41 0x22d4228889916f6 0x142c3a585d30e5a 0xe5432946ab8d0e)))) (q (q (q (w 0x22642e2848f09f2 0x1c4c396828108a2 0x234415c87a308be 0x174c3cb83b10336) (w 0x142c35587a70d0e 0x66e0158587056a 0x174c41a83430f85 0x13da1a1c821056b)) (q (w 0x9ec2e085c50b36 0x134c268868089ef 0xe4c54a861b0c96 0x15ec1d882110af2) (w 0x2b8c3d843938156 0xd0c2d083930f6e 0x142e1e38a6e8687 0x68c034806f0ded))) (q (q (w 0x93454e87d90a16 0x142e2e988c68347 0x66c1a181a30fda 0xbf450586a28347) (w 0x1a6442a86bf0492 0x15d446887310d26 0x6a1a1c3b1055a 0xad405587b71032)) (q (w 0x68c17983431056 0x11f4099401b8336 0x26fc02681ed0f02 0x22c3a386390976) (w 0x81a15ac49902f6 0x1da42c184a7138a 0x21e43df81390ba6 0x28b209cc7b90b42))))) (q (q (q (q (w 0x150c495864b0a06 0x145c14285490a8a 0xbe42e984990272 0xd0c3dc87b70e9a) (w 0xec41e385a10726 0x68c00d857b05e6 0xfa425b401b8336 0x6c285824d078e)) (q (w 0x297a00dc19b0346 0xe34004413980a6 0x5cc440419b8732 0x2412103c3f30347) (w 0xe7c4fb85390a1e 0x29f42558165059e 0xa1627785d50932 0x14e45728511036d))) (q (q (w 0xf1c2fc42f98ac2 0x26f451082f88687 0x2bdc1c7834309de 0x1ce414088b51132) (w 0x284a17cc77f0ba2 0x12f407285690162 0x2bac18b8b150082 0x22f41c182a70a26)) (q (w 0xbcc1e383e90bc2 0x2341c8857f0156 0x1c7c218845915ee 0x206440b84c50486) (w 0x1d5c40e87a10502 0xae4230846308be 0x10ac38f42439132 0x90c18bc4991696)))) (q (q (q (w 0x117c3ab83e90b02 0x61a121c8210572 0x24a412480e90346 0x9143238649125e) (w 0x8e411f820f028e 0x7f415c84630486 0x31405f857f0502 0x1ce43d08821103a)) (q (w 0x2ec1d8802105f2 0x27420c3c2f30036 0x206417988bd05c6 0x111422c8af70722) (w 0x131438f87d30862 0x20742bd8281102e 0xae423084630f42 0xae43ab845f062e))) (q (q (w 0x2ac39c88210a3a 0xfa417981870042 0x1f1a010c01b0176 0xab42188abf0712) (w 0x206405d88170fa6 0x2074264828100c2 0x1ab41e541878f42 0x192c44686dd0a86)) (q (w 0x20dc33c86711292 0x68e17f8abf0712 0x118438f81870932 0xae40fe84c9133e) (w 0x1842bd851d103a 0x206439c87a11042 0xac20d80ab0fda 0xf1c2d083e90042)))))) (q (q (q (q (q (w 0x1f4a010c01b0762 0x27d44fd41878502 0x90e2e984510502 0x137432189f9046d) (w 0x17042df8a090862 0x80c3864237855a 0x1c3217cc3850a7e 0xbe43e384311552)) (q (w 0x117c11b89050a1e 0x15fc2e983b10b6e 0x5c410a8956846f 0x187c120824503f2) (w 0x16cc0ef42f98c86 0x158417c8a09120a 0xab451185e3046e 0x18439e873b098e))) (q (q (w 0x2ec1d880c5017e 0x77e055857f0ba6 0x1a5202cc0591445 0x2dc423083290712) (w 0xab44cf80590572 0x18439e873b0e82 0x2ac2bf83b10b42 0x227c39981df12de)) (q (w 0x90c396872b0ba6 0x2ec12187450176 0x16601580210036 0x77e289898d0971) (w 0x3c0098a471491 0x226422885d303be 0x174c07e85630ac2 0x4fc0b284f90c76)))) (q (q (q (w 0x114414089fb0b8a 0x11840d140fd8ba6 0x7f426482b9133e 0x18414284990e82) (w 0x168439e8ae30e66 0x2ac2bf83b1078e 0x3f43a2872d0e56 0xac010801b0176)) (q (w 0x2e7412f402180b2 0x130c28e8b5e8057 0x8400d87bb00c6 0x3f65ac801a80b3) (w 0x11f430c41a395c6 0x13d4100850f134a 0x130c5af84f7138a 0x16841f48b6100b2))) (q (q (w 0x18c3b4898108a2 0x3f42e980210f76 0x6c06381a30f62 0x1d3415a871480b3) (w 0x68c02c863b0b06 0x841f480c70ed2 0x6c4c080fd0ba6 0x3f601087d900b3)) (q (w 0x1ce41408aad1191 0x93400d80bb078e 0x1fb407e802100b2 0x9341e383e9096e) (w 0x9345c5802100b2 0x271200dc02100b2 0x192c436402189ea 0x241448c81b680b3))))) (q (q (q (q (w 0x28045838afc81fb 0xa920d1c1b30a1e 0x77e00780130012 0x8de3f48a590fd9) (w 0x2072142cae30ff5 0x8da17cc80312fa 0x205a11bc7ed0ba6 0x106a17fc7fd12fa)) (q (w 0x14742778a9f07b6 0xc5c52c81c4862f 0x7162e884ef153e 0x269a18bc2d71449) (w 0x143c29f4343819e 0xe7e01783e68727 0x45a215c2cd1336 0x26a23ec07d01aa))) (q (q (w 0x46607a811907ea 0x129e21e844d0d11 0x6da23bc49908ed 0x6ac59544b783c2) (w 0x1ac003450b928a 0x11242288734800f 0x82c1d483928a23 0x4621c9c5d509ee)) (q (w 0xd24168411980fa 0xb041d2831c8b0f 0x16de06780148b67 0x17340798acb09f9) (w 0x81610281ff036e 0x1a2227ec0cf1341 0x2b84247833b072a 0x16644ed8b7708be)))) (q (q (q (w 0x9ac0df87df0b1a 0x15fc113822904d2 0x6c3ff82110156 0xad406445bf8ba6) (w 0x200c2df85770ffa 0x1cd4459870b0726 0x190c32587530a22 0x1c6c2e9886d0b06)) (q (w 0x6c1f4897d0eee 0x216443640c985e6 0x18e22e6c6010b7f 0x17e624c85d59706) (w 0x82c0ce81ff040a 0x13f4363817d033a 0x8a4134814708fa 0x7fe22b877f044e))) (q (q (w 0xbfc28184991255 0x15142a385770b92 0x1ce4459870b03fe 0x190c32587570e3e) (w 0x84400d857f10da 0x14e3fd80eb00a6 0x32606485cd0036 0x7fe00d897d100d)) (q (w 0x2082102ca870c01 0x32606481ff83fe 0x6c0298ae3046d 0x14e10281ff0192) (w 0x3263d9897d0f6d 0x2082029c01b00a6 0x7fe300885910da 0x7fc43589990fd9))))))) (q (q (q (q (q (q (w 0x2e2c00d87a10ff6 0x16d20ffc053049e 0xbc426483050006 0xbe425d82d706f6) (w 0x205c24c81c50c72 0x7443db41c585e6 0x7fc00d87b3049e 0x7ec216405380a6)) (q (w 0x16345d041d184de 0x104c4a641ff8ac2 0x3c009829e8453 0x8de16682c70672) (w 0xe14244894b0611 0xc1c15588ea84df 0xbe607482ab8612 0x25d217fc57b1095))) (q (q (w 0x122622b85990776 0x6600c81730001 0xdcc16880031329 0x13d427789a515e2) (w 0x71227ac201171e 0x18840c7816f0296 0x1fba0e2c7a10992 0x151e4b787f3098a)) (q (w 0xef41dd83390541 0xb8c17482c30576 0x105c18d831d07c2 0x26fc0a082a28aef) (w 0xc342b383bd097a 0x15dc1f083e70052 0x67c40b4577882e 0x67e40c82ab060e)))) (q (q (q (w 0x172431c855516a5 0x15ec261851f102e 0x148450688a6860f 0x7ec183819f0712) (w 0x118c23088190af6 0x11f427e89d8833f 0x6ee40c82690376 0x6ec51f80e9033d)) (q (w 0x1c7c5b481d702f6 0x2ac05e80c30176 0x19d439c84570efe 0x1c2c17f87570c8e) (w 0x21b432489290c96 0x24ac1bb8af6833f 0xf9c1d785670576 0x1fb420b8577115a))) (q (q (w 0xbfc22f8489033e 0x192c494870b0eae 0x84405d886d0c92 0x7120cfc73908ae) (w 0x7f4323892f0cea 0xfa43d0806110da 0x6ee029819f0036 0x1fb40e2c24f1331)) (q (w 0x25f440e819f0376 0x23ec17f419f80a6 0x286c0bd84f48377 0x143c28e8417138a) (w 0x93c2e8845709ee 0x105453d87390efe 0x14c05d819f0a3a 0xad40ff8136833f))))) (q (q (q (q (w 0x117c5b4848f02f6 0x24a438582ff0ea6 0x21b4324864b0e36 0x1ddc2bd83e90b06) (w 0x14445ae801b0ba6 0x2ec3fd82850ba6 0x67c00d80530e6a 0x93c1c9871a80a7)) (q (w 0x1cd43fd85110eee 0x6c0cf805314f6 0x4de264883680a7 0x14e029801b0191) (w 0x2082064c8d70025 0x1d1a0cfc97d00a6 0x7ee0068141028a 0x14c00d819f100d))) (q (q (w 0xb4014809a80a7 0xfc2142c2d1033f 0x7f438942b5876e 0xc1e043809a85ff) (w 0xe4e1a48377001d 0x88a244c3cd0a11 0xf82111c18f11d2 0xeec1ef44f58776)) (q (w 0x279a220c4410a13 0x21a41f88227075e 0x148657684bc8a23 0x4d22dac0430635) (w 0x128a049c09308e2 0x128e263814d0562 0x144c0bf82ed0981 0xa361468a948b9b)))) (q (q (q (w 0x229454f85610645 0xc8e2778a7314f6 0xa8a1edc4ef07b6 0x9fc07e43398672) (w 0x13be048838284ff 0x83230cc203036d 0x35c0c3420d838e 0xe444bd418788ae)) (q (w 0xb5c290461b873a 0x18ee00482a28a43 0xe6e1c7839b0011 0x6a2343c5691491) (w 0x159c3b146958386 0x12a6254823c8d57 0x14c378c5650e71 0x61c39c46f78ba2))) (q (q (w 0x25f437b80530e3e 0x98c2ae8664830f 0x19960a584c7055a 0x1bde1dc840907fd) (w 0x273a38cc40f04e9 0x139c2d3472b8a1a 0x5c44324731842a 0x207c2eb88388ec7)) (q (w 0x1f1e28d891e8f2f 0x163c2b982111111 0x10ec24547d38afa 0x131429347d988d6) (w 0x249c25c47df89be 0x24a45b9484b8976 0x215e1d886091186 0x21964af8a890f71)))))) (q (q (q (q (q (w 0xffa43cc1ed051d 0x1036236840d05c2 0x1a26368801b0d11 0x22261ff85670981) (w 0x96244ec56707fd 0x9b4570425988da 0xa40ce48a584e6 0xf7a456c161095e)) (q (w 0x229a45ec237088e 0x14ac0c4833f037e 0x35c1e9418983fa 0xa8415183fe87a7) (w 0x1bbe2c786ee9193 0xa32474c0291205 0x1564468428d8422 0x51425e46658cca))) (q (q (w 0x9c414948eb8282 0x5140a087c89207 0x2b32482c1b10283 0x220c23249198742) (w 0x1bba441c81b08cb 0x13e4258492783fa 0x1a0e22786828963 0x5060d885170281)) (q (w 0x19920d8c431129d 0x13944244665818e 0x154c3b948498552 0x1a9e35382488ee7) (w 0x52c33288b712cd 0x199622583e68297 0xbc21e9c44b07a5 0x232c24f48b7931a)))) (q (q (q (w 0x20ce1d288329197 0x11bc4a5c40f07fd 0x50415182a10e92 0x25360a38b168e93) (w 0xcc419b874915ed 0x169219bc141065a 0x10d4424474989ca 0x2fc06285e69093)) (q (w 0x139e27385a4931b 0x12f425c81eb0a29 0xa841528517132b 0x2c3a4d2c1410662) (w 0x112c1ef49a780c2 0x24fc3b98698937b 0x105c1ef4773879e 0x270e1528a48927f))) (q (q (w 0xec4435898911a1 0x13662b884d8938b 0x24022c5c4690b15 0x5da3c2c3150f0a) (w 0x5de2aa85530a8a 0x22efc0bd0bbd 0x2736055887f152a 0x27464038b210f85)) (q (w 0x275651d80091349 0x1a9e1d886a710a5 0x10ec22382e312f5 0x279e1718a5293b3) (w 0x27c645986f516ad 0x27d61ca83a112f5 0x2082469c06511a5 0x201c43d89f7882a))))) (q (q (q (q (w 0x10542c449f98f86 0x8cc4fec82113f7 0x2826175872a9403 0x3d411b89f5158d) (w 0xf9c08b8111039e 0x1d84393844b01ae 0x28044fb88210e8a 0x27e640387c313f2)) (q (w 0x13242b982711625 0x174c41d883d03fa 0x9c41114a018bae 0x20ec41e81fd0992) (w 0x2ec52c85d70ba6 0x1442111c7ab028e 0x9bc40a848b08be 0x21544a484311466))) (q (q (w 0x187431288b313e2 0x1324138818f0c3e 0x20f42a4855103fa 0x175c2e98a011076) (w 0x88c52c8061082a 0x88e3d5814700c2 0xf9c114803302d5 0xb043b68a828453)) (q (w 0x1054114802f02d6 0x2944160816a805f 0x2d4420a89d9062a 0x88c3fb802f0876) (w 0xcc1cf402f8442 0x1624110824e82d7 0xbe01788208447 0x20f2114c4f10955)))) (q (q (q (w 0x27d4393426f8dd2 0x1054246849308d6 0xe7e41085ad1042 0x26ec35880cf108d) (w 0x1341d08866891b 0x18e42ea87470f02 0xfa441082f30932 0x28424588150252)) (q (w 0x16cc3fb844b0f7a 0x2052288c821082a 0x33c358858b152a 0x14444fa83bb07c2) (w 0x27f40c88199032e 0x5b4487863510b2 0x20f4246857304e2 0x112c2eb85d302d6))) (q (q (w 0x20843a28727082a 0xbc1cf8221028e 0x29fa017c80713f2 0xbc3b0416d86ae) (w 0x12e41bf83fe805f 0x12365aa8a48873f 0x144622a84430011 0x1c9a2a8c2eb0d99)) (q (w 0x2c408645b3813a 0xef452a45d58152 0x1db61b389868d9b 0xfc41f98b31165d) (w 0x43c4d781168f7b 0x9a42ac88ca908f 0x223442781b507a2 0xe1c55741b58af2)))))))) (q (q (q (q (q (q (q (w 0x11a6234876a90cf 0xf823b5c5330639 0x3441f048cb8886 0x29ac4e7490f877a) (w 0x11bc43e49af8932 0x27c63cb858293b3 0xb9e17382e10011 0x2654195837713cd)) (q (w 0x12644cd49f98972 0x1e444d183ee93fb 0x10ec0e043ef90aa 0x268e43b87c28f23) (w 0x28061d083950381 0x24c4421841f0311 0x1bd449786d90e16 0x90432186470c96))) (q (q (w 0x1bbc13684df0b1e 0x7f431385050a0e 0x13620c4c4c50afa 0x9cc57c417782ee) (w 0x189c377850504da 0x282e262857d03fa 0x2e32506c50515f1 0x11d40704a198932)) (q (w 0x37c06e88c89437 0x165c4ed4a2190fa 0x14c4d887b48b2f 0x288e3e087b70ba6) (w 0x702339c67312c9 0x10641dc889b081a 0x289e237874c944b 0x126c4fc856707fe)))) (q (q (q (w 0x289417284190a2e 0x277a512c7b10fa2 0x18e44ff817b032a 0x145c51287b913ba) (w 0x26d43d882e50832 0xd4c47449dd8f62 0x23a60b084ad095e 0x1d8a4efc0b704c9)) (q (w 0x4f45034a25842a 0xb944fc413d829a 0x1a7e2ac869e945b 0x137c261894f1262) (w 0xbcc2b887b912be 0x12ec02788b6946f 0x227e44f8499139e 0x12e425d804f0325))) (q (q (w 0x291e05b80b4916f 0x2dc252ac98f1095 0x26244374a5f85b6 0x22f40e0486f90d6) (w 0x13c62788a7e917b 0x162c1f08a8f16dd 0x154445e843b08d2 0x2882204c4090772)) (q (w 0x140c518458b82c2 0x102c1dc83fe917b 0x29ae26f89649313 0x2ae416085671201) (w 0x11f43b24a6f882e 0xb94588447d84d2 0xcac23c47658a2a 0x70604681c088f3))))) (q (q (q (q (w 0x20e15f808306b9 0xf2a15fc49915fd 0x176253ec0c50536 0x288c2d08943144e) (w 0xb44054832c944f 0x2a161dc8a8f1466 0x29b454283510f21 0x289c4a586e1132e)) (q (w 0x2774204855105e6 0x17643df83b90ed2 0x102651185a11286 0xa822dbc0d50b6d) (w 0x262437089970152 0x10242eb87b68dc3 0x110c4ba44099286 0x102620584088f23))) (q (q (w 0x102c54786e11465 0x1bd43c449758772 0x7b428a4997909e 0xb41aa82ce944f) (w 0x1ee426f8864950b 0x2342432c84f111a 0x223415684df1246 0xe1c4534923909e)) (q (w 0x188441b852703ba 0x2c40874a8783fa 0x100e1e087dd0806 0x66425e830d1589) (w 0x72a3eec499032a 0x72e25d819d0a5a 0x12da061c0c30bbd 0x98a0e3c255038e)))) (q (q (q (w 0xf0c46c42638ab2 0x177e1e188ee896f 0x58c25681d30479 0x50456e878a91b3) (w 0x266c14f413f827e 0x269435a4141895e 0x5060a08165095f 0x12c235ac3bf1265)) (q (w 0x12c60b280090596 0x4b201ac0d30069 0x12ba3c5c0f508d6 0x1e7a477c0cd01a6) (w 0x632499c79d0036 0x2072457c8af1392 0x29fa4cdc7a1052a 0x167a1adc35b06aa))) (q (q (w 0x2292544c98f0366 0x260c384829316ee 0x1aa435089290cbe 0x147c0314a918b1e) (w 0x192c438886d1462 0x1bbc37586ff0de6 0x285c453451f8b1e 0x229254ec8430d36)) (q (w 0x29ac37585070f1a 0xa7c18c46eb8b1e 0x15744b64a6b8542 0x2a7e43f85e7048a) (w 0x176c4c683b511a1 0x15c02e86110c26 0x2dc41d983d080bb 0x176e334866d0c5e)))))) (q (q (q (q (q (w 0x178a308ca7d06dd 0x29f621b80bf018a 0x9cc14981bd0b4d 0x272e4e583d0837b) (w 0x4c22f9c3b10be5 0x11242534aa981e6 0x16de06b85b6894f 0xad2556c22100c5)) (q (w 0x104c44d4aaf8afe 0x26f620a89bc9137 0x2c8a3c8c3bb0f21 0x15d456d4ab98ae2) (w 0xe7e175839e957f 0x279a244c4cf0911 0x6ac0d149e78656 0x272e2bc89ca8347))) (q (q (w 0x1dca1f5c3eb0a41 0x31c0da45218ae2 0x134c26885c6836b 0x1dce06387c08b8f) (w 0x2b1e14e8afb108d 0xa82564c2bd09e1 0x123a4c8c2e91322 0x2752565c43f08d6)) (q (w 0x2e7a56ac0f501e2 0x2b6e24c8b6502be 0x2d2419484610b95 0xa2e0d5828a95bb) (w 0x2bb61088573044d 0x2bc647789790479 0x912498c58f1261 0x1264448425184a2)))) (q (q (q (w 0x27f60b289fc95f7 0x2404395c2ed0e55 0xd5c1dd82a3001e 0x12641f383e30d9a) (w 0x8a4395800e95fb 0x33c4f742298932 0x9243b683f08e57 0x27cc26d476d8afe)) (q (w 0x15fc3508a911306 0x136e26a846108c6 0x139421a80c512d5 0x92401e89871102) (w 0x118431b87f309b6 0x1fdc26a824108c6 0xec43e287f1049a 0x8542ab801b0fea))) (q (q (w 0x15b410887b1042e 0x16c06289d289b7 0x15b64c388811306 0x1bd44c181bd114d) (w 0x92435486a10cbe 0x11840b881730ada 0xec426a824108c6 0x314075456d8ae2)) (q (w 0x6f43b1405b80b6 0x1f1610b82150aae 0x28e24f7ca0b1261 0x11b42454a0b8752) (w 0x1f141204a39872a 0x4c23e2c0ab048a 0x26ac078810d038e 0x2c362378974960f))))) (q (q (q (q (w 0x6ea587c1950635 0x21b4324892908be 0x11bc3af41bb8f82 0xe344c48a529623) (w 0xb86207832b05c2 0x2d3421f88330e49 0xb843a1875f0d06 0x20ca170cb11081e)) (q (w 0x1d7c3928743087e 0xc7403887249067 0x1a41984b13857a 0x1034528831b0782) (w 0x2d3c5898b4d05ce 0x884127878f1066 0xb86207858905c2 0x9418c82e501c9))) (q (q (w 0x2a43e780db0062 0xb9e1d888d081b7 0x1dcc2bc8b9710d9 0x12644748adb0f82) (w 0x20f42bf84c31052 0x20c428b8585152e 0x24543fa87a90fc2 0x20e2198c813100a)) (q (w 0x26cc4fd83310c6e 0x103622587428663 0x1f3e588878f12ea 0x2d3445b83590145) (w 0xbac24587810a2a 0x100420283f50ace 0x1e3c510806b08d2 0x2b14488836e86b3)))) (q (q (q (w 0x43408980310862 0x46403e814704d2 0x22343a1896710a6 0xd6412286431166) (w 0x1dcc3af8a2100d6 0x1e3c28b87cf100a 0x2c44170840f0422 0x20f42be824d0f82)) (q (w 0x20e439287a90662 0x6bc0ff40319526 0x2a3c2ce868f1376 0xe545a683bb0f22) (w 0x112c245872b0742 0x192c385857f082a 0x21b439287430ebe 0x204c12681bb0f82))) (q (q (w 0x4663d483310062 0xf44351849d172d 0xec43b9857912ce 0x22cc4468119100a) (w 0x1f84418886d0c86 0x204c2bf824d0f82 0x20f43d483310062 0x27c0f882928063)) (q (w 0x113c08b812104d2 0x1d0c1d080811272 0x11c405d8b4d0e4a 0x18043af886b08d6) (w 0xc422f8abd0caa 0x25b402d82828233 0x2154302832910fe 0x195432c846110b2))))))) (q (q (q (q (q (q (w 0x201414983b10572 0x105426481fd133e 0x20c42478acd0f2e 0x18419d81190fc2) (w 0xe8439241218062 0x6ec09087428377 0xb8622787428243 0x48617081211079)) (q (w 0x20c44148341129d 0x20a2198c3b10fc2 0x23bc4e2830714ea 0x20440281170176) (w 0x1c943a185d7082a 0x6ec3af848f0916 0x9a417080310232 0x19cc32841218242))) (q (q (w 0xca41c484e10377 0x31405f82db0506 0x24444e28461133a 0x1f8441883b10572) (w 0x13241b5806105e6 0x122a141c82903fa 0xb8608c8385081a 0x93c3a180d70cc9)) (q (w 0xd0615380310306 0x21fc120801910d5 0x19e4325860b12c6 0xb841a080610612) (w 0x2b0441c84c903fa 0x1f84402824f0442 0x150200cc0310306 0xa9c167899d0006)))) (q (q (q (w 0x132414184991202 0x288c0908ac11072 0xec41e382f30306 0x2e5a090c03100c2) (w 0x52c54a8579018e 0xc43f088310242 0x642c441218afe 0x5fc12f40198242)) (q (w 0x29242468639010e 0x24a412482d70e4a 0x22f425d41218932 0x9042ab816f0507) (w 0x4843248709048a 0x4863af857f0932 0x52430f884f157d 0x156c10a876303f2))) (q (q (w 0xb8626382450482 0x1944422833f0661 0x223433a8929129e 0xb8432186470c92) (w 0x267406280bf05b2 0x20a448884c7138a 0x201403083b10242 0x1f844188019082a)) (q (w 0xbcc2bf80310306 0x46641e80198232 0x15dc1f083bb169d 0x7e43b14121882a) (w 0xc260fe84c5140e 0x103409080d70e85 0x1fd40188183049e 0xf4c3a141218032))))) (q (q (q (q (w 0x60c12781211026 0x204a090c83d0062 0x26643fa80190bba 0x252a00cc121107a) (w 0xc9c17285671622 0x81a090c0310306 0x1a94120884d00b6 0x81e1d886470c0e)) (q (w 0x1a3c09980b10261 0x12ec174808b03da 0x2c624c84bd0bf2 0x265425c848d15d5) (w 0x2c40b785f305ae 0xc40c184991696 0x632058c019100a 0x294a09cc5f30272))) (q (q (w 0x1a52198c31506a2 0xa4c12282510ab6 0x924354865f0c96 0x4e40b8833105ae) (w 0x2c44148575098a 0x122c103892f0d7e 0x1c9422f8463074a 0x8841d882b90ebe)) (q (w 0x2454090824f1026 0x20140c188310afa 0x145c20c82f30032 0x27c441e803103fa) (w 0x26c440940b18832 0x1e5c05887f50232 0x122c1d781b08243 0x103c3af846f1296)))) (q (q (q (w 0x6c62ed82de8273 0x239c1c282d70271 0x230c41489110ca2 0x46440989490062) (w 0x6440280b10fea 0x2b140b2824e8033 0x90209cc5891442 0x18e2103c6210c82)) (q (w 0x81c0b78139062e 0x132400c875f08de 0x1e3c4a4812103fa 0x204c20780610306) (w 0xc405887f50232 0x5c12887628033 0x6fc3af846f1442 0x13243108b250526))) (q (q (w 0x20c4560883903fa 0x1974207878f0fc2 0x64324884d0c4a 0x464409883d0afa) (w 0x6601880b10fea 0x187c446884f1115 0x2a92018c4c7164a 0x10fc21740b18896)) (q (w 0x10ec541411981ea 0x109422d41218776 0x207a09cc113025a 0xc45542518032) (w 0x12644ca8a490656 0xd061788a4885bf 0x12b4542815b108d 0x56e24c8ac714fe)))))) (q (q (q (q (q (w 0xd6624c88e915b5 0xdae15e8b6b0955 0x15d4263892313a5 0x1bb434e43d380c2) (w 0x127c2ad855911a2 0x13741568575098e 0x1ed439b82810b8a 0x2cd21fac57d0296)) (q (w 0x23441b0833f0766 0x230c32888e706de 0x20541fa86c11292 0x204c2e9873708a2) (w 0x106c156880d0f9a 0x1a2a1fac2f3078e 0xdbc40d8361086a 0x239a200c65111ce))) (q (q (w 0xab4206c651104a 0x239440a445b886a 0x21c438e83a9091e 0x206c218845b0cde) (w 0xf4c40882ad06de 0x175c4d687cd101a 0x106c22dc3d31022 0xfd61fa83c705e6)) (q (w 0x137c4248b3d150d 0x252415684c70aea 0x1afc37d884f0daa 0x127636088c31036) (w 0x13860f987630bed 0xc84219838b0ced 0xb84076854f064a 0x18415684c70aea)))) (q (q (q (w 0x178c3068b710d22 0x192c0fe80c5017e 0x164c10a82530526 0x7e432f880d09c2) (w 0x2fc263806112c6 0x3b63e6898d018a 0x2634076826d09c1 0x258c0fc880d0f9a)) (q (w 0x31405f84c700c2 0x3b40b9824081db 0x3b6404845b0c96 0x256c05d82430e6d) (w 0x20240c180ed1026 0x3b624d814b0f6a 0x1ed439b82431011 0x126c0c180bb018e))) (q (q (w 0xd8419f829a84a7 0x239c468836f029a 0x19e434e80310ca2 0x23bc01b80ed03fa) (w 0x1c7412181a11022 0x2034228814b0f6a 0xfd4156849b0306 0x202439b881304a6)) (q (w 0x19e434e84008063 0x20343e680ed07a6 0x28ba0d0c031055a 0x15644a7425396e2) (w 0x2922190ca63086a 0xdc16b8183092a 0x1f34328836104a6 0x684076867911ce))))) (q (q (q (q (w 0x137c1c541a1855a 0x18bc34681a1093e 0x239c40d83610642 0x19e434e86c30ca2) (w 0x20343e6803101da 0xc615684c70aea 0x189a076c5e709c1 0x2cf20d0c57b098a)) (q (w 0x12ea190c26d15de 0x1f7c24a85030c7e 0x258c35e86d90942 0x52437f86f90df6) (w 0x137c2b784c5128e 0x2b8426a43258b1e 0x13143d68965067e 0x141c3d984090f6a))) (q (q (w 0x7f419083250f76 0xcfe511856f09be 0x258c42a8a07153d 0xcfc36f86d30c96) (w 0x1eb43dd85070c62 0x7f41908325098a 0x15ec511856f09be 0x189c3d984090f6a)) (q (w 0x15ec51181fd098a 0xcfe3d984090f6a 0x60c19f89b50f61 0x2cb219fc7c30f6e) (w 0x117c15a85e70196 0x2dfc318848b0bfe 0x258c42a86d9140e 0x1bcc37d857b0c16)))) (q (q (q (w 0x24c43da83850dfe 0xc94190840910ee 0x1054397844b0f86 0x15bc26287ad0f76) (w 0x1ecc0fe8a2309be 0xad61748a428197 0x32e19f80cb0f6d 0x14ac36b88f90ca1)) (q (w 0xcfe51184df098a 0x1fc0eb80f70029 0x45c1e6803700fa 0x9b413985e30222) (w 0x10c421b832904d2 0x1e2405d801f017e 0x1bd449185ed1036 0x1eec3b4888d109e))) (q (q (w 0x137c2b784c50f5a 0x2be41e540f79446 0x1b0424e88c304da 0x130414d8495093e) (w 0xb5c01e850303ba 0x7e447387df02de 0x19c436a8a070bee 0x137c2b784c50c3e)) (q (w 0x260214dc06103fa 0x1c5414d892301ee 0x257c19f8389070e 0x126c3d687bb0f62) (w 0x7f4511856f098a 0x7d450681a081ef 0x1f0c4ee845f0f6a 0x13143d687bb0916))))))))) (q (q (q (q (q (q (q (q (w 0xbcc0fe8a2309be 0x68607b84190862 0x154c13682730f6e 0x127c3c485ed0a9a) (w 0x1bd426f83850ade 0x7d6262884f1446 0x24c40d0c57b0341 0x1f0c2c783250642)) (q (w 0xa9c1b887b50f6e 0x3dc0fe856f03ea 0x288c37a84df070a 0x15ec33687bc83eb) (w 0x1a6c3da83cd0762 0x1f0c4ee83250642 0x137c2b784c50f76 0x3dc17981fd1446))) (q (q (w 0x1a8436a87b70196 0x7d606581f50c3e 0x13140fe856f1345 0x1ed219fca2309be) (w 0x163c19283210342 0x1c543e189dd074a 0xbcc0fa87b7067e 0x15bc0fe80cb01ee)) (q (w 0xada065ca2309be 0x18c445386671572 0x10643db40f7867a 0x10d426c41a18f62) (w 0xc0c0c541f589d2 0x131c251814d092a 0xfcc2bd87c2829b 0xade2c78a308317)))) (q (q (q (w 0x12fc181c7c30a06 0x1a8438283f305ae 0x168c57443259446 0x156c1f984a50d52) (w 0x27cc12282d902a6 0x2bd43098329034a 0x3144c68b71086a 0x223c1e5881b017e)) (q (w 0xbcc3d687bb12be 0x69651187b90ade 0x82c2eb83030a7d 0x1c2438a87b70752) (w 0x1eca181ca231252 0x175c3258a59034a 0x163c51887b70e16 0xb5c25f87c30a06))) (q (q (w 0x288c18183f312da 0x5bc192884f111a 0x7b409841a58afe 0x12ec523898f03de) (w 0x16240b784150c72 0x1ee4103872f0932 0xfa43df80cb03fa 0x117c0c1824f0b42)) (q (w 0x288c3e184d50f6e 0x93c3a687b70c6e 0x68447a40cb8306 0x215458d40cb8196) (w 0x185a0d0c57f10b2 0x2164438824116ee 0x18e416843038b1e 0x1e2c284804d0096))))) (q (q (q (q (w 0x122c1d283a11402 0x21c00184150896 0x5f431c87b8867b 0xcfe16b87b10986) (w 0xb5c19f84190b51 0x18c1d88a9107e6 0x135422f833d0f66 0x15fc3d687bb00ca)) (q (w 0x1edc51180cb0f2a 0xfd6397874d0e2a 0xec426a8a9107e5 0x16dc2bb44018afe) (w 0xb5c20087b30896 0x106403883a50636 0x32c3ca87ad0f76 0x1cbc38a87b71446))) (q (q (w 0x11f400a445b87ea 0x288c20a844b0e56 0xca452f80ea802b 0x15c4200884905fa) (w 0x118400a87b300c6 0x116c3d884d508c6 0x1e543d687bb07ea 0x1c543db8a230196)) (q (w 0x180437982910e5e 0xec44b6447d8d26 0x1ec442a83030f66 0xfd422d847d002a) (w 0x9b413982910f86 0x288c065857f0f76 0x5639787150f6e 0x2e5c16d89830495)))) (q (q (q (w 0x5bc12085f30c86 0x1eb43d884990e8e 0x163c2b8857f07d2 0x1eec00a851f0f72) (w 0x118423180cb0f2a 0x282181ca2309aa 0x122c0f8843f0382 0x1c41d2845b0d06)) (q (w 0x1edc06587950832 0x706397874d0e2a 0xcfc29181a11211 0x117c0e0830307ea) (w 0x18c00a858f09aa 0x15c43dd80cb0f2a 0x280200ac7c31446 0xcf424585b709ea))) (q (q (w 0x13520e0c44b082a 0x1f0c0e0830388be 0x1d3439780150f66 0x5651187b70e2a) (w 0x2b120e0c2c907cd 0x5bc0a38639062e 0x23e4483818d164a 0x2be43a442c980c2)) (q (w 0x210413688a50a0a 0x2c2c1498b770b92 0x15c432c86f90e0e 0x265218bc57b0b1e) (w 0x2be4273433d85ae 0x32e0658794867f 0x543df85d714b1 0x116e3858a3087eb)))))) (q (q (q (q (q (w 0x132c16d8b7110ad 0x1c2c56e864f0d92 0x190c324864b1306 0x261a23ec58f0ae2) (w 0x18e419281a51306 0x11f4120816f007a 0x1efc0c187ad05ae 0x1184231857f0762)) (q (w 0x18c511858f09aa 0x85441741a58f76 0x6f41228add1462 0x1bcc32589830e12) (w 0x1aa435089290caa 0x6940c581a10be6 0x1eb42c784d508c6 0xec45118571002a))) (q (q (w 0x15fc3dd83f50f66 0x82430c40158f86 0x5600a80ca8317 0x32e00a8a930f69) (w 0x543da840f11e5 0x1be41d78912834b 0x10c408685a5016a 0x2a1416584dd15a6)) (q (w 0x2b14256815b054e 0x1684510816103b2 0x1cbc24c840f0ae2 0x32c3b4874d08de) (w 0x10243d98a230b1e 0x1f0c00a87b5034a 0x28dc4a88930816b 0x21920d2c7b90b1e)))) (q (q (q (w 0x25cc08786710176 0x3d451082d700fa 0x122c1c28a0110ba 0x130c2b8876908de) (w 0x1cbc3a687b10f72 0x2d438a81a50862 0x1efc20487b30f62 0x543da840f0196)) (q (w 0x277205ac7c31446 0x32c3df80b505e6 0x296a00ac0150f6a 0x1bc52040b58a2e) (w 0x1eda037c0090736 0x1b8450e4015802a 0x17c2e740cb8772 0x17c16b814c834b))) (q (q (w 0x10cc46f405f834a 0x5360d389eb086a 0x1b4202ec05d02a5 0x9020d2c43d089a) (w 0x281c0e181a78ec6 0x192c4b1884f0526 0x203438587050cbe 0x85c2ad85490f9a)) (q (w 0x1d8c0c44209842a 0x85410b82110352 0x2c9457187ea8353 0x6a458581491026) (w 0x203432f8963140e 0x8245bb88090f9a 0x155c2be81fd098a 0x6a426f813c864b))))) (q (q (q (q (w 0xc9436181c30d2a 0x156c2a487cd101a 0x8245bb82150422 0x155c2be81fd098a) (w 0x82601887f88353 0x174c57185650fd6 0x20240d486ef1026 0x6a6108801503fa)) (q (w 0x29da192c2b1093d 0xf7411f43f58932 0x95c05c423f9382 0x28140db86850776) (w 0x4ac046808b010e 0x96c0db43dd8f06 0x4940458a050f22 0x20403f8783011a))) (q (q (w 0xf9420b82d0824b 0x11c4502425b87c2 0x102640b83e588d6 0x1fc1ee81250262) (w 0x404082807d0102 0x11d42398a048203 0xa8c2e68a04824b 0x96c2b383bb077a)) (q (w 0x40412a828f0f06 0x1f404081050216 0x25604a83828203 0x282082c44b102d) (w 0x10440b83950d9e 0x13f412dc685001e 0x1f4080808b020a 0x252147c0f50102)))) (q (q (q (w 0xdcc0504095808a 0x7b40f0809500a2 0x3c147813303ce 0x13f4088868501ea) (w 0x40403e8081020a 0x110c4d440518116 0x2042048050851f 0x3cc082811080a3)) (q (w 0x1fc3c18051036e 0x105424540518202 0x20404b8409102e 0x26f204bc051020e) (w 0xe9450282d10776 0x1040508817072a 0x21c07f8081025a 0x1f402880cf0d0a))) (q (q (w 0x1460408409012e 0x99a04bc0810811 0x167446b821d0216 0x21c50281b70d0a) (w 0x1fc3c1808d0116 0x3fe04b807d0102 0x3d4078825b036d 0x3fc0988aa90266)) (q (w 0x1f4040807f0f06 0xe5440b40ff812e 0x21e40f080950142 0xb7204ac783036e) (w 0x9243308b7110ae 0x258447b867f0652 0x172438287070e12 0xe5423083830a06))))))) (q (q (q (q (q (q (w 0x205c2b8858f09aa 0x202c00d83b11052 0x6cc58c825f01be 0x1f54411835f012a) (w 0x25601b882b0afa 0x205c56585d71329 0xea428a84c08203 0x98421785670202)) (q (w 0x10fc07a80970366 0x20450280ff102e 0x8540de833e8203 0x215c122865d0dfa) (w 0xd1a082c571172e 0x10dc27283cb112a 0x2dc414b85e30652 0x1fbc08280bf018a))) (q (q (w 0xe141d483a5104e 0x6dc0eb81e10142 0x163c26a84630202 0xec441488170ae2) (w 0x134025880b0036 0x3d409680df0082 0xdc04a8a05083a 0x20403d87d51046)) (q (w 0x15f404b80510ffa 0x1e0c03f80ff1056 0xbc44eb80c88097 0x71c43c80a1072a) (w 0x1d4509810b04ee 0x2cc03e80810302 0x1bcc29185a680f7 0x12fc16b81a10802)))) (q (q (q (w 0x209c13481e703da 0x93431b88a90286 0x208c179807b0d46 0x1f434287d50f06) (w 0x6c414858f0ae2 0x202c415881716c2 0x8e41268a1280f7 0xe9420c848b0216)) (q (w 0x2cc5b0807b0fde 0x1ee40b807d0d0a 0xe9420c8b1f0f45 0x1f5441187ef0ada) (w 0x205c00d88290b1e 0x7740828488812b 0x1bf438481bd0b92 0x85404a88570cba))) (q (q (w 0x1ec5cb82450482 0x163c26a846108c6 0x202c00d88290ae2 0x26ac078812d01ba) (w 0x208c0258685014a 0x14416a87fd0faa 0x15f404b807d0102 0x10ba025c0ff1056)) (q (w 0x98412e80b9020e 0x28140db86850786 0x2340458087023e 0x25c07f804b0246) (w 0x1e0c03f808100fa 0x98408c88168097 0x4a40458783036e 0x1ee2f8881680a3))))) (q (q (q (q (w 0x17244f6836d15f1 0x197c43882931082 0x13b203fc6ff0de6 0x17241b688a716ee) (w 0x7dc27640819082 0x118c4224087914e 0xa4c44b880b010e 0x1c2c383865f11ee)) (q (w 0x84c03f891f0102 0x10d440b87d51046 0x146c276407f92aa 0x1724149891f06da) (w 0x21c432b86ff1082 0x20631a88b30bea 0x208c4aa843500fe 0x225c405407f8faa))) (q (q (w 0x9a440b807f0af6 0x44c41588290b1a 0x6e403d88cd0192 0x12c502841d00a2) (w 0x2bc094808d01e2 0x33400a80cf0ffa 0xd7418982d280a3 0x95405181b703a6)) (q (w 0xe84089848b038e 0x33c02888170be2 0x234078804b0f06 0x43a028c1290116) (w 0x12c046805100f6 0xdd4502405181e2 0x71c212809f0696 0x1fe3c1810d021e)))) (q (q (q (w 0x49409c801b1015 0x1ff4096804b07ca 0x21c2278816810f 0x12c096807f0212) (w 0x205c1d083e4810f 0x21c08981c7013e 0x144096807f019e 0x146078804b0f06)) (q (w 0x27c40b83950be1 0x49c0548b07021e 0x12c3c180510246 0x11c4098405181e2) (w 0x43c40b85f1011a 0x144078804b0152 0x202c26a882a80ff 0x9ec414881708de))) (q (q (w 0x4bc095845f0116 0x144078878300fe 0x4ac046807a80ff 0x14403f85d50226) (w 0xe0a028c04b01e2 0xf94020804515d6 0x281404683950136 0xaa022c43f089e)) (q (w 0xf9404f8b0701ca 0x281404683950f06 0xfa4025843f089e 0x15a42b5839e8057) (w 0x40c0c5840f15e2 0x1ac03681311552 0xf9404f8b070d0a 0x2341ca809b0f06)))))) (q (q (q (q (q (w 0x12c21f844f140a 0x225c2b58af080f7 0x434079811b0316 0x255400a807b038e) (w 0x1b4035802b1016 0x20a42188685004a 0x27c583809b08a2 0x2814046804b072a)) (q (w 0x1e0c22783e5087e 0x702012c04b008a 0x85c512402b888e 0x1ae06a8872808b) (w 0x210a03dc46b0231 0x228203fc86d11f6 0x192c47f4087888e 0x25e1728a50812b))) (q (q (w 0x13fa043c413010d 0x126456284ad058e 0xf0452783fe814b 0x26943ee82e50eca) (w 0x126457f8589059e 0x8d411981168153 0x13fc1ab8353158a 0x2bf453f40af853a)) (q (w 0x11dc1608b4b046a 0x1ad2059c5890932 0x2acc53940b9843e 0xc8a064ca190792) (w 0x22dc29f40ff9566 0x12b40b28a8a8203 0xcac48084ff059e 0x12e40d5817f05e2)))) (q (q (q (w 0x40e24c884b0976 0x12645b2874f15b5 0x41e2ef8012820b 0x10ac48682cd02d9) (w 0x13fc54541098932 0x4662088aba821b 0x247a08dc2cb0011 0x12b411384dd0aae)) (q (w 0x230c0a385f50dfa 0xec41e889cb0d3a 0x47e1388573018e 0x48e02985d31011) (w 0x2022092c37b1639 0x130c0bb41278036 0x20fc19b412989be 0x4b612687d70502))) (q (q (w 0x4be552872b1349 0xf842bb83bb1569 0x105c06b844b025e 0x10142b3848c8273) (w 0x5b6175846d0aa2 0x1e220bbc4c50375 0x1a6446186bf0dfa 0x15742aa88868303)) (q (w 0x23420c5c2710ae6 0x137c26182ad0302 0x1cd400d87368303 0x1fe40a587ea8373) (w 0x2d020ddc9331016 0x104451641c196e2 0x7762b38892838f 0xad436382c31259))))) (q (q (q (q (w 0x113c21f800883c3 0x15c42b787fc83db 0x52e0a587f683ef 0x124a109c7ab1056) (w 0x17d437f89370862 0x293210fc2710746 0x1faa113c06902fa 0x1a5a12ac7f500a6)) (q (w 0x2a3a101c1ab0406 0x26fc358425b8a22 0x99e20c882084c3 0x20ec26183591055) (w 0x231c55688210bae 0x6c1e38835049a 0x9de40a82670fee 0x2ac06388571275))) (q (q (w 0x9442b8857f106a 0x1fdc13b80150036 0x1a9a13bc81504ce 0x20ac24c811f05ee) (w 0x160c2eb883b0986 0x1fdc41086a304e2 0x47e00d8251106a 0x18243b6803901d5)) (q (w 0x10d4219885910aa 0x214c4aa86350c7a 0x94413883b1018e 0xbcc41a80398036) (w 0x9dc40a8015023e 0x92a08fc27710f6 0x5dc4ce838705b6 0x10d426f80ab00c2)))) (q (q (q (w 0x9441d881290866 0x175c41042778036 0x271413b883b04f7 0x20d44158703098e) (w 0x216c56f42778fee 0x25c425584ad13be 0x29dc287852d036e 0x2bc53f42978932)) (q (w 0x263c4ce81ab054e 0x20ec16f84c905ae 0x1e4c05d8745052e 0x1841d8801b078e) (w 0x160c13b89af0fee 0x205408f87ab0b12 0xfac10b8298858f 0x21541f783d10492))) (q (q (w 0x180c3008433111a 0xb1c435886f172e 0x1fdc13b849b0932 0xec42bf88350156) (w 0x1eac00d82510ae2 0x9de2c18815023e 0x2a2408a80b71519 0xa7419783570e8a)) (q (w 0x8cc11a89010f0a 0x29fc562852d045a 0x160c40a801b078e 0x26bc24c82770b12) (w 0xfac10b8880822b 0x2cb402d824906ce 0x1a4c305885507de 0x2ac5cb83d10d3a)))))))) (q (q (q (q (q (w 0x9442b883b10afe 0x14bc53042c78036 0x7ac02182cb8636 0xb4e24c86391492) (w 0x10a407181ef0261 0x264443c85e9036e 0x41c1e180f911b2 0xc34535897b0436)) (q (w 0x2ec16982e905c6 0xa9c15e8745058e 0x12644d78b4b022a 0x1eac41a87930936) (w 0xbcc2c18815023e 0x7f43ef40e384ee 0x3e41448a7881f3 0x2084560883b13f2))) (q (q (w 0x9441e386a50db2 0x47c3d588150036 0x14bc2da41159056 0x27e452484bd0972) (w 0xf1c08a824905ae 0x160c40a811f0762 0x1d9c55c86ae822b 0x137c07c86d50dea)) (q (w 0x2ac281827b1076 0x1eac00d8251106a 0x15fc1d883f1023e 0x2ae43f242bd902a) (w 0xec41f886f50ece 0x6c12884df0afe 0xb1c3218240858f 0xec41f883671076)))) (q (q (q (w 0x12fc0b7827b0afe 0x15fc1f88367057a 0x9ee16b88150762 0xda455c86cb165d) (w 0x20ec26f84c503fa 0x1d9c36c88211582 0x1a8435289630dea 0x20d4055827b0d52)) (q (w 0x47c3d5801b04a2 0x20ac1798583102a 0x17ca13dc27701c6 0x5241b280f702e2) (w 0x12844b28b43093e 0x20ec26f84c501f2 0x1b64410805b1582 0x1a94305884f0dea))) (q (q (w 0x9ec1f986a90d42 0x38c4158115092a 0x20d4055827705e6 0x9442b883b10afe) (w 0x47c3d588150036 0xa9c562870281c7 0x13240c7899d028e 0x208420c87f700c2)) (q (w 0x47c3d5883b03fa 0x15fc1f986a912c6 0x26ba07bc8150762 0xa9c38184f116ea) (w 0x13c44ef885a822b 0x143c5ba81b712e2 0x20ac44f849914ee 0x4541e588e70862))))) (q (q (q (q (w 0x1c9c3b083a91596 0x106c43585d70176 0x15c41e387930fee 0x1a84446801b04a2) (w 0x182c3a286a50cea 0xec42bf83f30d52 0x3dc08f87ab102a 0x3de071826701c6)) (q (w 0x9de21a84330fc9 0x184c5928157142d 0x263417b81f30532 0xf2c4f580c5017e) (w 0x24bc13b886f129e 0x180c303888d0dea 0x15c41d888350156 0xb6c16c801b04a2))) (q (q (w 0x20ac08a82de83e7 0xec41e3894f0796 0x205400d82510ae2 0x69a08ac7f7023e) (w 0x192c37e89eb1542 0x164408a869d1186 0x9dc3598467083a 0x16c43580bf16e2)) (q (w 0x15c441a80ab03e6 0xb5c110801b04a2 0xb6c16c811f0f56 0x3dc13388150fee) (w 0x107414c41a781c6 0x178c21b83cb022a 0x223402d886b017e 0x211435486a10c16)))) (q (q (q (w 0x1fdc16c82db034e 0x2ac07b82d704ce 0x15c41d8857f106a 0x38c40a801b04a2) (w 0x269a071c11f0f56 0x205441a8039040a 0x47c3d580e3002a 0x3de549882081c7)) (q (w 0x3dc07141159076 0x59c01385b281ef 0xd6c1a9834d158a 0x7940f7810d1516) (w 0x3dc16f898f0356 0x52c4158499135e 0x60c11083c70b42 0x2e600280b8804f))) (q (q (w 0x2a2c27c85bb12f6 0x12640d581b30a26 0x2924195863281ef 0x43624c898f0a2a) (w 0x43408fc5d101fd 0x38c1e389af01ee 0x60c013883d0426 0x62c0c040278442)) (q (w 0x3de06384df04e2 0x1d840ec846f0b15 0x10c43a2849902b6 0x6407b89551056) (w 0xf1c3c9840f04ea 0x1eac11087f701c6 0x9e4108517004e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877416323669033009156),(3,5131994374424140835061297017135237),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1474612),(12,16913277052),(13,16979255381),(15,881448370804924729784841445381),(16,633901773564526874200961728669),(17,936845489248256133),(18,564568668145663767486845976661),(19,900789202290647093),(21,8302007727800557142149),(23,11073994836),(24,7895661374394757357609),(26,59244043621148172366184581),(28,477429394961924149),(34,32038969419713175794016260),(37,8412431456273702166628),(40,68914638489795267929342052),(41,16980017239),(44,29059178549),(45,153937332477957),(46,462800802240108670378407211432415934357508),(47,59157299175711192715443717049172697093),(49,6235476935654773530676),(53,7969952822025367298181),(55,72845824385088327840505989),(59,109962438246537),(60,8412688192242479177875),(61,9224385467181551575197),(63,69827377741877),(64,28226666638434625883369909294384473014525151846444),(65,71334740861516989435453573),(67,1013427027905683604),(73,68009715161149553970987158),(74,29059104851),(75,972895730972303493),(82,9298240002968559911076),(83,15384953880132746117139),(84,326710787575681653607331578349308536193137),(85,67),(86,102266997989525),(87,623994324093796653269609971869),(88,8302007727800288780421),(89,76170776217402027971879074),(90,138553499254897),(91,117661972979867),(92,76472897005353140395344005),(96,8818561598410118725765),(97,1769950940997263366),(100,633901773564567410447979192482),(101,564567761267083848147019251844),(109,564565947730717405074775269525),(113,14362329173),(115,314474553079768617940953825316),(118,402911936814886648850876944388268174131204),(123,4612194980716322824245),(124,13577366650333441073193),(126,77380587498728999716487330),(127,77380587593330982720700584),(128,9445818464106538729657),(129,623994324130690157362028282024),(130,636377350968907366374651011204),(131,8338856175002692501651),(132,9298240002968761573509),(134,5132043913184496885423542564667560),(138,14429438064),(140,118210990473352),(141,1031444175261311109),(143,9335137994715539505320),(144,1031448024424554697),(145,141304224465076),(146,1076484020563927174),(147,139103255052373),(148,37783101282031965672456265),(150,76472491005821442231156849),(151,66498890031621679220834417),(155,12101573063096723341353),(156,8301994210402994724977),(157,27112800355),(158,287234733948715503537556365317),(159,16980418723),(160,594280438199043157025853948038),(161,6789217066326523355284),(166,63140865388219903554545874821716656187),(169,10773132750418941878276),(170,63639143305324828355986644369150197766),(171,10773389486384832880644),(172,6936804533563708219540),(180,1026915284316102788),(181,990910679572848773),(182,1013428677844263080),(186,4685995472758717956155),(187,34156139355743492426506281),(188,1139527816062607517),(192,309519165702374335941498601492),(195,1139536064345866327),(196,314474553079791144734713782310),(201,101716705206406),(205,1013429776953188485),(207,936857034120347781),(208,27716673606),(209,72845676766096442214703273),(210,9335065932723589333078),(212,529885791838544588863160344617),(214,138551150149788),(215,102266125492391),(216,462803294968563560956732422854247677706246),(218,8458398706495535807934371929292853),(219,102266259734690),(220,139102583947420),(221,626466576546281789593043517493),(222,14020966716627682754605),(224,17614096576441723279870478517482463238),(225,107598678058756990325727277),(226,117111478714536),(227,8855464100354869330121),(229,5213203261555472789928331915329672),(230,9445872502354264948909),(231,125355601207437),(232,522479682739085332),(236,8449626715836416032917),(238,1022435877098954902),(239,124809201172684),(240,67707815851240159639126161),(241,72543223797123918272233608),(246,1013431426018943109),(250,37783433323421443952320585),(251,125358553669749),(252,10920940921525658525704),(253,14362935459),(255,1720513057505927286),(257,77380550699847784177459345),(259,508946893288841254),(260,7896161282199799799849),(262,1080967826297438376),(271,51346624230806019401343426787118317621),(273,14496890933),(274,15168315599),(275,77682376213771486198308999),(276,1085493418909008007),(283,1031444175731146949),(285,1540401512231657554),(287,69219010019235597269770404),(288,2539558),(289,76472970819332340091953300),(292,188022327492678),(293,262470492295739762522475110406),(296,2064508),(297,25995041419526865906999302),(298,963880283500675144),(300,9445746394417134690449),(301,7969952822025702842501),(303,999894785459404942),(304,1017893789329555582),(305,257522056610770156716539805716),(306,124258908332187),(311,9297726528831848095785),(314,16980386008),(319,77380587593326032837787810),(321,1720499313610580090),(322,68916446482412814499717262),(323,138551150149807),(324,13356032126),(325,138551150108828),(326,522465389557751828),(327,8080633274370178130068),(330,13577312605488242360361),(331,349850321036160697527115928806201369010324),(333,4638725161255325708640665357193803819140005929),(334,138554573168781),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(341,29961965646353279914391515904291907012083186728964),(346,972891882211385479),(347,210015244755054),(348,69825297309781),(351,125908511170695),(354,125907571646597),(356,15533189891557614288937),(357,77682302426795191360143496),(359,954875284611965060),(360,1026932878649892996),(361,77682302485350233054691496),(362,1026937276964839556),(366,1468216364308684806),(367,76171182104317894915047592),(368,421969743245087029771089744829218136588292),(371,12544240881519320178708),(380,29961965646353279914391515904291907012083388137476),(383,92368641335345),(385,122604070346839),(387,7674561686727914750087),(388,49183728018800916076876103985697800200),(391,8892348559309915103394),(392,810742502202318983),(395,8518926508086781369194884947787824),(399,118211258949768),(400,563013732343963696),(402,881448370804924729788667076613),(403,124259243991208),(404,15053020595190753755202),(406,923326993851793540),(408,68916926151808524284928198),(410,279807395833728110513388732462),(412,65894242622850078675615876),(414,131956563624007),(416,8338892204900095426694),(417,1139529467276009619),(429,15369609357),(433,12101532538946816909380),(436,13577312604388730724423),(437,8449626711988192723080),(439,1531274456545656852),(440,118211460276420),(457,1076480171736342663),(461,1085487370991116421),(463,1017932277471658191),(482,981902380739747986),(486,1842030525603495980),(489,37783101282028116576116756),(493,77380587593330983056351400),(502,238052790648870),(506,132506520559789),(507,636377653200402804079133630633),(512,2576175538829648994626827828346928),(513,66498890040627229208240268),(518,446469076742397761965148080138657550843945),(528,12544308439912179998740),(531,125908511432872),(534,522450545680973844),(539,119688268305299409180672066),(540,846844681832336556171603361796),(544,1139531116745236676),(553,1008928375073587342),(557,237503035424878),(562,32040039506532928642973762),(564,1013430327178879126),(571,125908377215140),(572,123160269267102),(580,4132570614954423861292),(582,124258102870167),(587,968366839288701063),(593,107598678045244540498288645),(595,1139534415615606868),(596,71637304308265030409142420),(599,131951194325124),(600,76473007717344430653874309),(603,1017935026518900883),(618,69827377741911),(619,29059104867),(621,93700052955779770383769672),(625,111225344855152481960271920),(631,71939277558301698171330695),(632,132506520756420),(633,1085493419445690537),(635,77380587593326032367927453),(639,1135039063399170220),(640,1135037413527748780),(644,990912329042010308),(645,39881687934005673171805183348067860612),(650,131957436039342),(654,16980517080),(656,2535568626940742411793932958859284),(669,227057674960990),(673,2539637),(675,1080989268317118505),(677,210015244632158),(680,1013428677844287695),(687,129359564235807841105625138),(694,3456788389986304574258017345822802707950673938),(699,990909029970157716),(707,1026935627428962436),(715,210015244501051),(719,138555311210682),(725,309521885896220996390659399721),(726,123709890928766),(733,5132016674573996467982646822371460),(735,27717001269),(739,15385395270285060120658),(750,14430150840),(752,1008925627771379911),(753,1787965337157812228),(754,1769972931565568044),(757,77682782100701645718757512),(759,4612100396326377136148),(760,1013431426018943123),(761,531472590490353702),(762,3547445),(763,10920940906132697063462),(764,131956764688550),(765,15237560077027937501210),(766,8117540287063797440645),(772,3514649),(773,3547417),(776,6896306499370610955911932102082566),(778,3350821),(781,981899631221940350),(784,10920981438529343397926),(785,125909249663140),(787,314474553264290115619553845296),(788,8892267488468435869832),(789,15385039467770878173204),(790,38387564232378274579873840),(791,14499618272979467206722),(795,16175079608),(796,15369552038),(797,65894242622850079749456006),(800,2548009),(802,3449143),(805,3547447),(806,14794766178158820032578),(807,14942340130748496445506),(808,12101519022650443767849),(809,981897982156013608),(815,3547457),(817,4686035992510108131401),(821,3252585),(826,3481929),(827,2353017033360195295243216618029064),(829,126035018231867610875183154),(830,127243944051482240049889330),(831,14610298737421724516418),(832,130568490055422470280331314),(833,8302034751047589240989),(835,108863665012870),(836,9335034403677772824780),(837,33853834064321745236099138),(843,77380550699847784177467564),(845,13577375657532561621039),(847,115154464449364470646071364),(849,761166618121920597),(853,116011966996615),(854,911161349783880523082820501552),(855,38085074455495893286748226),(856,80273342496894),(859,963850593599782998),(861,841834288699143239014478413833),(862,3449189),(867,123155101302916),(870,972894630655205523),(876,3481969),(877,828761841332428821),(881,972895731106570390),(882,68915560935102388437680265),(883,132504440135849),(884,563012082606710825),(885,284383377066464612085153983016481991477477191929315369),(887,4686036006804832878640),(888,1153060607861891253),(890,3416445),(891,1013431976379195590),(896,3137845),(897,1026930674659663941),(904,8818561598410118725766),(907,65592084914379326806704292),(908,16980386007),(917,990910679572783251),(920,517249969382001811664936694590546565816366),(927,15385039467770274086965),(936,113812808843336),(945,262463237744544753136515039236),(947,1878069770868924493),(949,77682376308355324911845512),(950,846783026726225687224508809222),(951,15975389314725760540710),(952,15384967400829514850324),(954,15385147564608570695757),(956,37783433336941040001228877),(958,1720545490481061935),(960,7674633757517367353480),(963,11437828101946676789269),(966,114861087508177387602452557),(972,8818336396984582242440),(983,846777897163571333),(994,7708108024709140642116614173827076),(995,114852565098909483380678705),(996,131956563361958),(997,11363649242107861958661),(1000,123709756727497),(1001,4686036006802081357844),(1004,8302021240249244057759),(1005,13134590742770001485897),(1006,1031434828002959497),(1009,1139531116677685405),(1011,968373436358566035),(1024,170435510526005),(1031,1396246741536202805),(1037,12544348975607361216585),(1051,12101532530700077006889),(1057,210015244755038),(1058,1540295950055694421),(1061,130857051734184),(1062,20804714515),(1063,3416421),(1064,2353039321721917269672125079879748),(1065,169330495422517),(1066,3383639),(1067,8701445908878597832046021211340820),(1068,3383607),(1070,1013430327178879174),(1071,15973376166),(1072,66498963570875804693971084),(1073,154487222845510),(1075,307043285808307049324398321730),(1076,188022797295667),(1077,153936527171604),(1078,20804788277),(1080,3383679),(1082,7969952822025367494789),(1085,14496997545),(1086,8191327264454925795460),(1089,462804790350095960210877738523435230371906),(1090,1080988170349756551),(1092,8781650096964708647078),(1094,3416405),(1096,124259243991206),(1097,972895731106521238),(1098,3449173),(1100,1153060607526084765),(1101,1013427028241260745),(1102,1022439175701061830),(1103,9445804948359787282646),(1105,3137905),(1106,2576175536713622981926657091674158),(1107,262470492037476332793191841836),(1109,623994323798635252136325742724),(1110,8449626696043126374533),(1111,89469365989437036803989542),(1112,972890232944377992),(1113,3416373),(1114,1139543210634682525),(1115,130857051824305),(1116,107599010140684363212816420),(1117,423386199231971366),(1119,881516070503235683983752314957),(1120,7969961829224622055559),(1121,3514709),(1122,25692699239112873404039188),(1123,17181352105),(1124,67103352950414751847989380),(1125,8080646798916378140820),(1127,20804427826),(1128,12544240880419607224340),(1129,828759099802001543),(1130,9335178533710127866013),(1132,8449626698792509481108),(1133,8449599696438547423365),(1134,7969952819276588228756),(1135,277332120402534598015944507438),(1136,138555311251631),(1137,38388006981251042021621798),(1139,12101519016052702871593),(1140,76171182104325590422462597),(1141,1622179),(1142,32038415994872966303506438),(1143,1080963426908545158),(1144,11474437830878757224508),(1145,14496989352),(1147,3449175),(1148,3449161),(1149,3137847),(1150,572024229193990182),(1152,9298240002969432588484),(1153,175930249486384),(1154,1966243),(1155,3449129),(1157,227057070391334),(1159,990910679572979859),(1163,6789194545579271790725),(1164,8302034751047588880529),(1165,170432825540646),(1166,1139536614974398628),(1167,1711436586065690677),(1168,170432825565222),(1169,8458074324795586113269525281054740),(1170,95668787273862),(1171,4686036006804832878633),(1172,3514711),(1173,1071980961967259698),(1175,3481897),(1176,14020097521898996146268),(1177,1139528367697362984),(1178,101716906598567),(1179,14020097521899197399100),(1182,2535603292888619861285517658792004),(1183,990909030104375492),(1184,77380550699847784177729740),(1185,17181630677),(1186,131957436039345),(1187,14020088513050675388461),(1188,3514697),(1190,815249399021543461),(1191,12544240884268099321929),(1193,138554573062328),(1194,68725651447861),(1195,1783483730447679532),(1196,8855464086055177527368),(1198,1017933926738911410),(1200,15385147574503101579341),(1201,3547433),(1202,13577312604388730732585),(1203,169330495365156),(1204,15200680126069894455316),(1205,4612172457770383466516),(1206,1540278906820042759),(1207,1080989261941514281),(1208,851279847053607069),(1210,999920077985456290),(1211,2924841),(1212,900812295524917382),(1213,119860593524862),(1214,16980386005),(1215,2695449),(1217,15385147574503235821645),(1218,227057674731558),(1219,32039854985043498058178566),(1220,122060220833990),(1221,2433305),(1222,1824004582758588422),(1223,131957435981998),(1225,175929444237353),(1226,131956563624134),(1227,126035128867289459990233148),(1228,14295834808),(1229,111230030850599947548295248),(1230,31435281412784490321313800),(1232,8117414156583860076691),(1234,80273342496881),(1239,15973785726),(1243,1013431976379195542),(1244,35061985084652082872786964),(1246,1013427028241186973),(1247,15167725703),(1249,891805094995083396),(1250,3726634162791054123028),(1251,972891882211311751),(1252,131951059410985),(1254,11437373185048400936964),(1255,15973785798),(1256,66498889955036294218940468),(1258,8855419053362740609158),(1260,68010047315125724601565316),(1261,210015244730462),(1264,1711506404651393084),(1265,14020097521898996146236),(1266,940910600596194861120471334972),(1267,8412688191693260447945),(1268,564567156693471051244407005341),(1271,63140905975322333611988512585659301929),(1274,1013429776952729726),(1275,14564368510),(1276,72543961910107639308165318),(1278,125908377051269),(1279,130857253396681),(1281,108312969494662),(1283,10920940921525859852293),(1284,132506520838351),(1285,8892344049661161619596),(1287,8892262985418564313228),(1288,1085485721589112977),(1289,564557484106178380711255556244),(1290,15973638342),(1291,14020088509751603486811),(1292,139103590260905),(1293,8228216244603932786822),(1294,68916741670855888258367620),(1295,131957436063921),(1296,8191327264454925869188),(1299,131957436039359),(1300,8412697195593711812805),(1301,564566552341255224669725327508),(1304,210015244730478),(1305,120960709206164),(1306,227065191194718),(1308,8302025743849005637777),(1309,1080983771162443888),(1310,27716927538),(1311,69823015329840),(1314,68916741666347340694356100),(1316,124258102870150),(1317,116011765661830),(1320,972891882211819653),(1321,68916741666351189388239046),(1322,1080988168738947240),(1323,138555311235258),(1324,17181712597),(1325,138554573062360),(1326,17181614281),(1329,107599010100150317097787465),(1330,792726454156722311),(1331,15369551983),(1332,9445818456959444689053),(1333,65289410579971019784634500),(1334,4564077015301645584507787325751447),(1335,76171182104318444939321492),(1336,75566313316602463133253778),(1341,16980517048),(1342,309517049787042102961596702726),(1343,15839568068),(1344,50781046352487109069176966),(1346,116561655931021),(1348,9298289548613520146631),(1349,8707894651362471149736),(1350,137454323122354),(1351,990910679573217413),(1353,16175079639),(1354,20804460597),(1356,23019053109),(1357,531472590289027125),(1358,2341937569817591202134653338248789696518863101211483521068),(1361,124259915194503),(1363,9445818456959444811921),(1365,132506319446217),(1367,188022797295635),(1368,972895731106242695),(1369,9335137994716143583432),(1370,1013429776953188487),(1371,1013428677843869843),(1372,1711436585126027349),(1376,16175079640),(1377,2793783),(1378,15369535652),(1380,132506520756425),(1381,9445746396065931976861),(1383,2539687),(1384,20805697762),(1386,72543150154257864512987270),(1387,13577312604388730732605),(1388,7969952817077363474565),(1389,8449563658843288051844),(1390,8276168942867644245295767698899010),(1392,2576128491667288936085707345477676),(1393,16980385993),(1394,1139536614974202029),(1395,1080988170349756584),(1397,131405532356758),(1398,1387177408733814804),(1401,266401423530833523479219857332663364526229284976967724),(1403,123159933731020),(1405,125908511432870),(1408,132505044328614),(1409,8781668101464861769862),(1410,8707894651364618895560),(1412,15973761159),(1413,175930249977901),(1414,8302025743299115237535),(1415,65289669010057027776749735),(1418,95668787273879),(1422,1013429226996031622),(1426,10920940906132697063460),(1427,99135754523020228232028167),(1432,13577312602189103489072),(1433,1153060608063275196),(1434,37480611536681379444654146),(1435,8301958174457539494028),(1436,14020088513050675290157),(1441,1711436585663037499),(1443,1720444884563509307),(1445,1031448572972146821),(1448,1013429776953188478),(1458,125907236200617),(1462,9445818464106471563440),(1464,1842018981268070406),(1466,1085498916467212414),(1467,14093884496544902553647),(1470,115464222261428491102158895),(1476,1157563657733415089),(1479,132506319184038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4520a5c17b171d 0x81a013c0e3004e 0x22e45a181490ec6 0xe2414d884f0dea) (w 0x5dc06280bf070e 0x1c0c26184df07a6 0x7f441a80ab1056 0x27a08ac5710fee)) (q (w 0x13743938a7f150a 0x14a429381ef070a 0x140c4a286d7131e 0x26bc16482df02da) (w 0x7f41e3883d022a 0x20ec43d87ab0992 0x9c00a840f1582 0x103c13a87f701c6))) (q (q (w 0xa42f5402781c6 0x231c56d8b6507ee 0x9c41041158932 0x5260388726804f) (w 0x20843e88b510636 0x9c0adc2e50822 0x100c3a2416781c6 0xc6c1aa80410d62)) (q (w 0x12044bd837114a2 0x160c3e8816d08f6 0xc9c2b383ff1126 0x9c172841102ce) (w 0xb2a013c82101c6 0x38e57d87dd02f6 0x176444d843b12f5 0xb8c0ce87270416)))) (q (q (q (w 0x14c0178a5d0512 0x105c43d815b102a 0x9c40383bd0292 0xc6c243882082cf) (w 0x201c20b8a5d02ce 0x29920b3c149004e 0xb0c2ec8a6b0a6e 0x5ee18d8319090e)) (q (w 0xb0c18e84871711 0xba41448a6b033a 0xbc3c9816702f6 0x56c40a805314ba) (w 0x9c403841710f6 0x2d442ec41678292 0xb0c284831d00de 0x1e4c17482e314d6))) (q (q (w 0x56c40a805314ba 0x9c403841710f6 0x287a037c1670292 0x5f40ce84bf0a6e) (w 0xc6c18c82c314d6 0x2974017879300de 0x5240138807082e 0x1bc395874480df)) (q (w 0x9c403841702ce 0x526487824e80df 0x19520adc1d30a01 0x79410641678342) (w 0x5ee0c984bf0a62 0x20ec2ec81390e89 0x4e6013880714ba 0x16e409c8ac11041))))) (q (q (q (q (w 0x266420b806f0292 0x4e6013880714ba 0x115441d8b0112f5 0x6b437489250886) (w 0x20f409c8015050e 0x1eac0a4800b0b72 0xbc23b882b00de 0x201c52e8999082e)) (q (w 0x34411e4139804e 0x1bc0e241498436 0x201c01781390292 0x19c358406f804e) (w 0xe94410406780da 0x9c4038417056a 0xe9422085d880db 0xb0c18e83a70c36))) (q (q (w 0x29743c9806d14d6 0x1bc0138807082e 0xf9c06c824e80db 0x1b603687268273) (w 0x1bc03680670e4d 0x1b6014826080cf 0x1c9c4fa8ae70915 0xeec030899d05ae)) (q (w 0xf8440a83af0ace 0x19c3fb84c91466 0x2b0441d887b0f56 0x19e0138807082a) (w 0xa9c03380d70e89 0x19e01388071042 0x60c415818704dd 0x2c34146881480df)))) (q (q (q (w 0x20f42b982710ec2 0x201c3c980bb12fa 0x19c00a8821004e 0x1e0423885148293) (w 0x1c9c0c5c9f50916 0x844036892b0ec2 0x159c1d78a33102a 0x541f083bb077a)) (q (w 0x1054560814900ce 0x23cc01388071042 0x201c410841500ce 0x15445154067804e) (w 0x286c4c4406d8876 0x20820a4c2eb0dc6 0x19c01388070b5a 0xee420583de80cf))) (q (q (w 0x10ec223897a833b 0x102c0ce88210aa2 0x19c01388070772 0x201c4de8744834f) (w 0x12ea0d6c02700ce 0x1c9c032817d0316 0x1bc15187ab0ec2 0x112c1f389d101aa)) (q (w 0x159c1de83bb0e8a 0x1e4c560883b035a 0xbc0338ac5100e 0x20840d38815004e) (w 0x9e013880713ee 0x412017c03b0ed9 0xc6a01dc49911d2 0x5f418c84bf0726)))))) (q (q (q (q (q (w 0x19609782e900d2 0xa0a033c15f047d 0x238c379816f10e2 0x10e2037c58f126e) (w 0x1bfc379864b10aa 0x41647d886c81ab 0x62e1ff845f0a96 0x154c36988711461)) (q (w 0x62a0d3c8510a4a 0x874546418b8a06 0x62c25f41ad8b36 0x159c0c5c2e50822) (w 0x404241889e838b 0x74e2c185850932 0x9a093c1270ff5 0x2cdc45541e58dde))) (q (q (w 0x12b45428165046a 0x29520f9c49914fe 0xb7c0f980af0356 0x141c4f740af8932) (w 0x7f4055857d0c4e 0x11412041f3898a 0x212a102c0ab048a 0x8fe0d582138a2a)) (q (w 0x98626f82ad132d 0x70c453833509c5 0x154c2ca85070a0a 0x165c2e5854b0a8a) (w 0x2bca133c57d0156 0xbfc14941c38386 0x237c21185fa84df 0x1bba13bc36d0912)))) (q (q (q (w 0x6ac34b427b84d2 0x432141c8b71096 0x105c059410d8a26 0xa1e1dd88ca8167) (w 0x271a144c52d0bb1 0x2b3c25f4299937e 0x10440ee8326857b 0xb1e1ce831c83bb)) (q (w 0x230408e88ef1425 0x14742c185d30eae 0xffc0ee8569084e 0xb9443d83270ace) (w 0x160c2e987390502 0x4762c185d3024e 0x812165c2d3139d 0x4f413982d38c96))) (q (q (w 0x137c26286ef0dfe 0x27e4405849503e6 0x1fe42b8880d0596 0x15f43cf881103fa) (w 0x281c3b142f1804e 0x258c426891b05ef 0x1bfc19082730c96 0x137c26286ef0352)) (q (w 0x15c440680ab03e6 0x6a60fe87370afa 0x264c3aa82691341 0x4d6078813485ff) (w 0x21c42e4850315a1 0xbfc186c65510b2 0x12645a582a10be2 0xba447781a91016))))) (q (q (q (q (w 0x163c39b82f10ea2 0x2b0440880270afa 0x1dec40487f90f3e 0x9442c182f310f6) (w 0x17c415041a9823a 0x1d6c20041ed83da 0xcb2150c0ab0ea6 0x2b5407883990106)) (q (w 0x45c088829d0542 0x59c4c9826903da 0xb5c17182e911de 0x2942041c1fd120a) (w 0xc0c34141118336 0x4444d28ab514a6 0x5c445240f581ea 0xae444a86bd117e))) (q (q (w 0xc5c26286ef0312 0x1d4c3ad87590762 0x3d20b3c1fd0156 0x289c25f40f581e2) (w 0xfc02189e70256 0x4445228ab50082 0x284c13d8050807f 0xfc47782a500e6)) (q (w 0x3d403d8111148a 0x15a42b3849502ce 0x20c16589f90ac2 0x9c0d4825110f6) (w 0x5408e85830bb2 0x4f4022403f83fa 0x137c26281890cfa 0x1cf439d83b1062e)))) (q (q (q (w 0x15fc05582730e6a 0x1460fb81fd0b1e 0x125402886ef0e75 0x160c43d82cb13f2) (w 0x540d4811d04a2 0x14601f81fd004e 0x150c1228b770e61 0x195c42c88710dea)) (q (w 0x163c05582930caa 0x1cd439e840080f7 0x7f401f805105ae 0x6a408e82510156) (w 0x279a01fc027002a 0xcc2028c2e30596 0x7b43a040838596 0xad424580510106))) (q (q (w 0xae422f8723074a 0x6a443d803f1006 0x160c2ec8905004e 0x14201fc015023a) (w 0xe943894051871a 0x144329843f0916 0xae422f872d0d06 0x21ec2ec803f0f3a)) (q (w 0x540d4811d0b06 0xb2c529403f804e 0x3d602d87c480a3 0x195437986010c96) (w 0x15fc12481a10d52 0x43a095c3b10ae2 0xd5439c80f1019a 0xc5404180510d8e))))))) (q (q (q (q (q (q (w 0xad409582d714a2 0x1e843ab871f074e 0xfc2eb87fb1032 0x474128858310f6) (w 0x81201fc0150352 0xe6c04b408380b6 0x37423985d90d8e 0x192c15e409781be)) (q (w 0x210c028870b0a5e 0x117c01385d908f2 0x159c1ff809704a2 0x3360ee82e5064e) (w 0x251428a81ef013d 0x64c0f4809e81bb 0x1cc06e84bf162a 0xc6c02883550082))) (q (q (w 0x5b4240811106e2 0xffc0668ac10fa2 0xc9c17281dd0ace 0x160c43d811d007e) (w 0x1c3a01fc0150b12 0x12bc15a800f0fb2 0x226c23d8481121e 0xe94386404190ea)) (q (w 0x10ec1f080d70916 0x2b04020889b001e 0x10600a8583007e 0x12bc487843b0025) (w 0x21d444d8ac10082 0x1cea020c015007e 0x14638286f51262 0x12fc1c1808f1249)))) (q (q (q (w 0x28c40288740813f 0x27c28180518b1e 0x243c218847b0896 0x160c43d84af00e6) (w 0x241457180b30032 0xe3418d80271582 0x112c028407385c6 0x122c066c5030862)) (q (w 0x1cc02184bf06fe 0x1041c682e30636 0x2b8c059801910ea 0xfc0138ac1120a) (w 0x3641514041802a 0xef42b382990aee 0xe3455a863a8087 0xb8c00440738732))) (q (q (w 0x10c1518a49088e 0xeec1de80730532 0x2b0448280410ace 0x10601f801510f6) (w 0x10e17489bf0631 0x1ce2039c0090671 0x2924171807308aa 0xeec1de83d50086)) (q (w 0x1b1a021c87b0ace 0x110c39c40b38d9a 0xaec363801301bb 0x21d417182e90166) (w 0x42c50740438086 0x3c450985d902f6 0x1ce422b87570e3e 0x86c00580430b06))))) (q (q (q (q (w 0xb0406e801301a2 0x1b3415d858910f6 0x7841c88af68087 0x1c7c06b828708aa) (w 0xfc00a80430e72 0xb0c09c40438082 0xe44143800e8167 0x1c7c06b88dd03c2)) (q (w 0x2cc48786c70e72 0x12e2059c87b0b12 0xf9c2b383bb0726 0x10c05940d187c2) (w 0xfe00a803f0082 0x205c03084c71339 0x1063d087ed1012 0xee41f382a7059a))) (q (q (w 0x1b1c2fe80d9075e 0x10e487887b05ae 0x10c43d8a4b0bf9 0x243c43d80431386) (w 0xd544df83068087 0xf9c068856705a2 0x1ce400180d7143a 0x2ce02187570e3e)) (q (w 0xa22068c92f115d 0x8d454684ad0b5e 0x16242c183e1045e 0x8dc11440f18932) (w 0xf64254410b8a1a 0x8d4562411d8ad6 0x4742e1413987ce 0x23640db85d904f2)))) (q (q (q (w 0xeec085813907b2 0x5fc07885630ad6 0x2cc24c89cf0c72 0x10c00685890b06) (w 0x162411b8138801b 0x2cc15380408167 0x10c17782ed0776 0x21ec1d7800d05ae)) (q (w 0x2024431886a8083 0xf9c05d87a10fda 0xb5c43d83af0082 0x106021800d05de) (w 0x205c435897f11cd 0xb5c43d87a10fda 0x2ec1ef82a7001a 0x12ea059c04107c2))) (q (q (w 0x104059849901e2 0x36021800d009e 0x6ac1f082350149 0x13c11b85f90776) (w 0x243c24c814105da 0x162409c8ac1120a 0xddc245404184ea 0x1044ca89cf110a)) (q (w 0x241448784990282 0x1c8a020c00d1582 0x28c4385865f04de 0x2740b4823d04d2) (w 0x1f2428189450356 0x2654024804f0976 0xd540018027137e 0x159c168832b0692)))))) (q (q (q (q (q (w 0x35c50e83e70ad6 0x9c2c780411582 0x3443d897d04a2 0xbbc25f40438006) (w 0x9b417b404f8a06 0x2c2c4f181fd0bee 0x1d04396873b12de 0x213405587330e7a)) (q (w 0x197c32589630dea 0x210c059c70b0e0a 0x15f44be825108be 0x104560848b004e) (w 0xfc021800d10f6 0x15f405940f1802a 0xf7c2b38b088167 0x163c5188503054e))) (q (q (w 0x25f412880270166 0x25fc41b410b9582 0x1ccc396896f10d6 0x2ec0858ac1070a) (w 0x10c078858707ce 0x3443d80410006 0x122a021c015007e 0x2042078c2510606)) (q (w 0x1e7c085c80b124e 0x944560887b01e2 0x1cc1128269004e 0xeec1dc802b047a) (w 0x3640b5856b0ace 0x243c02184af0bfa 0x344be80411582 0x342006c015007e)))) (q (q (q (w 0x9041c18647072a 0x140c260816f008e 0x2cc26a85c908be 0xae176858f0afa) (w 0x1062be81fd00f5 0x1cf4283833b1149 0xac2e4800f0e82 0x15f405580b309aa)) (q (w 0x1ca2015c7370b1e 0x26c386404389de 0x1cc524897906fa 0xf5c11e81cf0056) (w 0x10ec2b585670772 0x9a42a3844b088e 0x14428180428057 0x364257800f05da))) (q (q (w 0x91c32088ae8087 0xdf40b78099008f 0x15a4343885f116e 0xb411e80cd041e) (w 0x28ac00180330052 0xac0218a1d07c6 0x111c21d84310b12 0x1e42be847b090e)) (q (w 0x944013872d0a8e 0x2b0443d84490896 0x5bc023402b84d2 0xa1411e820f10be) (w 0x1c3a016c5471406 0x6cc0f380fb0126 0x212c45b84bb013a 0x1ebc11e81cf12f2))))) (q (q (q (q (w 0xb41f1856b0ace 0x9c2be887b06fa 0x2b0403c84af0012 0xce1dc806c805b) (w 0xe0c04480910e1d 0x10ec00782ed019a 0x9c23d8487088e 0x10e560844904a2)) (q (w 0x2724230807b0e81 0x27a023c57d09aa 0x11c0cf887b06fa 0x1e425780d907c6) (w 0xa2c106404786be 0x1cb41c18023005a 0x12bc00480d910f6 0x2c0a028cac100f2))) (q (q (w 0x21ec028837d011e 0x2b0403c84af0012 0xa2c12f870e80a3 0x14450a837d005a) (w 0x39406680470ace 0x36400480330216 0x1cb40158043095e 0x10ec560887b00f2)) (q (w 0x11ec243844b088e 0xae2248251004e 0x212c54681b314ad 0x126425787110436) (w 0x2140f1870e805b 0x1c3a019c499137e 0x58c25681d50136 0xe042468aeb0066)))) (q (q (q (w 0xb458489bf05da 0x24041ea82370aa2 0x121c01584990212 0x111c21d8ac110f6) (w 0x212015c4490896 0xb6050809b0392 0x2752015c02b0b05 0xac39c400f801e)) (q (w 0xce00a803f001a 0x22dc58480230d8d 0x23414283e30ace 0x14343ab871f072e) (w 0x1624015807915ee 0xef452b8a8c8047 0x212c36381b30436 0x27f457b850d1612))) (q (q (w 0xac43d80230932 0x35c221845514b6 0x34015803308ae 0x2d1a006c03f002a) (w 0x21342fb83090d5a 0x190c30f86d50e0a 0x7f4030857d0156 0x264c35682668047)) (q (w 0x252432f88710dba 0x7f405586790cde 0x5cc2ad88fc8057 0x94c24f8595083e) (w 0x1944473851910ce 0x15d415680ab0056 0xce2828023109e 0xf441d987db1669)))))))) (q (q (q (q (q (q (q (w 0xab405585050066 0x8c427888d0aea 0x2fc32582e08067 0x1724468870b018a) (w 0x15f405585950766 0x219c328404380c2 0x8c42780ab0056 0x8c44680330086)) (q (w 0x1e843f6881d102e 0x19e2011c7fb1032 0x15f43288677012a 0xae0308575055a) (w 0x1844019c173040d 0x11e50382048087 0x1a74325896303f2 0x10c0fe80610afa))) (q (q (w 0x7f40158389070e 0x1fb440e82ad0aea 0xae3d087fb1032 0x239c0b9838704a5) (w 0x19d407585f70ca2 0x1a7434c860b12c6 0x7f403082ad0156 0x2c940ab8ab88087)) (q (w 0xe244b186fd0652 0xf2c33b869d1186 0x26342f18613086e 0x18406280bf16e2) (w 0x267416c82db1372 0x1461d880610156 0x15fc32e86490f89 0x5cc3b7867880db)))) (q (q (q (w 0x192c4e64073964e 0x285c37586ae80f3 0x4dc55780f90f1a 0x1aa436186df0dfe) (w 0x267416c80790cf2 0x137c0558001076e 0x1ce0fe807300c2 0x1cc00f8977140d)) (q (w 0x11a00fc4df03fa 0x2164497804784e6 0x180c3008607132e 0x7f42bf801f10d6) (w 0x1bd4036401f89be 0x14aa036c6030c12 0x1aa436f824905ea 0x2ac0008079076e))) (q (q (w 0x1ce15884df03fa 0x1cc0b98189004d 0x7c158806d10d6 0x1ff43ff80ab03ee) (w 0x1b612181b8803f 0x812039c3e90176 0x24bc0fc8a070afe 0x262c503407990b2)) (q (w 0x2cc4357405b80b6 0x1b7c0f98ab9108a 0x258c37a877510aa 0x15fc055861f0c3a) (w 0x3545a1407b83fa 0x11605580450ec6 0x1dd442a8ab90ed9 0x3ac30186010dea))))) (q (q (q (q (w 0x6340b98045017e 0x16c1d8857503f2 0x2163228204808b 0x7cc13982d30dfd) (w 0x2260fe857d0dde 0x22437f8963140d 0x1fc43f7802703e6 0x2263f981fd0fd2)) (q (w 0x224046c71904a1 0x10fc00740898fd6 0x202a047c44f0be2 0x4c00740918412) (w 0x7cc37a829a801f 0x5dc26785050712 0x15f405584df0c4e 0x234049c1fd055a))) (q (q (w 0x182c37a80f4811b 0x19e4338865f0c96 0x18442e82d7060a 0x11bc3ae40998afa) (w 0x28e451d83a10916 0x192c30580828137 0x15441d783cb0d3a 0x26c218808f0b56)) (q (w 0x642c787230132 0x23441687410e32 0x9c2be82ad0aea 0x174c012845c8107) (w 0x1d641ca84910916 0xcac199846d0e42 0x2661d0848a811b 0x34c04dcad5021d)))) (q (q (q (w 0x288448c804b0006 0x1cec3ac802508de 0x20c0468721120a 0x26a041c0890122) (w 0x26400180d300fa 0x1d4c047846f1442 0x962046c9050e6a 0x140c31382510ba6)) (q (w 0x11b4103816f1112 0x1ff42be808d05d6 0x4a2046c80303fa 0x137c2ba89310d3e) (w 0xe1c1b483008137 0x276a04fc6d50ce2 0x2ac382809f08ca 0x19c405f82f8813f))) (q (q (w 0x39c1308181003a 0xe140d38507114a 0x4a40fa84310916 0xec405584c309be) (w 0x117c331858f0ae2 0x22aa00ec4d508c2 0x28624c81030182 0x2843d182ad0039)) (q (w 0x117c39687131232 0x1e6c3d2802709aa 0x1e743cf82510f4e 0x296a00ec7a11266) (w 0x1cd2059c00d024e 0x28422f871b1232 0x1fe4264801f09aa 0x21ec01f801d1006)))))) (q (q (q (q (q (w 0x9c006827504a2 0x28c205fc0150166 0x40c16485030e0e 0x7f426482510b1e) (w 0x1441548ae08183 0x9b40b880c11046 0x104049820704e6 0x7405584c903fa)) (q (w 0x198c2b8887b007e 0x9d412884d508c2 0x2cc01380bf001a 0x92c4e240cd802a) (w 0xb6c16f882703ea 0x334416812b05ae 0x2ac33184d508c2 0x163c43d803f003a))) (q (q (w 0x9d41288015004e 0x2fc1d8800d0166 0x2440608810817f 0xfc006801d017e) (w 0x2cc013827510f6 0x11c3f740bf802a 0x241c32280410a8e 0xc5c231846105be)) (q (w 0x4ac0fe84d505ae 0x1fc43f987eb0fd2 0x944013857d017e 0x2ac00e80b304ea) (w 0x5443d800d007e 0x151c04487ec803b 0x1012020c87b0f36 0x46c5624047891a)))) (q (q (q (w 0x9a4057408982ca 0x163c399830d1326 0x162452d80270afa 0x12643cd87f30fea) (w 0x2be43d83e90082 0x2a344708a891095 0x12bc43e821b0782 0x5b448284690112)) (q (w 0x2ce24c8aa310f6 0x2a242cf81b31095 0x22ac10d832f151a 0x2fe16f8499095e) (w 0x12b4197823f09fd 0xff405f81650112 0xb7c0b68aa30166 0x160c43d84990bb2))) (q (q (w 0x20c046871a8113 0x25bc041c02707d2 0xeaa046c87b0e5a 0xc56a810f00fa) (w 0x45c11980348167 0x2641a4834f00ee 0x23c477848b0166 0x21ec0b6846f011a)) (q (w 0xc04480af0b12 0xca40198b70806b 0x5dc40d8389070e 0x137c02183d303fa) (w 0x20643d0881d098a 0x1de05588170ff6 0x37c01a846f1191 0x94403b8905156e))))) (q (q (q (q (w 0x21ec1f480af0112 0x21ec041874a811b 0x1e9c26187a28107 0x234041408f8a8e) (w 0x23c12883e900ee 0x3400e80af0112 0x1de00a887b007e 0x1764041803513b1)) (q (w 0x2240478583120a 0xfc03b887b015e 0xd600e8015001a 0x205c04780230055) (w 0x3401f804107d2 0x168400e83e910f6 0x9c00a85830ba6 0xbac533402b806a))) (q (q (w 0xcec1c48af7052a 0x12c425740418992 0x12644e78b0905d6 0xe1c2ca846480ef) (w 0x140c4cd85c90a96 0x1f9c3f1804100ee 0x1b5c38387570e72 0x207426481fd0592)) (q (w 0x741f480ab1032 0x174c01587ed0afa 0x5443d803f0b06 0x174c3d08035004e) (w 0x5443d8583006a 0xb6c230824a803b 0x4ac26a866303ea 0x20643d089c50762)))) (q (q (q (w 0x163c3f688170ff6 0xae05582511012 0x119201ac89d008d 0x21c440d8a3106da) (w 0x19c4337888d0eea 0x117c01a82d711ce 0xab42c783e90156 0x206c2064035898e)) (q (w 0x1c1c446877511f2 0xd442180418e0a 0x20643d082ad098e 0x2ac3f682510ff6) (w 0x3401f802b102e 0x21ec28e8ac10a2e 0xae00a801d004e 0x2a1401480a30e3d))) (q (q (w 0x12b456285330a6a 0x117c24c8a2102ca 0x1d5c2c18ac10efe 0x15f407a40359582) (w 0x192c30586f50ae2 0x11e38587050cbe 0x1fec40c87a11086 0x21ec28e8ac104a2)) (q (w 0x76201ac035004e 0x1ce44e78297046a 0x20643d0812b05ae 0x7ec12888090ff6) (w 0x16240158499006a 0x74560851d0b06 0x5443d803f001a 0x192c47b823a801b))))))) (q (q (q (q (q (q (w 0x76518870b0e0e 0x28c400e80950e15 0x11c518401d8afa 0x743cf880d0ff2) (w 0x7439b402b8b1e 0x934281802a806b 0x3420d8637004e 0x175c0e9402b802a)) (q (w 0x93407f82510056 0x106c00a86370bae 0x1264311402b801a 0x2a3454482de807f) (w 0xcbc1e2803f045a 0x934388800b0142 0x8cc2e240478932 0x1de48e84f9089a))) (q (q (w 0x170428985990d11 0x16c4538408381fa 0x8b41198083087a 0x1dc1678ac514fe) (w 0x2c001804715ca 0x9340fd84990e22 0x2dc098870e808f 0x11442d8802d151a)) (q (w 0xb3c10d8a7f113e 0x79c03b84af00ea 0xdcc42584bb03d2 0x12645848b1d06f2) (w 0x16040238103139e 0x54126800d0836 0x1c6c00d871c805b 0x2b145428029013a)))) (q (q (q (w 0x7a41b9802d02ca 0x212c25d88b7163a 0x11c08189cf1612 0x126400a824d0b02) (w 0xd2016c00d0836 0xf14546823110c2 0xfc00581331512 0x140c513832f06b6)) (q (w 0x494026837b0092 0x163c16f81030142 0x11fc01382510076 0xb42c285d3090a) (w 0x3400a841b0056 0x762c7801c8017 0x12ec16b816f0be5 0x9c00e8503139e))) (q (q (w 0x2024093857f04a2 0x3400584190ff6 0x7a4229400b8932 0x212c1fd83f903ce) (w 0x1264015c9cf0976 0x103c2088015022a 0xb5c16f402d801a 0x2c943128949060a)) (q (w 0x29fc25682a7028e 0xb2436b852709ba 0x126440e84c903fa 0x140c3d087ed00c2) (w 0x25c40798112806b 0x13c41a887570e72 0x8644ae8af706b6 0xfd4504850f036e))))) (q (q (q (q (w 0x1dfc24c802d006a 0x103c2088015022a 0xcf4182402d801a 0xb3c312832b1292) (w 0xa9c0a38165031e 0x126400a8a7f095a 0x140c015403580c2 0x1b5c01a84dd0a4e)) (q (w 0x207426481fd0592 0x1fb43d0802d023e 0x2c2078411022a 0x2e00680150932) (w 0x15f4011878706dd 0x22345928027028e 0x19e4338864b12c6 0x130c2d082ad07d2))) (q (q (w 0x1ce4140881d03fa 0x1fec20887ed0f42 0x34207800b102e 0x130c0214023802a) (w 0xac01981b08057 0x239c32883610712 0x2ac3d081fd0046 0xab42ba881907d2)) (q (w 0x10443f6881d0ff6 0x2c006840f102e 0xae47d8a308047 0x1ce409684970ead) (w 0x5440e80230e3e 0x1c7a011c00d081e 0x2bdc3ab802d9422 0x174439c88b51132)))) (q (q (q (w 0x3420780150046 0x2ce402f80ec8047 0x19bc35c8217042a 0x261447e86f30c3a) (w 0x2c5401b840708be 0x12d42598203124a 0x163c26380ab02de 0xab402040338ace)) (q (w 0x1b945404035898e 0x37c15280d300fa 0x159c01984070b02 0x3425f84b90ad2) (w 0x220a019c0150fce 0xc14338888d0eea 0x140c1b6803305ae 0x163c4218a3108be))) (q (q (w 0x131c156857507d2 0x1c7c3ab873900c2 0x94428b87a1006a 0x103c3f68819102e) (w 0x9c055800d0822 0x1b1c0ae89168067 0x1c7c3f3820b11a6 0xcc12687390eae)) (q (w 0xce006840f002a 0x24c2ec88c70f41 0x9c40e84c304a2 0x1fec40b80230066) (w 0x5420784110fda 0x29a011c00b001a 0x183c350821701de 0x10dc326876d0bc6)))))) (q (q (q (q (q (w 0xec405584350866 0x25ac0c2890a8067 0xca01ac52112d2 0x3e44b283651686) (w 0x1a8435286f50db2 0xd421a84330eda 0x16c022805501d2 0x137c26281fd00f6)) (q (w 0xce2ba83b10afe 0x1c2c325884d0ad9 0x15fc0558a3102ea 0x249201ac58f0762) (w 0x261c570803703ae 0x260c32a814d037a 0x90432188590dea 0x2ac28184bf02de))) (q (q (w 0xb5c23084630b1e 0xd426b870a8077 0xd6095803b1462 0xcc013858f09aa) (w 0x15fc17988190f42 0x202412888170aea 0x10dc159893c8077 0x132c362866b0c5e)) (q (w 0x176423184610a2e 0x944055858f09aa 0x231c01385750762 0xbcc01d818300c6) (w 0x106c4048127102e 0x2c00680151032 0x13543fb403b8046 0x2ddc59c88a68083)))) (q (q (q (w 0x163c23184611686 0x9c37a87670e16 0x1e6c26d86430c96 0x2ac3f989590066) (w 0x1043f8857f0aea 0xd2019c00d0832 0x9343cd87f70b1e 0x10401985170c6e)) (q (w 0x3420c80150fe2 0x194a019c57f0aea 0x29a421f89410a1a 0x9a01ac3a9091e) (w 0xd4020c45f09aa 0x70201ac5d70b42 0x206c173824912da 0x1804446876710aa))) (q (q (w 0x10e1d880ab0c06 0xec41738a7d129d 0x9a022c2db05b2 0x9142ab81f515ba) (w 0xb641d8857f16e2 0x21c434e864b05b6 0x11e05580450d26 0x1e9c26f8ad70301)) (q (w 0x1a8c3968713006a 0x271407582fd05f6 0x11434c86d9008e 0xcc02183b10156) (w 0x26740df805c8087 0x2ac26188b904c2 0x1a9433a88e7109e 0x223417380c5055a))))) (q (q (q (q (w 0xec42bf83f30d42 0x118c46f8a30808b 0x75c013858f09aa 0x1e9c3a0824d0286) (w 0x11e05d80150156 0x93439680350e25 0x239c02280470c6e 0x19d4384881b05ce)) (q (w 0x1a94494888d0ece 0x5402183f30d42 0xcc15683b10afe 0x83c05d894c806b) (w 0x19ec17384a513c2 0x15d4446884f0dea 0x134c26682ad0762 0x28c4013404389a2))) (q (q (w 0x134c26780430e0a 0x168400a8033006a 0x1b6c45c40338afe 0x15d442782611246) (w 0x10cc04f84c3055a 0x137c2c7809b086a 0x18dc40880270986 0xc4156879f049a)) (q (w 0x5401987eb101a 0x1e7a019c00d0832 0x6c3f58031118e 0x5401982510ba6) (w 0x23b2018c00d0832 0x904122896d16ee 0x190c35087051616 0xce2c7857f0cae)))) (q (q (q (w 0x50c38480bb10ad 0x8541e681d716ee 0x193c194813b0cf6 0xcc37a8961128e) (w 0x135433184610e76 0x18dc41380270b1e 0x540558183049a 0x208c00684190fde)) (q (w 0xec400d82510afe 0xc5c4a38084806b 0x9442bf80ab0b1e 0xabc01381fd0036) (w 0x209c04781fd00a2 0x1bd401a87a31046 0x94400684190fde 0x2a9a021c80b0036))) (q (q (w 0x1354390845f004a 0x10c2eb80270eb2 0x202c00d82510e76 0x282c4c988268087) (w 0x45c13489710116 0x1cec3ac80250096 0x180c07587210176 0x1e8c03080430cae)) (q (w 0x6c12881f7006a 0xc43c187ef1016 0x3400a803b0832 0xe2a00dc0230016) (w 0xd8c41b868d0ef2 0x85443482b10bca 0x8140b885570ab6 0x94400f8241048a))))))))) (q (q (q (q (q (q (q (w 0x3ac0fc80bb00da 0x180c30f86710d42 0x15fc3ff80150c86 0x1ff426381830ff2) (w 0x1fec20c87e900c2 0x140c22d4025801a 0x914141864b004e 0xc62ad8553092a)) (q (w 0x192c013870b056d 0x13ac29c82050a06 0x104247403589ba 0x2dd201dc3a90bae) (w 0x113c2d289410b1e 0x1cd4565803b0862 0xc425180350ea6 0x15fc3ff85a103ee))) (q (q (w 0x1c6c1d487fd0306 0x129c13f40318bae 0x6e201ac50d0a1e 0xd4080856111aa) (w 0x1c6c1d4803104a2 0x1ddc00a86370bae 0x1fec20c87e90ff2 0x9437a884f001a)) (q (w 0x180403c8606804b 0x7c128807310d6 0x184012880303fa 0x1ffc00a8183098e) (w 0x10643f487fd0ff2 0x54a00fc00d0ff6 0xca437a8615128e 0x157453184a10066)))) (q (q (q (w 0x163c26180ab0ab6 0x137c261832509be 0x1574019884f0ab6 0xc624a892a804b) (w 0x2a740e185030fb6 0x251c5a1869b1462 0x1bd436c870b13ca 0x190c323864b109e)) (q (w 0x118c2308025048a 0x163c26a81f709be 0x200c01382510986 0x93446386370ba6) (w 0x15fc3f4801f0f3a 0x1fec3fc87fd0832 0x2c011801b0ffe 0x2e00680150156))) (q (q (w 0x1f1400dc55b0945 0x192c42786f5048a 0x1c2c382856f0cbe 0x206400e8a31102e) (w 0x122200ec58f0afe 0x9040fc821502e2 0x7e3258963048a 0x6e122801b0409)) (q (w 0x157410b896d0001 0xc434040018156 0x1a2c15540238afe 0x8c2ac83b714c6) (w 0x182402f886b0002 0x6c3238649125e 0x1aa436186ff1672 0x15bc263801f0cf2))))) (q (q (q (q (w 0x184281857f0156 0x1d41b986288003 0x273c584884b0682 0x440b849913fa) (w 0x118438f801d0a06 0x163c26a875708c6 0xf1c00a87a1004e 0x202420b87ed1032)) (q (w 0x2c20a881d0816 0x95c38b4001801a 0x19c5b2815f061e 0x1ce200fc49907ea) (w 0x10543bf801512e2 0x1ce2011c00d0016 0x8c0ac802581ae 0x2c20a824d0296))) (q (q (w 0x14f2018c015001a 0x68c195837302b6 0x8c37382010a1e 0xc42b480250472) (w 0x1684000824d003e 0x102c3bf8417002a 0x340058415103a 0x9341ed81868003)) (q (w 0x41288a7b0ba2 0x102c4048015103a 0x6006800b082a 0x105400a85810de1) (w 0x1ce200fc00d0016 0x105400a801f02f2 0x254a00fc00d0016 0x2c20a801f0a2e)))) (q (q (q (w 0x205a011c001001a 0x5bc2a186390036 0x81c427885905ae 0x2c9430f861d0342) (w 0x7f4264857f1032 0x9651e861c8037 0x12ec281801d004d 0x15a4012862102de)) (q (w 0x6c0a3823d041e 0x7f42bf826904e6 0x9343d0873901ae 0x420b87ed0046) (w 0x7c128840b1012 0x54005800d082a 0x115401f89e88037 0x12f4147837b15ee))) (q (q (w 0x15a42b5822b10be 0x79440b401d81ae 0x7411e827d014a 0x2c94310814702de) (w 0x1fb426482510a2e 0x35c12687a103fa 0x24bc32d8292803b 0x7f439c801b003a)) (q (w 0x8c12687a10eae 0x105420b8001003e 0x600680150016 0x954005c4191011) (w 0x411080530b42 0x103c20887ec801b 0x6e05c85ba802b 0x3200ec5bf0c69)))))) (q (q (q (q (q (w 0x21b4000400d802a 0x20440a584f6802b 0x2ccc0dc81b50986 0x1cfc1b782690862) (w 0x1fe40dd80c7055a 0xbcc0918809082a 0x14c405877b001a 0x190c44680010442)) (q (w 0x214a00ac027002a 0x1704134801d803a 0x174c3fc86890b32 0x34179841b004e) (w 0x7e000822100a6 0x18e2011c37b101d 0x18d442c80231002 0x12642e0826910a6))) (q (q (w 0x411080530ff2 0x144c49a84ba804b 0x7c012859b036e 0x174c0e685850ef6) (w 0xbcc20d80270932 0x8840298015001a 0x1c140ff401f8002 0x64415382690ee2)) (q (w 0x2a2c53f85c50b7a 0x15f400f84f9007e 0x31c24c81cd004e 0x411080530ff2) (w 0xbcc20d85d30b0a 0x2c1200fc015001a 0x64408640258932 0x216401186390972)))) (q (q (q (w 0x12640a389670c6a 0x411080530ff2 0xc602c869c8047 0x8c56282a706de) (w 0x10c455981a5004e 0x31c2e98585003e 0x88402987f90836 0x5400682f30002)) (q (w 0x6441888924802b 0x8841bd85130c72 0x1054404401f8002 0x41108053002a) (w 0x111422c800e802b 0x174406480fe8047 0x54205800d05e6 0x4d439c4033827e))) (q (q (w 0xfec1fc84af0eae 0x289c4ca81ef115a 0x6bc0db84bb128a 0x4fc24c8a19057e) (w 0xd600a840f0066 0x2a2a00dc01b001d 0xd400d84f9047e 0x3417980010442)) (q (w 0xcc24c80150816 0x6cc24c82128037 0x10bc0118738806b 0xefc132899507f2) (w 0x6c2cd8499081e 0x6b201dc0150066 0x29fc0b0829f0782 0xec00784f9007e))))) (q (q (q (q (w 0x5400d8035057e 0xf4200dc033027e 0x15e449080359586 0x2b1415387fb018e) (w 0xebc1e084af02c2 0xafc31c816f004e 0x103c2f084b9021a 0xcc00682f30932)) (q (w 0x6c00082210816 0x4c4070403b802a 0x6b4546840704ba 0xafc2cd803b04ca) (w 0x4341bf8381036e 0x18e425c84fb03d6 0x6c19585e1004a 0x88424c813f0066))) (q (q (w 0x103c00682f30002 0x1fea00dc0150816 0x9600a840b081e 0xb457b84590041) (w 0x1d5c39c877f0fc6 0x93c2e88015081e 0x8653d80010442 0x9141da862b0c85)) (q (w 0x2312016c0ab0bc6 0x228c5bb403384c6 0x23441b785550d5a 0x2ac01884c3055a) (w 0x3aa018c0c70afa 0x21b402b86490c12 0x31c2be8211005a 0x22341d988d0805b)))) (q (q (q (w 0xe241c387050cfe 0x141c018862d0a96 0x2ac135829112ae 0x8440638033029e) (w 0x21b2018c2ad0986 0xb4018873f0c86 0xab4261803302a2 0x8440b8819103a)) (q (w 0x41088025018e 0x54207800d0b42 0x233c468400d8036 0x214c321863d1186) (w 0x31c108826b0e7e 0x360068026802b 0xa7c2a58ab1009d 0x25d40ce8a8f08be))) (q (q (w 0x3428e89050772 0x342c1401b804e 0x3413a87fa8043 0x115c082801a804b) (w 0x48c01387390686 0x88401280210ba6 0xd200dc00d0002 0x2b140b78247054e)) (q (w 0xe7c00f8639075e 0x15e4063821105d6 0x9c2be84990036 0x4110824f1432) (w 0x14ea00fc00d0b12 0x231431a845f0aaa 0x5c0a887cb1442 0x88c00040178422))))))) (q (q (q (q (q (q (w 0x28d2019c00d004b 0x288425d863508be 0x51c0b0819112ce 0x7c4e740358932) (w 0xd401f8af705d6 0x1d5c3f1851d120a 0x9c39c82210246 0x842e980010036)) (q (w 0x7e00680330b12 0x1c143be801512ad 0xc439f842d0c86 0x205c1568017005a) (w 0x1fb40e88757003e 0x174c0918819103a 0x168411080270042 0x31c006851d120a))) (q (q (w 0x56000801b0af2 0xeb40708023000d 0x291418d800506ea 0x36c0be81951162) (w 0x159c449818b07fe 0x93c1e3851d038e 0x208439c82e50b12 0x160c00d82210246)) (q (w 0x545718001001a 0xdac0548318800f 0x12643ee82c513fe 0x207412782e5000e) (w 0x160c57185890246 0x147400d83c7002a 0x1e0008221001a 0xb9421380e313fd)))) (q (q (q (w 0x1762006c5830b12 0x29fa00ac583000e 0x93c3ee85830ed6 0x5e2c480010442) (w 0x6e185852f139d 0xc3c00fc21d020d 0x6c14c86c70022 0x93c16284f3002e)) (q (w 0x160c00a8ac91556 0x411084990b12 0x5614387388023 0x5600a80cf0e71) (w 0x4c002801105aa 0xf8c05684b6802f 0x6e1e18589127e 0x1fec40488190071))) (q (q (w 0x22440ca81188043 0x4110824f0042 0x7c00b801b05e6 0x294a009c5890026) (w 0x8200bc4b90a5e 0x1c2ec801705ca 0x42c1801105e6 0xeec03587388023)) (q (w 0x4c17486c70012 0x2b6453540098022 0x23ac25e817d032a 0x4c12780110012) (w 0x262c480010442 0x160c0048aab0bb1 0xec454d4009800e 0x4640487fb0afe))))) (q (q (q (q (w 0x4e17980210001 0x94400bc07f004d 0xffc22f80070002 0x242b3801305ca) (w 0xc6c0ca824e8027 0x8841bf8375097e 0xb941ff85890002 0x93c11385d88037)) (q (w 0x160c2c4800705d2 0xa7a00fc0010442 0x3741ef8a8f002a 0x159c0a281df003e) (w 0x2c3a004c0090026 0x20741718b01071e 0x16240008221049e 0x2600380b50012))) (q (q (w 0xdc2009c00704a1 0x5615d819d0696 0x7e4488195063d 0x8e2c7802b10d9) (w 0xaec38f8071058d 0x8617980010042 0x7c2c4402b8012 0x11e200fc0090056)) (q (w 0xb9444983ff012e 0x160c2b38009000e 0x940048021003e 0x200c2eb8b6c8013) (w 0x28fc063850303e2 0x9c42b9828d0046 0x7e00080070032 0x204442985d7043d)))) (q (q (q (w 0x9c42b9801f0ff2 0x1c00480190002 0x1f1c011401f804e 0x195448180270b1e) (w 0x2a5432188590dea 0x1c00480190002 0x31c3e980268043 0x9c400f80210ff2)) (q (w 0x1c00480190002 0x12fc2858514803f 0x5f403483330242 0x2c4097806505d2) (w 0x1bd44f140218896 0x21c53786430e76 0x843e980bb10da 0x9c1388ac10442))) (q (q (w 0x400380090032 0xf8435584ae8043 0x112c058872b0176 0x844088741051a) (w 0x2664560824f04e2 0x642b98221003e 0x6600080070012 0xee400d8ac1001d)) (q (w 0x3e00487d1002a 0x27e401381950389 0x8842c48ac1049e 0x340078a450002) (w 0xb9400487d10222 0x9c414640098032 0xd9c16e86690186 0x15cc05583f307e2)))))) (q (q (q (q (q (w 0x4179800704a2 0x360008a990afe 0x104420b84190021 0x32007c0010012) (w 0x2a006c00f007a 0xba005c0090822 0x10842e380eb086a 0x15cc11080c7079e)) (q (w 0x24a43fd888d0afe 0x22ec32186490c12 0x15fc007800d048e 0x106400082110016) (w 0x1c0048251082e 0xec43fd400d85e6 0x105c20c800d0016 0x8dc51440098012))) (q (q (w 0x25d4536843b088e 0x241400486f7136e 0x2e1dc85511582 0x14001814904b5) (w 0x5a001c3b90816 0x4002c00b08be 0x9dc518400b881e 0x210c21a8b7d1672)) (q (w 0x3e138801c801b 0x2794008c0590dfd 0x2a4c138800f1006 0x9c000800704a2) (w 0x944000840f000a 0x250c3fd4005800e 0x440e85d901ee 0x243f6800704a2)))) (q (q (q (w 0x276c3808aec801f 0x32c50e845f0176 0x2420583b90006 0x562c7800104e2) (w 0x195c38286ff0019 0x1cfc31a85f50bde 0x543fd80c710a6 0x15f42c7800f0a2e)) (q (w 0x15cc10880ab004e 0x20643bf80090fda 0x9440008271102e 0x160028739000e) (w 0x20432b86ff0379 0x10d421988b30bea 0x9c42b980ab10a6 0xa7a006c58f0afa))) (q (q (w 0x674395824f057e 0x1fec20580030bba 0x9c0378431001a 0x1dfc40c873904e2) (w 0x9442b982110442 0x126424d8001000e 0x1e643874003800a 0x6440cc85f90976)) (q (w 0xfc1ad8ab7032e 0x2400388ab095e 0x162424c8aa31582 0xfb437f400f881e) (w 0x13740e585a702de 0x2b1401f84ad0052 0x9c4005800f02c2 0x42b980070422))))) (q (q (q (q (w 0x163c20785830932 0x103c2c4824f004e 0x88412880050006 0x9a001c0070002) (w 0x204c4068955001a 0x1fe424d8001000e 0x172401340058006 0x82c1d4853f0a06)) (q (w 0x20442a785550bae 0x24407b88d10f3e 0x230c38e80051016 0x214c31a863d10e2) (w 0x243f587f9018e 0xc409800104e2 0x444f14005800e 0x20440008271004e))) (q (q (w 0x204c00284151582 0x552005c003000e 0x140c3e985c9017a 0x2c240c1857d0b1e) (w 0x1adc1278027006e 0x202c24c88db0b12 0x1cac56088110016 0x9c4002844b082a)) (q (w 0x1cdc10882210156 0x1c00188130ae6 0xe00188090002 0x21b4011851b11e1) (w 0x163c2b98271147e 0x1c12880270002 0x3ac35d83f2800b 0x157c30586a11186)))) (q (q (q (w 0x31c1d886810cf6 0x20642eb8a590ffe 0x15fc10884d1105a 0x40098573000a) (w 0xd1449b40078006 0x76c37a88df123e 0x8c321846108c6 0x9c451f886d09aa)) (q (w 0x42c785730156 0x9c2c78007000a 0x1fa2003c0030026 0x1fb42eb8a590072) (w 0x400387f10fe6 0x280030012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h11 h12 h16 h27 h28 h31 h32 h44 h64 h115 h116 h122 h124 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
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
  have good : Claims4 f s1562335 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1215,(R Z2219 u123 123),Z3432⟩,⟨Z288,Z1545,Z2469,Z3666⟩,⟨Z705,(R Z1839 u44 44),Z2804,Z3880⟩,⟨(R Z983 u91 91),(R u101 Z2000 101),(R u124 Z3097 124),Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4140 u48 48) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,(R u37 Z2287 37),Z3510⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1698 65) 101),Z2563,Z3718⟩,⟨Z765,(R u37 Z1875 37),Z2869,(R Z3910 u8 8)⟩,⟨(R Z1040 u116 116),Z2052,Z3158,(R Z4025 u48 48)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 (R Z1362 u11 11) 27) u28 28) u31 31),Z2361,Z3572⟩,⟨Z469,Z1752,(R (R u115 Z2646 115) u123 123),Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R Z2911 u116 116),(R Z3957 u14 14)⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),(R Z3207 u122 122),Z4048⟩⟩,⟨⟨(R u12 Z161 12),(R u85 Z1488 85),Z2394,Z3620⟩,⟨(R (R Z559 u76 76) u91 91),Z1796,Z2765,Z3833⟩,⟨Z925,(R u37 Z1959 37),(R u121 Z2939 121),(R (R Z3980 u15 15) u127 127)⟩,⟨(R u85 Z1157 85),(R Z2166 u122 122),Z3321,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1224,Z2250,Z3437⟩,⟨Z333,(R Z1549 u96 96),Z2478,Z3680⟩,⟨Z716,(R Z1844 u44 44),(R Z2829 u51 51),Z3885⟩,⟨(R Z1011 u28 28),Z2023,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4009⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1312 u28 28),(R u101 Z2316 101),Z3517⟩,⟨(R u65 Z434 65),Z1723,Z2586,Z3724⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),(R (R Z3940 u14 14) u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,(R Z3181 u64 64),Z4032⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31),Z2367,Z3578⟩,⟨Z479,Z1756,Z2666,Z3799⟩,⟨Z896,(R u101 Z1932 101),(R u57 Z2918 57),(R Z3962 u15 15)⟩,⟨(R u85 Z1105 85),Z2135,(R (R Z3233 u31 31) u64 64),Z4081⟩⟩,⟨⟨Z177,Z1500,Z2409,Z3644⟩,⟨(R u16 (R u12 Z576 12) 16),(R u115 Z1801 115),Z2770,Z3841⟩,⟨Z932,(R u37 Z1970 37),(R u121 Z2943 121),Z3984⟩,⟨(R u85 Z1167 85),Z2170,Z3327,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u124 Z2257 124),Z3488⟩,⟨Z344,(R u32 (R u16 Z1620 16) 32),(R Z2486 u80 80),Z3696⟩,⟨(R Z720 u80 80),Z1855,Z2842,(R Z3898 u8 8)⟩,⟨Z1017,Z2044,(R u57 Z3111 57),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1322,Z2329,Z3524⟩,⟨(R u65 Z443 65),Z1728,(R Z2592 u122 122),Z3756⟩,⟨(R Z774 u80 80),(R u101 Z1894 101),Z2894,(R Z3947 u14 14)⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),Z3192,Z4038⟩⟩,⟨⟨Z139,(R u21 Z1452 21),Z2371,Z3602⟩,⟨Z495,Z1761,(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨Z903,(R u101 Z1936 101),(R u57 Z2922 57),(R Z3968 u15 15)⟩,⟨(R u85 Z1109 85),(R Z2141 u44 44),(R u124 Z3301 124),(R Z4085 u48 48)⟩⟩,⟨⟨Z186,(R u32 Z1513 32),Z2417,Z3653⟩,⟨Z645,Z1813,Z2791,Z3868⟩,⟨(R u27 Z941 27),Z1983,(R u57 Z2952 57),Z3993⟩,⟨Z1182,(R (R Z2193 u11 11) u44 44),Z3335,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4135 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1268 121),(R u124 Z2266 124),Z3505⟩,⟨(R Z400 u80 80),(R u37 (R u1 Z1672 1) 37),(R u121 (R u115 Z2516 115) 121),Z3712⟩,⟨Z761,(R Z1868 u116 116),Z2862,(R Z3906 u8 8)⟩,⟨Z1029,Z2048,(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1337 u122 122),(R Z2354 u14 14),Z3566⟩,⟨Z455,Z1735,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2906 u116 116),(R (R Z3952 u14 14) u48 48)⟩,⟨Z1076,(R u121 Z2093 121),Z3200,Z4042⟩⟩,⟨⟨Z151,(R u85 Z1481 85),Z2375,Z3616⟩,⟨Z505,Z1770,(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨Z920,(R u101 Z1940 101),(R u57 Z2926 57),(R Z3973 u15 15)⟩,⟨(R u21 Z1130 21),Z2152,(R (R Z3314 u96 96) u127 127),Z4091⟩⟩,⟨⟨(R Z193 u76 76),Z1533,(R Z2432 u127 127),Z3660⟩,⟨Z651,Z1822,Z2796,Z3876⟩,⟨Z968,(R u101 Z1995 101),(R u57 Z2956 57),Z3997⟩,⟨(R u32 Z1193 32),Z2201,Z3353,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4120,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1218,(R Z2220 u123 123),Z3433⟩,⟨Z291,Z1546,Z2472,Z3668⟩,⟨Z707,(R Z1840 u44 44),Z2806,Z3881⟩,⟨Z989,Z2009,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4002⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1309 u28 28),(R u37 Z2291 37),Z3512⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1703 65) 101),Z2565,Z3719⟩,⟨Z767,(R u37 Z1878 37),Z2872,(R Z3914 u8 8)⟩,⟨(R Z1041 u116 116),Z2054,Z3178,Z4026⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u27 Z1363 27) u28 28) u31 31),Z2362,Z3574⟩,⟨(R u12 Z473 12),Z1753,Z2659,Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u57 Z2914 57),(R Z3959 u14 14)⟩,⟨(R u21 Z1085 21),(R u121 Z2109 121),(R Z3209 u122 122),(R Z4049 u127 127)⟩⟩,⟨⟨(R Z164 u8 8),(R u85 Z1490 85),Z2399,Z3635⟩,⟨(R (R Z561 u76 76) u91 91),(R u115 Z1797 115),Z2766,Z3835⟩,⟨Z927,(R u37 Z1960 37),(R u121 Z2940 121),Z3981⟩,⟨(R u85 Z1158 85),(R Z2167 u122 122),Z3322,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1227,(R u124 Z2252 124),Z3439⟩,⟨Z334,(R Z1550 u96 96),(R Z2483 u80 80),Z3689⟩,⟨Z717,Z1845,(R Z2832 u51 51),Z3886⟩,⟨(R Z1013 u28 28),(R (R Z2035 u8 8) u48 48),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1315,(R u101 Z2317 101),Z3519⟩,⟨(R u65 Z437 65),Z1724,(R (R Z2588 u116 116) u122 122),Z3742⟩,⟨(R Z771 u80 80),(R u101 Z1889 101),(R Z2885 u64 64),(R Z3942 u14 14)⟩,⟨(R u85 Z1060 85),Z2060,Z3183,(R Z4033 u127 127)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u27 (R Z1367 u11 11) 27) u31 31),Z2368,Z3579⟩,⟨(R Z484 u14 14),Z1757,(R (R Z2672 u51 51) u60 60),Z3816⟩,⟨Z898,(R u101 Z1933 101),(R u57 Z2919 57),(R Z3963 u15 15)⟩,⟨(R u85 Z1106 85),(R Z2138 u44 44),(R (R Z3234 u31 31) u64 64),Z4082⟩⟩,⟨⟨Z179,(R u32 Z1501 32),Z2412,Z3645⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u115 Z1808 115),Z2771,Z3854⟩,⟨Z933,(R u37 Z1971 37),(R u121 Z2944 121),Z3989⟩,⟨(R u85 Z1168 85),Z2187,Z3328,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2260,Z3495⟩,⟨Z346,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2487 u80 80),Z3707⟩,⟨(R Z721 u80 80),Z1859,(R u115 Z2851 115),(R Z3900 u8 8)⟩,⟨Z1020,Z2045,(R u57 Z3112 57),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1325,Z2335,Z3525⟩,⟨(R u65 Z446 65),Z1729,(R u115 Z2633 115),Z3757⟩,⟨(R Z775 u80 80),(R u101 Z1895 101),Z2899,(R Z3949 u14 14)⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3193,Z4039⟩⟩,⟨⟨Z141,(R Z1470 u31 31),Z2372,Z3613⟩,⟨Z502,Z1762,(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨Z904,(R u101 Z1937 101),(R u57 Z2923 57),(R Z3970 u15 15)⟩,⟨(R u85 Z1111 85),(R Z2143 u44 44),(R u124 Z3302 124),(R Z4086 u48 48)⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1515 32),Z2421,Z3654⟩,⟨Z647,Z1818,Z2792,Z3873⟩,⟨(R u27 Z944 27),(R u101 Z1985 101),(R u57 Z2953 57),Z3994⟩,⟨(R u32 Z1187 32),(R (R Z2194 u11 11) u44 44),Z3337,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4136 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),(R Z2271 u76 76),Z3506⟩,⟨(R Z401 u80 80),(R u37 (R u1 Z1677 1) 37),Z2541,Z3713⟩,⟨Z762,(R Z1869 u116 116),Z2863,(R Z3907 u8 8)⟩,⟨(R Z1037 u116 116),Z2049,(R u121 Z3138 121),Z4022⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4164 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1338 u122 122),Z2356,Z3568⟩,⟨Z459,Z1749,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R Z2907 u116 116),(R Z3953 u14 14)⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),Z3204,Z4044⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),Z2376,Z3617⟩,⟨(R Z509 u76 76),Z1774,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z922,(R u101 Z1941 101),(R u57 Z2927 57),(R Z3975 u15 15)⟩,⟨(R u21 Z1133 21),Z2154,Z3317,Z4092⟩⟩,⟨⟨Z247,Z1536,Z2464,Z3661⟩,⟨(R Z669 u69 69),Z1825,Z2797,Z3877⟩,⟨(R u115 Z969 115),(R u101 Z1996 101),(R u57 Z3011 57),Z3998⟩,⟨(R u32 Z1197 32),Z2205,Z3403,(R Z4115 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1220,(R Z2221 u123 123),Z3434⟩,⟨(R Z298 u69 69),(R Z1547 u96 96),Z2473,Z3670⟩,⟨Z714,(R Z1842 u44 44),Z2814,Z3882⟩,⟨Z992,Z2011,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4143,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1310 u28 28),(R u101 Z2304 101),Z3514⟩,⟨Z406,(R u101 (R u65 Z1704 65) 101),Z2566,Z3721⟩,⟨Z768,(R u37 Z1879 37),(R Z2880 u64 64),(R Z3916 u8 8)⟩,⟨(R u21 Z1044 21),Z2055,(R Z3179 u64 64),Z4028⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31),Z2365,Z3575⟩,⟨(R u12 Z474 12),Z1754,Z2660,Z3794⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R u57 Z2915 57),(R (R Z3960 u14 14) u127 127)⟩,⟨(R u85 Z1103 85),Z2112,(R Z3210 u122 122),Z4079⟩⟩,⟨⟨Z173,(R u85 Z1493 85),(R (R Z2404 u15 15) u48 48),Z3637⟩,⟨(R (R Z562 u76 76) u91 91),(R u115 Z1799 115),Z2767,Z3837⟩,⟨Z929,(R u37 Z1961 37),(R u121 Z2941 121),Z3982⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),Z3323,(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1230 u96 96),Z2254,Z3445⟩,⟨Z335,(R Z1552 u96 96),(R Z2484 u80 80),Z3690⟩,⟨(R Z718 u80 80),Z1848,(R u115 Z2838 115),(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z1014 u28 28),Z2042,Z3105,Z4013⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4154,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1316,(R u101 Z2320 101),Z3521⟩,⟨(R u65 Z440 65),Z1726,(R (R Z2589 u116 116) u122 122),Z3746⟩,⟨(R Z772 u80 80),(R u101 Z1890 101),Z2887,(R Z3943 u14 14)⟩,⟨(R u85 Z1062 85),Z2061,(R Z3184 u64 64),Z4036⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z1435 124),Z2369,Z3589⟩,⟨Z491,Z1758,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨Z899,(R u101 Z1934 101),(R u57 Z2920 57),(R Z3964 u15 15)⟩,⟨(R u85 Z1107 85),(R Z2139 u44 44),(R (R Z3235 u31 31) u64 64),Z4083⟩⟩,⟨⟨Z180,(R u32 Z1504 32),Z2413,Z3651⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u115 Z1810 115),Z2776,Z3861⟩,⟨Z934,(R u37 Z1972 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3991⟩,⟨(R u85 Z1170 85),(R Z2191 u44 44),Z3331,(R Z4105 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4132 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R u124 Z2261 124),Z3496⟩,⟨Z392,Z1659,Z2488,Z3708⟩,⟨Z722,(R Z1865 u116 116),(R Z2856 u127 127),(R Z3901 u8 8)⟩,⟨Z1023,Z2046,(R u57 Z3117 57),Z4017⟩⟩,⟨⟨⟨Z87,(R Z4160 u127 127),Z87,Z87⟩,Z1328,Z2346,Z3563⟩,⟨(R u65 Z449 65),Z1732,(R u115 Z2636 115),Z3763⟩,⟨Z776,(R u101 Z1896 101),Z2900,(R Z3950 u14 14)⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3198,Z4040⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1475 85),Z2373,Z3614⟩,⟨Z503,Z1763,(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨Z906,(R u101 Z1938 101),(R u57 Z2924 57),(R Z3971 u15 15)⟩,⟨(R u85 Z1112 85),Z2148,Z3304,Z4087⟩⟩,⟨⟨(R Z191 u76 76),(R Z1525 u14 14),Z2426,Z3656⟩,⟨Z648,Z1819,Z2793,Z3874⟩,⟨(R u27 Z953 27),(R u101 Z1986 101),(R u57 Z2954 57),Z3995⟩,⟨Z1189,(R (R Z2195 u11 11) u44 44),Z3339,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4137 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1280 121),Z2276,Z3508⟩,⟨Z402,(R u37 (R u1 Z1678 1) 37),Z2557,Z3715⟩,⟨Z763,(R Z1870 u116 116),Z2865,(R Z3908 u8 8)⟩,⟨(R Z1038 u116 116),Z2050,(R u121 Z3150 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4167 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1339 u122 122),Z2358,Z3569⟩,⟨(R u12 Z462 12),Z1750,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R Z2908 u116 116),(R Z3955 u14 14)⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),(R Z3205 u122 122),Z4045⟩⟩,⟨⟨(R u12 Z156 12),(R u85 Z1484 85),Z2380,Z3618⟩,⟨Z551,(R Z1788 u51 51),Z2753,Z3831⟩,⟨Z923,Z1957,(R u57 Z2928 57),(R Z3977 u15 15)⟩,⟨(R u21 Z1142 21),Z2158,Z3318,Z4095⟩⟩,⟨⟨Z284,Z1543,Z2466,Z3663⟩,⟨(R Z670 u69 69),Z1828,Z2802,Z3878⟩,⟨(R u115 Z972 115),(R u101 Z1997 101),(R u57 (R u27 Z3012 27) 57),(R Z3999 u48 48)⟩,⟨(R u32 Z1200 32),Z2211,Z3417,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1221,(R Z2222 u123 123),Z3436⟩,⟨Z331,(R Z1548 u96 96),Z2475,Z3674⟩,⟨Z715,(R Z1843 u44 44),Z2815,Z3883⟩,⟨(R Z1010 u28 28),Z2017,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1311 u28 28),(R u101 Z2310 101),Z3515⟩,⟨(R Z429 u11 11),Z1712,Z2567,Z3722⟩,⟨Z769,(R u37 Z1882 37),(R Z2881 u64 64),(R (R Z3917 u8 8) u127 127)⟩,⟨(R u21 Z1050 21),Z2056,(R Z3180 u64 64),Z4030⟩⟩,⟨⟨(R u65 Z126 65),(R (R u27 (R Z1365 u11 11) 27) u28 28),Z2366,Z3577⟩,⟨(R u12 Z475 12),Z1755,Z2663,Z3795⟩,⟨Z883,Z1931,(R u57 Z2917 57),(R Z3961 u15 15)⟩,⟨(R u85 Z1104 85),Z2117,(R Z3232 u64 64),Z4080⟩⟩,⟨⟨Z174,Z1496,(R (R Z2406 u15 15) u48 48),Z3639⟩,⟨(R (R Z563 u76 76) u91 91),Z1800,Z2768,Z3840⟩,⟨Z930,(R u37 Z1969 37),(R u121 Z2942 121),Z3983⟩,⟨(R u85 Z1166 85),(R Z2169 u122 122),Z3325,(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,(R u124 Z2255 124),Z3446⟩,⟨Z336,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2485 u80 80),Z3692⟩,⟨(R Z719 u80 80),Z1853,(R u115 Z2839 115),(R (R Z3897 u8 8) u15 15)⟩,⟨(R Z1015 u28 28),Z2043,(R u57 Z3106 57),Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4155,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1317,Z2325,Z3522⟩,⟨(R u65 Z441 65),Z1727,(R (R Z2591 u116 116) u122 122),Z3752⟩,⟨(R Z773 u80 80),(R u101 Z1891 101),Z2893,(R Z3944 u14 14)⟩,⟨(R u85 Z1064 85),Z2064,Z3186,Z4037⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2370,Z3596⟩,⟨Z492,Z1760,(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨Z901,(R u101 Z1935 101),(R u57 Z2921 57),(R Z3967 u15 15)⟩,⟨(R u85 Z1108 85),(R Z2140 u44 44),(R (R Z3236 u31 31) u64 64),Z4084⟩⟩,⟨⟨Z183,(R u32 Z1511 32),Z2415,Z3652⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u115 Z1811 115),Z2790,Z3866⟩,⟨Z936,(R u37 Z1974 37),(R u57 Z2951 57),Z3992⟩,⟨(R u85 Z1171 85),(R (R Z2192 u11 11) u44 44),Z3333,Z4106⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4133 u48 48),Z35,Z35⟩,(R u57 (R u27 Z1251 27) 57),(R u124 Z2263 124),Z3500⟩,⟨Z395,(R u37 (R u1 Z1666 1) 37),(R Z2511 u51 51),Z3710⟩,⟨(R Z723 u80 80),(R Z1867 u116 116),Z2859,(R Z3904 u8 8)⟩,⟨Z1026,Z2047,(R u57 Z3118 57),Z4020⟩⟩,⟨⟨⟨Z88,(R Z4161 u127 127),Z88,Z88⟩,(R Z1336 u122 122),(R (R Z2353 u14 14) u48 48),Z3564⟩,⟨(R u65 Z450 65),Z1734,(R u115 Z2639 115),Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2905,(R Z3951 u14 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3199,(R Z4041 u48 48)⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1478 85),Z2374,Z3615⟩,⟨Z504,Z1765,(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨Z908,(R u101 Z1939 101),(R u57 Z2925 57),(R (R Z3972 u15 15) u48 48)⟩,⟨Z1129,Z2150,(R u124 Z3307 124),Z4088⟩⟩,⟨⟨(R Z192 u76 76),Z1532,(R Z2429 u127 127),Z3658⟩,⟨Z650,Z1821,Z2794,Z3875⟩,⟨(R Z959 u51 51),(R u101 Z1987 101),(R u57 Z2955 57),Z3996⟩,⟨(R u32 Z1191 32),(R Z2196 u11 11),Z3341,(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4139 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3509⟩,⟨(R Z403 u80 80),(R u101 (R u65 Z1692 65) 101),Z2562,Z3716⟩,⟨Z764,(R u37 Z1874 37),Z2866,(R (R Z3909 u8 8) u48 48)⟩,⟨(R Z1039 u116 116),Z2051,(R Z3155 u127 127),Z4024⟩⟩,⟨⟨(R u65 Z115 65),(R Z1340 u122 122),Z2359,Z3570⟩,⟨(R u12 Z463 12),Z1751,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R Z2910 u116 116),(R Z3956 u14 14)⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),(R Z3206 u122 122),Z4046⟩⟩,⟨⟨Z157,(R u85 Z1487 85),Z2382,Z3619⟩,⟨Z556,(R Z1791 u51 51),Z2764,Z3832⟩,⟨Z924,Z1958,(R u57 Z2929 57),(R Z3979 u15 15)⟩,⟨(R u85 Z1156 85),(R Z2164 u122 122),Z3319,Z4096⟩⟩,⟨⟨Z287,Z1544,Z2467,Z3665⟩,⟨Z702,Z1831,Z2803,Z3879⟩,⟨(R u115 Z981 115),(R u101 Z1998 101),(R u57 (R u27 Z3015 27) 57),(R Z4000 u48 48)⟩,⟨Z1214,(R Z2217 u123 123),Z3418,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
