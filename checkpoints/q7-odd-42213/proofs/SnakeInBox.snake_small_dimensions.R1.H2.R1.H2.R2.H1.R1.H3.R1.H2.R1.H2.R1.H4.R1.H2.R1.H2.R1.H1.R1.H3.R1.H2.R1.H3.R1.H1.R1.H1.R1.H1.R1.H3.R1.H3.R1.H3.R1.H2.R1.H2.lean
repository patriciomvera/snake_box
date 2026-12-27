import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s1561419 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 14698602707) (lf 3416479)) (node (lf 1220629) (lf 35738222026805) (lf 15101305045) (lf 3473729)) (node (lf 105014166282391) (lf 1441187619047702576) (lf 1603345246266867748) (lf 3539315)) (node (lf 162730942447652) (lf 1925339) (lf 2056419) (lf 1335403))) (node (node (lf 11074084997) (lf 11363716796102272647188) (lf 990909030104334484) (lf 3277079)) (node (lf 954862087049461892) (lf 12953559221) (lf 69825498701855) (lf 3260747)) (node (lf 53330676293663) (lf 869298094524989600) (lf 1925347) (lf 3473791)) (node (lf 1417261) (lf 15906611405) (lf 1777849) (lf 139650057355316))) (node (node (lf 11208417415) (lf 65424633159703) (lf 999917328870719638) (lf 3457321)) (node (lf 100615985488007) (lf 35738356146207) (lf 140202699612375) (lf 3178845)) (node (lf 303139) (lf 5704884293) (lf 8523735087) (lf 138548129792016)) (node (lf 15906218125) (lf 16040730831) (lf 68727731888189) (lf 12885778496))) (node (node (lf 113811198828687) (lf 106115288719541) (lf 68725718605909) (lf 3359031)) (node (lf 981886983952621714) (lf 140200686117039) (lf 1585320401457348640) (lf 3506533)) (node (lf 98967590576290) (lf 180325276237892) (lf 202317387923504) (lf 12080021539)) (node (lf 4362477615) (lf 6510223377) (lf 14093884496544902398014) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 92484965266054652776169490) (lf 51132995510293) (lf 3547567)) (node (lf 3556941829) (lf 68723839311925) (lf 139103053717709) (lf 3211591)) (node (lf 122606218076311) (lf 1441187618913386528) (lf 1859783) (lf 3219847)) (node (lf 385069) (lf 6241787981) (lf 1859763) (lf 17046683683))) (node (node (lf 11074183301) (lf 103916265447573) (lf 52232641372183) (lf 3473689)) (node (lf 3691241495) (lf 16980123837) (lf 52232641437727) (lf 3375445)) (node (lf 10625756967207516225552) (lf 680003) (lf 893005) (lf 9663963152)) (node (lf 4094009381) (lf 5436465223) (lf 8389615707) (lf 116560447045686))) (node (node (lf 1207006482650996740) (lf 11437512780695877238806) (lf 15101272277) (lf 3244331)) (node (lf 819742003734659206) (lf 69823216705591) (lf 122609976598687) (lf 3318163)) (node (lf 1351843) (lf 116561454579844) (lf 17114718383) (lf 98966650126366)) (node (lf 4228259887) (lf 13893165199) (lf 14020088513050675216444) (lf 14227767363))) (node (node (lf 6493974569610265067656) (lf 105565532897460) (lf 68725718556749) (lf 3506487)) (node (lf 14832378005) (lf 140200551866527) (lf 123709890961569) (lf 3285391)) (node (lf 3691372583) (lf 647245) (lf 958515) (lf 12885426211)) (node (lf 401453) (lf 123709085556881) (lf 140204511707358) (lf 15772319828)))) (node (node (node (lf 1335443) (lf 12550856883) (lf 12544308434414017740820) (lf 3293453)) (node (lf 10182981059645083369476) (lf 11658900736126696767532) (lf 9298167940976811344076) (lf 3408201)) (node (lf 8191210140627843104910) (lf 106115691389089) (lf 130857051930790) (lf 3441021)) (node (lf 1532077) (lf 7315628109) (lf 8389566549) (lf 12080144436))) (node (node (lf 2617434119) (lf 846777897163571348) (lf 12618104419007622332438) (lf 3293473)) (node (lf 5838921751) (lf 16980091053) (lf 140202833862875) (lf 3490133)) (node (lf 106113677910161) (lf 1728707) (lf 7315497005) (lf 105562780467216)) (node (lf 11879686309) (lf 7449731143) (lf 17114833147) (lf 15772074038))) (node (node (lf 13758505101) (lf 105015777091735) (lf 14967087323) (lf 3522861)) (node (lf 153933775552532) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 3473761)) (node (lf 1351717) (lf 12027664488512300269574) (lf 7449976913) (lf 13087522846)) (node (lf 11879702695) (lf 6510223439) (lf 139105000063164) (lf 15033172035))) (node (node (lf 7674638256168252850312) (lf 12819341499) (lf 123709890978005) (lf 3309885)) (node (lf 990895282853200020) (lf 140200551768223) (lf 1013431976714698912) (lf 3441009)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 974899) (lf 1597603)) (node (lf 401425) (lf 5839167571) (lf 1148555359906676926) (lf 14362173526)))) (node (node (node (lf 1409392645) (lf 33538661720085) (lf 119311307415701) (lf 3490065)) (node (lf 12147925125) (lf 12685107381) (lf 53332690001999) (lf 3539273)) (node (lf 4362346527) (lf 869299194305118384) (lf 876643) (lf 3359103)) (node (lf 1925295) (lf 15906513101) (lf 7852433461) (lf 123157382692916))) (node (node (lf 11208302727) (lf 1499191) (lf 999917878962176198) (lf 3326247)) (node (lf 84023517546408279781031942) (lf 69823350956091) (lf 123710025162911) (lf 3424599)) (node (lf 15100813457) (lf 630853) (lf 138554371817644) (lf 117657408552976)) (node (lf 12684992677) (lf 7449731087) (lf 17114816699) (lf 13087801408))) (node (node (lf 9961593105864873598982) (lf 855785096552530070) (lf 9224371956933029675162) (lf 3424565)) (node (lf 10671579283) (lf 106115691372719) (lf 53332689952801) (lf 3375461)) (node (lf 303109) (lf 963883583311200390) (lf 202317522370640) (lf 10604077086)) (node (lf 16040452263) (lf 663629) (lf 2089087) (lf 1925315))) (node (node (lf 10134659219) (lf 16845889723) (lf 14832853205) (lf 3350935)) (node (lf 1302559) (lf 9371806279240076607646) (lf 6644342821) (lf 3539313)) (node (lf 819750800901554310) (lf 1925325) (lf 811091) (lf 14362632278)) (node (lf 105564995961004) (lf 5839151123) (lf 3260675) (lf 15033262176))))) (node (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 3557187603) (lf 14430134419) (lf 3449251)) (node (lf 3556941843) (lf 68723839311931) (lf 139103322218701) (lf 3506497)) (node (lf 122606352326807) (lf 1441187619047702560) (lf 1603345245595533348) (lf 3252619)) (node (lf 19864535076) (lf 1053962173398220994) (lf 2056403) (lf 1925283))) (node (node (lf 13221568645) (lf 11363716799950764670996) (lf 990910679573102740) (lf 3375385)) (node (lf 1237015) (lf 139101174472885) (lf 69825364451415) (lf 3293515)) (node (lf 4362346513) (lf 1597507) (lf 2056427) (lf 3506559)) (node (lf 3288703013) (lf 15906480269) (lf 1769656) (lf 105565330604086))) (node (node (lf 13355901063) (lf 11437260579116744491030) (lf 123709622509781) (lf 3506473)) (node (lf 118208171532423) (lf 69823350956079) (lf 122610245099679) (lf 3244381)) (node (lf 319523) (lf 5704818693) (lf 69826438094895) (lf 139647641436176)) (node (lf 8707709976289488437388) (lf 14027448463) (lf 68726792364093) (lf 15772155968))) (node (node (lf 927837191354310790) (lf 12416639157) (lf 53332555767885) (lf 3408183)) (node (lf 14832607387) (lf 140200686117023) (lf 1585320401457250336) (lf 3539301)) (node (lf 94569074278532) (lf 22012280900) (lf 974965) (lf 12080930868)) (node (lf 401455) (lf 663569) (lf 14093884496544365527102) (lf 117661971955796)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 12544308438262509879364) (lf 3383707)) (node (lf 5704425477) (lf 68723839311917) (lf 14832804045) (lf 3293511)) (node (lf 122606218076303) (lf 106115691421881) (lf 1958087) (lf 3375485)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 1728691) (lf 17046986878))) (node (node (lf 13221666949) (lf 101716973625493) (lf 12618104422856248672326) (lf 3490073)) (node (lf 5838725143) (lf 12685058221) (lf 69825364418591) (lf 3391829)) (node (lf 10805829777) (lf 811075) (lf 892973) (lf 10939924496)) (node (lf 7315234853) (lf 6376005711) (lf 8389615675) (lf 117659958689846))) (node (node (lf 1207006484530044932) (lf 11437512784544503480342) (lf 123159866687700) (lf 3260715)) (node (lf 963857191810515078) (lf 69823216672815) (lf 140202699579551) (lf 3375457)) (node (lf 1368227) (lf 1630279) (lf 16040714415) (lf 100066161770526)) (node (lf 7449485359) (lf 16040845519) (lf 14020088513050138345532) (lf 14228676692))) (node (node (lf 7674566190327676371080) (lf 1531963) (lf 12839366271999406669900) (lf 3522871)) (node (lf 14832607393) (lf 105015642808479) (lf 1013431976714764496) (lf 3342703)) (node (lf 3154436103) (lf 876621) (lf 1007735) (lf 12886237248)) (node (lf 4362477613) (lf 123159329751244) (lf 140204511707326) (lf 138552693194836)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 12544308438262509764628) (lf 3211535)) (node (lf 12147925139) (lf 106115557187765) (lf 1826911) (lf 3424585)) (node (lf 8191210140627843072142) (lf 106115557171377) (lf 1925227) (lf 3473789)) (node (lf 1925293) (lf 7315496973) (lf 8389566517) (lf 13087703092))) (node (node (lf 4764917767) (lf 828761849185206420) (lf 12618104422856248573974) (lf 3211559)) (node (lf 47832446984211) (lf 1564735) (lf 123710025195679) (lf 3539285)) (node (lf 123705863954577) (lf 1859779) (lf 8389501005) (lf 9664225296)) (node (lf 12685025453) (lf 5302181903) (lf 16980599003) (lf 138550679928886))) (node (node (lf 13758734477) (lf 105015642841255) (lf 16846135515) (lf 3309875)) (node (lf 18790662164) (lf 106115691405495) (lf 9371950412022486253726) (lf 3490145)) (node (lf 3557138469) (lf 14430101703) (lf 7449976881) (lf 116558836432926)) (node (lf 12819243183) (lf 663631) (lf 139104999932092) (lf 15033983072))) (node (node (lf 7674638256168252833928) (lf 12685107379) (lf 139103322218715) (lf 3211583)) (node (lf 990895282853200012) (lf 7084410014100092207262) (lf 1013431976446263456) (lf 3457393)) (node (lf 12282355879) (lf 1695949) (lf 1007715) (lf 14227767331)) (node (lf 4362477585) (lf 6107603027) (lf 3195139) (lf 15772336214)))) (node (node (node (lf 2483200005) (lf 11363464594523139899412) (lf 990910679573217476) (lf 3522833)) (node (lf 14295408773) (lf 139100906021045) (lf 69825498701911) (lf 3162443)) (node (lf 6509830175) (lf 869299194305118368) (lf 1007723) (lf 3383707)) (node (lf 1532067) (lf 14832738501) (lf 8523800663) (lf 12080472116))) (node (node (lf 13355786375) (lf 34638307680295) (lf 999917878962176150) (lf 3375401)) (node (lf 100615985488019) (lf 35738356211759) (lf 140202833862863) (lf 3473751)) (node (lf 15101075617) (lf 696389) (lf 130307833036972) (lf 123154966773776)) (node (lf 11611185293) (lf 100949364644900102929432590) (lf 9372081034554964132026) (lf 116561118134336))) (node (node (lf 87420906365063) (lf 828762948696850582) (lf 1810525) (lf 3473717)) (node (lf 12550660251) (lf 106115691372703) (lf 53332555735073) (lf 3391845)) (node (lf 3557138469) (lf 5436399685) (lf 202317522370608) (lf 15771877406)) (node (lf 16040583343) (lf 5436448785) (lf 69826438225983) (lf 16912449603))) (node (node (lf 12013707411) (lf 12550824091) (lf 16980353243) (lf 3375425)) (node (lf 52231030431767) (lf 1581121) (lf 7315431461) (lf 3359091)) (node (lf 3288653861) (lf 1695939) (lf 811059) (lf 15033172003)) (node (lf 97318457409680) (lf 14430150867) (lf 3293443) (lf 15772418144))))) (node (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 3959873587) (lf 1744981) (lf 3482023)) (node (lf 5704425491) (lf 68723570860085) (lf 15101305037) (lf 3522881)) (node (lf 122608365609119) (lf 11806208975238779502624) (lf 13134604257418180853796) (lf 3449251)) (node (lf 19864616998) (lf 1679437) (lf 2056371) (lf 16912449571))) (node (node (lf 11074117765) (lf 101716973740181) (lf 1761367) (lf 3408153)) (node (lf 3691175955) (lf 12953559213) (lf 52232909938719) (lf 3342667)) (node (lf 6509830161) (lf 565315) (lf 1941613) (lf 3539327)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 2056315) (lf 12214362166))) (node (node (lf 13356032135) (lf 11437512784544503578662) (lf 14564384981) (lf 3522857)) (node (lf 118209782210711) (lf 69823350956063) (lf 140202699612319) (lf 3277149)) (node (lf 417827) (lf 117111747289221) (lf 13503584176538449985582) (lf 10603487262)) (node (lf 1433647) (lf 14966972615) (lf 14020088513050675347548) (lf 138551351017536))) (node (node (lf 10035389090458612408334) (lf 12953526455) (lf 68725987057749) (lf 3424567)) (node (lf 10805747853) (lf 105015911309471) (lf 1585320401323032608) (lf 3211631)) (node (lf 98967120789636) (lf 22012362822) (lf 1007733) (lf 12214255651)) (node (lf 4362477615) (lf 6510223377) (lf 14093884494345342271550) (lf 123159530176596)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 12544200348022960848916) (lf 3178765)) (node (lf 5704687637) (lf 68723570810925) (lf 16980353237) (lf 3342663)) (node (lf 122608365592731) (lf 106115691421873) (lf 1958055) (lf 3391869)) (node (lf 1433773) (lf 6241755205) (lf 137454121795762) (lf 100067638165556))) (node (node (lf 13221798021) (lf 103915996881045) (lf 12617996332616565440534) (lf 3522841)) (node (lf 3691175943) (lf 139100905971885) (lf 105785658228184424664121374) (lf 3424597)) (node (lf 12953329823) (lf 1614019) (lf 8389501005) (lf 98965710602256)) (node (lf 7315365933) (lf 7449747535) (lf 8523833435) (lf 123157516910646))) (node (node (lf 9731940485) (lf 105015777091763) (lf 6376104027) (lf 3309867)) (node (lf 963870385950048390) (lf 69823216672799) (lf 140202699514015) (lf 3408225)) (node (lf 1466531) (lf 5839118407) (lf 140203773255855) (lf 105563719991326)) (node (lf 7449468967) (lf 16040714383) (lf 14020088509751603462204) (lf 14362001475))) (node (node (lf 7674638247921714299016) (lf 4228358203) (lf 12839492374438441861196) (lf 3178813)) (node (lf 846764701211852940) (lf 140200551833775) (lf 8302034753247350751392) (lf 3375473)) (node (lf 3691307015) (lf 745551) (lf 974947) (lf 1597475)) (node (lf 4362477585) (lf 114912791199888) (lf 140204511576254) (lf 139652204838996)))) (node (node (node (lf 873787397950718084) (lf 6863008549520194945170) (lf 117112149942421) (lf 3244303)) (node (lf 14295408787) (lf 12953559227) (lf 53332690034775) (lf 3457353)) (node (lf 1318945) (lf 106115557171361) (lf 893035) (lf 3506557)) (node (lf 1433763) (lf 14027432133) (lf 958549) (lf 116560312827956))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 103367511432038389123694614) (lf 3227943)) (node (lf 47832447049751) (lf 35738356244535) (lf 123710025162959) (lf 3359063)) (node (lf 123708011454623) (lf 1613893) (lf 8389500973) (lf 13087408144)) (node (lf 11879686285) (lf 7449862223) (lf 16980598971) (lf 139650191573046))) (node (node (lf 918828891648401540) (lf 100617327796375) (lf 14698569883) (lf 3375413)) (node (lf 18790744086) (lf 106115691405471) (lf 1843297) (lf 3514795)) (node (lf 368677) (lf 13893165191) (lf 7449747505) (lf 117658348077086)) (node (lf 16040468655) (lf 6510223439) (lf 1139548160517701820) (lf 1925187))) (node (node (lf 1204243) (lf 16845873339) (lf 15101305051) (lf 3277119)) (node (lf 990895282450497676) (lf 9371810785588751548590) (lf 1013430876934635680) (lf 3482023)) (node (lf 11745419399) (lf 1679555) (lf 1007699) (lf 14228414548)) (node (lf 106114751783057) (lf 5704933395) (lf 3227907) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 11363716799950764785700) (lf 990910679573217428) (lf 3277077)) (node (lf 14295670933) (lf 16980091067) (lf 53332690001951) (lf 3195211)) (node (lf 35736342749201) (lf 869299194305052832) (lf 1941739) (lf 3408255)) (node (lf 1925307) (lf 15906480325) (lf 8523800631) (lf 15772057652))) (node (node (lf 10134610055) (lf 30239992635415) (lf 972895731106496662) (lf 3408169)) (node (lf 118208171532435) (lf 35738356211743) (lf 123710025097375) (lf 3490135)) (node (lf 123708011454609) (lf 5704818693) (lf 1957999) (lf 9664552976)) (node (lf 15906218149) (lf 14027448519) (lf 2072701) (lf 117660629778496))) (node (node (lf 96217938927759) (lf 855785096552431766) (lf 53332555817045) (lf 3506485)) (node (lf 14698143899) (lf 140200686117047) (lf 1585320401457348688) (lf 3424613)) (node (lf 3557072901) (lf 180325276237892) (lf 1657385143260282928) (lf 138549069316126)) (node (lf 8781505959783715618958) (lf 6510223437) (lf 14093884496544902529118) (lf 16913031292))) (node (node (lf 10403111059) (lf 16845856923) (lf 123709890928845) (lf 3408193)) (node (lf 105014166282395) (lf 35738356260897) (lf 7852302373) (lf 3391859)) (node (lf 162730942447652) (lf 1925327) (lf 679987) (lf 15033720928)) (node (lf 1466419) (lf 14698586323) (lf 3326211) (lf 138553498501216))))) (node (node (node (node (node (lf 1335429) (lf 17047576702) (lf 1335429) (lf 1335429)) (lf 3691405331) (lf 51132995624981) (lf 3514795)) (node (lf 46732801122323) (lf 35738221977645) (lf 16980386013) (lf 3547567)) (node (lf 105014032031895) (lf 1441187619047604256) (lf 1603345246266621988) (lf 3187075)) (node (lf 19864616996) (lf 5436448837) (lf 1859795) (lf 16912769148))) (node (node (lf 13221601413) (lf 103916265447589) (lf 52232641470535) (lf 3424537)) (node (lf 5838659603) (lf 139101174472877) (lf 69825364418639) (lf 3359055)) (node (lf 6510092321) (lf 581699) (lf 1024109) (lf 86871082516496)) (node (lf 7315267629) (lf 1695823) (lf 8523849851) (lf 13087719478))) (node (node (lf 9195012228) (lf 11437512784544503578646) (lf 15101272279) (lf 3162411)) (node (lf 118209782145159) (lf 34638576148511) (lf 140202699579599) (lf 3211615)) (node (lf 811043) (lf 112163408068740) (lf 17114718415) (lf 10940039198)) (node (lf 3288719399) (lf 16040714439) (lf 14020088513050675347516) (lf 139650862661696))) (node (node (lf 10035389090458612408332) (lf 12953526453) (lf 68725987057741) (lf 3473719)) (node (lf 12684894357) (lf 140200551866551) (lf 123710025179297) (lf 3244399)) (node (lf 1368103) (lf 22012362820) (lf 958547) (lf 12215148598)) (node (lf 4362477613) (lf 123709085573265) (lf 140203773386943) (lf 14227955796)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 12544308438262509879316) (lf 3244301)) (node (lf 46732801122309) (lf 11658630518499585720364) (lf 16980353229) (lf 3375433)) (node (lf 8191075032088930599054) (lf 106115691389105) (lf 1630375) (lf 3416479)) (node (lf 1417379) (lf 7315497029) (lf 1024117) (lf 105565196386356))) (node (node (lf 1105927) (lf 846777897163571364) (lf 12618104422856248672278) (lf 3211553)) (node (lf 5838659591) (lf 16980091061) (lf 123710025195735) (lf 3473749)) (node (lf 15100813471) (lf 1630403) (lf 8389500973) (lf 100065222246416)) (node (lf 90673421238059478307602444) (lf 6375989319) (lf 8523833403) (lf 12214689846))) (node (node (lf 11611021453) (lf 101717107957911) (lf 6241869907) (lf 3326251)) (node (lf 2214780949) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3440993)) (node (lf 1859747) (lf 5839052807) (lf 1144045712696787118) (lf 10603749406)) (node (lf 7449600047) (lf 1712209) (lf 139105000063196) (lf 14362894422))) (node (node (lf 7674638256168252850316) (lf 4094124083) (lf 12839492372788973043788) (lf 3277117)) (node (lf 990879889287708812) (lf 140200551833759) (lf 1013431976714764448) (lf 3408241)) (node (lf 10846928735012479320070) (lf 876635) (lf 974931) (lf 1335363)) (node (lf 532529) (lf 1728595) (lf 140203706269886) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 1482805) (lf 121510599237781) (lf 3457297)) (node (lf 117110136283283) (lf 139101174472891) (lf 69825498701915) (lf 3490121)) (node (lf 2214846481) (lf 7121298999747529801888) (lf 909419) (lf 3539325)) (node (lf 1532079) (lf 14832771277) (lf 958517) (lf 117659824472116))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 122610110881943) (lf 3309863)) (node (lf 47832446984199) (lf 35738356244511) (lf 140202833862871) (lf 3408215)) (node (lf 12953329809) (lf 5704884293) (lf 138554371817676) (lf 116557896908816)) (node (lf 15906250925) (lf 6375989263) (lf 17114816731) (lf 12885450816))) (node (node (lf 17043571204103) (lf 855785096552530086) (lf 16846119067) (lf 3391797)) (node (lf 18790744084) (lf 140200686117051) (lf 53332690051105) (lf 3539297)) (node (lf 434213) (lf 14430036103) (lf 7315529777) (lf 123155906297886)) (node (lf 12819226791) (lf 6510223437) (lf 139104060407996) (lf 1597547))) (node (node (lf 1543675923) (lf 12819325083) (lf 139103053766869) (lf 3309887)) (node (lf 990895282853150860) (lf 9371810785588751483038) (lf 1859683) (lf 3506545)) (node (lf 12282290311) (lf 1794253) (lf 1007667) (lf 14362001443)) (node (lf 106114751766673) (lf 6107619411) (lf 3252619) (lf 139652339056726)))) (node (node (node (lf 9463472261) (lf 11363716799950764785684) (lf 972894631594852500) (lf 3293461)) (node (lf 117110136283269) (lf 106115557138605) (lf 69825498701903) (lf 3244363)) (node (lf 53328528793617) (lf 869299194036617376) (lf 1958123) (lf 3441023)) (node (lf 1053944579064430754) (lf 13758931085) (lf 7986667575) (lf 138550545711156))) (node (node (lf 11208351879) (lf 34638307581975) (lf 999917878962077846) (lf 3424553)) (node (lf 118209782145171) (lf 69823350956087) (lf 140202833862815) (lf 3539287)) (node (lf 1335331) (lf 565253) (lf 8523735119) (lf 15771762704)) (node (lf 15906349229) (lf 14966989007) (lf 68727732019261) (lf 123158187999296))) (node (node (lf 113810124972175) (lf 855784546461073558) (lf 68725987057755) (lf 3522869)) (node (lf 12550627475) (lf 106115691307167) (lf 12986944728738600452128) (lf 3457381)) (node (lf 99517413499013) (lf 180325276237892) (lf 202317522141232) (lf 139648580960286)) (node (lf 1450033) (lf 794705) (lf 14093884496544902529086) (lf 17046683715))) (node (node (lf 12013756563) (lf 1548349) (lf 139103322218709) (lf 3440961)) (node (lf 122606352326811) (lf 35738356162593) (lf 1603345246266867780) (lf 3506547)) (node (lf 162730942447652) (lf 1794243) (lf 111830139851395718072385586) (lf 1925155)) (node (lf 3691421747) (lf 14295916691) (lf 3350935) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x189c405c7050d9d 0x119406884e1101b 0xaac11b480f811a 0x9620afc09902be) (w 0x169c2f048118416 0x20562ce82cd1027 0x102a40bc3f1085d 0x1abc40cc5c50aea)) (q (w 0x1b7c30186050e22 0x149c19d85070dba 0xb5c170819e8c0b 0x15bc2ba85e09037) (w 0x207e38786da903b 0x15bc21648218dde 0x182c35a842d8866 0x152219c0d50c46))) (q (q (w 0x23410f4823873e 0x10e2412c1ff0b32 0x1c6c35a4827898e 0x10b4415c68f1053) (w 0x20be38d8660905b 0x34412388318c46 0x2052419c08d03fe 0x1c3c38648358942)) (q (w 0x20e62e286cd106f 0x2c4068483b89c2 0x20fe2c185e8907b 0x10bc420c8290c45) (w 0x15dc123484381aa 0x181c38f86690bc2 0x211635c86bd0c06 0x211e2b8857d085d)))) (q (q (q (w 0x21262e785830839 0x2d4425c1ff048d 0x213e2d885ce909b 0x1c62428c3f1081d) (w 0x215638588538e36 0x2d42558845085d 0x1bba42bc59d07e2 0x15642e28859906e)) (q (w 0x1e7c42787a090b7 0xb5416f819e90bb 0x217e2d885d285ab 0x218635a871b0d51) (w 0x1a72431c70f0cf9 0xa8c42f48658e12 0x21a638d86ca90cf 0x21b6271886b8e32))) (q (q (w 0x1bee30586fb0afd 0x962437c5790a05 0x1c3c355487185de 0x1ad243ac6cd10e7) (w 0x1b54369486990d2 0x138c43bc6830da7 0x21ee431865690f3 0x21c63e388710f45)) (q (w 0x10ea43ec7050d59 0x15d42ee487f8972 0x1742441c42b1103 0xafc2f048858b62) (w 0x222638d867a910f 0x1752445c82f0cf5 0x86a446c45b0a4a 0x1bb210dc2230ad2))))) (q (q (q (q (w 0x1b2435142238e36 0x223e0c583710c9a 0x25c448c20f0461 0xecc1dc88829127) (w 0xee615185d28767 0x103620685670825 0x104e0c585ff0c9d 0x140a327c3fb0839)) (q (w 0xabc2e948838af6 0x225e2da819e912b 0x107244cc2b3060d 0x21dc183489b891a) (w 0x6c40cf489d89c6 0x22863878656913f 0x228e35886d50cb9 0x1aba452c4110442))) (q (q (w 0x1044453c6df0dea 0x16c444a48a98a06 0x22b615782309157 0x1c62173c2e7033d) (w 0x22c618388af9112 0x2292459c6d50d61 0x14942eb48b58b32 0x22e62d685e0916f)) (q (w 0x62a45dc58b04b5 0x88c38c464d8c9a 0x225238cc5df0447 0x207421748bd890e) (w 0x1d1c3a88014917f 0x22b610588ac8ea3 0x99c0bc81970429 0x222c18148c18296)))) (q (q (q (w 0x230e38287109117 0x171a462c2bf0489 0x218c38648c78a4e 0x218e387863c8e1b) (w 0x8740bf88c98cae 0x19fa465c15703de 0x1afa466c63f0e0a 0x233e33584350c12)) (q (w 0x21961b888650dc9 0x1ae2468c45b0835 0x234e38f86b98e0a 0x1a4a46ac2c5060d) (w 0x236636788d78e0a 0x237627188db86ca 0x199246fc5b10bd1 0x914332c71f0e0a))) (q (q (w 0x1a4c1b248e18bc2 0x1c0c2fa48e38c06 0x239e156819e91cb 0x1bc4474c7050c7d) (w 0x23b62b0817f11d7 0x239a477c45b0841 0x239e118829b8536 0xdc400088e50d3d)) (q (w 0x23c636984e291cb 0x119c41cc83909b9 0x182c330824891e7 0x23d60ff821c8c17) (w 0x8ca47bc5730a01 0x126c21548f98416 0x1c3c34848fb8b36 0x167446248fd8d56)))))) (q (q (q (q (q (w 0x240615f830691ff 0x67a481c1ff0489 0x140a482c29d0562 0x21ac2f0490782ae) (w 0x43c13b82f490d7 0x17fc2fe41138226 0xbd62bc84fe84ef 0x180435586db0816)) (q (w 0xb940dc819e8bfb 0x82c40882330462 0x1af636a86bc8bff 0x24c44846db8cd2) (w 0x24260ab817e9123 0x22b2485c211033d 0x16cc2c6490d8132 0x128416688e0921f))) (q (q (w 0xc0a488c5a70b3a 0x171243bc4e110ee 0x103c35686030e22 0xfc42cf842a9227) (w 0x245e43d8302922b 0xf7c2724919843e 0x21362cf884c9237 0x67a48ec1ef060d)) (q (w 0x1c342e3491f8b72 0xa242c983091243 0x1b6e36d82489247 0x1a5a492c52f0b8d) (w 0x249e32186978daa 0x35c316c6090c59 0x7bc29389229253 0xc7c15282d49247)))) (q (q (q (w 0x352495c12d0642 0xf94271492d8146 0x24c619d840a925f 0x103a499c87d0e21) (w 0x1c4435885c90aea 0x196432e86030c0e 0x17dc2fa80008c0f 0x17de13f88248beb)) (q (w 0x103a303c5910c0d 0x1c442be86030d5a 0x164430385c9043e 0x196631280d68c07) (w 0x60c356c8630d55 0x218e19d840d0d63 0x24d60eb81d10631 0x24de0eb81d10639))) (q (q (w 0x180e04682890c05 0x96249cc38f0b89 0x242e0a581731216 0x18fa49dc20b045d) (w 0x82c3ce463f9016 0x191630486449017 0xd92335c6090cd5 0x7fc110493d87be)) (q (w 0x182432f493f811a 0x23e613188f88cbf 0x87a4a0c8d909c9 0x180c14485770c0e) (w 0xd72301c08d0b22 0x19240c5494387be 0x15ac2b789128c93 0x15d42e249458b22))))) (q (q (q (q (w 0x1644354870b081e 0x25262b984fe928f 0x67a34fc69f06e1 0xa640cf494b8526) (w 0x253e3e1894d8556 0x1bca4a8c70d0b99 0x254e36886f38dea 0xd724aac4e50ac2)) (q (w 0x161411a49578676 0xabc4adc89512b3 0x131406e845892bb 0x99446044598b6e) (w 0x1c3c31248c18b1a 0x257e06b86578cae 0x24224b0c81f0d21 0x207c31e496383de))) (q (q (w 0x1be24b3c50712cb 0x182634285610c12 0x8c24b4c0290461 0x234110496b8372) (w 0xb34419496d8b32 0x1a524b7c59d0152 0x25c631486958dea 0x35a03fc07f0429)) (q (w 0x23f4208497392e2 0x25de131893a92eb 0x24f24bcc67f060d 0x98c408497392e6) (w 0x23142bb85e092f7 0x25f64398624918b 0x180630086ab081d 0x18a4320c6f50c81)))) (q (q (q (w 0x1b6e36d84308d57 0x247a4bfc65f12d9 0x25f4068491f8a46 0x5144b64981881e) (w 0x2b406a496d8282 0x189e38286269307 0x261e06889858cfe 0x16c42f54989860e)) (q (w 0x26361f888fa9317 0x90e12585710485 0x92e3de82650f55 0x35c4c7c6570441) (w 0x1ad644486b49323 0x3da444c3fb0875 0x82c47349938256 0x10c2473c14b02f2))) (q (q (w 0x261406a49958afa 0x35a4ccc309132f 0x55c0c1499b8112 0x10b443484e2933b) (w 0x25c64b880d4933f 0x138404089290dad 0x198438d863a9253 0x226e1ff889a8cc3)) (q (w 0x1b6a42bc2cd10ad 0x245c10e46db8b3e 0x268629385c4922f 0x268e297828d0b8d) (w 0x252a4d2c7151341 0x88c2ad494b853e 0x269e2a081e30bba 0x102a4d4c3350845))))))) (q (q (q (q (q (q (w 0x26ae19d85cd1266 0xc224d6c64502fd 0xb142f04987930e 0x15ec28049af8956) (w 0x8824d9c2211363 0x1404283857b0812 0x1c2c32a86d90b8a 0x26d629381570b26)) (q (w 0x6144dbc6ab01ad 0x2640d881629373 0xa84118822f0642 0x1c642ad49bb8276) (w 0x26f621c87968e33 0x26fe008800d0195 0xc7c18d81f51295 0xc840fb881a9383))) (q (q (w 0x271615089c38636 0x8ba4e3c4470b45 0x17442c289c98362 0x18408849cb836e) (w 0x273622485a280c3 0x273e00280030195 0x7ea4e8c549033d 0xc7c18d81d50366)) (q (w 0x23f647e836693a7 0x171c461c8c30db9 0x12d421c49d58a0e 0x82c4b4897693af) (w 0x1004257843892d3 0x2fc201843c93b3 0x2776437841093b7 0x218640b8861081d)))) (q (q (q (w 0x277e15188031295 0x278614a82a5033d 0x10424f1c4bf0bd9 0x1d324f2c33b0b2a) (w 0x21c605180ab10e2 0x6441068163045d 0x27a60a8823693cf 0xd8a1e3c3c70a9d)) (q (w 0x20ac1b149eb92c2 0x27be38286f093db 0x27824f8c6ed0abd 0x27ce18f832105b2) (w 0x1b8236ec7050db9 0x229c27f47058daa 0x27d629285d0914f 0xfc44fbc33b0821))) (q (q (w 0x27ee25c84f293f3 0x13ba4fec48509e9 0x14424ffc4af08ea 0x59c29e8a018696) (w 0x17ac28682569407 0x149c4ea4a0585ba 0x7dc4f949d58676 0x143c12d4a07833e)) (q (w 0x88c2b04a09887a 0x1b7e37a86de8447 0x1a4a505c45b0845 0xd9c2b0869393de) (w 0x2044f449ef87c6 0x28360e8831e93d3 0x283e14f894b05aa 0xc6c19081f705a9))))) (q (q (q (q (w 0x77602e81dc9423 0x252c50782d503ea 0x8da507ca11053e 0x16141184a138542) (w 0x16144fa8506942b 0x27d611b823102a2 0x67a50bc17304ad 0xb7412b4a1985a6)) (q (w 0x287622188889437 0x148c28e85d11005 0x24ec19081b1033e 0x74c44f4a1f93be) (w 0x8c411b820d113f 0x21642b04a218642 0x16042f54a238b8a 0xcd41b34a258a22))) (q (q (w 0x28a61f18366944f 0x2515c39909e9 0x169c511427784ee 0x28b625b843e9447) (w 0x283616c8a0d04ad 0x1d0a517c17704b5 0x166c4d74a3183e2 0x28d613882f69467)) (q (w 0xb9a02bc05700c9 0x76412b42e785da 0x16c417685eb03b3 0x20440eb825a946f) (w 0x204451a8a398416 0x25ae4b58232946b 0xd8a51dc4b70875 0x149c4904a3d92ea)))) (q (q (q (w 0x1a1c3424a3f8b1e 0x1582182c3050d0b 0xb9c4084a4187c6 0x14942d285d49487) (w 0x28e42ff8a34948b 0x204251ac20b0462 0x28dc14d4a4785ba 0x14342f74a378416)) (q (w 0x292e0f887409493 0x252a526c1f10e6d 0x1c143154a4f82e6 0xe401f80688e0b) (w 0xfe1768a168073 0x285a528c04104ad 0x16444ea4a5385d6 0x29560a888f893ab))) (q (q (w 0x67a52bc1d5123d 0x262a52cc2a7052e 0x17aa52dca5903aa 0xfc44304a5d8b0a) (w 0x297e28685ea90c3 0x2752530c1f10e61 0x142c2f449d58b4e 0x26be2d389ae94c7)) (q (w 0x29962f485810a21 0x169412382b30bd9 0xb144584a678aee 0xba42f648b1935e) (w 0x17424d7c91f033e 0x8c451085850a3a 0x204a510c2a30636 0x6ec0b14a698956)))))) (q (q (q (q (q (w 0x9c4114a6b804a 0x29ae0a48a6a9047 0x16ea10ac14d0429 0xcbc1ac45bb8a46) (w 0xd1e196834686b3 0x5e21a4c32d0691 0x147c2a741798296 0x14de28e85368a9f)) (q (w 0x14e229dc51d0a75 0x5240b145398a3a 0x5960a4816482c7 0x1fa0b0c14902c1) (w 0x984523407f84f6 0x227e0a4889e84f7 0x5ba1e3c51f078d 0x514104416f8286))) (q (q (w 0xd4619383508413 0x24fa2a2c5170a89 0x1dac4a7493f8b32 0x25a61318968929f) (w 0x221a523c2670b45 0x165c48348878b3a 0xab615689ca920f 0x21124e5c59b14d1)) (q (w 0x2c443848458b3a 0x279e0cd89e690e3 0x1812508c1311421 0x129c1d946058b1e) (w 0x23862ce88e08767 0x27ba489c5911225 0x166c45849ef83e2 0x283e0988a0e9163)))) (q (q (q (w 0x17fa533c56b14cd 0x4dc50345ff9472 0x17ee2fd8000940f 0x22f9c5f30001) (w 0x191c0c540018bf2 0x62e325818a8bf3 0x8220d7c651035d 0x1a6c1b842098ca6)) (q (w 0x192e34e83708c8f 0xdc2328c6a106e1 0x1a941b846538d46 0xeee35383ba86e3) (w 0x15fa34dc6fd0afd 0x1bfc2bf469d8e02 0xeee38d83ba8aff 0x185a34dc70f0d35))) (q (q (w 0x1b5430c46178dea 0x18ae36a862a8c33 0x6ba30dc6870c35 0x1c1c2fc41af8d0e) (w 0x191e38386468bf3 0x192a2f9c7090be5 0x1c0c31a464b8e12 0x637480008c6b)) (q (w 0x19420c5c6e90315 0x1b2430846518dd2 0x187e364861e8c23 0x1a2a318c6c90c61) (w 0x1b242fd46878d92 0x194e36486528bf7 0x5231cc6790c71 0xdec00a46798fb2))))) (q (q (q (q (w 0xcc6198801486f7 0x52196c32d0029 0x1f5c00a468b8eda 0xc8e19180148d43) (w 0x52197c32f0029 0xdd400a43338666 0xdfe1bf801486eb 0x52351c7cb0029)) (q (w 0x1f7400a46a58f72 0x1b263f080148d4f 0x5236ac7cf0029 0x1f4c00a46e98f4e) (w 0x1bf63c980148deb 0xe0a00ac7350029 0x1dc41c140138026 0x2600483828dff))) (q (q (w 0x1bfa007c00f0705 0x1e0c33c43838f06 0x1fe0a6807e8cf3 0x1a82345c13f0d15) (w 0x1dbc19146a18f02 0xcce0a783328647 0x1a92351c7750d45 0x1e1c35346a58ed6)) (q (w 0x1b263c586c88d4f 0x1ba236ac7790da9 0x1df437a46e98ece 0x1bf63b186fc8deb) (w 0x97200ac72b0029 0x166c1d946ff9216 0x1c062cb88ca8767 0x26ca381c30d14b5)))) (q (q (q (w 0x55c283470782ae 0x55c441821c8e13 0x1c3e2cb88a1103e 0x19f438dc81f0a01) (w 0x149c49183090ae6 0x872395c59702ae 0x1c4432f86dd1362 0x55c29385c70e2e)) (q (w 0x2d412347358b26 0x163c463476d857a 0x1e4e33582468ee3 0x12ec00747a78e4a) (w 0x6fc2e947b98962 0x160c3e7c53b0f97 0x212420e8423073a 0x9623ebc47f0fa7))) (q (q (w 0x149c52047d985ce 0xe3c44747dd83e6 0x14042818515034e 0x17b40ed82f2871f) (w 0x17d23f0c5b111be 0x10bc21683f9069e 0x12a425286529093 0xb1415e87b48953)) (q (w 0x1f3e3e785ce9107 0x1582463c845102d 0x242e0c388cb91d6 0x6cc52b492387ca) (w 0xc7c18d85ed0bde 0x248a4d9c4cb05c6 0x1b7c280492383e2 0x1cd410e85730cb6)))))))) (q (q (q (q (q (q (q (w 0x290629381570b2e 0x296438182e1063d 0x7d40fb8a188e07 0xc7a50cc3210636) (w 0x286452c81f505b2 0x1c0e381831a94af 0x1cae0f782890e55 0x15dc5204a5b824e)) (q (w 0x14f42ef47358e6a 0x29062c085a50a22 0x246a534c1fd048d 0x28c21e4a6d824e) (w 0x29c613f830894df 0x834539c029045d 0x74c0cf89e793ce 0x2884190831b055a))) (q (q (w 0x1bcc1ef8560855b 0x7bc29383090d02 0x29d653580f69443 0x15cc2e24a77846e) (w 0x163c40f88370a02 0xfd41f988e494f3 0x29ee1ef836691cb 0x29fe3f58a7d8676)) (q (w 0x2a0606b897d0819 0x61a4a0c94106cd 0x255436b84fb0c8a 0x7bc0938a6d1282) (w 0x5442814a8387be 0x102c0408579046e 0x21cc40f8595081a 0x174c0db8896950b)))) (q (q (q (w 0x11142d148978bae 0x2a262d885ec950f 0x58a156c2a30559 0x8c40148a8b837a) (w 0x175c2e98585045e 0x8344f38230951b 0x7dc0fa819e93cf 0x2a4605285f4951f)) (q (w 0xdc245cc4971171 0x1772549c3d507ba 0x13642aa8a930b5a 0x14ec2c285d4952b) (w 0x29ac0278051046a 0x14a42ac4a9781ee 0x127c24b85db0ca6 0x104c3268a9509ba))) (q (q (w 0x127c1c74a958592 0x15ec102817b0bc2 0x22e412382430aee 0x33c54b845b152a) (w 0xe3e0f481e30102 0x179254cc5830879 0x15822aac4d90aaa 0x612446c4e5111a)) (q (w 0x138a54dc0d5047e 0xc2254ec55f0bb6 0x145c2ad4a9f83de 0x5040bf4aa18a2a) (w 0x1d9c5474aa38286 0x2a6a3b3c72f0f62 0x2a7254dc6450c5a 0x188254ec6d70df2))))) (q (q (q (q (w 0xc405cc0b90002 0x3540c2808b010a 0x1914551862d01ae 0x2a9609b872e8c43) (w 0x2040678a690469 0x2a9e26b840e94d3 0x22c04280ad04ed 0xdc2554c0d701aa)) (q (w 0x13942718463093e 0x2941234aab9526 0x5a42098277040a 0x6140ac815502da) (w 0x81c1234aad830e 0x962558c0a5155f 0x9840628ab385b6 0x2042084ab58416))) (q (q (w 0x125c2704ab790e6 0x132c5444ab988ba 0x158422d88b69577 0x1ed4171874a957b) (w 0xb6c16e875e957f 0xe8429d4abf957e 0x27a42814ac18ba2 0xca4192832b0822)) (q (w 0x2040a8823493d3 0x1e9420885030416 0x2b0e19483250656 0x2a22555cab91555) (w 0x2b1e2658ac585c6 0x2b4000c0010c39 0x61c558801b0122 0x19ac54d80d701aa)))) (q (q (q (w 0x1cc230ec6450c5a 0xb41a34ac98256 0x19ac3228aac9597 0x27420e4aad86e2) (w 0xe861d085d2959b 0x1072567c69306cd 0x4c3524ad1813e 0x1582569c009001e)) (q (w 0xf7c1b3818709f6 0x136c54a855495ab 0x156452285dc89b7 0x117426b83710a7e) (w 0x2a54209845b08c6 0x223a26dc4db0592 0x137429f85af08c6 0x155645c85e50bc2))) (q (q (w 0x922522c33b06cd 0x3c3644a9582da 0xc7256bc8070012 0x98412c4ad985c6) (w 0x2b761ee84e495b7 0x2b7e0a081470a01 0x1d32548c0ad1521 0x4b43934ae1818a)) (q (w 0x2a41234ae3826e 0x155426b840c95cb 0x78c2ce84db071e 0xe3e08a859503d2) (w 0x1f6c26dc52709fd 0x1392573c3250656 0x171c4004ae988ca 0x1dc2575c5150a36)))))) (q (q (q (q (q (w 0x2bbe3f58aed8b4e 0x2ab2336c66d051d 0x137429f85db092e 0x2a843228aa30abe) (w 0xb440c58674955b 0x9c1a3467584da 0x27407b8421073e 0x2bce28d85c495e3)) (q (w 0x255257ac5ab0b91 0xc942054af787be 0x2aa41b84af98652 0x2bf604080d695f7) (w 0x103256cc12d15b1 0xb5418e4aff819e 0x2c0e00e85069603 0x2c1610582610461))) (q (q (w 0x2a220eec2eb03b9 0x14642804b0785de 0x7260e482449613 0x60a579c51515e5) (w 0x2bd2585c1430282 0x25242e24af58506 0x2c3e2998387161b 0x35a000c0010121)) (q (w 0xa8c5824b118116 0x2c5626585ec9627 0x1d0c3af81311601 0x2c0a580c78b100e) (w 0xa8c49d4b0382b2 0x16142e94b1784c2 0x146c28b85dc9633 0x2c762bd84fe9637)))) (q (q (q (w 0x177258fc27f0605 0x2c8624f84e3075a 0x171a584c5151611 0x171a0d2c535034a) (w 0x82c56d49499292 0x2c8e1e8836495b7 0xcb2592c0770001 0x23dc0d24b27805a)) (q (w 0x5640c341a58a6a 0x35c0188b249653 0x2cae551818501aa 0x2cb606b86ab030d) (w 0x277e151878713bd 0x1082597c12d01c1 0x2cce1fd8b31813a 0x2caa593c149164d))) (q (q (w 0x2cae31686451652 0x2b4a59ac0c504bd 0xe2c2fe4ad38f86 0x146427f4387870e) (w 0x203406a438b8a2a 0x193259cc4e1166f 0x1b5259dc1e103ce 0x1fcc0098009001e)) (q (w 0x138c46c8366967b 0xc1c466818491b3 0x2cfe0b482bb119b 0x102a46dc8db09c9) (w 0x19fc1814b4187e6 0x261406b4b438c4e 0x17942b585e2968b 0x178e18388af0ad7))))) (q (q (q (q (w 0x214c1238577110d 0x18b406a45e5905e 0x2d1e0548970915f 0x1a541b34b4986ce) (w 0x2745824b4b8c52 0x230c27f4b4d8542 0x2d4631580d4969f 0x279a5a9c6651069)) (q (w 0xd1a13ac5bb04ea 0x2d5620e841f0736 0x24ea5abc005012e 0x2d6648682af02c6) (w 0x189c4b4867f163d 0x31c05f80d50d46 0x25a40b14b1f8146 0xd1a5adc2631276))) (q (q (w 0x107c1cd8b5d8012 0x24841814b5f883a 0x7860f08b3e9243 0x20c606a88310485) (w 0x2cfe24f84970d3d 0x140a5b0c68d06a1 0x5040a38b0b12ca 0x201c0098ad696c7)) (q (w 0x1abc34a836295af 0x107c22d892896cb 0x24a61fd84450836 0x2d9e3f684cb0ea5) (w 0x167441788531189 0xfec222841c918b 0x29be1a58a6e96d3 0x130e26184c915a5)))) (q (q (q (w 0x35431486951279 0x10e421d834b0146 0x3525b5c3fb088a 0x2db60c286ab8d56) (w 0x95c40881670146 0x59c12d48118416 0x20441598b1f119a 0x1ea40f7820b04c6)) (q (w 0x96a58fcb6b1023 0x19fc0b38627125a 0x2b0a5b7c307119a 0x21cc40f830904fe) (w 0x1a6434886850c42 0xf7c310c595148a 0x3ec06a4ac383de 0x1a64342862d060e))) (q (q (w 0x7bc19d8a4511b2 0x3ee58f8ac307be 0x20451c894f0461 0x18b406a80d70146) (w 0x2dac3dd8a450d32 0x1e8c1ef820b04c6 0xcd446c40fb81f6 0x2b0e1ef89299252)) (q (w 0x204258fc09f11f1 0x2b0c3dd48119586 0xf7c46c48119022 0x124c4088ac38676) (w 0x116c2fe40fb81f6 0x16c444285d30a4a 0x1fac29385609023 0xacc54d8a890df2))))))) (q (q (q (q (q (q (w 0x235c3798ad496e3 0x2dce33f868111d2 0xc1c15f8b710fd9 0x2dc61ef81ef16e6) (w 0x1a645baca9b060d 0xf7c0f78a4516e6 0x1f125b8cb6b16e2 0x116c23287c71156)) (q (w 0x1f043db89411556 0xf7c1b386950da2 0xd9c34c862d1552 0x1edc3dd833b07be) (w 0x3ec5b58b710ed2 0x1b5c3428b749157 0x24a24a0c1ef09c6 0x2362494c3df0926))) (q (q (w 0x250449487bb0676 0x3ec455849307be 0x27040ed894a81f7 0x22ae0988a11141e) (w 0x1894439881f13b9 0x2c140a8808101ae 0x201a4a0c5951276 0x8ba4e0c5230bd2)) (q (w 0x27024eec14d0292 0x161411949c18a3e 0xb745248a1a941f 0x2aa63d487ed0416) (w 0x116c23288670f65 0x250453e8691150a 0x206c2a485ee9557 0x250214fc29f1296)))) (q (q (q (w 0x2aaa5b5c7b50542 0x2aa419d8b6b0542 0x16144e4819e9553 0x17bc2f683190a92) (w 0x4dc19049c9853e 0x2dae0ef8a4d1557 0x1a241a84b7195aa 0x1a543798b7096eb)) (q (w 0x2a406a86290c82 0x279c4e482e30ea6 0x27043ba87ed053e 0x2d1c53f429f84ce) (w 0x116c23288670eba 0x28c1a5844090cf 0x8c406a83630b16 0x2a1404086250d22))) (q (q (w 0x219c5a3c33b1502 0x279c4ee89c905c6 0x2a1c4e08aa9053e 0x3ec15080fb04ce) (w 0x2044fa880890cf 0x207c54280d708ca 0x1a6434882a10c5a 0xcec1ef859506ce)) (q (w 0x2a1c554829f10ce 0x138a14fc0fb04ce 0x272606b8867901a 0x2c143a980810942) (w 0x187437c49f5956a 0x11943d9461d8ac2 0x250619d8b471282 0x1a6424f862d15f5))))) (q (q (q (q (w 0x1f6c1ef8a7f11b2 0x117423284631002 0xcec2ca8b4716c6 0x2dac30e49419282) (w 0xf7c3e487730a4e 0x22ac3a9461d8b3a 0x35456a80a9149a 0x18b432288d70de6)) (q (w 0x139436b86cf0da2 0x18743f58a8d08b6 0x1dd410b89f50f52 0x99c54383df0fd2) (w 0x116c5a3461d8542 0x18741508941151a 0x3ec133829f150e 0xa7e43380d481f7))) (q (q (w 0x187606183570879 0x35c03b80330001 0x1b5c3b9862d01aa 0x2374192833b067e) (w 0x85c1ef88d909c6 0x3ee07d84931252 0x8c02f83bd00d5 0xd1c5698439009a)) (q (w 0x2da41cd84790986 0xfec222809d083e 0x24ec0a888628987 0x17fc4a781670102) (w 0x82c0628a3904b6 0x17f2431c7c30ed6 0x24a62ca84650a4e 0x98c3d1838f1559)))) (q (q (q (w 0x102c54285290ade 0x1f043db87690bfa 0x19ac2ca81250e62 0x1f14157881f10e6) (w 0x29124a0c1271252 0xf7c19d8a850d22 0x169c41c49f588ca 0x29fe1ef858f0a4e)) (q (w 0x99c3a684c30e61 0x46c0938115150e 0x2a343e244c3824a 0x218c4a7845b08ca) (w 0x218e13180c51472 0x2502408c5951021 0x20443e3838f157a 0x1b4437887c5055e))) (q (q (w 0x21cc40f892910a6 0x1a3c34a88d70cd6 0xf7c52286990d22 0x1eec19d88630f46) (w 0x1edc3e0874d0e62 0x49408d81270ed2 0x22ac39b438f8986 0x218e3ba87e90ea6)) (q (w 0x1d1c3af89c50e4d 0x201c45549418eb6 0x27724a7c9b30e86 0x253c4a049b38542) (w 0xa844fa875c9283 0x45408d875b055a 0x5a40aa8554929f 0x61c1c589e909ae)))))) (q (q (q (q (q (w 0x2a1442986d1030a 0x1a543228873103e 0x2d8c34c86910d1e 0xf7c19d8595148a) (w 0x77c3b382b30b3a 0xa84190831b13ce 0x26cc4a0894f156a 0x130c1c7826710c6)) (q (w 0x3ec08a811b024a 0xe3e417824681f7 0x16742f244c38cf6 0x218e2d485c48bcb) (w 0xa2c29789510611 0x253e38683089283 0xcbc0a6890f0705 0xafc2f2490f8666))) (q (q (w 0x25e63138978938b 0xc1a4f4c8750819 0x271615f89c50cf6 0x103a4fac097083d) (w 0x8c2554c4e110ea 0xe844424a7394e6 0x2ab620183308743 0x3da55ec5a70bb9)) (q (w 0xbc42f54ad580a2 0x98c51b8b5a95f7 0x158459586f8960b 0xf7c093852708ca) (w 0x1fd25a3ca8303de 0xc2413f8b4710be 0x7bc5418b7308b6 0x1ef409387cd042e)))) (q (q (q (w 0x25341184a8381f6 0x18845954b47813a 0xc1c15f82c5153a 0x1fdc1ef81ef16e6) (w 0x49c3e682171506 0x25da310c0fb0f7a 0x28dc58285d1037a 0x8d251bc2630b62)) (q (w 0x2c165358a838b16 0x1ce2595c0a90ea9 0x19840c14b6b9156 0x13545a6844a96e3) (w 0x2dde369891a96e7 0x99c2d180fb16e5 0x2dac3aa4b738c42 0x153a5b5c11b024a))) (q (q (w 0x11943024b798782 0x248c09b87388c0b 0x8dc2c5815115e2 0x116c150809d0462) (w 0x3ec293862104ce 0x22ac59580d496f7 0x7c436b87390c5a 0x112c5bd8af71236)) (q (w 0x99c3bc87f309aa 0x149c5b987ab0c42 0x1fcc5b54af781f6 0x2bdc2d14b6b8ef2) (w 0x188413380fb16d6 0x1354246844a95ef 0x1fd41518a8d0b46 0x3ec310826715ee))))) (q (q (q (q (w 0xce429984fe8c43 0x2be43e44af78b1e 0x2dae1a5843895f3 0x20625b9c39d068d) (w 0x163c1a0c5330682 0xd72299c83710e6 0x1ba40cc327064a 0x10e200fc071003e)) (q (w 0xaf41214b7b8982 0xa242e34b7d8152 0x1e4004832e96ff 0x106c20f847d08e2) (w 0x4944974b818086 0x149c2d387189707 0x1c0e16e87028e33 0x2b3e1f18acf0fb9))) (q (q (w 0x10ba5c2c575085d 0x1392434c4e110d2 0x58a5c3c55f12a6 0x25ac0b14b89805a) (w 0x262a5c6c2331717 0x12742714b8f85ce 0x16544984b918242 0x2e4e17885ec9263)) (q (w 0x7625cac829085d 0xfec21e41d983b6 0x2e6652980ca972f 0x29461058a5112f5) (w 0x286a5cdc0c1145d 0x29760b9854914ba 0x2e7614a8a8f1255 0x2e7e154848d10bd)))) (q (q (q (w 0x9da435c86b09c1 0xdc442480a7015e 0xecc1dd4ba18d3e 0x214c414853f069a) (w 0x4dc54783208767 0x2e765ce8a108777 0xc6c2f781d513c1 0x2e8e495812d05c6)) (q (w 0x17bc2f681d9123d 0x2a3c18b41d985ce 0x11144444ba58262 0x162c28784409113) (w 0x2e9e062825904ba 0x227a327c4430c9d 0xd925d4c93b05a6 0x11245234bab8d1e))) (q (q (w 0x2ebe23f85d6975b 0x295a5d8c8a70821 0x31c5cb4a57827a 0xbd617a84109767) (w 0x3ba5dac33b0819 0x21a2084c1030212 0x2ede22f849507ee 0x2ee60a181450489)) (q (w 0x3525ddc0b10861 0x18ac0684bbd822a 0xa2439a4bbf8cba 0x106c015841c9783) (w 0x2f1631680d09787 0x8dc118820f164d 0x2f1e09380d0964f 0x2112593cb270841))))))))) (q (q (q (q (q (q (q (q (w 0x250a5e4c49b057e 0x2eea4a1c325064e 0x2f2e2cf8329064e 0xc8a5e6c4bb0bdd) (w 0x175a5e7c0130012 0xaa42e94bd18552 0x2f5624685d497a7 0x262a3c9c7930d7d)) (q (w 0x2f661788bd78a92 0x1f7a4d6c9ad0dc5 0x16942d886fb0b3a 0xc225edc32b0652) (w 0x278a5eec6990d0a 0x17a24f1c5b105e2 0xf9c2794bdf8a8e 0x10ec1e2843c97c3))) (q (q (w 0x2f9624385d297c7 0x21fa5f3c2670461 0x12245b4487f888e 0x2fae0ff8ae497d3) (w 0xd7e0f68bdd06bd 0x107a5eec63d030d 0x140a5f6c41d0736 0x209a5f7c65b0dbe)) (q (w 0x7b41834bf186a6 0x2fd62d3888697e7 0x2d4426859f119d 0x12dc3a787cd057a) (w 0x124c1948327097e 0x233e2c78ae6909b 0x2fe640f8bf78fb6 0xc9419389eb17ed)))) (q (q (q (w 0xc9c058843497f7 0xb345f54bfd8652 0x1f3425c874f17d7 0x1a7435e866b17fa) (w 0xca40ff85930afe 0x124c2d3859d0656 0x1adc40f8ae68d3b 0xca4193859f1776)) (q (w 0x10e4021843a97ff 0x300624284ee8087 0x300e1fd84450085 0x2eea602c5bf09fd) (w 0xc9c1b18c079056 0x30262cf83250652 0x2b9a605c12f09dd 0xc94193835d12c2))) (q (q (w 0x30362928bd495cf 0x175a607c5830085 0xffc20e4c119456 0x1f540078bce9827) (w 0x305625784b5179f 0xe6420d85830b9d 0x2c43c94c17872a 0x30660ff879397fa)) (q (w 0x1f3460dc269138d 0x1f7c2ce82bf1832 0x1e9410b82fb109a 0x4ec3db484d8926) (w 0x120c27584f5109a 0x12dc5ff87cc909b 0x164c3d2869d0fbe 0x213424284eb0fb6))))) (q (q (q (q (w 0x2a40f789c48d3b 0x1e4c3e684b90e9e 0x2136249859d057e 0x1d3c2cf82bd0f25) (w 0x1f7c25b84bf0f9a 0x45452387b7109a 0x2be23c9c9fd0926 0x13d2426c45b08fa)) (q (w 0x18b4439884d177a 0x2ff405886bf0d6e 0x2be631180d4909b 0x2a408c82bd0bca) (w 0x12e425b874f0fbe 0x291c3db884d0f9a 0x124c3c985690ae2 0x1e4e14589248e9f))) (q (q (w 0x1e443a7848509d5 0x2fea34ec7a50d3a 0x1f3460a84eb090e 0x1a7634e87a51812) (w 0xc023a7c2bf048d 0x59c288484d83de 0x1a4440f88ce924b 0xf3c192832706c2)) (q (w 0x24c2467c69d0b7a 0xd843488bfb90e6 0xc9c22d847f0f92 0x2ff61e783250652) (w 0x59c28885810f9d 0xd8434c8645030a 0xf041de873303e2 0xc941938bcf07ce)))) (q (q (q (w 0x16cc3e74bcf879e 0x1a745fe8bcf17ff 0x1eda467c8cf0fb6 0x99c11d823d0bca) (w 0x1f7c2ca879117b6 0x305c2d887c9120e 0xe5c19583250b9e 0x6145fb85a30732)) (q (w 0x1a443478645103e 0x124c0f883610d32 0xf3c3d28325064e 0x1a7446783e90e66) (w 0x179646b867e847b 0x168c18a835f0f6d 0xc9419385d704fe 0x1a421afc4ef022a))) (q (q (w 0xc94193836117f2 0xe5c1e7823d06be 0x233c1f487330732 0x30243e6423d8d3a) (w 0x8f63d2823d088e 0x1a5411e89430fa1 0x1e945e5862086bf 0xd7c35d823d0fa2)) (q (w 0x1b8434b881886bf 0xc941af8791120e 0x8f43e883df0656 0xcae0f7855e847b) (w 0x91a1afc86d0ad5 0x25f406943618146 0x1cce24e84e08d3b 0x97a3d2c4010875)))))) (q (q (q (q (q (w 0xacc180486d9132 0x162c287843c9133 0x241e2c58258919f 0x213a4a1c47f0835) (w 0x12dc2f4497d88fe 0x2f3e31a816e9797 0x20f25edc2af0469 0x211c124483d811a)) (q (w 0x2400986a297ef 0x2ab25fcc7e9001e 0x2ab621f843b06ae 0x2ff6242805101dd) (w 0x223a604c1d50a9d 0x1e3a60ac2c90596 0x8ca60cc08d112a 0x82c1318c1d813a))) (q (q (w 0x15a42b18246983f 0x21c04782768ad3 0x16c41788b149843 0x167c4238246962b) (w 0x308e414882f0162 0x173c0df8271033d 0x89410a4c258ba6 0x19ac359407b80f6)) (q (w 0x10045bd4225848e 0xf8408f84e296f7 0x160415485d0823f 0x8740d585cc984f) (w 0x6ae41b88a1051a 0x205a506c5851419 0x166c24d857f0d7a 0x30a60a3814507e2)))) (q (q (q (w 0x24721c9c3930095 0x30ae121882f0cf6 0x1a2a616cbfb0d99 0x30be4b4823100f2) (w 0x2d66131818d16b1 0x30417d89e705ed 0x82c11880790d16 0x2d6414d896904c6)) (q (w 0x30c62ec813f0efe 0x2ea419080e91519 0x82c1188c310ed2 0x1dfc5ac829b04c6) (w 0x1dfc51b4c31827e 0x24c3454c33827e 0x2d6414d89690462 0x98c105813f0efe))) (q (q (w 0x1e24618825b02ee 0x2d6661982630416 0x1a2a473c17311cd 0x29444734c31921a) (w 0x2d643bf820b04ae 0x1e461848e784c6 0x2d644bd8a5111ce 0x26434548e784c6)) (q (w 0x1e408c87450182 0x189443989f696b3 0x31c3bb83f101a2 0x2643b9868b0b22) (w 0x28c4738785013a 0x2d665ac80790102 0x2d8a5a1cb4301a1 0x27343b985910676))))) (q (q (q (q (w 0x2d8e473878504c6 0x2d8c3bd81271441 0x1e14105823104fe 0x2d665ac826311ce) (w 0x291a46dc3df11b5 0x4fc5274b63888e 0x30bc5ac87690efe 0x293e131820b0082)) (q (w 0x169c614809d0ee5 0x30a44dd877a9853 0x1a2c063858f0eee 0x252c4b4823100f2) (w 0x95c50d82d90f12 0x82c3bf813f149e 0x28c473878504c6 0x25324ddcb590ed2))) (q (q (w 0x98c51c877f027e 0x26dc5854a4f9376 0x6ec01c49b78102 0x24c0cf889f0d16) (w 0x48c3a2872905ca 0x1dfc09f81150232 0x1c4072806c8073 0x96c01c89b680db)) (q (w 0x293c1188969045e 0x25ec1318a390416 0x11943b940399376 0x1ddc5b18a870ef6) (w 0x214c38989cb0b8a 0xacc56f86d90dbe 0x1e242d382db0e8a 0xe43b4858f04f6)))) (q (q (q (w 0x1e1413189bb12f6 0x239c3c2852711ce 0x163c29385008073 0x259456f40e5903e) (w 0x7bc2c785271546 0x1712345c7690377 0x1ca62938adf1186 0x10ba461c33b0a05)) (q (w 0x162c11948819102 0x14942b1850091cf 0xa6c15988851772 0x1e2425f89e31512) (w 0x5145be88ff0e8a 0x207c0a3877f027e 0x60c31d882f0c7a 0xe43b281410286))) (q (q (w 0x158e0588248827f 0x99c4e387770b3e 0x18ec417813f0ed2 0x5040a281430306) (w 0x92209fc0390eca 0x50c058874596e2 0x1d942cf8141028a 0x18843bd477f8072)) (q (w 0x1dda09fc77f027e 0xe43b2859f01f6 0x271c133868a8eff 0x167c3bb877f0ef6) (w 0x4fc3c280390eca 0x4fc0dd87848d17 0x3ea0ddc2670ed2 0x163c39440fb884a))))))) (q (q (q (q (q (q (w 0x3ec4e3877a8e53 0x190458541bb8376 0x50407286628ed3 0x1a2c2b140e5828e) (w 0xe43b281450286 0x1e1407281bb0eee 0x1c6c31e4039827e 0x169c24d85dc81cb)) (q (w 0x50e2328850827f 0x15620ddc3e109c9 0x170c56f43e18a7a 0xe43b085930e52) (w 0x207c4508141043a 0x51401c87610b26 0x1a2e08d87328ac7 0x51410e85bf15bd))) (q (q (w 0xe43b085930282 0x158e2b188a1103e 0x158e2b1863d1615 0x14ea2dfc27f116d) (w 0x2b7238dc3a30382 0x160c210472988c6 0x9fc040848d17aa 0x87411083350a4a)) (q (w 0x1cce2cb85030a02 0x138a3b2c0811351 0x207c399477787be 0x514585863d1142) (w 0xe43b081470282 0x13d20a0c5630f0a 0x6dc29d4145877e 0xe44b68760828f)))) (q (q (q (w 0x6de040841e8073 0x196a2b1ca9d060d 0x116c5e147338ed2 0x50401c87728ec3) (w 0x120c60840398e66 0x1cce1318a508283 0x2ff23b4c397182d 0x167c3b647738272)) (q (w 0x1c262cb87088edb 0xe82299c4690a65 0x167c5dd43a18b62 0x1dfe15f88c48ef7) (w 0xe1a2fec5950bf9 0x165c38343878b2a 0x1e162c789488e0f 0x6923c4c58f161d))) (q (q (w 0x7ac4a041a38346 0xece25383b2834b 0x2202428c59f17ed 0x98450f48818b36) (w 0x23161ff8b56916f 0xe1a09fc59b027d 0xbb452e43878712 0x1e261c487889283)) (q (w 0xeca0d1c58f0345 0x118c1b843b387a6 0x2e24210494988ba 0x256c2eb8583037a) (w 0x123404e82af112a 0x26de57087a292db 0x175c4ddc71b01ed 0x102c45989a4943f))))) (q (q (q (q (w 0x293e1f885910676 0x102a528c15d0441 0x297619d88fd91fa 0x228c10d4aa387e2) (w 0x174422d827f081e 0x11ec44a4add8b9e 0xe742eb4adf8b66 0x2b8613185a2873b)) (q (w 0x2146417882910a1 0x2c2e2cb8bef0441 0x344420c841102d 0x9b41378244961f) (w 0x2d6605880d296af 0x287a5b8c5b10b19 0x10ba5bec2a9090e 0x29e43664bb9814e))) (q (q (w 0x12b25ddc5271236 0x13fa256c64b0d8e 0x15e42b383390a52 0x28fe51f83088d8f) (w 0x21cc23489390815 0x12743fb4939906e 0x126c3af4bd58942 0x22fa5eacbd50eaa)) (q (w 0x2fbe05a84ab059a 0x274247bc8f70ee1 0x13ba4e8c5110a3e 0x121c2ea4145828a) (w 0x71c0e6855e97ef 0x3046221894297fb 0x18260bc81f0e0d 0x130c180406185e2)))) (q (q (q (w 0x130e15f859d03fe 0x1160208045087d 0x30a62d684a30bb9 0x10ba087c133021d) (w 0x223a252c0ab094a 0x30be01c84a3094e 0x30c638b86850601 0x30ce1f483e70011)) (q (w 0x30d6055811901a9 0x30de271838909c1 0x17ca2aac0390aa9 0xe447245f38072) (w 0x9de01c827691cb 0x17ea2fac0390be9 0xe432645fb8072 0x104e01c84128c9b))) (q (q (w 0x17e2324c0390c91 0xe40c545f98072 0x212601c88488317 0x223a05cc0390171) (w 0xe459d488f8072 0x601c80009677 0x19d2592c0391649 0xe454846758072)) (q (w 0x2e8601c8ba09523 0x308260ac0391829 0x194436240398072 0x30e62fd864c9843) (w 0x3d248cc08d1231 0x14014802501c2 0x30ee1ef855e804b 0x30f624a845d1551)))))) (q (q (q (q (q (w 0x1bd261fc49b0ad5 0x1fec0098009001e 0x310e13b83709883 0xc0c18482b51675) (w 0xf441a6835c988b 0x100c05f843a988f 0x3d407f80f69893 0xe6e1cd839c81ff)) (q (w 0x26aa1cec1570441 0x6fc07b49ab8b1e 0x27ac27f41bf8382 0x191c360846a8383) (w 0x27ae1de83ec8d83 0x312e24c84950d3d 0x181219bc3371885 0x23a438f4c4d82ae))) (q (q (w 0x14cc4728410989f 0x163c3ea851310e6 0x28060b38a0098a3 0x198c348824506c6) (w 0x1fa4017833b18a2 0x147c04c809d0cf2 0x259a33cc0810a42 0x1fa4594833d02b2)) (q (w 0x149c2c7809d0cf2 0x1ec42ce87190a7e 0xacc0ef819316b6 0x147429185d11006) (w 0x8dc117820f03fa 0x3102107c30f061a 0x111422387e90c0a 0xc0bc851106b2)))) (q (q (q (w 0x147c0c9815102c6 0xde41c085210332 0x894208460586fa 0x1fcc1f8859f016a) (w 0x188462042258eb6 0xde421284470cf3 0x8924b3c38106fa 0x133c22487e90676)) (q (w 0x201c4e082e312ce 0x8dc10781fd0102 0x163c3d88605045e 0x17442d1880316b6) (w 0xe041be85230326 0xc3418782b30a3a 0x167c0588246841f 0x2ac217422583fe))) (q (q (w 0x201c3ad859b0956 0x8943d882dd05b6 0x1acc354866b1052 0x166404689f70566) (w 0x31344014c5187e2 0x314e28e85230ba2 0x1fec2238c510fe5 0x55c4854c5398a6)) (q (w 0x310440183df0a4e 0x314c3f489cd0ba2 0xdf41bc852303be 0xc34187851d0702) (w 0xc3c2d1820f0f3a 0xd945008184841f 0xd62485c5210a3e 0x55c0c3403b8076))))) (q (q (q (q (w 0x293e2d38a4e9403 0x201c4e082e3099d 0x13fa629c38106fa 0x148c2e847058e0a) (w 0x45c06a4c558a3a 0x316604680d298af 0x140262dc52f111d 0x277c62a49ad935a)) (q (w 0x1fa24efc1991006 0x141c22d80811352 0x207c53c8707127e 0x149c0c3863d1142) (w 0x1e74401859302ae 0x77c189826718aa 0x191446b890a8627 0x242e2b086f90de2))) (q (q (w 0x95a189c3130b45 0x61c0b381571016 0x9942d1480b830a 0xc4e18987b11353) (w 0xf7c18d813d0ff5 0x149c3b8856104fe 0x20dc10781df0b4e 0x317632286f90c7a)) (q (w 0x200c62fc2a918a9 0x201c0ef880b18ba 0x148c28f820f0bd6 0x16840cc819303f6) (w 0x232410e4c618626 0x165c0ab81ff030e 0x31543ce827f18c7 0x31024efc80313be)))) (q (q (q (w 0x45409e84330936 0x1fcc05882a10636 0x14443ce834b12ce 0x6140c3816702ae) (w 0x31843d889df18ba 0x77c0fd83130b42 0xdf41bc81990326 0x17ac40385210702)) (q (w 0x83e291851f041e 0x10b2189c0b110a1 0x18843ce43818162 0x259e059842e90a3) (w 0x27124efc27f0469 0x126c09389c58162 0x126c5e4842c98bb 0x319615985ea98c3))) (q (q (w 0x83c0cc819303f1 0x30461fd8c10841f 0x11fc633c3fb1785 0x22ee45d843a98d3) (w 0x31ae0d481ad0a01 0x2f2e28f85231795 0x227243dc87b0601 0x49c183489d824e)) (q (w 0x31be04e842298db 0x31c61be837907d5 0x31ce2d484610b89 0x319628f852318c9) (w 0xc2263ac4130dd5 0x11943014c778432 0x222e44582248c07 0x147c29184bf0bd1)))))))) (q (q (q (q (q (q (q (w 0x211c3d3856a98f3 0x126c05882bf1792 0x31f62fd863698f7 0x2e8463fc33f06cd) (w 0x320641483b311ae 0x1f54289870b0e22 0x181411b4c838b36 0x112c5a682a1013a)) (q (w 0x200c26a8621084a 0x2aac39f460598be 0x55c39a892304fe 0x83c2d186050f3a) (w 0x181662f88030a4e 0x2745f3858b0839 0xd34347893c9557 0xa34142888f0766))) (q (q (w 0x1dc413f8aab0f3a 0x117c23387e91906 0x269c41c845b08ca 0x1f54289859b0936) (w 0x169c1ef85270b1e 0x320e1a5893c9557 0x2f0c642c3470835 0xc84150879c990f)) (q (w 0x1cfc09e831f18a2 0x1fcc107852713de 0x27343f4833b138e 0x18143fd8c5f1006) (w 0xb6c287825c8c0b 0xf7c24d84dc98a3 0x13fc4b0835c9913 0x32362d4888e9917)))) (q (q (q (w 0x9fc1448b5b0f39 0x323e30287c30326 0x2272428ca5b10a1 0x262c46f82b30926) (w 0x242e293890a94b7 0x7bc28f8a5b1006 0x296e30287c307be 0xacc54e86451015)) (q (w 0x317424d87b1113a 0x227609383df03de 0x19142b1c6810ac5 0x22743104c918c82) (w 0x32440c381570f3a 0x201c0f783df024e 0x227630287c314b6 0x223a52dc02502c5))) (q (q (w 0x30d2648c52b0a52 0x1d6c4c2c307130a 0x1f0c0f78c7918ca 0x319644e87fb0c0a) (w 0x147429184870b9d 0x227464ac7fb1927 0x1e7413f8b5a992f 0x200c2d3872b147e)) (q (w 0x201c4e287b1192e 0x1f0c0f7819318ca 0x271c3f949c58c0a 0x271644e87fb138a) (w 0x2d6c61781e10f61 0x28fc13f82830516 0x242c2d3879d07b2 0x1fcc64b88030e56))))) (q (q (q (q (w 0x64c2d184471382 0x1f0c0f787d50a26 0x124c44e87fb0c0a 0x2d1418441e1938a) (w 0x1e9e42387a6938b 0x2c45fa8a3f908a 0x202a5a2c59b057e 0x1a1432283010566)) (q (w 0x7bc64787710e2e 0x24c2405c6050f86 0x116c499c5c51266 0xf3c5a2849309e2) (w 0x169c485880b0f62 0xfc464988030a4e 0x111c3f487f30b2a 0x4540f785a30892))) (q (q (w 0x4643ad8c79100e 0x1fec30287c303c2 0xf642b041e1913a 0x202e09388768c0b) (w 0x154638804700e1 0x1400580ed00c6 0x163403f821500f6 0x46c40787e907f6)) (q (w 0x6640c987fb18a6 0x14841be8379033a 0xc444e08493041e 0x1d6c05482670f3a) (w 0x200c13287b105c6 0x201c2f5830b18aa 0x2e28f852303c2 0x29e404083351415)))) (q (q (q (w 0x55c29382210e12 0x15640f88a10b26 0x19a435e88170fd2 0x1fcc112859f0cc6) (w 0x2a4401800b1796 0x1ec43ad8c5503fe 0x994171830b0f3a 0x270424985a104ce)) (q (w 0x78440385eb0566 0x202a005c51f0a46 0x17ac15989c10926 0x9fc00587c30a3e) (w 0x173c22d8807110a 0x18e64a85230a3a 0x1e7461182630f61 0x270424988511782))) (q (q (w 0xc1c33d80631006 0x17ac159812703de 0x1f0c28f8523100e 0x1e7203dc1e10016) (w 0xbcc08c82630e56 0x1ec3fd8c790eb6 0x6740cc80631006 0x148c0f088070bd6)) (q (w 0x2e00587c30a3e 0x18e0ab85970439 0x15640b683b106a1 0x1a44377899d06ca) (w 0x193402a86870c7a 0xa1414687e903c6 0x3134293890b1556 0xf7c62f88030e6a)))))) (q (q (q (q (q (w 0x7fc00585a10a26 0x99c3ce82650f62 0x26d43f4407b83c2 0x1684331882f00aa) (w 0x1e7413287b103fe 0x2c2d381e104ce 0x17ec00b8aac80ab 0x28c3f9864d0972)) (q (w 0x2ac4112816d02d2 0xbe402a8903048e 0xa3409d831d0566 0x200c39a827f050a) (w 0x1e0c03d87fb18be 0x1f54289819d0332 0x16742ec85a1041e 0x9943d881ff0016))) (q (q (w 0x1560f082670f3a 0x49c1848b770d05 0x173c22d8c5504fe 0x1f0c0f785230a3a) (w 0x214203dcc9500aa 0x1cfa03fc1ef18ba 0xf8c3ad84f30266 0x242c24984ab079e)) (q (w 0x1fec0f785a1168a 0x1e7413187b100fe 0x1f0c03d88031782 0x64e0f0800b00aa) (w 0x17d20cccc310ee1 0x20bc4748ab11652 0x233433d867f02da 0x116c511419d860e)))) (q (q (q (w 0x27ec25c83cf09de 0x67408a81190eb6 0x664141828b0c92 0x1fc3fd81930fe6) (w 0x167415f87190a82 0x149c3ce82630f62 0x1f542898bc10b1e 0x200c2d381e10b42)) (q (w 0x1f0c0f7800b00f6 0x126c1c0400b80aa 0x1ee100821c80ab 0x2d0203fc01d1649) (w 0x61a0c9c33b08c2 0x34a0cec15503ce 0x140a0f0c0a7010a 0x95a107c1590686))) (q (q (w 0x81c37d42f982ce 0x19240b685f486f3 0x16a422685c486fb 0x29c05782768703) (w 0x16ac14285c68a27 0x147e2a086488a3b 0x17d2290c27f0bad 0xe242b04523869e)) (q (w 0xb0c15c864c8d0f 0x2d4423876c8e57 0x2dc2fa473f893a 0x1e0e0b685fa8eb7) (w 0x21ba3cec33b1509 0x23c2fa47b18676 0x194c0aa864c8f87 0x1fa605780d28fab))))) (q (q (q (q (w 0x1fce1da83ab0abd 0x25723fdc4bf160d 0x1b142364803890e 0xb6c56d446d8ca2) (w 0x19463d987c50eba 0x60c0c381c702dd 0x11d42428ad28d8b 0x202e01a8182900f)) (q (w 0x171a428c2a31519 0x4ec3ab486f8b56 0x7bc0c24877825a 0xa3c0c482d0913b) (w 0x17cc2fd86730ce2 0x1e643fd87a0851f 0x19ba168c7490f3e 0x8220c5c2910316))) (q (q (w 0xd341b842098bf6 0xa1c0ad821a8523 0x19c61508a768cdf 0x1922339c28310dd) (w 0x52c0cf490b979e 0x96412d82d305b2 0x6c0c3495d8016 0x146c28c86fa8037)) (q (w 0xea41d88558936b 0xec42d683709383 0x1782505c56b0bc2 0x138a555c5af04da) (w 0x7342ae4adb8752 0x1e8a5a0c1e3030a 0x1dac1734b778552 0x1922173c00b05ba)))) (q (q (q (w 0x1a7a5e5c1e903c6 0x1efa626c46908c2 0xa1403d4c53890e 0xadc160864880f7) (w 0xdc431c816e856f 0x121c3fc4639869a 0x10c4018818298ab 0xe44343480b9016)) (q (w 0x9fc44c439188da 0x1fcc22683908d0f 0x226616e8a888723 0x317e0a6814b04ad) (w 0xd8a632c2dd0bd9 0x22643c74c71869e 0x237a63cc7a10f1a 0x2cc5574c8f8a92))) (q (q (w 0x206e005881a955f 0xb520cfc00b033d 0x2c37f42d58016 0x17fe00585fe8dff) (w 0x2412495c00b1255 0x2c4a649058016 0x252e005894a929b 0x27ca4f0c00b13c1)) (q (w 0x2c50349f38016 0x227e005889e940f 0x2962508c00b1421 0x2c14d4a598016) (w 0x26be00589ae8537 0x290a51ac00b1469 0x2c3ec4a438016 0x2600580088fb3))))))) (q (q (q (q (q (q (w 0x2862156c00b0559 0x2c4e14a198016 0x225e00588969387 0x3a547c00b151d) (w 0x2c009400f8016 0x1ee600587b88027 0x2d725afc00b16bd 0x2c5a34b5d8016)) (q (w 0x22ae00588aa968f 0x28da5c0c00b1701 0x2c3814a378016 0x76600581d88e07) (w 0x2e725d2c00b1749 0x2c5d14b9d8016 0x295e0058a569747 0xeea5d4c00b1751))) (q (q (w 0x2c61243bb8016 0x2e3e0058b8e984b 0x1bea005c00b1865 0x2b143d046fb840a) (w 0x1582562c7490f1e 0x78e2ac854503c6 0x1bf237dc5ab0df5 0x30412e4c338012)) (q (w 0x32560f785609927 0x19b264bc2bb0c99 0xb1c25645f98bf2 0x14ea336cc15111e) (w 0x3dc2ea83a3037e 0x2400986e89933 0x327600986a69937 0x326615785b11931)))) (q (q (q (w 0xd72564c12d1591 0x17e21d5c3af0756 0x3c61945ab8b56 0x2e8c3a44c338026) (w 0x3286178819e993f 0x1e32651c3990b9d 0xa242e64ca5811a 0x32a62bb821c994f)) (q (w 0x3276004800f1939 0xa0614082870c99 0x10c2143cca90b91 0x5241194cab869e) (w 0x2dc6554cad829a 0x32be29385069957 0x26fe0a589bf04b5 0x67a658c90510bd))) (q (q (w 0x3dc078804f01b6 0x4ec3a64cb3920a 0xb940cf4cb5825e 0x9ec43842e585d6) (w 0x262c1e584ce996f 0x11ec5694cb99512 0x13142668ad29977 0x32fe0df85d4997b)) (q (w 0x32de051820b196d 0x3102660c2f11299 0x872262c4c5099a 0x2afc12c4cc382b6) (w 0x21c605580a310e2 0x67a64dc00f1935 0xea41b84cc585a6 0x138c55c8c370a26))))) (q (q (q (q (w 0xc9c24d80cf0116 0x30de2c482569573 0x2c5e0a48b170f0d 0xee61518a150771) (w 0xcda50ac2d91989 0x30437a4337867a 0x22c13b433d8176 0x15042ef4cc5810a)) (q (w 0x12cc25e8c32998f 0x332e2a0855a9993 0xbac1728905197d 0xbae2c0858904be) (w 0xd722c4ca590635 0x2ae42154cbf8712 0xfc435e86d3102e 0x257451a4ab98b36))) (q (q (w 0x2b3a4aec20b12d6 0x26cc3b54acf8676 0x333e34e8410999b 0x13c206fc0df033d) (w 0x12fc3e785cf0732 0x2f2440b4cd18b62 0xd345d54cd38936 0xd2c21a4bab8766)) (q (w 0x335e2328a4e99ab 0x1be2625c5f51895 0x14ec4424cd98d0a 0x21d4644453b8742) (w 0x2c7412348759262 0x2ec62ca8bb0963b 0x316a66dccc506e1 0x12140094c5b8a5a)))) (q (q (q (w 0x229c2054cdd88ea 0x22cc2b989a4914f 0x149c2c8840b114e 0x337e66c8306934b) (w 0x1d24670c2e30bd9 0xecc3478c4699c7 0x339e154878e99cb 0x352674cb9d0e59)) (q (w 0x17c24bcc1f312f2 0xd3c4f645f18a9a 0x1dea675c59f1956 0xdc41a68ced93da) (w 0x33be1f88ceb198a 0x2c725a5cb4b01a9 0x217436c866b0a4a 0x205c4638c230d7e))) (q (q (w 0x2c762ca80b10b3e 0x2a2446f81db1849 0x1a541b24cf18b62 0x25e6091897899e7) (w 0x237a67ac5491209 0xcec4534cf78a8e 0x33e622585a2914f 0x338e249849d19c5)) (q (w 0x34a67dc34f1885 0x1a444ab4cfd8c4a 0x2ec06086a699ff 0x11a4230888e9a03) (w 0x269619d89a49a07 0x27120ddc1250375 0x3424e2c12303e6 0x12fc6054d058232)))))) (q (q (q (q (q (w 0x341e43b831a9817 0x17824bac97514f5 0x18241804d098ae6 0x312e3948c4a8c13) (w 0x1d3a56dcadb1319 0xe44a4474f83fe 0xad615a8c968073 0x198a64bc4871961)) (q (w 0xf6423646018c02 0x34160558d049963 0x33da685c9050ba5 0x123c65d4cf7899a) (w 0x174c32f85f69977 0x2184217845b0d7e 0x167c046859907e2 0x89426b86008bef))) (q (q (w 0x124c2f682b31066 0x16641f885b10bee 0x225a300c59f011a 0x20ce18d81d383a6) (w 0x16640ab833b1149 0x2f961548be4914b 0x1b6a686c1df030d 0x44a36dc16d069e)) (q (w 0x44e2a583cb079a 0x13721e6c83313e5 0x15ec4524833985a 0x166419d81571152) (w 0x2a22616c3f1114b 0xf2e2d885eb0796 0x343e2d184e90895 0x1e6443ac3f110e9)))) (q (q (q (w 0xab42748a8c9a23 0x17d45e54d138546 0x345e09280d49a2b 0x3466055811b161d) (w 0x7dc2da8ac1112d 0x2b0618e8a8f03ea 0x4dc3168d170e59 0x1e3405888170d7e)) (q (w 0x24fc27c84109a37 0x1af42bf865f10e6 0x205c2d286bf0d6e 0xfc405881ff0bee) (w 0x25d22bfc08d0b32 0xfc42cc808d0676 0x25d466289488bef 0x3444672859519d6))) (q (q (w 0x8f42fb878d0676 0x112c2d1826704ca 0x13541f88425080a 0x203409280d68bef) (w 0x30b2497c125125e 0x18d45e54975811a 0x2a3a616c6c5030e 0x4c450c831f052e)) (q (w 0x317c2c4413185b6 0xcde1928336852f 0x1e642c4c44b148d 0x4ec0408b7c99cb) (w 0x33ae09d8a1e96fb 0x1e34058869d13f1 0x344c2d14d118b2a 0x99c15189dd1a3b))))) (q (q (q (q (w 0x10146728b7d1a22 0x3472672c975084a 0x99467c4d1d84ce 0x1abc34a8a289a3f) (w 0x295c2ca84110e5a 0x344a690c7630676 0x2df469082a313ba 0x347c1f882650b46)) (q (w 0x10142fb897519ca 0x2a9c41e45f7884a 0x24fc32e862b1166 0xfc42cf857f02ae) (w 0x1c1a2bfc08d0b32 0x1acc357865f0dbe 0x116c5bb885e907b 0x2b74292883d081e))) (q (q (w 0x16643da85b102ae 0x2b7624e8d18954f 0x10142bf8d1f154d 0x13542fb83f1084a) (w 0x2c4300457f811a 0x1e841518be68c03 0x2b02553c5850b62 0x2b063b1874905c6)) (q (w 0x2b045bbc11b01a9 0x1afc3168d170e5a 0x1e846718d1b085e 0x167c11c83f104ce) (w 0x33e40408aa70162 0x15fc26a8425080a 0xab2553c2a90bee 0x1e2c3af8267025a)))) (q (q (q (w 0x16544304ac18f42 0x217c22d858919c6 0x16c426a8425080a 0x2a9c56e8ac10552) (w 0x2c42cf857f0bee 0x2a9e2288c3290c3 0xb74228812d1971 0x31e442f82650e06)) (q (w 0x16243d087630f1a 0xaa426a8425080a 0x15fe2bf85f710c2 0x1e2c3ff8d1d0f41) (w 0x16c45f287988e07 0x2a3468782ac90c3 0x218413382a313ba 0x17dc21284050e06))) (q (q (w 0x1e32156c9750afe 0x1c1a2bfc26704ca 0x21d22dfc21b0b7e 0x2b2452d45f788b6) (w 0x175c50f85b5037a 0x2b7c157889512b6 0x18b468b80810bee 0x1e3c24d88170d7e)) (q (w 0x17de2cd82ad12ea 0x287c0b1812f0049 0x256c2da85d7037a 0x1efc62988bd004b) (w 0x1e3c56f82af0102 0x17de2fb82ad12ea 0x17dc1f8869d13c9 0x1654358840e8bef)))))))))) (q (q (q (q (q (w 0x5440de85d708b6 0x2040b3829b1276 0x17fc12d8a3905ca 0x1d34131820b12f6) (w 0x28c05880ab0f46 0x1e3c3b583f10bee 0xbca0dec2ad12ea 0x6340c885f799ee)) (q (w 0x1e3c3b58a370a76 0x1e3c15782ad12ea 0x306465d83cb12ea 0xab40de87c70b62) (w 0x116c34e840e8bff 0x16542d883f1112a 0x1f1c4ba878f0bfe 0x32da2ffc2ad037a))) (q (q (w 0x17fc05887a304c6 0x25d43c781bd0f8e 0x29ac4ac41bd855a 0x205c45786be855b) (w 0x2c6a2ffc49b0b36 0x126c40b86bd0e46 0x347c3d7469d8b36 0x109420286010d63)) (q (w 0x1f0434e880509aa 0x16243cd4601837a 0x1f0421284050c02 0x2ec22c4c4d5037a) (w 0x2c435846018676 0x6f43e08425080a 0x18022c4c58909aa 0x23428c851507e2)))) (q (q (q (w 0x20462a83b88d3b 0x14541f882670c02 0x1a743cd43b98a32 0x6f43e085890772) (w 0xee632b80d2837b 0x70a2c4c661048d 0x1b3426e41c382ca 0x77c0b381808c03)) (q (w 0x2f5a0c0c31704ba 0x1a7652c82a71036 0x174a358c2db18bd 0x11ec2ea470788f6) (w 0xba465048618b66 0x2566243885e85d3 0x156a51cccf5171d 0x4140774a598dde))) (q (q (w 0x262c46f84cf021a 0x296e2a48b8e820b 0x1f3a158c2b11471 0x48c5964a2b9456) (w 0x2ca435684109473 0x198448143438686 0x2b0615d816912c6 0x2b2631e86b71015)) (q (w 0x18b43668b111895 0x1acc43980af014e 0x2b761f8840f1302 0x174a262c4c5160d) (w 0x2a241e583a1154e 0x31b418482b304fe 0x5f2553c1270b62 0x18dc39581a902de))))) (q (q (q (q (w 0xc1c18485fb0586 0x17fc3418643015e 0x2ae462e80850116 0x126c0de81ef024e) (w 0x17fe09389c882fb 0x14f444286871315 0x49c4b946878a4a 0x173c1cc87ce910b)) (q (w 0xecc29f89f08733 0x794140497387a6 0xcac3438c9483cb 0x1acc35786850de6) (w 0x16544fc468783de 0x6f41ef868713e3 0x341416849f98f42 0x18b40de85bd1a22))) (q (q (w 0x25d44fc89f10d66 0x24142a4810485a3 0x1f3c1b983770746 0x24c422d885d0ba6) (w 0x1d8c2de84250d0e 0xf7c26a87a10b62 0x188a082c3f1037a 0x30d4159878d1846)) (q (w 0x1d24249898b171e 0x6344f18c8f0a92 0x1e643b181bd192e 0x1e841688081020a) (w 0x1cac2aa410592ea 0x30ec64a85410a56 0x194c42986f30d9a 0x117435486af10e6)))) (w 0x1e6c43a89f108c6 0x7bc4b9859b0f22 0xb460de83df0936 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(4,119860593524869),(5,1013429776952729733),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(13,162730942308357),(15,7674638256168252850309),(18,626473528275608982026374783124),(28,2150175606465360032561456377667590),(29,117661570228361),(31,1148519072331612335),(33,999917878962176135),(34,999917878961823879),(42,12618144956902162350135),(43,82209907429036953788620807),(48,77077212287142677800280218),(49,169328817643570),(54,7674638250120938897544),(61,11363757363134139375652),(63,25389988159855548839403526),(92,212945636025492529259076435972),(111,783720904035360915),(114,1337632868252008484),(125,14429888609),(127,8228238752157246062732),(130,1139509670227664981),(132,8228238736213790589068),(135,68010268423848631332905102),(137,628945780912511991452450152598),(143,1585320401456848913),(152,76471679362600694810140817),(159,14093884498193632993367),(160,9335065929974206136480),(161,102763306875732796166021140),(162,1013430876934627488),(163,15906472113),(175,101167217877125),(176,12081004709),(177,11544076420),(178,12080947332),(183,1324087980348203014),(188,100067236438150),(190,626436047184321824199994261525),(192,6004071144966971838504045521322020),(197,37480611406061045989883948),(201,1531292600568078421),(204,4612235493320216248368),(206,19864756269),(207,102266259734690),(209,1711563579859542061),(210,4612208486566060204064),(213,126035128903311656718057517),(215,130870204740245898366582796),(219,972894631594852373),(221,193520556802065),(222,139094060081216),(223,1067474069577007252),(224,522476936980119620),(225,71333560143779537659986052),(228,93696104699460627078701094),(233,9335043398231032996002),(236,77077212183564285625335970),(238,71937838568131166416920721),(240,153937467056147),(241,13578452024990328553550),(242,14905446628856040955953),(260,163425616602537183589726994436),(263,1603345245595672581),(266,837769598330101906),(269,1387141674136010772),(273,210563725131824),(274,1396163717401862197),(286,1491011),(289,1396149973036613654),(293,963872030854742070),(314,9372081034553890111669),(315,1842008532686258180),(317,1148524020133961878),(320,14905446628856040955950),(323,940927521757207821935511511076),(327,171513280357348424658407929240439591321604),(328,123314344715807602564980802),(331,76471679389622843739586720),(333,1139514621721690274),(335,436900846270414870),(342,1130506872710922381),(344,1148557005885464738),(346,14905446628856175190060),(347,14610298723676822274079),(360,626452066226194969132360171540),(362,869299742987010207),(370,860288145685758111),(371,1148522920622260288),(372,1148522919883980959),(373,42041440018426925176632528130572206228),(378,107606942254149055151636500),(380,855785096552529959),(386,15975173135897138167840),(393,1860038328989442086),(401,80273342496835),(405,202317522141249),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(411,32039855016569794759639046),(414,8264965591174996852832),(416,114860497212373625362620493),(417,4280027476152140595205),(419,13691822212),(420,14228693124),(424,1468220762757849094),(428,117661570228358),(431,38387453493361538668937248),(432,11437661434119002185778),(440,15053020595190753755202),(442,923326993851793540),(444,1022575349041176426090307444755),(445,932334193106534532),(446,2150098843603716468584701136879620),(447,986377388634980484),(448,14020088509751603486811),(449,119860593524899),(451,229253879308365),(453,195720855248964),(455,15237542063728671211542),(456,911161349525590077253867814960),(457,1207024626471903236),(460,139104999932113),(461,139101979844796),(462,1387172460461703188),(464,140204712763580),(469,180326282944580),(473,227057674674255),(476,20736819220),(477,7121289991448763318417),(483,139654017376430),(485,140204712779966),(486,626464157919771214052750278816),(496,202326179414096),(518,1531274456545656852),(521,1842030525603495980),(534,1540282755446259734),(537,423386198426517526),(556,1148538865957093535),(566,307041169819187842248950251586),(594,12618104421206981230623),(596,122407650373614628820762655),(598,2555846082366163931527589801771038),(609,38385793119740276307787798),(610,77078356061852385919885408),(621,1603350194606063684),(649,1842020080779714564),(654,14020088509751603191861),(655,14610393324560650289196),(656,139104060407869),(657,14647106646730057334788),(665,229256563695693),(667,16913375436),(668,16913375404),(669,140204712624300),(674,1648386740299874350),(679,139654017433774),(689,1069708344765357596076270813216),(692,1396180210076278806),(693,1720444884026638398),(703,106115287662644),(708,10957897438628055236630),(725,309522188201296226113074610220),(733,1144052860663316666),(735,107605762279583057193500692),(753,38387453479834795660148768),(754,2695489),(760,9408965499558397722799),(761,1769950938648330244),(762,1787965337157812228),(763,631425892231451408153907216558),(764,32038895677780574549164076),(765,1823994134176776196),(766,1878060424416108612),(767,436900846270685204),(768,1873550777609060432),(769,563003285440045109),(770,202317387898928),(771,11400650838089163833364),(772,3984857043629741932592),(773,15237542059880044871702),(776,3318029),(779,3481873),(780,3514641),(781,3547409),(782,972895731106177159),(783,3318037),(784,12147499094),(787,3449113),(789,3514649),(790,3547417),(792,3318049),(794,3252519),(796,17614096576439003012277370320161398790),(799,2892073),(800,3481897),(802,3547433),(803,14352044320389790793794),(804,1783483730447679532),(805,14499618272979467206722),(806,1819512527466643500),(807,1013430876867567764),(808,76169005032684438986080286),(809,14942340130748496445506),(811,2531609),(812,27917549588),(815,3547445),(816,2548009),(818,3137847),(821,3547447),(822,144295676237479092629783422816950273032236),(823,1387144422915153940),(824,8117436688327502987412),(825,14020088509751603241019),(826,311992928795602618697247981598),(828,8265123243004035244118),(834,3547457),(835,1535867677645078593),(837,1585320401323089951),(841,3023177),(842,3481929),(843,3514697),(845,126035018231867610875183154),(846,1148557006153949346),(847,14610298737421724516418),(848,80273342496875),(849,954843394345042004),(850,864771401797632064),(851,1134987379439861884),(853,19931594774),(854,2793769),(856,869295895434518687),(858,2810177),(860,3449175),(862,3514711),(864,262472305979671137239970709570),(866,1333227121535123462),(867,23891435597),(868,1143994578694602878),(873,3514721),(874,963850593599782998),(877,3210102794234831749127),(878,3449189),(879,3481957),(884,819735405523927094),(889,3481969),(890,1008886589873487968),(893,1022576255735541137062188507191),(894,810728206269186100),(895,855785096552480918),(896,292766964685094950),(897,9372085506261505540148),(898,1265575274214080580),(899,139104999923900),(900,195720318058549),(902,3121473),(903,229252738285621),(908,4686036009554215944240),(909,1941645),(916,1585320400853245984),(917,14905541226988472623148),(921,104465887043719),(922,8389099573),(927,103374594995273491332653087),(930,4353679326865300684822),(935,93696437024588977114882070),(936,711649014467035166),(941,119989097627488584571437060),(944,972894631594336349),(946,990910679572062229),(947,7121280982050014674960),(948,1139529467276435661),(950,11437373174605322534943),(952,208915598884924),(953,1013422626436186257),(955,193520556818464),(957,1540278906820018231),(959,15237582613718174720038),(961,14942159967519330418692),(962,14021128846213328175164),(964,1711563579859804237),(969,14020088513050674995245),(974,15385431335370928914517),(978,999919528296767638),(979,948365437604033328960510550038),(984,1603345244723240996),(988,1148541615004549255),(993,119989023840511190087385094),(997,1139548160584810669),(999,139104999932108),(1001,1139531666501050516),(1002,262470492037476332793191841829),(1003,1139534415280119956),(1004,77075810226508334890238102),(1006,202318528651281),(1008,77078356052838589796892830),(1012,153937466523655),(1017,202316515500080),(1021,1148557008301383839),(1025,1139534412930908308),(1027,1013431426019229760),(1029,103374078581015020780683271),(1030,2892057),(1031,37782510954692559136620566),(1032,15385733114479583600708),(1033,14093884498194169839678),(1034,14093884498192558907423),(1035,12618104422856248696854),(1036,22012362819),(1037,1148524020670759074),(1038,1720444882952806462),(1039,3416421),(1040,3023205),(1041,108313439240333),(1042,1387155418501275701),(1043,9408812373322977894598),(1044,3383639),(1045,2810185),(1046,1481735960290443286),(1047,3383607),(1048,279253416017133590),(1049,3579091739247865643088),(1050,14093884498192760234015),(1051,3416445),(1052,309521886338974382107604516944),(1053,309521886338974382107604516896),(1054,187473980727316),(1055,140203706269907),(1056,10367601645863683399702),(1057,4353854987594686005270),(1058,12655038443398636167190),(1059,1540282755446104086),(1060,983027758704023976657954193412),(1061,11437512784544503603222),(1062,175926223028284),(1063,140204713017564),(1064,1139531664957309109),(1065,3383679),(1066,3137917),(1067,572004987136565279),(1068,3121521),(1069,37783433390989184003178576),(1070,8707854093673433104436),(1071,140204712886460),(1072,139104060399804),(1073,14020088509751603462235),(1074,13540387581146570522690),(1075,1265564827913945120),(1076,292183169190877664491052728342),(1077,314473646569853338256736239648),(1078,792336940066679315466660741152),(1079,14020088509751603200059),(1080,455617249380875702074320797719),(1081,3416405),(1083,106113677393950),(1084,1445708813008764960),(1085,1391648023146627120),(1086,3449173),(1087,1013428127752511638),(1088,115465033918161135642271766),(1089,1144014365272825887),(1090,53331012100116),(1091,14093884496543291547703),(1092,122060220833942),(1093,26296534932603932728795168),(1094,7464798320405253933118329161383968),(1095,262470492037476332793191841836),(1096,103366442524819),(1097,959370087072440467),(1098,139104999932085),(1099,9335043396581027332258),(1100,1148557008100139191),(1101,1139529467275935891),(1102,19864756262),(1103,105015844151461),(1104,3416373),(1105,2793781),(1106,46734747541524),(1107,4280131067742616461394),(1108,35062464713513746005524500),(1109,7121271974299998347409),(1110,1139511873076895892),(1111,29058400278),(1112,38388006850631808615448607),(1113,3514709),(1114,25692699239112873404039188),(1115,477901076967092444546320302204),(1116,14093884494344469831742),(1117,67103352950426848959185046),(1118,139104999973045),(1119,945889557857612051978509598742),(1120,619038331700000171400061141126),(1121,1603345245595672612),(1122,118761551470739),(1123,314472436758544967143413702678),(1124,2531625),(1125,163284725137456),(1126,292768063861080096),(1127,972895729025867926),(1128,972894631594852445),(1129,3137879),(1130,11806488200064138477599),(1131,3449161),(1132,436900846270709792),(1133,53332488536096),(1134,436900846270726176),(1135,140204713033950),(1136,38387896201690914952200230),(1137,28253487174),(1138,262468981064678267941168398340),(1139,950360688592978068),(1140,3449129),(1141,3023145),(1142,486432743442661412),(1143,959382182505381981),(1144,1932097572764778528),(1145,309521886338974382107604418637),(1146,11363716799950899028004),(1147,114861087508183985141809188),(1148,100617461989524),(1149,12618144956902162448454),(1150,4280059003001081823300),(1151,11437553318590417354790),(1152,11806488200064608370720),(1153,11437512784544503603238),(1154,139100905914530),(1155,950363987329343638),(1156,162731278073894),(1157,32038674285319895036256262),(1158,1139511873076895877),(1159,626461136084909589234153734276),(1160,38388006895662307465281567),(1161,37783433354950489835978772),(1162,12617996332616766767159),(1163,287221736446443471758726299680),(1164,287227781186231020394604019744),(1165,193520556802080),(1166,175926223028256),(1167,1148555905367113890),(1168,309521886338974364513270726688),(1169,59380137754641),(1170,130857051930663),(1171,2695465),(1172,1878069770600489028),(1173,869295894964748447),(1174,18791718944),(1175,53332622344209),(1176,186923151433810),(1177,37783433390988083417751634),(1178,869298094524981415),(1179,869298093920936096),(1180,126035128930346450769559629),(1181,846777897297813668),(1182,22012502086),(1183,1387155418165714980),(1184,1148524020201087151),(1185,9335065929974743187652),(1186,4612222006162847604756),(1187,15200680126069894455316),(1188,123314344747336099095494722),(1189,869298644079460514),(1190,103915996954786),(1191,1715907196182986784),(1192,11843372709053876371516),(1193,3023201),(1194,3984933619668022067232),(1195,180325611864134),(1196,140204712927420),(1197,9335043396581295685780),(1198,76773578771606326192816276),(1199,20736901140),(1200,2924873),(1201,162732083421222),(1202,2924841),(1203,103367511432038389123571731),(1204,103366375415941),(1205,828761849185280148),(1206,16980287669),(1207,4685855830930679398431),(1208,22079078422),(1209,69824827482160),(1210,5839167541),(1211,103366375415972),(1212,35738288832529),(1213,104465887043734),(1214,1148557009039925461),(1215,1950105371452784676),(1216,35062243352584859074871316),(1217,153935319138311),(1218,3210026236889323012127),(1219,2398346971950310670356),(1220,2398355979149565411348),(1221,140204713033918),(1222,12618144956902162473030),(1223,10367592616121956859924),(1224,4279883343371073486868),(1225,8117414156583256072332),(1226,12618104419006816870422),(1227,21542207510),(1228,292766964349403158),(1229,153935184920581),(1230,19864657958),(1231,29319919505397767626555414),(1232,1711436586065756252),(1233,14020088513050674896941),(1234,68725651447890),(1235,4686022498755199877167),(1236,14497095863),(1237,4612172457770383720508),(1238,4280131067739663286308),(1239,9408839372378203242655),(1240,1603345246266482724),(1241,106115221594275),(1242,15237542093418975084594),(1243,7932964725840985636894),(1244,26390829465620),(1245,1067474070583640212),(1246,67103352927916547201744948),(1247,7896035226496384917662),(1248,202317387915335),(1249,77076142290422957662797969),(1250,35738154598417),(1251,15101255864),(1252,436900846270414868),(1253,14093884498192089202719),(1254,15101239480),(1255,117658348609669),(1256,77077359820568918949675170),(1257,8818412966427202158736),(1258,572025877857533988),(1259,8302007728900404797638),(1260,1013430327178879174),(1261,972895730301067411),(1262,103366442524835),(1263,815249400095998013),(1264,106115557081250),(1266,186922681647124),(1267,103366643876021),(1268,1589821251701473300),(1269,114912656941200),(1270,23018913860),(1271,7248314385),(1272,186922815889428),(1273,7121271975400449523872),(1274,7969952822025031950483),(1275,1531287650685304852),(1277,8302007728900270194847),(1278,1013428677374484640),(1279,1013430327178879136),(1280,19864657968),(1281,124252263604263),(1282,9408965483613935558834),(1283,58337533813964226061156497),(1284,65289927304998759641268374),(1285,67798375979971741657494453086925111358),(1286,9261134820897629528224),(1287,1130504673687797908),(1288,7121289990347775271057),(1289,869295895300309140),(1290,869299743725289634),(1291,855785096552530095),(1292,58337607600940520094040209),(1293,9408708773487305965734),(1294,1013431976379195542),(1295,1139531664621568148),(1296,563003284097826848),(1297,38388006981259840262373424),(1298,1148548760152293542),(1299,22013321296),(1300,22012264465),(1301,76473782530138971586625696),(1302,9408852906269715513494),(1303,828762948696719495),(1304,139647641436209),(1305,14093884496542821785631),(1306,628931575185540759222739976340),(1307,1148557005482795170),(1308,292760366474231825),(1309,9408852906269715611798),(1310,4280027476153617383444),(1311,948300457841229042642370093078),(1312,115461676930526082587607102),(1313,77075810226509984157679766),(1314,22012403792),(1315,14497095861),(1316,140202632265895),(1317,138548129792049),(1318,116557896908849),(1319,572025878327517269),(1320,11363716796102272516101),(1321,828762948696924319),(1322,100617461858341),(1323,76472859994754360032903313),(1324,228705801437232),(1325,9408978988914655461538),(1326,522468140014780496),(1327,140204511314087),(1328,105562780467249),(1329,140204511576263),(1330,1148548761762971814),(1331,11438129865658947002390),(1332,6288012497296733535484001439195157),(1333,1351821),(1334,193520556802113),(1335,972895731105456151),(1336,1441255788969852960),(1337,846777897163571333),(1338,990895283188793492),(1339,8117414170329366134932),(1340,1878069771338743844),(1341,22012502084),(1342,22012502101),(1343,572025878663118940),(1344,414377899525931028),(1345,950362887616233620),(1346,126037453499358649667723332),(1347,14430150840),(1348,140204712902846),(1349,15906152580),(1350,1139531664621764789),(1351,869296994543485073),(1352,1787965339640979460),(1353,15053020599039849799746),(1354,11437512780695877107719),(1355,76472675504793973989474449),(1356,1130522268155822230),(1357,1950093276959080480),(1358,130568674428267821642678304),(1359,175926223011872),(1360,24696938544),(1361,522468140149022800),(1362,869294794445602832),(1363,792358703498507011105963278384),(1364,287231409033736142291944603668),(1365,14093884494344268259387),(1366,8191327264454925795460),(1367,11437512798288868728851),(1368,1396180759832092691),(1369,7121271975400583717014),(1370,968380035039142047),(1371,15385255657595623587908),(1373,1148557007630352543),(1374,14093884498194169970782),(1375,869299739899117598),(1376,531460493849042991),(1377,53332622876704),(1378,76472749255711228795715614),(1379,1148557007630377119),(1380,15348222541916635693063),(1381,13691822245),(1382,990910679573217461),(1383,68725181521937),(1384,8117540287063797440645),(1385,981897982156210240),(1386,8117490733720645304465),(1387,1144034165945630846),(1388,1148524020469465247),(1389,7140254969859233053838438837116960),(1390,19275956114488350238342531019843043348),(1391,16980336821),(1392,14497013941),(1393,106113676853264),(1394,11437512784544503578655),(1395,138546250383427),(1396,12987070831176964505632),(1397,1711506404651393084),(1398,208915733127228),(1399,14020660519682112651324),(1400,8117526774614171492512),(1401,1711436585663029340),(1402,14020088509750529499195),(1403,195721459155021),(1404,27649114134),(1405,1148555359906291871),(1406,18791702560),(1407,12544200348022021038103),(1408,628931877564538085322099245072),(1409,1603345246266236933),(1410,950362887616102541),(1412,195720855248932),(1413,3615868112362147184660),(1414,114861087508183985142071364),(1415,35666780058377317022613524),(1416,153937332404229),(1417,1139516820879220884),(1418,1148557007630229663),(1419,869295345544487036),(1420,139102986404019),(1421,1720444884563615838),(1422,36557421024851386515182568804874379316),(1423,959367338091905157),(1424,945892580172179116144766607392),(1425,180326417162310),(1426,25389877416324768745963524),(1427,544758000333941088814342766726),(1428,19864616965),(1429,963857187447693335),(1430,26390695247892),(1431,8043649713130834190482),(1432,990909030104334517),(1433,990910129817288885),(1434,7932955736241568268447),(1435,23689691158),(1436,436900847075721238),(1437,1819512527936503857),(1438,981902380337037398),(1439,119688342092277903713206338),(1440,1657487397841666095),(1441,2398355985746635178004),(1442,4686035996358532931639),(1443,7859141737249454276770),(1444,360325357276233759),(1445,43985028775958),(1446,117110941868213),(1447,1715935236951130180),(1448,28789964822),(1449,11474446839726003904543),(1450,972894631594459268),(1451,11437512783995016241190),(1452,153937466810388),(1453,103366375415980),(1454,119860593524933),(1455,8043753310768959438996),(1456,1837515932202229766),(1457,123709488111797),(1458,22884696132),(1459,8228216247351033626654),(1460,120960709206164),(1461,999917878962176071),(1462,26390829465622),(1463,55617340012280391693369376),(1464,1148557008368713906),(1465,15906414724),(1466,1765458338164301830),(1467,153938137702422),(1468,139654017458350),(1469,1148538315999994054),(1471,114852565098911132446892085),(1472,4564077015301645584507787325751447),(1473,193520556818449),(1474,12618126954048994861078),(1475,4058720595962860273696),(1476,13221855397),(1477,6789217068525278101636),(1478,828761849185075332),(1480,12986944724889504325663),(1481,1148555358832550047),(1482,15237542081323005001750),(1483,972895731307823254),(1484,529893954154155098527631556742),(1485,828762948696793223),(1486,869295894025199761),(1487,140204712829121),(1488,56826890406610085869815128988211232772),(1489,9408839382824369012895),(1490,477902286077402023408285507729),(1491,8191322747112879743135),(1492,58337718299419912026103985),(1493,69824827490383),(1494,123709353894069),(1495,1139540463198052540),(1497,7969961830873688367239),(1498,186923151433748),(1499,37783285731457754636484630),(1500,12618104422856248672275),(1501,563003285909569568),(1502,18791800854),(1503,169876694155284),(1504,8389140533),(1505,990910679573217413),(1506,238046415077396),(1507,1261061226339942420),(1508,103670074941846170930438166),(1509,217710416314417),(1510,1148548761964372158),(1511,1787958741967364102),(1512,139104060408001),(1513,139104999932097),(1514,1144031963700273247),(1516,140204712517791),(1517,1139510223473770644),(1518,27917680676),(1519,140204511576271),(1520,8302034751047723122833),(1521,972895731106570390),(1522,139104999973057),(1523,869298094323679380),(1524,1139528917520588948),(1525,11437553347727475515423),(1526,972894631594926228),(1527,115465033918165533218758687),(1528,1148536666665402575),(1529,1441187619047473169),(1530,14093884498192558989367),(1531,1139548160517742780),(1532,981901280825409620),(1533,229254349103186),(1534,202315508604967),(1535,139102986657996),(1536,1013431976446238880),(1537,122060220833927),(1538,107599010185726956354961469),(1539,12138489073091173990455),(1540,139654017433777),(1541,1148541614803320991),(1542,1139548158973935725),(1543,1130525566757953671),(1544,1139534415213011140),(1545,990910679572709523),(1546,2576128490155799620174094440783916),(1547,1878170376652365844),(1549,1013428126544740532),(1550,959367887847833764),(1551,117110270763172),(1552,12876304794493026664514),(1553,1860038328989499447),(1554,9335178522162974015650),(1555,139104060465345),(1556,14093884494345342246999),(1557,2398355982998258843670),(1558,10920949905086017208326),(1559,2576128491667288936085707345477676),(1560,1715907196317302832),(1561,981897982156111924),(1562,153937466892319),(1563,1022421581367271590),(1564,262463237744553761983627837444),(1565,202317522280496),(1566,287231408923033159851550441492),(1567,14093884489946423287870),(1568,1008926177124515936),(1569,262470492037476332790507159556),(1570,122113314174702019414515744),(1571,1477234009930588228),(1572,999917878961954963),(1574,119688268305299409180672066),(1575,3137833),(1576,7342673437231836029078),(1578,139103052849248),(1579,153933708443665),(1580,153937332576278),(1581,309517956961044677848063229998),(1582,4685909891719199383600),(1583,104465954168995),(1584,38386973832966430800666646),(1585,32989040255024),(1586,1148555358832697527),(1587,990910679707459717),(1588,9335065929974877429893),(1589,1603345245595476013),(1590,1441205211435089968),(1591,990910679573102773),(1592,180325745983495),(1593,14020088509751603454037),(1594,1652879341253935148),(1595,96716463884617087231197205),(1597,38387748699815162914807863),(1598,1328598175166021636),(1599,22012362757),(1600,573104129866300974307297604586092861423682),(1601,22013337697),(1602,8117540287063797629060),(1603,990910679573217484),(1604,1585336894333091927),(1605,4280131067741811032132),(1606,2535605765745535260714062871642156),(1608,32947139699609123282173998),(1609,7010591510957521100935),(1610,202317387923521),(1612,9408979009256023130260),(1613,981897982156128310),(1614,1135026966690889852),(1615,631416522539804525867991203870),(1617,1139548159443869901),(1618,819754093932625941),(1619,114852565071885135562416181),(1620,11363748355934951743524),(1621,12618104419007622209543),(1622,101167217795220),(1623,1603350194605817892),(1624,307041169819187842249151594562),(1625,626464157218677832465725423761),(1626,123705863176222),(1628,77078356061860084581908638),(1630,9408843892471847182400),(1631,1477231810236170308),(1632,9408699769036695945375),(1633,11363716799950764785709),(1634,1842018981268070406),(1635,14093884496544902135855),(1636,8302039248048468779060),(1637,1657394489108856879),(1638,101167217795136),(1639,4280027476153482788884),(1640,9408979012007419445407),(1641,314472436869225431585872338966),(1642,103370499912668569754288150),(1643,572025878663061589),(1644,3023169),(1645,262470492295739762522475110406),(1646,123709890871443),(1647,1661864000788758560),(1648,1148555358832697503),(1651,1139514621653680180),(1652,58337460008961986833842192),(1653,9335065932172424085652),(1654,391858252256149559),(1655,2150158273491421298809565157449749),(1656,1148557008100360354),(1657,28521922630),(1659,140204712779935),(1661,2150158273491163044394182490865668),(1662,27917467668),(1663,228704123486278),(1664,9297983259302731743356),(1665,2535563671855448907461402672087084),(1666,1261055728781877268),(1667,7121298999747529146398),(1668,14093884494344604074046),(1669,1139548159443583138),(1670,19865673764),(1673,76472860102845698959384738),(1674,32038969451241120420904964),(1675,153938137628689),(1679,1008923978503823543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561419,get4 s1561419 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561419 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c1d1c92714f5 0x1e6c0be82d088bb 0x1cac50542d18f22 0x17ec214851307b2) (w 0x29141b1819d03c2 0x7bc1f88343199e 0xcec63885950b36 0x1914429869503c3)) (q (w 0x1acc35486af0c5a 0x6f43c8879b13e2 0x33c40b434392ea 0x20a437b83090722) (w 0x1a6434786970d0a 0x16540f78a451546 0x1e3415f8b1c88c7 0x30240e8851105d6))) (q (q (w 0x424035806f0076 0x332425e805d00a2 0xf8c278872d0926 0x9fc4828463079e) (w 0x16f4212812f143e 0x17643c8879b0ec6 0xcec04081bd0b36 0x30d201dc799090e)) (q (w 0x1d2425580ab1082 0xb442cd81bd0076 0xee08289750686 0xaf41608bcf056d) (w 0x42643c8308820b 0x22142ff8429130d 0xade1ef81ef024e 0x612160c547107d)))) (q (q (q (w 0x21ec10f42d18c8a 0x1b6a175c1ff057e 0x110c6344343816e 0x186266806088c7) (w 0x2aba2aac59b1851 0x16743a746db8b3e 0x210619488e48e9f 0x129243ac30d1751)) (q (w 0x165c52844a587ee 0x83e2ca820e90f3 0x64a43dc5931345 0x5344df41938b2a) (w 0x25d62c78cae91cb 0x329a4c3c59316fd 0x163c4d049a38b26 0x26fe2cf8caa9343))) (q (q (w 0x13124f1c4a1023d 0x164c0d544c58ff6 0x1fee2ca8aa28357 0x2fba49cc5911271) (w 0x151c08949f98b36 0x294628a8c5a8227 0x22da551c5151921 0x32b451a48b7962e)) (q (w 0x22a62ca88a8946b 0x2462557c3f71879 0x8e443849198b32 0x2ae61e98baa90e3) (w 0x282a31cc34f0c71 0x166c4634a0b864e 0xe465508390918f 0x2242147c26d051d))))) (q (q (q (q (w 0xc5454b07855e 0x16142ea858b164e 0x27411b848d0462 0x98443a45d5855e) (w 0x2a2e2ce8c7a90eb 0x21c258bc59b19a5 0xc9c31c48718bb2 0x282e58d8a0a8c73)) (q (w 0x1ccc12d80c105ed 0x2d6c364818d02ee 0x243410589e7146e 0x98c15789dd160e) (w 0x277656e8aa885ef 0xec0de82fb05ed 0x1ebc2ca89dc85ef 0x26024eec23d07e2))) (q (q (w 0x49c4ee80b10b2a 0x2d624eec1bd07e2 0x165420886b30c5a 0x1ed456ec3f10676) (w 0x27764ee87ac960f 0xfc45ac8bfb0c49 0x22f444a845b13ba 0xec17b8b070b62)) (q (w 0xabc2438a8c85ef 0x2c1e226846c93bb 0x78258ec87313c9 0x191442986951636) (w 0x1abc19384290c5a 0x333c51e86b30d52 0xfc419d859513ca 0x78617b81bd0b36)))) (q (q (q (w 0xc8217bc12301ad 0x97a0a3c5d1028e 0x59c4364a3d8b0a 0x2c9e305862290db) (w 0xd345becc750a89 0x1ed43d7817c96ff 0x98c456417d847a 0x1b5c53648ad8102)) (q (w 0x3545a5862d0812 0x49c0be80b107be 0x1fea0bec8ad037a 0xcec22d8cef07b2) (w 0xabc3fc8081152e 0x1d5c251873b0256 0x2c442b88c712f2 0x5f43ff87ad057e))) (q (q (w 0x6f401d88ad047a 0x1e0c140417d83c2 0x24c23c1cac112c6 0x225422d83df0d0e) (w 0xec0de85b107e2 0xe8c0c3468782fa 0x133417885f090af 0x17c635a830685e3)) (q (w 0x6340c885f70795 0x2b7c1d0853b1882 0x1a1c3be8a37055e 0x6f417d817d0076) (w 0xabc56f802482fb 0x7840408487117a 0xbca012c03b02fa 0x3424281403b84e2)))))) (q (q (q (q (q (w 0x18f431d881f10a6 0x3dc1568bf682fb 0x6f615784871376 0x19ea0f0caa309fd) (w 0x322a156cc6d1846 0x19ac3a745f78676 0x11cc25984ee8d0f 0x1e640ab89908d6b)) (q (w 0x228440f85be912b 0x2efc11045bf82ae 0x305a101c203014e 0x55c59648ad9142) (w 0x29624c8c1ef12c7 0x121c2df49bb915a 0x55c3f281870c7a 0x17846638c2e946f))) (q (q (w 0x14a42bb820105fa 0x214c33782210436 0x18f431d88a1115a 0x49c4c8421b830e) (w 0x1e842d8888c8cdf 0x18b424d86f30dae 0x35c2ff827f0c52 0x19bc0f783df056e)) (q (w 0x166c10d42b7824e 0x7bc3fc87d10ffe 0x2f7210dc1570b2e 0x264410d847f0b7e) (w 0xe8210dc15703de 0x1d5c5ec84c5120a 0x28ac4be44c58efa 0x464262844908fe)))) (q (q (q (w 0x86c2d88991022a 0x86e0f78025146e 0x13163418a7110bd 0x1bf210dc2b70435) (w 0x28f45e180c10176 0x9fc3a485d30b06 0xc1c18482b3058a 0x35c0b3862b0d06)) (q (w 0x332205dc1ef1372 0x13d427787490ed2 0x25f623f81150232 0x2ec31584c50f41) (w 0x112423f897d01ae 0x86c3ca879903de 0x2cb205dc025056e 0x7bc4e687ad024e))) (q (q (w 0x1e343d4826902ae 0x2ee17d80250176 0x31f210dc0951135 0x29ec36280a7067e) (w 0x18f434887e901a6 0x347c3d442b78c4a 0x12342df82b6898b 0x943dd87b702ae)) (q (w 0x1a4440c82b69137 0x55c1ef848d0b7e 0x94212889b098a 0x127456242b789aa) (w 0x1cb244dc4930936 0x46c09287490262 0x9941ef889b1392 0xadc3b1878d0f1e))))) (q (q (q (q (w 0x9944e641318176 0x17cc1e78c7e856f 0x454053863309ea 0x1fa406b80d30d8a) (w 0x16fc312863d0d22 0x1efc224847f02ae 0x226e01287bb0f6e 0x2cb4526877514ad)) (q (w 0x30b24bec7e502ae 0x18a441486411016 0x15c42be82010c46 0x165c0ab889501ae) (w 0x9944be89cd0ff2 0x16fc32c4571804a 0x15c43d487ad08fe 0x18f46864571804a))) (q (q (w 0x121c15485bf0642 0x196608a87e502ae 0x1df424682a90799 0x4541328659139a) (w 0x1da45ff8c9a879b 0x112423f84f5028a 0x4541e687a90f5a 0xf36012889b0ae2)) (q (w 0x1e343c782b70f31 0x9409883cd0f2a 0x203406840bb8176 0x34624e80ab09c6) (w 0x217a098c48d17a1 0xf7c4e443cd8d3a 0x196601484228ae3 0x202e18e81f5112d)))) (q (q (q (w 0x1f2e2d887cb109d 0x1cac18181e5060d 0x13404d80f683cb 0x11cc2418bf8909f) (w 0xc6c0e9832090bf 0x22561ec855883a7 0xbdc1f18cf30c51 0xc240f5872a9137)) (q (w 0x14a444a41eb8606 0x1a7a2aac55506e2 0x10bc42483f70d8e 0x20a424d83b30e57) (w 0x22561ca83468767 0xa02358c6b111c9 0x6260f281eb0312 0x12ac5c241e58bf6))) (q (q (w 0x30dc28841eb9466 0x20741a5853d0566 0x214c217842d1102 0x46444548e59052) (w 0x165c1ce488b857a 0x2d6431288a112fb 0xe724c8c0bb03fe 0x167c24d842f0ace)) (q (w 0x188c450882903fe 0x1a0c553439d8c4a 0x31745e387a10c56 0x9a44e681ef0f32) (w 0x1e5405882390f1e 0x28ae05d8991004a 0x13d40a287691865 0x27e43a481350d6a))))))) (q (q (q (q (q (q (w 0x112423f83cd0e06 0x1d8c012879509aa 0x29ec19f83b28d6b 0x2c411c823d0b3e) (w 0x2e7c3d047038f36 0x1a5435a87990e06 0x18a440f882910a6 0x28ac5ac86250c46)) (q (w 0x2ec01289910f2a 0x1ad62468d0a8177 0x28c472470397b2 0x4c198842091cb) (w 0xe0c007800916ba 0x2bc06781e49323 0x33ea0f2c0830112 0x28ae1b383650672))) (q (q (w 0x1b12519c34f0865 0xf645134a3782ae 0xfbc1fb869f0842 0x74a51ec42f1092) (w 0x3643514a598276 0x29c607880f7009a 0x35254bc1670309 0x2bc5194aa7815e)) (q (w 0x6c0b68000958b 0x2b7e26a8d068037 0x1f5a52cc2a914b1 0x265410e4b858892) (w 0x71413b8281069e 0xf6465983710ca6 0x4540918a2b0e76 0x1a5c39580d50946)))) (q (q (q (w 0x190c450881f0c56 0x55c55c81870c7a 0x1fe43e8859b0b2e 0x61a10ec1ef0efa) (w 0x19043418b8f98ee 0x2ea606a86290c56 0x166c0f5821d0ead 0x2e1424680830112)) (q (w 0x7ae42988290102 0x79433f88e91401 0x7bc3fc87d10176 0x2eae31d8a00843b) (w 0x1efc0f7821d03d6 0x7ae05d8081170a 0x49c10ec1ef1751 0x28f44b0872a9763))) (q (q (w 0x2c6c0448081091a 0x22041d883270b36 0x20a424d842d10a6 0x1b5c34281e4977f) (w 0xf7c46c84e3064a 0x2c6c192c0cf0936 0x2f1e2cd849b10a6 0x138c36b8645146d)) (q (w 0x17cc1ef8633179f 0x20c0448bc70f6e 0x2efc06780af0936 0xc9c19488fa978f) (w 0x1b2c093877691f7 0x17cc3198a3697a3 0x1a3c31d893d069e 0x2245e887b717af))))) (q (q (q (q (w 0x2ec5e3849b0106 0xcd44f741eb83d6 0x160c09b84210e76 0x4c42e981d30a4a) (w 0x1df413282a9091a 0xeca3dbcb850f5a 0x23ec2468a3d12c2 0x10b41d8859b1636)) (q (w 0x214c414849b1102 0xf7c5e74bc78f6e 0x33c2f986330936 0x20a447d8bc7015e) (w 0x2043db80830112 0x1a3c40c8bd691f7 0x2043db88fb07be 0x2ec0f580830112))) (q (q (w 0x61c4938a2a83d7 0x4bc2788157079e 0x124c25184ab0ea6 0x1f9424387e70f92) (w 0x5bc38047b7804a 0x73c2f982fd0c66 0x10bc440834f103a 0x166c5d4842d108e)) (q (w 0x7bc4b987b70f92 0x20a40448083004a 0x23a451b470190a6 0x7942f9867f0c66) (w 0x1f240418089015e 0x2eaa0f2c0250fce 0x7960f781e50e02 0x1f9c0f283251761)))) (q (q (q (w 0x121c52c41e5804a 0x1ea43dd8265098a 0x7ac0f283258eea 0x79605d8025084a) (w 0x28020f5c59b117d 0x1d3c0f786670c82 0xb5440588228c67 0x1d5c43b80f7037e)) (q (w 0x28f20dfc2a90efa 0xb3461188450d1e 0x160c21081bf0956 0x1efc15481310ba6) (w 0x166c0408ab90c66 0x8e411e80b10112 0x2ec0f2848d0ff2 0x6fe05d8081170a))) (q (q (w 0x1d3c5e4866503d5 0x61a319c49b057e 0x211416481571796 0x2ae41a78a3d0bea) (w 0x123431d868f127a 0x166c04087c1177e 0x8e411e80830112 0x1c0605886330936)) (q (w 0x1b34365881f0765 0x287a1d9c45b1912 0x214c4fc89ef15c6 0x287a3dbc2a91052) (w 0x1edc36584e3022a 0x14942c18421066a 0x123415481310ba6 0x1c0424d808107be)))))) (q (q (q (q (q (w 0x1ede09b8a1e8e03 0x79405d8701037d 0x130c3208782837f 0x1eec3a781ef0cce) (w 0x130e3f38239047a 0x121c26182a919d5 0x2242cd80810fca 0x2ec0f280b10106)) (q (w 0x1cda261c1bf004a 0x287c29281371246 0xecc15487018bae 0x943f3859b02ae) (w 0x20426186330f76 0x8e411e80b10112 0x2ec01281bf03ca 0x79609180d4837f))) (q (q (w 0x29ea1d9c70717f1 0xd3c1fc8001003a 0x1e442cd899f085e 0x1b3c46b86cb1052) (w 0x130e24d83df09c6 0x2bc592801d06cd 0x138c36788d70986 0x18ce24d879107be)) (q (w 0x1e3c13282a903a5 0x12343198115024e 0x1e545c287990ec6 0x202a319c081004a) (w 0x1cb41548cb305be 0x46c092878f0e92 0x12342618115024e 0x1e545c287990ec6)))) (q (q (q (w 0x1e340588081004a 0x6fe0df80bb0c66 0x1ad216fc5b10e05 0x16c424687cb14b6) (w 0x1d7c0558b768987 0x1a143228b8e8c67 0x24f421484e28d6b 0x87435a86990dae)) (q (w 0x1c0e1ef812703de 0xaa4096826503a5 0x2e143ff87030f8e 0x2ec040878b091a) (w 0x2f5414f4707837e 0x1d7c08d80ab084a 0x2e143ff870707be 0x1c1e05d81bf0102))) (q (q (w 0x1f1c154812d143d 0x2e143ff8703091a 0x1e0e0df80bb0102 0x1582319c62b0c65) (w 0x28cc29285f51796 0xb1c3e3813107be 0x19a437b82250eda 0x2f543af811b0c66)) (q (w 0x1ed405881ff0f06 0x1ffc40287df0e0e 0x20c04481bf084a 0xb1e05d8081170a) (w 0x130c319c7030ed5 0x1df42614707973e 0x1e0e1ef829e8987 0x130a3e4c11b093a))))) (q (q (q (q (w 0x130e0408b850e0e 0xb7a383c77d05bd 0x2e143838b9f0c66 0xddc26746338102) (w 0x20663e7870786e6 0x2e7c2e9829d0fc2 0x16c42618633091a 0x2042128b85058e)) (q (w 0xe841d9429d8176 0x1dd45ec8cf7120a 0x46410e42c78b62 0x8e419282c70ea6) (w 0xb1c3a980ab084a 0x940df87ed0176 0x222c3dd421d853a 0x944ac8be504fe))) (q (q (w 0x11ec1e643258b62 0x1db415987bb1972 0x1d4c3ba8425044a 0x19a21d9c1ff004a) (w 0x1f9408d83b316a2 0x2ac10e87a9064a 0xa743f682c70ea6 0xb7a10ec1bf004a)) (q (w 0x1e0a14ec7a10ec6 0x1274163c11b0156 0x6fc14e8749064b 0x943ca8b850f32) (w 0x87405dc0bb0102 0x9c011806a837f 0x9e1a58a408047 0x147a035c3f7085d)))) (q (q (q (w 0xf642b0855f0a62 0x259a14ec69f1796 0x7422e43b387f2 0xb2c0b48902803b) (w 0xf7c0f7810888bb 0x130e05b8a948213 0x250a28fca150dfd 0x7fc0314531868e)) (q (w 0x18ce1fe841a8abf 0x1cfa3b6c62d1a2d 0x2dca39fc82f1052 0x6441794783800a) (w 0x2dcc20d4823831a 0x2f4a2e7c5cf1786 0x25c41b24881891a 0x2c41ce8b589117))) (q (q (w 0x139e27385ee873b 0x106a45fc3350e11 0xcfc28148fb8b06 0xb845e6490582b2) (w 0x11fc5e18530924f 0x15362a689268a63 0x3d2493c3f71885 0x188c61a4959965e)) (q (w 0x263c5ac49679846 0x263e2c1853092e3 0xe6418ac31509e9 0xc541cd499f8ba6) (w 0x160c298841b0ed2 0x250a18ac47f133e 0x2ebc2e98b730b06 0x267e114809f1287)))))))) (q (q (q (q (q (q (q (w 0x263a4fcc1ef030d 0xe6623f83990ed2 0x2f723b4c3830661 0x204069498f83e2) (w 0xafc2558966942b 0x21143d381ea9467 0x10aa05ac2cd016a 0x339a0f5c3270652)) (q (w 0x23ec2e94327855e 0x2bc458280f68653 0x1e9e610846e8857 0x1caa47dc33f14f5) (w 0x2cc3ad472b869a 0x145428b85588eb7 0x28f6040897c946f 0x2ee222cc3fd08b1))) (q (q (w 0x7c40c34a4187f2 0x1cae395842c94b3 0x257252dc7031109 0x1b5c040862d125a) (w 0x28024aec4e31392 0x13ec0c34a958c8a 0xf7c0f78a7b192a 0x2bc637986950c82)) (q (w 0x6fa582c0d50c52 0x7bc5b74b2592da 0xd745018c3a971f 0x18f434886ef1212) (w 0x12ac05a4b9f87be 0x1a0c43681849753 0x7bc314862b0c82 0x16bc16485e090db)))) (q (q (q (w 0x24a619d89289757 0x1fe25d7c3df146d 0x98c4e38bb18c42 0x2fc45ae4bb98fe2) (w 0x107c20e8bed08f2 0x2343f383fb088a 0x1fc45dc879b0102 0x156a5dfc8050f5e)) (q (w 0x145445686ef03de 0x2f1e4d487c10a2e 0xcec585857d1151 0x11143f388a982ae) (w 0x2c2e3d78519178e 0x2efc5858bb90f35 0x1a82585c7f10f5e 0x2ee600780090026))) (q (q (w 0x2efe1fd84430871 0x2f1e3cd89870f81 0x3152483c9070875 0x111c2774bcd89aa) (w 0x28c4574bcf979a 0xef42ad843f0df2 0x2f343e084eb03de 0x145c28a84471352)) (q (w 0x1ebc3f88bcf022a 0xe2e19d838a979b 0x261c13f89690f35 0x177c38e88370b8e) (w 0x31c3ac86a1058a 0x14541a9843f018a 0x111c62485170a36 0x111c4d44bcf9002))))) (q (q (q (q (w 0x2f445e787c097a3 0x146c28a8932979f 0x25e439e4bd38ade 0x1cf25ebc4ed0272) (w 0x116c5eb83e7159e 0x3143ac82c517a6 0x2efc21f87e70146 0x20042238bcf06a6)) (q (w 0x20042c78bd10f82 0x1ebc3f88b0b179a 0xd142388b5c979b 0x300c5c086a11786) (w 0x1e041fd8a1d177e 0x1b741c54bcf888e 0x14542e28bd38e22 0x13ba5ebc5910a36))) (q (q (w 0xa243cd4bd98276 0x2baa5eec27f12d2 0x2f643e08bdd17a6 0x16442238bd708b6) (w 0x2f4c5e34bd79002 0x11445d826304ca 0x14545eb86a1018e 0x16442238c490a36)) (q (w 0x31245e787e71002 0x2f343d787f1088e 0x11cc2418bb8808b 0x2ee66518bb89177) (w 0x2f1e21d87a50b06 0x2ee62c184011771 0x10e45e7c34b1115 0x4545e380a31772)))) (q (q (q (w 0x111c27584ef079e 0x1fc45e680451176 0xb140f785e2808b 0x145c4d487c10232) (w 0x124c25c8759088e 0x1ebc3f88b0b008a 0x22ee40f8b08808b 0x1d6422d811b1671)) (q (w 0x28c06284931786 0x2ecc21e84390d42 0x276e1fd844513b6 0x22a2559c2651565) (w 0x14644ed87e7011a 0x99462849db8f36 0x146428a85f69673 0x22243f3859907be))) (q (q (w 0x124c2508759018a 0x2eba2fbc34b0f36 0x17dc1ef84e312a6 0x1f040628b388bef) (w 0x17dc08d81270eb2 0x1143fc8bb113b6 0x17de3d787f11616 0x261a1bec16906f9)) (q (w 0x214c38b85df0aa6 0x87c17586550cbe 0x16742d3859303fe 0xaf408c8984843f) (w 0x154e293855a85d7 0x2241be8a910491 0x25d23acc1ff0106 0x196c54886df067e)))))) (q (q (q (q (q (w 0x19243ac897d01a6 0x117439a828d050a 0x254e2ce81ff02ae 0x2e8a4c2c59d17d5) (w 0xddc3e74987897e 0xbd2239c4730b66 0x53c2c649db8676 0x4643934b0b829a)) (q (w 0x45c39847278246 0x1e5a393c7270e9a 0x1dd259cc795004a 0x344c4d44bb1856e) (w 0x2ec60df8bb104c2 0x2ec44e382b70fc5 0x26740e38186856f 0x99415b4bb182ae))) (q (q (w 0x10e4284858c856f 0x95c2748b189767 0x24d616c89350636 0xc6414b84e9112d) (w 0xf8c02b4297926a 0xfcc1d381df066e 0x103c59e832107ea 0x116c24184e9081a)) (q (w 0x1ce411c804508e6 0x116012877914ae 0x15e2df88510f2d 0x11445b85990f2d) (w 0x21cc30b805709d2 0x16f406b86250c52 0xb6c3aa82d3126a 0x9944d482a9052e)))) (q (q (q (w 0x11615b80250ef2 0x2040468b130f2d 0x11615b8045004a 0xaa43aa82db15bd) (w 0x99452b8739022e 0xadc0128779008a 0x276a02bcbd1008b 0x1dd214bc873103e)) (q (w 0xb4e3bc82b7804a 0xcde59e802517f1 0x103e21c85870a21 0x4c1c1832d1821) (w 0xfa40058bf9001e 0x225e25a8be089d3 0x173245bc0030191 0x15aa2e5c5cb0aca))) (q (q (w 0xfaa49ac49f0a7e 0x11e422c4a578782 0x31c05f832c88b3 0xa2c1418c2e95bf) (w 0x2c6625b8a889627 0x2fb25dcc28d1985 0x6a44474bc78b16 0x2f362b0817f0712)) (q (w 0x2f340f481ef0bf1 0x193e04e864e8bf3 0x10e25e6c58b0871 0x1a625e8c32f0662) (w 0x169c0cc4bd38cbe 0x142c21c4bd7857e 0x17b42f78bdd8b06 0x119459986a297c3))))) (q (q (q (q (w 0x943d44b3388b6 0x149c64a4be58f56 0x1eea5f7c6f317d7 0x94c52f4bf79782) (w 0x9cc50242538b0a 0xc6c0d9819f123e 0x67e16e8941063e 0x67a129c25304b9)) (q (w 0x286c4d4850d09ce 0x1dd45e087bb04ca 0x4ec4f0831a84e7 0x139e5e087bb04ca) (w 0x85c0df82730fd5 0x281616e8bf684e7 0x16142f5854909cd 0x6fc3f58a0504e6))) (q (q (w 0x32a139c775042e 0x12fc4b584e780f2 0x14342f585ef123e 0x25ec399825702e6) (w 0x2e3a502c2630416 0xbbc3dd87530232 0x98c50282b305ba 0x1dd413987950416)) (q (w 0x4dc39b4273884a 0x1eec4918265033e 0x55c3f585271782 0x1dd45708795037e) (w 0x297e212844b0fca 0x82c1318afd0461 0x2bc43ca827f0c52 0x1fac0938bc11442)))) (q (q (q (w 0x9ce1398a5e95fb 0x297e10b81bf15f9 0x1e5413183df12b9 0x126c3ba812714be) (w 0x13143dd495d8fda 0x109411c84d512ba 0x313c4e544c584e6 0xb6c0ef8753030e)) (q (w 0x4ec18d89f30566 0x1dd40ab873504fe 0xc6c43a89f292bb 0x1e5443ac13b0542) (w 0x11413287eb12ba 0x1a8a022c4250eea 0x5cc4a68a731122 0x82c131873304ae))) (q (q (w 0x2f043f5495d8eea 0x29ce3ca81bf14bf 0x57c4488b9b0d45 0x1d4c52982e5129a) (w 0xacc0f78b6f0232 0x29cc105826312ba 0x1fb43ba80450f76 0x11626287e504e6)) (q (w 0x27920afca450f29 0x30ca139c8a90af2 0xe0a172c4c70982 0x271c16944c588ea) (w 0x52c28842d3939a 0xfec585495d829e 0x131624284c494e7 0x29ca57ec38d197d))))))) (q (q (q (q (q (q (w 0x12dc46f4a738b62 0x2e3e1f484ec96df 0x2fde27783970705 0x172a5fdc1ef17ad) (w 0xcd427d842308b6 0x2ffe200838289f7 0x10e23e1c0870f85 0x305e1a584dd0926)) (q (w 0x13ba5b5c49316d5 0xd405c44c5898a 0x306666f8c3a8173 0x7bc49e85e5060d) (w 0x2ffc48745e5824e 0x1c008851106a6 0x243e0a7814b001a 0x17925ffc1ef1831))) (q (q (w 0x53c0a585110696 0x14f40938bfe8bcb 0x116c49845e58bca 0x2f04310876297ff) (w 0x1e2c54a8a9c9843 0x7bc3108a730dfa 0x1c0088c210f0e 0x2a762128127001a)) (q (w 0xb143748b350e8d 0x1c0a68011057e 0x2cd6159814b001a 0x2cb401a815b0209) (w 0x2340f788851372 0x98c06286fd0ea2 0x5340088c5f04be 0x1e040a5800d000e)))) (q (q (q (w 0x2a743ba82b3024e 0x1e1a082c3df0bca 0x1d1c2658a891842 0x1e2c08286e9057a) (w 0x1c0088425166a 0x4162f282b3001a 0x2bc24c89490001 0x1c0c00e851300ee)) (q (w 0x35c06a891b09c6 0x7bc57886290da2 0x1e043b781050ef2 0x317a00ec12707be) (w 0x1de00e876b04ca 0x15ac29e8c8312b9 0x1b2c367885311ae 0xacc1ef811b09c6))) (q (q (w 0x63c173878b0942 0x1dac03b82db0ea2 0x3400386e9003a 0xf8428840778022) (w 0x4161ef814f0296 0xd34377869f0a52 0x212440f83f70696 0x1dbc395842f085a)) (q (w 0x97e03b859f0f02 0x41215bcb25056d 0xadc3c385271906 0xb9e35d86f30d2a) (w 0x13fc40f86ef0209 0xcfc59287870a4e 0x159c2bc86a30696 0x10bc40b842d04be))))) (q (q (q (q (w 0x34003801105ce 0x1802082c0770b3e 0x41212fc4651252 0x3332082c0770162) (w 0x743b5876304ce 0x1e1c232860685cf 0x23413f82a9104a 0x97e1ef825e87c3)) (q (w 0x1d422f2c9e909b9 0x287c08a812d12de 0x14ec3c585e508b6 0x2341f0825f0f0e) (w 0x63c3ba80a10676 0x1dc00e876b07be 0x340038011042e 0x2f4c1b343e185ce))) (q (q (w 0x2da419a808112fa 0x17961fd84450836 0x20dc4d0848d0f0d 0x179422d84dd0d9a) (w 0xf841fd8b0b0b4a 0x7fc08286d507be 0x1c008807705ce 0x114c6424105801a)) (q (w 0xfec58585bb06ee 0x443c5849b0daa 0xb9e0cd800d000e 0x16dc24583530705) (w 0xfec5d985e50872 0x168c13386fd029a 0xf860088007001a 0x77c5af80811375)))) (q (q (q (w 0xc7429e85470b06 0xb8c22c85ef0bda 0xf843bc849d0e8e 0x248c13f8015026e) (w 0x1bf40ab873503fe 0xf7c17385a304ce 0x4143c385270926 0x1c00e876b00ee)) (q (w 0xc6a173c00d0022 0x1dc4096827f0b42 0x16942ac86ef106e 0xb8c2f785ed0a7a) (w 0x126c24e878b0e8e 0xf7c17384450ef2 0x414249801d0ed6 0x1de2173c7870a4e))) (q (q (w 0x17921f0ca73056e 0x1bf448781ff0912 0x2a1c21c8267078e 0x126c36a83fb088a) (w 0x4417383e10f16 0xf7c0ca800d000e 0x124c03b801d0ed6 0x2341394077820a)) (q (w 0x1a4437e887305cf 0x1c0088a450c42 0xf7c24d8775001a 0xd9a082c077020a) (w 0xcec1ef89290d22 0x14ea03bc0770eea 0x1e2c03b87870552 0x743b5818f020a)))))) (q (q (q (q (q (w 0x2345ed8762803b 0x1de0a4814d0102 0x21e2082c45f10c5 0x165c450881f1362) (w 0x7bc596415d82ba 0x64c66d43c7824e 0x18b4439853301a6 0x1e043b786990d22)) (q (w 0x204119876287c3 0x189436f80d30e12 0x53449885fd0d5e 0x279229dc33b0292) (w 0x26cc66286fd107a 0xf6429d846106e2 0xd341a783e106ce 0xfc437480b119da))) (q (q (w 0x1dbc22387790d62 0xb4c3c385270f02 0x1df44e687750676 0x440068007003a) (w 0x228c49f43e18b46 0x30e229dc15705ce 0x5b414280890106 0x267447a897d1772)) (q (w 0x1dbc322865f1762 0x7fc2cb81570f02 0x180624084228bcb 0x7fc4be86078102) (w 0x1b5425b8a1c8d63 0x1e2c0698b590146 0x1df43c0876f12a6 0x1c29d86a3003a)))) (q (q (q (w 0x18ac303800d0022 0x1ac432a865d105e 0x17943718709066a 0x168418a87870a4e) (w 0x14ec351801d0efa 0x99c37e82650dd2 0x34008800707c2 0xf8609a89fa862b)) (q (w 0x16dc0808bf713f5 0x20fc2f4843b05e6 0x65425b85ef15c2 0x2c722f2c4470336) (w 0xd8c0e086910af2 0x20404e87750676 0x5240a6827f046a 0x169c0cc86078b1e))) (q (q (w 0x1d8c2f2878b166a 0x743be85271782 0x4418a86a503de 0x13d20ccc00d000e) (w 0x1a141f48307022a 0xd8c44d8699002a 0x1a940f7833b00ee 0x120c00680070022)) (q (w 0x13d22f2c01d0efa 0x30441cc839b01ce 0x2cd42f286a317d2 0x243c5b784830f16) (w 0x142c1a981990f0e 0x111c18a86a50696 0x1c008801d0efa 0x1dc4c04199801a))))) (q (q (q (q (w 0xfbc22d81150b2a 0x13ac27987750146 0x12d45df843f0872 0x1de0ca854f16f2) (w 0xe0c080848319a1 0x151c51682510fc2 0x11cc03b8b19096e 0x1444223819b05a6)) (q (w 0x2de203bc14b029e 0x66e27784f5096e 0xc1c15e812f0e8d 0x2a4450a42d3822a) (w 0x2bd413f8649046a 0xb4c0cd845b0b9a 0x53457086e902d2 0x1e043b781950292))) (q (q (w 0x149c00e877d088e 0x1a145e087630b1e 0x61437788370c5a 0x1be4322819d1652) (w 0x1a940f7853d0aa6 0xc5400680070022 0x66428880770f0e 0x743be814f0296)) (q (w 0x21642a94077862a 0x13120ccc1ef0ee2 0x1d1c39581130926 0x2ca4058859f05a6) (w 0x20a437480cd186a 0x1a143168645103e 0x1be437786ed04c6 0x2f042a985a30ec6)))) (q (q (q (w 0x1de43c0876f03de 0x743be853d00ee 0x1c00883150d4a 0xadc3c340cd801a) (w 0x33603b8779019a 0x1d8c3778ab70465 0xcec2938bc10ab6 0xfc40f787870b2a)) (q (w 0x11243ba85a1004a 0x5240a6853d019a 0xc54352801d0efa 0x1de400680070022) (w 0x1b400a40cd80ee 0x16843ba8233159e 0x1df40a4814d0892 0xd641de83c9003a))) (q (q (w 0x6540fc80470a22 0x1e1c5e08763031e 0x1a9403b8779056e 0x52c0a780cd062a) (w 0x1b6008800d000e 0xfc44d5845b09d5 0x3072089c7790f0e 0x5263b18149029a)) (q (w 0x1ba422d895105a5 0x52413184eb09e6 0x181c03681130d46 0x149c2c78bc10ec6) (w 0xadc1e2878703de 0x14441a58359077a 0x52c03b8779019a 0x1a9400e877d029e))))))))) (q (q (q (q (q (q (q (q (w 0xc5400680070022 0x13d40738942800f 0x4623f87d70732 0xc2200ec47109dd) (w 0x193a036c1f30246 0x110c00840778902 0x33622384388023 0x4643a880e78972)) (q (w 0x44e0038331065e 0x31020a4c15113bd 0xdec1bf8113024e 0x332089c00706ea) (w 0xa2c15a414b896e 0xcbc0a5414d988a 0x24720a7c0070662 0x116c3e7418f8226))) (q (q (w 0xdec0a78c4114da 0x16c4003837f06ea 0x63e0c786830da6 0x65621e84cb0191) (w 0x24a4366419b8872 0x44c22286a31236 0x1a9c003832d1666 0x7e4570819a83f3)) (q (w 0x53c6208331065e 0xdd41bf837b031e 0x180c351419b800e 0x6dc35141f9888a) (w 0x28c27084651686 0x7e421c843d0926 0xa2418186830da6 0xcbc196819b0dfa)))) (q (q (q (w 0x53c62081130662 0xdfc1bd818f0d4e 0x246a0c7c00706ea 0x3104089819b966e) (w 0xdfc1ba837b029e 0xcbc26584410146 0xaf43a880070662 0x31041968b33031e)) (q (w 0xdfc1ba837b029e 0x2a2435341b7800e 0xaf43a884cb036e 0x17120dbc18f0566) (w 0x82c5b842338a5a 0x25ec051819a856f 0x2ccc0c782b30226 0x6dc37482b70d4e))) (q (q (w 0x310419683330662 0xdfc1ba837b029e 0x149c4d141b7800e 0x234427086cd106e) (w 0x1a8c0038331065a 0xcbc21c84930c06 0x53c62081130662 0x1c1bf837506f6)) (q (w 0x31040fc81b70dfa 0xdfc1ba837b029e 0x7e60db86fd000e 0x1a9c0c782b31511) (w 0x93c2d1418f83f2 0x132c21b80c90b1a 0x1c1988333031e 0x63e0fc86a70b62))))) (q (q (q (q (w 0x1a8c1ef808d0bfd 0x110421e8493088a 0x3104198832f031e 0xdfc1ba837b029e) (w 0x53e0db86fd000e 0x1a8a0c7c8d71489 0x6de5e884451586 0xdfc26a84a109a2)) (q (w 0x1d44089800706f6 0x14420fcc14f0d92 0x19fc29e88e9152e 0xccc0f783070bc6) (w 0x3342498007065e 0x1d4416281f91882 0xdd41bd832f06fe 0x1b2408980070662))) (q (q (w 0x21405c41f9829e 0x15c449e818501aa 0x191446b81ef1622 0x138c36b86cf0c5a) (w 0x111462086a307be 0x110421e887f0926 0x8e40fc80f9018a 0xdec197837f0646)) (q (w 0x1094003833106ea 0x14f449240b98226 0xcbc19985e30efe 0xafc183867b000e) (w 0x124c496844083f3 0xc1c33f862703f2 0x1c198832f03de 0x53c36482bf0226)))) (q (q (q (w 0xd0205cc0b90dd2 0x22c2fd411388d2 0x228451e414f810a 0x1a8c31e8445083e) (w 0x1ba40ff853b133a 0x39c62086210dfa 0x5cc37482cd0ea2 0xcc41ba832d06fe)) (q (w 0x1c197837b084a 0x7e60bc80e782ce 0x2f9a127c445083d 0xb9a15bc20b1296) (w 0xc62162c99d0d5a 0x252c5ad822f0362 0x1a8a169c2650416 0xb4c37e82c5150e))) (q (q (w 0x59c07381f904ca 0xdd41bf80b915a6 0x39e003837b0566 0xf7c250808d1391) (w 0xc7c62086a3022a 0x3143a889c7150e 0x2e4569826504ba 0x3024159837506fe)) (q (w 0xccc19780e70a22 0x7e6003837b0bb2 0x106c2c6848d0b75 0x85429d86a3088a) (w 0xdfc10b81f90dd2 0x153c0cb8331065a 0xccc19780e70a22 0x39e003837b0bb2)))))) (q (q (q (q (q (w 0x109413389c70cf1 0x2e456980e70dfa 0x1c1ba837f06f6 0x111462c86a281cf) (w 0xcbc2208bd10146 0x46c0db41f98662 0x3143a884d10942 0x1764003837b06fe)) (q (w 0x1744f041b789aa 0x545d28a8f00e2 0x2340968047125e 0x2ad455986fd0422) (w 0x13441f586a305b6 0x10f422084450926 0xcc419784d5036e 0x2e456982650bb2))) (q (q (w 0x1c1ba837f06f6 0x11c4e38c40808f 0xdec05c8ad304ca 0x11e003837506fe) (w 0x111c25c80c90879 0x1c198832f019a 0x23042d1405d808e 0x178429e85a50a22)) (q (w 0xcc419783330ad6 0x7fc37e4071800e 0x19ac2d18267048e 0x10f405180710e4a) (w 0x2e45698331065e 0x11c374859d01ce 0x1c1bf837506f6 0x17407d8c4080e3)))) (q (q (q (w 0x1c1bf837506f6 0x214c40e89f6836f 0xb1636686cb10e6 0x3c4353810d1015) (w 0x137400a845b08ca 0x209413f82c51706 0x4b404683df0cbe 0x2792086c0070b32)) (q (w 0x4343598725103a 0x6dc37e80a1011a 0x134403884450d46 0x39c2ec80b915a6) (w 0x17462080470dd2 0x1c1bf837506f6 0x19a431581f880e3 0x28c0db86fd1096))) (q (q (w 0xcc419780710882 0x11c374859d01ce 0x18ac0694071800e 0x436046884b0cd2) (w 0x6de04082a10461 0x7e615182930b75 0x2b4c2dd82790635 0xdd41bf837b0172)) (q (w 0x227c1904279800e 0x4b413c85b50636 0xccc2c681f9045e 0x2e456982670662) (w 0x1c1ba837f06f6 0x99c096814683f3 0x41c0da80f284f3 0x4b4495831b05aa))))) (q (q (q (q (w 0xdfc1ba82790922 0x16141508267000e 0x1a8c08686fd03f2 0x2f443a880a3088a) (w 0x1c424984a10882 0x1ba42ce805d1882 0x2b4c198832f008e 0xdd41bf837b0172)) (q (w 0x11e07385d9000e 0x1a4409b8a290029 0xcec1548811028e 0x2e456980470d92) (w 0x1c1ba837f06f6 0x1c65d180c880bb 0x97c249844118ca 0xcc4197805d0d4e))) (q (q (w 0x2e456980470d92 0x1c1ba837f06f6 0x3242d0843c80bb 0x85416b85ed0996) (w 0x1a8a073c26704ca 0x16340738a8700ba 0x2b4c198832f0666 0xdd41bf837b0172)) (q (w 0x17602386c9000e 0x1114132819517a1 0x39e198832f150e 0x1d4408d80a9101d) (w 0x10e2079c4930996 0x1bf437480f30b42 0xcc4197826704ca 0x2e456980e70d46)))) (q (q (q (w 0x1c1ba837f06f6 0x1b2402e85b10d4e 0x1c42204107808e 0x2e45698331065e) (w 0x1c1ba837f06f6 0x2f12038c0470d92 0x1b5c08d80a9036e 0x3cc26e87510dfa)) (q (w 0x1ba403884930996 0xdfc1bd80b915a6 0x11c364800706ea 0x2922038c3df08ca) (w 0xb7450d8259086e 0x1a9c08385a300e2 0x1a8c02e85850b62 0x2b4c02386c901ce))) (q (q (w 0xdd41bf837b0172 0xcbc0a58c41000e 0xdd41bf837b0662 0x11e02386c9000e) (w 0x32a202ec4810835 0x165c43d828d02b6 0x39e22d8b3080e3 0x1124079c09d083d)) (q (w 0x41e003832d0662 0x172c0aa8b410b55 0x19043798af11342 0x1894314883714f2) (w 0x1d42086c52707be 0x49c08d8ad31156 0x43468b80d5002a 0x1a9c07380f30b42))))))) (q (q (q (q (q (q (w 0x1a8437480b1164a 0x2cf41968331042e 0xdec0838c41008e 0x39e003837f06ea) (w 0x98c04e8b8b183d 0x32a073c0e70416 0x82c52181d9097e 0x4644368d0481e7)) (q (w 0x20435287510196 0x28144b582dd05de 0xdec0238b3d01e6 0x98c003837f06ea) (w 0x2e2c47c40f38416 0x98c23289130102 0x3cc13a41078416 0x169429381071882))) (q (q (w 0xccc131820b0b1a 0x2cf435183f10662 0x11c07383370d4e 0x1c1bd837506fe) (w 0x41e2c8893281e7 0x92412381690cd9 0xfc4626875b085e 0x118423484650b3e)) (q (w 0xd341d58914821b 0x5542bd810d028f 0x1b7c4ba84ff02b2 0x1abc33588290d2a) (w 0xcec2c886b30d52 0xf4c6038956821b 0x56e2cf83f1069a 0xc8c41489bf1989)))) (q (q (q (w 0x31c4662419587e2 0x56c1b881950d1e 0x11a4230810d0822 0xfc419186a1020e) (w 0x3cc19d86e90b22 0x1a8c19b86a70a4e 0xdec0238b3d01ce 0x436003837f06ea)) (q (w 0x11a40ad819506e1 0x1b84459840b0822 0x15cc2d484ff0db2 0x1a84293833b021a) (w 0x164459e83f10646 0xdfc02383370d4e 0x1a8c003837b06ea 0x39e07986e901ce))) (q (q (w 0x3ce1ef892919fd 0x279428382190f09 0x1664439881f106e 0x22cc4f2410d8676) (w 0xcec38486e1011a 0x149c1f880e70dfa 0x11c59e80250d4e 0x1c1bf837b06ea)) (q (w 0x6de224805c832b 0x1a8c0038331065a 0x45450c41d9832a 0x15c400a827f0dd2) (w 0x2044918735073a 0x116c20d84210b42 0x149c5e0883915a6 0x165c0ab86a70b4e))))) (q (q (q (q (w 0xcb4364849b164a 0x1a8c07386fd0662 0xf7c0238b3d032a 0xdd41bd81d91882) (w 0x30b200ac00706fe 0x189431e87e916b2 0x2cf43508081115a 0xdfc1ba837b008e)) (q (w 0x39c37e8157000e 0x24f45bf855883f3 0x18f434886ef1682 0x7e4210845b14f2) (w 0x1a8439a828d050a 0x6543518331065a 0x31041ef8047167a 0xdfc1ba837b03b2))) (q (q (w 0x55c00a85d9000e 0x5629380e70dfa 0x1a8c00a8b250d4d 0xdec0238b3d032a) (w 0x56003837f06ea 0x10a023c4b50085 0x4644584043895e 0x35403f80d681cf)) (q (w 0xdc41fb86fa80ff 0x5b42cf827706fa 0x15cc2b288a6832b 0x2a468b41d98aea) (w 0x9ec0208a1a83f3 0x17ca10ac20b04c2 0x89400042198106 0x98611c823d0db6)))) (q (q (q (w 0x9d63f68c6f0f41 0x172a13cc0090029 0x2a7a149c67d106e 0x107a162c5cb0e1a) (w 0x8dc169cbed1596 0x228441b8286862b 0xf9c1f48ad6850f 0x20c0ab82028647)) (q (w 0x207c3d8840a8407 0xc52196c59510e6 0xa843e343318b16 0x2c944048a210667) (w 0x2a1c4e687f70ffe 0x1802113c22704fe 0xcca1a0c4491712 0xd043ff4333824e))) (q (q (w 0x8b40dc82270666 0x28c45d287c6844f 0x91c0c38a6d0566 0x20bc32086d708b6) (w 0x188c314862d0842 0x167c5a580d5066a 0x83410587b50162 0x1e2c11881fd0b16)) (q (w 0x1aac0c3422d87be 0x7bc1a0c0b10667 0x98c3e387b506eb 0x11243ff822d04ce) (w 0x54404e84450fee 0x1d0c1338a10845b 0x8b409381250f8e 0x8b622487ff0f16)))))) (q (q (q (q (q (w 0x1d7c5ea82c70ffd 0x11143ff87f7045a 0x308c57c422d8892 0x220c31080a9093a) (w 0x98c3da82670f8e 0x53463642c78f42 0xf541ee867d0ca6 0x536293895514f2)) (q (w 0x248c22d89930e85 0x20145358527029a 0x2edc0f781510fbe 0x99c3e388090162) (w 0x188413187b50b3e 0x1d7c3108b250456 0x5363f687a1058e 0x2eec19a845b04e9))) (q (q (w 0x2c941ef88091696 0x1f1a163c7ed0162 0xf7c1e380d1157e 0x8c436480810e66) (w 0xb1c3da820b12d2 0x224c11681510c42 0x1fb43d08227029a 0x274198823081a3)) (q (w 0x34409387c704ce 0x1fb43d08227045a 0x120404e8a7481a3 0x23a40c3414d822a) (w 0x1ccc15983070cfe 0xb1e3e389690d92 0x1fdc1fd809d0629 0x7bc16387b50682)))) (q (q (q (w 0xcca163c7c71126 0xdd43fb431583de 0x1ed40a882d307f6 0x54416382630456) (w 0x1ffc5d687c7029a 0x1e84113822d01a2 0xb430040d18fda 0x536224821702ca)) (q (w 0x534113c02902c9 0x85c113414d842e 0x8b660b893c8457 0x89e10b822705a5) (w 0x20242c98289050d 0xfec11342c7891a 0xb1e22d82c6844f 0x54416389a90f8d))) (q (q (w 0x125419c8638858f 0x61c53d84dd038e 0x20141ef893d0306 0x18f434886cd0472) (w 0x54411387f7058e 0x89e0a687ff08b6 0x2241a684951455 0x2d6449e84dd0106)) (q (w 0x201431286910d9a 0x1d12163c3df0fbe 0xa14041808906fa 0x228414381ab0442) (w 0x6fc4048593058e 0x1f7c402859f0162 0xb1e0ff821702a2 0xdf419a83a30305))))) (q (q (q (q (w 0x2040418089083e 0xa1c0d58221050a 0x6ae2c981ff1142 0x6ac34886cd0459) (w 0x20220d5c3fb07be 0x20140d5822d891a 0xb1c3fb845b0fbe 0x54422d82270f6a)) (q (w 0x25c20d5c14d0ffe 0xb432c422783fe 0x85c0d58165050f 0x2c945e088088357) (w 0x11143fb87c7058f 0x1cc1e180688683 0x4945dd4073826e 0x122c00480730e86))) (q (q (w 0x6c422d815108f2 0x5840b288090042 0x1ffc10b8a6b164a 0xd0422287f7029a) (w 0x1ce0fa89e08043 0x3dc2108455165d 0x6e4002802d01ea 0x29ac0b081650322)) (q (w 0x841a0822b042e 0xb1c3fb40218356 0x5861fd824e829b 0xfec0168029049d) (w 0x1fb401080d08053 0x4540ef83208043 0x18b432280d7030e 0x34601880d4805b)))) (q (q (q (w 0x220b2c6ab1339 0x275a0d5c48b08f2 0xffc4fa41b986a6 0x93e142837c8457) (w 0x1e921a0c3d31961 0x11e420e4375895e 0xdfe2b98c0486f7 0x1a6c0ac83f9124d)) (q (w 0x10721c1c81f0a06 0x2fca04bc3ff012e 0x142c516411d823a 0x12dc2f685e904a2) (w 0x142c12885ee8733 0xe642c18a3b0296 0xe664e384b7088e 0x1e7a1cec3971865))) (q (q (w 0x120427743a3949e 0xf0e4f7872c8757 0xf261f483e71865 0x26845fa844d0bf1) (w 0x20dc32086f30e4a 0x90c33186670cd6 0x2f5c14185270b4e 0x7bc38c853f0a82)) (q (w 0x4721f5c59d057e 0x268208ec7dd19b2 0xfde2d3881510aa 0x1b7427f8579020d) (w 0x163c2d389a10e22 0x11564e985ea87ff 0x149c1f881d9020d 0x1e5459c83a283b3)))))))) (q (q (q (q (q (q (w 0x121461943a3884a 0x13161098a088923 0x1e521fbc3f70e91 0xa2c68145038ff6) (w 0x1c645eb853f0506 0x14b62ce82bf03de 0xacc0ef82230bc1 0x1e7a111c31b0642)) (q (w 0x9a4543454f964a 0x1634284843c8ae3 0x30ca126c24d04a2 0x1f2c1d0847717e2) (w 0x9342b8881b0616 0x1e7c54385b10ec6 0x173a126c3fb088a 0xf2c2608c330912))) (q (q (w 0x11141fd824d1512 0x1a2a126c79f0b62 0x1e5a1e5cc230d96 0xea126c24d0a9e) (w 0xee46f898b0996 0x111c2d1839904d1 0x11de3cf824d1672 0x237c29e83df170d)) (q (w 0x9fc18244898f3e 0xb9427083a10dae 0x93459c84890926 0x4840f782b30f3e) (w 0x1e643c782ef0e92 0xec1d042ef88ee 0x168a01dc2e50bce 0x49c60c430584d2)))) (q (q (q (w 0xbbc01d88df0a7a 0xacc1268b3903de 0x116c23b87990f1e 0x1e7c3b185b1184a) (w 0x7bc1ef86088077 0x9fc247885d0a4a 0xbb43f082e50742 0x1e6401d8197162a)) (q (w 0x2ce42ec878f08ee 0xee159879f049a 0x237c2a3847b1865 0xb942d882e1184a) (w 0xa9c1268b390742 0x1e7c01d87631036 0xe843b1869c8077 0x2ce401d8a8905ca))) (q (q (w 0x1e3a0cbc79f049a 0xe8413f84930212 0x1e3c0908a8905ca 0x1e6455d8749032e) (w 0x93459c803b1632 0x33642ad403b8f3e 0x2ee05d879e8243 0x2f420cbc0a31695)) (q (w 0x2f655680c3017a 0x222421c80a3179d 0x2372126c3fb088a 0x934249829f14de) (w 0x1e5c22283fb07be 0xf7c19542e58176 0x29f4172879485df 0x139436788d705cb))))) (q (q (q (q (w 0x1fa23bc12707be 0x35c0c2840901a2 0xf7c3c8812706ce 0x1be4322862d03de) (w 0xcac068c6f111ae 0x176c183440987be 0x1a5434286d109c6 0x102409382e50d32)) (q (w 0xf7c01d87a108ee 0xf3c0af403b83de 0x116c04087b685cb 0x27bc2fe89db0e5a) (w 0x15fa204c81f10e6 0x77c19084778492 0x454067857d0ade 0x246c47e8bb5030a))) (q (q (w 0x175c288845b02ce 0xc9c2048525184e 0x1a64322866b07be 0x1a54368869110e6) (w 0x1e7c01d878f14f6 0x2f0c5b981308913 0x11141fd848d0836 0x30cc1a9848889c3)) (q (w 0x14942eb8861091e 0xc9c53d86910812 0x1e3c27087950b2a 0x1e7c05d87970076) (w 0x1e7c27087950676 0xec3c780bb0f2e 0x15bc06784768913 0x2ed41dd817b0afa)))) (q (q (q (w 0x1cb448d832d11fa 0x175c0f885b508b6 0x1b442928c3b0ba2 0x19ac43984090dee) (w 0x1a6434886970d2a 0x1e540af833b0b2a 0x1e3c193876309c2 0x2ec3cb879f0076)) (q (w 0xee244853d07be 0x1d22008c4630021 0x45408c84ef0972 0x5640458b2c8177) (w 0x14942908a9e864f 0x189431582970d06 0xf0a14bc59501ae 0x175c50f85250272))) (q (q (w 0xf0e09c84f4865b 0x28a4204c3cf0e5a 0xc2433f88d702be 0xa5c040832d04fe) (w 0xa5e3ca833b090e 0x2ee14b84870175 0xf243a481170e59 0x121c27784f50972)) (q (w 0x1d2214bc473022a 0x13d425c83cf1692 0xf8c5a4432d89de 0x4f409a872d0e92) (w 0xa5c243857f065a 0x111c00887950676 0x1e640df8797138e 0x2ea14bc79f0076)))))) (q (q (w 0x4414b878f03de 0x1e640df8797088e 0xf2201dc79f0076 0x2ee27784f5095e) (w 0x2ec23a88970921 0x2b3c39680bb8272 0x10f41ab8014852f 0x2f0c56f8095065b)) (w 0xfec240805d16d2 0x1d8c13482970f2a 0x2ec03b0f1e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877416323669033009156),(3,163),(4,119860593524869),(5,1013429776952729733),(7,119860593524871),(8,139103322169557),(9,119860593524883),(10,9798992004),(13,6003801236556799789077630386610194),(14,8302034752697594978464),(15,7674638256168252850309),(16,139649050722388),(17,7674732831760427630725),(18,16979255381),(19,115461676786389453430644798),(20,118211795525765),(22,15975749665926995542036),(28,2150175606465360032561456377667590),(29,12080611380),(31,1148519072331612335),(33,8302021240249378291847),(34,116560514179156),(35,8302007728900404797575),(42,12618144956902162350135),(43,139103321989303),(46,68010047315142219021058100),(48,9408771818932743168154),(49,169328817643570),(53,12618104422856517148694),(54,175926223011857),(56,1711537191580508205),(57,869298643810926737),(59,123709488275637),(61,11363757363134139375652),(63,84627906736813087096307718),(75,990910679572979859),(90,4686004471161141256223),(92,968354193227153473),(93,8302007728898391023668),(94,8191327264454925869188),(102,1013431976379171014),(104,13614507827663131385908),(111,783720904035360915),(114,1337632868252008484),(115,4686035992508765700127),(121,68725986992198),(125,14429888609),(127,8228238752157246062732),(130,14020088509751603503195),(131,4612235516961729716306),(132,436900845264011296),(134,15385147566806520184885),(135,68010268423848631332905102),(137,14021056788619827257421),(142,562985691710218257),(143,1585320401456848913),(144,176478999117872),(152,139104060350657),(159,14093884498193632993367),(160,9335065929974206136480),(161,102763306875732796166021140),(162,1013430876934627488),(163,103375259033023050030809143),(164,815249399021543461),(165,1148541614467727558),(166,9371909876871154114613),(167,1824004582758588422),(173,47834460708919),(174,1878060421798330373),(175,1477297238090317876),(176,118211795779732),(177,11544076420),(178,29139608535062),(183,1324087980348203014),(188,100067236438150),(190,735374771084242718400216285220),(192,6004071144966971838504045521322020),(196,122113314269300151913193504),(197,37480611406061045989883948),(199,28253528144),(201,186925366075477),(202,309054709498572572673885177534545361521072609767342084),(203,83018497163296),(204,563017031013113916),(205,53332488224790),(206,19864756269),(207,9408708773487305834656),(209,1711563579859542061),(210,4612208486566060204064),(213,121510330744965),(215,130870204740245898366582796),(219,123709354033348),(220,1013428677844287695),(221,193520556802065),(222,1139534412930875540),(223,16980017239),(224,522476936980119620),(225,71333560143779537659986052),(228,93696104699460627078701094),(233,76472675527315822027751584),(236,68725651464277),(238,71937838568131166416920721),(240,7220825050611112224958839314137134),(241,13578452024990328553550),(242,153935990145041),(245,1540295950055694403),(252,1261061225668927505),(257,522465389087817747),(260,163425616602537183589726994436),(263,195719647109125),(266,1148524020133961863),(268,14499438108649581494276),(269,139102718173331),(270,139100301221941),(271,314474551308705532734266056724),(273,32071438946926878123671072497570922576),(274,1396163717401862197),(275,4280036468508324036628),(277,972894630655205523),(278,1144035815682195580),(281,14020088513050675216461),(286,1491011),(289,1396149973036613654),(293,963872030854742070),(294,999917329071079456),(295,20771337532983820924986806187289886724),(297,9408695262688423862422),(303,68725987065941),(304,767549121592844646420087619588),(313,186922681409556),(314,76774907085806664904507444),(315,1842008532686258180),(316,981897982155833478),(317,1148524020133961878),(320,14905446628856040955950),(323,990910679572848773),(327,20936679731121633869407527981660815364),(328,123314344715807602564980802),(329,1445724207111176252),(333,1139514621721690274),(334,980559736975376149370165018682),(335,436900846270414870),(342,29319919505389520752664624),(344,1148557005885464738),(346,14905446628856175190060),(347,7121267470701176307860),(352,140202632437967),(354,4612172457769041362976),(355,9371905325440153690165),(360,29058531366),(361,972894631594598548),(362,869299742987010207),(367,1148557007495905439),(370,1477297240037294132),(371,22817710133),(372,1148522919883980959),(373,391848905400516639),(375,202317522280513),(376,1148555357825917087),(378,107606942254149055151636500),(379,153935990128657),(380,855785096552529959),(386,118760142192820),(393,1860038328989442086),(394,35736544083990),(401,9371959419221404950654),(402,6510272543),(403,46732465668101),(404,9335043411976606220476),(405,202317522141249),(406,7969961829221199396996),(407,896305396087570564),(408,65289853418943272866701460),(409,26390695247894),(411,9335034403677772824780),(414,8264965591174996852832),(416,37480611550193828399554626),(417,391858251249369095),(419,13691822212),(420,14228693124),(424,1468220762757849094),(428,117661570228358),(431,38387453493361538668937248),(432,11437661434119002185778),(440,15053020595190753755202),(442,1013430327178879126),(444,1022575349041176426090307444755),(445,986407079945846932),(446,262463237744594294381683556356),(447,13134644798062372356157),(448,14020088509751603486811),(449,38091746929026320816495086198144288136934877184006),(451,229253879308365),(453,195720855248981),(455,15237542063728671211542),(456,111225750629473961313321008),(457,1207024626471903236),(460,140202833797303),(461,139101979844796),(462,8154442780211179585588),(464,140204712763580),(465,7822230205010939666484),(469,1013431976446304416),(473,12618104422856248451091),(476,20736819220),(477,7121289991448763318417),(481,1013430876934635665),(483,53330676318228),(484,8302016732799110881332),(485,29319919527919613517422623),(486,1148557007965921442),(496,8302007728900270465183),(501,2576175536712552971679644323725334),(507,445706171398647673174954008628),(511,4686036004055450034244),(516,68010194893591804274704400),(518,1531274456545656852),(519,8781650096964708647078),(521,1842030525603495980),(533,8117526762519073652884),(534,1540282755446259734),(537,423386198426517526),(554,77078245241768658699813008),(556,140202431127711),(558,11437553347727475515439),(566,307041169819187842248950251586),(569,16980386011),(594,1540295949854367775),(596,122407650373614628820762655),(598,2555846082366163931527589801771038),(609,11437512798288398925831),(610,65289927304998759641038995),(621,1603350194606063684),(624,139102651064513),(627,963857191810539654),(628,626465669999504546960073957460),(637,940899719710127775767996104741),(641,7822230185769150578740),(649,1842020080779714564),(654,14020088509751603191861),(655,7121271975400181088406),(657,14647106646730057334788),(662,2576175536713549185937665373429806),(664,9335065929974743187660),(665,229256563695693),(667,16913375436),(668,16913375404),(669,5704704053),(674,1648386740299874350),(678,1148541613930717359),(681,202318529019952),(682,8276169015705756936495346720817218),(687,169328817659957),(689,1069708344765357596076270813216),(692,1396180210076278806),(693,1720444884026638398),(703,106115287662644),(708,10957897438628055236630),(735,1878140147598794772),(746,139102516609205),(753,38387453479834795660148768),(760,1544770410477125664),(761,1769950938648330244),(762,1787965337157812228),(763,7181353014),(764,33617838315919746318186210713438112594703291891750),(765,1823994134176776196),(766,1878060424416108612),(768,1013428677709955220),(769,563003285440045109),(770,202317387898928),(773,15237542059880044871702),(776,3318029),(779,3481873),(780,3514641),(781,3547409),(782,972895731106177159),(783,3318037),(784,12147499094),(787,3449113),(789,3514649),(790,3547417),(792,3318049),(793,990912329042010308),(794,3252519),(799,2892073),(800,3481897),(802,3547433),(803,14352044320389790793794),(804,1783483730447679532),(805,14499618272979467206722),(806,1819512527466643500),(808,76169005032684438986080286),(809,14942340130748496445506),(811,2531609),(815,3547445),(816,2548009),(818,3137847),(821,3547447),(823,53330676457492),(824,8117436688327502987412),(825,14020088509751603241019),(826,311992928795602618697247981598),(834,3547457),(835,15975452360722967076886),(841,3023177),(842,3481929),(843,3514697),(845,126035018231867610875183154),(847,14610298737421724516418),(850,864771401797632064),(851,1134987379439861884),(858,15975173130948530405397),(860,3449175),(862,3514711),(864,262472305979671137239970709570),(866,1333227121535123462),(867,23891435597),(868,1143994578694602878),(873,3514721),(874,963850593599782998),(877,1396163717401862163),(878,3449189),(879,3481957),(889,3481969),(890,1008886589873487968),(894,810728206269186100),(895,855785096552480918),(896,5131994387421347914125508652728356),(898,1265575274214080580),(899,1008928926440464542),(900,195720318058549),(903,229252738285621),(908,4686036009554215944240),(909,1941645),(915,105563720646689),(916,1585320400853245984),(917,7221384605554088682794637695565828),(921,104465887043719),(922,8389099573),(927,15237447501881062907935),(935,11437553318590417379350),(940,65969227129989470451483838311808991253),(941,14647106643980540108804),(944,972894631594336349),(946,990910679572062229),(947,7121280982050014674960),(948,65894242622850078675615876),(950,238050777153553),(952,208915598884924),(953,1013422626436186257),(955,193520556818464),(957,1540278906820018231),(961,15906414739),(962,14021128846213328175164),(964,1711563579859804237),(969,14020088513050674995245),(974,15385431335370928914517),(979,307041169708493863709275947074),(988,1148541615004549255),(993,14647097636781151133702),(996,53332152672278),(1001,1139531666501050516),(1002,262470492037476332793191841829),(1004,77075810226508334890238102),(1006,202318528651281),(1012,153937466523655),(1017,202316515500080),(1021,50583374045264),(1025,1139534412930908308),(1027,1013431426019229760),(1030,2892057),(1032,15385733114479583600708),(1033,14093884498194169839678),(1034,14093884498192558907423),(1035,12618104422856248696854),(1036,76473782471591076919165086),(1037,1148524020670759074),(1039,3416421),(1040,3023205),(1041,864796144030818462),(1043,9408812373322977894598),(1044,3383639),(1045,2810185),(1046,1481735960290443286),(1047,3383607),(1048,279253416017133590),(1049,3579091739247865643088),(1050,14093884498192760234015),(1051,3416445),(1052,309521886338974382107604516944),(1053,309521886338974382107604516896),(1054,187473980727316),(1055,140203706269907),(1056,32039670540121858879045636),(1057,4353854987594686005270),(1058,12655038443398636167190),(1059,1540282755446104086),(1060,983027758704023976657954193412),(1062,175926223028284),(1063,8117526762517664243845),(1064,1139531664957309109),(1065,3383679),(1067,53330877743140),(1069,37783433390989184003178576),(1071,9335065932723455115348),(1074,13540387581146570522690),(1075,1265564827913945120),(1076,292183169190877664491052728342),(1077,314473646569853338256736239648),(1079,14020088509751603200059),(1080,77075810226508329185181719),(1081,3416405),(1082,8301904129064732893346),(1083,106113677393950),(1084,1387137825643855877),(1086,3449173),(1087,1013428127752511638),(1088,139104999874753),(1091,14093884496543291547703),(1092,122060220833942),(1093,43985162993686),(1094,7464798320405253933118329161383968),(1095,262470492037476332793191841836),(1096,103366442524819),(1098,14027366532),(1099,8302007728900203085969),(1100,1148557008100139191),(1102,19864756262),(1103,105015844151461),(1104,3416373),(1106,46734747541524),(1108,53881774448660),(1110,229255422582804),(1111,29058400278),(1113,3514709),(1114,25692699239112873404039188),(1115,819742003734659205),(1116,14093884494344469831742),(1117,229255959896100),(1118,139104999973045),(1119,195726291075125),(1121,1603345245595672612),(1122,118761551470739),(1123,38386863152510234679238678),(1124,2531625),(1125,163284725137456),(1126,292768063861080096),(1127,972895729025867926),(1128,972894631594852445),(1129,3137879),(1130,11806488200064138477599),(1131,3449161),(1132,436900846270709792),(1133,53332488536096),(1134,436900846270726176),(1135,140204713033950),(1136,38387896201690914952200230),(1137,28253487174),(1138,8377090783557078151546504613707863),(1139,950360688592978068),(1140,3449129),(1141,3023145),(1142,486432743442661412),(1143,959382182505381981),(1144,1932097572764778528),(1145,309521886338974382107604418637),(1147,114861087508183985141809188),(1148,100617461989524),(1149,22012502021),(1150,4280059003001081823300),(1151,11437553318590417354790),(1152,11806488200064608370720),(1153,11437512784544503603238),(1154,195720855175173),(1155,67103352950430147561316502),(1156,162731278073894),(1157,32038674285319895036256262),(1158,1139511873076895877),(1160,38388006895662307465281567),(1162,12617996332616766767159),(1163,287221736446443471758726299680),(1164,25692072022796618007199776),(1165,193520556802080),(1167,1148555905367113890),(1168,309521886338974364513270726688),(1169,59380137754641),(1170,130857051930663),(1172,229256563794005),(1175,53332622344209),(1176,186923151433810),(1178,1720444883154100286),(1179,869298093920936096),(1180,15385147574503101579341),(1181,846777897297813668),(1182,22012502086),(1183,1387155418165714980),(1184,1148524020201087151),(1186,4612222006162847604756),(1187,15200680126069894455316),(1188,123314344747336099095494722),(1189,869298644079460514),(1190,103915996954786),(1191,1715907196182986784),(1194,3984933619668022067232),(1196,4462669912998103529003875082322060),(1197,9335043396581295685780),(1199,20736901140),(1200,2924873),(1201,29140279623700),(1202,2924841),(1203,3468379734763266039839),(1204,103366375415941),(1205,828761849185280148),(1206,16980287669),(1209,69824827482160),(1210,195721458909220),(1211,103366375415972),(1212,35738288832529),(1213,104465887043734),(1214,169328347856916),(1215,1950105371452784676),(1216,35062243352584859074871316),(1217,153935319138311),(1218,1396185707164639263),(1219,9408852893623251124383),(1220,2398355979149565411348),(1222,12618144956902162473030),(1223,27917582353),(1224,8117549294262783934612),(1226,12618104419006816870422),(1227,21542207510),(1228,292766964349403158),(1229,153935184920581),(1230,19864657958),(1231,626465670073296029052153798805),(1232,208915598884956),(1234,68725651447890),(1235,4686022498755199877167),(1236,14497095863),(1238,4280131067739663286308),(1239,9408839372378203242655),(1240,1603345246266482724),(1242,15237542093418975084594),(1243,7932964725840985636894),(1246,67103352927916547201744948),(1247,1540278906819895303),(1248,202317387915335),(1249,77076142290422957662797969),(1250,35738154598417),(1251,15101255864),(1253,14093884498192089202719),(1254,15101239480),(1255,117658348609669),(1256,77077359820568918949675170),(1258,572025877857533988),(1260,1013430327178879174),(1262,139103321915573),(1264,106115557081250),(1265,1585336894332592145),(1266,186922681647124),(1267,103366643876021),(1269,114912656941200),(1270,23018913860),(1271,7248314385),(1272,186922815889428),(1273,7121271975400449523872),(1276,19864756260),(1278,1013428677374484640),(1279,1013430327178879136),(1280,19864657968),(1281,124252263604263),(1283,58337533813964226061156497),(1285,1010274529158647972564272996414),(1286,9261134820897629528224),(1287,1130504673687797908),(1288,7121289990347775271057),(1289,869295895300309140),(1290,18791702550),(1291,855785096552530095),(1292,58337607600940520094040209),(1293,9408708773487305965734),(1294,1013431976379195542),(1295,1139531664621568148),(1296,563003284097826848),(1297,38388006981259840262373424),(1298,1148548760152293542),(1299,22013321296),(1300,22012264465),(1301,6652892820490117434801814501474308),(1303,828762948696719495),(1305,572004985794387999),(1306,76773873924016205959708820),(1307,24696938576),(1308,292760366474231825),(1309,9408852906269715611798),(1311,948300457841229042642370093078),(1312,1540295950055694355),(1314,22012403792),(1315,14497095861),(1317,138548129792049),(1318,116557896908849),(1320,37782953658532082238308398),(1321,828762948696924319),(1322,100617461858341),(1323,131406673617100),(1324,19864518673),(1325,436896997308899381),(1326,522468140014780496),(1327,1135023659967586357),(1328,105562780467249),(1329,140204511576263),(1330,1148548761762971814),(1331,11438129865658947002390),(1332,6288012497296733535484001439195157),(1333,1351821),(1334,193520556802113),(1335,972895731105456151),(1336,4462655056205441690649825123549268),(1339,8117414170329366134932),(1340,1878069771338743844),(1341,22012502084),(1343,572025878663118940),(1344,414377899525931028),(1345,950362887616233620),(1346,126037453499358649667723332),(1347,14430150840),(1348,140204712902846),(1349,4685968444013389815863),(1350,1139531664621764789),(1351,869296994543485073),(1352,1787965339640979460),(1353,15053020599039849799746),(1354,29058572336),(1356,1130522268155822230),(1357,1950093276959080480),(1359,175926223011872),(1360,24696938544),(1361,4021795574920528740398),(1362,869294794445602832),(1363,153937466621959),(1364,287231409033736142291944603668),(1365,14093884494344268259387),(1367,35062427847049946270531604),(1368,1396180759832092691),(1369,869295345343127702),(1370,968380035039142047),(1372,8523538511),(1374,14093884498194169970782),(1376,531460493849042991),(1378,51682885238791),(1379,1148557007630377119),(1380,15348222541916635693063),(1382,990910679573217461),(1383,68725181521937),(1384,8117540287063797440645),(1385,981897982156210240),(1386,8117490733720645304465),(1387,1144034165945630846),(1388,1148524020469465247),(1389,7140254969859233053838438837116960),(1390,47834460512276),(1392,14497013941),(1393,106113676853264),(1394,11437512784544503578655),(1395,138546250383427),(1396,12987070831176964505632),(1397,1711506404651393084),(1398,208915733127228),(1399,14020660519682112651324),(1400,28522061889),(1401,1711436585663029340),(1403,195721459155021),(1405,1148555359906291871),(1406,180326148710470),(1407,12544200348022021038103),(1408,628931877564538085322099245072),(1409,1603345246266236933),(1410,53330676285462),(1411,307041169819196851097472434242),(1412,195720855248932),(1414,114861087508183985142071364),(1415,35666780058377317022613524),(1417,21104029996757999467943174895263260718),(1419,38386973832974677137874966),(1421,1720444884563615838),(1423,959367338091905157),(1424,945892580172179116144766607392),(1425,180326417162310),(1426,16980287575),(1427,10367601624420723245078),(1428,19864616965),(1429,963857187447693335),(1430,26390695247892),(1435,23689691158),(1437,1819512527936503857),(1438,981902380337037398),(1439,119688342092277903713206338),(1442,4686035996358532931639),(1443,7859141737249454276770),(1445,43985028775958),(1446,117110941868213),(1447,1715935236951130180),(1448,28789964822),(1449,11474446839726003904543),(1450,972894631594459268),(1451,11437512783995016241190),(1452,153937466810388),(1454,119860593524933),(1456,1837515932202229766),(1457,123709488111797),(1458,22884696132),(1459,8228216247351033626654),(1460,120960709206164),(1461,972895731105652807),(1462,26390829465622),(1465,15906414724),(1466,1765458338164301830),(1467,153938137702422),(1469,1148538315999994054),(1470,38085258972469627871150124),(1472,4564077015301645584507787325751447),(1473,193520556818449),(1474,139103322153108),(1475,4058720595962860273696),(1476,13221855397),(1478,828761849185075332),(1479,68010268698602297154076817),(1480,12986944724889504325663),(1481,1148555358832550047),(1482,15237542081323005001750),(1483,972895731307823254),(1484,529893954154155098527631556742),(1485,828762948696793223),(1486,869295894025199761),(1487,15348708936173010460720),(1488,56826890406610085869815128988211232772),(1489,9408839382824369012895),(1490,477902286077402023408285507729),(1491,8191322747112879743135),(1492,572022029701013535),(1493,14093884494344268242999),(1495,24696938593),(1496,19864657967),(1500,11363757363133736697901),(1501,563003285909569568),(1502,18791800854),(1503,1013431976379195590),(1504,8389140533),(1505,990910679573217413),(1506,238046415077396),(1507,972894631259168916),(1508,103670074941846170930438166),(1509,217710416314417),(1510,999917878962077875),(1515,4686035980413802307632),(1516,1013431976714764481),(1518,1130534913009451223),(1519,140204511576271),(1520,1148539965267435710),(1521,972895731106570390),(1522,1139528367697477686),(1523,869298094323679380),(1525,202318528774209),(1527,233654610165825),(1532,981901280825409620),(1533,572025876515356727),(1534,202315508604967),(1535,186931808477266),(1536,1013431976446238880),(1537,122060220833927),(1541,1148541614803320991),(1542,1139548158973935725),(1543,1130525566757953671),(1544,1139534415213011140),(1545,990910679572709523),(1546,2576128490155799620174094440783916),(1549,1013428126544740532),(1551,117110270763172),(1553,1860038328989499447),(1557,2398355982998258843670),(1558,10920949905086017208326),(1559,2576128491667288936085707345477676),(1560,1715907196317302832),(1561,981897982156111924),(1562,153937466892319),(1565,202317522280496),(1567,14093884489946423287870),(1569,262470492037476332790507159556),(1571,1477234009930588228),(1574,119688268305299409180672066),(1579,153933708443665),(1583,104465954168995),(1584,38386973832966430800666646),(1585,32989040255024),(1587,990910679707459717),(1589,1603345245595476013),(1590,1441205211435089968),(1591,990910679573102773),(1592,180325745983495),(1593,14020088509751603454037),(1600,573104129866300974307297604586092861423682),(1603,990910679573217484),(1604,1585336894333091927),(1606,2535605765745535260714062871642156),(1609,7010591510957521100935),(1610,202317387923521),(1612,9408979009256023130260),(1613,981897982156128310),(1614,1135026966690889852),(1615,631416522539804525867991203870),(1618,819754093932625941),(1622,101167217795220),(1626,123705863176222),(1630,9408843892471847182400),(1632,9408699769036695945375),(1634,1842018981268070406),(1636,8302039248048468779060),(1637,1657394489108856879),(1642,103370499912668569754288150),(1643,572025878663061589),(1645,262470492295739762522475110406),(1646,123709890871443),(1648,1148555358832697503),(1652,58337460008961986833842192),(1653,9335065932172424085652),(1654,391858252256149559),(1656,1148557008100360354),(1662,27917467668),(1664,9297983259302731743356),(1665,2535563671855448907461402672087084),(1674,32038969451241120420904964),(1675,153938137628689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561419 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9214bc5b70791 0x205408b80a9115e 0x12dc25c87a10e92 0x2ec5ec872d0926) (w 0x1e82231c03b08b6 0x124c25b84b907ee 0xfbc52e43f78076 0x1e541de85910872)) (q (w 0x2f64242848107da 0x1cb41f183f709e6 0x118c01d813b0176 0x13cc09e872c8177) (w 0x15fa1fbc3cf07c6 0xa5c27940bb8176 0xf244fe42978bd2 0xa5c25d84b11866))) (q (q (w 0xc4a14bc7a1027a 0x13e40aa83f9032a 0x210c311834d067e 0xe144458b4b0666) (w 0x1d24619811718ae 0x124c25d84bf0962 0x2c42cf879b0f22 0xef449241958b1e)) (q (w 0xe5c08b83ed1062 0x160427984ef0e92 0x17a4159831105c6 0x1e544e681950bde) (w 0x1e8401d80b10ff6 0x118e14b872d03e2 0x13cc27783bd0739 0x16dc06685a30622)))) (q (q (q (w 0x12dc2f785e9107e 0xf8c2318796873b 0x1e8414b872d073a 0x116c238850288c7) (w 0x4f427984ef0792 0x116c23e850288ef 0x12c41e48c3309ea 0x2d2a244c13d08ee)) (q (w 0x3252248c3e3022e 0x46446a44e58d26 0x111c05d89c68a07 0x160c285814a8177) (w 0xf241cb83ec8a13 0x142c27784f316f6 0x14242f683110a8e 0x111c1ce84b70b46))) (q (q (w 0xe7612f803a872f 0x322436688371341 0x142601d83ed8b4e 0x1e443658c810d9d) (w 0x119c2cd83df0f36 0x148601d850908be 0x2e944f0817303b9 0x14f4167826b151e)) (q (w 0x169c17d813f0bc2 0x1caa0b9c2db0b36 0x207c35c88d711f6 0x269c0b9871d0e3e) (w 0x1d8c3cd87910a4e 0x1e3401d859b0b4e 0xb6c5d341738e92 0x2c4438878c83bb))))) (q (q (q (q (w 0x47c61186ca84d7 0xeec3a4878d0e5a 0xacc16b82e305ba 0x2ac457411f8ec6) (w 0x4b427187490dae 0xf7c08f831b022a 0x124c24e8c9e823f 0x124208fc763023e)) (q (w 0x1cb4055854f8676 0x1e544e187490ae3 0x1e644e6813b130e 0x15c208fc763023e) (w 0x1e5418f8749151e 0xa544e6813b130e 0x1d8c08f89e105c2 0xa541928798852b))) (q (q (w 0x494135829e864b 0x124c22a83e50b0a 0x4b45ce8ba30e5a 0xa543cc83250e92) (w 0x1d8c08f89e105c2 0x219a08fc79705f6 0x9ae0928d1707ca 0x159c2bc89050e55)) (q (w 0x1b2c40f8829085e 0x167c3cd87910d9a 0xe0c34842958162 0x15e45d0833f11f6) (w 0x10bc0b6834d0aea 0x20a4189842d108e 0x78a170c0b10b3e 0x1bb449e89c110ca)))) (q (q (q (w 0x163c29382e10d1e 0x117c01d879b0f22 0xec2ec84dd08ce 0xa562bf83df052a) (w 0x30ec396876d0df1 0x26bc18e81df03ee 0x17bc29e854913c2 0x12743a482e3025a)) (q (w 0x2c43b182950926 0xa5608f857f0f2e 0xe9407b802b0691 0x30cc1e4848500a2) (w 0x7ec29c85ed0962 0xec2de8763123e 0x28a4349855c8057 0x7dc396833b07c6))) (q (q (w 0x149c29e85470056 0x4ec18e81df0076 0x148c626402b8f2a 0x33b4045808502b6) (w 0xfc419d8add08c6 0x1e6c3c887950056 0xec2bf87970bb2 0x47c14a87990b42)) (q (w 0x12240ca872c8057 0x13d42778145079e 0xec2d0802b0902 0x77c08f857f0f2e) (w 0xa543cc813b063a 0x1d2408b84328057 0x289424984bf0696 0x152449b872d0bde)))))) (q (q (q (q (q (w 0x2c418e802b03ea 0x4ec08f857f0f2e 0x652015c2950f32 0x13d439683cf03e2) (w 0x30cc2d08485052e 0x15342f585ef0b6e 0x1d8c01589e10a92 0x15fc3cb85d90076)) (q (w 0xa543cc811f0276 0x56e102837c8057 0x5644178ae50db6 0x315c19988310c46) (w 0x2c42cf81f1022e 0x90c0ad8ae4822f 0x5640728b28832b 0x2b9436d81950af6))) (q (q (w 0x70a072c0b10b3e 0x12140708537000a 0x3b607b80ed08ea 0x2b94072817b1361) (w 0x188c40f882f0486 0x3b404080d30c4a 0x68408b872d009e 0xb5c171881b0e92)) (q (w 0x1e44159830b061e 0x167c2de87630f36 0x4ec2bf87970162 0x1e64293858f023e) (w 0xae015803b052a 0x1b3c072c8d702bd 0x4dc39683e50376 0x11943b189e10636)))) (q (q (q (w 0x1e6454387950076 0x1e32076c02b072e 0x9ac50d87490152 0x17bc2c284930996) (w 0x7540e8872d0bd6 0xe5c3cc80ed03ea 0x2a413540ed8056 0x2a3c3a4872d022f)) (q (w 0x17bc2dc84930996 0xe5c3cc87630bd6 0x47e076857f0056 0x11143ca8465170d) (w 0x2f742f6415f8076 0x132c08b874882f7 0xf940af817b0926 0x1be208bc53d024a))) (q (q (w 0x46c0548c3b115e 0x16e42f684cb0e92 0x14f408b872d151e 0x1d8c076857f023e) (w 0x77c01583970f32 0x6ec40681f881db 0x1e343ca872d08ca 0xb745438a8f0e92)) (q (w 0x3b418782d705c6 0xac1cb87990ec6 0x2ba43ca40ed8076 0x18b424986d7049a) (w 0x45e01d80d5053e 0xe5c3cc811b0152 0xe5c3cc83df0056 0x25044f0411f8056))))) (q (q (q (q (w 0x1e342bf82dd0632 0x47e0768763023e 0x17bc18e854913c1 0x1d2417184cb025a) (w 0x3b40158763023e 0x2b40b68b268057 0x3b62b7857d1306 0x1a3c5ac876514f5)) (q (w 0x119c22f82e10c46 0x1e54284858f08b6 0xec3cd879119ae 0xac3d0849b0afe) (w 0x57e53f803a823f 0x1c920bdc02b0f42 0x1d2408d8835178a 0xd5c21e80a30186))) (q (q (w 0x2f0c04080950dfa 0x11943ca83fb16d2 0xea061c03b08b6 0x13641b241959342) (w 0x1c4431688d701aa 0x28c1a581950e2e 0x124c1fd88890872 0xd2c19d83628377)) (q (w 0x10e41f789308387 0x1c4443e88d70386 0x124c0dd8795032a 0x1e5c2bf80c302f6) (w 0xac3d085a7023e 0x23444d0411f8076 0x198c3cb883707f6 0x81447082450936)))) (q (q (q (w 0x5543ca8c15111e 0x13fc28083350676 0x169c3cd87910a4e 0xec57b858f0b3a) (w 0x1dc45ab85f882f7 0x191437787131342 0x1b8c40f86df0cd6 0x169c3cd879102f6)) (q (w 0x14fc01d85270b3a 0x5540f488ec82f7 0x176c4798c14832b 0x116c63341bb8b4e) (w 0x24a405e89a10f2a 0x126c3318797106e 0x6ec47082450926 0x5ec2bd89110e92))) (q (q (w 0x169c3b1879b0f22 0x150429f858f0b3a 0xec29383df032a 0x117c24b883882f7) (w 0x149c2c785a702f6 0xac3d083df0076 0x1714471871082f7 0x22243cb41958b4e)) (q (w 0x204c05184930936 0x8143358853048e 0x223c0dd86990d1e 0x1e6c3c881e906ca) (w 0x119c2a0853f0b3a 0xec1ef819508be 0x1bc446b893c832b 0x3cc3ca81950ac2))))))) (q (q (q (q (q (q (w 0x149c2c7802b0f42 0x6561a583df0076 0x6ee249849b1379 0xcd427f896106cd) (w 0x70e22d858f0836 0x20e40e1825f0f29 0x14442c384f70376 0x5ec1ef8167032a)) (q (w 0x1e842d3853d0a4e 0x5ee01d858f0056 0x15620cac5270075 0x65439086f307be) (w 0x30c1ef885a8377 0x6540dd813f0f2e 0x1e842d3858f02f6 0x241a061c03b0056))) (q (q (w 0x12843a482db018a 0x314559417b8926 0x45e1ef8116832b 0x28c06287490236) (w 0x2f0c1a386328377 0x2f8c268837708a2 0x70e26a83fb1112 0x70c0eac39d0f29)) (q (w 0x1e840bd81bb01f2 0x47c061878d0056 0x2acc467825c81f3 0x6ec07c874905b6) (w 0x3e6061878d023e 0x1bf4284876103a9 0x9742c5821302ee 0x1e5c24d811f1566)))) (q (q (q (w 0xb6c01587a101f2 0x194a0bdc0c30f1a 0x119c22f86771572 0x1e6c3c8850902e6) (w 0x28c135872d023e 0x1e8407c87970936 0x1d240bd803b0056 0x148427140c38186)) (q (w 0x126c06183df0236 0xac3d080f90f2e 0x166c51f88128187 0x47e2d389a081f3) (w 0x1c420b9c03b08ca 0xf7c202817301ca 0x5ce0f4856081cb 0x33a20bdc5a10185))) (q (q (w 0x1e5c24d85211706 0x5ec0618763088a 0xac3d082cd0e92 0x11942ed885a8377) (w 0x6ec3ca81d50b22 0x1e4452885a707be 0x1e84164803b0596 0x125c0af41bb8056)) (q (w 0x1520afc03b08be 0x1e542228797069a 0x1ae436984dd08ca 0x127c55e871f0e46) (w 0x167401d853f07aa 0x70c0af81ba8387 0x57e01587a10186 0x1e5c24d80b101f1))))) (q (q (q (q (w 0x1e520ddc03b088a 0x57c06181bb01ca 0x1d22072c02b0f42 0x138c396811b173a) (w 0x1e5c24d85211706 0x1e841ef817b0ec6 0x7743a4415f8056 0x11140ea84930942)) (q (w 0x5ec061802b0f42 0x30e0af80e50f1a 0x147c10882a51749 0xac1d187a081cb) (w 0x1cc50c415f880a 0x2394385407393e6 0x27843b886ff03a2 0x169c13f81b3061a))) (q (q (w 0xf8c111417b8b36 0x149c039872d02f6 0x166c2d3876313e6 0xac3d0803b0276) (w 0x1dc20bdc0c30f32 0xacc41b831b04fe 0x2c440b88c70d6e 0x166c2d3817b0f1a)) (q (w 0xec09d802b0f42 0x13d20bdc0c30f32 0x1aec34a85a105ca 0x5ec2bf80b1102e) (w 0x10140af845b0276 0x1e842cd80c30f32 0x113c5ca415f8056 0x158451186c10dda)))) (q (q (q (w 0x13d466483cf070a 0x1e6c3c8848117b2 0x149c2c78ab90162 0x1d2409a803b0892) (w 0x27342bf859b016a 0xac3d0815f0f2a 0x21220bdc0c30f32 0x20a436e8b591606)) (q (w 0x1c5c38587110c5a 0x2f2c18e827f0b8e 0x1d2409a817b03be 0x3e405a82b30592) (w 0x15fc058858f0a4e 0x1e440af8795139a 0x1e6401d85a70f36 0xac3d0859b0186))) (q (q (w 0x30c05d8798816b 0xcec4f78ce88177 0x2d425587490ec6 0x2ec3cb89cd0f2a) (w 0x1e6401587a10a4e 0x33b20afc03b0186 0x3134042808b0a46 0x149c0838add0676)) (q (w 0x169c3cd879107e2 0x2ec3cb80b5094e 0x1e840af857f0076 0x7c4511415f8056) (w 0x116c2c785270e5a 0x11241fb84ef08ee 0x124c01d815f0f2a 0x2d42558749026a)))))) (q (q (q (q (q (w 0x30c3cc80bb0f2e 0x209a015c02b0f42 0xf041de80b5907e 0x11141fd84388177) (w 0x2a9c03f83668187 0x128408d84e280ff 0x162c12a8440826b 0x22c420840a82bf)) (q (w 0x2a1c015805c82f7 0x1e3c093811680bb 0x1e6444480a30056 0x2bc4368411780ba) (w 0x45c24983df09c6 0x1e3c02e8799024e 0x1e4197405d8056 0x45e0618c031112))) (q (q (w 0x2aac447828b059d 0x169c2f08abd039e 0x1720ddc6530cee 0x45c5b4405d888a) (w 0x70e1fd84451786 0x1e3a0e8c13909d9 0x4e44f5402b8056 0x7562f384eb09de)) (q (w 0x77640f88370f09 0x21cc19d852705e9 0xf4c44741f5903e 0x6141b3855b039a) (w 0x22410c422383de 0x4162c781048433 0x2a7a122c4b31939 0x12cc087424d932e)))) (q (q (q (w 0x1f6451a410f81ba 0x5212ac20b12d6 0x265a049c0930132 0x298214ac5030232) (w 0x1ff214bc18503de 0x11e420d42c985de 0x234c44342cd87fa 0x1e2458942cf922a)) (q (w 0x169c5f587710a82 0xb8609e889685af 0x11602283990fc5 0x17ec123857d137d) (w 0x1042172c6db0eb6 0x1a343258cc507e6 0x5ec20642ef8d12 0x21404585f482f7))) (q (q (w 0x69c2e342f5989a 0x4420d3c28b0602 0x11fc42f411181b6 0xc362cf83b28617) (w 0x1472187c5950715 0x16745d543138b26 0x10e2008042864b 0x2ea160c4bb0581)) (q (w 0x164463940bb898e 0xdde2cf84c28693 0x13a21c1c59b1751 0x1654461438b87ce) (w 0xe762c98bb8872f 0x2d21bfc56506fd 0x32b412a40b5898e 0xe8e0f5884884ab))))) (q (q (q (q (w 0x29c21d2c1ed1471 0x12741e5412b8256 0xf2604e842a8767 0x6ea0f5c1eb0e55) (w 0x26d41b841bb9636 0x29c05885130412 0x36413c4209815e 0x11342e440d981ba)) (q (w 0x2b466240dd8b52 0x5fa1e5c0d701aa 0x9b4123417f8392 0x112460541c984de) (w 0x254609426f8902 0x99c150831a87cb 0xfde04580d287cf 0x15dc11d81a706f9))) (q (q (w 0x47a0d3c207040a 0x27fc1c5423b8a5a 0x10ae09c848709ea 0x90a119c38d0465) (w 0x8f415f8247034e 0x2cdc53641a78472 0x12cc00e4433824e 0x85c11c8c1a803b)) (q (w 0x2ec279444185f6 0x11d4242813b193a 0x113e25b844717b2 0x17b2228c4410f8a) (w 0x27642db85e903aa 0x12dc27580bb193a 0x28c2a741d5888e 0xfa43a085831476)))) (q (q (q (w 0x13ac3c381c30fd6 0x10fa231c4b7088e 0x118c531833b032e 0x1fac08a812f0eba) (w 0x7541e787870386 0x3a425b844709d6 0x9c401d8163046a 0x208c17984510006)) (q (w 0x94418887b30192 0x20fc2f681db0202 0x2f344e385830806 0x12dc223843f0296) (w 0x52c25b8a628297 0x32466e846282c7 0xe642f781010eba 0x160c6078a3b0a16))) (q (q (w 0x111c1b9814b02c6 0x162c0dc4101896e 0x7b41998151046a 0x1ecc05484410076) (w 0x327405d84f3022a 0xe643ae84b7088e 0x4bc07480eb0e82 0x1f1405d84f30272)) (q (w 0x111c23a844f193a 0x300205dc1d5096e 0x111c25b80bb0202 0x3a6559875c8177) (w 0x2402080c87f0eb9 0x259a0a5c12303e6 0x12fc3ae8163857a 0x77c18041978926)))))))) (q (q (q (q (q (q (q (w 0x3fc085827f00de 0xfa40288773090a 0x4540918c9d0e82 0x35425984bd0102) (w 0x19ec311875d16b2 0xafc0588c2302c6 0x14624981971012 0x1be1f489790e81)) (q (w 0x1fac091833b1695 0xf3c1f484490e82 0x2c402884f109de 0x2c1c498410b890a) (w 0x58e1f887db1002 0xfc440b877b069a 0x189443980b10b3e 0x9320cbc6231052))) (q (q (w 0x42e058810b022a 0x15ec1b8890504ed 0x91c2b484a3094e 0x207c4178c230db6) (w 0x20c4312862302da 0x167c3ed880101aa 0x45427841d58162 0x14415f806f03aa)) (q (w 0x1be24280b1070a 0x48c27883e90e81 0x13e41bc41d5822a 0xdf40f5842709fa) (w 0x222c5a589f9052e 0xfa40f7819d1652 0x299c22484eb079e 0x20a432087eb0392)))) (q (q (q (w 0x18a40cb881f105e 0x75406a86250c46 0x1214085806f1012 0x13543ed88010162) (w 0xe1402882fb0b3e 0x42e0fe838e80df 0x14a40cbc4e51489 0xd3c13b837107b2)) (q (w 0x128c676808b010a 0xfc4463833b15ba 0xafc05887db1002 0x13b20eac1ef12e6) (w 0x4cc02883cf0902 0x2c415f89790e82 0x18020f6ca330eba 0xbec11c8269013a))) (q (q (w 0x6c5ac41f3866a 0x18b432286db0486 0x2c41b386990cd6 0x85c0f781ed03e6) (w 0x8e43ed87eb04d2 0x1fac4e682bf05f6 0x207c1cb401b83aa 0xdf40ce81550c7a)) (q (w 0x91c121857b040a 0x205c1c4816283ab 0x1a5435e8931148a 0x198c333866910e6) (w 0x22c042834d03aa 0xfc419d8add19da 0x6c22487eb0162 0x13543ed8801057e))))) (q (q (q (q (w 0xe1c0b1401b8b3e 0x33b45228817069a 0xcec1f8859f0162 0x199c34a866310e6) (w 0x58e26a86690d7a 0x17bc0d08549123d 0xacc15a81a18bda 0x2140ea834f0bf6)) (q (w 0x2c456e8ced0116 0x1f6c400833b02c6 0x2024028859f0f0e 0x22d20b1c3f10036) (w 0xdf20f6c8a90af6 0x7ce0f78b29033a 0x40605180a90201 0x9a400d80770fe9))) (q (q (w 0xeaa00dc23905f6 0x2ec3fa844900a2 0x11242d1801b1012 0x6e00d89cc849b) (w 0x2ac4123820503e5 0x16dc2a38c9c840b 0x81415985ed0bde 0x18a44178641030a)) (q (w 0x1bc06a81ef0c46 0x1fd42cf80b100a2 0x200400d88090176 0x6e12681150fb6) (w 0x33427683ef17fd 0xa5408a875d0972 0x2ec404844701aa 0x1be177835080a3)))) (q (q (q (w 0xf4c1a58051015a 0x29141b183cf07b2 0x1f6c400833b0b2a 0x1a5c0f788b30c56) (w 0x6c3f581630fea 0x614330824280a3 0x4040498a82819b 0xdf414081c90076)) (q (w 0x2f400180170bf6 0x6a43ae827f0972 0xc040b6816902a2 0x7bc0c281870a06) (w 0x111c3c387db1002 0x19a455886430d06 0x20242ce82bf00a2 0x1fac0b187f50176))) (q (q (w 0x291c01d401b8036 0xe541fe899080a3 0x13d40a2841d0846 0x406040813b0902) (w 0x2f41f0801d0015 0x20244c2875d0972 0x4f411387f50176 0x20bc32081871496)) (q (w 0x4044be86550cb6 0x14ec0ab85970fd6 0x1f143c3805103fe 0x227c11b401d8036) (w 0x2ee1f3832113ce 0x2b7404082a10276 0x14ec01d810184ce 0x111c22487f50fd6)))))) (q (q (q (q (q (w 0x6e00d87c5003a 0xa844a68b9904a9 0x2e3411880050006 0x82c13187870102) (w 0x59c44e401d8076 0x28c055825b0ca2 0x1acc316864501a6 0x111c3fa801d13e2)) (q (w 0x82c13184490fd6 0x7600d87b30076 0xfc400e808d1149 0x111c22487f50fd6) (w 0x1acc2bd897e803b 0x58e0ab82e71152 0x2b8401d41a9811a 0x7400d87b30352))) (q (q (w 0x2e3424082868393 0x1ecc131820b11f2 0x7243f5801d0036 0x9bc2aa8808849b) (w 0x1d7413b85510752 0x31c4384836706c6 0x108c3fa8335186a 0x18ac34b86f916d2)) (q (w 0x1914240881f10a6 0x280431e863b0c86 0x9343cf80830112 0x743ed880103de) (w 0x93604081c90fd6 0x934128c9a90f89 0x93600d87b3003a 0x5143ae83e90489)))) (q (q (q (w 0x1d0424084f509de 0x2cb41d281150232 0x944570879f02ae 0x1ecc00e81c90fd6) (w 0x9440f7824d0036 0x6e00d87b3003a 0x3a200ec05f0045 0x17a2011c0a30156)) (q (w 0x1b5c56d40e98b0a 0x1e7a0e4c49b0d7e 0x15dc159897b12fa 0x1c8c5908c3f048b) (w 0xea41d6898d0d7a 0x197c24d859b09c6 0x9142ee424d8392 0x26341d483b106be))) (q (q (w 0x934365882910a6 0x126c2cd81c90cbe 0x126c2cd8b0f0146 0x25320e4c01b0ffa) (w 0x2e3411889cf14a6 0x9366808ab2848b 0x205c35f862d01a5 0x167c0588251811a)) (q (w 0x9c6560828084b7 0x9ca14ac157127d 0x2b2401cc9310072 0xa5432e88a11166) (w 0x200412d849902ae 0x6c3fe83f10fb6 0x23fa12dc79f0b3e 0x15dc2d7866b06fa))))) (q (q (q (q (w 0x2cc4c682cf0d7e 0x214c5054273962e 0x24c441986a907ae 0x9dc139834d1292) (w 0x167c1f8815902aa 0x2c5c05980b7057e 0xab454d86be8167 0x2c40f7859f102e)) (q (w 0x2c406a4159824e 0x6844474273824e 0x1ca413682b30576 0x1a0c36b8a9f18da) (w 0x1254139862b0c5a 0x49c0ac84930932 0x116c53b415983de 0x1f6c40081588343))) (q (q (w 0x56600d87fd0f0e 0x1654059817d030d 0x202424d82bf0676 0x1f6c40081ef02b2) (w 0x2ce2cf801b0ffa 0x1f14028c44b00a1 0x6c20284250166 0x7ea059c25b042e)) (q (w 0xc6c0d98455141a 0x67a0acc2dd063e 0x2cc3d982650f0e 0x1014212805082fb) (w 0x2344b140518036 0x45409b8a4b00a2 0x1dda028c7c502fa 0x1ff440b88290d96)))) (q (q (q (w 0x25a4126417d8036 0x5f408d82a10eba 0x166c01d820b0046 0x5f600d87fd0936) (w 0x5f424d859b04a1 0x2cc3d9801b0ffa 0x28c07280228367 0x46c3ae82db0366)) (q (w 0x24bc3a082650f0e 0x6c3fe849b011a 0x39605987b302fa 0x278400b81710d4d) (w 0xb6c5d2851304ba 0x1d7410982111292 0x28c05580230392 0x1d040728aa9161e))) (q (q (w 0x5f42cc808d125e 0xfc43c387db1002 0x2cc3d987c504ca 0x144404849b0b36) (w 0x1d02028c01b0ffa 0x2a5434c40e580e6 0x13dc1cb417198e2 0x1abc43986df173e)) (q (w 0xb220bec33b02ae 0x1bdc4848281039a 0x1a4434b86450e1e 0x5f401c8c470d32) (w 0x23c04381710bf6 0x1f6c400833b03da 0x7bc00d87fd07e2 0x112a01cc15700a2))))))) (q (q (q (q (q (q (w 0xec5708405084a 0xe400d80b30f66 0x14600d87fc8073 0x28a2043c27f0341) (w 0x1ce40fa808f8d22 0x1de415089e70776 0xd220b8c33b0b2a 0x1a24459864b0e2a)) (q (w 0xc4420835113ca 0x2ca41b183d907a6 0x1bbc2b0818501a6 0x7bc312863d0d22) (w 0xcec2ca81f50a4e 0x6863f887cd02fb 0x1e5c0d081710f79 0x27743fa41718352))) (q (q (w 0x112c0d4879702e2 0x83c4204171880a 0x5c62d081708367 0x4ec15082670175) (w 0x20431087ef0177 0x7263de808d0f2e 0x98c105824504a9 0x21bc11141ed8ef2)) (q (w 0xcec2ca85270226 0x1c4c40f86ef0d2e 0x1b8445981930dbe 0x2cec1be81848227) (w 0x1fc415a884c841f 0x53c322819d0d0a 0x7b43d542118f9a 0x1e5c17d82110427)))) (q (q (q (w 0x84a108c0810352 0x53c1088283041e 0x1e5c17d87f10f9a 0x204322819d0352) (w 0x6120a7c08b010a 0x260c0b6824305fe 0x53c0f687ab015a 0x6a43cb82fb0102)) (q (w 0x5f4322862d0cd6 0x2cf20a7c7f10f9a 0x43c0a0c1450282 0xabc0de809300b6) (w 0x28c39c8755090e 0x34c17b81150232 0x18843f7817101ae 0x1fd431681a90f2e))) (q (q (w 0x2a4109405b829e 0x45409780d50eaa 0x1fd402d8081037a 0x1fbc17d862d029e) (w 0x16e0d487970c42 0x6f409c8a290e71 0x16c31086990fde 0x20404681c90f2e)) (q (w 0xf6c236410f8676 0x29141b183f30752 0x18a4439869513ca 0xcec06b8a810c4a) (w 0x16cc0a0414f89aa 0x53c08a8141917a 0x43c0b887f10f9a 0x6a43cb82af090e))))) (q (q (q (q (w 0x121c0a0414f8fea 0x53c39c8139055e 0x43c0b881a90f2e 0x1e5c31087ef0fea) (w 0x5060d0810f8352 0x53e2bc8af70365 0x5c40a08a470f79 0x24c20a0c1a90f2e)) (q (w 0xcc0a785f5189a 0x1b8c52283630752 0x72402d86990d66 0x1fc43e680850116) (w 0x2d82019c10f0676 0x15e4498414f998a 0x22720b8caf708d2 0x1eac12486670c82))) (q (q (w 0x1e5c2bd856d03da 0xbec01980810352 0x29141d4814f006a 0x16c34c83630f9a) (w 0x136c19d81410392 0x5040e4805b0dc6 0xce19d8595021e 0xa2c29a82930611)) (q (w 0x30bc55e405b83ce 0x20dc49c88530f26 0x1bbc37682c30572 0x169c2c785530e32) (w 0x21ba087c3f10b36 0x50614182b91862 0x1e4c38b86450339 0x13d20d0c5a70b1e)))) (q (q (q (w 0x116c2248c95079e 0x1e5c0738749025e 0x149c0f7879500ba 0x2bc0b741b38076) (w 0x18d42cd8b450746 0x2bf41a7816e8393 0x7242ed8b1305ca 0x235c594818515da)) (q (w 0x19ac32288371052 0x1be437786ed0de2 0x193432486350366 0x6843c8879b0a82) (w 0x163c29381ef0282 0x1743cb859b0076 0xbf455341b38f2a 0x614576863502de))) (q (q (w 0x18b432288370c92 0x1be437782c3057e 0x1e6c0d985530e32 0x149c0f781410342) (w 0x1e5c2cd803b0b1e 0x223a0b7c79500ba 0x119c24d89a712e6 0x1e443cd879908be)) (q (w 0x1e5c3d0859b0b4e 0x6843ca816f00ba 0x149c0f787a10282 0x15820b7c03b0b1e) (w 0xec29383df01a2 0x9bc3a440d183de 0x10220d9c62d186a 0x6cc37c8c950fba)))))) (q (q (q (q (q (w 0x5bc06887990892 0x149c22d805d0f2e 0x3232068c7950076 0x26840e683ad07b2) (w 0x1be438b8553192a 0x2ac14181b316da 0x4643cb82c5034a 0x9bc13487490732)) (q (w 0x163c3c8879b0b46 0x149c22481ef05f6 0x2443f4416f8076 0x187c2498a410bf6) (w 0x332c097864d09da 0x20a437987491652 0x166c073862d0c8a 0xf3c38b870b0e26))) (q (q (w 0x174511811f0f2e 0x5bc3d081a10282 0x1e443cd84490902 0x7bc01d85270b1e) (w 0x1b4c536405d8f2a 0x1e641ef85610dee 0xec29380d100ba 0x63c378405d83de)) (q (w 0x24601d85270ac2 0x13c0e280df0df9 0x3dc209802f009a 0xa0c14585f501e2) (w 0x116c626837104fe 0x1e140408b03010a 0x20dc0fa85fd0326 0x1e6c3b18873103e)))) (q (q (q (w 0xec293858f0f22 0xa0c681840a81a3 0x13fc37081131166 0x734288884109ee) (w 0x59c1a580350a7a 0x6140ce83630aa6 0x18f434886ef1652 0x37e0f785270b1e)) (q (w 0x1cb406f813901a1 0xf641e983e30f32 0x1e6c19d809107be 0xee0f7803b0f22) (w 0x172048c16b16d9 0x310a015c02b0076 0x169424982331482 0x2c8a01dc5eb0bde))) (q (q (w 0x2654123405d869a 0x3462cf882f1052 0x13d2089c3450845 0x4bc4fe416b87d2) (w 0xfec08b8b5482df 0x63e31f8a58822f 0xfbc1a58b651261 0x1e4a0d0c43b087e)) (q (w 0x163c14581e7129e 0x1a341d48350834b 0x6ce662836306ce 0x14fc60a852f02e5) (w 0x19140bf41c587be 0x1f8a0bfc1690cd6 0xb6450b41c98066 0x10c023800e839b))))) (q (q (q (q (w 0x11e54880d48087 0x79e08d849d053d 0x7b640f882903d5 0x442107c3470841) (w 0x44654781f705aa 0x7de1fd84430a61 0x660d680190725 0x28a4033861b0d31)) (q (w 0x11f408941ad87c6 0x56e103815a8423 0x83c22d83df09bd 0x273c065870700f2) (w 0x124c08184370896 0x17ac2f785830b46 0x56408a84d505ba 0x35431686d70a1a))) (q (q (w 0x95c12c80410146 0x1060ac811505ba 0xc6403cc1df1401 0x35431489e10c82) (w 0x2504286825d0146 0x56408a82dd18be 0xb7402085850bd6 0x132c67040418056)) (q (w 0x81e5a9898482b3 0x126c434857510d5 0x26143328814841f 0x170c45f84228427) (w 0x2fc00a422388b6 0x1e0c4ac40bf818e 0x160c22b827d0842 0x2340a140c781ea)))) (q (q (q (w 0x1a4453d41438b26 0x57619f808902ba 0x10e2119c46503b1 0x26941a5849307de) (w 0x3ce23280f304be 0x545e183fd0015 0x112424083e509ea 0xbc01a893d0f5a)) (q (w 0x1ec3978aa5185a 0x197c34b899d14b2 0x140437186e10c8a 0x1ebc015826902ae) (w 0x2bb2005c58f0a4e 0x1ed413f8335169e 0x27460583c90846 0x18b461a874b025e))) (q (q (w 0x31ba122c58f0a4e 0x91437184ff066a 0x1eaa122c58f0a4e 0x916240824500ee) (w 0x18a437888d700fd 0x49c1ef8af1192a 0x1fe10b85270c42 0x1fc3d684490489)) (q (w 0x8f400582670f46 0x280c2ad400b880a 0x235c379818506c6 0x1c5c38887130c8a) (w 0x4e41e4827f0ee2 0x108c19a89ef0e5e 0x1124293809d0902 0x1e8c0f7807f0f5a))))))))) (q (q (q (q (q (q (q (q (w 0x916202823d04ce 0x9360f888cb14b1 0x213c64d83470599 0x9fc126872f07d2) (w 0x51427a83cf0e6a 0x149c224813b0902 0x88a128c02b02ae 0x207c53c88ad0102)) (q (w 0xd449e422382ae 0x18f4348899d185a 0x1684111425782ae 0x1cd412dc28504ae) (w 0xac13482510f5a 0x2c2b984f7048a 0xe6a005c5270f5e 0x2e140fb8c110452))) (q (q (w 0x7de3d586210f5a 0x1eac0fb84e104d1 0x2e00587b3164a 0x2d62a383530169) (w 0x61c04081511005 0x1a64316864505ee 0xac5678a290f66 0x27f20fbc1ef0352)) (q (w 0x225c4ff8c9b07d2 0x1cbc3d584470272 0xac31087ad03ee 0xcec0d4857f0f46) (w 0x50a0fbc00b0f52 0x99c2bf8ca5107a 0x8220a1c0250072 0x251c4c08945155e)))) (q (q (q (w 0x9401c846507e2 0x16a424a883a8413 0x144c0488cc48453 0x8241148a93111e) (w 0x255414183dd07aa 0x2f0402d8a21064e 0x50c3d181ef024e 0x149c2ca87af047a)) (q (w 0x16e012803908ca 0x19140d78b290091 0x6940aa87170246 0x223c306828b0f26) (w 0x50429f85410c8e 0x7bc2ca85a7021e 0xe423084690a4e 0xd341b14049804a))) (q (q (w 0xcec0fa869101be 0x16543d7823d08d2 0xfc44d280250072 0xe2048c0250072) (w 0x2b12087c02503b2 0x12fc2fa874b0232 0xf4c2788c4d0926 0x1cbc09c8197079e)) (q (w 0x116c02487b5159e 0x2440458085021e 0x1eb40d4857f0f46 0x9401c852700b6) (w 0x8f400587a903ee 0x204043400b8f5e 0x7d42fe81390f0a 0x149c06f881f106e))))) (q (q (q (q (w 0x1e8c2ca87af047a 0xf640d4802b0676 0x1cbc1ef87ad07a6 0x271c5f2404987c6) (w 0xf7c3d680490f66 0x18843d64049880a 0x2f94012805b938e 0x149c0cb4087880a)) (q (w 0xac02480870f66 0x2a12024c7a30352 0x1a441518a8d08b6 0xf7c0d48a450056) (w 0x2f944e387ad0676 0x16a043c049080a 0x16e0d4802b084a 0x1d9a048c4651349))) (q (q (w 0x2044f381f5011e 0x4ec05d82a10642 0x1eac1f880910f5a 0xcec0d4802b00b6) (w 0x12404387b30b2a 0x1fc01540498016 0x16e11e87a31782 0x20dc42981bb0f09)) (q (w 0x1a44347811b103e 0x119c22f836711b2 0x21e2c785a71072 0x27435b88ad0055) (w 0x168a047cba10102 0x23c21040918016 0x117c2338335067e 0x2ae441c808708b6)))) (q (q (q (w 0x8f42cd849b0b4e 0x163c29383df0f5e 0x1cbc55289c2810f 0x55c39a892304fe) (w 0xcd4477408f8a4e 0x4944f78955021f 0x279c1dd872f03e2 0x23c015809d0542)) (q (w 0x149c1ef80870f6a 0x1ed4670874a810f 0x23e249849b093a 0x1b945d0859b03c5) (w 0x1b4432588290de6 0x2374271834d0d96 0x2e743a5414387be 0x696092811b0e5e))) (q (q (w 0x1b340a188370209 0x2364271833f0672 0x21c2c1808f034a 0x2c943d9852700b6) (w 0xf7c04884450f56 0x1ebc11e80070f5a 0x273400580490f52 0x2e00580490f52)) (q (w 0x7d44ba808114a9 0x12619d8595103e 0x20446b8a270845 0x1b44e283e30cfe) (w 0x540178c2c80b7 0x18f452c8731109e 0x1cd413f82850446 0xf943e081570a4e)))))) (q (q (q (q (q (w 0x6a43dd84810892 0x1d9438440879782 0x296431e881f115a 0x120404381390e62) (w 0x149c5e087bb0892 0x932043c1570352 0x273439b808f87c6 0x21c132813b00e6)) (q (w 0x2c293800702ae 0xa1c5c640878352 0x112460f8481013a 0x1f1a048c20b04c6) (w 0x27e20a1c7bb13aa 0x50c426867f11d2 0x253450b82b305da 0x23e4118815104fe))) (q (q (w 0x24400388750416 0x189c50a414384c6 0x696159884d0cfe 0x262408a80690e4d) (w 0x24ec4f38a6b113e 0x21d40f781a504fe 0xacc040800704c6 0x33f2034c0930e66)) (q (w 0xdc03487bb0092 0x28bc060803d0146 0x2440a180810126 0xac131820b10ea) (w 0xde0058007010e 0x7bc2df863d1401 0x6a43dd8487007b 0x934308801880d3)))) (q (q (q (w 0xf8c03680670312 0x1cdc30c86810246 0x280421586430c82 0x1f8c0f787ed088e) (w 0x1a404687bb008a 0x6fc015805702ae 0x6c00581bf0bee 0x98c4ee4019806e)) (q (w 0xdc00d800b0032 0x1160d487e28033 0x92a02bc1a90f75 0x2040158011007a) (w 0x2e1423f8b2515c2 0x6c00c8449139a 0x5200cc00b006e 0x25344b488911736))) (q (q (w 0x82c131800714a6 0xf66628290806f 0xadc2f7810309cd 0x250450d819f0a1a) (w 0x98c13d821505ba 0x4540b240678416 0x1a650d8167033e 0x2f0c036c0bf0659)) (q (w 0x1b2043c48d0436 0x138a048c0bf098a 0x2bc419984290da2 0x1fd40ab83df14b6) (w 0x3065e0812703de 0x158413f85831819 0x1be42468a9f0842 0x1ad40408681066a))))) (q (q (q (q (w 0xf7c1e38af110ae 0x3040df8157008a 0x40e01581ef024e 0x1f1439a852704b5) (w 0x92c0d4821d0f76 0xac13281030f82 0x28aa0a1c00b04c6 0x19bc015418980ba)) (q (w 0x2f7a0cfc00b04c6 0x99402b41a5898e 0x6be00582630056 0xf7c35a8af10ac5) (w 0x1fb40ddc1ef024e 0x6945fc41d9811a 0xac41d085d308f6 0x67c04681d90b62))) (q (q (w 0x2c131802b000e 0x21a0cfc1af0286 0x67c043c3fb088a 0x236a0cfc1430016) (w 0x696093843314de 0x149c53c828504ad 0x6943e281570e6a 0x1b20d2c4250bee)) (q (w 0x116c5b48bc3012a 0x67c22283fb034a 0x994131802b0286 0x124c46e406d8016) (w 0x50e21e843b0696 0x28c14f8b6b1115 0x6a452f41438286 0xac03681a580ae)))) (q (q (q (w 0x2c132819f04c6 0x1cda0cfc5a300db 0x18c5c1827f0776 0x18f432188a10da6) (w 0x124c0d481570306 0x9740b3850f02be 0x65416d802b03fa 0x1c28f8191156a)) (q (w 0x63c4f14063888a 0x10602087370fda 0x281a0afc95f12f9 0x1040c88007031a) (w 0x1c28f802b02ae 0x63651780928083 0x147c020820b12d6 0x11143a98445000e))) (q (q (w 0x94c12c404180c6 0x6a4015406385ba 0x25aa0cac20b031f 0x28bc0d4802b0126) (w 0x104003851f032a 0x1b42d1800b00da 0x18a40dd80d68083 0x18840938af10056)) (q (w 0xaa0cac7bb0fda 0x10940d7c1a90c42 0x1be4158888c8377 0x69432286d10b62) (w 0x6540158a0115e2 0x188409381ef07be 0x67c22281bb0f76 0x109400580070082))))))) (q (q (q (q (q (q (w 0x67e09383148083 0x69622283fb0285 0x67c4db87bb0236 0x67e1ef80a302ae) (w 0xaa014c029163d 0x6bc02080fb033e 0x7344a5419f884a 0x1d720d7c20b12d2)) (q (w 0x128414f41bb96ee 0x1faa0ecc3df0236 0xf7c0d4811b034a 0x7643f641a58eba) (w 0x10dc44c81a90ea6 0x31405189a9150e 0x71c01a890a83b3 0xf7c44581650666))) (q (q (w 0x10942fb81c782ae 0x1cd4142828d0146 0xac06281d9034a 0x10405f819f035e) (w 0x7de003800b00da 0x95c3a984450445 0xa140fb811b0352 0x10942fb85270e6a)) (q (w 0x6bc01581d9034a 0x31400380bf033e 0x106036800b0082 0x622062c0ab03cd) (w 0x20dc34b8b09020a 0x1b1431e8643103e 0x29c05785fb0c6e 0x1ce409b8072814f)))) (q (q (q (w 0x1c05380738f7a 0x2b9c020806d0016 0x5742cb83df0b7a 0x29e0ab85271246) (w 0x1b4005800700e5 0x55c29389230082 0x62441581ea80e7 0x140408280830ada)) (q (w 0x20dc53c88ad09ae 0x55c12b81c7103e 0x149c0ae83df0b2e 0x2be39a8285051a) (w 0x2bc51b88211611 0x16f457380a700e6 0x1ce1ef859702ae 0x62424a826b01c9))) (q (q (w 0x4b404180891002 0xf7c062875d0f8a 0x18b468b80e4814f 0x1f1409680a70d32) (w 0x29e1ef80c50eba 0x8844ce81fd05f1 0x189431488a10c82 0x1d7416d80a701a6)) (q (w 0x87406287c515ce 0xf7c2cb8157042e 0x80401a8c2c814f 0x1a54110899d127a) (w 0x189431488a10c82 0x2be2cb815701a6 0x4c450f871b018d 0x31e154848d1102))))) (q (q (q (q (w 0x1f8c3fa80af0102 0x1c05385f70f7a 0x1cc0d4806d0016 0x29e10b80410206) (w 0x1ef43f180c70fe9 0x23c432140af8102 0xa9440481810936 0x147c03182db025a)) (q (w 0x87406287c50eba 0x85c00380cf015e 0x19044ce40c78146 0x9744be81670cb6) (w 0x1d7401182db03fa 0x85c10e80c50f8a 0x45444640238146 0xc6418d858503be))) (q (q (w 0x4d43aa82db1566 0x1fdc01686d70df2 0x1fd428f8063054e 0x28c06380230f7a) (w 0x1b40058007014e 0x1cc0d483df02ae 0x8e10b80410206 0x13c00a807d0a3d)) (q (w 0x4dc07b80f1109e 0x1ef45e087f4805b 0x1ce295817280c7 0x7ea03ec2db1925) (w 0xc5c42780f7036a 0x29e04d800713c2 0x31e105809d1719 0x27c12a80370195)))) (q (q (q (w 0x2d3406380050006 0xdc2258ae0806f 0x1b402080230056 0x23da011c0190016) (w 0x149c2c7881f106e 0x1245a387e4806f 0x7bc10581870c7a 0x5444a6893a8083)) (q (w 0x82c01f80070082 0xfe00380670f7e 0x294c04f8a550081 0x39c2258757018e) (w 0x7bc3ff87ef0416 0x10601f800715c2 0x1ae44ba833f03d5 0x12ac38e871f103e))) (q (q (w 0xacc05187571396 0x5dc3998a2f00fa 0xadc2cd87f90126 0x7344a5897702a2) (w 0x1043df80070416 0xfe3f7803f0ffe 0x1060128b250fc9 0xfe3f7803f0ffa)) (q (w 0x11141fd80290121 0x2fc0c68b8c8053 0xfc105890d00cf 0x19e105806680db) (w 0x1241e983d901bd 0x1efc293833b032e 0x1b40288067035e 0x1c01f80290fca)))))) (q (q (q (q (q (w 0x63c014c7f90fa2 0x2f044d487be807f 0x4a419c84a88093 0x2a9c6388631085a) (w 0x60c32680350062 0x1adc5d88a59185a 0x55c312863d0d22 0x315c016873a8063)) (q (w 0x1afc2fd862d005e 0x12ac4d381eb0c9a 0x1f4405580690ffe 0x9fc5e087bf0ff2) (w 0x15b439a8285051a 0x162c2cb85270a02 0x55c4ba83350842 0x2acc053833c805b))) (q (q (w 0xb43ab887705b6 0x1c210858b039a 0x11143f78bc10f7e 0x55c4ba83350092) (w 0x170404480830102 0x207c53c88ad08b6 0x12422287ef0062 0x1f4439a828d050a)) (q (w 0xfc3f281570ff2 0x2c014802b1782 0xb600c80230a4e 0x1ff40df80870fdd) (w 0xa401f87e5005a 0xa600c80230016 0x1fbc04381a90fc9 0x1efc5e087fd037e)))) (q (q (q (w 0xa413182650056 0x2e00580190046 0x6623d848f17f1 0x336a011c1ab1785) (w 0x65c67683d3069e 0x11a42938239047a 0xe41f889a508c2 0xcec56e8029804a)) (q (w 0x1fdc402800b005b 0x168c13387c7005f 0xfe0f785528063 0xbc3e381010895) (w 0x1fdc202800b0062 0xbc0b1802a805f 0x5fc37189748063 0x20141ce807b0c92))) (q (q (w 0x1260ab800b03fe 0x5c40c981470d3d 0x20a434a86df1166 0x12432a865b0cba) (w 0xc41a1833b0f86 0x1644017802b03fe 0x167c012803907e2 0x2c11c823d0fee)) (q (w 0x1b7c4ba402f900a 0xad406640318cb6 0x5541be8a910073 0x25d43398c4d0ca6) (w 0x207c41b85fd0326 0xf4c1ec80df10e6 0x5f40cb808b010a 0x8e411e833b0a4e))))) (q (q (q (q (w 0x20242c881ef100a 0x2d8c3e3800b084a 0x12601781a90056 0x1d0c1e784870785) (w 0x1242033c9ef032e 0x149403340698152 0xcec24382af0bae 0x111c5b187c70092)) (q (w 0x1260d4802b005e 0x6a401580fb005d 0x1ffa017c0490ffe 0x18a434a804994f6) (w 0xbc04e87ec80cf 0x1f1c093815e80db 0x1b4005802b03fe 0x1aa036c0810ffe))) (q (q (w 0x19c06a406b892a 0x2da43fb81270162 0x1fb400587ff00da 0x19e3e38335005e) (w 0x1d0c08a832309e9 0x2c413f805b1332 0x1fdc2c583fd046a 0x840058b69083a)) (q (w 0xbc3f6844903de 0x1fb403387c7013a 0x44404405b805e 0xac03387c71782) (w 0x53401787ed00b6 0xac01787ed0f8e 0x1ec68a401180b6 0x191432f8377030e)))) (q (q (q (w 0x1b8c04180890cd6 0x7fc0ab8709044e 0x202401585930a4e 0x8f44e68b2504ce) (w 0x1fb4402800b0472 0x1bac0f1405b805e 0x5fc62380678826 0xa1437186910dde)) (q (w 0x1cd44ba8223051a 0xf7c2cf81570a4e 0x2014005880903fe 0x85c0df802f0fda) (w 0x19c2036c05b0ffe 0x2c45a58115013a 0x1b4015826707be 0x1ffc01787ed0016))) (q (q (w 0x99c509406d80b6 0x5a433a873480f7 0x8944048249073a 0x1ec01581bf03fe) (w 0x1a6408d866b0cbe 0x106405883671696 0x16c3ff83df00da 0xbc3f68021100a)) (q (w 0x167c00882fb066a 0x155c1b3405b8016 0x1a5436f8a010a0e 0x7fc4be865b0c82) (w 0x99c015859702ae 0x1fb4222800b0b46 0xc44be406d805e 0x204036403182ae)))))))) (q (q (q (q (w 0x4402d87f716d2 0x4619a802f0fda 0x163c40f88371619 0x1204024405b8a4e) (w 0xbc3f6805b0d22 0x8b4008845b066a 0x4601787ed0022 0x18f43778bb100cd)) (q (w 0x1cd453c828d050a 0x2014133802b02ae 0x2e743a140498a4e 0x3140ab875f049a) (w 0x1fdc20b807b0056 0xe9c0248a870b46 0x202456b83df0a4e 0x123423c848b0ffe))) (q (q (w 0x843f6878b0902 0x106a024c45b005e 0x89a033c3fb088a 0x99c040802b02ae) (w 0x163c00585a30846 0x19c3fb8b251012 0x1b601780110fda 0x13c06d8a8f1601)) (q (w 0x2043a180f701e2 0x1cd4113892304fe 0x149c2c7878b02ae 0xf7c062875f025a) (w 0x1f604e807a809f 0x11243ff804f0056 0x1fdc592880900da 0x44005804900ce)))) (q (w 0x8601787ed0042 0x1ffc224848104e9 0x2c94015880900fe 0x1fb411c823d058e) (w 0x1f1c01780110016 0x498042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25389877416323669033009156),(3,163),(4,119860593524869),(5,54),(7,119860593524871),(8,17047265406),(9,119860593524883),(10,9798992004),(12,1139532215988371540),(13,16913277052),(14,62871780459304331032797317),(15,7674638256168252850309),(16,17047232638),(17,972894631594934405),(18,16979255381),(19,115461676786389453430644798),(20,32039744336099854676058133),(21,1474612),(22,477429394961866807),(23,17046683733),(24,562987340373835796),(25,14362001493),(27,229256563490852),(28,1000287590675131503744601341974),(29,19084485920310809783537970899201446588888928574862963375128580),(30,2150158273491421298811214424612870),(31,202318529019969),(32,139103254085719),(33,8302007728900404772999),(34,117661971955765),(35,14647975838708622688260),(36,17046683735),(40,16912449632),(42,12618144956902162350135),(43,116561117970485),(45,229256563753028),(46,180326417227855),(48,9408771818932743168154),(49,1135024766727143477),(51,120960709206212),(52,37387086585873),(53,12618104424505784590358),(55,462803294968563560956732422854247677706246),(56,1711537191580508205),(57,24696717357),(59,123709488275637),(60,19865673781),(61,106115020128404),(62,117110941851812),(63,6678284357968230629441),(71,7248052241),(75,990910679572979859),(87,7895764957186119696405),(89,1134975281657454647),(90,140202229817551),(92,968354193227153473),(93,123708011618452),(94,8191327264454925869188),(96,1135024760351629365),(97,122060220833990),(102,279253416688271382),(104,15237402456538739040278),(108,927853684095934598),(110,14020088509750731038780),(111,8437791912168586759033542010224705),(116,140203706269875),(118,45633423802375),(121,972895725401415765),(124,38388006882169101574660118),(125,14429888609),(127,8228238752157246062732),(129,117659824562241),(131,4612235516961729716306),(132,436900845264011296),(133,15237816814092736192534),(134,15385147566806520184885),(135,959382179283705925),(136,549703714644382321117307740302),(137,8117540287063461625989),(139,8191327264458348445828),(142,562985691710218257),(143,208915733127260),(144,176478999117872),(149,544757697290698821731009740884),(152,139104060350657),(159,14093884498193632993367),(160,38388006981259838450262064),(161,7969961829217642086432),(162,1013430876934627488),(164,815249399021543461),(165,1441221704109449233),(167,25995041419526865906999302),(172,1148555358362935455),(173,32038969437731422795522052),(174,59380137893893),(175,29140413841428),(176,118211795779732),(178,29139608535062),(181,8302025743848334164113),(183,1013428677374484639),(185,202317387923501),(188,100067236438150),(189,6896306499370610955911932102082566),(190,37782842960057089762271252),(197,37480611406061045989883948),(201,186925366075477),(202,9371900858125081296980),(203,59379332808769),(204,563017031013113916),(205,53332488224790),(206,19864756269),(208,67103352950408151153942596),(209,1711563579859542061),(211,4237577200660638210330850841612808920594825220),(212,696373),(213,121510330744965),(214,306271165087883276),(217,99135090431223626519977990),(219,123709354033348),(220,1013428677844287695),(221,10331311675253187158038),(222,1139534412930875540),(224,522476936980119620),(225,999920077985456290),(226,500916748137630558942863220994803891691575),(228,14363033686),(232,8302034753247350751377),(233,76472675527315822027751584),(234,421969743245047409947139803579051772362756),(238,1878069771338547260),(240,7220825050611112224958839314137134),(241,13578452024990328553550),(242,153935990145041),(245,881516675482676841161454436356),(246,1032566818708791394366998626308),(249,732892542226427894008379662354),(250,1878069771875557396),(252,1261061225668927505),(257,522465389087817747),(258,51513588722094059210300530315558707222),(259,4686035998005652791327),(263,314472436869247950683319304214),(264,8302007727800557142149),(265,4686035996356385349663),(268,1769950940997263366),(270,139100301221941),(271,314474551308705532734266056724),(277,972894630655205523),(281,68725987008597),(285,7707630123940456203232824573485102),(286,1491011),(289,1396149973036613654),(294,59378996903953),(295,20771337532983820924986806187289886724),(304,767549121592844646420087619588),(312,122105861690096240822771765),(315,1842008532686258180),(316,981897982155833478),(323,990910679572848773),(327,20936679731121633869407527981660815364),(333,1139514621721690274),(334,980559736975376149370165018682),(335,436900846270414870),(352,140202833764559),(358,120411020501188),(360,29058531366),(361,972894631594598548),(363,517290349428484864047483653511424785268801),(367,1148557007495905439),(368,8302007728900203356305),(372,1148522919883980959),(373,391848905400516639),(376,1148555357825917087),(378,309517049787042102961596702726),(386,118760142192820),(389,1139534415615606868),(390,1540282755446136851),(391,23891632213),(393,1711436585125765173),(402,1720444882952609847),(404,9335043411976606220476),(405,202317522141249),(407,896305396087570564),(408,65289853418943272866701460),(409,26390695247894),(411,9335034403677772824780),(416,37480611550193828399554626),(419,13691822212),(420,1711436585126027349),(424,1468220762757849094),(428,117661570228358),(431,38387453493361538668937248),(432,11437661434119002185778),(440,15053020595190753755202),(442,1013430327178879126),(443,1396163716932059143),(445,986407079945846932),(446,262463237744594294381683556356),(447,1603350195075579965),(448,14020088509751603486811),(449,69824827285535),(453,76472860107361394892087380),(456,111225750629473961313321008),(462,1387177408264028205),(473,3579082729298288107551),(476,20736819220),(477,7121289991448763318417),(485,15090697706923750776864),(486,1148557007965921442),(498,120960776315027),(499,106115624247456),(501,2576175536712552971679644323725334),(502,572025878663102551),(507,153937332322309),(511,4686036004055450034244),(518,1531274456545656852),(519,8781650096964708647078),(534,1540282755446259734),(556,140202431127711),(558,11437553347727475515439),(566,307041169819187842248950251586),(569,16980386011),(594,1540295949854367775),(598,2555846082366163931527589801771038),(637,940899719710127775767996104741),(662,2576175536713549185937665373429806),(665,229256563695693),(674,1648386740299874350),(687,169328817659957),(693,1720444884026638398),(708,10957897438628055236630),(746,139102516609205),(753,38387453479834795660148768),(760,1544770410477125664),(761,1769950938648330244),(762,1787965337157812228),(765,1823994134176776196),(769,563003285440045109),(770,202317387898928),(773,15237542059880044871702),(779,3481873),(781,3547409),(782,972895731106177159),(784,12147499094),(787,3449113),(789,3514649),(790,3547417),(800,3481897),(802,3547433),(804,1783483730447679532),(805,14499618272979467206722),(806,1819512527466643500),(809,14942340130748496445506),(811,2531609),(815,3547445),(821,3547447),(825,14020088509751603241019),(834,3547457),(835,15975452360722967076886),(842,3481929),(843,3514697),(845,126035018231867610875183154),(847,14610298737421724516418),(850,864771401797632064),(851,1134987379439861884),(862,3514711),(867,23891435597),(868,1143994578694602878),(873,3514721),(874,963850593599782998),(879,3481957),(889,3481969),(890,1008886589873487968),(896,5131994387421347914125508652728356),(898,1265575274214080580),(908,4686036009554215944240),(915,105563720646689),(922,8389099573),(927,15237447501881062907935),(935,11437553318590417379350),(940,65969227129989470451483838311808991253),(948,65894242622850078675615876),(957,1540278906820018231),(964,1711563579859804237),(969,14020088513050674995245),(974,15385431335370928914517),(979,307041169708493863709275947074),(988,1148541615004549255),(996,53332152672278),(1001,1139531666501050516),(1002,262470492037476332793191841829),(1006,202318528651281),(1017,202316515500080),(1027,1013431426019229760),(1032,15385733114479583600708),(1035,12618104422856248696854),(1036,76473782471591076919165086),(1039,3416421),(1040,3023205),(1044,3383639),(1046,1481735960290443286),(1047,3383607),(1048,279253416017133590),(1051,3416445),(1052,309521886338974382107604516944),(1055,140203706269907),(1056,32039670540121858879045636),(1057,4353854987594686005270),(1058,12655038443398636167190),(1062,175926223028284),(1064,1139531664957309109),(1065,3383679),(1081,3416405),(1084,1387137825643855877),(1088,139104999874753),(1091,14093884496543291547703),(1093,43985162993686),(1095,262470492037476332793191841836),(1098,14027366532),(1099,8302007728900203085969),(1103,105015844151461),(1104,3416373),(1110,229255422582804),(1113,3514709),(1115,819742003734659205),(1116,14093884494344469831742),(1117,229255959896100),(1122,118761551470739),(1124,2531625),(1126,292768063861080096),(1131,3449161),(1133,53332488536096),(1134,436900846270726176),(1135,140204713033950),(1136,38387896201690914952200230),(1139,950360688592978068),(1140,3449129),(1141,3023145),(1143,959382182505381981),(1149,22012502021),(1150,4280059003001081823300),(1151,11437553318590417354790),(1152,11806488200064608370720),(1153,11437512784544503603238),(1154,195720855175173),(1163,287221736446443471758726299680),(1164,25692072022796618007199776),(1165,193520556802080),(1168,309521886338974364513270726688),(1169,59380137754641),(1176,186923151433810),(1178,1720444883154100286),(1182,22012502086),(1190,103915996954786),(1197,9335043396581295685780),(1202,2924841),(1205,828761849185280148),(1206,16980287669),(1209,69824827482160),(1214,169328347856916),(1217,153935319138311),(1218,1396185707164639263),(1223,27917582353),(1228,292766964349403158),(1229,153935184920581),(1230,19864657958),(1231,626465670073296029052153798805),(1234,68725651447890),(1238,4280131067739663286308),(1247,1540278906819895303),(1248,202317387915335),(1254,15101239480),(1256,77077359820568918949675170),(1264,106115557081250),(1266,186922681647124),(1267,103366643876021),(1270,23018913860),(1271,7248314385),(1272,186922815889428),(1279,1013430327178879136),(1280,19864657968),(1287,1130504673687797908),(1288,7121289990347775271057),(1294,1013431976379195542),(1295,1139531664621568148),(1297,38388006981259840262373424),(1300,22012264465),(1301,6652892820490117434801814501474308),(1314,22012403792),(1315,14497095861),(1318,116557896908849),(1323,131406673617100),(1324,19864518673),(1329,140204511576263),(1330,1148548761762971814),(1331,11438129865658947002390),(1332,6288012497296733535484001439195157),(1334,193520556802113),(1341,22012502084),(1344,414377899525931028),(1347,14430150840),(1348,140204712902846),(1349,4685968444013389815863),(1351,869296994543485073),(1352,1787965339640979460),(1356,1130522268155822230),(1360,24696938544),(1361,4021795574920528740398),(1365,14093884494344268259387),(1368,1396180759832092691),(1372,8523538511),(1379,1148557007630377119),(1382,990910679573217461),(1384,8117540287063797440645),(1385,981897982156210240),(1386,8117490733720645304465),(1388,1148524020469465247),(1390,47834460512276),(1393,106113676853264),(1397,1711506404651393084),(1398,208915733127228),(1399,14020660519682112651324),(1401,1711436585663029340),(1405,1148555359906291871),(1407,12544200348022021038103),(1409,1603345246266236933),(1410,53330676285462),(1412,195720855248932),(1417,21104029996757999467943174895263260718),(1426,16980287575),(1428,19864616965),(1429,963857187447693335),(1439,119688342092277903713206338),(1442,4686035996358532931639),(1445,43985028775958),(1448,28789964822),(1450,972894631594459268),(1451,11437512783995016241190),(1452,153937466810388),(1454,119860593524933),(1457,123709488111797),(1459,8228216247351033626654),(1460,120960709206164),(1462,26390829465622),(1465,15906414724),(1466,1765458338164301830),(1469,1148538315999994054),(1470,38085258972469627871150124),(1472,4564077015301645584507787325751447),(1474,139103322153108),(1476,13221855397),(1478,828761849185075332),(1479,68010268698602297154076817),(1480,12986944724889504325663),(1481,1148555358832550047),(1483,972895731307823254),(1495,24696938593),(1496,19864657967),(1501,563003285909569568),(1502,18791800854),(1503,1013431976379195590),(1504,8389140533),(1505,990910679573217413),(1507,972894631259168916),(1508,103670074941846170930438166),(1509,217710416314417),(1515,4686035980413802307632),(1520,1148539965267435710),(1521,972895731106570390),(1523,869298094323679380),(1527,233654610165825),(1532,981901280825409620),(1533,572025876515356727),(1534,202315508604967),(1541,1148541614803320991),(1546,2576128490155799620174094440783916),(1553,1860038328989499447),(1557,2398355982998258843670),(1574,119688268305299409180672066),(1584,38386973832966430800666646),(1585,32989040255024),(1589,1603345245595476013),(1591,990910679573102773),(1592,180325745983495),(1603,990910679573217484),(1610,202317387923521),(1612,9408979009256023130260),(1626,123705863176222),(1630,9408843892471847182400),(1632,9408699769036695945375),(1634,1842018981268070406),(1642,103370499912668569754288150),(1646,123709890871443),(1653,9335065932172424085652),(1654,391858252256149559),(1656,1148557008100360354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561419 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ffc364847d0085 0x9a4310822b013e 0x19c3fb83fb0472 0x1fdc2228161150e) (w 0x1fb400580210092 0x1bb2008c02f0022 0x44a010c6ef03da 0x3d2017c0090356)) (q (w 0x122c02980f701fa 0x1cfc3658b908087 0x2dc1a7842c8093 0x14e26580bc809f) (w 0x2dd2036c2bf043d 0x101c08640878be6 0x246293805b03ea 0x2e144e6899f04d1))) (q (q (w 0x1124005823908fe 0x14f42d281988127 0x2df2053c5ef0bda 0x8ea055c2bf0576) (w 0x167415f87190a82 0x2de0f78239047a 0x8f4123815b0485 0x14fc0f040bf8472)) (q (w 0xc942b985ad0a82 0x8e411e88870ad6 0x19f440f867b10a6 0x31e29389ee818b) (w 0x32e293833b03b9 0x31ac4478aa30c09 0x15cc2d685410a7e 0xc942f0856b0aca)))) (q (q (q (w 0x36e2ce8239047a 0x3c00980b9066d 0x2e6241847f0012 0x8e411e828d049d) (w 0x39e079875281cb 0x17d414e8bcb12e5 0x23ec027830d064a 0x1a6435f86f90e4a)) (q (w 0x13e24d8239047a 0xa8404e833117cd 0xd4c26480c281e3 0x406133885081fb) (w 0xda082c3fd06f5 0x20dc29381dd09f6 0x1261ef8048821b 0x298a089c58314c5))) (q (q (w 0x274209acb7b0982 0xf743ea414782ea 0x15942b985610a02 0x22e444383251546) (w 0x14fc429881f0de6 0x19f434085170a82 0x8f418385e30cf6 0xafc2ce81ef0472)) (q (w 0x56e0b48b12829b 0xfaa0b0c0b11655 0x8e411e87bd0fe2 0x5c615f8c2a82c7) (w 0x83a0bac0090ed1 0x1fba0bbc59f057e 0x4343e2417f99da 0x2c402a8c610d6e))))) (q (q (q (q (w 0x298c3e980110c42 0x9fc13383c502fe 0x8d44738359066a 0x162c1f783fb0846) (w 0x2b4404f82870b06 0x25c005834b002a 0x14440eb817880ab 0x1f12086c5470bd6)) (q (w 0x1adc5e4883715da 0x167c058849b085e 0x2fec02841798c42 0x43400881790f7e) (w 0x9fc13380090fa6 0x108c11a88e7068a 0x162c1f7858707fa 0x2b4404f82870b06))) (q (q (w 0x5402a800b0472 0xd1c6374009812e 0x2f5a02ac0090006 0x1440668b4502b6) (w 0xafc02080b103de 0x8f43df87f90fde 0x712020c00b0472 0x1f1408f813f08be)) (q (w 0x20dc37987230f82 0x1aec35e8bc9108a 0x2c424d842f0d6e 0x8e411e8621164a) (w 0x1541c280410b3a 0x168c13383ef07f6 0x2d5202ac00b0022 0xc02a810d813a)))) (q (q (q (w 0xf7c5a5411f8012 0x24001810c827f 0xaac14c814682b7 0x17b20a3c00d129a) (w 0x644070804301fe 0x51c07a82351712 0x2742118347073e 0xff4070c003012e)) (q (w 0x47c0ad85830b16 0x162c5c640f58012 0x43207fc09d16aa 0x2400180f50b0e) (w 0x2c45de80f681eb 0xaac17484ce821b 0x15408685eb107e 0x1dec35f862d0a16))) (q (q (w 0x10541cf817f0c42 0xd2c006800b066a 0x3c1f7858306ae 0x2407a835507fa) (w 0x134a004cacd18de 0xdcc1ca84eb02de 0x1dc2118105068e 0xac0018009013a)) (q (w 0x32d42558842801b 0x5840b18171022a 0x59c2778115025e 0xef41df83c10a22) (w 0x1354028802b04ce 0x15600580110b3a 0x13540288bfb0015 0x7203bc27f0022)))))) (q (q (q (q (q (w 0x27bc3a687310266 0x1dc3de85270706 0x8d419a817500aa 0xff41fd84230422) (w 0xa1c2c583ef0b0e 0x3400a8ad1013e 0x14404b800b0022 0x2426a82670126)) (q (w 0xb04643400d8056 0x210a00ec00906e6 0x13ac27a8493022a 0xff41088ad280ab) (w 0x31ba03bcad1013e 0xfbc02a80f5912a 0x416058859f00ee 0x1545ac85790e09))) (q (q (w 0x107419a88950102 0x167c05881050836 0x12dc08b405580ee 0x149c03b80550f7a) (w 0x144003800b0b1e 0x7400484d50126 0x1de09c816a80ab 0x1d5415e811d0e72)) (q (w 0x2c3dc84b7097e 0x3d607a84ea820b 0x2404b8015020a 0x161c66a80e0820b) (w 0x2d545e3858307de 0x167c3768829013a 0x17c421a410d8162 0x3842f5834b0566)))) (q (q (q (w 0x2f1c2c183ef0b0e 0x13d408a809d16aa 0xfc64a853d079e 0x434058859f0a4e) (w 0x7bc24984b10f72 0x3d607a800881c3 0x135402880e10209 0x2404b80150016)) (q (w 0x154004809301ea 0x8445ae401584ce 0x2b4404f83fd0846 0x24006801d002a) (w 0xa1c47340098056 0x2407f8ad1013e 0x3c13c40098056 0x5613380f0801b))) (q (q (w 0x1d7200ec6210fdd 0x7bc175405580fe 0x1d32049c7bf0eae 0x1d3203fc75d00fe) (w 0x308c1d986cb14da 0x17ac17884930566 0x4fa04bc5470bd2 0x1d3204fc0b1024e)) (q (w 0x184058809f0f92 0xcd411a80e301d6 0x160c2c2841f05a6 0x2d400e845b012e) (w 0x122c04e88c5001a 0x2c240801508f2 0x1614169823480c3 0x27e2f4883f012f))))) (q (q (q (q (w 0x1fa04bc583012d 0x25c2f582b30766 0x1844a6809f099a 0x1c11c8405047a) (w 0x2d400e854708b6 0x122c04e88c5001a 0x120400a848d08f2 0x330404f40618016)) (q (w 0x18404984cd0bde 0x2c05a8547003a 0x122c462800d000e 0x120400a809d08f2) (w 0x163c1ec8a2280c3 0x14402081ef0a4e 0x49c0bb40418f7e 0xfb43e2407f8162))) (q (q (w 0x2c00e804100fe 0x2d5426488b68083 0xfec1a98be30186 0x3403080110082) (w 0x27423c848b118a 0x116c2408015091a 0xac00582390012 0x1f944d280508013)) (q (w 0x18f40f988fe802b 0x16c2be83f50cc6 0x2c11c823d002a 0x149c0a0833b0ff2) (w 0x7bc02887e50b22 0x542a0852c802b 0x1440f782bf0e32 0x3ec3f287f90f7e)))) (q (q (q (w 0x2c2ce8239047a 0x7cc1c88aaa802b 0x1c744268ab1030a 0x19f4331863d0dde) (w 0x7bc2ce8239047a 0xe4406d4061857e 0x1a1442986f7109a 0x8f434c868f0d2e)) (q (w 0x1fe15f81ef0472 0x11340b6857b11c1 0xd040a784ff0b5a 0x1fc52283630aa2) (w 0x165419d8239047a 0x14fc030881f057e 0xfcc363846c812f 0x8f429f80970822))) (q (q (w 0x21cc2ca833b0472 0x75204bc061103e 0x22c04280cf0cd6 0x177c4f285e30e4a) (w 0x8f42d683f3089a 0x27e15f859d0472 0x8f403f83411489 0x27c030881f0472)) (q (w 0x7bc0308873012e 0x1863f287f90f7e 0x16f400584250c42 0x2bfc4804015802a) (w 0x1a143358873048e 0x23f434c86910afa 0x165419d859d148a 0x5b4066407f857e))))))) (q (q (q (q (q (q (w 0x25e206817b019e 0x2fc24980a30341 0x21340ce8b2901b6 0x191442986df0de6) (w 0x1aa435786850cd6 0x7bc19d859d0d66 0x25c076409f857e 0xf4c04f893102f6)) (q (w 0x7bc15f807f07b2 0x1fe43df833b0b2a 0x109401586210fca 0xac0058009002a) (w 0x5ec29481c0802b 0x15e42ca833b029e 0x132c3ab407f9262 0x2d2c05180a90876))) (q (q (w 0xfbc076807f07a6 0x109411c823d1262 0x1fe19d8a810ff2 0x18b434a89830365) (w 0x2a0403f86b30d5e 0xcec2128239047a 0x5b41e9814e80ff 0x34c0c28a4506c6)) (q (w 0x1abc31686450d2a 0xcec11c823d0d66 0x149c028409783de 0xd2c28581c111be) (w 0x24c41f785790872 0x132c0d080a3012e 0x2c03f81190eae 0x1fe2ca833b084a)))) (q (q (q (w 0x326402885270ce5 0x454040808503e6 0x20dc06a80d3030a 0x1a64348862d0c8a) (w 0x16540058239047a 0x2e4c4a6409f83de 0x26421c80f70b06 0x1d5c02984cb009a)) (q (w 0x1ba029c1150232 0xd2c0298b6d02da 0xd8c1ec83d30e76 0x8f404f8a451452) (w 0x7bc2ca833b0472 0x188403f845b0ff2 0x10ea029c4250016 0x1d5c265843f0226))) (q (q (w 0x1fe00580a30152 0x1efc03f809700a5 0x109400386210fca 0x2400a80110016) (w 0x8cc05940158056 0x49c5824053804a 0x14e05880530f76 0x1f943fc802d0f7d)) (q (w 0x2c00a801d00a6 0x2a8200ac0090056 0x7bc014830f1042 0x269200ec33b15ba) (w 0x743e08029989a 0x33b41a6834f0bea 0x2b7419d808b010a 0x761f88239047a))))) (q (q (q (q (w 0xdf425f8a670f25 0x190c0d381850022 0x8e411e86830cd2 0x7bc00580b10b3e) (w 0x2c00e80b2805b 0xb4434c401d804a 0x29a029cc7102da 0x1fe17e8011097e)) (q (w 0x98406a82b3057e 0x2c058866b0c5a 0xe0416b84ac813f 0xd9c186803f0f12) (w 0x1afc37186f90e2e 0x33b41a6809f0d32 0x8e411e800107f2 0x14c175852709aa))) (q (q (w 0x2ca2029c00b03de 0x7bc0298b0312ca 0xf4c05540538a4e 0x2ca41b3803f017e) (w 0x1a5437986730516 0x20dc0ee882f0c82 0x2d6431286230c52 0x2c058859f00a6)) (q (w 0x2aa029c52703de 0x67401f8ab10fe6 0x1bcc339802d03d6 0x20dc41788290c82) (w 0x188c314862b103e 0x2c058859f0c4a 0x1582016c52703de 0x1afc37c877b06b6)))) (q (q (q (w 0x8f4000809f07f2 0x149c00581ef0472 0xacc03f4001867e 0x40b680cd07d6) (w 0xcfc01680d516b2 0x163c175875300a6 0x2c0588239047a 0x6f2000c1ef0fce)) (q (w 0x121c4ad402d822a 0xccc4cc815104fe 0xfe0588081005a 0xacc15f8a890021) (w 0x167c0f58493017e 0x674594800b0162 0x14e41788290c82 0x18943118629103e))) (q (q (w 0x4028803f16b2 0x743dd87e703de 0x1354005802b0012 0x2e4678401d802a) (w 0x53a03fc4b708e6 0xd9406b832b0762 0x5b446b86270de6 0xc1c466867f0d02)) (q (w 0x27e0f78239047a 0x4541838bef0d01 0x7bc27584ef079e 0x2ae2428bf8814f) (w 0x15f42b7866306c1 0xcec4d2805b0342 0x4d202dc45b0156 0x6c053805b08a6)))))) (q (q (q (q (q (w 0x12dc05a800b00fe 0x337423a800c80ff 0xacc03f40a7890a 0x1fe00384b717c2) (w 0x13bc1e78115013d 0x4c006409f89d6 0x1c9c27a83e90027 0x12bc0628901022a)) (q (w 0xafc04f84930972 0x2ae0f785950676 0xf6405b883701bd 0x1c640cb85170a7e) (w 0x167411c823d0a4e 0x2ce0f7833b057e 0xafc04f84b50155 0x102c0518096813f))) (q (q (w 0xd4c25a83ef087e 0x27c22d80b90372 0x2c059805108e6 0x27e2ca833b09aa) (w 0x1dc4ff88970025 0x27c00840ab8272 0x120c02d801a813f 0xfa40e8405b8016)) (q (w 0x2de06c80ee8167 0x2e3a04fc09f0391 0x124c5fc813300b6 0x2a419283750ea6) (w 0x2ac410281f30146 0x19fc417885311d2 0x8f448088cd0cf6 0x2c15f859d0472)))) (q (q (q (w 0x2da02dc1ef0fce 0x2cc0018099009a 0x1d4c05384b9017a 0x1c02d81150232) (w 0x14940908900809b 0xa6c44b85d1022a 0x14f42a5871900a2 0x28c0668167081e)) (q (w 0xd4c25a8583087e 0x1354003804d0372 0x7bc00582bf0b3a 0xedc3098058809b) (w 0x1942f983250152 0x2ac459481f3040a 0x20bc42988e90c2e 0x19fc340816d02d2))) (q (q (w 0xf8c0a588cd0cf6 0x7bc02687370246 0x167415f809f0fce 0x8f40e4807f0022) (w 0x162026c00b0472 0x183c30a804b06d2 0x6b403280a91522 0xf8c11c823d01aa)) (q (w 0x28a434c861b0c5a 0x6f4063801a8097 0x1c9c25c80bd0132 0x5a40aa804b022a) (w 0x6140c38b2902da 0x7c451486990c8a 0x6e00580070e62 0x12e44b88070155))))) (q (q (q (q (w 0x12a02cc52707fd 0xcec3de801b0272 0x2400e804d0f76 0xd72004c0150056) (w 0x1bbc34883d31382 0xdfc3c98038802b 0x207c41b80cb02da 0xdc432980df198a)) (q (w 0x65c0c983d907a6 0x149c04b817d03de 0x1f943fc87bf0676 0x6e2c78239047a) (w 0x260158a470011 0x1844808a690819 0x440a8859d057e 0x19144398811030e))) (q (q (w 0x1a6434886850cd6 0x7bc2de833b084a 0x1f9400587bf055e 0x760158009088e) (w 0x2940568b29010d 0x8f435980970c8a 0x4201cc1ef0472 0x33431e82bf1022)) (q (w 0x1bc056816d030a 0x29141d483d90072 0x7bc157801d06c6 0x10940158239047a) (w 0x1f9419d85950ff2 0x24223800b0f7e 0x17d44208028803b 0x2b404583d907a6)))) (q (q (q (w 0x6c0be8197014a 0x1efc00e80510a4e 0x109422387e50ff2 0x240058239047a) (w 0x6c22580088037 0x1dec4df803c803b 0x14cc414819313e2 0x8f4312862310e6)) (q (w 0x24c201cc3f10472 0xd341f889f105ea 0x17d4014403d869e 0xd341f8808b010a) (w 0x2c11c823d069e 0x2c058803901a6 0x10c419d89ec8053 0xa41f8859f0162))) (q (q (w 0x2040a440298016 0x27c42828aeb03fa 0x21cc40f88370d36 0x145419d83f10b2a) (w 0x1562025c5190a36 0x124c09c84f1079e 0x1bbc0f288170e7a 0x116c02586250d6e)) (q (w 0x145428d8517020e 0x167c2de802b0052 0xa61f8800b0162 0x3741478535017d) (w 0x8f425284a30692 0x167c40b85950472 0x1e241b8404b8162 0x1c545228cc50096)))))))) (q (q (q (q (q (q (q (w 0xf435788b30dbe 0x1adc3bd89bf069a 0x8e411e86630d22 0xe405883f707e2) (w 0xf201ccadd010a 0xcec01c8ced10e6 0x8f41f880290f82 0xa6019800b0472)) (q (w 0xa402880250065 0x14200ec01b003a 0x354040802d0002 0x2c4015862501a6) (w 0x963f2800b0fc6 0x2d6431180530c51 0x7bc0008051007e 0x1f9c0158025103e))) (q (q (w 0x1eec3f2800b0fc6 0x237a000c01b003a 0x241200dc547098e 0x7612380bf0af6) (w 0x11242228b250fdd 0x18f2012c0090002 0x2bea014c187006e 0x8dc507894d0a92)) (q (w 0x24c3be802902a2 0x1fbc015809d03de 0x94028800b088a 0x2400084490f7e) (w 0xa45eb80108053 0x7bc01280510016 0x2400084490f7e 0x61c17e8588804b)))) (q (q (q (w 0x8c40a881fd0666 0x274012827f046e 0x167c3df802b03de 0x112422287ef0162) (w 0x168400580090002 0x23c39d40018012 0x14400383bb0a4e 0x83403e81510baa)) (q (w 0x99c04e82a10462 0x1094225802b0002 0x2040fa40258012 0x544080807b00a2) (w 0x19143ce8a5908b6 0x1cec51486990d22 0x1c13389e70776 0x11143f2833b0b2a))) (q (q (w 0xa8400480250fde 0x188a012c0010056 0x227c5ac822f0216 0xc844f380810566) (w 0x4ec15080bb07ce 0x94000802b04ce 0xa600580b10b3e 0xb60f48155030d)) (q (w 0x2d8c22480290391 0x240158001004a 0x9601586210003 0x1194014c33b00b1) (w 0x2c058819a8067 0x2d4201bc001004a 0x91c1908669022a 0x23ba01cc2b3113e))))) (q (q (q (q (w 0x4540d880371712 0x162c01c831b0632 0x1f45f389e703fa 0x2c422582a1013a) (w 0x99c01284250b3e 0x1354004802b0016 0x17b400840378002 0xfbc21784930936)) (q (w 0x2c42cf80010b06 0x43c53d40398016 0x1a5436b80391236 0x188c314862d1052) (w 0x112c00580b101aa 0x109400084d50012 0x24212844b013a 0xf6015800109aa))) (q (q (w 0x305402786450059 0x2ae4233845f01f2 0x8e411e80410936 0xdc00084d50056) (w 0x16f400580b1084a 0xb44758172807f 0x17bc1c28cbc805b 0x1564372853d0c96)) (q (w 0x32020c7c103c6 0x1d421085470916 0x28ac1a783350076 0xe449e836711f6) (w 0x1bc441b882911ae 0x8f402086ef0dda 0x274005859f0472 0x163c1ef87c10056)))) (q (q (q (w 0x4422c80370a4e 0x135400484250896 0x16a441c400d8002 0x17201cc49508be) (w 0xee24c834d105a 0x149c01f80390019 0x46c3a687c10b1e 0xf4093803b07be)) (q (w 0x400580b1006e 0x1094225896d0f8a 0x49c015800909aa 0x9401b8001007a) (w 0xac07d844a801b 0x9600084d50012 0x1bbc335881f0039 0x149c01685590df2))) (q (q (w 0x1f043e283df0b1e 0x11640218012803b 0x15201cc00705d2 0x442a380390092) (w 0x167c058801d1516 0x101404e896d0c42 0xacc000823d004a 0x14f40058239006e)) (q (w 0xac00681db129a 0x49c0a6401d800e 0x2c424d80f90f8a 0xd2c2498a648073) (w 0x188c0b380d11846 0xf605880d51062 0x10c4b58cbd01d1 0x46c3a682e90556)))))) (q (q (q (q (q (w 0x4401e809d024e 0x744b686210072 0xac00385a1004a 0x3415980010012) (w 0x74a000c00b006e 0x1234154812d0b42 0x1d543bc874f0f7a 0x85c10e800b130a)) (q (w 0x2626a844b0002 0x22040b3823f004d 0x190434a899d127a 0x25f432a865b10a6) (w 0x16742de81ff015e 0x135422584050016 0x410b821d05f6 0x3408187bc801b))) (q (q (w 0x410b821d0012 0x1fbc22480448013 0x85c10e8009001b 0x87400640098002) (w 0xd9a006c001042e 0x29b449a87a7071a 0x1ef415f88b907be 0x1fc42de8239047a)) (q (w 0x16740008217043a 0x135422584050016 0xbec057897c803b 0x13542258405003a) (w 0x1a543698725001a 0x199c334866b1142 0x2c0ff80090cc6 0x410b821d0b7a)))) (q (q (q (w 0x123440c8cf08013 0x8743bc844905be 0x442d88001042e 0x135400640098012) (w 0x4a004c0090896 0xd42006c47b091e 0x116c00688db074e 0x86415486890e02)) (q (w 0x760ab815f0102 0x1cdc15485a11421 0x7408d81250ea6 0x7fc11c823d02da) (w 0x410b821d0016 0x11143ba84470fca 0x1cc0c540258012 0x1be42af845d16ae))) (q (q (w 0x18ec32288a1105e 0xbec012899d0c7a 0x8742de83df032a 0x16742ec8001042e) (w 0x1f9c22387e50016 0x21e2012c009088a 0xd7a013c99b0cae 0x1a7c32483d10a86)) (q (w 0x6a4012402b967e 0x6a400040258002 0x4400d8018806f 0x242228037004a) (w 0x9fc09381088037 0x33c42e987bb0926 0xdc3f2801b079a 0x9400880070b62))))) (q (q (q (q (w 0x260048447088a 0x59200dc089004d 0x174a012c0ad02da 0xd4454c83a7001a) (w 0x157c49e827f0696 0x190c05188a10d2e 0x1f8c4ce81650c7a 0x1a340048217043a)) (q (w 0x8e411e802504ee 0x7fc00d815f0106 0x72006c0010016 0x2c0ff8239047a) (w 0x760008217043a 0x743dd8271122d 0x1f9c2cb8241047e 0x8f401285fb02ae))) (q (q (w 0x57c041801b0472 0x76000800b03fe 0xdb41d7846f09bd 0x18b41a883390dae) (w 0x9e06a888b1696 0x1a34013801d0019 0x942fa82770d86 0x8f400d815f0106)) (q (w 0x16f400581ff0472 0xf7c0008217043a 0x25f40678248801b 0x18f431d88a1105e) (w 0x1a7a00ec1ff133a 0x23ec1b385f50672 0x214c34a88b9126a 0x8fc4be86550cb6)))) (q (q (q (w 0x8e411e80a5019e 0x167400e83df03fe 0xe61dc897c804f 0x103c0888a57003d) (w 0xd4c264805f017a 0x660038019091e 0x287c01380810071 0x740b3801902da)) (q (w 0xaa456380110b3a 0x4943dd87530e6e 0x3408a81270236 0x1f8c26a800b03fe) (w 0x1f9c0008217043a 0x8e4182400d8012 0x2400082170016 0xca404d8b728033))) (q (q (w 0x2415487d30262 0x3400fc019091a 0xe2c18584f4801b 0x33aa01ec13d05c2) (w 0x22844be8081090e 0x2964631863d04fe 0x55c01e8737149a 0x1f8c3f284730032)) (q (w 0x85c10e800b03fe 0x7c00680090002 0x22401c4009806e 0x11c423e8b5c801b) (w 0x2efc50e81c31702 0x661fd81b9000e 0x8c5f180fd0191 0x2c11c80050006))))))) (q (q (q (q (q (q (w 0x57a002c3fb088a 0x18743ae801f8236 0x2d5404080950d4e 0x24005800103fe) (w 0x8e00283fb088a 0x400481a90fd5 0x180c02b40238046 0xf60118001080a)) (q (w 0x1a9430e801f0e99 0x7fc5aa8081012a 0x141fd800b0002 0x7e01e87bb088a) (w 0x8c01ecbc10001 0x28c01c401f803e 0xcba01fc081172e 0x2d5401f8357012a))) (q (q (w 0xfec005800103fe 0xfe0028445000e 0x445b382e317c1 0x10e04180388083) (w 0x9e0b680e5004e 0x1042ce8045803a 0x3cc3f387350286 0x2c00081ff07be)) (q (w 0x46c0a1404981ce 0x392024c3df0092 0x46c01c81650106 0x4aa025c1ff0152) (w 0x2eec0af845b0102 0x93439b873504fe 0x1141ef852702ae 0x12c07380410b3a)))) (q (q (q (w 0x7fc07987e70e6a 0xfc011800b0002 0x157a001c0170006 0x5e312804b1142) (w 0x20e45fc845b15a9 0x169c05084930992 0x1042018401017a 0x12439b8ae30ea6)) (q (w 0x574491827f0096 0x85c29383df0e6a 0x1f9c3ba81570b26 0xc00580010352) (w 0x1d4a001c023007e 0x284439b40418352 0x55c39a892304fe 0x10400380330a4e))) (q (q (w 0x1684000800b040e 0xc01f80230022 0x1d4c00b81f88007 0x4dc096801b0e6e) (w 0x6a43f381ff022a 0x3400b80d48067 0x5e0ff80a90236 0x248c18e8a8f0e6d)) (q (w 0x16e42a4852713c2 0x2d9c0ac82e30bde 0x1f9c01980170082 0x176400381570352) (w 0x8c00580010006 0x4a001c01f007e 0x26142458011016a 0xb3441780670eae))))) (q (q (q (q (w 0x1bd432a83350c3a 0x20404a897d0062 0x11141fd800516aa 0x2c00081ff0fca) (w 0x1e01b800900a2 0x6dc002889509e9 0x1622383fb0902 0x13d439b83cf0499)) (q (w 0x27fc00980a700ee 0x288a009c4470276 0x293422d8011079e 0xb840a280b509e6) (w 0x164c2938013096a 0x422381570276 0xdc003813b000a 0xf2a002c00900a2))) (q (q (w 0x2614514862f0252 0x11a4230864b06e2 0x5433186250d22 0xcec29380910052) (w 0x8e411e87c10f76 0x23410f40078b26 0x1a1a009c2bf0512 0x2bbc4908717019e)) (q (w 0xafc0098527043e 0x2c2d380070512 0x400480510b26 0x1bcc3ee4007800a) (w 0xc0c48c86810e6e 0xcec03440138512 0x4c3dd874d0e62 0x13bc05582b3022a)))) (q (q (q (w 0x2d40538be11816 0x7fc0038011096e 0x14223800b0002 0x1b2003c00900a2) (w 0x44109874d0512 0x124c25c84b70102 0x1c240801916d2 0x1440058001088e)) (q (w 0x142003c0050012 0x1c3df8009007a 0x263a001c003000a 0x1dc0408739115a) (w 0x2254166800f0846 0x1624083e50daa 0x2f0c04d83fd005d 0x5140ab8527000a))) (q (q (w 0x4240844909ea 0xc09d80090fea 0x2002c0030392 0xc002800900c6) (w 0x42ce801c800b 0x1cd2003c0110016 0x1fc40ff8007004e 0x243fa852702ba)) (q (w 0x143f780010016 0xaa003c0110006 0x117c233864d0596 0x20c14285fb0bea) (w 0x1cd401680251776 0x8e411e815702be 0x5741ef87f103fe 0xd4305400f8a4e)))))) (q (q (q (q (q (w 0x2b406a888b0c46 0x44003800e8027 0x243fa800b0002 0x1e00180050fde) (w 0x1932007c1650001 0xc4c2ac85610396 0x228441b86f300e2 0x5629386630cce)) (q (w 0x15141da83b111b9 0x2a4437383df039e 0x149c0ae8239047a 0xc4c5d8864c802f) (w 0x191432f883700e2 0x5c2ac86f90dde 0x2942fd80151206 0x1fc411c823d001e))) (q (q (w 0x1c2ec852702ba 0xf7c00980090fea 0x7fc00180050fde 0x2a007c00b0002) (w 0x1922009c00f02d2 0x1c41898013008e 0x1bbc316865f106e 0x1fc411c823d0df2)) (q (w 0x243fa852702ba 0x400180050fde 0x1d645e540138016 0x8e411e815f005a) (w 0xa142af401583fe 0x5200bc527002a 0x5c32f87170626 0xed45be40158a4e)))) (q (q (q (w 0x1b4c18981a309c6 0x198c334881f106e 0x15642b08bfd002a 0xf7c3f8800f0026) (w 0x2c00487f50a4e 0xc00287ef0002 0x10a007c0070bb2 0x1cd400e80e5014a)) (q (w 0x5743f881ff001e 0x2c00487f50a4e 0xc00287ef0002 0xc743228078801f) (w 0x1cd4280827f0dc6 0x1ef43aa82e302ae 0x164c08a81270236 0x15b400385270002))) (q (q (w 0x1fbc00487f5001e 0x26b2003c003000a 0xa142fa837d1796 0x1cd401680250106) (w 0x8e411e815702be 0x1c293859303fe 0x149c0ae800f0ada 0x1fc400287ef07be)) (q (w 0x2c00080030fea 0x22ec31240038012 0x354146828506fa 0x55c39a81650406) (w 0x164c0588239047a 0x2c00181ff0036 0x23240c340058002 0x1e0f48153073a))))) (q (q (q (q (w 0x1c4c5d7846b15e5 0x2c2440f86df0dde 0xdf4361836b06de 0xa140b680830bea) (w 0x74003800d0072 0x8f40d481570e6a 0x2c42cf81ff0472 0x42c9800b0006)) (q (w 0x9b44224005800a 0x28042af81eb1796 0x167c31d86550db2 0x1ac192829c800f) (w 0x17d4003882910a6 0xa7c010801d02da 0x8e411e80110936 0x341ef88010b3e))) (q (q (w 0x2c401c80830076 0x2400280510006 0x1e000800b03fe 0xce4348881f0a0d) (w 0x17d434f8a2b0a52 0x20bc414837700d6 0xf7c2cf8239047a 0x2b640dd400f8076)) (q (w 0x28042af81df04fe 0x3c311863b0caa 0x55c3e28083000e 0x165c0608039001a) (w 0x7fc00280511002 0x2c421280090002 0xb0006 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h36 h44 h50 h56 h64 h78 h115 h116 h122 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561419 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1242 57),(R u121 Z2102 121),Z3331⟩,⟨Z459,Z1501,(R u78 Z2368 78),Z3617⟩,⟨Z756,(R (R Z1628 u28 28) u64 64),(R (R u50 Z2563 50) u52 52),Z3841⟩,⟨(R (R u20 (R Z1012 u4 4) 20) u52 52),(R u101 Z1901 101),(R u121 Z2939 121),Z4007⟩⟩,⟨⟨(R u65 Z64 65),(R Z1312 u28 28),(R Z2168 u122 122),Z3427⟩,⟨(R Z509 u76 76),(R u78 Z1538 78),Z2392,Z3666⟩,⟨Z787,(R Z1658 u128 128),(R u101 (R u85 Z2745 85) 101),Z3884⟩,⟨Z1076,(R u101 Z1939 101),(R u124 (R u116 Z3098 116) 124),Z4049⟩⟩,⟨⟨(R u65 Z128 65),Z1361,(R Z2222 u123 123),Z3512⟩,⟨Z555,Z1561,Z2420,Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u50 Z1729 50),(R u56 Z2815 56),Z3916⟩,⟨(R u85 Z1112 85),(R u101 Z1987 101),Z3168,Z4073⟩⟩,⟨⟨Z346,Z1421,Z2335,Z3572⟩,⟨(R Z670 u69 69),Z1588,(R (R Z2458 u44 44) u64 64),Z3782⟩,⟨(R (R Z931 u84 84) u114 114),(R (R u36 (R Z1841 u4 4) 36) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3983⟩,⟨(R u20 Z1187 20),(R u36 Z2029 36),(R Z3234 u64 64),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1256,Z2135,Z3339⟩,⟨(R u12 Z473 12),Z1513,Z2372,Z3644⟩,⟨Z763,(R (R Z1632 u28 28) u64 64),(R u116 (R u115 Z2623 115) 116),Z3868⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2943 121),Z4015⟩⟩,⟨⟨(R u65 Z69 65),Z1326,Z2188,Z3436⟩,⟨(R u12 Z518 12),(R u78 Z1542 78),Z2400,Z3707⟩,⟨(R Z801 u14 14),(R u37 (R u1 Z1677 1) 37),(R u56 (R u50 Z2765 50) 56),Z3898⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R u57 Z3111 57),Z4054⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R Z1365 u28 28),(R u124 Z2261 124),Z3521⟩,⟨(R Z559 u76 76),Z1566,Z2426,Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1762 u100 100) u114 114),(R u115 Z2850 115),Z3964⟩,⟨(R u21 Z1131 21),(R u101 Z1997 101),(R Z3181 u64 64),Z4081⟩⟩,⟨⟨Z400,(R (R Z1441 u76 76) u84 84),Z2346,Z3578⟩,⟨(R u78 Z710 78),Z1595,Z2474,Z3823⟩,⟨(R u20 Z941 20),(R u37 Z1873 37),(R u57 Z2918 57),Z3987⟩,⟨(R u56 (R u20 Z1195 20) 56),Z2052,(R (R Z3258 u123 123) u128 128),Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1274 121),(R Z2141 u44 44),Z3378⟩,⟨(R Z484 u14 14),(R Z1524 u14 14),Z2376,Z3653⟩,⟨Z774,Z1638,(R (R u115 Z2646 115) u123 123),Z3876⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u57 Z2952 57),Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u122 122),(R Z2194 u44 44),Z3473⟩,⟨(R u12 Z522 12),(R u78 Z1546 78),Z2411,Z3713⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3903⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R u121 Z3132 121),Z4060⟩⟩,⟨⟨(R u78 Z288 78),Z1373,(R u101 Z2304 101),Z3534⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1577,Z2432,Z3761⟩,⟨Z883,(R Z1791 u51 51),(R u56 Z2862 56),Z3968⟩,⟨(R u85 Z1156 85),(R u36 Z2016 36),(R (R Z3206 u122 122) u128 128),Z4085⟩⟩,⟨⟨Z404,(R u85 Z1475 85),Z2356,Z3603⟩,⟨(R u78 Z720 78),Z1599,(R Z2485 u128 128),Z3828⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57),Z3992⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u57 Z2067 57),(R Z3263 u123 123),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1305,Z2158,Z3397⟩,⟨(R u78 Z502 78),(R u78 Z1532 78),Z2387,Z3660⟩,⟨(R u12 Z783 12),(R Z1654 u128 128),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R u57 Z2956 57),Z4041⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R Z2217 u123 123),Z3506⟩,⟨Z538,Z1557,Z2415,Z3719⟩,⟨(R u78 Z818 78),(R u50 (R u36 Z1724 36) 50),(R (R Z2801 u114 114) u120 120),Z3908⟩,⟨(R u85 Z1107 85),(R u37 Z1974 37),(R u121 Z3144 121),Z4066⟩⟩,⟨⟨(R Z326 u5 5),(R Z1390 u123 123),Z2325,Z3566⟩,⟨(R u78 Z645 78),Z1584,Z2444,Z3775⟩,⟨(R u50 (R u20 Z899 20) 50),(R Z1813 u100 100),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3975⟩,⟨(R u85 Z1168 85),(R u56 (R u36 Z2023 36) 56),Z3211,Z4094⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1488 85),(R u78 Z2362 78),Z3613⟩,⟨Z724,Z1605,(R u50 Z2551 50),Z3832⟩,⟨(R Z983 u84 84),(R u101 Z1892 101),(R u57 Z2926 57),Z3998⟩,⟨(R (R Z1230 u84 84) u120 120),(R u57 Z2080 57),Z3323,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1245 57),(R u121 Z2106 121),Z3333⟩,⟨(R u12 Z462 12),Z1504,Z2369,Z3618⟩,⟨Z757,(R (R Z1629 u28 28) u64 64),(R (R u50 Z2565 50) u52 52),Z3854⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4008⟩⟩,⟨⟨(R u65 Z65 65),(R Z1314 u28 28),(R Z2169 u122 122),Z3432⟩,⟨Z512,Z1539,Z2394,Z3668⟩,⟨(R u12 Z794 12),Z1659,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4050⟩⟩,⟨⟨(R u65 Z129 65),(R Z1362 u28 28),Z2250,Z3514⟩,⟨Z556,Z1562,Z2421,Z3745⟩,⟨(R u21 (R u1 Z842 1) 21),(R u50 Z1732 50),Z2826,Z3917⟩,⟨Z1128,(R u101 Z1988 101),Z3178,Z4074⟩⟩,⟨⟨(R Z352 u69 69),(R u124 Z1424 124),Z2340,Z3574⟩,⟨(R u78 Z707 78),Z1589,(R (R Z2460 u44 44) u64 64),Z3783⟩,⟨(R (R Z932 u84 84) u114 114),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R u57 Z2914 57),Z3984⟩,⟨(R u56 (R u20 Z1189 20) 56),(R u56 (R u36 Z2030 36) 56),(R Z3235 u64 64),Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),(R Z2138 u44 44),Z3341⟩,⟨(R u12 Z474 12),Z1515,(R u78 Z2373 78),Z3649⟩,⟨Z765,Z1633,(R u116 (R u115 Z2626 115) 116),Z3873⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u121 Z2944 121),Z4016⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R Z2191 u44 44),Z3437⟩,⟨(R u12 Z519 12),(R u78 Z1543 78),Z2401,Z3708⟩,⟨(R u78 Z805 78),(R u37 (R u1 Z1678 1) 37),(R u56 (R u50 Z2766 50) 56),Z3899⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R u57 Z3112 57),Z4055⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1366 u28 28),(R (R Z2271 u76 76) u100 100),Z3522⟩,⟨(R Z560 u76 76),Z1571,Z2427,Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u115 Z2851 115),Z3965⟩,⟨(R u21 Z1133 21),(R u101 Z1998 101),(R Z3182 u64 64),Z4082⟩⟩,⟨⟨Z401,Z1447,(R Z2351 u14 14),Z3579⟩,⟨(R u78 Z713 78),Z1596,(R Z2482 u128 128),Z3825⟩,⟨(R u20 Z942 20),(R u37 Z1876 37),(R u57 Z2919 57),Z3988⟩,⟨(R u56 Z1197 56),(R (R Z2058 u100 100) u120 120),(R (R Z3259 u123 123) u128 128),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1277 121),(R Z2143 u44 44),Z3384⟩,⟨(R u78 Z491 78),Z1527,Z2382,Z3654⟩,⟨Z775,Z1643,Z2700,Z3877⟩,⟨(R u85 Z1064 85),(R u37 Z1915 37),(R u57 Z2953 57),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u122 122),(R Z2195 u44 44),Z3500⟩,⟨Z528,Z1553,Z2412,Z3715⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),(R u50 Z2770 50),Z3904⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R u121 Z3137 121),Z4063⟩⟩,⟨⟨(R u78 Z293 78),Z1378,(R u101 Z2310 101),Z3560⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),Z1580,Z2434,Z3762⟩,⟨(R u20 Z894 20),(R u115 Z1808 115),(R u56 Z2863 56),Z3970⟩,⟨(R u85 Z1157 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3207 u122 122) u128 128),Z4086⟩⟩,⟨⟨Z405,(R u85 Z1478 85),Z2358,Z3608⟩,⟨(R u78 Z721 78),Z1600,(R Z2486 u128 128),Z3829⟩,⟨(R u115 Z980 115),(R u101 Z1889 101),(R u57 Z2923 57),Z3995⟩,⟨(R u56 Z1202 56),(R u57 Z2070 57),Z3319,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1309 u28 28),(R Z2164 u122 122),Z3399⟩,⟨(R u78 Z503 78),Z1533,Z2388,Z3661⟩,⟨(R u12 Z784 12),(R Z1655 u128 128),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R u57 Z3011 57),Z4044⟩⟩,⟨⟨(R u65 Z118 65),Z1352,(R Z2219 u123 123),Z3508⟩,⟨Z550,Z1558,Z2416,Z3721⟩,⟨(R u78 Z819 78),(R u50 (R u36 Z1726 36) 50),(R (R Z2802 u114 114) u120 120),Z3909⟩,⟨(R u85 Z1108 85),Z1983,Z3155,Z4068⟩⟩,⟨⟨Z331,(R Z1391 u123 123),Z2329,Z3568⟩,⟨(R u78 Z647 78),Z1585,Z2450,Z3776⟩,⟨(R u50 Z901 50),(R u36 Z1819 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3976⟩,⟨(R u85 Z1170 85),(R u36 Z2024 36),Z3231,Z4099⟩⟩,⟨⟨(R u65 Z440 65),(R u85 Z1490 85),(R u78 Z2365 78),Z3614⟩,⟨Z743,Z1606,(R u50 Z2560 50),Z3833⟩,⟨(R u20 Z990 20),(R u101 Z1894 101),(R u57 Z2927 57),Z3999⟩,⟨(R (R Z1231 u84 84) u120 120),(R u121 Z2093 121),Z3325,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1248 57),Z2117,Z3335⟩,⟨(R u12 Z463 12),Z1507,(R u78 Z2370 78),Z3619⟩,⟨Z760,(R Z1630 u64 64),(R u50 Z2566 50),Z3861⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u52 52),Z1905,(R u121 Z2941 121),Z4013⟩⟩,⟨⟨(R u65 Z67 65),Z1317,Z2170,Z3433⟩,⟨(R u12 Z515 12),(R u78 Z1540 78),Z2395,Z3670⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1666 1) 37),Z2753,Z3886⟩,⟨(R u21 Z1078 21),Z1957,Z3105,Z4051⟩⟩,⟨⟨(R u65 Z130 65),(R Z1363 u28 28),(R u124 Z2252 124),Z3515⟩,⟨Z557,Z1563,Z2424,Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),Z1756,(R Z2832 u51 51),Z3961⟩,⟨Z1129,(R u101 Z1995 101),(R Z3179 u64 64),Z4077⟩⟩,⟨⟨(R Z378 u4 4),(R u124 Z1427 124),Z2341,Z3575⟩,⟨(R u78 Z708 78),Z1591,(R (R Z2461 u44 44) u64 64),Z3820⟩,⟨(R (R Z933 u84 84) u114 114),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u57 Z2915 57),Z3985⟩,⟨(R u56 Z1191 56),(R u56 Z2031 56),(R Z3236 u64 64),Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),(R Z2139 u44 44),Z3372⟩,⟨(R u12 Z475 12),Z1518,(R u78 Z2374 78),Z3651⟩,⟨Z766,Z1634,(R u116 (R u115 Z2627 115) 116),Z3874⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4034⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R Z2192 u44 44),Z3439⟩,⟨(R u12 Z520 12),Z1544,Z2406,Z3710⟩,⟨(R u78 Z806 78),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3901⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R u57 Z3117 57),Z4056⟩⟩,⟨⟨(R u78 Z284 78),Z1368,(R u37 Z2278 37),Z3524⟩,⟨(R Z562 u76 76),Z1572,Z2428,Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2852,Z3966⟩,⟨(R u21 Z1142 21),(R u101 Z2000 101),(R Z3184 u64 64),Z4083⟩⟩,⟨⟨Z402,(R u21 Z1449 21),(R Z2353 u14 14),Z3598⟩,⟨(R u78 Z718 78),Z1597,Z2483,Z3826⟩,⟨(R u20 Z944 20),(R u37 Z1879 37),(R u57 Z2920 57),Z3990⟩,⟨(R u20 Z1199 20),(R (R Z2060 u100 100) u120 120),(R (R Z3260 u123 123) u128 128),Z4123⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1282,Z2152,Z3385⟩,⟨(R u78 Z492 78),(R u78 Z1529 78),Z2383,Z3656⟩,⟨Z777,Z1644,(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),(R u57 (R u50 Z2954 50) 57),Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),Z2196,Z3501⟩,⟨Z531,Z1554,Z2413,Z3716⟩,⟨Z813,Z1712,(R u50 Z2771 50),Z3905⟩,⟨(R u85 Z1105 85),(R u37 Z1972 37),(R u121 Z3138 121),Z4064⟩⟩,⟨⟨(R Z296 u69 69),Z1381,(R u101 Z2320 101),Z3563⟩,⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z1582,Z2435,Z3763⟩,⟨(R u50 (R u20 Z896 20) 50),(R u115 Z1810 115),(R u56 Z2869 56),Z3971⟩,⟨(R u85 Z1159 85),(R u56 Z2019 56),(R Z3209 u122 122),Z4092⟩⟩,⟨⟨Z406,(R u85 Z1482 85),(R u78 Z2359 78),Z3610⟩,⟨(R u78 Z722 78),Z1601,(R Z2487 u128 128),Z3830⟩,⟨(R u115 Z981 115),(R u101 Z1890 101),(R u57 Z2924 57),Z3996⟩,⟨Z1216,(R u57 Z2074 57),Z3321,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1310 u28 28),(R Z2166 u122 122),Z3417⟩,⟨(R u78 Z504 78),(R u78 Z1536 78),Z2389,Z3663⟩,⟨Z785,(R Z1656 u128 128),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u57 Z3012 57),Z4045⟩⟩,⟨⟨(R u65 Z125 65),Z1355,(R Z2220 u123 123),Z3509⟩,⟨Z551,Z1559,Z2417,Z3722⟩,⟨Z823,(R u36 Z1727 36),Z2806,Z3912⟩,⟨(R u85 Z1109 85),(R u101 Z1985 101),Z3158,Z4069⟩⟩,⟨⟨Z334,(R Z1392 u123 123),Z2330,Z3569⟩,⟨(R u78 Z648 78),Z1586,(R (R Z2456 u44 44) u64 64),Z3778⟩,⟨(R u50 Z903 50),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 (R Z2882 u52 52) 56),Z3979⟩,⟨Z1180,(R u56 Z2025 56),(R Z3232 u64 64),Z4100⟩⟩,⟨⟨(R u65 Z443 65),(R u85 Z1493 85),Z2366,Z3615⟩,⟨Z753,Z1609,(R u50 Z2561 50),Z3835⟩,⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R u101 Z1896 101),(R u57 Z2928 57),Z4000⟩,⟨Z1235,(R u121 Z2096 121),Z3327,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1251 57),Z2124,Z3337⟩,⟨Z469,Z1511,(R u78 Z2371 78),Z3620⟩,⟨Z762,(R (R Z1631 u28 28) u64 64),(R (R u50 Z2567 50) u52 52),Z3866⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u52 52),(R u37 Z1906 37),(R u121 Z2942 121),Z4014⟩⟩,⟨⟨(R u65 Z68 65),Z1325,Z2181,Z3434⟩,⟨(R u12 Z516 12),Z1541,Z2399,Z3680⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1672 1) 37),(R u56 (R u50 Z2764 50) 56),Z3897⟩,⟨(R u21 Z1080 21),Z1958,(R u57 Z3106 57),Z4052⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z1364 u28 28),(R u124 Z2255 124),Z3517⟩,⟨Z558,Z1565,Z2425,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1761 u100 100) u114 114),(R u115 Z2849 115),Z3962⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),(R Z3180 u64 64),Z4078⟩⟩,⟨⟨(R Z379 u4 4),(R u124 Z1433 124),Z2343,Z3577⟩,⟨(R u78 Z709 78),Z1592,Z2468,Z3821⟩,⟨Z936,(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u57 Z2917 57),Z3986⟩,⟨(R u20 Z1193 20),Z2046,Z3257,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),(R Z2140 u44 44),Z3375⟩,⟨Z479,(R Z1521 u14 14),(R u78 Z2375 78),Z3652⟩,⟨Z772,Z1637,(R u116 (R u115 Z2630 115) 116),Z3875⟩,⟨(R u85 Z1061 85),(R u37 Z1911 37),(R u57 (R u50 Z2951 50) 57),Z4035⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R Z2193 u44 44),Z3470⟩,⟨(R u12 Z521 12),(R u78 Z1545 78),Z2409,Z3712⟩,⟨(R u78 Z807 78),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3902⟩,⟨Z1102,(R u37 Z1969 37),(R u57 Z3118 57),Z4059⟩⟩,⟨⟨(R u78 Z287 78),Z1370,(R u37 Z2281 37),Z3525⟩,⟨(R u12 Z566 12),Z1574,Z2430,Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),(R Z2856 u120 120),Z3967⟩,⟨(R u21 Z1144 21),Z2011,(R (R Z3205 u122 122) u128 128),Z4084⟩⟩,⟨⟨Z403,(R u21 Z1452 21),(R Z2354 u14 14),Z3602⟩,⟨(R u78 Z719 78),Z1598,(R Z2484 u128 128),Z3827⟩,⟨(R Z962 u51 51),(R u37 Z1885 37),(R u57 Z2921 57),Z3991⟩,⟨(R u56 (R u20 Z1200 20) 56),Z2064,(R (R Z3262 u123 123) u128 128),Z4124⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2156,Z3395⟩,⟨Z495,Z1530,Z2385,Z3658⟩,⟨(R u12 Z782 12),Z1653,(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),(R u57 (R u50 Z2955 50) 57),Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),Z2203,Z3505⟩,⟨Z532,Z1556,Z2414,Z3718⟩,⟨(R u78 Z817 78),(R u36 Z1723 36),(R (R Z2800 u114 114) u120 120),Z3907⟩,⟨(R u85 Z1106 85),(R u37 Z1973 37),(R u121 Z3143 121),Z4065⟩⟩,⟨⟨Z305,(R Z1389 u123 123),(R u101 Z2322 101),Z3564⟩,⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),Z1583,Z2439,Z3764⟩,⟨(R u50 (R u20 Z898 20) 50),(R u115 Z1811 115),(R u56 Z2875 56),Z3972⟩,⟨(R u85 Z1166 85),(R u36 Z2022 36),(R (R Z3210 u122 122) u128 128),Z4093⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1487 85),Z2361,Z3611⟩,⟨(R u78 Z723 78),Z1603,Z2488,Z3831⟩,⟨(R u115 Z982 115),(R u101 Z1891 101),(R u57 Z2925 57),Z3997⟩,⟨Z1222,(R u57 Z2076 57),Z3322,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1311 u28 28),(R Z2167 u122 122),Z3418⟩,⟨Z505,Z1537,Z2390,Z3665⟩,⟨Z786,(R Z1657 u128 128),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u57 Z3015 57),Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1358,(R Z2221 u123 123),Z3510⟩,⟨Z554,Z1560,Z2418,Z3724⟩,⟨Z830,(R u50 (R u36 Z1728 36) 50),(R u56 Z2814 56),Z3913⟩,⟨(R u85 Z1111 85),(R u101 Z1986 101),Z3167,Z4070⟩⟩,⟨⟨Z335,(R Z1393 u123 123),Z2332,Z3570⟩,⟨(R u78 Z650 78),Z1587,(R Z2457 u44 44),Z3780⟩,⟨Z926,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3980⟩,⟨Z1182,(R u56 (R u36 Z2028 36) 56),(R Z3233 u64 64),Z4101⟩⟩,⟨⟨(R u65 Z449 65),Z1500,Z2367,Z3616⟩,⟨Z754,Z1614,(R (R u50 Z2562 50) u52 52),Z3840⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1898 101),(R u57 Z2929 57),Z4006⟩,⟨(R u57 Z1239 57),(R u121 Z2100 121),Z3328,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
