import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354795368476) (lf 57349) (lf 57349)) (lf 12685025453) (lf 15906611405) (lf 1958125)) (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 103366241173668) (lf 1540278906820018198) (lf 2089209)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 35738356211743) (lf 123709890928845) (lf 3522871)) (node (lf 999903581552459918) (lf 56630687883271) (lf 59930430971973) (lf 3506535))) (node (node (node (lf 78582687194285503361908741) (lf 123155906297886) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 14966972559) (lf 2056419)) (node (node (lf 82209907429036952849072140) (lf 876598) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8120705077) (lf 123709622509769) (lf 1144052860462039232)) (node (node (lf 118757323341960) (lf 139652339056726) (lf 118757323341960) (lf 118757323341960)) (lf 1144019871287689390) (lf 69825498701911) (lf 3408201)) (node (lf 99517413531813) (lf 1646665) (lf 61029808365639) (lf 3408249))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 8265082710607389065360) (lf 16712122584)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 68723839311931) (lf 1794139) (lf 3326223)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 811075) (lf 140202833862871) (lf 3490133)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 893035) (lf 3441023))) (node (node (node (lf 11342520455) (lf 15033761888) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 14295408787) (lf 16643981379) (lf 14295408787) (lf 14295408787)) (lf 106115557138605) (lf 68725718605853) (lf 3227941)) (node (lf 121508719730829) (lf 125907840344261) (lf 12986944728738600452128) (lf 3440993)) (node (lf 1433773) (lf 1925339) (lf 15906676909) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 6376005711) (lf 1941681)) (node (node (lf 918828891648401540) (lf 136351522422836) (lf 918828891648401540) (lf 918828891648401540)) (lf 103366241058964) (lf 122610110881991) (lf 2089153)) (node (node (lf 10256632915856606773254) (lf 14227955796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 69823216705591) (lf 121510330736797) (lf 3326269)) (node (lf 53328528793629) (lf 127007486189767) (lf 13134568226422339960868) (lf 3211631))) (node (node (node (lf 13221568645) (lf 136350046027806) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 53331750395977) (lf 1728691)) (node (node (lf 936828446616682632) (lf 17046683702) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228341811) (lf 14564384969) (lf 3227907)) (node (node (lf 14496727176) (lf 15772418144) (lf 14496727176) (lf 14496727176)) (lf 4362592289) (lf 69825498701855) (lf 3162443)) (node (lf 125905424130181) (lf 57729259986953) (lf 127008828350631) (lf 3506553))) (node (node (node (lf 13355835527) (lf 1925155) (lf 13355835527) (lf 13355835527)) (lf 106114751766697) (lf 5704933395) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311917) (lf 14967087323) (lf 3326229)) (node (node (lf 981886983952629915) (lf 16644923512) (lf 981886983952629915) (lf 981886983952629915)) (lf 1859779) (lf 122610245099679) (lf 3424599)) (node (lf 95668787273862) (lf 972891882211803272) (lf 1941739) (lf 86871082516496))) (node (node (node (lf 92918464454789) (lf 1925288) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 1531274456545656852) (lf 1139548160517701820)) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (lf 139101174472877) (lf 68725987057741) (lf 3309863)) (node (lf 990895282651873420) (lf 125908377182341) (lf 1585320401323032608) (lf 3228003)) (node (lf 1925295) (lf 6241787981) (lf 69826438291535) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5302181903) (lf 1007699)) (node (node (lf 87420906365063) (lf 548918) (lf 87420906365063) (lf 87420906365063)) (lf 3691307031) (lf 8191327264458147414166) (lf 16980582593)) (node (node (lf 14429708439) (lf 139652204838996) (lf 14429708439) (lf 14429708439)) (lf 96111964126363120197550110) (lf 9298167940976811344028) (lf 3506497)) (node (lf 53330676293661) (lf 127007083520135) (lf 129757741858980) (lf 3309935))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 12396644407632502292496) (lf 16712130775)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 12685107355) (lf 136903762026697) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953575613) (lf 69825364418639) (lf 3293515)) (node (lf 810742502202318980) (lf 12101532526851584983048) (lf 1071983720075411622) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 12080971828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460909) (lf 14698586323) (lf 17114816699)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 68723570745373) (lf 14698569883) (lf 3326231)) (node (node (lf 33537319477275) (lf 17047576702) (lf 33537319477275) (lf 33537319477275)) (lf 55531042054213) (lf 140202699579551) (lf 3391835)) (node (lf 97318121808009) (lf 1695949) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 11342585993) (lf 12080037940) (lf 11342585993) (lf 11342585993)) (lf 1482805) (lf 972894631594852500) (lf 1720444884831944766)) (node (node (lf 14295408773) (lf 123158724870216) (lf 14295408773) (lf 14295408773)) (lf 139100905971869) (lf 51132995575837) (lf 3244331)) (node (lf 86441664369572614550798358) (lf 8412670172895966150788) (lf 1859683) (lf 3391845)) (node (lf 3288703013) (lf 7315628109) (lf 17114718439) (lf 10469425180)))) (node (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 113810124955783) (lf 14362001462) (lf 113810124955783) (lf 113810124955783)) (lf 11437260579116744491030) (lf 9076798001593970114710) (lf 2040033)) (node (node (lf 14563860629) (lf 14362173526) (lf 14563860629) (lf 14563860629)) (lf 140200686117039) (lf 53332690034775) (lf 3227973)) (node (lf 417827) (lf 8486466157489772093634) (lf 1892455) (lf 3391859))) (node (node (node (lf 1543577607) (lf 1597475) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 14027432137) (lf 1144050661371723990)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 12550824091) (lf 15101272265) (lf 3514795)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 1597507) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 56628540203047) (lf 110514274869385) (lf 57731273498697) (lf 3539325))) (node (node (node (lf 1188989884648439812) (lf 1597608) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 11879653521) (lf 14698569875) (lf 68727732019293)) (node (node (lf 10182981046450943836164) (lf 15435874371) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 139101174472891) (lf 68725987057755) (lf 3522845)) (node (lf 85837127663781805736280076) (lf 55531042021381) (lf 1843297) (lf 3211615)) (node (lf 96768366002312) (lf 1695939) (lf 13429720636300764741676) (lf 116557896908816))) (node (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 33538661720085) (lf 47834326425623) (lf 17114833145)) (node (node (lf 117110136348821) (lf 15772221512) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 123709890978005) (lf 3309875)) (node (lf 105014031999119) (lf 56630687899719) (lf 1053968771944571074) (lf 3359079)) (node (lf 7315234853) (lf 15906513101) (lf 16040714415) (lf 109961632350236))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 12684992677) (lf 14832738445) (lf 16040960177)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 103366241173652) (lf 1540282755446259734) (lf 17114800353)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956087) (lf 123709890928797) (lf 3211577)) (node (lf 999903581552427150) (lf 98530627489893313900199942) (lf 13134568226422340206660) (lf 3178861))) (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 16040714383) (lf 2056371)) (node (node (lf 82209907429036952849072136) (lf 1925174) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 171528109342772) (lf 136904298930391) (lf 3162371)) (node (node (lf 14496743572) (lf 125359358771296) (lf 14496743572) (lf 14496743572)) (lf 1581121) (lf 53332690001951) (lf 3424585)) (node (lf 125905692598437) (lf 44535120453701) (lf 13208364209916567371846) (lf 3424633))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 1728595) (lf 8523849851)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 8255168603) (lf 3522833)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 1614019) (lf 123710025162911) (lf 3539285)) (node (lf 127005338443943) (lf 936859236700815496) (lf 909419) (lf 3506559))) (node (node (node (lf 13490004103) (lf 15302197348) (lf 13490004103) (lf 13490004103)) (lf 3959873587) (lf 1531274456545771540) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (lf 106115557138589) (lf 53332555767885) (lf 3309861)) (node (lf 846763051944411276) (lf 125908377215173) (lf 1585320401457348640) (lf 3490145)) (node (lf 1532077) (lf 1053962173398220994) (lf 139104127590573) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 7449747535) (lf 1712305)) (node (node (lf 918828892453732493) (lf 138550545711156) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228309043) (lf 119311441649815) (lf 17114603713)) (node (node (lf 10671546515) (lf 15772319828) (lf 10671546515) (lf 10671546515)) (lf 69823216705567) (lf 139103053717661) (lf 3309887)) (node (lf 53328528793617) (lf 113812943986823) (lf 125909316706469) (lf 3244399))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 936845489248256140) (lf 12885450816) (lf 936845489248256140) (lf 936845489248256140)) (lf 8254873627) (lf 16711885015) (lf 3252619)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 4362575905) (lf 69825364451415) (lf 3195211)) (node (lf 99517413499013) (lf 57729796874309) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 97318390276241) (lf 6107619411) (lf 8523833403)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 68723839311901) (lf 16846135515) (lf 3211543)) (node (node (lf 981886983818403986) (lf 16912449643) (lf 981886983818403986) (lf 981886983818403986)) (lf 1613893) (lf 140202699612319) (lf 3473751)) (node (lf 126455515504774) (lf 647245) (lf 1958123) (lf 11275468816))) (node (node (node (lf 11342520453) (lf 16644374648) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 121510330671253) (lf 2089087)) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (lf 139101174472861) (lf 53332555702301) (lf 3326247)) (node (lf 990895282651824268) (lf 7822338331541218279556) (lf 123710025212121) (lf 3309923)) (node (lf 1925307) (lf 7315529805) (lf 69826438291503) (lf 10469269532)))) (node (node (node (node (lf 106662426886276) (lf 10603642910) (lf 106662426886276) (lf 106662426886276)) (lf 4228259887) (lf 7449862223) (lf 1007667)) (node (node (lf 96217938927759) (lf 1597494) (lf 96217938927759) (lf 96217938927759)) (lf 34638307680279) (lf 9076798002144061571222) (lf 2072801)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 106115691405471) (lf 9298167940976811278492) (lf 3522881)) (node (lf 53330676293649) (lf 127008023109831) (lf 125909249589412) (lf 3342703))) (node (node (node (lf 13221798021) (lf 442403) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 14027448521) (lf 17114783975)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 12819325107) (lf 14564368585) (lf 3375365)) (node (node (lf 10404369013426366930962) (lf 15301697636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953575601) (lf 52232641437727) (lf 3342667)) (node (lf 1026915284316102788) (lf 12101532530700077023240) (lf 1108012517094375590) (lf 3416479))) (node (node (node (lf 1122313) (lf 1376310) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 14295916691) (lf 16846119099)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (lf 95507501207548606221221916) (lf 9224371956933029675162) (lf 3277083)) (node (node (lf 33537051025429) (lf 138555109113976) (lf 33537051025429) (lf 33537051025429)) (lf 46734143692805) (lf 140202699514015) (lf 3440987)) (node (lf 792726454291169416) (lf 1679555) (lf 68726792429645) (lf 9664225296))) (node (node (node (lf 13490069641) (lf 105565196386356) (lf 13490069641) (lf 13490069641)) (lf 33538661834773) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 14295670933) (lf 125357748158536) (lf 14295670933) (lf 14295670933)) (lf 139100905906333) (lf 68725718556701) (lf 3309867)) (node (lf 86441664369572614550765582) (lf 1630279) (lf 6913040483) (lf 3424613)) (node (lf 4094042157) (lf 7315496973) (lf 16040911055) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 109961766567966) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 14966972615) (lf 2023651)) (node (node (lf 113811198828687) (lf 15033172022) (lf 113811198828687) (lf 113811198828687)) (lf 4362526773) (lf 119311441764553) (lf 2040001)) (node (node (lf 14563860617) (lf 15772336214) (lf 14563860617) (lf 14563860617)) (lf 140200551866527) (lf 69825498701915) (lf 3211591)) (node (lf 811043) (lf 7896134315035445444742) (lf 61029942616163) (lf 3506547))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 1369121227842879504) (lf 14027432081) (lf 2039929)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 16845856923) (lf 16711950553) (lf 3547567)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 565315) (lf 105785658223678075989245982) (lf 3391829)) (node (lf 56628540137479) (lf 114912455614601) (lf 66527500755017) (lf 3359103))) (node (node (node (lf 9731907719) (lf 13423149128) (lf 9731907719) (lf 9731907719)) (lf 12953460881) (lf 8043744303020015894674) (lf 1711436586065690716)) (node (node (lf 10182981059645553156114) (lf 15436636262) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103916399665309) (lf 53332555816989) (lf 3522847)) (node (lf 85837127663781805736230924) (lf 97926681079912863791333380) (lf 53332690051153) (lf 3318163)) (node (lf 96768365985928) (lf 1794255) (lf 13429788191944845393964) (lf 117657408552976))) (node (node (node (lf 15944059559941) (lf 116560312827956) (lf 15944059559941) (lf 15944059559941)) (lf 11363464594523139899412) (lf 52232641372183) (lf 2089213)) (node (node (lf 117110136283269) (lf 136352864600136) (lf 117110136283269) (lf 117110136283269)) (lf 35738356244535) (lf 139103322218715) (lf 3424565)) (node (lf 855771350710796430) (lf 47833655336967) (lf 1876069) (lf 3408231)) (node (lf 7315365933) (lf 14832738501) (lf 140203773452495) (lf 116558702215196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771861020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 1695823) (lf 1958065)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 99517749035156) (lf 12617996332616565440534) (lf 17114800321)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956079) (lf 139103322218701) (lf 3391803)) (node (lf 8191210140077751713934) (lf 98531217785703672605851654) (lf 13134568226422340206628) (lf 3309933))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 1712209) (lf 1859795)) (node (node (lf 97316511015049) (lf 16643981366) (lf 97316511015049) (lf 97316511015049)) (lf 1531963) (lf 15101272279) (lf 3187075)) (node (node (lf 118757323341960) (lf 126458870415456) (lf 118757323341960) (lf 118757323341960)) (lf 4362592317) (lf 69825498701903) (lf 3457353)) (node (lf 99517145063557) (lf 57729259987013) (lf 13208364209916567371814) (lf 3449251))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 12953460911) (lf 5839167571) (lf 8389615707)) (node (node (lf 12013756563) (lf 13422362691) (lf 12013756563) (lf 12013756563)) (lf 68723570860061) (lf 8255135771) (lf 3178773)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 1630403) (lf 140202833862815) (lf 3359063)) (node (lf 127004935774343) (lf 972888033719779464) (lf 876643) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 15436415078) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 1531270608053633044) (lf 16980484285)) (node (node (lf 117108525670547) (lf 16912449603) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472885) (lf 68725987057749) (lf 3326245)) (node (lf 990878240020267148) (lf 117111478853765) (lf 12986944728738600452128) (lf 3514795)) (node (lf 1925293) (lf 1679437) (lf 9298226494919463764140) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 5436465167) (lf 130857723101360)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405335) (lf 122609976533143) (lf 2072825)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 69823216672815) (lf 9298167940976811344076) (lf 3350935)) (node (lf 53330676293663) (lf 127008023060679) (lf 130307497435301) (lf 3260783))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 53331750363153) (lf 17114800375)) (node (node (lf 936845489248256136) (lf 13087801408) (lf 936845489248256136) (lf 936845489248256136)) (lf 94905178124558541550665754) (lf 123709622493385) (lf 3293443)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 11806208975238779502624) (lf 52232909938719) (lf 3244363)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 1108016365720846534) (lf 3219847))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 5839151123) (lf 17114833147)) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (lf 68723570810925) (lf 14832853147) (lf 3227927)) (node (node (lf 1286173) (lf 16913358972) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 140202699579599) (lf 3490135)) (node (lf 92919941079177) (lf 745549) (lf 1925347) (lf 98965710602256))) (node (node (node (lf 13490004101) (lf 16912810108) (lf 13490004101) (lf 13490004101)) (lf 12550824083) (lf 990910679573217476) (lf 1720444884832075870)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (lf 103915996946589) (lf 68725987057693) (lf 3162411)) (node (lf 1302559) (lf 8412634141899923931268) (lf 15101321433) (lf 3342691)) (node (lf 128655344124076) (lf 6241755205) (lf 13503516619794991923246) (lf 11275567132)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (lf 3288719375) (lf 14027448519) (lf 811091)) (node (node (lf 113810124972175) (lf 13422362678) (lf 113810124972175) (lf 113810124972175)) (lf 30239992635415) (lf 9076770979996205891734) (lf 2072769)) (node (node (lf 118208171532435) (lf 125358687682646) (lf 118208171532435) (lf 118208171532435)) (lf 140200686117051) (lf 9298167940976408625308) (lf 3547567)) (node (lf 303139) (lf 118211393151111) (lf 1062975421309026468) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 14027448465) (lf 17114783959)) (node (node (lf 1812111379) (lf 123158187999296) (lf 1812111379) (lf 1812111379)) (lf 12819325083) (lf 16711885013) (lf 3416479)) (node (node (lf 10404369013426501148690) (lf 15772450916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953559217) (lf 69825364418591) (lf 3178833)) (node (lf 1026919682631049348) (lf 12101532530700077006856) (lf 1108016365720617126) (lf 3441021))) (node (node (node (lf 40133315338247) (lf 12886278208) (lf 40133315338247) (lf 40133315338247)) (lf 106114751733905) (lf 14698602707) (lf 9372081034554964132026)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 106115557187765) (lf 1810525) (lf 3326235)) (node (node (lf 33537319477269) (lf 139654620758136) (lf 33537319477269) (lf 33537319477269)) (lf 55530236715013) (lf 9371954918371161194702) (lf 3490139)) (node (lf 96768366002340) (lf 1794253) (lf 68726792429613) (lf 13087408144))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 29140480991253) (lf 990910679573102740) (lf 17114587327)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 9298023808194401632412) (lf 68725718491165) (lf 3326251)) (node (lf 87421577519247) (lf 47834058006599) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 7315267629) (lf 14027432133) (lf 16040911023) (lf 10469531676)))) (node (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (lf 7449468943) (lf 13893165199) (lf 2023635)) (node (node (lf 927837190414786694) (lf 15301640246) (lf 927837190414786694) (lf 927837190414786694)) (lf 8120623157) (lf 136903762043093) (lf 16711950529)) (node (node (lf 14563844233) (lf 136353804124246) (lf 14563844233) (lf 14563844233)) (lf 140200551768223) (lf 53332690034719) (lf 3227975)) (node (lf 1351717) (lf 8486430125394151096454) (lf 61029942616135) (lf 3252619))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 15101206729) (lf 25233924200)) (node (node (lf 10403094675) (lf 15772155968) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029082) (lf 16711885001) (lf 3383707)) (node (node (lf 102814874558611) (lf 15435915366) (lf 102814874558611) (lf 102814874558611)) (lf 581699) (lf 123710025195735) (lf 3424597)) (node (lf 10846928735012479320070) (lf 119310502109321) (lf 66527500738633) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 14228455508) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 1744981) (lf 1711436586065690684)) (node (node (lf 10537312403) (lf 1925187) (lf 10537312403) (lf 10537312403)) (lf 139100906021045) (lf 68725718605909) (lf 3178789)) (node (lf 103914386186381) (lf 97926681115943859833552900) (lf 53332689952801) (lf 3375457)) (node (lf 385059) (lf 1925327) (lf 16980484325) (lf 125353990062096))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 103915996995749) (lf 1540282755446358086) (lf 17114833121)) (node (node (lf 7822230220957683957892) (lf 138551887888456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 69823350956091) (lf 139103053766869) (lf 3506485)) (node (lf 999886538786652302) (lf 56629748359175) (lf 59930162520133) (lf 3424615)) (node (lf 7315234829) (lf 15906480325) (lf 140203773452463) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 136349911810076) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 5436465223) (lf 16040730801)) (node (node (lf 112711552966797) (lf 15772057652) (lf 112711552966797) (lf 112711552966797)) (lf 846776247694688404) (lf 119311441748167) (lf 2089185)) (node (node (lf 47832446984199) (lf 126458065109076) (lf 47832446984199) (lf 47832446984199)) (lf 69823350956063) (lf 139103053717709) (lf 3178813)) (node (lf 35736342749213) (lf 118211393167559) (lf 13134550210374361710628) (lf 3342701))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 53331750412361) (lf 1859763)) (node (node (lf 792713258540826760) (lf 16912449590) (lf 792713258540826760) (lf 792713258540826760)) (lf 4228358203) (lf 136903762043081) (lf 3195139)) (node (node (lf 14496743560) (lf 15033262176) (lf 14496743560) (lf 14496743560)) (lf 35738356260897) (lf 53332689936415) (lf 3490121)) (node (lf 125906229469349) (lf 57729796874311) (lf 13208337187768711561254) (lf 3473785))) (node (node (node (lf 11208351879) (lf 876579) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 6107603027) (lf 8389615675)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 104576584825608357357961242) (lf 3227925)) (node (node (lf 120409073868947) (lf 16643981419) (lf 120409073868947) (lf 120409073868947)) (lf 1728707) (lf 140202699612375) (lf 3408215)) (node (lf 127005338427527) (lf 972891882211819656) (lf 1007723) (lf 85771570872336))) (node (node (node (lf 9731907717) (lf 1376363) (lf 9731907717) (lf 9731907717)) (lf 92484965266054652776169490) (lf 12544200348022960848916) (lf 16980353213)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (lf 106115557073053) (lf 53332555767837) (lf 3211559)) (node (lf 990895282651873428) (lf 125907571875973) (lf 1585320401457250336) (lf 3539297)) (node (lf 1532079) (lf 5436448837) (lf 1957999) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 11275583518) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 7449731143) (lf 1007715)) (node (node (lf 9961593105863934074886) (lf 12885426230) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228309015) (lf 9076798002144061571270) (lf 16980582625)) (node (node (lf 10671546503) (lf 138552693194836) (lf 10671546503) (lf 10671546503)) (lf 69823216672799) (lf 8265136760400524181660) (lf 3408193)) (node (lf 53328528777233) (lf 118210990497927) (lf 129757741859012) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1376291) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 12396576851988690042896) (lf 16712130791)) (node (node (lf 936845489248239752) (lf 109964048269376) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819341499) (lf 15101272277) (lf 3326211)) (node (node (lf 50029859676187) (lf 139653010145376) (lf 50029859676187) (lf 50029859676187)) (lf 106115691421873) (lf 69825364451359) (lf 3260747)) (node (lf 125906229436549) (lf 12101424440460528091144) (lf 1108016365720846502) (lf 3375485))) (node (node (node (lf 13356032135) (lf 17046683683) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 14430150867) (lf 17114816731)) (node (node (lf 46732801122323) (lf 14362894422) (lf 46732801122323) (lf 46732801122323)) (lf 68723570810909) (lf 14967070875) (lf 3277079)) (node (node (lf 18143888236565) (lf 17046683755) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 122609976598687) (lf 3539287)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 2056427) (lf 9664118800))) (node (node (node (lf 110512261111941) (lf 17047027838) (lf 110512261111941) (lf 110512261111941)) (lf 102266662445202) (lf 990910679573217428) (lf 1720444884832075838)) (node (node (lf 12147925125) (lf 117661166649416) (lf 12147925125) (lf 12147925125)) (lf 139100905971885) (lf 68725718556749) (lf 3195179)) (node (lf 34636831121435) (lf 8412670170696942895236) (lf 123709890961617) (lf 3375461)) (node (lf 1417261) (lf 7315497029) (lf 13503584176538449985582) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 10603749406) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 14966989007) (lf 679987)) (node (node (lf 96217938911367) (lf 14227767350) (lf 96217938911367) (lf 96217938911367)) (lf 34638307581975) (lf 9076798002144061472918) (lf 16980385985)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115691307167) (lf 1826911) (lf 3178821)) (node (lf 319523) (lf 127008023044231) (lf 129757741613220) (lf 3359091))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 123709085556937) (lf 16577781975)) (node (node (lf 3422724115) (lf 125357211287616) (lf 3422724115) (lf 3422724115)) (lf 16845889723) (lf 136904298930377) (lf 3449251)) (node (node (lf 87421711769747) (lf 136354743648356) (lf 87421711769747) (lf 87421711769747)) (lf 106115624304816) (lf 69825364353055) (lf 3293521)) (node (lf 1368103) (lf 119310502125765) (lf 66527500755045) (lf 3506557))) (node (node (node (lf 1188959098322862084) (lf 1376323) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953460905) (lf 14430134419) (lf 2072701)) (node (node (lf 10182836931262867980292) (lf 15302418532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115557187741) (lf 53332555817045) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 139654889193596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042086981) (lf 8265145767599913156766) (lf 3277149)) (node (lf 92919873962120) (lf 1925325) (lf 68726792233005) (lf 109960827043856))) (node (node (node (lf 13490266249) (lf 13087703092) (lf 13490266249) (lf 13490266249)) (lf 4094074901) (lf 1761367) (lf 9408965512754617893054)) (node (node (lf 117108525670533) (lf 13422649416) (lf 117108525670533) (lf 117108525670533)) (lf 9298010295745849426076) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 105014032031895) (lf 56630151028807) (lf 15504023779) (lf 3506533)) (node (lf 4094009381) (lf 14832771277) (lf 17114718383) (lf 13087506460)))) (node (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 16040845519) (lf 2023603)) (node (node (lf 927837191354310790) (lf 15435874358) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120705079) (lf 14564384981) (lf 1843393)) (node (node (lf 10067542152) (lf 138552827412566) (lf 10067542152) (lf 10067542152)) (lf 864796144299262110) (lf 53332690001999) (lf 3375433)) (node (lf 10773132750418740527108) (lf 8486466157489704943750) (lf 61029942616103) (lf 3375481))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 14027399313) (lf 16712130777)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 9150593986187843240136) (lf 3211529)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 680003) (lf 123710025162959) (lf 3473749)) (node (lf 10847144907794593103878) (lf 972891882211819716) (lf 1925227) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 14362673238) (lf 110510650499207) (lf 110510650499207)) (lf 3691421747) (lf 51132995510293) (lf 1711436586065559612)) (node (node (lf 12147925139) (lf 1925315) (lf 12147925139) (lf 12147925139)) (lf 139100906021021) (lf 51133398294557) (lf 3195173)) (node (lf 121508719730843) (lf 117111747322053) (lf 1585320401457348688) (lf 3408225)) (node (lf 10994736881380318609442) (lf 1794243) (lf 15906676941) (lf 126453501706256))) (node (node (node (lf 42333143965709) (lf 123157382692916) (lf 42333143965709) (lf 42333143965709)) (lf 103915996881045) (lf 1540282755446358038) (lf 17114833089)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 35738356211759) (lf 121510733455517) (lf 3522869)) (node (lf 999903581552459926) (lf 56630687948871) (lf 59930162520101) (lf 3457383)) (node (lf 11879686309) (lf 13758931085) (lf 140203773255855) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f24acc29f10a5 0x694144495b86f2 0x190c33840f581ea 0x11fa4afc30f12bb) (w 0x18442304961888a 0xc640f649638cb6 0x18443384315862a 0x25963d987708633)) (q (w 0xa0a4b3c3ff0111 0x1534247496985c6 0x1ef43a2496b8c6a 0x257a38fc71f12db) (w 0x1ecc3d8496f8a52 0x196c4b9c75f12e3 0xcda4bbc56312eb 0x189c2d741cf839e))) (q (q (w 0x185c23f49798c3e 0x25f6222846292f7 0x25fe06f80ef0025 0x1ebc4c0c7bd0f75) (w 0x197c4c2c6711307 0x4a4c3c6430a6a 0x12024c4c10b021e 0x125a4c5c445020a)) (q (w 0xe1c248c4910c3a 0xd9423844978a7e 0x22d24c7c0fb131b 0x2302347c6910d1e) (w 0x1a3e347892d0d3a 0xc4e189831703d9 0x23b218bc5730b45 0x24324c8c4b5097a)))) (q (q (q (w 0x26464c888fb0966 0x264e25e84bb11e1 0x264c49584b911f5 0x21e4259887a9327) (w 0x1eec3de879e932b 0x2666079846e932f 0x266e3a287bd0e71 0x1e5e35e87970c31)) (q (w 0x1ecc387499d8e72 0x26863d6872a933f 0x1eec4d1c7bd0eb9 0x11924d2c5670f77) (w 0x26a623e89a79336 0x26ae35a875f0ac9 0x1c4435c87630acd 0x23c425489128e23))) (q (q (w 0x129425c88ee935b 0x1e543a549ad935a 0x1e3c39749af8efe 0x161a369c3cf0da6) (w 0x1ecc39d49b18c2a 0x22c24dac75f1367 0x1d124dbc8af0966 0x26e62b089a39346)) (q (w 0x1cec35a875f0ad1 0x26f64d1847c9377 0x1d8a4dfc38d0b65 0x1c4419649c18eca) (w 0x131415581348e23 0xaae4d5873a826b 0x19b2262c38d0929 0x1e9439e49ab8c86))))) (q (q (q (q (w 0x56c23386d71387 0x150e2a184928daf 0x19c24e2c6110cd9 0xaac23449c7934a) (w 0x27261af846c8557 0x272e45784b91169 0x7b24e6c6430cdd 0x273e0d081a7126a)) (q (w 0x225a4e8c38f0921 0x19c24e9c8950966 0x275e32189d58606 0x1fea365c6cb0211) (w 0xa0a4ecc7ef01e6 0x9240f649db8c3e 0x21e425e888893bb 0x1fe425c87fe93bf))) (q (q (w 0x2174079885093c3 0x23b4079887893c7 0x21c4079889693cb 0x2224079890c93cf) (w 0x27ae079812493d3 0x27b644680f31221 0xf3c379875b0e61 0x17dc0f649ef83be)) (q (w 0x9ac14145f78b96 0x4a4f9c0e713e3 0x68414449f5871e 0x27e605e80fc93ef) (w 0x1bd60ef86b10de9 0x75a4fdc44f08dd 0x1e7436649fd809e 0x3ac076887a8d9b)))) (q (q (q (w 0x142c23749d993b2 0xf141fa83c693ff 0x1b4635886d09403 0x2472471c8e30025) (w 0x23ba501c4a9097a 0x281650188fb0956 0x11943ba87950e7d 0x39423a4a078b0e)) (q (w 0x11a2504c35f0a12 0x1d943a049bb9376 0x27d61a289f49417 0x69c506c25703b5) (w 0x28463d287a2941f 0x2742509c9b30f41 0x1ef43bc49d18a7a 0x19c250ac76f0ef3))) (q (q (w 0x1bcc0ef4a178c92 0x28660e281d88de7 0x4fe22c813f09a5 0x76a50dca130c79) (w 0x11fa124c2490342 0x3ac0944a1d8632 0x206640c8012943f 0x28860888113021a)) (q (w 0x28844678989103d 0x288e276815a9313 0x1ed2512c25703b1 0x13b432f4a278f4a) (w 0x28ae265862a9453 0x2482516c62f0c81 0x28be32f86430d02 0x18322b2c18f0ac9)))))) (q (q (q (q (q (w 0x1a6c4584a318bca 0x89c10f83369467 0x267e4cf87b0946b 0x244251bc0e90251) (w 0x133c2aa4a398d02 0x28ee0c1817b0836 0x1902329c6530c55 0x28fe3178a3d8962)) (q (w 0x29061e789a10f11 0x1e943a44a438bda 0x1c8a523c7c1148b 0x29263b087238f4a) (w 0x1bc4525c79d0d51 0x19543154a4d800a 0xb7417781ec949f 0x14525872c94a3))) (q (q (w 0x174432e4a4b879e 0x25d64ba855e94a7 0x295635a87b10cbd 0x15a452bc9730cbd) (w 0x296e3ce872c94b3 0x1c8252ec52108f9 0x76a52fc73b0f66 0x9a40f64a6180d2)) (q (w 0xb7c17981ec94c7 0xbce3dd867085bf 0x271e1838529138d 0x60c0be82b50641) (w 0x1abe35886ae8643 0x76a358c26b0191 0x29960d385910c12 0x160a533c1931375)))) (q (q (q (w 0x1cec3b884610c2a 0x27042af47718d6a 0x14a4535c7c314d3 0x25b43d74a6d92de) (w 0x29c63b2874c94df 0x4c539c0e313e1 0xc9c4ae4a7581ea 0x1ebc3e085630cbe)) (q (w 0x1d2435e86b70eba 0x190c222847d0e8a 0x190c32d432789ca 0x139c06984628d7b) (w 0x29e6321865e94ef 0x158a4b9c9730ad1 0xd4445749bd937a 0x111423e4a7b916e))) (q (q (w 0x29fe52b856294fb 0x7b2540c9a30ac5 0x1d943934a838ca2 0x2a161a884608e4f) (w 0x11a4543c9c30f69 0x164c2e8834b0cb6 0x18442314a898b22 0x1ed43a08a8b8cbe)) (q (w 0x1bec37e86b70d72 0x1aac35480048d73 0x1adc39e84628d53 0x118c4cd8a5c8d57) (w 0x109453646b7888a 0x21e41a888808df7 0x1d0637a87928dfb 0x2a3644e83511129))))) (q (q (q (q (w 0xdba547c3ef0cb5 0x32c234436f8066 0xade15b862a9523 0x4a549c6bb0e01) (w 0x70c0f64a9584d6 0x2a6634d8872952f 0x5a254dc69b10a9 0x1aec37f41698272)) (q (w 0x1bfe52681de8d77 0xdaa526c5d10cb5 0x16442c9802907fa 0x15a254ec1a714ca) (w 0x1bc40ef4a499492 0x2a7e54384628de3 0x183c2c14aa18cb6 0x1cb639683ce9547))) (q (q (w 0x7b2552c2d503d9 0x2a52176c2ed05b6 0x2a561448283034a 0x2a9e45e82ed0fe5) (w 0x1184554c6110cbd 0x1ad635a873b0f62 0x255a555c6811119 0x134a556c6810d1a)) (q (w 0x134e327854b0276 0x1c82557c4e71375 0x80c1414ab192ca 0x1c963ca87249567) (w 0x164255ac0c504dd 0x184c3384ab78bc6 0x1a9435180049573 0x1a9627384628d47)))) (q (q (q (w 0x28d40e44abb9012 0x2afe2738562957b 0x2a0a193c521064d 0x152c33b4a838b9e) (w 0x1ec45174ac18c9e 0x2b0e34d88b2945f 0x2a062908a8114b9 0x1fc2562c44514b9)) (q (w 0xbf43a04ac789ce 0x19b4338821b0bda 0x2b2e1b485929593 0x9ac00981af1461) (w 0x29d2518c2830512 0x217253ac1c305da 0x4dc0b34acd8386 0x120c4d18566959f))) (q (q (w 0x1792569c52315a3 0x1a04306865503c6 0x148443741e38b9e 0x1f0c5644ad590be) (w 0x1d8c53f87650592 0x1d8e29086430ac6 0x19da56bc1370191 0x31c22d4ad98636)) (q (w 0x2b76346888a95b7 0x139c0c88a811559 0xdcc4368a751012 0x13c1a2839b07ba) (w 0x243c22284bd15ba 0x12ac346891f096a 0x230253ac62f0c82 0x1a3453a8aad8d36))))))) (q (q (q (q (q (q (w 0x2b7e25a864094eb 0x18bc570c4ab0c81 0x2b9603880ac95c7 0x59a573c29b1151) (w 0x12f43204ae98276 0x1a6c14d88c095d7 0x1a3453a8aed914e 0x2bbe34d88c294eb)) (q (w 0xb3c578c18914fd 0x195456d862a95e7 0x28ec0be82b5156a 0xe6c1ed841d068a) (w 0x12ac25e891b1477 0x195c2ac804f068a 0x2b6e320845d04e2 0x148456d8ae1103d))) (q (q (w 0x29d42d4862f0a2e 0x2bde575839a95eb 0x207c56d8af98836 0x2b6e027834515c2) (w 0x18642f6819b0e81 0xb0c139840b0436 0x19b44ae85c103f6 0x1e6c32d865f0abe)) (q (w 0x1d943d7875d0f82 0x1d243a687bd0f4a 0x111456286b70e8a 0x2b6c3a0c4e50c86) (w 0xdcc317859915ea 0x28ea3a6ca750b52 0x242c40e84ab097a 0x13c1a28adf0c82)))) (q (q (q (w 0x2bda51dc2710ab2 0x106c027834515c2 0x195c2d4862f1476 0x2b7a3a6c74d14ea) (w 0x9bc5274a3b8c5e 0x1f044ea8a3284df 0x148424187490f4a 0x207408888971202)) (q (w 0x1d2607f864306e6 0xaee15d82b90c55 0xaec0c082b3056d 0x9be085845b04de) (w 0x207a159c5210e81 0xf6c20e82b304de 0x190425584bd0736 0x18bc2cc8a3b0e92))) (q (q (w 0x16a4027834506e6 0x1d341388a750cae 0xd142468af884df 0x44457b42b7809e) (w 0xadc13783dd104e 0x13c1a2862f0e9a 0x22643a0889684df 0xa640828ac2856f)) (q (w 0x1f1414d87150e02 0xadc12f895f061e 0x18bc2cc81b715be 0x9bc2948a7506e6) (w 0xade214855e84df 0x9be3178ae104dd 0x22a4246c29b15dd 0x3fc029811e8e03))))) (q (q (q (q (w 0x9be13787008e83 0x14ec1e789a10eb1 0x1d263288ad88a77 0x4a23a6c2290139) (w 0x293e25e89a180ee 0x9ba56cc0ff0901 0xa6c44b426f8d02 0xdcc1938aaa95b7)) (q (w 0x18bc56f887b14ea 0x2a641378ae310fa 0x2af453d426f84de 0x17441a58a950b1e) (w 0x197c32d8461057e 0x1d143de87af0e72 0x1114577864314ba 0xd14027897f06e6))) (q (q (w 0x2a662728641097a 0x2b0a552c2e11549 0x18bc13785a91532 0xbd254cca7515c6) (w 0x1a0454c42038406 0x2a663178adf1466 0x13b40c887631471 0x166456682ed0ff6)) (q (w 0xe6c20283dd14ea 0x240454c804f068a 0x2b7c41e890915c6 0x18bc1378641097a) (w 0x6ac10f8a308ec7 0xa0c13580130392 0x217a0d5ca950512 0x1e9439e8461088a)))) (q (q (q (w 0x198c2c987b50696 0x9f430685d10bca 0x78a39ec2bf0cae 0x4c22d862b035e) (w 0x25fc1428adf0cae 0x22a44c5882c83c7 0x25bc40f445b864e 0x1efc22d89211132)) (q (w 0x30c3d981850e8e 0x198c31587b1018e 0x163c34085d10caa 0x78c004836b0366) (w 0x89c0e1873d050a 0xdcc0f081e7043e 0x10741ed8adf0b52 0x6ac3b184e5057e))) (q (q (w 0xf4420d84151532 0x190425e839b07ba 0x195c137897f15c6 0x18bc1a2804f0b56) (w 0x96457240c394ea 0x10b43ed81c903c7 0x1ecc0c8875f0ad2 0x18ec5028a2f0ffa)) (q (w 0xc8222dc4e50c82 0x1ecc3a3848101fe 0x148c230882d0e76 0x64449d89bd06a2) (w 0x111419388ff1016 0x190425e868108b6 0x72454e84e50646 0xafc3b180c305da)))))) (q (q (q (q (q (w 0x105420e8a990356 0xe6c1ee83d10836 0x9bc4bf8641097a 0xdcc3178ae315be) (w 0x16ac2d4804f068a 0x29fa061ca750cae 0x6ae32184ed031e 0x24bc0e4c4bb0c81)) (q (w 0x1182137c0c30c5e 0x16a6331845b950e 0x1a0413745ab86a2 0x1cee227847084df) (w 0x19c239ec7bd0edd 0x197a3b1c535060e 0x34c279897d150e 0x8a404f47b1859e))) (q (q (w 0x25fe279897c8f7b 0x2b204dc09b0301 0x13cc2314a2f8126 0x4b409789ee9463) (w 0x29d631781c89473 0x1dca52fca5f0769 0x14f42474a95944e 0x26c42324a9988aa)) (q (w 0x190c4aa4a9d86a2 0x118a55ec68b0cbe 0x2a92561c9611336 0x7b2566c2e5129a) (w 0x119216bc2d705ce 0x2a7c32f4ae594f6 0x190c57ac4f3153f 0x2be64d7848095ef)))) (q (q (q (w 0x27ba558cab10761 0x169a57dc5e90bd6 0x1c7c1d84afd8c2a 0x2bfe2bb85ae8e3f) (w 0xa12580c043024d 0x2c0e0778129004e 0x1982582c53512bd 0x1dca233c467150e)) (q (w 0x1e543bf47738f4a 0x2c1e0368a368eff 0x1982584c99b08c1 0x1dd2330c589152a) (w 0x9409147758f2a 0xabc1014795824e 0xa22101c2850506 0x289c3d14a9581d6))) (q (q (w 0x190c3d1c63d0cbe 0x2c2e57e8480944f 0x120c586c96d0f3d 0x289a587c3790c7a) (w 0x265c31e4b1189e6 0x18f4586847e932f 0xaf2589c445161b 0x291c4b042bd8272)) (q (w 0x2c5e4cb895c962b 0x2c6601280270511 0x284e31e8a1308c5 0x12042c3873d0e89) (w 0x1cf62b9837906a2 0x41429a8b151609 0x3ac51888068e8b 0x3cc2384b158196))))) (q (q (q (q (w 0x2c7631382809637 0x189c1424b1f8b22 0x2c8e2278b1a9643 0x12592c30f130d) (w 0x14f424846af8d5e 0x15dc31b85b28a7b 0x2ca604880ac964f 0x197a595c307130d)) (q (w 0x13cc3314b2d89e6 0x2cc60d78284965f 0x28c2599c5730b49 0x2cde2228b359436) (w 0x18f2559cab30509 0x1c08b4b398f42 0x13cc5954b3b8012 0xde445c4b3d8596))) (q (q (w 0x1c4e38a8712967f 0x5aa5a0c7c5065a 0x15cc2d34b438056 0x11fa5a3c379168b) (w 0x190c29a8763148e 0x11c41b181b2948f 0x10f41e34b49850a 0x10c02380a69697)) (q (w 0x1df63d2877c969b 0x1e9617482d903d9 0x2b0a5a7c5770b59 0xa42384ac3888a) (w 0x190c5a0876296a3 0x1c5436d4b41860e 0x2d4e32187628db7 0x2d5645382cb0fe1)))) (q (q (q (w 0x2d5e47e82cb0ff1 0xd6c1e78a5b0e31 0x20ac08288a694b7 0x23f41a8893896b3) (w 0x2d76135811696b7 0x2d7e01582050365 0x1ef24b3c02d12cd 0x11c3a647bd808e)) (q (w 0x19562e786548e9b 0xe621cfc345073d 0xd141ce4399868a 0x15e61a48578873b) (w 0xdc21cdc3450735 0xd0c1b543718686 0xdb61a1836c86d7 0x179224bc4a1092d))) (q (q (w 0xd0c1b745e58b92 0x2ad615c8ab486df 0x25a2591c49f1645 0x17042ed496981d6) (w 0x17662e085d88bb7 0x6fa0dec1970379 0x66413341bf832e 0xd7619d835c84cf)) (q (w 0xe0a1adc33b06b5 0xcf41c24383867a 0x67e0ca819e870b 0x17b22f7c5c30bdd) (w 0x17142ba45ed8b86 0x2d860328a188aeb 0x2bca5a3c5b9168d 0x1a7455e4af389da)))))))) (q (q (q (q (q (q (q (w 0x2bee2e18afa957b 0x12356c6ad0009 0x1acc01040058d4e 0x1a9e37681de8043) (w 0x99a0efc6ef03bd 0x1c1415642678df2 0x1ace39483ce855b 0xf3a376c72b079d)) (q (w 0x1cc41e746ef8e5e 0xf3e39983ce8df3 0x131a382c751098d 0x1d4c26347298eaa) (w 0x1cae3b48574898f 0x15d2397c76d0ae9 0x1e6430c45758ed6 0x18663cd86188e63))) (q (q (w 0x1c12156c7b30559 0x1ecc39847058f66 0x1ca63b287288e63 0x1b0a36cc7150db1) (w 0x1eac35346c38e2a 0x1ace3d586b28d4f 0x1236fc7ad0dbd 0x1eb40ef40058f5a)) (q (w 0x1bb63d686ec83bf 0x1b82363c79d0d8d 0x1e7438c46e18f3a 0x1c663ce871c8e2b) (w 0x1e3238ec79d0e55 0x1e3c377472b8f1e 0x1cce3ad87368ddf 0x1be2356c75b0d59)))) (q (q (q (w 0x1c3436046f98eb6 0x1b9638686e48d83 0x1baa36ac70d0da9 0x1c3436446eb8e1a) (w 0x1c2638687088d93 0x4a386c8df0025 0xd1c00943d987b2 0xd0e1a18012868f)) (q (w 0x4a39bc8390025 0xd1400943398672 0xd261a48012868b 0x4a1e9c3d30025) (w 0x216400943df87be 0x1d4e46b80128ea3 0x4a3aac8c70025 0x22b4009475b9196))) (q (q (w 0x1da647380128ecb 0x4a3b5c8eb0025 0x224c009476d919e 0x1e3e46d80128f1b) (w 0x4a3ccc8d30025 0x1f54009479b90ee 0x4e3fb80128f3b 0xf8a008c01107c5)) (q (w 0x3c1f1400b8016 0xf8e0cd872e801f 0x1c722bac19b0ae9 0x6344e3471d8336) (w 0x1eae2dd8b0e8e5f 0x165239ec5b90e79 0x6ca3d6c6630ba2 0x1ece1428ab3004e))))) (q (q (q (q (w 0x2c007801111c5 0xd9c1e447d59292 0x178417a47f7887a 0xa1441cc59104d2) (w 0x21660d38b210512 0x194455982f50505 0x9ac14246518c46 0xa844384877834e)) (q (w 0xde44414893853e 0xdec35448ad90f2 0x231e23f8483089a 0x232e49d835111fd) (w 0x233e18383011151 0x24ea469c1a50509 0x206a46bc8ff0b7a 0x225246dc8230b7a))) (q (q (w 0x23b246fc89d0b7a 0x1fba473c9050b7a 0xd0a475c2c70596 0x11d44cc89c788a6) (w 0x21e42de8880961f 0x24e42de88fc96c7 0xd6403d86d696cb 0x1b5e017828080f7)) (q (w 0x2d7e1448b5f02d5 0x292e22484471495 0x161a524ca490769 0x18541448b67833a) (w 0x2da623484610196 0x7b25b5c9b312ca 0xcda5b6c24f0486 0x146c50b4b6f85f2)))) (q (q (q (w 0x2e605c8130942f 0x158a098c6230cd1 0x9a415e4b718a3a 0x115c08a80c8857b) (w 0x38c09b826b022b 0x2dce3dd856281c7 0x2dd626b851b142e 0x158a5bbc4d708c1)) (q (w 0x2dee26b8b798a36 0x1e5a5bec4d716e1 0x136c5bc4b7f8afa 0xffc127808c96f3) (w 0x2e061ff808c849f 0x2e0e18785290ce5 0x25aa5c2c0f908dd 0x15243ea496b870e))) (q (q (w 0x443b24b878a9e 0x2ba5c4c00b001e 0xd441da4b8b8102 0x17e02f8b28971b) (w 0x210a185c30b0ce1 0x2e3e0ca819b0b0a 0x2e463e286db02e1 0x196a383c70705a5)) (q (w 0x153c2484b938b8e 0x2e5e323865e972b 0x18d433b4b99858a 0x84c10b866e9737) (w 0xcfc19d8460973b 0x1acc3c185da973f 0x1acc39a45db8b82 0x123a5d0c42f0e6b)))))) (q (q (q (q (q (w 0x2e4a5d1c637071a 0x7cc3314b938b82 0xd5c3b841f38baa 0xb045cb4ba58ba6) (w 0xf9c551865a974f 0xf42d34aa38ba6 0x85c1088b329753 0x2cce3ba87a68423)) (q (w 0x20225d5c4130b45 0x2ea25d6c2e505c6 0x15cc2c14ba98076 0x2ec634a888e975f) (w 0x1a544554bb3914e 0x19b25dbc8e5176b 0x19c25dcc5c70b86 0x253a5ddc2fd0c96))) (q (q (w 0x2ef64a588bb0cfe 0x2efe33d86951185 0x2efc460868912ad 0x84c10a81729783) (w 0x8561f885828427 0x17c41f8c38d0b59 0x2f162b98ba89787 0xd0a5e3c4270765)) (q (w 0x17c433b4bc98066 0x2f362948b169797 0x2f3e22780f908e5 0x2e225e8c2f90ce1) (w 0x1e2c2f64b89917a 0x2f5612d87e697a7 0x2f5e2e085c50b05 0x144a5ecc64b0cdd)))) (q (q (q (w 0x1e9a5edc47107f6 0x441a247a78efe 0xf9c1f5896297bb 0x1be43c285d897bf) (w 0x196c5ef81fb17c3 0x2dec2728569144e 0x1e4c2f64bdf8c86 0x1bfe16486fe97c7)) (q (w 0x17b2310c6210ced 0x113c5d14be58f22 0xc343794ba38936 0x5cc360808e97cf) (w 0x1b062128560811f 0x1f525f4c38d078d 0xdb25f5c4330872 0x2fb6237847107f6))) (q (q (w 0x196a5f7c00901ce 0x26cc4b884610b02 0x2dce5b9895c97e3 0x2fce415852912ad) (w 0xec25fac5f50b69 0x190c53f4bf78696 0xdb25fdc52917f3 0x11bc23883fb0016)) (q (w 0x149428d86f897fb 0x149428d872c97ff 0x2dde2238b769803 0x300e227849d08dd) (w 0x158a602c4e50ac5 0x9140f64c0789da 0x13944534c0984a2 0x2dac15f86b49817))))) (q (q (q (q (w 0xe1c1c78bdc981b 0x303e073834497bb 0xf124c7c44f131d 0x11a2608ca0106e2) (w 0x17342bc4c13936a 0xf1c01483be8af3 0x305e1b883be982b 0x158c60cc9b508c5)) (q (w 0x1b5e36b82829837 0x19b260ec457068d 0xa0a60fc5630f76 0x3002610c0f905da) (w 0x67c2c34c238d52 0x2eae1bb8baa984b 0xd3e1a785d30b05 0x1d24126824103d9))) (q (q (w 0x258a613c5f10c1a 0x25c44d985d306ae 0x102c20385a29853 0x24404087649857) (w 0x17ba616c0ad015e 0x8c0554c2f8f12 0x149c2b34c31815a 0x30ce2e886628a4f)) (q (w 0x67a61ac547091d 0x18d45e14c3783f2 0x1e8e30887a29787 0x1d8461cca110c79) (w 0x16ba61ec5631877 0x18b433585ad04de 0x14541ea851084df 0x1456291880e8a23)))) (q (q (q (w 0x30fe2b189c10f51 0x21b44f182e50505 0x1fb413884ed09ce 0x232620c61f12d2) (w 0x310e05580ad0046 0x272622c191157d 0x311e0bf817d045a 0x214a624c4451425)) (q (w 0x31364288c4b853a 0x49c06f80630ea1 0x3bc0944c4f8246 0x313e6278c5180da) (w 0x2ce2629c5bb0c79 0x21aa59cc351181a 0x256442a4c5592b2 0x2c3c26a898698af))) (q (q (w 0xde4522898b10ba 0x28b458288650f82 0x42c086880f10be 0x21aa4c5c0410ea2) (w 0x119a587c9590d32 0x2152233c60f0c2a 0x21aa587cb0f0d3e 0x29403c4c4b9896)) (q (w 0xfe1998183007e 0x29625281110a85 0x1d74199c96d08fd 0x31663218af28a87) (w 0x316e429829b1535 0x21b22a1c5430ac5 0x13b461e4c5d94f2 0x31662948c5898bf))))))) (q (q (q (q (q (q (w 0x31863218a550f7d 0x13b41678c6392ba 0x312e62d8c4a98cb 0x217a62dc61114fd) (w 0x19c09445158a2a 0x2b54222854298cf 0x25b44b04c6990be 0x11fc147867098d7)) (q (w 0x118a636c96d1302 0x1ebc39c865f04ee 0x1114272864318da 0x31c6031834698df) (w 0x2c643a8826b12d1 0x287c17181230082 0x148c2a14a1f81d6 0x31d6272886c98e7))) (q (q (w 0x1904318862d18d1 0x2174178886d09ca 0x187c3204c778326 0x287c42a8c770506) (w 0x256443580eb01fe 0x287c42a8b0f10c2 0x48a63bcc4b10a2 0x312c4288c7701d6)) (q (w 0xbc463a854298ef 0xa0c0c684450a46 0x434135880f10be 0x10403387510216) (w 0x1f2c091812901fe 0x3ac50f885518ee 0x312c4288b0f10c2 0x19c3a84c7590ba)))) (q (q (q (w 0x48c094810b021e 0x49a63cc80f18ef 0x31f602d8c7b821e 0x1d4263fc6310c81) (w 0x31f463b80ef01be 0x21b41658bf898ef 0x1a34318886f15aa 0x139c0c886410d02)) (q (w 0x1fb4587886110ba 0x30ec55f4c8198ea 0x32066408c549907 0x63c4078c770f95) (w 0x148c4b04c778312 0x321e407885f190b 0xa242c882bf1865 0x2cc659881af0c4e))) (q (q (w 0x3204619c68910a9 0x43c0898c869913 0x16ec4324c8781fe 0x37c0914c8b90b6) (w 0x32343ca8750991b 0x2cc60778b30991f 0x1456085810d0a29 0x317615f82e518b9)) (q (w 0x21924f8c0df13e1 0x216c24a85bb0c6e 0x217c0938c4f008a 0x118c31e8443088a) (w 0x1d7c3b089b31422 0x323c09180cb157e 0x49a627c4e718ee 0x145c56a8491008a))))) (q (q (q (q (w 0x2192627cc8f189e 0x1b5c0db859f12f2 0x18f42f386130532 0x284462e8b830ce2) (w 0x1d8454989711302 0x2afc3b3875f0eba 0x1d444078529061e 0x31a4089810d0222)) (q (w 0x21bc62780ff10a6 0x215442e84e71912 0x31d43f68c771902 0x2c3c4308c4b10a2) (w 0x167c54d886a8b3f 0x199c141459f9902 0x3cc30e861f1332 0x2a6e62588510b3e))) (q (q (w 0x2152627cc3b0ad1 0x21ac634c9590d2a 0x2a6e54d859f15be 0x167c4ac8adf10d5) (w 0x1043a84c7590aa 0x114c0918b030252 0x6ca581c0f30c52 0xa14559862b0b16)) (q (w 0x148c3d588648b17 0x12c42f880f0b66 0x3fc089810f009a 0x3226344886e9903) (w 0x323e09180410251 0x3cc2c5826b0ea2 0x2c6c1fd85130996 0x26645878a9b143e)))) (q (q (q (w 0x21442cf8c751606 0xa4094458b9896 0x2c0c58d858b18eb 0x312c428859f01e6) (w 0xc3c63c80788b17 0x48c094898b0082 0xafc316885310de 0x2acc5a4885b0506)) (q (w 0x3cc58d82850066 0x150a03cc61d0c3e 0x2c0e53f898b8c22 0x1d44086851510be) (w 0x4a463b80ff0082 0xafc50f87ed0246 0xcc03c886b18ae 0x2664141828509aa))) (q (q (w 0x162c30e861f1636 0x167c0798b0f10c2 0x2a6c4368c4b10a2 0x1456088812280f3) (w 0x218456a89591865 0x12f443584a9161e 0x190c5f8458b80f2 0x256634a886c8b3f)) (q (w 0x1a244378b130b3e 0x218c222847f0e8e 0x1e425e8c548b3f 0x2a6e5908592943f) (w 0x11841a5859f035e 0x111423f87471366 0x3fc2c58a1f10aa 0x21ac259885d023e)))))) (q (q (q (q (q (w 0x1e4254885f097a 0x6bc5af458b80da 0x21b43f682f10512 0x162c26a84e509ce) (w 0x12cc42e8b0f10c2 0x31a4436458b80f2 0x21ac259885d09ca 0x2c3c4308079097a)) (q (w 0xd2c21283c28b3f 0x26cc3ae84610abe 0x203c3a3896d0a46 0x47c087804d190e) (w 0x32225a4c44500c6 0x11fc3a3897118ba 0x1c5c1ad4bf1888a 0x3441f7835b8d46))) (q (q (w 0x25c435a84630cc6 0x63c2b1875f1366 0x41c08f80730f96 0x215c4178bf101fe) (w 0x21b415f84450742 0x25cc331471785ca 0x2fc63448ad492e7 0xa0c4b487ed0e2e)) (q (w 0x1d4413580b10af6 0x2174254885f1692 0x6ca38bc8610966 0x214c38b82851566) (w 0x167c5a4875104d6 0x12cc42e84a910be 0x162c587886100f2 0x1e425e886b18ae)))) (q (q (q (w 0x2b412780a88b17 0x1f2c40783c30122 0xdcc0c78189084a 0x1fb423e85630abe) (w 0x1d7c50f885517e2 0x118c39c89b312da 0x37c3f6875109ce 0x32c08e80ef01d6)) (q (w 0x111458788610b16 0x12a442f84b310ba 0x12f44358c4d00f2 0x2c244ad40a980f2) (w 0x2bf44ad424f86a2 0x167e15f8a268b17 0x6b40298b8d10c5 0x308a38bc289023e))) (q (q (w 0x11a4224834d06a6 0x1d44273803708c6 0x3ac06f80ef0fda 0x219c42b882f0196) (w 0xc4c01f8336943f 0xa2408f8717004e 0x1ea44d98727143e 0x145c42d863d0f42)) (q (w 0xfe294880f10d2 0x181415d84870b59 0x18dc19b817f1812 0x17840d685908577) (w 0x15dc15d8313090f 0x16f42dd886310ca 0xd445b442bb90d2 0x25944b889c117be))))) (q (q (q (q (w 0x1e843d4855d1366 0x139415d863d007e 0x219c42b869510da 0x444292851710b6) (w 0x12ac4358529101e 0x2bfa01fc49f10ba 0x8c443188650c6e 0x60c2de85bb0452)) (q (w 0x21b418984e5144e 0xafc17282e1154a 0x44414e8851007e 0x12ac407885d10d6) (w 0x21bc56a8529093e 0x218443485170d12 0x2a442d8079161e 0x12240c1403f90a6))) (q (q (w 0x1f2c2d683130126 0x18dc2bb85f5101e 0x218c4328189031e 0x21ac2de85bb14fe) (w 0x190c27688690956 0x2404680aa8453 0x15540a583d1082e 0x24c0c1817b099e)) (q (w 0x203a15dc2430626 0x6ac3e582bb15e2 0x21a443786430452 0xfc054885b00f2) (w 0x2c3c43087ed09da 0x31b43d78c5c8357 0x12d442f885d088a 0xfc42980790956)))) (q (q (q (w 0x218417187ed09da 0xb944368643161e 0x24c21280ac8453 0x270440787cb0abe) (w 0x1edc0c4818f048a 0x190c08d8c5d14fe 0x1e4344886f0356 0x2a9417082bf007e)) (q (w 0x21b427682d510d2 0x218417187ed05ca 0x289c43541ab961e 0x21b427682bf0452) (w 0x218417187ed05ca 0x6ae0d58c89161e 0xaec3e5842d0ac9 0x3fc082875f101e))) (q (q (w 0x34c53b8ac31366 0xb6417587ed09ce 0x31bc43682e90f4a 0x2174222868510de) (w 0x21ac25584b510be 0x21a40d58851053a 0x216c03c8b0f10c2 0x6ae01f88530152)) (q (w 0x1e4c2ec83cb0bd9 0x16f42dd86f50f0e 0x18f40fd8309061a 0x284432f895d0cda) (w 0x1d743b089711302 0x190c2af89750ebe 0x203c0c482d28453 0x7b41898709054a))))))))) (q (q (q (q (q (q (q (q (w 0x17640d685f50f0e 0x17440fd85910c1a 0x196c32f85630aee 0x25c44e0886310ca) (w 0x1efc3e185bd0b76 0xcdc17c895d162e 0x10b421487cb04b6 0x21a44358229084a)) (q (w 0xc8c4308867105e 0x21bc436864304e2 0x2c3c34486950d36 0x214c01f80a910b6) (w 0x320408f403f8356 0x11cc3a8896700b6 0xa0c313862904d6 0x5ac14482050056))) (q (q (w 0x1fb4435885d13c6 0x9c4276869b09ca 0x216c4ac8c4109aa 0x2a45878861007e) (w 0x1a6c435403f8356 0x214c01f8851053a 0xfc62a8854807f 0x16b406185ae8357)) (q (w 0x8a634681aa8187 0x9160c685230acd 0x30f2152c79f0c79 0x15dc2c842bb89aa) (w 0xb662de8b3885a7 0x21944378379064d 0x21ba174c62f0c5a 0x216c1bc83270d02)))) (q (q (q (w 0x2184255885f0152 0x21b401f8855161e 0x1e425a885d0452 0x47a175c8650356) (w 0x163a1e5c0e900ce 0x218c2e884178aee 0x1ad454286630696 0x2b52244c9b312e2)) (q (w 0x21840d584ab0d02 0x21ba267c079161e 0x257406181ed0bfa 0x9a45428863035a) (w 0xa244d989810c4e 0x3ac3af875d0506 0xb2c19587ed0ac6 0x111443482bf064a))) (q (q (w 0x12d442e82e909ca 0x21b403c84ab10be 0x216c01f88550452 0xbac58788610152) (w 0x21ba0d6c1ab099e 0x158c194868112ba 0xba6244875f0f7e 0x21742728445035a)) (q (w 0x1e4255885f096a 0x2154114886d0356 0x2184054885b007e 0x6b626782eb161e) (w 0x6b442882c705d1 0x111427282eb099e 0x12ac25a885f10ba 0x2154114886d0356))))) (q (q (q (q (w 0x1e4054885b007e 0x29e201fcb0f10c2 0x184419940798596 0x2a62b3872f0eba) (w 0x158a0d5c3790905 0x7e42ed41ad85e6 0x120c4d785a28453 0xbae253864085d3)) (q (w 0x16e4179c351140d 0xd4423443258ae6 0x122622585428667 0x11ba267c4d90a32) (w 0x28da2b2c46d0062 0x18c457045db80d6 0x1a162728b9e8bfb 0xa24141826b1791))) (q (q (w 0xb8c38bc4730e13 0x2f419c472f81f2 0x1e1e34088e88ea3 0x1a1439c896d14ba) (w 0x1d423c9c33f067a 0x134425a846f0aca 0x4140b84565899a 0x1fd409d8817031a)) (q (w 0x1b6c4d9846109ce 0x1484181874f0e8e 0x19e445588e914ba 0x23443c988e50d22) (w 0xcec19f833d0d32 0x159446488cd0256 0x23922b2c8910bfa 0xa6c43a47938d1a)))) (q (q (q (w 0xb2c22d8a788f4b 0x1484622445b89e6 0x1fb62798b9e8f97 0x1d42407c2310305) (w 0x3bc19c485b81e2 0x218e34a88e490bb 0x23a2432c29d10e9 0x16f451388678d12)) (q (w 0x1fd415f88c509da 0x266439787170966 0xce24acc8d510b6 0x70c0d281ed028e) (w 0x1dc51281db0492 0x16f42db88c511b2 0xfc3d082570c7a 0x256446486851366))) (q (q (w 0x133443188dd11aa 0x51e14e887509a2 0x2cc419c80bd10ed 0x1394505803f0f6e) (w 0x6242a149598d0a 0x281e08289e38a46 0x13b419c8143102e 0x127c3fa8369119a)) (q (w 0x216c4cc872f08e6 0xcfc0a389591192 0x21d426884cd10c6 0x283c46a4147853a) (w 0xebc2de805310ae 0x134619d833d075a 0x2342397c4af1331 0x159447081470d3e)))))) (q (q (q (q (q (w 0xd9423a41479122 0x16f4462486381ee 0x287e14f88aa92b3 0x22442b288e1028e) (w 0x15961c485ac828f 0xa222fdc6330bf6 0xa7c4484ad5834e 0x18dc1f84ae19156)) (q (w 0xcfc19e848087e3 0x2bf63198c2695e3 0x215a57fc1a510ad 0x10b43e9811f00e2) (w 0xb8c0a544d189a2 0x2bfc1444b098562 0x2ccc2c34aff9612 0x216c57f8338961f))) (q (q (w 0x16f40d388d495ff 0x1c9c3d4863d007e 0x12cc46888c509a2 0x3141428123095e) (w 0x134642d8aff017e 0x125257fc10518e5 0x81c0d84b338c6e 0x239433f88e89673)) (q (w 0x2344466868514ba 0xcfc19e84b90952 0x1e7c4b687a11366 0x18ec34f84be9693) (w 0x23443428bb696d3 0x23245a48b69094a 0x2d263d089b30646 0x23444668a5d10cd)))) (q (q (q (w 0xcf45a484af093e 0x219e3cf896d067e 0x1fd25a4c0770249 0x18dc2624b69826e) (w 0x217605e885c898b 0x2e3656a88771611 0x47c50d807712b1 0x2c243fa80bf0fda)) (q (w 0x1fb65c688d505c6 0x18f24acc077023d 0x256446285bd161e 0x6740d28339017e) (w 0xd0419d87ed0512 0x2e3446a84d11192 0x69419c44d190ba 0x1fb6141828904d6))) (q (q (w 0x217426888e505ca 0x224401f829d10ea 0x11c2268cae1028e 0x305460b485d86c6) (w 0x2f407b833892b3 0x2c265b4881695c3 0xac414d86d710e9 0x1b5a587c8ab0296)) (q (w 0x2c3c45587a505e2 0x2c3e44881470672 0x52c17880f510ad 0x51c5878ab50572) (w 0x134447086910672 0x124c20d84948573 0x2c3e25d8122956b 0x2da6318849d0925))))) (q (q (q (q (w 0x31405e82830f49 0x64458440c59156 0x1a440624b09831a 0x2e36038811e818b) (w 0x2f7e19f833d1501 0x139c5ef867911d1 0x12d446888c91612 0x48c09b87f50976)) (q (w 0x19e645580bf017a 0x19e40a482f10f49 0x48a33cc8ab0562 0x233405f84ab017a) (w 0xae406286910cf2 0x134447081471122 0x11bc1fd8470817b 0xae65ed846e818b))) (q (q (w 0x215c1fdc06b0251 0x12d415c80c7068e 0x187456f40c790b6 0x11c233cc4d111c2) (w 0x12d433c869198ea 0xce457084d111c2 0x134447080bd018e 0x2fc0914679828e)) (q (w 0x31c5708679096a 0x2f426888e1028e 0xa0c36b8750818f 0x97c32f8875057e) (w 0x282c3cb87b704ba 0xd0419f86850e72 0x1a04474864309ca 0x234444884d111c2)))) (q (q (q (w 0x31c46480bd11ca 0x31e0c68562817b 0x13440a3c69911c1 0x97c30c40bd817a) (w 0x13463218341067e 0x19e6247804d0925 0x161a1cac3950921 0x6740d388d50b72)) (q (w 0x21d412e82bf0502 0x190c26887970cbe 0xcec19f868111d2 0x1cfc3ba84e50682) (w 0x1ce442b8a0b0f6e 0x234446488c50d0a 0x31fc251849d094e 0x215a24ec8910f26))) (q (q (w 0x1252253c5b3038a 0x12ac31286310226 0x17742c844d1872e 0xe5c26884a68daf) (w 0x18c405e849d11b2 0x129e0258494893b 0x1a6c47289d71155 0x297453887c30d1a)) (q (w 0x1e1c19f833d0a42 0x23423a8c8cd09a3 0x14844eb47878d32 0x233426887868f27) (w 0x18f224ec891093a 0x287a268c7270f52 0x1840ec47878d12 0x257414587308f4b))))))) (q (q (q (q (q (q (w 0x1f0c14f8bb70c86 0x148452e874714e2 0xcfc19e878711d2 0x224424e88e10682) (w 0x127c07689fe8517 0xa7c470485b889e 0x127c079812293ff 0x2c26189833695c3)) (q (w 0x197c40b82bf0492 0x1edc030825712de 0x1ce450588571302 0x2b84464868509ca) (w 0x2394321829d10ea 0x23744ff88ab176a 0x23a4466811311c2 0x238405e828b0f0e))) (q (q (w 0xf22145c891093a 0x23521b8c3710866 0x7140d388d90b6e 0x18412b81d903b6) (w 0x18f414e885710ea 0x215a3c3c7a10d0b 0x3cc08f4ae180c2 0x2f6e25989a0976f)) (q (w 0x27fa5efc4250abd 0x22aa4ffc891093a 0xa2c46889ff0d2e 0x44c57888cc97e3) (w 0x1a2c4744c0981fe 0xa3430c8643182f 0x1ce4505896d15e2 0xd0419d833f08ca)))) (q (q (q (w 0x12bc46484a5119a 0x205c3a28c168c33 0x1864065811f021e 0x129425788cd1192) (w 0x3cc432461995c2 0x1d1c4d984651192 0x49c0948c090196 0xcec19f8ae10c32)) (q (w 0x10dc1b083c08c33 0x27fc30c88aa886f 0xa2c4688bf111ca 0x224424e88e1017a) (w 0xa2e1718ad4817b 0x1276079836308e9 0x37c13584570191 0x27440074619821a))) (q (q (w 0x16dc31e49d1892e 0x224434f8a1e93ff 0xe56089839495c3 0x27423fbc06d0fed) (w 0x18c089838f086e 0x2746229885c886f 0x16d25f8c5770b25 0x19e2604c637071a)) (q (w 0x2b840a34c1788aa 0x2b8622b84c4828f 0x1eca4d2c9a50ce5 0x3b46014c2380ee) (w 0x224463f87509807 0x1d42613c14711a2 0x23444488c270956 0x2140574751828e))))) (q (q (q (q (w 0x7040ec40858876 0x7b4619c23d184f 0x1fb413481a100c2 0x3cc17282830512) (w 0xa7442b88ab10ea 0x1d4447088dd053e 0x114c3584c419122 0x1840358338988b)) (q (w 0xa745db88749897 0x3fc3a888e11122 0x31346228c4a989b 0x3cc42b80bd01fe) (w 0x2384448829d10ea 0x148c2b14c458ea2 0x25b440b875d0312 0x25a4578810b0fea))) (q (q (w 0x114c13588cd0d62 0x51c46880bd0c32 0x30cc19c481781e6 0xa1414181a5154a) (w 0x76a619cc4b11ba 0xc5411e833704fa 0x190c474824903da 0x237457887470e62)) (q (w 0x9a412e8341067e 0x233424f812884bb 0x31044728c3304ba 0x311440b8c4b01e6) (w 0xa7c455829d10ea 0x1d44470885709aa 0x148c4de425d9122 0x224414f8bb4862b)))) (q (q (q (w 0x78a40bc75111c2 0x10fc0e18313013e 0x23643428a25066e 0xf6c12d8071118a) (w 0x143404485bd0b6e 0x2b54201820511aa 0x3d407581630512 0x21d440b851105c6)) (q (w 0xa7c14e88571156 0x11844d987a10c7a 0x237426a825d1192 0x51c05e833b067e) (w 0x976448875111c2 0x75a288c0eb02cd 0x26cc3c34685838a 0x3bc464833908c2))) (q (q (w 0xcec19f80f301be 0xce63a888e11122 0x236412b8b610fd9 0x23542de85b7118a) (w 0x1fd4276833915aa 0x51c46880bd0a22 0x239412e875111c2 0x76c43b8c4a817b)) (q (w 0x70c5124511834e 0x16dc46288d900ee 0xce428888d50b7a 0xb8c11e87f509da) (w 0x234446e80bd154a 0x23943a888e1028e 0x22443a888e1143e 0xce6259849c817b)))))) (q (q (q (q (q (w 0x144205ec0bd10ad 0x10b43e9885704b2 0x18f43d48727075a 0xcf40798339118a) (w 0x51c468825d0676 0x118219cc75111c2 0xcfc24ec4e51436 0x23840a388d10676)) (q (w 0x219c50f41478ea2 0x97414286291332 0x25942c3819d01e6 0x235419d83410f42) (w 0x2384448863d0672 0x2f40a388c90ea2 0x1d44470886511ca 0x127c4fd40bd9122))) (q (q (w 0x16f431e414781e6 0x2f219cc7a104bb 0x115424940bd902e 0x1d4606f88768a23) (w 0x1e1e2c98b390b1d 0x27423e9c43d0791 0x18c09347ed81c2 0x9d613a87308feb)) (q (w 0x1e9e5a287a70c79 0xa1240bc0770791 0xc4092485781e6 0x62462f48658052) (w 0x224603b812690cf 0x308c09248ab8972 0xaf618d82bc918b 0x232606f80ef0eb5)))) (q (q (q (w 0x124424983971839 0x9a414048cd8c6e 0x8f44ee48d5834e 0x70c12081d891b3) (w 0x23a631985ac91cb 0x27462f886330b69 0x2776184830d13dd 0x25de272864312ed)) (q (w 0x75a4fdc2f10fe5 0x6f250fc1db043e 0x6f62d185a70432 0x2bc62728643183d) (w 0x1ac259cc4e50d69 0x52a5a2c45301ce 0xabc0f64bb5856a 0xac01181d2983b))) (q (q (w 0x18d422a8c348047 0x2ed65da817c983f 0x28a632182cf1451 0x4a2611c2cd0cbd) (w 0x62c2b34c338966 0x108424c4c35885a 0x12fa210c09d0726 0x310608f812300e6)) (q (w 0xe124e4c5011391 0x9ac39b4c45880e 0x1ac43b87369897 0x111439e4c4d80c2) (w 0x2d1c4d784828e7b 0xb2c53f4c5586f2 0xdcc2414c5789da 0x2be657c85a698bb))))) (q (q (q (q (w 0x169a62fc5290ac5 0x12d458d4c6986f2 0xd4458d883c98e7 0x66c0ca85870696) (w 0x11cc26a8a2698ef 0x31e60798283057e 0x263a469c0fb11a5 0xd442c3498f8936)) (q (w 0x321e0cd81951903 0x322606f80ef0e6d 0x11fa648c7190f15 0x177416949c5938a) (w 0xa7c41942d3834e 0x325631482849927 0x32240f682690505 0x1dc5b088e50492))) (q (q (w 0x2c7a64bc2571092 0x6845314c99834e 0x298e42482890506 0x20d264dc3ef0759) (w 0x1a34425829f0d2a 0x31b43ae4c9d9066 0x32860778288993f 0x1cc2651c3fd06d5)) (q (w 0x32960cd8199088a 0x329e56f861f10ad 0x32a632185210cd9 0x20f403b80ff13d5) (w 0x2a4c652882f0532 0xc0c4ea87c50f7e 0x1a0442786430a42 0x20cc0cc8197097a)))) (q (q (q (w 0x1a6442085fd107e 0x20d24f5cc9d109a 0x27ae4f58cab8d36 0x148465287bf13a9) (w 0x20cc340884f0c86 0x1a6c41a85fd107e 0x327442686991082 0x20bc0d3836c995b)) (q (w 0x187406284710066 0x2b7c25a8ca701e6 0x27ae4f58cad107a 0x212a4bec4e512f9) (w 0x1cda649c9eb1926 0x48c094810d00d6 0xfec39b4cad894a 0xe5c644810d0916))) (q (q (w 0x32be64481228917 0x31340eb81c31549 0xb644218ad5034e 0x32bc24f883d09ca) (w 0x212465688410916 0x27ac4258c9d109a 0xe3441d8c93106a 0x122e41783971912)) (q (w 0x16442c985df06d5 0x15dc0d38b31195b 0x20f464384e51086 0x25941d08c9d109a) (w 0x210a657c7a112e2 0x31dc26485130516 0x3cc24f8147018a 0x324c41a8c9d195e)))))))) (q (q (q (q (q (q (q (w 0x15643d08965105e 0x139459888428517 0x127c39b883d190e 0x12642478113021a) (w 0x122c64e884d0516 0x1e844b889650c6e 0x15044af884e8517 0x294247880d0a2e)) (q (w 0x32744268833094a 0x2941458840814b 0x1e7c4c0848b0c6e 0x2964f5884b0c7a) (w 0x714145cc891899 0x95c59381a703b6 0x20bc05285bd1086 0x324c41a89eb1096))) (q (q (w 0x314439b40a58916 0x12a42628113021a 0x3a052c0a51076 0x18c2488a01083e) (w 0x2a941418c890226 0x21242d685b30456 0x18a464988350c6e 0x12a405284550c4a)) (q (w 0x714644441f871a 0x95c0d381d5050a 0x20ec16c8843105e 0x20f43f584f3083e) (w 0x294314844f12d2 0x27ac4258c9d109a 0x7b2052cc93106a 0x178420fcaa511aa)))) (q (q (q (w 0x69c0ea85910386 0x210c41782570aee 0x27ac42588490b7a 0x107a22acc93106a) (w 0x95c2f081d50386 0x164464988351092 0x312a20fc577034e 0x70c55282811632)) (q (w 0x21240ea81db038a 0x15a2245cc93106a 0x70c5fa44c5885a 0x20360798bda8a83) (w 0x1dc64b88e51549 0x210664988351092 0x3ac41e897f0fd5 0x327442680cb01e6))) (q (q (w 0x21245528a628fd7 0x257e4178c93106a 0x1a242298c79109d 0x17d43d289790e6e) (w 0x122c0d2895f0386 0x321c2c3883d0696 0x3274426819b032a 0x324c41a825708aa)) (q (w 0x212c417841f1086 0x26cc4b287eb13d6 0x20fc22a863d0f42 0x2964f5884b014a) (w 0x20bc05288411075 0x107e16a88d4814b 0x23640ed80610515 0x20d442481a7083e))))) (q (q (q (q (w 0x210a145c82f1926 0x294422828b13fe 0x1cc222ac9eb1096 0x1c6c3768645088e) (w 0x2c8c41e83510706 0x20dc001819908ee 0xd2c5c785d3108e 0x6543d089650b0e)) (q (w 0x16942078c9d109a 0x11543cf87790b4e 0xa2c42185b70336 0x27ac42580a5108a) (w 0x29042f74003832e 0x20dc0ee86430c8a 0x25945c785d3108e 0x103c64e884d0f42))) (q (q (w 0x1e7c3bc85a70b4a 0x210c2db819b08aa 0x212c05288450516 0x2c6a0eec19713d6) (w 0x3294221883d0966 0xde441d81dd0e62 0x169c1a58003107e 0x1e7c4b287790b0e)) (q (w 0x210c2db84550f42 0x212c05288450516 0x6540cc819713d6 0xa7441940038336) (w 0x29642580031062 0x26820cac5f104dd 0xa6c41941978972 0x47c03b84be8333)))) (q (q (q (w 0x664418419b8246 0x2b82001ccab0006 0xc0524199821a 0x2961a085748007) (w 0xf8a0eec3410e39 0x113c5b4426f8682 0xe0e07988c88517 0x6621f1c4b30fd9)) (q (w 0x16dc5e241998952 0x30e31780c288ab 0x1942245c4b90fed 0x13bc61445758c9a) (w 0x10de25484368b4b 0x1082326c52118dd 0x34403d44218c6e 0x19463198bca80f7))) (q (q (w 0x16d2054c5210151 0x2fba2d8c5b10c36 0x13bc5d245b588a6 0x1c761f48aa28e37) (w 0x1cde1e280311821 0x1fae26b84e3079d 0xa9c3788afb03b9 0x257433681fb0436)) (q (w 0x1c143e18b930cb6 0x1d1c53889710e62 0x99408180b512c2 0x7760018445017a) (w 0x7ec10d82a70de1 0x2e4c32d895d0cda 0x1d1c53889710f86 0x1a8c1bd81070902)))))) (q (q (q (q (q (w 0xc05e86c50d8e 0x7ec1538be68fdb 0x1f0c5c9865b12ba 0xc3a38a7112e2) (w 0x196c0fd86f08fef 0x1e5c3df87af1772 0xa4c153830d0e62 0x54c39446f18006)) (q (w 0x2e4c13983cf01ae 0x1efc3e189710e62 0xde413786f10ce2 0x1abc3fb847d06ea) (w 0x2f408386a90d5a 0x17620a9c0030fda 0xa9c18686a70f06 0x2e4c32d895d03f6))) (q (q (w 0x1d1c53889710f86 0x11140ee815312c2 0xc1a6835306a2 0x1abc137879682a7) (w 0xdec1bc81030526 0x260423e847f12ba 0x77600180bd12da 0x1ce432f815308c5)) (q (w 0xd441a981dd0f5e 0x1bd45f14153888a 0xde4153830d03f6 0x2ee432d865f06ea) (w 0x1edc23e895d0cda 0x1ce4505896d1302 0xc222815308c2 0xd4452f846082a7)))) (q (q (q (w 0xc1ad41dd888a 0x9ce2bc862a84df 0x185c32f8a871461 0x1841a3435b8c26) (w 0x18ae31480270f66 0x15cc2d1c3790b45 0x1ca630a8a128de3 0x1ece089810d0ed5)) (q (w 0x1dac0f68061184d 0x9ac4a881a50342 0x1840ed47ed84d2 0x3bc417c76b0fef) (w 0x1fb613587ed0512 0x20c6006800701f9 0x14e637687590a71 0x303a3acc3790901))) (q (q (w 0xedc237483381f6 0x11821dbc83308e6 0x25c44d984ef151e 0x197c00f86fe906b) (w 0x25c44d9846308c2 0x1b1406b46ff8006 0x319a351c0030d46 0x434646483781de)) (q (w 0x20f625781289077 0x23fc40d84ed17f5 0x313a41fc8fd0ff2 0x2106276842d031e) (w 0xa240d2833503b5 0x210e079806b034a 0xd0c422c51308e5 0x74a423c3d307be))))) (q (q (q (q (w 0x211c025884984ae 0xb94142862904d6 0xdb4239484b85c6 0x19541ea84cb109b) (w 0x132e16a82e50d12 0x195629485231241 0x195440f85211059 0x232612b87a4909f)) (q (w 0x70c498495f8096 0x25e62de85bb139e 0x20fe3448189107d 0x236c0ec89790ff2) (w 0xb8c16a82e5057e 0x1fe441f881a92f3 0x20fe17182e5057e 0x200a32ac6890ca9))) (q (q (w 0x1ff455287ab11ca 0x195443382e3100a 0x1a24513882c8cab 0xafc32a87e909da) (w 0x18e4139465585c6 0x9ce566868911ca 0x18e641f89790ca9 0x6242768bfb12a9)) (q (w 0x18e441488070d12 0x42c12b84cb04e6 0xafc24f895f108e 0x9f407f82e305ca) (w 0x12cc25a811b1096 0xd1a139c0f31086 0x210c139845312be 0x12c19a81d284e7)))) (q (q (q (w 0x69c1428629108e 0x3cc08d82730ea2 0x9ce17182e51086 0x9f64238061023d) (w 0x1d440d382850c52 0xb8c172884301e6 0x9ac13e44cb84e6 0x210c07982850c52)) (q (w 0x47a13ec2e305ca 0x144c23984530c56 0x3cc1eb83e106da 0x18e617182e50966) (w 0x14232ac42d14d9 0x1334426483f8732 0x114c5a2814907aa 0x21361398bb69097))) (q (q (w 0x18ae079862b108d 0x203a422c36d1089 0x203e344860d0aaa 0x219e1e8840107ee) (w 0x11cc1fe83f5101d 0xc4c42283d110ce 0x114c5a2884b0286 0x236442680610c56)) (q (w 0x132c13e8639154a 0xb9416a82e304e6 0x12cc42180f305c2 0x2f4419b4273893e) (w 0x25344a886430a42 0x1e7c4c086950d12 0x252448d85bd0c7a 0x2b54259893511f2))))))) (q (q (q (q (q (q (w 0x127c25a80f304e6 0x1c40ec427d84ae 0x254c32a895487eb 0x20a44c888a50fc6) (w 0x236c37d860c8997 0x30f231ccb1711be 0x20ac5b287e50316 0x135426587ed0c72)) (q (w 0x11741b685e508e6 0xa0c3148ad50966 0x12d407982890342 0x127c344884f0d2a) (w 0x132e12b833705f2 0xfd426587a507a5 0x9ac19b8a35045e 0x210c12b80f30506))) (q (q (w 0x2c24141826903da 0xa240d0825704fa 0x2872117c27301e6 0x9ce0828535061e) (w 0x9cc13ec689125d 0x18f43cf896d1302 0x24ac49188f10b7a 0x68446c8b091042)) (q (w 0xa0c14482691136 0x12cc49480f315aa 0x12d4117849f1226 0x14d41878b1687eb) (w 0x18e60e081d28997 0x1843cc87511095 0x195625980f30236 0x16ec1bc87a71245)))) (q (q (q (w 0x70c3cc89250ea2 0x19540ec81b70382 0x244c25988f11086 0x236455282e3093e) (w 0x24ac1fa892905aa 0x47a32ac4b5045e 0x42c42b86fb839a 0x3cc0e0879904d6)) (q (w 0x10942e8880e8f4f 0xde42b983b30b0a 0x17d42d847ed9226 0x259439387ed124a) (w 0xf443d087a90736 0x6742de88450c7a 0x2d1442b89230286 0x1e6413584530ea2))) (q (q (w 0x3cc029811b00c2 0xb8c24f84b311e2 0xc4c25a892b05ca 0x1e9c16a88d905c2) (w 0x24a41fa8aa50caa 0x1e621fac843045e 0x1fb608787a78216 0x8bc32a83f5023e)) (q (w 0x18aa117c84301e6 0xb9442181d90f4a 0x4a21fac1a705c6 0x1dc2da462b83a2) (w 0x18ac0d381d907ea 0x7b21fac0f3045e 0xf8403088d90c72 0x18a413582b9108e))))) (q (q (q (q (w 0xb8417282d505c6 0x210c0798289050a 0x7340944639845e 0x195631c822f01e6) (w 0x9ac23888c90685 0x210c07982830c52 0x19541fa8655045e 0x63c3f4422f8c72)) (q (w 0x62c3e343f58f92 0x25821fac3f50312 0x18e6272855f1346 0x195608181070d45) (w 0x26a407c2c90cbd 0x82460e409b863a 0x5f40b28167045a 0x21dc2da484382fe))) (q (q (w 0x114248484581ce 0xe3454c40418082 0x14ac33648478c6e 0x14c44f7484b8c92) (w 0x11ca426c0030a56 0xfa42b148578c4a 0xc56448678ace 0x25e60018a3892bf)) (q (w 0x124d0c00315f5 0xc52540058006 0x1abe00186ae9347 0x1ab2354c0030d51) (w 0xc37946ad8006 0x1bd600186f48de7 0x77a353c0030d4d 0xc46341df8006)))) (q (q (q (w 0x27ae00189ee918f 0x155a001c00313b9 0x1a3445244c98992 0x2776346891c8aaf) (w 0x27be25a849f1239 0x24024ffc68d114d 0x1a344874a138956 0xa6c4ae89fe943b)) (q (w 0x27fa51cc3070a52 0x3a44714a418536 0x28e44524a4b81ba 0x227a51cc2a10536) (w 0x229252fc89d0b6e 0x1ab43794a638536 0x2cc05a8170951f 0x2e8411c89ea816b))) (q (q (w 0x284a54cc56710ce 0x76a509c63b13de 0x3b43f84aa380ee 0x27fc30e8c6508de) (w 0x27fa564c4b515be 0x14a4564889709ca 0x2704294856309aa 0xc1c51c829b0f86)) (q (w 0x10b43f24a39831a 0x28e45314ac991fa 0x135c60d4a398542 0x14843394ae18a32) (w 0x2c66030812695f7 0x2512179c57305e5 0xf3a593c62d0c5e 0xf42038b318d5e)))))) (q (q (q (q (w 0x157c00f83570166 0x118c230847d12c2 0x1f0c4d98a451382 0x148422287bf0f82) (w 0x109c1ba83ac880f 0x2e3e0c88c0696d3 0x27aa5d2c1891879 0x9c0ea4bb78ba6)) (q (w 0x2a5c2d84bcb83b2 0x14c41ba847c97a3 0x1b2e00286ca97cf 0x18dc0e283970b65) (w 0x2fd605986a297df 0x313c23184271345 0x1cb2603c34d06a6 0x17b2607c51f0a32))) (q (q (w 0xd345984217842e 0x30a627280c6983b 0xd9407884b308e9 0x313614e88a29897) (w 0xe6a633c25710d1 0x18a458d4c6f808a 0x3cc64782830e12 0x16bc02785ac98ef)) (q (w 0xe1263cc5cd0b96 0x21a21c2c72d0e32 0x21a238cc289034a 0x7ac0f485b7139e) (w 0x190c2908152990f 0x313662688869913 0x2ee09380bb0251 0x1c32646c29d1291)))) (q (q (q (w 0x324e05d81270226 0x20f264bc0e10e19 0xa744434c9d81e2 0x11343984ca5845e) (w 0x32be074811e9957 0x32c606f80ef0e19 0xafc56686431659 0x1a5c28786689967)) (q (w 0xf841eb85cf129a 0xd4449a450f8b92 0x2c060258b00996b 0x32de08680e10249) (w 0x252265cc29b110d 0x172c0618cbb853e 0x228c63388bd0b9a 0xa7c4514cbd9252))) (w 0x22f2660c949197f 0x164265fcc67197e 0x7ac0f48935139e 0x661c5cd0b92)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2576128490155799620174094440783916),(2,1769950938648330244),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(16,124521868339641412000743429),(17,792726454290980997),(31,168),(32,999917878961578119),(47,7674750854955969683591),(60,14020097521897586565149),(61,2048751176628746425861783922286597),(66,923334691171475592),(71,556749474090244277097970156648469169831942),(77,9408839390520346402970),(82,222108194734179),(84,314466089639706037113791438870),(90,86441664369572614550757395),(92,10404368998033204142103),(93,14496718984),(94,67),(97,1121527164602957921),(98,972894631594926228),(99,12986944728738600329247),(113,968373436358566035),(122,846776247090651269),(138,7932901679850289528979),(152,1139540462862303411),(154,1270082716897075218),(159,9224371956933029240979),(163,120960709206197),(169,2576175541549289389421073097367607),(180,8117414171977157157004),(202,140204444541154),(203,123708548391060),(204,127008023060627),(205,74961665921338910543364244),(207,1315079681447600132),(213,12618036868861838041110),(214,38387896215219308503482400),(222,886453928013460644046087569414),(223,1324114368627269638),(228,16712122593),(231,7121298999746523095177),(238,257522056942897136030431387656),(239,1769972931565568044),(241,114360551874702),(249,14020088501504192159789),(257,76169411045732989051043988),(264,13208337187768912715823),(265,86441664311034065799340054),(266,107598235323386772811522116),(267,1648378493358686257),(276,37480722203628425615786021),(279,1008923427472842921),(290,12986944724889504325663),(292,869294245496037512),(295,255046176938135870873455444041),(302,206716307021897),(307,14905230450026009223186),(311,247610980104290664207699984388),(313,14094852773211485429791),(314,126035018141776923609833493),(318,123158255353952),(325,1121518367436087446),(338,27649843304),(341,240188780772708476631948460052),(342,126035017979635242799349786),(345,314474552673922235021151223861),(347,12986944728738600427593),(348,623989487689483388551901184148),(349,8154005873315648618528),(350,77078245219249011094184093),(361,1139537714687156393),(363,1053948428361777309),(364,54708505568571483967103049),(367,1139539361270186141),(372,272378244514564324466885181462),(373,136905708200137),(374,1053946228801650845),(377,257522661737839327822798422036),(389,14093884496543291498527),(393,1053948428495978655),(394,29319845718422572299976735),(395,13208364209916567396422),(396,1720444882952806462),(400,76774980764684476273049742),(402,31133566480230643780583444),(403,38388006895679902000398401),(409,12544240884268099248148),(412,228706539577417),(417,108311694327940),(418,109411205955716),(419,116008275722372),(420,124804368744580),(423,107599010100150317097787465),(429,37782326446705681365180436),(430,11953940565911115702276),(437,954875284611965060),(438,1026932878649892996),(439,1026937276696404133),(440,564565947730744439868826386564),(449,99515802632276),(450,2150187984958800258232302042628102),(458,999917878962151559),(460,1035945575865450695),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(475,66498779337646440900370566),(485,86321730297989),(487,15053020595190753755202),(489,112709740839044),(492,113809252466820),(495,120406322233476),(497,125908377215123),(504,1071983720075550921),(506,711654512695975969),(509,118758598410373),(515,63639366426696328461942222926344003650),(523,129757876101316),(527,1031430430090764457),(528,571993285661066193087746924678),(539,8634107674520226177159),(554,13208413748962577801223),(557,38388006841633956551991325),(563,309517654471344368206515503124),(579,125909249466541),(580,29319919527921814218211350),(581,125909182521477),(582,1144051203005931573),(584,999917878962077846),(587,1013428127551529110),(590,37783396443450692686463044),(595,74356907868128918665224327),(610,12986944727637813362705),(611,126941712488478997090025498),(612,8265145769249180598430),(613,38388007003775639040221215),(615,4612122917624860639254),(616,22079807592),(617,9408830389920510238877),(647,8670924583879981629564),(648,9076798003793396162710),(650,118761685508244),(659,12986944721041146249247),(668,2555846082366163931527589801771038),(669,2555846082063747991168796903096350),(670,8302021240249378193558),(672,1108012515215138985),(673,29319919527919614859411478),(683,16979525686),(690,9076870067985174880457),(698,9408969986663605567636),(700,15436906723),(709,7261949420530040974526888299511846),(719,6973441285742484324444),(721,108202919607636519910301769),(722,1878069770868924493),(724,37782916774054983438467132),(725,309517654545131344502293340220),(728,130857387475110),(730,8412688192242479177875),(748,1639370194458083372),(749,118758598484101),(754,1135037413527748780),(758,1648378493358686254),(759,1648386740299874350),(763,140203773083820),(765,1148544913740783817),(766,2040023),(780,118209647952019),(784,9408947493957323702462),(789,972874837633835156),(796,37782510954693660796125206),(806,38388006895679902000275509),(808,1148555359436914878),(809,9076816018191502762162),(810,215421516141055859897210675204),(816,2535603290470878943056945564057636),(828,9076798002144061571207),(834,1040424433662099591),(839,136897519943744),(840,972894631594459269),(849,19949194611137382822494212),(850,12544222866021097381908),(851,1751958533056086060),(852,1787965337157812228),(853,1896066026362781716),(854,1823994134176776196),(855,1842008532686258180),(856,7748447747163028619411),(857,14352044320389790793794),(858,15385147558010427047996),(859,38386973855493776128655380),(860,11400650838089163833364),(861,3547445),(862,1711437685778645084),(864,12987449133546267705376),(865,3547409),(867,3252501),(868,3350805),(869,19949268407121976427069444),(870,3252503),(872,3350807),(873,10441334576763365851202),(874,3350811),(875,139103590695076),(876,3547421),(877,3547423),(879,3219749),(880,3252517),(882,3350821),(885,3350823),(886,14499618272979467206722),(887,14794766178158820032578),(888,108202919607636520111628361),(889,1819512527466643500),(890,1842030525603495980),(892,14942340130748496445506),(893,761200157320724628),(894,8412616116498780954676),(895,38091780385586974664184160368549709326000882597894),(896,139654687866933),(898,126035018123768025208995866),(899,117268165960611931365933084),(900,887312492832915590),(902,129202415255684),(904,240188780329896536974230421536),(905,3547457),(906,3252549),(907,66498779337639292866560134),(908,1058449278672994437),(909,15385147564608570695757),(910,114861087508177387602452557),(911,12654934849062871531528),(913,3449161),(914,3481929),(915,3514697),(916,4464580494630958309396),(917,3285359),(918,14610298737421724516418),(919,1013430876733325493),(920,1878068121400131634),(921,3318097),(922,12433582936723997425730),(923,68916741666347340694462600),(925,972895731307806868),(926,31133566489239492302766102),(928,9932300297),(930,4686035992510107934751),(932,9408947493956987871391),(934,113260906021007),(936,125906229469331),(937,1026900988382969956),(938,900800198816596040),(940,12618036865013211799574),(941,954843394345042004),(945,14093884496542821785631),(946,864771401797632064),(948,1134987379439861884),(949,1143994578694602878),(950,963850593599782998),(952,126034501659974905484714052),(953,3449189),(954,3481957),(956,3383655),(958,3449191),(959,3481959),(963,8449626707038980866180),(966,80273342496822),(967,1035908187637710950),(969,115457101809195093984813111),(970,14496743557),(971,1860053722890649650),(972,1008886589873487968),(973,810728206269186100),(974,657604719426961424),(977,4612231011163079073852),(978,96768366002311),(979,8264857500384752599136),(981,4464575988282216226838),(982,940903649198873063455611125820),(984,4612235505416387600413),(985,1144032512986611838),(989,3137889),(990,113260906135695),(997,106390158035979087915786269),(1001,1013428676904648840),(1002,1117012568181407864),(1013,123314344747336099095494722),(1014,1008893737839919200),(1018,118760745910407),(1019,96768365985927),(1030,117111478722729),(1031,14020088513049064382509),(1035,972891882211803305),(1036,711649014467035166),(1047,76773283560641405134078078),(1048,954862087519248519),(1049,959376134184804486),(1050,15385147574503101579341),(1051,118759403692165),(1052,5111734264969606860231311350857884),(1053,118761685688467),(1054,123709353525384),(1055,4665484109443757495728421985124487),(1056,37783396443450691880722449),(1057,579423041885830131666939723924),(1058,7969952816526467080339),(1059,8523409192380991725769),(1060,869287647956467848),(1061,1720444884026613847),(1062,2576128491667288936085707345477676),(1063,1144031963700273247),(1067,1022438075987951764),(1068,76170776109298042581254292),(1069,139102651064477),(1070,8449581680390569533588),(1073,8117540287063193264261),(1074,118760477474949),(1075,1585320401457225760),(1083,1031423831812767891),(1096,118760746066070),(1097,12080586817),(1109,123708548391062),(1110,8486403092793753395252),(1122,68916741616796748334940308),(1123,983027757818548728225922727940),(1124,106114214838407),(1125,9371972920119111884869),(1126,8523395679932774531204),(1127,139642339319839),(1129,959366238378991749),(1130,1031427681311695017),(1131,9371972920119112179817),(1132,1053948428160475305),(1133,8412616104406569263134),(1135,1026930674324283446),(1137,1116972980930379896),(1138,127005338443912),(1139,8412670170691841892436),(1140,1148548762367180998),(1141,810733703222796349),(1196,68916741666351189388239046),(1197,12618036868861838114889),(1198,1720444885033271358),(1199,7748194942241065255946334895611948),(1200,1540282755446382614),(1201,114860497212369227316109380),(1202,3416421),(1203,108313439240333),(1204,106115020243101),(1205,9408812373322977894601),(1206,3383639),(1207,14093884498192760234015),(1208,3416445),(1209,37782916796576829731733536),(1210,37783433354953239219109968),(1211,38388006945224996063715360),(1212,2150128559605231334346751075393563),(1213,1540282755446104086),(1214,12544348973408069525524),(1215,12544348967910376710164),(1216,3383679),(1217,3137917),(1218,1715941285204574270),(1219,38388006873161902319960095),(1220,83021986971678),(1221,37178048044889095121666070),(1222,7969952822025367224453),(1223,968391031363379333),(1224,119305065365576),(1225,119305065463880),(1226,977380080823631924),(1227,25703686248),(1228,990910679573217461),(1229,2810197),(1230,1535794549719973938),(1231,3121473),(1232,314470321470415540720478142508),(1233,262468981064678267941168398340),(1234,38387453493361538668937248),(1235,1544781406935744532),(1236,28412966877263664068984852),(1237,1720444885033402462),(1238,119303454769224),(1239,2941271),(1240,13134550210373355077668),(1241,3416405),(1242,2892117),(1243,977386677893398592),(1244,12654903335411828523040),(1245,29319845709414273399390228),(1246,29319919527919614859722784),(1247,9076838540038265970854),(1248,3514721),(1249,3449173),(1250,115465033918161135642271766),(1251,959382732328190084),(1252,8302007727800893153481),(1253,977386678698704960),(1254,1720444885033402430),(1255,6863004042621361627236),(1256,140203236311206),(1257,119302649348150),(1258,14093884496543291547703),(1259,14093884498192558989367),(1260,81919253839900),(1261,135802303979668),(1262,139102583193686),(1263,977380083239551028),(1264,977366887489404956),(1265,29319845718422569682706454),(1266,900801844728102964),(1267,81919253856308),(1268,1116974629257904180),(1269,262470492037476332793191841836),(1270,1143996227424780340),(1271,119311306784854),(1272,12617949331),(1273,117110606307475),(1274,968384434159108228),(1275,846776247359185044),(1276,7822230220958086635652),(1277,9334917296341484306460),(1278,896309245586243719),(1279,16711122998),(1280,972890232944377992),(1281,119310501478486),(1282,119305065381960),(1283,29319845718422571293335581),(1284,7969952819276588228755),(1285,3514709),(1286,106114214822024),(1287,1031430429688012936),(1288,3449209),(1289,136903760986196),(1290,2941285),(1291,1720444883154198590),(1292,1040428282288341127),(1293,22885113960),(1294,136903425753172),(1295,96218610172040),(1296,118207634505758),(1297,703187724824897537175839735820),(1298,106114214838408),(1299,4686036011203080978492),(1300,14020097521897922011165),(1301,9076816019291618558130),(1302,16711999704),(1303,7674638264415529607304),(1304,12544348966810663755796),(1305,136903425425472),(1306,106115489980583),(1307,118757793005701),(1308,572010483352510495),(1309,16711999701),(1310,136905708183753),(1311,136904701550793),(1312,136897519689781),(1313,274854729019115366590001463342),(1314,3449175),(1315,38388006850641155605127190),(1316,257520848017045989605989679112),(1317,1116979029250982008),(1318,1711498158918287452),(1319,136902687924372),(1320,1139539361270243502),(1321,1711498158918287420),(1322,1878069772278267964),(1323,1589839396126556220),(1324,37783433305410893599178784),(1325,2150183033198643116711202311913476),(1326,12618144956902162448454),(1327,1035953266741813302),(1328,792726454156796037),(1329,136347495440437),(1330,1031448571629871240),(1331,240188176051521727690019340305),(1332,1932097572764876880),(1333,1724931989905834064),(1334,38388006895682650443800607),(1335,3121495),(1336,3514711),(1337,103366241001619),(1338,16711999713),(1339,12544222866021097578525),(1340,1711437685778513980),(1341,8412616123095850721344),(1342,1540282755446382662),(1343,37783433305411993916112928),(1344,38386973855493775927328800),(1345,140204578291884),(1346,12544240884268099321929),(1347,3121493),(1348,567044848352607465658708041748),(1349,114860497212360430753120276),(1350,1026930671908069430),(1351,262463237744553761983627837444),(1352,1531305793096949828),(1353,3547447),(1354,103366241058973),(1355,8634116660276118233255),(1356,32154218092820564943392169036001517737131282645024),(1357,1031432078955413652),(1358,881516070503235676836121051156),(1359,37783433282889047305846804),(1360,37783433354950489835978772),(1361,110512731136164),(1362,1053948428361834670),(1363,7084401004151520624668),(1364,1711436584052219964),(1365,136901278285876),(1366,138555176222784),(1367,29319587432472643843104788),(1368,13171443683126738976776),(1369,99517749108884),(1370,9076770979996205965462),(1371,1139536614974136484),(1372,1720444882952634419),(1373,841875394796636959252603879444),(1374,114856254767486396508373052),(1375,12986944728738130296861),(1376,9408947493956786569375),(1377,3468402264857574031380),(1378,12618144956902162473030),(1379,702614874425565238),(1380,9298059812248247607377),(1381,1031448573777313925),(1382,869298644079460476),(1383,8117414156583860076691),(1384,29319919505397767626555414),(1385,29319661219450038192955414),(1386,1031427680908943508),(1387,63475173286816934754680979),(1388,1540314091527749702),(1389,116553870221365),(1390,136901278269492),(1391,16712122581),(1392,29319808824936074953621524),(1393,16711999703),(1394,841868142865338988141386137620),(1395,139646432976949),(1396,8117553784115361456276),(1397,16712122569),(1398,138555176222773),(1399,139654687866944),(1400,38388006954232195318456352),(1401,37783433305411991298629661),(1402,37783433251362199170162708),(1403,38388006841633956014825492),(1404,257522661627167870579594543126),(1405,14093884489946423287870),(1406,631420755293017883389604470943),(1407,29319845718422571293343775),(1408,14496882823),(1409,309514329740872988338164072470),(1410,14093884498192089145375),(1411,118760745967749),(1412,8633945524590058242207),(1413,886468435123296013548869959702),(1414,4464580491881843671062),(1415,136904298381460),(1416,38388007003775638906044445),(1417,4464580491881843695638),(1418,841874186793267153695102640210),(1419,4686036011203080994878),(1420,118758598426759),(1421,972894631594852533),(1422,124807187701924),(1423,1062975418758766756),(1424,124806717800596),(1425,118211795779765),(1426,38388006873161902185701407),(1427,136905774579814),(1428,7674638255618496987271),(1429,38388006873161902521286687),(1430,14020088513048594579485),(1431,14020088505352013185053),(1432,262470492037476332790507159556),(1433,8523368657784919343254),(1434,37783396443444095414935572),(1435,37783396443445195127889940),(1436,15385147560759206117436),(1437,117658348609669),(1438,38388006850642804872568861),(1439,8486367012868504215616),(1440,314474552120375782775898505247),(1441,8117414159882394960005),(1442,959366236768223379),(1443,13208332683068834390054),(1444,972888031773245588),(1445,1013428676904665224),(1446,792725353370058887),(1447,1108016365720871110),(1448,7969952822021810364549),(1449,14093884498192089227295),(1450,1134992872366907446),(1451,9298059818841827450941),(1452,1134993975838171159),(1453,9298185943824139460677),(1454,7896021713497137275014),(1455,68916889132202542184505492),(1456,1040442026653720711),(1457,8412616116501197168692),(1458,9298185943824139755625),(1459,13134824931601100324932),(1460,99135754568063921825587268),(1461,1032498818955718821412696924228),(1462,1053948428160475281),(1463,106115489988671),(1464,12986944727639021322271),(1465,38388006895683750760792096),(1466,4685909893919564873760),(1467,1531277205727518788),(1468,12987079838376621506589),(1469,12987079838376621940768),(1470,12986944727088862855199),(1471,124826092371712337643085874),(1472,887303695062114436),(1473,14093884489946423025695),(1474,8117540287063797440669),(1475,9150589481488032718968),(1476,981897982156210240),(1477,7674638254518985359493),(1478,92918800089233),(1479,12987070831177568362525),(1480,115758115495227372037423126),(1481,208915598762076),(1482,7969961827575153287318),(1483,1711436584052031547),(1484,1711436584052023325),(1485,9408965508355497582782),(1486,1720444884831576111),(1487,186923151433795),(1488,262470492148165809933201719312),(1489,1040453574143418569),(1490,36573843403010711197311005),(1491,1711436584052072507),(1492,13208337187768711176199),(1493,108202698242201286787850313),(1494,869298644079050780),(1495,13134568226422474448964),(1496,16979066934),(1497,8322023478),(1498,549711270947250233615007760526),(1499,20771398479259925572409333558976823340),(1500,210015244607582),(1501,1720444882952659003),(1502,69277554925632),(1503,16979574848),(1504,8456732736),(1505,1148544913740849353),(1506,13208337187768912502791),(1507,99135754568059523376398344),(1508,108312969494662),(1509,96768366002309),(1510,38388007003775639711367199),(1511,8117535783463230546077),(1512,71939720383737310022566057),(1513,1783486482179801134),(1514,1144020420103487504),(1515,1603340298196131908),(1516,1720444884026376251),(1517,117111478624404),(1518,70730204196258027646017668),(1519,1585381974309847132),(1520,269902968788186869195566759980),(1521,1837529677708247086),(1522,1819515279198765102),(1523,12618144951404268740681),(1524,8523368657784785150088),(1525,1117012568382709880),(1526,68916741670855888258367620),(1527,1040455773166313607),(1528,127008962543780),(1529,9372080983420290474079),(1530,19949194611138482535448580),(1531,12101951378659562012680),(1532,38388006895683750760775712),(1533,38388006895682649101434911),(1534,4746648413806832134428326526255252),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1537,1121517267924459677),(1538,12987070831177568526368),(1539,31058259132663203620573016234802835760169735061510),(1540,1071983719337238694),(1541,1134960438653132854),(1542,1032496701269499159556171407428),(1543,119687567288493311217205314),(1544,68916741666347340694356100),(1545,1589821251701473300),(1546,972891882211819653),(1547,9076798003793396162695),(1548,1589821251701587988),(1549,29319919527918515347783700),(1550,17614096571487847391846150224063021060),(1551,1148538315999994054),(1552,8634035592734449189021),(1553,14020088513049064284205),(1554,7221260807318735326679160785829892),(1555,792729753027149959),(1556,106390084249006641368277023),(1557,13208337187768711651407),(1558,4219216619733235869011128433573952),(1559,1765480330611507246),(1560,936845489248256133),(1561,117111478452360),(1562,12986944728737324982289),(1563,1315111018065862660),(1564,28253823080),(1565,23690420328),(1566,4464580493531580956704),(1567,1697910392141611040),(1568,74961665921338909268279441),(1569,62871669684270893469147278),(1570,12027736547755672788998),(1571,67102983763327300746215558),(1572,4464580490782332067860),(1573,120960574890117),(1574,15772057721),(1575,4464580493531446640672),(1576,118760746164357),(1577,206716307038281),(1578,31133566520765789206003734),(1579,37783433305411992103944221),(1580,4686035998005518393373),(1581,37782510954696409440813088),(1582,1540340480276619286),(1583,12987079838376688615455),(1584,1724948484660625468),(1585,4686035996358868451388),(1586,38388006895683748747452445),(1587,15772164273),(1588,108202698242201286250930214),(1589,1860038328989687830),(1590,124826276897696021939372087),(1591,963883583378350217),(1592,950370032092782724),(1593,1121513419298078901),(1594,118760477458565),(1595,118761551528117),(1596,135255702691975),(1597,118757927223431),(1598,118757927297159),(1599,16711876823),(1600,107598235323386772274618404),(1601,36573843403010710727557149),(1602,12618009843415648559126),(1603,8670784956893873643623),(1604,314474552489432276285918879799),(1605,1035937876733272169),(1606,136355212877877),(1607,14496727175),(1608,3006791),(1609,1058464674117386372),(1610,116010624778388),(1611,1058463020420743300),(1612,1062975418758766761),(1613,99135939067026007887781958),(1614,123709353427077),(1615,106692389603476584318779447),(1616,103366241058949),(1617,1067469673342738564),(1618,71032657003077320737497143),(1619,136903493329060),(1620,14093884498193632993367),(1621,15385134050510213890067),(1622,8449626715836416032900),(1623,86321730224261),(1624,129204764188806),(1625,940892767501369921841813692445),(1626,1058471262462484549),(1627,972895731307405448),(1628,129204696391735),(1629,136355212959799),(1630,129208120246449),(1631,15772033145),(1632,16644923457),(1633,129204764352612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3316633829f1179 0x190425184b70735 0x25243178c790b5a 0x17341ee85cb198a) (w 0x325a251c8a3197a 0x1341cf44b781e2 0x325e00e819e98f3 0x7de0fb81fb0b09)) (q (w 0x228a65ec111023d 0x2522662c8870536 0x2532663ccbf0d02 0x23e41bc83270d1a) (w 0x12ac25e890b1236 0x22f4251893f15be 0x254465f894918ce 0x32fc4a4863f198e))) (q (q (w 0x332425d89289993 0x256a664ccbf1292 0x332e4b689810632 0x32e465380f30c55) (w 0x18ae63388bd1146 0x319c451829b1179 0x1ac0d281d69973 0xa1407582f4999b)) (q (w 0x333e0f581e50502 0x28c4279835b1339 0x32c07588050596 0x190c66781d10252) (w 0x111463388bd129a 0x221c66185730d1a 0x187c318891b1972 0x3324315890b0c82)))) (q (q (q (w 0x32fc4a484a3127e 0x162a1adccc712a2 0x41c58544a386f2 0xd6c434458b8702) (w 0x18ae66088bc86b7 0xe7a318c61f0501 0x13c253499d809e 0x25b43bc84a2894f)) (q (w 0x2c2e66188688947 0x29a2633c6430cb9 0x275c23787c309aa 0x2b7c07988a30c3a) (w 0x10944a688bd096a 0xd6c34d868d0c1a 0x246c29085c90b96 0x29a634089510bfa))) (q (q (w 0x1d744c089d71145 0x29a448584e50abe 0x1834212894d117a 0x172c1ad869b0d1a) (w 0x17f448d85210b92 0x22f4662868112a2 0x1a644944a698d36 0x13644d04a6994d2)) (q (w 0x1c3402d8c929973 0x2012649c83b106e 0x18542d14cbf85c6 0x1f04522877d12b6) (w 0x157a660c5211952 0x3b42894cc58a42 0x2a12663c46d08e2 0x332632d8a87950e))))) (q (q (q (q (w 0x1192024c0490739 0x139416c4ccf86a2 0x161c61b858299a3 0x14942f4866c986f) (w 0x112c295847c99a7 0x1a9c3c14cd586f2 0x10c639a84308f07 0x165239ac44d0d51)) (q (w 0x15a22cac935139e 0xd2c2ca4cd789c6 0xc1417e86f28b2b 0x336e222883499b3) (w 0x32c2634c1b718d1 0x3376091812700c2 0x1a7c315ca690c55 0x29a464649299252))) (q (q (w 0x2c2a66fc8a3191b 0x2c2e53489490b7a 0x66a670ccdf110d 0x1a544a64ce381d6) (w 0x2c4c117890a99cb 0xa7c1478869117a 0x29a44a485591146 0x339e49489510a42)) (q (w 0x2c4c07580ff0335 0x2b34485850f19d3 0xa7c43488bd045e 0x221c6738b171146) (w 0x11dc2ac81e919be 0x25442908a691292 0x1ac657450f9252 0x337e03980ac995f)))) (q (q (q (w 0x143e28786890c55 0x4922c5c1bb0b15 0x29a465d4ce781e2 0x32fc19b4cbb9146) (w 0x32fe494835b031e 0x51c48584e519c9 0x24a465f856309aa 0x33442ca8b38997f)) (q (w 0xcdc2548acd11f2 0x270465f87e11926 0x242c31e87a10f52 0x12a45a44595845e) (w 0x7a42ca8868959b 0xd6c2e685c903d6 0x24a42ac8a691292 0x1656315850f1236))) (q (q (w 0x2afa65fc4a90245 0x242c4028ce5831e 0x1f8465f80f301d6 0x324e49484a91926) (w 0x74c2738333139d 0x32c075811d100a 0x24a41ad81eb03d2 0x1d4465a83b4939f)) (q (w 0x1843f0870d085a 0x24a4029806b00e2 0x2d340c787e0996b 0x273c402808d157e) (w 0x47c07780eb1962 0x324c47c8cdd196a 0x246c1ad83d703ca 0x1564117890b0a1e)))))) (q (q (q (q (q (w 0xcc414447e19252 0x434658870d034a 0x1c9c4e087e10226 0x18f43d087a91366) (w 0x29a44a4859510d2 0x3134315850f1236 0x25222caca691292 0x1f82649ca690c7a)) (q (w 0x1ea44d987271382 0x18f4434862b0f42 0x1c32315ca691292 0x44c0868cb10e32) (w 0xafc287891b0c56 0x12a444845958b2a 0x25242ca8c4c8c57 0x2b341ce459594d2))) (q (q (w 0xd444d844b7896e 0x172c2e78b9a8e33 0x165428b850f1236 0x209c2948951063e) (w 0x173e65a811e863f 0x2b343d488f90e4e 0x143c48d8c9301d6 0x7a418f47e190d2)) (q (w 0xc7e2ca892903d6 0x29a44a487e11899 0x2d340be83f48fc3 0x23e44e78c07008e) (w 0x23742df862b19ba 0x145c287891b06b6 0x32c23488690b2a 0x1e844d9880509ce)))) (q (q (q (w 0x24a453489490c7a 0x3bc0468cb1006e 0x37c0a581e507ae 0x2363f083e103d6) (w 0x23465f85cf11f1 0x246c31e87a90e4e 0x21a453489490a1e 0x2346468886811b)) (q (w 0xf7425b408d9146 0x124424986371632 0x234485844f093e 0x145c287891b10d2) (w 0x1a244a8408d8b2a 0x24a42ca88270a52 0x246c0468111063e 0x2b3447c408d8a1e))) (q (q (w 0x52e0468b0b01d6 0x66a0f2c0d50d51 0x16dc49f8b611962 0xd6c5858cc311f2) (w 0x24a42ac8a691292 0x3384434845d011a 0x1dc220860c83d7 0x52c670431f80e2)) (q (w 0x20c40e5414b90d2 0x7640ed893f190e 0x172c03b83f1159a 0x25241ad85cd03d2) (w 0xf86434808d14d2 0xf8447c8b0b1899 0x117404681eb0296 0x25320a5ca691292))))) (q (q (q (q (w 0x109434a85230c72 0x1c34085860d104e 0x24a42e485cb034a 0x76402581db01fe) (w 0xd6c4348cbb117a 0x29a44a48c4d0296 0xf5c2e58869063e 0x15641ad85c907ba)) (q (w 0x16f447c41eb9252 0x72c0d483f1126a 0x1c340358bcb03b6 0x246c089810d10d2) (w 0x7a42e5814b03d6 0x29a44a4835b0b9a 0x329445e408d811a 0x228c49485591976))) (q (q (w 0x2524046890b10d2 0xf45fa408d94d2 0xd5c10a84608297 0x11f420789aa83d3) (w 0x1d5c27b41eb8a62 0x2441cf42158dde 0x2461e180ad083a 0x27ea18fc5d50cb9)) (q (w 0xaa4133435b85ca 0xf76323865c87af 0xf3a1f0c3030cdd 0x14ac298864319b6) (w 0xc7e164831e8883 0x12e4249c43d077d 0x3ac1718b5e896f 0xd4c1ba8b3089ef)))) (q (q (q (w 0x137c2788b308a1f 0xd341e7459581a2 0xc2e325830a8b7f 0x19c42078649079d) (w 0x103c10a45c98ce6 0x172e33886730c92 0x19b41eb840f0df1 0xf5e5dc86131572)) (q (w 0x173632582a70ce1 0xdd41bc86f90149 0x13bc26e872c8b9f 0x18e62ee85968c57) (w 0xd2c43f84b70df9 0x16fe2df8460896f 0x118423e801f0295 0x1e843cf89b312da))) (q (q (w 0x2f4222863d1626 0xd341bd850e8297 0x1a4c34a88b48ddf 0x1d5e34b892e8e1b) (w 0x1f8633f867d1169 0x1d5e3f087571185 0x16523f0c1030901 0x5c1da4595819a)) (q (w 0x209e2f181b0900b 0xc4a0f6c08d03d9 0x23416f4313811a 0xbb604682ec85bf) (w 0xb5a418c08d1549 0x23452842d7811a 0x2e046800a90d3 0x3a443c08d16d9))))))) (q (q (q (q (q (q (w 0x234008400f811a 0x228e0468bfc8023 0x2bf245ec08d1841 0x2345ee48dd811a) (w 0x10de046843691f3 0x210a46cc08d11b1 0x2345844843811a 0x246e0468bd09217)) (q (w 0x2012046c08d152d 0x98c3cb480587d2 0xf3c1f385689253 0x2f435186af0322) (w 0x2e4c4a543e7803e 0x2f405986ca926b 0x25260858768927f 0x1d62494c6471251))) (q (q (w 0x4a408f89cb01fe 0x25462728c48929b 0x1bca4d8c00b0f35 0x13dc3ff49cf85fe) (w 0x2dfa27bc87f116a 0x1a9c38349fb8cb2 0x294606f87648e0f 0x1e32534c59508c9)) (q (w 0x312254bc00b0022 0xa744534aa58196 0x26cc5424afd9116 0x24b40cb88fc9613) (w 0x904176808a9617 0x76c1048439087e 0x69401a83c30512 0x43c240876506e6)))) (q (q (q (w 0x11740cd80ff0216 0x205431d844508ee 0x25b403b80cb0ab2 0x22e42a863d0f3e) (w 0x21cc598c29d111d 0xd2c53d808b169b 0x15ec222849d12a2 0x286c542408b9182)) (q (w 0x22ba5b6c44516bf 0x21540658b6d032e 0x1a240458c49116a 0x69414e888c8117) (w 0x43c3b5825703b6 0x1dc454811f0216 0x12744a888cb0196 0x2546437857b088a))) (q (q (w 0x32c0cb8b5f11fd 0x24bc624886f088a 0x20b4461895116bf 0x752045c08b12ae) (w 0x266c3ac495184ae 0x2db614e87f09337 0x22c291868916bd 0x1f4e03b87d296bf)) (q (w 0x2d2c092837315b1 0x22d256cc4b900ee 0x2d7c4618b7f8d0e 0x2a6a045c08b0a46) (w 0x3c4d84a9b834e 0x17842c849b18022 0xa743c64b5f8346 0x68c2f085969727))))) (q (q (q (q (w 0x2f4614e88a89737 0xd2c54d8bdd911a 0x24ec0658445093a 0x127434f892e893b) (w 0x2c8415f87ac893b 0x255a3d6c1a715aa 0xfc0458689093a 0x1eb45a6449d9892)) (q (w 0x130c5d5853897fb 0x1ac0ed44c38c1e 0xd2c5fe4bab86d6 0x25c422289b308c2) (w 0x22dc065863d0f42 0x22c24e88551182 0x236419b408b9892 0x6943b5449d8626))) (q (q (w 0x66c144826b021e 0xb945528bfd8506 0x21bc31d847708ba 0x68c0ed4aa58ab2) (w 0xc740f64c079216 0x22e5df808a9843 0x43c04c8bb50305 0x9a42fb8676976b)) (q (w 0x174446e45f78c46 0x1154165889f0cc6 0x1204059893f01ae 0x2a3403b83c306e6) (w 0x111440988a7113a 0x2a6c14f801f0696 0x9c41a580cb007e 0x2ea40de44558d8e)))) (q (q (q (w 0x6940408034837b 0x313c21284548d8f 0x1e7c3bc896d12e2 0x18f43d089b308c2) (w 0x1e3222acc49088a 0x42c08780710d8e 0x64c0cd87f10f9e 0x117440984550322)) (q (w 0x32c2ac863b08ee 0x26cc230834b1892 0xa7c222863d0f42 0x2e7c2918517181e) (w 0x22c31e87a11366 0x1eb444e4455807e 0xd5c14f86c7914e 0x25c462480cb08aa))) (q (q (w 0x1e844d984610696 0xfc222808b0c7a 0x22a222ac08b1126 0x22c22a87ad853e) (w 0x15ec56c8a8c88ab 0x32c429889b0d8e 0x1e7c4b689711892 0x1e844d984610696)) (q (w 0xa7c363c4450c7a 0x229a22ac4550116 0x12e45a44ad9853e 0x22c22a8892973f) (w 0x12e403b8b4a88ab 0x22e14f808a9753 0x22c5dfc67b1151 0xdec240408b88aa)))))) (q (q (q (q (q (w 0x1f4e25c87d288ab 0x1152626c5730b0d 0xa7c4604455820e 0x1da407a82e3190f) (w 0x229c0cd810b021e 0x11dc415886d1012 0x117433d80cb0c76 0x139c27285230ab2)) (q (w 0x1d340114c8d8116 0xc7404d81810446 0xd4176815d0102 0x1da403581a501ea) (w 0x3ac0cd810b021e 0x19ec415886d1012 0x117464684650696 0x145c31d844508ee))) (q (q (w 0x139c27285230ab2 0x22c31e87a11366 0xd633d88a68047 0x218204dcb0b10d9) (w 0x9640ec415d8336 0x88e14f88b48303 0x8e011889b0d12 0x29ec585c1a717e1)) (q (w 0x1a1c0114c8d8696 0x324e33d88c08047 0x21ca652c0bf02cd 0x139443f868b053e) (w 0x29a658c0230116 0x5ac0ba82df047e 0x29a0bac08102ca 0x19fc43942df8126)))) (q (q (q (w 0x8c658888b053e 0x226a011c02310e2 0x13940118cb1853a 0x9340f64cb58116) (w 0xa844474cbb8482 0xa7465a88a70cfe 0x1a2c4474cb58046 0x272c44888ae997f)) (q (w 0xa8465f8cb49987 0x19fc4534cb58046 0xa7465a4cdd911e 0x32d645480238046) (w 0x1394497869f1185 0x32d2670c0230116 0x2ff2670cce1053e 0xa7444682f101d6))) (q (q (w 0x156442784e71016 0x22c31d847708ba 0x8c670895710de 0xa7c3ab408b996a) (w 0x32d40118ce112ae 0x35449f40238116 0x158c0c8814a8117 0x66a3abc44508c6)) (q (w 0x11dc22e8c490196 0xfc49fc5590c76 0x33725fecb1301fe 0x24fa5fecbfd09ca) (w 0x222a49fcb1301fe 0x19fc4048ce3053a 0x11dc22e8b1301fe 0x139c27285590c76))))) (q (q (q (q (w 0x8c5fe803f127e 0x32d667187f297fb 0x2e262a585531711 0x337601f8023127d) (w 0x324a670c29d10e5 0x2ff65fe8cdd09ca 0x1e844d982a10ead 0x1d5e31e87a91382)) (q (w 0x1460e0809700a1 0x1d5c272829f0069 0x2c4a01ac02317fa 0x32fc44d47578046) (w 0x324e07f8b1297fb 0x3124065868b0335 0x337631d847708ba 0x11f459fcc8d167d))) (q (q (w 0x1e7c4d9896d08c2 0x33ae1d084450f42 0x3fc66e8cc30c7a 0x33a43ff4cdd9626) (w 0x19fc345892d09e6 0x33a631d847708ba 0x5403081370ec9 0x1fcc32a811f1086)) (q (w 0x230423284f30196 0xde445c867d191a 0x1e7c4d9896d08fa 0x135405e84450f42) (w 0x41440a854501fe 0x4dc42145458742 0x330c2a2863c9087 0x33a445a875701fe)))) (q (q (q (w 0xd45fe803f19ba 0x1a2c43f45458046 0x151601a854510e6 0x1c125fec2110659) (w 0xa7c44d47058c8a 0xa7c32b86c699bb 0x143c137857b096e 0x198c32f83ef0c8a)) (q (w 0x2cc0a580d10596 0x26cc05e846308c2 0xf41b987a112e2 0x18f43cf896d08fa) (w 0x1ffa0a5cb13088a 0x11dc22e886119c6 0x1d443ce426f8c76 0x184038806b0fba))) (q (q (w 0x3fc343826e87df 0x52e0a584f31626 0x52e0a5829f10e1 0x9be1a58a9b1519) (w 0x52c66e867d114d 0xa7c01180350a8a 0x1bbc534414b8a8a 0x12de26f844506ea)) (q (w 0x32fc0a580351961 0x28a01ac14b053a 0x3c54b40a3846e 0x52c15080348a1f) (w 0x52e272893e806b 0x2a9467184e71015 0x255c4548105105a 0x24bc3ab80ff0296)))))))) (q (q (q (q (q (q (q (w 0x8c31d847708ba 0xd444688c310de 0x8e01a88c30d3e 0xa7c011803517a1) (w 0x1612011c0351152 0x4e424e40358ba2 0x294a2a2c167093b 0x22233ec591057e)) (q (w 0x58c19b840304aa 0x22624e83130a8a 0x100e44d8697114d 0x27ec3cb85a10149) (w 0x19b42e683dd0552 0xe12052c6431302 0xaa637787970b42 0xf4188810107ae))) (q (q (w 0xcec37c870b0436 0x11f44c0866d081e 0xaa2188c44512da 0x29418881030526) (w 0xcec01e840f0df2 0x2604232847d0cda 0x13744d9897112da 0x2c4c3d0879f09de)) (q (w 0x190c58b863d1892 0x2082052c023088a 0x69434f815d0fda 0x18ec23b845d0512) (w 0x2c4434f87fe8527 0x14d414982bf05c6 0xa4a154c0230a42 0xa4e01185210a6a)))) (q (q (q (w 0xc462ca86af0b7d 0x1e7c4d9896d08aa 0x344066863d0f42 0xa4c1728bad0136) (w 0x111406582a90806 0x1484298852b017a 0x173c3cb409b8046 0x40c13284810527)) (q (w 0x27841a983510d5e 0x43c23281270fe2 0x11044b6803700c2 0x13bc00987e91366) (w 0x37c07787a10f3e 0xaa431e8c4901d6 0x2f42228643166e 0x8c29585350a42))) (q (q (w 0x1c34496409b8136 0x1a7c04d80230a42 0x2342d7409b807e 0x59c33781390bce) (w 0x15cc3f980031172 0x135427985d50ae2 0x29ec54285890b0e 0x2b540ce81a1116e)) (q (w 0x190c05e828913b6 0x43c08f4139915e 0x42c421426580c2 0x253447288b88553) (w 0x994154876500d6 0x289c3f98aa709aa 0x65c09c82bf1622 0x14c42958517088a))))) (q (q (q (q (w 0x25944d988b5102a 0x25b432187a119b6 0x223c31e879f1302 0x4e601185210a6a) (w 0x32c0758b370fe5 0x9ac3b241398272 0xf5e1448283034a 0xc4606880cd0621)) (q (w 0x22e43b2806b1299 0x11945728c8d0ea2 0x26cc4b684550622 0x2f422287a10f3e) (w 0xf7645a8197115e 0x18f2201c5d10b11 0x223c1eb835b07ba 0x2054298852b04ca))) (q (q (w 0x230401185210a6a 0x40c3ac41398272 0xd4c64686af1172 0x26cc4b683cf08ca) (w 0x31243d0879f09e2 0x14c429584450c7a 0x330c44783a10046 0x1fcc3b28037021e)) (q (w 0x32c07580df01de 0xfc04d88150272 0x8c29a8521017a 0x21fc34f88728137) (w 0x26e04d80230a42 0x338c09cc6951011 0x52c58984e701fe 0x11dc22e8559127e)))) (q (q (q (w 0x74419b414b8c76 0xde452141d18512 0x2c4451389e109ba 0x86c0e882bf05c6) (w 0x48c23e89ab081e 0x336c4b68981023e 0xbe43d0879f01fe 0x190c58b863d1626)) (q (w 0x52c05e8023088a 0x57224ec03f0136 0x18ec23b845d1926 0x47c18981d082bb) (w 0xa240d080ff16b2 0x5760ae86971626 0x574172869f1259 0xfc04d814b093a))) (q (q (w 0x24b40a5870c82bb 0x40c453414b8296 0x49c25c88fd0dde 0x20243b484df00c2) (w 0x119423e80ff017a 0x1e843cf89b312da 0x111431e8b131892 0x74a0a5c14b0d2e)) (q (w 0x52a0e8c1c100c2 0x3ac06f80ef014a 0x26c01f815d0196 0x139c07f8cb48297) (w 0x117445a893f1626 0x223a0aec63b08ee 0x2f9224ecb13020a 0x26ac37c83790436)))))) (q (q (q (q (q (w 0x260426e847d17ce 0x1e7c6758cdb12da 0x190c58b863d0f42 0x65c45780bd088a) (w 0xfc011809b02ba 0x324c08f44f18296 0x223a1ebc3d700c2 0x137c1328be707ba)) (q (w 0x1e7c675881512da 0x8c222863d093a 0x13c446083d706b6 0x5742ac8197115e) (w 0xd6e01f809b0296 0x119423e83a1167d 0x3fc4d9896d1986 0x18f458987a10f3e))) (q (q (w 0x15641ad80cb088a 0x26c01f814b02ba 0x1174649819a8297 0x16c20aec63b08ee) (w 0x26ac17c85e7039e 0x1a5c44541cf962e 0x290a0e7c1cf06b7 0x289c66d821b09ba)) (q (w 0x2f43218b171356 0x8c5f389810f42 0x1e7c4b6847d06f2 0xd6c04d84450c7a) (w 0xdcc45681cf057e 0x25b44c0811f08fa 0x18f4589879f01fe 0x65c43c8873088a)))) (q (q (q (w 0x8c01f809b02ba 0x1a54439415d8296 0x32c05281cf9116 0x26e0a5809b02ba) (w 0x99a052c3531839 0x1af42be8797016e 0x7c22f8a5b174e 0x19f205bc6f90c86)) (q (w 0x17620a5c2891642 0x2dc40786bd06a2 0x1e144b8844508be 0x2de3218cdb0df2) (w 0x57644d81971129 0x1ac07a88e505d9 0x227c13282a90f1a 0x1d6428b88130fe2))) (q (q (w 0x148429a896d02ba 0x42400080d684cf 0x135427982670166 0x1e7c22280b708c2) (w 0x14ac29a803f1366 0x110436886c90a62 0x26c31e87a1017a 0x69c0a540018046)) (q (w 0x1d5205bc3a1151a 0x2dc0ae40d780d6 0x1114321800108ca 0x18f43d089711366) (w 0x601f80230a42 0x4a425f8693114d 0x11741d083b500a6 0x1ea4393863b08ee))))) (q (q (q (q (w 0x8541f4815d0c7a 0xe41d840b7817a 0x1e7c4b6837b0902 0x16540ae87a90e4e) (w 0x18f4222845f016e 0x8c298852b0a42 0x600080bd007e 0xfc01cc3a104dd)) (q (w 0x1e844d9800108c2 0x14840ae84450c7a 0x572000c03f0046 0x111400084650072) (w 0x148431e87a11366 0x1fc2000c03f0046 0x8840e94039966e 0x69c31c414b90d2))) (q (q (w 0xd2c1d08a8d114e 0x26cc22280cb08ca 0x31ea0aec63d0f42 0x22543c680770972) (w 0xe40ae889b1026 0x32c07580df01de 0x8c29a85210002 0x9943aa4001807e)) (q (w 0x26c14f8000842b 0x1b3431586fe8003 0x190c58b8109060a 0x26045dd87a116a6) (w 0x111423e803d067a 0x2c4c31e879f12da 0x86c2f642678046 0x1cac1e6884b0b92)))) (q (q (q (w 0x1b3c3688461016e 0x1b2c084835301a2 0x260401f87a11366 0x11f41bc803d067a) (w 0x2f9c58980b304ce 0x18f43cf896d088a 0x2de04d80010046 0x11845fa88050b95)) (q (w 0xc1c32480a50622 0x1e844d980b70ec6 0xcf43d487271302 0x2cc133847d007a) (w 0x25b42228be71626 0x4011863d0f3e 0x15640cd40b38136 0x11dc22e80b3016f))) (q (q (w 0x458980ff0c76 0x137414940b3807e 0x42619e84450c86 0x47c132806b0f19) (w 0x3fc36580b11026 0x40425b85ca84cf 0xcf41338b53060e 0xfb41a980b7007a)) (q (w 0x11740598c4908ca 0x1e844d9863b08ee 0x25b4222847d1302 0x2c4c07f863d0f3e) (w 0xfc011809b0002 0x3ac01c815c8167 0x1f2c3f840398196 0xfc01c80b28203))))))) (q (q (q (q (q (q (w 0x226c5cf88948073 0x2c4c01c80ff007e 0x11dc22e80b70002 0x458980ff0c76) (w 0x7dc19640b3807e 0x19cc2f589a11532 0x22ac44a40b78ae6 0x2c4c07f815d9136)) (q (w 0xe405980eb0202 0x401f87a91382 0xa7c011809b0c7a 0x26c14f88710136) (w 0xe6065811e8003 0x26e34f86931181 0xcec37782610211 0x1a7c44740b386a2))) (q (q (w 0x148444d82a10203 0x18aa084c0010046 0x118406780d50d52 0x4f4064426788ca) (w 0x1394059815c84df 0x190c66d80ff09ba 0x26044d5840f04ce 0x26cc4b6847d007a)) (q (w 0x2a3a059c445017a 0x308c2e680cf01aa 0x86c0598a2708c6 0x260423e89ab007a) (w 0x1e7c4d9897112da 0x18f405e8b130f42 0x8c2228643162e 0x11f2011c1090002)))) (q (q (q (w 0x22ba059c3790e3e 0x1f4c45741099752 0x99e58c878c82bb 0x8c00082a11765) (w 0xfa41d64023807e 0x8c14e80008527 0x249c34f88ba8003 0x19b433785210606)) (q (w 0x171c31e879f1302 0x445080010b86 0xc1645080008047 0xc121a9c0eb032d) (w 0x1a2c4934305853e 0x171c2e0865b09ca 0x25c418288bb177a 0x8c4a7863d0f42))) (q (q (w 0x26bc5a340018002 0x2d6c2c340238eb2 0x6342a143059272 0x86c0fd870686b7) (w 0x197c32d82a7079b 0x190c272895d1356 0x1f2c2738c1887af 0x9fc0a543dd888a)) (q (w 0x190c1658af48297 0x117e1208bca8883 0x2a22232c4bd1121 0x169c24ec60f0ae2) (w 0x70c0118940896f 0xbb412081d3036e 0x238c0d280f500d6 0x8e07f810b021e))))) (q (q (q (q (w 0xb2c2798a8714f1 0x137c011880689bf 0x1d14414844511f6 0xd4c278c001114a) (w 0x110406581968a8b 0x11142788545100e 0x43c47141978002 0x5541eb44f18216)) (q (w 0x25c43e1865f13ae 0x25842a1874714e2 0x111429084e51586 0x27dc04441558c86) (w 0x22fa044c2e301ea 0x24ac0cb85458d3e 0x445280ff02aa 0x16562fa85ae832f))) (q (q (w 0x15cc1bc8ab10b0d 0x6740e685951282 0x1894141828505da 0x9ac09b80c90c3a) (w 0x47c029806b11c6 0x23ec1a880eb04ca 0xd4c00087451052 0x11746718001114a)) (q (w 0x24aa2d0c19708ee 0x1edc5cf89c10f96 0x137c32f80cb11f6 0x201c16584f30882) (w 0x190c00084450b42 0x3ac04445bf832e 0x17ae12b8b6e8b97 0x1edc028895d1966)))) (q (q (q (w 0x1ce450583731302 0x3bc58a86b711c6 0x1dc0cd80cb01be 0x24ac2908c8911f6) (w 0x168440384f30d3e 0x20a40cb85bf117e 0x2294222845d0e8a 0x23ea0cbc4770002)) (q (w 0x1a1c4aa40238046 0xaf22dfc0010b43 0x16fa15ec1ed1506 0x8c41445bf832e) (w 0x111407f89610a46 0x23ec1a88c0d0e8e 0x1312011c4e50002 0x41464244c58326))) (q (q (w 0x11740118ce28c57 0x8e000892b08ee 0x69407a8a1f05d9 0x18e6000807709e2) (w 0x20a41adc52306b5 0x24ac27284450c72 0x22fa31cc0ff0002 0x431c866d8d12)) (q (w 0x90461340238046 0x11dc22e8ce28c73 0x4141ad40238046 0x25542df80228cfb) (w 0x13c2011c001032e 0x23ec2ac899318a2 0xbfc5fe89408d8f 0x146421289eb11ba)))))) (q (q (q (q (q (w 0x2e3c2b48b990a2e 0x1d7c3bd87b716d2 0x17542e9870f0e42 0x16ac6068a0b0ba2) (w 0x42228351150a 0x1b2e165819109e6 0x11841b9834b0785 0x10944b689c30902)) (q (w 0x198c4b987af0f6a 0x64427984450596 0x1ec3078c248d9b 0x1dd43db8ba10cbe) (w 0x1d7c39f8a0b0ad2 0x6442798c0d08c2 0x8dc19646cf8596 0x1c4c49489eb05fe))) (q (q (w 0x15a43f187670eba 0x27aa368c425087e 0x1dfc5cc85a70372 0x12043a3874b12e2) (w 0x23741e1894106e6 0x1b3c1a5857d0da2 0x17542e98c0f0dc2 0x145c28f86cd0ba2)) (q (w 0x13cc2228543099e 0x23ec03b82cb0322 0x201c2df892b0d96 0x8c05e819712aa) (w 0x1b3a0dcc001114a 0x303c37086a906b2 0x146422285d50ba6 0xf9c230457d8a3e)))) (q (q (q (w 0x1edc4e189c11462 0x147c2be86630f6a 0xb2c27984450a32 0x104402c80a287cf) (w 0x109436886bf0de6 0xf0c00286ad0fc6 0xd2c1ac8b8d0baa 0x1c6c6068b150cc6)) (q (w 0xdcc36189b312e2 0x1d7c30786450c8e 0x301453f89bd0ece 0x644279844507ce) (w 0x1b2c47d80770596 0x255440385bf1256 0x3fc01180bd032e 0x22940dc81070206))) (q (q (w 0x2bfc41440598002 0x2294222819100b2 0x24ac011880709e6 0x255433680010b7e) (w 0x22aa011c001032e 0x24aa02cc8fb0d8e 0x44a980010d26 0x65e34989528147)) (q (w 0x37c0778bb511c5 0x338c07a84f08373 0x19ec4aa435985e2 0x11142a1852107cf) (w 0x15641ac880709ce 0x201c0c8845d08ee 0x117423b855906b2 0x18447144118002))))) (q (q (q (q (w 0x16fe2a587d48afb 0x26cc4b281e90b91 0x3443af860f0d5e 0x14842038a810ce2) (w 0xc0c1ee87cb16ea 0x7a60c884e7088a 0x1044081810707ce 0x11dc2ac8359100e)) (q (w 0x2f4051800108ba 0x101e0008953114a 0x1046222899b1509 0x17b405a8ccf016d) (w 0x2e0c185821d0266 0x634180867b12aa 0x1fac36a86f90f22 0x5cc0b88245081a))) (q (q (w 0x26cc4b2875d0f86 0x138c26b87130db6 0x1d1c4b68a7109ce 0x6344b085430e9e) (w 0x41418080a30a46 0x2f422284071052 0x28e0008953114a 0x254c05ac695117d)) (q (w 0x401180a3016f 0xff41208baa8047 0x2c8454d82ed0b22 0x69c1a980eb0512) (w 0x8ac11281d28147 0xc74471867700d6 0x2ea447d413384ca 0x1204027894106f2)))) (q (q (q (w 0x1844b681d70d0a 0x3bc58a88e30e72 0x111422e80a310b2 0x28e3a88657034e) (w 0x69c1428b211071 0xc8c05141718cae 0x28e000892b126e 0x99408f806b11c5)) (q (w 0x2941f583ac82e7 0x19142d184130986 0xde432f86630c1e 0x25041bc847d0596) (w 0x1de439287b70d0a 0x13cc220806112da 0x238c39c873f1416 0x3ac0778b15100e))) (q (q (w 0x1643a881730196 0x41408181071052 0x111449580a301fe 0x24dc0d388a5017a) (w 0xd8454d40a38002 0x154c2a584bf0faa 0x338c27881330bb6 0x187c14482ed0ea2)) (q (w 0x69c07582850c46 0x69c0b882888267 0xbfc11a832c82e3 0xfcc0fe89eb03b6) (w 0x1edc5118b990cc6 0x282c03087130db2 0x3bc58a88e30e86 0x150c28f81710196))))))))) (q (q (q (q (q (q (q (q (w 0x201c1658191099e 0x11dc22e87510266 0x20a42ac8323034e 0x255422284e506b6) (w 0xd2c35a413382aa 0x4d428f86d2844b 0x2e3c32f866307e6 0x1d7c3db8a2302ae)) (q (w 0x1d0c4d98a0b0db2 0x5c40658b1515c2 0x338c40382cb0322 0x4cc07f81050206) (w 0xc8c051855909ca 0x229405e844508ba 0x4011893708ee 0x270c22a83108147))) (q (q (w 0x2bdc3d787b512da 0x111456a82bf157a 0x174458f413389e6 0x32c57b8aa1057e) (w 0x54c298852b0266 0x1642e5880709e6 0x255432187451052 0x4ce0d384450d16)) (q (w 0x55409ac68912a9 0x229405e81331256 0x28c45f8023126e 0x1fdc47141338002) (w 0x20a43a8817301de 0x236409980ff020a 0x229405188bf083e 0x40118937034e)))) (q (q (q (w 0x4ce1788a948147 0x1b5a0b8c001032d 0x7b20cbc1a71642 0x21a464c88d50bc6) (w 0x25b4240837300a2 0x238c278873900c2 0x111406580ef08c6 0x278c41481970ea2)) (q (w 0x1114099880709ce 0x24dc0b8892b034e 0x60a0b8c00112a6 0x1440a583990836) (w 0x52e43481c1012e 0x74c115c2210305 0x15b40f681c1012e 0x1f52122c6690bc6))) (q (q (w 0x13ec282856b0372 0x23541408623048a 0x18434281270296 0x22ac0b980ef11c6) (w 0x52e0d381330ea2 0x23540b9cab703d9 0x7042d388690ae2 0x250423d81d7036e)) (q (w 0x1de43af86850ac6 0x238c39c89b300c2 0x65c06580ef08c6 0x139c3a884450322) (w 0x11dc07f814b1256 0x40d38133100e 0x2c7455b890a8297 0x22fc172841f11b2))))) (q (q (q (q (w 0x5c408288290296 0x24dc0d380a312a6 0x8e00088a50046 0x28e03b89fd1751) (w 0x21a446a8b1d02e5 0x52e0eb81db043e 0x1e320b8c1a700ee 0x2c3c13281738216)) (q (w 0x2a1c32f419781d6 0x12ec2ed81968373 0xa146478b5c832f 0x12ec0758197161e) (w 0x35e13580d6832f 0x2eda122c6990045 0x83c32286470baa 0xafc17681b90b56))) (q (q (w 0x17aa17fc0eb0512 0x6e44ae888f057e 0x1114321852109be 0x257c1eb430b89ca) (w 0x175434088a90a42 0x161c2c4860f0ae6 0x2f40a682ff033a 0x1c845b487bf0046)) (q (w 0x1dd450587b7181a 0x13942228a850e7e 0xd6e34088a88623 0x1efc18887f10616) (w 0x2a3444d84e5181a 0x15ec01188a7112a 0x1ac50f430b848a 0x208413287990623)))) (q (q (q (w 0xafc22281b909ca 0xa14135828905da 0x260c4eb439981d6 0x1394290865f07af) (w 0xb8c1cc88f1115e 0x190c0758289057e 0x145c05943998e8a 0x165426a89250552)) (q (w 0x73430e86250372 0x1ac415f82ed00a6 0x42c09b8a73023e 0x111441082650f32) (w 0xfce1a881a501d6 0xfcc203c4e51911 0x29fa1f9c7450c86 0x2e3415f87d70326))) (q (q (w 0x3fc3aa88af14e6 0x14840aa82650b96 0xfcc40d88f109ca 0x190c3a28399034a) (w 0xe66075830b048a 0x2da21f9c681125d 0x139459c82ff0e42 0xafc222835107e6)) (q (w 0x23fa17fc0eb0512 0x2f417f840d8d02 0x17d406142ff8046 0x9a40f68681128a) (w 0x15cc0dc82bf0506 0x1dd42c3860f0ae2 0xfcc2728a850e7e 0x1034075844506a2)))))) (q (q (q (q (q (w 0xe6417f819d0342 0x22d217fc2450046 0x1ffc26f83998d36 0x47a209c445080e) (w 0x35e142826501ae 0x7a422ac69b115d 0x23c40aa8103020e 0x8c05e84130ff2)) (q (w 0x184038879c83d3 0x640ee842d03b6 0x7b40cf8201002a 0x27ac1e7820f0dca) (w 0x191c2ea85d30b0e 0x6e42d5860f0c8a 0xa1415f826904d6 0x1cfc3ba80bd0512))) (q (q (w 0x1c845b48445150a 0x104e1a884e5181a 0x20ba23dc0610ed5 0x9a4261c6811976) (w 0x135e0dc82bf0502 0x76c34082590fcd 0xde45938641023a 0x640ee83b1085a)) (q (w 0xf3c2ea86e5033e 0x19142c1834f0b0e 0x37c07784d70c1e 0x1dd401180bd0826) (w 0x2da42228a850e7e 0xd442728c0d0e42 0x1a6c16588c28827 0x183c0dc86811016)))) (q (q (q (w 0x1dd4209819d0b0e 0xfcc2728a850e7e 0x1034011844506a2 0x91401182ff03d2) (w 0x1843b441e98616 0x9ac50f82ff80d6 0x3ac144828505da 0x3fc37d85b2881b)) (q (w 0x29744b0857106e6 0x1f044b28a450b0e 0x1a6c46089d50f7e 0x67429084450c5e) (w 0x2cc00b86548827 0x5e222873d05e6 0x3fc2f386fb0b61 0x29744b0867306e6))) (q (q (w 0xc0c3b7896d1302 0x1a6c30788c1060a 0x15ec5ad84450826 0x5c4a1819d0a42) (w 0x2f4290840d033a 0x24b42bd8b5b11fa 0x255a00bc0eb029a 0x5e00b80b38d02)) (q (w 0x1d7c05987cb1559 0x20242738a851366 0x7a447e892d002e 0x8c22282450616) (w 0xd2c2e885a8802f 0x226c2c9859109ca 0x2b540cb8b21057e 0x111423b889d034e))))) (q (q (q (q (w 0x42c411419781d6 0x1ac53241e98ea6 0x1d441328b210f32 0x3ac4918821034e) (w 0x3fc0d380d6848b 0x101c0aa88f31036 0x35e0758745048a 0xb6c13583110985)) (q (w 0x3ac144828505da 0xbce340893a848b 0x1a6406b8245034e 0x35e00b8023032e) (w 0x9a4105869b05e9 0x2b5459082850b22 0xde425b4197834e 0x1a140eb889f036e))) (q (q (w 0x1e3439c80610ef2 0x65c06580ef1462 0x1fc40d3875109e6 0x82e2228895113a) (w 0x916491840705e5 0xbce0cb88f30d32 0x1843a28c7b1045 0x1642182c7531276)) (q (w 0x186c656430b9946 0x12ec34183050392 0x914479431188ba 0x76c19a8b1c848b) (w 0x11040308a89116a 0x190c3ff879909e6 0x14441888ae881b 0xdcc58e844100c2)))) (q (q (q (w 0x1fe43aa881b01fe 0x101c0aa86b71512 0x190c3a2840d09ca 0x15c42d34051888a) (w 0x24940db8a6506f2 0x1ce434281d70ef2 0x1ffc3cc8a3100c2 0x2512206c44511e2)) (q (w 0x18434281d718d2 0x127434088ff0ed6 0x139423187390ef2 0xc441228051081a) (w 0xbcc06580df01de 0x5c06b820b088a 0x7a409140518046 0xc120f4c82304ca))) (q (q (w 0x24ec3a281e901be 0x69412284bb0d06 0x35c1058051034e 0xa22028c0170046) (w 0x299206bc0eb05da 0x29920f4c1c90c36 0x1ce43bc85a70ae2 0x7a449684e708c6)) (q (w 0x1da4342894306f2 0x20240cb80cb01de 0x75c0db821f01ae 0x69c3a882ff03b6) (w 0x5c02888fd1272 0xdc200bc023088a 0x65e1cf805187a2 0x87c39b804f0395))))))) (q (q (q (q (q (q (w 0x1dc55181d7050a 0x2bac317861f097a 0xe7c026812683d3 0x7a40d28c1100a2) (w 0x12f430d862f14ca 0x117400b8aeb00ee 0x8c346802308ee 0x8e4da8a84802f)) (q (w 0x52a0f4c4e70f96 0xc4651414b834e 0xa14105c5930b22 0x1a12122c61b0c3e) (w 0x6840f642f380ca 0xc16141828904d2 0x18142d8431185da 0xdc60e28b610722))) (q (q (w 0x2aaa206c10b0f35 0x21c434c887f080e 0x5c44488791116 0x18b444644138002) (w 0x3a43f7449d8c82 0x43c065879b0882 0x20444558a4f0176 0x1a7444688730e8a)) (q (w 0x12de03b84450d06 0x554261c0ff024d 0x22343168aea82ab 0x12dc43f815509af) (w 0x444489df00ee 0xe8400b888b10e2 0x4444868d0826 0x2ec3cd4017802e)))) (q (q (q (w 0x17fc33b4155960e 0x1ac03083488827 0x69c3a8814b0dae 0x177c1b08596896f) (w 0x138e2a985be89bf 0x13ee56a8b1d0415 0x1652282c0cb1585 0x298a298c1ed011a)) (q (w 0x229a2a5c0170002 0x162600b856b8536 0xe7a2d1c10f1291 0x16a61e283c9082a) (w 0x43c08585db0f19 0x204c3d887f10976 0x11143218a470536 0x5c57380ff002e))) (q (q (w 0x16fe398877a8b57 0x2c3c06e80e904cd 0x190c14d87b10fe2 0x16ac57380170976) (w 0x16242a58683002e 0x162630d859284cf 0x5ca2d5c1a906ce 0x42c3b54173821e)) (q (w 0x64c21745cb821e 0x29e45378960885f 0x17ae14d889a8bc7 0x178e27285210bc5) (w 0xf43da808b0d55 0x11141938a3914f2 0x29e41eb84e5058e 0xb1c57385210bc6))))) (q (q (q (q (w 0x5c2f584e5002e 0x148c063408b84ce 0x152c340808a818f 0x93e222824e8117) (w 0x22e00b808b0ad5 0x75c133c21f0395 0x3743f943d783b6 0x59a2a5c7b10eca)) (q (w 0xb3c57b417782ee 0x15162a2892a8bc7 0x32c2f145eb8002 0x1ac2ed81290fe6) (w 0x2054087810b0eca 0x1a0c44788c30e8a 0xe64222869d0976 0x176e00b808b0bd6))) (q (q (w 0x1ac030854b0245 0x1a0c4618643024e 0x176c1cc869d0976 0xe6600b808b0bd6) (w 0x41cc868f12a5 0xafc5b743998116 0x152e32f895d0977 0x1d1c53889710f86)) (q (w 0x190c290896104ae 0x4d44a984e5117e 0xe6404588bf01fe 0x1edc2a545db8002) (w 0x118c39c8a0b1302 0x11dc22e819b0196 0x148412b8643088a 0x254c272855912aa)))) (q (q (q (w 0x22fc1cc85db0d12 0x22922a5c0010116 0xcda2edc829020a 0x1e0c2ec45e3857e) (w 0x5c326888e8bb3 0xe6404588c11186 0x152c34d854b0d02 0xe6653188be8117)) (q (w 0x152e53c89830f25 0x17ae45287451051 0x2d22ffc0ff12c1 0x5c45280010536) (w 0xec2302c0010116 0xd2c4d440198032 0xbec4e743b186e6 0x22c346860485f7))) (q (q (w 0x5cc07481748117 0x43c3b2417580e2 0x1a6444d46058216 0x1a6449746478536) (w 0x1a0e5058a768ce7 0x2252011c0230abd 0x30d43e84685897a 0x48c0318a508d17)) (q (w 0x1a3e6288605024e 0x16c2052c33b0149 0x18c08f433b8be6 0x163c41385928d3b) (w 0x1ac603b82488d57 0x762363c29d1129 0x6a45f846cb91b2 0xa745d946cd86ce)))))) (q (q (q (q (q (w 0x1dc04686ca8d9f 0x1b462dd80008d97 0x22fa27dc1a709f5 0x223c346869519c2) (w 0xe2419d46d38d2a 0xeee1dd88e48677 0x1d920b8c17110a9 0xc1407780df06e2)) (q (w 0x22e442a807711ca 0x22fc00088b70b6e 0x246c1dd860c86e3 0x199417785f50482) (w 0x22e41b8886905ba 0x22fc00088b70b6e 0x22bc42a86d30d1a 0x1b4c45781710d2a))) (q (q (w 0xb4c45c41718d2a 0x5c42de85bb116e 0x1b4c34688bf0002 0x28ba0b8c69510aa) (w 0x17cc2b242d3848e 0xc6e18d8c2085df 0x2ee21b8c20f13d5 0xb45c043bb9302)) (q (w 0x199625088468acb 0x268a369c49f196d 0x2f4351433f867e 0xaf617682bc8d47) (w 0xe12054c18d0151 0xd042e74385867a 0x173e30f85f68683 0x17220a9c64302a5)))) (q (q (q (w 0x2ee44af433d867a 0x17de1788a728b93 0xff41b683bd0c71 0x6cc13481ed08de) (w 0x163438b8007040e 0x188c334862908e6 0x3e4144850b0506 0x16e437841b385e2)) (q (w 0xd062e28340877b 0xcf2154c0dd0551 0x298c444433d9772 0x1f4a1fec68d02e2) (w 0xec62228ba90762 0x21aa2c6ca6302e1 0x32442f645c58d1a 0x14d441446e1988a))) (q (q (w 0xe844aa83b100b2 0xc1431c88e280b3 0xec617880f514e6 0x24ac1ee880701d6) (w 0x5c42e2807700b2 0x166346895507fa 0x26041ac82731051 0xf7439c880712da)) (q (w 0x21ac25b8937199e 0xff4222845d08ee 0x5c402c88fb0aae 0x1a4c34689551256) (w 0x4ec0bf40598cf6 0x154c18e84128277 0x104e06987f086b3 0xd0a115c22b0641))))) (q (q (q (q (w 0x21dc0a5836700ca 0x1a342c6414b9536 0x1abc1ab833c8643 0x26cc4c0810708c2) (w 0x1d7c3ae8a810a86 0x3343e5819109ce 0xc0c1d8880701a2 0x25542908077114a)) (q (w 0x11140a589370cf6 0x5c447080590196 0x1a3447d892b007e 0x21a4182414b87fa) (w 0x17dc07a857c867b 0x201a1d8c2f10762 0x12dc49b83b103d2 0x5c402c80cb088a))) (q (q (w 0x22240a5892b007e 0x1a341f3868d0642 0x16dc4a240598d26 0x16dc441414b9276) (w 0x224c0b841e99102 0x167423e432180b2 0xff607583108763 0x19ec3d6455391ca)) (q (w 0x297a2abc05902e2 0x1dc2a9458d853e 0xf7414f88df0fe2 0xc8401f8cdd0002) (w 0x154e02c81710aae 0x239403b829f11bd 0xc8401f8001067a 0x155e065805902e2)))) (q (q (q (w 0x171603b88e50679 0x42c685570aa5 0xfc25b805902e2 0x16dc47a41718642) (w 0x16ec49843218b7a 0x246a190c32111e6 0x79c2fa88e518de 0x4400583488aa7)) (q (w 0x1a4c0b84557801e 0x1036087840c82e3 0x2fda377c45315ad 0x3dc0b546f186e6) (w 0x8840f640f78102 0x1bfe15088b08df7 0x1c1e2bb81a91595 0x14ac2258649098d))) (q (q (w 0x19260728ace898f 0x2714463840f17a5 0x86c18c470b8906 0x260438589c508fe) (w 0x112c23f470b92da 0x1ac2be452b8a56 0x1c361508b308afb 0x225a38bc6f517c5)) (q (w 0x1dc512471b853a 0x1cae0d082808e3f 0x256a39eccb110fd 0x337445a47578896) (w 0x1dd6316892e8ec7 0xc623c1c44312b5 0x128c3d5895b052e 0x10a427585688633)))))))) (q (q (q (q (q (q (w 0x2ac1048c428f0b 0x826158817a8157 0x11b2123c24703d9 0x21723c9c3630966) (w 0x16c08f47b18966 0x1f4e5dc894e8f97 0x11f423f803d0709 0x18540de8482870b)) (q (w 0x1d523eec95b06f2 0x25b418c406780ce 0x62441643199302 0x3c40b947eb9016) (w 0x1dc5ed8813024e 0x1fc444a89d30312 0x18140798b8c8fef 0x333440a88730fa2))) (q (q (w 0x79c45c818f011a 0xcf418c87f303c2 0xfc43980f30366 0x1f763ee889e8633) (w 0x205a0bac1751719 0x2f02402c3630966 0x18f43cf898104e6 0x78a139c29f0cae)) (q (w 0x1f44079833d0126 0x203e34a8873102a 0x203a40bc22f116d 0x9cc2b38425085a) (w 0x1e7c3d4896d1382 0xfc14e829f0c7a 0x1f72413cbb1101f 0x1c419e86eb11ca)))) (q (q (q (w 0x1f3c43889e7079e 0x25b405e81711142 0xa84407803f0ef2 0x10b42138867104e) (w 0x1fc2152c2a50ace 0xa9426d88710366 0x158c41382a1101e 0xc645e042a59876)) (q (w 0xa9432b82730d2a 0x18f43cf896d053a 0x1a544478319853e 0x20440ba87cc867b) (w 0x27643f8850b0366 0x6340c881930542 0x5c41528319067a 0x18140924175807e))) (q (q (w 0x21cc03b8c4b01e6 0xa9645789b7102a 0x49c05d810f0f35 0x20444ca80771896) (w 0x9cc152822f10f2 0x25b44e0856309aa 0x15640b8879f0f52 0xa7c14e8175007e)) (q (w 0x21e411788ae84e7 0x9ce139863c854b 0x12cc5a443199762 0x5d41398894867b) (w 0x142e07f8b0c84e7 0x3cc4cc81250886 0x9cc25980771126 0x9ce15d8319007e))))) (q (q (q (q (w 0x1e6c0c4810f1021 0x2ec07980f113b2 0x12cc03b8bdb024e 0x156414e829f054a) (w 0x2f6c07687f68577 0x5d413982bb112a 0x22320bac03f02e2 0x230a139c22f0cfe)) (q (w 0x156414e82730cf6 0x9ce0ba8521007e 0xaee2e183bd1279 0x2d1c3768219185d) (w 0x9ca15dc2bb077a 0x6c1ae4273853e 0x2efa18cc3b3075a 0x5d613981750a42))) (q (q (w 0x1afc002844d0fc1 0xeb41d9801b00ae 0x1605e83790b16 0x2d3200dc5bd116d) (w 0x205a02bc8930d2a 0xa7c44e4273896e 0x156413984b706bb 0x15c0ba85b7007e)) (q (w 0x162e11788b8889b 0xa942e2c0f30b89 0x156413985bd0b16 0x15c1388175007e) (w 0x237a139c29f089a 0x9cc44f84b70b8a 0x113402b8175007e 0x22e42db88b680af)))) (q (q (q (w 0x22dc2de88ae82eb 0xa962de880084e7 0x113645c85bb115d 0x12de4a285bb11fd) (w 0x162e44185bb10f1 0x1cf2269c45109a5 0xfc02b88b5045e 0x15c44d829f0d26)) (q (w 0x38423d40578d26 0x10cc21c800a88f7 0x181603087988b8b 0x1f1a33fc68d0169) (w 0x19c235fc1910326 0x143239ec64b0612 0x58c1fb856f099a 0x339a0b5c0af02d6))) (q (q (w 0xd445eb456f80da 0x1f762f98b4e8f8f 0x1eba3f0cc150685 0xb3c53f43bb8776) (w 0x64c2b347f789da 0x1642f58952901f 0x17ae14f889880b3 0x1a6448e48179166)) (q (w 0x20be14f8896904f 0x5c443e48399162 0xd445d7484390f6 0xd0c47c8492908f) (w 0x128400780110016 0x74e11e81d29097 0x134a032c065007d 0xb0442644d389fe)))))) (q (q (q (q (q (w 0x5c4ec484d8592 0x21e242ac88510fa 0x1e7242ec7cd00e6 0x1cc03687c90216) (w 0x1f5c085806690c3 0x48c64788611036 0x50417a40678252 0x219e26c83ce90c3)) (q (w 0x13b43ad8bcf0025 0x225a448c4d509ca 0x22ca463c89902e2 0x276414148d58002) (w 0x236613882bf0596 0x240a302c06b0c09 0x183246ec17100ae 0x129c3f048f38bca))) (q (q (w 0x18dc0cc84a9077e 0x15c42144a7871a 0xa7c3c647e190fa 0xfb414948438eca) (w 0xa5e14b87aa8527 0x30ac1f6c3770759 0x24fe062836c927b 0x118a0f2c0cf03c9)) (q (w 0x265c4d549498f46 0x257e609855e929b 0x11d24c1c30917b1 0x1e8c59a49978a06) (w 0xe8c2c1499b89e6 0x160e25a8cc68747 0x12024cbc4af132d 0x3c423849a38c22)))) (q (q (q (w 0x37c077876c9353 0x277e0798282939f 0xb624f0c0eb023d 0x1ac3b649e389e6) (w 0x185c54f49f780c2 0x184e35c827b0c26 0x5c430bc4e512ad 0x259438c84608d73)) (q (w 0x2f6c1b647199366 0x190430e8c73018a 0x24fc639436d896a 0x6941b6493f896a) (w 0x24444f6886f034e 0x17450c436d911a 0xdb61b6895480bb 0x27ee21484e90ad1))) (q (q (w 0x29a3eec3930fb9 0x1442053c0af0832 0x11ec09144198a92 0x4a223dc5cb024e) (w 0x11ee23d80f1004e 0x2b42288c70112a9 0xdb2380c51f084e 0x2f444f6436d8a22)) (q (w 0x1eb41b6451186da 0xcc3d9812293fb 0x1444227849f08e2 0x13fc00545119222) (w 0x8142b24a198a12 0x15961178bdc840b 0x45a511c02f07f5 0x69c0918c8f0b6a))))) (w 0xa7444689ed101a 0x1594257847b1152 0x230c288836d1222 0x1b6c86f13fa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,2576128490155799620174094440783916),(2,59489890207579535826670932936966463504),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,6235476935654773530676),(12,99135754459968184181366789),(13,8412580055267511181376),(16,124521868339641412000743429),(17,250093207855174734044971270217),(26,13135149190774271000612),(28,10067443733),(31,168),(32,999917878961578119),(36,1035941177416278159),(40,68916741666350639430566020),(43,139102516093015),(44,9150296699128104280149),(46,1040428282288414855),(47,7674750854955969683591),(50,13490004103),(51,972858888204566544),(60,14020097521897586565149),(61,2048751176628746425861783922286597),(66,923334691171475592),(68,7121258456903845126292),(69,761166618121920597),(70,1040433780048076967),(71,556749474090244277097970156648469169831942),(72,4665484110048257434146167604781192),(77,15100510272),(81,1013420428419694727),(82,262470492295739760873408970758),(83,932341889620869256),(84,38386973832971928358608918),(85,62871669742819887648219278),(89,138555176239228),(90,139104864895040),(91,136347764326464),(92,10404368998033204142103),(93,14496718984),(94,67),(97,1121527164602957921),(98,972894631594926228),(99,12986944727638753157151),(107,99517480599709),(113,968373436358566035),(122,846776247090651269),(123,8117526762517462917253),(128,15100018742),(132,8301926651459975839808),(138,7932901679850289528979),(152,1139540462862303411),(153,139100368961693),(154,136352394887288),(156,106113342079004),(157,8191340761509711290518),(159,9224371956933029240979),(163,120960709206197),(165,9371981942711529709673),(169,314474552378751811843661570103),(170,65289410661041860391256116),(174,8301917644260721098816),(180,8117414171977157157004),(181,41875083675052245073436103541651505288),(184,16979255381),(185,87421308928054),(186,8486529200182671515712),(187,66497967581804913314947220),(192,92919873806472),(202,140204444541154),(203,38219929803060746251799594562107785348),(204,127008023060627),(205,74961665921338910543364244),(207,1315079681447600132),(213,12618036868861838041110),(214,38387896215219308503482400),(217,139102516584605),(220,309521885785499995704404811836),(222,886453928013460644046087569431),(223,1324114368627269638),(228,16712122593),(231,98964368523316),(232,792729753027379335),(233,7121231435306550722696),(238,257522056942897136030431387656),(239,1769972931565568044),(241,114360551874702),(242,14647097636781151133702),(244,8486529193585601749044),(245,115465033918169381509677135),(246,12483674284),(249,14020088501504192159789),(251,13134550210374361653293),(257,76169411045732989051043988),(258,108312969576589),(260,7010614031154211373198),(261,8449626715836416032917),(264,13208337187768912715823),(265,86441664311034065799340054),(266,60452526696382086975094856),(267,1648378493358686257),(273,1008911877768216631),(274,15385471835326009483324),(276,37480722203628425615786021),(277,76774980764686125540491406),(279,1008923427472842921),(290,9113723013288842141860),(291,102266461061265),(292,869294245496037512),(295,31133566520768538924982345),(302,206716307021897),(306,92919404068999),(307,126455716831366),(311,63475505413778654446649491),(313,8412616123098266935360),(314,126035018141776923609833493),(318,123158255353952),(325,1121518367436087446),(329,12101532537847171063878),(331,299612622815296842388216406055),(338,8412417925680925843484),(340,999920074226901139),(341,240188780772708476631948460052),(342,126035017979635242799349786),(345,314474552673922235021151223861),(347,12986944728738600427593),(348,623989487689483388551901184148),(349,487322567291501352247799435107966036549698),(350,9408654724793481027741),(361,936844940431990920),(363,106115557081245),(364,54708505568571483967103049),(367,6494042131301458346120),(372,272378244514564324466885181462),(373,136905708200137),(374,103915996954781),(375,1108012517094449353),(377,1040442026183917703),(381,14905446628856175190060),(383,1135000024628928636),(386,846776247426293908),(389,69219342056131922356371588),(392,815247201408360596),(393,106115691282591),(394,29319845718422572299976735),(395,13208364209916567396422),(396,6653432566578965862614287772098630),(397,140200551743647),(399,14020088513049668362285),(400,1035953272043544681),(402,31133566480230643780583444),(403,38388006895679902000398401),(409,12544240884268099248148),(412,228706539577417),(413,127007486189734),(414,959377232891134100),(415,32039670540121858879045636),(416,30226798351064124178899015),(417,108311694327940),(418,109411205955716),(419,116008275722372),(420,124804368744580),(423,107599010100150317097787465),(425,1013420429225042077),(428,9408965512752537133215),(429,16711139382),(430,125352446558273),(437,954875284611965060),(438,139649050722388),(439,1026937276696404133),(440,433311053604868139712348897324),(449,99515802632276),(450,56826647007791321735487001621160362056),(458,999917878962151559),(460,136352327729205),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(465,881445952805698035491350847559),(472,103367253227169749989515346),(475,66498779337646440900370566),(477,209465488793694),(478,13208364209366677250121),(485,86321730297989),(486,2251617368972795316747496375877660),(487,15053020595190753755202),(489,112709740839044),(491,1035920834034729094),(492,113809252466820),(494,38386973832974677137661972),(495,120406322233476),(496,14093884496544365289527),(497,125908377215123),(499,139104864944248),(502,99135754595081671299113028),(503,815244450481340432),(504,1071983720075550921),(505,136904231075936),(506,711654512695975969),(509,118758598410373),(510,99517480640669),(513,13135149190774270754852),(515,38388006895679902000422967),(518,810735354235617332),(520,31133566511758590756855830),(521,702608274738290709),(523,129757876101316),(524,9076784491345179041942),(527,1031430430090764457),(528,571993285661066193087746924678),(535,831925025839625061987854589985),(536,262472305868950137102397882384),(539,1031448024156020871),(544,38388006841633956350369812),(550,8486403099393105141824),(554,136902620020800),(557,38388006841633956551991325),(559,96218610188421),(562,136902687924374),(563,309517654471344368206515503124),(579,125909249466541),(580,29319919527921814218211350),(581,125909182521477),(582,1144051203005931573),(584,999917878962077846),(585,1013428676904665284),(587,1013428127551529110),(590,1121515066551681076),(593,124825428261900238379884582),(595,8523364151436378710183),(603,9371981927318366920809),(605,106114683756605),(609,14496628759),(610,12986944727637813633041),(611,15495837029652341907482),(612,8265145769249180598430),(613,38388007003775639040221215),(615,4612122917624860639254),(616,22079807592),(617,1148538315798208669),(619,1121506820214472756),(623,125907840344228),(625,9408956492908697215096),(632,1116980128896811128),(635,564568365877355874538238672924),(637,8449563658843757912233),(642,5497553122913793253398),(645,5571461702996110008402),(647,119860593524790),(650,118761685508244),(659,12986944721041146249247),(661,1540300897656692758),(664,9076838540036319576233),(668,2555846082366163931527589801771038),(669,2555846082063747991168796903096350),(670,8302021240249378193558),(672,1108012515215138985),(673,29319919527919614859411478),(674,136347495694400),(677,314474552489432276284576596023),(681,69823362217059868673933481),(683,124809201172684),(693,138546787131445),(695,972894630990495877),(698,9408969986663605567636),(700,15436906723),(702,1116985626119446648),(705,623997043697225916068012851396),(708,135805055565988),(709,8486403092796035375156),(710,1035953266741813313),(714,1108012517094187174),(719,6973441285742484324444),(720,136354542370936),(721,1134994527406293116),(722,1878069770868924493),(724,69521204585161854402232454),(725,1112515015532159109),(728,130857387475110),(730,8412688192242479177875),(735,1616859343012642866),(738,119860794826885),(740,945824577910268267328631742508),(741,1144001726661034110),(742,1720444882952626235),(743,9408839381174900383916),(748,32947139744644019507281964),(749,1116979577060253719),(753,106115624206397),(754,1135037413527748780),(757,117655865049153),(758,1648378493358686254),(759,1648386740299874350),(763,139100368904339),(765,1148544913740783817),(766,2040023),(767,1540314091997552725),(770,1008899235062554720),(777,37782326446705681499455508),(779,9372080965826292457557),(780,118209647952019),(784,9408947493957323702462),(789,12618009843415648755743),(792,135802303979684),(796,96218609942663),(803,136895640641589),(804,8117526762517597233299),(806,38388006895679902000275509),(808,1148555359436914878),(809,9076816018191502762162),(810,215421516141055859897210675204),(816,2535603290470878943056945564057636),(818,1040455223679312073),(822,140204376522816),(825,139654687866976),(828,9076798002144061571207),(830,29319845718422571964620831),(831,16979525696),(833,15827743311141397766173),(834,136903760871478),(837,871567821409348409803521130527),(839,7969898768932892041280),(840,972894631594459269),(846,110510986133639),(849,1918587496001439842308),(850,12544222866021097381908),(851,1751958533056086060),(852,1787965337157812228),(853,76473007717332334281031812),(854,1823994134176776196),(855,1842008532686258180),(856,905329640121671849),(857,14352044320389790793794),(858,15385147558010427047996),(859,38386973855493776128655380),(860,9371513496330056687701),(861,3547445),(862,1711437685778645084),(863,702640713217089569),(864,12987449133546267705376),(865,3547409),(867,109959283540021),(868,3350805),(869,8523301091694270054569),(870,1040457421494231173),(871,68177841618997),(872,544992185599828041),(873,118211795378312),(874,3350811),(875,139103590695076),(876,3547421),(877,3547423),(879,3219749),(880,274853519318478454370626551814),(882,3350821),(885,3350823),(886,14499618272979467206722),(887,64381867651527906635710611),(888,12101960436988187844616),(889,1819512527466643500),(890,1842030525603495980),(892,14942340130748496445506),(893,105015844151468),(894,8412616116498780954676),(895,954868682239672373),(896,29319661214948090383171606),(898,126035128804232467466305562),(899,1040457422299537541),(900,887312492832915590),(901,8376949633909195151592244694401028),(902,12885893173),(904,240188780329896536974230421536),(905,3547457),(906,3252549),(907,33551602663459632861003820),(908,1032473428561973810413603160100),(909,116556353404981),(910,114861087508177387602452557),(911,110513871986854),(913,3449161),(914,3481929),(915,3514697),(916,4464580494630958309396),(917,846776247694762153),(918,14610298737421724516418),(919,1013430876733325493),(920,1878068121400131634),(921,3318097),(922,14647106653327127003140),(923,68916741666347340694462600),(925,972895731307806868),(926,1720444882952609847),(928,9932300297),(930,4686035992510107934751),(932,9408947493956987871391),(934,113260906021007),(936,125906229469331),(937,1026900988382969956),(938,900800198816596040),(939,12618036868862106591305),(940,12618036865013211799574),(941,954843394345042004),(945,123158188204128),(946,864771401797632064),(948,1134987379439861884),(949,1143994578694602878),(950,963850593599782998),(952,126034501659974905484714052),(953,3449189),(954,1121532111934701664),(956,3383655),(958,3449191),(959,3481959),(961,12618523262569866256457),(962,12986944719391476154397),(963,8449626707038980866180),(966,80273342496822),(967,1035908187637710950),(969,1031445275242807497),(970,14496743557),(971,1860053722890649650),(972,1008886589873487968),(973,810728206269186100),(974,657604719426961424),(977,4612231011163079073852),(978,96768366002311),(979,8264857500384752599136),(981,4464575988282216226838),(982,139646433435713),(984,1031441426750709908),(985,1144032512986611838),(989,3137889),(990,113260906135695),(995,13134563722822712729673),(997,82473305383047),(1001,210023767433310),(1002,1117012568181407864),(1006,1108012517295841487),(1008,1139528365549494324),(1013,9371657643955940237345),(1014,1008893737839919200),(1018,118760745910407),(1019,37783433305411991298637853),(1026,1031441426616492201),(1031,12986944728737795022865),(1035,117660630065238),(1036,711649014467035166),(1043,123709420404822),(1047,116556353404993),(1048,106115557138606),(1049,959376134184804486),(1050,15385147574503101579341),(1051,118759403692165),(1052,116561118437460),(1053,118761685688467),(1054,123709353525384),(1055,4665484109443757495728421985124487),(1056,37783396443450691880722449),(1057,864771401797632121),(1058,7969952816526467080339),(1059,107598382910852910686052425),(1060,869287647956467848),(1061,8302016736099391078601),(1062,21104029996757999467943174895263260718),(1063,1144031963700273247),(1066,64684172938439453906993180),(1067,1022438075987951764),(1068,76170776109298042581254292),(1069,139102651064477),(1070,810723254305456144),(1072,623979815212817127169307402387),(1073,8117540287063193264261),(1074,118760477474949),(1075,1010196854899879905402200621122),(1076,139100905971886),(1083,1031423831812767891),(1091,106115355779217),(1096,4361203391989789400602839052197981),(1097,12080586817),(1105,564566552341255224669725327508),(1109,123708548391062),(1110,8486403092793753395252),(1118,959366238379032733),(1122,68916741616796748334940308),(1123,139102583947318),(1124,106114214838407),(1125,9371972920119111884869),(1126,8523395679932774531204),(1127,139642339319839),(1129,959366238378991749),(1130,7896071221203576725568),(1131,9371972920119112179817),(1132,6678523064141644046397),(1133,8412616104406569263134),(1134,1139533859148005463),(1135,1026930674324283446),(1137,1116972980930379896),(1138,127005338443912),(1139,8412670170691841892436),(1140,1148548762367180998),(1141,810733703222796349),(1145,76171108312835801694470316),(1148,8043748802220925706372),(1157,869298093988085919),(1165,8781690619463803961513),(1172,15237573608719084118071),(1178,208924121587804),(1182,886464203882927368394676707396),(1183,616563056195096252048049602692),(1188,841837010110502034875311685652),(1190,4686036011203483730014),(1192,106114214838436),(1196,68916741666351189388239046),(1197,12618036868861838114889),(1198,1720444885033271358),(1199,29319919527918515213860884),(1200,1540282755446382614),(1201,114860497212369227316109380),(1202,3416421),(1203,108313439240333),(1204,106115020243101),(1205,9408812373322977894601),(1206,3383639),(1207,14093884498192760234015),(1208,3416445),(1209,37782916796576829731733536),(1210,37783433354953239219109968),(1211,38388006945224996063715360),(1212,2150128559605231334346751075393563),(1213,1540282755446104086),(1214,12544348973408069525524),(1215,12544348967910376710164),(1216,3383679),(1217,1720444884026351671),(1218,1715941285204574270),(1219,38388006873161902319960095),(1220,83021986971678),(1221,37178048044889095121666070),(1222,7969952822025367224453),(1223,968391031363379333),(1224,119305065365576),(1225,119305065463880),(1226,977380080823631924),(1227,1013427027301343380),(1228,990910679573217461),(1229,37783396443444093938540564),(1230,1035945575865442471),(1231,3121473),(1232,314470321470415540720478142508),(1233,1540298698364862486),(1234,38387453493361538668937248),(1235,1544781406935744532),(1236,972894631594852485),(1237,1720444885033402462),(1238,119303454769224),(1239,2941271),(1240,981897982156111924),(1241,3416405),(1242,2892117),(1243,977386677893398592),(1244,12654903335411828523040),(1245,29319845709414273399390228),(1246,29319919527919614859722784),(1247,9076838540038265970854),(1248,3514721),(1249,3449173),(1250,115465033918161135642271766),(1251,959382732328190084),(1252,8302007727800893153481),(1253,977386678698704960),(1254,1720444885033402430),(1255,963869836059918422),(1256,140203236311206),(1257,119302649348150),(1258,14093884496543291547703),(1259,14093884498192558989367),(1260,81919253839900),(1261,135802303979668),(1262,139102583193686),(1263,117110606307506),(1264,99516339634312),(1265,54708505568571483497242653),(1266,900801844728102964),(1267,81919253856308),(1268,1116974629257904180),(1269,262470492037476332793191841836),(1271,119311306784854),(1272,12617949331),(1273,117110606307475),(1274,968384434159108228),(1275,963863238788849750),(1276,7822230220958086635652),(1277,12987070831176427577376),(1279,16711122998),(1280,972890232944377992),(1281,119310501478486),(1282,119305065381960),(1283,29319845718422571293335581),(1284,7969952819276588228755),(1285,3514709),(1286,106114214822024),(1287,1031430429688012936),(1288,3449209),(1289,136903760986196),(1290,2941285),(1291,1720444883154198590),(1292,995412629462950021),(1293,22885113960),(1294,136903425753172),(1295,96218610172040),(1296,118207634505758),(1297,118758598549637),(1298,106114214838408),(1299,4686036011203080978492),(1300,14020097521897922011165),(1301,9076816019291618558130),(1302,16711999704),(1305,136903425425472),(1306,106115489980583),(1307,118757793005701),(1308,572010483352510495),(1309,16711999701),(1310,136905708183753),(1311,136904701550793),(1312,136897519689781),(1313,274854729019115366590001463342),(1314,3449175),(1315,38388006850641155605127190),(1316,257520848017045989605989679112),(1317,1116979029250982008),(1318,1711498158918287452),(1319,136902687924372),(1322,1878069772278267964),(1323,1589839396126556220),(1324,37783433305410893599178784),(1327,1035953266741813302),(1328,792726454156796037),(1329,136347495440437),(1330,1031448571629871240),(1331,240188176051521727690019340305),(1333,1724931989905834064),(1334,38388006895682650443800607),(1336,3514711),(1337,103366241001619),(1338,16711999713),(1339,12544222866021097578525),(1340,1711437685778513980),(1341,8412616123095850721344),(1342,1540282755446382662),(1343,37783433305411993916112928),(1344,38386973855493775927328800),(1345,140204578291884),(1346,12544240884268099321929),(1349,114860497212360430753120276),(1350,1026930671908069430),(1351,262463237744553761983627837444),(1352,1531305793096949828),(1353,3547447),(1358,881516070503235676836121051156),(1361,110512731136164),(1364,1711436584052219964),(1365,136901278285876),(1366,138555176222784),(1367,29319587432472643843104788),(1369,99517749108884),(1370,9076770979996205965462),(1372,1720444882952634419),(1373,841875394796636959252603879444),(1375,12986944728738130296861),(1376,9408947493956786569375),(1378,12618144956902162473030),(1379,702614874425565238),(1380,9298059812248247607377),(1381,1031448573777313925),(1382,968384432145875092),(1384,29319919505397767626555414),(1385,29319661219450038192955414),(1386,1031427680908943508),(1387,63475173286816934754680979),(1388,138546787590209),(1389,116553870221365),(1390,136901278269492),(1391,16712122581),(1393,16711999703),(1395,139646432976949),(1396,8117553784115361456276),(1397,16712122569),(1398,138555176222773),(1399,139654687866944),(1400,38388006954232195318456352),(1401,37783433305411991298629661),(1404,257522661627167870579594543126),(1405,14093884489946423287870),(1406,138550545711225),(1408,14496882823),(1409,309514329740872988338164072470),(1410,14093884498192089145375),(1411,118760745967749),(1412,15385039471619370270793),(1413,1040457421158785193),(1418,841874186793267153695102640210),(1419,4686036011203080994878),(1421,972894631594852533),(1422,124807187701924),(1424,124806717800596),(1425,118211795779765),(1426,38388006873161902185701407),(1428,7674638255618496987271),(1429,38388006873161902521286687),(1430,14020088513048594579485),(1431,14020088505352013185053),(1432,105561236963381),(1433,8523368657784919343254),(1436,15385147560759206117436),(1437,117658348609669),(1438,38388006850642804872568861),(1440,314474552120375782775898505247),(1441,8117414159882394960005),(1442,959366236768223379),(1443,13208332683068834390054),(1445,1013428676904665224),(1446,105565196853312),(1448,7969952822021810364549),(1449,14093884498192089227295),(1450,1134992872366907446),(1451,9298059818841827450941),(1452,1134993975838171159),(1453,9298185943824139460677),(1454,7896021713497137275014),(1455,125909249401001),(1456,1040442026653720711),(1457,8412616116501197168692),(1458,9298185943824139755625),(1459,13134824931601100324932),(1461,1032498818955718821412696924228),(1462,85770027573276),(1463,106115489988671),(1464,12986944727639021322271),(1465,38388006895683750760792096),(1466,4685909893919564873760),(1467,1531277205727518788),(1468,12987079838376621506589),(1469,12987079838376621940768),(1470,12986944727088862855199),(1471,140200618229824),(1474,8117540287063797440669),(1475,9150589481488032718968),(1476,9408843892471847182400),(1477,7674638254518985359493),(1478,92918800089233),(1479,12987070831177568362525),(1480,115758115495227372037423126),(1481,657599221734514741),(1482,7969961827575153287318),(1483,1711436584052031547),(1485,125907236135081),(1486,1720444884831576111),(1489,1040453574143418569),(1490,36573843403010711197311005),(1493,64080595611985658938466468),(1494,869298644079050780),(1497,8322023478),(1504,8456732736),(1505,1148544913740849353),(1506,13208337187768912502791),(1507,99135754568059523376398344),(1508,108312969494662),(1510,38388007003775639711367199),(1512,139646433435701),(1514,1144020420103487504),(1517,117111478624404),(1519,1585381974309847132),(1520,269902968788186869195566759980),(1524,8523368657784785150088),(1525,1117012568382709880),(1526,68916741670855888258367620),(1527,1040455773166313607),(1529,9372080983420290474079),(1532,38388006895683750760775712),(1533,38388006895682649101434911),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1537,1121517267924459677),(1538,12987070831177568526368),(1539,69218124462923470450450568),(1540,1071983719337238694),(1541,1134960438653132854),(1544,68916741666347340694356100),(1546,972891882211819653),(1547,9076798003793396162695),(1549,29319919527918515347783700),(1551,1148538315999994054),(1553,14020088513049064284205),(1555,792729753027149959),(1556,106390084249006641368277023),(1558,4219216619733235869011128433573952),(1560,936845489248256133),(1561,117111478452360),(1562,12986944728737324982289),(1563,881501563393400308432514744324),(1564,28253823080),(1566,4464580493531580956704),(1567,1697910392141611040),(1568,74961665921338909268279441),(1571,67102983763327300746215558),(1573,120960574890117),(1574,13134550211474074664996),(1575,4464580493531446640672),(1576,118760746164357),(1577,206716307038281),(1578,31133566520765789206003734),(1579,37783433305411992103944221),(1580,4686035998005518393373),(1581,37782510954696409440813088),(1582,1540340480276619286),(1583,12987079838376688615455),(1584,1724948484660625468),(1585,4686035996358868451388),(1586,38388006895683748747452445),(1587,1711437685778645052),(1589,1860038328989687830),(1590,124826276897696021939372087),(1591,963883583378350217),(1592,950370032092782724),(1594,118760477458565),(1595,118761551528117),(1596,1035945575865442455),(1597,118757927223431),(1598,118757927297159),(1599,16711876823),(1600,107598235323386772274618404),(1601,36573843403010710727557149),(1603,1135012667536121911),(1605,1035937876733272169),(1607,14496727175),(1610,116010624778388),(1611,1315079681447600149),(1613,99135939067026007887781958),(1614,123709353427077),(1615,106692389603476584318779447),(1616,103366241058949),(1618,8117414155483945795731),(1619,136903493329060),(1620,14093884498193632993367),(1621,15385134050510213890067),(1623,92919269867653),(1624,123153423269941),(1628,21104030009139818081447655068085469228),(1629,12483698857),(1630,118208171507848),(1632,314474552969101674194794111049),(1634,12987079838376689066064),(1636,309521886043794948981476966473),(1637,124826276812127629019258942),(1639,12544240880419607224340),(1640,54708505568571484302647369),(1641,14093884496543895789647),(1642,12618144960200965808201),(1643,12986944723789992796192),(1644,14905541226988472623148),(1646,123153423269953),(1647,936859235224002702),(1650,12986944728738130272273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a223dc38d0925 0x3b44cb449386ca 0x114c073846e8a23 0x11bc01489c68acb) (w 0x140c2888c8f0252 0xf441ed85128a07 0x20362908bf88a23 0x23e647c83870015)) (q (w 0x11ba4cbc1e10369 0x117426a84ed13b2 0x190c4ea88709353 0x23ac63089d6938f) (w 0x8c6118809e91d7 0x4a44eac06b007d 0x27f6030885093db 0x28be089810d0f35))) (q (q (w 0xc5a518c9c10eed 0x1ed43bc87730746 0x298218bc5730f5e 0x1a6c44443a384aa) (w 0x294e28b8a7e94a3 0x296e27284451835 0x139452bca570abd 0x298642a811e94bb)) (q (w 0x1f72534c26d0191 0x177c20b47dd8c6e 0x167e2cf888a882f 0xe7660f8c170739) (w 0x8c2537c89310e5 0x443d42318846 0x108e25284af10fa 0x29ba543c40d0245)))) (q (q (q (w 0xddc0524a898d2a 0x8de11b86f486ef 0x22344e3c521138d 0x252254acadd0c5a) (w 0x201401f49499436 0x2b745448888900b 0x153c4d84a1b8cae 0x24c05545498a92)) (q (w 0x44409340ab8486 0x1d603a803e8a9f 0x1e6a036c06d18e1 0x109c2af4a8981c2) (w 0xf344d54a978a4a 0xa9c4b889810cb6 0x2c5c51387a10f3e 0xb5a153c6430c7a))) (q (q (w 0xf360308257184e 0x22ac580858b0845 0x12c0e28a5110fe 0x1c9c21280048847) (w 0x954056896d0ef2 0x18f43e6879f0f52 0x1f842c5888b1082 0x127c259899510fa)) (q (w 0x340a680fd08ba 0x7144418047000e 0x47c2118a5110e2 0x36580804b00c2) (w 0x301c44687451021 0x21540f482570d12 0x286c254888b10fa 0xdda07ec9d914a2))))) (q (q (q (q (w 0x11a42d38449088e 0x1e844d9872908c6 0x7a631e879f0ef2 0x13941bbc6951115) (w 0x3f443c858b03d2 0x2c0408f80cb13b2 0xdc44287ef05ae 0x12c0e081b700c2)) (q (w 0x294443881c51106 0x2f6a006c00d0846 0x232207ec87b13b2 0xe5c599400d801a) (w 0x256c39a872c83d3 0x48a211c5210bd2 0x2d42394c79b01c2 0x113c394873581e2))) (q (q (w 0x27545174729893e 0xfa394c9fd0e52 0x3c4094485580e2 0x232624f8729145e) (w 0x1e6a4fec25b015d 0x214443980f1001a 0x127c44986d3024a 0x482449c8c90e52)) (q (w 0x2aac444412193b2 0x11740904a2f9126 0x2b7447588708243 0x26a45178121029a) (w 0x1a64439851710fe 0x22245288add0516 0x127c39488c91126 0x50408a4121889e)))) (q (q (q (w 0x221c16b8168829b 0x109c29341698486 0x8b6116809e8487 0xdaa145c6430fed) (w 0x1fe2016c02d07fe 0x1bea1b5c87901d6 0xaea100c2af0402 0x64462b42bb8b32)) (q (w 0xf4420a88f287ff 0x149e12085410aa6 0xd542258bc50845 0xd3c2c3895b0906) (w 0x1f044b28a450efa 0xde42b985210f7e 0x622c3c5b91982 0xec225842306aa))) (q (q (w 0x256c1de8483069e 0xde42c385b9168e 0x29143df89650a42 0x15cc3e0877d0e46) (w 0xee03881808033 0x120c23e86150379 0x28aa0c0c77912da 0x116432941bd88b2)) (q (w 0x24340b8891c86ab 0x111c26e87048847 0x11f6259856e88b3 0x15be1a283430789) (w 0x161e1af84390791 0x15561e883d50aa9 0x21642d781c305d9 0x69c105824515aa)))))) (q (q (q (q (q (w 0x43c3e546538aee 0x1af41f58c9a8df7 0x1c9c3d089710526 0x26aa149c63d0f52) (w 0x29e2394c95d0436 0x9b40a6477d933e 0x1cae170872a829b 0x11ea3e5c4ad1391)) (q (w 0x170c38b447b8942 0x1fde079893e8e2f 0x1c62380c3750e01 0x7842a9471986a2) (w 0xc5e2dc83168aa7 0x221e47e85bb1285 0x224e43881a711bd 0xfc4558c5102e5))) (q (q (w 0xc4442c48ab8972 0x15dc329820b0bea 0x224c2dd889f10b3 0x117443888df112a) (w 0x224e19182a1053e 0x72a366c6cd0add 0x1a1c45440a38146 0x22ac3f88813167a)) (q (w 0xa7c453887106a6 0x5c401f88930542 0x16dc41148938002 0x16dc49c48ab904a) (w 0x224c5a648c99286 0x16ec42c88b891d7 0x1b3242cc1a7115e 0x75c10f80a305e6)))) (q (q (q (w 0x216403b84b903b6 0x1202051c751034e 0x118439c896d0986 0xee41a987f309e6) (w 0x22bc4e5834b06e6 0x22dc2de815d0212 0x156446088eb0146 0x11140b8800108ba)) (q (w 0x2e6a051c893007e 0x227a084c1a31756 0x28a0aec8950b76 0x2344a840a38d3e) (w 0x15dc24381a7083e 0xbce1b08416843f 0xc2a1a9c3b11355 0xc2e2bb8b0b034e))) (q (q (w 0x1644014860303b5 0x2c2c0d3830b0ca6 0x30e2185c21f0aee 0xd8442543b18b7a) (w 0xd8623d87dd0cca 0x195220bc42919ad 0x26cc230801f0536 0x301460d85430ebe)) (q (w 0x161200fc4e5088a 0x28c459447b83e2 0x1c5a261c8bf1162 0x157c4d0821b0816) (w 0x1f5a205cb171356 0xd9c2c94585831e 0x18dc2bb89be8c07 0x243c051891e8ca7))))) (q (q (q (q (w 0x199625784a50cab 0x1b3622289a70eb1 0xed2425c445199d 0x259454e485996b6) (w 0x20ec32a48939366 0x199403b82ff108a 0x23ae56c88c08cab 0x23ce34c80a312a5)) (q (w 0x76c47e82050785 0x1c421283a713fa 0x63c3af87e5198a 0x32c3528c1b1366) (w 0x25841b980ff0336 0x111422e8477158a 0x254c4ab85210002 0x139c350886d04ae))) (q (q (w 0x816479892d1012 0x1f942d181a50745 0x6240c7819b1056 0x1a9455f888b0196) (w 0x25b44d9875d14ee 0x11dc40482050e8e 0x255c290844508ba 0x23cc350886d125a)) (q (w 0xe8e0448afc840b 0x2b540db871f16c9 0x222c55c82e30532 0x20ac453829d061e) (w 0x11dc0cd80ff0746 0x21b4290800108ba 0x1d3c54986a1040a 0x254c4ab8a710f86)))) (q (q (q (w 0x2bf21d1c8f3125a 0x8144a983a301d6 0x2d6460388c88747 0x1da40ec81c5079a) (w 0x32bc0cd80dd05fe 0x8141d1896101fe 0x1484350886d04ae 0x24b422e847712ae)) (q (w 0x8164a9800111e6 0xe8e4538c8712a5 0xe8a1e6c1a903b5 0x81610283a38d12) (w 0x23cc49685210165 0x179c57d40b3840a 0xdcc4e885b112ae 0x24b44b6898114fa))) (q (q (w 0x23f2059c0b311e6 0x3ac55d45a3897a 0x41c57c46a58196 0xf7440448c98702) (w 0x23cc49680cb01d6 0x24fe576820487bb 0x1d7c56283a70ac1 0x148439c89b312da)) (q (w 0xeac4dc8ac48ac3 0x11142b08461074a 0x1a6c10245618a42 0x1d74059894292a3) (w 0x64c2b381cd0b72 0x1f9456482851272 0x23f406f826b0ea2 0xc0c03b82ff00e2))))))) (q (q (q (q (q (q (w 0x2544460894b002e 0x2b7434089570a42 0x24b4102893f10da 0x255a059c8a711e6) (w 0x24fc56e868107ba 0xf764a888c1040a 0x23f425e81971821 0x6944a189390b72)) (q (w 0x18e450f88e5034e 0x15842d18124832f 0x139c0c8854301fe 0xf740cb83111012) (w 0x1a044ab85210166 0x2b7400b89511182 0x24b4102886d127e 0x252c22e844511e6))) (q (q (w 0x199409140b388ee 0x44c0868768832f 0x114427c872e840b 0x21b432a812887bb) (w 0x24b434c84af12a6 0x211417f456181e6 0x21b40798bdb0252 0x12d414f89528b47)) (q (w 0x8bc43645a38b46 0x15842ac85a31182 0xc2c4434561914e 0xfc22d1c56116ca) (w 0x30540ed83f18c0e 0xe341eb460787ae 0x8140d28b210c0e 0x247c2548acd0226)))) (q (q (q (w 0x1dc2b0890f0166 0x10941a5895e8c0f 0x24b41e383c509ce 0x202406580771696) (w 0xe3c248851701d6 0x81425480df0ed2 0x243c059891f01de 0x4a2303c6070ac2)) (q (w 0x2cc48f883b05fe 0x2f0231cc561121e 0x216232ac8eb0646 0x1c417f8ac90ea2) (w 0x181c47e85a300a6 0x2afa332c561121e 0x2fcc4758bad0312 0x199408f81111056))) (q (q (w 0x18f43d487271382 0x2cc48f86550cd6 0x181c2d18561121e 0xa2431c84a5125a) (w 0x158448780b3123e 0x47c26886648c73 0x247c10286070b46 0x6942b0890f0166)) (q (w 0x65c49644d18c72 0x18e40d2820509a2 0x158448780b3123e 0x65c2fe8952832f) (w 0x158448780b3123e 0x49c25583a2832f 0x37c17f80ef040a 0x243c059891f032e))))) (q (q (q (q (w 0x112405243a38ac2 0x11a454b84d1888e 0x1ea44d989c10d4a 0xe8c4ab863d0f42) (w 0x24b44a984e70b46 0xdc09384a50956 0x202410282ff0ed2 0x32c07580ef01be)) (q (w 0x252c30388fd032e 0x158448780b3123e 0x11a42688462832f 0x44c25487f4840b) (w 0x65e0cb886c85ff 0xe8e26e84ef0861 0x319a218c0ed0251 0x25c44b285d503ee))) (q (q (w 0x289c0a882a683ef 0x284426c84c70ac6 0x54629087a91382 0x552153c5210e51) (w 0x1fbc42e84a905fe 0x33220aac8790312 0x2f1a263c5d309de 0x94c12344d186ea)) (q (w 0x63429481ac848f 0x143226ec30704a7 0x293a1e8c3d107b6 0x21cc19383730e6e) (w 0x21ec56e863b14a2 0x1a6443f8c7f10fa 0x119226bc57b09ae 0x16ac33e8811081a)))) (q (q (q (w 0x135c4408aeb10e2 0x139431d8a5110e6 0x111434c887f15ba 0x119663f887d10f6) (w 0x1dc232845d01f9 0x271a07ec87910a2 0x221451d88830032 0x29444398add10ea)) (q (w 0x31fc43e80fd0c76 0x2aac43d869910fe 0x260454a86408033 0x13942228a850e72) (w 0x29444398add0032 0x31fc43e80fd0c76 0x66440869910fe 0x21cc56e83270939))) (q (q (w 0x1a6443f863b14a2 0x31fc43e8a2d115a 0x204207ec0fd0742 0x11c41298369150e) (w 0x187432183031352 0x1a04320888d10e2 0x6407e887b13b2 0x21cc56e869910fe)) (q (w 0x127200cc63b14a2 0x21cc1658191101a 0x64276863b14a2 0x21fc63f887d15ba) (w 0x101c43840198d32 0x1a6443f8add10f2 0x12ac43e84b510f6 0x105a07ecaab0032)))))) (q (q (q (q (q (w 0x3f2129c5a50ebe 0x172200cc019097a 0x109c2b340fd863e 0x22041a58b9a86d3) (w 0xfa232c33308d2 0x2e3401f449d84b2 0x157c1f5865a89af 0x11f454443eb89d2)) (q (w 0x10fc02f433d867a 0x1bc1e6405f84b6 0xf36511840c84b7 0x2a4c522897b0531) (w 0xc3c23ec7c50f82 0x3fc1e6881112de 0x1c7c19e81db036e 0x95c5b0899500ee))) (q (q (w 0xe84438829f10e6 0x644448a1b1116 0x48443e852108ba 0x265a19ec85110fe) (w 0x16a40e5836506c6 0x95c006871f03b6 0x1dc22e83a1132a 0xa7c4398851067a)) (q (w 0x6444488710242 0x95c12d840c867b 0x32c2c0819b1102 0x1ce435e846308c2) (w 0x111423b84e50f5e 0x21cc3a288110002 0xa7c428833d10f6 0x21c443f8a1b1116)))) (q (q (q (w 0x148463680191112 0x21ec3218871088a 0x286c445887f067a 0x6b40c5815484b7) (w 0x153c408830f0a52 0x214443880770952 0x21ec27286430742 0x286c445887f067a)) (q (w 0xbda0aac25b10fa 0x26c408482b10276 0x2ffc28b83e502fe 0x221438b86f31356) (w 0xcdc0aa887f10ea 0x214434a888b04ae 0x2224438829f10e6 0x177c30641098032))) (q (q (w 0x15244d5843b0bce 0x5ec0bf809d0a2e 0x7bc29881e70562 0x26044e08a970212) (w 0x190c32f87af0f6e 0xcdc34a82bf1116 0x95c31b87dd0aee 0x21fc5b1858b0b76)) (q (w 0x34090815510f2 0xc3418482f910a2 0x21cc18788110222 0x644448871053e) (w 0xcdc34a859e8213 0x214400c888904ae 0x21cc17c81090277 0x644448871053e))))) (q (q (q (q (w 0x21c414f81ce8213 0x73e00c888902f7 0xed41a58b9b0df9 0x2e3402987cd085a) (w 0xc4c23280cb023e 0x73c4b788110222 0x26cc4c087270276 0x18f43d0879f0f52)) (q (w 0x55443c887f10a2 0xa7c439812110f6 0x4ee00c888910e2 0x2e6c01683310419) (w 0x73e12b85e10346 0x109421681e30f99 0x20440f38a6d013e 0x21c40e783130a62))) (q (q (w 0x340aa887910fe 0x2ce204fc57710a2 0x29b43df83ab0bc6 0xbc4fc41cf92de) (w 0x1c45c682d703b6 0x5fc2d7874d0386 0x19bc28b85e70306 0x197c3d7898112ba)) (q (w 0x20440888337057e 0x21fc321809f039e 0x424090887b10f2 0x21c414f887304ae) (w 0x15dc3ee863710a2 0x55409d8b630b16 0x21cc1bb80191112 0x21c400c8889053e)))) (q (q (q (w 0x21ec272817a813f 0x2224090887f013e 0xa5c251409f8032 0x33142768a608213) (w 0x214439384d100a6 0x290c1ba848301fe 0xfac14f81510212 0x1ea44e087a112e2)) (q (w 0xc344c08ca90c86 0x21e44428875162e 0x18f43cf896d02aa 0x14843f0888b10e2) (w 0x222443f809f10fa 0x42452184270032 0x26044e083eb1952 0x1ea40a8830d12e2))) (q (q (w 0x18f458b87a10f3e 0x148443c8875110a 0x222c438829f0c86 0x21f400c88890fc2) (w 0x42643f8155013e 0x486522828f0905 0x290c30684d91499 0x1ed43e08ca90bce)) (q (w 0x190c290830d0242 0x3fc070811e8277 0x17403884830f36 0x4ec4ae87c1148a) (w 0x10a421383a70f9a 0x21d44428425085a 0xa7c43982570a42 0x21ec5b187070b76)))))))) (q (q (q (q (q (q (q (w 0x21f43f0888b080e 0x21e443f8871013e 0x2224084858b10a2 0x120a09dc1550032) (w 0x1cc20bdc3af0e82 0x7b20e7c28d08f2 0x83c08d861f04de 0x6dc0df8a250b66)) (q (w 0x1ba40e7897b0532 0xdd41bd83410df2 0x11bc1a5817b06e6 0x38422984730fde) (w 0x1e6c26a84d909da 0x270400683eb198a 0x2a4c4b88a450e46 0x1f143df87c10f86))) (q (q (w 0x148443a888512ba 0x16f414f88730c86 0x15dc5af87070b76 0x4245b188510b16) (w 0x21e4438840710f6 0x6444487e11116 0x21fc0aa809f10fa 0x36c010417b8276)) (q (w 0x7e40fe86c50d5e 0xc35983cf09da 0x27041f5865f0cba 0x1efc3e1898112e2) (w 0x190c4388875110a 0x13a42eb89748043 0x846548a430e2e 0x190c2908875110a)))) (q (q (q (w 0x86438830d0612 0x13642258c9f0abd 0xafc3cd80b10042 0x190c290890b001a) (w 0x16ec14f887304ae 0x162c2bb8b5f0e0e 0x101c43d8b6310a2 0x6444487e11116)) (q (w 0xc3c408813b10fe 0xdec1ba887102f6 0xea41d2809f10fa 0x360aa88790212) (w 0x95c485855305ad 0x13b452187ef080a 0x33141f58ca909b2 0x4843da87610f82))) (q (q (w 0xc3c1868811001a 0x15dc5af813b02f6 0x4245b1858b0b76 0x222c321829f10e6) (w 0x27c43e87e10a42 0x21d4442815510f2 0x64444887f10e2 0x1a24537400d90a2)) (q (w 0x64444800d111a 0x645378888801b 0x122006c00d0d3e 0x16dc48b4019883a) (w 0xafc16a8a270d96 0x77c38182a28043 0x7ec162821b061e 0x25dc5788a7f035a))))) (q (q (q (q (w 0x248432189190312 0x126427881f09ca 0x1ff40758a350621 0x924010890b0092) (w 0x33444778077144a 0x248412b832304e2 0x139434d891d0d12 0x1a540cb822f1202)) (q (w 0x76a010c69f1226 0x24543a881a713ee 0x32010c2570042 0x107c00640499062) (w 0x2c6172800c813f 0x121a06dc057032d 0xc2415641098aee 0x243a090c64b04c6))) (q (q (w 0x5a416f413b89ce 0x13fc574415585ae 0x5ee54b820482d3 0x320dfc11303d1) (w 0x7ac1c241cf8aea 0x29dc3088a5883bf 0x15a43af89b3059e 0x193405941e389ca)) (q (w 0x18c63d41e782e2 0x247c059890e83d3 0x7f6272846283df 0x2a3a12dc52114b5) (w 0xb34161821b007a 0x150c06780d5035a 0x2a04321880d15e2 0x1394222852104b6)))) (q (q (q (w 0x150c30881ac819f 0x4fc4fa40d58a42 0x2b3209fc64f0a8e 0x283a10dc0df021a) (w 0x984655426380ee 0x9be20085e484c3 0xa5e3fe80a30ff5 0x2572151c2cf1291)) (q (w 0x5bc22c42ad8a52 0x17342b183eb0816 0x26043218529162e 0x7ec3d489c10f3e) (w 0x18f43d089710d7a 0x36c0f7416f89ca 0xfac20540db923e 0x5444b889811382))) (q (q (w 0xb143d0879f0f52 0x190c513863d05a2 0x12ec513415189da 0x13b43fd41fb962e) (w 0x941ec42c589ca 0xb7e46e8912859b 0x226217bc4e91971 0x29d444d43099952)) (q (w 0x2b8c3df8308861b 0x69c00682c71672 0x223c2c785910696 0x654454869b0c02) (w 0x30c2f3868d114e 0x12d444b8577061a 0x42061c853145a 0x6a401f419586aa)))))) (q (q (q (q (q (w 0xc2634c892c8353 0x226219ec1711225 0x2b7c25588970116 0x2fec0cb408b9142) (w 0xffa172c2bf05ca 0xa2a1a0c4ed1316 0x2914241428b831e 0x29543a343558f82)) (q (w 0x1114290802286cb 0x8c1d383268047 0x17f432088990116 0x8e56f889709ca) (w 0xd6c011869b111d 0x30c44e830d0c5e 0xffc3f8402390a6 0x143a072c0e50117))) (q (q (w 0x22521adc4330872 0xbac44c4377947e 0xbae01188950c5e 0xc9c287835f112d) (w 0xf241e383730712 0x1edc0f580fc86f7 0x1ce4505896d1302 0x190c272844508c2)) (q (w 0x28f444b40fd8a42 0x16641df834b01fa 0xd6c061889d0c5e 0x223c17586811152) (w 0xc3401188950d36 0x11c4229806c870b 0x9407283448713 0xee419388970712)))) (q (q (q (w 0xdec1c28373008a 0x1484321869b111e 0xc3417586811152 0x396011889506b6) (w 0x1d744b6898103bd 0xd5c4ac8425198a 0x111419380fd06e6 0x2274450889709ca)) (q (w 0xf541bb8521112a 0x22a434280e50982 0x223c06185990d02 0xbac18680230d36) (w 0xe4c2d8402393fe 0x37c5c640c38be6 0x76c0d285cb0ed6 0x1f9c12c807100ba))) (q (q (w 0x20b44d9875f098a 0x230c49d867d150a 0x8c35c869b0616 0x23fc222817108ba) (w 0x1763398921097a 0x8c02e848d0019 0x2ca02ec62f0c82 0x21ba072c17112fa)) (q (w 0xa6c011405d80ba 0x77e0e1859481fb 0x3202ecae300b9 0x28ec48842eb81fa) (w 0xc36340805d80ba 0xd5e26c864514ad 0xc440f085f50a4d 0x14841ff89d90ff6))))) (q (q (q (q (w 0x195c340805d0c86 0x26441d08a1308ee 0x724481863b145a 0xc2c31780fd001a) (w 0x28b44c883a10cae 0x2b7c31d80fd001a 0x28ec50e41c98c5e 0x18bc56f8a330392)) (q (w 0x106c15483d88393 0x70c2a9854108be 0x1ffc07583fd04ca 0x18bc57584d509e6) (w 0x83c1fe43119042 0x6e4165884d0ffe 0x248c263831102a6 0x2bac4c9830b0e8a))) (q (q (w 0x190c07e800d145a 0x22d4222868100ba 0x18ec53a89271226 0x117401180bd0c5e) (w 0x54e32b869b0392 0xc240b88a751225 0xc320a9c1c902a6 0x72427280230a96)) (q (w 0x101c186430982a6 0xc460e48023061b 0x2d5c07a8a730429 0xb2c188836b1036) (w 0x3f40068309057e 0x28b425e80230cfa 0x11140a984e50cae 0xc3445740f58392)))) (q (q (q (w 0x12f434d802301ea 0x3d60a981c9145a 0x2e3207ec2eb1165 0x76c4e781a51312) (w 0x1c401d8259038a 0x14941b88304842b 0xafc16482c10196 0x94c4dd8b75035a)) (q (w 0x1f6c0c9842d14b2 0xc0c26e8351042a 0xc2c02e89150c86 0x22cc50280fd0d02) (w 0x195c27280f51232 0x117401180bd0c76 0x12f40a9869b0392 0x1a340f74023945a))) (q (q (w 0x8e0e4845d0046 0x14842a5832b003d 0x8a00fc4e5017a 0x240a011c03f15c6) (w 0x4445ca405d867a 0xc3c0c481ac81eb 0xa0c00640fd8a52 0x72632184dc82a7)) (q (w 0x2dac10ac2bf1671 0x644557425389ca 0xb2600583468507 0xbae45982cb0ff9) (w 0xc1645881711165 0x2fbc0eb857116cd 0x3c1644309838a 0x146426d84888593))))))) (q (q (q (q (q (q (w 0x65613681948617 0x227a136c29b1169 0x26041a9430d8536 0x8c44f431192da) (w 0x1444ce8c10867b 0x8c55181d9034a 0x1394230435380ee 0x25fc059435b888a)) (q (w 0x91c618437182e2 0xb8e171800c848f 0x289a1bbcc770019 0x3d20b7c4e502de) (w 0xde40c040f5870e 0x3e607c800c86f7 0x321c2c51f06d1 0x151c1ce40eb81d6))) (q (q (w 0x9ac006438987b6 0xe4e62d89bc84d7 0xe7632284d914fd 0xe962e9842b12e5) (w 0xea63a187b91515 0x13cc1d486d902b5 0x6860d0800c82b7 0x321dac9690019)) (q (w 0xa1400642818502 0xb5616a800c850b 0x32170c2e10019 0xa1c00640f381e6) (w 0xa26144800c850f 0x3206fc0df0019 0x3bc00640e781ce 0x3ee07d800c81df)))) (q (q (q (w 0x320d2c1a50019 0xb6c006426984d2 0xb7616e800c85b7 0x320d3c1a70019) (w 0x9c40d841af835e 0x6d613881b48363 0x3213fc27f0019 0x266400642f185e2)) (q (w 0x926124800c8773 0x321e6ca650019 0x2c6c00642ed85da 0xf6e591800c87ab) (w 0x32200cab30019 0x21a400642038406 0x103658a800c8817 0x3220dcb1d0019))) (q (q (w 0x38c006441f9642 0x10ae5b5800c81c7 0x3221ccb5d0019 0x16d4006443b90ee) (w 0x117e45e800c88b3 0x32230cc510019 0x1c24006446595aa 0x1226397800c88f3)) (q (w 0x32251c6190019 0x234c00643838706 0x131e462800c8977 0x32268cb450019) (w 0x51c00644ef931e 0x14363a8800c828f 0x32287c9db0019 0x329c00643b7876e))))) (q (q (q (q (w 0x8be117800c8a4f 0x322a0c83b0019 0xb640064549906e 0x152e419800c85b3) (w 0x322a9c6310019 0x173c006456199a2 0x15d6507800c8ae3 0x3215ec2bd0019)) (q (w 0xfbc006458b94e6 0x226044800c87df 0x3206bc0d70019 0x4cc0064245848a) (w 0x167e347800c8267 0x1aaa0d9c1b30019 0x13ec00645a384e2 0x16962fb800c89f7))) (q (q (w 0x322d5c9df0019 0x236400645b58e56 0x1736448800c8b93 0x32138c2710f0d) (w 0x1fdc00645cf93c2 0x15962b2800c8baf 0x322f1c9f30019 0x121c006421f843e)) (q (w 0xf761ee800c890f 0x320cbc1970019 0x328400645e5992a 0x17de4f1800c8be7) (w 0x32010c0210019 0xff400640db81b6 0x18064f8800c87fb 0x3210dc21b0019)))) (q (q (q (w 0x98c00646078d62 0xb96172800c84c7 0x32084c1090019 0x2e14006425384a6) (w 0x361a9800c8c33 0xd4e4868023120d 0x180a0bcc1790459 0x13cc151422d8aee)) (q (w 0x226414e80208547 0xa7444c4603807e 0x18c631481528c5f 0xa1a31cc4a117d1) (w 0x522143c26905b6 0x2ac0244149899a 0xb6e20f85928157 0x25aa266c4af0a05))) (q (q (w 0xffa281c44f0936 0xd7449b464b8c22 0x193e22787ca8c9b 0x3a32ac29f116d) (w 0xe3c25084970a7a 0x38423683430226 0x193c22784a11896 0x11b622784a108de)) (q (w 0x13e4008810d092d 0xb3224bc46d0a02 0x10623583c10082 0x113c020898d07b1) (w 0x128429f8395070e 0x10621e849708da 0x2c1a28343077d 0x125c21e8041001e)))))) (q (q (q (q (q (w 0x128423684f90a02 0x7d60fa847a8083 0xb36082852318a9 0x11dc1cac057118d) (w 0x5c405943c1914e 0x11ae30f82848167 0x201a236c2cf1659 0x8442f4297852e)) (q (w 0x11ee0c48c5e8043 0x4a408980ef11c5 0x125e2a0857d024e 0x11c401782070361) (w 0x186c30e85890b1e 0x14344fb83cc805f 0x11c10441b18536 0x75c1008cbb0232))) (q (q (w 0x76c142828107ae 0xa6c28681a713ee 0x284c27281c9103e 0x6c430d86270c82) (w 0x247441389130046 0x47c5058a908363 0x69464089890eee 0x1c412c81db033a)) (q (w 0x94c3af84c50fb6 0x28140e485b906a2 0x2404272829b0c82 0x15cc413891315be) (w 0x80648e8023122e 0x262408781a507ad 0x80431f8023024e 0x247445981b1122a)))) (q (q (q (w 0x10b4533420782da 0x1c447787db06a2 0x2454489820700ee 0x81e45988270362) (w 0x64c175877d0659 0x96412087db07fa 0x4a212cc8b3046a 0x81c3ed80cb00e2)) (q (w 0x7243af881f098a 0x23bc2dc835104a6 0x8c48b845d001a 0x245410082590c7e) (w 0x247445983030362 0x25ba006c8271226 0x131c3d789891302 0x3cc25d85d714f2))) (q (q (w 0x244c00689010b92 0x80431f861f0c3a 0x22cc41381b1122a 0x1394480400d923a) (w 0x1874489800d1352 0x6c448a82010c7e 0xa6c48e88b3104e 0x1a0448e400d9166)) (q (w 0x7262298bec8363 0x3600681b11241 0x226400689dd123d 0x78a006c91d0d36) (w 0x3442f41b1831e 0xbc40758152801b 0x80613586ee83c7 0x4a2103c5eb0019))))) (q (q (q (q (w 0x180c006425981d6 0x22ca1e6c8b305d7 0x1ec2010c2070042 0x105416443d781da) (w 0xd8c2c783c507f2 0x1b422886250966 0xd12036c80507c6 0xefe1e483bf00c6)) (q (w 0xd241e2807704e1 0xd8c1ea83e3068a 0x9c6259806d0926 0x19021e4c60b03b1) (w 0xefc1ea83c9005e 0x13c03683e30926 0xd8c2598063078a 0x21ac38f8398805f))) (q (q (w 0x18c1e2804f005e 0x12cc03683d504e2 0x1c7c386402f86c6 0xf14027806d07aa) (w 0xbc1b184b300c6 0x1dc2d1402f807e 0xf7c1a483c50a26 0xfdc21e802f068a)) (q (w 0xf5c3c98493077e 0xf8c259806d07aa 0x69c01f402f86c6 0x114c22882c880c7) (w 0x9c630d862080db 0x1832073c0e70509 0x95c01f42c98bf2 0x1be037803e86c7)))) (q (q (q (w 0x271212ac255007d 0xefe4c0896d0a42 0x47a1e4c42d101d 0xeb202dc05b0226) (w 0x2ca1a6c34d0852 0xdc10243d5967a 0x7960f2820487af 0x313200fc01f0165)) (q (w 0x6ac48e43e3833a 0x1f1c49941ab91f6 0x13ec47343f791ee 0x180c48e43f9807e) (w 0x1056058815287fb 0x19a2250c1a50511 0x69401f44038806 0xfa27cc5f30977))) (q (q (w 0x101c059450197de 0x68e0d1803e880f 0xfa012c0250e75 0x106a29ec57716be) (w 0x16e4423453f857e 0x163e60588968b13 0x8c4a984e506a5 0x4ec40445a38b32)) (q (w 0x2b1c44b413b858a 0x24440b889208b93 0x17e60c785688be7 0x180e4d9897112c5) (w 0x226c44b80a31131 0xfee25283fa8c43 0x19c231fc63b0019 0x8bc01f464f9722))))))))) (q (q (q (q (q (q (q (q (w 0xb540a484a28ccb 0x51c23c834305c6 0x3cc24f851507b6 0x127c0798c8e8293) (w 0x1cd441e866488f3 0x127c22784790292 0xfa0a4c2eb01e6 0x3bc094447983b6)) (q (w 0x19a4302803e8cd3 0x128401f46698012 0x13da337c0ef0162 0x248c16c85f709aa) (w 0xc8c14484a1035e 0x8f40ed44a181de 0x248c01f81af00d6 0xb8c02487ff0bee))) (q (q (w 0x24ac33781970942 0x240c33489ad0956 0xfa0d7c14905d6 0xbac07781af07f6) (w 0xfc10f8752835f 0x87e2dd85bd0f1e 0x16f401f843b1245 0xfee1718288847b)) (q (w 0x6bc34f86010f31 0x13cc513827c8943 0xafc17184f78ffe 0x15044d6823d0942) (w 0x37c1358415032e 0x6bc34f89030f32 0xfa11ec14905d6 0x12ac2a044158342)))) (q (q (q (w 0x1a7c3cc823d1256 0xfa0d7c2eb035e 0x1286093823d80c2 0x248a334c1c5007d) (w 0x19be2de803f09f6 0x54a339c0631245 0x8f408f46858c4e 0x248c1a883088d1f)) (q (w 0x259411e803f09f6 0x23c4337863d0f42 0x240c34d82ff1256 0xfc03081d28613) (w 0xc24024827f038e 0x65a0e3c1130d1e 0xafc05882e309ee 0x74c1b1833683a7))) (q (q (w 0x23c40e389250b76 0x240c34d892b05fe 0xa041a883e2838f 0x27e04f82691246) (w 0x25740e9c695032d 0x126428b8675125e 0x154c4248629009e 0x27c0f681a10b6a)) (q (w 0x1e843cf89651302 0x23c408980610c7a 0x1a6c49582f905fe 0x714512409f807e) (w 0x27c492803f00c2 0xbfc478866f038e 0x27e481869b1256 0x47c06588930ce5))))) (q (q (q (q (w 0xfa184c19d047a 0x18f43d0830903a2 0x71c089809f0442 0x24ac17f88f10cde) (w 0x5240d789030d36 0x1e9401f409f85d6 0x27c024832f044e 0x6bc0a482eb038e)) (q (w 0x27c25284a0813f 0x27e17581af0226 0x52640e896f1221 0x6be3f3896f0f91) (w 0xa120e3c0eb07f5 0x204a0e8c0df04d6 0x23fa110c8a902de 0x11ea113c81b02de))) (q (q (w 0x24ec400882309ce 0x206c23d87f88613 0x6944fa8c10865f 0x12a403b8a0d0aea) (w 0x2a1447f421b8436 0xf8e3d1893b1222 0xf8a1fdc1a51419 0x283401f43e3944e)) (q (w 0xcbe19788fe88f7 0x225a184c2d90611 0x242c19783090292 0x26044e083e3057e) (w 0x1e843cf87a91366 0x69c0a4c2c50c7a 0x86c12b847b0342 0x1a241758559045e)))) (q (q (q (w 0x1fe2184c09f007e 0x242c46d80fd054a 0x23432188df05aa 0x7640d3832111ae) (w 0xb14184824903b6 0xbac10d82570d12 0x27c2ac803f045e 0x1d4c16c875a854b)) (q (w 0x43408985cd0eaa 0x71c232811f06de 0xfec15280eb05c6 0x27c2ac822f0436) (w 0xa960e982eb007e 0xad40a485310641 0xa2434283370342 0x8bc10d82570a1e))) (q (q (w 0x37c21d84a30ab2 0x236c17288d68613 0x95c18482e10292 0x10ec2ac822f0436) (w 0x87c0b742e581be 0x1dac3ad87551032 0x9ac1da82e482df 0x8bc10d80bd02de)) (q (w 0xfc152806b00c2 0x27c2ac868905d6 0x3ac04442e5832e 0x16f421683ee8113) (w 0x260c03e86f4865f 0x1f5c52183cf02b2 0x260419788f70ff2 0x1ebc204851b0db2)))))) (q (q (q (q (q (w 0x296453f83e50f72 0x30c32185570cbe 0x166431b808d03be 0x83c46f832111ae) (w 0xafc17080490292 0x534184812b0286 0x95c05e84a30876 0x1564038822f0436)) (q (w 0x2102046c089032e 0x4c3aa879d043e 0x30c06f808c8187 0x86c34482e50112) (w 0xbac04f8559045e 0xa94038806b00c2 0xfba046c197007e 0x1fe2095c801031e))) (q (q (w 0x239c09582d90b0a 0x10ec18482e10292 0x95c04480c301be 0x1842ac822f0436) (w 0x23b2061c07100d6 0x62c411412b844e 0x50e1108719035e 0x50c4888bcd1039)) (q (w 0x1e843cf89810256 0x14c417c83210c7a 0x1a1419b819d0342 0xb8c0e3813d0a1e) (w 0xfd406f84a30876 0x65c04680c302de 0x8bc10d8257017a 0x1c403580610ab2)))) (q (q (q (w 0x27c01f8689054a 0x2f32046c69505d6 0xfe440e833705f2 0x139417180891222) (w 0x23434a81970276 0x8bc17582570436 0x1a2404f8559007e 0x23b427387f8811b)) (q (w 0x16c11880ac8187 0x10b43f1860d00e2 0x180c53685d1084a 0x25bc1a884e50f7e) (w 0x20a449b8197114a 0xb8c04484650d2a 0x23ec486825701d6 0x1564117821b0d36))) (q (q (w 0x139c07e88a480b7 0xa2408e824880e3 0x1c4414890b0342 0x1564117890d0c86) (w 0x1f8c21685f88113 0x270c19980cb171a 0x1ad432f875f0f6a 0x139c1a88089057e)) (q (w 0x1564117890d0c86 0x69c2be81da8113 0x22424b412b8a1a 0x190c03888290222) (w 0x74c2ac822f121a 0x16c403812b126e 0x86c34d895511f6 0x8bc04682eb04ae))))) (q (q (q (q (w 0x26ea02dc09f0ab2 0x238a038c351085a 0xfa044c10d0226 0x70c01f405b80b6) (w 0x16e42808940811b 0x1a2402d409f8e32 0x114318849480b7 0x65a095c113024a)) (q (w 0x18d409541438cf6 0x27c3af412b801a 0x6740a184e51852 0x11941448685126e) (w 0x145c2a88829007e 0x11408f409f917e 0x44c0a986290932 0x14ec2b140458c6a))) (q (q (w 0x27c0224149882e 0x1294495849f121a 0x16c006812b140a 0x27e1ad80b2808b) (w 0x91c2aa84f10305 0xb8c02d84770156 0x126024809305aa 0xafc02d818f1019)) (q (w 0xb8c40384ed12aa 0x295a049c0b112a6 0x24c3f18049084a 0x201c189864309da) (w 0x2c417182e112a6 0x16c2908559057e 0x43c34e404992aa 0x68412b890a8127)))) (q (q (q (w 0x54a055c03f0512 0x148c40e412b8c46 0x199425f41539206 0x68602d847702b3) (w 0x18043cc816f11c5 0x2f40d08377191e 0x2ac34a81970d12 0x4a2013c289004e)) (q (w 0x11dc34d802702b2 0x13b407e402780b6 0x190c4528829100e 0x8bc481415992aa) (w 0x226c3a2816f807e 0x68602d892f1042 0x25bc187810508f9 0x66a0e1c81d112e))) (q (q (w 0x19c43e08a450bfe 0x70c5b7864308ee 0x1c7c12b822f036e 0x68402d8477109e) (w 0x1a24013869b0156 0x10740bc41c7807e 0xcdc1e18cdf009a 0xd2c2128c4100e6)) (q (w 0xd6c2af81af17aa 0x26cc3ae87c30316 0x1d1c4b68a710a86 0x414315845d088a) (w 0x22a41b6882d0d72 0x11dc0d0884f038e 0x1a6c055805b0512 0x1a7c0e98689004e))))))) (q (q (q (q (q (q (w 0x1ce10f8754804f 0x22a44058a071059 0x11dc272884f18c6 0x13cc59240ab888a) (w 0x24bc44d87ff1042 0x12449540ab8156 0xafc055816e8093 0x19ac058819705c6)) (q (w 0x16c410889b061e 0x1992055c69f004e 0x2ac13e416f8d3e 0x1a6c0ac40ab8d3e) (w 0x9c058819705c6 0x70a0acc6890156 0x197c0db87af18d6 0x1fac1fa86430076))) (q (q (w 0x66c16280ff1606 0x56431d803f045e 0x11dc0558689109e 0x65c17182bf00b6) (w 0xee013869f0162 0xdcc2ce891b120d 0xefc4b084830bce 0x289c32f87af12da)) (q (w 0x8bc0cd82c501fe 0xb8417182bf08ee 0x1484321869f05aa 0x9c05881970c76) (w 0x76a055c03f00b6 0x1a6c02440b1834a 0x9c34f866b0156 0x251c00b40498076)))) (q (q (q (w 0x1ac05840ab8002 0x1a6c0cd86890b96 0x1a7c02d8477045e 0xfc01d8027066a) (w 0x181405840498092 0x1ae19a8009007e 0xfc13287a70335 0x12434d816f00d6)) (q (w 0x16c23b869f0076 0x63c12d4027804e 0x1a243f189550077 0x25b4315882900be) (w 0x229447180e50e72 0x3bc065892b100e 0x1a6c01380df01d6 0x12602d80b30d3e))) (q (q (w 0x54c09d85b71749 0x240c34a8905103a 0x3ac02d89e913b2 0x1a6c131869f01e6) (w 0x1dc506827f1216 0xfc3038257004e 0x22ac3a2814a80d7 0x124055868914be)) (q (w 0x9fc485806b0166 0x1a6c3038257141a 0x1dc2cc802700b6 0x74a024c03f04c6) (w 0x1a24488852102a2 0x2f419189e90b76 0x1244f2890913b2 0x1a7c01380f31206))))) (q (q (q (q (w 0x1ada035c69b00b6 0x2058c0b3058a 0x23ea09dc955096e 0x14841bc83110002) (w 0x1ce422280b30162 0x1842ba414b81ca 0x1d5400083211916 0x37c077805b11f6)) (q (w 0x1ac0248599004e 0x1a2409d41518d36 0x3cc07580cb0296 0x1240358599004e) (w 0x24aa024c69b00b6 0x1a6c0a880490da2 0x12602d869f00d6 0x7640d381c51261))) (q (q (w 0x1840248257141a 0x3bc2de821f007e 0x2512030c02701be 0x17c34487df0076) (w 0x227c1628a07104a 0x32c492880311ea 0x12401380f301d6 0x16c05184450166)) (q (w 0x17e0e2871e8077 0x18401d806b807e 0x206c08784a08077 0x23c40618895140e) (w 0x11dc01d84bf06d6 0x111401380f301d6 0xee02d80a300c2 0x1dc0ed827f1215)))) (q (q (q (w 0x206401f82570c0e 0x1cc3c682c5140e 0x28c01d87990026 0x37c07980eb01de) (w 0x16c0598445004e 0x3bc02f88e28027 0x1244a0802701be 0x157a01dc013007e)) (q (w 0x4d40588521074e 0x26cc3af869f1256 0x13cc01d88fb06e2 0x3ac0658013100e) (w 0x16c059802701e6 0x4c055803e8027 0x2c1440e401380b6 0x1a2463e89811222))) (q (q (w 0x210431e87d90f3e 0x65c34f84bf1206 0x11dc4f280610d2a 0x225c02d835313b2) (w 0x9c07983830092 0xe0c483806b0026 0x12401380f30026 0xd5458240138d36)) (q (w 0x3b42664027820a 0x12608981268077 0xfa02dc6d30f1a 0x6642b7405f83ae) (w 0x94410640618952 0xbfc0bd88fa80d7 0x292c0728037123a 0x1f0c40389b31382)))))) (q (q (q (q (q (w 0xc3c4b78c650f7e 0x32c294869b128e 0x1a6c45284e50026 0x6440c687e880e7) (w 0x2c622284408157 0x240c02e8913032e 0x30e1ca889880bb 0x1da415086950ec9)) (q (w 0x4ec34687d48277 0xf641e9876907be 0x52e34687688277 0x2ca07ac4a901e9) (w 0x1d140594151864e 0x56631a838882a7 0x2ca0b7c4b30925 0x301405941798566))) (q (q (w 0x63e52d80b282f7 0x167a0ccc5c10bb1 0x6ec464419b8026 0x6962e18a428343) (w 0x27a20d3c5c117c1 0x13941d141af881a 0x33e06780b28387 0x11b43db84450d05)) (q (w 0x9d20e2c0b30c86 0x15cc20885890cb2 0x15ec1fb803f002e 0x259462686cd0742) (w 0x16e422287590e8e 0xfa00bc3510166 0x93401f41c78496 0x75e120803e83a7)))) (q (q (q (w 0xfa0edc23f007d 0x1a401f407780ee 0x7060e0803e80d3 0xfa0e6c1cd007d) (w 0x76401f41d583aa 0x4ec0098842807f 0x1d9209dc14b11c6 0x2dc20a5c013053e)) (q (w 0x18c2c941d989b2 0x8362fe88e283bf 0xd0c1a48b9303bd 0x1dc1e2420d841a) (w 0x1d5410fc4a90437 0x52a110c3450686 0x47a0a5c78d053a 0x2854640417382e6))) (q (q (w 0x3312113c573168e 0x9e4199422f89aa 0x13944d987191672 0x16f419c823f86a2) (w 0x4ec110820d0ea6 0x1e34203876c841b 0x1d54340876b0bfa 0x160c3ad83450436)) (q (w 0x195c1a1834707a6 0x238c34c879907be 0xaea10dc13b0296 0x1a043b54221869a) (w 0x1db43aa837902a2 0x1d6c10d84ab097a 0xd0c34c87990b06 0x1d943c7813b0cae))))) (q (q (q (q (w 0xf7c1e983470d36 0x4ee0a588e30046 0xd242f883450b59 0x52e3b586330ed6) (w 0x22e210dc43d0c71 0x7b2120c0230d36 0xf1a123c1d303ae 0x275464e424980ee)) (q (w 0x93611e813a8497 0x4ea024c23d0091 0x2864431425181c2 0x307c27f813e84af) (w 0x4ea09fc50304ae 0x29a212dc10f0216 0x25e40ab413d827a 0x19a42d84157830e))) (q (q (w 0x127423c42638722 0x15dc0d48aca84cb 0x9e6031828484eb 0x164213ec0630a4d) (w 0x9213fc4790c12 0x9ac13c40258052 0xa6c079402988b2 0x2f2414d846a854b)) (q (w 0x2fb42388009000e 0x22d456f861d054a 0x9b2004c89b0d36 0xa9644d826d8d36) (w 0x26152827d0011 0x9f603182450c81 0x32c075805d0ffd 0x18b4497812300bb)))) (q (q (q (w 0x3fc34d88b50c82 0x11dc13e8923002e 0x240c4788023124a 0x22d444d829b0012) (w 0x99c02f40098d36 0x1fb40d4826788f2 0x11dc59d427d821e 0x226c14d8278854b)) (q (w 0xa6c03140c18182 0x12c44d805f04f3 0x9f415280c10276 0x46c08c80171246) (w 0x22d4011892501fe 0x12d448188f10d36 0x291c1f940c18012 0x2cc34d88b5020a))) (q (q (w 0x2425a8903088a 0x9f60e984788233 0x46641081191135 0x8c0e5823d04f9) (w 0x74c0ea41cb83c2 0x70409d41cb8396 0xa14134826b03da 0xa6c34d88b500ba)) (q (w 0x12d434d88b508ee 0x74e0e5889b0012 0x7b413482090501 0x1e62104c1c1008e) (w 0xc6c14d820903a2 0x22d444d81d3125e 0x72c08c80c10d36 0x4ec11e805e8397)))))))) (q (q (q (q (q (q (w 0x226c13681cb03a2 0x2a141f485388397 0x190c32283ad127a 0x1e5c3938a0b14fa) (w 0x1ddc14a896d0ef2 0xd4464082270ede 0x248c2b985b9002e 0x249c468826d00c6)) (q (w 0x8c49288f106f2 0x12d448180b3088a 0x67408c816d0012 0xc9208cc89b0396) (w 0x6740d489230072 0x1114011892511e2 0x30400484b51206 0x2754133811913aa))) (q (q (w 0x260118119000e 0x1c2d4803304cd 0x12f403b802308ee 0x182c1e340078012) (w 0x17c23c8267009e 0xe625e80770046 0xe434d82791169 0x1743ba40c18012)) (q (w 0x4940ff81b50c82 0xe7c027804d007e 0x22d40118c1100a2 0xe425e80770d36) (w 0x24b459588208073 0xafc26a86670fda 0x3cc2d583b9024a 0x187c316892f0536)))) (q (q (q (w 0x30401c8a3d0c3a 0x1dc34d88b51136 0x11dc0048007097a 0xa7400988b4800f) (w 0xe64958009853e 0x1c49580091135 0x262c08662800f 0x11e2026c5f104c5)) (q (w 0x70402181ed082a 0x14604685948087 0x2c00780110275 0x3e34b88b08017) (w 0x4627c86010ec9 0x4ea02ec0630b2d 0x752060c48b086e 0x275409d41198086))) (q (q (w 0x22c20d4c23d02db 0x1c48941b591aa 0x225c00088988397 0x7fe20a80d683a7) (w 0x18c24e885508f1 0x10b4104c89d0f9e 0x65c2728561189e 0x98e44a82a10cf6)) (q (w 0x22540cb85610411 0x98c0c982a10cf6 0xd2c10a420982ba 0x85603182db0512) (w 0x11e2104c29f0411 0xa1c0eb811902da 0x18c0e880eb01ae 0x826104882e82db))))) (q (q (q (q (w 0x14fc4cd42639662 0x8543f980cb0416 0x158445b806302da 0x314c3d085bb04c6) (w 0x230445788b11172 0x1a1c3b182090cf6 0x85604a800a8413 0xa8a0ffc1ff0579)) (q (w 0x1a24104426381a6 0x9b613b80e48413 0x43413384bb0275 0x105413e42778226) (w 0x12a413b812684f3 0x9de386820900ee 0x413b85eb0369 0x2d5459787f084fb))) (q (q (w 0x25c455481fc850f 0x163214ac4e51366 0xa8e13e870d02da 0x145c29181851025) (w 0xabc158818f053e 0x9a414282810196 0x1274123804b0d7e 0x17c23c8267008e)) (q (w 0x18c03b81cb0042 0x1c3410482a30b1a 0xa020c7c27704fa 0x91c0c285710562) (w 0x11e4025831b008e 0x99c5c4827900be 0x223c503881500ee 0x137c0b687f3088a)))) (q (q (q (w 0x23040ba84e500c6 0x63c18288b3116a 0x9dc13e870d0412 0x63e14f86208097) (w 0x9dc02585590986 0x962025c8390c76 0x99a104c4b900ee 0x11e2027c05f009e)) (q (w 0x12a03ac25500ea 0xe5c118404b8d12 0x8c63de85af0b66 0x1dc10f836700c1) (w 0x9563298669071a 0x129c0308c1f0b89 0x302402680770952 0x2f0c312838d0be2))) (q (q (w 0x4a408581a880c3 0x9f6344870c84ef 0xa12151c5611139 0x14410581ed04d2) (w 0xa962bb810900c6 0x18444d88950546 0x9f4319867b032e 0x1bc0a542a38096)) (q (w 0x71c057406580ca 0x158445b406f8106 0xa7c03088af054a 0xa8c13e86330286) (w 0xbb434240838096 0x17c44e888e9011a 0x75c046803e8287 0xa8c0418222838f)))))) (q (q (q (q (q (w 0x20c05988168107 0xace46f81d28547 0x12c13e8633054a 0x7b40ca814a857b) (w 0xbcc11680510bf6 0x19ac2bb810900c6 0x204a084c04d0c66 0x7fc1958373062a)) (q (w 0x32c14386630286 0x25c404f80e50b02 0x111427286571366 0x145c5c787f08287) (w 0x31c409874903fe 0x50c3af40c789ca 0x9e40e381ed018e 0x22742f8863300ee))) (q (q (w 0xaf40e988990212 0xa8c041827d0096 0xa9400d40c7853e 0x1d2440a401b915e) (w 0x420a1c5170a46 0x27c2c08663057e 0x13427289b312e2 0x37c1a1409f916e)) (q (w 0x109408f83c301de 0x11fc2af837301fe 0x27c3a3875f14fa 0x9e40e381ed0286) (w 0x13942f8863300ee 0x6c084804d088a 0xa8c06388b3036a 0x20c13e804b0c66)))) (q (q (q (w 0x9f400980830396 0x20e38d801b8d0e 0x20ba04fc0131161 0x20c00d809f0036) (w 0x105c12186f88037 0x4c447408396fa 0x31e1618b96813f 0x2a0a1c013116d)) (q (w 0x94094414b89fa 0x3cc33c80290276 0x962278635093e 0x4fc4fa8a0911f1) (w 0x4fe281849b04ae 0xedc13581bd0571 0x15e44fa854b027e 0xbc2778679091e))) (q (q (w 0x19ec22786350936 0x9600d827d004a 0x3cc01489ed0275 0xa6227849f037e) (w 0x194413880511505 0x2e8c014402f8be2 0x1a1c13e80250036 0xa6078813a804b)) (q (w 0xfd442a86d30252 0x3cc062413f893e 0x9f4062c44f093e 0x942a685470016) (w 0x1dc2c340258036 0x1fcc0c48814832b 0x308c0d341b58156 0x945e841a78d7a))))) (q (q (q (w 0x374074876a837b 0x313c2738b6c837f 0x95e1508bc0845b 0x47a138cc4f09ca) (w 0x1cb40f28037037e 0x2a0dfc94f0a3a 0x20b40a480950982 0x2b404087b3037e)) (q (w 0x215424e8085015e 0x10b4213855b0fce 0x253c23b8271084a 0x105c3d089b3004a) (w 0x25631e87a91382 0x10b421381c304ad 0x270404a85670ac6 0x253c488863d0f52))) (q (q (w 0x229a04ac0bd004a 0xa8436741498d2a 0x95e62784e5037f 0x22841f086951175) (w 0x7b406e814c84e3 0x12740378c2d05a6 0x1be40a87d110aa 0x18440d3829d0291)) (w 0x26cc05e833308c6 0x149431e87a112e2 0x288404089fc829b 0x9f665e811f0f92)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,2576128490155799620174094440783916),(2,59489890207579535826670932936966463504),(3,15033172055),(4,114852565022341691370676284),(5,14631420108),(6,14362280022),(7,1139534415010627648),(8,864794491541258292),(9,1581108),(11,3800484190580992712726),(12,126457260597391),(13,17114497145),(15,38386973832974677137874972),(16,14362001460),(17,2040039),(18,17114521721),(19,38388006882169102111531039),(20,117107988775046),(22,116561655931021),(23,9408947490108697198764),(26,13135149190774271000612),(28,136354475016247),(29,15101239453),(31,11812520072),(32,123709488275657),(33,837766298922442804),(34,631424380373002425892116021300),(36,14497276039),(37,140203169316985),(38,140203236335751),(39,126457193201800),(40,135255434215599),(43,139102516093015),(44,9150296699128104280149),(45,7969961830869527199798),(46,129757741613108),(47,11141415048),(48,140203236450505),(49,15369281588),(50,1040442024640192638),(51,972858888204566544),(52,9731907717),(53,8707732500884695056524),(54,117112150016204),(55,64987437514598425727057936),(56,250093207781356225952315768849),(57,477889892336973441700675100703),(58,110513871945873),(59,1646729),(60,14020097521897586565149),(61,2048751176628746425861783922286597),(65,8215247431306696700396243467370527),(66,923334691171475592),(68,1117010915222388856),(69,47152719200481452363358262),(70,15503581351),(71,556749474090244277097970156648469169831942),(72,4665484110048257434146167604781192),(73,110511590113415),(74,35727302646306846201927452229806497824),(77,15100510272),(79,4295409716),(81,123703179010133),(82,262470492295739760873408970758),(83,932341889620869256),(84,38386973832971928358608918),(85,711654509541597217),(88,38388006850642804872552468),(89,8322211925),(90,139104864895040),(91,136347764326464),(92,10404368998033204142103),(93,14496718984),(94,67),(96,1031448024156020882),(97,139102583201846),(98,118211795853364),(99,1711436584052023349),(103,314468810091766587698415312928),(106,38386973855493774584840214),(107,95668518756404),(109,1135024762164027444),(111,10000425012),(113,968361341596360756),(114,1531277205459083284),(115,959364588171845684),(117,10537312308),(119,10000310324),(121,14295408692),(122,118211393167519),(123,8117526762517462917253),(124,117108525670452),(125,117107988668468),(126,38387896215218206508572701),(128,15100018742),(132,1148544913942061108),(138,7932901679850289528979),(140,837766298721116212),(144,15385156547615750807578),(149,138001326964788),(152,1139540462862303411),(153,139099228053556),(154,136352394887288),(156,106113342079004),(157,9798992004),(158,7748474770410060284051),(159,64987621828916230434332705),(161,125351036977204),(163,120960709206068),(164,12953026614),(165,1139532216055480524),(166,17630779762338070666709824005662437876922388488212),(168,4685909891720541683777),(169,572004987136565279),(170,544751954929949145337651363976),(171,25942836127355921462632722268036149248402267545620),(172,9408875425917187055816),(173,37782068079683264107937804),(174,1035937873579024438),(180,8080633274370178130068),(181,41875083675052245073436103541651505288),(182,15369216052),(183,117112082866309),(184,16979255381),(185,716153713740251190),(186,8486529200182671515712),(187,66497967581804913314947220),(188,38387158345452511361024053),(189,12986944728738264948768),(192,1022627332334852472087108960310),(199,963886876610789441),(202,118761551667401),(203,16912449588),(204,4021840609816753848364),(205,972888031101452340),(207,1315079681447600132),(208,31435871780660140451487751),(209,15369347237),(210,33551455035463848864268334),(211,517250301749862838056396283655995871739957),(212,1196169),(213,846825948168123464490605592598),(214,38387896215219308503482400),(215,102767844923409111796301876),(216,37782510914157413711192081),(217,139102516387892),(218,864778000343506977),(220,309521885785499995704404811836),(222,118205956694069),(223,8322490421),(224,11745419399),(225,309517049787042104611669819408),(226,4685909891720541544477),(227,15503581320),(228,68916741670850387210559620),(229,15034138720),(230,11208532105),(231,9408969986661927780404),(232,11007057972),(233,963886876610854966),(234,11812520100),(235,1450159),(236,12987070831177366765599),(237,11879702673),(238,257522056942897136030431387656),(239,125909249589300),(241,139100167577652),(242,65969835572562788519445135619644628998),(243,4685909891720541560885),(244,118760745984135),(245,115465033918169381509677135),(246,12483674284),(247,138552828133500),(249,14020088501504192159789),(250,13134550210374361554989),(251,126035202730826948493983789),(253,477898052586255840997830017116),(254,12544348973407935283220),(255,1148513573162688564),(256,64381166666242057993084980),(257,76169411045731338307141684),(258,841831266642862133021270769670),(259,14362001473),(260,123708548292660),(261,8449626715836416032917),(262,532358347629451405603436666933),(264,13208337187768912715823),(265,86441664311034065799340054),(266,981896879624298639),(267,1648378493358686257),(269,1040455223410761864),(271,118210990489796),(272,267917366304858986892813368242517855957049888458981442),(273,1008911877768216631),(274,15385471835326009483324),(275,257522661737848336671320621092),(276,37480722203628425615786021),(277,76774980764686125540491406),(278,386273866100441651531116617760),(279,12987503193234671853648),(280,74357461319993475168714895),(283,123616576058105324443631633),(286,1122439),(287,1032479775533247790653549125685),(288,16710942784),(289,12986944720490987782175),(290,9113723013288842002484),(291,1523889),(292,118761216090310),(293,15101239429),(294,9799016580),(295,31133566520768538924982345),(296,117107988676740),(297,1032479775533247790653549084724),(298,127008962699465),(299,36573843403005762589859872),(300,118757793005620),(301,10671546500),(302,206716307021897),(304,15385134050510213914643),(305,4612231011162609066013),(306,11007041672),(307,126454844162182),(308,12550823988),(309,12013690932),(310,12544222867120810598453),(311,1135037413527888044),(312,14094451952846998716523),(313,8412616123098266935360),(314,127008962683013),(315,118757927346324),(316,11610947636),(318,532377088156483837890079735824),(319,125909249327240),(320,103366039732276),(321,29319587432472646057697300),(322,97867541938228),(324,103365100077108),(325,38388006895683748143276049),(329,38388007003775638369280070),(330,15385147560759206051860),(331,9150598488138068492316),(338,9076838541687332077620),(339,14093884498192760496175),(340,999920074226901139),(341,240188780772708476631948460052),(342,14093884498192760291359),(345,8412679184493468131382),(347,12986944728738600427593),(349,59485508650031222213458178638443257922),(354,954848891298914397),(356,1062963875161702575),(358,255046177048793809618980880415),(361,936844940431990920),(363,106115557081245),(366,139100906020916),(367,1139533865389334624),(372,272378244514564324466885181462),(374,103915527053364),(375,1108012517094449353),(376,139100905775156),(379,2576175538225075449395465035399212),(381,14905446628856175190060),(383,14430052487),(386,1139528367697559616),(389,3579078225696647258134),(390,126450682830901),(392,1022576860456655824562393112658),(393,106115691282591),(395,115154243088435036375621705),(396,6653432566578965862614287772098630),(397,140200551743647),(399,14020088513049668362285),(409,12544240884268099248148),(413,127007486189734),(414,16710942774),(415,32039670540121858879045636),(416,309514329740850458243520241686),(423,107599010100150317097787465),(425,116556286443604),(427,4612122919274396909628),(428,9408965512752537133215),(430,125352446558273),(432,1040457423105220809),(433,1581233),(434,1544803399852851260),(436,12986944728737727979552),(438,139649050722388),(445,1022627332334852472087108984886),(450,12986944724889437282336),(457,309514329740872988338835390496),(460,136352327729205),(461,963883583378350214),(462,4612122919274396745760),(466,309515538777373061912037949457),(468,15938549880221713530900),(472,231455318646857),(475,66498779337646440899985460),(476,990910679573217332),(477,209465488793694),(478,13208364209366677250121),(479,15237582622516415488022),(480,68177841807414),(484,12986944728737325260817),(485,86321730297989),(486,14362001472),(487,15053020595190753755202),(488,1135030266232471759),(490,4685864854623413854237),(491,841840031871594702192673103892),(493,118211795779636),(494,123709756710964),(496,14093884496544365289527),(499,139104864944248),(501,114860939934234693262360653),(502,99135754595081671299113028),(504,8523413693781125963953),(506,711654512695975969),(510,136353804722262),(511,4612235510914549817373),(512,97868145918004),(513,7221164292125854213384987365376036),(515,4685909891720541708343),(517,139100905914420),(521,702608274738290709),(522,11611185204),(523,12986944723789791436832),(524,9076784491345179041942),(525,124807187562548),(527,124805576818740),(528,571993285661066193087746924678),(529,1139547059529613432),(533,1032498816114906718314271637556),(535,831925025839625061987854589985),(536,118761551274120),(540,7896012694752540540980),(550,8486403099393105141824),(554,136902620020800),(557,38388006841633956551991325),(559,959364588843016244),(560,118760745771060),(563,309517654471344368206515503124),(565,135800693096500),(572,11812503688),(579,125909249400884),(580,1013430876733325364),(582,1144051203005931573),(584,999917878962077846),(590,1450129),(592,14496743559),(593,118207835955252),(605,11074052148),(609,9150598488138068787264),(610,12986944727637813633041),(611,68916741616795097188433972),(612,8265145769249180598430),(613,38388007003775639040221215),(615,4612122917624860639254),(616,959351393092788276),(617,1148538315798208669),(619,10067542161),(622,4686022487209253806111),(623,125907840344228),(625,9408956492908697215096),(631,968391031362986036),(632,1116980128896811128),(636,12617556020),(642,5497553122913793253398),(645,5571461702996110008402),(647,135802303709236),(648,1135030266232430748),(650,118761685508244),(659,136903493189684),(661,1540300897656692758),(670,15504023725),(672,118761685409844),(674,136347495694400),(676,118756987674676),(679,118761685508232),(688,37783396429939893804277812),(690,990910679572701236),(693,138546787131445),(696,9408839381174766108724),(709,103364630306868),(711,1135023660840230966),(720,136354542370936),(721,9298199461219823001693),(722,139098758209588),(725,117110606282804),(728,130857387475110),(735,1616859343012642866),(740,954848889419833398),(741,1144001726661034110),(743,86321730224180),(747,75264044945690460454682676),(749,1116979577060253719),(753,117110606028852),(754,116009483796532),(757,117655865049153),(758,1648378493358686254),(759,1648386740299874350),(761,1144053407936053374),(763,37783396429933295929032733),(766,2040023),(768,12617670708),(777,37782326446705681499455508),(779,9372080965826292457557),(780,8117540287063797243956),(784,963886876610789430),(791,117655865049141),(799,16711860310),(803,136895640641589),(804,8117526762517597233299),(805,4612122919273859915805),(806,136354743484481),(807,314473645684251962642765398038),(808,1148555359436914878),(810,1026926276277731383),(816,2535603290470878943056945564057636),(820,15503515783),(822,140204376522816),(830,29319845718422571964620831),(831,16979525696),(834,124807187431476),(837,871567821409348409803521130527),(840,972894631594459269),(849,1918587496001439842308),(851,1751958533056086060),(852,1787965337157812228),(854,1823994134176776196),(855,1842008532686258180),(858,15385147558010427047996),(861,3547445),(863,702640713217089569),(864,12987449133546267705376),(865,3547409),(867,109959283540021),(868,3350805),(871,68177841618997),(874,3350811),(875,139103590695076),(876,3547421),(877,3547423),(879,3219749),(880,274853519318478454370626551814),(882,3350821),(885,3350823),(886,14499618272979467206722),(888,12101960436988187844616),(892,14942340130748496445506),(893,87421107708039),(895,954868682239672373),(896,3579060206902842753046),(898,126035128804232467466305562),(901,8376949633909195151592244694401028),(904,240188780329896536974230421536),(905,3547457),(906,3252549),(907,4095636594410358423596),(908,126034354072506568654004260),(909,116556353404981),(910,114861087508177387602452557),(913,3449161),(914,3481929),(915,3514697),(916,1720444885033271343),(918,14610298737421724516418),(921,3318097),(923,68916741666347340694462600),(926,1720444882952609847),(939,12618036868862106591305),(952,126034501659974905484714052),(953,3449189),(956,3383655),(959,3481959),(961,12618523262569866256457),(962,12986944719391476154397),(970,14496743557),(977,4612231011163079073852),(981,4464575988282216226838),(982,139646433435713),(989,3137889),(1001,210023767433310),(1002,1117012568181407864),(1006,127008962699471),(1030,38388006895682650913603616),(1047,116556353404993),(1050,15385147574503101579341),(1055,4665484109443757495728421985124487),(1056,37783396443450691880722449),(1061,12544240881519320178708),(1066,1187977),(1067,1022438075987951764),(1069,139102651064477),(1072,623979815212817127169307402387),(1074,118760477474949),(1075,1010196854899879905402200621122),(1105,564566552341255224669725327508),(1123,139102583947318),(1125,9371972920119111884869),(1126,8523395679932774531204),(1127,139642339319839),(1133,8412616104406569263134),(1135,1026930674324283446),(1137,1116972980930379896),(1157,869298093988085919),(1172,15237573608719084118071),(1178,208924121587804),(1190,4686036011203483730014),(1198,1720444885033271358),(1200,1540282755446382614),(1202,3416421),(1203,108313439240333),(1206,3383639),(1207,14093884498192760234015),(1208,3416445),(1216,3383679),(1218,1715941285204574270),(1219,38388006873161902319960095),(1224,119305065365576),(1225,119305065463880),(1232,314470321470415540720478142508),(1233,1540298698364862486),(1234,38387453493361538668937248),(1236,65289853517990023437983796),(1237,1720444885033402462),(1239,2941271),(1241,3416405),(1242,2892117),(1243,977386677893398592),(1246,29319919527919614859722784),(1248,3514721),(1249,3449173),(1254,1720444885033402430),(1256,140203236311206),(1257,119302649348150),(1258,1122437),(1259,14093884498192558989367),(1267,81919253856308),(1268,1116974629257904180),(1269,262470492037476332793191841836),(1270,14496727173),(1271,119311306784854),(1274,968384434159108228),(1277,12987070831176427577376),(1279,16711122998),(1280,972890232944377992),(1281,119310501478486),(1283,29319845718422571293335581),(1285,3514709),(1291,1720444883154198590),(1296,118207634505758),(1299,4686036011203080978492),(1300,14020097521897922011165),(1304,2924897),(1305,136903425425472),(1307,118757793005701),(1308,572010483352510495),(1310,136905708183753),(1312,136897519689781),(1314,3449175),(1316,257520848017045989605989679112),(1317,1116979029250982008),(1321,67402226679026490905428000),(1323,37783433305411993916276796),(1324,37783433305410893599178784),(1326,37783433305411993446514748),(1327,1035953266741813302),(1329,136347495440437),(1333,1724931989905834064),(1334,38388006895682650443800607),(1336,3514711),(1339,12544222866021097578525),(1340,1711437685778513980),(1341,8412616123095850721344),(1345,140204578291884),(1346,12544240884268099321929),(1350,1026930671908069430),(1353,3547447),(1355,12987079838376689000521),(1366,138555176222784),(1370,9076770979996205965462),(1375,12986944728738130296861),(1376,9408947493956786569375),(1378,12618144956902162473030),(1384,29319919505397767626555414),(1385,29319661219450038192955414),(1387,63475173286816934754680979),(1389,116553870221365),(1391,16712122581),(1395,139646432976949),(1399,139654687866944),(1401,37783433305411991298629661),(1408,14496882823),(1411,118760745967749),(1412,15385039471619370270793),(1419,4686036011203080994878),(1428,7674638255618496987271),(1429,38388006873161902521286687),(1436,15385147560759206117436),(1437,117658348609669),(1440,314474552120375782775898505247),(1441,8117414159882394960005),(1443,13208332683068834390054),(1449,14093884498192089227295),(1450,1134992872366907446),(1465,38388006895683750760792096),(1467,1531277205727518788),(1468,12987079838376621506589),(1469,12987079838376621940768),(1471,140200618229824),(1475,9150589481488032718968),(1477,7674638254518985359493),(1486,1720444884831576111),(1497,8322023478),(1508,108312969494662),(1512,139646433435701),(1519,1585381974309847132),(1524,8523368657784785150088),(1525,1117012568382709880),(1526,68916741670855888258367620),(1535,122408425186410819356295234),(1536,119688342092277903713206338),(1537,1121517267924459677),(1544,68916741666347340694356100),(1553,14020088513049064284205),(1561,117111478452360),(1562,12986944728737324982289),(1563,881501563393400308432514744324),(1566,4464580493531580956704),(1567,1697910392141611040),(1571,67102983763327300746215558),(1573,120960574890117),(1574,13134550211474074664996),(1575,4464580493531446640672),(1580,4686035998005518393373),(1582,1540340480276619286),(1586,38388006895683748747452445),(1590,124826276897696021939372087),(1591,963883583378350217),(1594,118760477458565),(1596,1035945575865442455),(1598,118757927297159),(1601,36573843403010710727557149),(1611,1315079681447600149),(1618,8117414155483945795731),(1620,14093884498193632993367),(1624,123153423269941),(1630,118208171507848),(1632,314474552969101674194794111049),(1634,12987079838376689066064),(1637,124826276812127629019258942),(1641,14093884496543895789647),(1642,12618144960200965808201),(1644,14905541226988472623148),(1646,123153423269953),(1650,12986944728738130272273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa409b83d1188d 0x27540d487c91442 0x534065827d10aa 0xdc150806f0d2a) (w 0x2f42ac8c0103ca 0x105c5bd87a11366 0x145c31e87a91382 0x10b42ad84250a4a)) (q (w 0x24d2037c52904ae 0x1bc2e385c304e2 0x1e844b882570ab6 0x25431e879f1302) (w 0x109c0e181be80df 0x1f4c2b38563085a 0x260405e802500de 0x18f43d489c10f3e))) (q (q (w 0x25610a80ac80df 0x252037c06f0e35 0x215424e8095810a 0x1be03786c6829b) (w 0x25c4321823f034d 0x146c292863d0f42 0x2f4116855b037e 0x18f43d489c1082e)) (q (w 0x1fca0d3c06f037a 0x10b421381c30272 0x159c55f85630542 0x26044e081a70fa6) (w 0x2f431e879f0f52 0x1bfa09cc06f004a 0x25c4514890f0d2a 0x94488863d0f42)))) (q (q (q (w 0x4e603781390ff6 0x23f41508695115d 0x4e447687f904c6 0x10d4005406f80de) (w 0x21624e8085012a 0x3a410280370419 0x163a04ac0cb01ba 0xa8409cc88f0d2a)) (q (w 0x187c24c41a7853a 0x115c09b83730192 0x44402981a90766 0x15742948813197a) (w 0x7ec36740c98a2e 0x254064888f06c6 0x1c9c3d089b31142 0x18f43d489c1152e))) (q (q (w 0x1bc0d3829d037a 0x1be38d86c70542 0x52204ac0251151 0xa843f8888f04c6) (w 0x1be38d829d00de 0x68c035802d0b2d 0x1ae485802d8bc2 0xbe45b985291026)) (q (w 0x229c02882d7066e 0xd8c34a86370aee 0x4e446f815d111e 0x32604a82a100de) (w 0x215405689c117bd 0x62c4ae87cf0f86 0x18dc40982310a52 0x237c0ae85770fba))))) (q (q (q (q (w 0xb5c19b82f900d6 0x18dc2bb88a700a2 0x57444783630d2a 0x254150813911be) (w 0x1f3a035c0c900de 0x11e41d588550362 0x1ed40ce89c308d2 0x2ecc51482cf0c26)) (q (w 0x104c2e4888f06c6 0xa8404a88950fe2 0x1c6c14e806f00d6 0x1be3468a6280d7) (w 0x149421385e91349 0x10b40a687e2815b 0xa6c3f840c9884a 0x15ac26a84ed1806))) (q (q (w 0x4e414d858e8273 0x4ea037c06f14c6 0x4ea09cc6fb0796 0x1dc58382ff0176) (w 0x298c03786468177 0x22d427288c080df 0x185c48841499162 0x2040348154829b)) (q (w 0x1a544a9406981ee 0x55603780b681ef 0x4a4091810d0351 0x201c4f780ed0347) (w 0x55427284ed121a 0x9420aac4771256 0x69e25280490496 0x3a452580890941)))) (q (q (q (w 0x69c48684f3100e 0x1a5c4a984a50346 0x3a603788bf02aa 0x22d4276868d1181) (w 0x55603780e90d36 0x1fcc601868d0291 0x1a6c03784d502aa 0x1be074869901d2)) (q (w 0x3a628484ff0015 0x6a20a4c4190015 0x444093851501c2 0x68e3488bec82ab) (w 0x69e23b89ef02a9 0x1ebc4c0896f1052 0x243405a89531452 0x2d6452892b100e))) (q (q (w 0xeac42a81b10fc5 0x6ec1be85a708f2 0x11a453b82050c2a 0x1dec0ce89c3152e) (w 0xa5430987b50ebe 0x19fc4a982cf1452 0x22fc4a3806f06c6 0x2d4495880701a6)) (q (w 0x2d64a088a511f6 0x2d605a866d12a9 0x5041898b870309 0x17842ef809d03da) (w 0xdc04688550352 0x75423c87dd0b2e 0x111c49b834b014a 0x11a454b819d0892)))))) (q (q (q (q (q (w 0x34c30981fd0666 0x20a408881a7121a 0x26044e189c112de 0x28a43d787b50f6e) (w 0x255433f8953059e 0x251c03783630d12 0x2d449588bf100e 0x22fc34f88fb114a)) (q (w 0x109c1f6409d8536 0x27604e88a4814b 0x22941878c6501ed 0x20a44aa8529100e) (w 0x27425480770a9e 0x298c49588bf0d12 0x5f204ec3990d3e 0x115c09b84990032))) (q (q (w 0x2b5c0d440198222 0x187c30e8111197a 0x32c1eb8a4a816b 0x3740d440d3928e) (w 0x28da06ec1270246 0x37408680890352 0x242c016893681ef 0x308c4d082bf0ba6)) (q (w 0x285c32f80c70cb6 0x282c4c087b7139a 0x190c1b188e10e72 0x334c3dd8a96805b) (w 0x10b4535895c8283 0x215400c87e30a2e 0x34c65e80b50352 0x50424f890d005a)))) (q (q (q (w 0x27434a89530c86 0xb6037894111f6 0x1f8c28b842d14b9 0x2d40d488550032) (w 0x1ed44e180d3197a 0xbe419b82bf0cbe 0x127c4868363005a 0x1a544a986430282)) (q (w 0x1bc4a088fb013a 0x47c04080888033 0x10b43f18855015e 0x22940398a6d084a) (w 0x127c48680191052 0x254c1b188fb00de 0x27200cc09d0d2a 0x6409a402d81ee))) (q (q (w 0x24ac53188bf005a 0x1ce254802c8033 0xe1c12440198032 0xb2040c4a90866) (w 0x6600c80af894a 0x4745258669007d 0x5f40438b86816b 0xb5c0f6842102c6)) (q (w 0x4dc08a862700a2 0x1f8c2168a6d1052 0x8f442a8457027a 0x18dc037811f0352) (w 0x255434a8953114a 0x22fc1b180b50d12 0x21e04e8019005a 0xac216816b0fc5))))) (q (q (q (q (w 0x71c23c8a6d05ae 0x444044811b1052 0x254c4aa80b5010e 0xd8c34a8689093e) (w 0x27403788bf005a 0x24ac14d8019114a 0x1cc05788a511f6 0x8c18682408033)) (q (w 0xb651c88128057 0x13c200cc5fd0031 0x1be093812901e2 0x2b443bf84290575) (w 0x1c041bc830b0e96 0x247447088fb0356 0x1a603484f080e7 0x1ca420782b70349))) (q (q (w 0x27040d584830a56 0x1edc4b68981077e 0x23842768a290f5e 0x24744aa852111f6) (w 0x166c13040878032 0x1c5413d80d90632 0x1cb42ea81f90d92 0x26ac6698003079e)) (q (w 0x1c943e1865d12ba 0x1d2c53886bb12e2 0xde40d5874f0e8e 0x148447d894711c2) (w 0x97c3218019123a 0x11e416b8b428007 0x10b40018941038e 0x136427480690fc6)))) (q (q (q (w 0x11744aa88fb09aa 0x47c45284f1002a 0x1a24043880701da 0x6ac385400386c6) (w 0xc32f87af12da 0x238408f84f1002a 0x6448e852111f6 0x201c07689550c86)) (q (w 0x259a001c689010e 0x1924239816505ce 0x295a00ac13708a6 0x1f8c216801509aa) (w 0x3b400181a910aa 0x6448e852111f6 0x21c40389550c86 0x101c45240038d12))) (q (q (w 0x25540018069921a 0x23ec00c891d0d12 0x21e34480868007 0x29c43e1896f1149) (w 0x19a465288e2813b 0x71c01f8b3b05ae 0xd8c04e81ab1282 0x3b408f88290a46)) (q (w 0x584053409d923a 0x62c17c87e3066e 0x1354074880d130e 0x20a448e8363013a) (w 0xefc39481a4813b 0x1d7427483791302 0xd5c52c870115a2 0x148c216818b186a))))))) (q (q (q (q (q (q (w 0x27403440a78c86 0x255405387e310aa 0x20a404388070d12 0x247447088fb0006) (w 0x264403740038032 0xd944b04069921a 0x190c034806f89ca 0x1a634489550a42)) (q (w 0x21e4aa8c59100d 0x243204ec4b30861 0x190c043809d00de 0x1a4414852312aa) (w 0x247400183a100ee 0x2dc45f86890032 0x6a442a80148007 0x243440380ed023e))) (q (q (w 0x5626a84e509da 0x1ebc4c0828f12b9 0x255429086430cbe 0x5400c891d0d12) (w 0x22fc00180ff016e 0x6448e85db114a 0x5dc00a40038006 0x5a40648cc509aa)) (q (w 0x2434167880701da 0xbe44ae87c31382 0xafc45f8363066e 0x19fc4a985210006) (w 0x24744aa88fb080e 0x215401f40158032 0x30d414c87e3036e 0x270400a8829020a)))) (q (q (q (w 0x25743e287c31526 0x19fc4a9833705f2 0xafc45f825f06c6 0x255429088fb0006) (w 0x1a244528019123a 0x79c4864015917e 0x201c00a8077013a 0x6448e8003059e)) (q (w 0x1a244528955016e 0xe452829b117e 0x26f200ac0e10051 0xa60c884ed0c96) (w 0x4a2034c8550109 0x21663e806f802a 0x21e296812f0e09 0x13c2001c0030a89))) (q (q (w 0xa6c00140a793aa 0x12d40424003914a 0x22da042c7d110aa 0x9dc06e40af8d36) (w 0x1a6c40a40b581da 0x34e3468aac816f 0xa06cc5190739 0xa2c042402b8056)) (q (w 0x34c25a80b50fe6 0x3429080030d36 0x28cc57780858032 0x290400140e18006) (w 0x223c01380d281e3 0x2dc1bc85210d36 0x341208aef01c2 0x1fc2013c0030032))))) (q (q (q (q (w 0xa425a80b5816a 0x3407883790a42 0xac00c80030536 0x9c14d88971152) (w 0x9c14d88a9005a 0x4ea013c0030d02 0x147c15d402b8392 0x2743f9402d8a32)) (q (w 0x21432180b715e6 0x2bbc03b852101a6 0x1a6c00c800d08aa 0x148457340858006) (w 0x640068027010a 0x34e14d8084816f 0x34a070c00313fe 0xffc05a40d3804e))) (q (q (w 0x22a451c86431026 0x21405b80e101a6 0x22c2013c0271322 0xc34d802715b6) (w 0x72a013c0030d02 0xc01380858d32 0x123400140278032 0x9c00c800d080e)) (q (w 0x1de43928220816b 0x1ce439f85190a3e 0xde42dc8a85049e 0x111405e8241015e) (w 0x2d2057c0b309ca 0x66205ac0030d02 0x31c611865b054e 0x29c44b888350f86)))) (q (q (q (w 0x2bbc56286430e8e 0x139422280030d02 0x9c00c800d0166 0x93c29080ae816f) (w 0x9041bc80b70af6 0x3405984e50006 0xcf2057c0270032 0x22a205bc003016a)) (q (w 0x2dc063c37902a2 0x9c05a80af001a 0x21400186810032 0x157a042c0030032) (w 0x2612057c563085e 0x14840678a790652 0xb1c27280bd0c86 0x6400680270166))) (q (q (w 0x4a407f8504816b 0x14840e287f301ba 0x1a6c03b868115de 0x6400680b309ca) (w 0x21422a84bd004e 0x6400680070006 0x3400380b5010b 0x2b9c04240b58032)) (q (w 0x29e41dd80b4816f 0xb1c27280b70a42 0x9c0598007010a 0xc3408019001a) (w 0xa74001c0030d32 0x9e15080028033 0x22ca042c637113d 0x3c48740b58d2e)))))) (q (q (q (q (q (w 0x2d605a891e801f 0x249a04ac0951131 0x215a05bc5c31952 0x33e2d785b10de2) (w 0x34e4898025125d 0x1be2061c0c3114d 0x1e145bc8bff06d2 0x3c6283814a81c3)) (q (w 0x17ca05ac0b51225 0x15c00741158036 0x3e16f80b50146 0x219a05ac01b1221) (w 0xff4459411d89d2 0x4d63178002825f 0xc14e80270201 0x227a080c0031962))) (q (q (w 0x28dc09d41378032 0x37408681130352 0x52e03b821a8283 0x188205dc4a90175) (w 0x134c0344151853a 0x9c00c888e80d3 0x6434488a882c3 0x7a4037416382c2)) (q (w 0xe9c117816680df 0x3fc08b8483017e 0x215401f811f0cd2 0xc4c4098c350f9e) (w 0x237c52289c10a7a 0x257458b87c10f86 0xc23b833705f2 0xd8c08081630a42)))) (q (q (q (w 0x5840768019112a 0x10741988232817f 0x17d404685b118de 0x1fc405f82d7038e) (w 0x5841b1801908ee 0x47c3348014817f 0xd8c12d8855007e 0x237c40987cf04ea)) (q (w 0x13b4167828b144e 0x148400180bf18b2 0x58400c810102c6 0x7a400a8066817f) (w 0x1fc462c828b1026 0xe842598077013a 0x4040b18521017e 0x15c00c88a70032))) (q (q (w 0x12cc03740678006 0x19e033813480df 0x204c62c81410fe1 0x19c05fc49f02aa) (w 0x3b600c81630202 0xd8c0d48bc908f1 0x11bc0788ab5021a 0x21400a88a708e2)) (q (w 0x19c24f844f0092 0x64447859901da 0x101c4574027804e 0x197a033c29f1162) (w 0x1ebc39c80ed84da 0x9c00d88a8822f 0x225a0b2c0190006 0x3b20b3c019004e))))) (q (q (q (q (w 0x3b627289b312e2 0x1d7c66283a71129 0x7bc32184e501da 0x5940bc80270032) (w 0x59c00085990202 0x59e0b381710006 0x1ca40f5803d0dc1 0x1efc4b08cc51952)) (q (w 0x163c07687470ebe 0x111429081ef0c86 0xe84463889702f2 0x9c2cc810102ce) (w 0x6444c81650032 0x44407a8148807b 0x104c15540ed8952 0x1d451b83f50b92))) (q (q (w 0x3b4409852902c2 0xf1c1a58033084a 0x225c04a821f1402 0x95403b838d1822) (w 0x11dc042806b0952 0x4040138019007a 0x1bb2013c0030b32 0x6044b686e719aa)) (q (w 0xde43cf85e90526 0x57444a863d129a 0x148400c889f1142 0x40401380bd0006) (w 0xa74061403382c6 0xce0018033007b 0x644098c590fe1 0x1d434f81ca80eb)))) (q (q (q (w 0x58c0b0806f013a 0xc01e803300ee 0x12c5e84033826a 0x12e00180270066) (w 0x45a037c027026d 0x74c2c784450622 0x14840378019112e 0x190c32b80330006)) (q (w 0xcc00181510096 0xce09a8003007a 0x5bc02d403d8282 0x14a46418897089e) (w 0x153c3f888130312 0x22a42548077007a 0xc01980250032 0x14a426a8c3e8097))) (q (q (w 0x4fc409846f0c7a 0x1240aa885b002a 0x12c035849f089e 0xcc01280191152) (w 0x2fc03540498006 0x22a402488a70096 0xc01980250032 0x204c62c8bb28093)) (q (w 0x1dc01e854f0fe2 0xc8c024815d0952 0xcc01288a902c2 0xe01380190006) (w 0x64001869f1135 0x33544d0400382c2 0x107c36b4019877a 0xc079800300c6)))))))) (q (q (q (q (q (q (q (w 0x82013c003032e 0x121c17a40338006 0x80201ec00302da 0x9a401e40498006) (w 0x18c20f8289050a 0x9c32b80f30026 0x138404340278006 0x9ac073403d8896)) (q (w 0x16ec1bd404b8006 0x47426c86eb034a 0x158c1c282a7016e 0x15642908ca907d6) (w 0x1e7c4c087a112e2 0x16e32187a91382 0x5fc04c81450fa9 0x75c08c406b8306))) (q (q (w 0x46406f813a80df 0x102c16e803103ae 0x1b5c02e841b083e 0xc600180630bba) (w 0x1dc02f8b0104cd 0x12a4001806304aa 0x1894529849880bb 0xa0414282bf0416)) (q (w 0x127412386bf04d2 0x8f40898479009e 0x18c12282a5058a 0x190c013816d00ba) (w 0x275413340758006 0xa7c04a40858276 0x21403a8955010f 0x74402e8245054a)))) (q (q (q (w 0x65c0018063004e 0x1d600180330062 0xa143af80cb0529 0x91c3f18269098a) (w 0x21411e8479093a 0x17416588fb054a 0x13940b681d1100e 0x1d400d8635121a)) (q (w 0x18c0138031032e 0x1f4203ac0030066 0x214420823d04ca 0x744457844d0fe6) (w 0x914152801302da 0x65c001802700c6 0x1bc04240958006 0x106c0e8840b05ba))) (q (q (w 0x91415280950dae 0xc031802700ba 0x22fa02ec0750066 0x1d402e806f8026) (w 0x190c045405d8006 0x1eb403ac521053e 0x6c0b68031032e 0x256001805d004e)) (q (w 0xc0c00f819116e5 0x7e05984e50a42 0x43c18d806b048d 0x21413c847909c6) (w 0x744084807709be 0x1312035c00300c6 0x4943f181af136a 0x21411e810f18fa))))) (q (q (q (q (w 0x23ec25f8245054a 0x156403181d100d6 0x1394222867d1052 0x229400f89550166) (w 0x17423b8027121a 0x1f42035c003012a 0x31b424e875d19ca 0x5b403b87f308f2)) (q (w 0x190c290844500c6 0x2cc00d88c300ce 0xc01380131162 0xc035809f00ba) (w 0x176001806b00de 0x19e001868d032d 0x1dc13f406b80ba 0x190430d800300c6))) (q (q (w 0x1fea037c05d097a 0xde4290816d0052 0xd4c51988ed1222 0x17f4010863b004e) (w 0x115204ac0030d02 0x8aa04cc407003e 0x145c23c805f008e 0x214014823d021e)) (q (w 0x18c0b681d11016 0x8447f83790026 0x8c34089450bfa 0x19f4416800300ba) (w 0x1394340809915de 0x1ac0378095088a 0xc02e85fd0042 0x227c0638894808f)))) (q (q (q (w 0x1a0404a8047013e 0x1ac01185fd0042 0x86001805d00de 0x2432023c0b30c7d) (w 0x22c434c805d853e 0x8401389030026 0xc142406b8006 0x256001828880df)) (q (w 0x37a05bc00301f1 0xc07740bf8006 0x37e00180fa818f 0x67a073c00304d5) (w 0xc13440ef8006 0x3e600182f081eb 0x279a07dc0030771 0xc4f441018006))) (q (q (w 0x45e00182ec8213 0x100208cc00307b5 0xc101411d8006 0x4de001840a826b) (w 0x38a09fc003083d 0xc21540e38006 0x5260018438828b 0x117a0a8c003039d)) (q (w 0xc23041558006 0x58e00184a282c3 0x13420b2c003098d 0xc27741678006) (w 0x51e001814682d3 0xeda0b5c0030a1d 0xc35141718006 0x5e6001852682ef)))))) (q (q (q (q (q (w 0x15220bec0030a81 0xc2b0417f8006 0x60e00185708303 0x35a0c2c0030b15) (w 0xc12240d78006 0x4ce00181328313 0x16920c5c0030335 0xc0d941998006)) (q (w 0x67e00185ce8337 0x175a0d3c0030b55 0xc2b241af8006 0x6ce00189a88363) (w 0x30da0dbc0030bc5 0xc07941bd8006 0x6fe00185e481e7 0x65a0e1c0030bed))) (q (q (w 0xc06d41978006 0x716001861881b7 0x12220e4c00307b9 0xc12941cf8006) (w 0x3ae00180ea83a7 0x11aa0eac00303c5 0xc03141e38006 0x4e001801280c7)) (q (w 0x1a120f2c0030c01 0xc09541e78006 0x7ae00184ba8257 0x1052022c0030089) (w 0xc0e841fb8006 0x5b6001816c83a3 0x8220fec00309f1 0xc12c42018006)))) (q (q (q (w 0x7fe00181fe8407 0x42102c00304f1 0xc0ef40118006 0x8260018c9683bf) (w 0x50a021c0030085 0xc04f41438006 0x82e00182a4813f 0x65a001c0030189)) (q (w 0xa7c49540c58062 0x4c0e588b50bfa 0x17c2528b008397 0x18c0e88085047a) (w 0x28c05885a080bf 0x17c01982970986 0x1bc06581cb0d32 0x8f423c824701ea))) (q (q (w 0x4c0b681d1010a 0x18c2cc8021004e 0x48a02fc0c500d6 0x58412d813b017e) (w 0x88c49540b183d2 0x2494011803882c3 0x82a01cc05f0042 0xd8431b81cb804e)) (q (w 0x17c14f88b903d3 0x28c01980390026 0x2502019c06b0072 0x116a0f4c69903d2) (w 0x5b40ef82970696 0x25542bb8445004e 0x7a400686990d0e 0x17c4a0806b018a))))) (q (q (q (q (w 0x22fc01980390d32 0xe400980330d32 0x72c0ae8a268067 0x2d5406084f30312) (w 0x5b40cb81d10fe2 0x9c44b80630062 0x8444d8699114a 0xc6019809f0066)) (q (w 0x188401cc6991149 0xcc44d80270062 0x6c01c40318042 0xcc44d80311152) (w 0x7b2010c021004e 0x1a6447d402781ea 0x7bc02384228063 0xe605a890c8067))) (q (q (w 0x3da023c0d31255 0x1c023405f894a 0x7bc08a803280c7 0x1ae00988b08067) (w 0x3cc22780810345 0x840a380f10103 0x3a424f8080816b 0x29e2040c021028e)) (q (w 0x201a060c29f16aa 0xab203cc0c100f2 0x20a2060c66b119e 0x26040608813053e) (w 0x51c26a80790f5e 0x205407e87f2818b 0x190c04080c5013e 0x2d40a384d5032e)))) (q (q (q (w 0xbbc00540b5893e 0x22cc14f800c8017 0x226a05ac0b51132 0x243205ac0b502c2) (w 0x2d605a88b1105e 0x2fb4076861f02c9 0xc24f811110ca 0x8422780f30232)) (q (w 0x7ac126811e818b 0x44409980e301d6 0x3b6062882e81a7 0x3b607680c51219) (w 0x81a078c4b30161 0x31445940ed81da 0x2d605a80ed1162 0x1be06f81eb00dd))) (q (q (w 0x37e45985eb1239 0x3e40ce80350261 0x13542e4813303aa 0x19c42b181970c1e) (w 0x63446785290182 0x1e844b2889d0cd6 0x1ea44e0879f1302 0x1cda01ac0210c7a)) (q (w 0x49405f80c713ea 0x30601084a900ee 0x2a5c0c887850451 0x17243f887710e32) (w 0x2ddc0e9819701a6 0x4440608a8d112a 0x26cc4e080351026 0x117431e87a10f52))))))) (q (q (q (q (q (q (w 0xd6010889d017a 0x1dc069c7370251 0x297c46f838d0952 0x2d422e829f006a) (w 0x135420140358042 0x4cc0a2812b033a 0x3b64b280eb01f2 0x6f201ac03519b9)) (q (w 0xfc45f440f78dc6 0x7ac0428479027e 0x44c0868089018e 0x3f625480770182) (w 0x158c3af86111611 0x38c09c4113835a 0x64c41487e30222 0x4c607e88fa822b))) (q (q (w 0x91c11e8043007d 0x6640fe80f50276 0x13940cb80f903aa 0x3ac0c681148087) (w 0x10e021892a81f3 0x38c08ac1a9023d 0x44c29488290222 0x3ac09880f90086)) (q (w 0xc0c49b80b508ba 0x8401a892b114a 0xd422e81308087 0x15fc07b40e3816a) (w 0x259438c87710d5a 0x1d7c06880cd00aa 0x10b426280711492 0x3de1a8819109ce)))) (q (q (q (w 0xa0c09d84251651 0x47c06580bf018e 0x282065c49d10aa 0x1fc2f68217043a) (w 0x154354833f0f16 0xf8424c8373075e 0x2a1431b86110886 0x26cc4c087231282)) (q (w 0x34406685b90d86 0x1d9c3af875d0ec2 0x10b4262807101ee 0x139c4a380cb0fc6) (w 0x44449b83510322 0x14a429288290042 0x64407181130a2e 0x2f4021880709ce))) (q (q (w 0x2d449b88a50606 0xd601080351256 0x10e2b387bb0e79 0x6043d080ed032d) (w 0x9cc4578a7b0c7a 0x8445b88b50176 0x15601a80b5117e 0x34a038c18b0369)) (q (w 0x1dc2548175071a 0x31c4fa407f8042 0x4440928491017e 0x320c28b8529102a) (w 0x12a403b807100fe 0x1fe3f988b508ba 0x1a9c070814f0241 0x3bc10786dd0dc6))))) (q (q (q (q (w 0x740fc82bf026e 0x1dc40a289c10666 0x1ea40cb89b30e32 0x29ec31e81810f42) (w 0x22dc03f8273115e 0x22d43f984e71176 0x223c05e80550042 0xd605a8035117e)) (q (w 0x25415a81fb03d9 0x7f409d80bf02c6 0xd601a80de80ab 0x3cc09d81eb0129) (w 0x7ac09d407f836e 0xd600980348143 0x1f6168807d02b5 0x27ea05ac1eb08f1))) (q (q (w 0xd205dc34f1462 0x18fc01a40bf8bfa 0xb2c0dc4035817e 0x8432a8936817f) (w 0x1b41c5813a81a3 0x312c12480fb0362 0x23a036c4b3032a 0x8640dd83cf0db6)) (q (w 0x2b4216874f05d2 0x6ac1bc85b9059a 0x2a4212806d11f6 0x11dc26a84db09d6) (w 0x251c2b980bd0a42 0x22fc18188070322 0x35401a8829020a 0x6440688829020a)))) (q (q (q (w 0x22fc181819b100e 0x1fa036c03500ae 0x215437d82d3026e 0x159c1e484250fc6) (w 0x3c447d8ccb0eba 0x22fc0c8830300da 0x3cc0cd8057100e 0xc12036c0350a42)) (q (w 0xd423b890d053e 0x65c059806d011f 0x195c350406d806a 0x1b6335806d0153) (w 0x4dc0f680f5034d 0xe6a056c1c7040a 0x8e42d88717080a 0x1c44107808d0bea))) (q (q (w 0xafc09b8043134a 0x1f8c03f88fb085a 0x2b442a823d00ee 0x22fc4a081910606) (w 0x11dc0cd8057100e 0x23c01a806d0a42 0x10e01a80b3032e 0x71c102802702a9)) (q (w 0x10c33580a8804f 0xd41e088a48087 0x1ccc057406d8086 0xfac66c82f70032) (w 0x7dc4b687791382 0xbf42e185e912e2 0x25343d0879f0f52 0x16dc2b9863d162e)))))) (q (q (q (q (q (w 0x2f444e86430a42 0x16c31e40198042 0x1f3c46f88950326 0x227c013885500ee) (w 0x14841ff87f10042 0x7ac0b9405b8c86 0x13740e3881301ae 0xacc44f858f00ee)) (q (w 0x3ac321865708ee 0x6402d80750042 0x1b4452888f017a 0x19c00cc043006a) (w 0x9bc21982c88087 0x4745f681d701d2 0x1bc05b8155038a 0x144463c405b8042))) (q (q (w 0x3cc07d81650492 0x2ac36040678042 0x27040d780f100ce 0x148423b89d70f86) (w 0x6cc0378023006a 0x187432b861f00b6 0x19e25a80210c82 0x6cc02d80711019)) (q (w 0x187c0f582bf17da 0x2b7c0bc816b0c3a 0xd403384b501e6 0x10c00c80210cae) (w 0x187430f805a80cf 0x304202dc4b1147a 0x5940f580ff18ba 0x187c03b80eb03c6)))) (q (q (q (w 0x7c3fd406d8042 0x12f40368640803f 0x41436a80b880db 0x120c1e782c10242) (w 0x335418f85e91342 0x24242dc8cc106f2 0x2644768353120a 0x27041f5801f00da)) (q (w 0x1f043e18971148a 0x14844eb83ff0f7e 0x8405e86430c76 0x1b625e80b0803f) (w 0x22c40a98099102a 0x640338035003e 0x16c045401f8086 0x7ac0d7405b8cae))) (q (q (w 0x8456f81790c3a 0x19c02d888e80cf 0x6401a86430a42 0x204a02dc01f0086) (w 0x19e32184dd00da 0x227444f824f1129 0x8c29080670042 0xd4447889709ca)) (q (w 0x64021801f00b6 0x11441af800a8033 0x2e07d84750c4a 0x7e45f80571181) (w 0x2292021c0db12a5 0x4c00c405b8186 0x19e0ed803e8033 0x1e00c80070069))))) (q (q (q (q (w 0xe3c027810d0141 0x10f412480770182 0x48a00cc4a50082 0xd740a1403584ee) (w 0x1a6449b40418042 0x10601080070082 0x13e09387950499 0x1b6252811102fa)) (q (w 0x237c00cc14b0031 0x22409240718042 0x4c34c88be80eb 0x23e25281408117) (w 0x1a4c0034099800e 0x46463a8bec8143 0x225c057c44f0153 0x1fc444a81c30202))) (q (q (w 0x65c14f84a50032 0x2bc48640b78042 0x2be01084a50212 0x55c1e786e50411) (w 0x15cc626834f03ea 0x7c410440b98596 0x1e2433084670dbe 0x69410b85d3069e)) (q (w 0x2e7429b852f0172 0x1dcc19689d707c2 0x1ed438986d91302 0xd4403c87b90f5e) (w 0xb2c01880af09e6 0x229400c8187060e 0x2dc4a38829100e 0x2f40208099000e)))) (q (q (q (w 0x28605081970c86 0x2a204dc09b000d 0x70c458844f01e6 0x129400c87f3115e) (w 0x1f02054c0210026 0x2a404d40b78762 0x1c050808b000e 0x1c03680410132)) (q (w 0x24742f5812e8133 0x1c34c80990137 0xa7c05481968133 0x23c00380710d26) (w 0x1c604c8041000e 0x2d2047c0891199 0x8d428b808f13aa 0x1c4c4c0832d13ae))) (q (q (w 0x250403c87b90f5e 0xc405785b909e6 0x229400c8187060e 0x1b40cb82cb1052) (w 0x1a4c0458807094a 0x1c4003804100be 0x6600386990132 0x1c00c86990135)) (q (w 0x204c5a980c28033 0x3cc01a405f88ee 0x29c06e4035895e 0x614126406d8406) (w 0x1c60fe84f1033e 0x8f42b682a90275 0x2c203cc1c713aa 0x1e2045c8fb1326))))))))) (q (q (q (q (q (q (q (w 0xafc08b81b909aa 0x2fa036c06d00e2 0x3c021407189e6 0x59a007c4770ab2) (w 0x5409d811d10c2 0x205200ac06f00fe 0x1dc09440438026 0x23e25680f300f3)) (q (w 0x11dc059805d00b5 0xf54045882880bb 0x80414b818f121a 0x11dc2ac83a1011e) (w 0x2dc44a408b800e 0x64020829f00be 0x27ac1ba848480bf 0x73c109831f0886))) (q (q (w 0x4b436d8971148a 0x1f0426a84e109ea 0x2d0432787c50f7e 0x4145a981871656) (w 0x20a418182cb0a6a 0x251c45288070062 0x1a4c0cb864300be 0x1c02080350076)) (q (w 0x17e00c808b017a 0xa4414685bf168d 0x2662228573002e 0x25040368071052d) (w 0xc422280590132 0x63c32188a5121a 0x1564045805f00ba 0x1c00c84770082)))) (q (q (q (w 0x1a018c0070d32 0x132c0214041811e 0x1c009803504e6 0x22fa02cc09f0042) (w 0x10402c405d8026 0x1ac003805d001e 0x64003805d0146 0x1e00386990062)) (q (w 0x13c04480c713d9 0x1dc04e400f82fa 0xc6010864c8033 0xf9a020c007010d) (w 0x1c043804f800e 0x1cc03b8c3280b3 0x18c05588070a46 0x20a434981050336))) (q (q (w 0x11dc02b805b0212 0x11740cb803100b2 0x6fc0b74059800e 0x314006405b83d6) (w 0x16c278405f8082 0x42403b84b3024a 0xd6441f405b88ba 0x7ec0f680970382)) (q (w 0x254087823d01ea 0x1ae03f81a702d6 0x16402f8057009d 0x2cc0434059832e) (w 0x13c00380590072 0x5a403a404f832e 0x1dc50180fd01e6 0x144a02cc041123a))))) (q (q (q (q (w 0xc040814702b2 0x2e2c044400393de 0x3ac2b4811f084a 0x444065405f81f2) (w 0x175418b81f280db 0x1e44108823b0bde 0xc04041832d0dee 0x6442b4806d1052)) (q (w 0x215402f88070596 0x29426287e3093a 0x1c3c390875f0ef6 0xe4272835103a6) (w 0x16447d85b90006 0x195c05e85990ab2 0x25544a38031009e 0x1c02088a5123a))) (q (q (w 0x11c252800e8007 0x1c020891d0006 0xaec01687568007 0x1a41e487ce808f) (w 0x204c45480bd005a 0x90c15d4059800e 0x164003818d03b2 0x270400c8895069e)) (q (w 0x1e7c3d489650ef2 0xec031863d0f42 0xe40278573017a 0xc01885b70002) (w 0x225202cc007053e 0x204c38e80f10576 0x147c4b289710ef2 0x30f43d0879f0a46)))) (q (q (q (w 0x13b431e80d9189e 0x1c2db80bd0322 0x14cc3c188a280bf 0x1de41a782bb080a) (w 0x1e7c4b2803d12da 0x23c44a825d0f42 0x12bc0e480351026 0x1fc45aa805f00c6)) (q (w 0x2f414f810100b2 0xe402786570ae6 0xc01885b70002 0x212000c0070042) (w 0x47c278810b03d6 0xd603b80eb0126 0x13c401ec1eb04cd 0xdfc0144059821e))) (q (q (w 0x4ac03540298a3e 0x3ac024811480bf 0x2b4428b81828093 0x1a406487e30326) (w 0x134c0ff831d03c2 0x13c4037800712aa 0x1a647d804901fe 0x281a035c0070b41)) (q (w 0x6440384ed0c96 0x2294001804f0a46 0x66000805b1052 0x1c00c808f00c5) (w 0x24a411b832c8033 0xea439c82fb0e26 0x1abc06680e500fa 0xe9403d83cf0df2)))))) (q (q (q (q (q (w 0xb2c06c84e5088a 0xd2c048406d8322 0x1dc065849d087e 0x25c40048b3880e3) (w 0xe040d084810e8e 0x13942228573020e 0x1dc02c80708013 0x1b43f18035100e)) (q (w 0x201c16580290012 0x139433e8829006a 0xc40278573017a 0x22944a3859908ee) (w 0x6401c84450002 0x18a00cc0070006 0x400c803580d6 0x26bc15d4019800e))) (q (q (w 0x133c38080bb0356 0x15cc082818d0a46 0x1c47d85b908ee 0x1f8c07f84d680b3) (w 0x270432f84c51346 0x1dec3c0897114e2 0x64406c80bb0576 0x201c15f84ed0052)) (q (w 0x164414806900be 0x11dc0278573017a 0x16e445289550b32 0x6447d83790062) (w 0x1c00080f30006 0x1660038001006a 0x2a1400e84f302ed 0x89c3bd89b31096)))) (q (q (q (w 0x6840818291168e 0x16401c8445002e 0x15cc00c88fb0b72 0x2294001804f0062) (w 0x1eb2000c0070002 0x3a40b84003800e 0x12c0e689d10676 0x9c026806508a6)) (q (w 0x274c03c4017800e 0xa7c22e81010742 0x33a00cc0030036 0x1240af881b11b6) (w 0x45c08d8167011a 0x8f403f802b0276 0x17c4013805313aa 0x84319801b01e6))) (q (q (w 0x4ec0738014803b 0x564ea823d04b6 0xf243e78855004d 0x9743d489c10a46) (w 0x1c9c00e8021113a 0x97401d87a900c6 0x227444f88950fe2 0x6c0208001053e)) (q (w 0x8400380190006 0x17c424e860c8063 0x198c3e784250ba2 0x13b40c88841189e) (w 0x1a1c031403b8596 0x9743d089710076 0x227444f88df112a 0x65c00c8031053e))))) (q (q (q (q (w 0x6c000804100ae 0xe01080070006 0x14422b813d03d9 0x79c044813b03f6) (w 0x18cc02281fd012a 0x1c075891d12aa 0x215426287e28033 0x45c35a81c70ebe)) (q (w 0x168c1a88019057e 0x23ec49b808106a6 0x18c33d895300c2 0x25044aa891d0d0e) (w 0x6601080070002 0x3e48e89ef001d 0xbc33482af00a9 0x71c102803f03da))) (q (q (w 0x1f8c28b8855093a 0x1ad43af84c50ac6 0x13b4007835306a2 0x6440382cb0322) (w 0x18c47d867b12a6 0x18cc49b868700c2 0x24744aa80011282 0x3e0018021000e)) (q (w 0x13240a481350ca1 0x48c0a880ad0a22 0x1dc259804d0016 0x2554319805b002e) (w 0x2b4a005c00701e6 0x27444148373020a 0x64c21681cd0092 0xac3f1804b0236)))) (q (q (q (w 0x275411e88550276 0x3cc4528955004e 0x250423b800b11f6 0x156419180030002) (w 0x2e0038021001e 0x3d403784f1023d 0x540e3820503da 0x25044aa80f30cf6)) (q (w 0xc00583230002 0xd044a94015800e 0x20a408285230cf6 0x2c4038191002a) (w 0xc00788a512aa 0x8941e1400b800e 0xe4c0bd83730ebe 0x644165851717d6))) (q (q (w 0xc6c40386511582 0x71c10281ff1506 0x19f4414863300ee 0x229423b803309ca) (w 0x3c0058353088a 0x255400089410be2 0x49a00ac0070006 0x1f8c42a817f09e2)) (q (w 0x2a144d9875f098a 0x20a449b88fb097e 0x11dc01984e50cfa 0xd4c22288a50ab2) (w 0xc00780010016 0xd400a8021000e 0x5e2000c0070006 0xe003845d06da))))))) (q (q (q (q (q (w 0x1f9c03888cb0195 0x67c405802900da 0x4ec01b823d0017 0x253c0fe81e50b96) (w 0xcc01189450ae6 0x111433e882d1276 0xc2f9814d1222 0x434c892f0bfa)) (q (w 0x772007c021000e 0x1f9c47f842d0b72 0x24ec029885500ee 0x2a00ac021000e) (w 0x19f44168573129e 0x3c15f8009088a 0x53400a893b0066 0xc48885fd0be6))) (q (q (w 0x8c4a28699125e 0x2601080070002 0x2412d810f0079 0x111433e882d002a) (w 0xc48885f3029a 0x1a6449785fd001a 0x251445480bd0c76 0xe00380010046)) (q (w 0x7b409d81c100cd 0x3d407381fb03d6 0x434080028013 0x400988c28003) (w 0x26dc0944003800e 0x4457807701e6 0x2e00980070072 0x7442a85230d15)))) (q (q (q (w 0x361d08001004e 0x3fc08280490085 0x15cc1a7802d0f56 0x941e6800d1172) (w 0xe840008273116e 0x223c05e8021000e 0x1e844b283cd003e 0x2704393879f0ef2)) (q (w 0x445b825d0f52 0x360108003004a 0x141a78427008d 0x142a002c0070ae6) (w 0x19dc3d181670a2e 0x4ec09a82bf0562 0x19a40f580090022 0x81401f847903da))) (q (q (w 0x22e40e386330be2 0x3cc42a8151000a 0x22dc01283cd00ae 0x1fcc27683a104e6) (w 0x8400087d1093a 0x1c9c00687f31082 0x1ea44b2896d0ef2 0x9cc12e87a10f3e)) (q (w 0x2f444788b7003e 0xc01283cd0742 0x17400980210002 0x1c01c800b0002) (w 0x45bf8002800b 0x172002c0050026 0x1422e801b0002 0x1a0446140038006))))) (q (w 0x4c00380010006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h76 h80 h81 h91 h116 h120 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3953,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2194 u44 44) u59 59),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1559,Z2366,Z3579⟩,⟨(R Z774 u80 80),Z1785,Z2553,Z3791⟩⟩,⟨⟨⟨Z61,Z3972,Z61,Z61⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z377,(R Z4059 u91 91),Z377,Z377⟩,(R u28 Z1407 28),Z2254,(R u128 Z3313 128)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4132,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R Z1601 u91 91),Z2388,Z3653⟩,⟨Z920,Z1818,Z2606,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),Z2059,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1504,Z2276,Z3390⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R u37 (R u1 Z1678 1) 37),Z2414,Z3713⟩,⟨Z968,Z1866,(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4025 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1245 57),(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u76 Z489 76),Z4097,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1537,Z2339,Z3491⟩,⟨Z717,Z1750,(R Z2457 u44 44),Z3760⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2792 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z296 u69 69),Z4047,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2201,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R Z533 u12 12),Z4118,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1566,Z2373,Z3604⟩,⟨Z781,Z1797,(R Z2567 u58 58),Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2022,(R u121 Z2944 121)⟩,⟨⟨(R Z401 u80 80),(R Z4064 u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1458 21),(R u76 Z2258 76),Z3321⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4136,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,(R u28 Z1612 28),Z2392,Z3661⟩,⟨Z925,Z1828,Z2636,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1219,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,Z1515,(R u101 Z2304 101),Z3420⟩,⟨⟨(R Z668 u69 69),Z4157,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2421,Z3719⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1870 u116 116),(R u101 (R u85 Z2736 85) 101),Z3897⟩⟩,⟨⟨⟨Z179,(R Z4029 u20 20),Z179,Z179⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R u76 Z496 76),Z4101,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1541,Z2343,Z3505⟩,⟨(R Z721 u80 80),Z1758,(R (R Z2461 u44 44) u64 64),Z3769⟩,⟨(R u85 Z1068 85),(R u37 Z1907 37),Z2823,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨⟨Z331,(R Z4051 u91 91),Z331,Z331⟩,(R u28 Z1349 28),Z2218,(R u128 Z3303 128)⟩,⟨⟨(R u76 Z545 76),Z4123,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1574,Z2378,Z3618⟩,⟨Z793,Z1801,(R (R Z2589 u116 116) u122 122),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R Z2035 u56 56),(R u121 Z3028 121)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,(R u85 Z1481 85),Z2263,Z3328⟩,⟨⟨(R Z640 u5 5),Z4141,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u128 Z1636 128),Z2399,Z3668⟩,⟨(R Z930 u81 81),(R Z1842 u44 44),(R Z2643 u116 116),Z3874⟩⟩,⟨⟨⟨Z139,(R Z4017 u20 20),Z139,Z139⟩,(R u120 Z1223 120),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,Z1520,(R u101 Z2320 101),Z3430⟩,⟨⟨Z674,Z4161,Z674,Z674⟩,Z1726,Z2427,Z3735⟩,⟨Z1027,(R u101 Z1889 101),Z2753,Z3903⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4034 u91 91),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1288,(R Z2167 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z500 76),Z4105,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1545,Z2347,Z3521⟩,⟨Z747,Z1763,Z2488,Z3776⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R u120 Z2837 120),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z344,(R Z4055 u91 91),Z344,Z344⟩,(R Z1367 u59 59),Z2222,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u76 Z595 76),Z4127,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1588,Z2383,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),Z1812,Z2594,Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,(R u120 Z2049 120),(R Z3050 u91 91)⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1490 85),(R u76 Z2267 76),Z3337⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,Z1659,Z2406,Z3707⟩,⟨Z954,Z1848,Z2650,Z3879⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4021 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u120 Z1227 120),(R u121 Z2109 121),Z3166⟩,⟨⟨(R Z481 u12 12),Z4089,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1530,Z2332,Z3458⟩,⟨Z695,Z1732,Z2435,Z3752⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1894 101),(R Z2776 u56 56),Z3907⟩⟩,⟨⟨⟨Z190,Z4038,Z190,Z190⟩,Z1305,Z2185,(R u128 Z3291 128)⟩,⟨⟨Z504,Z4109,Z504,Z504⟩,Z1553,Z2356,Z3560⟩,⟨Z767,Z1773,(R Z2537 u81 81),Z3784⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),(R u120 Z2842 120),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1107 85),(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),(R u128 Z3296 128)⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,Z1560,Z2368,Z3582⟩,⟨(R Z775 u80 80),Z1787,(R Z2562 u58 58),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z378,(R Z4060 u91 91),Z378,Z378⟩,(R u28 (R (R Z1415 u12 12) u20 20) 28),Z2255,Z3317⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4133,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1606,Z2389,Z3654⟩,⟨Z922,Z1819,(R Z2615 u59 59),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,Z2064,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,(R u37 Z2290 37),Z3399⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,(R u101 (R u65 Z1692 65) 101),Z2415,Z3715⟩,⟨Z969,(R Z1867 u116 116),(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4026 u20 20),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1248 57),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z491,Z4098,Z491,Z491⟩,Z1538,Z2340,Z3495⟩,⟨(R Z718 u80 80),Z1752,(R (R Z2458 u44 44) u64 64),Z3762⟩,⟨(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2797,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R Z297 u69 69),Z4048,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1342 28),Z2205,(R u128 Z3300 128)⟩,⟨⟨(R u76 Z539 76),Z4119,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1569,Z2374,Z3611⟩,⟨Z786,Z1798,Z2577,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3979,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z403 u80 80),Z4065,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1467 21),(R u76 Z2259 76),Z3322⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,(R u28 Z1618 28),Z2394,Z3663⟩,⟨Z926,Z1830,Z2639,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1516,(R u101 Z2310 101),Z3424⟩,⟨⟨(R Z669 u69 69),Z4158,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1712,Z2424,Z3721⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4031 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),Z2161,Z3211⟩,⟨⟨(R u76 Z497 76),Z4102,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1542,Z2344,Z3506⟩,⟨(R Z723 u80 80),Z1760,Z2462,Z3773⟩,⟨(R u85 Z1073 85),(R u37 Z1908 37),Z2824,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3965 u91 91),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨Z334,(R Z4052 u91 91),Z334,Z334⟩,Z1353,Z2219,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u76 Z547 76),Z4124,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1582,Z2379,Z3619⟩,⟨Z797,Z1808,(R (R Z2591 u116 116) u122 122),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3985 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u120 Z2043 120),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1484 85),(R u76 Z2264 76),Z3329⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u128 Z1641 128),Z2400,Z3670⟩,⟨(R Z932 u81 81),(R Z1843 u44 44),(R Z2644 u116 116),Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4018 u20 20) u91 91),Z141,Z141⟩,(R u120 Z1224 120),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,Z1521,Z2325,Z3446⟩,⟨⟨Z677,Z4165,Z677,Z677⟩,Z1727,Z2428,Z3737⟩,⟨(R Z1036 u92 92),(R u101 Z1890 101),Z2770,Z3904⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4035,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1294,(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4106,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1546,Z2348,Z3524⟩,⟨Z749,Z1765,(R u57 Z2490 57),Z3778⟩,⟨(R u21 Z1078 21),(R u37 Z1915 37),(R u120 Z2838 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨Z346,(R Z4056 u91 91),Z346,Z346⟩,(R u28 Z1395 28),Z2251,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u76 Z600 76),Z4128,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1595,Z2385,Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,Z2595,Z3840⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2053 120),Z3052⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1493 85),(R u76 Z2268 76),Z3339⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,(R u37 (R u1 Z1666 1) 37),Z2408,Z3708⟩,⟨Z956,Z1851,Z2655,Z3880⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4022 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1228 120),Z2112,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z482 u12 12),Z4090,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1532,Z2333,Z3467⟩,⟨Z697,Z1735,Z2437,Z3756⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1895 101),(R Z2777 u56 56),Z3908⟩⟩,⟨⟨⟨Z258,Z4039,Z258,Z258⟩,(R Z1313 u58 58),Z2188,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z505,Z4111,Z505,Z505⟩,Z1554,Z2358,Z3566⟩,⟨(R Z771 u80 80),Z1774,Z2541,Z3786⟩,⟨(R u21 Z1085 21),(R u101 Z1936 101),Z2849,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),Z1958,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R (R Z1338 u92 92) u122 122),(R Z2196 u59 59),(R u128 Z3297 128)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1562,Z2369,Z3591⟩,⟨Z776,Z1788,(R Z2563 u58 58),Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z385,(R Z4062 u91 91),Z385,Z385⟩,Z1447,(R u76 Z2256 76),Z3318⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4134,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u28 Z1607 28),Z2390,Z3656⟩,⟨Z923,Z1821,(R Z2616 u59 59),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1217 120),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1510,(R u37 Z2296 37),Z3412⟩,⟨⟨Z660,Z4153,Z660,Z660⟩,(R u101 (R u65 Z1698 65) 101),Z2418,Z3716⟩,⟨Z972,(R Z1868 u116 116),(R u37 (R u21 Z2719 21) 37),Z3886⟩⟩,⟨⟨⟨Z177,(R Z4027 u20 20),Z177,Z177⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),(R u128 Z3199 128)⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,Z1539,Z2341,Z3496⟩,⟨(R Z719 u80 80),Z1753,(R Z2459 u64 64),Z3763⟩,⟨(R u85 Z1064 85),Z1905,Z2804,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u37 Z1962 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1344 28),Z2214,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u76 Z542 76),Z4121,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1571,Z2376,Z3613⟩,⟨Z787,Z1799,Z2586,Z3822⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),Z2029,(R u121 Z3026 121)⟩,⟨⟨(R Z404 u80 80),Z4066,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1470,Z2260,Z3325⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,(R Z1630 u64 64),Z2395,Z3665⟩,⟨Z927,(R Z1839 u44 44),(R Z2641 u116 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨⟨Z466,Z4083,Z466,Z466⟩,Z1518,(R u101 Z2311 101),Z3425⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,Z1723,Z2425,Z3722⟩,⟨Z1018,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101),Z3901⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4032 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1280 121),(R Z2164 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z498 76),Z4103,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1543,Z2345,Z3517⟩,⟨Z724,Z1761,(R u128 Z2467 128),Z3774⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R Z2829 u56 56),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z335,(R Z4053 u91 91),Z335,Z335⟩,Z1355,Z2220,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,Z1583,Z2381,Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R Z2592 u122 122),Z3830⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,Z1182,(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z411 1),Z4070,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1487 85),(R u76 Z2265 76),Z3331⟩,⟨⟨(R Z644 u5 5),Z4143,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u128 Z1647 128),Z2401,Z3689⟩,⟨(R Z934 u81 81),(R Z1844 u44 44),(R Z2645 u116 116),Z3876⟩⟩,⟨⟨⟨Z148,(R Z4019 u20 20),Z148,Z148⟩,Z1225,(R u121 Z2102 121),Z3155⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,Z1527,Z2329,Z3449⟩,⟨⟨Z683,Z4166,Z683,Z683⟩,Z1728,Z2429,Z3739⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1891 101),Z2771,Z3905⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,Z1296,(R Z2169 u122 122),(R u128 Z3247 128)⟩,⟨⟨Z502,Z4107,Z502,Z502⟩,Z1550,Z2349,Z3525⟩,⟨Z761,Z1770,Z2511,Z3780⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),(R u120 Z2839 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1145 21),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),(R Z4057 u91 91),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1398 28),Z2252,(R u128 Z3309 128)⟩,⟨⟨(R u76 Z606 76),Z4130,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1599,Z2386,Z3645⟩,⟨Z883,Z1814,Z2600,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,(R u120 Z2054 120),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1496,(R u76 Z2269 76),Z3341⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3710⟩,⟨(R Z957 u20 20),Z1859,Z2661,Z3881⟩⟩,⟨⟨⟨Z173,(R Z4023 u20 20),Z173,Z173⟩,Z1235,Z2117,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z486 76),Z4092,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1533,Z2335,Z3488⟩,⟨Z705,Z1737,Z2444,Z3758⟩,⟨(R u21 Z1049 21),(R u101 Z1896 101),(R u120 Z2790 120),Z3910⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1319,(R (R Z2191 u44 44) u59 59),(R u128 Z3293 128)⟩,⟨⟨Z510,Z4112,Z510,Z510⟩,Z1557,Z2361,Z3569⟩,⟨(R Z772 u80 80),Z1775,Z2547,Z3787⟩,⟨(R u21 Z1086 21),(R u101 Z1937 101),Z2850,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u120 Z2895 120)⟩,⟨⟨Z293,Z4045,Z293,Z293⟩,(R Z1339 u122 122),Z2198,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,Z1563,Z2372,Z3598⟩,⟨Z780,Z1796,(R Z2565 u58 58),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2016,(R u121 Z2943 121)⟩,⟨⟨(R Z400 u80 80),(R Z4063 u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1449 21),Z2257,Z3319⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4135,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1609,Z2391,Z3658⟩,⟨Z924,Z1824,(R Z2618 u59 59),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1218 120),(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,Z2299,Z3415⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,(R u101 (R u65 Z1703 65) 101),Z2420,Z3718⟩,⟨Z981,(R Z1869 u116 116),(R u37 (R u21 Z2720 21) 37),Z3896⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4028 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1256,(R Z2142 u58 58),(R u128 Z3200 128)⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,Z1540,Z2342,Z3500⟩,⟨(R Z720 u80 80),Z1754,(R (R Z2460 u44 44) u64 64),Z3764⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),Z2806,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3963 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨(R Z323 u5 5),(R Z4050 u91 91),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 Z1347 28),Z2217,(R u128 Z3302 128)⟩,⟨⟨(R u76 Z543 76),Z4122,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1572,Z2377,Z3615⟩,⟨Z792,Z1800,(R (R Z2588 u116 116) u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3981 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R Z2034 u56 56),(R u121 Z3027 121)⟩,⟨⟨(R Z405 u80 80),Z4067,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1475 85),(R u76 Z2262 76),Z3327⟩,⟨⟨Z622,Z4140,Z622,Z622⟩,Z1634,Z2398,Z3666⟩,⟨Z929,(R Z1840 u44 44),(R Z2642 u116 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,Z1519,(R u101 Z2317 101),Z3427⟩,⟨⟨Z672,Z4160,Z672,Z672⟩,Z1724,Z2426,Z3724⟩,⟨Z1021,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z183,(R Z4033 u20 20),Z183,Z183⟩,(R (R Z1282 u81 81) u91 91),(R Z2166 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4104,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1544,Z2346,Z3519⟩,⟨Z727,Z1762,Z2472,Z3775⟩,⟨Z1076,(R u37 Z1911 37),(R Z2830 u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z343,(R Z4054 u91 91),Z343,Z343⟩,Z1358,Z2221,(R u128 Z3306 128)⟩,⟨⟨(R Z564 u91 91),Z4126,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1587,Z2382,Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R (R Z2593 u116 116) u122 122),Z3833⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1190,Z2048,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z414 1),Z4071,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1488 85),Z2266,Z3333⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,(R (R Z1653 u80 80) u92 92),Z2402,Z3694⟩,⟨Z936,Z1846,Z2649,Z3878⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4020 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u120 Z1226 120),(R u121 Z2106 121),Z3158⟩,⟨⟨(R Z480 u12 12),Z4088,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1529,Z2330,Z3454⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,Z1729,Z2430,Z3746⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1892 101),Z2773,Z3906⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4037,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u28 Z1300 28),Z2170,Z3263⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1551,Z2353,Z3550⟩,⟨Z762,Z1771,(R u121 Z2516 121),Z3782⟩,⟨(R u21 Z1081 21),(R u101 Z1933 101),(R u120 Z2841 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R Z352 u69 69),(R Z4058 u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1401 28),(R u76 Z2253 76),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4131,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R Z1600 u91 91),Z2387,Z3652⟩,⟨(R Z904 u20 20),Z1817,Z2601,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,(R u120 Z2056 120),(R u128 Z3084 128)⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1500,Z2270,Z3352⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,(R u37 (R u1 Z1677 1) 37),Z2413,Z3712⟩,⟨(R Z959 u20 20),(R Z1865 u116 116),Z2700,Z3882⟩⟩,⟨⟨⟨Z174,(R Z4024 u20 20),Z174,Z174⟩,(R u57 Z1239 57),Z2135,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4094,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1536,Z2336,Z3489⟩,⟨Z707,Z1749,(R (R Z2456 u44 44) u64 64),Z3759⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2791 120),Z3911⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,Z1331,(R (R Z2193 u44 44) u59 59),(R u128 Z3294 128)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1558,Z2362,Z3570⟩,⟨(R Z773 u80 80),Z1782,Z2548,Z3789⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),Z2852,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
