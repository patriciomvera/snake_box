import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550824083) (lf 15504023779) (lf 3539321)) (node (lf 6493974569610265067656) (lf 35738356211743) (lf 140203773452463) (lf 15301640227)) (node (lf 10478020865789331144716) (lf 98531217785703672605851654) (lf 17249067257) (lf 786499)) (node (lf 1532077) (lf 53331750363153) (lf 3506485) (lf 1532077))) (node (node (lf 9463472261) (lf 1396146674501730326) (lf 127008828350631) (lf 9664225296)) (node (lf 14161240211) (lf 105015911309471) (lf 141303419363505) (lf 1376363)) (node (lf 106113677910161) (lf 44535120453641) (lf 3260675) (lf 125357748158536)) (node (lf 12684992653) (lf 1777861) (lf 3227973) (lf 12684992653))) (node (node (lf 11208302727) (lf 8120705081) (lf 893035) (lf 14362001436)) (node (lf 5838725143) (lf 106115557105825) (lf 2039929) (lf 131953475846196)) (node (lf 810742502202318980) (lf 972891882211803272) (lf 3277079) (lf 15435874400)) (node (lf 12819226791) (lf 999917878962176150) (lf 3424599) (lf 12819226791))) (node (node (lf 92918464454789) (lf 35738221977629) (lf 1957999) (lf 117658348077086)) (node (lf 963857191810515078) (lf 42336097181701) (lf 1941693) (lf 12885450816)) (node (lf 819750800968704134) (lf 16040730831) (lf 3211559) (lf 139653412798566)) (node (lf 132504104607919) (lf 69825498701903) (lf 3539303) (lf 132504104607919)))) (node (node (node (lf 1204357) (lf 103915996995749) (lf 129757741858980) (lf 3359103)) (node (lf 7674638256168252850312) (lf 69823216705591) (lf 9372026984762365821102) (lf 16643981347)) (node (lf 1279055281468375052) (lf 113812943986823) (lf 141304358969537) (lf 15435874371)) (node (lf 128655344124076) (lf 114912858284177) (lf 3506487) (lf 128655344124076))) (node (node (lf 11074183301) (lf 104465887019174) (lf 130857387475110) (lf 9664462864)) (node (lf 3556941843) (lf 140200551833775) (lf 9445818464107209818288) (lf 17047027838)) (node (lf 319523) (lf 12101424440460528091144) (lf 3416479) (lf 131954818023496)) (node (lf 3288719399) (lf 118761350267028) (lf 3375433) (lf 3288719399))) (node (node (lf 13355901063) (lf 12685107355) (lf 1925347) (lf 876572)) (node (lf 47832446984211) (lf 9445602264933595480224) (lf 17181909208) (lf 12214362166)) (node (lf 56628540203047) (lf 5436448837) (lf 3473689) (lf 16643981408)) (node (lf 16040452239) (lf 14564384969) (lf 3318163) (lf 16040452239))) (node (node (lf 900799099506311300) (lf 106115557187765) (lf 69826572574767) (lf 10604077086)) (node (lf 153933104447496) (lf 13490495621) (lf 210015244632158) (lf 12885688384)) (node (lf 92919941079177) (lf 16040845519) (lf 3162411) (lf 16644923512)) (node (lf 106114751766673) (lf 69825364418639) (lf 3342703) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 103366241173652) (lf 1892455) (lf 3539327)) (node (lf 1812127763) (lf 106115691405471) (lf 62129856716849) (lf 12886278208)) (node (lf 10551960982613777367054) (lf 127008023109831) (lf 17248952513) (lf 16107044931)) (node (lf 7315267629) (lf 114912791167120) (lf 3375425) (lf 7315267629))) (node (node (lf 1543577607) (lf 855784546461073558) (lf 57731273498697) (lf 10603446300)) (node (lf 10182836931262867980292) (lf 1581121) (lf 2056371) (lf 13087703092)) (node (lf 95119098552453) (lf 110514274869385) (lf 3383707) (lf 125358687682646)) (node (lf 3154436111) (lf 188022797295638) (lf 3539273) (lf 3154436111))) (node (node (lf 4899020807) (lf 12550824091) (lf 62129722662957) (lf 10603487262)) (node (lf 100615985488019) (lf 565315) (lf 2056379) (lf 12214599734)) (node (lf 100617059377319) (lf 7449747535) (lf 3375389) (lf 15772450916)) (node (lf 62126769446957) (lf 136354006221000) (lf 3473761) (lf 62126769446957))) (node (node (lf 9664831620) (lf 12953559221) (lf 110621361578709332567638062) (lf 1376291)) (node (lf 153935386148872) (lf 1630279) (lf 141304358887615) (lf 15772155968)) (node (lf 96768366002340) (lf 53331750412361) (lf 3309867) (lf 139654083887216)) (node (lf 132504104607913) (lf 140202699579551) (lf 3506545) (lf 132504104607913)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 1612349146718330950) (lf 11275468816)) (node (lf 10403111059) (lf 140200686117047) (lf 13577312605488510795824) (lf 14362673238)) (node (lf 105014031999119) (lf 8486430125394151096454) (lf 3187075) (lf 17046683715)) (node (lf 15906250925) (lf 1728659) (lf 3506497) (lf 15906250925))) (node (node (lf 2617434119) (lf 66524816023607) (lf 66528037642341) (lf 12885426204)) (node (lf 1237015) (lf 1441187618913452080) (lf 137454121795762) (lf 125356405981236)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 3178765) (lf 131955757547606)) (node (lf 91277957943850287122137102) (lf 122610110881991) (lf 3293515) (lf 91277957943850287122137102))) (node (node (lf 9740205138888510980100) (lf 35738222026805) (lf 132507057823917) (lf 105563719991326)) (node (lf 118208171532423) (lf 1728707) (lf 16846266557) (lf 15772074038)) (node (lf 127005875314855) (lf 7449731087) (lf 3522845) (lf 15435915366)) (node (lf 106114751783081) (lf 53332690034719) (lf 3359079) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 1564735) (lf 140203907735759) (lf 1597475)) (node (lf 102265185853586) (lf 56629748359175) (lf 1153061709118554302) (lf 13422362691)) (node (lf 96768365985928) (lf 62127843418185) (lf 3211569) (lf 96768365985928)) (node (lf 12550840499) (lf 193520556818512) (lf 3424633) (lf 12550840499))))) (node (node (node (node (lf 155655) (lf 837769598330101906) (lf 1053968771944571074) (lf 3187075)) (node (lf 7674566190327676371080) (lf 69823350956087) (lf 131407143362735) (lf 15435874339)) (node (lf 1279038238836817932) (lf 98531217821735768159698950) (lf 17249067249) (lf 1597536)) (node (lf 1532079) (lf 62127843385361) (lf 3522869) (lf 1532079))) (node (node (lf 10000343173) (lf 11437260579666835849238) (lf 130857387704518) (lf 13087408144)) (node (lf 7748434236364146507923) (lf 140200551866551) (lf 1153054011731837136) (lf 1925288)) (node (lf 10805821584) (lf 57729259986953) (lf 3293443) (lf 126457259802696)) (node (lf 15906349229) (lf 1777813) (lf 3227975) (lf 15906349229))) (node (node (lf 13355786375) (lf 4228358203) (lf 909419) (lf 786460)) (node (lf 3691175943) (lf 869299194305052832) (lf 206716307046456) (lf 136351522422836)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 3375385) (lf 876640)) (node (lf 16040452263) (lf 972895731106496662) (lf 3473751) (lf 16040452263))) (node (node (lf 110510650499205) (lf 35738221912093) (lf 69826572574823) (lf 10603986974)) (node (lf 1543675913) (lf 55530236715013) (lf 140754267504828) (lf 13087801408)) (node (lf 1035923583082487942) (lf 14966972615) (lf 3227943) (lf 16107044971)) (node (lf 106114751766697) (lf 53332689936415) (lf 3309933) (lf 106114751766697)))) (node (node (node (lf 1597573) (lf 103915996995733) (lf 125909249589412) (lf 3383707)) (node (lf 1204243) (lf 69823216672815) (lf 1974385) (lf 17046683683)) (node (lf 1302559) (lf 127008023060679) (lf 141304358904001) (lf 15436636262)) (node (lf 1417261) (lf 132505178595473) (lf 3522871) (lf 1417261))) (node (node (lf 13221666949) (lf 104465887019158) (lf 1071983720075411622) (lf 131951059927056)) (node (lf 1946329093) (lf 140200551833759) (lf 1153054011731607728) (lf 100067638165556)) (node (lf 1351717) (lf 12101532526851584983048) (lf 3449251) (lf 136352864600136)) (node (lf 4228259887) (lf 1761367) (lf 3424585) (lf 4228259887))) (node (node (lf 13356032135) (lf 16845873339) (lf 2056427) (lf 16107044892)) (node (lf 47832447049751) (lf 1153027620231053472) (lf 2040024) (lf 13087719478)) (node (lf 56628540137479) (lf 7315497029) (lf 3490073) (lf 17046683744)) (node (lf 8781505959783715618958) (lf 16711885015) (lf 3375457) (lf 8781505959783715618958))) (node (node (lf 1155085) (lf 12953559227) (lf 69826438291535) (lf 131951999451166)) (node (lf 153935386165268) (lf 125907571875973) (lf 210015244632126) (lf 125357211287616)) (node (lf 97318121824393) (lf 16040714383) (lf 3195179) (lf 17046683755)) (node (lf 132504104607917) (lf 69825364418591) (lf 3375473) (lf 132504104607917)))) (node (node (node (lf 106662426886276) (lf 99517749035156) (lf 61029942616103) (lf 9663905808)) (node (lf 10134659219) (lf 140200686117051) (lf 62129454063665) (lf 1376323)) (node (lf 88521357615255) (lf 118211393151111) (lf 141303956250817) (lf 16107724912)) (node (lf 11879686309) (lf 131955422773392) (lf 3408193) (lf 11879686309))) (node (node (lf 2617319431) (lf 35737953558581) (lf 66528037642343) (lf 1376284)) (node (lf 12147925139) (lf 1441187619047702584) (lf 1859795) (lf 109963242962996)) (node (lf 125905692598437) (lf 114912455614601) (lf 3178761) (lf 126458199326806)) (node (lf 7449468967) (lf 188022327394326) (lf 3162443) (lf 7449468967))) (node (node (lf 1140924421) (lf 16845856923) (lf 62129722466349) (lf 11275583518)) (node (lf 118208171532435) (lf 581699) (lf 17114816699) (lf 125356540198966)) (node (lf 96218610196615) (lf 6375989319) (lf 3391773) (lf 131956697071716)) (node (lf 62126769446929) (lf 1826911) (lf 3490145) (lf 62126769446929))) (node (node (lf 11543879812) (lf 12953559213) (lf 140203907735783) (lf 12080021539)) (node (lf 1269787) (lf 47834058006599) (lf 140204578824383) (lf 131954281152576)) (node (lf 792726454291169416) (lf 62127843434569) (lf 3326251) (lf 139654620758136)) (node (lf 132503030800529) (lf 140202699514015) (lf 3539313) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 1612349146718330918) (lf 98965710602256)) (node (lf 12013723795) (lf 106115691307167) (lf 13577312605488242360368) (lf 1376352)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 3195139) (lf 17047249022)) (node (lf 12684992677) (lf 14430134419) (lf 3522881) (lf 12684992677))) (node (node (lf 4764917767) (lf 8120639543) (lf 62129454227529) (lf 548892)) (node (lf 3691175955) (lf 106115691421857) (lf 991333) (lf 126455917625396)) (node (lf 125906229502117) (lf 936859236700815496) (lf 3293455) (lf 136353804124246)) (node (lf 11879702695) (lf 122610110881943) (lf 3342667) (lf 11879702695))) (node (node (lf 92918464454791) (lf 35738222026781) (lf 16175177901) (lf 10603749406)) (node (lf 118209782210711) (lf 1859779) (lf 2105581) (lf 131953610063926)) (node (lf 127004935774343) (lf 100949364644900102929432590) (lf 3490079) (lf 15772467302)) (node (lf 97318524493969) (lf 53332690001999) (lf 3424615) (lf 97318524493969))) (node (node (lf 96217938927759) (lf 35738356244535) (lf 140203907735727) (lf 13422362659)) (node (lf 10604470418) (lf 56630687948871) (lf 1153061709118423230) (lf 13423370312)) (node (lf 385069) (lf 62128917192781) (lf 3375413) (lf 385069)) (node (lf 12148170899) (lf 23623114846) (lf 3449251) (lf 12148170899))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 1876069) (lf 3219847)) (node (lf 7674638247921714299016) (lf 69823350956079) (lf 140203773255855) (lf 1925155)) (node (lf 1279055281468424212) (lf 118211393167559) (lf 17249067201) (lf 15301640259)) (node (lf 1925295) (lf 62128917192721) (lf 3359031) (lf 1925295))) (node (node (lf 11074084997) (lf 100617327796375) (lf 130857387704486) (lf 109960827043856)) (node (lf 1220629) (lf 140200551866527) (lf 1153054011731837104) (lf 16107503728)) (node (lf 12886220958) (lf 57729796874249) (lf 3326211) (lf 13422649416)) (node (lf 8707709976289488437388) (lf 14564237461) (lf 3293511) (lf 8707709976289488437388))) (node (node (lf 13355835527) (lf 4228341787) (lf 1941739) (lf 15301640220)) (node (lf 5838659591) (lf 1153027620231151792) (lf 17181909208) (lf 139650057355316)) (node (lf 1026919682631049348) (lf 1695939) (lf 3408153) (lf 1925216)) (node (lf 12819226767) (lf 999917878962077846) (lf 3490135) (lf 12819226767))) (node (node (lf 110512261111941) (lf 33538661785629) (lf 62129856897071) (lf 125354929586206)) (node (lf 3825377289) (lf 11953940561512599404548) (lf 2089087) (lf 109964048269376)) (node (lf 1035927981531652230) (lf 16040714439) (lf 3309863) (lf 16108052592)) (node (lf 97318390276241) (lf 69825498701855) (lf 3211631) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 1062975421309026468) (lf 3441023)) (node (lf 1543675923) (lf 69823216672799) (lf 62129856946225) (lf 12080971828)) (node (lf 10551960965571011592206) (lf 118210990497927) (lf 17249018097) (lf 1925187)) (node (lf 3288703013) (lf 132505178546321) (lf 3277117) (lf 3288703013))) (node (node (lf 13221798021) (lf 100617260679318) (lf 62129454243941) (lf 136349106503696)) (node (lf 3557007381) (lf 140200551768223) (lf 1153054011597390000) (lf 105565196386356)) (node (lf 10773348923200854310916) (lf 12101532530700077023240) (lf 3514795) (lf 139651399532616)) (node (lf 7449485359) (lf 52232641372183) (lf 3457353) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 12819325083) (lf 1941613) (lf 16643981340)) (node (lf 47832446984199) (lf 1153027620096835744) (lf 17181909208) (lf 109963377180726)) (node (lf 10846928735012479320070) (lf 1695823) (lf 3522841) (lf 126459138850916)) (node (lf 1450033) (lf 136903762043081) (lf 3408225) (lf 1450033))) (node (node (lf 9887797121270329483268) (lf 12685107381) (lf 69826438291503) (lf 136350046027806)) (node (lf 1261038683465875464) (lf 15369543813) (lf 210015244501054) (lf 126456722931776)) (node (lf 97318121808009) (lf 8781650092566125265038) (lf 3244331) (lf 17047576702)) (node (lf 132503030833297) (lf 140202699579599) (lf 3457393) (lf 132503030833297)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 57731273252903) (lf 86871082516496)) (node (lf 10403094675) (lf 106115691372719) (lf 13577312605488510992464) (lf 1597608)) (node (lf 105014166282391) (lf 127008023044231) (lf 1157564758855909568) (lf 16643981379)) (node (lf 12685025453) (lf 131955422724240) (lf 3440961) (lf 12685025453))) (node (node (lf 4764803079) (lf 3825655861) (lf 62129454243913) (lf 12080021532)) (node (lf 12147925125) (lf 1441187619047702576) (lf 1859763) (lf 117659824472116)) (node (lf 99517145063557) (lf 119310502125705) (lf 3211529) (lf 14362173526)) (node (lf 4228243471) (lf 1540282755446259734) (lf 3195211) (lf 4228243471))) (node (node (lf 4899020805) (lf 9224227824150620029082) (lf 13429720636300764741676) (lf 98966650126366)) (node (lf 118209782145171) (lf 1614019) (lf 2105595) (lf 126456051843126)) (node (lf 127005338443943) (lf 5302181903) (lf 3440925) (lf 136354743648356)) (node (lf 11215908654132681342992) (lf 53332690034775) (lf 3514795) (lf 11215908654132681342992))) (node (node (lf 9961593105863934074886) (lf 12685058221) (lf 132507192058063) (lf 12214255651)) (node (lf 10404369013426501148690) (lf 56630151028807) (lf 140203773386943) (lf 136352327729216)) (node (lf 92919873962120) (lf 62128917192783) (lf 3457327) (lf 92919873962120)) (node (lf 132504104607889) (lf 122609909481630) (lf 3252619) (lf 132504104607889)))) (node (node (node (lf 2483134469) (lf 1396149973103861798) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 14161207443) (lf 140200686117039) (lf 13577312604388730732592) (lf 15302197348)) (node (lf 8191210140627843072142) (lf 1646665) (lf 3227907) (lf 117661166649416)) (node (lf 11611185293) (lf 1728661) (lf 3547567) (lf 11611185293))) (node (node (lf 4765048839) (lf 4362543157) (lf 66527500738633) (lf 1597468)) (node (lf 5838659603) (lf 141300197744817) (lf 991285) (lf 12080472116)) (node (lf 125905692565637) (lf 972888033719779464) (lf 3326223) (lf 139652339056726)) (node (lf 12819243183) (lf 119311441649815) (lf 3359055) (lf 12819243183))) (node (node (lf 110510650499207) (lf 33539064504349) (lf 15906676909) (lf 13087522846)) (node (lf 118209782145159) (lf 1613893) (lf 17248919741) (lf 136351656640566)) (node (lf 127005875364007) (lf 14027448519) (lf 3522847) (lf 131956831289446)) (node (lf 132503030849705) (lf 69825498701911) (lf 3457383) (lf 132503030849705))) (node (node (lf 113810124972175) (lf 69823350956091) (lf 132507191861423) (lf 14362001443)) (node (lf 12483543195) (lf 56630687883271) (lf 1153061708313116862) (lf 14362001475)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 3391797) (lf 10994736881380318609442)) (node (lf 12550856883) (lf 193520556818512) (lf 3473785) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 11363464596172608667668) (lf 129757741859012) (lf 3416479)) (node (lf 7674638256168252850316) (lf 69823350956063) (lf 8855513644349823500462) (lf 16107044899)) (node (lf 1279055281468424204) (lf 127007486189767) (lf 141304358969585) (lf 15302418532)) (node (lf 1925307) (lf 132505178595529) (lf 3424567) (lf 1925307))) (node (node (lf 13221568645) (lf 105015642742935) (lf 127008761233574) (lf 117657408552976)) (node (lf 1946329107) (lf 105015642808479) (lf 1085498367919390896) (lf 16644374648)) (node (lf 12886220944) (lf 12101532530700077023300) (lf 3350935) (lf 15772221512)) (node (lf 1433647) (lf 1613973) (lf 3342663) (lf 1433647))) (node (node (lf 11208417415) (lf 12819341499) (lf 1958123) (lf 15435874332)) (node (lf 5838921751) (lf 1153027620231151776) (lf 2097401) (lf 105565330604086)) (node (lf 1368103) (lf 15705161922) (lf 3424537) (lf 16107044960)) (node (lf 16040583343) (lf 999917328870719638) (lf 3539287) (lf 16040583343))) (node (node (lf 110512261177481) (lf 11658617006051033448476) (lf 69826572574799) (lf 126454441230366)) (node (lf 1261038683465875464) (lf 15369576645) (lf 69826438225983) (lf 117660629778496)) (node (lf 97318121824421) (lf 13893165199) (lf 3326247) (lf 16643981419)) (node (lf 132503030833321) (lf 69825364451415) (lf 3285391) (lf 132503030833321)))) (node (node (node (lf 1597575) (lf 103366241173668) (lf 129757741613220) (lf 3506559)) (node (lf 1812111379) (lf 106115691405495) (lf 62129856913489) (lf 12215189558)) (node (lf 10551960982613777399830) (lf 127007083520135) (lf 17249018049) (lf 1597547)) (node (lf 4094042157) (lf 131955422773448) (lf 3350935) (lf 4094042157))) (node (node (lf 1105927) (lf 104465886920854) (lf 66527500755045) (lf 139647641436176)) (node (lf 3556941829) (lf 9371810785588751483038) (lf 2056419) (lf 12080144436)) (node (lf 99517413531813) (lf 12101532530700077006856) (lf 3547567) (lf 14362083414)) (node (lf 4228243495) (lf 188022797295686) (lf 3490121) (lf 4228243495))) (node (node (lf 1122313) (lf 16845889723) (lf 62129722662989) (lf 17046683676)) (node (lf 84023517546408279781031942) (lf 1597507) (lf 2089211) (lf 117659958689846)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 3326235) (lf 15301697636)) (node (lf 62126769446959) (lf 16711885001) (lf 3440993) (lf 62126769446959))) (node (node (lf 95117487743109) (lf 106115557138605) (lf 110620845065368920025317422) (lf 139648580960286)) (node (lf 153935386165256) (lf 1026930679425286276) (lf 1720444884026638398) (lf 12885778496)) (node (lf 792726454291169416) (lf 1712209) (lf 3260715) (lf 136355548954736)) (node (lf 106114751733905) (lf 122609976598687) (lf 3482023) (lf 106114751733905)))) (node (node (node (lf 872488965) (lf 103366241058964) (lf 61029808136231) (lf 9663963152)) (node (lf 14161191059) (lf 106115691372703) (lf 13577312605488510992432) (lf 13423149128)) (node (lf 122606352326807) (lf 7896134315035445444742) (lf 3162371) (lf 16644595832)) (node (lf 11879686285) (lf 1761491) (lf 3473729) (lf 11879686285))) (node (node (lf 2617368583) (lf 4362543159) (lf 66527500755017) (lf 12214255644)) (node (lf 98966046916740) (lf 1441187619047669808) (lf 1728691) (lf 12080382004)) (node (lf 125906229469349) (lf 972891882211819716) (lf 3326217) (lf 15772336214)) (node (lf 7449600047) (lf 1540282755446259734) (lf 3244363) (lf 7449600047))) (node (node (lf 4899086345) (lf 1548349) (lf 16175177957) (lf 100066161770526)) (node (lf 100615985488007) (lf 1630403) (lf 17249034429) (lf 12214689846)) (node (lf 100616656707719) (lf 7449862223) (lf 3490077) (lf 139653278580836)) (node (lf 11216124826914795126800) (lf 69825498701915) (lf 3539297) (lf 11216124826914795126800))) (node (node (lf 87420906365063) (lf 864795044787683500) (lf 132507192058031) (lf 12885426211)) (node (lf 102815008776339) (lf 56630687899719) (lf 1153061709118554334) (lf 139650862661696)) (node (lf 96768366002312) (lf 53331750395977) (lf 3178801) (lf 96768366002312)) (node (lf 12282405043) (lf 139652943691934) (lf 3375481) (lf 12282405043)))) (node (node (node (lf 4630683653) (lf 1396149973103861782) (lf 13208364209916567142438) (lf 105562780467216)) (node (lf 12013756563) (lf 140200686117023) (lf 132507192107185) (lf 15436415078)) (node (lf 8191210140077751713934) (lf 57729796874311) (lf 3252619) (lf 13422559304)) (node (lf 15906218149) (lf 14161584277) (lf 3178821) (lf 15906218149))) (node (node (lf 10134560903) (lf 8120639541) (lf 66528037642313) (lf 13422362652)) (node (lf 3691241495) (lf 141300197744801) (lf 827445) (lf 15772057652)) (node (lf 125906229436549) (lf 972891882211819656) (lf 3277077) (lf 15301640288)) (node (lf 16040468655) (lf 999917878962176198) (lf 3359063) (lf 16040468655))) (node (node (lf 110512261111943) (lf 35738221977645) (lf 1080994218402152620) (lf 109961766567966)) (node (lf 819742003734659206) (lf 55530505183301) (lf 2105533) (lf 139650191573046)) (node (lf 127005875298439) (lf 14966989007) (lf 3178789) (lf 136354877866086)) (node (lf 106114751783057) (lf 53332690001951) (lf 3506535) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 35738356211759) (lf 140203773452495) (lf 786467)) (node (lf 12483518610) (lf 98530627489893313900199942) (lf 1148555359906676926) (lf 14362894422)) (node (lf 1433773) (lf 62128917192777) (lf 3424565) (lf 1433773)) (node (lf 12282388627) (lf 23623114832) (lf 3506553) (lf 12282388627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeba3bac2810565 0x10cc36d477785ee 0x17ec2e747798daa 0x7dc115477b8a8e) (w 0xa4c14e81888efb 0x14c42df83b4853b 0xed23bfc0ef0a86 0xfb41df478187be)) (q (w 0x1e1630585be8f07 0x150c3c3c60b0b09 0x3ac3c5c21f0f13 0x14642af812c8f1b) (w 0x1092096c0050a2e 0x31c075455f896a 0x1e4623184ea8f1f 0x85409b812f08bd))) (q (q (w 0x2123c9c4b7073e 0x1e561a3807300f2 0xec43cbc7850a85 0x14ac30684ec8f33) (w 0x32c10f479b8b82 0x1e7e30586088f3b 0xec23d0c0cb0765 0xba41d447a38f36)) (q (w 0x7f407f47a5816a 0x3043c047a783fe 0x1b0422b86b88f03 0x1eae28786e88f53) (w 0x1eb6148829b0311 0x1aca3d7c13702e9 0x1b923d8c6c3079e 0x103a3d9c6f5079e)))) (q (q (q (w 0x154a3dac2e7026e 0x1ede2e685538c0e 0x1ee6280850f0ded 0x18243ddc60b0b95) (w 0x13123dfc3fd0f7b 0x17ec2bf47c18a02 0x1f0e2e583fc8aff 0x1f1629685d307f9)) (q (w 0x1ee43b985050de9 0x17742f785c28f8f 0x1f2e155822e8f93 0xcf23e6c2ab0455) (w 0x115c20347cf85ce 0x16fa3e9c2e70fa3 0x16fc1d747d58f76 0x1f663ea83ae8faf))) (q (q (w 0x174a3edc159084d 0x1f7e2cc87dd8baa 0x183a3f0c30b0785 0x1efc27647e38a5a) (w 0x1f9e26784e28fcb 0x6223f4c30d0789 0x1fae09781370ea2 0x8723f6c28309d9)) (q (w 0x182c2c847ef8472 0x1fce217873e8fe3 0x6223fac7870b21 0x6c410e47f783c6) (w 0x12c427147f9836a 0x1ff63fa82b68ff7 0x16e22abc52d0aad 0x5f41a185710b92))))) (q (q (q (q (w 0x200623d81888fff 0x842401c1570459 0x4a402c0b303f6 0xd541d748078166) (w 0x202e0f882c49013 0x15ce0be85270ae5 0x203614b8157045d 0x9c4097829d0589)) (q (w 0x20460fb8210901f 0x15f2409c1930311 0x1c5c00946078c0e 0x205618683c28e2f) (w 0x8ba40bc1590851 0xa8c0c4481982a2 0x18263f886088547 0x5e23f8c501098d))) (q (q (w 0x17e240dc13703e2 0x20762ca85f98bf6 0x4022ecc60b0bb1 0x207e10385810aae) (w 0x5da2b8c57102f9 0x4dc0b9482182b6 0x78c09781789047 0x209e3048790904b)) (q (w 0x16fe29885bf0761 0x20ae1fe88298b96 0x20aa32ec65d0025 0x7c40bb482d87ba) (w 0x20c63fa82b2905f 0x1b9a403c0b5100d 0x872419c2610a1e 0x20c410e48358506)))) (q (q (q (w 0x135425c48378506 0x20e6173840a89ab 0xeba41dc3cf0995 0x8742c4852d0b8a) (w 0x170241ec28307ba 0xebc2e0c60d0bf6 0x16ae2fd85aa907f 0x210e19688418b9e)) (q (w 0x133c27b484587fa 0x161e2fd8586908f 0x13b410e88498c1a 0x1f5e1ee87d69097) (w 0x1f5e3eb85310f85 0x213e1bf884d87ba 0x102c26e83a5042d 0x622428c1370812))) (q (q (w 0x137c10b485384ea 0x214e136885290ab 0x1eec2c248578422 0x21660fb82128f77) (w 0x12e242dc3dd075d 0x13b242ec20109a2 0xf943f2485f8f7a 0x1492430c2870fcb)) (q (w 0x66c0c445258a4e 0x1df410982110542 0x17542e2452783ee 0x219613c84ec90c7) (w 0xff2433c1fd0311 0x1f7c159486986fe 0xfea436c3fb10d7 0xdfc1ff47d98fb2)))))) (q (q (q (q (q (w 0x21c63ea83fa90df 0x882439c3cb0989 0x21d62e2852d0b12 0x134c0c44877876a) (w 0x21de063887690f3 0x1b1a2d7c5d50b5d 0x14bc2a6487b90ee 0x21f605c80ee8a9b)) (q (w 0xffa43fc38507f9 0x1474002488186de 0x2e4075451d8a3e 0x574433822a8a3f) (w 0x22160fb820e9107 0x162a443c3810c35 0x2104194458b8a5e 0x7ec009488987fe))) (q (q (w 0x22360aa81889117 0x160a447c2371069 0x21041ff452f8a5e 0x22461bf86a48b07) (w 0x12e2444c3811111 0xc9a100c4d30402 0x15b40be44d386fe 0x1aa40ac86de8adb)) (q (w 0x16dc1a14893846e 0x225613481888b6f 0x85c10881351115 0x17b62f785ec9117) (w 0x14343b848978ba2 0x7940c448998a02 0x22761cd885c9137 0x84244fc0290421)))) (q (q (q (w 0x8dc35548a18336 0x8d435648a3847a 0x131a451c8a30d8e 0x143c26348a58a1a) (w 0xa0c3fe888e914f 0x16b62f785ac8ffb 0x22ae07888a98a92 0x22b62988585111d)) (q (w 0x1892457c3fd0b96 0xada458c37f070a 0x15c30c48b38b2a 0x22de3bd83fe916b) (w 0x1245cc45d0811 0xeca28bc5190a2e 0x21d6063851990ea 0x22ee3c787970765))) (q (q (w 0x1f8c27448bd818e 0x112c43c45c58b8a 0x1f8e09082c28897 0x21e634782370d21) (w 0x1a42449c8930f71 0x56435448bf82b2 0x230e2fd85469183 0x231e07588c58b2a)) (q (w 0x7f412a48c9856e 0xf74438885a9197 0x233e26784f8919b 0x21ea468c0c10cad) (w 0x3c243dc6e707ba 0xf2c34c48d380aa 0x20dc419864091ab 0x51c37386b50d9e))))) (q (q (q (q (w 0xd1a419c8a307ba 0x135404d8203030e 0xc441e583970782 0x20cc210c42105ae) (w 0x132a26ac3d30a1e 0xf7426a815911aa 0x20ce1bf87d689ab 0x23560ac869705e2)) (q (w 0x1a9246bc50f0d21 0xf2c1e7869911aa 0x56426384d50a1a 0x20f439b48d58996) (w 0xff246cc6d90de2 0x20cc36d48db8922 0x20ce17886cf0d9a 0x22bc38e837f0e71))) (q (q (w 0x20ce1788833107a 0xf3c41988a310f5 0x235445184cb0796 0x143c0a382f109aa) (w 0x4b226ac4c70a1a 0x12fc05d80c303a2 0x3ac07882b90036 0x15f42a38599040e)) (q (w 0x174c294852b0a5a 0xdfc1fe85cd0b9e 0x1cb432780ad04c2 0xbc443b873d0616) (w 0x4b638c868b028e 0xf4c21088750e79 0x51c17886df025a 0x140436288931132)))) (q (q (q (w 0x230426384d50f72 0x4b6263850109aa 0x10860aa88531115 0x201c280876d0d52) (w 0xd1a26ac2d70096 0x7dc42b452985ae 0x213434c452b82c2 0x1a5c294837f0622)) (q (w 0xbc435186a51076 0x8dc1e588d88a53 0x108436c84cb0de2 0x201c26a852902b2) (w 0x131c287850d025a 0x12c0a382f105ae 0x10862e583fa825b 0x102a26ac8710769))) (q (q (w 0x2314077452985da 0xaac27f452d8572 0x14c42c282208a8f 0x15f61e983c08a63) (w 0xff22c2c3cb0995 0x174e1da85cd8faa 0x174a36cc8a901dd 0x30432f480787be)) (q (w 0x20f614b811c9067 0x213634c83dd0d51 0x215e1cc81ff0971 0xffa43ac8bf0d8d) (w 0x21ee15b88778fbe 0xf02445c37f0ba5 0x94425c4893872e 0x9bc44a48af84a6))))))) (q (q (q (q (q (q (w 0x22fe096874a912b 0xea2460c8c70571 0x140445f48c5872e 0xa1c27648bf898e) (w 0x77c44a48c787d6 0xa7246ac2cb058e 0x9c427182c708ba 0xe0c19648d9899e)) (q (w 0x237e23184e891bb 0xaba470c5fb0c19 0x109a471c17f0302 0x1c07048e58802) (w 0x227c44248e78012 0xe6c1e1489f83ee 0x23ae06a871691d3 0x6040fc8143041d))) (q (q (w 0xcb445480e891db 0x124025822c9153 0x23c61b2848891df 0x176a479c4010849) (w 0x17bc2ee48e191c2 0x23d614f86548bbb 0x22543d681bb0595 0x7a43d648f784de)) (q (w 0x72a47cc2c7059a 0x23dc3d681df00f6 0x9be47c826f112a 0xa3c14a81eb0311) (w 0x109a47bc2c7059a 0x62247dc14705e2 0x17041d848fd851e 0x23fe14c82288b83)))) (q (q (q (w 0x138a480c4610845 0xbdc394490388ae 0x6f440949058e72 0x241e02184269027) (w 0x13e2484c0270815 0x12d4107490b895e 0x84a487c409121b 0x14940024911896a)) (q (w 0x244e12382ae8a4b 0x84a151c2a90545 0x70c1144915827e 0x133c15484f9122f) (w 0x1df40e0822c9233 0x1824277491b83ee 0xad623182b5123b 0x244e3be891b1225))) (q (q (w 0x13fa450c8a10425 0x16742cd491f88c2 0x2486151877c8b37 0x231a491c2f70839) (w 0x244a463c3eb0b82 0x7dc108891b0a4e 0x7dc48c88528a4f 0x246604b84b89227)) (q (w 0x176a492c0470451 0x9ac0c445db8bf6 0x100421145fb84e6 0x24a614b822e924f) (w 0x112a2aec59d0ab9 0x24ae27e84fb08f6 0x112c0c482a509f5 0xc6e16b831a925b))))) (q (q (q (q (w 0xc62243c447090d 0xb6c201431985ae 0xc5e16b83168807 0x1222177c2d505dd) (w 0x111422f4489888e 0x23c622388f088bf 0x53222ac44108a9 0x4a40a7414d8252)) (q (w 0xb9616882e4829f 0xc0a17fc2d305fd 0xb4c180430385a6 0x11c622184708603) (w 0x2032237c44308dd 0x17c410480d81ae 0x248e2188922925f 0x1e4a47cc12111f1))) (q (q (w 0xfa44044793888a 0x1ff611b87fc9013 0x1e52137c12104dd 0x148c0024795801e) (w 0x146e28d80048a47 0x5f2002c5210009 0x15ac0be45218ad2 0x5f62b7817c8ad3)) (q (w 0xd0a0dcc5750371 0x16d41a1456b8b66 0x15d62dc83428adf 0xd6a1a1c5bb0685) (w 0x6e21adc60b0b7a 0x17542a541b98bde 0x156e2ea855a8a97 0x14822acc59d0ab1)))) (q (q (q (w 0x180c2b545218c06 0x146e302851a8ad7 0x15ba2b4c6050ad1 0x17d42b1456f8c0a) (w 0x16762fa85a08ac7 0x122d0c5f50b45 0x179c0be40058bce 0x14ee2e4853a82fb)) (q (w 0x148a2d1c5c90b49 0x17242ba45238b92 0x14f62c7853c8aeb 0x159a2a7c58f0a9d) (w 0x163c29b45678b1e 0xd161a280128a6f 0x4a16cc2d90025 0x19e400942d585aa))) (q (q (w 0x169638780128b1f 0x4a167c2cf0025 0xb6c00942d785ae 0x16ce34a801285b7) (w 0x4a2dac7070025 0x1b8c00945b98df6 0x16f638d80128b77 0x4a2e4c7130025)) (q (w 0x1b2c00945d58dfe 0x17be38580128bcf 0x4a2fac7030025 0x188c00946038d62) (w 0x4e31e80128c0b 0xd1a008c011068d 0x3c1a3400b8016 0xd1e441822e801f)))))) (q (q (q (q (q (w 0x1e52305c50511b1 0x4438b4623800e 0x18f63b4800b001e 0x87a33cc2810f39) (w 0x1ac630886958b16 0x4dc365c1fb0425 0x1bee151822a8dc7 0x1aea37fc81d0565)) (q (w 0x84a381c6c108c6 0x1c2e0fb8707826a 0x1c3e36084390d71 0x1c4e3ab84390ee1) (w 0x1c6e36984390db5 0x1e5621c843f0e41 0x1e7621784390eb9 0x220e25d84bd0d71))) (q (q (w 0x2366359843d0d71 0x23f2498c1590849 0xb3416381df03d2 0x24ce14a82ca91fb) (w 0x83a49ac3c90751 0x23b40fc89378052 0x24e61bf832e91db 0x117a2c1c583065d)) (q (w 0x133c27d493b833e 0x7e44768210927b 0x7a40ef818891db 0x24fe05d851c83d3) (w 0xd0a4a0c3d709d9 0xfea4a1c37506f6 0x34c05143d987b2 0x33c00285408147)))) (q (q (q (w 0x15d42f18454819f 0x15063de83fa88ab 0x8aa2f1c0bb043d 0x251e06d8945852e) (w 0xf5c1fd494983ee 0x25361f8893c9297 0x253e36f829f0cad 0x253c14b82990cdd)) (q (w 0x99c0be858c929f 0xfc414f893c82fb 0x1429f42678a0a 0xa341f284ee800b) (w 0x2cc05a82ce8a7f 0x254618287828b1b 0x254e1cb83c90c7a 0x148a4aac3ef0c79))) (q (q (w 0x118c20c4957814e 0x3c00885ba92b3 0x3c2de495b8016 0x24f24aec76d0016) (w 0x110c24a495f8a0a 0x30c49f49618882 0x1fa606c87e8927f 0x20524b1c79f09d9)) (q (w 0x36438b481581b2 0x374475496581a6 0x6ac0d684ea91d7 0x25a628287e692cf) (w 0xf024b5c30b077d 0x211a4b6c3970792 0xaac49e496f8a06 0x6ac0d4822292e3))))) (q (q (q (q (w 0x1600280b092e7 0x1062058c03b0839 0x20421a9c35306ae 0xe4058435784e2) (w 0x25d62a686008163 0xb124bbc2711109 0x144436d49798532 0x1444370497b8d8e)) (q (w 0x110c274497d8e22 0x26064ba84c292ff 0xb524c1c08d0009 0xe041974985805a) (w 0x262605985b4930f 0x2c008800f0b69 0xe5c1e487e09317 0x26362d785fe8fc3))) (q (q (w 0x207615c881d0985 0x256a4c7c04b078d 0xf8427646f18de2 0x25b64b686f892b7) (w 0x1f9a4c8c0bf0441 0xb5a4c9c27508b6 0x17a423749958022 0x11dc0ae8424932f)) (q (w 0x266e28189929333 0x44005800f0ba9 0xa5c162499d8e6e 0xc3406e83c2933f) (w 0x268e1cb83c69343 0xaca421c84307fd 0xada4d2c8c30b2a 0x25541e2491d923a)))) (q (q (q (w 0x1e1c10f49a792ca 0x26ae14f84fc9353 0xb224d6c2e30655 0x25aa0fac1f50242) (w 0x138a164c3c9072e 0xe1c31e496b893e 0xbbe17783a8935f 0x138a004c0090166)) (q (w 0x150427649b189a2 0x221444f81429367 0x26de23b8428936b 0x624429845b09c5) (w 0x261600789849373 0x26ee1f083d70ae9 0x26f61f083d70b6d 0x25763b6801112b9))) (q (q (w 0x26fe39683f10cbd 0x196a3efc7df07f5 0x39a4e0c71907e2 0x2212073c5890a96) (w 0x140449e49c3833e 0xe3e1ae838e938b 0x9bc46a81c71129 0xffa137c12111f2)) (q (w 0x7840c4437d86fa 0x264c14e41eb83d6 0x23e60f582c491ab 0x264e05c82f1078d) (w 0x271e078877b07f9 0x18924e4c0b50025 0x1896393865f04de 0x2656182830d1329)))))))) (q (q (q (q (q (q (q (w 0x1d94008800f0b91 0x27364d485909397 0xefa4e7c3970f49 0x27224e8c30507de) (w 0xa0c4d449c98166 0x108c0e1816093a7 0x230c4594161884e 0x1741c6833e9167)) (q (w 0x2756224840280bb 0x275e19f8027066d 0xa0c4e98591056d 0x276e05983a893b3) (w 0x121a49bc9370421 0x24f442389dd838e 0x1ef63de84e893bf 0x278e23189e187f6))) (q (q (w 0x279623d82ad09f1 0x138a4dac9131369 0x133c48989b51386 0xe9c10a49b58a02) (w 0x279e05f86609387 0x122247cc8ed11f1 0x15c4c349e986c2 0x2fc140821e930f)) (q (w 0xc9c028830293d7 0xd4c1fe4303865e 0x27b601e82fe86a7 0x27be13f81490439) (w 0x148c49f814b0441 0x10624f8c5710ada 0xd4c1a7c351069e 0xd4e2f2847086a3)))) (q (q (q (w 0x8a21f1c3e307f9 0x22fc212447182a2 0x17fa2f2c4e50846 0x27ce1fd88bf8fba) (w 0xff24fac3cf0999 0x8403949f78702 0x1a32010c0870112 0x1a724fcc69d097e)) (q (w 0x1e7c3c849fb8976 0x17ec0f5893293fb 0x106247bc8f704d6 0x12524ffc5c30bba) (w 0x1044834a018bda 0x280e28784c8920f 0x20aa502c7bf09dd 0x20a41fd482b86fe))) (q (q (w 0x282617b87d8940f 0x106a505c7bf0a7d 0x13bc506c60d0bb6 0x284645f83fc941f) (w 0x284e34e84390d49 0x17ec162849f12d1 0x233a24fc8cf08f6 0x144447b4a158a0a)) (q (w 0x285e28684c891ef 0x174a50cc3850939 0x286e1bf83df05ee 0xf9450ec46309dd) (w 0x225c1ff4a1f850e 0x28042e84a218936 0x1a5c21b869e9447 0x289e1b7833a944b))))) (q (q (q (q (w 0x1a7c514c4330d49 0x28b625e868c9457 0x1092517c43f0d49 0xff2518c423025a) (w 0x10042044a3387be 0x28de28384c6946b 0x245a51cc401080d 0x35c2d94917838e)) (q (w 0xe5c1e14a3b81a2 0x28fe26f8872947b 0x214c48d80b9140d 0x84451f86990d46) (w 0x1a34158887903ee 0x290612086a7047a 0x290e05a80b30b65 0x24960fb89250ef9))) (q (q (w 0x1a9c52083a30995 0x235424f4a418482 0x291628484c6893f 0x8a404980470b65) (w 0x29260fb8a478456 0xa3c0c4813b13f5 0x25dc49b8a49052a 0x290434886a306ae)) (q (w 0x1a3411d868f03ee 0x1a3413886a7047e 0x290434886a7047e 0x292e2008a309493) (w 0x1a42526c8a50d49 0x29065248a41114e 0xd6a524c50f10e5 0x1e1423382f31012)))) (q (q (q (w 0x20264ff83b486b7 0x28024ffc513098d 0x1f2420e4a01889a 0x90426386a6949f) (w 0x90435385010d22 0x16143534a518d22 0x23bc1e583c494a7 0x36c2938a4303ee)) (q (w 0x1aa442683e50ca6 0x90434686a714a2 0x1a8c3488879047a 0xb0a43cca4107a6) (w 0x13aa528c12103d2 0x143c43c42898512 0x2956520884d10e6 0x295652a8a4510f1))) (q (q (w 0x13ea52bc3cb1125 0xf943294a598a12 0x296e14c82970d52 0x21e252ec0ff023d) (w 0x1a9c11f868d04e2 0x291c4084a5f94aa 0x296c52f81f7126e 0x8fc11d868d0d1e)) (q (w 0x290443c8a550d4e 0x290617b83b290f3 0x13b2409c28f1025 0x204c4424a558c1e) (w 0x21e643c869a9027 0x281a52dc8e109d5 0x4a410e4a5f87aa 0x298e06383b294c3)))))) (q (q (q (q (q (w 0x12e2532c7870bed 0x2b40754a678802 0x29ae11b80ea94d3 0x1e6a536c237056d) (w 0x1c64537c3dd0506 0x298c28785010dc2 0x11845254a7185a6 0x298a539c7051497)) (q (w 0x1a542e34a7585a6 0x29e623d84fc94ef 0x1a4c382881b0e21 0xca421e843f009e) (w 0xca616882d3064e 0x1aba40dca630df9 0x10fc2694a7b897a 0x206a53ec2d105a6))) (q (q (w 0x29f437c8a7f8792 0x17dc2ff87850b5e 0xb4c53f4a8185a6 0x2a0e25d870494ff) (w 0xb4c3d04a8588ae 0x140c53c89b88f43 0x108a543c4cf0e1a 0x42544c47f060e)) (q (w 0x4dc10b4a8b8e1a 0x2a3e23984f6951b 0x2a4642d83dd0f35 0x2c1674a9385a6) (w 0x4dc3824a958022 0x2a664c684c2952f 0x9c42c68a8d0d25 0xea254dc4bb0e0a)))) (q (q (q (w 0x4dc3494a9d85ce 0x11e41f984fc953f 0x2a8e3c28a629543 0x9cc2714aa58bee) (w 0x29ea553c45d099e 0x9241084a9b9536 0x2aa604f809501fa 0x8ec15982570421)) (q (w 0x206a555c6e10d92 0x17dc54087850782 0x100441c481b85a6 0x1c24556c1371503) (w 0x10fc21986930df2 0x2a1c388881b0986 0xa0c38c8a8b07e6 0x264050823b04f2))) (q (q (w 0xb9c207481b81ee 0x1384545c6f9150f 0x10dc3844aaf94fa 0x102417384010df2) (w 0x2abc3888457081e 0x130c3498137042a 0x2aac2ca85f90b56 0x2aa425d87051036)) (q (w 0x1b84364823b0e02 0x29ec04f80951536 0x29ec2c682109037 0x206c07f82510492) (w 0xff424984189037 0xfcc0054a9b8e12 0x3ec0c08183125a 0xb3c280870d01fe))))) (q (q (q (q (w 0x2aae3c58a6a9553 0x100c17683a9014a 0xf041df80b90622 0x3ec00588af07de) (w 0x1bf41e5839701fe 0x8dc167870d1526 0x1c0455487190506 0x22be26789e48807)) (q (w 0x206c38a84030dc1 0x15c44444038d92 0x3aa444c2d105a6 0x22f437e49e58f2e) (w 0x2b450183cb117b 0x24dc35782d3046a 0x18ec07f82510492 0x1c5436482cf0806))) (q (q (w 0xd8c1e144039036 0x8443574aa98782 0x2b443988bc955f 0x84435782350c76) (w 0xf2c1e048bd85a6 0x2ace4f283b29563 0x27c04a850f1179 0x2ad614089b2917b)) (q (w 0xfb4380865b0e32 0x28455883d307de 0x1b8438680110132 0x2ae61198aae956f) (w 0x196c28083f309f5 0x9e414182810e32 0x171c06386949577 0x2aec55c82d314c6)))) (q (q (q (w 0x1c3404a809f0022 0x22f43708ab70dfa 0xacc1308aae8d2b 0xf4c27686110b36) (w 0xa0c55c86fd1562 0xa0c380863b1522 0x264050809505a6 0xeda04fc719013e)) (q (w 0xfbc00848bd93ca 0x27c45386e093cb 0x8d410f409f899e 0x27c34a4a91817e) (w 0xf0c1b18010813f 0x264050870d0782 0x120454d43638796 0x233c38883d308c2))) (q (q (w 0xa0c38c88af138a 0x29c415982b904f2 0x170c2ee823705a6 0x1aba34ac7850b96) (w 0x29ac056869510a6 0x95c386859b0a9a 0x171c1698a63018e 0x18ec07e870114c6)) (q (w 0xd8c37e824905a6 0x31c16988ba86c7 0x22ee05682350d2b 0x22ec37e89e51561) (w 0x9c431d80fd0d5e 0x27c12483630dc2 0x1c3420180a10132 0x27e40d87150d92))))))) (q (q (q (q (q (q (w 0x13ea050c9cd0565 0xeda07ec253049a 0xa345484253818e 0xefc02483c086c7) (w 0x36418983c4876f 0xe5c1e583b68807 0x206e06c83c68c77 0xf0a45dc4570811)) (q (w 0x10ec53949e5808e 0xdfc141832709de 0x143428787110dc2 0x170c43185ad0c1e) (w 0x1fc438c83dd10b6 0x131c37e82d105a6 0x16a2538c6c90b0a 0xf3c37c45a99546))) (q (q (w 0x29c638084cb14e2 0x13ea539c05701dd 0x2a4a27bc4f713ba 0x7cc25549dd8506) (w 0xdfc23086210e22 0xc9c20c836f0702 0x1fb2548c2d105a6 0x144c38c86e107ba)) (q (w 0x10d42694a938a0e 0x16b43078a930e22 0xb4c53185c310c6 0xf7446f42d185a2) (w 0xb4441d86f889a7 0x29c43848701098e 0xb4636485850dfa 0x130c11c85050dc1)))) (q (q (q (w 0x29f421f85af0bfe 0x29c4281871094e3 0x25f2549c6f914e3 0x170c2d68a7d13ba) (w 0x1be4549871910b6 0x17c3d74a9385a6 0x118c384869302b6 0x13a44be87050d5e)) (q (w 0x218c30784bb097a 0x1ebe16983dd10b6 0x1b843d785050e31 0x2a7c42a47af9526) (w 0x171c2a68a6b014a 0x1c1435780c714c6 0x1ebc16984bb097a 0x1b241688715013e))) (q (q (w 0xb9c1cb89348f5f 0x2a4e25d8705126b 0x1fa438c83e50cb5 0xfec00783d312a2) (w 0x2a6e1e483970e1a 0x2943d78a930df9 0xb4438a854d14d6 0x29c438c4a9f8d92)) (q (w 0x2a7c37c821f0506 0x1c54364823b0b16 0x56c3844a7185a2 0x1be409b843702e6) (w 0x2940e68a930d26 0x3bc53582b7009e 0x16243c3854b0b22 0x12ec382823b043e))))) (q (q (q (q (w 0x25b453e8710953f 0x1c644e080d90a06 0x2a7c14082830cb6 0x180425e84c30d5e) (w 0x1bf404f8a710b62 0x1c54364823b0f5e 0x10fc54c45b185a2 0xfbc007496d94fa)) (q (w 0xc341e483c51383 0x196c06c896d0df2 0x25f42828719051a 0x1c54370823b0e1a) (w 0x8ec4b6897c94e3 0x43c2ad8a5494fb 0xf243f4455b87ca 0x196c35884ed07a6))) (q (q (w 0x1be428287190ab6 0x16c43708a7114fa 0x1ebc37e809f01e6 0xb4438a86c90476) (w 0x16c618983c68ab7 0xe5c05c870d001e 0x27c3d786fd0ab6 0x156c05f865b1382)) (q (w 0x1bf4364809f0e1a 0xfcc007455b8f5e 0x29562fb84c28f5f 0x12ec38282711519) (w 0x27dc420832894e3 0x93416243298702 0x188413780f90492 0x1a4c38881f10652)))) (q (q (q (w 0x92611d870d12da 0x6241d282510421 0xcec02e8251912a 0xe34412804b02a6) (w 0x17602f870d105e 0x1f743d08a9b0df9 0x130c2fb85ff0f0a 0x1c2402e87110866)) (q (w 0x7bc137892f0cb6 0x1c1202ec23b0e1a 0x1bf425d830d0f9e 0x172c3c28a7514fe) (w 0xcfc128833a8653 0x20bc412804b02a6 0xff41b783850e22 0x17c02e86210652))) (q (q (w 0x3412486f90e1a 0xfbc3f4405d8d26 0x17602e8a7a8493 0x24f407e829f01f1) (w 0x1be4444862081f3 0xf1408e83c90242 0x3c126831300fe 0x364006870d01fe)) (q (w 0x3e438c83e50cb6 0x29c207cc3d3001a 0x1abc34a8693014a 0x8ec07c86fd097a) (w 0x270407d405d80ba 0x188a07cc00d0e1a 0x1c4402d81f30716 0xf2437c896d0d26)))))) (q (q (q (q (q (w 0x1fc08e83c5024e 0x3640c0824d0626 0x1c3407d80ff001e 0x17407c823b001a) (w 0xb4438a86c90ab6 0x1ebc49e407f813e 0x19e410f865b04f2 0x27742e387190b16)) (q (w 0x1fc37e80c714ea 0x156c11d805d0dc2 0xb4438a809f0e1a 0x239202ec7010d92) (w 0x10dc384831502b6 0x27e0f884ac80ff 0x2a5207cc4d103d5 0x115c4d840fb801e))) (q (q (w 0x3ee38680fa81fb 0x13f2126c4010815 0x27aa128c35f06c2 0xa0c10f455b8f0e) (w 0x188e14184ea8c43 0x129234ac3870955 0x3ec3d0c4ad06c2 0x1c1422b80fd03d6)) (q (w 0xb4438a870d0976 0x1ebc1388a7a8f5f 0x122c168871512fa 0xbb420747af8dc2) (w 0x20be28188ae8f9f 0x2a1425d87cf0e09 0xb4438a8693026a 0x1a4c54b82148f9f)))) (q (q (q (w 0x16443ba82570976 0xb4438a86c90476 0x7ec051865b0ab6 0x1742c687cf059e) (w 0xb4438a86c90476 0xcfa02ec3970f5e 0x29fc186805f1102 0x852051c6c90e02)) (q (w 0x1c241d38a9109be 0x1be425a840100fe 0x4dc0518409081e 0x12ec38284570d26) (w 0x1c542ff85af0fba 0x1e1402e870105a2 0x1fc54540a38bb2 0x1c1422b8693026e))) (q (q (w 0x28c03fc4c30976 0xb4438a86c90476 0x17dc03f40a380ba 0x1b2411d805d0146) (w 0x208a02ec2d10e2a 0x13c429869303ba 0x133c0a380ef1206 0x1464382854d0a06)) (q (w 0x29bc25d85c70e32 0x17437e8a75018e 0x1b2411d870d05a6 0x1c043d782d10e2a) (w 0x176168871514f6 0xb9c19488810671 0x1abc2c683090746 0x25b437c80fb097a))))) (q (q (q (q (w 0x1b2411d805d0e22 0x1fe16887150e02 0x163403f805f0d25 0x174388896d0df2) (w 0x12f435786c90476 0x1fe38082d10e2a 0x10cc19d83070e11 0xffc261804f06de)) (q (w 0x15342e585f701de 0x29d406385c70f0a 0x3ec03f8a930dfa 0x1c444b686f905ce) (w 0x1c04364823b00ba 0xff202ec2d10e2a 0x174541407f87a6 0xcda02ec2d10e2a))) (q (q (w 0x28e182838705ce 0xcfa07dc47d0949 0xd7c19c42cf860e 0xca61ef83fa85a3) (w 0x101a128c2510951 0x5640ba455b8966 0x1b2625b822a8b1b 0x1e0237cc1590459)) (q (w 0xaac118470d85a6 0x3de07b82548f5f 0x102a3e7c13710b1 0x18c19c4823874a) (w 0x4dc0fc820e80c7 0x1fde0ec87f69103 0x22260aa81dd02ed 0x532016c02d0281)))) (q (q (q (w 0x22be20c841d0366 0x1d72472c4010fb5 0x233a497c437087e 0x31c10f496d8546) (w 0x272a4d8c78712fb 0x5ba4e0c7650016 0x5ca4e5c0290046 0x5ce030813103ca)) (q (w 0x7260e4836b090d 0xed24eec3dd0761 0x1f2617b89230f92 0xd5c538c3a31405) (w 0x29ee1ee8a0694eb 0xfea53ec1590451 0x24c2c74a7f87ba 0x544429889f0422))) (q (q (w 0x1a143be89250452 0xf744328a8383ee 0x2a161f2854090cb 0x5da545c9cb0e15) (w 0x2a144324a91807e 0x35433e88658cfe 0x19c45458a910b1e 0x6f415486510d16)) (q (w 0xaa648d82a70382 0xac4157886511d9 0x37433e80d70ca2 0x7dc10880930b1e) (w 0x1a141548853113e 0x29d433b42af89ca 0x4bc4da42af855e 0xaa4429820f0546))))))))) (q (q (q (q (q (q (q (q (w 0x2462432c1f70d0a 0x6242c789d5049e 0x1a14097815702b2 0xabc116867103ee) (w 0x84444f88650d16 0x1a141548853041e 0x4dc33842af83ee 0xaa4429820f055e)) (q (w 0x19c2154c1f70d0a 0x3aa154c2a91506 0xdfc42142af934a 0x246614a847090cb) (w 0x1c1a4d2c3e507f5 0x3744014707816a 0x26d61e489ce9007 0x1f3c4e7c4bb0d01))) (q (q (w 0x2a0e383858e94eb 0x7dc11681570166 0x4d401181749517 0x19dc463868a9523) (w 0x83409788130546 0x19f40ba81770ca2 0x163c06e803f01ae 0x2e434282271522)) (q (w 0x11c54148138126 0x2a2c04988130452 0x304463481383ee 0x1a244098a74918f) (w 0x26407042a98552 0xf4c1d8409982ae 0x23ce0ae88f29027 0x1a02154c2a90ce1)))) (q (q (q (w 0x28d253ac4bb08ae 0x2a2e09b8a8388ae 0x10f421b86810d06 0x2a4e20d86829523) (w 0x2a5633d81371071 0x2a4621f8a910d0d 0x20d452ac78714a9 0x1a0c5568680952f)) (q (w 0x10cc21c867b1533 0x2a6654c86709537 0x5c2548ca910ce1 0x22040c487f702aa) (w 0x10cc3388683026e 0x1a1422b845d0d0e 0x4ec45c4a9f84e2 0x194413c894c9547))) (q (q (w 0x2646094899114c2 0x1f4e34084010fa5 0x19f2557c473119d 0xa04328894d018e) (w 0x162c11082790d16 0x4a415486750c02 0x240c0f888f8929b 0x23e63428271058a)) (q (w 0x19c433d87b50d01 0x130c548842f14ea 0x19dc11c894d0f6b 0xaa433a827911f2) (w 0x1a2c26784c70d12 0x1a1446a88f8929b 0x29945304a75899e 0x8e44a68a658f6a))))) (q (q (q (q (w 0x1a243458a750cee 0x25361548675098e 0x2a4425d87d30cf5 0x1e1c2fb87d38986) (w 0x1a0c557827914c2 0x29d433b8239129a 0x19d426386890d16 0x8ec3e9494d8552)) (q (w 0x131c34482a90cea 0x4a411c883494eb 0x19c413c880a9563 0x19dc138823b14c2) (w 0x2534300858b1562 0xaa433a84c70d12 0x23e407c82c4956f 0x29d207cc2710d0a))) (q (q (w 0x8ec33a48f9956e 0x131c3448a758552 0x1e1c2fb87b4956f 0x9e455b8a649573) (w 0x1a24154867501f2 0x3e647c8683098e 0x19dc11c8ab91561 0x253447c868301f2)) (q (w 0x131c34482a90cea 0x10e454c867a81f3 0x295453048f98866 0xb142718279153e) (w 0x220410787f70962 0xaa433a8685026e 0x273c13884c70d12 0x253633884c70d12)))) (q (q (q (w 0x1a2c06389910cf9 0x223e094888f0442 0x17dc2618a911535 0x19dc338888f0f0e) (w 0x1a1c1548675129a 0x29d4263868901f2 0xffa07cc4c70d12 0x4dc487488f870a)) (q (w 0x48443f8616921f 0x19f4428857c929b 0x12dc16180c7129a 0x2204107890d0fee) (w 0x2e43288671026e 0x29841108279051a 0x18042ff858b0fba 0x12ec53a86810986))) (q (q (w 0x143c28286890d16 0x19d4342812904e2 0x15f607c867f0552 0xfc41e3804b02dd) (w 0x3c42c7867d009e 0x2d405984b7018e 0x4dc10b820f014a 0xa0405c86710ca2)) (q (w 0x162c2a68a610442 0x130c28a86810c02 0x19d409484c10976 0x19dc24580f90552) (w 0x161433e458f8afa 0xa0c42583dd129b 0x163c34485010d16 0x19fc15486750252)))))) (q (q (q (q (q (w 0x163e2be867701f2 0x4a43c884631419 0x19d411b858e9323 0x163e2be86770552) (w 0x8dc15b87f514c1 0x1fd60e682a90cea 0xffc338837f1529 0x1a042ff84010fba)) (q (w 0x1a2425d82390986 0x1fd4141868b0a02 0x3e433f82a90cea 0x1fd62c7857d0cee) (w 0x185c44081db1135 0x17fc3ee888f0ce2 0x12ec11c84c30d02 0x19d434285010d12))) (q (q (w 0x226e07c867f0552 0x226c34582831321 0x19d42c787f50d06 0x163e2be86770552) (w 0x4a423084811525 0x106c24883fe8feb 0x1fd40e581550d06 0xacc328827900f6)) (q (w 0x1f7433886170eea 0x7340e9859b0bb2 0x207430085f70bfe 0x140434482390986) (w 0x8dc41b46178252 0x95c42986170d16 0x4a42be86770b1e 0x19fc15486750d0a)))) (q (q (q (w 0x8e454b457d81f2 0x140c34486770d16 0x15f4343850d0a22 0x3e415486750252) (w 0x1ed43e986828afb 0x163e07c86890a2a 0x19f430bc0c713b9 0x1624431867f0b0a)) (q (w 0xaa433a8129106a 0x20d43c385f70b1e 0xaa433a82b10252 0xaa433a82370d16) (w 0x1a0454f890e8253 0x1a1c34484390ce2 0x3e413885110a1e 0x1a2421f88f88553))) (q (q (w 0x4a428185010d0e 0x3e42be82a90cee 0x4a642484ea81f3 0x292c34142a98506) (w 0x13a22bec4e911be 0x5544db458f87ba 0x19c605c83c68ca3 0xc5a134c2691101)) (q (w 0x1a5233ac42506ca 0x11cc2f2467788f2 0x1a0e0fe82288cfb 0x250a342c1ef02ed) (w 0x28e229bc0590a6e 0x12fc33946958742 0x15f434047b581f2 0xf7428686870f6a))))) (q (q (q (q (w 0x19fc26385010d16 0xdfc1fe85cb0f3e 0x143434383cf0cf6 0x131c280868b07ba) (w 0x29bc4ee457d8cfe 0x132a33fc0c70cf7 0x11ec2fd457d8afa 0x1a1e14382b28d03)) (q (w 0x1a2e1e9836f07f9 0x15f4344c4bd0d11 0x1a244a680f90ce6 0x2a9a07cc0f90ce6) (w 0x140c557457d8a0a 0x1076217841c8ce7 0x2562051c3c90145 0x8dc4f54689885a))) (q (q (w 0x1dd611b87748f6b 0x11523e9c505101d 0x142c46a44558882 0xd6e1f4835a8feb) (w 0x2224fc50b093d 0xdcc1ad40098732 0x1a9c033862c86b7 0x1a9c02f871686e7)) (q (w 0x20d604988e8901f 0x255a41bc12f12ed 0x2612424c0f90156 0x7b4256489b8022) (w 0x1e5c53141ed88b6 0xbdc05e83b28f2f 0x1e663cc80ea91ab 0x106a10ec2430439)))) (q (q (q (w 0xbdc20c48e9835a 0x8ec06380ec91f3 0x25363a8898a921f 0xec24abc4cf0971) (w 0x12ec3ab4959817a 0x262e0648220930b 0x1cf24c8c0b90f91 0x19ba4dbc3e507be)) (q (w 0x26de4db866107ba 0x1e543a9843d0e51 0x19940658a068f2b 0x273e25d86d30e62) (w 0xed24f5c4bb0ed1 0x12ec39f4a0d8faa 0x1ca252ac7491497 0x211a530c3850702))) (q (q (w 0x1efc46f4a658a02 0x2cc37180088f7f 0x18e17480628013 0x130a53ac3e709d1) (w 0x3e428b4a91887e 0x146e07c851a8a2f 0x1472292c0f90a49 0x3e4291451d81f2)) (q (w 0x15c607c85708a47 0x15b22b9c0f90ae5 0x3e4290456d81f2 0x15a607c85688a43) (w 0x1ffa067c0f9019d 0x3e40be47ff81f2 0x1607c800482fb 0x24fa4c1c0f91305))))))) (q (q (q (q (q (q (w 0x3e44f8493f81f2 0x7341b784ac81f3 0xa1c1f284ec93e3 0x148c2b2814e9527) (w 0x1b4c21786d4952b 0x1cc45408732952f 0x23c0874a998e3a 0x157c116408f811a)) (q (w 0x24c620089309537 0x2a4a54fc7dd1349 0x12fc3aa4a85950a 0x8b40a881889527) (w 0x129a553c4b109a2 0x283a0c9c19f0326 0x14ca507c463085a 0x126a28bc0590a2e))) (q (q (w 0x3c2fa453386fe 0x2abe3a280110016 0x5c2340c6811429 0x103a558c177004a) (w 0x3043cc413d827a 0x56c18a8426956f 0xf6c1ea85b69573 0x11be0d6846e9577)) (q (w 0x8ac433c15110cd 0x219c37d4abd845e 0x8d44be4867845e 0x2afe0ac842a92fb) (w 0x108a560c043062d 0xc02561c4250096 0x206a562c5b70b42 0x12f435f481b862a)))) (q (q (q (w 0x289e1788a268d7f 0xffa563c54b14d1 0xbdc1934ac98fba 0x102401684069597) (w 0x46e079811a805b 0xeba566c0c90761 0x31c4ec4acf85e2 0xf7453783b493b3)) (q (w 0x258e4b1859094df 0x1fac2044ad1856e 0x11140c381850ea2 0x7dc11441858892) (w 0xbf406683b2830f 0x1d4602589e4888b 0x25f2025c04b0631 0x17042c747eb9062))) (q (q (w 0x170623183dd018e 0x1f74434883b0e4d 0xf74231858f0c1e 0x1cde2c287368e4f) (w 0x20c61ee837f0f7d 0x31c14186b109dd 0x1c9c3ad49e587ba 0x1d9422484471462)) (q (w 0x1d14280876d0a1a 0x2902223c737098e 0x148c2b244498f0a 0x212a39bc8af0e4f) (w 0x27941ee8a6f082e 0x1d160638283046e 0x1efa3adc37f0f85 0x1f7c15c476587ca))))) (q (q (q (q (w 0x1efe41f88de8edb 0x11418c47df85ee 0x20fe00f8004808b 0x260a129c3dd04a5) (w 0xddc1ff401f803e 0x260e22389ea9097 0x111c3b481850d7d 0x14428d8578830b)) (q (w 0x612223c1d700aa 0x13aa0c2c6a31306 0x31429246a384fa 0x64424a46bf817a) (w 0x1e7c46f47698936 0x31c01982209307 0x27ae1bd83fe8067 0x29be0a785690ac1))) (q (q (w 0x2b4e142827d0ae1 0x103a56ac46311f1 0x51c20f4ad78662 0x6dc20d4ad9845e) (w 0x1bfc2614adb835e 0x2b7613886388dff 0x1d8a56fc29f12bd 0x105c1114ae1892a)) (q (w 0x2b8e09f85b28447 0x109a572c261040d 0xa540c44ae782be 0x2ba60c2822b051e) (w 0x132575c45d0819 0x6144b64aed80ee 0xa8e0c282a292db 0x1032577c457081d)))) (q (q (q (w 0x91c4004af189c2 0x2bbc0cd892b108e 0x66e0c284cf1206 0x13ea400c29912bd) (w 0x25dc35b492b8532 0x24aa579c6d10dd2 0x1b1435586ad099e 0x24ae36286ad0a0a)) (q (w 0x28e2064c0c9043d 0x2bd635c86bb0f52 0x62214ec1850539 0x6143d64189830a) (w 0x1f4e0c287d28f5b 0x22521a3c185068d 0x6143054895830a 0x14ae0c2852a8c17))) (q (q (w 0x214a2fdc1850bf5 0x6144964853830a 0x149e0c28526925b 0x2482489c1851225) (w 0x61437d4921830a 0x2e0c2800a8df7 0x7a247ec18511f9 0x61400741e9830a)) (q (w 0x460c28010801f 0x127a4dcc1851371 0x614137449f830a 0x7ae0c281ea84df) (w 0x23da3fac1850fe9 0x6144ca48f7830a 0x29460c28a50932b 0x226a3fbc1850fed)))))) (q (q (q (q (q (w 0x61455e489b830a 0x22360c2888c957b 0x219a340c1850d01 0x6145534867830a) (w 0x1ab456f86c4830b 0x2c3014aa78caa 0x2bde06b822e95bf 0x179a57cc27f0ae1)) (q (w 0x17ba57dc00b0022 0x2bf60058011001e 0x184a57fc0670671 0x2b7a580c6390242) (w 0x102256fc011001e 0x103a581c13308b2 0x1fda22cc13308b2 0x85c10887d303f2))) (q (q (w 0x1fd440547d384e2 0x2c00885b2960b 0x9c42828b04960f 0xd2e1a58494960b) (w 0xb34163828f0fed 0x17ec3fb89329613 0x29e2499cb0904d6 0xab40c44a79855a)) (q (w 0x244e48988109613 0x95411481130131 0x266433818903fa 0x15c2058c0b1115d) (w 0x16d2089c25904be 0x66a433c0d701a2 0x7cc0bb419b8a06 0x2c3609b824c9617)))) (q (q (q (w 0x622238c2a308e1 0x29a2587c1dd03ce 0x4dc4424b118182 0xa9c15081889627) (w 0x7640f180988543 0x1bc204cc299058a 0x3c0094b1587e6 0x1292009c00b0022)) (q (w 0x2c1a58bc47303ce 0x3c57d4b07801e 0x2c66147818895f7 0x1f6a58dc1f70df1) (w 0x53a58ec6f9096a 0x262c06481af835e 0x262e3ed85ee8193 0x16ea58fc0930c05))) (q (q (w 0xa9c11780d701a2 0x1c2c408885302a2 0x2bde0ab8af68e17 0x54404a82550311) (w 0x61457b822f0b76 0x221449b812f0542 0x206204ac70b03ee 0x25413a88530542)) (q (w 0x6165878176812b 0x5e212ac04f02dd 0x2c8609b82690fee 0x129258cc2951631) (w 0x17d2591c6c10f52 0x262a592c0d101ae 0x4bc150498b85b6 0x6f40b74b27910a))))) (q (q (q (q (w 0x214c5934b2990a6 0x2cae40c8852964f 0x2cb647288f11261 0x1be419a81fd0309) (w 0x2b620c2c159163a 0x5140b84ad984f2 0x34438b4b1d9562 0x19d42134b2f81ae)) (q (w 0x2cc647884248ceb 0x1e6a44bc8970935 0x149a3cdc3b104f2 0x2cce0fb88a115d2) (w 0x2ca248cc9191129 0x544225420d841a 0x214c108444b8972 0x24660fb89189653))) (q (q (w 0x79c0c28ac102ed 0x71c47883650312 0x8bc2af87db0996 0x61611681fd096a) (w 0x1092560c1331171 0x293c5314b3588ee 0x11f623e84a8949f 0x2cde42984e103ba)) (q (w 0x62259cc3730e55 0x214c440890d1172 0x6ee0ba81790376 0x17ca3eac7d51481) (w 0x4dc0dd45f38b36 0x5540ed81708377 0x1f563ea886e9103 0x222644483350ca1)))) (q (q (q (w 0x85c0fc812f0311 0xbec2e948b98422 0x106a17dc3db06ea 0xada232c4650292) (w 0xa7c52c45f38be6 0x2cf61ef8a069677 0x15c0e988b301dd 0x2cfe0e782b69167)) (q (w 0x13fa3ddc7bb10dd 0x11242a14485890a 0x2d061f9863c8893 0x29025a1c2a5161d) (w 0x1440764a7794ee 0xd041ae831a81db 0x11842144341867a 0x4e4175840e968b))) (q (q (w 0x2d260ac8674968f 0x157a55ec2a11579 0x56437c822f09e2 0x2d3652d841a9697) (w 0x1dda5a7c8ef05ad 0x1dde1bf85cd8b9a 0xaf63fb82bd0d05 0x2c605885631575)) (q (w 0x5643ed833502ed 0x1a0e1788b44866b 0x6225a2c1d3056d 0xae25a8c1e503b6) (w 0xbf428c4b5383a2 0x8cc3104b558296 0x28660e98a188c43 0x233a57cc27b15f1)))))))) (q (q (q (q (q (q (q (w 0x28725abc481055a 0x74c15a4b59850e 0x2d6e22e87e6856b 0x12d40fe8b350311) (w 0x1dca59ac2a10462 0x19b41e983dd12e2 0x2c641624b5d87be 0x2d860f8845b16bf)) (q (w 0x26649984cf0131 0x2bea5b1c3810659 0x3345aa4b6587e6 0x51c1788518819b) (w 0xa7228cc4250846 0xda449e457d8afa 0x8b25aac4cf09f2 0x9ac0f44b678126))) (q (q (w 0xa5c09088fd0596 0x214c5ad892c83d3 0x62247ec93d055a 0x116c14e44838906) (w 0xb1422d87ac925b 0x24b43f34b5b89c6 0x10ec3b7492d8ce6 0x4fc2054b698eaa)) (q (w 0x123c2744b6b85d6 0x11e023842696db 0x12b25b7c4610949 0x101c0f5889b070e) (w 0x1fdc0bb489b8812 0x3f4257889a96e3 0x285244dc4571206 0x12042124a158902)))) (q (q (q (w 0x1fdc446817096e7 0x100413481371582 0xbac09c824c96eb 0x2dde0df848685d7) (w 0x2de632f889b0cc9 0x23ca5bdc8310e91 0x2cc421341bf837e 0x2df658c82289663)) (q (w 0x2dfe0fb8159106e 0x17ec139829d1429 0x20de41b8b18942b 0x44005800f0b71) (w 0x2c760a88b1c9703 0x2e0e3a984330e99 0x2c5a5c2c0fd03d5 0x22345b94b1788b6))) (q (q (w 0xa940c44b738312 0x2e265a08970970f 0x1fb2584c2a51611 0x26640c447ed8f3e) (w 0x233a5c5c4af09a2 0x9da243cb55090e 0x139c24d4277848e 0x233e0e7811289cf)) (q (w 0x27625c6c1f70e0d 0xb4c56249d9846e 0x1c2e1ab870a958b 0x23a25b0c51116c1) (w 0x8d43f548e98292 0x279611b89e48fd7 0x262001c0030191 0x10c447c40998a0a))))) (q (q (q (q (w 0x23e60608b3c8193 0xff259ec2a51371 0x35c55e47bd8f7a 0x2e4609b88ba971f) (w 0x1b025c9c05701e1 0xfac5ac4b95914a 0x19dc5a184fc972f 0x10541d94b4388f2)) (q (w 0x2cf43394b998442 0x2d5e28184cf16ae 0x2d125cdc5310a85 0x12125cec38510ee) (w 0x1792242c3f3055a 0x24722f2c40108fe 0x26c42c84b9f88d2 0xcc0774ba1856e))) (q (q (w 0x16543c388c31747 0x1fc43964ba58b22 0x2c3c0a88176974f 0x2ea6408826d10a6) (w 0x2eae0e881cf0ae5 0x19ca5d6c8531171 0x1a725d7c99b0546 0x1a5a34ec697087a)) (q (w 0x12d41154a2f945e 0x2ece141868e9763 0x140c3398b170545 0x1d5c2178760962f) (w 0x1ae421786ba976b 0x1fce3f98740976f 0x1184118827909dd 0x2e42138429096a)))) (q (q (q (w 0x1e7c42d83b105e2 0x2a525dcc3dd0f0a 0x35c2de4a958366 0x25d64ba80ea9777) (w 0x1c8a5abcb570cad 0x1d325dec43d085e 0x2ef65de8721086e 0x3c008800b05b5)) (q (w 0x1e763ce8b82977f 0x12d45c1c1fd16e5 0x2f060ac82a30452 0x1aea596c1c71659) (w 0x12f45e1c6c10866 0x4dc270840e978b 0x10cc3914bc79626 0xc943eb4bc98e52))) (q (q (w 0xff2191c3dd0646 0x1e142eb885b063e 0xc8c07885430a9a 0x250c3e2431f87ba) (w 0x2b4c5cf85708647 0x1f5e05e87988f8b 0x233c12c825f0f89 0x35c068860284b3)) (q (w 0x2e7e26d84068f8b 0x1a525e5c2e713ea 0x1ef234aca1708ae 0x1ef61d586a9109a) (w 0xdfc3de85e5160d 0x1a5c34a84610d4a 0x1a9c34d8bcb1462 0xff22f2c9f90802)))))) (q (q (q (q (q (w 0xa645aa47bd912e 0xf741ef8aa68533 0x1dec075489787a6 0x3045e6c3fd13f3) (w 0x14ec2b24bcf87be 0x26064c080f097a3 0x1aca2f2ca2d0bc9 0x12f44418af505ce)) (q (w 0x1ec2fd4a2d8976 0xf7c55b411d823a 0xacc46782b697a7 0x2d2c0c248cf95a6) (w 0x131c5ae4bd582b2 0x2d2402487da96bb 0x2f664ee877297af 0x2e241d785c50ee5))) (q (q (w 0x24c433682f108c2 0x131c3aa8ab711ca 0x29ec3ab4ab796ba 0xe8405c84db1472) (w 0xeac265850117aa 0x8c45c1851496bb 0x30433682a1166a 0xbc455981590172)) (q (w 0x1d5420088e51582 0x179425f8ab716ba 0x2ade0de81889567 0x9e415782610c85) (w 0x2f5c05c84b50452 0x1ba43f8883b030a 0x5641d58ab30e92 0xf745e642af8bca)))) (q (q (q (w 0x1ec436280b906fe 0x132c3f886c1030a 0xabc36186b7114a 0x6162f281590756) (w 0xabe1bf80b91059 0x1bcc3d98bd50f8e 0x1bd445284cb098e 0xabc3624ab38756)) (q (w 0x131c3f887b117aa 0x8f43618b950996 0x1ba2157c3ab1566 0x61415786b7047a) (w 0x9645a941858bca 0x1542cd8523119e 0xdfc1fe89c70bae 0x96441d86cc84b3))) (q (q (w 0x1b6c36b805d018a 0x1e6436f83dd0fae 0x140428686df07ba 0x1b4445186c7098e) (w 0x6160c286dd0d56 0x2ac212cc3790929 0x8a459781fd0fee 0xabe0ac82971252)) (q (w 0x12b60f88b610959 0x1cac31683730d09 0x12b43b7837f070a 0x2643b9882d06de) (w 0x1a1645381590756 0x19c02d84011691 0xb040918b71163a 0x1a14139826b0bf6))))) (q (q (q (q (w 0xabc3a481591266 0x2ce2160c3ab114e 0x20b40bb837f070a 0x14443e382bd0ede) (w 0x1d240ac82b10582 0xabc33680c1114e 0x229c36e42af914e 0x6162f28185055e)) (q (w 0x1ab2157cbb90b95 0x12ec35c42c1897a 0xabe1578a7e8d0b 0x2b7a3ebc1590d8a) (w 0x1f5c4b88ab387e6 0x2b4a3ebcbd30caa 0x1f5c35b4b1d83a2 0x1f5e1608241097a))) (q (q (w 0xc7e261831f1459 0x1b1418f8bb90bed 0x122c28184bd0d6e 0x14a218fc1590822) (w 0x1ae4516c4010272 0x35c06884bb0c06 0x2dcc56088828d73 0x1ae43d784b503fa)) (q (w 0x12f435b8bd30caa 0x1304120831f0a2a 0x17940c287d702b2 0x1f6a18fc1850582) (w 0x163235cc2db05ae 0x34435c82a10262 0x2cb449847af81ae 0x96c13185708faf)))) (q (q (q (w 0xacc58e82b8965b 0xd0c2278258963b 0x9942b8425994ea 0x1e144ee425d84ba) (w 0x113e50a809884cb 0xbc423085c510b5 0x1b1444188e51262 0xac425e86b7112e)) (q (w 0x17941d5831f089e 0x2d944af431f830a 0x44a227c6df129e 0x44e4678b1d02f6) (w 0x1aaa0bdc44f0cad 0x6160c2831f097a 0x26c218fc05b15d9 0x31c535444f8476))) (q (q (w 0xecc20088fa8bcb 0x1e1c3c288830442 0x12f435685e50a86 0x233e0c2823b018e) (w 0x183c27484610a31 0x1adc44b83b110c6 0x8ec06388830802 0x12f446785198562)) (q (w 0x2f4c47a4897830a 0x141435b8adf16aa 0x233c25e88970d8a 0x16fa44bc1850476) (w 0x8d407545bf818e 0x277437448cf818e 0x150c3c387850c42 0x23d60c280c7119e))))))) (q (q (q (q (q (q (w 0x1dcc339886f0edd 0x9e42a685d70e92 0x17942a1878712fa 0x23ee0c2889711ea) (w 0x1d2c409c8131389 0xf6c42587fe93bb 0x63415c4b3987aa 0xec20c6c25f040e)) (q (w 0x31c10c805d1672 0x2ce61e9886884bf 0x1dac33989c50ec6 0x9e411a818d04be) (w 0x27744be827f04f6 0x23ec4be8279018e 0x1e1c3c285990bae 0x150c2a5854d0c0e))) (q (q (w 0x61447a85e50a8a 0xf4c43486f284bf 0x25f413c84fb0ce6 0x150c2a687870bae) (w 0x1ba437b84cf01d6 0x31c47a825f0f8e 0x97e0c28235112e 0x298a47ac5e50309)) (q (w 0x15b42b1814f007a 0x10443b3818d11f7 0x16643c285450c0e 0x25f413f827b0a96) (w 0x150c3c382350442 0x61444b80c711ea 0x8843b588fa93bb 0x9ec0638621046a)))) (q (q (q (w 0x634409897d04fe 0x16644be827913ba 0x152c30387870f0a 0x104447a85450a86) (w 0x18860c28235018e 0x3aa409c3dd0b7d 0x13143e388130a86 0x188437a87b30dd2)) (q (w 0x8d444b80c704be 0x204c2a1425f830a 0x25f2262c749119e 0x2d5413c80eb0f12) (w 0x13143e387730c7a 0x31c12f82b1114e 0x97e0c28235112e 0x2aaa262c53b00e9))) (q (q (w 0x2ce4360453b818e 0x14ec13c8673127a 0x1b1428087c10f62 0x150c2a688130bae) (w 0x228c35686b714d6 0x86412f86c3114e 0x61644b8185018e 0xb5212fc9f50e3d)) (q (w 0x14ee176800f0022 0x188611f823d0de9 0x2ee23c4c4bd0c99 0x2b43c4489782b2) (w 0xeba467c1850f13 0x167c17243af85a6 0x2a441bf8a1091eb 0xabe0ac82ae91f7))))) (q (q (q (q (w 0x233c35b86ab0d1a 0x218c30b86b693bb 0xa0c063821f0b12 0x61445187890d5a) (w 0x1b0a3c4c9dd0432 0x27743c488cf0a32 0x18dc44b86428a33 0x225e5ea84c68f13)) (q (w 0x1e244eec3dd0841 0x1e260c280ad0c86 0x18ca42dc2d310b5 0x1e263c48185015a) (w 0x28460c280ad0c85 0xf744f288db13b1 0x2b445386389557 0x146450880c70cf6))) (q (q (w 0x20aa3c4c789030a 0x225c3464a1187ba 0x1adc1d58a110172 0x1ec63d884ca9673) (w 0x2aaa59cc4c11672 0x143c35688130b96 0x31c50886b313ea 0x2e5435b8b390d56)) (q (w 0x1dba28cc7890a32 0xcc28b4789897a 0x23424fac05d0d1e 0xe241b648d1818e) (w 0x193a508c07d060e 0x1fc40c280ad0a32 0xfcc2a34185919e 0x1b142678adf08fe)))) (q (q (q (w 0x21ba467c519030a 0x1aca555ca91117e 0x2e7430d8aab1422 0xfcc27f8aa704f2) (w 0x133c3608adf08fe 0x146436286b70216 0x1b0c46786ab0476 0x2acc54748cf830a)) (q (w 0x1b1446784cf0a06 0x1ada467c1850a32 0x614467865511f2 0x14643f886c4919f) (w 0xc7a28cc185119e 0x32c3d148cf85e2 0x15cc4cb47a3851a 0xb9c2ad8a9c91f3))) (q (q (w 0x45c40c455b88ae 0xa7c4998801090e 0x24b650a892c822f 0x24ce14f8aa1160d) (w 0x13f4270825107e9 0x1e66056879884a3 0x16224cbc0c7046a 0x32c4be8235158e)) (q (w 0x62423d825092fb 0x9cc135829d03d6 0x285625d86d29423 0x284426789031105) (w 0x2c144fd4aa78756 0x28442678903154e 0x2a343ab4a118756 0x150c07580a50976)))))) (q (q (q (q (q (w 0x202c13c823b1362 0x1b1406582710d52 0x9440ee86908197 0x1292128c47b0756) (w 0x1bac22b8251037a 0x1ab4429847b0976 0x12ec37542518de6 0x944267890308f7)) (q (w 0x2c1449942518de6 0x2a9e14f8aa115be 0xa7c5538b551381 0x2ace097820e954f) (w 0x2aca4e1c9c30819 0x202c5ad87ad0962 0x1aa4563c27103e2 0x2a8259ccaa70d8a))) (q (q (w 0xa964dc86f1054a 0x1caa33cc7870cf1 0x1a025a4c62d00ae 0x12a2139c273053a) (w 0xa761af845b032a 0x2642340c28d12f9 0x25f6114822b028e 0x18ba36cc6d90659)) (q (w 0xe84207499180ae 0x12c449d84e296a7 0x9c41d18211042e 0xda42544a039406) (w 0x17ec0f5847c96b7 0xa744234b5d84d6 0x29e214ec47912da 0xa7c5504b6187e6)))) (q (q (q (w 0x2e5625e86b69707 0x2b0458780fb0311 0x2e7622b84af09a2 0x3ee0f880fb0bf5) (w 0x8fc5dcc2410d59 0x2f4e57b85ba979b 0x2f225eac4bd1255 0x12ec3a94bc9925e)) (q (w 0x2f7604980b697b7 0x25e25efc1510bf5 0x2842139c1f104e6 0x2d845c34979954e) (w 0xfcc5834aa79542 0x13f453c8b3c970f 0x266c267896d16ca 0x11e40648b8089fb))) (q (q (w 0x19ba27ec4fd08c2 0x32e2458b390196 0x1a4435489331421 0x25b624589789267) (w 0x94458a8a790549 0x8144b684cf0916 0x193c4b8863684a3 0x2a845b08b3c854b)) (q (w 0x194c5838979899e 0xca2508c6a90d1a 0x27ca53cc6790b96 0x2e145b74b1587ba) (w 0x12f4346827113c2 0x1a4449983dd08ae 0x684010493393f6 0x1f9c35441a1810e))))) (q (q (q (q (w 0x1a3c33c85ca9673 0x2844583829d0652 0x2ce443c84bd0d52 0x2dbc2744a1188ae) (w 0x1db42e581cd0f3e 0x1db612b83dd07f6 0xbc417384231449 0x17e426188cd080e)) (q (w 0xfec4f085cf08c2 0x12bc466c3dd10f2 0x21e4508876d1206 0x1a6c4fd84571266) (w 0x24ce06386cc8edb 0x18d20dbc1b7092d 0xb6c578449795ba 0x3c005853b0022))) (q (q (w 0x21fc00c89f49423 0x1f74077878f159a 0x17fc2c5854d0f0a 0x8641ee86010bee) (w 0x2db44164acd818e 0x130c1d888630c1e 0x1a9447d80c7159a 0x1db43524acd87ba)) (q (w 0x2b2656485fe95bb 0x3bc05580a713e9 0xdfc34780c70f1e 0x194c1f983ff12e2) (w 0x223c58383290c66 0x18042a6858b0d52 0x21e426185ff0fba 0x2a2458349f595ba)))) (q (q (q (w 0x28a4517869f0802 0x27ec3b689f50d52 0x27ce4f984c293eb 0x2782544c3dd10f2) (w 0xf7458383071202 0x28a4517869f0802 0x1db44fd89f51512 0x74457c43078d36)) (q (w 0x1aa23b6c2b90566 0x402480c503162a 0x153405580f1002e 0x41c03689f58ab2) (w 0x25fc3b5406d848a 0x25fe35f83b2820f 0xd5c0fb813f148d 0x260c34f85191502))) (q (q (w 0xca43478653052e 0x17dc2ff87dd159a 0x1a5c35489fb0986 0xeac282884d11f6) (w 0xc1c34885110d4a 0x291e2008b9e86af 0xb9c1ab8a290d3e 0x141442688fb0d2e)) (q (w 0x1a4428886a50756 0x291a1abc9fb060e 0x291e517869f05ce 0x2a2634885110d49) (w 0xfea514ca29148d 0x11540db4a4787aa 0x1a920dbc263165a 0x115618384c31202)))))))))) (q (q (q (q (q (w 0x1bfa480cac90985 0x74459687ff00da 0x15d43008559039e 0x1f744f5856b0a72) (w 0xada036c4c30bfe 0x15d4036881d036e 0x18042cd86930d42 0x17fc3ee888f13d6)) (q (w 0xf6c26185fd0bda 0x1014523845513e6 0x17fc3ee835713f6 0x23320dbc6330986) (w 0x115618e8a250802 0x1a3c51d82a11761 0x4ec200869f0e8a 0xb9c5778407027e))) (q (q (w 0x194c34684550d2e 0xd5c35488c7097a 0x115c1838503036e 0x27ec1838a2913f6) (w 0x32a0dbc879036e 0x1b02065c51112da 0x9fc59f4357897a 0x14e63b68b2d08ab)) (q (w 0x12ec39048cd8aea 0x27e288809e92db 0x12941b084bd15bd 0x115c28881f1013e) (w 0x110c06487589453 0x11042218ae09477 0x2b3625d86648883 0x248c2b781b306a5)))) (q (q (q (w 0x1db2064ca3b0192 0x27c440e4353965a 0x140c481825707fe 0x26aa2b7c457099e) (w 0x22fc26149238a0a 0x200432c456f8ade 0xdfc3b848bf8cae 0xb3e1c482ce9357)) (q (w 0x2bea1c4c9eb1199 0x28ee28189711686 0x29a2520c0c71481 0xc841da4add818e) (w 0x1f4c35e4ae187fa 0x2aec5704af18dde 0xdf455d4ae19096 0x14d4570805907f6))) (q (q (w 0x64053851d0a36 0x18e43e9863480b3 0x2940198af100b2 0x86402e80eb01de) (w 0x15343c287dd018e 0x18042fb85ff0b16 0x6dc25e823b0986 0x174523838886fb)) (q (w 0x12ec3a745358432 0x1643b1856f148f 0x17fc3ee85f70f0a 0x130c300854d01de) (w 0x140c550801295c3 0x178c13c86310c96 0x19e402e8ae1000a 0x17dc2c580330032))))) (q (q (q (w 0x18042a68a6b01de 0x90425e80c70986 0x2582002c37d0432 0x29c02c851706fe) (w 0x17fc3ee85f70f0a 0x4e00c85fd0bda 0x1924564837f0a6d 0xf54002888f0026)) (q (w 0x3bc019801913e6 0x162c02e80c714d6 0x17fc3ee86010a9a 0x8641be82410986) (w 0x4e2888ac6800b 0x193a1bec4bd0d89 0xec41ee876b00b2 0x1f7407580ef0066))) (q (w 0x17fc2c5854d0f0a 0x31c26186010bee 0x1410c805d0476 0xc042d18564800b) (w 0xb9c19d4059829e 0x9d423888528603 0x33b83ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096762224659),(2,544992736026746935),(4,972887482822893715),(5,1687685),(7,1687687),(8,1687699),(9,1085473625216458911),(15,20856405592772658254225414),(16,7674638262766329274510),(22,8707894651362471149736),(25,11437373169657519874055),(34,1035941177416278159),(35,1040455772025315463),(37,1035941177416278183),(44,30830486416546751565848582),(46,1491011),(49,7969930299079226695813),(54,11053866268715675805162560068090023051555621806096),(63,193529012559952),(71,10551960982613777358867),(74,58035191665077630039932992),(76,9408803354027618656425),(79,1085497266528592041),(80,2398355985748246061078),(81,1085493418707771593),(88,3991977687542609293825567331096167787627200535),(100,3992146471252161624255490651304732565120294978),(101,72844901642513939004055604),(102,463918594133516295),(103,212945636025492529259076435972),(115,1400650271914360840),(118,10330505474837949087751),(123,75564874335441879278280851),(124,421967749342159459622698879993444592402436),(125,77380144848943119651545257),(126,1153054011127464123),(131,210023767433310),(137,1000352270494138392211066650677),(139,633902377990588222768273498271),(141,8191210140627843072027),(142,549703715124119264223695126673),(148,170982581846078),(150,1121523314164293729),(158,1062975419295572101),(166,1324087980348203014),(167,1324114368627269638),(176,8523413684433464918150),(185,779215655408902277),(189,869294792096792606),(190,32038784983802034472189980),(194,127005673316405),(195,104465887043750),(196,12483674284),(198,96725429056284504722087956),(201,1085498366040055973),(205,1148550411500372164),(208,7674696811760508346510),(215,1324114369768120326),(219,92367097700439),(220,128452426897000134244352014),(221,125906229469320),(223,1040457420286337199),(228,131957436235919),(244,1153027619761152145),(245,132504104681649),(246,1153054009718055057),(250,77380144655278989489987729),(256,1148542163887808659),(262,57733181571102857730629768),(270,11437256077716543168550),(273,767556375848779145243385061398),(292,7969961827575354613895),(294,127008962543780),(296,77380661380280883172008000),(297,12618144956902162350135),(298,792726454291169289),(300,37272551695187691657453164375678201947836954255426),(302,14905446626656480772125),(303,140754199248968),(306,1860056471602651158),(307,140202162528415),(308,1031430430090764457),(311,1153027619626934417),(313,9445881516148374560937),(315,864796144500637868),(324,1720444884026351671),(332,1153061706232504503),(334,9445881516149314134199),(336,105015642783903),(337,140200551833772),(338,9445732852276197244956),(340,1400689310483095607),(343,8523220013702877814871),(346,314470925933343356385992605713),(350,9482495749231985631398),(352,105565196853312),(356,127008492937417),(359,8523368653386268418184),(360,67405584369311056089612424),(362,108311694327940),(363,109411205955716),(364,116008275722372),(365,124804368744580),(370,1459221259950268420),(373,1040457421494231173),(375,8412688190593211465860),(381,4169428084752130891798),(383,12027664488512367419398),(384,1031438677367636104),(385,6653437518339196800118881595760708),(387,140748763635799),(395,963883583378350214),(396,1035941177416278150),(397,1035945575865442438),(399,59848063818106017361830023),(401,1062275868309898563590751469634),(404,193520556761119),(410,69823804988457783896965289),(413,1148521821110706345),(416,69521204585161854402232454),(417,15053020595190753755202),(418,113809252466820),(419,1040435979809554582),(421,111225344864159681416372293),(423,1612345848116158543),(424,13209454081026391023695),(425,8194885795656482901272291365470237),(427,131953475919984),(429,15237582624165011775561),(433,1396185707164639263),(441,1117003217701371920),(446,139650057355385),(452,3925366735148544090211014647609288722303344669),(455,131955422724295),(471,188022797295683),(475,999917878962176135),(492,193520556793887),(497,1585320400517718047),(513,8191327264457945768071),(526,13208413748962578186278),(528,27649646686),(544,1657456611449176144),(546,1540287703248461831),(547,2271810634803806764752605657825289),(548,1265568125979009046),(549,631417732092808934304823713959),(551,1860053172396474423),(554,11806425149669892349999),(556,1085493417432424617),(559,131957302001836),(562,13208377720715449131055),(567,13503521126143398363185),(573,125357211459648),(574,77380144848943670346776751),(577,1076487318427615404),(578,1148555357825917087),(579,9445881515601101832366),(580,1144046262788145326),(587,103908144218140),(591,140203907358901),(598,77380144722834633168183465),(610,14942214005765513011206),(617,14093884491596093464663),(618,436900846740488214),(627,911162256478245234053829091376),(635,77380661420845722727334094),(638,487326889899260193470566289282385478082614),(651,21763099804354644795244548),(652,15503622231),(653,1769950938648330244),(654,1787965337157812228),(655,153941761785876),(656,1751958533056086060),(657,1823994134176776196),(658,1842008532686258180),(659,9371810781190369230996),(660,125909249327237),(661,6678505073388205277318),(662,2398346976349430923272),(663,3547445),(664,1860017436120891414),(665,111225344864159682557190192),(666,479170744036687511011976068510750635122717),(668,1000352269977598010409215254557),(669,15369617605),(670,3350799),(671,14093884489946423025695),(672,25703489630),(675,9408965508355497320607),(677,3514649),(678,3547417),(679,3350811),(681,3416349),(683,3514653),(684,3547421),(685,1085493418774831252),(686,3547423),(687,130857387319462),(689,3252519),(691,3350823),(692,1769972931565568044),(693,14352044320389790793794),(694,1783483730447679532),(695,631422266265329500101330608184),(696,1819512527466643500),(697,1842030525603495980),(698,14942340130748496445506),(702,140203102052543),(703,3449141),(705,3837359660480806289416),(706,2040023),(707,3449143),(709,3547447),(710,1040432130579267720),(711,1720444884026662999),(717,3547457),(718,3252549),(720,3252551),(721,3318087),(722,80273342496875),(724,180875501813815),(725,3449161),(726,3481929),(727,3514697),(728,8191322758109539254407),(729,92368775725188),(730,1026900988382969956),(731,14610298737421724516418),(732,900800198816596040),(733,864771401797632064),(734,1143994578694602878),(735,227055460081719),(736,4685981958111478079543),(738,188574767890526),(740,1080944183911415920),(742,3800466180030908203081),(745,3579091736498750930966),(746,963850593599782998),(748,3383655),(749,3449191),(750,3481959),(753,1396149973103861779),(754,1261055728782073876),(755,819735405523927094),(758,3481969),(759,1035908187637710950),(761,1661864000788824112),(762,80273342496864),(764,3449209),(765,12953559214),(769,810728206269186100),(770,657604719426961424),(771,3416373),(772,3137857),(773,1148543812014350496),(779,1540300898059345975),(784,136352327213109),(785,1720444884026400823),(786,77378632022259989718745104),(797,136904097587335),(798,16644685944),(808,1085494517078286505),(814,711649014467035166),(824,999917328870719511),(825,140203907670206),(826,8523413693230765883526),(827,9445881516149314232496),(828,15237402453789557317663),(829,4685909891719199383574),(830,1148554810352263394),(831,572010484829003831),(832,4685864838129934131229),(833,127004733988935),(834,125356406153268),(835,11806488200064943980575),(836,13208440776058035019846),(837,193529013477473),(842,136905372786917),(846,1026930677478531177),(849,1720444884026400827),(856,1724912745901907990),(860,8523220013704153186436),(863,1842020080779714564),(868,116011228913814),(869,99516809379987),(876,31435023117833411533914120),(881,1031423831812767891),(888,13825998912),(892,1040432131183288470),(893,1148518522240204950),(895,4464580475937247166520),(897,8855473082259450224692),(899,99517749076101),(901,6752323575429654020160),(902,1540284404713676831),(903,8855464075059792781364),(905,9372026978707803414633),(907,1116972980930379896),(909,8855464076159304409142),(915,1328598175166021636),(923,7261360160767892067384578992553988),(930,4685936918815998222391),(936,972895731106242695),(941,1855545175393943625),(946,4685981958111478022175),(948,13577312605488242360365),(950,1000352269977598010409483698231),(954,1441187618913443871),(955,4169428084752600719433),(956,8855473083358559150134),(957,2892057),(958,104465887043734),(959,3468379737511642185736),(960,1540284404713701407),(961,9408812373322977894598),(962,3383639),(963,3383607),(964,136355548889141),(965,1265545583910117398),(966,279253966913716244),(967,1261055728178094100),(968,1720444884228038718),(969,72544293883936524698296489),(970,1080989268317249641),(971,154487222747191),(972,3468379729814859522070),(973,860257354125074454),(974,1080990369707925609),(975,3383679),(976,1153054011597381808),(977,572008835561480223),(978,972892981723308165),(979,12282388635),(980,1067452075250319412),(981,141303955062848),(982,106115691282591),(983,69822513563232643100893320),(984,1121495271315406900),(985,977386680309317696),(986,170428664832031),(987,2892061),(988,141303955308608),(989,170981642215497),(990,34156213156237184156172336),(991,4685981958111276752966),(992,17114800344),(993,226505905651792),(994,6752319066331931508788),(995,141295700869184),(996,31133566520765789206003734),(997,1148518521434792086),(998,1148518522240098454),(999,1031424932129874068),(1000,132506520928452),(1001,1148524019999645844),(1002,4169428084752130842646),(1003,76775645023141754001875113),(1004,53332622893126),(1005,1040455772025577641),(1006,3514721),(1007,4685981958111276752969),(1008,127008023060630),(1009,7121298999746992791697),(1010,572010484359217183),(1011,140754603049148),(1012,8191327264457543114887),(1013,3210026236890128506933),(1014,1860056471401144375),(1015,11437526296993122934822),(1016,2089209),(1017,1035953266741813344),(1018,1148550409084199093),(1019,106115355779241),(1020,1396146674501804047),(1021,140753327587507),(1022,571992890495336486),(1023,262470492037476332793191841836),(1024,140202632290487),(1025,968374537145360519),(1026,12617949331),(1027,3579060207452397232150),(1028,33249297426092078395867158),(1029,9445818439365111021737),(1030,869295344739147911),(1031,9150490364358582894712),(1032,103366375415956),(1033,1860056471602651191),(1034,7969961829224622055559),(1035,1071983718196240553),(1036,855784546259771542),(1037,8523395679382683246727),(1038,4464580475937112916016),(1039,148569731631237255140802199564),(1040,1040428282288341127),(1041,1031448574045749397),(1042,869294245496037512),(1043,1445725306958438462),(1044,194070111248406),(1045,4169401061505099178006),(1046,572010484829126678),(1047,140203907211423),(1048,4685981958111478079561),(1049,900806792731754519),(1050,972895730300788883),(1051,869299743725363369),(1052,125909249630372),(1053,2040009),(1054,67102504256071074493677710),(1055,20856405592772658119983110),(1056,2892105),(1057,3837359660480806305800),(1058,31435650401713008532832264),(1059,140754603065566),(1060,1823994134915096582),(1061,193520556679241),(1062,1144031964371361887),(1063,4685981954812271992902),(1064,9482657902460755419305),(1065,12685058222),(1066,141299392217236),(1067,137454121574547),(1068,100617461989524),(1069,1540300898059345987),(1070,124258908332179),(1071,194072325898302),(1072,572010484359241759),(1073,3514711),(1074,4169432588350818664456),(1075,8412539543764673265764),(1076,1585329197751713865),(1077,1589806406750928952),(1078,3579091724402914983992),(1079,193521630584905),(1080,23019135070),(1081,17181909207),(1082,1040437078246555702),(1083,21542740048),(1084,1376313),(1085,3579028674008131764272),(1086,153941761785864),(1087,1585329197751713809),(1088,1040427732532756625),(1089,15302295673),(1090,103366375415972),(1091,6641476438213530296372),(1092,8892371094352428392617),(1093,34155733495849772466618390),(1094,1040433780048076967),(1095,193521630584849),(1096,1080956276055875657),(1097,122060287959190),(1098,106115557138606),(1099,9187518997881305768086),(1100,141303955308656),(1101,9445818459157058560188),(1102,124259243876499),(1103,103366375415941),(1104,99517749108884),(1105,105565331554361),(1106,2040049),(1107,2040001),(1108,31435023117833409252196360),(1109,180873421029384),(1110,1860056469454905382),(1111,108209708009455643145977862),(1112,900799097895395409),(1113,34154847921516100177805329),(1114,92368641007625),(1115,18858385488),(1116,846776247426293908),(1117,132506520928420),(1118,3468379737511642185748),(1119,9408839363574861578270),(1120,2398346976349430923284),(1121,3449113),(1122,118761685811348),(1123,69824827367455),(1124,2398355983548685664276),(1125,9224227824150620070042),(1126,435580207154399965940830382033066300727325),(1127,51083240913905368058355783),(1128,100066162040855),(1129,1261048031596412933),(1130,1540287703248609299),(1131,141303955652672),(1132,8412616116501197168692),(1133,12987016795678822875185),(1134,99136086640974748803276808),(1135,1720444884228038750),(1136,3137895),(1137,1144019871287582878),(1138,1040457421293019305),(1139,117658348609669),(1140,13208337187765825708079),(1141,9150553435095270719608),(1142,1026924081684324520),(1143,109413689344135),(1144,1144046262788087982),(1145,1071983720276615343),(1146,1747451636101980164),(1147,132504104657056),(1148,277332120402588641210264829996),(1149,4464621025928227135544),(1150,9445881509553250934943),(1151,1148524020133937318),(1152,544992736026689592),(1153,1153058959735431356),(1154,8855401035659521876039),(1155,127008760733831),(1156,1031448570488758405),(1157,1153061708313157822),(1158,124807187701924),(1159,10330721664664707694600),(1160,124806717800596),(1161,1153061704621793428),(1162,1031423832416747653),(1163,131403921899695),(1164,869298644213735593),(1165,100617462079638),(1166,38387453479834795660214320),(1167,1148555358832672879),(1168,1148518522441531542),(1169,1148548761762930847),(1170,104465887043719),(1171,130857387729094),(1172,869295344537821334),(1173,8191165085933495566388),(1174,1153061708514517185),(1175,1080990362527146057),(1176,1071983720276615337),(1177,900819986871287831),(1178,125908511432852),(1179,103366241173637),(1180,99136086640987943144554504),(1181,131957302001829),(1182,140754602934462),(1183,1787965339640979460),(1184,1720444883154198590),(1185,123314603042287727034376258),(1186,869295345343127702),(1187,968380035039117471),(1188,968380035039142047),(1189,193522570109019),(1190,15302508644),(1191,869299739899117598),(1192,9408812373322977894601),(1193,1148554258851373176),(1194,1117015317564088440),(1195,140202900865202),(1196,188022797295635),(1197,1720444883154100286),(1198,17047339134),(1199,140202632290494),(1201,176480139853886),(1202,9150553421901131186296),(1203,210015244132399),(1204,140203571814588),(1205,9445858998153324757169),(1206,125357748330568),(1207,140203907727582),(1208,1153061707239055519),(1209,11437233557518913232918),(1210,207261700112404),(1211,106115154485412),(1212,9445881516149314068639),(1213,1157525167309062198),(1214,470472529852196690280275697737),(1215,15090976931200427900932),(1216,544992733274734600),(1217,1860056472676524126),(1218,139653278580857),(1219,12101532540045925842961),(1220,8412530531066719535204),(1221,59848580340443732211957862),(1222,3088713),(1223,8191322758106854899847),(1224,1143993478645620745),(1225,999917328869679127),(1226,118210990497924),(1227,423386197420056605),(1228,1085494518957400239),(1229,140203907260589),(1230,14362984534),(1231,9445602263833748308127),(1232,7969961829224622252167),(1233,122060220711062),(1234,193522570108959),(1235,74961370777929633565278328),(1236,1860020734723022870),(1237,9372026922630763913289),(1238,99135754586070623149162501),(1239,1117025212766429304),(1240,1860034479021031479),(1241,69825498693694),(1242,118210990350469),(1243,1144031963700273247),(1244,9445858998149767930030),(1245,122408425186410819356295234),(1246,119688342092277903713206338),(1247,8228216240753963761694),(1248,16107815024),(1249,71335072983965762309210276),(1250,140204444467390),(1251,3579091732648849211400),(1252,99515802632220),(1253,792726454291046533),(1254,1445689569004937238),(1255,68916667744239412367335518),(1256,7969961829225025052831),(1257,15237582597774652137494),(1258,15436906723),(1259,972891882211819653),(1260,572004985794388016),(1261,972892981387763859),(1262,226507918942295),(1263,9445881515601102094542),(1264,69826371133534),(1265,572019281996030046),(1266,4685968444013389815863),(1267,963857187447693335),(1268,1144046262788169902),(1269,193521630584909),(1270,12027664488512367419431),(1271,11437445232199427612719),(1272,1153054011596349489),(1273,544992736026804280),(1274,15975150614598385876997),(1275,1585320401457192977),(1276,194067560579092),(1277,15302197369),(1278,1860056472676524094),(1279,16712081601),(1280,15680799877894595477584),(1281,9445854494003203416245),(1282,4685968444013859700798),(1283,53332622893078),(1284,463924094242054217),(1285,38387453493361538668879903),(1286,1589822351347335190),(1287,38387564200851427920691238),(1288,125907907354788),(1289,1080989266169765993),(1290,125356540370998),(1291,16712081624),(1292,111225344855152483302383633),(1293,34155954870289455863029782),(1294,14093884491596093440062),(1295,115457101755155197662339103),(1296,4169459613798484279344),(1297,13023910283277224443984),(1298,1035937876733272169),(1299,905331286368460871),(1300,8892362073957624782969),(1301,1080990365681393769),(1302,127008962322565),(1303,1080973873006977129),(1304,1121527164602957921),(1305,1585320400987488287),(1306,129757876101284),(1307,17114800369),(1308,129757876101316),(1309,77077913330985767428939830),(1310,118761685827734),(1311,16711868605),(1312,1540287703248609335),(1313,99517077823622),(1314,17114800321),(1315,15301812331),(1316,16711868609),(1317,15301812320),(1318,16711483504),(1319,3837386685926659776550),(1320,7121298999747663880337),(1321,14429782136),(1322,16644866144),(1323,136904097587350),(1324,9408965514402811355326),(1325,197370860912702),(1326,67102393589116880758653070),(1327,53332421566486),(1328,1080973868241920017),(1329,188022327394359),(1330,140204444598494),(1331,1126026915805282482),(1332,1261038685546323990),(1333,1261043633482809364),(1334,1441187619047661616),(1335,32040297616812779986280454),(1336,16711688341),(1337,1261048031596429329),(1338,1720444884026613847),(1339,31133049917342388127719446),(1340,3579060199205120696351),(1341,69825498636310),(1342,1040435979809603753),(1343,193522570109015),(1344,127008962584740),(1345,132506655170724),(1346,69825498456095),(1347,129757741654180),(1348,141298519375936),(1349,1085494519158710441),(1350,1031427680908943508),(1351,9445881521099398504670),(1352,1693419987928686648),(1353,136354743648309),(1354,33551454927356013437829124),(1355,8486529194685113376822),(1356,7895945109968381460552),(1357,1071983717189468310),(1358,1031443076018151572),(1359,235853767778335),(1361,125909249466541),(1362,207263780880439),(1363,9445881516149313994911),(1364,972895731106570390),(1365,544997683828957240),(1366,1040457421494329513),(1367,1687648),(1368,96768366002309),(1369,846776247694762153),(1370,4685909895567490080799),(1371,105015844151468),(1372,1040455773166313607),(1373,119687567288493311217205314),(1374,824253301151490198),(1375,8781690634857772146857),(1376,125909249401001),(1377,130857387704455),(1378,262474119257666047147497807878),(1381,99135754595085519656919108),(1382,125354929758238),(1383,188029843783767),(1384,4685896368825488048176),(1385,14905541226988472623148),(1386,108203546837467972772749385),(1387,8707894637619850805385),(1388,886420382019098321365909422143),(1389,1612345848116011055),(1390,10330568525234947137565),(1391,13825900596),(1393,8449424029661579591814),(1394,93089686439286747301126164),(1395,1040455772025577607),(1396,869295345343234198),(1397,1031448572636536996),(1398,59847953106111429574983815),(1399,132506520682660),(1401,738643119742304308),(1402,7231934386406568001588),(1403,855784545857036423),(1404,14905446628856175190060),(1405,13825916982),(1406,15436726374),(1407,65289669010057028514947217),(1408,725166955476254736),(1409,1085493419445690537),(1410,1148550409084117161),(1411,1687720),(1412,140200551743647),(1413,1085460430070096008),(1414,1040457421158785193),(1415,132503634845865),(1416,10330568525234812739613),(1417,1031427681043259561),(1419,1148550411634270377),(1420,106115691372716),(1421,1040432131384615062),(1422,1000352270494138392211066683448),(1423,6641507992001781465140),(1424,1031430429688012936),(1425,77380033916260050394710068),(1426,824246153117728864),(1427,7047480494406338158751),(1428,99517749117076),(1429,7010614028956664668310),(1430,14905446628856040898589),(1431,9150409306713055330424),(1432,9372026980363782176934),(1433,1144014922813980820),(1434,72846303851796762539057302),(1435,77380144722842329816670377),(1437,9408965514402811355295),(1440,1148554259387900024),(1442,11806425149670295011345),(1443,1062975419631083653),(1444,1117002668415320073),(1445,9482774998797564321942),(1446,4685968447862754230310),(1447,896316943107244164),(1448,102266461036689),(1449,129757741785252),(1450,140754602811582),(1451,77077913371507719519256606),(1452,115457101755155197461012511),(1453,77380144848951916751347888),(1454,77380144848943670346916029),(1455,9445602263833748308140),(1457,99135754568056224639754248),(1459,824256599484965011),(1460,9150666049822886010953),(1461,1031448572972146821),(1464,869296994006646920),(1465,9408879933363091505321),(1466,1040457420957458601),(1467,1080995317645164721),(1468,633898145016036458206090297374),(1469,74958086829595815662248009),(1470,869295345343234214),(1471,1040437629077069993),(1472,13826064456),(1473,9445881516149314166943),(1474,9445818459156521648305),(1475,140202699194527),(1476,9445881519995993972856),(1477,1130536013124788396),(1478,100617462030469),(1479,824253301151490183),(1480,1085493419445756073),(1481,1261048031596412945),(1482,12080586848),(1483,115457101755155196991250463),(1484,846844682496500415865180053526),(1485,1265542285307985942),(1486,9445863501752281194665),(1488,3210026236889860071472),(1489,93702081588658995986612231),(1490,11843201539279130116103),(1491,136902620463176),(1492,8892154901776957603976),(1493,15089945617330784911409),(1494,99517480640660),(1495,1148550411634270389),(1496,124807321936022),(1497,819747499681521727),(1498,9371981942711529709673),(1499,8486529193585601749044),(1500,864790092622274612),(1501,76773541770015293968515198),(1502,1035953272043544681),(1503,1859790),(1504,1148544910854815913),(1505,8855473082259047522356),(1506,1080990366486700137),(1507,1031432079089770665),(1508,1080990367828877417),(1509,136904567439561),(1510,105565196853305),(1511,3579060207451457708052),(1512,2416911),(1513,475426405814287247182757134400),(1514,8191165085937320853558),(1515,69823804974946435258982551),(1516,103372529639998923685421078),(1517,131956697145456),(1518,98966181159044),(1519,869298644213637287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa64139811707e9 0x1aac356892b0a0a 0x6dc1d584e5097a 0x220a08bc519000a) (w 0xc021fac1b71452 0x220c03387bf05e2 0xff443f836f0c36 0x20c435989830b96)) (q (w 0x1b1435683f50d82 0x45e0db8117097a 0x45c1fac4bd0d75 0x2b3c18041178a32) (w 0x14de12089f288e3 0x145ea4117822e 0x192608b83dd07a6 0xaac20c84cf123d))) (q (q (w 0xb4c02e87190cb6 0x196e120890085a7 0xadc40e8adb1659 0x1764300859b00da) (w 0x15d412084c30bee 0x223c32d837b0c6a 0x19544b885030d82 0x12f435586c50d7a)) (q (w 0x17fc2ec87dd05a6 0x192412084c30bee 0xf6c1ee83d3000a 0xfd408b83df07aa) (w 0x2c1436d41178a32 0x27544ab46498d8e 0xcec1088b13073a 0x11ea324c64903ee)))) (q (q (q (w 0x1b1c19d865b9626 0x12ec59086d28f7f 0xbdc366805f123f 0x2cc04c85e70fb2) (w 0xeac3e98271016a 0x1f6608b8005036e 0x143ec85370f7d 0x240a3dfc1b7022e)) (q (w 0x4c4e78afb173a 0x1b1c36d897b04e2 0x45c00281b70756 0x20dc288880a8fb3) (w 0x25432c480b84e2 0x5c204ac0b90182 0x54425d86eb026e 0x202c1368853161e))) (q (q (w 0x6dc08b880b0cb6 0x9c45898bda8cb7 0x1f640db865b0de6 0x19c48f465b822e) (w 0x1b34363887f0c3a 0x260c2e547d99062 0x140db86df0fb2 0x1f663df865b022e)) (q (w 0x9c425d8b130ead 0xfec2e589830dee 0x45c0db865b0fb2 0x9e4595465b8f7e) (w 0x1efe12082570dfe 0x24f232dc5370cb5 0x2f4a3ecc505129e 0x2e3438582ab0166))))) (q (q (q (q (w 0x1f6645f87d90d8e 0x1c2c40680b30b79 0x26dc36f86f7171a 0x1b4a385c3d30fb2) (w 0x140c2b78a3b09fa 0x130c2fb85d907a6 0x45c1ee870b0482 0xf7c32b83ab036e)) (q (w 0x1b431b44fd800a 0xf541ed8257103a 0x17fc3ee888f0dae 0xf7c38582410986) (w 0x13f436d83ab07ba 0x6dc08b80050cb6 0x15be1208aaa80db 0x3ac1d689eb0161))) (q (q (w 0x20e425a8215014a 0x4dc036856f0d9a 0x13f436d84bb0da6 0x1764300854d0dae) (w 0x130c2ff87dd0bee 0xf741ef870b0482 0x6dc00281170cb6 0x147c37d406d8756)) (q (w 0x204444280a5025e 0x1b4058c1f70676 0x90426186010a9a 0x196c1ee83df0e16) (w 0xeac0db8005022e 0xeb60688bba80db 0x2cc0978b8f0689 0x1efc408888512ba)))) (q (q (q (w 0x26dc36f8b8d075a 0xf741ef870b00da 0x140db83ab0cb6 0x4dc4bb406d822e) (w 0x12ec370870509fb 0x147e02e84c30482 0x1c3442d83d305a5 0x17dc3c285d9075e)) (q (w 0x45c0db806d0a3e 0x12ec55686d280db 0x2dd450a42d38d9a 0x1436a8117036e) (w 0x14dc36343af80da 0x1b6a1d7c005075e 0x45c36f8b571556 0xf7c0bd86c70482))) (q (q (w 0xebc1ee806d0daa 0x6dc36a82d3000a 0x5ee0368117000a 0x192404c8baf0de5) (w 0x202c3ae42d38676 0x2e404a8b1b075f 0xebe1d786ec812b 0x2dfc114879b0ded)) (q (w 0xb4c04a83af02b2 0x6dc03680050756 0x8a204ac11703ee 0x1bb443a812f0546) (w 0x7dc19d8099110a 0xb4e25d874c8133 0x1b437682711626 0x11ea1d7c1b7022e)))))) (q (q (q (q (q (w 0x5645bf82290fae 0x2542458099075e 0x6dc03680050756 0x2c204ac11703ee) (w 0x90426186010a9a 0x5ec29b80948133 0x1d841d68b1a812b 0xf7c3858099136e)) (q (w 0x5ec5c6809507ba 0x45c00281b70756 0x3ec56f400580da 0x2edc3d486b31136) (w 0x144421b842f0866 0x1428c81b7097a 0xfd428c8005178a 0xae2036c2c10a32))) (q (q (w 0x240c12b83ff13e2 0x166c28184cf08ae 0x2562ff87dd0c02 0x26636d843f0d99) (w 0x116456f827716a9 0x2edc359890305ce 0x6dc2678503097a 0x10dc28c806d0562)) (q (w 0x1d1436240b1800a 0x1b405884bd0d56 0x14641fa843306ae 0x140c128406d800a) (w 0x3ee1738aee8163 0x14441ee87a316f1 0x1d5c08bc2710026 0x45c396417b8dd6)))) (q (q (q (w 0x4dc57782e70dca 0x226a08bc1b702f6 0x2a5c4bd86cd04e2 0x122c05881170d8e) (w 0x1421b842f0822 0x7341408ba082f7 0x25344bc86770cca 0x140c1208005177a)) (q (w 0x11e41af884684a3 0x4dc4818a11166e 0x1b4a13bc503099e 0x10440db827704a2) (w 0x9460bd8005085e 0x31c217867b0ead 0xb9c3a2872c86af 0x6dc1ab813715de))) (q (q (w 0x9440bd8005086e 0x4dc07d417b80da 0x10dc0bd8a970d9a 0x1b400281b70822) (w 0x12ec192811681f7 0x150c2e580ef07fa 0x8ec00283dd1026 0x32c37b4117818e)) (q (w 0x281a065c205022e 0x1b7c00983dd11a2 0x6dc05880cb0d8e 0x9dc169401380da) (w 0x19ec3b040b1836e 0x1082058c0c70162 0x2a3c13c83d31362 0x90426785030ce6))))) (q (q (q (q (w 0x12ec54587568197 0x6dc05880cb0cfe 0x12ec54586d28163 0x3ec00980b10daa) (w 0x20e2009c06d036e 0x2c609b8271121a 0x10cc3ce8bc90de6 0x2c45e440cb8822)) (q (w 0x2c606586ed0f3a 0x117c2da805f1049 0x1f4c3f380b50166 0x12ec37582710a0a) (w 0x123c2e240cb8f2a 0xff425d87530762 0x1c4c1ee88130b96 0x6dc00280c70196))) (q (q (w 0x3ee5ba86f28197 0x3ec21f8b750dc9 0x2c605881371502 0x6dc05880cb0e35) (w 0x2c6009806d000a 0xff41ba85350c89 0x8e42df85910b96 0x32e00284390e9e)) (q (w 0xecc13f803d00b1 0x1e143c3821f0442 0x3ee063823900b3 0x16442e583890c89) (w 0x32c1ed83d501f6 0xc745ed84390e9e 0x143ce87950822 0x10541da40cb8472)))) (q (q (q (w 0x8e421087850a62 0x1e145cc40fb818e 0x45e11c85430f0e 0x29447e84dd0429) (w 0xf74535877102f7 0xf4c1ef866b022e 0xb9c207843301f6 0x4dc41c80c7096a)) (q (w 0x3ee00281b71792 0x150a08bc5bf0841 0x1d8202cc23900b2 0x1641ee8a6b02f6) (w 0xf4c1ed83df0cce 0x12d406380fb022e 0x24bc1738839081e 0x32c09b80051792))) (q (q (w 0x1e4c25c4059836e 0x133c5b9826d03f2 0x1cb208bc77101f7 0x19fc08b843f01f6) (w 0x10045408aa30812 0x32c09b8059161a 0x1b3202cc005036e 0x1c6c586843f05ce)) (q (w 0x2c402c87790db6 0x140db806d0026 0x10bc375401380ba 0x10f432240598dda) (w 0x1bb421b86e480db 0x16440588828163 0x1660098005036e 0x2c00782db080d))))))) (q (q (q (q (q (q (w 0x12941b080110a76 0x115c0f88511013e 0x226a08bc0b10197 0x144458c822917be) (w 0x2f1c20384b50582 0x115c08b82e708b2 0x4c00281b700b2 0x202c15786f680b3)) (q (w 0x4c02c8b170a32 0xe744894059836e 0x45e0fb850312ae 0x5440ab89891759) (w 0x219c116417b971a 0x7dc5c6866502f6 0x45c5da88c70976 0x140db89d51106))) (q (q (w 0x1cb208bc0590026 0x1aca0bdc761086e 0x12f4128c6bb086e 0x3c16d42af800a) (w 0x140c3f3829d0022 0x1f145d8429d88ae 0x12f446386550542 0x1164203829d06fa)) (q (w 0x4c15782e7168e 0x6dc08b845700b2 0x2c3c0a88170853b 0x4dc589826d10a6) (w 0x4c0db8117053a 0x25aa14ec519022f 0x2ea41068b8b0942 0xfc471842902ee)))) (q (q (q (w 0x2c5c35c80d70092 0x5640fb82291636 0x2e341e88009041b 0x194419883a88013) (w 0x2cc5d48bad1112 0x245c6820d0732 0xac426083ab053a 0x6dc009811700b2)) (q (w 0xb9c5e38bc48013 0x140db879d1792 0x1baa02cc0090026 0x14645bf86f30872) (w 0x1402c8013036e 0x6f442941178012 0x19aa0dec88502e2 0x20b44638ad10926))) (q (q (w 0x2f041508713136e 0x2e413c81bd025e 0x7dc58d82410452 0x141d581170a32) (w 0x4c02c81590012 0x4dc28c4005836e 0x2c6c28c40099502 0xd9400483170092)) (q (w 0x164002893111ca 0x161d581b70026 0x148c59640138d36 0x45e4248b2c80b3) (w 0x13aa0dbc0051495 0x31c1418aa50446 0x1e7c300858b0482 0x2cc5d641bd8bee))))) (q (q (q (q (w 0x2bdc59285f51032 0xa9c593420d971a 0x1544d6420d841a 0x31417e83b48447) (w 0x3ac4248352853b 0xbdc46a8736854f 0x243c0a38254855f 0x180417b854d149e)) (q (w 0x29441c84c30e3e 0x1fdc546890d0476 0x4dc134827115e6 0x1437484bd0d6e) (w 0x9a619d8b1284ab 0x111423282a70c85 0x1d1c13486d1018e 0x166c3a1870104ee))) (q (q (w 0x17643c286010a9a 0x95412084c30bee 0x9a600284bd0d6e 0x836331820d0da1) (w 0x9a43a588c7037a 0x90426184bd0d6e 0x2e520dec00504aa 0x1c7c1738aef026e)) (q (w 0x6f421984370e8e 0x1e1452041bd800a 0x146c42488d284ab 0x6da134c5610aca) (w 0xa9a0dec013037a 0x6f43a042779746 0xa3c46541bd800a 0xb4e0f787e28583)))) (q (q (q (w 0x148a198c283089d 0x2f41abc84911a6 0x12ec322439d818a 0x61e0ac8186875f) (w 0x6f43748b751729 0x2e521d9c005036e 0xcc410643f5800a 0x17dc07d874b118e)) (q (w 0x102421f82410986 0x2a2c09b8b0d0e8e 0x4c56083b307ea 0x6dc20080050e3e) (w 0x136c1834005837a 0x2420082e7080e 0x1600281b7037a 0x2628685110de9))) (q (q (w 0x1a9a009c7df0de5 0x4c37240fb800a 0x1aa2009c3dd0dda 0x1a7c42686a50fbe) (w 0xaba0dbc3ab0d36 0x172c0dec7850bb2 0x21141fe805100aa 0x15da157c2f7041b)) (q (w 0x6da183c1d70a42 0x229407d41b78a02 0xece26380fa8663 0xecc19881b701f5) (w 0x153443e8b32836f 0xff44e385d7014a 0x6de0db869687eb 0x8a40ae8a430a55)))))) (q (q (q (q (q (w 0x105628c81f7124a 0x9e420a8bb30d51 0x204c3e14415836e 0x2244354884d0d1e) (w 0x162217c6970756 0xadc1598959039e 0x175c2e5859b0f0a 0xfd41fe805100aa)) (q (w 0x1a94319884d06fe 0xeac34b86a10d26 0x146420a8879085e 0xcc434d8501036e) (w 0x3ea02cc0fb0766 0x1a42198c05911ae 0xcc402c85191406 0x3ec45281b701f6))) (q (q (w 0x6de185842680b3 0xcc63b1837f0881 0x1af21d9cb4b098d 0x2d448a43f5897a) (w 0x1af43a781f7082b 0x3742d284bd0976 0x10be39a86d701aa 0x4ec25c82751219)) (q (w 0x133c1cb81f71242 0x12f425d86bd0e9e 0x1cd436b842f0ed6 0x11062c28734885f) (w 0x10bc222c5850ecd 0x1b241e0442f8e6a 0x116623a8926889f 0x291a0b3c1670589)))) (q (q (q (w 0x1a8437789191626 0x3742d2447b8482 0x36c115448f81aa 0x13ac1f282790cd2) (w 0x11ec2224107820e 0x110c083447b8e6a 0x2a2c3b1410789ca 0x10dc21f86a10eb2)) (q (w 0x123c4ca83c28927 0x123e1cb89b50792 0x130c2fb879f020d 0x1d3c24787250926) (w 0x1cd422087670976 0xfd43a1847b03ee 0x1cd422286d7085e 0xef44778316820f))) (q (q (w 0x1094213822d08ea 0x10be00286e687eb 0x16bc07789930659 0x110630085ff0a9a) (w 0x1b1a222c4bb0e61 0x1cea23dc2410476 0x20642fd448f8976 0x1a40bb42bb8576)) (q (w 0xd9425444dd9562 0x146e25e86028953 0x119e1f0846709dd 0x108a28fc4351595) (w 0xb52295c47f0622 0x3aa298c0dd01aa 0x293a29ac0ef0032 0x28217ec14b05fa))))) (q (q (q (q (w 0x13d424445378506 0x134413580f689eb 0x4fc488852881ef 0x16960d487ee8ac3) (w 0x16fe16b82d9077d 0x5741a381c71535 0xbdc445434782fe 0x17d604980e08b8b)) (q (w 0x8f4056844901d5 0x191644a88b88893 0xed435a84df0421 0x26dc1fd85cb0f0a) (w 0x1ad41bf88068c93 0x228436086550d66 0x8a432485070546 0x26c05c82f1098e))) (q (q (w 0x34404983cf025a 0x19261f68ade825b 0x16d2328c0050d69 0x1404243465b897e) (w 0x16d625d85b4890f 0xbd61a782f5064d 0xd3e26785031205 0xbe60a582f9083d)) (q (w 0x1fa334c2410dfd 0x17cc29946738fba 0x17ce26784fe8a67 0x75233bc9bb15a5) (w 0x10620eac5690af2 0x130a2b4c41b13da 0x74c15c457992ea 0x51c21585ee8cf7)))) (q (q (q (w 0xefc34583388d93 0xdbc1e48afe8673 0xb5443783ff1702 0x130c2ff87dd05ae) (w 0x21ca345c345155e 0x1c2e31e87058a02 0x16cc5a286050d16 0x19c19e468b868a)) (q (w 0x2534586851a8e1b 0xb5421984390bde 0x1fc431e4713868a 0xd142d9868b0e26) (w 0xf2447d85b88d17 0xb5c1e383c307a6 0x5a419e471385b2 0x25341e48839036e))) (q (q (w 0x10e45c085b30bde 0xb6c2618a910866 0x1c6e1a282d705aa 0x1a2c2ca85f90e16) (w 0x90438b468b868a 0x16ca345c68b0fe2 0xf2c2df470b9626 0xf2455585b88e6f)) (q (w 0x8dc4e287170e9b 0xa0432e83f10b7e 0x1a2c13c8345155e 0x179c0fb89568ef3) (w 0x1de616c82db0ef2 0x8f41a2874d155d 0x1c5c2df87790c06 0x1d363458279138a)))))))) (q (q (q (q (q (q (q (w 0xb6c21984270bdd 0x2941d4479385ae 0x1f0438b87930af2 0xeec06f84b9044a) (w 0xb6c05c874d07e2 0x8f426782d905aa 0x146a06fc7790c06 0x206424342258ef2)) (q (w 0x89431e85b30766 0xfc432e82810bce 0xb6416b80df078e 0x1a2c13c848b068a) (w 0x17bc2308a3081bf 0x172c3cf8b5909de 0xf342dc837f07fa 0xb6c1f283f70b7e))) (q (q (w 0x16f432e8287068a 0x8961a28aaf01be 0x16cc35c89830bdd 0x16e41bf83fd0b96) (w 0xf0c1e983cd155e 0xb5c11280db078e 0x37c2de82d9068a 0x287423086c8844b)) (q (w 0xb5c16d891d115a 0xa0c15b85910f3e 0x161c10f43bb846e 0x161e1e98736890f) (w 0x1184345c4230bdd 0xb5c16d84ef143a 0x1cde4348aae8d93 0x1cdc5c083cd0e19)))) (q (q (q (w 0x1814364860f0fba 0x16cc2c383bb03a6 0xb5411285e70506 0x37c2de834505ae) (w 0x1c5c120871a844b 0x90410f43bb844a 0x13bc46d8aae879b 0xf3405c83c707a6)) (q (w 0x162c3cf87dd056e 0x18042fb85ff0b36 0xd1416b82830776 0x90406f85bd05b2) (w 0x2afa1ddc2250e2e 0x287427785ef08c2 0x262a277c2d705b6 0x18342fc84c30866))) (q (q (w 0x90416b85b309de 0x19741f28aae89df 0xb5c1e983c701b6 0x37c2de82d9068a) (w 0x2aba2c3c3bb0bce 0xa1c32e80db0e26 0x16f41a2858709de 0x89438b824101be)) (q (w 0x122206fc3bb0bce 0x70e21384230386 0x70a112c3cb0751 0x122c16d82d709ca) (w 0x59c44243bb868a 0x59e0fb89190452 0x130c2ff87dd111d 0x18f2277c4330476))))) (q (q (q (q (w 0x9bc30284ef10e6 0x59c2f3828d0cba 0x17bc13c80df0de2 0x16cc1a28aaf0776) (w 0xdfc1e48b8082cf 0x19741fb85bf0eca 0x139406f86f11292 0xd1455783bb0bde)) (q (w 0x9c42688a508b0f 0x37c37884ef0c0a 0x2abc1dd85ef04f2 0x179c146865d068a) (w 0x143c37845bf8b0e 0x16fc31e834501be 0xd1416c82db0972 0x2944302416782ce))) (q (q (w 0x161438b84ef04e2 0xa3432e816703f2 0x37c37885870bce 0x2abc1dd85ef04f2) (w 0x16842b44167868a 0x59e0b3851a8777 0xd140b385850c79 0x37c13886f082cf)) (q (w 0x118c34544ef868a 0xb5c16d84eb08c2 0x70c2f7416782ce 0xb5c16d848b0866) (w 0x1c2c2f34587868a 0x13bc25d894d0476 0x13be1a285850e2e 0x161438b84e50b0d)))) (q (q (q (w 0x17dc3cf81668b0f 0x161c2c287170986 0x59c277851a82cf 0x21ca0b3c5850e2e) (w 0x2acc22544ef8a12 0x180c0fb891911fe 0x8ec11f85e70b66 0xb6416d84ef0e2e)) (q (w 0x37c37881670b7a 0x13c19c40df868a 0x2e42a687dd01de 0x1c4c1e486010bfe) (w 0xb6416b82d50e36 0xf4c06f88fb1702 0xd1455785850e2e 0xf2443785b882cf))) (q (q (w 0xb6416b8167077e 0xd1455785ff0fba 0x161438b80df0e36 0x59e05e851681bf) (w 0xcdc19e80670725 0x2e0416b82d50916 0xd145c083cf068a 0xe4e00287168673)) (q (w 0xd1406f899d0672 0x1eec11043398b66 0x16ec55780c7046e 0x70c2f38147148a) (w 0xb6c24586b90cea 0x267419c831d05ae 0x13da0e1c34501be 0x1714267850107a6)))))) (q (q (q (q (q (w 0x31c55788310b7a 0xce40e185ef0916 0x112e1a280df133a 0xb6c41889570b79) (w 0xce416c81c30bde 0x7dc1a280df133a 0xd14557844b0bce 0x1dda16cc5b30387)) (q (w 0x133c28084f707a6 0x122c55788310b7a 0x267416c85190bde 0xe4c19c834501be) (w 0x37e1a280df133a 0x14740638abb0761 0x2ec1ab835285b3 0xe4e12a873c8673))) (q (q (w 0x6244db829105a5 0x51c0a987c9112a 0x15c31781ef02ee 0x29ac07486f7009e) (w 0x1cb43ab83930a86 0xf2c39e80c7079e 0xe4c2a142d38e96 0x84413886f714d6)) (q (w 0xb4c2de80b303f6 0x1cf406383cf0e5a 0x2022169c6c50796 0x12ac1378461136e) (w 0xe043b8862f0a26 0x1cf417b836f06fe 0x293c0a38b7084df 0xbdc3ab8431009e)))) (q (q (q (w 0xf3c39683cb0e7a 0xe4e05286450306 0x9bc1c985a90659 0x1b1437b864503b2) (w 0xbdc3ab84310e96 0x1cf406383cf0e5a 0x322137c0a50796 0xddc2a183d50bb2)) (q (w 0x3bc3bf837f06e2 0xbdc21884110db2 0xe4e2e5886e8193 0x18bc585877104aa) (w 0x51c064804f00ae 0xb4c1378237149e 0x10c43a58719018e 0xf2c39e82f70eae))) (q (q (w 0x6f2064c3cf0e5a 0x2af20dec05500a2 0x2f4403a4255875a 0x9be0288057029a) (w 0x88c0a6808f0e4d 0x15342d6803701d2 0x1574088835904de 0x171c2e182790366)) (q (w 0x1e044be87c91012 0x95433789b70182 0xbdc06486df03ee 0x1d5c36287190862) (w 0x1cf43a583cf0e5a 0x294594408f8796 0x153421480e9122e 0x27dc2e985d705e2))))) (q (q (q (q (w 0x16f2064c1f70702 0x5dc214803f025a 0x1d2c0c48b51122e 0x5640fb83cb112e) (w 0xff2096c6df0d8a 0x16c2eb8b0b1356 0x2cc07485bd0a9a 0x60c12388b9014a)) (q (w 0x1cb4064862f025a 0x2e40ac873d079e 0x26dc3628187112e 0x1d2c36f82550796) (w 0x174c34187bc8193 0x7cc3b8843b06fe 0x15c0bb862f039a 0x2e44db80c9009e))) (q (q (w 0x1b7c44b825502b2 0x1cf43a583cf0e5a 0xe8c5d640c98796 0x61e0bb81db025b) (w 0x131a137c2370a59 0x2082169c77309be 0x56c0c3435980b6 0xb4c40285bd00b6)) (q (w 0x1dcc26581350c5e 0x8dc45b80ee830f 0x61c1c080570f8e 0x1d8426380c9018e) (w 0x1cb43a5873d011e 0x1d5c26583cf0796 0x1b1409b8135025e 0xc4422c408f8ee6)))) (q (q (q (w 0x23e04786a88193 0x174a0c3c4bf0ead 0x3ba169c3db06e2 0x1440a583ad9736) (w 0x1dcc3e384c68297 0x8961cb82248897 0x116606980d90b79 0x1262277c187011d)) (q (w 0xb6420b837b08a6 0x1e142f6822114c6 0x7442c885970f0e 0x3342918af90eda) (w 0x2bc44c85190ec2 0x1c643b582070152 0x3363f5823d040a 0xcc291876d1131))) (q (q (w 0x3ac07785350152 0x152c2bd8787018e 0x8f430385930b02 0x1c643b580c7019a) (w 0xcc2c2873c8067 0x112c3a584c70256 0x4e409982550dbe 0x1dcc04786a909de)) (q (w 0xcc130864e8067 0xfea019c08f0896 0x1cf452b80a987a6 0x1f745348b110172) (w 0x98410385810a96 0x19bc056812b047a 0x3343dc84c6819b 0x23c019864f0e96))))))) (q (q (q (q (q (q (w 0xb441e240338ee6 0x1aa409b837c811f 0xda41df40cd8066 0x22c28e42558846) (w 0x3ba16cc05100aa 0x5821bec0510072 0x3344c24047808e 0xe644ed40338066)) (q (w 0x5861a482e4819b 0xb964ca83050015 0x6dc301889d1119 0x10041758ab91582) (w 0x6de387868d1786 0x237a1a4c35f15bd 0x296a1ccc5a1137a 0xeec2b644178506))) (q (q (w 0x112e26087b08777 0x1b0441885190d75 0x112c3f886c5114a 0xe0445b8b928897) (w 0x112c2c286b488a7 0xd1c4788a9a8897 0xf945024347877a 0x29f406d82790caa)) (q (w 0x10a425a84610df2 0x1b140ac83470fb6 0x1e00380b68933 0x1b0c05bc44b0d6d) (w 0x13be44388448897 0x13e627c8b770589 0x195414b80db089d 0x13b2227c3d307ca)))) (q (q (q (w 0x17ec5c245098d62 0x32456f41e183c2 0x94421f86c10a27 0xd2419b45178d66) (w 0xf1228dc2c90616 0xd24032805f163e 0x2b7a296c337067a 0xb9c28d8bc30146)) (q (w 0x2bd228bc8830a2e 0x10fc21b843d0742 0x10f628b83c90d66 0x952100c20116e5) (w 0xe5c56f82558622 0x8ec47d45178802 0xf4c1dc88e50d56 0xe8420543b98d82))) (q (q (w 0x80620082010266 0x23ec11d84990d55 0x1b041bf86c507ca 0x8061cb82008933) (w 0xf1c28dc31115bd 0x126432a80d3072e 0x1acc35b83b90402 0x2ae451686030792)) (q (w 0x144c34684010a2e 0x1ea40e684a68403 0x1b1432a828715a2 0x19241f7836906be) (w 0xee6120848b07a6 0x1aaa24cc0db078d 0xf9432a84990c46 0x129c230836509d2))))) (q (q (q (q (w 0x261c30d81f30716 0x2543cf85af0d8a 0x1adc26185f70bfe 0xee412082dd072e) (w 0x10f420282e70d66 0x154028851c812b 0x1adc1b789008773 0x24d41e4852c8a27)) (q (w 0x240443c888305ce 0xe1c35b81b70ca2 0x6de1ae865106de 0x946128892711b1) (w 0x1aac1c5812311ed 0x804356828d0e06 0x220c43084ed09d2 0xf941fc85cb0f3e))) (q (q (w 0x194435b810b06de 0x14145dc85128217 0x94408586c5108e 0xd241b0835d036e) (w 0x1aac11d89008217 0x19541cb86b70932 0xd740db82510216 0x19441a4836f06c2)) (q (w 0x142c547410b95be 0xf2c1cb83be836f 0x172c0de884284a3 0x42e085844a837b) (w 0x7821a4c2010d09 0x15f45aa41e18a22 0x144e1f289e087f3 0x77c090807b0341)))) (q (q (q (w 0xb9c17283368343 0x2dc36186510792 0x14141fc41df8216 0x14b61f283fc8a2f) (w 0x15ee23c83ed12dd 0x2dc36181df1105 0x161e14086fe83bf 0xf0a2cbc3ab0ca1)) (q (w 0x32c35643c3862a 0x21bc36087a9012a 0x7fc06a822c812b 0x295c04982d68197) (w 0x1b0a128c2510c76 0x129a1a4c4cb0692 0x2f3425d81f10f52 0x173c2fc84c310f2))) (q (q (w 0x27841fd870308c6 0x1b0c21e8adf06d2 0x1aec08583d30996 0xf02085c6b70692) (w 0x1aac1d482ed0a62 0xe5c261823b1106 0x2543464349887a 0x220c1738adf0d66)) (q (w 0x1f7426586c30976 0x42c35b83490bfe 0xe5c1d484cb0d86 0x42e5778702812b) (w 0xa44f088830402 0x113c04a8bdd0056 0x1b0c11d86ab179a 0x2aa456f402b8996)))))) (q (q (q (q (q (w 0x1a015c3970056 0x2e44494007801a 0xac052843d0af2 0x2a404a84cb0d86) (w 0xac26185ff0fba 0x1adc26586c3087a 0xae14186fe801b 0xf2c361843d1201)) (q (w 0x2cd204ac00d0d6e 0x180c18c815902e6 0x40a03ec07700fa 0x126403e808500d6) (w 0x24fc04580910d56 0x13c02a81f30a3a 0x16dc34680b90062 0x18d44a5857901e2))) (q (q (w 0x15341cb86bd0d5e 0x17fc3ee86010ab2 0xf2c361843d0986 0x1b041b8837706de) (w 0x2541c0861b06fe 0x341e486b30d6e 0x1ac4d2865480d7 0x10f426185ff0fba)) (q (w 0x341e586c30d6e 0x1aac47b8bcc80d7 0xaec256407d8476 0xdfc360807d0a22) (w 0x2f3411d86ab06de 0x23dc15d82c480fb 0x80413c87030a22 0x1e7c44184ed09d2)))) (q (q (q (w 0xef403e852d0b96 0x8ec35583c90d66 0x21e40f786b707ca 0x341e586c3179a) (w 0xbb409c810a80fb 0x1e7c44184e90402 0x341e586c30b96 0x37430189a5010b)) (q (w 0x8ec355887901aa 0x1adc1f283cb0d86 0x1f41e34095801a 0x1f632a8397012a) (w 0x1534178867101d1 0x15c1c085d7108a 0xf9403e861b13ee 0xf2435983970caa))) (q (q (w 0xf2c36186b7087a 0xd9c52e4095801a 0x5640fe81ff0632 0x24a414b880d128a) (w 0x25424c80db0153 0x21e45e6823b0d56 0x1b0c1e4839700d6 0x13ba035c00d0796)) (q (w 0x2a432a807d07ca 0x1acc1cb83c705e2 0x21e435b843d0792 0x1b0c11d86ab179a) (w 0x27da04ac00d0796 0x1f41f2861b010a 0x37406d86030caa 0x394355809501aa))))) (q (q (q (q (w 0xf2435988790476 0x341e586c30d6e 0x21654f85fe80fb 0xf3204ac18f056d) (w 0x130c300858b0506 0x3964de83fa8153 0x18d4053884b0a3a 0x1abc29a80ef00a2)) (q (w 0x15341e486b30d7a 0x130c2ff87dd0c02 0x10f435b806b00fa 0x40e00683cb0d86) (w 0x58420e851b0d75 0x1aac196832b0932 0x147449f837d0076 0xf944de86550b3a))) (q (q (w 0x15341cb86bd0d5e 0x2342fb85d90c02 0x1f7408180e31096 0x1f426185ff0b5e) (w 0x1b0c21e86b700d6 0x341e486b30796 0x38e1fd86b6811b 0x17fc3ee80ab011a)) (q (w 0x10f4035807d0986 0x18d400683cb0d86 0x122c2888b2280d7 0x804230870303c2) (w 0x12ec4418bcd09d2 0x173c3cf85f90986 0xf2c361843d0b96 0x3603583d3001a)))) (q (q (q (w 0x1ac00683d301c5 0x1ae1b883e2801b 0x29b203ec1c70911 0x2384344408d8506) (w 0x182415940e396b2 0x91c0ca8ab68207 0x19020b9c16f0217 0x80635a8195815a)) (q (w 0x8c215dc30f15cd 0xd260ae88f3038e 0x1df21e0c2471021 0x25e04b83c1013a) (w 0x93c40880930ef9 0x100404b84b90496 0x68c442409783ee 0x5740c4813b0812))) (q (q (w 0x2d9a0aec0970802 0x852125c15d03ee 0x68e09d84090346 0x92c0d189170311) (w 0x100404b815d084a 0x1ae42d9409783ee 0x11d4007831682bb 0x102c29482d48497)) (q (w 0x4fc47285b2849f 0x92c213815f049e 0x93a125c401012e 0x108c0af82d7027e) (w 0xf0604b8401084a 0x4fc06fc0df0b91 0xe7c205413f849e 0xa8c25c813b0346))))))))) (q (q (q (q (q (q (q (q (w 0xd2411888f109e6 0x4fc0af84270092 0xf0404b81f70802 0xaec5b5815c82bf) (w 0x10041e0815f0496 0x4dc571415d812e 0x25e2008097049e 0x25c0afc31515cd)) (q (w 0x1a6204bc40102ba 0x1bec293415d800a 0x2baa0d1c1f71142 0x14ec20342318276) (w 0x93e51786a68497 0x8821a4c0ad01e1 0xa620d7c21f035e 0x142c5c142998a0a))) (q (q (w 0xf060e384f4873f 0x158214ac2951031 0xa4407b43e3816a 0xa46282892c81ef) (w 0x9ca204c5111135 0x10d456a42738a0a 0x109e22188f8884b 0x2b7221ec51116b9)) (q (w 0xbcc169444f846a 0xbce14585a485a7 0x9620a5c0c30295 0x8dc15342598876) (w 0x1b3421b86d4854f 0x7fc17580de895b 0x13a658c8a7c85d7 0x13b657e84371701)))) (q (q (q (w 0x282a277c00b01bd 0x90c10f44f387ca 0xa0c08186228487 0x13d61dc856c8207) (w 0x12d40fe8b030311 0x12941b084ec8a17 0x2ef422b809f0a22 0x27e5e48a2503e2)) (q (w 0x58619681610655 0xcb6141823714ed 0xfd2252c1d30119 0xfea19ac159066a) (w 0xe221fac51d1576 0x260402981d708ce 0x148429188490aee 0x2344a082f3165a))) (q (q (w 0x166c2c5879f0fba 0x96c13180c30176 0x2a430085f70bfe 0xa0c12084c30056) (w 0x24020ebc21900ba 0x159c2f4846f1286 0x874351895b029e 0x17dc3cf894102fa)) (q (w 0x2a406184bd031e 0x234179821900ba 0x1804141858b0b36 0x75c120802b0986) (w 0x14141fc8ade8057 0x112c441800d0d8a 0x5f60638ba48153 0x8761cb825105dd))))) (q (q (q (q (w 0x9461ef8a0d0651 0x2392131cbd7112d 0x4f2177c3b3077a 0x66456b8069004e) (w 0x4cc0b8858d03ca 0x56447280491782 0x4f61b883fc804f 0x2dc361800d0ca1)) (q (w 0x6660ef86b2801b 0x2aac360857b15bd 0x66400686c50d6a 0x2dc36182b1179a) (w 0x2dc36185970d6e 0x6a40d6841e801b 0x2dc2cb86c28333 0x2dc05486b4816f))) (q (q (w 0xed2006c00d0d5a 0x1040b240a98182 0x3b606180ec816f 0x125424d819103a9) (w 0x1161b3804482cb 0x9c40f088ed03d5 0x9c4006419183e2 0x75605982da8353)) (q (w 0x77e4868823042d 0x133c1fc857d09f1 0xca61f288fa83d7 0xece11b886b10dd) (w 0x8a437c80270fad 0x644166402782b2 0x20ec39442cd84e2 0x112e49f89bc87f3)))) (q (q (q (w 0x6e21fcc9ff07f1 0x1fe4236814912ce 0xfe43c441b98516 0x11b600287388517) (w 0x1dba184c309066d 0x2702236c3f908da 0x26d406f87e907de 0x9c4402446f801a)) (q (w 0xa2c236800d08de 0x11b439483c90e52 0x1dbc49a8bda88df 0x1d4c305877089db) (w 0x13e63c584bb051a 0x13e407580a509d9 0x13b63b780bf0476 0x8ec14683e50a11))) (q (q (w 0x13b433544f9817e 0xa2c006846d08de 0x2f6a236c3f90e52 0x1dbc39480671642) (w 0xa2e145800d07f2 0xa2c236846f0245 0x25a449d82168517 0xa2c352446d84e2)) (q (w 0x2f6c27e86a48517 0x1dbc14586db001a 0xfe43b784bd07f2 0x11be25e800c8517) (w 0x37606e80d501bd 0x32276c9b90019 0x8fe11f86971016 0x343908097013d)))))) (q (q (q (q (q (w 0x27e25e84c30976 0xf7438e894908dd 0x1f744d283fb0cbe 0x1c7c11f809f0bfe) (w 0x1cb41398696813f 0x7b204fc28b013e 0x267c0a18123071a 0xb340c889370812)) (q (w 0x1444405827112ee 0x27c145800d03ee 0x14399409f897a 0x646002872e8287) (w 0x163a0f6c0050e61 0xf741fe85cb0f3e 0x28c423087f10dbe 0x1b3c34a86db06fe))) (q (q (w 0x1b3420084cb0796 0x8fe26583cf0da2 0x9c62c783dd0a81 0x131c250850b0669) (w 0xd1a139c4011332 0x132c472826305de 0x1a64145c40102b2 0x5fc26d802c859b)) (q (w 0x21cc1cb82550912 0x25c5e5828b0796 0x1464166402d8802 0x1c14016417f812e) (w 0x10045188bcb02fe 0x132a016c8a5047e 0xb434d417f84e6 0x95628c872e805b)))) (q (q (q (w 0xa2c01382bb05d5 0x8fc016893102fe 0xef413140278802 0x8a4016c4b50fb6) (w 0x132c0ac8b4b09e2 0xb4117417f898e 0xb626581590452 0x14ca11fc23d1191)) (q (w 0x1ce438e823d0876 0x95428c87310dce 0xaf40e6812d001a 0x11840e3858502b2) (w 0x131c265802d04f2 0x21a096c0271076 0x21e471819d057e 0x6240a282471171))) (q (q (w 0x1ae40688093010e 0x5c40bb803f00d2 0x131c0ac812d1562 0x1be403e836b13d2) (w 0x71c47887db096a 0x9c41d817f005a 0x1464100823e80d3 0x734016827900fb)) (q (w 0x1b9a096c00d1076 0x24c408812d0a32 0x131c15e80b901c2 0x20ec016810b02b2) (w 0x2b41c188a8825b 0x1bac31c861f0876 0x3403e86f30dca 0x13c01180611142))))) (q (q (q (q (w 0x3443d782a1169e 0x5640e682bd025a 0x2e41788279098e 0x132c0168049077a) (w 0x494010407d9076 0xb5c068808709d2 0x1f4558817109ba 0xd7401684c702b2)) (q (w 0x132c1de831706ce 0x157c3f880491076 0x56403488171536 0x7545d64021804e) (w 0x12d4016c1550e0e 0x7341ac84230852 0x125424e861d08c2 0x1a8c2b940499432))) (q (q (w 0x11440e7848d04b2 0x12d40ad802c80d3 0x1ef423084230852 0x1b5c02e804900d2) (w 0x172c1ad879f0876 0xf741fe85d10bda 0xbc4427402d86fe 0x14643f886df005a)) (q (w 0x1b1c36d80270da6 0x1b3a016c021114e 0xf3c366802d0796 0x8626580210da2) (w 0x195a016c0d90785 0xf741ef86df1676 0x84347404987a6 0x1f61f783c680d3)))) (q (q (q (w 0x2aa406d8a850ca5 0x1a443e086a9160e 0x8452483cb072e 0x20ec02c406980d2) (w 0x8401380690d32 0x8645280210d36 0x9e33e84731215 0x16623a83110851)) (q (w 0x1a60fd80b30429 0x7340f9899104dd 0x13c0a383ac810f 0x1462096c17902e2) (w 0xe84265417f840a 0xfdc1b48428833b 0xe5c3a88315005a 0x2aa44ae402d8796))) (q (q (w 0x87401685bd0126 0xe5c019824d1076 0xb61e5819d044a 0x34019824d030d) (w 0x674112802d016a 0x7e4587812c805b 0x21c0ad8170825b 0x1c1c12b80b30b7a)) (q (w 0x8dc096820f0426 0x15342eb886e810f 0x215405285e5025b 0x5fc00680870ee2) (w 0x131c019883b0e5a 0xb439e80c70e96 0x131c3e386a90042 0x9a40d7402d8982))))))) (q (q (q (q (q (q (w 0x21e07780a700a2 0x28ca0c3c7f10059 0x26ca0cec6790b96 0x320d7c3e5051a) (w 0xdfc0ce41c78422 0x75642f88da833b 0x27720f9c0c713cd 0x65c03942019026)) (q (w 0x13ba041c0890106 0xb20cbc011001e 0x8413c8283004e 0x11fc1f68846804f) (w 0x87645287468423 0x2cc2112c40110a1 0x2cc48680df02b6 0x22045d68853016a))) (q (q (w 0x23240528bac847f 0x2820edc1cd03b6 0xd6406f880504ae 0x18a411f813503b6) (w 0x1fc401682831166 0xf3c38f800d0d36 0x1cbc06386e9046e 0x122c01084cb0796)) (q (w 0x18aa0edc8a7043a 0x26c4010421d94c2 0x1741c486a4847f 0x166435086910432) (w 0x91e2a685d70a96 0x91c11f8507004d 0x185c1dc802d01de 0x10443c387850006)))) (q (q (q (w 0x31c0ed821900ba 0x18cc45386910042 0x29c1dc40038ac6 0xc2a185e501de) (w 0x31c10c805d0b6e 0x1a8445386910042 0x21c2f240038c66 0x212c2eb858b0a9a)) (q (w 0x18cc1698a5f0006 0x17420880c70d22 0x76c45380210432 0xe26583cb0d32) (w 0x9e40983dd0eb5 0x2332043c6e70de6 0x27ac1fe894b07c2 0x86402e85910b96))) (q (q (w 0x15b41dc8582847f 0x7440e7825b05be 0x17404682b3119a 0x1e1c2f1843b0432) (w 0x8fc3cf894108ce 0x24fa123c28306fe 0xee418180ef05c6 0x1f744f585b70b42)) (q (w 0x16542cc85ab1186 0x178c2338941048e 0xdfc11f87870f3e 0x1cc439a87390876) (w 0x86402e84110402 0x9c32542018506 0x9e04382010c82 0x21e59680c306ad))))) (q (q (q (q (w 0x132c01083cb004d 0xb445288a703b6 0x3426384cb044a 0x20b2001c7f10006) (w 0x132c1e586e7018e 0x8dc3e381db06fe 0x229c00184c70982 0x229437940278042)) (q (w 0x229c0018237004e 0xf2c38e40038042 0x229c3d94027879e 0x130401381870cfe) (w 0xc0ed84cb0042 0x8625f87308007 0xe0018205030a 0xe8451c84db098d))) (q (q (w 0x1e32001c3cb0006 0x162c1b1402d846a 0xc26541858c22 0x61e2b588f48007) (w 0xaca081c2370205 0x2cc36541db846e 0x34c06c85ba8403 0x186445a8b62844b)) (q (w 0x91e1c5843c847f 0x14fa126cb55032d 0x118c2794185830a 0x9664fc83fe84ab) (w 0x21fa131c3d3132d 0x211a134c28d10be 0x9ce1f6878306ca 0x1434c8397160e)))) (q (q (q (w 0x1aa445386a70a0a 0x93c1488a248517 0x1a9c43c83c90986 0x229c353815d114e) (w 0x3ee45380fa849f 0xa46453815d0d4d 0x29c1dc83d90b6d 0x2fc03580eb01de)) (q (w 0x1a5c42582670ca6 0x15343ee82910792 0xa2c12786010bfe 0x1aa435088790d26) (w 0xa64583406b8c66 0x24dc006424f8d1e 0x1aa4035824e84cf 0x27c347406b8d36))) (q (q (w 0xf1406985b2813f 0xf244da87e9049f 0x3ec34c83ef060a 0x229c353846f0ca6) (w 0x3ec27c809e81f7 0x1a9c34d848b063a 0x27e583806b114e 0x1a3c27c82490ca5)) (q (w 0xf241cb806b1342 0x229c35380050d32 0x34c1e240fb8d36 0x194c1e9824e8493) (w 0x18644d283fb00c6 0x17fc1b783850fba 0x1a9443c84c31202 0x1a6c1e4806b013e)))))) (q (q (q (q (q (w 0x1434c8b07060a 0x27ea031c8a70d4e 0x3ec031406b926a 0x3740234063960e) (w 0xc2c54084010052 0x284c51589350fc2 0x1a9c002869900c6 0xf02023c09f114e)) (q (w 0x28bc480406386d2 0x11c34b837f0916 0x27e43c88a70d4e 0x3ee51280c90d39) (w 0xacc15b81991659 0x58416c80fe8333 0x3cc4fa841d0306 0x47c596814702c6))) (q (q (w 0x66413c8285045e 0x15ac2ba85b70b3e 0x1a4c348884b1296 0x18042cd834d0d42) (w 0x1f742d785f70bb2 0x1a7c43c84c30bfe 0x48441e40ff8c66 0xc4c1b3823f01fe)) (q (w 0x36c24c82f10622 0x21e426185ff0b5e 0x2c1a07fc39707de 0x58e1cb83c912a2) (w 0x194c34784f90d35 0x2c1a0c1c8151342 0x60c2d9802305a2 0xe5c1df88c5106a)))) (q (q (q (w 0xe9c03541838792 0xc140b186a90306 0x258a035c15d160e 0x58e343828707ca) (w 0x320c1c77d0019 0x227c006419983f6 0x11a44b3849a83f7 0x166c27382b6847f)) (q (w 0x93e2fe85ed0c02 0x320c6c0ad0319 0x814101412f825e 0x83e107800c8407) (w 0x32109c2130019 0x85c0064215842a 0x2ce059800c842f 0x3205ac0b50019))) (q (q (w 0x7dc0064135826a 0x826104800c83ef 0x32105c20b0019 0x9b400641f983f2) (w 0x4de09b800c84db 0x50209dc13b0019 0x8140a24141840a 0x9d613a800c828b)) (q (w 0x228a142c8850019 0x2164006428b840a 0xaee429800c8523 0x3215ec91b0019) (w 0x244400642bf921a 0xb46371800c859b 0x3216cc9770019 0x204400642df9336))))) (q (q (q (q (w 0xbae3d2800c85c7 0x32177c9c90019 0x2494006430b893e 0xc5e312800c8627) (w 0x3219ac7f50019 0x1f3c0064347936a 0xd665c6800c869b 0x321adcb330019)) (q (w 0x2c8400643639232 0xe0e58d800c86cf 0x321c2cb130019 0x2a8c006438d960a) (w 0xef65b5800c875b 0x321e0cb910019 0x2eb400643c39386 0xcee19d800c878b))) (q (q (w 0x320ddc1bb0019 0x124c00643d987c6 0xfde1028bdc87c7 0x320e1c1c30019) (w 0x201400640cd819a 0x68e0d1800c883b 0x1a09fc13f0019 0x10540064007840a)) (q (w 0x8c6118800c840b 0x3204bc0970019 0x1a400641df83be 0x1056236800c80d3) (w 0x15a2006c2010019 0x3442ea420188c6 0x15c1a4443b81ae 0x114645589388693)))) (q (q (q (w 0x1ff2073c0e70441 0x1142110c149039e 0x1ffc057805505c2 0x1e7c2f1828901f2) (w 0xf5c1f084350f0e 0xe4c231837f140a 0x10d4110853303a2 0x3e6119828308c6)) (q (w 0xa9a110c2cd0815 0x1534077805108aa 0x8dc43785d70b36 0x10dc26142cd818e) (w 0xe4e11b853685c3 0x9e18e80270995 0x1ce21ebc137081d 0x1a6437384bd071a))) (q (q (w 0xe3451b873a871b 0x115c125438d8e72 0xcdc1c3824b977e 0x28c125433785ce) (w 0x129c0b681408147 0xa41b283410326 0x115c31e817f135e 0x1cec19b82e70ab6)) (q (w 0xb9c57780a3097a 0x115c28684a28053 0xd0418d833306ca 0xcdc05180290006) (w 0x1c2ad402985ce 0xe1c18440078052 0xd141254029801e 0x28e1738007019a)))))))) (q (q (q (q (q (q (w 0x5061de84b305d5 0x50417380290145 0x7cc3674007800e 0xf240ae402991a2) (w 0x12f41eb40a3800e 0x28c0a0c2e708ae 0x1c1e481908147 0x1a7c3a2869082bb)) (q (w 0x28e40a08699008e 0x1c1e482e708ae 0xda4125414182ba 0x115c0cd85030946) (w 0x14367415d85ce 0x66e02f83668327 0xd341ac80b30e2d 0x115c1eb86a683e7))) (q (q (w 0x1c1e780a305ce 0x243108ae48497 0xbae05689030812 0x95c21e8621040d) (w 0xfec2eb852f05d6 0x574056877307ba 0x4ac1c3864d095e 0x115c577863d080e)) (q (w 0x28c39d874905ce 0x92c00383c9079e 0x1dbc4478372800f 0x28e2a685d7000e) (w 0x1934056804f01e2 0x95c063826e8257 0x74c40780690dba 0x17c032813703e6)))) (q (q (q (w 0x1c3b786a706e6 0x57609586f5009e 0x4dc38b80b30441 0x574023819b00ca) (w 0x65a023c2e70256 0xe5c003812b9552 0x8c40780930792 0x1d24023873b126a)) (q (w 0x5b45af86dc808f 0x21e411a84e109b6 0x67c40780cd0c42 0xb9c41c8407004a) (w 0x11740d2415d808e 0x2ba42fd816902d6 0x1b740388295045a 0x188443c823500ce))) (q (q (w 0x8c40780cd0126 0x57425a84b3153a 0x21e2038c04705ce 0x28c074409380ca) (w 0x2b43a4804f0172 0x2ec441c40a38c9a 0x336494829702d2 0xf7c074877b10fd)) (q (w 0x28c066866d0182 0x21e411a83730dba 0x19340278621015a 0x1d241e4873b008e) (w 0x1c6003876f00e2 0x1c405982d10d4d 0x11e0238093101e 0x24d41a380b301bd))))) (q (q (q (q (w 0x175c1c44071800e 0x6ec35340938b32 0xdbc23840a3808e 0x15343c285d707fa) (w 0x3363a480470a86 0x1bd40f782970fc5 0x4220aec25704c2 0x57410385810aae)) (q (w 0x6c00b80530c5a 0x113c078866d0dba 0x1a9c05780cd1622 0x2dc2066c0a30c9a) (w 0x42613585fb02a2 0x5e40a881330311 0x4120aec7f716e2 0x3cc05783fb0f6e))) (q (q (w 0x4240ae84d10582 0x193435382350dba 0x33431080470e92 0xfec3a441698146) (w 0x2bdc07b80de82d7 0x97207bc1fd051e 0x3a40da8053098a 0x304086810f05f6)) (q (w 0x15342ae80f70cda 0x3cc0b4816b0bae 0x4240ae84d10582 0x33431082350dba) (w 0x11c3b3864d0d4e 0x1d240578001002a 0x5fc3af80070ede 0xa7c27d40538146)))) (q (q (q (w 0x1dcc267866d0a0a 0x152c2a68092819b 0x7410340938f1e 0x762a986070202) (w 0x3c400d8017103d 0x47c079801d0a8a 0x2cbc2a382ab0392 0x188413080930dba)) (q (w 0x543b387150dea 0x1c066876f015e 0xf6c1e980a302fe 0x133c1ef866d07aa) (w 0x1d2402983dd0ee6 0xfdc04740178c9a 0x24d41e4863d060a 0xb9c00a80170e76))) (q (q (w 0xcf200ac0a3008e 0xb9c1e4863d060a 0x24c36e4017808e 0x248c2a386f50c42) (w 0xf743368773099e 0xbc41b284d507be 0x6e05687670e2a 0x297c00d80470601)) (q (w 0x1d7c17d863d0c9a 0x1d2400b873b02fe 0x6e003876f0146 0x188436e880117b1) (w 0x15343c280eb089e 0xdbc1ff85d70b96 0x1d2432680ad0036 0x6e05180170e76)))))) (q (q (q (q (w 0x3140b3401d8172 0x98407580f10cf6 0x1bd4310864d015a 0x540518715063a) (w 0x1c3b780170e76 0x1dca023c5430b22 0x113c36e880114fe 0x1d2400b873b0146)) (q (w 0x193402385cb0a86 0x20042698772808f 0x332029c0c70dba 0x200436e899707be) (w 0x193402982650ee6 0x1d7c003876f0e92 0x5c39d80a302fe 0x8aa029c0470f3e))) (q (q (w 0xaac0e4811f0f4e 0x5fc00384cf0a8e 0x31c36e801d0146 0x1cec00d80c10cda) (w 0xc8c2cc401d802e 0x23e231811314ea 0x148c00e877307ba 0x6c06280bd0d7e)) (q (w 0x1e7c02986f50c42 0x543b38715008e 0x1d7c003876f0e92 0x28c00b873b02fe) (w 0x3045a0866c8037 0xec400d80170e76 0x5c39d801b07a6 0x1bd4310808f0ee6)))) (q (q (q (w 0x1e7c003876f0ece 0x544ac85230a4a 0x1d7c3c2829d0e2a 0x6c1e980a302fe) (w 0x563a480170e76 0x1dca00ec299032d 0x1e7c1e9876f11be 0x113c00e86dc808f)) (q (w 0x19341fd85d70a9a 0x1c3a48015008e 0x1cec051817f0ebe 0x108400d83d3002e) (w 0x563a4801b07a6 0x1fc43548541172d 0x229c34880030d3e 0x194c1ef80050d4e))) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,991319),(3,16175112393),(4,141303418388544),(5,1687685),(6,11007057972),(7,1687687),(8,1687699),(9,594280739471172763566899650624),(10,136354811420792),(11,756691606400933975),(14,140203840250039),(15,20856405592772658254225414),(16,125358687567925),(19,16711753814),(20,117659959279639),(21,314473343895708106426186997815),(22,279253417023684628),(25,17047003262),(34,126457260597391),(36,619045282396224069032445927478),(37,1035941177416278183),(44,1085494518219399334),(46,1491011),(49,131957436178623),(52,103365100068916),(53,13490258041),(54,1026887242540982300),(56,1031442525657808948),(62,7933045821429597331606),(63,193529012559952),(65,7674566190327676338308),(66,207266465456159),(67,3122248619648405979245350671631159981691297810),(70,1441221704109449264),(74,11806208975238846677037),(75,127008962437172),(76,8855337975369738035254),(79,106114147295329),(80,2398355985748246061078),(81,1117018615159128116),(84,1540282755446259743),(88,8486403099393105141824),(89,10000425012),(90,10000310324),(91,1035927981531652233),(100,1085494519158989007),(101,118209782268051),(103,212945636025492529259076435972),(110,1080982120351064196),(111,131951194325124),(113,314470925933374897526839713823),(114,119696643221691613122756674),(115,2066283055127172644872),(118,10330505474840163680263),(124,21103786607845173868458687461906112565),(125,72845713664088188186992745),(126,1153054011127464123),(127,35727201298644405109577205984214655049),(129,572017630178148407),(131,7181353014),(133,12819341489),(137,1000352270494138392211066650677),(139,262463238002875734110222065670),(141,8191210140627843072027),(142,549703715124119264223695126673),(148,170982581846078),(149,1080982672254845078),(150,154488967798857),(151,95119098552372),(154,92919806599220),(155,125905424130100),(157,125905692565556),(158,1585320401457242185),(159,8855468603949865549876),(160,8892362078352114130999),(161,126458199482470),(162,1026915284114505781),(165,463910897552121863),(166,1324087980348203014),(167,1324114368627269638),(175,1040455773166428295),(176,812186592599971412728172576772),(177,4685909879624235941919),(178,61146779990770191806619569453269368848),(185,7047507509406495703176),(189,9371981927318366920809),(190,1445703312900284423),(191,15502860341),(193,104465886789684),(194,4685968444011242233887),(195,262473514794756239832709087236),(196,12483674284),(198,96725429056284504722087965),(200,14362288224),(201,117659958976566),(202,117653515968533),(203,1966286),(204,12013690932),(206,279803768539683864220835176479),(208,7674714833306850156689),(209,864791743836618804),(212,12953559092),(215,69825498374175),(219,9408965510005369061569),(220,1052364497245899770231645462575),(222,58654294939653160419612365368234360886),(223,1040457420286337199),(225,75261867928106801688354868),(227,103366039601204),(234,38387564236878025916399665),(235,314473343895708103675260362781),(237,1441187619047702583),(239,1031443624297267252),(240,132506520658097),(244,1153027619761152145),(245,77380661375804228828143804),(246,125358687854692),(250,77380144655278989489987729),(251,12282388532),(252,12550823988),(253,103366375022644),(256,7261909813400476285068476712337480),(257,837769598262722613),(258,125906027847732),(260,103915862663220),(261,103915862532148),(262,17282053273581863058021672399086829622),(263,103366039732276),(264,1153061707843297487),(265,97867541938228),(266,846774597487591476),(267,103365100077108),(270,8855337954478413062225),(273,12101532542244949114885),(274,7932964730244871258176),(280,1031448572636536884),(287,115465993148854618477428783),(289,11437256077716543168534),(291,8892393606852470349969),(292,8191327264457341788307),(294,140754603081918),(295,7646782891502649991184493312409648),(296,436896997308620822),(297,12618144956902162350135),(298,38387564200849227957854239),(300,436893148078325780),(302,14905446626656480772125),(303,140754199248968),(305,1004350549350850589),(306,1860056471602651158),(307,103366039478324),(308,38387564173825979248271377),(310,12685107252),(312,69826371133527),(313,9445881502405955829967),(314,12684992564),(315,29233489743258859057703015209929321196482432573462),(322,103366375276596),(324,1720444884026351671),(325,105565330546741),(328,100616321007668),(332,140201625657527),(336,105015642783903),(337,140200551833772),(338,9445732852276197244956),(339,435607954930828453739312737378324975894534),(340,1400689310483095607),(343,2109625643747786017824911181496374),(346,314470925933343356385992605713),(349,12685000756),(350,100617059221556),(351,124807187562548),(356,127008492937417),(358,2292174757820628446446962002550813),(359,8523368653386268418184),(361,436896997912944662),(362,108311694327940),(363,109411205955716),(364,106115154346036),(365,124804368744580),(367,140203907194932),(368,1693419987257598008),(369,103366375145524),(370,14430052551),(375,81922609283100),(377,93696437038099775996960815),(378,108210962388052655999623236),(380,108202919607636518232317959),(381,4169428084752130891798),(382,468430991934283783),(383,12027664488512367419398),(385,6653437518339196800118881595760708),(387,33853833920188962826453008),(389,140203907358772),(393,104465886666804),(395,77378632022200064992854032),(396,1035941177416278150),(399,59848063818106017361830023),(404,38387859393790403114631199),(406,38387195193896964582727702),(408,13577884560991651110985),(410,1148550409084198964),(412,29233155004771096251301176074513592108123240456198),(413,1148521821110607924),(417,15053020595190753755202),(418,113809252466820),(419,118210989957172),(420,10330505474840029536273),(421,111225344864159681416372293),(423,140203907653820),(424,13209454081026391023695),(425,8194885795656482901272291365470237),(427,1002816059322052949835792924678),(428,100616656429108),(429,1144014920733589556),(433,869298644213637172),(441,1117003217701371920),(446,1261048031596568583),(449,1040432130579152948),(450,1031427681043161140),(454,1148535560240545856),(455,131955422724295),(457,571992890830938134),(460,7748690119768194955010960534372418),(462,1002816059838593314596422131735),(463,1148550410023739551),(470,125909249400884),(471,15301812252),(473,34155733401262084925653047),(475,999917878962176135),(476,1787969188669833225),(477,487302628465918862921066335602695125450796),(480,1085493419445657652),(481,71335072983965762107768884),(482,95668854226996),(486,11437526296993122934806),(492,15369019444),(497,8449153780144805584948),(506,7139670653093377691281150787502084),(508,136902150586440),(513,8191327264457945768071),(522,9408920466859719032884),(523,1616862092596879415),(526,12617670708),(530,13208440776058034905161),(531,33854018585804027250196524),(535,117660630065216),(541,7896030709700805820502),(544,7647018130941633363885791709167624),(546,125358687854678),(547,2271810634803806764752605657825289),(548,31133049917344037193621526),(549,2576128492272046993798201084141572),(551,1261055728110968861),(553,436889299787612177),(556,9371914350785645805694),(559,131957302001836),(562,13208377720715449131055),(573,105565331071033),(574,77380144848943670346776751),(577,1076487318427615404),(578,1148555357825917087),(579,1896049531741986838),(583,136353803968598),(587,103908144218140),(594,11806488226453558583313),(596,77380144848943670346965168),(598,8486403093895547002934),(630,9445858998149767872564),(634,262465353659940037060821401609),(635,77380661420845722727334094),(636,572023679639543839),(649,69826371133471),(651,140203102167233),(655,99136086636478846428848196),(657,1823994134176776196),(658,1842008532686258180),(660,125909249327237),(661,1148544913740849359),(662,1585336894332993567),(663,3547445),(664,968382234062151812),(666,153935386165253),(668,1000352269977598010409215254557),(669,15369617605),(670,3350799),(677,3514649),(678,3547417),(679,3350811),(681,3416349),(684,3547421),(686,3547423),(692,886463599641382996313480216648),(693,14352044320389790793794),(694,1783483730447679532),(695,544997683828957249),(696,1819512527466643500),(698,14942340130748496445506),(700,544992733274750996),(701,140203907539151),(703,3449141),(706,2040023),(707,36573843258876829008060447),(709,3547447),(717,3547457),(721,3318087),(725,3449161),(727,3514697),(728,8191322758109539254407),(730,1026900988382969977),(731,14610298737421724516418),(734,1143994578694602878),(736,4685981958111478079543),(738,34155954870293305093595158),(742,3800466180030908203081),(745,3579091736498750930966),(746,963850593599782998),(748,3383655),(749,3449191),(750,3481959),(753,1396149973103861779),(754,1261055728782073876),(758,3481969),(761,140203706269886),(762,963857191810539654),(765,12953559214),(771,3416373),(784,136352327213109),(785,1720444884026400823),(797,136904097587335),(798,16644685944),(813,1026900988382969909),(814,711649014467035166),(820,544992733879058492),(825,235860210229328),(827,2576128492272046993798201755557932),(831,572010484829003831),(832,4685864838129934131229),(836,13208440776058035019846),(876,31435023117833411533914120),(893,1148518522240204950),(895,4464580475937247166520),(907,1116972980930379896),(930,4685936918815998222391),(941,1855545175393943625),(946,4685981958111478022175),(948,13577312605488242360365),(954,1441187618913443871),(955,4169428084752600719433),(957,2892057),(960,1540284404713701407),(962,3383639),(963,3383607),(968,1720444884228038718),(970,1080989268317249641),(971,154487222747191),(972,3468379729814859522070),(975,3383679),(976,1153054011597381808),(979,12282388635),(981,141303955062848),(982,106115691282591),(986,170428664832031),(989,170981642215497),(992,17114800344),(995,141295700869184),(996,31133566520765789206003734),(997,1148518521434792086),(998,1148518522240098454),(1000,132506520928452),(1002,4169428084752130842646),(1006,3514721),(1007,4685981958111276752969),(1010,572010484359217183),(1011,140754603049148),(1012,8191327264457543114887),(1014,1860056471401144375),(1015,11437526296993122934822),(1016,2089209),(1017,1035953266741813344),(1021,140753327587507),(1025,968374537145360519),(1028,33249297426092078395867158),(1031,9150490364358582894712),(1033,1860056471602651191),(1037,8523395679382683246727),(1043,1445725306958438462),(1044,194070111248406),(1045,4169401061505099178006),(1047,140203907211423),(1048,4685981958111478079561),(1049,900806792731754519),(1052,125909249630372),(1053,2040009),(1055,20856405592772658119983110),(1056,2892105),(1057,3837359660480806305800),(1059,140754603065566),(1060,1823994134915096582),(1061,193520556679241),(1062,1144031964371361887),(1067,137454121574547),(1070,124258908332179),(1072,572010484359241759),(1073,3514711),(1074,4169432588350818664456),(1078,3579091724402914983992),(1079,193521630584905),(1080,23019135070),(1081,17181909207),(1083,21542740048),(1084,1376313),(1085,3579028674008131764272),(1086,153941761785864),(1087,1585329197751713809),(1106,2040049),(1107,2040001),(1111,108209708009455643145977862),(1112,900799097895395409),(1117,132506520928420),(1118,3468379737511642185748),(1119,9408839363574861578270),(1120,2398346976349430923284),(1121,3449113),(1122,118761685811348),(1124,2398355983548685664276),(1126,435580207154399965940830382033066300727325),(1127,51083240913905368058355783),(1128,100066162040855),(1130,1540287703248609299),(1134,99136086640974748803276808),(1139,117658348609669),(1140,13208337187765825708079),(1141,9150553435095270719608),(1147,132504104657056),(1149,4464621025928227135544),(1152,544992736026689592),(1153,1153058959735431356),(1154,8855401035659521876039),(1155,127008760733831),(1156,1031448570488758405),(1175,1080990362527146057),(1177,900819986871287831),(1182,140754602934462),(1183,1787965339640979460),(1184,1720444883154198590),(1185,123314603042287727034376258),(1187,968380035039117471),(1189,193522570109019),(1193,1148554258851373176),(1194,1117015317564088440),(1197,1720444883154100286),(1199,140202632290494),(1202,9150553421901131186296),(1203,210015244132399),(1206,125357748330568),(1208,1153061707239055519),(1209,11437233557518913232918),(1214,470472529852196690280275697737),(1215,15090976931200427900932),(1216,544992733274734600),(1218,139653278580857),(1219,12101532540045925842961),(1222,3088713),(1223,8191322758106854899847),(1230,14362984534),(1233,122060220711062),(1234,193522570108959),(1235,74961370777929633565278328),(1236,1860020734723022870),(1239,1117025212766429304),(1240,1860034479021031479),(1241,69825498693694),(1243,1144031963700273247),(1245,122408425186410819356295234),(1247,8228216240753963761694),(1250,140204444467390),(1253,792726454291046533),(1254,1445689569004937238),(1256,7969961829225025052831),(1257,15237582597774652137494),(1258,15436906723),(1259,972891882211819653),(1260,572004985794388016),(1263,9445881515601102094542),(1265,572019281996030046),(1266,4685968444013389815863),(1269,193521630584909),(1271,11437445232199427612719),(1274,15975150614598385876997),(1275,1585320401457192977),(1277,15302197369),(1278,1860056472676524094),(1279,16712081601),(1280,15680799877894595477584),(1282,4685968444013859700798),(1284,463924094242054217),(1287,38387564200851427920691238),(1290,125356540370998),(1291,16712081624),(1292,111225344855152483302383633),(1293,34155954870289455863029782),(1294,14093884491596093440062),(1295,115457101755155197662339103),(1296,4169459613798484279344),(1297,13023910283277224443984),(1299,905331286368460871),(1303,1080973873006977129),(1306,129757876101284),(1310,118761685827734),(1311,16711868605),(1317,15301812320),(1318,16711483504),(1319,3837386685926659776550),(1321,14429782136),(1322,16644866144),(1324,9408965514402811355326),(1327,53332421566486),(1328,1080973868241920017),(1330,140204444598494),(1331,1126026915805282482),(1335,32040297616812779986280454),(1336,16711688341),(1337,1261048031596429329),(1340,3579060199205120696351),(1341,69825498636310),(1345,132506655170724),(1346,69825498456095),(1347,129757741654180),(1348,141298519375936),(1352,1693419987928686648),(1353,136354743648309),(1354,33551454927356013437829124),(1356,7895945109968381460552),(1363,9445881516149313994911),(1364,972895731106570390),(1365,544997683828957240),(1367,1687648),(1370,4685909895567490080799),(1372,1040455773166313607),(1374,824253301151490198),(1377,130857387704455),(1378,262474119257666047147497807878),(1382,125354929758238),(1385,14905541226988472623148),(1388,886420382019098321365909422143),(1398,59847953106111429574983815),(1408,725166955476254736),(1411,1687720),(1412,140200551743647),(1420,106115691372716),(1422,1000352270494138392211066683448),(1426,824246153117728864),(1430,14905446628856040898589),(1432,9372026980363782176934),(1440,1148554259387900024),(1444,1117002668415320073),(1446,4685968447862754230310),(1449,129757741785252),(1453,77380144848951916751347888),(1460,9150666049822886010953),(1469,74958086829595815662248009),(1470,869295345343234214),(1475,140202699194527),(1476,9445881519995993972856),(1481,1261048031596412945),(1491,136902620463176),(1493,15089945617330784911409),(1502,1035953272043544681),(1508,1080990367828877417),(1511,3579060207451457708052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143538b871389 0x2c1a00dc6990556 0xd4292404781f6 0x11e0238a2e806b) (w 0x14e261898d130d 0x11e00280470d31 0x4ec1b7847d0311 0xf0c58380471202)) (q (w 0x240c07e84af0962 0x1a94544845703c2 0x6a4158869b10f2 0x24e04f869a811f) (w 0x27ec04984bd011d 0x24e2bd8b06811f 0x21e40498aab0d49 0x1a6c34b80050d32))) (q (q (w 0x194c07f8b068127 0x130c0eb80850d1e 0x1a4404986a9008e 0x1a6443c86a1011e) (w 0x18cc34d8697000a 0xf2c50b404780d6 0x23e1bf8a0480d7 0x1a9a049c04714a5)) (q (w 0x5a04fc0470f82 0x1a5c166868f12e2 0x11e4352809f079e 0x1a842808a65160e) (w 0x1a6445386910d26 0x11c353869b0126 0x1a5c4188a4c802f 0x1a64001869f079e)))) (q (q (q (w 0x5c35480470d4e 0x1a9204fc69b0126 0xc34f8a1713c6 0x27c42680470d4e) (w 0x5c354869b0126 0x20ec35340178c66 0x171434d409f808e 0xf4c32980c1015f)) (q (w 0x1a9c001869f002e 0x1a6404f8697008e 0x1f7c354801b0126 0x11c35380030d3e) (w 0x27c34b801707a6 0x2ba00dc0930d32 0x1a5c00d868f018e 0x1a9c001869f013e))) (q (q (w 0xf4c0498699008e 0x11c3538a4d002e 0x6e1cc82fe802f 0x17b42fb879f047d) (w 0x25437f40478bfa 0x25614182b28127 0x1cc204fc1d9002d 0x2ec1ab40af891e)) (q (w 0x3ce06388bc819b 0x164207bc0c70659 0x2ae400b40fb8fda 0x3fe22f84e281fb) (w 0x40605f828d0059 0x99c09780dd0df5 0x4260fb833b050a 0x8a2086c565115d))))) (q (q (q (q (w 0xe1400b410f82e6 0x5660ac80168277 0xcbc19380190069 0xd601d80ce8033) (w 0x212c02a893f01c9 0x152c3ee80f101d6 0x576280824c8077 0x10ea0b3c2570765)) (q (w 0x1b3c330818303f6 0x5a613c8283050e 0x60c06f80d10be9 0x21bc100416b8626) (w 0xd540a685650b46 0x8b405c81110362 0xf42ae85db0fba 0x1844306860f028e))) (q (q (w 0x26dc50f80e3141e 0x10b40b582a10cc2 0x7ec1718731025e 0x1b3c1c281f7050a) (w 0x5a400187330e72 0x4a410f403d8e7a 0x1ccc39c84630253 0x8dc39e81690006)) (q (w 0x5c3f8872f007a 0x131c28786e7114a 0x1a244678626829b 0x5b62cd85db094a) (w 0x272c18f841d01bd 0x734313814705e2 0x234252841b0d12 0x1844306859b0bb6)))) (q (q (q (w 0x13ac39c842d08c6 0xe94265417388c6 0x4dc15f82170816 0x1ccc0b481728337) (w 0x5b20b9c7390006 0x70c308860d02a6 0x71c09a81990f22 0x1cc40b983c5042e)) (q (w 0x53405c80290336 0x1ccc0b4803d0432 0x1cf445287390006 0x143c37380170fe2) (w 0x76a014c4c70e5e 0x20201ec283104e 0x384313803f00e6 0x9e408581c5056a))) (q (q (w 0x8a44db8125013a 0x54415e843b0972 0x8244ea803d0d9e 0x1cf40018733026e) (w 0x1ce12b872f0dce 0x118c14881030d9d 0x1ca04ec0030e66 0xfc2fa4073826a)) (q (w 0x5ac15e810f0542 0x1cca070c20b02a2 0xa412b8003007a 0x1cf4263850f0dce) (w 0xf645287390fe2 0x5440708023021d 0x274105803d0d9e 0x135c13a82bb00e6)))))) (q (q (q (q (q (w 0x143c373802904ae 0x5c4528739098e 0x1c72011c7f10e7a 0x28042074027804e) (w 0x3ac17681390a92 0xa655e80b90876 0x19844db8287011d 0x654014403d8e7a)) (q (w 0x1b3c1bf8435047a 0x8c39a86fd01f2 0x229c3738027007a 0xc399873d08c6) (w 0x5c45287390fe2 0x11740998b52804f 0x8400b84cb004e 0x2672010c72f0046))) (q (q (w 0x28f2011c4ff07e6 0x4d400b40278086 0xf618584148053 0x5a039c179002d) (w 0x56c00b408f825e 0x38609b8016813b 0x18fa07cc8b10439 0x5bc00b406d80da)) (q (w 0x43e0aa80168207 0x1d2c36881410e3d 0x4d600a87548267 0x5a09bc363002d) (w 0x12bc0db414182ea 0x2aba0a6c3ed0a56 0x10fc3af415587de 0xa840c1415b886a)))) (q (q (q (w 0x7dc401801682d3 0x55e0ab801682db 0x19920b7c08f0509 0x10cc21c8667012e) (w 0xd6406e838282e7 0x9e44fe4175802e 0xd6433780dd0306 0x199c00b848b0212)) (q (w 0x5cc26185f702ea 0x19b2084c48b0482 0x197a084c1090b0a 0x19bc33188311076) (w 0x19b400187f10cce 0x4260848661000a 0x4bc4ea885d0311 0xe0c15d8285070a))) (q (q (w 0x197406a839b057a 0x198400b880306b2 0x19ac452866d000a 0x16d2084c1f70212) (w 0xfb40cb412f8782 0xb6c3e880de82e7 0x18f20bcc65b05aa 0x37c1a28005114a)) (q (w 0xb6c09780168307 0x175406f806b0e2e 0x100a097c1790306 0xd7c31e417987de) (w 0x65600184f68307 0x161a0cdc1f716f9 0x78c00b419f8472 0x6c60f28016834b))))) (q (q (q (q (w 0x5a0dac1e7002d 0x7bc00b41318262 0x6ee0f88016836f 0x5a0e1c1dd002d) (w 0x18400b406780ce 0x16e02d801680c3 0x5a02fc05f002d 0x54c00b415182a2)) (q (w 0x4e609c801682a7 0x5a032c065002d 0x5dc00b417182e2 0x5de070840a802f) (w 0x37c23982d70845 0xc1a0e2c5bd05b6 0x32c09741c792ce 0x4c458c4025804a))) (q (q (w 0x1320e4c1410452 0x12042f9404d80f2 0xf9455a4079855a 0x6d40e1818883b3) (w 0x1cec17b80a8836b 0xdc03a40a98e56 0x18b45a488dc806f 0x4c408140758e56)) (q (w 0x77602f833c83b7 0x786187809d0851 0x78e20081390a51 0x4a20f2c2ed1189) (w 0x4a611d828d017e 0x5140c481fd0391 0x5c0a081a5013e 0x73400b414582b2)))) (q (q (q (w 0x9e01f80268393 0x4ba0f3c1510311 0x1f343e581ff02ae 0x176456c89fc83df) (w 0x38414841f188c6 0x7ee0ac801683e7 0xa40478b2502d1 0x7fe059812e82d3)) (q (w 0x2c9414282bd0575 0x2d4148420182d2 0xfac33181690402 0x1c7c45287470fbe) (w 0x1d043f8874b1076 0x1b443a481698006 0x80611e82370482 0x44e0f885910225))) (q (q (w 0xbb426384db081d 0x5a425f873f0272 0x11241ce8112840f 0x2c940f885430c86) (w 0x1c043ef83eb0cc6 0xbdc21a82010e86 0x7c659281ee8227 0x198c06084490c85)) (q (w 0x1c7c001874103e2 0x7c610381691076 0x81c0f881130e95 0x20ec3a3871f02d2) (w 0x44e0018741114a 0x5a6114810b02e1 0x10dc3a380070e3d 0x7c63a087f30866))))))) (q (q (q (q (q (q (w 0xf1a103c35d0951 0x826103838b16b6 0x1040c4808f00e5 0x9c081404182a6) (w 0x4bc27681530746 0x83c05a84b103f2 0x6ec0d48069042e 0x82e1088196804f)) (q (w 0x2c0078011025d 0x3e070840e8017 0x1c92008c04102e1 0x9d40b740418662) (w 0x8465d5834282df 0x87614080bf0799 0x8a413381510575 0x5bc37d82a301ba))) (q (q (w 0x42c08140dd83ee 0x14140f5410b844e 0x2a110c1a903d7 0x15ec005414d829a) (w 0x16c06c8aec8473 0xa9a11fc315013a 0x25fa125c56d127e 0xdd41bd8943158a)) (q (w 0x9be06c85b084d7 0x1b44363856f0d99 0xdfc48042758db6 0xa1e5e489008503) (w 0xbc4190887d1345 0x11841438419051b 0x1534267827909fe 0x18043ae85f70bb2)))) (q (q (q (w 0x111a143cbc90986 0x45c41f428f80ae 0xbc414789810656 0xf3405c80c3078e) (w 0x19a415b809311d2 0xa043ae82870bc6 0x9d425e805d072e 0x1764300858b0b36)) (q (w 0x1042ff85af0bee 0x90426185fd0bda 0xdd42b440939792 0x18fc1a985a31202) (w 0x9e413f84ff08c2 0x133c2fb85d90756 0x17f42f680410e52 0xa1e26186010b36))) (q (q (w 0x240414ac4910831 0xf3405c83c705e2 0x1ca43918287056e 0x166c13a83970126) (w 0x17dc2ec86010b16 0x24e5e482410986 0x26fa143c7b50cd5 0xff4143837f043a)) (q (w 0x139404983d307e2 0x1f74300858b04ea 0x2f2412084c30bfe 0x1da412586428127) (w 0x9ec13f84ff08c2 0x1d1c3a184cf04f2 0xd4c321424b87e2 0x178c15b8523039e))))) (q (q (q (q (w 0x110402880550496 0x15342c5859b072e 0x1d0c2fe85ed0c02 0xa9a125c3f10e8e) (w 0xbe420f86430436 0x9e413f84ff08c2 0xfc43a38743099e 0x86c14a82b68437)) (q (w 0x17642a6824b051a 0x198c1f887470bee 0x18042cd858b0f6a 0x24c3a0871f0986) (w 0x9d45e4805d0482 0x1bcc43786e48127 0x130c2ff87dd0dd2 0x2f24049847b0437))) (q (q (w 0x16c03080de8127 0x92e4748b2c81bf 0xe5c0b982e5077d 0x24e04982758792) (w 0x24e04984bd01b9 0x277a06ec0e10205 0x10c00b428d8a0a 0x80a00bc3190096)) (q (w 0xd9425c83c70136 0x257c42389d50526 0xe5c26785170a0a 0xf41d182728087) (w 0xe5c1108505051a 0x82a01ec093097a 0x11ec140404b8a0a 0x1b443da86628127)))) (q (q (q (w 0x87432f409b8b16 0x26c2c580930d9a 0xb2423d84c30c02 0xa1c36d4093807a) (w 0x130c300858b0126 0xce4153409388f6 0x1bc0d880808137 0xdb40e2839500c2)) (q (w 0x45408c8b0901a6 0xf1c23f84e504de 0x11fc2f980930622 0xe5c01e82c9032e) (w 0xf4164847b0436 0x102a037c03d0096 0x384200852b0a76 0x12f40ba806f0f2a))) (q (q (w 0xf611c803d0592 0x2a021c0430519 0x41a01ec03d07da 0x17ea037c4430c46) (w 0x7f40f3408182a2 0x24e115822f0316 0xf841b8846b1409 0x4560d6842681a7)) (q (w 0x166200ac0151525 0x129a08cc0950076 0x4d4395417588ae 0x4d63af815b085a) (w 0x98411980fb0129 0x9e40498ad281f7 0x62e1f7853a8127 0x6fc09c89090205)))))) (q (q (q (q (q (w 0x10040af8b31025e 0x564065413982b2 0x19440741398272 0x5160ac81450196) (w 0xe5c40d81e3025d 0xee449f80ee82bf 0x12d40318422835b 0x2e41e3822d045e)) (q (w 0x2d2403a80e905e2 0x18e3958b690ede 0x1534144834902c9 0x17c430785df11d2) (w 0x21bc01d8a210bae 0xdfc11a80ad08c6 0x10e1f6804280eb 0x1c543b380750e55))) (q (q (w 0x59623283ba80eb 0x10c3b9801500e9 0x4d43af82b10432 0x11408f40438ede) (w 0x251c1f783c70f4e 0x1d9433680db052e 0x1d7c36e872b06fe 0x23ac0c189d6808b)) (q (w 0xf241728aa9077e 0x1b7400e8773008a 0x1dbc1cb81970086 0x1f2021c7490c9a) (w 0x40412c866d0172 0x8d4056872b06fe 0x19b41348372808b 0x27441e98183067e)))) (q (q (q (w 0xe5c02283c90592 0x120c21540458622 0x2c6411484b503fa 0x23ac026812e80eb) (w 0x37c08180750262 0x15342d58063036e 0x1cac43785d70b9e 0x56409c80cb028a)) (q (w 0x1dcc18880450dba 0x1dbc1cb804b032e 0x19343a48043015a 0x1164aa82c88087) (w 0x18b40fa81a10bf5 0x8d412c836f0702 0x40433682b10012 0x12e395864d015a))) (q (q (w 0x974090811b0209 0x6e41a483570c5a 0x175c2e8854d0ab2 0x52c05687150ece) (w 0x48408e404d846a 0xffc1c0862d03ea 0x19b41588009009a 0xec30785890202)) (q (w 0x8d405687150ece 0x193402580b90176 0x81c1e3404b8e56 0x116c05c863d009b) (w 0x12c13c87ad005a 0xac400481bb12aa 0x193405681010cda 0x1e8431e404b872e))))) (q (q (q (q (w 0x240dd845700c7 0x255402640758562 0xb422d80b90c7a 0xac400482790f5a) (w 0x275c4d3404d872e 0x12c1e482e5135e 0x193405681010cda 0x1f62bd863c8097)) (q (w 0x12e02580bb8ee6 0x20611780810589 0x18f2065c0db052e 0x20458c845b0412) (w 0xe5c15880090376 0x18f427082468237 0x2c6411381da823b 0x23ac030811d058a))) (q (q (w 0xac400481bb0236 0xac400480cb0246 0x12c36e88f70376 0x12e02187490ebe) (w 0x12ac0e5807b0721 0x186087847700b2 0xf1c0a380b901cd 0x2d244aa831100b2)) (q (w 0x1842fd81f50c7a 0x1b7411a8397009a 0x6ec15880090196 0x12c3268045015a) (w 0x16c01240458086 0x7ec47b81710246 0x1b72012c1bb02b2 0x11433680250202)))) (q (q (q (w 0x5343b9864d015a 0x13d2012c0430096 0x3c40d582450122 0x63408282b904b2) (w 0x10e13080ad0566 0x153429785590c9a 0xdfc43785d70b36 0x1bd4310872b0ede)) (q (w 0x543b387150e92 0x46405d4045804a 0x98431087150ece 0x12e32680ad0dea) (w 0xacc1fd884b0ced 0x181c2cc85d7031a 0x9842a2854b0a9a 0xae413e81c6809b))) (q (q (w 0x15fc2c9818d0566 0x15442aa85530f3e 0x1540678091020a 0x13407580f10062) (w 0x2b42298261150a 0x1c543b383ab0176 0x12c31086f50916 0x1143a480250c9a)) (q (w 0x1c54940258e56 0x9602280250063 0x29ba022c3970255 0x1564021404b8072) (w 0x117458440438a5e 0x962c2802480ab 0x1660b880b700e5 0x1cec0bf8b7b0ebd)))))))) (q (q (q (q (q (q (q (w 0x543954061804a 0x1863b9876f00c2 0x16bc2f5834b0a3d 0x1ce1bc85df0bb2) (w 0x1e0436e81e90cd9 0x2d242a68785089e 0x21bc42185d70b96 0x19343a482f706fe)) (q (w 0x1f1c0bf875f026a 0x184272876f0e76 0x186012872b0dea 0x1ee012817f0e75) (w 0x5403040918ebe 0x1cac224864c80c3 0x18436e80c70ebe 0x5403d80250e76))) (q (q (w 0x1c540de886e80c3 0xdfc20881350432 0x9439d876f05ee 0x8f43cc40b78e56) (w 0x24400a80b68197 0x1b72030c74900c2 0xe0411a862d03d2 0x1cec39585d3117a)) (q (w 0x18f2048c749004a 0x2441ee8773073e 0x243a4864d015a 0x1bd403080250e76) (w 0x9439d875f05ee 0x20203dc07b0e56 0x2e403081bb0012 0x1ec06386dd052e)))) (q (q (q (w 0xc4012873b0dea 0xc94086400980c2 0xb4c2e98a5f0aea 0xbdc3b387151096) (w 0x2b422780e900a2 0x2433683df0182 0x172c32680250e76 0x170c3c2854d0bba)) (q (w 0xf7c3af80a90b8e 0x1cac39d80090cda 0x9439d817f004a 0x2822004c749002a) (w 0x140c5c4403187ba 0x1b7403080310ee6 0x1cac0048449018e 0x1d2432680250e76))) (q (q (w 0x30412840098ebe 0x1d7c17b80090cda 0x1d24012872b0e76 0x54012873b02fe) (w 0x560608a7a8013 0xb1c165809f0bf5 0xc06386d480c3 0xc22786d480f7)) (q (w 0x193c418863e8103 0x992048c64b0c8e 0x22054c8311266 0x33e09380b7914e) (w 0x1b5433380ad0201 0x1a0433540e78006 0x61432f40e98db6 0x3a441884630d9a))))) (q (q (q (q (w 0x234450d40e781ce 0x1d843b8872d0cde 0x39e001809101ce 0x190c36886810cc5) (w 0x9401080e70e96 0x39e06781210012 0x3ec36680310da9 0x1122074c01307ba)) (q (w 0x1cb437b86df018e 0x3a604880e90ec2 0x1ba43a080f70da1 0x84074871f0e96) (w 0x3a60048003004a 0x20a429640e781ce 0x1d74333837f0182 0x3042e240f18006))) (q (q (w 0xd5c04940fb8cde 0x1c243ac804d10da 0xc411e82610006 0x32c06280bd0172) (w 0xf744f1404d87ba 0x13439187290127 0x2f600180130006 0x175c2cd854d0085)) (q (w 0x8f41bf83ff0087 0x1dac3b8872d0dee 0x24405b80bd0e32 0x9401080e70006) (w 0x44c37440b78012 0xfac3318121018b 0x1c7c3a587410fbe 0x9401080b70e8e)))) (q (q (q (w 0x39c06780090006 0x33e14b8060816f 0x134376850f01e2 0x175c2a6844f0daa) (w 0xc418837f07fa 0x24012802107ba 0x39e11a80f2809b 0xc02680310eb9)) (q (w 0x2dc00480250042 0xc01280210122 0x150c22740318012 0x2f2026c0a90d9a) (w 0x1c8c394804d114e 0x9401080910062 0x182018c0090006 0x143c063802d04f2))) (q (q (w 0x2b405b80e90dbe 0x8400180310122 0x3ea026c009004a 0x143c0674061936e) (w 0x10e021886e8153 0x18405486f7047a 0x1dc4396837f009a 0xc43b087190ed6)) (q (w 0x8405b80030122 0x113a018c009004a 0x2a4004404d8f2e 0xbdc02686d1018a) (w 0x1d1c3ef83eb0cc6 0x1d2c00187410e3e 0x190c00480250042 0x2962018c0b70062)))))) (q (q (q (q (q (w 0x153413c85d700fe 0x1ec04080ad005a 0xbdc0264061899e 0x1861bf8061009b) (w 0x18436a80490b99 0x1261bf84cf0006 0x31c016827902b9 0xa2c0214061815a)) (q (w 0x12403086d70d8e 0x1bca021c05d06fe 0x112413c83d314b2 0x2b4063802d01ce) (w 0x10c3ae89050db6 0x133c00480210006 0xaac1264043804a 0x8f45e786670093))) (q (q (w 0x8400186ed015a 0x1860048501004a 0xf4c1ef8971117d 0x1404370820d0432) (w 0x185203dc2f70432 0x7340e9804f0112 0x4941b08a2110ca 0x25c40ca846106d6)) (q (w 0x14041e983df14ca 0x1ec2e6837f099e 0x7403082f7086a 0x94004802106fe) (w 0x65a030c0310086 0x124335407b87e6 0x7437984490182 0xc02180610eba)))) (q (q (q (w 0x2401080310a02 0x1ec1524043804a 0x1f5406380c10c62 0x191c325850109ca) (w 0x2401280210006 0x2712021c0310086 0x31c016827904c6 0x25c432f402d815a)) (q (w 0x20ca030c3d307be 0x1b9403080cb0092 0x18fc01686cd003a 0x8401885010086) (w 0x1d0200ec009004a 0x2aba016c003009a 0x1b4408986e90532 0x7438f8643005a))) (q (q (w 0xc400480250042 0x7441d8008803b 0x19402f812e803b 0x7bc06b812e804b) (w 0x7bc068812e805b 0x22018c1ef01ae 0x2400e850d098e 0x76286825e8013)) (q (w 0xea004c4bd0011 0x110201dc21900ba 0x9ba021c9f707a6 0x642d3404987de) (w 0xe0402140198606 0x1361c6873c8087 0x17e367803d0dbd 0xd607780350655))))) (q (q (q (q (w 0x186330803d0cdd 0x19637b803d0dcd 0x17fc3ee80570085 0x1cbc01e874a8087) (w 0x26ec09e857480af 0x1cc203dc84b1296 0x1dc203fc757007a 0x41a040c739007a)) (q (w 0x1439a4089800a 0x2a6002871c8123 0x1cb2056c3ef0015 0x1fa05bc71d007a) (w 0x92409740bd8976 0xba417283ef02f2 0xe5c1e483a90016 0x31620986228183))) (q (q (w 0x32e3ab8a350ec1 0x1004064853b02ed 0x1e4401540c98012 0x178c043402b8506) (w 0x153404682f3079a 0x1bfc300859b0b16 0x772043c2830986 0xb9c03883c9061a)) (q (w 0x92c15b40718012 0x33e141807b012a 0x15c2013c511004d 0x11c144876900f6) (w 0x1f742fb879f08c6 0xdfc2fe85ed0bfe 0x241d38214808f 0x1e7c06287ee81a3)))) (q (q (q (w 0x95c04a85910f0e 0x25614181d701a2 0x18fc04a80270dc9 0x4cc0078723096a) (w 0x38422b80c91176 0x1405b8219007a 0x25600480710e4a 0x66403484d914cd)) (q (w 0x102c0c5815f018b 0x2f2406bc401146a 0x13e432f863f03ae 0x2dc1cb80e10e3e) (w 0x240388725000a 0x3640ef804481cf 0x85c32f80b5025e 0x1c7c0d484f900d2))) (q (q (w 0x2dc04a80e70dca 0x2403880e1000a 0x15941be814e812b 0x230c3ee807b0fde) (w 0x7c421b83e30f0e 0x1bfc2c885950b32 0x86402e82830566 0xee40b040b78012)) (q (w 0x15ac2db82f10b3e 0x212c05580a7078e 0x62c11282f51296 0x17642d787dd0076) (w 0x13e42fb85ff0cb2 0x2c437686e90986 0x101405b84970dde 0x86402e8071072e))))))) (q (q (q (q (q (q (w 0x95c17682dd0192 0x3440d482bb034e 0x115c00788bb096a 0x5d2058c00901c2) (w 0xc9c20c836f08c2 0x17642d783c705e2 0x17dc2ff818b08b2 0x5ec0cf82e100c2)) (q (w 0x6a405880650196 0x34412b82bb0386 0x3c25a82dd05da 0x101422b80c91176) (w 0xf41cb80e1000a 0x192a030c00900e2 0x17dc3cf806f0056 0x190c058c0050986))) (q (q (w 0x17dc3cf806f010e 0x86402e80050986 0x2de00480c4810f 0x28d405b80fd027d) (w 0xe5c070892f0802 0x2aac04040b78012 0xf4043874b000a 0x21e04a8061016e)) (q (w 0x29c1f081870031 0x11c4a588fb0156 0xdfc31c89eb0076 0x86402e80050de6) (w 0x130c2ff87dd0b5e 0x85c052803a8033 0x101402080190352 0x17b42ff807101c2)))) (q (q (q (w 0x2405b84c30bfa 0x8c404f81888033 0x9bc1e383a5002e 0x198c0aa80d9076e) (w 0xe5c3a084630252 0x7e415f874700e2 0x85c05a812f041e 0x2407081a900d2)) (q (w 0x2744838140802f 0x2d40978017008f 0x6a403482bf042e 0x6400480e10dd2) (w 0x5e043809500c2 0xf4c05c898f0205 0x23ec2bc81b701be 0x29405a862f025e))) (q (q (w 0x6a403482170086 0x5c032808100ae 0x18405b84c3010e 0xe5c0708005012a) (w 0xaf200bc009007a 0x37200cc0090a62 0x240e1815300b6 0x3d44fa803480b7)) (q (w 0xd0c2db854f0772 0x19a413e884b1296 0x16bc300854d010a 0x22c36385ff0fba) (w 0x16bc17a805b025e 0x17dc2ff861d0bb2 0x1b4425682e10086 0x1b3436a805f0c6e))))) (q (q (q (q (w 0x6a415d801900ba 0xb7417680d104ae 0x32445d800f096a 0xe5c070800508ae) (w 0x7fa00cc00900e2 0x7dc0b681f3040a 0x2cb458e40358012 0x93c31b81cf00f6)) (q (w 0x1b6c02e837f07fa 0x17fc3ee86010b36 0x1402f86d100b7 0xf1a030c6db1522) (w 0x2e404183d3071e 0x48403b88fb01be 0x195c30e8579025e 0xca402180a5016a))) (q (q (w 0x6a43688069042e 0x26454880610d8e 0xd436686db00be 0x1c400b80890032) (w 0x240708005072e 0x660eb80b0802f 0x118420c8a270929 0x189c58480670046)) (q (w 0x1cf43da8a190cc2 0x18042c580910032 0x17f42f685f70bb2 0x1439c84330986) (w 0x10bc0d482be8033 0x1174257872f0032 0x2a1c54c8839089a 0x1014054800705ce)))) (q (q (q (w 0x24002801701c2 0x1984417873c800f 0x1f7421787b5019e 0xaec2cd858b0bb2) (w 0x18042fb85ff0352 0x10dc17080d10c82 0x1cbc0078143096a 0x38422b8a831176)) (q (w 0x1400b86fd0122 0x64200cc009000e 0x2a442ff87dd10de 0x1400380190e72) (w 0x3840b44007802e 0x544004813b03ee 0x1c0c9813b0576 0x5e2003c009002e))) (q (q (w 0x2d4097800b0746 0x9a00bc0090166 0x144c32b40198012 0x85c002805f002e) (w 0x2401a80e10352 0x118c56186d48047 0x4bc368802308c2 0x85c15f86db016a)) (q (w 0x11ec0d48019083a 0x8ec070803500be 0x8e0048007000a 0x10bc07082d90325) (w 0x1c01182410476 0x1ac39440078012 0x6b42db40238e56 0x230c3ee89411096)))))) (q (q (q (q (q (w 0x166405380ab0f3e 0xacc08c85910b2a 0x34c068864d04ae 0x3c45d875f096a) (w 0x1dbc14184570192 0x17407087670dea 0x240388023006a 0x1b743b782390ee6)) (q (w 0x792007c0350b0a 0x240228965016a 0x1134511886e8047 0x241bf82150ff6) (w 0x56c2318167002e 0xa0c3f2866d0ebe 0x122c272851506fe 0x1cac36e86f5001e))) (q (q (w 0x38401a858500e2 0x19b406b8009000e 0x3841cb82830fca 0xdfc37a80350dba) (w 0x1c42c2872b001e 0x1ed2013c009000e 0x1543f340438f76 0xe842064045927a)) (q (w 0x19b4011804509b6 0x85425a81730086 0x38401a86dd0916 0x1c437a800f0e56) (w 0x19b2011c0090b0a 0x8c0218017802e 0x1dcc37a80350dba 0x1614395800f004e)))) (q (q (q (w 0x18f2011c00700e2 0xaec021866d090a 0xd436e872b0046 0x133c37a800f00e2) (w 0x161400380270ee6 0x95400b400f8012 0x1b743af81eb0ee6 0x643b7837f006a)) (q (w 0x161410b80710e56 0x5e00480e10352 0x85c05a8717008e 0x3c0d48069057e) (w 0x242c280e1000e 0x3e00385850e92 0x2cc0e180110e2d 0x7cc10282bb04da))) (q (q (w 0x1b743b781f70276 0x28c39587451062 0x1d6a011c00901c2 0x1b743b780279026) (w 0x8c3af80971506 0x384051872b07ba 0x3c39d87490012 0x9b40da4043800e)) (q (w 0x115c281834f00c6 0x210428f40558012 0xdfc1d482dd10de 0x18f424282ba80bf) (w 0x1cac02f84b7042a 0x17e00484cf0146 0x1b72030c0c704b1 0x2cc05a8061005a))))) (q (q (q (q (w 0xf7c336805f014a 0x1dbc1bf80e10eee 0x24051872b00aa 0x6240fc8214805b) (w 0x2d0405280790576 0xeb40ce866d00c2 0x1d7c20080970dba 0x1543b7837f005a)) (q (w 0x1cec051872b07a2 0x10c3b980e1001e 0x1d2400480070dea 0xdfc030402d800e) (w 0x85c3b786dd014a 0x1cac07080750276 0x243a481a90146 0x3c003873b005a))) (q (q (w 0x51c0278140805b 0x5a2021ca4f0db2 0x7cc0b582bb0382 0x2407081f70276) (w 0x1d1445386e4809f 0xc391871f0d9a 0x1b6c438825280c7 0x1961ee87df05ee)) (q (w 0x19436a80270eb9 0x77c266402787ba 0x3dc37487ab0352 0x18c01387410da2) (w 0x22941ec883b009e 0x3c010800301c2 0x2e9a032c009005a 0xdfc02140679076)))) (q (q (q (w 0x3843f88771086a 0x2417b88a5018e 0x1fc402786de8087 0x10c034c00907b2) (w 0x840328067114a 0x1d2a007c02d001e 0xb4032800f0fe2 0x3c3f88760801f)) (q (w 0x3e016800300ca 0x3c11b80170de9 0xd436e8749000e 0x1d437a4017800e) (w 0x1cac418876f0046 0x5c39d80090146 0x1c3a480070822 0x107402387168047))) (q (q (w 0x78c11b86f50352 0x100404b86dd01c2 0xb60048007001e 0x1bd43e381a90089) (w 0xc201ac0090ee6 0x8dc02f86dd016a 0xf4c1ef866d006a 0x38402a876f0eee)) (q (w 0x1d7c01187730e56 0x5c1e8800f0e76 0x2400380a3005a 0x8e11b86dc802f) (w 0x1e00380170e91 0x1b6a009c0130dd1 0x8dc10086d51062 0x5e00180630026))))))))) (q (q (q (q (q (q (q (w 0x5c37b823700d1 0x1fc41ec804f114e 0x1614452883b0042 0x1e0048007001e) (w 0x14c539801f1725 0x24006400f8012 0x5e004820e801b 0x85a00fc0090425)) (q (w 0x24059402d8012 0xd600480b48063 0x6a2021c00903ed 0x2414240458012) (w 0x13e0048290808f 0xb7a029c0090575 0x2418940558012 0x18e004831680bf))) (q (q (w 0xcd2032c00904cd 0x241a340678012 0x1ae004835a80d3 0x68a038c0090839) (w 0x240cd40758012 0x1e600482ee80ef 0xa2040c0090211 0x2404740298012)) (q (w 0x216004816e8107 0x5b2008c0090021 0x2409b40878012 0x15e02b87488013) (w 0x22600384f91429 0x2b32045c0071599 0x246003808f8112 0x1b1c37a84f90cb1)))) (q (q (q (w 0x1b740ec866c812b 0x1c52a80950122 0xf243f4812e8123 0x30401880ad00d2) (w 0x1bc0eb83ae80d3 0x1c26185f70f3e 0x1fbc025821e812b 0x452025c28305e6)) (q (w 0x162c154861112b6 0xacc0c7825b0096 0x12ec3a78283011a 0xe454a404b800e) (w 0x1fbc10f86230156 0x1e1c3cf803b0bc6 0x1c8402585910b32 0x1b420884bb0e9e))) (q (q (w 0xa0c0348095177a 0x17423d8a15000e 0x449f4039800e 0xa3c2b6835701de) (w 0x15342f18967165a 0x96c046818f0b16 0x614182370566 0x175c03d89671659)) (q (w 0x8dc159808d0002 0x112c4b940018506 0x212c0558b2d07f6 0x162c3ee803b00f6) (w 0x193400086110c1e 0x234034872b0ece 0x614182370566 0x212c05581ad01c9))))) (q (q (q (q (w 0x1934025c7dd0076 0x16643c388c30bc6 0x1cac00085910b2a 0x1d9c141823700d2) (w 0x24402e80390dba 0x12a000c007015e 0x1bd201cc03b014e 0x401dc6eb0976)) (q (w 0x60038a55000e 0x1960388065025d 0x19412b81631599 0x9040038043010e) (w 0xc401a812e8123 0x36c0438075012b 0xa400f40918122 0xc403a401f806a))) (q (q (w 0x21c00f88eb025e 0x2bc00080430122 0x35403a4091800e 0x21c00f812f0062) (w 0x24439780318086 0xc437340758002 0x25b2000c00100ea 0x224045800700d2)) (q (w 0x1bc015805a80eb 0x2a4421f85f70f3e 0x4245847b00ea 0x4441aa81648057) (w 0x18442c5855d0486 0x118c50e80e3082e 0x1d543b3875f026a 0x18f202dc0070506)))) (q (q (q (w 0xf241b9805b059e 0x744252862d0e56 0x274c2c88775011a 0x1b7405f823707ca) (w 0xdfc3f2405b8cda 0x1b74141866d00b6 0x26c3bd807a80b7 0x12a037c2370a72)) (q (w 0x16643c388c30bc6 0x121a025c5910b2a 0x1ec03785cf0186 0x12c0468539039e) (w 0x1cac32682370506 0x1b743b3805b00d2 0x2bc000805d0056 0x60038a55000e))) (q (q (w 0xc400080070075 0xb12000c007015e 0xae02281bb0a22 0x6401580830f59) (w 0xa6014802c8033 0x24032403b825e 0x23c025c043010e 0x20c02c405b800e)) (q (w 0x8fc161829b0f5a 0x3c5808613036e 0x18fc02e82b1005e 0x1b426186010a9a) (w 0x1e401d400f800e 0x12c0228071001e 0x1a241a8801a801f 0xf4c07c83fc8037)))))) (q (q (q (q (q (w 0x6c391881b047e 0x1c843948795005e 0xd4014401b800e 0x27ac00d8029825e) (w 0x17b402080390e52 0x15342ec879f0fba 0x18042fb85ff0bfa 0x6403887950986)) (q (w 0x8ec034800f008a 0x16c025805d072e 0x12c50a80070002 0xa2007c0070002) (w 0x3c525401980e2 0x1fec00b400f800e 0xac3d6808308b6 0x111200dc0450a22))) (q (q (w 0x1d22007c007001e 0x19b402586dd035e 0xe5c024800a8053 0x1cec01480450032) (w 0x1614000c00f0002 0x252000c0010042 0x62007c22d02ae 0x86439863b09be)) (q (w 0xa61d5867f085d 0xf7437a82831365 0x62014c0010052 0xd60a8815700a6) (w 0x29ea00ac0150cd9 0x10c01a822d0172 0x401480050dba 0x1d743a286f28053)))) (q (q (q (w 0xa40018001114a 0x14f401b81108073 0x6cc2e383430aba 0xed452f8a6106ee) (w 0x34c33587c91012 0x9e415080b9055e 0x2414114822d0862 0x20ec01a80850e52)) (q (w 0x1d4c3ae86db0086 0xf7445287110ec6 0xa41d580390006 0x1b7201bc0070002) (w 0x6c00a40398326 0x1dba00ac0050ede 0x5401b401b800a 0x27fc01340158002))) (q (q (w 0x410c83f90006 0x1da013c037002a 0x2c6201dc035010a 0x244be80470106) (w 0x1d4c36d875d0086 0xfe400183dd13fe 0xdc00a8027000e 0x7544f240098002)) (q (w 0x2400083dd13b2 0x7b43aa40158506 0x20ec0094027800e 0x5404986ec8027) (w 0xa400180090002 0xc0098000802b 0xa8443080808027 0x214391822906fe))))) (q (q (q (q (w 0x1b5441d8043006a 0x122c00980930006 0x40048029002a 0x5602f80948027) (w 0xa60f0846104e1 0x1d7c014882b0e55 0x641ee80c70b82 0xe2014c005008a)) (q (w 0x41d580290076 0x18a014c0130012 0x21fc287883b134a 0xf7441882650b96) (w 0x20ac3914035818e 0xf7406380351076 0xec36640358006 0xec36a40379076))) (q (q (w 0xc01a80371062 0x4c00480010052 0x52408b85e48013 0x293c05082fd0a86) (w 0x31c17b84311352 0x1cfc141801d0027 0xc3a087430e02 0x143a482010c86)) (q (w 0x7600380090002 0x74014c1130da1 0x2400080050e92 0x744ff86e8803b) (w 0x400287490e8e 0x940e4401d8012 0x95c08b80711192 0xe4c38f81470292)))) (q (q (q (w 0xa0c0098b4d05fa 0x118c3a18701018e 0xc3a0873f085a 0x1d2400e82010c86) (w 0x1c0048001000a 0x400287490052 0x235429240138012 0x16bc43183430446)) (q (w 0xf9c2ef8073005e 0x109417b801907d2 0x13241e7871f0fbe 0x4c37487ab008a) (w 0x1d0400e8463085a 0x1cfc00287490006 0x243a187010002 0x3c0354001800e))) (q (q (w 0x90401140098086 0x4e076809a801f 0x1fa00ec4bb004d 0x40038755000a) (w 0x21da012c4bb0047 0x2a9c005402786fe 0x26a005c50300aa 0x4a014c465025a)) (q (w 0x17842c5854d13de 0x52c29c88490052 0x10b432680270027 0x254c3b780570e56) (w 0x3c011805d00fa 0x1dcc39d86dd0ece 0x1d22014c001004a 0x1dcc005866d14f2))))))) (q (q (q (q (q (w 0x94326402f8002 0x21241bd8060806b 0xfd201bc539119a 0x3ac29a89eb014e) (w 0x16542cc88c30fba 0xbf401a8a5f006e 0x31c3b3805d05f6 0x1b74017801b085a)) (q (w 0x8c014800f004a 0x215a00dc0250e92 0x72011c12f099e 0x6c00ec2b10062) (w 0x20c0858046804b 0x8b4114803f0546 0x10c00f802302ae 0x275400d87730047))) (q (q (w 0x1c00080250822 0x1c00080bc8037 0x2ec39d4025800a 0x1dca014c001004a) (w 0x94014873b04ea 0x144424402f8002 0x33201ac25901de 0x175c2a680350186)) (q (w 0x1d9c02e853910de 0xdfc326800f0dba 0x1dbc017872b00ae 0x9c00080250052) (w 0x1cac014876f00ae 0x9e0008025005e 0x1dcc53c800b0cd9 0x9c01286dd001e)))) (q (q (q (w 0x153413b400b8002 0x31c2eb859b0b16 0xa413f89b08053 0xa2017c3fb0b96) (w 0xd61ff887b039e 0xd41bd89cd1199 0xbc1ed80c714be 0x1e14055826a806f)) (q (w 0x2cb42c8817d1182 0xffc2ba88cd0422 0x9fc13d802913d6 0x297c01783db006e) (w 0x31c00d87670c9a 0x9c007800b0ede 0xbe012805d0dba 0x21bc01a827f0051))) (q (q (w 0x1dbc017837f0c9a 0x1b743b3805d0016 0x1d24013800f004a 0x3e00e800b804a) (w 0x5c097803f0215 0x239c006c043001a 0xa8c15580830062 0x1d7c0ac822d0452)) (q (w 0x2c021800f0ee6 0x2e00082b10036 0x1cf40d3802910dd 0x1dac0168a3f00a6) (w 0x43a5864f046e 0x843398598801f 0x1dac02e873d0026 0x193c1bf87570862))))) (q (q (q (w 0x2c3a580030ec2 0x1c00086df046e 0x4c11b80608027 0x1dc41bf800f014a) (w 0x1d2c41d872d114a 0x436f805d0016 0x2c3f880010066 0x13c0068014801f)) (q (w 0x10c0198009003e 0x27540118001001e 0x1c007800b0006 0x44c287728007) (w 0x140264009800e 0x40018009007a 0x1dbc033802a800b 0x2400180050dea))) (q (q (w 0x6940418010800b 0x133c00c80ff0302 0x1bd400487c7008a 0x9400080070006) (w 0x1bda002c0050916 0x400180050fe2 0x114538802c8007 0x40198003000a)) (w 0x43f880048003 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h20 h44 h58 h64 h81 h92 h106 h110 h116 h123 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1280 121),(R u121 Z2516 121),Z3864⟩,⟨Z400,Z1559,Z2850,Z4001⟩,⟨(R Z692 u16 16),Z1788,(R u126 Z3291 126),(R Z4085 u112 112)⟩,⟨(R u85 Z1062 85),Z2029,Z3569,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1365 u25 25) u59 59),Z2636,Z3904⟩,⟨(R u65 Z450 65),Z1591,Z2894,(R Z4028 u20 20)⟩,⟨Z811,Z1825,Z3323,Z4106⟩,⟨(R u85 Z1110 85),(R u110 (R u106 Z2154 106) 110),Z3635,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u12 Z1413 12),(R u37 (R u21 Z2710 21) 37),(R Z3951 u78 78)⟩,⟨(R u12 Z519 12),Z1646,Z3052,Z4046⟩,⟨(R Z930 u81 81),(R Z1870 u116 116),Z3427,(R Z4134 u112 112)⟩,⟨(R u85 Z1166 85),(R Z2219 u123 123),Z3719,(R u85 Z1166 85)⟩⟩,⟨⟨Z179,Z1512,Z2806,Z3971⟩,⟨(R Z560 u76 76),Z1725,(R u126 (R u110 Z3204 110) 126),Z4065⟩,⟨(R Z983 u81 81),(R u101 Z1987 101),Z3500,Z4153⟩,⟨Z1217,Z2390,Z3792,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1319,(R (R Z2589 u116 116) u122 122),Z3880⟩,⟨Z404,Z1566,Z2856,Z4011⟩,⟨(R (R Z697 u16 16) u46 46),Z1798,Z3297,Z4089⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2044,Z3578,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1389 u92 92) u123 123),(R (R Z2645 u116 116) u123 123),(R Z3909 u112 112)⟩,⟨(R u12 Z462 12),Z1597,Z2909,(R Z4033 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),Z3331,Z4110⟩,⟨(R u21 Z1130 21),(R (R u106 Z2167 106) u122 122),Z3652,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),(R u101 (R u85 Z2745 85) 101),(R Z3955 u78 78)⟩,⟨Z528,Z1656,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4051⟩,⟨Z954,(R u37 Z1906 37),Z3436,(R Z4138 u112 112)⟩,⟨(R u85 Z1171 85),(R u106 Z2251 106),Z3756,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1527,Z2815,Z3975⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u106 Z1753 106),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4070 u112 112)⟩,⟨Z1018,(R u101 Z1998 101),Z3517,Z4157⟩,⟨Z1222,Z2399,Z3825,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1337 u92 92) u122 122),Z2594,Z3886⟩,⟨(R u1 Z417 1),Z1582,Z2869,(R Z4019 u20 20)⟩,⟨(R Z749 u16 16),Z1808,(R u126 Z3305 126),Z4095⟩,⟨(R u21 Z1080 21),(R (R Z2059 u102 102) u112 112),Z3614,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1393 u123 123),Z2650,(R Z3940 u78 78)⟩,⟨(R Z484 u42 42),Z1606,(R u121 Z2941 121),Z4037⟩,⟨Z921,Z1848,Z3341,Z4125⟩,⟨(R u21 Z1141 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3660,(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1490 85),Z2766,Z3961⟩,⟨Z550,(R u37 (R u1 Z1666 1) 37),(R u126 (R u121 Z3138 121) 126),(R Z4056 u112 112)⟩,⟨Z967,(R u37 Z1961 37),Z3451,Z4143⟩,⟨Z1197,(R (R Z2274 u76 76) u112 112),Z3761,Z1197⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R u126 Z1539 126),Z2830,(R Z3981 u20 20)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z1765,Z3246,Z4074⟩,⟨(R (R Z1037 u92 92) u116 116),Z2016,Z3524,Z4164⟩,⟨Z1226,Z2427,Z3831,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R (R Z2615 u49 49) u59 59),(R Z3900 u20 20)⟩,⟨(R u65 Z443 65),Z1586,(R Z2883 u64 64),(R Z4024 u20 20)⟩,⟨Z767,Z1814,Z3318,Z4101⟩,⟨(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),Z3618,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1401,Z2658,(R Z3946 u78 78)⟩,⟨Z512,(R (R Z1632 u16 16) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4042⟩,⟨Z925,Z1866,Z3372,Z4129⟩,⟨Z1154,Z2201,Z3668,Z1154⟩⟩,⟨⟨(R Z164 u20 20),Z1501,Z2792,Z3966⟩,⟨Z556,(R u101 (R u65 Z1703 65) 101),(R u126 Z3193 126),Z4060⟩,⟨Z971,(R u37 Z1974 37),Z3458,Z4148⟩,⟨Z1213,Z2386,Z3784,Z1213⟩⟩,⟨⟨Z333,Z1553,Z2840,Z3990⟩,⟨(R (R Z665 u69 69) u78 78),Z1775,(R Z3259 u123 123),Z4079⟩,⟨(R (R Z1041 u92 92) u116 116),Z2023,Z3546,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u121 Z1268 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3860,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1282 u81 81),(R Z2537 u81 81),Z3866⟩,⟨Z401,Z1560,Z2851,Z4003⟩,⟨(R (R Z693 u16 16) u46 46),Z1791,(R u126 Z3292 126),(R Z4086 u112 112)⟩,⟨(R u85 Z1066 85),Z2030,Z3570,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1366 u59 59),(R (R Z2641 u116 116) u123 123),Z3905⟩,⟨Z455,Z1592,(R Z2906 u116 116),(R Z4029 u20 20)⟩,⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z1828,Z3325,Z4107⟩,⟨(R u85 Z1111 85),(R u110 (R u106 Z2156 106) 110),Z3645,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u12 Z520 12),(R Z1653 u92 92),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4047⟩,⟨(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),Z3432,(R Z4135 u112 112)⟩,⟨(R u85 Z1168 85),(R Z2220 u123 123),Z3721,(R u85 Z1168 85)⟩⟩,⟨⟨Z180,Z1514,Z2811,(R Z3972 u112 112)⟩,⟨(R u12 Z567 12),Z1728,(R u126 (R Z3206 u122 122) 126),Z4066⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z3501,Z4154⟩,⟨Z1219,Z2391,Z3816,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1320,(R (R Z2591 u116 116) u122 122),Z3881⟩,⟨Z406,Z1571,Z2859,Z4015⟩,⟨Z724,Z1799,Z3299,Z4090⟩,⟨Z1076,Z2047,Z3579,Z1076⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1390 u92 92) u123 123),(R Z2646 u123 123),Z3914⟩,⟨(R u12 Z470 12),Z1598,(R Z2910 u116 116),Z4034⟩,⟨Z883,(R Z1842 u44 44),Z3333,Z4111⟩,⟨(R u21 Z1131 21),Z2170,Z3654,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),(R u101 (R u85 Z2746 85) 101),(R Z3957 u78 78)⟩,⟨Z531,(R Z1657 u92 92),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4052⟩,⟨Z956,(R u37 Z1911 37),Z3437,(R Z4140 u112 112)⟩,⟨Z1180,(R u106 Z2252 106),Z3758,Z1180⟩⟩,⟨⟨Z247,(R u126 Z1530 126),Z2823,Z3977⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z1754,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4071⟩,⟨Z1021,(R u101 Z2000 101),Z3519,Z4160⟩,⟨Z1223,Z2401,Z3826,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1338 u92 92) u122 122),Z2601,(R Z3896 u78 78)⟩,⟨(R u65 Z434 65),Z1583,Z2878,(R Z4020 u20 20)⟩,⟨Z751,Z1809,Z3308,Z4096⟩,⟨(R u85 Z1103 85),(R (R Z2061 u102 102) u112 112),Z3615,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1395,Z2652,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u106 Z495 106),(R (R Z1629 u16 16) u64 64),(R u121 Z2942 121),Z4038⟩,⟨Z922,Z1851,Z3351,Z4126⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3661,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1493 85),Z2769,(R Z3963 u20 20)⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),(R u121 Z3144 121),Z4057⟩,⟨Z968,(R u37 Z1969 37),Z3452,Z4144⟩,⟨Z1202,Z2382,Z3762,Z1202⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R u126 Z1541 126),Z2837,Z3983⟩,⟨Z618,Z1770,Z3252,Z4075⟩,⟨(R Z1038 u116 116),Z2017,Z3525,Z4166⟩,⟨Z1227,Z2428,Z3832,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R (R Z2616 u49 49) u59 59),Z3901⟩,⟨(R u65 Z446 65),Z1587,(R Z2884 u64 64),(R (R Z4025 u20 20) u112 112)⟩,⟨Z773,Z1817,Z3319,Z4102⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3619,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u12 Z1404 12),Z2659,(R Z3947 u78 78)⟩,⟨(R u12 Z515 12),Z1635,(R u58 (R u57 Z2948 57) 58),Z4043⟩,⟨Z927,(R Z1867 u116 116),Z3388,Z4130⟩,⟨(R u85 Z1156 85),Z2203,Z3670,(R u85 Z1156 85)⟩⟩,⟨⟨Z173,Z1503,(R u126 Z2794 126),Z3967⟩,⟨Z557,(R u101 (R u65 Z1704 65) 101),(R u126 (R u110 Z3198 110) 126),Z4061⟩,⟨Z972,Z1983,Z3465,Z4149⟩,⟨Z1214,Z2387,Z3787,Z1214⟩⟩,⟨⟨Z334,Z1554,Z2841,Z3993⟩,⟨(R (R (R Z666 u69 69) u78 78) u109 109),Z1782,(R Z3260 u123 123),Z4080⟩,⟨(R u21 Z1044 21),Z2025,Z3563,(R u21 Z1044 21)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3861,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2541,Z3868⟩,⟨Z402,Z1562,Z2852,Z4006⟩,⟨(R (R Z694 u16 16) u46 46),Z1796,(R u126 Z3294 126),Z4087⟩,⟨(R u85 Z1068 85),Z2031,Z3572,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1381,(R (R Z2642 u116 116) u123 123),Z3906⟩,⟨Z459,Z1595,(R Z2907 u116 116),(R Z4030 u20 20)⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),Z1837,Z3327,Z4108⟩,⟨Z1128,(R u106 Z2158 106),Z3649,Z1128⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1461 21),(R u101 (R u85 Z2736 85) 101),(R Z3953 u78 78)⟩,⟨(R u12 Z521 12),(R Z1654 u92 92),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4049⟩,⟨(R Z934 u81 81),(R u101 Z1894 101),Z3433,(R Z4136 u112 112)⟩,⟨(R u85 Z1169 85),(R Z2221 u123 123),Z3722,(R u85 Z1169 85)⟩⟩,⟨⟨Z183,Z1517,Z2813,Z3973⟩,⟨(R u12 Z579 12),(R Z1737 u42 42),Z3211,Z4067⟩,⟨(R Z988 u81 81),(R u101 Z1996 101),Z3505,Z4155⟩,⟨Z1220,Z2392,Z3820,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,(R Z2592 u122 122),Z3883⟩,⟨(R u1 Z408 1),Z1572,Z2863,(R Z4017 u20 20)⟩,⟨(R Z746 u16 16),Z1800,(R u126 Z3301 126),Z4092⟩,⟨(R u21 Z1077 21),Z2056,Z3602,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1391 u92 92) u123 123),Z2648,Z3915⟩,⟨(R u12 Z471 12),Z1599,(R Z2911 u116 116),Z4035⟩,⟨(R Z906 u20 20),(R Z1843 u44 44),Z3337,Z4113⟩,⟨(R u21 Z1133 21),Z2188,Z3656,(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u85 Z1487 85),Z2753,(R Z3958 u78 78)⟩,⟨Z532,(R Z1658 u92 92),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4053⟩,⟨(R Z957 u20 20),Z1958,Z3439,Z4141⟩,⟨Z1182,Z2257,Z3759,Z1182⟩⟩,⟨⟨(R Z270 u5 5),(R u126 Z1533 126),Z2824,Z3978⟩,⟨(R (R u12 Z589 12) u44 44),(R u106 Z1758 106),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4072⟩,⟨Z1027,Z2009,Z3521,Z4161⟩,⟨Z1224,Z2425,Z3829,Z1224⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),Z2604,Z3897⟩,⟨(R u65 Z437 65),Z1584,(R Z2880 u64 64),(R Z4021 u20 20)⟩,⟨Z756,Z1811,(R Z3315 u112 112),Z4097⟩,⟨(R u85 Z1104 85),(R (R Z2063 u102 102) u112 112),Z3616,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u12 Z1397 12),Z2653,(R Z3944 u78 78)⟩,⟨(R u106 Z505 106),(R (R Z1630 u16 16) u64 64),(R u121 Z2943 121),Z4040⟩,⟨Z923,Z1853,Z3352,Z4127⟩,⟨(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3663,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1496,(R Z2778 u62 62),Z3964⟩,⟨Z554,(R u101 (R u65 Z1692 65) 101),(R u126 (R u110 Z3187 110) 126),Z4058⟩,⟨Z969,(R u37 Z1971 37),Z3454,Z4145⟩,⟨(R Z1203 u20 20),Z2383,Z3763,(R Z1203 u20 20)⟩⟩,⟨⟨(R Z323 u5 5),(R u126 Z1544 126),Z2838,Z3985⟩,⟨(R Z644 u5 5),Z1771,Z3257,Z4076⟩,⟨(R (R Z1039 u92 92) u116 116),Z2019,Z3540,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1228,(R (R Z2430 u109 109) u112 112),Z3854,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1363 u25 25) u59 59),(R (R Z2618 u49 49) u59 59),Z3902⟩,⟨(R u65 Z447 65),Z1588,(R Z2885 u64 64),(R Z4026 u20 20)⟩,⟨Z775,Z1818,Z3321,Z4104⟩,⟨(R u85 Z1108 85),(R u110 (R u106 Z2150 106) 110),Z3620,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u12 Z1406 12),Z2661,(R Z3948 u78 78)⟩,⟨(R u12 Z516 12),Z1641,(R u58 (R u57 Z2950 57) 58),Z4044⟩,⟨Z928,(R Z1868 u116 116),Z3390,Z4132⟩,⟨(R u85 Z1157 85),Z2205,Z3680,(R u85 Z1157 85)⟩⟩,⟨⟨Z174,Z1506,(R u126 Z2797 126),Z3968⟩,⟨Z558,Z1712,(R u126 Z3199 126),Z4062⟩,⟨Z980,(R u101 Z1985 101),Z3467,Z4150⟩,⟨Z1215,Z2388,Z3789,Z1215⟩⟩,⟨⟨Z335,Z1557,Z2842,Z3997⟩,⟨(R (R (R Z668 u69 69) u78 78) u109 109),Z1785,(R Z3262 u123 123),Z4083⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z3564,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 Z1274 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3862,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1309 u25 25),(R (R Z2588 u116 116) u122 122),Z3875⟩,⟨Z403,Z1563,Z2855,Z4009⟩,⟨(R (R Z695 u16 16) u46 46),Z1797,Z3295,Z4088⟩,⟨(R u85 Z1073 85),Z2043,Z3575,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1384,(R (R Z2644 u116 116) u123 123),Z3908⟩,⟨(R u12 Z460 12),Z1596,(R Z2908 u116 116),(R Z4031 u20 20)⟩,⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R Z1839 u44 44),Z3328,Z4109⟩,⟨Z1129,(R u110 (R u106 Z2161 106) 110),Z3651,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),(R u101 (R u85 Z2742 85) 101),(R Z3954 u78 78)⟩,⟨(R u12 Z522 12),(R Z1655 u92 92),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4050⟩,⟨Z936,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3434,(R Z4137 u112 112)⟩,⟨(R u85 Z1170 85),(R Z2222 u123 123),Z3724,(R u85 Z1170 85)⟩⟩,⟨⟨Z186,(R Z1525 u62 62),Z2814,Z3974⟩,⟨(R (R u12 Z586 12) u16 16),(R u106 Z1752 106),Z3231,Z4069⟩,⟨Z1016,(R u101 Z1997 101),Z3506,Z4156⟩,⟨Z1221,Z2394,Z3823,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1336 u92 92) u122 122),(R (R Z2593 u116 116) u122 122),Z3885⟩,⟨(R u1 Z411 1),Z1580,Z2865,(R Z4018 u20 20)⟩,⟨(R Z747 u16 16),Z1801,(R u126 Z3303 126),Z4093⟩,⟨(R u21 Z1078 21),(R (R Z2058 u102 102) u112 112),Z3613,(R u21 Z1078 21)⟩⟩,⟨⟨Z88,(R (R Z1392 u92 92) u123 123),Z2649,Z3917⟩,⟨(R u12 Z473 12),Z1603,(R u121 Z2939 121),Z4036⟩,⟨Z920,(R Z1844 u44 44),Z3339,(R Z4124 u112 112)⟩,⟨(R u21 Z1140 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3658,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u85 Z1488 85),Z2765,(R Z3960 u78 78)⟩,⟨Z538,Z1659,(R u126 (R u121 Z3132 121) 126),Z4055⟩,⟨(R Z959 u20 20),(R u37 Z1959 37),Z3449,Z4142⟩,⟨Z1191,(R u106 Z2263 106),Z3760,Z1191⟩⟩,⟨⟨Z285,Z1537,Z2829,Z3980⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z1761 u102 102),(R (R Z3236 u59 59) u64 64),Z4073⟩,⟨(R Z1036 u92 92),Z2011,Z3522,Z4162⟩,⟨Z1225,Z2426,Z3830,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1340 u92 92) u122 122),Z2613,Z3898⟩,⟨(R u65 Z441 65),Z1585,(R Z2881 u64 64),(R Z4022 u20 20)⟩,⟨Z757,Z1813,Z3317,Z4098⟩,⟨(R u85 Z1105 85),(R u121 (R u106 Z2093 106) 121),Z3617,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u12 Z1400 12),Z2655,(R Z3945 u78 78)⟩,⟨(R (R Z506 u76 76) u78 78),(R (R Z1631 u16 16) u64 64),(R u121 Z2944 121),(R Z4041 u112 112)⟩,⟨Z924,(R Z1865 u116 116),Z3359,Z4128⟩,⟨(R u21 Z1144 21),(R (R Z2196 u41 41) u59 59),Z3665,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1500,(R u126 Z2790 126),Z3965⟩,⟨Z555,(R u101 (R u65 Z1698 65) 101),(R u126 Z3188 126),Z4059⟩,⟨Z970,(R u37 Z1972 37),Z3456,Z4147⟩,⟨(R Z1205 u20 20),Z2385,Z3764,(R Z1205 u20 20)⟩⟩,⟨⟨Z331,(R Z1547 u78 78),Z2839,Z3987⟩,⟨Z656,Z1773,(R Z3258 u123 123),Z4078⟩,⟨(R (R Z1040 u92 92) u116 116),Z2022,Z3545,(R (R Z1040 u92 92) u116 116)⟩,⟨(R u121 Z1265 121),(R (R Z2432 u109 109) u112 112),Z3858,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1364 u25 25) u59 59),(R Z2619 u59 59),Z3903⟩,⟨(R u65 Z449 65),Z1589,Z2889,(R Z4027 u20 20)⟩,⟨Z776,Z1824,Z3322,(R Z4105 u112 112)⟩,⟨(R u85 Z1109 85),(R u106 Z2152 106),Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u12 Z1410 12),Z2664,(R Z3949 u78 78)⟩,⟨(R u12 Z518 12),Z1642,(R u58 (R u57 Z2955 57) 58),Z4045⟩,⟨Z929,(R Z1869 u116 116),Z3417,(R Z4133 u112 112)⟩,⟨(R u85 Z1159 85),(R Z2217 u123 123),Z3716,(R u85 Z1159 85)⟩⟩,⟨⟨Z177,Z1511,(R Z2802 u102 102),Z3969⟩,⟨(R Z559 u76 76),Z1724,(R u126 (R u110 Z3200 110) 126),Z4064⟩,⟨Z982,(R u101 Z1986 101),Z3488,Z4151⟩,⟨Z1216,Z2389,Z3791,Z1216⟩⟩,⟨⟨Z344,Z1558,Z2849,(R Z3999 u112 112)⟩,⟨(R (R (R Z669 u69 69) u78 78) u109 109),Z1787,(R Z3263 u123 123),Z4084⟩,⟨(R u85 Z1060 85),Z2028,Z3566,(R u85 Z1060 85)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3863,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
