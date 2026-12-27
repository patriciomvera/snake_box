import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126453501706256) (lf 286727) (lf 286727)) (lf 8707709976289488437388) (lf 7315497029) (lf 2007267)) (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292339) (lf 1531274456545771588) (lf 2056431)) (node (node (lf 18790662152) (lf 14362173526) (lf 18790662152) (lf 18790662152)) (lf 106115691372703) (lf 15101190303) (lf 3326257)) (node (lf 6778363941) (lf 43435608825863) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 1712335) (lf 16712114389)) (node (node (lf 7674638247921714299016) (lf 116561118134336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228341787) (lf 14430036119) (lf 3260675)) (node (node (lf 720662262378037388) (lf 15772467302) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362575905) (lf 15101272225) (lf 3309885)) (node (lf 3691307015) (lf 127008023109831) (lf 1958123) (lf 3408231))) (node (node (node (lf 11208302727) (lf 126454441230366) (lf 11208302727) (lf 11208302727)) (lf 12953460881) (lf 15101206735) (lf 16577781943)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 33538661785629) (lf 1794139) (lf 3375385)) (node (lf 18144022470673) (lf 1614019) (lf 9003074085041039229124) (lf 3342663)) (node (lf 7046733833) (lf 119311039013061) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 4899086345) (lf 16643981347) (lf 4899086345) (lf 4899086345)) (lf 1387141674136125476) (lf 6107603027) (lf 2056411)) (node (node (lf 30238650327059) (lf 126457259802696) (lf 30238650327059) (lf 30238650327059)) (lf 139101174472861) (lf 53332555767837) (lf 3375401)) (node (lf 123705863954589) (lf 125907840344261) (lf 9076870068535266394278) (lf 3375445)) (node (lf 1925307) (lf 1695949) (lf 15906709713) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (lf 3288719375) (lf 14027432133) (lf 2023651)) (node (node (lf 87420906365063) (lf 116560447045686) (lf 87420906365063) (lf 87420906365063)) (lf 9076653868811560468630) (lf 972894631594852500) (lf 8389599329)) (node (node (lf 50029859659795) (lf 125359358771296) (lf 50029859659795) (lf 50029859659795)) (lf 12953575583) (lf 1794207) (lf 3391797)) (node (lf 55528894341157) (lf 56630687948871) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 4362477615) (lf 1695887) (lf 16980549813)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 16845873339) (lf 136903762043093) (lf 3416479)) (node (node (lf 846764701413179532) (lf 16644923512) (lf 846764701413179532) (lf 846764701413179532)) (lf 12953575601) (lf 1859683) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 68726792429645) (lf 3178861))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 14027432137) (lf 16712130777)) (node (node (lf 810733704834072708) (lf 15436636262) (lf 810733704834072708) (lf 810733704834072708)) (lf 95509714830349899919622172) (lf 2056411) (lf 3490073)) (node (lf 6509830175) (lf 1613893) (lf 9003074083391570215076) (lf 3490121)) (node (lf 1333122667527847944) (lf 8560226109437932765320) (lf 16040911055) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 12080144436) (lf 110510650499205) (lf 110510650499205)) (lf 12148170901) (lf 6107586579) (lf 8389615709)) (node (node (lf 118208171532435) (lf 138551887888456) (lf 118208171532435) (lf 118208171532435)) (lf 139100905906333) (lf 68725718556749) (lf 3506473)) (node (lf 106113677893777) (lf 125907571875973) (lf 1908841) (lf 3490133)) (node (lf 7315267629) (lf 1695939) (lf 130857723101360) (lf 3342721)))) (node (node (node (node (lf 106662426886276) (lf 105563585773596) (lf 106662426886276) (lf 106662426886276)) (lf 7449468967) (lf 13758931085) (lf 2056403)) (node (node (lf 96217938911367) (lf 126456051843126) (lf 96217938911367) (lf 96217938911367)) (lf 16711688373) (lf 1098997070629994644) (lf 211114555015232)) (node (node (lf 102815008792731) (lf 136354475212896) (lf 102815008792731) (lf 102815008792731)) (lf 105015642808479) (lf 1695903) (lf 3522869)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 16712016073) (lf 3342691))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (lf 4362477585) (lf 44535523123217) (lf 2040055)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 123709622493385) (lf 3547567)) (node (lf 10551816850933027094542) (lf 106115557105825) (lf 1053968771944571074) (lf 3522881)) (node (lf 126455515504774) (lf 40136939708425) (lf 16980484325) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 1597475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959840787) (lf 14027432081) (lf 2056315)) (node (node (lf 3691175955) (lf 16643981379) (lf 3691175955) (lf 3691175955)) (lf 103916399665309) (lf 53332555817045) (lf 3490077)) (node (lf 6509830173) (lf 46734143692805) (lf 13208364209916567371846) (lf 3244363)) (node (lf 385059) (lf 647245) (lf 16040714415) (lf 3539321))) (node (node (node (lf 9887797121270329483268) (lf 117659824472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16443154597) (lf 14698602707) (lf 8389369917)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 35738356211743) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 864779649745649808) (lf 125908377182341) (lf 66527500755017) (lf 3473751)) (node (lf 11879686309) (lf 1925339) (lf 1007699) (lf 100065222246416)))) (node (node (node (node (lf 9592613182895642705925) (lf 116558702215196) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 16040468655) (lf 5436465223) (lf 1728691)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 16644571316) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 10478164998020239958042) (lf 15772450916) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 7084410014100092207262) (lf 6510321697) (lf 3506487)) (node (lf 125356406513796) (lf 113812943986823) (lf 909419) (lf 3457381))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (lf 11879702673) (lf 12396576851988690042896) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738221977645) (lf 1008925627905638600) (lf 3195149)) (node (lf 12819095695) (lf 565315) (lf 13134568226422340206628) (lf 3227973)) (node (lf 7046750245) (lf 12101532530700077006856) (lf 16980484269) (lf 3342703))) (node (node (node (lf 73733) (lf 15033172003) (lf 73733) (lf 73733)) (lf 12148170899) (lf 15101206673) (lf 13946297033705294348346)) (node (node (lf 5838725143) (lf 116561655005256) (lf 5838725143) (lf 5838725143)) (lf 106115557138589) (lf 51133398294557) (lf 3522847)) (node (lf 6510092321) (lf 97926090784102505085681668) (lf 128108608643271) (lf 3178833)) (node (lf 1433773) (lf 745551) (lf 16040960233) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 12080472116) (lf 95118293082253) (lf 95118293082253)) (lf 1396149973036711974) (lf 1744981) (lf 1139548161054703804)) (node (node (lf 2214780937) (lf 138552693194836) (lf 2214780937) (lf 2214780937)) (lf 106115691405495) (lf 15101255887) (lf 3178801)) (node (lf 417827) (lf 8412670172895966150788) (lf 8121032805) (lf 3490139)) (node (lf 11611185293) (lf 6241787981) (lf 679987) (lf 116557896908816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 5167947789) (lf 2007251)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 12819292327) (lf 186923151433796) (lf 2056383)) (node (node (lf 153933775552520) (lf 15772336214) (lf 153933775552520) (lf 153933775552520)) (lf 12953575607) (lf 1843359) (lf 3277107)) (node (lf 3557072901) (lf 56630687899719) (lf 128108608659657) (lf 3375457))) (node (node (node (lf 10000375941) (lf 10469859356) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 1695943) (lf 16712114357)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819341499) (lf 9076770979996205891734) (lf 3293443)) (node (node (lf 846764701413228692) (lf 136354877866086) (lf 846764701413228692) (lf 846764701413228692)) (lf 4362477601) (lf 15101206689) (lf 3162431)) (node (lf 6912663591) (lf 127007486173319) (lf 1925347) (lf 3457383))) (node (node (node (lf 13355786375) (lf 10604077086) (lf 13355786375) (lf 13355786375)) (lf 864788446912544912) (lf 123709085573265) (lf 16577650871)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810925) (lf 8255152219) (lf 3408153)) (node (lf 53328528793629) (lf 1630403) (lf 9003074085041039229092) (lf 3375433)) (node (lf 1333091880531165192) (lf 128107668906121) (lf 1957999) (lf 3539315))) (node (node (node (lf 4899086345) (lf 16912449571) (lf 4899086345) (lf 4899086345)) (lf 169328817643570) (lf 5704933395) (lf 2056379)) (node (node (lf 47832446984211) (lf 13422649416) (lf 47832446984211) (lf 47832446984211)) (lf 103915996946589) (lf 68725987057741) (lf 3408169)) (node (lf 106113677910161) (lf 112713432342661) (lf 9076843046387410583718) (lf 3391829)) (node (lf 128655344124076) (lf 1679555) (lf 15906709681) (lf 3178881)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 15906513101) (lf 2023635)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 12953510069) (lf 1098997070630109332) (lf 8389599297)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 105015911309471) (lf 1761487) (lf 3424565)) (node (lf 55528894275589) (lf 56630151012359) (lf 16712016101) (lf 3514795))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 3288719377) (lf 16040714383) (lf 16443547861)) (node (node (lf 3422740499) (lf 12885778496) (lf 3422740499) (lf 3422740499)) (lf 16845889723) (lf 123709622509769) (lf 3482023)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 12953575585) (lf 6913040483) (lf 3375425)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 68726792429613) (lf 3195245))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 114912724066449) (lf 16712114409)) (node (node (lf 954862087049461892) (lf 1925187) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115557187765) (lf 1794203) (lf 3522841)) (node (lf 53328528793617) (lf 46734412161093) (lf 9003074085041038983332) (lf 3539273)) (node (lf 1333122667527831560) (lf 8560262138234951729288) (lf 16040911023) (lf 3449251))) (node (node (node (lf 109960357789828) (lf 13087703092) (lf 109960357789828) (lf 109960357789828)) (lf 12685058213) (lf 14430150867) (lf 68727732019293)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 7084401006900703232156) (lf 51132995575837) (lf 3522857)) (node (lf 123705863938193) (lf 125908377247941) (lf 66527500755045) (lf 3539285)) (node (lf 4094009381) (lf 1794255) (lf 130857454665904) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 15906480269) (lf 2056371)) (node (node (lf 113811198828687) (lf 12214689846) (lf 113811198828687) (lf 113811198828687)) (lf 12886393012) (lf 1761367) (lf 211114554818624)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819292335) (lf 1008926177661403294) (lf 3359031)) (node (lf 125906229436549) (lf 98531217821735768159698950) (lf 1117020816129425608) (lf 3375461))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 11215908654132681342992) (lf 53331750395977) (lf 16712130791)) (node (node (lf 14161191059) (lf 13422362691) (lf 14161191059) (lf 14161191059)) (lf 1548349) (lf 136904298930389) (lf 3383707)) (node (lf 10805829783) (lf 12953460897) (lf 1876069) (lf 3547567)) (node (lf 126456052375686) (lf 12101532530700077023300) (lf 15906676941) (lf 3162479))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 92484965266054652776169490) (lf 15101206729) (lf 8389615707)) (node (node (lf 5838659603) (lf 16644595832) (lf 5838659603) (lf 5838659603)) (lf 139100906021045) (lf 68725987057755) (lf 3522845)) (node (lf 53328528777233) (lf 55530236715013) (lf 13208364209916567371814) (lf 3260747)) (node (lf 483375) (lf 630851) (lf 16040911055) (lf 3162491))) (node (node (node (lf 9887797121271134814221) (lf 123157382692916) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 9002857884217955877012) (lf 14430134419) (lf 68726792364093)) (node (node (lf 118209782145159) (lf 14227955796) (lf 118209782145159) (lf 118209782145159)) (lf 34638576148511) (lf 15101288663) (lf 3260715)) (node (lf 1008894837821505680) (lf 7822338331541218279556) (lf 8121032807) (lf 3490135)) (node (lf 12685025453) (lf 1053962173398220994) (lf 1007667) (lf 105562780467216)))) (node (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 7449747535) (lf 9224480056518695862450)) (node (node (lf 82209907429028706310520840) (lf 12885450816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1531963) (lf 188022327394326) (lf 3195139)) (node (node (lf 10478164998020239958028) (lf 136354743648356) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1581121) (lf 6510223393) (lf 3522871)) (node (lf 1368103) (lf 127008023060679) (lf 876643) (lf 3506533))) (node (node (node (lf 79187223900077411688054791) (lf 117658348077086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751766673) (lf 12396644407632502292496) (lf 2023639)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 35738221977629) (lf 1117015867454570708) (lf 3244301)) (node (lf 7010483411371519295630) (lf 581699) (lf 13134550210374361710628) (lf 3293509)) (node (lf 3288653833) (lf 114912455614661) (lf 15906480301) (lf 3482023))) (node (node (node (lf 4899020805) (lf 15301640227) (lf 4899020805) (lf 4899020805)) (lf 12550856883) (lf 8265082710607389065360) (lf 2072827)) (node (node (lf 3691175943) (lf 117661166649416) (lf 3691175943) (lf 3691175943)) (lf 139101174472885) (lf 68725718605853) (lf 3211553)) (node (lf 87046201075363972919820304) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3211601)) (node (lf 1925293) (lf 745539) (lf 16040960209) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 15772057652) (lf 112710479126669) (lf 112710479126669)) (lf 1396149973036711958) (lf 1531274456545771588) (lf 139105000128700)) (node (node (lf 153933775552520) (lf 123159664394326) (lf 153933775552520) (lf 153933775552520)) (lf 106115691405471) (lf 1843415) (lf 3211569)) (node (lf 811043) (lf 1630279) (lf 7047258185) (lf 3277149)) (node (lf 15906218149) (lf 7315529805) (lf 1666398938913718322) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 7315628109) (lf 2007219)) (node (node (lf 43432789794823) (lf 13087719478) (lf 43432789794823) (lf 43432789794823)) (lf 12819292311) (lf 119311307530389) (lf 1958079)) (node (node (lf 18790744072) (lf 136353804124246) (lf 18790744072) (lf 18790744072)) (lf 106115691307167) (lf 1794263) (lf 3309875)) (node (lf 6778429477) (lf 47833655336967) (lf 16712016103) (lf 3408225))) (node (node (node (lf 11074117765) (lf 15771861020) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 16040714439) (lf 16980549861)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107379) (lf 123709622509781) (lf 3326211)) (node (node (lf 846764701413228684) (lf 138553901154406) (lf 846764701413228684) (lf 846764701413228684)) (lf 11806208975238779502624) (lf 123709622460577) (lf 3211583)) (node (lf 6912532487) (lf 127008023044231) (lf 2056427) (lf 3506535))) (node (node (node (lf 10134610055) (lf 15771877406) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 14027448465) (lf 2039929)) (node (node (lf 117110136348821) (lf 15302418532) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810909) (lf 6241869851) (lf 3424537)) (node (lf 2214846481) (lf 1728707) (lf 8707908163813707907236) (lf 3408201)) (node (lf 1333122667527847972) (lf 8560262142083443769540) (lf 1648378493627121710) (lf 3252619))) (node (node (node (lf 598025) (lf 100067638165556) (lf 598025) (lf 598025)) (lf 169328347856932) (lf 6107619411) (lf 16846119099)) (node (node (lf 47832447049751) (lf 15772221512) (lf 47832447049751) (lf 47832447049751)) (lf 139100905971885) (lf 53332555702301) (lf 3424553)) (node (lf 123705863954577) (lf 125908377215173) (lf 9076870068535266164902) (lf 3424597)) (node (lf 3288703013) (lf 1794253) (lf 130857723298000) (lf 3211649)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 14027432077) (lf 2023603)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 16711606453) (lf 9002984002601856041108) (lf 8389402689)) (node (node (lf 10404369013426366930962) (lf 15033262176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325111) (lf 14430101663) (lf 3473717)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 15638241481) (lf 3539297))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (lf 4362477613) (lf 1712209) (lf 16443547829)) (node (node (lf 5570224147) (lf 15772155968) (lf 5570224147) (lf 5570224147)) (lf 12550824091) (lf 136904298930391) (lf 3514795)) (node (node (lf 10551681742394114621454) (lf 16913358972) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 12953559217) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 127005875298439) (lf 1646665) (lf 13429720636300764741676) (lf 3244397))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 15101206733) (lf 16712016089)) (node (node (lf 1237015) (lf 1597547) (lf 1237015) (lf 1237015)) (lf 106115557187741) (lf 14698569883) (lf 3277083)) (node (lf 2214830097) (lf 55530505183301) (lf 1892455) (lf 3162443)) (node (lf 368675) (lf 8560262142083443769480) (lf 1958095) (lf 3473785))) (node (node (node (lf 109960827576454) (lf 109963242962996) (lf 109960827576454) (lf 109960827576454)) (lf 12685058197) (lf 14698586323) (lf 8389501021)) (node (node (lf 100615985488007) (lf 123159530176596) (lf 100615985488007) (lf 100615985488007)) (lf 9298023808194401697964) (lf 68725718556701) (lf 3162411)) (node (lf 123708011454621) (lf 117111747289221) (lf 57731273498697) (lf 3359063)) (node (lf 7315365933) (lf 1925327) (lf 129757943038128) (lf 86871082516496)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1062963875027648652) (lf 1859795)) (node (node (lf 927837190414786694) (lf 15772074038) (lf 927837190414786694) (lf 927837190414786694)) (lf 16644489396) (lf 188022327492678) (lf 1729450434685042752)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 12819292319) (lf 1843297) (lf 3408183)) (node (lf 98967590576260) (lf 118211393167559) (lf 1925227) (lf 3391845))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 106114751783057) (lf 44535388905489) (lf 16712130775)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 35738222026805) (lf 136903762026697) (lf 3490055)) (node (lf 10671579287) (lf 869299194305052832) (lf 59930162520133) (lf 3178821)) (node (lf 3288653861) (lf 12101532526851584983048) (lf 15906676909) (lf 3211631))) (node (node (node (lf 73735) (lf 14227767331) (lf 73735) (lf 73735)) (lf 12282405043) (lf 123709085524113) (lf 8389615675)) (node (node (lf 2080563207) (lf 16912449603) (lf 2080563207) (lf 2080563207)) (lf 139100906021021) (lf 53332555816989) (lf 3359007)) (node (lf 4362346513) (lf 55531042086981) (lf 108202919607636519910162470) (lf 3293515)) (node (lf 876603) (lf 745549) (lf 16040911023) (lf 3187075))) (node (node (node (lf 9887797121271134789636) (lf 125356405981236) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1499191) (lf 14698569875) (lf 14020088513050138345532)) (node (node (lf 819742003734659206) (lf 15772319828) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638307647519) (lf 1843419) (lf 3309867)) (node (lf 303139) (lf 8412634141899923931268) (lf 7047274569) (lf 3539287)) (node (lf 15906250925) (lf 1679437) (lf 811091) (lf 13087408144)))) (node (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 7449731143) (lf 16980582645)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228358203) (lf 14564384967) (lf 3227907)) (node (node (lf 103914654638221) (lf 138553766936676) (lf 103914654638221) (lf 103914654638221)) (lf 4362592305) (lf 1585320401323032608) (lf 3178813)) (node (lf 3691372583) (lf 118210990497927) (lf 1007723) (lf 3539301))) (node (node (node (lf 9597689991) (lf 123155906297886) (lf 9597689991) (lf 9597689991)) (lf 12953460909) (lf 123709085573321) (lf 2023607)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311925) (lf 1117012018962530504) (lf 3211535)) (node (lf 1318945) (lf 680003) (lf 13134568226422339960868) (lf 3342661)) (node (lf 7046750217) (lf 119311039013063) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 4899020805) (lf 15435874339) (lf 4899020805) (lf 4899020805)) (lf 12282388627) (lf 1728595) (lf 16980599003)) (node (node (lf 5838659591) (lf 123158724870216) (lf 5838659591) (lf 5838659591)) (lf 106115557073053) (lf 53332555767885) (lf 3309861)) (node (lf 88521357631633) (lf 97926681115943859833552900) (lf 131407143297191) (lf 3293521)) (node (lf 1532079) (lf 876635) (lf 16040960177) (lf 3441021))) (node (node (node (lf 112710479093893) (lf 136351522422836) (lf 112710479093893) (lf 112710479093893)) (lf 1396146124410372118) (lf 186923151433810) (lf 139105000063164)) (node (node (lf 153933775552520) (lf 125358687682646) (lf 153933775552520) (lf 153933775552520)) (lf 12953575611) (lf 15101255839) (lf 3244337)) (node (lf 1351717) (lf 47834058006599) (lf 8121032777) (lf 3293533)) (node (lf 15906349229) (lf 5436448781) (lf 2023669) (lf 123154966773776))))) (node (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 7315496973) (lf 2056439)) (node (node (lf 9961593105863934074886) (lf 109963377180726) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12282290327) (lf 1098997070630109380) (lf 137455464202430)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 12953575599) (lf 14698602655) (lf 3375413)) (node (lf 6778298373) (lf 56629748359175) (lf 15638257865) (lf 3440993))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 1958095) (lf 16980549845)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107355) (lf 119311441764553) (lf 3350935)) (node (node (lf 846763051944411276) (lf 16643981419) (lf 846763051944411276) (lf 846763051944411276)) (lf 12953575613) (lf 123709555343520) (lf 3277119)) (node (lf 56628540203047) (lf 7896134315035445444742) (lf 1941613) (lf 3539303))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 123709085556937) (lf 25233924200)) (node (node (lf 117110136283269) (lf 15435874371) (lf 117110136283269) (lf 117110136283269)) (lf 68723570745373) (lf 12765696388745191374874) (lf 3473689)) (node (lf 4362346527) (lf 1859779) (lf 9003056068993060733092) (lf 3457353)) (node (lf 1333122666856742920) (lf 7969930299079227113608) (lf 1958119) (lf 3375481))) (node (node (node (lf 110510650499207) (lf 105565196386356) (lf 110510650499207) (lf 110510650499207)) (lf 169328817643556) (lf 5839151123) (lf 2072701)) (node (node (lf 100615985488019) (lf 136352864600136) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971869) (lf 68725987057693) (lf 3457321)) (node (lf 123708011454623) (lf 117111478853765) (lf 9076870067985174806694) (lf 3473749)) (node (lf 4094042157) (lf 1925325) (lf 130857723297968) (lf 3244417)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 15906480325) (lf 2056419)) (node (node (lf 96217938927759) (lf 125356540198966) (lf 96217938927759) (lf 96217938927759)) (lf 16711688375) (lf 1098995421161226388) (lf 8120967233)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 12819325087) (lf 1761439) (lf 3506485)) (node (lf 99517413499013) (lf 98530627489893313900199942) (lf 136904835899593) (lf 3309923))) (node (node (node (lf 1105927) (lf 100066161770526) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 53331750412361) (lf 16443416757)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 16845856923) (lf 136903762043081) (lf 3522821)) (node (node (lf 10551816850933027127318) (lf 138555109113976) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12953559201) (lf 15504023779) (lf 3440961)) (node (lf 100067236438150) (lf 44535120453701) (lf 13429788191944845393964) (lf 3309933))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 123709085556881) (lf 1121531563521933528)) (node (node (lf 2080563219) (lf 1925315) (lf 2080563219) (lf 2080563219)) (lf 139101174472891) (lf 16846119067) (lf 3391773)) (node (lf 4362346525) (lf 55531042054213) (lf 57731273252903) (lf 3195211)) (node (lf 483373) (lf 8560262142083443753096) (lf 1958063) (lf 3506553))) (node (node (node (lf 109960827576452) (lf 116560312827956) (lf 109960827576452) (lf 109960827576452)) (lf 12148056213) (lf 14295916691) (lf 8389500989)) (node (node (lf 118208171532423) (lf 125358553464916) (lf 118208171532423) (lf 118208171532423)) (lf 1564735) (lf 68725718491165) (lf 3195179)) (node (lf 123708011454609) (lf 125907840311429) (lf 7047274597) (lf 3408215)) (node (lf 7315234829) (lf 1794243) (lf 1007715) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 1695823) (lf 1859763)) (node (node (lf 927837191354310790) (lf 136351656640566) (lf 927837191354310790) (lf 927837191354310790)) (lf 16644571318) (lf 188022327492630) (lf 3162371)) (node (node (lf 51131384602653) (lf 15301697636) (lf 51131384602653) (lf 51131384602653)) (lf 12819226783) (lf 6510321745) (lf 3473719)) (node (lf 125355869642884) (lf 127007486189767) (lf 893035) (lf 3424613))) (node (node (node (lf 4764917767) (lf 109961766567966) (lf 4764917767) (lf 4764917767)) (lf 12953460911) (lf 53331750363153) (lf 16712130743)) (node (node (lf 14161240211) (lf 14227767363) (lf 14161240211) (lf 14161240211)) (lf 68723570860085) (lf 136904298930377) (lf 3178765)) (node (lf 10671579279) (lf 1597507) (lf 13134568226422340206660) (lf 3195205)) (node (lf 2617548809) (lf 12101532530700077023240) (lf 16980484301) (lf 3285391))) (node (node (node (lf 4899020807) (lf 14362001443) (lf 4899020807) (lf 4899020807)) (lf 12550840499) (lf 14027399313) (lf 8255135803)) (node (node (lf 3691241495) (lf 16913031292) (lf 3691241495) (lf 3691241495)) (lf 106115557138605) (lf 68725718605909) (lf 3408159)) (node (lf 6509830161) (lf 55531042021381) (lf 13208337187768711561254) (lf 3342667)) (node (lf 10994736881380318609442) (lf 647235) (lf 16040714415) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 34638307581975) (lf 8043744303020015894674) (lf 139105000128748)) (node (node (lf 963857191810515078) (lf 136353669906516) (lf 963857191810515078) (lf 963857191810515078)) (lf 11732417495893935505438) (lf 15101288607) (lf 3326251)) (node (lf 319523) (lf 8412670170696942895236) (lf 66527500738633) (lf 3391835)) (node (lf 12684992677) (lf 5436448837) (lf 811059) (lf 109960827043856)))) (node (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14027448519) (lf 16712114405)) (node (node (lf 7674566190327676371080) (lf 109964048269376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8254890043) (lf 14564384919) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 15435915366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362575921) (lf 15101272273) (lf 3277117)) (node (lf 6912598055) (lf 127007083520135) (lf 1941739) (lf 3359079))) (node (node (node (lf 10134560903) (lf 125354929586206) (lf 10134560903) (lf 10134560903)) (lf 11879686289) (lf 14027448521) (lf 16577781975)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 68723839311901) (lf 1117015867454570696) (lf 3522833)) (node (lf 2214846493) (lf 811075) (lf 130307497435301) (lf 3211591)) (node (lf 3288637449) (lf 119310502125705) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 139273) (lf 1925155) (lf 139273) (lf 139273)) (lf 1482805) (lf 5839167571) (lf 16980598971)) (node (node (lf 5838921751) (lf 125357748158536) (lf 5838921751) (lf 5838921751)) (lf 139101174472877) (lf 68725987057749) (lf 3211559)) (node (lf 106113677910173) (lf 117111747322053) (lf 9076870068535266394310) (lf 3342673)) (node (lf 1925295) (lf 12175328519692063703106) (lf 16040927409) (lf 3539325))) (node (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 1396149973036613654) (lf 186922681647172) (lf 139104597409980)) (node (node (lf 18790744086) (lf 126458199326806) (lf 18790744086) (lf 18790744086)) (lf 106115691372719) (lf 1843407) (lf 3309873)) (node (lf 3557138469) (lf 56630151028807) (lf 15638257893) (lf 3342685)) (node (lf 15906218125) (lf 6241755205) (lf 2056437) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125232cc59d0cb1 0xe2424a49318706 0x24d622f84969267 0xbf617e830703c5) (w 0x126a49bc7db0f29 0x1b0449cc6b30eda 0x19f249ec1031277 0x98a33ec67f0bfe)) (q (w 0x1f843b6467f848e 0x9f24a0c743127f 0x1c644a1c5570bee 0x1dcc35586ad0f46) (w 0x68c4a2c49b0ee2 0x1c4a4a3c3830aea 0x252e36089498fc2 0x253612380ff04f6))) (q (q (w 0x152a3ecc7db0fb1 0x3fa2a2c5450c02 0x234050454b81be 0xdd2046c3f30102) (w 0x121c24585b10056 0x11b4313865d0cee 0x254649f86c0929f 0x12224a9c5f9092d)) (q (w 0x122a244c4910c06 0x124631386770c22 0x3944aac24704f5 0x256632d867692af) (w 0x117c23e495b8c4e 0x43c05d811e92bb 0x31c1b3848c92bf 0x258e15d826292c3)))) (q (q (q (w 0x25624b2c0d90935 0x21f443f89678c3a 0x21fc2d8887492d3 0x188c314892e92d7) (w 0xbec18281e292db 0xc16295855085f7 0x21f443684b510dd 0x227c25a88a092df)) (q (w 0x1f6c3674971915e 0x25ce32d867a8d9f 0x25d63b687e10ec1 0x24444238167115d) (w 0x1cb63ed872c92ef 0x1d3a4bcc5cf0449 0x1af61ef86bd0fae 0x25ca4bdc2db12e5))) (q (q (w 0x25fe16d897d8c52 0x17ea4c0c97508fd 0x193a3dec6b30f7a 0x188432749838c3a) (w 0x196c172867a930b 0x1c2e3e5870a930f 0x2626438850f1059 0x1dc24c5c39d00a1)) (q (w 0x1c1a4c6c7a30f76 0x171c343498f9292 0x190432d83031323 0x20bc42088491327) (w 0x265e3ed8762932b 0x158a4ccc5b10a81 0x1e2c3c4499b8736 0xc9439687088f13))))) (q (q (q (q (w 0x1aa438482648e5b 0x1d963e58764933b 0x19e24cfc35f090d 0x131428e49a18cb6) (w 0x268e47a82fc898b 0x12224d2c5b712b5 0x1c4c13c49a786be 0x26ae22985269353)) (q (w 0x9924d6c07f0249 0x187443f49af848e 0x16c433e49b18c46 0x1ab635686d09367) (w 0x1b4630e862711ed 0x26d6314862710dd 0xf7c37a87810ea9 0x187443e49b783ae))) (q (q (w 0x173c2f349b98c52 0x18a416d867a9377 0x26fe159867a937b 0x1bde0eb86a70ded) (w 0x27061ce863b0945 0x270e38487db0f91 0x14ea4e2c46b0915 0x18a433d49c78bee)) (q (w 0x16e40f149c985ce 0x78a4e5c30d0626 0x189c24549cd8cbe 0xf2c20483cc939f) (w 0x274e0f881e293a3 0x424eac7db0e11 0x16dc33e48d391a6 0x1da43c5870e93af)))) (q (q (q (w 0x11fc4edc26513b3 0x1e643dd876693bb 0x27224efc53b08fe 0xc340f149e18cb6) (w 0x260e318898293c7 0x19f23b4c78b0ed1 0x1f843cf49e58b4e 0x155c4f4c79313cf)) (q (w 0x27b62fc847e93d7 0x25ca37ac6f503ad 0x181433b49ef8c4e 0x27c6303867a8c0b) (w 0x46a41ac8350021 0x1c2c3ee49f389ce 0x27d63e587dc8e17 0x27de2168053079d))) (q (q (w 0x1b8a4fcc2690c35 0x1cba4fdc7090fb6 0x151a4fec6e50f96 0x199430d49ff86ca) (w 0x280e22483ce9403 0x193a502c5f904c5 0x18cc3274a07896a 0x282e10a85ea9413)) (q (w 0x1f1434e4a0d835e 0x284600186f1141f 0x1b92509c2e503c5 0xb4c50946e58f96) (w 0xc507875085a7 0x1f6c3a24a0f87be 0x91c13c4a138ec6 0xb5417481e2942b)))))) (q (q (q (q (q (w 0x285e0c2853a85ab 0x2e2352c6a70d49 0x1f543a646a784b2 0x14da50cc3df0d6e) (w 0x1e5423d8a1b8bea 0x78a354c6a90ec6 0x96c30d476383ee 0x1dce3c587728f2b)) (q (w 0x6140e24a1d8e32 0x2886270847c943f 0x14ea511c42d0bd5 0x17aa512c1850af6) (w 0x28a61d38a27877a 0x28ae453834f113d 0x6ba516c68d1101 0x1502517c04f0436))) (q (q (w 0xacc19a4a318b66 0x283251ac13d1467 0x127425c8a0d877a 0x28bc34385ff0c9e) (w 0x156c02785150c66 0xfca51bc4790aba 0x17ac2f3841f0b76 0x16ec2f24a398686)) (q (w 0x127425c83bd1477 0x198c1f9864f03c6 0x108c2d285ff0cc2 0x14541a182830d0e) (w 0x7d42f24a3d88f2 0x6ac51e4a3f8bd6 0x15742ad8633146e 0x12742ff864e946f)))) (q (q (q (w 0x12a43274a3d8d0e 0x19842894a418c42 0x1702521c6870846 0x78a522c5e5147e) (w 0x193c31088f51472 0x8540d74a47944e 0xe9c506864e9493 0x28bc34384230bfe)) (q (w 0x2836249804f0686 0x291c0fa83bd0bc9 0x198c1d381e30c9e 0x108c28485a50bfe) (w 0x28be1a186871486 0x28ba521c3bd147d 0x124c50681ab0506 0x156c02785150c66))) (q (q (w 0x2282506ca370aba 0xa0c0d74a2f8d1a 0x13c2ff86870436 0x292e33181e2948f) (w 0x23ac25a8423074d 0x2834523864f093a 0x13c3198343146e 0x9f2506c55d0ab6)) (q (w 0x107c2f54a1d943a 0x291e06c893c946f 0x1d22526c2270bd5 0x1ac436547498f16) (w 0x11ea527c1050d97 0x1d943ee4a51869e 0x1a7c34e80028ecb 0x1a7e35989a88d3b))))) (q (q (q (q (w 0x4123eec61f0a81 0x17e423e49a98d86 0xcd252ac26514a7 0x170252bc21b042a) (w 0x29662f385eb0816 0x40a52dc57b0769 0x11c45004a5d80be 0x296e0328a5a9403)) (q (w 0x297e436834f10e9 0x221a530c6f70f71 0x205a531c88f069e 0x1ac43754a6580ca) (w 0x1c6e358871a8dd7 0x1c42533c1110249 0x1c464d786b18d62 0xd4446f4a698ed6))) (q (q (w 0x28440eb4a6b86ae 0x1bc637881d69423 0xed2536c5f704f1 0x4f40824a6f80ca) (w 0x1d463a883de94e3 0x78a165c2cb03c5 0x193a168c2e305a2 0x197c3ca4a73893a)) (q (w 0x28fc10a81e3035e 0x1b1c0824a758bd6 0x15ec1da87470d56 0x29de02981048d57) (w 0x1b0a53cc5b10a85 0x652384c7090fb6 0x24dc3a24a7b83ee 0x29fe4f6826494fb)))) (q (q (q (w 0x1d1a540c9370dc5 0x2a0e36387478f76 0x150a542ca1308fd 0x35c13f4a878b7e) (w 0x5640a888109513 0x2a364a581029517 0xa547c9970d85 0x22c234bc6990d2e)) (q (w 0x61448e4699851e 0x22c2548c61f1362 0x56407f4a938522 0x40c0ac8a92952b) (w 0x1b9e3dd86e69527 0xdec24a4a978d8e 0x2a6e4a884989533 0xc0c3434a9d8a96))) (q (q (w 0x2a86066849a953f 0x292a551c6b104c9 0x2a3c07f4a4b8b4a 0x2a3c23e4aa588fa) (w 0x5d40bc8264954f 0x2aae02f87fa9553 0x291a556c0db0205 0x1f2c3624aaf8292)) (q (w 0x1f2e178827e8d8b 0x70a558c45f1549 0x196c3434ab382fa 0x228c147888a956b) (w 0x2ae606c882e956f 0x41455dc70904c9 0x2afe123827c957b 0x151a560c5f904f9))))))) (q (q (q (q (q (q (w 0x1940814ac386e2 0x6142bd81c6958b 0x1acc389827c958f 0x28a564c0d70d67) (w 0x2a0c0814acb80f2 0x2b3606c88369507 0x1222567c23f0145 0x19441b4ad186e2)) (q (w 0x2b560328ac695a7 0x2b5e05e810f0171 0x1c4c56cc7e10dc1 0xabc156861a8e27) (w 0xa9e15382ec855b 0xb2a04ac21d0129 0x28a432742af85ae 0x28f434385ff0846))) (q (q (w 0x29241a181af0436 0x252c07f42cb809e 0x156c31982ca85af 0x290c1d342cb8aba) (w 0x17fc52584230c9e 0x6ac1418a3d0d0e 0x13c1a186330596 0x712165c55d0ab6)) (q (w 0x17dc29c42ed8dd6 0x102c2f3455b84ca 0x2a345444a298bd6 0x87404b4a3d81ae) (w 0x292654b81049487 0x1940e44adb8392 0x2b7e2fa855095bb 0x292570c4ed12b9)))) (q (q (q (w 0x13b423e4ae3811e 0x2b9e22a83c695cb 0x18cc2c0852f0ac5 0x1c00280f695d3) (w 0x2bb62ea81e295d7 0x1e5a509ca130771 0x11cc251479793ea 0x11f24fac64301d6)) (q (w 0x1fda4bac93512ea 0xaba577c06500be 0x20e2578c2db125a 0x1d8423e4af381b2) (w 0x24d43b684ed0fc2 0x2034310886f08be 0xb3416e81e28edb 0x2bd61a48548859b))) (q (q (w 0x11fa07ecaa701f9 0x1f5c39b4aa79456 0x2bde53e83b48e6f 0xed257cc5f50aad) (w 0x14bc2b049419282 0x2bf6223852695f7 0x12043b2c7650ce9 0x19d43cb85388903)) (q (w 0x23923cbc5ab0302 0x1e2c3cd4aff8b22 0x2c0e2d386789603 0x1e8a582c58b111d) (w 0xb1c3cb47a38f76 0x1e5e2268526858f 0x23623cfcad90f3d 0xdec2b34ad98b22))))) (q (q (q (q (w 0x1e663dd8798960f 0x158a3ddc08f0449 0xac2584c19b06f6 0x15cc4704b0b8222) (w 0x16c433c4b0d8afa 0x274e10b89d2961f 0x1a1a588c0430ac5 0x18e42b38b138c1e)) (q (w 0x2c5e2058526962b 0x2c662c684530bd5 0xa58dc4130101 0x68c49146a58d4a) (w 0x15fc31f8562963b 0x17f454f4b1f8a5e 0x2240524b218bfe 0x278e18989e29647))) (q (q (w 0x154a592c5c30d0d 0xe7c1e64b278a56 0xaa6154861a9653 0x155a398c7330e61) (w 0x2cb61c18b2b8a56 0xf32597ca4b0d0d 0x1b22598c4530b0e 0x11c04e4b019602)) (q (w 0xd842a04b338082 0xb3c0f14b358b66 0x14bc2af4b3785be 0x25d622f89749673) (w 0x1b6259dc237166d 0xafc40b46d98e66 0x39444c42bf91d2 0x183c2a44b3d9092)))) (q (q (q (w 0x24725a0c677167f 0x65a5a1c8e9069e 0x290a5a2c02503f2 0x11c04a4a43808e) (w 0xeae1a183aa812b 0x14c21d4c3430751 0xd0c1d34531868e 0x11de1a28476874f)) (q (w 0xdca1bcc34106f1 0xd041ba43738682 0xdde1a0837686eb 0x29022e0c59f0b81) (w 0x18745484a418c6a 0x16be2cb85ae9523 0x6a22d6c5970b59 0x5e412941a982ee))) (q (q (w 0xd7619c835c84a7 0xe3a1adc33906b5 0xcec1c9438f8676 0xe4619d83908727) (w 0xd622e2c5990b89 0x166c29643598672 0x6360ba818c8a5b 0x27fa4c3c629130d)) (q (w 0x189454349ff8c56 0x2b0e3158ac2950f 0x1f2a596c56d1659 0x18945a04b4781ca) (w 0x28e60ed8a389683 0x1db24a7c3ef129d 0x34046476d8c46 0x1a8e3518002811b)))))) (q (q (q (q (q (w 0xa34dc69b0005 0x1abc00c40038d42 0xee35a803a8033 0x75a350c6ed03ad) (w 0x1bcc0eb46af8dde 0x1ad6381825283af 0xf7a129c70504a5 0x1d3c1ef46ed8e9a)) (q (w 0x1bce3a983de8ddf 0xf7a381c75507bd 0x1ddc26343df8eae 0x131e3bc84c68e0b) (w 0x14b23a6c7910a59 0x1efc2fd452d8f1e 0x1d4e3e185fa8e9f 0x19622fdc7c10bf5))) (q (q (w 0x1f8436a46598fa6 0x1c163ed87048dab 0x1b223a7c7db0e9d 0x1e2c01d46c98f16) (w 0x131e3c584c68077 0x1afa369c7330da5 0x1ccc00c46bf8e66 0x1c8e3ea87228033)) (q (w 0x1a82399c7d50f65 0x1f5437646a18faa 0x19663ea86588ddb 0x1eaa35cc7d70d71) (w 0x1f5c34d47558fae 0x1abe3eb86ae8d37 0x1ce2377c7d70ddd 0x1edc00147398f8a)))) (q (q (q (w 0x75e3db81d68007 0x1cea379c7b70de5 0x1e043ae473b8f02 0x1d763c0877c8eaf) (w 0x1c0a351c7810d45 0x1ca438047038f02 0x1ca646780108e03 0x421f4c3e90021)) (q (w 0xd040084345868a 0x1dde42880108683 0x423bcc8cd0021 0xd0c0084337866e) (w 0xd1e1a380108687 0x421f1c3e30021 0x231400843ef87de 0x1e0645a80108efb))) (q (q (w 0x423c5c8b90021 0x235c008478f913a 0x1eae45e80108f23 0x423d9c8850021) (w 0x230400847b79192 0x1f0643580108f7f 0x423e1c7f50021 0x3c1f94011902a)) (q (w 0x2600483f2801f 0x1d32006c00d07e5 0x5ec29643f382f6 0x1d361f2894e8a5b) (w 0x2323b6c76d1361 0x6142ad408d800a 0x1f160c2853c8ab7 0x1f4e15d82bd1051))))) (q (q (q (q (w 0x1f562be857911bd 0x1f5e12582491421 0x1f6e13382630306 0x114c2c68365079d) (w 0x3400788d28fc3 0x9ea3fac9290012 0x158a40ac2f101ca 0x11342f248518c82)) (q (w 0x13fc006486b8b66 0x7f433d488589ea 0x22d64e18262913b 0x165c0f48401136d) (w 0x21da45cc5390a76 0x179a45ec86d0706 0xe1434e48c18b8e 0xe1624b849b08ce))) (q (q (w 0x2316477857711b1 0x232641b82f1110d 0x233648e857711d1 0xd62467c0cd0945) (w 0x2d1409448d78e6a 0x118c2308a0e929f 0x2d2e54784829693 0x2d3e2708b4d820a)) (q (w 0x27544cb89ed04c5 0x19ec0fa89cc93db 0x69450841f58cfa 0x8d40f149cd833e) (w 0x14c053423b8476 0x2d460be8b450396 0x128a5a9c0d10d39 0x68c5934b558c22)))) (q (q (q (w 0x2d6612b8b0a96af 0x9de08182770391 0x2d6e0bb81750389 0x96423980e90171) (w 0x9da05cc0bb021e 0x3fa074c6eb0d96 0x154352427781a2 0x2d7613b810500b2)) (q (w 0x20ba5afc28b112d 0x3fa5b0c3030612 0x14143fa4b63819e 0x2d9e2fc827a96cb) (w 0x1b044cb894908fa 0x2da606b80ff0d86 0xd025b5c65f0cf5 0x10440404b6d8112))) (q (q (w 0x2dc606b810296df 0x14dc29c818706b1 0x1fcc0ae881096e7 0x9cc016837496eb) (w 0x123c30984a7081e 0x31433d867d0916 0x1e3a5bbc46b0c52 0x68c2ab4b79818e)) (q (w 0x2df6062848a96f7 0x2dfe28685070fe9 0x24006800f0f1d 0x9f407c81c69703) (w 0x1c6c0bb817902ea 0xd3c1dc40f98dd6 0x1a40534b8380ca 0x19c5914b8580ee)))))))) (q (q (q (q (q (q (q (w 0x2e261848334970f 0x544545828b101d 0x15406a81029717 0x5ec29c885a971b) (w 0x36c5a94b8f82ea 0x2e46078883096a7 0x1e425c9c0d704f5 0x75c3934b958112)) (q (w 0x24925cbc29d05ee 0x2e661bd839b060a 0xdd25cdc2ef0669 0x4a42478411004e) (w 0x122a5cec62f018a 0x2e860628b9f894e 0x11ac3178811113e 0x2e145c388d29747))) (q (q (w 0x25863178960974b 0x2e9e19e833908f5 0x115c5c28b870f21 0x20a442488070172) (w 0x9cc12a82969753 0x40c01a81c69757 0x2eb637586cb00aa 0x2ea25d7c5b905f9)) (q (w 0x4f40a8814902ae 0x2ec60af8b889753 0x8cc2d787550df5 0x16ba5d9c1e907f6) (w 0x71a5dac6ed0f52 0x165c5da4bb780b2 0xb6c5bb8838976b 0x16e417d83349773)))) (q (q (q (w 0x167c16d8bb905f7 0x8cc35086f89777 0x1d6637687588df3 0xcfc5b94bbd8872) (w 0x10e43ad87370dde 0x2f060f485ae977f 0x2f045df859b16e5 0x10e43ad87370eaa)) (q (w 0x2f0e18887ba977f 0x1c6c08181bb04f9 0x1640824bc58d96 0x34406d869b178f) (w 0x2e3c5b985f7178a 0xf6c39b87551782 0x1b2c21c8bbf0eb6 0x1cde3e489370fa2))) (q (q (w 0x1d5619d833914b5 0x155a5b9c59b0a71 0x2e244174bbf8bee 0x9fa5e4c2d90516) (w 0x9e25e5c207040a 0x5d40e34bcd840e 0xd543544bcf82ee 0x58c5c44bd18b52)) (q (w 0x169c2e385e897a7 0xcfc2aa8537118e 0x1f2449b833b0672 0x20c22aac7c713ce) (w 0xdc2ab4bd58a1e 0x2f660df810497af 0x8145934bdb8a72 0x36c5e24bdd8416))))) (q (q (q (q (w 0x1be437d824d0d36 0x1e643e64bdf8466 0x2f8629586470a72 0x11f424183551691) (w 0xb644144be3974e 0xd45eb4be585b6 0x191c52787d0806b 0x191a5ebc05f149f)) (q (w 0x1f3c3234be78f92 0x1b2c3e84be98d92 0x2e2a5f5c6470206 0x2f6a5c5c13d1792) (w 0x1e245ee851d1766 0x1f3c365893713ce 0x191c3e887c90f8e 0x143c4ca4bdb8a56))) (q (q (w 0x89c5ea8b8b17b6 0x89c5ea8b8b17ae 0x21245dc8808932b 0x2e2e5f283350612) (w 0x40423e81bb1581 0x22c44f08a8a9583 0x2e2e0a8813d1716 0x7940da8bcd0465)) (q (w 0x1bf43d68bc10a72 0x17d41ab83550d3a 0x34423e84830bf2 0x2e2c5d38ac101b6) (w 0x1c6c113815701f2 0x2ecc29c40f98d96 0x2f145e581bf0bee 0x6d6365871b0206)))) (q (q (q (w 0x17d41fb8bc10a71 0x41423e8483037e 0x2b0628788488dfb 0x2e9c5ae87b10df9) (w 0x1f2449b89970d96 0xd625aec6470fa2 0xfec5e04b8b87ee 0x1cf45c5853d1773)) (q (w 0x2e2e34e86a50f5a 0x2e2c1eb83d30e6d 0x24dc0328059037e 0x2d7452786470f92) (w 0x3e40da80d101b6 0x1f443e48937132e 0x6d634786890c8e 0xf4e0e88bb3171d))) (q (q (w 0x24dc344868f036a 0x2eba0dac6470f92 0x171c2f543d78b3e 0x2d7629585368e6f) (w 0x6d45c7c05f0209 0x24dc3c480f90a3a 0x1f243e786cb132e 0x1a3c4ca86470fa2)) (q (w 0x1a743d640f98d12 0x2e3407f86fd019e 0x265c49b8ba7178e 0x2e2c19f8538836b) (w 0x33c0328059037e 0x1bf65c680ff020a 0x1bf23d6c065038d 0x2f645db49959766)))))) (q (q (q (q (q (w 0x9ca5c5c7a90d2e 0x22c4456862905a6 0x1bf25d7c2550516 0x4c40678b8b1772) (w 0x82c10282090aaa 0xf4c0da8995040e 0x1e245c6851d085a 0x1b2c37586d9126e)) (q (w 0x191c3e887c90f9e 0x10e20dac149044e 0x2ad21e9c3d907aa 0xa2c45885cf0626) (w 0x25fc44043d5975e 0x272c4d045559132 0x9ac13888b1115a 0x9c612a82890516))) (q (q (w 0x1bf637387cd0c8d 0x5245274995838e 0x213a0dac1b500be 0x6d407c49cb8516) (w 0x14f207cc68f0d12 0x2e7a0dac3ff080a 0xbec33e440588d6 0x14f6309867a85f7)) (q (w 0xb6c4f24b9f84e6 0x1bdc3d84baf8a6e 0x22aa5d9c5971782 0x3e25dbc92b12fe) (w 0x2e8c4504bb98a32 0x13545e2c28b1747 0xa2c5ea4bcb89a2 0x196c136867a979b)))) (q (q (q (w 0xf5414588b10c52 0x4c21eac5550c86 0x2e7a104c2070412 0x6fc5274b9f8c52) (w 0x2f6631788f8837f 0x2f1626e84e51789 0x23e4202c62f0809 0x2fa407f4bdb91d2)) (q (w 0x2f2c5e283de97db 0x265403280590d4a 0x2f345c680cf176e 0x227c22b80a0978b) (w 0x19402f828b0fe6 0x290c37e81c700a6 0x66c1138bc5082e 0x4ac32183d504e2))) (q (q (w 0x2fa42aa80cd179a 0x6fc5f683d5168a 0xf5636580fe84e3 0x81c17b81cf17bd) (w 0x2f0429c85f704f2 0x6ec0018b8b0e4e 0x35c527805900be 0x24dc0da83d501a2)) (q (w 0x1c6c36586eb175a 0x9c432387d10f92 0x3e45db8bb9037e 0x218c4bf884e81f3) (w 0x23544bf889a836b 0x157a07cc1b501f2 0x6ee2e385870736 0x3e20dfc52b0069))))) (q (q (q (q (w 0x1941db40f98d1e 0xf562cb8b7284e3 0x1c9e317846b1741 0xd02521c42f076d) (w 0x1c9c4044b73805a 0x412393c8371072 0x10144434b8b80ca 0x10dc1dc44059112)) (q (w 0x3e634480f89743 0x278c5d6c1ab0511 0x19ec0fe853105a6 0x18a432d86770c36) (w 0x1545564bb984aa 0x2b6056847c955b 0x24007800d0ef9 0x2ad42138505178b))) (q (q (w 0x26842db85b905fa 0x247431482db0c76 0x229c5e5c9190d12 0x72a07cc0f90d1e) (w 0x9f25e6c18700b2 0x161c1e44bdf836e 0x24945cc845717df 0x10125ccc8e9100e)) (q (w 0x10164078889018a 0x3fa5ecc62917b1 0x2de44504bf18d92 0x2fce063879096f3) (w 0x22b45dc4bf591f2 0x2de424f848a9773 0x11ac5dc80f301d6 0x190c5ec88b11142)))) (q (q (q (w 0xb9c5bb4b798516 0x2dde45888a11022 0x4145dcca970395 0x2fe63a487ce97ef) (w 0x1a242aa868916f1 0x5a45ce4b798d1e 0x11ac24584a70fee 0x171c2b24bfb85b2)) (q (w 0x2243c54bfd8c76 0x3145fd4bff8172 0x9045dd867c97f7 0x57c5fd87f911f2) (w 0x2f6407f80d70e4e 0x2341a04bbb97ca 0x121c2dc865d017e 0x19ec4b0899f0916))) (q (q (w 0x115c120846b0cfa 0x1fac40c8829094e 0x2f945dd8825102e 0x14c032805f1746) (w 0x20c2046cbd9020a 0x3fc00680d70a0e 0x122c24380bf0682 0x22b42538961133e)) (q (w 0x2e2c44f482588d6 0x1a743a88417104a 0x2ab444d88ab1142 0x25ec5ed482597b2) (w 0x23a25edcbd91777 0x58c5914c0192e6 0x2fd442484570482 0x30044b98b23900e))))))) (q (q (q (q (q (q (w 0x2fd65ed80bf17b2 0x2c8e16d8b2311d1 0x2fc07f80d717ea 0x191c3e886cb17b6) (w 0xcfc5d788d497b7 0x25ec47c4baf8672 0x2f6a601cbd917eb 0x300c029806500be)) (q (w 0x191c3e886cb104a 0x13542728277020a 0x2d6c5e68689011a 0x191c3e886cb0dd6) (w 0x23634780f916f2 0x135640889e11161 0x72a272c4e109be 0xa2c2aa48258dfa))) (q (q (w 0x137c34784e50aab 0x22c3c844e5811a 0x24b412b825903c6 0x35c04488488117) (w 0x9cc05d80ff0f22 0x29405380790116 0x115c1208b8516a2 0x2f94414880702d2)) (q (w 0x78a045c05f00a6 0x25cc0454b51846e 0x1bac3658be51802 0x22e03286470fa2) (w 0x4325bcc0b91729 0x35c09681310542 0x2940418b791092 0x5a422b8241170a)))) (q (q (q (w 0x18a441488e9100e 0x14c032805f0116 0x9dc00186cd0db2 0x2ab45e386eb16b6) (w 0x41432387d10d96 0x1b2c49b84d5175e 0x139432387d10f92 0x23426f84e109a2)) (q (w 0x292045c0f90d1e 0x115c1208b8517fe 0x2fec3fc808d91b2 0x29405f8b6c821b) (w 0x11ac4b0848b090e 0x206425384570482 0x43608688170fd6 0x18bc3fc808d1031))) (q (q (w 0x194393808d821a 0x1a43c5410d80a6 0x2e43fc88d900ce 0x2fc008412d97f6) (w 0x1a4033846b0916 0x205c3f58819094e 0x161c4cd412d825a 0x180431788d911e2)) (q (w 0x10140d1812d0bfa 0x66c393828b011a 0x11ac062848e811b 0xa864a78baa825b) (w 0x262c052821503e9 0x224077806708ae 0xb9c15080c10f1e 0x22c444f80b90c52))))) (q (q (q (q (w 0x2a2c45688310fe6 0x55c0a48159027a 0x20dc12082fa81df 0xa8647488e50fee) (w 0x55c40382411751 0x22e28c808a85f7 0xa22202c68916ed 0x22b45c044d581e2)) (q (w 0x13944d288a089cb 0x1a24458850b0a0a 0x1a245ec46cd8d1e 0x25cc4e087908db3) (w 0x1a2418d85548e4f 0x30042538726929f 0x33406b8b2308d6 0x191c3e886cb01fe))) (q (q (w 0x31c029805f129e 0x293c3448bbb017e 0x1c9c3448bf48e4f 0x253e0328a4e8e4f) (w 0x1b3636c86cd0e4e 0x1b661fb83fb0d51 0x278c5ea8b691101 0xb4c2e78ab505de)) (q (w 0x18ec32d867b05ca 0x1a3c34488ad1162 0x22c2393c6cd0116 0x18a44c5c68f0d12) (w 0x25ec5cc47278e4e 0x106c20c83490aa2 0x11f45f184830bea 0x265c4f387890a3a)))) (q (q (q (w 0x6d43e487c70f9e 0x14c5e3831b176e 0x414323805f00aa 0x35c2aa41b597d2) (w 0x18a45608bed0636 0x1b340458689036a 0xd3c5a641b58e4e 0x22c36681b500ca)) (q (w 0x155637e81c8836b 0x2365d1810d011a 0x4360a881590809 0x2e72202c2410fe1) (w 0x25cc47c882908d6 0x4343448bd917ca 0x4f407c808d075a 0x55c0a4815902a2))) (q (q (w 0x1a24077408d836a 0x10bc01c8a0e81df 0xed423084630db2 0x1d240e4847b1706) (w 0x1f243e786eb132e 0x4361a780650fa2 0x19441281870c8e 0x226c42788ab01de)) (q (w 0x25f417d40ef82b2 0x4f43448be50542 0x3bc0ab814902a2 0x2e9c2cb810c81df) (w 0xd3c3e489970d52 0x20940ba81870c8e 0x6d404680ef00ca 0x9f2045c08b01f2)))))) (q (q (q (q (q (w 0x1e8c3e6408d81ae 0x3e6007834281df 0x22c086c68f114d 0x1c0c3d785ac836b) (w 0x22c5e581b48543 0x22c2bc810c8117 0x22e04585791796 0x1bd2086c5cf05a5)) (q (w 0x15820dac229045a 0x206a17dc5cb0356 0x137c270890713c2 0x22c34788a28d9b) (w 0x2400687aa8db3 0x241a393c903001e 0x22c36c868912fe 0x1b660ae8ba48117))) (q (q (w 0x22ba08fc0c1023d 0x128a3c4c08b0d1a 0x266e321839d01e6 0x11244e0c35f078d) (w 0x128c282803f0fea 0xe74235863b0a16 0x2db60d285569647 0x278c55a810d12e5)) (q (w 0x25b44978929130e 0x66c0e3410d8c86 0x11ea5bbc6eb0512 0xd3c47b4b7988c2) (w 0x1e2408682969703 0x2a0a086c08b120a 0x7223c4c3b901ae 0x248c0d18b570f3e)))) (q (q (q (w 0xee25cac5c30b8e 0x40c21b86c70e8e 0x211c0b480d7100a 0x4b45d88b9d0692) (w 0x209c317846b05b2 0x239c26f84e711ee 0x14e42f78674825b 0x24dc0f481e503ce)) (q (w 0x42c3774b998fb2 0x8cc17986fb025e 0x10bc2198b990df2 0x1e1c104851d086e) (w 0x1b0c36086c50daa 0x211a085c0d70206 0x4b4085812f8a1e 0x23444938861044e))) (q (q (w 0x19448d857b0636 0x42e145889711ce 0x8f411b82fd165d 0x121c5c083b48413) (w 0x12742ff861106f6 0x103c17e8687162a 0x141428587f50b76 0x68c21689230bd2)) (q (w 0x1e1c0e4851d0336 0x1b1c36286e70e8e 0x18ec2bd8b950412 0x35c09746c59252) (w 0x4b43628103025f 0x24a40858b950412 0x239c032891b0af6 0x42e14588970c76))))) (q (q (q (q (w 0x42c497896d12f5 0x42e086808b120a 0x71a096c3530769 0x14ac0d1853b1502) (w 0x1bee5c588e68d8b 0x71a3c3c5b90cf9 0x2a3413f496d8346 0x9040b18334951b)) (q (w 0x2d5c20e8556965f 0x2e060d1852b0ade 0x93412782f51421 0x284606b808d04fe) (w 0x2e562c385c71451 0x6040e281e90a71 0x1c6c37589371422 0x17ea508c7a70f42))) (q (q (w 0x194c2698109098e 0x1bbc497824f08d2 0x17a439f85b70d36 0x155c5c085c3071e) (w 0x249c4308a1116ae 0x68c29583f511a2 0x2e5449181098ade 0x15402f88050482)) (q (w 0x131e22483ad00b2 0x2e662e382091729 0x424042838b0075 0x7240e38227030e) (w 0x2e043d387a50dd6 0x298201dc1a301ae 0x93417a85c50302 0x23413f8b57038e)))) (q (q (q (w 0x1b1c4a489e70dce 0x2160d180d70d82 0x248c081856f0076 0x35c22484c71732) (w 0x143c28588470fea 0x18ec14588970a0a 0x246c494892710c2 0xeb4086808b120a)) (q (w 0x87c0f1403b8216 0x183c32f85630abe 0x42633e867b0b72 0xf32085c42d0a39) (w 0x1fd2086c5870736 0x1aa1c5c43f0892 0x29c0448137023e 0x2dfc03d84510146))) (q (q (w 0x2e9208fc24105b2 0x2e4120811f08ae 0x209c4578847100a 0x5440ac814902ae) (w 0x22c482803b027a 0x22e32f86788077 0x1b2439f82770d35 0x155c5c08719071e)) (q (w 0x14ac0d18a1104fe 0x29042b4858511c2 0x238c429805500b2 0x2e606b80651166) (w 0x2da427089c914c9 0x236434688e90cb6 0x221c56988c90172 0xec146850f00ca))))))))) (q (q (q (q (q (q (q (q (w 0x2e6032889f11be 0x23e208fc68d11d1 0x2c0408241378d1a 0x131e2d386a884ef) (w 0x78c16985b90cf1 0x1cfe34688988d53 0x2e345b18bc70d39 0x298614688809423)) (q (w 0x1cfa532c6830c35 0x1234134861b0cb6 0x1cfe0068b7284d3 0x2262569c00906e9) (w 0x122c136868d1342 0x14c41348ad3081e 0x14142858a410b0a 0x11ac25488950c6a))) (q (q (w 0x2262134c8810c46 0x2d3c407868d13c2 0x2204134888914c6 0x9a605c803b051a) (w 0x1b82580c99708fd 0x27f4192469f8d3e 0x2f3c540853a93fb 0x1392540c17502f6)) (q (w 0x275c084865d0742 0x137c45882e71392 0x161445686350c46 0x2dce287883896c7) (w 0x121a56dc31d15b5 0x2dcc5bfc46b0952 0x188c56d8a8d01ae 0x290446c4adb8692)))) (q (q (q (w 0x2b6e56d85690af6 0x122a5c6c50f1191 0x233a5d1c46b0952 0x1b2452d810306f6) (w 0x72407486e90e96 0x2dcc2bd846b0952 0x18d4178831d171a 0x143c41b40e984ea)) (q (w 0x128c1bd86ab063b 0x35c5b9846b0952 0x2b6c0748a8d019a 0x20fa074c03b0c6a) (w 0x1d2e17886ab8a1e 0x1d2c54680d70d55 0x29cc5fe40e981d2 0x18d447888cf8b0a))) (q (q (w 0x196c4fc848a94e7 0x161449089250a62 0x29cc23584a91482 0x3a40cd81a30d1a) (w 0x3a601d86350c46 0x22a44f38b810109 0x290408185850d82 0x22ac4278bd501ae)) (q (w 0x229c44f88a10af6 0x9a405c803b01d2 0x27e61788a3c81d3 0x71a51ec50f1065) (w 0x145c5a64a738dce 0x1b1c3a38adb8772 0xc741a7857b020a 0x18d446788e0971b))))) (q (q (q (q (w 0xd3c2bd8ada974b 0x66c0d18747174a 0x35c0818a8d0d8e 0x2b6e3118b8d05e2) (w 0x66c0d188cf1229 0x143c41f80d7151a 0x18d43118adb0e96 0x131c2f2474b8076)) (q (w 0x22a42c285c716c6 0xee420c842d010a 0x1b0c3638747076a 0x213c5ea80d70206) (w 0x2d3c408857b1156 0x131e17389d6810b 0x229c44f8a2b0109 0xec13480e90e96))) (q (q (w 0x1b2407d40858172 0x3a654b81028173 0x8f45a842698392 0x233e56486c08e97) (w 0x21601d82910109 0x2f5254bc4df1131 0xa44564c14902b2 0x3e2042c03b010a)) (q (w 0xd0a07cc395073a 0xd8c1e74395817e 0xde41e54adb8896 0x87c0d74b5193a2) (w 0x2b6a5b1c5630abe 0x168c2984adb80d2 0xf3401083c48a63 0x2e961bc83c4971b)))) (q (q (q (w 0x203a5d4c0bf0919 0x2c0a5d5c4e11392 0x16443274b038566 0x12bc31a8623175f) (w 0x21601d8085176f 0x10cc26086bd010d 0xedc2898437085e 0x1594098837b0846)) (q (w 0x1b543a388ff0b8e 0x66c0d1819d0342 0x40c54686c10d8e 0x145441d80d705e2) (w 0x1940ac89011176 0xc3c34340878c62 0x8fc11c8a4b03c6 0x1af62e68a448983))) (q (q (w 0x241a5ddc5cf0d0d 0x2f660428bcb8d1a 0x144428489a50e4d 0xa34445808717b2) (w 0x23f446d857b1146 0x21428a84b90076 0xec31886230c9e 0x8e404780a2810f)) (q (w 0x173c18b868697b3 0x2145e588a297b7 0x26842ec86869797 0x2f6c35482d3061e) (w 0x222c0d189f91076 0x23fc5e5865b051a 0x56448186230b0a 0x236c043863100ca)))))) (q (q (q (q (q (w 0x21e01d80851146 0xec042828d1115 0x130626085ea97c7 0x18665a2861904e5) (w 0x122a5a2c6310c9d 0x182c5fac67b04da 0x12d45fdc64f0c0e 0xb4c33d4bfd8c46)) (q (w 0x188c1778ab50b9e 0x25f25ffc65b1206 0x2da441d8bdb05a6 0x12d447586cd17fe) (w 0x188c318864f0cb6 0x228c0ac89030076 0x2f2c5f18087010a 0x21601d80870b22))) (q (q (w 0x71a043c0d71075 0xa4404246cd8e26 0x1845d047138076 0xd342d485369743) (w 0x2f8e20783749797 0x106e20d84190aa1 0x28a5ffc7b50b89 0x2082600c0a50036)) (q (w 0x18ec0dd4c038a56 0x1f2e06b87ca8377 0x18c42af82cb0ac1 0x108c25083a68597) (w 0x2d40894c05809a 0x29400d8080980f 0x108c1d5401b8146 0x302631e8ab48103)))) (q (q (q (w 0x1894605c5b10ced 0x17bc2fa8480981b 0x17be2f886748903 0x303e31c85c70411) (w 0x17b2588c0411621 0x100c08d4c118b66 0x87c2ae81b09827 0x2864038455d809e)) (q (w 0x305621183a89433 0x24d260bc5b11341 0x1cd41ad4c1981ca 0x1e4053435b8d2e) (w 0x3076236848e9837 0x150a57ccaf91261 0x158260fc5b50322 0x150a506c55f141a))) (q (q (w 0x14bc3ee4c218a5e 0x11ac2514c238b02 0x309e1a78482984b 0x2832614c2e112e5) (w 0x30ae31985810a5e 0xe1406980dd0d49 0x1542616c75107be 0x121a617c49b131a)) (q (w 0xd942434c3188d6 0x12944e24c338962 0x30d610a81b0938b 0x309261bc4530bd9) (w 0x286c23f4c3981e6 0x4cc09a81209437 0x5dc0bc82788267 0x30ee06f8498826b))))) (q (q (q (q (w 0x186a61ec9490f8d 0x1c3a61fc61f0a5e 0x310e1318c4197e2 0x3116243802b0915) (w 0x163c3274c478c42 0x2d3e0a88b4e9893 0x5442708b4b01fd 0x2e9e26f8ba69697)) (q (w 0x30ea625c4e10905 0x11fa626c33d0676 0x265c627c339067a 0x314645b8c4d0ede) (w 0x191a629c9d904c5 0x315e49f8c558f8e 0x316606183670911 0x157a62dc2b304c5))) (q (q (w 0x18e462ec5d3072e 0x318634788be98bf 0x1f24631c57d0c8d 0x3c004833698cb) (w 0x2c3e3128b0e98cf 0x2f9a5fccbf90c8d 0x7ec0ca4c69926e 0x171c2a888c698d7)) (q (w 0xb8433e4c6d8b86 0xcfc19d8b7a98df 0x31ce170867a98e3 0x123229fc53f091d) (w 0x24fc61d4c7586ca 0x31e63138c2898ef 0x12ac2db8b8d1749 0x28f25d2cc3708a6)))) (q (q (q (w 0x2d2c1644a3d81ae 0x196632c871d147a 0x196c63dc2df0cf1 0x253263ec5bf0c4a) (w 0x31fe178814701ae 0x285a640c5b70ced 0x1e72641c33f0672 0x18744b942ed85da)) (q (w 0x321e32d8bda990b 0x1e72644c9811899 0x32361328c8b8d62 0x128a647c95101fd) (w 0x187433d4c918846 0x32562c88b449927 0x325e3de870704c5 0xcf419d81511539))) (q (q (w 0x12cc2454a9d81be 0x15d46384c998c3a 0x1d8449f8c4c9937 0x170c2a84ba7974e) (w 0x18cc2c2864e993b 0x28262c08a08993f 0x12cc45d8c89116d 0x322619c833d095a)) (q (w 0x19441778c6d0d0d 0x1c6c3a787a304f6 0xcec3ba876f0ee2 0x15a4318833f067a) (w 0xcf419d80df1876 0x2e8e3108ba298db 0x320c646c1851919 0x32862c5864e9907))))))) (q (q (q (q (q (q (w 0x279c6388585118d 0x328e1da874318e3 0x187c461856f1905 0x3296257864e9907) (w 0x128c21084710019 0x18d425783cd13a2 0x157a1e6c0410096 0x12b432744718b8e)) (q (w 0x12c25149d18c6a 0x187c5888b50994f 0xe7c32786010c42 0x2d4631980050b12) (w 0x25ca628cc511175 0x171c1654ca985ce 0x32b62e38c2a9957 0x150a5fdc61d17f5))) (q (q (w 0x32c633c8caf84d6 0x18845d3cba7116d 0x16444c14cb3968a 0x31d63158c74996b) (w 0x11ac2538627133d 0x32e61628262996f 0x204a65dc5dd0669 0xce406f8b4b1852)) (q (w 0x19f25a5c68911aa 0x12c46284b17962e 0x3192614c8830956 0x313c45b4c51932e) (w 0x24fc3e38c6298cb 0x129445d8c3b197b 0x32fe459833d0676 0x220c65f8c5118c9)))) (q (q (q (w 0x302a614cc291166 0x15e43234c0b8cb6 0x32fe237848a98a3 0x22a633c00d18cd) (w 0x232c6334cc18b62 0x330e10b85e898cf 0x11fa662c46f18e9 0x331e19c833d18a6)) (q (w 0x20cc62680e5191d 0x4f427d85031176 0x13fc633844d0a4e 0x30a64418c2909ea) (w 0x19da647c3970789 0x102c664c4870c22 0x3192665c6270812 0x1dbc32789970c42))) (q (q (w 0x13ec45d8c4d18da 0x30a446882470c62 0x2b144594c6d9106 0x333e09e80fe999b) (w 0x37c3ba86cb0a4e 0x15a46384cd1989a 0x1b042c88ccc98e3 0x20cc06b814718e2)) (q (w 0x22ec31a84fd0c9e 0x188c148889b19a2 0x23444418c6d10d2 0x13d463348339852) (w 0x20cc22688330842 0x20cc64488829067 0x158a419cc2911a2 0xe6c31a8b63079a))))) (q (q (q (q (w 0x320c46343cd8b12 0x232c3278601079a 0x91c25786350b22 0x2ede4418bb710d2) (w 0x22fc44184b5174d 0x2e9e5db88bb1066 0x265c65a84b518c9 0x2edc45d8c4d0ede)) (q (w 0x2e9c6594c299106 0x22fc4418c2911aa 0x2edc45d85911066 0x2ede03d80a6974f) (w 0x32b44614c2988a2 0x1e8c64d8755118e 0x220c62687710e8e 0x20cc45f8ba71166))) (q (q (w 0x1dc654781008eab 0x290445b8a3d189e 0x22cc03287551176 0x328a3aac883174e) (w 0xcec03287550ad2 0x2e9c45988830672 0x7ac32c88ba8eab 0x1ef44d78c4d053e)) (q (w 0x331c34786b1127e 0x91c627876b0ec2 0xf6c19f8339067a 0x20cc45f88830d12) (w 0x1c4a14fc75511a2 0x18a45a582db182e 0x1a2446a829f10d2 0x234441988bf1106)))) (q (q (q (w 0x20cc630429f8eaa 0x226a1edc75511a2 0x17aa14fc3db053e 0x27bc45b43db887e) (w 0x28f407f429f853e 0x2a7438788bb0d92 0x204c123815104c6 0xacc16d82e110d2)) (q (w 0x22fc44188d5053e 0x22fc344889b1066 0x1a3c3aa88d11066 0x1d544688833117e) (w 0x19661b28c30853f 0x18542a38c6b0a81 0x190c14446038c06 0x204e3128c0a8eab))) (q (q (w 0x121a419c2110b89 0x170c55a48838c4e 0x28f60fc8194918f 0xa22547c5b50a85) (w 0xde254ec63d062a 0x2d2e1e28b8d081e 0x1af61f084410d79 0x16c45878b3b0bcd)) (q (w 0x2e364a9827c9677 0x34004800f0f15 0xc3c5ac4ba791ea 0x78c52582d116b3) (w 0x482605c23f0472 0x18e42af4c1780f6 0xe0c0db83b49863 0x19043ca4c4d965a)))))) (q (q (q (q (q (w 0x159631c85648f2b 0x12cc4c24c618b8e 0x26cc32f8762930b 0x157c2a1821f0cee) (w 0x18742978ae90b62 0x6523b1c5850c66 0x1f740fb8ae9805a 0x26cc33b860f0a86)) (q (w 0xb9c4084c658b62 0x10f4223800c98cf 0x30264f18c0898db 0x37c638c95304f5) (w 0x78a641c93f1292 0x19ec33b81fd0546 0x326e09f80fe9913 0x19623ebc7d704c5))) (q (q (w 0x18044cf46598c56 0xb5c13e4ca38c2a 0x1dcc49a42d781be 0x255c0728cb38e32) (w 0x33363468858998f 0x33460328383155d 0x214a669c6c90209 0x5dc3d64cd58b22)) (q (w 0x1a2c42747ad82ea 0x3366344885899af 0x5ec0ba834f0a75 0x3376345886099b7) (w 0xf3a66bccd710c5 0x1bf43d64cdf88ae 0x2bee0d58afa8dfb 0x3022670c0cd17d9)))) (q (q (q (w 0x217c34588630b9e 0x2184145884f03b2 0x171c58c4ce3851a 0x335a672c859181e) (w 0x218442f82af05a6 0x1dda66bcce3051a 0x1dde442800f0012 0x2184345897d10c5)) (q (w 0x272e4e58cd7051a 0x315266bc5b71341 0x30f413e4c559292 0x5e40bb8ce38c8e) (w 0x33a622c852699cf 0x13ec13e80df10ad 0x215a675c17902ee 0x53c2a58ced89f6))) (q (q (w 0x1b2432d89c91016 0x272c4268ceb0e32 0x215c27e882a99d7 0x213467380df01ae) (w 0x8dc61b4cef9396 0x197c2a1819103c6 0x217c2d886790c1e 0x33ac42782db0c52)) (q (w 0x33bc2be88530ad2 0x33c42bc885a99e3 0x37c13e4cef99de 0x33ce148884e99e3) (w 0x33ae677886119d6 0xb5a50eca1d092d 0x213c0ac817902ee 0x213467588590522))))) (q (q (q (q (w 0x18d46524cef9396 0x32963148cef10ae 0x154c31882ef118d 0x1b844a489e7026a) (w 0x214c2ba8065038e 0x5d40bb885d194a 0x231e4e5884d02f6 0x20aa652c191150d)) (q (w 0x1944fc8cf58a1e 0x5dc42b84af10a6 0x2164148884f02b2 0x193c4e5884d19d6) (w 0xb5c31488c70c66 0x5dc148884f02b2 0x21644e5884d02f2 0x19466a42d799d6))) (q (q (w 0xa442c58084918f 0x33ac42c82d719de 0xb5e06f8ce6810b 0x335616d8b0f0e25) (w 0x33ac42c868f109e 0x33d2673c08510c2 0x33be0bc8177011a 0x216a673c65b19cd)) (q (w 0x213c16d8b0f18a2 0x33ac42c865b0d1e 0x37c13e89490f8e 0x2134042886119ce) (w 0x2160bc81771396 0x171c673c6391569 0x4d6177813499d7 0xa4442784fb1999)))) (q (q (q (w 0xdca67ac08510c6 0x24d442a4cf7881e 0x1c643b98631130a 0x33d442b80df04fa) (w 0x5e40bb89cb109a 0x15a44638bce99f3 0x1c5c3738cf9118f 0x5e40bb80df04fa)) (q (w 0x33d442b89cb109a 0x5e40bb8cf099eb 0x214346886299f3 0x33ce6798cf510b2) (w 0x33724aec4df12b9 0x3376042886319e6 0x33d6679857d10c1 0x33ee67988610dfa))) (q (q (w 0x33f667d81bb10a5 0x2cc41a480531501 0x21642558453078a 0x14bc42d803b0af2) (w 0x214c1cd858719fa 0x33cc430849319f6 0x272c16b884c8077 0x33d416bccf310c2)) (q (w 0x33c2540c03b10ae 0x5e40bb87d10e36 0xec42b89cb109a 0x272e672885a8077) (w 0x218442f8c510d12 0x213c042886319e6 0xec540885319ba 0x2160a681048077)))))))) (q (q (q (q (q (q (q (w 0x2174540c5730c8d 0x2cc667988610076 0xe3c3a087010465 0x154c2ab805f083a) (w 0x1bac4f38b5b179e 0x5dc59887d10f8e 0x7440e6817b0002 0x21742b98cdd05ae)) (q (w 0x1bf467988610076 0x217467988610ae6 0x10941d340018076 0x18ac1b2848e8077) (w 0x4132884a839b 0x27540e8c17502f2 0x1bf60b6852685af 0xf6a380c4530962))) (q (q (w 0x12d45a243db8b9a 0x32b442e4b318c42 0x21725adc57510b6 0x15e434488531396) (w 0x2184323857d0ae6 0x32524e5c85f051e 0x231c4c24bcf896a 0x218431b868d10b2)) (q (w 0x21544e5884f0d16 0x231e16b87c90dc6 0x5dc4638cf11099 0xb5e16b871502f2) (w 0x217459689e919b5 0x162c2c2885310b6 0x231e2b481770b22 0x26bc4e5c98f19f1)))) (q (q (q (w 0x3376000884b02ea 0x11f2672c4b70c9d 0x1c3c3de87690cd2 0xb5c22f8aa90e0e) (w 0x4425817b02f2 0x1a3c4c9884e85af 0x218c606885a8cd3 0x1f2432385790ca2)) (q (w 0x1ef416b8aa913aa 0x4425817b02f2 0xacc4f2499388be 0x264e4c9886099e3) (w 0x212c4c987071551 0x336c42d49938002 0x26fc1304cf390a6 0x19ec64382d4937f))) (q (q (w 0x288406c880b1056 0x1b243b4865b01fe 0x213c0ac8aa90e1e 0x212c22f885f051e) (w 0x213431b861d0002 0x264c16b886319ba 0x41419181c29057 0x193c25b885300ca)) (q (w 0x1b24147884f118e 0x2aa4386870f0dce 0x213431b882b10b2 0x5dc4c9861d19ba) (w 0x218c000884b02ea 0x272c133482b85ae 0x18dc33d884d0566 0x212c0ba89850c0e))))) (q (q (q (q (w 0x20ac42a86270002 0x26fa463c2d710c6 0x212c0ba81790c0e 0x20ac42a86270002) (w 0x216a4c9c2d710c6 0x214c3d6857b18ca 0x1b9c4c9864f096a 0x33e438a871713aa)) (q (w 0x189c000828f109a 0xb5c431882b10aa 0x272e0328cd29327 0x1ba43d68ac716b5) (w 0x442581771396 0x12d40ac885300ca 0x215431386310c9e 0x216416b88631056))) (q (q (w 0x1ba64c9884f118e 0x267437148c78b16 0x1eb43cf8b2c9327 0x16442c2885310ba) (w 0x15a40bb88c710b6 0x27545f346e98dd2 0x272e2e78b36918f 0x217c32d8b3b161e)) (q (w 0x2d6e21085269677 0x16dc27a885f0eed 0x256c0fe8c09084e 0x1dde313885f12e6) (w 0x334e22984b10a4d 0x213257dc64115f5 0x1c1c4a48cf90eee 0x5e44b982b304c2)))) (q (q (q (w 0x20ac42a862702ea 0x442582d710c6 0x216c2b5885c8eef 0xc0c55a8b3b0b8e) (w 0x213442785690c7a 0x1f2467c868f0c8e 0x218c38389d51292 0x2164374886105ae)) (q (w 0x5e432d89bf0eee 0x20ac42a862702ea 0x442582d710c6 0x18043258caa85af) (w 0x1dde2c28caa8dd3 0x3334415c2d719d9 0x336a4dfc61d10c6 0x5645c54cab8af6))) (q (q (w 0x12b4257885910a6 0x33ca5c5c2d710ae 0x193c2b4858b0b22 0x1c3c3cc86c91716) (w 0xb5c42b86350e1a 0x44258aa9137e 0x14ec1d88556937f 0x279c3738799038e)) (q (w 0x5d40bb87070e1a 0x214c42e826502f6 0x162c2c8858510b6 0x5e4554ca410ad2) (w 0x2154000884b02ea 0x26fe16b8857137e 0x172c16681350669 0x89c42e880b1856)))))) (q (q (q (q (q (w 0x70c2ba813d02a2 0x1943d6885b020a 0x12bc42c88531956 0x215c42f8177095a) (w 0x1b9c383894905ae 0x1c3c364870d0f32 0x5d4147884d135e 0x442589bf109e)) (q (w 0x14c1bd83ca826b 0x14ec0e385570692 0x214c1e6885d0ade 0x180430f885b1956) (w 0x1b9c3cc81350c9e 0x26bc383870d13ce 0x217c0bb828f109a 0x215c31a817b02ea))) (q (q (w 0x212c4df884f05ae 0x15a43d641358002 0x214c655879d0dd6 0x4d42c5885b0b22) (w 0x4d45548854826b 0x4425817502f2 0xdca000c2d710ae 0x15ac3234135805a)) (q (w 0x213c42e8b3b10b6 0x20ac42c868f0cd2 0x21840e889d50f92 0x263c0e841758002) (w 0x215c0ba884d19de 0x11342f6417585ae 0x231c0e841778b6e 0x5d42b4800110c2)))) (q (q (q (w 0x5e617089d682eb 0x33620bac17510c5 0x443081751056 0x5d619f852c8003) (w 0x26820bdc33f07e5 0x129c32c41c38c3a 0xb5e2588ca283a3 0x2caa1f9c4b10fc1)) (q (w 0x15ac0df452d8ad6 0x19661208bd2837f 0x30ca334c6331419 0x189466047ad8c56) (w 0x202e3198c3e8fc3 0x305a415c6431871 0x15ac5f0484b82d6 0x1af61f686bc909b))) (q (q (w 0x2e62427c57b1705 0x129c59148538c72 0x215e30f8c6490ab 0x1b12354c6290d51) (w 0x1403746c58ade 0x15bc5ab406d80da 0x21662598bfa80df 0x2f42429c3e710a5)) (q (w 0x162c42b485b89d2 0x15cc2bc891490af 0x217e2958a1690bb 0x19f45cf86110a7d) (w 0x14fe06282e70cf6 0x65a39fc00f0e7d 0x18440fd848f005a 0xb9c4e48b9f0cfa))))) (q (q (q (q (w 0x22020cbc627018a 0x31a442f48619722 0x1dbc49848638ad6 0x191c4f687c8918f) (w 0x22d645a8646937f 0x2f74109869f0389 0x1a7e03781a30ade 0x264e0c282471325)) (q (w 0xd6432984630ea5 0xec42008bc10d46 0x14ec29c88b9002a 0x71401987110f3a) (w 0x1cec3d48993038e 0x9d414f86f50d42 0x68c2b785571702 0x614123869f0a56))) (q (q (w 0x1a7e000806f0b32 0x11a632b84690ea5 0x19541ac8b490ea5 0x10043a88bb50e72) (w 0x118446b47398002 0x195c23487530d2e 0x10040f4869f0e72 0x1e7429d85390762)) (q (w 0x2e0413a829f0e22 0xcc0e2806f0b32 0x68c2b78557038e 0x992234c0010a56) (w 0x284c23d46578316 0x69402a81c688f7 0xd6e000835a8e73 0x16e439dc23f0bd9)))) (q (q (q (w 0x22e606f89748ea7 0x8e43f948d79102 0x3fc2e881570bd6 0x13942dc843f03c6) (w 0xb9c32e865f0cfa 0x138440889c9098e 0x1dd436588ad11ae 0x37c25b88a5126a)) (q (w 0x228c2c8828d1102 0x19141d68971095e 0x264e32e89c891af 0x120c1c383f91691) (w 0x1da42ab884f154e 0x1e4c3cd89e70e92 0x68c3628537030e 0x169c44d88ab0a56))) (q (q (w 0x229c2bd8a2b0cfa 0xfe6000889f00ca 0x158420f83a314e9 0x235c1fc88a90212) (w 0x105c30e88ad0c9e 0xa3444085d11366 0x16441fc88a88747 0xa3444083a30b0a)) (q (w 0x78c45089b3082e 0x184432f81970b72 0x26cc33e86070c1e 0x139417388ad1392) (w 0x1eba1d1c4c71326 0x313429d43f98eae 0x1d9c4f387470f32 0x14ac22f8a510ec2))))))) (q (q (q (q (q (q (w 0x1a8412885fa898f 0x194416986970406 0x2d2433b867d0f52 0x61c0c085a70b5e) (w 0x14dc1fd8419070e 0x1e644278a5b0a76 0x309c3b387690e8e 0x199c44d88ab115a)) (q (w 0x17ee000852b0c3a 0x1e6429b85a712b1 0x13f441846c58a56 0x194080888101ae) (w 0x2a9c22f88a3051a 0x229436287670d8e 0x228451585fb09c2 0x15a41d188110c3a))) (q (q (w 0x162c45385851152 0x19f22fdc591113e 0x9b41ba86c5881e 0x229464c8883018e) (w 0x228c23584a90e26 0x1ebe06f89468eaf 0x162c2fd875714c2 0x164444f85851152)) (q (w 0x172c16981088bf7 0x24fc5c6819b0aca 0xdec36086331292 0x251c49e81031152) (w 0x2a2c30e88ad00ca 0x37c42c88a50746 0xa344408a411146 0x24fc5c641098bf6)))) (q (q (q (w 0x2ff444f47579292 0x30ea084c5fb0212 0x1941c1810112a2 0x1154293485981be) (w 0x2a2c3f988a51327 0x1b2c07f813d029a 0x24d406f88110eea 0xe8c42c889f11ae)) (q (w 0xa3444080df08be 0x1d8a42cc1091142 0x24fc5538c3b06f6 0x40436186c1132e) (w 0x193c46b889f00ca 0x37c42c88a90c66 0x220430e88ad08be 0x17ec14681091142))) (q (q (w 0x183c1358b0e8ec7 0x2d3c1a487dd0a8a 0x1c4c44f85b100ca 0x274432788a511ae) (w 0x22843b188a30c6a 0xe8c408861d0212 0x34c24c41098bf6 0x17ee1c183a388ce)) (q (w 0x1d8e1328c8b0a75 0x3fc42cc9511269 0x81c536855291af 0xe0c2a84a0d8416) (w 0x2234037890a942f 0x29462958a169457 0x2f12530c0df0201 0x18f430d4a6d9232))))) (q (q (q (q (w 0x13d45364a758cb6 0x196c27f86770b6e 0x34c1c48a0e954f 0x283e0008935092a) (w 0xe52554c3830931 0x93c13e4395818e 0x7940c64b2381c6 0x2cee3ab87c69657)) (q (w 0x24d25abc0df18a2 0x54c4044b8398ae 0x52c3f541538fda 0x2bb20a5c1530286) (w 0x54e31c85670b42 0x34004800f0f85 0x12944414aed9006 0x2e3649b855a9717))) (q (q (w 0x2e463e887c90d62 0x36424b4b998c8e 0x2ed63a08390973f 0x123a5e2c24904c5) (w 0x40a5e8c6010c2a 0x1f6a5e9c0d9028e 0x44e647db8002 0x1a5e0008696939b)) (q (w 0x1a6a001c0010005 0x45a4469b8002 0x1a9600086a49693 0x1a8a34ec0010d39) (w 0x437a46a38002 0x1bde00086f68deb 0x1a82378c0010de1 0x435746a18002)))) (q (q (q (w 0x75e00081d68d5f 0x26da1c2c0010709 0x40da49b78002 0x1be600086f8836b) (w 0x2eca508c0011421 0x45cb4bb38002 0x2d4e0008b52972f 0x1f5a5f0c0011859)) (q (w 0x61447e40018002 0x9408981268faf 0x1b725fdc0070052 0x37c46b4bfd8d46) (w 0x2400687be982f 0x1792613c90f001e 0xf7a616c5b70892 0x5a419a4c338d4a))) (q (q (w 0x30fe2fb85529873 0x1c6c626c9e704fa 0x17b2632c7d10f8e 0x6141324c698b62) (w 0x272e4e58ab49917 0x14da302c6130c09 0x36446b4af795ee 0xbaa651c1471933)) (q (w 0x30ca0eec1d903ba 0x741e3434b8696 0x2c1a1b3c3670912 0x37c13d43c78336) (w 0x265c52a4b07848e 0x29563e887c90d62 0x167c2d084530bc9 0x150409a85429957)))))) (q (q (q (q (q (w 0x33062d1859f07ce 0x309a666c6891259 0x10c1d34cd98d12 0x33762bf856099b7) (w 0x2112676c1850395 0x263c1324c199832 0x28560d18a1499df 0x2a22679c59f0cf9)) (q (w 0xa445744a898346 0x187c2c587dd0a86 0x33d62d1859f03b6 0x167c2d286771999) (w 0xfc41f383ed184e 0xee40be8af4999b 0x1f3c37587490396 0x168c2cf8c630fa2))) (q (q (w 0x24a4031843715eb 0x33ee0a2810299f3 0x33e61b28cf911c9 0x33066608cab1999) (w 0x7240d28b4908fd 0x1f443e486eb132e 0x2bd43238431086a 0x23941b980630026)) (q (w 0x16541a48cc10b1a 0xfc41f68aed1196 0x2092218c8f507ce 0x16340be88e500c6) (w 0x10c42cac5410a92 0xfb457685a30b3e 0x1652218c3e707e2 0x2bb42d1859f044e)))) (q (q (q (w 0xf9c1f883ed0482 0x27d439445959252 0x225439384a51056 0xed40d1837b0706) (w 0x1f3c37587490392 0xfb41f386470fa2 0x243c472806307e2 0xd2467c836506e2)) (q (w 0x2bb411384310b2a 0xf9c1f883ed0482 0xfc667a89290ae6 0x17f42d085a50d0d) (w 0x4021f8c32907e2 0xfc448c44318d96 0x240c60c889487e3 0x1a1c31d863d0a06))) (q (q (w 0x1a1a2cac5a10b4a 0x68c5ab47298c62 0x18f44818895104b 0x1ca449486870c76) (w 0xfc42d285a10652 0x20ae0d181c887e3 0x149a176c2ed0a71 0x18e434348cb82de)) (q (w 0xca41f8892115eb 0x1d5a1f8c5a50b42 0x1c4c43d4c1981be 0x2ed63528bb49983) (w 0x159c144837b1541 0x187433b4aa18c82 0x1502666c59f0b4a 0x125a574c54315d2))))) (q (q (q (q (w 0x11642f240e381c6 0x1684334890f19eb 0x33d267cc5a30b3e 0x90c67ac59f0b42) (w 0x33f61f881df03b6 0x33f467fc68f121d 0x90c4568cf91252 0x33e60ef83f103b6)) (q (w 0x33f61f8868f1159 0x24a467e84fb121d 0x2a7267eccf90b0a 0x21ec1d38255009a) (w 0x21140cd81850ace 0x1945e981c90396 0x89c2d183ed0b42 0x1b2c320858711ca))) (q (q (w 0x240c32387d10dd6 0x15fc48c856919fa 0x33e42c28929115a 0xd3c23f4cfd87e2) (w 0x24b2681c45f1a03 0x140c4874d058d16 0x169457a868f0632 0x33f445681e10b42)) (q (w 0xfc467c85851252 0x189c33b4cf983be 0x24a267ec59f0b4a 0x2d9c61d4d078d1e) (w 0x2e2e2358b8a96cf 0x30ee313846b1889 0x34260f581ed0a71 0x117c3e3893f0929)))) (q (w 0x33f432388f51a17 0x240c1c184fb1206 0x32ac472857109f6 0x1a2c347892d121e) (w 0x33e449083f1115a 0x49401181229957 0x92412589cc8047 0x19fb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6247244621162532862840330510188548),(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(12,15975186632399147565061),(13,515044718053547161499015979150),(17,846764701413228677),(26,13208337187768711176199),(29,1076477972109123718),(54,13422952585),(55,1612349146651205687),(64,126458200121478),(66,153933574184968),(67,963857187447693335),(69,1139544861982556347),(70,1396146124410372127),(74,113260906021007),(86,1531274456545288211),(92,235847391821832),(113,1540278906819895315),(116,163279624388616),(119,3088743),(124,70730204196258027646017668),(126,3394583760613008392200),(132,1139547607808778304),(133,1585381974309830688),(134,8523368657784785150088),(143,1135017063770292289),(150,99135754586070623149162501),(151,1117010913141383191),(153,716158662549340300),(154,954875284611965093),(155,1135023660840157249),(165,711654512695975969),(169,8523413684433733386406),(186,222108194734179),(187,1139538264174731440),(188,139101979811997),(189,224307217989731),(198,10773348927599370608644),(203,1139536064345972893),(212,10847144912193109417990),(218,1819512527936503857),(221,127008761372873),(223,13208413748962577801223),(225,139104932954300),(230,1031441426750709908),(232,125908511531209),(235,1806001728584532012),(238,864795044384989340),(250,9335151508261589885102),(260,1108016365921902769),(285,1053948428160475281),(297,14905230450026009223186),(308,3837138961006569111560),(312,1477237857751474246),(315,23958126600),(335,1491011),(336,269902968788186869195566759980),(339,9298023808193998979227),(340,74357940935336641697374386),(342,9076897086833086128283),(343,1053948428361834670),(351,9298059818841827450941),(355,309521885896220999690804895773),(357,1121527164670107874),(358,1053948428361777309),(360,1053946228801650845),(361,1139539361270243502),(362,1139539361270186141),(363,1022440824767094985),(374,32644834507279760959520804),(381,9076843046387410460847),(382,128655814025388),(386,13208364209916567396422),(398,118210922348574),(411,80273342496835),(416,108311694327940),(417,109411205955716),(418,116008275722372),(419,124804368744580),(421,17614096571487847391846150224063021060),(428,11953868503918762827780),(429,247610980104290664207699984388),(430,11953940565911115702276),(435,7969952820925856006277),(441,954875284611965060),(442,1026932878649892996),(443,1026937276696404100),(444,1026937276964839556),(450,119998505561551667107905540),(453,1117012568382709880),(455,12027664488512367419398),(456,12027736546106405347334),(457,12027736550504854511622),(458,959376134184804486),(465,188022327394323),(467,963883583378350214),(468,1035941177416278150),(469,1035945575865442438),(483,9076870067985173766183),(486,75264266387692935362191542),(489,1513259508011958288),(490,1603340298196131876),(491,139104127295679),(493,127557242003632),(495,15053020595190753755202),(497,112709740839044),(500,113809252466820),(503,120406322233476),(504,15772164273),(505,1031448024021803144),(508,2990417),(514,869294795519344656),(525,13208337187768711651407),(536,29058318344),(564,7261835529744121302002566739296260),(568,1108013067185963206),(571,981902380739747986),(573,257519336601526065335468851208),(576,37782916805584029322084412),(580,118761551593620),(584,1139540462594072724),(608,74357719610448650104463505),(610,12986944727088527310875),(611,257522661737870855769774694468),(618,74356870862035935812698271),(626,981897982156210240),(662,13208413748962578186278),(664,15436906723),(670,139104597016755),(671,9335151505514488570013),(674,1062977070777794724),(677,153937466810400),(682,544992732738011144),(685,13135468948547038912565),(686,16040648871),(690,1071984270166769830),(714,1540360280278024277),(726,1639370194458083372),(727,1639378441399271468),(736,1135037413527748780),(738,201218077605934),(759,14020088505352483135548),(765,1540287703248609299),(769,8560320690527531335812),(770,16980476083),(780,73752887662152878828716173),(811,1387164214124494853),(812,106115489849489),(820,9187550532977523703905),(830,16980476092),(831,169328817659957),(843,1751936540138848260),(844,1135044007576961088),(845,1769950938648330244),(846,1787965337157812228),(847,108202661339683947196882988),(848,1751958533056086060),(849,1823994134176776196),(850,1842008532686258180),(851,7748447747163028619411),(852,9335178529859219923118),(853,125358754791454),(854,3514653),(855,1769972931565568044),(856,3547445),(857,1860016886029533206),(858,14757656497436332810258),(860,3219725),(862,1135034664748851407),(863,3547409),(866,139101979844796),(868,3514649),(869,3547417),(870,1400676661267300360),(871,3416349),(872,139104663568468),(873,3547421),(874,3383583),(876,5030552625516973389041000359534712),(882,3449129),(883,3481897),(884,16712114407),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,14794766178158820032578),(890,1819512527466643500),(891,1842030525603495980),(892,32038895664264827462058000),(893,1261144248528338976),(894,1013428677374386333),(896,1013427027637182621),(897,14942340130748496445506),(898,15385134047211947704346),(900,2531609),(901,3121461),(904,238047958835236),(905,125356473065558),(909,3547447),(913,3187007),(915,981902380337037398),(916,137455665529022),(918,11400380605617169367072),(920,3547457),(921,3187055),(923,127558852673712),(924,1333122671218819079),(925,1062977069368320145),(927,8634058124478226407589),(931,3481929),(932,3514697),(933,128655813984433),(934,1139531116745236680),(935,1878068121400131634),(936,14610298737421724516418),(937,1139538263033618577),(938,7932955736241568268438),(939,1860034478551121942),(940,12433582936723997425730),(942,3318109),(945,31435797993673398306619428),(946,12581242475300793319484),(948,3514709),(950,9187582016383808339990),(952,22884302856),(953,3514711),(955,16711999714),(956,80273342496875),(958,1026900988382969956),(960,900800198816596040),(963,16980082861),(964,257515709381282299537485193224),(965,954843394345042004),(967,864771401797632064),(968,1134987379439861884),(970,75566866777478066511241399),(971,123709555318944),(972,3481957),(975,2941225),(977,3481959),(981,963850593599782998),(982,1031448024021876937),(983,56630687899703),(985,819735405523927094),(987,1035908187637710950),(989,71938096822548198350643345),(990,1860053722890649650),(991,1008886589873487968),(992,810728206269186100),(993,657604719426961424),(994,13134568226422339960885),(997,1396151622304055327),(1001,1134992872366907445),(1002,125357748330601),(1003,1026938368556441637),(1004,3416445),(1005,762603103169254499858438782982),(1006,9187541525778134745284),(1008,139103590383803),(1018,1117012568181407864),(1029,9224493560170953719986),(1033,2072805),(1034,11437373174605322534943),(1042,544992186539368503),(1045,10920940922625841299464),(1049,201218077605927),(1050,711649014467035166),(1061,8301958157414907936913),(1062,544994935452770340),(1063,1477236208819634249),(1064,8560329705973257527462),(1065,127007351972033),(1066,9150553451591300604024),(1067,139104932896948),(1068,154487222870038),(1069,15385147564608570695757),(1070,126459139006569),(1071,13134550211474074665013),(1072,7932964725840985636894),(1073,544992186539212853),(1077,1071984270032773325),(1089,1139529467276443844),(1090,128657961615495),(1102,1139548161054711981),(1114,544992733543440434),(1116,50583374045239),(1118,8486403092793753395252),(1120,129757943226544),(1122,8412670170691841892436),(1123,1873554075674099785),(1124,7379517371482253041727),(1125,1013428677374386321),(1126,9298185943824139755625),(1127,1265541735216627743),(1129,1116972980930379896),(1131,47834460323862),(1176,1540287703248683081),(1177,1540287703248683087),(1178,188022327517206),(1179,3416421),(1180,227054990180374),(1181,154487222747158),(1182,391851652635869192),(1183,3383639),(1184,12654934849062871531528),(1185,886458763716739087168616841238),(1186,31435871731111196889497622),(1187,463918595274366998),(1188,3383607),(1189,2547993),(1190,279253417023766550),(1191,66527433400352),(1192,2810137),(1193,188022327238678),(1194,1396149973036736534),(1195,11437373172956055117855),(1196,16980541676),(1197,16980476117),(1198,1531292599292977237),(1199,56826191963905616159858828),(1200,7969952822025367494789),(1201,1387144422915194909),(1202,188022327394335),(1203,16980582636),(1204,1062948476428419124),(1205,1067452076055625780),(1206,10920940922625841201160),(1207,8006697641899207491636),(1208,8006751685094735937600),(1209,16980541628),(1210,50583374045206),(1211,9150310206077084893214),(1212,855780697969049742),(1213,139104597057717),(1214,16980082869),(1215,16980123829),(1216,188571949088836),(1217,139104932921560),(1218,1121531562716569813),(1219,16980025517),(1220,98961818288158),(1221,138551350992993),(1222,2941271),(1223,2548021),(1224,137455464145086),(1225,1013428676904353937),(1226,544992732066906120),(1227,3416405),(1228,9335151507164830122180),(1229,7969961829224622252167),(1230,229251731570724),(1231,9002984002601856114889),(1232,139104597409980),(1233,954869236693827668),(1234,16980287693),(1235,972894631259349140),(1236,27917549576),(1237,123709555286176),(1238,7564011842069356322970),(1239,169328482099236),(1240,136905640345652),(1241,16980418748),(1242,139104663273524),(1243,262470492037476332793191841836),(1244,139104663568436),(1245,129757942775983),(1246,139104999710901),(1247,4464580486932766097461),(1248,65289853509026811628535944),(1249,3088693),(1250,1099002018566676628),(1251,13134550210372348305444),(1252,139104999612573),(1253,9335160515461180276925),(1254,262474420603587145679784525828),(1255,1139529467276443796),(1256,1121530463204942039),(1257,1053947328648847525),(1258,3416373),(1259,16980222140),(1260,2793781),(1261,187470289715236),(1262,3136315825087020679204),(1263,31435797993682746101760036),(1264,16980025501),(1265,128655679742124),(1266,16980082797),(1267,3383655),(1268,2941285),(1269,13171443699621292458022),(1270,1878047778421571637),(1271,16980287676),(1272,139104798802108),(1273,85838345315539250143535116),(1274,972895730301067411),(1275,8560262138234816569353),(1276,2398324448454615752712),(1277,2531625),(1278,10957658747848140128288),(1279,8560320698775009566884),(1280,74357940935341591244529842),(1281,8560262140434176311432),(1282,169330361204789),(1283,9187586568371679437001),(1284,1121530463137865944),(1285,1071984268623077543),(1286,886458763716739078921877053478),(1287,465523892308099012833678752973926841761796),(1288,1788082988123422751),(1289,12581147876616525348872),(1290,1396172513494884405),(1291,108202919607636519910301769),(1292,2150158270771006118234128973406212),(1293,107606942218118060183298116),(1294,3210102794234831880214),(1295,10920940921526195453990),(1296,1531277205324840989),(1297,130857454403665),(1298,13134536697924534435893),(1299,8781695133509798650032),(1300,130857454641328),(1301,108207347366689597001867360),(1302,864791192402665526),(1303,954868682508214356),(1304,9003056068993060806852),(1305,869299193499615293),(1306,869299193498804257),(1307,1071984268556165296),(1308,8781695134059420057773),(1309,1071984268623323309),(1310,98967120617604),(1311,130857454665901),(1312,136904768676053),(1313,99135754568059523376398344),(1314,76171108339870595209101516),(1315,391851652635942920),(1316,19931594760),(1317,16845750444),(1318,130857454665777),(1319,66527433064456),(1320,108202919607636520111628361),(1321,186923151433779),(1322,1697907642758242340),(1323,869298093920936096),(1324,76171108339870595208839340),(1325,1477236208014245956),(1326,153933775552529),(1327,8412616116498780954676),(1328,153937466810376),(1329,8412616117598292582454),(1330,9076897086833086161074),(1331,6936818032816711508108),(1332,187470423957540),(1333,1026930671908069381),(1334,1026940575633997924),(1335,1477237857281687620),(1336,18791800840),(1337,1914087018787536904),(1338,9335151503865019818162),(1339,18791604256),(1340,9335151507164830122148),(1341,103915929772164),(1342,2924873),(1343,12545173125541533229092),(1344,25233924199),(1345,180871810433032),(1346,180875367694404),(1347,9335097462319832473764),(1348,1396172513494884383),(1349,105563586043937),(1350,2287643984012358369288),(1351,9003056068993060544676),(1352,136905640345637),(1353,693322593513742443997657481224),(1354,153938137980950),(1355,9297978721614351212598),(1356,188029843726418),(1357,1265559329550417942),(1358,824256599485046934),(1359,1126035162746331319),(1360,6937173413731375992851509940633687),(1361,238047824592932),(1362,414377900465455126),(1363,1139544861445988452),(1364,12618036865013211799574),(1365,117657408552969),(1366,153935319138311),(1367,436896997308620808),(1368,414379000178409494),(1369,1333156202632495112),(1370,139104731644094),(1371,1121513960731312182),(1372,819741999438938135),(1373,154484940881956),(1374,238718270457511944),(1375,1396146124611698710),(1376,138552894521374),(1377,8560320698775009263749),(1378,153936527097878),(1379,10920927395334150471688),(1380,118210385682465),(1381,62870636653085369849487502),(1382,900806792731754519),(1383,7674624745369370738828),(1384,1031443076219043973),(1385,70730573144651400432124101),(1386,1333121019938250790),(1387,64383048328718116948459667),(1388,1121524414547656776),(1389,8560262140434175893637),(1390,1333122669205651494),(1391,13208364209916567248966),(1392,1531292598621872157),(1393,62870636662092569238446216),(1394,1531292598487629853),(1395,68010047252095123510665352),(1396,73753182904656193364852908),(1397,117658348609669),(1398,981897982155816976),(1399,13422952457),(1400,869298644079460476),(1401,954849988260298775),(1402,137454927274174),(1403,267426484283635815526437519368),(1404,886468435123296013549071548454),(1405,8781695141208258961583),(1406,1013428677173125280),(1407,136904970149960),(1408,229253879316548),(1409,1139548161053663293),(1410,1121524412534521910),(1411,1396163717401862197),(1412,9076843046387409543207),(1413,75564874335441879278280861),(1414,126457259958377),(1415,139105000005820),(1416,9076843046387410083975),(1417,135255903985854),(1418,1071983718196297894),(1419,9335065929974206136480),(1420,1071982620496699568),(1421,1067447680156934276),(1422,1117019159478591527),(1423,1040457422433992870),(1424,134706147893431),(1425,1396163716931960851),(1426,137455463809135),(1427,13208364209916567396390),(1428,70126220906302428157116551),(1429,10773348927599706152964),(1430,13208332683068834390054),(1431,869299194304913553),(1432,136904768659657),(1433,6494006103054195196039),(1434,9003056068993060806857),(1435,1139539361538744494),(1436,9076870068535266418886),(1437,1697904891965784086),(1438,9297978755151536250903),(1439,9261364533069014925476),(1440,1139540463466348708),(1441,9298185943824139460677),(1442,136905574121688),(1443,11437373174605322436639),(1444,262468981064678267941168398340),(1445,586853704731496090487578239174),(1446,414377899525931016),(1447,436895897662758920),(1448,1121523315305422983),(1449,1787965339640979460),(1450,9261373529272213880982),(1451,544991086087954470),(1452,9224218816401206665373),(1453,123709555335328),(1454,13134568226422474448964),(1455,1116998822607650870),(1456,106115690315806),(1457,74357498236005667501949062),(1458,1117010918913966200),(1459,103374594950228149008785430),(1460,3394583749619435700255),(1461,139104597016763),(1462,13208337187768711561223),(1463,887303695062114436),(1464,1261038134381240328),(1465,118211727753246),(1466,7084274891259944075280),(1467,8782892482311230442413477694046216),(1468,1531274456948449348),(1469,13208337187768711561271),(1470,9002984002601855918237),(1471,1121530462063993028),(1472,1612345298226110519),(1473,544992735355641878),(1474,62871559003799854209179781),(1475,62871559003799854343397511),(1476,869298093987987615),(1477,1139534415213011140),(1478,15385971725539604209717),(1479,18790744081),(1480,1697916440126726197),(1481,1396149973036711967),(1482,127007351972016),(1483,32038895686789422668677150),(1484,544994935519879221),(1485,869298093987987519),(1486,564565040962561218607280554141),(1487,188022327492639),(1488,12101532540045925842961),(1489,136903627808916),(1490,5132024102819174754963721633185968),(1491,981901280825409620),(1492,73752444949314404689027219),(1493,626473224457558381117762609206),(1494,74357461157846294518423702),(1495,1121531563521802441),(1496,869298093987979421),(1497,37480722140567033904218156),(1498,252563344724350999821138575364),(1499,62871706577752443885592712),(1500,1265568673117274120),(1501,137455463809199),(1502,262470492148165809933201719312),(1503,13208337187766832357414),(1504,1639378441399271473),(1505,71937838568131166416920721),(1506,169328817692725),(1507,18790744069),(1508,58337349310482046421221406),(1509,107599010100150317097787465),(1510,1333122671084699653),(1511,136905573966025),(1512,124808865546388),(1513,1261055728781877256),(1514,118210385412126),(1515,66527433064465),(1516,7674633752569565028492),(1517,137455463686303),(1518,13208337187768912715823),(1519,11437229051169701281801),(1520,6936846554941240811728777723265028),(1521,1067478469435760772),(1522,869298644079050780),(1523,27918278760),(1524,18858582120),(1525,544992731664138248),(1526,66527433064470),(1527,8523332621290513662088),(1528,28789964822),(1529,76170185763930494244798588),(1530,76473782561659220706082997),(1531,468400751941779464),(1532,22079807592),(1533,65893393982529255817584773),(1534,1319590975911280644),(1535,215511728767022),(1536,7674638256168252850309),(1537,1035913682980986908),(1538,13423403159),(1539,981886983952621719),(1540,1139541563313414316),(1541,8633891475346074869905),(1542,16980590821),(1543,128658364178609),(1544,1044961021591658672),(1545,85837127740363342447116317),(1546,126457260597382),(1547,47834460512288),(1548,227054990057510),(1549,62870636653085369849487496),(1550,1098998719897436308),(1551,9003056068993060610221),(1552,9003074085041173471396),(1553,1121526065091354820),(1554,9076770979996407218326),(1555,1008926177124515936),(1556,7563957791726800871560),(1557,1121527164602982497),(1558,1139541563179376841),(1559,33249297426094277419122710),(1560,1071984270166999238),(1561,262470492037476332790507159556),(1562,126455716831366),(1563,1062977070509400240),(1564,7121298999746992775313),(1565,1139529467410686085),(1566,3088695),(1567,13208364209916566986790),(1568,20736901142),(1569,270245118056071190),(1570,1098997070630109317),(1571,1121515068766961797),(1572,9187586568371478134985),(1573,1531277205324726301),(1574,1022632168259496368033604354070),(1575,22817710147),(1576,25233924197),(1577,187470759501874),(1578,20871848040),(1579,23019331688),(1580,972894630990553221),(1581,169337474687026),(1582,9076843046387410657481),(1583,1044962122311262409),(1584,127558852591782),(1585,25233924169),(1586,113945317250806005604073494),(1587,9334917296341484306460),(1588,1139538264443191472),(1589,130304208838788),(1590,8634089656273023344775),(1591,139104060186781),(1592,12618969110134735167510),(1593,1139548161054351517),(1594,8449581680390569533588),(1595,1860034480363323447),(1596,139102516682909),(1597,9335178535360133603501),(1598,139103590424749),(1599,35737819324447),(1600,139105000128717),(1601,227054990114871),(1602,16980582588),(1603,139104731127967),(1604,9335178535359999369390),(1605,169331569106994),(1606,196269603987506),(1607,70126220906302428560302276),(1608,9076770979996205965462),(1609,139105000169660),(1610,136905573990601),(1611,4501446951832616607794),(1612,47834460323871),(1613,153933708501014),(1614,13208945174268498165830),(1615,136905574113496),(1616,1121531563521908952),(1617,47834460594207),(1618,9335097462319832539309),(1619,74356907868128918665224327),(1620,139104596959389),(1621,129208186970233),(1622,136904701681761),(1623,73753182904656193364926645),(1624,626473226745202418463415222453),(1625,170979897286678),(1626,139104932790473),(1627,1139528917520589001),(1628,1387177408264028189),(1629,8818611126460476784800),(1630,23019331657),(1631,1098997070629601427),(1632,1058471263267897396),(1633,1071986467646464175),(1634,8449581680389965119635),(1635,3210116308882340356127),(1636,9335151509362980856004),(1637,1139529467276435661),(1638,16980582635),(1639,18791800854),(1640,463924093772177439),(1641,123709353959584),(1642,9335178507318895321174),(1643,139104597156028),(1644,8265123243004034785401),(1645,963883583378350217),(1646,9076870067985376362662),(1647,8560262138234817093768),(1648,83021248921632),(1649,4464580470438883541014),(1650,9187586568371679535305),(1651,139104194715838),(1652,123709554950289),(1653,16980435134),(1654,10920940921526195453960),(1655,170977615298596),(1656,16979435581),(1657,16980467900),(1658,129208187363473),(1659,1067469673342738564),(1660,15772475569),(1661,1261024939570503688),(1662,262474420603564631530274086916),(1663,129207649640513),(1664,1531279404348096585),(1665,1531279404482338889),(1666,138554236674113),(1667,136355213221953),(1668,13134550210374361653293),(1669,207263781003334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c686c6a50e81 0x343e1a7885e871f 0x240c57cc38315f1 0x225418c81a30a1e) (w 0x15d41f881e103be 0x279c49f8cf91242 0x3334346892c83c3 0x33d44878cab1252)) (q (w 0x22b40ef81db0486 0xa3443d41db87e2 0x78437281cb030a 0x2464113872b0e5e) (w 0x70c49641df80ca 0x77c19282b30d1a 0x22b4113859f02b2 0x162c34382ef07e2))) (q (q (w 0x15a42d085a50c62 0x68c57c41df83b6 0x18ec31e8903112a 0x7862d085a50d0e) (w 0xfc445681df1a0d 0x77c57f8d0683bf 0x77e0ed83f1115a 0x140c44a82f11089)) (q (w 0x169417786870c7a 0x3944a343198b42 0x18f42818895108a 0x240c2d085a50d0e) (w 0x2efc13c46e589f6 0x1f443e3871b13ce 0x248444a81a30c8e 0xfc4456831919f2)))) (q (q (q (w 0x18ac140861a8e5f 0x125422e845f11ea 0x18f465e85a30b4a 0x240c37283830e5e) (w 0x239467c892109f6 0x243c0ed85690b1a 0x256c68245a383be 0x1b961f888ad0b3e)) (q (w 0xc5442280d91269 0x23d42ca8825112a 0x240c67c89210dca 0x191c3e3893f09f6) (w 0x243c0ed89190ad2 0x291a2cac5a303be 0xe0c03285a3828e 0x24a4281884515fe))) (q (q (w 0x243c27d89030b2a 0x24841f888ad03be 0x72a0edc1db19f2 0x13c65341df80ca) (w 0x165637b87b887e3 0x13c1d446e58b8a 0x131e2ba84c68e5f 0x23d650f879f164d)) (q (w 0x179a4a3c9e700dd 0x287e0ed859f0b42 0x99a523c93f1551 0x29f41d94af982fa) (w 0x68c3664a7d8a6e 0x225450a818500ca 0x15a4148828f10f6 0x16144908aff05de))))) (q (q (q (q (w 0x1b3650f858b1232 0x1ca243dc18504c1 0x1b362d085a50d9a 0x240c42283830b45) (w 0x1a3448784fb0a06 0x16144908ccd125a 0x2bfc03286cd115a 0x10c43e846cd943e)) (q (w 0x22544228c5101ae 0x2394181830900ca 0x15fc2c38af51232 0x179c36689290b4a) (w 0x287e0ed859f0b42 0x2a7a57fc2b31169 0x16962d085a50c7a 0x13ec1db83831205))) (q (q (w 0xf9c401845b00c2 0xf9e472842d07da 0x40c0c280df1981 0x200c02f8157038e) (w 0x15a42c684571232 0xc24544884487db 0xfb447281e105de 0x1b2c375893f13ce)) (q (w 0x191c3e887c70e36 0x76c2f385690bd2 0x1b34494859f0b42 0x24842d288950346) (w 0x2fe41f341e1943e 0x784487845308b2 0x17a42b48a1f1242 0x76c2cf85a10bce)))) (q (q (q (w 0x6520f0c6cd1252 0x78445643e78052 0xfb6124826083c3 0x2de22d2c73d06b9) (w 0x6d2422c34f09ae 0x8b40e548958d46 0x1d6421d48ad8302 0x9740738ad68eb3)) (q (w 0xd5c29d48e588de 0xe342964903830e 0x11644014919834a 0x243e0ac8155121e) (w 0x1b34494868b03c1 0xacc39883249243 0xc643238cf30fa2 0x24a422c88030462))) (q (q (w 0x15a4490892d0d9a 0x17a40f0890f0bce 0x33fc0ed859f0b42 0x76e366892903c2) (w 0x1a720f0c0650771 0x99218cc6f10342 0x374352459f92a6 0x30c56845a181a6)) (q (w 0x200e22c85e88d9b 0x243e07289531029 0x248610682130aa5 0x1c42494c4a10acd) (w 0x17e45104711830a 0x374080492d92c6 0xe40e44a1f80aa 0x2fb201cc3910066)))))) (q (q (q (q (q (w 0x12621c8c14701b2 0x12662d086a5071a 0x2a7e4078a9d1011 0x16740ea86b50f79) (w 0x1ad6281884883ab 0x2a7441e49e193c2 0x66c54f89e11456 0x94c0e985c5164e)) (q (w 0xf6426187bd048a 0x1a8c3bf87b909e2 0x97c4f3893f0932 0x34c49a41d38a56) (w 0xe443e3893f03a6 0xd5c23e83ff0672 0x1f244cb845f08fe 0x1f1c4f389190c8e))) (q (q (w 0x75450741d38c8e 0x13645f680d30006 0x246434581d3029e 0x1f1c4f3893f0a56) (w 0x11f41ff833904be 0x265c22f847f06ae 0x21020e9c6470f92 0xe440e9890b0a06)) (q (w 0x1bcc3bd84f083a7 0xf2422984ba8de7 0x19141e5ca990796 0x1f1c49f849308f2) (w 0x265c22f847f0692 0x12ee2c386470f92 0x342c01c83d909e1 0x16840a787410efe)))) (q (q (q (w 0x12ec0298101020a 0xce43e886eb0d96 0x117c23e847f07fe 0x153432387c9132e) (w 0x11fc1ab834f0d16 0x191c3e4899708be 0x41402983ca8073 0x161c24986450646)) (q (w 0x24fc3e886cb08f2 0x117c23f83490f8e 0xe432387c9132e 0x140c41b403983a6) (w 0x11fc1a788dd0722 0x191c3e4899708be 0x33449a40398072 0x1f1c49f868f0072))) (q (q (w 0x166c0ea40398c8e 0x24fc06f893483a7 0xf2e32387c703ab 0xa2c45840398072) (w 0xa2c40844bb9132 0xb6c6334741901e 0x140c418477b92fa 0x1384314897b114a)) (q (w 0x11f406c80390ef6 0x117c5c187c9132e 0x140c452477b8c8e 0x25ee41888b109be) (w 0x20bc4f0c5031119 0x12ec26f897b0516 0x265c01c847d0ef6 0x364323845f0f92))))) (q (q (q (q (w 0x8140d440399706 0x72a0d4c1c70396 0xa2c44c44bb80be 0x1c9639282f68ef7) (w 0x94a01cc3cb0071 0x6a43de818d039e 0x2f8436f86dd0986 0x1a8c0bd806506fa)) (q (w 0x37c2d0835b0d36 0x125419d80dd01a6 0x158a0bdc3ff127e 0x227c0e385830336) (w 0x5ec1a88015002e 0xdec45486410a5e 0x229c49f845f092a 0x63606f88811156))) (q (q (w 0x2a720e7c58d18d1 0x5400b81c70336 0x9540c6838306b6 0x1bac12f88811062) (w 0x34c06f80cd0fa2 0xcec5c180d901ba 0xffc3e3893f092a 0x265c22f847d08fe)) (q (w 0x72a0c6c6470f92 0x5400b8bc70646 0xcec1c1835b0797 0xc0e9817a8dbb) (w 0xcec06e80d301be 0x1b72001c93f092a 0xf2c001417b87fe 0x11f423f818d02f6)))) (q (q (q (w 0x1f4437586cb04be 0x117c24a87c9132e 0x34c32387c7127e 0x5ee01c8b8301ba) (w 0x19f414585b1111d 0x6365c180df05b6 0x34c001838306b5 0x24fc24a833b01ba)) (q (w 0x2f243a0400387fe 0x89c3bd8ae10636 0x5c5e381cb027a 0x11fc0c68003002a) (w 0x1bac365825f08fa 0x37c3e489970fa2 0x1f1c22f8b8301b2 0xe601c817b0c8e))) (q (q (w 0x5ee0af816d1079 0x6360e38b2b0391 0x74e00a83b106b5 0x99a1d8c2410669) (w 0x2e640c283cb8ce6 0x1b7628188728ce7 0xaec1334741905a 0x75c38f497b830a)) (q (w 0x45c13341d78592 0x28ae33882668e3f 0x2a6632280390531 0x1ef4129829b0e95) (w 0xb845da83350a56 0x13c440683d90986 0xc0419d86a308be 0x21cc43f816710ca))))))) (q (q (q (q (q (q (w 0x3c3e0425383b6 0x5dc03480670537 0x13dc12085870792 0x4140a687ef08aa) (w 0xf660ed88770692 0x17c3f7845517dd 0x21dc20b83d900a6 0x94c26c8a0f07be)) (q (w 0x20b4439887f14be 0x37c3e886cb10f2 0x16843bf837b01b2 0xcec5c180d301ba) (w 0xd243e3893f092a 0xd3c299847d07fe 0x1f244cb845f08fe 0x7b42d742538c8e))) (q (q (w 0x94c5cc818504ce 0x16843d887d10d62 0x1f1c49f84950676 0x11f423f83ff1706) (w 0x191c3e4899708be 0x724107809a83db 0x1ef412486f50456 0x1d40ad83dd0986)) (q (w 0x140c421407589e2 0x136404dcbe1121a 0x5d40d4817f00ea 0x4141c183af06fa) (w 0x7b400181d306b6 0x1f4435f86eb0d96 0x1a8c18d80d901be 0x1b7c36d85a10efe)))) (q (q (q (w 0x34c34b86b70d36 0x1f1c49f84950676 0x11fc1ff8b8301ba 0x1f244cb845f08fa) (w 0x19cc3a040038c8e 0xd6c1be809a80eb 0xffc00184d700ea 0x1f44358847d08fe)) (q (w 0x37406987c9132e 0x125419d8b8301b2 0x191c3e3893f08be 0x22427b829a8007) (w 0x16f422a801b0852 0x6540a68b410fde 0xcd417082df101a 0x21b443a887f0602))) (q (q (w 0x4f4432882d10e6 0xf74278401b83b6 0x1c7439086a10eba 0x92408b81e70592) (w 0xc6c00d826504ce 0x28ac3a0401b844e 0x71c0e582050036 0xffc1a88357002e)) (q (w 0x2f1c23e847f0692 0x2a64001801300b2 0x117c5c180df01b2 0x1f4435886eb0d96) (w 0xe432387c9132e 0x219c1808cea8007 0x374507868f10ee 0x1f1c49f84950676))))) (q (q (q (q (w 0x20b406f886510f2 0x13742688b8301b2 0x117c23e84df10fe 0x4e32387c9132e) (w 0x89c18082e10669 0x4f40ac81cb10ce 0x4c02c8bc7002e 0x137c270887f101a)) (q (w 0x1bac365847d08fe 0x117c3e489970fa2 0x20b406f88650c8e 0xb22009cb8301b2) (w 0x1c841248d090d1e 0x1a8c29a826504ce 0x1ac41ab8b99030a 0x37406989370fa2))) (q (q (w 0x24fc24a833b1706 0x137c23f8a210f8e 0x1f244cb845f08fa 0x1464082401b8c8e) (w 0x11fc26e801b03a6 0x37419d801308fa 0x117c5c1849501a6 0x1f244cb87d10d96)) (q (w 0xc32387c7127e 0x62413340038072 0x16c463740138572 0x7d452b82888037) (w 0x189433d83350c0e 0x114c1e2403983b6 0x20b204dc58700eb 0x185c14441178a06)))) (q (q (q (w 0x5d60d6856282b7 0x6262ce859b0f79 0x99a0d4c58718c1 0x72a0e9c17f0572) (w 0xacc4d941ed83d2 0x83e2c683c4840b 0xe601c86250a79 0x15fc2e3852f1861)) (q (w 0x2424281883e8457 0xa6e31e828884a7 0xae640782e11101 0x278a164c1db1811) (w 0xf7614d83d983b6 0x105e2d8858d0a89 0x130e48b88131255 0xd6a1f6c2b707d9))) (q (q (w 0x13c623e847f07fe 0x14664588813114d 0xacc29acaf91681 0x28f229ec5b11366) (w 0x27342a94563804a 0x99a2d7c24b0492 0x2bd2339c17f0582 0x171c66e46b78b8e)) (q (w 0x150235fc6390a5e 0x1afc43b46db8afe 0x1afc49246df90ea 0x1b6a38ec19b0346) (w 0x76c17e46db8a5e 0x78e0ed81e285fb 0xb52390c1db14b1 0x76c16842d583b6)))))) (q (q (q (q (q (w 0xabe0ed82ae85a3 0x2912166c1db0599 0x76c4e9475d83b6 0x1ec60ed8b368eff) (w 0x22169c1db05a5 0x76c0fa400983b6 0x8ee0ed823a83eb 0x3a006c1db0019)) (q (w 0x76c442400f83b6 0x8260ed82088f7b 0x2b4a354c1db0d51 0x76c3a5488583b6) (w 0x13060ed84c08e97 0x3e24e9c1db181d 0x76c64440f983b6 0xf360ed83cc93c7))) (q (q (w 0x31b2507c1db1815 0x76c39f4a2b83b6 0x76e0ed89ca8e7f 0x7124e5c6891255) (w 0x1f0251ec17d044e 0x3c3d947c18012 0x3c3c84a458012 0x10f4515800914b3)) (q (w 0x343db443d888e 0x1faa515c009001e 0x1fae5ba816302be 0x5ec40e81671011) (w 0x2a662da82fc82f7 0x2a7e007800d0f81 0x2962568c52b0a71 0x78a52cc009001a)))) (q (q (q (w 0xb4a569c317061e 0x20cc2964ad78b9e 0x5ac3f74833860a 0x2c9e34588a495f3) (w 0x231a595c68b10cd 0x36464d48c7932e 0x2dd60b3882e966f 0x2de606c813f17d9)) (q (w 0x2e0e188830b03c5 0x144a5dfc1570fe5 0x17aa5e4cab5084e 0x8641694bef8b9e) (w 0x112461686790bda 0x13925fcc6290b6e 0x3202604c5090a22 0x340084c0b8cb6))) (q (q (w 0xde2607c009001e 0x7dc33e4c6780f6 0x18e42ea8ab498db 0x3226169867a9903) (w 0x309a329c6530e09 0x13c2382c5090a22 0x345224ca7802e 0xbe617c81e2948b)) (q (w 0x78a5bacb751119 0xbfc17c4cab8cbe 0xd2e1a8834a85f3 0x32f607380ed0f7d) (w 0x1d92660c74b0669 0x1d9657284ed058a 0x333607680e711a5 0x2636554898d1659))))) (q (q (q (q (w 0x11fa66ec5cb0ac1 0x113c3fa47718ee2 0x292c5ac44438886 0x5ac6744b5983c6) (w 0x33d628487f499e7 0x78a67cc1571009 0x10c43ba4cff8b7e 0x34160a78c168863)) (q (w 0x151c2a1802b19ed 0x341e26f8aa499ef 0x21dc45e89411551 0x140c423494190da) (w 0x34463a383b69a17 0x1b02689c5b90385 0xd842a24d15948e 0x13fc3fa4d178b66))) (q (q (w 0x144467a4d1989ea 0x14de336853699eb 0xb3416e85cf0e41 0x347629787769a37) (w 0x347e40684e11549 0xd3c22f89811551 0x1c1c49f89349303 0x348e06f867f1a43)) (q (w 0x34962fe86090a8d 0x91c51089d912c5 0x349e1788cc693b3 0x26da580c3491601) (w 0x2e5a694c4e909ae 0x34b613e8d2b841a 0x1fd2697c68d125d 0x149c5ad84f7089a)))) (q (q (q (w 0xc4618882889a63 0x275449f895304c5 0x3fc699c6c30d82 0x2a9269bc1471a6b) (w 0x19fa69cc4ed027e 0x11242f64d3b8566 0x34fe25b89aa9a7b 0x1c1a6a0c14701fd)) (q (w 0x1c2433f4d4383aa 0x34d26a3c54b1a8b 0xdec1e44d4981b2 0x1a344854d4b80a6) (w 0x353e34689089a9b 0x17b26a8c61f1689 0x137c45c4d538b6a 0xe341c48c329173))) (q (q (w 0x35561d385669867 0x30b62e38c2d19e9 0x18e42ea83171569 0x356616a89729aaf) (w 0x24426adcca3108d 0x254c4b14d5d8a06 0x1b0c36089d5127e 0x78a6afc0d91936)) (q (w 0x329c1334cdd99ba 0x329e4ea899713da 0x19fa6b0c8131235 0x7ac0eb4d638d62) (w 0x13840a88aa483d7 0x359e0be82649acb 0x35026b4c6c101fd 0x14445224d4181b2)))))))) (q (q (q (q (q (q (q (w 0xb5433d4d6b8a12 0xc5e18b89e29adb 0x196c6b7cbdb1ad9 0x34ea6b8c61d0c62) (w 0x125c3ba867b0d62 0x34ee30e865b08be 0x35ce0c2834f13b9 0x98a6bac25f10ad)) (q (w 0x162c48a4205840a 0xc9c0ed4d778b0a 0x8226bdc9731af3 0x175434345df8bbe) (w 0xb8441087b105fa 0x1a1a6bec65b05be 0x219a213c65b084e 0xec5b14d7f8212))) (q (q (w 0x29760ab8a5c8077 0x3646c0c14911ad 0x361652e87ee9b07 0x17b26c3c157171d) (w 0x362632784b908ae 0x35cc6c5c5f713bd 0x1b2c0db81009ae7 0x348450e8775135e)) (q (w 0x117c06f8247126a 0x363e21889349b1b 0x35ca6c8c58919c9 0x2eba6b9c185069e) (w 0x10c45544d93896e 0x2ee65dc81008863 0x26321a5c3390695 0x219443681a301be)))) (q (q (q (w 0x4fc46b498d90ee 0x34ee06f8d3a9b2b 0x1d9c35887990ab5 0x300c29c4d978ed6) (w 0x1c346cb87991442 0x61433b82670b4e 0x6740bf8b969807 0x9f413d8d23135e)) (q (w 0x91c6c18cb31a42 0x19cc3ed4b9781be 0x3743b586b11a47 0x359451082031b33) (w 0x321415982b90f62 0xa3c5cb845f053e 0x20342708974972f 0x2e5c64282e105b6))) (q (q (w 0xa3c432497581be 0x25d46cec2911b37 0x3646ca4975972e 0xae4281882f1b2b) (w 0x367e642828f111a 0x31ca6d0c9751b1a 0x4fc60b4da38c3a 0x140c4168da3101a)) (q (w 0xa446d2c65b10e6 0x36846ce8da112ea 0x91c659827c92eb 0x35d44534da181be) (w 0x369e2e782c89aeb 0x19ec6d4c2d505d2 0x169c6cb8a211022 0x19da6cbc65b0cee))))) (q (q (q (q (w 0x20c46048dab8b7a 0x229c30e865b1b06 0x117c69d88811b2e 0x99a6cbc9750c3a) (w 0x33c42ad4dad8d62 0x364c44f4cf184ce 0x229430e845f1ae6 0x33926c9c9751b2e)) (q (w 0x364c6ba4ce58b1e 0x35d64ba8d7f12ea 0x22040d18da11afd 0x35d431986371152) (w 0xa3c449497592ea 0x2f7c4d74d7581be 0x1b0438387150202 0x224c12381890e9e))) (q (q (w 0x117c2cd859d051e 0x22ac6ba829110f2 0x33aa2cec9750313 0x1d3e32d867707ae) (w 0x305c0a88d7d1909 0x9046c449759b3a 0x1fbc4ba856f12d6 0x24d43ba86cb14ba)) (q (w 0xa445cb8d9d01be 0x1874333849308f2 0x25ae28a859d0ad2 0x19dc67585b907b1) (w 0x196c30e8d3b1102 0x15bc28c49759afe 0x199c4b589751152 0x12dc443496b8b3a)))) (q (q (q (w 0x1c240804975911a 0x34840dc89ae972f 0x25ac6cf80df1b42 0x36946ce41b98b3a) (w 0x6e64b582910372 0x215a5efc57b113d 0x12dc5ef88a70212 0x25ac2b4864f114a)) (q (w 0x18c40dc861d0b3a 0x1ec44b941898312 0x31f417e8ce70baa 0x8542b241b98c4a) (w 0x33ac1eb85e68b3b 0x151a1ebc9d30b8e 0x14721b4c3690326 0x2f7e402896b886e))) (q (q (w 0xd8439f843f0bd9 0x150c2a0865d0e96 0x31f62bc89088e7f 0x1cfa53cc62514f1) (w 0x189458787e10c1e 0x15a41eb473f8b62 0x1ec43a589ba99cf 0x21742d88b0f059e)) (q (w 0x21d24ddc65b0ad2 0x1e0c0854d218af2 0x15bc39f891a8f07 0x1cfc41f4d3b8ad2) (w 0x26cc48d4d75906e 0x24dc4f2855a9afb 0x161c1eb4d8993aa 0x365e06c88469b27)))))) (q (q (q (q (q (w 0x6244918d9311cd 0xb7c17e8c809b3f 0x189448d4c818f62 0x1dbc6c48d7c9b4b) (w 0x19644024d7d926a 0x36243618d871b5f 0x362628189111236 0x362431285bd1341)) (q (w 0x35f406c884719ea 0x36260d18da09afb 0x62469d8d7d10f9 0x1cfe2c6873e9a77) (w 0x624473897f1a75 0x36645104d3b9b3e 0x1bba6b2c45f1aca 0x11f41c484d909d6))) (q (q (w 0x1c3c49f8769092a 0x1a6c0c182670e0e 0x114c0e744d988be 0x140c6ca88469b33) (w 0x23444938d651222 0x21f417088270566 0x34ec3d8820305b6 0x92c2784d3b8312)) (q (w 0x339c4dd44f1989e 0x343c04c4f8006 0x2dd2673c00f0012 0x34ea5bac0df01b2) (w 0x36b43e84c4f989e 0x365638482669a77 0x348a6b9c57b1ae5 0xd3c3b84d9f8406)))) (q (q (q (w 0x1dc606f806508be 0x24426d0c7e10e95 0x140c41382031aca 0x211c15982e10f62) (w 0x10c42ba80d91afa 0x35cc48d81b91246 0x2344493845f00ca 0x18f40ed4d6590fa)) (q (w 0x10c44914d7d8606 0x37c3b8891b0372 0xa2c44b806508be 0x6e662781891aca) (w 0x6e4001857d189d 0x19742e484e48373 0x7c43628b0f0bce 0x150c574854103ee))) (q (q (w 0x22a431285b10a5e 0x15a42bc8573114e 0x35962b58518989f 0x6244578c4f0005) (w 0x15e40014db18372 0x36ce0c481b9115e 0x13942e5843f0bc9 0x2c3c3f0865d03c6)) (q (w 0xeec2ce47e18b62 0xb4c2e585e50bce 0x32942a083610fc2 0x15cc44f88a90a5e) (w 0x16c431485690afa 0x22bc0018db3114e 0x6266d881890372 0xb220dcc5b90591))))) (q (q (q (q (w 0x161c47343bb8b8e 0x7cc460459d8b0a 0x17aa1ddc3bb0b72 0xef40d447e18472) (w 0xa4a460ca3f0506 0x16740c4831b0776 0x32960f985e68777 0x331c44b4db18b72)) (q (w 0xbbc4238db10592 0x30b62e38ceb185a 0x25ca571c23915c5 0x6e433e43bb8776) (w 0x15841cf821b035e 0x171c6758c2d1862 0x180430e89b911ce 0x6e62ce83bb0bfa))) (q (q (w 0xa4a1ddc4b71215 0x87c50545fd8636 0x26e60f18b830512 0xb543b48a211041) (w 0xb2413385cf0e1e 0x36b43ce4a0b8566 0x15bc29585391443 0xacc2d385b91416)) (q (w 0x256622f8959030a 0x26449984390a39 0x90c3b787850eb6 0x17b465384d903e6) (w 0x16dc06e80d309c2 0x235c40f83f50892 0x142428882d514da 0x564651883f190e)))) (q (q (q (w 0x256448a89171186 0x124c23c864f0972 0xacc30e831b08be 0x26628a86370312) (w 0x237c32d8da91805 0x117c04c85690b22 0x2b4204cc2b30c3a 0xeec47044d98ade)) (q (w 0x25663cc84d88777 0x99c33b870d0b4e 0x2a9c4844a0b830a 0x187432d83bb1416) (w 0x238432d8a0a8777 0xeec327859111be 0xacc30e81b90132 0x62204cc637190a))) (q (q (w 0x2ef204cc0990bfa 0x14741fe875f07a6 0x2f1c08d89330932 0x1b4c49f87851b0e) (w 0x1dac3b089970d96 0x347c27080d308fa 0xacc22f8da9101a 0x6240ac886910f2)) (q (w 0x18dc32784b710e6 0xa4c43685910c3a 0xc6c642809910ee 0xa6204cc1b90312) (w 0xb220dcc1890636 0x2640dc43bb8bb2 0x1c3c3648d408133 0x7c42f643d384ce))))))) (q (q (q (q (q (q (w 0x2ba42a183c107fb 0x20722ecc58b0fba 0x215c04c45fd829e 0x2ba41fe85428133) (w 0x2ba40f885428ebf 0x26604c81b89417 0x6e6574860f1819 0x2b4631b84b90c9d)) (q (w 0x19dc1ddc5b90775 0x2b4430e865b177b 0x124c1d6861d0a2a 0x20fa601c09908f2) (w 0x2764693881f1ade 0x35cc447865b0c62 0x27660c4861d08be 0x29f2616c19b0ac9))) (q (q (w 0x318421685a706f6 0x85c10d85eb0bce 0x14a46d882a303c6 0x16143bb85c719d6) (w 0xeb422f898c94fb 0x15ec6428a7d10ea 0x300c4ec887514be 0x35ca4c6c099075a)) (q (w 0xbec0f149d988be 0x30c64ec80989807 0x30c4484861d154d 0x29f44b94aa7931a) (w 0xeb43a080d91282 0x297c22f80650c3a 0x2a9c43a857b075a 0x4d23a0c099131a)))) (q (q (q (w 0x183c3ee85430d8a 0x162c2d8861d161e 0x1b1642b8740826b 0x1b1443e89d91ac1) (w 0x15fc61040998132 0x1d061598dac8d8b 0x36424a0c2830ac9 0x5545fb498d8c66)) (q (w 0x80c4db49d980be 0x308632f8cfe954f 0x339a618c6c31b0d 0x305a663c5090a22) (w 0x1540814cff82b2 0x349e2848a2a9a3f 0xb5433d8c210cf9 0x6960d281c89843))) (q (q (w 0x2a1a188c1ab0621 0x1522543c5bf18da 0x175457d4c6d83ee 0x358603d84148bab) (w 0x7226b7c17f04c1 0x19041884d73833e 0x44e26581128623 0x2de05b84cd08ed)) (q (w 0xac612d87950562 0x24c04882231aa9 0x9e0138b6e8123 0x30ea049c61d19ad) (w 0x163468b44cd894a 0x282630f8a0896df 0x14fa42fc56f10bd 0x187c672453f8c5a))))) (q (q (q (q (w 0xda631683689877 0x317217dc64105f5 0x18946d54c5d8b0e 0x2d2619e8b4899af) (w 0x2e7a5d9c1e91765 0xce41ad4b9f88ca 0x33962b9882a86b7 0x2ed2687c57b1a1d)) (q (w 0xb445ac4bb58676 0x1c16281870496b3 0x30ca610c6251841 0x8740484c338676) (w 0x2e966cc8ba48123 0x23d20d3c1a71419 0x61423448f58ade 0x176630f85d888d3))) (q (q (w 0x29420cbc53f032d 0xd3c263453f8ada 0x28361708d1a898f 0x2632528c28d0131) (w 0xb9c6494d178c3a 0x289c6304c938cb6 0x3214169821b042e 0x2d142e38ceb0972)) (q (w 0x124c23c861d0b0a 0x205c6828886944f 0x18746498a27131a 0x1945304a278312) (w 0x3212649c6cb14c3 0x223c531857b14fa 0x37c6c74a7d875a 0x347453e8d1b80ca)))) (q (q (q (w 0xbbc6414a27944e 0x2645288a2694fb 0x16445fc8d6a944f 0x624651882f0cb6) (w 0x33fc0c44ca3910e 0x3646682881c9aab 0x355432d81891392 0x36ae25b8c949aab)) (q (w 0x341440b4db38c3a 0x196c4e481891b66 0x2645288ca31aaa 0xc3e18786a89947) (w 0x12e42638b050c9d 0x124c23c85151756 0x20bc4f083ad0c3a 0x117c032843101b2))) (q (q (w 0x346c448865b0c62 0x2645138a511946 0x27862d88cb08863 0x174621f85d10bd5) (w 0x289e0aa80610209 0x2eba4acc9590e19 0x1b9c2344a518c6e 0x30cc2ab446993ce)) (q (w 0x6246ae8d5a960b 0x181c30982889757 0x26662c68998975f 0x18a44b98ad70591) (w 0x225a619c98715af 0x62404c8c3319fe 0x10c45d540998862 0xc3c67540998132)))))) (q (q (q (q (q (w 0x1b02187c65b1aae 0x60c13244318d66 0x2eae02083c88d67 0x321c1698093198d) (w 0xa5a651c631106e 0x86c35f4cb19866 0x174c1654cc799d6 0x1f02165c52f0b02)) (q (w 0x13fc27a87bd001e 0x1f062b9890a8ba7 0xf64675881310b9 0xa6414b8003130e) (w 0x26432281890636 0x158430086788313 0xf6414185b91b62 0x190432d8ceb0b8e))) (q (q (w 0x1b140fb8ae89aab 0x15ac43b46c58a5e 0xc3c4174d5790ea 0xb4c5b581e2861f) (w 0x3c41a4b6b8c52 0x36c656888f69ab7 0x2af26d9c98511b9 0x33c255ec065030a)) (q (w 0x33c60c289d5126e 0x92c0698c4104c9 0x24ee49d80fe9b6b 0x4c133818b0001) (w 0x4e4ea8b8c8003 0x2e3647b8d1711d9 0x20fc66584f714d9 0x4f40a3852716b6)))) (q (q (q (w 0x2f423789ce9997 0x36de14788889a2f 0x1b442c48a071719 0x33c44d44b8d8c66) (w 0x36ee2e585ea9b73 0x1b044ea893f0b3d 0xa4244459f8d86 0x7d26dec3711586)) (q (w 0x7d617f8335046a 0x189c32d889d12b5 0x22766cf87b085ff 0x4a6cfc2450511) (w 0x12c44c94dbf8af2 0x14bc2c189fe9b83 0x371610b81e29b87 0x271a688cd110d8d))) (q (q (w 0x62e0c5865706a6 0x234a32bc40906e9 0xb3c3a549c7817a 0x18cc2c48a06859f) (w 0x35b63138d6c9b8f 0xd026e4c2310395 0xdc41b5800d001e 0x3c1a2848e86e3)) (q (w 0x22160068009110a 0x327a68fc0dd1a3d 0x36a44eb4dcb8966 0x2ae606f8ab89b9b) (w 0xf961f083e50a25 0x27a071c46701c5 0xdd44414dcf8112 0x27ee4fd82669ba3))))) (q (q (q (q (w 0x322a6e9c24710f5 0x279c34f4dd593aa 0x375e0d187568d3f 0x2c1c13e82c11a55) (w 0x1b044ea89490cfe 0x37c12380ff0d86 0x37666ea87149a57 0xb041314ddb848e)) (q (w 0x320c17a82f30dee 0x2cdc36186c113aa 0xc0c0ed42c1848e 0x98a37bc63d12e6) (w 0x83416082f7053a 0x27544a48b0704fa 0x91c07f86c30d82 0x54437b889701be))) (q (q (w 0x209c3f187e90e46 0x199c18d8c790d22 0x3502106c9270c4e 0xa761788c830d82) (w 0xb064ad85b719e9 0x209a17bc29d108e 0x33d46d488471abe 0x189c17b889712e6)) (q (w 0x278a17bc8af134a 0xbda391c6270cb6 0xc4c391420d841a 0x153c4b28d7485ef) (w 0x24fc33f827d0566 0x15ac2b889d51292 0x2fb436186c10ad2 0x2ae4123815101fe)))) (q (q (q (w 0x351407f454f84ea 0x191c61e808c8e47 0x153c2b981a31012 0x2de4410454f848e) (w 0x153c4dd87e99082 0x15ac48b454f98f2 0x34ac159891f161e 0x37c0a88bed0e46)) (q (w 0x25e604789789377 0x91c2b981a319c5 0x37c4dd882119c7 0x153c0958c790cb6) (w 0x2c3c15987228a9f 0x5245f6856b114e 0x269460449bb81ca 0x26ec60488309a57))) (q (q (w 0x269432d854f1152 0xb2455c89528a9f 0xb7c3d885cf18b6 0x1f1c49f87d10d62) (w 0x15cc313864712e6 0x316e0c2884c9377 0x189c4dd86f71121 0x18f46b546f78a9e)) (q (w 0x189c4b9830903b6 0x153e2a786f7134a 0x2fb237bc6671ac9 0x1bdc4ddc0d90292) (w 0x34ac2a788a91062 0x108c1d3454f8a9e 0x1f1c62786468def 0xbbc12f89571292))))))))) (q (q (q (q (q (q (q (q (w 0x2694604883119d6 0x313e2a786270e9e 0x1d3c62782f71101 0x834347854f19d6) (w 0x97c14a420d8c4e 0x3646998c9a85ef 0x30c661888048a9f 0x1b162d8857f0d89)) (q (w 0x375a2cfc1850b3d 0x17d424a4c4f81ca 0x338e06f8ce29a67 0x3fa6a2ccf10d85) (w 0x29d26afc0d90292 0xbfc29882eb054a 0x2fb26b2c46d1026 0x219440980e51aae))) (q (q (w 0xbf40a181db0c7a 0xb6c16f882d101a 0x25cc313874f18f2 0x313c3e348658c4e) (w 0x219610688649aaf 0x20c42b580e517d9 0x1c6c49f8c709aeb 0x31c632387d10f8e)) (q (w 0x35d26eec3530d35 0x20c40cb88110286 0x1466333851910ce 0x229c6bac57918e1) (w 0x22a46758cc705de 0x39443382d30a32 0x1466433897d1062 0x261c28c8ad71101)))) (q (q (q (w 0x1a3c106886510ce 0xb6c2848a9e8a33 0x189c4d289730a22 0x25f6632864690cb) (w 0x219256bc0df14b9 0x14646958519041a 0x313c6b445198d1e 0x394313874f1246)) (q (w 0x243a432cc33112e 0x211a487c949127e 0x21f46198897053a 0x201403088e6853b) (w 0x219414e88ae98cb 0x65c41388470286 0x50e28c820d10fa 0x50e0a185190581))) (q (q (w 0x83631886271af5 0x18c46bc8d1305f9 0x8361068142853b 0x2f22160c25b14e9) (w 0x278c3138ceb1aca 0x124c1498da903ba 0x189c32d86310a2a 0xa96152861a8a33)) (q (w 0x204c17f853105d6 0x189c6758bc908da 0x146433d42eb8cb6 0x17a228cc65b0c4e) (w 0x50a432c5b903e6 0xbaa106c20d0a32 0x2ad42e7867b1ada 0xa92175c65b0c4e))))) (q (q (q (q (w 0x2400681e3068a 0x14442848531001e 0x18c4643865b19d6 0x204c17f867b13c6) (w 0x321c4d2865b0c4e 0x8340a182a58c62 0xd14064848e841b 0xdc40078009001a)) (q (w 0xc5a28cc6270b7a 0x2f8c24343178cb6 0x2f263138677188e 0x91c0c28c8d09b1) (w 0x331e3848c8a990f 0x2aba689c93f12a5 0x344c3604d2b80ca 0x3596147888e9a27))) (q (q (w 0x221a6b6c591140d 0x322a6efc82f19a2 0x412620c1511882 0x1ac443d4d119a22) (w 0x321c581887a9bc3 0x9d41494b03848e 0x2cb43cf8ac69bc7 0x36566ca81048f3f)) (q (w 0x189c6394de58576 0x35a63ab8d6898e7 0x181c30586491791 0x2a0e54183b68c93) (w 0x2daa6f3cd4514c1 0x37c49d4b6b8436 0xa440cb8a8b0706 0x243c3608a949bd3)))) (q (q (q (w 0x35b46f48a959946 0xa4406f81090c62 0x349c4204ca38c4e 0x29f43188ceb084e) (w 0x19408186c1121e 0x4240cb8a8b134a 0x35b454a829101be 0xa4406f81090c62)) (q (w 0x377a487cca30c4e 0x318253ec28d1ad6 0xc3c557837b16d6 0x221c032858519d6) (w 0x243c53e828d1122 0x18c44d289871ada 0x50e0a1820d0c4e 0xa52106c2910211))) (q (q (w 0xc3e31389731afa 0x243e3238cf10f91 0x31141978cd317c5 0x182c33b867b1106) (w 0x32253ec6270c0e 0x29c419a4a95801e 0x22140048a9494e3 0x149c5ad874d089a)) (q (w 0x189c170832f19a6 0x2dae2bc890e952b 0xf9e2a483e7091d 0x18f438283d905d5) (w 0x205441e42eb934a 0x1c1c6758949062e 0x91c64382611216 0x256c2d382eb111a)))))) (q (q (q (q (q (w 0x2294313849305fe 0x9861598873030a 0x2f4a175c30f0531 0xc3e47382ff80ca) (w 0x31c218bc0df17d9 0x68c5964ca381ca 0x35ae4bf82ea9a4f 0xbae6b58cb105d5)) (q (w 0x32c60c383530a75 0x16dc4424d6b8af6 0x22163a686270922 0x358e3238d630fa1) (w 0x31163138c451ba1 0x35f649885f5142d 0x37c4a24dd18b86 0x2bc06449458346))) (q (q (w 0x37a63188d7a9bbf 0x21cc1478de71119 0x50c17589090522 0x19ea6f3c14311ba) (w 0x986313865b04c2 0x19464186c117a5 0xa9441e8deb85e2 0x68c48542a5914a)) (q (w 0x50c15282ea9bdb 0xa960a188dd1bce 0xa94446828d04c1 0x50c17589091bce) (w 0xa9655d8a6084c3 0x2aee0a781851bc9 0x26cc42b860f195d 0x215e2c585b1181a)))) (q (q (q (w 0xbac1308caf8c4e 0x376e6ed827c84c3 0x37be1238de78346 0x242c148887301be) (w 0x22340c48645171a 0x189c5fa4b8d851e 0x35b4303860b17eb 0x2e346f184b50c4e)) (q (w 0x50c17582611212 0x223431b8d6c971b 0xbac1308627171a 0x16c43ee4b8d8286) (w 0xd942c78a070c12 0xbac3138261171a 0x2422503c57b04c3 0xbac0a18a07195e))) (q (q (w 0x15a425a8982940f 0x50c1308a0711ba 0x1844622426185d6 0x281e33e867b0b6e) (w 0x296a54ac627152a 0xe0c2fd87391bba 0x1b8c3a2876f0fca 0x327c67886951152)) (q (w 0x19140a186270cce 0x226c17582610966 0x2a54433889f030a 0x50e17582610966) (w 0x19ec5f186111105 0x1a5613680c70cfa 0x50e175820d0285 0x193c106c3bb12b5))))) (q (q (q (q (w 0x12cc18d82930c92 0xbac13081430c4e 0x8421480a08777 0x178c5f1802702e2) (w 0x12242208b5b0a02 0x1a523f2c8850922 0x261c3f246958c4e 0xeec0cb86958d2a)) (q (w 0x192432781430636 0xbac13084b30c4e 0x220c22e89308287 0x24fc3a383b50692) (w 0x19408286c10d8e 0xe0c54a88a71996 0x189c324864f1aee 0x1a521ddc8df0966))) (q (q (w 0x193c1dd81970522 0x50c25986270c92 0x26120a1c2eb04c2 0xeee2c58c0d0c0e) (w 0x189c1b885191991 0x335c00683448a33 0x220c68b86cd0c22 0x50a28cc3710a32)) (q (w 0x50e17582610776 0x26143038c0d0c91 0xbac13081430ad2 0x2fd453e82928287) (w 0x12cc303860b0c6e 0x1a563ab86c08777 0x1f9621480a102e1 0x189c0a183bb1ad9)))) (q (q (q (w 0x30ea1ddc2eb04c2 0x50c1dd87ad0c16 0x22220a1c2eb04c2 0x19e45818d790c7a) (w 0x21343e885a70d62 0x98632d818518c6 0x222469380ef18a1 0x23c4130886f0516)) (q (w 0x3be0a181890e9e 0x21344d18ceb11e1 0x2c82130c5a70b72 0x349c29f88890b86) (w 0x22244ab883885d7 0x33ac59082ef0612 0x279c17588f10b8e 0x318c3e887c70e36))) (q (q (w 0x50c0c480ef136a 0x24fc06f849a81df 0xeee32382eb8f8e 0x50c34780ef1141) (w 0x1b446f440ef8312 0x12e464f467991ee 0x23bc2bd8944910b 0x268e1c181890286)) (q (w 0x268c4448bbd1b61 0x3bc368849311e2 0x23b432d88d911de 0x124c44281430312) (w 0x23b407788f70da2 0x6240a188d911de 0x221625c898281df 0x140c1778ca31071))))))) (q (q (q (q (q (q (w 0x62469388f119d6 0x191c3e389e70286 0x13d45d349a38aee 0x196c33b85b714fb) (w 0x329433e4b0389fe 0x13642e185a70592 0x24dc47885930a7e 0x191c3e389e70f92)) (q (w 0x2c0c4da81850aee 0x23dc46c89a31112 0x6240a188ef01de 0x19f42268864971b) (w 0xb2427a85b9174e 0x222427f8b8d0b8e 0x3bc47788d91346 0x21960a1818911ee))) (q (q (w 0x20e24d1c5f91551 0x97c1494b8d8a06 0x24fc1bd8b66977b 0x66c36085651292) (w 0x2d9e06f8a8d0206 0x2c0a5fac28d10dd 0x6240a18c458c3a 0x215a077c0ef10ca)) (q (w 0x10b429348578c4a 0x3be40980ee90cb 0x364c478882511dd 0x328e0a1818901de) (w 0x21bc0c282610cf9 0x222431e828b1af2 0x6240a188ef1946 0x204c0c481430cf2)))) (q (q (q (w 0x19e62e787e084c3 0x68c3f0c0df1ad1 0x136420083589947 0x1a5c3cc873510be) (w 0x1641338db50e1a 0x36a440c8abb00aa 0x6240a188b70566 0x32960c280ef075a)) (q (w 0x2224146886f0cf6 0x23bc32d88a11946 0x19e2657c1890286 0x17c3fc89e308ae) (w 0x171c177888916ce 0x32bc4788ceb1aaa 0x2b640ac865b0da2 0x1a3c07783ad11ee))) (q (q (w 0x62413088a111da 0x36624f1c8130286 0x1f42167c73f059e 0x31441908caf9bc2) (w 0x9844508247062e 0x33260a181890af2 0x15e40d18c55168d 0x13fc5fc8a7c9997)) (q (w 0x2e3253ec65b0b0e 0x21bc53e88f11996 0x22844f180ef1992 0x6240a188ef04c2) (w 0x62462289e294fb 0x50c53e88f70286 0x32944f24a7d8312 0x140c41c8147109a))))) (q (q (q (q (w 0x228458189b5030a 0x278c53e888904c2 0x9860c4814311de 0x171c4f2ca3f07b1) (w 0x984478858719d6 0x22244f180ef08a6 0x9860a1818914fa 0x1b4447b84b714a1)) (q (w 0x3bc53e888904c2 0x204c0a1818913c6 0x50e0318dc881df 0x98633e85a71099) (w 0x183c16f82db15d1 0x278e2d88c0d1366 0x152a528c23903c5 0xcf424a454b82a2))) (q (q (w 0x89c5cd433b8676 0x29f62e1853e867b 0x18665ce86190251 0x1682574c18504cd) (w 0x33ac48f45a180b2 0x166429f891e9607 0x1bbc1088bfe973b 0x8465ce853f165a)) (q (w 0x229a29fc5c3142d 0x227a50bc8a90ad6 0x29ba596c8a70aee 0x31b41f34a6f8706) (w 0x2e76012819487cf 0x37025fcc3491681 0x10c1e24c6d82de 0x3b41444ca5879e)))) (q (q (q (w 0x16e02d812c9993 0x4b606c813f0205 0x332200cc1870031 0x28e40f14187835a) (w 0x198433182fb0abe 0x171c4e98af50c1e 0x1a2448642fb8606 0xc0c581892b09f6)) (q (w 0x22aa51cc8931202 0x13ec4864b038d1e 0x240451c8b031993 0x2c0e14688789473) (w 0x277a665c6e9193d 0x15ec1a787630bf2 0x347448b4d17830a 0x12a447188f31a2e))) (q (q (w 0x2c0c2cd8ccb095e 0x249a581c9011126 0x28e648f8b031472 0x70a581c6211ad9) (w 0x1de2693c5bf05d2 0x14140068009001e 0x335c69383d9084e 0x27544cb892d1046)) (q (w 0x19448b81050d86 0x564321859b1a2e 0x166e346892b0cb6 0x238c411c4af1969) (w 0x166e346892b0b36 0x29d41ea82451919 0x21e448b8531030a 0x1a34495492d851a)))))) (q (q (q (q (q (w 0x29042b4858b125a 0x166c479862108d6 0xa3414788791156 0x166c4e589268b37) (w 0x28e444989010a9a 0x2c3c62d8916925b 0x22ac1458d7910f2 0x249c496865b0d1e)) (q (w 0x240432185970b36 0x166e51c854d1126 0x3322496c0650201 0x22aa2cdc9010b36) (w 0x172459c49cb851e 0x2816502847c8b93 0x61418289e907a9 0xc62182c5990ade))) (q (q (w 0x101c0384319833a 0x24741f988e887ab 0x106a2ccc91311f2 0x34ec323441b9a66) (w 0x14341d449e98576 0x13c0d74a398946 0x2c2a59cc5610abe 0x19d2306c6070c1a)) (q (w 0xb1427682630e16 0x314e6298ae48e17 0x316e0c1835113b9 0x23aa646c0d717d9) (w 0x303447e4cb581de 0x297c50d88749993 0x17e41258ca69437 0x5540a387ec994f)))) (q (q (q (w 0x20c40a287f29a4f 0x4fc4a74d339a4e 0x34ee436882d101a 0x78a6b4c04f0511) (w 0x1e1a6c9c2f9175a 0x6244384d9985be 0x2643684db190de 0x15cc5274099920a)) (q (w 0x19ec159889c9b93 0x1ac467888fd0c4a 0x293c3e887c900aa 0x26f443888bb0c8e) (w 0x37762bc8cc8913b 0x227409f84f71075 0x166c14789051bba 0x206c279865d04ea))) (q (q (w 0x2f9a44ec0ef09e6 0x62447e8dbf1bba 0x2644de8db10b4e 0xb8433d86251b46) (w 0x2274637865d18e6 0x22746398cb509e6 0xd0204cc65d09e6 0x32dc4cd80f913ea)) (q (w 0x12945c584cd152a 0x2412266c09908d6 0x133443888fd16d6 0x2dac47744cd851e) (w 0xa3c266886f11ee 0x2e72266c0ef0516 0x105433e8b4105be 0x111e22383610b7a))))) (q (q (q (q (w 0x26422384f9174d 0x266e09e8a4e913b 0x33401a8d9311e1 0x80c2fb81011a46) (w 0xacc16f87b115fe 0x31bc33e865f1032 0x2e9c2de86770c0a 0x1b2c35889e709f2)) (q (w 0x19432387d10f8e 0x26444e88d90afa 0x190c43788b70c4a 0xd414788f6806b) (w 0xa2c13a859b11d6 0x146201ac4cd01de 0x241428cc4a509f2 0xb840fa8c208c0b))) (q (q (w 0x4fc0a2881b0ff6 0x18144cd8625149e 0x1464280883b051e 0x15a44f141f58132) (w 0x31b446d46058c4a 0x227602f80650ff6 0x146444e860503e9 0x18441f341f58132)) (q (w 0x16f433b867d0c1e 0x14640fa83710e4e 0xa2c2668625006a 0x14c201ac0ef0132) (w 0x1b1439f41f58ab2 0x236c47f88fd0c4a 0x191c63185730af2 0xf9e0c486c90f9e)))) (q (q (q (w 0x15e447e824118d1 0x9040e744cd8ad2 0xcb4045823a839f 0x236c22a81ce8117) (w 0x41402f87fb00ca 0xa3c482828b07ce 0x191a0e7c0350312 0x243c47e451994aa)) (q (w 0x236c22a84cd039e 0x41402f80650ff6 0x21c4147890507ce 0x73e01a81890516) (w 0x1f44358871f14a9 0xacc5fc89ec87cf 0x1f5c312808b066a 0x191c3e483e702fa))) (q (q (w 0x6240a687fb027a 0xf9c22c84cc87cf 0x20ec180828f120a 0x206c0a6813f0ff6) (w 0x624145887118de 0x23f20e7c1cf006a 0x11562bc83e78b62 0x21c43e48dbf07cd)) (q (w 0x6240e785a70516 0x62422a8647006a 0x24120e7c1cf006a 0xd40c481cf051e) (w 0x246c4ea8204839f 0xd2429e420599e2 0x8141f3c5f908fe 0x33c448d899713aa)))))))) (q (q (q (q (q (q (q (w 0xd4147828b10fa 0x51427e8846840b 0x17c10286c3020a 0x8160e7828f100a) (w 0xe4c62d80cf1a19 0x14ac0808419006e 0xee41da85f70bea 0xd3c68b86c30e8a)) (q (w 0x33e032818919e2 0xc9c5d7821f0bd1 0x19f404586770f62 0x33c48d86250b7a) (w 0x127c42387f511ce 0x149c27e84f90956 0x110c0b788d1006a 0x814145887d0132))) (q (q (w 0x19f2045c1cf051e 0x2d2c5d280cf8662 0xe2c1cd84ab0a4e 0x15bc2bd892311ce) (w 0x278a102c5691236 0x22c2b482050c4a 0xa3c01a84790132 0x13f469d408b839e)) (q (w 0xa2c3e48cf1040b 0x191c0e7808b0faa 0x20fa198c08b0faa 0x194527813f09fa) (w 0x1f5419888df103e 0x29b2198c1cf0116 0xb8404c84f913ae 0x286a1c9c1cf0662)))) (q (q (q (w 0x2f9c4cb893719e2 0x22c3ea80350726 0xcc463785a70516 0x48c0788c068663) (w 0x2417c80cb0072 0x73c23c8099001e 0x16f40b680350516 0x19ec32f8c6f0b7e)) (q (w 0x73c27c862505c2 0xd2435885348073 0x15a432389bf0fa2 0x19f415982df0372) (w 0xa2c04585b10c4a 0x81201ac0350662 0xe401a886d0afa 0xcc4145808b039e))) (q (q (w 0x13e45eb8aec806b 0x73c04c828b088e 0x5bc09e808b006a 0x1ffc48787ee8073) (w 0x5bc01c828b17ae 0x33ea01cc08b027a 0x264c3e140cb80be 0x33436588350196)) (q (w 0x191c25187d109fa 0x3c00480f9068a 0xe457e84f9001a 0xd425586430132) (w 0x26a01cc08b039e 0x24515834101f2 0x26e255800d001e 0x2bf42db80cf02ed))))) (q (q (q (q (w 0x15a425585730136 0xd4045809909f2 0x33f40e34035839e 0xd601a80388117) (w 0xe6482857911f9 0x2663938189174d 0x3d204dc44d153d 0x2d52067c4a309fa)) (q (w 0x3ac1a040f58c0e 0x8fc05340f981e6 0x5bc052417788ae 0x14bc2c0855e8373) (w 0x13c35f41cf8c66 0xdc424342058456 0xb0c6b742df8c56 0xc401985568663))) (q (q (w 0x2712018c1bf0206 0x1e3a0dfc62f018a 0x62444443938d1e 0x16042a343b99116) (w 0x18c4fe81ca8887 0x32c467e44478462 0x1c1c3c988ad10f6 0x11562b6852b0dc2)) (q (w 0xaf4032879f1272 0x23e41c188f3116e 0x228224fc8ef188a 0x127e24f84cd851e) (w 0x2fd229ac3831279 0x3645c6449f893e 0x183c3bb449f893e 0x17aa29ec6371322)))) (q (q (q (w 0x16142e38459047e 0xaf40a384470ff2 0xbbc18183d91142 0x140c41c81850af6) (w 0x111e07788f90a7a 0x2fd229ec0af01ed 0x23bc24f88f1088e 0x16143748ad0888f)) (q (w 0x127e4788493075a 0x2ebc4f38a7d0d0d 0x14d415e80cd08aa 0x22840ac80ef11f2) (w 0x20e40cd8315051e 0x21bc0328aaf0f3e 0x23b424f8383051a 0x18dc47988b7088e))) (q (q (w 0x13b4558444791de 0x345c2fa8d0088ab 0x142c2828a9e893f 0x16f607788708ab3) (w 0x187c2a38c6b0fb9 0x2ac1c745bf8b16 0x339413f82790066 0x1c6c0d181a71242)) (q (w 0x163c5a240ab8dd6 0xdfc1d941a78c3e 0xece231847c871f 0x1c322c7c73d06b1) (w 0x11a6123870708d2 0x18160c28a69093d 0x29d2362c155171d 0x121a38fc2550c52)))))) (q (q (q (q (q (w 0x16245b1489d8c5e 0x264631084868b13 0x24ba2c4c6330b11 0x18bc60e499381de) (w 0x232e22c88ca9337 0xc924dec0d714b9 0x1cc4295892117ba 0x1cc63e389e70fa2)) (q (w 0x314a4dfc0671b9d 0x16142f549c5858a 0x27f60c28db493eb 0x17220e5c0e90395) (w 0x188464f45c98742 0x68c29582ec9437 0x29a60a78de485db 0xa9253ac1a3157d))) (q (q (w 0xaf46ca42a5848e 0x162c5184a7d82b2 0x2ac612d81e29463 0x2faa4b6c06512d9) (w 0x3a45634abf80ca 0x5445f640e980ca 0x2bb60a88a4e95a3 0x2ea25a0c52b0ec5)) (q (w 0xb141334b558c5e 0x2d562378b5496c7 0x266a5b5c2b70631 0x19c1e44395872a) (w 0x1a5a4cdc457073e 0xd6439a86a104a2 0x77e2be81de84a3 0x48609082a70251)))) (q (q (q (w 0xd72153cd2d04f5 0x6145a0435d87ee 0x187c297844287ef 0x217c0d189ea8887) (w 0x1d92350c56f0a56 0xd6a3b2c5f30bf2 0x2b402a80650806 0x2f1c082811b0906)) (q (w 0x1b24356876901fe 0x27ae30e8da48807 0x21f25a0c5bb1a79 0x2c2424d4aed95da) (w 0x2c2606f893f1832 0x21fa5c6c223012d 0x162c5204b8f81de 0x186c0fa84a2973b))) (q (q (w 0xa4a0fac281050a 0x18c44d881f5053a 0x12a443f8a410cb6 0x2f220facb9d08d6) (w 0x109c2828a9f196e 0x12a42358b9d03ea 0x7d643f865b0c62 0x7d60fa8b8f10e1)) (q (w 0x78a140c065169d 0x28a42ac44a38442 0x15642db8968969f 0x21fc0fa8db10c8a) (w 0x3fc4a386c083eb 0x25a600281b0928f 0x36725c7c0050191 0x20ae19a82271056))))) (q (q (q (q (w 0x72204dc4410135 0x4fc5b84ba58462 0xc24544882c9753 0x162c5a24bc985de) (w 0x187c6504bf58c3e 0x3076256863517f3 0x17b42f581fd0945 0xc1c5dd44a38546)) (q (w 0x311606c882c9843 0x19a63188b130cd1 0xc62589c2cd0669 0x147c4fa4c53849a) (w 0x21dc2e389d31996 0x5b469f886d0f5e 0x316e43e8d9d10e2 0x7fc19584cb0249))) (q (q (w 0x179c33484210a26 0x1c844fa8a0d1762 0x171c4e985850a5e 0x21cc0fa86670eee) (w 0x1fbc34a8a5c8997 0x2c4a34ac0df08ae 0x1fbc34382410b9e 0x1b0438d8a5d1792)) (q (w 0x37c49a87570eea 0x21bc0d188730c62 0x1ebc43685911662 0x21c462d84cb10ee) (w 0x292a4fac87d1b3a 0x17ac54f85cf1682 0x198c330874b07b6 0x5a43608d8498d3)))) (q (q (q (w 0x1a5463489f50eae 0x1ebc0d1886d0b22 0x316c43984cb10ee 0x21f44388d9d01be) (w 0x15d4257886c8997 0x187c2c585530c9e 0x1bc04688750bee 0x1a1c2e185c710ee)) (q (w 0x1b04177894913ce 0x35c02f8a5d151a 0x57c0b4882d0fde 0x13ec4398631027a) (w 0x20aa34ac87d0996 0xb342e388770aea 0xbbc37386870b9e 0x1945628a8d0d8e))) (q (q (w 0x35c27d88730292 0x18c4265850f105a 0x1ba415c69510fa 0x25244f38bc9164a) (w 0x29c63383ce93eb 0x14c1208457170a 0x1b0452e81030fde 0x21dc30f887513ea)) (q (w 0x12bc5208ccb192a 0x1a54415886d0b22 0x35c27d88730292 0x18c4265850f105a) (w 0x16145a7469590fa 0x3252415c5c713a6 0x5c3514b25895e 0x155c37a8ba1070e))))))) (q (q (q (q (w 0x17dc12781e50df2 0x1d1c13e896d0392 0xbd44a489e70dce 0x2a3436086c705e6) (w 0x21b40328ac50aea 0x68c34a85ff164a 0xc6c43c886901ae 0x20b40a4882b10ee)) (q (w 0x132c27d88730a1e 0x5e43e8d9d10fa 0x10c2265c6211b8d 0x17e455680db0342) (w 0x1a5606b89888343 0x9342e282c70b29 0x27d413e8b810ca2 0x251c109894913ce))) (q (q (w 0x21d454686c10a56 0x15a42c58065158a 0x35b4520869510da 0x139c24988790c42) (w 0x5c406815103ea 0x68c31884fb10e6 0x21f46ce882b10ee 0x162c52f8280858f)) (q (w 0x16565928b4510da 0x1fbc1a48cdf14bd 0x4146c38c4b00a6 0x21d44fa86c10ec2) (w 0x16542ff861f0c96 0x5446ce82c710de 0x13ec4398017101a 0x21f441588770c62)))) (q (q (q (w 0x118c0d08bfc858f 0x265c3738ae5031a 0xd3c1a886c30d8e 0x1941408575020a) (w 0x12bc254886d10de 0x20ac43b81a3058e 0x13ec4398d9d02a2 0x203443e81f510d2)) (q (w 0x29846cd418d802e 0x1b2c0c6887110fa 0x21f40fa8ae10ed6 0x6344388017101a) (w 0x3672163c86d10de 0x21cc0a8845501be 0x7d443782c7096e 0x21c400b880d10fa))) (q (q (w 0xbbc33442c7831a 0x1ebc43b85c716ce 0x21c46ce864d00ca 0x54423c896f031a) (w 0x5c40684b310e6 0x3252163c87d058e 0x37c3d7886d0eda 0x332c43b80171b3a)) (q (w 0x634438887d058e 0x158402786f6802f 0x30ec2c0852f039e 0xb34091404f8c66) (w 0x18d8222 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244631740855199448113017634822),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,1878060425221546037),(11,106114952658996),(12,15975335268779036835845),(13,139103590424733),(17,846764701413228677),(19,108313439338637),(24,7261795921103141254763217124851719),(26,139103321989303),(28,1117018066275606614),(29,4990064567963310287404148496711814),(39,9187550532427633664214),(45,12101532542244949114885),(54,13422952585),(55,1612349146651205687),(58,8560302678878136615108),(64,126458200121478),(66,153933574184968),(67,963857187447693335),(69,402911936814960925253049631290872893079556),(70,1396146124410372127),(72,609136323133382041685091147919),(73,139104932700348),(74,113260906021007),(76,9335034403677772824780),(77,1013429776953016372),(85,324041769438183791398419065406926021047017667811467268),(86,1531274456545288211),(91,117661972979867),(92,235847391821832),(101,153933708443665),(103,4990029900805916650421184577552518),(113,188022327271443),(116,3726571094801736007702),(119,2072663),(122,1130522268155822230),(124,968382234062151812),(126,3394583760613008392200),(132,1139547607808778304),(133,1585381974309830688),(134,8523368657784785150088),(137,102265185853586),(139,123707138146334),(143,1135017063770292289),(144,623979814880775734392358338700),(150,1261055726500159496),(151,1117010913141383191),(153,716158662549340300),(154,9335174023512558469308),(155,1135023660840157249),(161,10920940906133837873169),(165,711654512695975969),(169,8523413684433733386406),(173,9076820505846399418518),(186,74357498236005667501957255),(187,7416370328337436999816),(188,139101979811997),(189,869283245211238428),(195,74357461157846294518292615),(196,16979255381),(197,107605761608481293115760645),(198,58337570662403731816161428),(203,139102516584605),(208,45633423802375),(210,10920940922625371209735),(211,136904567357641),(212,127007083511974),(218,1819512527936503857),(220,68009752068149049088393352),(221,127008761372873),(223,1013428127954018461),(225,139104932954300),(229,3837138959907057483784),(230,1031441426750709908),(232,125908511531209),(233,169329153187885),(234,227054990303287),(235,307041168638452088749129302044),(237,1139545958608519357),(238,864795044384989340),(239,1333132015054487588),(240,1477237857751474244),(241,12483674284),(245,307041168638452088749129244700),(246,10920963441173062778888),(250,136901278269492),(258,15504023687),(260,135255903707313),(262,139103859024055),(263,8449581677641186459844),(264,59487618020630001987182269152577003586),(277,15504023750),(285,106115355779217),(296,144293682010075064224725958783734877569028),(297,125351037239326),(304,9334899244554345291812),(308,3837138961006569111560),(312,1477237857751474246),(315,23958126600),(320,436895897998622749),(333,855784546461073558),(334,139104932602047),(335,1491011),(336,269902968788186869195566759980),(338,391853303447068708),(339,6287809439765410196378456122703894),(340,74357940935336641697374386),(342,9076897086833086128283),(343,106115557138606),(344,41543324348218522390642658449754120375),(348,9334903781686459678748),(351,9298059818841827450941),(352,9335151503865019850935),(356,139104194322604),(357,136904701681871),(358,106115557081245),(359,1139536614907257025),(360,103915996954781),(361,139100905971886),(362,139100905914525),(363,1022440824767094985),(367,8449590689239293116622),(373,207263780880439),(374,32644834516288609951547428),(379,16644489269),(380,106115691372716),(381,1108013067185692855),(382,12953575596),(383,1261055729319026719),(386,481941791756042293),(391,84633957858870504177803295),(392,8523220018653901873302),(395,544992735355396128),(396,262463237744594294381683556356),(398,118210922348574),(408,1387177408264028205),(411,80273342496835),(413,22951944259),(414,869298092913451057),(416,108311694327940),(417,109411205955716),(418,116008275722372),(419,124804368744580),(421,262470492295739760873408970758),(428,11953868503918762827780),(429,30225949719762040749342724),(430,11953940565911451246596),(435,7969952820925856006277),(436,8560320698774204096645),(440,1031444175731146949),(441,954875284611965060),(442,1026932878649892996),(443,1026937276696404100),(444,1026937276964839556),(450,119998505561551667107905540),(453,1117012568382709880),(455,99135754595081671299113028),(456,544992735355478047),(457,7084207323526202335329),(458,8080633280419975307398),(465,188022327394323),(467,963883583378350214),(468,1035941177416278150),(469,1035945575865442438),(472,869299194304921745),(473,186923151433747),(476,1139528367697477686),(477,544992735355519031),(483,9076870067985173766183),(485,11363757359288130379812),(486,9187519004480523280566),(489,3210026235790146961439),(490,9887945740058032709636),(491,139103792062657),(492,12819292332),(493,127557242003632),(494,824256599887757462),(495,15053020595190753755202),(497,112709740839044),(498,123159665287326),(499,102770059001129490444623923),(500,113809252466820),(502,1387177408666705956),(503,120406322233476),(504,9076770979996205637767),(505,1031448024021803144),(507,3837386693623106936882),(508,2990417),(510,1062977069368320165),(513,129660983916861619886620701),(514,869294795519344656),(523,1139536613296603300),(525,886468435123296013549608493126),(531,139104731390142),(536,1265541735216627734),(542,9298172442926567202940),(545,1121523316177797284),(547,75264044941172009836642377),(554,4612077878326361038870),(564,11400551763843150684164),(568,1108013067185963206),(571,981902380739747986),(573,257519336601526065335468851208),(576,37782916805584029322084412),(580,118761551593620),(584,1139540462594072724),(588,1012738319093439253098075930628),(591,1531279404348022837),(593,1044949475578585264),(605,1333122667527831569),(608,9076870068533722341521),(609,8322375780),(610,12986944727088527310875),(611,3800484193329906098249),(613,136904701550793),(614,1121512867729408064),(618,74356870862035935812698271),(620,1603340847884836900),(626,981897982156210240),(632,6896266878942124277324317242474500),(652,4464580490782197588004),(662,13208413748962578186278),(664,15436906723),(666,3800421132486070943752),(667,107599010100150317097918532),(670,963857191810539654),(671,108207678867607536974618697),(674,1062977070777794724),(677,1261061227816607773),(679,391846156487090205),(682,544992732738011144),(684,118211191668788),(685,13135468948547038912565),(686,16040648871),(689,12080947341),(690,1071984270166769830),(708,75264155684696749931675782),(711,15052921508301967499268),(716,76167344708611022822998088),(717,7181353014),(718,128108607766600),(719,1265567026467217430),(720,1842020080779714569),(721,391851654850535432),(722,15052993570294320373764),(726,1639370194458083372),(727,487302628465918862921509003406822796001284),(734,139102583685172),(735,9187509997279993299076),(736,1135037413527748780),(738,201218077605934),(740,9076843046387612049615),(744,1044948926493753519),(745,123708749807668),(746,1044962122512392367),(748,75264340165662031079874740),(751,135255568162993),(759,14020088505352483135548),(765,1540287703248609299),(766,1008892084880941089),(769,8560320690527531335812),(770,454910296507998261),(774,9113547359708362563741),(780,4949472508331601155733217174855828),(804,9335174033409236967624),(809,15385147558010829815834),(811,1026935627428962436),(812,106115489849489),(820,9187550532977523408993),(825,169328347815965),(828,127557308899473),(830,16980476092),(831,169328817659957),(843,1751936540138848260),(844,1135044007576961088),(845,1769950938648330244),(846,1787965337157812228),(847,124825391359385098349092908),(848,3800484181234002878517),(849,1823994134176776196),(850,1842008532686258180),(851,7748447747163028619411),(852,1139548157161939118),(853,125358754791454),(854,3514653),(855,1769972931565568044),(856,3547445),(857,169328347856901),(858,138553565610014),(859,16779108542),(860,3219725),(862,1135034664748851407),(863,15504023718),(866,18791014417),(868,3514649),(869,3547417),(870,1031443076219117701),(871,3416349),(872,139104663568468),(873,3547421),(874,3383583),(876,5030552625516973389041000359534712),(877,1099008066954502340),(878,98966717595700),(879,810739199237718068),(882,4095654608808867905580),(883,3481897),(884,16712114407),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,2515281263158786803703400460992540),(891,117661167575174),(892,32038895664264827462058000),(893,1261144248528338976),(894,1013428677374386333),(896,1013427027637182621),(897,14942340130748496445506),(898,13691510880),(900,2531609),(901,37783433354946639397535773),(904,238051045859381),(905,125356473065558),(909,3547447),(910,1135033008500695079),(911,1139534964633034933),(912,9298230997419579277484),(913,270246217769025558),(914,14462535618802949144606),(915,981902380337037398),(916,137455665529022),(918,11400380605617169367072),(919,1035941177416278183),(920,933438225492970886117168898080),(921,3187055),(923,127558852673712),(924,1333122671218819079),(925,1062977069368320145),(927,1139536613296578748),(928,238056951423012),(931,3481929),(932,3514697),(933,12953534641),(934,1139531116745236680),(935,139104597369025),(936,14610298737421724516418),(937,1139538263033618577),(938,7932955736241568268438),(939,1860034478551121942),(940,262472305868950137102397882384),(942,9298230997419579539660),(943,73753182904656193365082292),(945,31435797993673398306619428),(946,4612172453919945285661),(948,3514709),(950,9187582016383808339990),(952,454911396825079863),(953,3514711),(955,16711999714),(956,80273342496875),(957,1135013221117165622),(958,1026900988382969956),(959,105015844151461),(960,900800198816596040),(961,1855597951952060448),(963,16980082861),(964,257515709381282299537485193224),(965,954843394345042004),(967,864771401797632064),(968,1134987379439861884),(970,75566866777478066511241399),(971,123709555318944),(972,3481957),(975,31133566489232893890838536),(977,3481959),(981,963850593599782998),(982,1031448024021876937),(983,56630687899703),(984,139101174472878),(985,819735405523927094),(987,1035908187637710950),(989,71938096822548198350643345),(990,15101165703),(991,1008886589873487968),(992,1035951067718557792),(993,657604719426961424),(994,13134568226422339960885),(997,1396151622304055327),(1001,1134992872366907445),(1002,125357748330601),(1003,1026938368556441637),(1004,3416445),(1005,762603103169254499858438782982),(1006,9187541525778134745284),(1008,47832447107104),(1010,4219253762770744916197394548359304),(1012,69519064501596539067351127),(1013,725166955476254736),(1018,1117012568181407864),(1025,1071986468787191953),(1029,9224493560170953719986),(1033,2072805),(1034,11437373174605322534943),(1041,139104932782281),(1042,544992186539368503),(1049,906280312082334367367880622150),(1050,711649014467035166),(1058,12544348975607361216585),(1061,8301958157414907936913),(1062,544994935452770340),(1063,1477236208819634249),(1064,8560329705973257527462),(1065,127007351972033),(1066,9150553451591300604024),(1067,16980582629),(1068,154487222870038),(1069,15385147564608570695757),(1070,126459139006569),(1071,1603338098971279413),(1072,7932964725840985636894),(1073,544992186539212853),(1074,123709554950225),(1077,1071984270032773325),(1085,1387164214594281522),(1089,1139529467276443844),(1090,76473745614132275872170184),(1098,262463238002862224959869075460),(1102,972894631594852533),(1110,10920940921527000735752),(1114,544992733543440434),(1116,563003285574426679),(1118,8486403092793753395252),(1120,589329584920751813030806216877),(1122,8412670170691841892436),(1123,1535784103621312585),(1124,7379517371482253041727),(1125,123709555220625),(1126,9298185943824139755625),(1127,1265541735216627743),(1129,1116972980930379896),(1131,47834460323862),(1138,959367336615452819),(1146,4058747622506614882342),(1153,13134550210374361849861),(1159,1139477233158365237),(1164,13208413748962578325511),(1168,13208337187768711503919),(1172,74357719596934553157288087),(1174,18791079958),(1176,1540287703248683081),(1177,1540287703248683087),(1178,188022327517206),(1179,3416421),(1180,227054990180374),(1181,47833453690902),(1182,391851652635869192),(1183,3383639),(1184,8781695141206178652343),(1185,886458763716739087168616841238),(1186,468430991934406711),(1188,3383607),(1189,2547993),(1190,279253417023766550),(1191,66527433400352),(1192,2810137),(1193,188022327238678),(1194,1396149973036736534),(1195,11437373172956055117855),(1196,1391671665398423588),(1197,16980476117),(1198,1531292599292977237),(1199,56826191963905616159858828),(1200,7969952822025367494789),(1201,1387144422915194909),(1202,188022327394335),(1203,16980582636),(1204,126455515504773),(1205,12986944727637813362705),(1206,10920940922627049316388),(1207,8006697641899207491636),(1208,8006751685094735937600),(1209,16980541628),(1210,9187455929888497270838),(1211,9150310206077084893214),(1212,7010555477762455625873),(1213,1387164214929825821),(1214,36574064795469738422878230),(1215,16980123829),(1216,3800484190580992712726),(1217,139104932921560),(1218,1121531562716569813),(1219,16980025517),(1221,138551350992993),(1222,1121530463137833161),(1223,2548021),(1224,1121515068766961860),(1225,136347764326487),(1226,544992732066906120),(1227,3416405),(1228,9335151505515361149124),(1229,8560329692229227651207),(1230,229251731570724),(1231,9002984002601856114889),(1232,139104597409980),(1233,12618036865012607639574),(1234,16980287693),(1235,972894631259349140),(1236,27917549576),(1237,123709555286176),(1238,7564011842069356322970),(1239,169328482099236),(1240,136905640345652),(1241,16980418748),(1242,139104663273524),(1243,262470492037476332793191841836),(1244,4990047229547544973751313935622294),(1245,544992736026746911),(1246,1261061225668927505),(1247,62871558931741709610090631),(1248,65289853509026811628535944),(1249,3088693),(1250,4612068869479248314397),(1251,74961259836229473207877752),(1252,139104999612573),(1253,136901479456832),(1254,262474420603587145679784525828),(1255,1139529467276443796),(1256,1121530463204942039),(1257,15503728817),(1258,3416373),(1259,16980222140),(1260,468410098595954705),(1261,187470289715236),(1262,3136315825087020679204),(1263,31435797993682746101760036),(1264,76473782561668017872978101),(1265,1139544861714456769),(1266,1071984268623208631),(1267,3383655),(1268,4464580475936642990109),(1269,139104663568484),(1270,1878047778421571637),(1271,16980287676),(1272,139104798802108),(1273,85838345315539250143535116),(1275,8560262138234816569353),(1276,2398324448454615752712),(1277,163281503690788),(1278,454911394677260307),(1279,8560320698775009566884),(1280,74357940935341591244529842),(1281,8560262140434176311432),(1282,12545173129390964834357),(1283,76473561128672742153453756),(1284,136904701681880),(1285,73753182904656193364852913),(1286,8560316177031829520541),(1287,815248850004713617),(1288,1788082988123422751),(1289,12581147876616525348872),(1290,1396172513494884405),(1291,8486529200182671515712),(1292,2150158270771006118234128973406212),(1293,136904701575381),(1294,3210102794234831880214),(1295,18791194631),(1296,196266852524068),(1297,130857454403665),(1298,13134536697924534435893),(1299,153936527368209),(1300,130857454641328),(1301,1035947774888738918),(1302,864791192402665526),(1303,954868682508214356),(1304,9187577552925684768964),(1305,869299193499615293),(1306,869299193498804257),(1307,1071984268556165296),(1308,4990042280206309504225031536951430),(1309,1071984268623323309),(1310,1333162807554539558),(1311,130857454665901),(1312,136904768676053),(1313,99135754568059523376398344),(1314,981897982156128310),(1315,15237474523479968129046),(1316,19931594760),(1317,16845750444),(1318,130857454665777),(1319,66527433064456),(1320,102266461061265),(1321,186923151433779),(1322,1697907642758242340),(1323,869298093920936096),(1324,1135026966690889852),(1325,1477236208014245956),(1326,153938137628689),(1327,8412616116498780954676),(1328,153937466957879),(1329,8412616117598292582454),(1330,9076897086833086161074),(1331,6936818032816711508108),(1332,292763115253374984),(1333,1026930671908069381),(1334,1026940575633997924),(1335,12101532543345400291396),(1336,10331045980471653957640),(1337,1914087018787536904),(1338,1396172513025105942),(1339,18791604256),(1340,1139538264443338916),(1341,103915929772164),(1342,4612122903328927809544),(1343,12545173125541533229092),(1344,25233924199),(1345,31435023117833409923301384),(1346,180875367694404),(1347,1139538264443338925),(1348,1396172513494884383),(1349,105563586043937),(1350,2287643984012358369288),(1351,9003056068993060544676),(1352,136905640345637),(1353,693322593513742443997657481224),(1354,626466576952128180762137075892),(1355,9297978721614351212598),(1356,130307497402559),(1357,1265559329550417942),(1358,824256599485046934),(1359,981897982156111924),(1360,6937173413731375992851509940633687),(1361,238047824592932),(1362,414377900465455126),(1363,433311053604868139712348897324),(1364,12618036865013211799574),(1365,117657408552969),(1367,436896997308620808),(1368,100617327853740),(1369,1333156202632495112),(1370,139104731644094),(1371,1121513960731312182),(1372,100066162040855),(1373,454899300049330184),(1374,454903698096013344),(1375,544992734415683606),(1376,138552894521374),(1377,8560320698775009263749),(1378,153936527097878),(1379,10920927395334150471688),(1380,118210385682465),(1381,62870636653085369849487502),(1382,900806792731754519),(1383,7674624745369370738828),(1384,544992736026271766),(1385,12819202207),(1386,1333121019938250790),(1387,1261061227816607761),(1388,1121524414547656776),(1389,8560262140434175893637),(1390,1333122669205651494),(1391,13208364209916567248966),(1392,1531292598621872157),(1393,7674633752569565028488),(1394,1531292598487629853),(1395,68010047252095123510665352),(1396,169331569164341),(1397,117658348609669),(1398,74960042112401235320741896),(1399,13422952457),(1400,869298644079460476),(1401,954849988260298775),(1402,137454927274174),(1403,267426484283635815526437519368),(1404,8301845569623447470096),(1405,8781695141208258961583),(1406,1013428677173125280),(1407,851246857006260274),(1408,229261395533906),(1409,136905708183753),(1410,487301963811353673864738312059618219671556),(1411,1396163717401862197),(1412,124830667718256849698086967),(1413,75564874335441879278280861),(1414,126457259958377),(1415,139105000005820),(1416,9076843046387410083975),(1417,7121298993149788815517),(1418,1071983718196297894),(1419,9335065929974206136480),(1420,1071982620496699568),(1421,1067447680156934276),(1422,1117019159478591527),(1423,1040457422433992870),(1424,134706147893431),(1425,1396163716931960851),(1426,136905573982409),(1427,1008911878036856928),(1428,70126220906302428157116551),(1429,864790092891234356),(1430,8412616123098266935360),(1431,869299194304913553),(1432,136904768659657),(1433,6494006103054195196039),(1434,9003056068993060806857),(1435,153937466613789),(1436,74357719601440902302056622),(1437,1697904891965784086),(1438,9297978755151536250903),(1439,9261364533069014925476),(1440,1044947826982125741),(1441,9298185943824139460677),(1442,136905574121688),(1443,11437373174605322436639),(1444,32039670540121858879045636),(1445,586853704731496090487578239174),(1446,414377899525931016),(1448,1121523315305422983),(1449,1787965339640979460),(1450,972894630655205523),(1451,544991086087954470),(1452,815247201609703581),(1453,123709555335328),(1454,13134568226422474448964),(1455,1116998822607650870),(1456,106115690315806),(1457,1387177408263913501),(1458,1117010918913966200),(1459,589329584920166268654061879304),(1460,3394583749619435700255),(1461,20771337532983820924986806187289886724),(1462,13208337187768711561223),(1463,125907840344228),(1464,1261038134381240328),(1465,118211727753246),(1466,7121262956101197553687),(1467,8782892482311230442413477694046216),(1468,544992735355199517),(1469,13208337187768711561271),(1470,9002984002601855918237),(1471,1121530462063993028),(1472,1612345298226110519),(1473,105015642783903),(1474,62871559003799854209179781),(1475,62871559003799854343397511),(1476,869298093987987615),(1477,1139534415213011140),(1478,1076473571243581574),(1479,810733704834072711),(1480,1697916440126726197),(1481,1396149973036711967),(1482,127007351972016),(1483,20736819208),(1484,544994935519879221),(1485,869298093987987519),(1486,136904567349461),(1487,188022595969055),(1489,136903627808916),(1490,10920940901733979267080),(1491,981901280825409620),(1492,1261038134314115080),(1493,70125372288515545213755527),(1494,74357461157846294518423702),(1495,1130507972356915350),(1496,869298093987979421),(1497,4575283464424686755886),(1498,30830486416546749686530052),(1499,62871706577752443885592712),(1500,468400751941697544),(1501,137455463809199),(1502,12886392885),(1503,864770299802419233),(1504,1639378441399271473),(1505,71937838568131166416920721),(1506,169328817692725),(1507,18790744069),(1509,107599010100150317097787465),(1510,1333122671084699653),(1511,136905573966025),(1512,124808865546388),(1513,1261055728781877256),(1514,118210385412126),(1515,66527433064465),(1516,7674633752569565028492),(1517,137455463686303),(1518,13208337187768912715823),(1519,871584746370926599053939122208),(1520,6936846554941240811728777723265028),(1521,1067478469435760772),(1522,869298644079050780),(1523,27918278760),(1524,18858582120),(1525,544992731664138248),(1526,66527433064470),(1527,127557308907695),(1528,28789964822),(1529,76170185763930494244798588),(1530,16711983320),(1531,468400751941779464),(1532,136905708314840),(1533,65893393982529255817584773),(1535,215511728767022),(1536,7674638256168252850309),(1537,74357498236005666696650924),(1538,13423403159),(1539,981886983952621719),(1540,112163072237632),(1541,16980541645),(1542,16980590821),(1543,981897982155915292),(1544,1044961021591658672),(1545,85837127740363342447116317),(1546,126457260597382),(1547,47834460512288),(1548,227054990057510),(1549,62870636653085369849487496),(1550,136904567431383),(1551,9003056068993060610221),(1552,137455463833775),(1553,1121526065091354820),(1554,9076770979996407218326),(1555,1008926177124515936),(1556,7563957791726800871560),(1557,1121527164602982497),(1558,1071984270166769703),(1559,33249297426094277419122710),(1560,1873633794092630113),(1561,16980041909),(1562,126455716831366),(1563,1062977070509400240),(1564,7121298999746992775313),(1565,1121531562515243209),(1566,3088695),(1567,13208364209916566986790),(1568,3726679181193598181398),(1569,270245118056071190),(1570,810734800184180759),(1571,1121515068766961797),(1572,9187586568371478134985),(1573,1531277205324726301),(1574,1022632168259496368033604354070),(1575,1860043276791767071),(1576,25233924197),(1577,262463237633895815540916764676),(1578,20871848040),(1579,23019331688),(1580,972894630990553221),(1582,1108012517094449353),(1583,1044962122311262409),(1584,127558852591782),(1585,25233924169),(1586,1117002668415320073),(1591,139104060186781),(1592,4464580488031875031062),(1594,8449581680390569533588),(1595,1860034480363323447),(1596,139102516682909),(1597,9335178535360133603501),(1598,1026943868463816800),(1599,35737819324447),(1600,139103724642493),(1601,227054990114871),(1602,16980582588),(1603,486445391383289909),(1604,1139548161054253230),(1605,169331569106994),(1606,544992733207724063),(1607,70126220906302428560302276),(1608,9076770979996205965462),(1609,238050106482743),(1610,136905573990601),(1611,4501446951832616607794),(1612,47834460323871),(1613,153933708501014),(1614,13208945174268498165830),(1615,136905574113496),(1617,56630687752224),(1618,8560262142083443753095),(1619,8458012418422933938069032061526022),(1620,139104596959389),(1621,139105066664108),(1622,136904701681761),(1623,1697912588882845746),(1625,170979897286678),(1626,139102583947348),(1627,1139528917520589001),(1628,1387177408264028189),(1629,8818611126460476784800),(1630,8264965591174996852832),(1631,1098997070629601427),(1632,869299194305134752),(1633,1071986467646464175),(1634,8449581680389965119635),(1635,154488162132018),(1636,1139548159040323670),(1637,16711999704),(1638,9150409306713055330424),(1639,18791800854),(1640,463924093772177439),(1641,123709353959584),(1642,9335178507318895321174),(1643,139105000005837),(1644,8265123243004034785401),(1645,963883583378350217),(1646,74357498236005666696560806),(1648,83021248921632),(1649,544992185599582261),(1650,10921017483819506597896),(1651,981897982156275784),(1652,123709554950289),(1653,16980435134),(1654,10920940921526195453960),(1655,170977615298596),(1657,123709554925713),(1658,136353133355128),(1659,604184865318429938479321612437),(1660,1116971880478941217),(1661,1261024939570503688),(1662,262474420603564631530274086916),(1663,436896998315532343),(1664,1531279404348096585),(1665,1531279404482338889),(1666,391859901187940381),(1667,4612122914325990211606),(1668,13134550210374361653293),(1669,136354542321694),(1671,13134545706773861965877),(1672,3837283095438648672264),(1673,154487222591510),(1674,10367534088020646502422),(1675,454917444139032629),(1676,136354543009912),(1677,47834460659767),(1678,16711999717),(1679,153937466621959),(1680,1026919679208005684),(1681,762603103169254499858438660102),(1682,1112516666678870180),(1683,86871082803233),(1684,2535563671855448907461402672087084),(1685,436896997510266911),(1687,1135043453593067585),(1688,9150598489234090483832),(1689,105563720646689),(1690,391846156487098390),(1691,3210026235790146920470),(1692,4612068869477771747350),(1696,153937466892319),(1697,169880385658935),(1698,1265650590492172341),(1699,391846156621488160),(1700,391846156487098399),(1701,8560226109437797523465),(1702,1035951067986968641),(1703,1026943868732211265),(1704,136904768790744),(1705,1044961021591421101),(1706,139103792062647),(1707,1697913690206429215),(1708,139104596902045),(1709,65894058146376852752597022),(1710,136350113136736),(1711,153938138161183),(1712,8707800064226497896593),(1713,544992733543456821),(1714,1121521664493649974),(1715,169335864074290),(1716,74356280566225577106915463),(1717,1603336999258365957),(1720,139104932323485),(1721,10920940922625371529224),(1722,4464566977232992919574),(1723,136904834859108),(1724,139104731275453),(1725,139104731693249),(1726,108211478923908868997832777),(1727,1139547607807819828),(1728,436896998315253782),(1729,53332153114655),(1731,18791276561),(1732,463918596079673397),(1733,31435797935134300738838564),(1734,47834460512309),(1735,47834460241928),(1736,67705601714963629851811895),(1738,270245117116547080),(1739,1116979577060253719),(1740,16980123821),(1743,9076653868810755031091),(1744,1139536612759666865),(1747,139100503269548),(1748,139100905988253),(1749,136905574064329),(1750,238048294379556),(1751,9150454358652784410640),(1752,1139528367697461300),(1753,75264709114047156185727048),(1754,391842307055550483),(1755,1121512868400496694),(1756,9334520931187173883912),(1757,1044962121103048879),(1758,8560320698775210991749),(1759,1878067572315562037),(1760,1013427027636912273),(1761,1040457422299799716),(1762,105015844151468),(1764,66527365955592),(1765,1121530463137833173),(1766,139101979730077),(1767,62870046294216368882516103),(1768,108211479504873220928626761),(1769,1387164214594297909),(1770,229254952820786),(1771,1860043276791767062),(1772,170980836548658),(1773,3726490030009248694294),(1775,810733704968315012),(1777,12886376503),(1779,3800484172986658996246),(1781,391853304118173727),(1782,1035951066040426535),(1783,463926290647785494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea0e7c68910e5 0x21dc2b482c78c82 0xbee00b80030ae6 0x2a7c18386610d0d) (w 0x317c5ca85c7035e 0x1b7c31c89d3040a 0x21b443b852f05f6 0x15e4690857d0ae6)) (q (w 0xbee00b80030ad2 0x1a2443f81db13ad 0x18ec27d855910e6 0xc0c00b82fb10e2) (w 0xbee344801683b7 0x5c32281db0529 0x1566181829483b7 0x36822cac4491821))) (q (q (w 0x186a325c2370f62 0x1722058c0b10992 0x16cc36d44c98c7e 0x2e3231fc3710b93) (w 0x8141d3442b8856 0x1a2c43f464d8456 0xe1c1bf834a8ca3 0x1a562da86da870f)) (q (w 0x2a7a36fc68f10f9 0x1f420a46f595fa 0x13ec439407d86c6 0x251e1208c389057) (w 0x123a264c57f0991 0x18ac1b2846f017a 0x200e12088029313 0x28a4fac00b171d)))) (q (q (q (w 0x2240514a9f88a2 0x8ec1668a66955b 0x16cc20a4235846a 0x106a533c3710477) (w 0x7cc6e2441b8832 0x112c4df41f38546 0xa2404a813a8547 0x72204ac25b0222)) (q (w 0xe9c0cd841f149a 0x8ac10286bf0b8e 0x1534108441f8afe 0x5600a83588423) (w 0x3702225c4f714b1 0xffc1ad49bf82d6 0x5d21adc47f08fa 0x1a9a1ffc641073e))) (q (q (w 0x88414446a7850e 0x88632081ab15f6 0x29360078b35074d 0x18b42978851084a) (w 0x2cd623a84730016 0xdcc5a7cc5d001d 0x9ac2a38543081e 0x18b429786410562)) (q (w 0x11cc2378611000e 0x2cd42b0400788ea 0x14bc32080070506 0x10940758a4c800f) (w 0x2c42885610512 0x1c30d82ab0cca 0x18b4320852f04aa 0x150c2078b4e81d7))))) (q (q (q (q (w 0x2fc1378cf70a8e 0xab433280eb0d4e 0x14bc32080070c36 0x78a003c62d04aa) (w 0x18b429781ab183e 0x9bc54740eb800e 0x954057822103c6 0x88629780070c5a)) (q (w 0x6442a181fd04e5 0x88466e82ab8c5a 0x14bc320800701d6 0x11dc154400784aa) (w 0x16d41f5827303c6 0xda42a183a719ee 0x3ae31680050326 0xd0a110c68d11f5))) (q (q (w 0x157c57d81ad01d6 0x95429786410ac2 0xd02075c5c7000e 0x151c0158cf707fe) (w 0x95429781910556 0x307a015c0070c5a 0x2b0c1a042a98c5a 0xd0c0c982ab8a8e)) (q (w 0x14bc2b0855f035a 0x190407580070c5a 0xd0c23840eb8b8e 0x14bc00382ab0326) (w 0x5d20d6c62d0c82 0x11c20bac641074a 0x300a155c52f0c82 0x151c1b780091402)))) (q (q (q (w 0x190401583430326 0x6b4003862d04aa 0xaac1d0852f02ea 0x61a003c57f01d6) (w 0x51c404402b8c82 0x21f4001887081d7 0x624482417590de 0x158c20a418791ee)) (q (w 0xaae3468910835b 0xac631583650d29 0xdbe5e38d1f0d39 0xf521d0c61d193d) (w 0x12c44cf41ef83de 0xf562598990874b 0x16521f5c61f1461 0x161c4cd43ff8b1a))) (q (q (w 0x11c632184d4884b 0x128a239c57514dd 0x15d44b6447583e6 0xfde2b783f688ef) (w 0xe1211ac1690469 0x8c44ec43858676 0x135631289e08947 0x1862176c56f05d9)) (q (w 0xce4128455f818a 0x16564ea8ae884a3 0x2492018c56b0061 0x247230cc8e90ae2) (w 0x1cda332c9250ad6 0x7dc094469588a6 0x2dba090c5630242 0x354a0d6c5b3035a)))))) (q (q (q (q (q (w 0xd842e441f7847a 0x1a9e1a1822a8b93 0x2146007800d0012 0x14bc001856918be) (w 0x172431681ac92db 0x25b6229896d06c2 0x25b23b2c7651389 0x15cc492496d89ea)) (q (w 0x624001896d1323 0x1ec06588009337 0x265c57084151042 0x24d43ba876f0d96) (w 0x28ac06c83610b66 0x114c28184ff1082 0x15cc4b6899b09ea 0x2174001496d8006))) (q (q (w 0x15e448e499b92da 0x274c2bc88a6933f 0x15a44cf868b0e6e 0x27664e98736938b) (w 0x114c00181891389 0x15824b6c99b12da 0x18e43078a4b042a 0x21442bb8a6c9337)) (q (w 0x28fc220844d19ce 0x2c342b485c709ea 0x25b4586800290a3 0x274c3458b2c938b) (w 0x171c32688cd0e42 0x62424984ff138a 0xc4b688510ad2 0x21462be88e88e43)))) (q (q (q (w 0x29b24e2c57311e1 0x10524f0c44d0882 0x14e203fc07f0b76 0x1c844514a0183ca) (w 0x2c3a518c8af1142 0x293631285b1167e 0xa8a537c7af11b9 0x2f465f42a380f6)) (q (w 0x2b0e2c589d0951f 0x2162574c93f092d 0x32cc5914afb81be 0x26bc645835b036e) (w 0x1640ea87070ec2 0x91c57d8a1f0202 0x1d420eac0df08be 0x1b243b98a11173e))) (q (q (w 0xd6e38a871910b6 0x305a42dccb31511 0x20dc148889f028e 0x221c0ea850310da) (w 0x34da0eac72111ce 0x21b444f8afb857a 0x20dc06c828d051e 0x624474872111ce)) (q (w 0x23fa0eac1d50a06 0x1d52591c4fb01de 0x28d433f4b2d81e6 0x28d6360870701fe) (w 0xd761db835d0769 0x17fc33085c914b1 0x13f463f8848876b 0x2d3e2c889d0966b))))) (q (q (q (q (w 0x6145488ac31239 0x1b9c04582649587 0x3ec36186c713aa 0x13f627e88488117) (w 0x2e3606f80d7120e 0x33b25c7c4b31689 0xb2c3264b958af6 0x124c3d789250597)) (q (w 0x2e863b8891d075a 0x2f2668b85f713b9 0x325449287af11d1 0x188427d89071996) (w 0x5541344bfd8966 0x350c4834c0380be 0x26c45488b35135e 0x12dc64a8bfd11f2))) (q (q (w 0x2e8427d89069363 0x2ff447c89b111d2 0x13f606b84fc9363 0x1c5c3738ac308ed) (w 0x21fc12384fd04fa 0x22c43d789070522 0x7d227ec1a31362 0x91c6ed4ac38522)) (q (w 0x22c461d891d1586 0x13f447481a31362 0x9f41238ac2966b 0x2e860d189b11162) (w 0x31d41b2801d0b7d 0x247447488f90b32 0x21fc1238dd91966 0x18243058ba10522)))) (q (q (q (w 0x145427d8907166a 0x23a425b89b11162 0x31da27ecb8d09fa 0xdec483870708be) (w 0x23e42c483cd135e 0x2d4456186011522 0x9d425b898d0996 0x13f449289b11162)) (q (w 0x181450d88f88997 0x22c45048ac3123a 0x23a427e89251362 0x14bc58445898996) (w 0x24b448e86c10b02 0x2b0c06f86330c0a 0x12b4259890711f2 0x249426588e90b12))) (q (q (w 0x132e4d888b109fa 0x13f644c828d03e9 0x254449645898996 0x11ca2ccc45f1552) (w 0x1ad2302c45f150a 0x241c492859901b2 0x1ad625988f9095a 0x13dc52c85b30ebd)) (q (w 0x160430f825f08b2 0x23a42c486b50a5e 0x51c40388490a02 0x1a6444c475f82aa) (w 0x202c2678bfa92a3 0x48405b82ad02c2 0x20a41598029024e 0x29a41338195048a))))))) (q (q (q (q (q (q (w 0x5f42b181fb04ca 0x11fc1a484431846 0x41436189d5132e 0x14bc4a8831b0ebe) (w 0x226431b861f0d6a 0x117c47480650996 0x162412f84ad120e 0x2f2205bc4b311f2)) (q (w 0x2dc48e8b43030a 0x241c47c845f0b12 0x2de47484ad0966 0x345c3b585f71545) (w 0x112a090c185093e 0x149c5ad8849089e 0x128c09e8147100e 0xa3443f818517ee))) (q (q (w 0x23a448e857b00ca 0x132c44c80b70d32 0x201c6798828824f 0x49c43f82311576) (w 0x24744748065051a 0x132c44c80b70d32 0x226431b80b717f2 0x167c6a040b78996)) (q (w 0x212427d890701b2 0x22c443f891d0a06 0x18dc147828d1876 0x2de05b84cb1132) (w 0x250a093cd8b13b9 0x1f443e3871b13ce 0xab62b981a31502 0x23e2221c46d0f59)))) (q (q (q (w 0x2dc497872107e6 0xfcc021808087e7 0xeea1f9c9070a9a 0x15341bd83f30cca) (w 0xeee48380b7125e 0x2dc49788251239 0x110c21e820e87e7 0x12c41dd83f306ca)) (q (w 0x2dc497872111f2 0x68c47a420f920e 0x5de03c81768777 0xfce05b8721125d) (w 0x226421ec2c71321 0x244c4c588d701be 0x24bc001856907e6 0x11fe2848a588897))) (q (q (w 0x144416685cf1452 0x15a41848b2f0482 0x5644588157100e 0x52442481511052) (w 0xc1f989130896 0x32b4489444b925e 0xf6224fc44b07e6 0x2a4a265c5c71182)) (q (w 0x2c1c13f81f5037a 0x24d436087750e36 0x132c44c80df1906 0x332c2e3866905de) (w 0x127c48e857b11d2 0x15a422583f31226 0x133e659827e893f 0xa344588cff1131))))) (q (q (q (q (w 0x112c1f989130522 0x6544b4829a8ac7 0x17940f882190c2e 0x2dbc22483ff0bb2) (w 0x14442848a590b66 0x33406c8849062a 0xa3c458815911ae 0x158c43f8d891132)) (q (w 0x2474474861f168a 0x127c492856f0aea 0x15a422583f31226 0x127e1ab84688433) (w 0x1d722c4cd8d10fd 0x201a2ecc4c107ca 0x158c2c4469995ae 0xbb60c082ec8ac7))) (q (q (w 0x112c2b1828f1131 0x158c27e45899162 0x171c33444fd8896 0x112451f89b88d6b) (w 0x1424309866314b2 0x1d7e18a85110d0e 0x15762ae8bab0361 0x96c0f1823f1681)) (q (w 0xd24403855d0512 0x11240c281270946 0x1f742ae815a8f5b 0x1eb448e85b306c2) (w 0x173c2848a590892 0xc5428886b50ebe 0x36442485910c6e 0x117c0ac88d7019a)))) (q (q (q (w 0x226410c83f31226 0x112c2c484fd0ac6 0x4846a8891c82b7 0xfcc23c84930972) (w 0x56c47484fd0896 0x279c49982108433 0x1e4c26884dd127e 0x249448e8d0f098e)) (q (w 0x23a410c85850b16 0x117c46a84fd02b6 0x56e22583f31226 0x8aa10ccb010d85) (w 0x65405f8cc5077e 0xac46e180690f22 0x21444cf8365084a 0xe521dfc573124a))) (q (q (w 0xa40e6439586ca 0x11b41ca819507e7 0xf241cb839594b2 0xac42e48425077e) (w 0x15a43158dc306ca 0x115c2b98925133e 0x6ec48343bf90a2 0xefc47c844b084b)) (q (w 0x249429788510c8a 0x8aa1dfc99f0ae6 0x370c014848d077a 0x10fc52c846d06ca) (w 0x56c47c862b0b92 0x18e41da86868897 0x1c44c8b6705de 0x244c0ab844b032a)))))) (q (q (q (q (q (w 0x370c229843f0bb6 0xd9431586db0562 0x23e41df880700be 0x21442b9892502b6) (w 0x21221dac569133e 0xdec557844b8a12 0x14bc62f822b14b2 0x201c02f862b0b92)) (q (w 0x24940ad88f9077e 0x15a44cf88510ae6 0x12c46478a58877f 0xed41df89130886) (w 0x23e431583650b92 0x21444cf856902b6 0x14bc2128573124a 0x267c4288573124a))) (q (q (w 0xac42e48394876b 0x56c47c862b1b86 0xe6c1cb839f120e 0x85c12143958456) (w 0x1184231834a872f 0x2d221a5c48308fa 0x17d40d084191206 0x1d1c680884f14b6)) (q (w 0x1b1c2758997126e 0x53c0828b4d0d86 0x686032834f0af6 0x222c0d08ca91035) (w 0x241c148828d1146 0x48443886231202 0xe6e1d68479097a 0x10641cfc4e90eb1)))) (q (q (q (w 0x213c52d8483108a 0x1b2c3a487690d8a 0xefe1a7879d0f36 0x120c68085f50a6d) (w 0xefc1a7857b084b 0x110e45d89010a2a 0x12021cfc4d7073d 0xd3c5e583fb0642)) (q (w 0x1a6c03980188643 0xc8421d875b0d72 0x222c0688019873e 0x53c01b8419051a) (w 0x1b14456884f14b6 0x1bac3a381050202 0x15ec3b587670d96 0x21c425e8065069e))) (q (q (w 0x14541cd83bf0242 0x240423c83ad0972 0xeb425c84431176 0x228a039c39b08f2) (w 0x21c425e80730522 0x1ce23c83ad0242 0x1b1409e8ce90ff5 0x23ec0328073020a)) (q (w 0x14cc09088710e26 0x2c5c39340d18d96 0x10d4379432196b6 0x213c52d84610832) (w 0x1b1c4cb87471a02 0xd3c0828b4d0d86 0xc821cdc51500ca 0xe6c09e89c90cba))))) (q (q (q (q (w 0x45403989011176 0x241c090887105ce 0xe6e67987fa85cf 0xc82173c07305ce) (w 0x4f409f883b09ee 0xb6c1488905149e 0xb9c40d80650af6 0x484438871311f6)) (q (w 0xc86299890700e6 0x222c323828d1209 0x228c06881a10fa2 0x23ec173881b0642) (w 0x15ec29989010e26 0x10920d0c12110e2 0x15ec068876b0f3a 0x213a068c1a1069e))) (q (q (w 0xa4448242e790ca 0x1d243e786470643 0x13b440d816d05ce 0x6841a7857b0906) (w 0x21c4299871311f6 0x34445180730242 0x1f24628832080e7 0x3444518073132e)) (q (w 0x56a039c12110e2 0x21c44378db10d1a 0x3fc2d0810481a3 0x7fc20985c08343) (w 0x21fc4da8d7a85cf 0xbee23c863b05f6 0x1942190c7970ba5 0x1a2c43e439f8b7a)))) (q (q (q (w 0x21f431b89848827 0x34623c80d08833 0x21ca212c5590669 0x12bc25b896f01a2) (w 0x191400b886710da 0x26c4f28af481a3 0x1ddc2e384f50c1e 0x2f842fa8d6a8137)) (q (w 0x10ee1be8a42886b 0x1d44416842f0db9 0x125424d846501b2 0x1f1c49f886910f2) (w 0x296c1a68065076e 0x15ec32387cf0e92 0xd3450f869c869b 0x24fc3a483a300b6))) (q (q (w 0x1f443e387cf0d96 0xd362bd88690c8e 0x24f21b6c36d0911 0x2e3a221c503188a) (w 0x8fc52844818c42 0x26e2c2809a891b 0x45c06c8a9b17a5 0x219c1d688bd08be)) (q (w 0x21bc0328645002e 0x45e04d8637130a 0x21dc1d68a5f0c09 0x45e08b858b0136) (w 0x194190813d0885 0x12cc1d6809b117a 0x5c149811710de 0x32c57c409b8c8a)))))))) (q (q (q (q (q (q (q (w 0x125c3ba86cb0a4e 0x140c41680d90eda 0x34431b864f08a6 0xa4c20c886f08be) (w 0x21b43228591002e 0x13ec438409b8136 0x1a340fa409b8136 0x5c433809b10e6)) (q (w 0x1b2c06540178c8a 0x180c00f89fe8137 0x16d439d40d18c2a 0x7d60b38cd2822f) (w 0x104a190c079159d 0x104e2de887f002e 0x106640682cd14e1 0x20b42818aed10e5))) (q (q (w 0x1b2c0d58419025a 0x191c1bd87d10ace 0x183c4368065069a 0xb1c10486870b0e) (w 0x15e42e3841310ce 0x5c43e88710c82 0xd362bf82c6825b 0x104e0f18a4b0f29)) (q (w 0x21fc2c182c71655 0x21d400b887d0b7a 0x1bdc1154419825a 0x4b443a8419040a) (w 0x21f427d81ce825b 0x4b4675887f002e 0x20ac00b86de825b 0x73e00b887d073e)))) (q (q (q (w 0x4b6096830310ce 0xe7e1208457170d 0x21da20cc07b0145 0x5c43e812d0ae6) (w 0x20b445e89648887 0x125627d850310e2 0x13ae25884ff0de9 0x21c427ec0d917d5)) (q (w 0x20b43f7805f09f6 0x110c09e816702de 0x5c43e81cf10ce 0x13ac49f84948a6f) (w 0x13ec32381750f8e 0x4b427a84430a6e 0x21ba096c01710fa 0x21fc2de82fb03b6))) (q (q (w 0x219c09688730d12 0x4b600b887d039e 0xa520bac1ff1635 0x2faa00bc12d002e) (w 0x1c9a096c061028a 0x2d6c20581cf89ea 0x76e4ad84b10a4e 0xbbc1848b931075)) (q (w 0xacc33f849483ff 0x24fc04c8b1712fe 0x1f443e384f50d62 0x191423c8647097a) (w 0x5c1598d6285f7 0x23ac313897f12e6 0x13fc01a888b05f6 0x23f41a787c485f7))))) (q (q (q (q (w 0x19f400b86250b4e 0x1f2449b897f0e9e 0x32044f788eb0c8e 0x15a42c388db11fe) (w 0x23f2205c8ff07ae 0x153417d44439026 0x2ac2e242fb8816 0x240c5c0852d00de)) (q (w 0x1f243e3893713ce 0x22ec0d18a810fa2 0xb3c47588fd0a56 0x222c17d83ad03b6) (w 0x102c2b9840b006a 0xc6c34987e30e66 0x3322055c6670a2a 0x2167c65b0ad6))) (q (q (w 0x18a415980170e62 0x51c33b867d0062 0x140c04c883b0b6e 0x23f429584ff09ea) (w 0x1b2c35889e71026 0x76c32387d10f8e 0xb3c32d88bb1202 0x269425e85268003)) (q (w 0x13fc27a8727089a 0x17a2000c0010c8a 0xc62db867d03e6 0x171c27f8727089a) (w 0x447f8ceb09ea 0x12f2000c0ab1146 0x36fc00b40ab88f2 0x2ac475848f04da)))) (q (q (q (w 0x17fc3088be70c8a 0x103c17e8af5066a 0x17a43ea85a70b76 0x23f42e389d310a6) (w 0x1b92055c44d0a4e 0x2a245c0821305e6 0x5c145888b00de 0x1c6c4f387d70302)) (q (w 0x191c42687d10f8e 0x23f42b589010b4e 0x170c40187fa8303 0x76e06b806f0196) (w 0x1f5c00b828b1116 0x1f4436588fd109a 0x84e54087c713ce 0x99a0edc6cb03b5))) (q (q (w 0x222c14580170fae 0x279c109866f03b6 0x2a043e887c70d62 0x2ac47f818111fa) (w 0x1a2c45185031076 0x73a055c001120e 0x2ae055818189fe 0x73c5b78a3d07fd)) (q (w 0x1f4437584ff0346 0x276447f8a810ae6 0xcd20e7c4530b1a 0x2a2441d41db83fe) (w 0x20ea0ffc2ef0612 0x13b4201813f0a06 0xa5415982d91036 0x339411381ff066a)))))) (q (q (q (q (q (w 0x1c6c375841f11fe 0x19432387d10f9e 0x19140e788db0afa 0x1bda0e7c2750a66) (w 0x274c11582051632 0x15fc59c42138b8e 0xbee31c85c70a5e 0x140c52781451075)) (q (w 0x102e12087fb00be 0x155c166841d154d 0x206c27484d70aa6 0x60c572847d19fa) (w 0x2f142fb85f902fe 0xcd415988b504ce 0x1ac44cb89e70816 0x15cc3e887c90f8e))) (q (q (w 0xd3400b88ff1502 0x73c445828b0606 0x15220e7c8bb1202 0x183c1b887270b66) (w 0x154c2e1868709fe 0x5f40bf818319fa 0x240445a82670bee 0x28cc2b9862b1176)) (q (w 0x1f1c35889e70816 0x23fc54085730fa2 0x18f41a684f5002e 0x191417b440b8516) (w 0x9045558ce4883f 0xabc00b4495844e 0x125420f8335055f 0x2a0444587d10dd6)))) (q (q (q (w 0x23fc0e788eb0816 0x102e2e781cf8426 0x16cc2f48237039d 0x13d427f8727089a) (w 0x30f454041cf8816 0x222c17d88ff1512 0xc1c18183091076 0x228c05581cf05de)) (q (w 0x600089070d16 0xc1c17e87b10f0d 0x1f4438884428157 0x33540e7c0170c8e) (w 0x33ac47f85730cb6 0x1fec37584ba8817 0x1f5c11382410fa2 0x5c58783350c8e))) (q (q (w 0x222c31e828b1af2 0x23fc32d85730816 0x228c48380ab19d6 0x447d868f0d12) (w 0x2ae4bf81ce8003 0x1f5c6bc826111fd 0x5c181863d19d6 0x73e40988fd12fe)) (q (w 0x15a42b583d711fd 0x23f40e7888b0156 0x161c4ec40ab9026 0xcac00041cf88a6) (w 0x4f402f8dc884c3 0x23ec000816f0ff6 0xf5e05589070d12 0x103c039848711d5))))) (q (q (q (q (w 0x17fc30885e90e4e 0x148c29084ff11b6 0x84c0e78af511fa 0x23fc27a85c713a6) (w 0x1a2447d826107ae 0x2ae00080ab120e 0x13fc39385230061 0xc667584f50b8e)) (q (w 0x91c15d872d04c5 0x68c62a87ca8427 0x401888ff059e 0x1a3c47d85031076) (w 0x2ac451868b120e 0xb242e78c888003 0x18a44c380011116 0x1a2c483865b002e))) (q (q (w 0xa62000c0ab1146 0x1914055803184be 0xb6c00b40018002 0xa6603988ea84c3) (w 0xc5a164c0bf17e5 0x2faa167c91302a2 0x201c06b82db80be 0x4f40af81691092)) (q (w 0x35c5608906862f 0x55c02f8beb01be 0xd621ebc8071226 0x2ed429d873d07a2) (w 0x126c0db85f50d4a 0x2d5c412849701c6 0x16402a806501be 0x2f941d883d681c7)))) (q (q (q (w 0x1dec1da8829062e 0x14bc2bf82a886b3 0x23a40bb88068553 0x40c56289bd00a6) (w 0x212406b814917d2 0x20a418b82fd0612 0xed43bd891306b2 0x9cc0fc82fc862f)) (q (w 0x1f4438d827b048a 0x191c177890701be 0x5b406281290c5e 0x4443a5427b837e) (w 0x32c120880686b3 0x48c19a83591092 0x37c13d8be902da 0x31418b81bf120e))) (q (q (w 0x1dec1da8be51052 0xc5e0d1897c84f7 0x1ebc474820f059d 0x3234424420f920e) (w 0x1dec1da8849027e 0x24fc07142cf84f6 0x2fac3e487c7126e 0x11e41ca891d18a2)) (q (w 0x38e06f83b511aa 0x37c0718abf11d1 0x9ec1078925120e 0x1eea071c77b076a) (w 0xbbc5978af10b96 0x24745ab8d750336 0x18bc52c82410c7e 0x83c492890701be))))))) (q (q (q (q (q (q (w 0xd6628082ce841f 0xb3c1ac84f7041d 0x534403877b076a 0x244a071c27b01c6) (w 0x241c06f80e315a2 0x38e13d877b076a 0x38c107c12b1581 0x35c56040e3859e)) (q (w 0x38c148892e84f7 0xb3e27088f881c7 0x2d921acc0ef11b5 0x18fc27243b18a16) (w 0x93c62943d18c56 0x241c0ad88f8849f 0x102e148801687af 0x91c645849f07ed))) (q (q (w 0x110e30f8c48883f 0x222224ac4df08f9 0xb345c4882f1b06 0x169c3b2880f0b9e) (w 0x101422b85ed0bd6 0x1b2c45c8d870fe2 0x127e22f895d0ed6 0x115c19a8a990bd9)) (q (w 0x32ec39444bb8482 0x151c2da860f05fa 0x17c5a683490a8a 0x164425d87fb02ae) (w 0xacc0be87d70c3e 0x12ee26f867f135e 0x169c33a82b303b5 0x17c412084570bda)))) (q (q (q (w 0x1f7c6c3847d0ff6 0x1ac44a486c90ed2 0x91c25d87070e1e 0xc6c26f849f156e) (w 0x70a0edc28f0b22 0xa746bc8ab51976 0x76c1eb81c38c62 0x9f44a58ad683b7)) (q (w 0x23c412081a30ff2 0xa7606f86b5066a 0x20e438c814917e1 0xa741778309160e) (w 0xa7606f82470b22 0x1fe4166845717dd 0x1b2465c8a5d1032 0x9f438a871913aa))) (q (q (w 0xc9c35a88f10346 0x70c1eb829d065a 0x23ac444824701be 0x76e147859103b6) (w 0x76a14ec0ef1131 0x76e20585911662 0x10140ab805f17ed 0x89c0c2856f0776)) (q (w 0xeee46789bc864f 0x1ffc41f82470346 0xc9e1208327111e 0x2e9c536841f1489) (w 0x170c19385ed0892 0x290439485050a1e 0x193c28585ff17f2 0xc9e25786350b22))))) (q (q (q (q (w 0x10161238dd91429 0xc9c19486850bcd 0x1252194c591051e 0x1ac43b482650bf2) (w 0x1e743cd88891132 0x127e0c284d9190e 0x10aa25dc08d0d55 0x17ac5a580a70086)) (q (w 0x90422b86590146 0x19fc6c382b30ffe 0x1c5438c89d50d92 0x223c12381a30976) (w 0xca42d382e7093e 0x12bc5fc8a411046 0xca614786350b22 0x20841598bb10855))) (q (q (w 0xe7438586750146 0x17b45a585a705ce 0x17c412084570bd6 0x1f7c6c384951002) (w 0x1c3c35886c90ed2 0x249412384df1916 0xca44788891122a 0xf345fc8a411046)) (q (w 0x1644257864f0c02 0x102c0ed828f0c6a 0x107c3bb88e083b7 0xe7614788868653) (w 0x187c46c88df0652 0x236a194c6010c42 0x282a215c8d91482 0x198467344958bba)))) (q (q (q (w 0x16d417e87290842 0x8242f385eb1452 0x10aa274c58b0c62 0x1c3c36484030a96) (w 0x205c0a884e71972 0x10ae12382b3059a 0x13ae65c87090109 0x205c58583bb106d)) (q (w 0x2bbc525861709d6 0x8f43a584950fee 0x91c12f83350482 0x35c5f843bb8b9e) (w 0x285441b87190292 0x10ac1dd82ef0612 0x23840d184e90b9e 0x221c46f858b1a3a))) (q (q (w 0x1012194c329051e 0x173c47082cd1736 0x20c09843bb8b8e 0x1e40a480d7013a) (w 0xbbc18482fd106e 0x11a4470442b8482 0x183c159877710f6 0x1642158729066a)) (q (w 0x9041dd824700a6 0x1c340d18a728857 0x1ddc43d856911c2 0xcd430782b3141a) (w 0x61429982470e52 0x20dc0a48b7088d3 0xeec21584690612 0xc7446d43bb8482)))))) (q (q (q (q (q (w 0x11a64de8ad70857 0x1fdc1dd8dd50dad 0x91c663824708d2 0x37c06b842a8777) (w 0xca41dd88171882 0x76c1478887048e 0x70c47443298816 0xc720e1c1db0652)) (q (w 0x91c0d18dd9011a 0x162c44388e111be 0x1884520828f193e 0x76e20588d911b6) (w 0x2fe4485841f1211 0x26ac47686311996 0x23b46c688fa863b 0xc7618e84b7095e))) (q (q (w 0xca625681d511b5 0x2fe4470841f11bd 0x237431883291996 0x379a18ec31d11b2) (w 0x76c47088df01be 0x12cc64f863117f2 0x188423c824711ba 0x76e20581c3063a)) (q (w 0x76c194c5911661 0x76e20581c3063a 0xa3c44689751355 0x70e0e181db073a) (w 0x27320edc18516c5 0x22c1f681c7015a 0x8bc4ea89970dce 0x2fdc53586c30d8e)))) (q (q (q (w 0x22e26f8b4d1b0e 0x37c117c50f11b5 0x3764046827d106e 0x162c47088df0346) (w 0xa3c44382470b0a 0x290404588d8863b 0x236c46e87f715de 0x20dc06f816702c6)) (q (w 0x68c6ec808d04fa 0x238c459813d0ade 0x22e46f8185048e 0x1ad439b852511b9) (w 0x22e04588e11996 0x347447081a30119 0x35c07f86c11292 0x13aa1ddc247027a))) (q (q (w 0x58c40b87f715de 0x22c1dd883702be 0xcac4438247063a 0x22e0e1828f0666) (w 0xeee3618dd511bd 0x22c47480ef045d 0x278c1dd80fe845f 0x35c18e861d048e)) (q (w 0x70c09e822f106e 0x2a92045c08b11d2 0x22c1ce422f8bf2 0x107c3a788fe8117) (w 0x11e40c483b911fa 0xc76147861d1046 0x32d4581832f13e1 0xc7630e8823063a))))) (q (q (q (q (w 0xc7618e832f0e7d 0x2ae46c381630fe1 0x117c3b58aa50d96 0x4f445c84df12ba) (w 0x347465188f0873b 0xa3c09e839d1112 0x305c44643bb9606 0xa3c09e83bb11da)) (q (w 0x20ea1ddcc3b1606 0x118c18c815f011a 0x11f415b81831036 0x19fc4d78cb90662) (w 0x1b044ea89971292 0x10ae12389010d86 0x35c3fd81631075 0x137c21580ff1b0e))) (q (q (w 0xeec44588eb11f6 0x30ec32784af07ae 0x187c2c8813d1606 0xc74318828f053e) (w 0x1ca21ddc1c30116 0x1ddc2e3832b0c1e 0x23f4475841f11fe 0x1ad4476442b9116)) (q (w 0x11a62c888f1039e 0x5a44768ad70ff1 0x1c1c65c881902da 0x11a224ac2470d82) (w 0x2c1c13e82ef0346 0x37c60b84951292 0xf5c215813d048e 0x70c1dd808b063a)))) (q (q (q (w 0x5b4276880e88d3 0xe745ba888d154a 0x10ac234888908be 0x22c18e813d07ae) (w 0x2d8a1cec3bb0386 0x30dc40785a712b2 0xc9a215c18502da 0x223424f83278b4e)) (q (w 0x223c44c88910856 0x10ae19583330b22 0x28d2193c327190d 0x12ec41f894901ae) (w 0xccc0d183270a1e 0x2102193c2470656 0x361c06b880102c6 0x322c38786c901fe))) (q (q (w 0xf3409e8327122a 0x164431a864f0c02 0x2e2193c247095e 0x200438780d700be) (w 0x59c0b78c8b1082 0x91c09e89151216 0x11a6287883c8173 0x37642d3808d186e)) (q (w 0x68c1238591190e 0x32e44c7808c892b 0x5b40b3881f107e 0x2e40d184951212) (w 0x18041e68333064e 0x12bc2c886350c9e 0x107c49240b9848e 0x10ac05c88f9123a))))))))) (q (q (q (q (q (q (q (q (w 0x12bc3278601079a 0xc742c8839d0c6a 0x2e61dd81c30116 0x341c36185f91339) (w 0xa3c05c41c381fe 0x102c04585911662 0x2e61cc83c48117 0x5a18ec4290275)) (q (w 0x17c04243278516 0xcce3908af2810b 0x114c1e481cf0755 0xd8c002801f07c2) (w 0x1c842bc88ee8733 0x15a41cc8b6f0072 0xb140c28dac8073 0x191c40c88ef0fa2))) (q (q (w 0xe645b7439d8e42 0xe4000839d0b1a 0xe665cc88ee8073 0xe644b68b9911f9) (w 0xe640e7885c8733 0xe403e81ad0b4e 0x13ec1eb836308a6 0x1fe201cc25f006a)) (q (w 0x1c8419988390196 0xe601c832680fb 0x12c41b388530755 0x1422983e10072) (w 0x13fc004403989f6 0xe6045803909ea 0xd8e40d87211031 0x2e9a1b3c58d186d)))) (q (q (q (w 0x13d427f87270e42 0x20d43658b368777 0x1edc54085030fa2 0x340078c0f039e) (w 0xeec38084f509fe 0xeee27d80390002 0x23c21e6c4b1134d 0x73c215c8ff0e42)) (q (w 0x270224ac0af079a 0xfc0e7842b0962 0x114c24a83e3009a 0xf341458dde892b) (w 0x32c3fd449f8e02 0x6e203ec07d1076 0x25b405541b98482 0x1b243e78647138a))) (q (q (w 0x6e403ec54d00fa 0x114c0768045007e 0xe7400040ab819a 0xffc00b885d01db) (w 0x1f4120884b0516 0x2bc2a6803507ae 0x2ac1f180e7016a 0x2ae24f80cd092a)) (q (w 0x173c2f485a70731 0x3b40b68335059a 0x114c181828b002e 0x21741ff803507ae) (w 0x66c47a40e787fe 0xccc5b7829b11fa 0x1f40ca85c304b6 0x90411e82090e96))))) (q (q (q (q (w 0x18f421580e7044e 0x2ac14580170606 0x183404a407d90a6 0x2dbc42e80ed059a) (w 0x90411e874b032a 0x5c0e780e7046e 0x1f418081670516 0x2ac1f0803507ae)) (q (w 0x6c410f8b20806b 0x11bc429829b074a 0xa2c06489f504ba 0xd438083cd0606) (w 0xe41dd84fb0156 0x2c345778bea806b 0xe609e816f01b2 0x1fdc1208aff0849))) (q (q (w 0x1b2c49f80cb12a6 0x2c3454087d10f8e 0xe4145801701b2 0xe641b88db11c2) (w 0x17a432385a71721 0x171c4e988df0faa 0xf8414580170c9a 0xd42818039089a)) (q (w 0x13fc67340398116 0x13ec01a803909ea 0xe63548016806b 0x1d2a03ecae30f61) (w 0x2ae0af8237031a 0xfec21c83f90b59 0x137c273881881cf 0x63607788fa81db)))) (q (q (q (w 0x6e625a84af0771 0xb41b984090bd9 0x87e30f87dd1416 0xa2e34682911101) (w 0x104a15ac2b51789 0x2dc48943338baa 0xe760c488fa8733 0x23621ddc06514d1)) (q (w 0x113c29343f9888e 0x109609088da87f7 0x227a21cc8fd11d6 0x111e45388a10242) (w 0x1256276814f1699 0x247224fc9410cd1 0x1c4c00b44bb8242 0x21240a48ac489d3))) (q (q (w 0x51c54144eb91d2 0x1941bd842d01b2 0x318451f883d0af6 0xa0c1ec831511ba) (w 0x171c3078af50996 0xa0e2c28ccb0eee 0x12bc2948d1711b9 0x2372291cccb0eee)) (q (w 0x148c47645258242 0x229414188fb1482 0x24244468585051e 0xa3400b42839a3a) (w 0xa0e44682830a47 0x23f21fcc3f911d5 0x48441b4425884a 0x484045452d907e)))))) (q (q (q (q (q (w 0x2bd229bc0170526 0x15663bb85c70c1e 0x10e229bc2910a6d 0xf622b1c01701de) (w 0x1a1c53689e11476 0x13d435e81210c1e 0x18cc0ea87770b8e 0x161414680171a3a)) (q (w 0x34741fc8563084a 0xa3400b8633130a 0x332a0eac5850506 0xa0c0ea8425896e) (w 0xa0a0eac28309f6 0x2bec05b4425884a 0x222c1dc882f1572 0x220466584ad0a06))) (q (q (w 0x261444480170a6e 0x223c31982830b0a 0x6229bc1d51a3a 0x296c42780d306fa) (w 0x289c0828101115a 0x1b2c3758747143e 0x340c1df876b0ece 0x6603284950af6)) (q (w 0x2da1dfc2d10251 0x220444583b90032 0x14dc311829113a2 0xa7c212888714c6) (w 0x222468e888f1126 0xa0c2c2898503aa 0x48427440198c66 0x124c25c41d5911e)))) (q (q (q (w 0x14544448ccb03aa 0xa0e1d68d1d0032 0x3641bd8c2d01d1 0x1945b08149155e) (w 0x16142e386b50526 0x6412f8d1d111e 0x1094520888a884b 0x5a141c2830b0a)) (q (w 0xa0e00c82830516 0x22c440868d0031 0xa2e14e82838506 0x222c25481d51111) (w 0xe840dc88870516 0x347400c82831132 0x75634689708373 0x23e2141c68d088d))) (q (q (w 0x6e2145c91d0242 0xa2a14ec5851aaa 0x1ba464f84a91aaa 0x16140dc828d002e) (w 0x355447443a19a3a 0xe860dc85850742 0x21221acc35911d1 0x127c18a837b155e)) (q (w 0x241c03285c70d6a 0x641d08359053a 0xf5a14ec1b90b0a 0xa7458184af1aaa) (w 0x1ba464f85850c66 0x1a3455b429d8372 0xa0a1d0c29d0032 0x34741d084a9095e))))) (q (q (q (q (w 0x1ba41478c9f0032 0x6e41468017053a 0xa3618a86b48507 0x20c21d0cb0311bd) (w 0x6e400c8585051a 0x6e414780190d1a 0x1a3414e428d853a 0x34ac44f429d8032)) (q (w 0x1ad424f84cb06f6 0x642c2829d0b8e 0x6e4374828f193e 0x56a00cc28d0506) (w 0x327a0dcc1891172 0xdcc2df42838c46 0xeb4045428d800a 0x7f60fe85c0853b))) (q (q (w 0xdce12381850ec5 0x2dfa212c4a9193d 0x2a2c22a44958c42 0x127e0c4815b1022) (w 0x23b21b6c36d0011 0x18846e5439d873a 0xa0e14180168997 0x9d414f82c316d5)) (q (w 0x158e5888b288a6f 0x1d7451f8ad307c9 0x21e06f808687cb 0x23f22b3c0090689) (w 0x5ac1fd42998532 0x160e22b85d887f7 0x20e22c4c2ef0ab1 0x236447585031bd6)))) (q (q (q (w 0x228447684b7095a 0x27a2d0c2830032 0x179451f839705ce 0x147c29080490e6e) (w 0x171c25c8cdb074e 0xef41f243978846 0x66c2b28397096e 0x24d43ba871b04fe)) (q (w 0x162468e85c70ab2 0x37c24986670b0a 0xe5e2d082830032 0xf9645284ad1145) (w 0x35c2b2c1471519 0x318441e80650336 0x12bc24e850f11ba 0x12762c28019095a))) (q (q (w 0x23ec25b829911b5 0x12762c48d1d093a 0xe5e141839707ca 0xe64077849d0211) (w 0x4261418017072e 0x1ff438284510981 0x2d9c0a38155107a 0x1942e385850b12)) (q (w 0x23ec25a88dd0c66 0x42425988a50952 0x5c14880190506 0x4242c286b48213) (w 0xe5e06b84ea8523 0x37c5628c830d81 0x1fcc5078a28893b 0x5240ab88311812))))))) (q (q (q (q (q (q (w 0x171c389849d02b2 0xbbc08480171a3a 0x161400c840b0522 0x127600685668523) (w 0x161400c85c716cd 0x159c17786b48acf 0xa4454580650b0a 0x1c4a148c1090816)) (q (w 0x42400b82910596 0x34743894291875a 0x42400b82910926 0x12d425483588523) (w 0x23e4077871286b3 0x25c43468d1d06b2 0x42414180170c8a 0x4221acc2910116))) (q (q (w 0x172c655456789d2 0x14bc61582a909aa 0x5c0c485850ace 0x23a2154c3590212) (w 0x1a3426ac3d7095e 0xa0c14884790552 0x1fca1acc10906b2 0x320c3608ad70b06)) (q (w 0x34742e386b505de 0x227c2c284af1146 0x18cc04582a906b2 0x42428a82830032) (w 0x12a446d41098522 0x12bc4754283896a 0x23a2141c28311b2 0xa4a148c4d5096a)))) (q (q (q (w 0x97c00c82750116 0x22c45142a98212 0x135630e874e86b3 0x42412f8de30031) (w 0x1b2408044d589aa 0x48448445678e32 0x1b8a154c2a90b07 0x1941238ac71baa)) (q (w 0x16865cb8c8a8b13 0x16f613e894b1259 0xa7c378831916a6 0x242218cc24704ea) (w 0x1a341ac45258a4a 0x12dc00c8d8d11f6 0x13546658291095e 0x521acc109075a))) (q (q (w 0x6f429d85390b52 0x1e6434b827d0e6a 0x1c3402a80591292 0xa7c64585a10e0e) (w 0x6f60c2824704ea 0x6f229dc08b12e1 0xa0c06f85f508ce 0x332c26a829106b2)) (q (w 0x6f60848019075a 0x37c08482471439 0xeb466583590506 0x1c1a233c1bd0032) (w 0x14de29b8dd315d2 0x14ea2e0c0590b41 0x170429b89fd02b2 0x23cc06f81bd08ce))))) (q (q (q (q (w 0x19141ac828311da 0x12d425b8019048e 0xeb426a8ccb0522 0x347447741bd8212) (w 0x6f466584b506b2 0xd66045889e837b 0x23a2212c6210849 0x135447c81bd0976)) (q (w 0x119e68e84250212 0x11e43468d1d088d 0x12ee23381bd0212 0x1a3425d84251141) (w 0x1942d044bb88ce 0x14ee12380d70a6f 0xbd4231817f0631 0x2da455281c305e6))) (q (q (w 0x70e26f80d70292 0x29ac0c189db0905 0xc640e186aa8633 0x237c00c8109048e) (w 0x23bc26f8917037a 0x2dca18cc42508ce 0xc6404581210a76 0xc6621280190212)) (q (w 0x42412f821f0a85 0x1604297861f037a 0x12ec68e8318843f 0x109621288ec8633) (w 0x422233c4ad1995 0x347423384250552 0x132c14c42a98632 0xc660de82a911b6)))) (q (q (q (w 0x87c01d85b30519 0xc642978581009e 0x6413a86330996 0xaa40de810904be) (w 0xc2429d883a8077 0x1a3445185850d6a 0x135448381090032 0x6f446d803b11f6)) (q (w 0xee1548d1d11fa 0x1bc415281830709 0x252413e819d127e 0x32e2027c24701be) (w 0x4fc391419d972e 0xcc4027421f858a 0xb9c599404f848e 0x179c28f842108b6))) (q (q (w 0x274c19585eb1452 0x318410d8293035e 0x1c643b9849b06f6 0x171c2ac82ef160e) (w 0x97c13a82cb1996 0x124c0de84d50212 0x161401d801901be 0x624570815a8033)) (q (w 0x42616c80168077 0x2eda0dec1511275 0x2ec210dc1690482 0xb6414a428d8e96) (w 0x35c0964293866a 0xa562c38694825b 0x5a0dfc1bf002d 0x27b436142a5818a)))))) (q (q (q (q (q (w 0x173c66186868553 0x96612c80168597 0x2cfa062c0c5077d 0x18ac31f42d98bfe) (w 0xb8e17180168633 0x5a0c7c18f002d 0x257c00b427384e6 0x32612f80c88657)) (q (w 0x5a060c0c1002d 0x2fc00b40bb8176 0x9b61368016817f 0x5a063c0c7002d) (w 0x188c00b426f84de 0xefe3148016870b 0x5a212c62f002d 0x95400b445b8c5a))) (q (q (w 0x95e12b801684ab 0x5a0c8c191002d 0x97c0ca41938326 0x66612f8198832b) (w 0x5a135c26b002d 0xb4400b42e585ca 0xb4e169801685a3 0x5a233cb5f002d)) (q (w 0x258400b44bb930e 0x13564bf80168997 0x5a28fc25f0c05 0x65c00b4559941e) (w 0x77612f81dc832f 0x5a2c0cb59002d 0xda400b45859866 0x168612f8a9486d3)))) (q (q (q (w 0x16fa2afc55f002d 0x97c6ef45bf84be 0x174e44e80168b83 0x5a2eac25f14f5) (w 0x1c7c00b45d996aa 0x1e00380168bbb 0x27d20d6c25f0359 0x97c06845e584be)) (q (w 0x97e164801681a3 0x5a071c0e3002d 0x31400b42c996fa 0x3160008904802f) (w 0x17c647b801911e1 0x180603d83610829 0x22a301c17f04cd 0x183c3ee462388ee))) (q (q (w 0x18a62c58b0f0b62 0x188e38686e70c45 0x14243938d790125 0x2340ff883b084e) (w 0x2adc0d1840b048e 0x18c400c88ff0636 0x23f46bc89b28127 0x91c31880931bb2)) (q (w 0x24e18d8ab70816 0x2adc00c862311fd 0x10242a241ff8636 0x7242d982270bda) (w 0x14442ba80650e4e 0x1f5c284808b0b16 0x23441d81ff02fa 0x1c1c38689490dce))))) (q (q (q (q (w 0x2adc0d1840b048e 0x7fe00c88ff0636 0xc6c55b824704ca 0xdc42a244098816) (w 0x1c9c28185b30972 0x10240be85090a22 0x21c04583ad17f2 0x18c42c5831b156e)) (q (w 0xfb434f86e08813 0x68c47e87d715aa 0x16f2213c2470662 0x109c20481a3048e) (w 0x2adc049890703fe 0x102c00c88ff0636 0x159c13e40938116 0x1874324864e83ff))) (q (q (w 0x340048d5a8813 0x20e40c4883a884f 0x17c40c488fe8acf 0x198c12b861a8b7b) (w 0x129423582de84af 0x188e62c89c685bf 0xf8a316c0ef1a5d 0x2802317cc59017a)) (q (w 0x270c6e941e983d2 0x35c6f7840a8c67 0x2b1231fc01911e2 0x52413e86499296) (w 0x102c47680d7048e 0x68c31f88ef183a 0x18fe00c88f10116 0x56a130c2611365)))) (q (q (q (w 0x1c274415b8312 0x15dc1e888a68ca3 0x209a1e8c019115e 0xb74094436386c6) (w 0x27544cb8a048cd3 0x1c434e86ba8d27 0x7b60bf81ec80e3 0x1da43ef85ef08f9)) (q (w 0x15022f7c70f0d62 0x1a561b085b30b1a 0x241234dc0931145 0x7cc2f340938126) (w 0x404945e7956a 0x41234ec8a30127 0x36f4064469f93ee 0x121c244861508de))) (q (q (w 0x1aa62c683650c56 0x18ac24386cd0a3d 0x1aa6354858d06ca 0x1aae2c683650a3d) (w 0x2e6006843f0171 0x1aa42ec83450ba5 0x112465245d986ca 0x185426540b98172)) (q (w 0x2e42ec44cb86d2 0x163435484cb06ca 0x132e34488988173 0x11b41b286a90ba5) (w 0x21c44540b98172 0x38c4c545d39572 0x13f422540e38d12 0x296440383b500be)))))))) (q (q (q (q (q (q (w 0x201a1dac0010d12 0x129c1da81570d12 0x2e422b8449087e 0x112e0778000876b) (w 0xed605c84a7076a 0x13f6237846d0939 0x14242ecc1451079 0x1f043fe805f149e)) (q (w 0x309c1de822b0d53 0x112421f83b508ae 0x22921dac0b90962 0x173434583db0412) (w 0x129c0c689130b1a 0xf221dec0b90962 0x34434a849d0846 0x18ac30a846f08da))) (q (q (w 0x3461da858d06ca 0x73406181f70329 0x1f443588b63103a 0xed42c6890b1502) (w 0x244c068868b114a 0x12c40be84a7031a 0xfcc0ca41f78172 0x34606881f70562)) (q (w 0x2941e480490101 0x229409e80530482 0x3641c88bed0202 0x142441e41f791f6) (w 0x1b2c3e086a903ee 0xed44858a810fa2 0x3446e1858d06ca 0x7de05c84b1094e)))) (q (q (q (w 0xf24020803f0511 0x11b61ec868687e7 0x22340fb8c270b9a 0x242c30785b519c6) (w 0x370c5b789ff0a8a 0x16341b280d11a4a 0x2e425884a711f6 0x198434a8c2681a3)) (q (w 0x1346b441f78c1e 0x244c1938b2688df 0x2e425884a7031a 0x30643e3449d81a2) (w 0x17364858a810346 0x13f41a182590c35 0x1724102822b06d2 0xef40fb85cd0a5e))) (q (q (w 0x1634315849d111a 0x2e425884a711f6 0x6442a240d181a2 0x352c4ca42058b6a) (w 0x1f0406f81a3055a 0x18e40be888d1216 0xed40688d250c7a 0x2e425884a711f6)) (q (w 0x2492068c3650b1a 0x1a24071839519c6 0x129c00080d101de 0x129c22540e38172) (w 0x132a12cc98b0172 0x2e4253888b01de 0x342071c0e301a2 0x144423f42ad8d12))))) (q (q (q (q (w 0xd940d68813055a 0x2041e441ad876a 0x16d41fe8544855b 0xda61da858d06ca) (w 0x27fa1cac46f07e5 0xd941ca8617032a 0xf6431e83b50b1a 0x6521dec0e306d2)) (q (w 0x2eec0d843f386d2 0x27fc30786170512 0x16341de853d07e6 0x6b431e80b9094e) (w 0x6b6071836907b2 0x1400ec01d0559 0x129c2c68365035a 0xcca0d6c3b50172))) (q (q (w 0x18ac1b481ad0a5e 0x2e424280e30b1a 0x1400f82ac835b 0x182c27e86ab18ba) (w 0x2f440e689ff0d2a 0x16341b2862b035a 0x6b61da80b9094e 0x38c0d6832704b1)) (q (w 0xf641ca40d181a2 0x185c1b28d25040a 0x22ba071c58d13fe 0x12c4488868d05fa) (w 0x12d41b2858d040a 0x1b020d6c0b901a2 0xcce56b82599832 0x284052816902e9)))) (q (q (q (w 0x90403383c90092 0x24440d18333100a 0x151425389050962 0x370c491858d06ca) (w 0x2e425a8897000a 0xeb407181d501a2 0x344258891108f2 0x752071c0b9096a)) (q (w 0x3444888479075a 0xda605c84b1096a 0x20121dac0bf17a1 0x17ac19982231802) (w 0xabc197832d0346 0xed446980c704e6 0x38c1b48327112e 0xd9425889110c56))) (q (q (w 0x3444828dc31246 0x185c05c84b5094e 0x1a1a071c58d13fe 0x176c3078d25035a) (w 0x16344ff80e30a8a 0x34415540e386ca 0x6b605c84b1096a 0x6b4197c327115d)) (q (w 0xcce05c84b501a2 0x2821dac2fd03a9 0xf6c1d5804902ea 0x9041e487370bda) (w 0x2b5c081880500a6 0x248a024c90501be 0x5d60cd81a30d7e 0x54402486c11832)))))) (q (q (q (q (w 0x126482858d022a 0xdec60c822b1639 0x17c52e893d0d82 0x37c4a3880502ae) (w 0x22bc02488270212 0x38c1da8193035a 0x16341028333112e 0x2444253890506ca)) (q (w 0x2e425a80d10962 0x42a024c3ad08f2 0x2974365878d02ae 0x37c0248457100a) (w 0x129c4828333112e 0x34425884b51222 0xa9441340e38172 0x13f407184e7039a))) (q (q (w 0x24440248449087e 0x2e425884b501a2 0x12d406889051326 0x2412024c0b9094e) (w 0xb146a340e381de 0x1a5427e410b82a2 0xd9431581cd17a2 0x24141b489928327)) (q (w 0x2e425384b501a2 0x211c06c8952835b 0x24fc132833502be 0x361c36186c113aa) (w 0xc0c1ca8457100a 0x33bc50a433385ee 0xbbc1818897048e 0x262419988d286d3)))) (q (q (w 0x185c30481f10baa 0x16340ca85b50a82 0x5f40d6862b06ca 0x244425389050092) (w 0x2e425a80d10962 0x351c14488968667 0x17040a882c50362 0xda419988270bca)) (q (w 0x248c2a086090c2e 0x7340ec82b10b6a 0x12c4488851f032a 0x24bc0be84a7120a) (w 0xd942c681ad13c6 0x2e425a80490c56 0x1ad81a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362288214),(1,66527433515093),(3,127008962437172),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,1878060425221546037),(10,11953868503918762827785),(11,7859096689706898915380),(12,2040039),(13,139103590424733),(14,4706088545150464913530827157061765),(17,846764701413228677),(19,108313439338637),(21,8523251546600273862791),(24,16644571189),(26,1013416031312355400),(28,1139548157161881652),(29,186922815889437),(36,125908377215028),(39,8377397775155182643893644424568885),(45,12101532542244949114885),(54,13422952585),(55,1612349146651205687),(56,188186834870795995242748231684),(57,963825851366547529),(58,8560302678878136615108),(62,626460531142316860569103245448),(63,936861435589664925),(64,126458200121478),(66,18790719505),(67,117658347823127),(69,16711688264),(70,1396146124410372127),(72,609136323133382041685091147919),(73,14362878038),(74,40877939517238254298639882952757133456),(76,9335034403677772824780),(77,238046347968529),(85,869292045533159572),(86,1531274456545288211),(88,74357940935341590908674195),(91,138555177050236),(92,125908578640073),(93,86321663205428),(95,117107988783156),(96,86321663090740),(98,16644751446),(99,117107988668468),(100,702643465285042229),(101,153933708443665),(103,4990029900805916650421184577552518),(104,125908377215097),(113,139104865665144),(115,32946918298147842523758608),(116,3726571094801736007702),(117,711654507393851420),(118,954848891298914397),(119,2072663),(122,1130522268155822230),(124,968382234062151812),(126,3394583760613008392200),(132,106115556941876),(133,4612122915423690072093),(134,8523368657784785150088),(137,102265185853586),(139,1044961021591396497),(143,1135017063770292289),(144,55531042054197),(147,31435797935134300738854948),(150,4464580480334823677969),(151,1117010913141383191),(153,716158662549340300),(154,9335174023512558469308),(155,1135023660840157249),(161,10920940906133837873169),(165,711654512695975969),(169,8523413684433733386406),(173,8322211925),(186,1117018609722777639),(187,7416370328338242347144),(188,139101979811997),(189,869283245211238428),(192,123709421092950),(195,1139547059529613432),(196,16979255381),(197,107605761608481293115760645),(198,139103255052384),(199,95118829854772),(200,125905692565556),(201,1031441426482274452),(202,94569074032693),(203,139102516387892),(204,125355399610421),(206,4611924736697375571976),(208,1842126185061433376),(210,10920940922625371209735),(211,136904567357641),(212,127007083511974),(214,1031441426146435204),(218,1819512527936503857),(220,53332153114679),(221,127008761372873),(222,436896997308604438),(223,1013428127953821748),(225,2535563673064374704551986060320772),(229,3837138959907057483784),(230,1031441426750709908),(231,127008694149313),(232,125908511531209),(233,169329153187885),(234,65591309826833867824857160),(235,307041168638452088749129302044),(237,1387177411485278237),(238,864795044049289269),(239,1333132015054487588),(240,1477237857751474244),(241,12483674284),(244,13134550210374361554989),(245,307041168638452088749129244700),(246,10920963441173599723528),(247,1207024624592855044),(249,12819341489),(250,1013427027637182623),(251,75869098223373424770228320),(254,1135037413527748797),(255,247725469846388744),(258,1044961020786090036),(260,135255903707313),(262,139103859024055),(263,138552894808188),(264,7261357684284088551168453196193858),(265,19647332212729983858376733),(268,154494604845138),(269,7674768878700193783944),(271,4611933745546032029718),(272,1008923972664475713),(277,15504023750),(279,414377898385080342),(282,7121240437007643189388),(285,1031438677636055180),(295,32038969437731422795522052),(296,17613974854745491238302311272268480516),(297,125351037239326),(298,12282388532),(299,9076897086833086128180),(300,154487222624294),(303,9298118361792853803060),(304,139103590424628),(308,3837138961006569111560),(309,12684927028),(310,12684795956),(311,11074183220),(312,1477237857751474246),(313,9002857882567748780084),(315,23958126600),(317,1135025311919300631),(320,436895897998622749),(321,1121515609998917704),(325,9298185950421209129013),(326,869298094659068061),(328,1135044009858662472),(329,74960522115103457289699485),(330,127008694149296),(332,1026938377012428873),(333,855784546461073558),(334,16711753921),(335,1491011),(336,269902968788186869195566759980),(337,61964864567030738534408327),(338,117108525670452),(339,6287809439765410196378456122703894),(340,1265558229099184181),(341,1117015861279785025),(342,574473699359187611514993442950),(343,106115557081140),(346,169329153237045),(348,9334903781686459678748),(351,9298059818841827450941),(352,9335151503865019850935),(355,127558852550839),(356,9002984002601855721524),(357,1126035162612236463),(358,106115557081245),(359,9298113844446847803421),(360,103915527053364),(361,139100905914420),(362,139100905914525),(363,1022440824767094985),(364,1130533264211607716),(365,544992731664138257),(367,8449622215536330580174),(369,103915459944500),(370,139100905906228),(371,138554371768461),(373,207263780880439),(374,3984960646211910893613),(379,16644489269),(380,106115691372716),(381,127008962429102),(382,12953575596),(383,1261055729319026719),(386,481941791756042293),(391,84633957858870504177803295),(392,8523220018653901873302),(395,4464607518978239553558),(396,8523427206229543993549),(398,7637807818416556556438),(400,7674624745370176069774),(403,12953509940),(404,16711852233),(405,56825417196149820548546612),(407,1116993320955412532),(408,1387177408264028205),(411,80273342496835),(413,22951944259),(414,869298092913451057),(416,108311694327940),(417,109411205955716),(418,116008275722372),(419,124804368744580),(421,102762605791365006472323078),(422,127008962519223),(428,136902620020800),(429,423332035787274527902787619253090022326303),(430,6653432566578965862610439078215684),(433,9150598488138068492316),(435,1062975421241958576),(438,8043753310768690528389),(439,14647975850254232977426),(440,1031444175731146949),(441,3837377684774584770613),(442,1026932878649892996),(443,1026937276696404100),(444,1026937276964839556),(450,16712114228),(451,262474421489152474352848510994),(453,1117012568382709880),(455,99135754595081671299113028),(456,544992735355478047),(457,7084207323526202335329),(458,4990047229548098434626918186107015),(459,693322591705857941982692171807),(460,138555176222816),(461,8302007728347091222544),(462,1139533865390080096),(463,7416460400330923974791),(464,9187586559574310420552),(465,188022327394323),(466,9003024534998502449353),(467,963883583378350214),(468,1035941177416278150),(469,1035945575865442438),(472,136353871921272),(473,186923151433747),(476,1139528367697477686),(477,328798510483013661),(479,16980549684),(483,9076870067985173766183),(485,11363757359288130379812),(486,1013427027905683604),(488,571994192466255506777087483968),(489,3210026235790146961439),(490,1121520016569286852),(491,138552828133500),(492,12819292332),(493,127557242003632),(494,824256599887757462),(495,15053020595190753755202),(497,112709740839044),(498,9187455935386055524416),(499,102770059001129490444623923),(500,113809252466820),(501,1121522216464916676),(502,1387177408666705956),(503,120406322233476),(504,9076770979996205637767),(507,463926291520200754),(508,75264044950195159594098772),(509,1013428677172764817),(511,125907840344240),(513,129660983916861619886620701),(514,463926291117563957),(516,76473745614134475029651656),(517,16711688244),(521,73752998410183410258919596),(523,1139536613296603300),(524,62871706577752443885592718),(525,108211478896886720404004943),(527,463926292661067829),(530,16443416628),(531,981897982155931678),(533,8486515701484524347494),(536,1265541735216627734),(538,484618917142421686204465839128240196231234),(540,8412679184493467844661),(541,99135754568063921825587208),(542,76170886794267180957376617),(545,1121531562515169481),(547,8412670170696606285877),(549,16980295801),(554,4612077878326361038870),(557,16443547700),(563,1116998818513469492),(564,123159731503134),(566,1126035162746249388),(567,9076694405056833142919),(568,7932955736241568268447),(569,1477237308465422404),(570,127557309030589),(571,1333122119449894948),(573,257519336601526065335468851208),(576,136904768757973),(580,118761551593620),(582,12483698833),(584,1139540462594072724),(586,136903627808964),(588,1012738319093439253098075930628),(591,58034195162550196081524758),(593,57178967015441),(605,16979959860),(608,9076870068533722341521),(609,8322375780),(610,12986944727088527310875),(611,3800484193329906098249),(612,127008962699471),(614,1121512867729408064),(615,3210116308882340233238),(618,16980123700),(620,1603340847884836900),(626,981897982156210240),(628,125350835830836),(629,84634105432843987058434070),(632,6896266878942124277324317242474500),(638,117112150016204),(652,4464580490782197588004),(657,16711606324),(658,8412724213885692452917),(662,8412616104404152918046),(664,15436906723),(666,3800421132486070943752),(667,454903698096013334),(669,454903698230255647),(670,963857191810539654),(671,108207678867607536974618697),(674,1062977070777794724),(677,1261061227816607773),(679,391846156487090205),(682,544992732738011144),(684,797224555756265524),(685,13135468948547038912565),(686,591805464962388553036874498215),(687,604183655802197406704305676340),(689,609136625549358438073316745351),(690,19647332212721736380235784),(691,1139528367697281054),(704,783720903834050612),(705,8412724156710349512757),(706,16980041780),(708,454903698230255654),(711,15052921508301967499268),(714,229254952878133),(716,463918596079820822),(717,7181353014),(718,128108607766600),(719,1265567026467217430),(720,626466576952128180762137075765),(721,391851654850535432),(722,15052993570294320373764),(726,1639370194458083372),(727,487302628465918862921509003406822796001284),(734,9335088446873300566118),(735,9187509997279992905781),(736,702644564997996597),(738,201218077605934),(744,1044948926493753519),(745,117659959279639),(748,1008893184392306705),(750,1139534964633034804),(751,135255568162993),(754,85771907293237),(755,9335160517663089557693),(759,11400650846885726822460),(760,116556286443604),(765,1540287703248609299),(766,1008892084880941089),(768,71335072902910316207382673),(769,169328817643565),(770,463918596079820868),(774,9113547359708362563741),(780,9298194951023394496617),(785,614083549339026091572433305720),(788,1139547610291929276),(790,1116958684795822145),(791,65289853495513810769977478),(793,1697912588882862133),(799,75263565325831590744875039),(804,170978957328406),(805,139103590424753),(806,1040457422366949576),(808,1040432125746790452),(809,15385147558010829815834),(811,1026935627428962436),(812,106115489849489),(818,9298194966416557285481),(820,7121222423158889545868),(825,169328347815965),(828,127557308899473),(830,16980476092),(831,169328817659957),(841,1878051627853119541),(842,1099004218328064201),(843,1751936540138848260),(844,84634105180623714415992887),(845,136903559659584),(846,14362001472),(847,84633367635162277046001696),(848,3800484181234002878517),(849,1823994134176776196),(850,1842008532686258180),(851,1040457417802956932),(854,3514653),(855,1769972931565568044),(856,3547445),(857,169328347856901),(859,16779108542),(862,1135034664748851407),(866,18791014417),(868,3514649),(869,3547417),(871,3416349),(872,139104663568468),(873,3547421),(874,3383583),(876,5030552625516973389041000359534712),(877,1099008066954502340),(883,3481897),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(892,32038895664264827462058000),(893,1261144248528338976),(894,1013428677374386333),(896,1013427027637182621),(897,14942340130748496445506),(898,13691510880),(900,2531609),(909,3547447),(910,1135033008500695079),(912,123703179010133),(913,270246217769025558),(914,14462535618802949144606),(915,981902380337037398),(916,137455665529022),(919,1035941177416278183),(923,127558852673712),(924,1333122671218819079),(927,1139536613296578748),(928,238056951423012),(931,3481929),(932,3514697),(933,12953534641),(934,1139531116745236680),(935,139104597369025),(937,1139538263033618577),(938,7932955736241568268438),(939,1860034478551121942),(942,9298230997419579539660),(946,4612172453921891459101),(948,3514709),(952,454911396825079863),(953,3514711),(956,80273342496875),(958,1026900988382969956),(959,105015844151461),(960,900800198816596040),(961,1855597951952060448),(964,257515709381282299537485193224),(965,954843394345042004),(967,864771401797632064),(968,1134987379439861884),(971,123709555318944),(972,3481957),(975,31133566489232893890838536),(977,3481959),(981,963850593599782998),(983,56630687899703),(985,819735405523927094),(987,1035908187637710950),(990,15101165703),(991,1008886589873487968),(992,1035951067718557792),(993,657604719426961424),(1001,1134992872366907445),(1003,1026938368556441637),(1004,3416445),(1005,762603103169254499858438782982),(1006,9187541525778134745284),(1008,47832447107104),(1010,4219253762770744916197394548359304),(1012,69519064501596539067351127),(1013,725166955476254736),(1018,1117012568181407864),(1033,2072805),(1034,11437373174605322534943),(1041,139104932782281),(1042,544992186539368503),(1049,906280312082334367367880622150),(1050,711649014467035166),(1061,8301958157414907936913),(1062,544994935452770340),(1065,127007351972033),(1066,9150553451591300604024),(1067,16980582629),(1068,154487222870038),(1069,31133049971385583588859926),(1070,126459139006569),(1071,1603338098971279413),(1072,7932964725840985636894),(1073,544992186539212853),(1077,1071984270032773325),(1085,1387164214594281522),(1089,1139529467276443844),(1090,76473745614132275872170184),(1098,262463238002862224959869075460),(1110,10920940921527000735752),(1114,544992733543440434),(1122,8412670170691841892436),(1123,1535784103621312585),(1124,7379517371482253041727),(1125,123709555220625),(1126,9298185943824139755625),(1129,1116972980930379896),(1138,959367336615452819),(1153,13134550210374361849861),(1159,1139477233158365237),(1164,13208413748962578325511),(1168,13208337187768711503919),(1172,74357719596934553157288087),(1174,18791079958),(1176,1540287703248683081),(1177,1540287703248683087),(1179,3416421),(1180,227054990180374),(1182,391851652635869192),(1183,3383639),(1186,468430991934406711),(1187,869299194304897169),(1188,3383607),(1189,2547993),(1190,279253417023766550),(1191,66527433400352),(1192,1135044003617046582),(1193,188022327238678),(1194,1396149973036736534),(1195,11437373172956055117855),(1198,1531292599292977237),(1201,1387144422915194909),(1202,188022327394335),(1203,16980582636),(1205,12986944727637813362705),(1209,16980541628),(1210,9187455929888497270838),(1211,9150310206077084893214),(1212,7010555477762455625873),(1213,1387164214929825821),(1214,36574064795469738422878230),(1216,3800484190580992712726),(1217,139104932921560),(1218,1121531562716569813),(1220,1031441426146369683),(1221,138551350992993),(1225,136347764326487),(1227,3416405),(1228,9335151505515361149124),(1229,9261337509272361509036),(1232,139104597409980),(1233,12618036865012607639574),(1234,16980287693),(1235,972894631259349140),(1236,27917549576),(1238,7564011842069356322970),(1241,16980418748),(1243,262470492037476332793191841836),(1245,544992736026746911),(1246,1261061225668927505),(1247,1013427027636887697),(1249,3088693),(1253,136901479456832),(1254,262474420603587145679784525828),(1255,1139529467276443796),(1256,1121530463204942039),(1257,15503728817),(1258,3416373),(1259,16980222140),(1263,31435797993682746101760036),(1267,3383655),(1268,4464580475936642990109),(1269,139104663568484),(1270,1878047778421571637),(1273,85838345315539250143535116),(1276,2398324448454615752712),(1277,163281503690788),(1279,8560320698775009566884),(1281,8560262140434176311432),(1283,76473561128672742153453756),(1288,1788082988123422751),(1289,12581147876616525348872),(1290,1396172513494884405),(1291,8486529200182671515712),(1292,2150158270771006118234128973406212),(1295,18791194631),(1296,196266852524068),(1297,130857454403665),(1298,13134536697924534435893),(1299,153936527368209),(1300,130857454641328),(1301,1035947774888738918),(1302,864791192402665526),(1303,954868682508214356),(1304,9150598488138068787264),(1307,1071984268556165296),(1308,4990042280206309504225031536951430),(1311,130857454665901),(1312,136904768676053),(1315,15237474523479968129046),(1316,19931594760),(1317,16845750444),(1318,1139536612960993444),(1319,66527433064456),(1321,186923151433779),(1322,1697907642758242340),(1323,869298093920936096),(1324,1135026966690889852),(1328,153937466957879),(1330,9076897086833086161074),(1331,69219046912734741281742988),(1332,292763115253374984),(1335,8265042121578645217335),(1338,1396172513025105942),(1339,18791604256),(1340,1139538264443338916),(1342,4612122903328927809544),(1343,12545173125541533229092),(1344,25233924199),(1345,31435023117833409923301384),(1347,1139538264443338925),(1348,1396172513494884383),(1349,105563586043937),(1350,2287643984012358369288),(1351,1098997070629675155),(1355,9297978721614351212598),(1357,1265559329550417942),(1358,824256599485046934),(1359,7563957791725995540620),(1360,6937173413731375992851509940633687),(1366,62870636594538024132509831),(1367,436896997308620808),(1368,100617327853740),(1369,1333156202632495112),(1370,139104731644094),(1372,100066162040855),(1373,454899300049330184),(1374,454903698096013344),(1376,138552894521374),(1378,153936527097878),(1380,118210385682465),(1381,62870636653085369849487502),(1382,900806792731754519),(1386,1333121019938250790),(1387,1261061227816607761),(1388,1121524414547656776),(1389,8560262140434175893637),(1390,1333122669205651494),(1391,13208364209916567248966),(1393,7674633752569565028488),(1395,68010047252095123510665352),(1397,117658348609669),(1399,13422952457),(1402,137454927274174),(1403,267426484283635815526437519368),(1406,1013428677173125280),(1409,136905708183753),(1410,487301963811353673864738312059618219671556),(1413,75564874335441879278280861),(1414,126457259958377),(1415,139105000005820),(1417,7121298993149788815517),(1418,1071983718196297894),(1423,1040457422433992870),(1424,134706147893431),(1425,139103657795686),(1426,136905573982409),(1430,7932955736241568268423),(1431,869299194304913553),(1435,153937466613789),(1437,1697904891965784086),(1438,9297978755151536250903),(1442,136905574121688),(1443,11437373174605322436639),(1445,586853704731496090487578239174),(1446,414377899525931016),(1447,1121530462735098057),(1453,123709555335328),(1454,13134568226422474448964),(1456,106115690315806),(1457,1387177408263913501),(1462,13208337187768711561223),(1463,125907840344228),(1465,118211727753246),(1466,7121262956101197553687),(1467,8782892482311230442413477694046216),(1468,544992735355199517),(1469,13208337187768711561271),(1472,1612345298226110519),(1473,105015642783903),(1474,62871559003799854209179781),(1476,869298093987987615),(1477,1139534415213011140),(1482,10920927395334150553608),(1483,20736819208),(1486,136904567349461),(1487,188022595969055),(1489,136903627808916),(1490,10920940901733979267080),(1492,1261038134314115080),(1494,74357461157846294518423702),(1495,1130507972356915350),(1496,869298093987979421),(1497,4575283464424686755886),(1500,468400751941697544),(1502,12886392885),(1503,864770299802419233),(1504,1639378441399271473),(1505,71937838568131166416920721),(1506,169328817692725),(1507,18790744069),(1509,107599010100150317097787465),(1510,1333122671084699653),(1511,136905573966025),(1512,124808865546388),(1513,1261055728781877256),(1514,118210385412126),(1515,66527433064465),(1516,7674633752569565028492),(1517,137455463686303),(1518,13208337187768912715823),(1519,871584746370926599053939122208),(1520,6936846554941240811728777723265028),(1521,1067478469435760772),(1525,544992731664138248),(1526,66527433064470),(1530,16711983320),(1531,468400751941779464),(1532,136905708314840),(1533,65893393982529255817584773),(1535,215511728767022),(1537,3837215527698195202065),(1538,13423403159),(1539,981886983952621719),(1540,112163072237632),(1541,16980541645),(1542,16980590821),(1545,85837127740363342447116317),(1546,126457260597382),(1547,47834460512288),(1548,227054990057510),(1549,62870636653085369849487496),(1550,136904567431383),(1552,137455463833775),(1554,9076770979996407218326),(1555,1008926177124515936),(1556,7563957791726800871560),(1559,33249297426094277419122710),(1560,1873633794092630113),(1562,126455716831366),(1563,1062977070509400240),(1565,1121531562515243209),(1567,13208364209916566986790),(1568,3726679181193598181398),(1569,270245118056071190),(1571,1121515068766961797),(1573,1531277205324726301),(1574,1022632168259496368033604354070),(1575,1860043276791767071),(1576,25233924197),(1579,23019331688),(1582,1108012517094449353),(1583,1044962122311262409),(1585,25233924169),(1586,1117002668415320073),(1591,139104060186781),(1592,4464580488031875031062),(1596,139102516682909),(1597,9335178535360133603501),(1598,1026943868463816800),(1601,227054990114871),(1602,16980582588),(1605,169331569106994),(1606,544992733207724063),(1608,9076770979996205965462),(1609,238050106482743),(1610,136905573990601),(1611,4501446951832616607794),(1612,47834460323871),(1613,153933708501014),(1614,13208945174268498165830),(1618,8560262142083443753095),(1619,8458012418422933938069032061526022),(1623,1697912588882845746),(1627,1139528917520589001),(1628,1387177408264028189),(1630,8264965591174996852832),(1632,869299194305134752),(1638,9150409306713055330424),(1639,18791800854),(1640,463924093772177439),(1641,123709353959584),(1643,139105000005837),(1644,8265123243004034785401),(1648,83021248921632),(1651,981897982156275784),(1652,123709554950289),(1653,16980435134),(1657,123709554925713),(1658,136353133355128),(1660,1116971880478941217),(1661,1261024939570503688),(1662,262474420603564631530274086916),(1666,391859901187940381),(1668,13134550210374361653293),(1669,136354542321694),(1671,13134545706773861965877),(1672,3837283095438648672264),(1673,154487222591510),(1674,10367534088020646502422),(1676,136354543009912),(1677,47834460659767),(1679,153937466621959),(1681,762603103169254499858438660102),(1682,1112516666678870180),(1683,86871082803233),(1684,2535563671855448907461402672087084),(1687,1135043453593067585),(1688,9150598489234090483832),(1689,105563720646689),(1690,391846156487098390),(1692,4612068869477771747350),(1696,153937466892319),(1698,1265650590492172341),(1699,391846156621488160),(1700,391846156487098399),(1702,1035951067986968641),(1703,1026943868732211265),(1704,136904768790744),(1707,1697913690206429215),(1708,139104596902045),(1710,136350113136736),(1711,153938138161183),(1712,8707800064226497896593),(1714,1121521664493649974),(1715,169335864074290),(1717,1603336999258365957),(1720,139104932323485),(1721,10920940922625371529224),(1722,4464566977232992919574),(1723,136904834859108),(1724,139104731275453),(1725,139104731693249),(1726,108211478923908868997832777),(1727,1139547607807819828),(1728,436896998315253782),(1729,53332153114655),(1731,18791276561),(1732,463918596079673397),(1735,47834460241928),(1736,67705601714963629851811895),(1738,270245117116547080),(1739,1116979577060253719),(1740,16980123821),(1743,9076653868810755031091),(1747,139100503269548),(1748,139100905988253),(1749,136905574064329),(1751,9150454358652784410640),(1753,75264709114047156185727048),(1754,391842307055550483),(1755,1121512868400496694),(1756,9334520931187173883912),(1757,1044962121103048879),(1761,1040457422299799716),(1766,139101979730077),(1767,62870046294216368882516103),(1768,108211479504873220928626761),(1769,1387164214594297909),(1771,1860043276791767062),(1781,391853304118173727),(1782,1035951066040426535),(1783,463926290647785494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182c21f8c5d0559 0x7c0e68bd10326 0xd940d680050052 0x7e05c84a70b1a) (w 0x1a1c2ed839505ed 0x9044c486d88053 0x2014423882708ae 0x24440ab814902a2)) (q (w 0x2e425884b501a2 0xf742e7855c8327 0x351c44b82fd0d0e 0x2f40578827058a) (w 0x179400e80c8835b 0x234c17e8028803b 0x24140d6801d0186 0x176c17e8686803b))) (q (q (w 0x34942538193003a 0x183c20b892f1b86 0x2f442a285b50c2e 0xd942c6801f13fe) (w 0x34405c84b50092 0x244423c83ad03aa 0x34420b892f0962 0xd9400f80b9096a)) (q (w 0x6dc67e8264803b 0xa60c78272803f 0x12603b80c10251 0x1f4435883cb14a9) (w 0xd240be8a7e8173 0x258a068c5410a86 0xb2c16a412987ce 0x63e22485b713ae)))) (q (q (q (w 0x24a0c9c6bb03dd 0x1ebc46c409381de 0x1fd400c8a2a835b 0x24e27d8092836f) (w 0x1f920e6c627140d 0x1c9c01085270a02 0x103c5f185e30bc2 0x1d342448491004e)) (q (w 0x2ef40cb82e504da 0x24142598409039a 0x1ebc2de41d581de 0x7540c382990032) (w 0x7561d6809304ea 0x255a0f7c6a50b1d 0x2a5c44442ad85e6 0x3b416788288563))) (q (q (w 0x2224390888a81db 0xde465242cb911a 0x16dc5a58081000a 0x181c22980190cee) (w 0x18742c884b70c9e 0x191442b81d511b6 0x16440ea88da859f 0x19ea199c6450b16)) (q (w 0x182c16789cf04da 0x101425b864f0c0e 0x18740ea88fd11b6 0x1914199801911fe) (w 0x204c4c2856705e2 0x228c19986310a06 0x215c21c41d58126 0x148c4c2864f096e))))) (q (q (q (q (w 0x75444586370c3a 0x236c1068298859f 0x222c167858b0b22 0x5646ca41d583aa) (w 0x1f5c2c888db00ca 0x162c0ea88fb09d2 0x169c13b8538859f 0xb3c15983338cfa)) (q (w 0x236c29587d700ca 0x162c2c888fd09d2 0x56400c88ff0ad2 0xcca167c1d511f6) (w 0x23fc2b7852b00ca 0x2ef2199c1850032 0x1c9a1b2c64f0c6e 0x356432e82390ba2))) (q (q (w 0x1b143fd89d70cf6 0xccc30e82cf11b6 0x56415982bb1036 0x15bc6a281d511f6) (w 0x26cc47e801911fe 0x1646ca42398566 0xa241a4855c80b3 0x78c40d825b1896)) (q (w 0x19e455a8bbd05aa 0x33423a87530c62 0x236c14180ff08ae 0x19436487690ff6) (w 0x99c6ca870f00be 0x75447d81590032 0x187418d82cf06ca 0x1f5a11ccc850472)))) (q (q (q (w 0x4d211cc23910ae 0x215c274426b84d6 0x1a6c0ea88fb0472 0x2364270881683ab) (w 0x156460d85808473 0x5043fe428395c6 0x5060a5883d103a 0x2e520a5c6890f7d)) (q (w 0x28da167c18513f6 0x8ac2e3864d13a6 0x28a461342d58afe 0x1ff2199c4c90afe) (w 0xd962f48451025a 0x4f409f82931039 0x223403280d717d6 0x3652149c0191222))) (q (q (w 0x50615982dd0282 0x8040cc8bfb02e5 0x1ff40318141066a 0x16ec2f4840d08a2) (w 0xa6a031c909030a 0x18c20981ab1252 0x18443098663064e 0x1a1c14985ff0c1e)) (q (w 0x274c1998c7d0c72 0x214c46e80191222 0x171c282850b184e 0x2232031c50f107a) (w 0xbf418185bb06ca 0x2374287883d00c6 0x31f42858c2710a6 0x24442e385050666)))))) (q (q (q (q (q (w 0x35d2031c9d30032 0x23ec41e80e505de 0x644888303111a 0x24220a0c0630612) (w 0xc1c181814105f6 0xb5462f81f68283 0x183c2ff80630afe 0x171c31c81410d0e)) (q (w 0x1cdc2108c2682e7 0x1a1c33089d31452 0x7de2e386390282 0xc9a072c0e50ead) (w 0x394446829395aa 0x191c3e887c70dd6 0x108c41e8b150336 0x24242e381410a22))) (q (q (w 0x23ec0fb858711ba 0x24440b98c7d00c6 0x1bac56a42fb8032 0x318c58a87d10336) (w 0x184c0158327074e 0x244446e86390d0e 0x324c3e843338032 0x144c199888d18a2)) (q (w 0x504343866105f6 0x5cc48485c70c72 0x23ec0fb858711ba 0x18e00c891100c6) (w 0x75c13285f71a11 0x16dc613414183d6 0x75e11e820082e7 0x31ea0f5c2fd0669)))) (q (q (q (w 0x140c47d41f78b72 0xbee0a381591076 0x14c427e82c103c5 0x189c67585b70b9e) (w 0xcce00c88fe8583 0x5c0478215153d 0x1a425f836c842b 0x1dc5e1809d0bae)) (q (w 0x106204ec08f0a12 0x113c3de4365889e 0x27c03d87bc86d3 0x140c404409f86d2) (w 0xde60a7814706d3 0x13d427f8365084d 0x140c0d88c35043a 0x1c8400b8838843b))) (q (q (w 0xc4c09e84fb05f6 0x349c0a383d900f2 0xa6c2918847002f 0x140c693813d043a) (w 0x8760a3825506f2 0xb8c03c81130249 0x2c28183d9061a 0x104023809e8017)) (q (w 0x349c10e800b0512 0x18f409e82550a06 0x854476400b86f2 0x23ec3e0807b0006) (w 0x14442878911184e 0x20f454e85090a46 0x954005881d0ffa 0x51c0ac8155027a))))) (q (q (q (q (w 0x156404e400b829e 0xa2020c5230182 0x1094020858105a2 0x24443e0800311da) (w 0x30412a82870a46 0x20f407888fb197a 0x236a014c81d0ffa 0x140c014404180e6)) (q (w 0x5640a3814f0016 0x109a023c13d02aa 0x2d442584f509fe 0x1ce57588350a7a) (w 0x1cc022803f013d 0xa40238d2709f6 0x5640a3814f0016 0xa41b4813d02aa))) (q (q (w 0x5640a3814f0016 0x1ef2005c13d02aa 0xc341718c07135a 0x12c0268b1507b2) (w 0x4f42e384f501ee 0x34ca014c5030016 0x13d427f800f1096 0xc6c01480af016a)) (q (w 0x53c07540298a06 0x13ec2818029007f 0x5640a3883c8053 0x1dc0608132808b) (w 0x5540ac87fd197a 0x17f2023c029008a 0xa4023804b82b2 0xfc281804a8053)))) (q (q (q (w 0x5c5d682d0808f 0x20e421289bf0abe 0x211c27d883b0e42 0x18f412a81471a4e) (w 0xa428180070032 0x5e023813d0016 0x1e419580490f7d 0xb440aa81590ffa)) (q (w 0xc5401583110b02 0x9540238017008a 0x2e0058029027a 0x1fec40287210ff1) (w 0xa60a38846802f 0x48a015c07b1b9d 0xb4a023c10f0176 0x5ca024c2e51b4e))) (q (q (w 0x268427d850509d2 0x124c1df850b1366 0x2662024c0490896 0x162c240404b8c4a) (w 0x91455e877c809b 0x35e430d86290816 0xd041a3808b0c62 0x1efc0a8865b068a)) (q (w 0x1eca039c7910126 0x1df4160856b191a 0x35e455a89b31342 0x1eac287863b106a) (w 0x54403988d301de 0x1edc0fb801105fa 0xfa43a7865b18f2 0x1e4404987bf0c4e))))))) (q (q (q (q (q (q (w 0x1de34788d280e7 0x220a04ec0ef0f21 0x1efc1a280770952 0xd04039878f1716) (w 0x1ce04e87ab0f22 0x6ec3db856b121d 0x12c411877d11a6 0x2641a0834719ce)) (q (w 0xfa41f1879107de 0x4843be407780e6 0x18ec6bc89b3013b 0xfbc04c868f0f1e) (w 0x1e2c1f483e30f22 0x26204fc07700e6 0xfa41f183ef09f6 0x1e4404f87bf00e6))) (q (q (w 0x2be2878834813f 0x27c3fa85bf0139 0x1e2c1a0834700ee 0xfa41f183ef00e6) (w 0x1efc25680ce80ef 0xd0c31a852309d2 0x1e441f78099068a 0x1e2c0ad83e907c6)) (q (w 0x75204ec07700e6 0x13ec0c0409f81de 0x2ee0b1839e816b 0x56a060c15d0545) (w 0x30c1b640cf92ba 0x3de1f0831881d7 0xb22089c4b115f9 0x114410d4123884a)))) (q (q (q (w 0x4ce31e846c824b 0xa82058c0b30161 0x11540ad40b38b2e 0x256185809482e7) (w 0xe4a0c0c56b1065 0x196c12b80391842 0x1dc1df83470c76 0xfa41f78099068a)) (q (w 0x234c3c883e300e6 0x13ec3df4039813a 0xfbc04c8039013b 0x1cc3c883e307d2) (w 0x7de2ee87b28073 0x1e4210ac3270f1d 0x225210dc07704c2 0x9fc13c80e1049a))) (q (q (w 0x17402b80af05e2 0x1de40d181c5038e 0xfa41f78099066e 0x5f4025878107c6) (w 0x1f44375871b0a92 0x1edc10d878f0c8e 0x162c46980730db6 0xd042d885410ad2)) (q (w 0x1dc3c883bf068e 0x1dc1a381f70072 0x1a2401cc791068a 0xf8c27d8c270097) (w 0x15e46983e907de 0x1a2c01c405d8b16 0x3364255807480e7 0x8ac3db40758f02))))) (q (q (q (q (w 0x1a343c740778ae2 0x18d425784428133 0x3863468038815f 0x27440e2c68b11a5) (w 0x116c01c80e10f7e 0xc9c3d940e180ba 0x66c58f87b708ee 0x151c0be8343038e)) (q (w 0x1741a0834708b6 0x7de070878f00ca 0x102c3db8a8111a5 0x7dc37387cd0456) (w 0x3861a180e10f1e 0x1f742a381fb0329 0xd0402e80570c3e 0x1dc02bc0e1068e))) (q (q (w 0xe41a080750686 0xfa41f783e30686 0x15d402b405d80ba 0xf8c1f483ef036e) (w 0x17446980af0f02 0x28c32c809680af 0xb9c0fe85cf02de 0x1a2c2f685eb0f1e)) (q (w 0xfa41f180390cce 0x12c3df405d88b2 0x1df400e878080eb 0x1eaa03bc5790afa) (w 0x1a3404e40e180ae 0x6de01c808b0f1e 0x1f240db864711a5 0x2e442641b793aa)))) (q (q (q (w 0x1e3c04588d30c8e 0x4840db8267057a 0x2e601c856f030a 0x2e402bc0570ef9) (w 0x4840dd87808173 0x15c05c87b7068e 0x15c520878a80af 0x6de0d185888173)) (q (w 0x29f43c7828f0f66 0x2e42c8878100ca 0x1efc2df877d030a 0xe400c87b707aa) (w 0x1e2c23583470682 0x12c469405780ae 0x20d2025c09d00ae 0x293c0a280b98a06))) (q (q (w 0x234c315877d0aee 0x13f403083d5090e 0x1e5c5ad87810f86 0xd040b687011196) (w 0x140c2a788348377 0xe4162804b0f56 0xeea008c1bb0022 0x195464b41bb830a)) (q (w 0xe8c02d8cfd139a 0x1e7c29587450ede 0x1654167822d0706 0x162c3c0877d00ca) (w 0x11743278b030ad2 0x18841ea87b70c16 0x1eac3bc83370032 0x1e3c01c82bd0096)))))) (q (q (q (q (q (w 0x1e3c0e283410022 0x1df2008c0390022 0x15c42bb87b705aa 0x71602587810c8e) (w 0x7143e886cb1259 0x1e3c281883501b2 0x1e0402587ab00e6 0x4425988d30962)) (q (w 0x1ce31585488023 0x1eca03ac01100e9 0x22c3db87af051e 0x1e3c03a88d30032) (w 0xe4346804b0f56 0x52a008c0110f7e 0x1eac01c80758e42 0x716008878b0096))) (q (q (w 0x114c25b80810789 0x1e3c34687bf03ef 0x4843c0808b0b22 0x234c00c85bf0efa) (w 0x12c008878b038a 0x461a383410072 0x641a0859103ed 0x1ebc29187b28097)) (q (w 0x12c3c081c58022 0x12e00c87b70926 0x1eda0fbc0df1301 0x2620e2c019038a) (w 0x12c3df81c50116 0x384025c8d30072 0x264274809c8133 0x12e008804b0f56)))) (q (q (q (w 0x4401c868b0429 0x2763d980998096 0xe402584fb0295 0xe403a804a81c3) (w 0x12a03ac0e10f56 0x1de03a878b00ee 0x60423284990f71 0x17ec1c189e70422)) (q (w 0xb9c2f4414b927e 0x1ac2c980a70b8e 0x5bc22c86450cce 0x1a243df868b0f1e) (w 0x1eda035c04b0072 0x1ac0e78181904a 0x1d2c34487bf00ba 0x1e2c212834504ae))) (q (q (w 0x1e3c008834700ea 0xe43be809d0d16 0x4602580e10f56 0x443e180cb0171) (w 0x1dc32387d10d96 0x3843d5809d01be 0x12c01c86890f7e 0x4431c81808023)) (q (w 0x1eac04e877d0096 0x1a9c3db401181c2 0x1e0404c87b30f5e 0x1d43c58011003a) (w 0x2b9a008c0e10f56 0x19944dd40398962 0xf5c474801d0a9a 0x17e4278404b8926))))) (q (q (q (q (w 0x1ae03d823a80bb 0x1a8a03ac42504e5 0x6448f40778766 0x22c4554099924e) (w 0xe0c4b2409d924e 0x38647389050173 0x6062d9836b0a89 0x2ab205cc93f0171)) (q (w 0x365c49e41c5846a 0xf405141fb8a06 0x940ca403d814e 0x16cc2a4841503f2) (w 0x2f340f740a3889a 0x9920efc57903be 0xdc08041ef8496 0x35c6f740338066))) (q (q (w 0x18c4524037907a 0x299459641f98d16 0xfdc3508245111a 0xd241b889090a62) (w 0xea424582a5090e 0x3094285837b0e5e 0x64282890b0c62 0xdca0fec46b0c42)) (q (w 0x2424446856d0a56 0x121c1a4837101f2 0x64485850b01d6 0x242207cc46b0c42) (w 0x3e446e421197ea 0x11ac09181fd0a0a 0x170c09940f99222 0x85660a8c2483fb)))) (q (q (q (w 0x86e0c28a211a1d 0x3092015c4510055 0x642358a390086 0x4e419040438c6a) (w 0x7446e41399706 0x8ae3578724843b 0x2c12116cb9704cd 0x19ac64b824b19fa)) (q (w 0x136423e85ab09ae 0x1c3c4f387990ed2 0xd541ab87070e1a 0x15bc0c289df04ce) (w 0x8d60ad845f0a56 0x3741c68a9b143d 0x16dc2f3867c81bb 0x18e42e38505184e))) (q (q (w 0x244c0c6823b8a16 0x7e63e0856903f2 0x367a12bc1451931 0x50445a4261819a) (w 0x255464d82f305ea 0x1b2c38d80d7048e 0x1f2449b87d10d62 0x2c3c48484d50c8e)) (q (w 0x143c31d883d1af2 0xc6c0fc890d0cb6 0x32320a0c18d0cce 0x275c6134279827e) (w 0x35e40c6850b0a0a 0x6340a0888d0c86 0xa1e31d8d788283 0x154c101841d1a51)))))))) (q (q (q (q (q (q (q (w 0x66c166817f0aae 0x17dc2768289103a 0x98c3498267048a 0xacc48688bf178a) (w 0x82c56e429b8606 0xcc00e87db11ba 0x5fc2ab85531212 0x17dc144819b030a)) (q (w 0x22fc1318267048a 0xc0c031890b121a 0x242c14d88ed0067 0x82e159863b00c6) (w 0x5140298c290ff9 0x309c5f68101027a 0x8dc61086610a16 0x20f464d881d059a))) (q (q (w 0x279c10580cd01e2 0x1f1c36586eb0d62 0x18ec32387d10f92 0x9e441e420b864e) (w 0x2234084850f103a 0x1ac433f89130416 0x82c44686470fa2 0x11a2105c9130566)) (q (w 0x333c19a427981ae 0x9fc2e182ef0412 0x1f44365871b062e 0x242c13c81a30c8e) (w 0x1ff214dc63b00c6 0x348a150c94717ae 0x354150881d058a 0x143c09e883d17da)))) (q (q (q (w 0x22fc0d8820314ae 0x191c3e886b1121a 0x98465c40d580c6 0x191c3e886b117da) (w 0x80c150881c8407 0xc0c31d832701aa 0x1ff428785d881ab 0x80e09e83350482)) (q (w 0x23b2130c30317ae 0x253c019818500ba 0x1bac1628cb916c6 0x279c3e489970d62) (w 0x1f443658bc70f8e 0x9843fe405d8c8e 0x3cc02e881d128e 0xc9c10180d5005e))) (q (q (w 0x82c14d888d0606 0xa32017c9130c76 0x20f40bd8511012a 0x1ff402f8beb01b2) (w 0xc0c02e881d128e 0x207202ec63d064e 0x5140a6883d1616 0x8f43fe8a4b04b6)) (q (w 0xcd412082370e96 0x17206ac303027a 0x1b2c06a8d1f19c2 0x1f1a02ec6470fa2) (w 0x223406f86471bae 0x176031890b00ba 0x237400e88251211 0x242c32382eb0706))))) (q (q (q (q (w 0x35600188ed00c6 0x21ec1c1821d1211 0xca0a6c9530936 0xc476814d019a) (w 0x1b2c31e805d0566 0x24fc3e886b10dd6 0x242c54087c713ce 0x223419388fb00c6)) (q (w 0x244c01788fb01aa 0x2232001c1f90282 0x51c5f680d70092 0x244c0c6850f107a) (w 0xce1df8c0a805f 0x632017c02f1149 0x4a448440498a0a 0x1f240c286b1132e))) (q (q (w 0x17654089e90fa2 0x8ec2bf85870a49 0x2694476805d1216 0x6342858049184e) (w 0x2424319864680bb 0x373466b82b3111a 0x309c02e881d13ae 0x196c452802f0092)) (q (w 0x1a2c489818d0a16 0xe0fc8003114a 0x6142bc84e10a31 0x374c4e18c50805f) (w 0x275c6e682b30572 0xcc450802f1022 0x229c28284e5134a 0x275a024c8130a16)))) (q (q (q (w 0x3a024c049050e 0x142c00880490a0a 0x176143867c8093 0xcc6e6802f1021) (w 0x3142031c9a51142 0x91c4eb82b3195e 0xcc45380631102 0x2402ec5b700ba)) (q (w 0x204c28580490a0a 0xc34780ef0002 0x141402e800c8093 0x402488130a16) (w 0x126001868f01de 0x22644038303128d 0x21240a48c8d1b0e 0x1b2c23c83d70a1e))) (q (q (w 0x13a202ec6470fa2 0xbe0ad891d005e 0x2ecc34b82490d65 0x77c5e08bdd0f52) (w 0x2f1c2d2406383de 0x9c4239851b0342 0x35636587490706 0x4a6550819b0525)) (q (w 0x184c0948a611131 0x24742e38af50c1e 0xc2459e84ea8253 0x1bac49f81290606) (w 0x191c3e887c70d96 0x4a61d6857d05aa 0x1d246b5843b0295 0x1f243e387cf126e)))))) (q (q (q (q (q (w 0x235448e86470a56 0x1f3a0a0c0650afa 0x14cc63187d101aa 0x142452c83f50282) (w 0x249466888490a22 0x1a7446a857d0252 0x1a24024898b0d1e 0x18c42640d58006)) (q (w 0x29640c2886307ea 0x22642888509064e 0x12c41289191092 0x1f4435886eb11aa) (w 0x15e432387c713ce 0x23e4474801d123a 0x115c34c88988097 0x214c2c3875d058e))) (q (q (w 0x1b2c02589250b8e 0x24742bc86470fa2 0x1a7406a88e9003a 0x12447c898b0d1e) (w 0x2962025c0030d12 0x35642980638a0a 0x34246458bdd04a1 0x5242ca81df178e)) (q (w 0x279c424873903de 0x1b2c37586b1126e 0x1f243e384010a1e 0x2a04431884d0fa2) (w 0x24ac46a84e9030a 0x247429585790926 0x7428580d5124a 0xe5a06ac8f911d2)))) (q (q (q (w 0x2124046894b0256 0x21240a481048253 0x2a043e886cb041e 0x71a0a0c92500ca) (w 0x66c03281491492 0x15f41938baf030a 0xc0c57a834d123a 0x66c074414d8b8e)) (q (w 0x2c54328814901d3 0x2b040a680cd0942 0x124c181834d123a 0x5245f5414d8b8e) (w 0x2b0406b857d00ca 0x3540a0814d1132 0x1244c586890096 0x9ec4be404b8006))) (q (q (w 0x171c49285730346 0x15a464640d58b86 0x2b0452c81491452 0x35410485050a16) (w 0x35623c83d70c76 0x9041ff83db00c5 0x1f443658d87100e 0xd342c689251502)) (q (w 0x1743a087d080c7 0x161c163405d9502 0x614414805d124a 0xc9c031891d005e) (w 0x2b02017c47907ae 0x11e41eb8a4f0292 0xbe01788e900ca 0x226401785690879))))) (q (q (q (q (w 0x262c344804b01aa 0x1862001c0030092 0x17a2017c665003a 0x1262dd8201081a) (w 0x4025c4fb0005 0x24c450405d81de 0xb6016819480c7 0x12c1eb868b1461)) (q (w 0x35602e80030c8a 0x21240a0cc5712c9 0x23a430c83830a06 0x174001868b124a) (w 0x52a0a6c04b0002 0x2f2c02d83b70836 0x24fc4f380650e92 0x1f243e387cf126e))) (q (q (w 0x16e29585710706 0x15c428181411061 0x53444f88a90706 0x50602580010006) (w 0xbc28183911091 0xc02580010d16 0x1652017c05d01aa 0x2a0442687c90cde)) (q (w 0x229c45488b1030a 0x50406a802f003a 0x2de4408414b80ba 0x13941e6814b054a) (w 0x140c27f84f51062 0x50400e802f142e 0xc06a804b0002 0x21241c88000805f)))) (q (q (q (w 0x13ec32688cd0a06 0xc017868b09fe 0x84c414414180ba 0x158c317813d04be) (w 0x12c41e682d70226 0x13fc44c83d714b2 0x1adc09982ef09f6 0xa5451f82271336)) (q (w 0x1a2c0a084530b0e 0x18e42e3800309ea 0x21aa089c05d005e 0x28fc4cd41418afe) (w 0x10d20a5c5c70e6e 0x2e7c4b2849706fa 0x1f1c49b893f01b2 0x229c1fa86470f92))) (q (q (w 0x193441883d109ca 0x13ec28184ff0002 0xbc27a889f01aa 0x44c455889b0006) (w 0x158c0d7856081ab 0x28c427284b105ae 0x4cc10b84fb09fe 0xa5451f814b0d6e)) (q (w 0x44c06a84530b0e 0xbc27a85c70c72 0x2262017c0030c8a 0x2c4a06ac9250f5e) (w 0x18467d411382da 0x18647088411002 0xe0c2818ab91271 0x191c3e388871122))))))) (q (q (q (q (q (q (w 0x12c0018b0d0002 0x52e156804e8267 0x249448f88e11082 0x4cc28180df14ea) (w 0x1f443e3871b0d62 0x12c000805d0c8e 0x191a0a6cb0d0006 0x5ee3d788371aae)) (q (w 0x90441081090669 0x2fac400813d027e 0x23844208065025a 0x4cc06f850302f6) (w 0xbc0a68b0d0006 0x31c20a6c04b0002 0x534177813301be 0x4ce0258001161a))) (q (q (w 0x3c00680090021 0x17a2006c4410013 0x24007c44d0b76 0x4b44658016829b) (w 0x1c8446288d91072 0x432682cb097a 0x191427f850309f6 0xbc00181330a2a)) (q (w 0x8f427f814c825b 0xbdc136414d85fa 0x123c2438521066a 0x1d2c22685e9081e) (w 0x17fc30886630012 0x171c27a86b709fe 0x171c096814d02f7 0xc322813309ea)))) (q (q (q (w 0x37442f4412d805e 0x24fc4f388ef0b66 0x318c45b87c700b6 0x41eb842b0e42) (w 0xd402e8b0d09f6 0x13d427f8009089a 0x16e001802f025a 0x82449f89e71ba1)) (q (w 0x42158c630f8e 0xd402d8b0d09f6 0xc017812d0c7a 0x17fc1b580a280b7) (w 0x44c3f4405d8c1e 0xc2e185cf1afa 0x1742c940a3805e 0x28c343805d9452))) (q (q (w 0x318c3e3893f13ce 0x42818035161a 0x24193805b09f6 0x18f432284f509fe) (w 0xc017812d0606 0xa24066806080b7 0x24fc4f3819b1afa 0x1f443e385550d96)) (q (w 0x318c577825b0b86 0x9043a58209161a 0x140c000805b044e 0xc0c31e803509f6) (w 0x16e001802f025a 0x1f1c0d5893f1541 0x274c00786470826 0x183c30886130002))))) (q (q (q (q (w 0x1adc590857d09f6 0x13fc004805b0b8e 0x4b401a830309ea 0x2202dc02f0006) (w 0x129427c84f30f2e 0x11943598be08147 0x22096c9310bf2 0x2cec540413389ea)) (q (w 0x37c0e788f10346 0x12c00082cb0e42 0xeb40018515006a 0xb6a025c02f00b6) (w 0x428a87f116ea 0xd40b7813d09f6 0x16c01783ad0006 0x191c07287c6806b))) (q (q (w 0xd40d184fb0002 0xc02d804b19a6 0x182c3088686829b 0x13fc27a8009074a) (w 0x20040a687ec831b 0xd406f8beb00be 0x4f427d800110ba 0x74017816f02ce)) (q (w 0x16c025800319a6 0x16c0178003039e 0x5ac0b087ec8003 0x14142db80088007) (w 0xd62848008805f 0x142c282818f0011 0x22025c63b0cb6 0x536285805b8a0a)))) (q (q (q (w 0x1a3444641619b9a 0x142c019805a82cf 0x9f4126822a8067 0x91c198405b84fe) (w 0x24740b0881e831f 0x71e2da8366835f 0x171c27a81410011 0x19421d812c8283)) (q (w 0x77e5d287f6825b 0x251a0f7c9a50011 0x44418e41f985c2 0x141c0bc8cc10012) (w 0x259a100c15f05c2 0xec2017c50b005e 0x14c40584203934a 0x32dc0e880b18012))) (q (q (w 0x179406482151922 0x1fd2105c46b0b82 0x142c2828623134e 0x1fd2107c4a710aa) (w 0x217a07bc4c901ee 0x24ba109c1851442 0x84a10bc68d0406 0x16c4068421d8692)) (q (w 0x27544cb852f0afe 0x484361891b13d6 0x12c0ac88e70df6 0x209c346892f1246) (w 0x34610b88f709c2 0x204c44b841f1235 0x138441380d102c2 0x1a34497821711ee)))))) (q (q (q (q (q (w 0x1a34017892481a3 0x23e210bc0d10032 0x1a0c3aa422b805e 0x6bc1fb82450c36) (w 0x2ef407983f10a62 0x29041a480570b16 0x12a46238621151e 0x64115846b092a)) (q (w 0x15e18d81150c6a 0x183c53c802d0a81 0x15c068402d981a 0x82a079c2170d1a) (w 0x11ac2548ba3188e 0x45630e86350032 0x183c32f8a8703c5 0x4d42c58c0d03ba))) (q (q (w 0x6be411811511de 0x742f285c10429 0x11ac2548ba3188e 0x640d788f9123a) (w 0x8e20d7c31b0c6a 0x208c08a88190376 0x1f4c10e8494822b 0x3cc0d7811511f2)) (q (w 0x3ce10b80d10d1a 0x18742c585b10059 0x26dc0da8d72805b 0x145c1db837f0e06) (w 0x1b9c3a382b503a6 0x41436186c713aa 0x193c148857500ca 0x247430f858b02b2)))) (q (q (q (w 0x18d401788d51256 0x49a08ac4dd09a2 0x15bc0c283f70bf2 0x14c00989a8824f) (w 0xd2420a83cf0b4e 0x1414004807b024e 0x201c2c884570a16 0x56425188e90522)) (q (w 0x6142b7802f0516 0x4e23c81150a66 0x11e4009802f01d9 0x1a34068821701e6) (w 0x15e33380568027 0x15c068cb231215 0x84202bc0130032 0x2002076c4a909f6))) (q (q (w 0x23842b4816b0286 0x2d3c4e880a30dce 0x84c133890b0e1a 0x18841a480ed030a) (w 0x3b615e8019092a 0x3b4079c4fb11d9 0x15e00980570732 0x764076c02d0b05)) (q (w 0x208c46e861d1ab2 0x33415480fa822b 0xddc00283a901ea 0x4f408e84150692) (w 0x19dc159852715de 0x16dc4eb844d07f6 0x12b427c84f30012 0x11e44118115183a))))) (q (q (q (q (w 0x15c00980190c3a 0x97409c8470800b 0x3045ec81b10022 0x574004807b15b6) (w 0x6428384570a1a 0x29dc1e740f58b22 0x115c364804501f7 0x1ff438780f50b22)) (q (w 0x99c446834911ba 0x107c109821b0946 0xaf410881850ade 0x3d600c890b0732) (w 0x154c30785b503f9 0x17dc67e85470a8a 0x27b44f382630692 0x60c36186c113aa))) (q (q (w 0x3654082817d02fe 0x162c5de850f008a 0x1942ba89090c3e 0x3d425788dd0242) (w 0x24341cc82bd0636 0x1400c890b117e 0x1627d801300ae 0x32440e8835f0161)) (q (w 0x17942e080c9042a 0x12a45d18c470c42 0x18d400c846b092a 0x2a1a058c0f300af) (w 0x242433b858b0c1e 0x237407681210b72 0xe62064c61d1046 0x13ec40e84ed005e)))) (q (q (q (w 0x1600280130162 0x14058c4fb1221 0x48448d40058026 0xc618d80308027) (w 0x3b645284df1161 0x2282064c0c911d9 0x137c47840f381da 0xb0c30140f5924a)) (q (w 0x217c0328276822b 0x229c1af889f023b 0x142c1a483710012 0x3cc24a8ac90a0a) (w 0x1e2209cc0191152 0x2af4447883f0a2e 0x75c0f58245027a 0x173c34082cd0c36))) (q (q (w 0x104428785df0bd2 0x15a45f183750cae 0x6645208b0300ca 0x645fc808b0a62) (w 0xa3c31a84950692 0x12a43108057188e 0x18fc5b9414388d6 0x66426f81288333)) (q (w 0xac412381a30a1e 0x3d404583ad051e 0xbc09c81430032 0xa7407c40f5800a) (w 0x7fa07cc4a900ae 0x2bc46e806504f2 0x91c0d1841f1212 0x64485828f111a))))))))) (q (q (q (q (q (q (q (q (w 0x229407c88ed0253 0x36e207ac00501ea 0x3e647380650af6 0xec209cc0f50405) (w 0x23dc270882702f2 0x1445789110272 0x1ec0e2413981ea 0x36520a1c15f08a2)) (q (w 0xbd44db41798ce2 0x35c391894d056e 0x66416187228333 0x494632419981ae) (w 0x10bc54141af80a6 0x52406b819906fe 0x98c2e185ae8333 0x27544f386870a52))) (q (q (w 0x1b04181807305b2 0x5fc0c186710d86 0x5e4082889702fa 0x16cc07b89230332) (w 0x138c468892706d6 0x239c032863b09a6 0x52426f88f7041e 0x14457850f108e)) (q (w 0x5e2039c4e7104e 0x194039891b030a 0x137c47b820f11ce 0x209c28788470292) (w 0x24bc1d8850509ce 0x1ce07a89110272 0x171c0a689d31451 0x15a42ba892302f3)))) (q (q (q (w 0x209c10788e700e6 0x24bc26f84e711ee 0x3d448888af0272 0x13e416f4005800a) (w 0x3584402407389e6 0x1627d800481eb 0x4e62318461070d 0x24ba0ccc0790cd1)) (q (w 0x322a025c68d0096 0x6c64ea899714a6 0x6d6597830105ed 0x6ee28685070011) (w 0xbdc18080f10401 0x60c0838a1881e3 0x1b3c6ca81190236 0x41436189d50ce6))) (q (q (w 0x17e46b38a4c838b 0x11f448d83490566 0x23dc09082810d26 0x265c4ea80050406) (w 0x54403281050d86 0x155c1c0869683a3 0x15d467e87a90166 0x211c49185ad020e)) (q (w 0x246c287834d080e 0x6140c188970cea 0x46c2f985f70496 0x32e45b1867f0232) (w 0x19cc0e8892f058a 0x1b3c4ea87d913ce 0x19408286c30d82 0x2344493800511ce))))) (q (q (q (q (w 0x115c61840b382a2 0x192c15985ed0d26 0x74639f858d0b62 0x1f60da816300f9) (w 0x211c50887e70d21 0x2014029845700fa 0x6c43618d87020a 0x80c47b81d11236)) (q (w 0x54446880050cce 0x244441388af0166 0x217c1fa801480fb 0x1a9449183b10e7a) (w 0x46422b80a9021a 0x1b24356880501fe 0x14c02f80550f32 0x365402c870d0e1e))) (q (q (w 0x129c48d818516c6 0x23440028479003a 0xec200ac2c5075a 0x2b403840a987fe) (w 0x1da42d585a90236 0x2d8c38785ef0d5a 0x904054891b030a 0x361c082880500aa)) (q (w 0x1a4c3618bc701fe 0x24bc162801511ee 0x1445780b300fa 0x209c488815111a2) (w 0x52407c40158062 0x3c44d988471236 0x22bc00a891105c2 0x10b421b80f48063)))) (q (q (q (w 0xec428e85b306d6 0x211c0a488e7000a 0x1e3448880150a1e 0x19bc2ad40558d96) (w 0x246c0c2857b1b2a 0x1b0c4ea893700aa 0x5244738065020a 0x24bc488850f108e)) (q (w 0x251c5ef40318062 0xacc44b830300ab 0xd44349878d0386 0x1bec5a686c30d96) (w 0x24bc28788470292 0x23dc090891b0036 0x249c00288af0062 0x239c0328911002a))) (q (q (w 0x23dc40980128037 0x6c346892f0406 0xec2009c91111ce 0x17e4132817d16de) (w 0x144ea899708fa 0x201412080a88037 0x6e00d86c31b0e 0x201402981250761)) (q (w 0x6c43618d87020a 0x211c0a4801b1236 0x22bc10788f70a1e 0x4c00a8911000a) (w 0x244400a80130096 0x5667e81c88027 0xe3a009c4fb0025 0x17d45b6401b885e)))))) (q (q (q (q (q (w 0x120a018c47d0696 0x2b7c23e404b9426 0x1b0c360899713ce 0x1c65a68105075e) (w 0x1d1c23e813904e1 0x12c36186c7132e 0x1924046404b80ca 0x1c4025407d81ae)) (q (w 0x23606b81fe80e3 0x53c056c6931351 0x1c408240b38576 0x18fc41c407180ca) (w 0x245409088f081e3 0x1b9c56a40f58032 0xd4c0f386c719fa 0x36545fb8105157a))) (q (q (w 0x3e60328185023a 0x4366b281211b6d 0x8cc0c180770dfd 0x7243b481ed040e) (w 0x17bc50a8d8708ee 0x1c5436186e30e1e 0x9d414f86930cfe 0x1940ff80db0aea)) (q (w 0x15a03bc1a3048e 0x23b202bc0a302da 0x223a051c9090242 0xac0dd40db8242) (w 0x21843f98a390086 0x5240ab8a8b1062 0x11ac31a8019027a 0x7ba015c2750952)))) (q (q (q (w 0x14ec42040438a16 0x1f208ec9151122 0x68c0db883f0292 0x52407c407d848e) (w 0x1f42cd888f105e 0xa7c00c8493023a 0x2fe4287828f0ad2 0x22c31a84a91482)) (q (w 0xa1c09a407d8026 0x70c1a88b4c823b 0x23c449288410292 0x496032891f1122) (w 0x212438e82470119 0x824511408d92a2 0x1c408285c30096 0x11da038c57500ca))) (q (q (w 0x75c38b817d0dce 0xbbc03c85b5142a 0x1fb4120894703d6 0x2024038813d02ae) (w 0xacc16280d71086 0x68c078807703fe 0x22c0328635048e 0x1c203bc50f0b16)) (q (w 0x166c444882f0292 0x143c092808d00ee 0x124c2c5828f023a 0x22c03286350032) (w 0x143c29680f080e3 0x91c0d181ff01ae 0x222203bc08b00ca 0x1dc086408d81b6))))) (q (q (q (q (w 0x1c6045807101ea 0x1c203bc19903d5 0x1c6009800500fa 0x12a4446812901e1) (w 0x2fd460e828f0a1e 0x242c01b890880fb 0x143c1478057111a 0x13ec051807d0032)) (q (w 0x4c045807100fa 0x10bc1d78030806f 0x1b04025899713ce 0x5245a681050d86) (w 0xf9428788a11062 0x22ac2498bf50952 0x64454857500ca 0xac07c4031913e))) (q (q (w 0x111c5de84fb114a 0x22ac2ba8031114e 0xdc44f889b1152 0xae0098019000a) (w 0x3e2018cc1d0191 0x1a3448e892511aa 0x22fc07c4037823e 0xdc48488dd1216)) (q (w 0x143c2cd84fb008a 0x15a45de804304ea 0x12a45208bf50a0a 0xde18d80190926) (w 0x712021c68d1249 0xd240f0801b0866 0x1d1c3c6854512d6 0x365436386cb02fa)))) (q (q (q (w 0x20640328575020a 0x236447888b71072 0x70461f401b82b2 0x99c0e98963003e) (w 0x238440b84030e1e 0x2f1c08280651166 0x6c34986c30f42 0x58415985e70b86)) (q (w 0x18d400c81350b62 0x162c299803702b2 0x2ef413a859b0a1e 0xd2a00dc4930636) (w 0x1b9c217831f034a 0x1b1c02589970d26 0x15d409b81050d86 0x6c08f804300ca))) (q (q (w 0x124c5de82750b36 0xdc0ac831b0032 0x7e01780128037 0x7c08f868d0515) (w 0x4c01580370036 0xaf4056401b800a 0xc42878399008a 0x307447688dd00ca)) (q (w 0x28c46e401f806e 0xdc00d801f09f6 0x6e009802b000a 0x1e141a4869f0a39) (w 0x5240d881270d86 0x22a445088a71062 0xeb40458019000a 0x16442578d511482))))))) (q (q (q (q (q (q (w 0x7e009801b0a1e 0x49c361834901f5 0x1a3447c891d0362 0x10c28280090892) (w 0x64002801f02b2 0x16446a88a411046 0x4c00d84af0a16 0x240298a02803f)) (q (w 0x84c28281050692 0x11415e86930d86 0x2294485821111da 0x64002801f0732) (w 0x29041d6808b1046 0x143c257850b0b22 0x16009801b09f6 0x4e00289931209))) (q (q (w 0x6e0ac82bb1a69 0x40436085f9148d 0x239c4828065033a 0x1ebc482401f800a) (w 0x6f2015c8e7000a 0x239c00289050706 0x24f40a18cf8805f 0x23940d780eb11a6)) (q (w 0x244425f802f104e 0x225c28487f50a06 0x248c1c185110056 0x1447388af120a) (w 0x14dc68981008057 0x241416a891b00ca 0xac00288e7115e 0x23dc42c892c8057)))) (q (q (q (w 0x1447389050056 0x24fc3a3812c8057 0x1b0c36086c713aa 0x54468881050866) (w 0xbe2ba80650706 0xc621b81571a21 0x1fd44698143100a 0x2394288850901d6)) (q (w 0x249c468802f104e 0x24141c18515097e 0x239c2ba8065000a 0xac06f88971246) (w 0xbe00288af120a 0x61401bc2d51235 0xb140a88d950097 0x1448280ef125e))) (q (q (w 0x24202bc8e700ca 0x6ac18882250c2e 0xc0419a82cd0b96 0x252038c15f0c82) (w 0x9043a58111063a 0x1c403ec15f0602 0xbc3208057104e 0xac06f8897019a)) (q (w 0x35744578005120a 0x117c46380ce8057 0x34c2017c005120a 0x248c017891112ee) (w 0x12f447b88e70256 0xda017c0050056 0xac47b802f0242 0xae457800511ce))))) (q (q (q (q (w 0x13641b7819313e5 0x1e6436486ad00be 0x1c343878d9500b2 0x5446da8b63058a) (w 0x2344009802f830a 0xde4918005120a 0x17c03e80cd0395 0xcb4402860d02ae)) (q (w 0xc0411382410e96 0x55c02f8d9480af 0x14241c586d9100a 0xc0402b83350566) (w 0x7448d81850ade 0xdc41388e502be 0xac457801d1236 0xf7a01bc92305ee))) (q (q (w 0x39c2038119098a 0xbc16281a10236 0x1b4c26f81510eca 0x1b2c6c389970f0a) (w 0x56c3b586b1022a 0x33c3b0893f1266 0xb340da402f88be 0x3334087813b011e)) (q (w 0xbc4138b850db2 0x201422b824102c6 0x33c3b586cb1b0e 0x2344491803711ee) (w 0xc0401583ad124e 0x1448288af05ee 0xdc2ce82c6806f 0xbdc01583ad115e)))) (q (q (q (w 0x9040428804806f 0x1b2c48d836700af 0xb143b585a7046a 0x249c468803b0eca) (w 0x241422f8093125e 0x17443fa4071800a 0x8d448d858d07fe 0x234419a81130566)) (q (w 0x2160028905124e 0x1f4011c0231999 0x1d2c19681110c1a 0x1c441384f7010a) (w 0x2460fa88f70602 0x169c3658057186d 0x24bc01d87650ed6 0x14482845f0126))) (q (q (w 0x15e6dd81128077 0x1f419681110045 0xec41380570e96 0x244491859d0c82) (w 0x25dc22981f511ee 0xbdc18080371222 0x22bc095802b075a 0x8c6af88468047)) (q (w 0x1dd43658005120a 0x8c423892301c2 0x25240a5402b800a 0x2c54074891a806f) (w 0x225c16a85c70606 0x1b041bd89d5006e 0x1945628aaf0d86 0x239c01580ef125e)))))) (q (q (q (q (q (w 0x52406c88af124e 0x144828023108e 0x31046898b368057 0x26c402403b81b2) (w 0xbe426c81f90f3a 0x15e6378d990b4e 0x251c2f482230599 0x1e417382f90482)) (q (w 0x9040b480a7014a 0x32c029880508ae 0x209c02b859f0206 0x37bc0c288970076) (w 0x326447b801d1236 0x52406c88af1246 0x144828023108e 0xb1c17b403b8056))) (q (q (w 0xac1d6803b0b3a 0x174610402b915e 0x13fc08987f50b9e 0x23dc181863d09ea) (w 0x7c41388e70b32 0x24c49782f71246 0x2414011884701b2 0xac48888af000a)) (q (w 0x2e436080ca803f 0x248c00f8241100a 0x8c42380d9115e 0x7e4738005120a) (w 0x364162804b0459 0x144828023108e 0xac4888093125e 0x7c4738065115e)))) (q (q (q (w 0xf7460281528077 0x184c33182dd0356 0x1a1c19a81130c1e 0x7c32085c70606) (w 0xec413816d05ee 0x274c0158911115e 0x23da00fc8af003e 0x87c41387011b12)) (q (w 0x2414011884701b2 0x2444049892f000a 0xee00f88af0056 0x744ea81db1235) (w 0x1c459b88f70d86 0x8c4238005120a 0xac4888093125e 0x12e491801f115e))) (q (q (w 0x21412082571009 0x5b447b830309ea 0x225c02588270e02 0x1448289230076) (w 0xac4888023108e 0x7c0e7801f115e 0x7e457802b1222 0x7c697800501c5)) (q (w 0xae6d489728047 0x275449f89a304c5 0xee08086c30d82 0x3522025c5b30c01) (w 0x241428188470052 0x7c00982bd000a 0x3462009c0231222 0x214c67a401f879a))))) (q (q (q (q (w 0xa60558b888047 0xae23c86d10055 0x25a029c1070ca5 0xf603c8acb007a) (w 0x15e00c80df1121 0x16202ec10b1249 0x75448340598306 0x22a4147889080e3)) (q (w 0x69c47740798032 0x1434d407d896e 0x2f441f540858026 0x1424288800906e2) (w 0x1c434680848123 0x2ef204ac0050026 0x8c41cd409784ea 0x12cc03882bd059e))) (q (q (w 0x206a04dc0050026 0x614032809b14d2 0x18dc4c2858b11fa 0x21418d80971116) (w 0x4c475809511f6 0x2c0c46d4095800a 0x25c4458637012a 0x4c47580850636)) (q (w 0x541314095800a 0x1b1c0bf89d50dce 0x289c25180590d86 0x1942ba81550462) (w 0x15142d980b4802b 0x1b0c0be89ed0692 0x20ec0a381051b2a 0xa64032858b0a06)))) (q (q (q (w 0x11e40428221057a 0x140098071012a 0xf146528080812b 0x23f410980818692) (w 0x114c5de86371876 0x25446d8591096e 0x21418d82bd0442 0x6400288ff00e2)) (q (w 0x1404f40858026 0x183c53c40958026 0x221447c4097981a 0x29628185d28137) (w 0x22a2053cd990059 0x4c00c890b0126 0x12cc05385a08127 0x1ebc440888d0772))) (q (q (w 0x21400980050126 0x33a43f84093875a 0x12cc281882f028a 0x22c5de40a7827a) (w 0x2b618d8bbc8157 0x2205ac6211af5 0x5f46bb89150302 0xfb46e985110a12)) (q (w 0xdc02782a71082 0x1b044ea8949031e 0x21402b891f0d86 0x4c00c8891048e) (w 0x23c03d8a9e806f 0x144428482cd0012 0x52412088411762 0x2b5c5628801027a)))))))) (q (q (q (q (w 0x35402e8821006e 0x15c0dc88f1016a 0x6445486311122 0x223a027c0850026) (w 0x224c2ba829f01f2 0x4b202ec0850f5e 0x1e9435887490ee6 0x1ca2047c5750f4e)) (q (w 0x2d630785290a7e 0x2e6004837107d5 0xa7c04780b500ba 0x241fa88930aea) (w 0x20bc2888b610a12 0x4c04287af19a2 0x11445ec82cc80bb 0x1fc4407865900f6))) (q (q (w 0x23e09e815702a2 0x17425c8bf50119 0x14442848009011e 0x1ebc6688881105e) (w 0x4c0028515009e 0x182027c3ad010a 0x12cc0b6850319d2 0x6744788821006e)) (q (w 0x15c48582471a36 0x1941d688a91122 0x214027809301aa 0x14d201bc0130032) (w 0x22340538057814a 0x2224052859880bb 0xdc3d7888d00ba 0x2140098005009e)))) (q (q (q (w 0x1a3406a403780ca 0x2ac0568036809f 0x9d403c40378026 0x238202ec013006e) (w 0xba401640619606 0xb62d880130cfa 0x23601b828f0025 0x230a047c4510011)) (q (w 0x1d142c58937144a 0xcfc45f8473130a 0xdc31b80850672 0x162c6d940938026) (w 0x2ae1d080a5803a 0x18e0c480630739 0x1cf437684650931 0x1d1c2fd835d0e6a))) (q (w 0x1b1c219842f127e 0x1640828d110d82 0x15d4032815101f2 0x35c440840ad8706) (w 0x2d614788311162 0x1746688037015a 0x22c2064c013010a 0x6dc28f0c52))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,1013398437380734992),(2,14429388853),(3,127008962437172),(4,14631420108),(5,100609676443681),(6,123709689569484),(7,1071980420131061933),(8,9798992004),(9,16643981365),(10,262474420861877603055018876945),(11,9150598488138068394000),(12,2040039),(13,3579060199204919156758),(14,15369674953),(15,9150598487587574415480),(17,9150625502587732091000),(19,108313439338637),(20,7121289977153434394772),(21,1139527815995302008),(22,1139536610343190581),(23,2150190462954831095244175979225117),(24,3837359656632313847816),(25,16980303924),(26,13826097311),(27,12214796341),(28,68009936571630681253355656),(29,31133049917341288414494728),(30,4219251282054889334046328387510417),(31,86871888109601),(32,963880278198763605),(33,1135033556780458049),(34,123155906043937),(35,6936696435076882391092),(36,8781573520375263109284),(37,8449545647194899718289),(38,136904567431381),(39,76170812957704008734679105),(41,126035128795224717851353117),(42,479158782607526216493498641621083281236000),(43,557137701924849267791003648008),(44,32988905865221),(45,6287809439765188794913876024213526),(46,65977543295029),(48,9187586560673822064712),(49,9335016388171966111808),(53,8449545647194564173969),(54,13422952585),(55,1612349146651205687),(56,136903559970902),(57,125909182636245),(58,7859159749997756579892),(59,58337607564899078355714193),(60,136896043286582),(62,9187491975185237311572),(63,936861435589664925),(64,70126184012817579743191109),(66,8053768245),(67,117658347823127),(69,16711688264),(70,12952993845),(71,119860794867857),(72,1121522215592124564),(73,64379727576980236922282037),(74,16979525685),(75,139103792046244),(76,8053940326),(77,616564265526762257295688564820),(78,65977878904896),(79,16980582614),(81,8412724220482762121269),(82,9187586560124066201672),(83,9187491975733717680161),(84,9150616503085595754616),(85,9187586551320389877832),(86,17614360272525976295351305074490384413),(87,136904567349449),(88,136353871233120),(89,3394583751268568899592),(90,9187302775613181640732),(91,138555177050236),(92,9187509997281469964494),(93,905329638645047431),(95,117107988783156),(96,7564070381167729320071),(98,16644751446),(99,117107988668468),(100,20605468086291242109467959584782516277),(101,153933708443665),(103,186923486994517),(104,139103656788064),(106,9298194941127789568073),(109,75264081762605318439665728),(110,56630687973383),(113,139104865665144),(114,1860034478551121951),(118,9298167925025503092800),(119,2072663),(121,9298167936027263213632),(123,74961924243313238510051448),(124,262474724200294781520292782112),(126,3394583760613008392200),(132,106115556941876),(138,169333179719725),(139,1044961021591396497),(143,1135017063770292289),(144,55531042054197),(145,972894631594532916),(147,463926292661174325),(151,1117010913141383191),(153,15101182156),(155,1135023660840157249),(160,127008962781390),(166,1761484),(173,8322211925),(179,1008906380478259254),(185,391859898973134870),(186,1117018609722777639),(187,7416370328338242347144),(188,127558852731073),(189,74961924225296089744916662),(192,1044961021927202980),(195,1139547059529613432),(196,16979255381),(197,107605761608481293115760645),(198,9003083088390929326270),(200,125905692565556),(202,94569074032693),(203,139102516387892),(212,127007083511974),(214,7822320263809011974199),(223,1013428127953821748),(227,1031448023216292013),(230,9335079440773625217212),(231,127008694149313),(239,732920954861056561375395233800),(244,13134550210374361554989),(245,869298093988085920),(249,12819341489),(251,3800484190580992712759),(253,74961702391419966868160520),(258,1044961020786090036),(260,135255903707313),(262,139103859024055),(265,463926291520258101),(268,154494604845138),(279,414377898385080342),(282,262474421894989857770447536181),(295,32038969437731422795522052),(297,125351037239326),(298,12282388532),(300,154487222624294),(308,3837138961006569111560),(309,76473745600614878980382772),(310,12684795956),(311,11074183220),(313,9002857882567748780084),(320,436895897998622749),(321,62870046294222966287826996),(335,1491011),(338,117108525670452),(341,1117015861279785025),(343,106115557081140),(344,9298113876332685008950),(351,9298059818841827450941),(359,3726571098651033468936),(360,103915527053364),(362,1040457422366900417),(374,3984960646211910893613),(382,12953575596),(383,1261055729319026719),(386,481941791756042293),(391,84633957858870504177803295),(400,7674624745370176069774),(403,12953509940),(404,16711852233),(407,1116993320955412532),(409,136903559790678),(413,22951944259),(414,869298092913451057),(428,136902620020800),(429,423332035787274527902787619253090022326303),(433,9150598488138068492316),(440,1031444175731146949),(442,1026932878649892996),(450,16712114228),(460,138555176222816),(469,1035945575865442438),(472,136353871921272),(483,9076870067985173766183),(486,1013427027905683604),(489,3210026235790146961439),(491,138552828133500),(492,12819292332),(508,75264044950195159594098772),(511,125907840344240),(516,76473745614134475029651656),(517,16711688244),(521,73752998410183410258919596),(530,16443416628),(536,1265541735216627734),(547,8412670170696606285877),(557,16443547700),(563,1116998818513469492),(567,9076694405056833142919),(569,1477237308465422404),(571,1333122119449894948),(573,257519336601526065335468851208),(580,118761551593620),(582,12483698833),(584,1139540462594072724),(591,58034195162550196081524758),(605,16979959860),(608,9076870068533722341521),(609,8322375780),(611,3800484193329906098249),(614,1121512867729408064),(615,3210116308882340233238),(628,125350835830836),(638,117112150016204),(657,16711606324),(666,3800421132486070943752),(677,1261061227816607773),(690,19647332212721736380235784),(704,783720903834050612),(706,16980041780),(714,229254952878133),(716,463918596079820822),(721,391851654850535432),(727,487302628465918862921509003406822796001284),(738,201218077605934),(745,117659959279639),(760,116556286443604),(770,463918596079820868),(790,1116958684795822145),(806,1040457422366949576),(812,106115489849489),(842,1099004218328064201),(846,14362001472),(855,1769972931565568044),(856,3547445),(859,16779108542),(862,1135034664748851407),(869,3547417),(871,3416349),(874,3383583),(883,3481897),(885,3547433),(887,14499618272979467206722),(892,32038895664264827462058000),(894,1013428677374386333),(898,13691510880),(900,2531609),(910,1135033008500695079),(931,3481929),(934,1139531116745236680),(952,454911396825079863),(959,105015844151461),(961,1855597951952060448),(971,123709555318944),(972,3481957),(975,31133566489232893890838536),(977,3481959),(983,56630687899703),(1008,47832447107104),(1013,725166955476254736),(1033,2072805),(1034,11437373174605322534943),(1065,127007351972033),(1069,31133049971385583588859926),(1077,1071984270032773325),(1085,1387164214594281522),(1110,10920940921527000735752),(1124,7379517371482253041727),(1153,13134550210374361849861),(1168,13208337187768711503919),(1179,3416421),(1182,391851652635869192),(1183,3383639),(1186,468430991934406711),(1187,869299194304897169),(1188,3383607),(1202,188022327394335),(1210,9187455929888497270838),(1211,9150310206077084893214),(1212,7010555477762455625873),(1213,1387164214929825821),(1217,139104932921560),(1218,1121531562716569813),(1234,16980287693),(1241,16980418748),(1246,1261061225668927505),(1253,136901479456832),(1254,262474420603587145679784525828),(1257,15503728817),(1258,3416373),(1267,3383655),(1276,2398324448454615752712),(1302,864791192402665526),(1303,954868682508214356),(1304,9150598488138068787264),(1331,69219046912734741281742988),(1335,8265042121578645217335),(1348,1396172513494884383),(1350,2287643984012358369288),(1360,6937173413731375992851509940633687),(1367,436896997308620808),(1368,100617327853740),(1369,1333156202632495112),(1373,454899300049330184),(1376,138552894521374),(1378,153936527097878),(1380,118210385682465),(1382,900806792731754519),(1387,1261061227816607761),(1388,1121524414547656776),(1399,13422952457),(1403,267426484283635815526437519368),(1409,136905708183753),(1418,1071983718196297894),(1426,136905573982409),(1431,869299194304913553),(1435,153937466613789),(1442,136905574121688),(1443,11437373174605322436639),(1453,123709555335328),(1454,13134568226422474448964),(1463,125907840344228),(1467,8782892482311230442413477694046216),(1469,13208337187768711561271),(1472,1612345298226110519),(1482,10920927395334150553608),(1486,136904567349461),(1492,1261038134314115080),(1495,1130507972356915350),(1500,468400751941697544),(1503,864770299802419233),(1511,136905573966025),(1513,1261055728781877256),(1514,118210385412126),(1516,7674633752569565028492),(1517,137455463686303),(1530,16711983320),(1535,215511728767022),(1537,3837215527698195202065),(1540,112163072237632),(1545,85837127740363342447116317),(1547,47834460512288),(1548,227054990057510),(1550,136904567431383),(1559,33249297426094277419122710),(1565,1121531562515243209),(1569,270245118056071190),(1574,1022632168259496368033604354070),(1575,1860043276791767071),(1601,227054990114871),(1605,169331569106994),(1610,136905573990601),(1612,47834460323871),(1614,13208945174268498165830),(1619,8458012418422933938069032061526022),(1640,463924093772177439),(1641,123709353959584),(1652,123709554950289),(1657,123709554925713),(1662,262474420603564631530274086916),(1666,391859901187940381),(1669,136354542321694),(1672,3837283095438648672264),(1674,10367534088020646502422),(1676,136354543009912),(1689,105563720646689),(1692,4612068869477771747350),(1696,153937466892319),(1700,391846156487098399),(1702,1035951067986968641),(1703,1026943868732211265),(1717,1603336999258365957),(1727,1139547607807819828),(1728,436896998315253782),(1729,53332153114655),(1731,18791276561),(1735,47834460241928),(1736,67705601714963629851811895),(1749,136905574064329),(1751,9150454358652784410640),(1781,391853304118173727),(1782,1035951066040426535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd2406d828f114d 0x414363874708e6 0xdc042801301f2 0x2d206dc57500ca) (w 0x32415980db02a2 0x1746688013006e 0x299c00440b5810a 0xa2403f8ab08193)) (q (w 0x1e7c109819b0692 0x1ec5ec80c9114e 0x14443f5800908a2 0x1fcc4088509062a) (w 0xec066808d1062 0x4c01b86370062 0x33441c1857500ca 0x24445340c9810a))) (q (q (w 0x32206dc28f1062 0x4c01b84cd015a 0x652064c08500ba 0x2240c084510642) (w 0x1fac2c580110012 0x30c05e85090a22 0x20c440888a70fe6 0xdc009828f01b6)) (q (w 0x24dc0c589cc8113 0x2ee437180d313aa 0x1e7c0cf86f9172a 0x1940188089030a) (w 0x17466883830aea 0xb1415b82c3010a 0xdc26680b50192 0xdc00989cb0026)))) (q (q (q (w 0xdc147889a8063 0x33a469940898026 0x20c406c8535027a 0x23445284b30a06) (w 0x1334044803100f2 0xdc13a808500ca 0x2c0c45040318026 0x18dc018808b113e)) (q (w 0x2fd2018c013006e 0x111c03cc5030972 0x166406c828f1062 0x4c00283ad00ba) (w 0xc40428479006e 0x65403483c880bb 0x2dbc1b0823f0756 0x142400483ff0182))) (q (q (w 0x164400c80050a22 0x16ba044c4570026 0x15bc2958c8b1206 0x130404485c3114e) (w 0x1fcc22b8d831062 0x279c3cc8d87022a 0x1d843b386cb0d62 0xbc06788110ed6)) (q (w 0xc40ad80370c6e 0x227c2c8889b013a 0x6402e808b1152 0x49a017c0850026) (w 0x114c61d88a70102 0x164401788a5096e 0x174045889f1152 0x18dc00c80050062))))) (q (q (q (q (w 0x10a017c013006e 0x14442848009134a 0xc60098019005e 0x6c410802d0085) (w 0x2454018884101b2 0x4c00c802f010a 0x208401580428063 0x6447880311576)) (q (w 0xbc03280370026 0x130c15d80ac8063 0x214018802f0d1a 0x17640988288087) (w 0x34440ca842d00fd 0x2404881810186 0x2124284851106e2 0x1942c5805d005a))) (q (q (w 0xac40f402d8026 0x10c01b802d123a 0xe0c3468cd102b2 0x21401780310aea) (w 0xfe42c5809a805b 0x4c002868d005a 0x14541d6802f006e 0x22b467e887a805b)) (q (w 0x3e2021c6eb0d62 0xbc0ac802d060a 0x21401883830aea 0x1d0c49f833a805b) (w 0xc4016833908e6 0x1b0c17f402d810a 0xaf428188410b2a 0x13406889150732)))) (q (q (q (w 0x21400c88f11216 0xc6016802f0026 0x36441e804d107d 0x2694382803f127a) (w 0x2ddc3d3403f8056 0x170c6178551019a 0x14a40c0868702fa 0x2e4004860f0c2e)) (q (w 0x20f418a85090a22 0x94c31b858b009a 0x19401883830aea 0x4c0168085006e) (w 0x17406c803a80bb 0xbc01f8399057a 0x214018838300ca 0xee0098037005a))) (q (q (w 0xb401d850311d9 0xfc2d18838807f 0xe0c032802f0076 0x1a1a01dc0850062) (w 0x10c5d787a7193a 0x15d429a8059019a 0x66c1c183050a56 0xfe15e80650f3e)) (q (w 0xaf401f8323059d 0x144400489a50732 0xfe431b83150a12 0xeb401b80050a66) (w 0x19401680310076 0xfe0098085005e 0x8c43f6800319d1 0xac1cc82bd059e)))))) (q (q (q (q (q (w 0xdc41e88090966 0x168c0098065005e 0x14cc55d83f9007e 0xdc00980050076) (w 0xb403283ad005e 0xe04280310706 0xc40018093116d 0x13b40594003805a)) (q (w 0x21040a38d48805b 0x4c00c890b0a06 0x2140ad868d057a 0x28a018c02f0006) (w 0x4c00280790a06 0x56c3468479075a 0x2201dc02f010a 0x116427a84ff00d6))) (q (q (w 0x210c41f80150fda 0xce401d883d1012 0x166430280d90692 0xaf4346802d0062) (w 0x194001815b0242 0x23c2001c02f010a 0x47a00ac01900c2 0x14242888009134a)) (q (w 0xdc31b8b03005e 0x47a016c0030026 0x2b3400d88170056 0x18dc0018b03005a) (w 0x4c0178085006e 0x25434683d68037 0x6e01780050036 0xae59b870912f5)))) (q (q (q (w 0x1b0c0658cf30fed 0x2b3401588170b2a 0xe6415e8503106e 0x23742598985041a) (w 0xbc04280ab1606 0x4c01b86370006 0xf4c41c402b8036 0x6141eb8503057a)) (q (w 0x23b425b807d1306 0x6c0158ad911b2 0xbc0098085000a 0x140c46e40058006) (w 0x2140ad868d0006 0x105200dc005005e 0xd840f88195004a 0x24242d983ff16de))) (q (q (w 0x242c48688bf046a 0x2400d84490a06 0xaf400c85090a22 0xbc042815b0d1a) (w 0x1b0a00dc013000a 0x966a08c43194e 0x37411a802b828e 0x238c4598837159a)) (q (w 0x56c15e845f11c2 0xf4c0c28914805b 0x6448588411876 0x20f406c80248063) (w 0x1a3415e88bf008a 0x364015402582b6 0x9461d88c3107e 0x8d2012c15b057a))))) (q (q (q (q (w 0x49c1e983391086 0xc406e8025030a 0xaf4346801b005a 0xc002815b08be) (w 0xdc31b80850032 0x4ca001c02f0026 0xa002c79716b6 0x113400640038002)) (q (w 0x4e27f864c801b 0x304a00dcb6f0011 0x13fc0a0402589de 0x45ce892e8057) (w 0x38c016c0030066 0x248a017c001125e 0x148c06a40318f5e 0x1c400c801d11d2))) (q (q (w 0xde001802d005e 0xdc017802d013d 0x9140be8074805b 0x4e0098922805f) (w 0xde23284db00a5 0x244401dc68d0059 0xae0158922807f 0xc00081bf007d)) (q (w 0x9f40178476807f 0x1b0436389490dce 0x52408180030346 0x194287884701ae) (w 0x4240df8911054a 0x5e2017c003104e 0x22bc01789230afe 0x7441388e7007e)))) (q (q (q (w 0xdfc5ff402f8002 0x7945bd85530d5e 0x1b9c13e84770bee 0xbd4179894913ce) (w 0x2a3413486c10d8e 0x143c42380d71752 0xbc0a88065124e 0x7447385750346)) (q (w 0x141407b402f8002 0x4482802f1246 0xbe00089050162 0x124c13a82d5052d) (w 0x239c01787af1246 0xaaa017c001003a 0xb4000890500e6 0xbc0008897065e))) (q (q (w 0x1940fd403f8006 0x74473803f0706 0x225c00580071246 0x401d8911005e) (w 0xc193403f8006 0x225c01f832e8087 0xbe0018001005e 0x2fd4017403f973a)) (q (w 0x12cc01d88fa80a7 0xee01f802f00a6 0xee01d803f0d39 0xfe001840b1149) (w 0x292029c0030245 0x18c401687af0d1a 0x1346a6802f0076 0x1660178019005a))))))) (q (q (q (q (q (q (w 0x59a02ec9491899 0xbc02c802d009a 0x1ebc20588a8805b 0xbc00c801d06b2) (w 0x76016803b0006 0xb400e840b1101 0xba00ec003005e 0x76001801d0a46)) (q (w 0xa0a016c0030a45 0x2412017c00302ba 0x1a340ad892f0066 0xc000801d11ee) (w 0x137c4d9892e8077 0x211a026c01d11ee 0x55c0a488050cb2 0x2dbc3738ab280b3))) (q (q (w 0x17c4de83b10d8e 0x5d41138241100a 0x18628788470152 0x23dc0308c171209) (w 0xc0848059003a 0xbbc3c6805480c3 0x35c5628a8d0d96 0x42402c850f108e)) (q (w 0x15600188e700ca 0x15448282d50061 0x1340ba806111ce 0x225c01d88af0212) (w 0x5ca018c0030002 0x10c201dc90501be 0x4bc026c0ff045e 0x5d401d801d11ee)))) (q (q (q (w 0x7447b815109c2 0x444b8031104e 0xd628880348063 0xee001845b0d2a) (w 0x15600e881311f1 0x1540ad80af00e1 0x9ac04b40558062 0x742c588f900b3)) (q (w 0xcc47440618006 0x27e4560406b8006 0x1ac03280330e3a 0x1840ad807102b2) (w 0x35fc45840618006 0x186001840b00c2 0x15403080591131 0xc018858b003a))) (q (q (w 0x16600e8a2e80ab 0xf0408b8bbf0099 0x2f6a030c003040a 0xc01d85810c1e) (w 0x20c40a4804c8077 0x18c45fa80610076 0x2bc45180df093e 0x137c34688a90346)) (q (w 0x22c2c5801900b2 0xeb40458a2d075a 0x102a02cc0550062 0x35c02640618006) (w 0x228c5648bd50346 0x228445480f30f5e 0x199c00c868d06b2 0xc402c806100aa))))) (q (q (q (q (w 0x184516801d0a2a 0x1c2018c03100aa 0x1a4008405582b6 0x447b405980ce) (w 0x1ae001827280d3 0x2fa038c0030549 0xc13640738006 0x1e600180c680eb)) (q (w 0xe1203ec00304dd 0xc212407f8006 0x216001845a8103 0x642044c00304a9) (w 0xc168408d8006 0x24e00182ae8123 0x12ea04ac00308cd 0xc27440978006))) (q (q (w 0x27600181968137 0x1a051c0030b09 0xc08440078006 0x2a60018204814b) (w 0x2a023c003008d 0xc019400b8006 0xce00089108007 0x2ae41e804513f1)) (q (w 0x2c9446e80650a1e 0x21403088a50346 0x448880191216 0x23400d40ad8062) (w 0x20f401d85110a12 0x2374267863105e2 0x341440e81a30f5e 0x23b406f80191216)))) (q (q (q (w 0x23ec01f801d0062 0xc40008911015a 0x23aa01dc4fb0037 0xbc4685408d835a) (w 0x241406f8175099e 0x2d12056c01d11ee 0x2142c680ad096e 0x239c3d78012810b)) (q (w 0x159441d4013920a 0x140c41d82f1010e 0x23fc043c0650346 0x216a056c01911b6) (w 0x1ebc28188371192 0x2be06f801d011a 0x23842818deb1081 0x4c00c80ad015e))) (q (q (w 0x6c01d8001010a 0x24143d788e6810b 0x22a400c8a30815b 0x1ebc61d8358815f) (w 0x1a7400e8a310c62 0x2ce11e81c68163 0x251c00b82590195 0x13205ac0df014a)) (q (w 0x2d41b184ed027e 0xbf468588f701be 0x1ebc04588e70166 0x6c00080b10346) (w 0x21434e806307ae 0x13600e803b0062 0xae1d6808b0055 0x2bc01580610025)))))) (q (q (q (q (q (w 0x21401d8001009a 0xbfa009c01b003a 0x222c41785d31a2a 0x25d4440845f0a06) (w 0x2fd444880611116 0x444b8019183a 0x740098889111a 0x18447b40138062)) (q (w 0x1540c3401b9142 0xccc482402b87ae 0xee6c888fa8063 0x117c0158d3906c5) (w 0x4015404d920a 0x401688f680c7 0x4001892e810b 0x284222808e8007))) (q (q (w 0x41558002811f 0xb4009400389f6 0x7403440a18006 0x2c605080c4815f) (w 0x2ce00083ff1a31 0x21ac02585cf0485 0x42c684531a32 0x3454187404b8166)) (q (w 0x3502059c0d911ce 0x163402580a90432 0x1a34488804d0166 0x36422f80011246) (w 0x740348063018a 0x28418d8013000e 0x2c2003c013005a 0x56a00ec013005a)))) (q (q (q (w 0x7400080af0556 0x1c00088470a06 0x22ba003c013005a 0x4c000801d8086) (w 0x1e009802d000e 0x4603980790021 0x246a009c0070135 0x22b4127404b8002)) (q (w 0x5c02f8d8e80c7 0x1ce0528493165e 0x10a4010808f02e1 0x13f41ba80270a02) (w 0x122c24485b70bc6 0x3403a85270922 0x1d340e68409012e 0x1c259807f013a))) (q (q (w 0x1ebc03088a88043 0x19b457b40278032 0x12e003804a80f3 0x13f201ac9a50069) (w 0x1c402983cd09fe 0xc48240538962 0xdec0d440038002 0xe3168002811f)) (q (w 0x68c13f892100b5 0x1c40af802880b7 0x1640174029814a 0xbbc0c6402f88ae) (w 0x8c460140598b86 0x4c194862c812f 0x5a41208076813b 0x2940388ad7100a))))) (q (q (q (q (w 0x66c047892280e3 0x24fc60c8c4f12ca 0x211c03886c100ef 0x209a038c3290052) (w 0xca445780710a96 0x7a42d582ec80e3 0x248c2b7852b00b6 0x24bc03b88470046)) (q (w 0x24dc4a489e701de 0x22bc03886c30d82 0x249c00980df013a 0x225c00383291236) (w 0x244202dc0010652 0x402d8071979e 0x28c497405b8102 0x16c000868d0652))) (q (q (w 0x76194801c811f 0x400e808f00e1 0x26a02dc08100b6 0x47c038c00701de) (w 0x447388dd06b2 0xca414b405b80b6 0x164544408f8636 0x32c360894900ba)) (q (w 0x248c402856f0346 0x22bc06f81cf02de 0x444b891b12ee 0x23c34e832919a6) (w 0x16c27d85150102 0xb400f4059800e 0x1761af8d18803f 0x3464342848d0091)))) (q (q (q (w 0xc341ec807500fa 0x19c02e803908de 0x5c4000801f0022 0x22466980530a06) (w 0x16c02c802d0c7a 0x400e401f8636 0x77a00ec059003e 0x94377401f95de)) (q (w 0x17142d387b516ba 0xc9411382290bd2 0x5ac40b82bf006e 0x2e042e1801f08b2) (w 0x1b9c3d1872b00de 0x1c5c4a486cf126e 0x23240a38b470e2a 0x15bc45988e3106e))) (q (q (w 0x1c46f88870346 0x59404b87f6803f 0x236c06f8005003e 0x2dc2b781a309f6) (w 0x18c42598021002a 0x237c18d800111ce 0x1c00e888700b6 0x5600088e6800b)) (q (w 0x1600e800506b2 0x74002802d0029 0x1a404f8136800b 0x2c9445084b711da) (w 0x236403f808b192a 0x13a002c00500d2 0x5604d80030032 0x37b200ec007000a)))))))) (q (q (q (q (q (q (w 0x223448880ab0032 0x14032801d003f 0x74038801e803b 0x76002800100ca) (w 0x23ea00ac0070029 0x64287890b0f5e 0xd400a888d1222 0x560028001003a)) (q (w 0xa00ec02d1221 0x54000801d005a 0x66c1778b148007 0xdec36080e51906) (w 0x52455785c70206 0x225c05688471246 0x224200ac4930ba6 0x64013882f19a2))) (q (q (w 0x761d68065002a 0x54449e83c70fc1 0x171c35b88270c1e 0x248c18480290c72) (w 0x225c05688af01be 0x22a200fc0130926 0x184010c8810f5e 0x4c00e801f0032)) (q (w 0x4e0008065075a 0x4009803f1221 0x22ba009c003000a 0x760008043005a) (w 0x26a001c0030026 0x42f880070f5e 0x7e249809a8027 0x23b4009888907f2)))) (q (q (q (w 0x141d6800300d2 0x21c0184003800e 0x211a009c4fb1116 0x15a403140259bd6) (w 0x1b9c40a85f71ad6 0x1b0436389371292 0x51c4fc8bd30d86 0x12cc5a28841122a)) (q (w 0x20403280250032 0x140c00387af0132 0x29c02b8890804b 0x4c01288970032) (w 0xa7c032800109f6 0x222427d808c8027 0xeb400980010be2 0x3a009c003000a))) (q (q (w 0xe0c0fd4025844e 0x9e01680651246 0x6ac13480250825 0x183c3088aa10336) (w 0x22427f86b70012 0x42004c4f50b8e 0x1ac0cd828500a2 0x1dfc0f9826900da)) (q (w 0xdec0418227091a 0x34640fd8131001e 0x24177830d07b2 0x2f4c36086d5127e) (w 0x171c281884701b2 0x15ec27d8905004e 0x20401680011236 0xc0028065075a))))) (q (q (q (q (w 0x1c009800b0112 0x248a004c013010a 0x840308897015a 0x16ec68c400f875a) (w 0x340bd85e905fa 0x171c27a88af0412 0x400780190c72 0x6a006c4fb0d3a)) (q (w 0xc002800d0002 0xe004801d0012 0x16003809b0065 0x242004c4790005) (w 0x3603d804717b2 0x2444457862d0009 0x574006400f8002 0x13ec007400d805e))) (q (q (w 0x4e1e186bc8023 0xc06280d90099 0xe241ad401b8012 0xc2b789451512) (w 0x140c64c8846803b 0xc062800b0002 0x6e00d8d0a8017 0xa5c008800b001d)) (q (w 0x2372005c001115e 0x2aa007c0070136 0x194485888d0346 0x6428780070136) (w 0x124c03f8b25001e 0x2292007c00b005a 0x13ec003800f003e 0x3c6a78054801f)))) (q (q (q (w 0x4600380030016 0x11441e82f10039 0x3c01d401f921a 0x112400640218006) (w 0x7c04b87050ffa 0x1a3447d802101be 0x3c02a856f0346 0x2c016829f0022)) (q (w 0x15400c8d4d0006 0x59c001800b001e 0x2c0078055005a 0x1a34537401f8006) (w 0x3c02a80110082 0x3534001801f0016 0x2c00780550032 0xac426340118006))) (q (q (w 0x223c446888b110e 0x3c02a8667005a 0xc008801f0016 0x646a680070012) (w 0xc005800f00aa 0xc06f8d808023 0x17c0ab80fc803f 0x8600180df08be)) (q (w 0x1fcc22b800d1811 0x127c00f88310042 0x2294016888101be 0x199c07684c7113e) (w 0x6445488a700aa 0x4400788a30016 0x102006c0070006 0x3c03f88fd1b56)))))) (q (q (q (q (q (w 0x1c001800d0016 0x1ebc6d588de8023 0x2c03f8019122a 0x960038011001a) (w 0x34005807f1b55 0xa60fb8002804f 0x20dc46481470039 0x3401388e30a06)) (q (w 0x940148275053e 0x2c00780550022 0x1dc4012400d8006 0x238200ec0030022) (w 0x64006801d004e 0xb4447400d8016 0x76003800d0016 0xe0c1a7806500f1))) (q (q (w 0x2c0078055098e 0x4400e852b0ade 0xb444340118006 0x2c00680270022) (w 0x4401688908023 0x360058019001a 0x229c0148027113d 0x228c00580191152)) (q (w 0x3e003800f001a 0x34007802d1101 0x13ec002400b8016 0xeb40458001120a) (w 0x25e4049400d8016 0xc2432c82410366 0x8442388050176 0x153413a84df003e)))) (q (q (q (w 0x22c006815b0002 0x3e001800b075a 0xf2008c6fd0015 0x7ac18381770026) (w 0x5b42298241128e 0x1e0058007014a 0x514134833d1519 0x211c003801700be)) (q (w 0x124c025856f0346 0x5b400680df0312 0x24442298011014a 0xeb40458001001e) (w 0x1e00180090016 0x37c003830900e5 0x40078911001a 0x2400183ad0116))) (q (q (w 0x3c488801b0016 0x22c000800d0926 0x1e0a003c00b075a 0x52403b802b09be) (w 0x53448880050bd6 0x274c2e38587108e 0x248c0118853039e 0xeb404580070002)) (q (w 0x1e00580090006 0x52004c0610015 0x11ec05284371b5e 0x56c22f882709be) (w 0xd3c2bd80650502 0x12c4738911000a 0x2c000800704ea 0x13ec00580610006))))) (q (w 0x143b880c4800b 0x1c025800111ce 0x252001c0090006 0x24001800b0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3911,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1128,(R u37 Z1911 37),(R u121 Z2932 121)⟩,⟨⟨(R Z298 u69 69),Z4050,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1368 92),(R (R Z2142 u10 10) u58 58),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4127,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1585,(R u111 Z2417 111),Z3551⟩,⟨(R u20 Z896 20),Z1772,Z2675,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z2975 121)⟩,⟨⟨Z402,Z4068,Z402,Z402⟩,(R u21 Z1461 21),(R u111 Z2214 111),Z3323⟩,⟨⟨(R Z719 u110 110),Z4149,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u64 Z1622 64),(R u111 Z2468 111),Z3603⟩,⟨(R u20 Z944 20),Z1808,(R u101 (R u85 Z2742 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1228 120),(R u120 Z2045 120),(R u121 Z3040 121)⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,Z1517,Z2276,Z3432⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2588,Z3651⟩,⟨(R u20 Z1005 20),Z1855,Z2804,Z3840⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4011,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2070 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1542,Z2342,Z3508⟩,⟨Z807,Z1750,Z2642,Z3707⟩,⟨(R u85 Z1073 85),(R u101 Z1889 101),(R u120 Z2897 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1132 21),(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨Z331,Z4054,Z331,Z331⟩,Z1393,(R Z2165 u110 110),(R u64 Z3276 64)⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,(R u127 Z1589 127),(R u127 (R u111 Z2424 111) 127),Z3564⟩,⟨Z901,Z1782,Z2681,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1187 20),(R u111 (R u101 Z1999 101) 111),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1482 85),Z2252,Z3331⟩,⟨⟨(R Z723 u110 110),Z4157,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u92 Z1637 92),Z2488,Z3613⟩,⟨Z962,Z1814,Z2770,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),(R u120 Z2049 120),(R u92 Z3088 92)⟩,⟨⟨(R Z506 u76 76),Z4090,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1524,(R u111 (R u101 Z2316 101) 111),Z3437⟩,⟨(R u12 Z784 12),Z1712,Z2592,Z3658⟩,⟨(R (R u20 Z1014 20) u28 28),Z1867,(R u120 Z2838 120),Z3859⟩⟩,⟨⟨⟨Z180,Z4036,Z180,Z180⟩,(R u92 Z1317 92),(R u57 Z2083 57),(R u64 Z3161 64)⟩,⟨⟨Z551,Z4112,Z551,Z551⟩,Z1546,Z2346,Z3514⟩,⟨Z817,Z1754,Z2647,Z3713⟩,⟨(R u21 Z1080 21),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128),Z3892⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3946,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z343,Z4058,Z343,Z343⟩,(R u92 Z1433 92),(R Z2169 u110 110),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z647,Z4138,Z647,Z647⟩,Z1596,(R u127 (R u111 Z2428 111) 127),Z3570⟩,⟨Z927,Z1788,(R u120 Z2690 120),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3966,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u20 Z1199 20),Z2018,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1496,Z2260,Z3339⟩,⟨(R Z749 u47 47),Z1646,(R Z2537 u81 81),Z3619⟩,⟨(R (R Z985 u81 81) u84 84),Z1822,(R u120 Z2790 120),Z3817⟩⟩,⟨⟨⟨Z139,Z3990,Z139,Z139⟩,(R u57 Z1254 57),(R u120 Z2053 120),Z3105⟩,⟨⟨(R u12 Z515 12),Z4097,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1532,Z2330,Z3456⟩,⟨(R u12 Z790 12),Z1727,(R Z2615 u59 59),Z3665⟩,⟨(R u21 Z1049 21),(R u37 Z1873 37),(R u120 Z2842 120),Z3864⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1329 92),(R u121 Z2102 121),(R u64 Z3174 64)⟩,⟨⟨Z557,Z4117,Z557,Z557⟩,Z1559,Z2353,Z3521⟩,⟨(R Z824 u76 76),Z1758,Z2655,Z3721⟩,⟨(R u85 Z1103 85),(R u101 Z1901 101),(R u57 Z2924 57),Z3902⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3950,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨(R Z694 u10 10),Z4143,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1600,(R u64 Z2451 64),Z3578⟩,⟨(R (R Z933 u81 81) u84 84),Z1798,(R u37 (R u21 Z2716 21) 37),Z3780⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,Z1511,(R Z2271 u76 76),Z3373⟩,⟨(R u111 Z770 111),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3635⟩,⟨(R u20 Z993 20),(R Z1844 u44 44),(R u120 Z2794 120),Z3825⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3999,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u121 Z1271 121),(R u120 Z2057 120),(R Z3129 u63 63)⟩,⟨⟨(R u12 Z519 12),Z4103,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1538,Z2336,Z3467⟩,⟨(R u12 Z796 12),Z1734,Z2623,Z3689⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),(R u120 Z2886 120),Z3874⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R (R Z1363 u28 28) u59 59),Z2117,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z570 12),Z4122,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1580,(R u111 Z2413 111),Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u20 Z2662 20),Z3739⟩,⟨(R u85 Z1108 85),(R u37 Z1907 37),(R u57 Z2928 57),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R u37 Z1912 37),(R u121 Z2933 121)⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,(R u92 Z1372 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u127 (R u111 Z3253 111) 127)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4128,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u127 Z1586 127),(R u127 (R u111 Z2418 111) 127),Z3559⟩,⟨(R u20 Z897 20),Z1773,Z2676,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),(R u111 (R u101 Z1995 101) 111),(R u121 Z2976 121)⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,(R u85 Z1475 85),Z2220,Z3325⟩,⟨⟨(R Z720 u110 110),Z4151,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u64 Z1626 64),(R u111 Z2470 111),Z3606⟩,⟨(R u20 Z945 20),Z1810,(R u101 (R u85 Z2745 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1229 u84 84),Z2046,(R u121 Z3041 121)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,Z1518,(R u37 Z2284 37),Z3433⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),Z2589,Z3652⟩,⟨(R (R u20 Z1010 20) u28 28),Z1864,Z2806,Z3841⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4013,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u57 Z2074 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,Z1543,Z2343,Z3509⟩,⟨Z811,Z1751,Z2644,Z3708⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),(R u120 Z2898 120),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,(R u92 Z1421 92),(R Z2166 u110 110),(R u64 Z3277 64)⟩,⟨⟨Z634,Z4134,Z634,Z634⟩,Z1591,(R u127 (R u111 Z2425 111) 127),Z3566⟩,⟨Z903,Z1784,(R u120 Z2684 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1188 20),(R u101 Z2000 101),(R u121 Z2980 121)⟩,⟨⟨(R u1 Z420 1),Z4073,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1488 85),Z2254,Z3335⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,(R u92 Z1638 92),(R u57 Z2490 57),Z3614⟩,⟨Z980,Z1817,Z2771,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),Z2050,(R u92 Z3093 92)⟩,⟨⟨(R Z509 u76 76),Z4092,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1527,(R u111 (R u101 Z2317 101) 111),Z3439⟩,⟨Z786,Z1723,Z2593,Z3660⟩,⟨(R (R u20 Z1015 20) u28 28),Z1868,(R u120 Z2839 120),Z3861⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4037,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u92 Z1325 92),(R u121 Z2093 121),Z3166⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,Z1547,Z2347,Z3515⟩,⟨Z818,Z1755,Z2649,Z3715⟩,⟨(R u21 Z1081 21),(R u101 Z1895 101),(R (R u120 Z2910 120) u128 128),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z346,Z4059,Z346,Z346⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2170,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u127 Z1597 127),(R u111 Z2430 111),Z3572⟩,⟨Z929,Z1791,(R Z2697 u84 84),Z3775⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1206 u56 56),Z2022,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z441 65),Z4079,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1500,Z2261,Z3341⟩,⟨(R u111 Z757 111),(R u92 Z1649 92),Z2541,Z3620⟩,⟨(R (R Z986 u81 81) u84 84),(R Z1839 u44 44),(R u120 Z2791 120),Z3818⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z1256,(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z516 12),Z4098,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1533,Z2332,Z3458⟩,⟨Z792,Z1728,(R Z2616 u59 59),Z3666⟩,⟨(R u21 Z1050 21),(R u37 Z1874 37),(R u127 Z2849 127),Z3865⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4041,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1339,(R u121 Z2106 121),Z3178⟩,⟨⟨Z558,Z4118,Z558,Z558⟩,Z1565,(R u111 Z2409 111),Z3522⟩,⟨(R Z825 u76 76),Z1760,(R u20 Z2656 20),Z3722⟩,⟨(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z2945 121)⟩,⟨⟨Z376,Z4065,Z376,Z376⟩,Z1447,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3319⟩,⟨⟨(R Z697 u10 10),Z4145,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1606,(R u64 Z2455 64),Z3579⟩,⟨Z936,Z1799,(R u37 (R u21 Z2719 21) 37),Z3782⟩⟩,⟨⟨⟨Z113,Z3971,Z113,Z113⟩,Z1222,(R Z2035 u56 56),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,Z1512,(R Z2272 u76 76),Z3375⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3639⟩,⟨(R u20 Z995 20),Z1845,(R u120 Z2795 120),Z3830⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4001,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1274 121),Z2059,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u12 Z520 12),Z4104,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1539,Z2339,Z3470⟩,⟨Z801,Z1735,Z2630,Z3690⟩,⟨(R u85 Z1064 85),(R u37 Z1882 37),(R u120 Z2888 120),Z3875⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z4124,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,Z1582,(R u127 (R u111 Z2414 111) 127),Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u20 Z2663 20),Z3746⟩,⟨(R u85 Z1109 85),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u121 Z2934 121)⟩,⟨⟨Z318,Z4052,Z318,Z318⟩,(R u92 Z1373 92),Z2147,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z4130,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,Z1587,(R u127 (R u111 Z2420 111) 127),Z3560⟩,⟨(R u20 Z898 20),Z1774,(R u120 Z2678 120),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R u101 Z1996 101),(R u121 Z2977 121)⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,(R u85 Z1478 85),Z2250,Z3327⟩,⟨⟨(R Z721 u110 110),Z4152,(R Z721 u110 110),(R Z721 u110 110)⟩,(R Z1627 u28 28),Z2479,Z3608⟩,⟨(R u20 Z946 20),Z1811,(R u101 (R u85 Z2746 85) 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3976,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,(R u120 Z2047 120),Z3052⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,Z1519,(R u37 Z2285 37),Z3434⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1703 65) 101),Z2590,Z3653⟩,⟨(R (R u20 Z1011 20) u28 28),Z1865,(R (R Z2830 u56 56) u63 63),Z3854⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4034,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,Z1544,Z2344,Z3510⟩,⟨Z812,Z1752,Z2645,Z3710⟩,⟨(R u21 Z1077 21),(R u101 Z1891 101),(R (R u120 Z2906 120) u128 128),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨⟨Z333,Z4056,Z333,Z333⟩,(R u92 Z1424 92),Z2167,(R u64 Z3280 64)⟩,⟨⟨(R Z643 u5 5),Z4135,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u127 Z1592 127),(R u111 Z2426 111),Z3568⟩,⟨Z908,Z1785,(R u120 Z2685 120),Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3964,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1193 20),Z2011,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z421 1),Z4074,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1490 85),Z2255,Z3337⟩,⟨⟨(R Z746 u47 47),Z4159,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u92 Z1643 92),Z2511,Z3615⟩,⟨Z982,Z1818,(R Z2776 u56 56),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),(R u120 Z2051 120),(R u92 Z3098 92)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1529,(R u101 Z2320 101),Z3446⟩,⟨(R u12 Z788 12),Z1724,Z2594,Z3661⟩,⟨(R u21 Z1045 21),Z1869,(R u127 (R u120 Z2840 120) 127),Z3862⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4038,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u92 Z1326 92),(R u121 Z2096 121),(R u64 Z3172 64)⟩,⟨⟨Z555,Z4115,Z555,Z555⟩,Z1548,Z2348,Z3517⟩,⟨Z819,Z1756,Z2650,Z3716⟩,⟨(R u21 Z1085 21),(R u101 Z1896 101),(R (R u120 Z2911 120) u128 128),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R Z1957 u110 110),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4060,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,(R u127 Z1598 127),Z2435,Z3574⟩,⟨(R (R Z930 u81 81) u84 84),Z1796,Z2700,Z3776⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1216,Z2024,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1501,Z2263,Z3347⟩,⟨(R u111 Z763 111),(R Z1656 u128 128),Z2547,Z3632⟩,⟨(R u20 Z990 20),(R Z1842 u44 44),(R u120 Z2792 120),Z3820⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3995,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u121 Z1265 121),Z2055,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z517 12),Z4099,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1536,Z2333,Z3460⟩,⟨(R u12 Z794 12),Z1729,Z2617,Z3668⟩,⟨(R u21 Z1057 21),(R u37 Z1875 37),(R u127 Z2850 127),Z3866⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4042,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1341,(R u121 Z2109 121),(R Z3183 u58 58)⟩,⟨⟨(R Z559 u76 76),Z4119,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1570,(R u127 (R u111 Z2411 111) 127),Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,(R u20 Z2657 20),Z3724⟩,⟨(R u85 Z1106 85),Z1905,(R u57 Z2926 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u121 Z2973 121)⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,(R u21 Z1449 21),(R u111 Z2201 111),Z3321⟩,⟨⟨Z711,Z4146,Z711,Z711⟩,(R u64 Z1615 64),(R (R Z2457 u44 44) u47 47),Z3598⟩,⟨(R u20 Z941 20),Z1800,(R u37 (R u21 Z2720 21) 37),Z3783⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3972,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1223 120),Z2042,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z492,Z4084,Z492,Z492⟩,Z1513,(R Z2273 u76 76),Z3384⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3641⟩,⟨(R u20 Z999 20),Z1849,Z2796,Z3833⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4003,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u121 Z1277 121),Z2064,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z521 12),Z4105,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1540,Z2340,Z3495⟩,⟨Z805,Z1737,Z2639,Z3694⟩,⟨(R u85 Z1066 85),(R u37 Z1885 37),(R u120 Z2889 120),Z3876⟩⟩,⟨⟨⟨Z291,Z4047,Z291,Z291⟩,(R (R Z1365 u28 28) u59 59),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z4125,(R (R u12 (R Z587 u10 10) 12) u44 44),(R (R u12 (R Z587 u10 10) 12) u44 44)⟩,(R u127 Z1583 127),(R u111 Z2415 111),Z3547⟩,⟨Z883,Z1770,(R u20 Z2667 20),Z3747⟩,⟨(R u85 Z1111 85),(R u37 Z1909 37),(R u121 Z2930 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u37 Z1915 37),(R u121 Z2935 121)⟩,⟨⟨(R Z323 u5 5),Z4053,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1375 92),(R Z2164 u110 110),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R u127 Z1588 127),(R u111 Z2421 111),Z3563⟩,⟨(R u20 Z899 20),Z1775,(R u120 Z2679 120),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u111 (R u101 Z1998 101) 111),(R u121 Z2978 121)⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,(R u85 Z1481 85),Z2251,Z3328⟩,⟨⟨(R Z722 u110 110),Z4156,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u92 Z1633 92),(R (R Z2487 u110 110) u128 128),Z3610⟩,⟨Z954,Z1813,Z2753,Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2048,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z505,Z4089,Z505,Z505⟩,Z1520,(R Z2299 u47 47),Z3436⟩,⟨(R u12 Z783 12),(R u101 (R u65 Z1704 65) 101),Z2591,Z3656⟩,⟨(R (R u20 Z1013 20) u28 28),Z1866,(R u127 (R u120 Z2837 120) 127),Z3858⟩⟩,⟨⟨⟨Z174,Z4035,Z174,Z174⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u57 Z2080 57),Z3158⟩,⟨⟨Z550,Z4111,Z550,Z550⟩,Z1545,Z2345,Z3512⟩,⟨Z813,Z1753,Z2646,Z3712⟩,⟨(R u21 Z1078 21),(R u101 Z1892 101),(R (R u120 Z2907 120) u128 128),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z334,Z4057,Z334,Z334⟩,(R u92 Z1427 92),(R Z2168 u110 110),(R u64 Z3283 64)⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u127 Z1595 127),(R u127 (R u111 Z2427 111) 127),Z3569⟩,⟨Z926,Z1787,Z2687,Z3773⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u20 Z1194 20),Z2016,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1493 85),Z2257,Z3338⟩,⟨⟨(R Z747 u47 47),Z4165,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u92 Z1644 92),(R u121 Z2516 121),Z3616⟩,⟨(R (R Z983 u81 81) u84 84),Z1819,(R Z2777 u56 56),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2052,(R Z3099 u128 128)⟩,⟨⟨(R u12 Z513 12),Z4094,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1530,(R u101 Z2322 101),Z3452⟩,⟨(R u12 Z789 12),Z1726,Z2604,Z3663⟩,⟨(R u21 Z1046 21),Z1870,(R u127 (R u120 Z2841 120) 127),Z3863⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4039,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u92 Z1328 92),(R u121 Z2100 121),(R u64 Z3173 64)⟩,⟨⟨Z556,Z4116,Z556,Z556⟩,Z1553,Z2349,Z3519⟩,⟨Z823,Z1757,(R u20 Z2651 20),Z3718⟩,⟨(R u21 Z1086 21),(R u101 Z1898 101),(R u57 Z2923 57),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨(R Z352 u69 69),Z4062,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3317⟩,⟨⟨Z687,Z4142,Z687,Z687⟩,(R u127 Z1599 127),(R u64 Z2449 64),Z3577⟩,⟨(R (R Z932 u81 81) u84 84),Z1797,(R u37 (R u21 Z2710 21) 37),Z3778⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3969,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1217 120),Z2029,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1507,Z2266,Z3372⟩,⟨(R u111 Z765 111),Z1659,(R Z2562 u58 58),Z3633⟩,⟨(R u20 Z992 20),(R Z1843 u44 44),(R u120 Z2793 120),Z3823⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3997,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u121 Z1268 121),(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z518 12),Z4100,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1537,Z2335,Z3462⟩,⟨(R u12 Z795 12),Z1732,(R Z2618 u59 59),Z3670⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1878 37),(R u127 Z2852 127),Z3868⟩⟩,⟨⟨⟨Z284,Z4043,Z284,Z284⟩,Z1358,Z2112,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z560 u76 76),Z4121,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1577 u63 63),(R u111 Z2412 111),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1762,Z2661,Z3735⟩,⟨(R u85 Z1107 85),(R u37 Z1906 37),(R u57 Z2927 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u121 Z2974 121)⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,(R u21 Z1456 21),(R u111 Z2203 111),Z3322⟩,⟨⟨Z718,Z4148,Z718,Z718⟩,(R u64 Z1621 64),(R u111 Z2466 111),Z3602⟩,⟨(R u20 Z943 20),Z1801,(R u101 (R u85 Z2736 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3973,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1224 120),(R u120 Z2043 120),(R u121 Z3039 121)⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,Z1516,(R Z2274 u76 76),Z3399⟩,⟨(R u12 Z778 12),(R u37 (R u1 Z1678 1) 37),Z2586,Z3644⟩,⟨(R u20 Z1001 20),Z1853,Z2797,Z3835⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4006,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1288,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z522 12),Z4106,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1541,Z2341,Z3500⟩,⟨Z806,Z1749,Z2641,Z3696⟩,⟨(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2892 120),Z3879⟩⟩,⟨⟨⟨Z293,Z4048,Z293,Z293⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z4126,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,Z1584,(R u127 (R u111 Z2416 111) 127),Z3550⟩,⟨(R u20 Z894 20),Z1771,(R u120 Z2674 120),Z3749⟩,⟨(R u85 Z1112 85),(R u37 Z1910 37),(R u121 Z2931 121),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
