import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2589268 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 6241869909) (lf 3514795)) (node (lf 113810124972175) (lf 1859779) (lf 1603336999258325028) (lf 3359063)) (node (lf 4093911067) (lf 1679555) (lf 8855504637150434525356) (lf 3506559)) (node (lf 1333091880732508196) (lf 123709085524113) (lf 16577781975) (lf 1333091880732508196))) (node (node (lf 4630814725) (lf 9076653868811560468630) (lf 139103053717709) (lf 3408169)) (node (lf 1812111379) (lf 117111478853765) (lf 131407143297191) (lf 3539297)) (node (lf 8191075032088930599054) (lf 14832738501) (lf 1080995317913600174) (lf 2031779)) (node (lf 7315234829) (lf 14430134419) (lf 1135045110511911098) (lf 7315234829))) (node (node (lf 9597689991) (lf 1548349) (lf 123710025195679) (lf 3522869)) (node (lf 14295408773) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3178861)) (node (lf 15101075617) (lf 16040730831) (lf 9445818463007429755056) (lf 13423345736)) (node (lf 7449600047) (lf 52232641470487) (lf 8255299679) (lf 7449600047))) (node (node (lf 13490004103) (lf 106115691307167) (lf 1585320401457250336) (lf 3424585)) (node (lf 118208171532435) (lf 40136939708425) (lf 62129722662957) (lf 3539315)) (node (lf 125906229436549) (lf 62128917192777) (lf 2056419) (lf 125358553464916)) (node (lf 11216124826914795126800) (lf 1794139) (lf 141303956119745) (lf 11216124826914795126800)))) (node (node (node (lf 1597573) (lf 1387141674136125460) (lf 6510321749) (lf 3490065)) (node (lf 927837190414786694) (lf 42336097181701) (lf 9003074085041039229092) (lf 3490135)) (node (lf 6241394709) (lf 1794243) (lf 7584211047) (lf 16644177936)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 17249018101) (lf 11879653543))) (node (node (lf 10000375941) (lf 2039989) (lf 1826911) (lf 3522857)) (node (lf 12013707411) (lf 125908377182341) (lf 9076843046387410583718) (lf 3375461)) (node (lf 8191210140077751713934) (lf 14832738445) (lf 62129856946225) (lf 16644374568)) (node (lf 15906250925) (lf 1531274456545771540) (lf 1711436586065559612) (lf 15906250925))) (node (node (lf 13355835527) (lf 68723570810925) (lf 122610245099679) (lf 3473719)) (node (lf 47832446984211) (lf 113812943986823) (lf 9150634525732254580904) (lf 3244399)) (node (lf 1351843) (lf 13893165199) (lf 811091) (lf 15302393956)) (node (lf 11745419407) (lf 1540282755446259734) (lf 210014909087806) (lf 11745419407))) (node (node (lf 11342585993) (lf 17248559295) (lf 1013431976714698912) (lf 3162443)) (node (lf 1237129) (lf 1477224663142137864) (lf 68726792429645) (lf 3219847)) (node (lf 1368103) (lf 123709085573321) (lf 1728691) (lf 125358687682646)) (node (lf 106114751766673) (lf 14832853147) (lf 3162371) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 9002857884217955877012) (lf 68725718556749) (lf 3277079)) (node (lf 114908697059465) (lf 55531042086981) (lf 9003074085041038983332) (lf 3490139)) (node (lf 10478164982626674442252) (lf 7315529805) (lf 7449927759) (lf 16644292638)) (node (lf 1532079) (lf 5704933395) (lf 1024123) (lf 1532079))) (node (node (lf 13221798021) (lf 1116998272919437480) (lf 6510338135) (lf 3309867)) (node (lf 14161240211) (lf 1630279) (lf 136904835916005) (lf 3506533)) (node (lf 6509830161) (lf 6376005711) (lf 1657386792527724592) (lf 117659824472116)) (node (lf 12684992653) (lf 121510330671253) (lf 141304224653533) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 139101174472877) (lf 1008928926440472734) (lf 3178821)) (node (lf 10256777031044682629126) (lf 127008023109831) (lf 909419) (lf 3408241)) (node (lf 29140078370853) (lf 1712209) (lf 2023669) (lf 16107700336)) (node (lf 16040452239) (lf 135804653068487) (lf 141304224751857) (lf 16040452239))) (node (node (lf 3020038157) (lf 9445602264933595480224) (lf 1859683) (lf 3342667)) (node (lf 1269787) (lf 1044949476249747652) (lf 139104396091621) (lf 3441021)) (node (lf 56627600613383) (lf 123709085573265) (lf 16712114389) (lf 138553498501216)) (node (lf 7084346957107568115856) (lf 14698569883) (lf 3252619) (lf 7084346957107568115856)))) (node (node (node (lf 1409359877) (lf 1396149973036711974) (lf 139103053766869) (lf 3490079)) (node (lf 7674638256168252850316) (lf 117111747322053) (lf 1612345298024710182) (lf 3440993)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 132507192058031) (lf 1597603)) (node (lf 3288703013) (lf 14430150867) (lf 1007675) (lf 3288703013))) (node (node (lf 4764852231) (lf 12819341499) (lf 6376087639) (lf 3391797)) (node (lf 3556941829) (lf 47833655336967) (lf 136904835915977) (lf 3424615)) (node (lf 106113677910161) (lf 7449731087) (lf 9445818464107210014896) (lf 117659958689846)) (node (lf 3288719399) (lf 1098995421161226388) (lf 9445872513900345000124) (lf 3288719399))) (node (node (lf 40134925950981) (lf 4228341791) (lf 1585320401457348688) (lf 3293511)) (node (lf 12282224791) (lf 8486430125394151096454) (lf 1958123) (lf 3539313)) (node (lf 55528894275589) (lf 53331750395977) (lf 2056439) (lf 2031683)) (node (lf 62125695688745) (lf 1108007568553951382) (lf 141304224686273) (lf 62125695688745))) (node (node (lf 25840603766799) (lf 811075) (lf 1876069) (lf 3424597)) (node (lf 102815008776339) (lf 1044949476249747592) (lf 139104396091565) (lf 3359103)) (node (lf 6715398561535624495238) (lf 114912724066449) (lf 16443547829) (lf 2031851)) (node (lf 3959873587) (lf 53332555817045) (lf 3350935) (lf 3959873587))))) (node (node (node (node (lf 1106053) (lf 33538661834773) (lf 8389369947) (lf 3547567)) (node (lf 96217938911367) (lf 1613893) (lf 1603340847750348836) (lf 3408215)) (node (lf 4093861909) (lf 1794253) (lf 9298240007368015970476) (lf 3539327)) (node (lf 1333088032240467976) (lf 132506252353681) (lf 16577781943) (lf 1333088032240467976))) (node (node (lf 10000343173) (lf 1581239) (lf 1008927827197329612) (lf 3424553)) (node (lf 82814444134824463330082835) (lf 125907571875973) (lf 9076870068535266394310) (lf 3228003)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 1076488969238724782) (lf 12886278184)) (node (lf 11879686309) (lf 1744981) (lf 2072701) (lf 11879686309))) (node (node (lf 10134560903) (lf 4094124085) (lf 123710025162959) (lf 3359031)) (node (lf 14295670933) (lf 98531217821735768159698950) (lf 136905372803273) (lf 3309933)) (node (lf 123708011454609) (lf 14027448463) (lf 1007715) (lf 14228652116)) (node (lf 7449468943) (lf 1540282755446358086) (lf 8255168575) (lf 7449468943))) (node (node (lf 9731907717) (lf 864796144299327662) (lf 1585320401323032608) (lf 3457353)) (node (lf 118208171532423) (lf 1477224663142154308) (lf 68727060930637) (lf 3252619)) (node (lf 6641602578041397330052) (lf 53331750363153) (lf 2056403) (lf 15772319828)) (node (lf 106114751783057) (lf 104576584825608357357961242) (lf 141303419248833) (lf 106114751783057)))) (node (node (node (lf 1204359) (lf 1387137825643986964) (lf 68725987057741) (lf 3391763)) (node (lf 26940249612297) (lf 55531042054213) (lf 8707908163813707907236) (lf 3539287)) (node (lf 6241624097) (lf 1053962173398220994) (lf 62129856897071) (lf 12886196254)) (node (lf 10994736881380318609442) (lf 1728595) (lf 17249018089) (lf 10994736881380318609442))) (node (node (lf 11074117765) (lf 1581225) (lf 53332690034775) (lf 3162411)) (node (lf 10403111059) (lf 7822338331541218279556) (lf 9076870068535266164902) (lf 3391845)) (node (lf 1318945) (lf 15906480269) (lf 1657386792662171728) (lf 12886376500)) (node (lf 12684992677) (lf 1531270608053633044) (lf 14020088513050138345532) (lf 12684992677))) (node (node (lf 11208417415) (lf 8389107765) (lf 122609976598687) (lf 3506487)) (node (lf 30238650327047) (lf 127008023060679) (lf 9150666052579047833768) (lf 3285391)) (node (lf 1368227) (lf 16040845519) (lf 811059) (lf 15436611686)) (node (lf 16040452263) (lf 12617996332616565440534) (lf 210014908956734) (lf 16040452263))) (node (node (lf 13490069641) (lf 12953559217) (lf 1153045214564941984) (lf 3195211)) (node (lf 1319061) (lf 114912455614661) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 30239724216359) (lf 132505178595529) (lf 9224480056518695862450) (lf 126458199326806)) (node (lf 132504104607917) (lf 14967070931) (lf 3187075) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 1499191) (lf 8389369941) (lf 3326231)) (node (lf 6493974569610265067656) (lf 55531042021381) (lf 1892455) (lf 3318163)) (node (lf 10478164998020239933460) (lf 6241755205) (lf 7449927727) (lf 12080930868)) (node (lf 1925295) (lf 6107619411) (lf 8389615707) (lf 1925295))) (node (node (lf 7231862348606289805445) (lf 4228358203) (lf 53332690001951) (lf 3326251)) (node (lf 1220629) (lf 47834058006599) (lf 128108608659657) (lf 3539301)) (node (lf 10805829777) (lf 7449747535) (lf 132507192107217) (lf 16644472884)) (node (lf 15906349229) (lf 1098999269653364932) (lf 139104127525053) (lf 15906349229))) (node (node (lf 1122313) (lf 864795044787683500) (lf 1004422578034032798) (lf 3227973)) (node (lf 10671546515) (lf 118211393151111) (lf 876643) (lf 3441009)) (node (lf 29139809902597) (lf 53331750412361) (lf 2056437) (lf 2031808)) (node (lf 8781505959783715618958) (lf 122609976533143) (lf 141304224751841) (lf 8781505959783715618958))) (node (node (lf 5167521805) (lf 565315) (lf 6913040483) (lf 3359055)) (node (lf 2080595987) (lf 936859236700815496) (lf 132507057823949) (lf 3473789)) (node (lf 56628540203047) (lf 132505178595473) (lf 16980549861) (lf 16644866148)) (node (lf 1466419) (lf 16846119067) (lf 3260675) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 1396149973036711958) (lf 123709890928845) (lf 3178789)) (node (lf 7674638256168252850312) (lf 125907840344261) (lf 1612349146650951718) (lf 3473761)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 132507191861423) (lf 14228414548)) (node (lf 4094042157) (lf 14698586323) (lf 8255135803) (lf 4094042157))) (node (node (lf 2617434119) (lf 12685107355) (lf 6376054863) (lf 3424565)) (node (lf 5704687637) (lf 56629748359175) (lf 136905372803301) (lf 3457383)) (node (lf 123708011454623) (lf 100949364644900102929432590) (lf 8892402629997261095088) (lf 16644489270)) (node (lf 4228259887) (lf 9003002017000365523092) (lf 9445872513899808129212) (lf 4228259887))) (node (node (lf 40134926016521) (lf 4228309039) (lf 12986944728738600452128) (lf 3342663)) (node (lf 14429708439) (lf 8486466157489704943750) (lf 1941613) (lf 3359091)) (node (lf 88255274378863047984037892) (lf 62127843418185) (lf 2023651) (lf 2031811)) (node (lf 26941055115281) (lf 1108003719927611542) (lf 141304224555201) (lf 26941055115281))) (node (node (lf 87420906365063) (lf 1614019) (lf 59930162520133) (lf 3473749)) (node (lf 120409073901723) (lf 1044949476249731208) (lf 132507057627309) (lf 3383707)) (node (lf 1384489) (lf 132506252353741) (lf 16443416757) (lf 16644964464)) (node (lf 3691405331) (lf 68725987057755) (lf 3416479) (lf 3691405331))))) (node (node (node (node (lf 1204357) (lf 11363464594523139899412) (lf 53332555767885) (lf 3383707)) (node (lf 113810124955783) (lf 46734412161093) (lf 130307766132933) (lf 3424599)) (node (lf 6241624091) (lf 1695939) (lf 9298226494919463764140) (lf 12886081552)) (node (lf 1333091880732508168) (lf 8855446076609906966728) (lf 16577650871) (lf 1333091880732508168))) (node (node (lf 11074084997) (lf 2039991) (lf 1135030266232520908) (lf 3457321)) (node (lf 10134659219) (lf 125908377247941) (lf 9076870068535266394278) (lf 3309923)) (node (lf 8191210140627843104910) (lf 13758931085) (lf 1974385) (lf 116559507521576)) (node (lf 12685025453) (lf 51132995510293) (lf 1711436586065690716) (lf 12685025453))) (node (node (lf 11208302727) (lf 68723570860085) (lf 123710025162911) (lf 3408183)) (node (lf 954862087049461892) (lf 118211393167559) (lf 132506789159081) (lf 3342701)) (node (lf 303139) (lf 14966972615) (lf 1007699) (lf 14362869846)) (node (lf 11879702695) (lf 1540282755446358038) (lf 7449862207) (lf 11879702695))) (node (node (lf 110510650499205) (lf 12953575613) (lf 123710025212113) (lf 3490121)) (node (lf 1237141) (lf 1477220814650114056) (lf 68727060930605) (lf 3449251)) (node (lf 8412490009117514285188) (lf 62127843385361) (lf 1859795) (lf 131955623329876)) (node (lf 132504104607919) (lf 14967087323) (lf 1157563658807279808) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 1387141674136010772) (lf 6510321741) (lf 3490067)) (node (lf 44533509398537) (lf 46734143692805) (lf 9003056068993060733092) (lf 3391835)) (node (lf 4093812749) (lf 1679437) (lf 7584211023) (lf 116558836432926)) (node (lf 1433773) (lf 5839167571) (lf 1153058410315284712) (lf 1433773))) (node (node (lf 11074183301) (lf 2040001) (lf 6510338139) (lf 3195179)) (node (lf 12013723795) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3424613)) (node (lf 2214846481) (lf 8707854109071898083468) (lf 1657386792662171696) (lf 13087703092)) (node (lf 11611185293) (lf 12544200348022960848916) (lf 14020088513050138345532) (lf 11611185293))) (node (node (lf 13355901063) (lf 139101174472891) (lf 1008928926708973774) (lf 3522871)) (node (lf 47832447049751) (lf 118210990497927) (lf 9150666052578913616040) (lf 3342703)) (node (lf 1859747) (lf 14966972559) (lf 679987) (lf 1572971)) (node (lf 12819226767) (lf 122609976631495) (lf 210014103650366) (lf 12819226767))) (node (node (lf 13490266249) (lf 12953559201) (lf 1153045214564843680) (lf 3244363)) (node (lf 1220745) (lf 128107132035271) (lf 110016824881924623630434348) (lf 3391869)) (node (lf 30239321546759) (lf 114912858284177) (lf 16980582645) (lf 16644751446)) (node (lf 132503030833297) (lf 16846151899) (lf 3195139) (lf 132503030833297)))) (node (node (node (lf 873787397950718084) (lf 34638307680279) (lf 123709890978005) (lf 3440925)) (node (lf 7674566190327676371080) (lf 97926090784102505085681668) (lf 1612349146651181126) (lf 3375457)) (node (lf 10478164998020239884300) (lf 7315497029) (lf 110620845065368920025317422) (lf 1572899)) (node (lf 1532067) (lf 5839151123) (lf 8389615675) (lf 1532067))) (node (node (lf 1543577607) (lf 4094124059) (lf 6510338127) (lf 3178801)) (node (lf 3556941843) (lf 56630151028807) (lf 136905372803303) (lf 3359079)) (node (lf 12953329823) (lf 7449731143) (lf 141303419363537) (lf 12886392886)) (node (lf 15906218125) (lf 990909030104334484) (lf 9445872513900345131228) (lf 15906218125))) (node (node (lf 40134925950983) (lf 1564735) (lf 1843297) (lf 3293509)) (node (lf 14429642899) (lf 127008023044231) (lf 1007723) (lf 3457393)) (node (lf 55528894308389) (lf 62127843434569) (lf 2007267) (lf 16913006716)) (node (lf 1450033) (lf 1108007568553951430) (lf 141304224751809) (lf 1450033))) (node (node (lf 112161729912964) (lf 581699) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 3959676955) (lf 8560226109437932765320) (lf 132507057823917) (lf 3506557)) (node (lf 56628540137479) (lf 123709085556937) (lf 16980549845) (lf 16644882534)) (node (lf 3691421747) (lf 9224371956933029675162) (lf 3293443) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 139103322218709) (lf 3227941)) (node (lf 7674638256168252833928) (lf 112713432342661) (lf 128108608413863) (lf 3490145)) (node (lf 88521357615255) (lf 15906513101) (lf 131407143362735) (lf 1925283)) (node (lf 7315267629) (lf 14295916691) (lf 16980599003) (lf 7315267629))) (node (node (lf 4764917767) (lf 12819325083) (lf 6376054815) (lf 3473717)) (node (lf 46732801122309) (lf 56630687948871) (lf 132506789388489) (lf 3506535)) (node (lf 12953329809) (lf 14027448519) (lf 9445818464107209818288) (lf 1572931)) (node (lf 7449485359) (lf 1098999269653250196) (lf 9335178535360133824700) (lf 7449485359))) (node (node (lf 9740205138888510980100) (lf 4228309023) (lf 1585320401457348640) (lf 3375433)) (node (lf 14429642887) (lf 1646665) (lf 68727060930661) (lf 3391859)) (node (lf 125905692598437) (lf 62128917192781) (lf 2023635) (lf 116561655005256)) (node (lf 62125695672361) (lf 1108007568553853078) (lf 141303956250849) (lf 62125695672361))) (node (node (lf 96216999387271) (lf 1630403) (lf 1603340847750594628) (lf 3490133)) (node (lf 102265185853586) (lf 12175328519692063703106) (lf 139104127590605) (lf 3408255)) (node (lf 26940786663461) (lf 123709085556881) (lf 16712130791) (lf 16913465468)) (node (lf 12550824083) (lf 6510321755) (lf 3449251) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 1387141674136125476) (lf 68725987057749) (lf 3178761)) (node (lf 113811198828687) (lf 55530505183301) (lf 9003074085041039229124) (lf 3473751)) (node (lf 4093911061) (lf 1794255) (lf 1957999) (lf 116557896908816)) (node (lf 1333091880732491784) (lf 8855378520966094717072) (lf 17249018103) (lf 1333091880732491784))) (node (node (lf 13221568645) (lf 1581237) (lf 1135028616763703500) (lf 3506473)) (node (lf 10403094675) (lf 125907840311429) (lf 8781695141208057757862) (lf 3342691)) (node (lf 8191210140627843072142) (lf 15906611405) (lf 62129856946257) (lf 117659019165736)) (node (lf 11879686285) (lf 1531274456545771588) (lf 1711436586065690684) (lf 11879686285))) (node (node (lf 13355786375) (lf 4094074925) (lf 123710025097375) (lf 3424567)) (node (lf 1237015) (lf 127007486189767) (lf 8855486620552901755048) (lf 3211631)) (node (lf 811043) (lf 16040714439) (lf 1007667) (lf 15033958496)) (node (lf 12819226791) (lf 1540278906820018198) (lf 210014909087838) (lf 12819226791))) (node (node (lf 13490004101) (lf 12953575601) (lf 1153045214564942032) (lf 3539273)) (node (lf 1319063) (lf 1477224663142154248) (lf 62129722466349) (lf 3187075)) (node (lf 8412526037914533249156) (lf 62128917192721) (lf 1859763) (lf 16644735060)) (node (lf 132503030849681) (lf 16846135515) (lf 1157561459784024256) (lf 132503030849681)))) (node (node (node (lf 1597575) (lf 12685058213) (lf 8389402717) (lf 3522835)) (node (lf 82209907429036952849055752) (lf 55530236715013) (lf 9003074083391570215076) (lf 3440987)) (node (lf 6241624085) (lf 5436448837) (lf 7584210991) (lf 15771877406)) (node (lf 1532077) (lf 6107603027) (lf 2056315) (lf 1532077))) (node (node (lf 13221666949) (lf 2039977) (lf 53332690001999) (lf 3244331)) (node (lf 12013756563) (lf 8412670172895966150788) (lf 132506789404901) (lf 3457381)) (node (lf 6509830175) (lf 1695823) (lf 1657386792661942320) (lf 116560312827956)) (node (lf 15906218149) (lf 1531274456545656852) (lf 141304224768221) (lf 15906218149))) (node (node (lf 13356032135) (lf 139101174472885) (lf 1008928926708908190) (lf 3547567)) (node (lf 47832446984199) (lf 127007083520135) (lf 893035) (lf 3375473)) (node (lf 1351717) (lf 16040714383) (lf 1666398938913718322) (lf 1925312)) (node (lf 16040583343) (lf 118211661586583) (lf 1720442135247568958) (lf 16040583343))) (node (node (lf 7379454313395251101828) (lf 17248559281) (lf 1153045214430625952) (lf 3293515)) (node (lf 87970997764232) (lf 114912455614601) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 56628540153895) (lf 132506252353743) (lf 16712114405) (lf 16644833376)) (node (lf 132504104607889) (lf 14967070875) (lf 3227907) (lf 132504104607889)))) (node (node (node (lf 1089541) (lf 34638307581975) (lf 139103322218715) (lf 3522845)) (node (lf 7674638247921714299016) (lf 97926681079912863791333380) (lf 1612349146651181094) (lf 3408225)) (node (lf 1302559) (lf 7315496973) (lf 132507192058063) (lf 1573027)) (node (lf 1053944579064430754) (lf 6107586579) (lf 1007707) (lf 1053944579064430754))) (node (node (lf 4764803079) (lf 8254890043) (lf 6510338079) (lf 3375413)) (node (lf 46732801122323) (lf 56630687899719) (lf 132506789404873) (lf 3408231)) (node (lf 15100813471) (lf 5302181903) (lf 132507057856689) (lf 116560447045686)) (node (lf 1433647) (lf 1098999269653364884) (lf 9445872513900345131196) (lf 1433647))) (node (node (lf 22541129293829) (lf 4228341815) (lf 53332689952801) (lf 3227975)) (node (lf 10671546503) (lf 7896134315035445444742) (lf 1941739) (lf 3482023)) (node (lf 55528088969221) (lf 62128917192783) (lf 2007251) (lf 14228676692)) (node (lf 26941189333009) (lf 999917328870719638) (lf 141304224686305) (lf 26941189333009))) (node (node (lf 17043571204103) (lf 680003) (lf 15504023779) (lf 3391829)) (node (lf 6107160603) (lf 1044945627757707400) (lf 139104396091597) (lf 3539325)) (node (lf 127005338427527) (lf 132505178579145) (lf 16443547861) (lf 2031723)) (node (lf 3959857203) (lf 1810525) (lf 3326211) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 11437260579116744491030) (lf 139103322218701) (lf 3375401)) (node (lf 1543675923) (lf 125908377215173) (lf 127008828350631) (lf 3514795)) (node (lf 7010483411371519295630) (lf 14027432077) (lf 1080995317913796814) (lf 2031651)) (node (lf 7315365933) (lf 14698602707) (lf 16980598971) (lf 7315365933))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 123710025195735) (lf 3506485)) (node (lf 14295408787) (lf 56630687883271) (lf 136904835899593) (lf 3539303)) (node (lf 15100813457) (lf 14966989007) (lf 9445818464106941382832) (lf 1597632)) (node (lf 7449468967) (lf 1761367) (lf 9445872510601273245884) (lf 7449468967))) (node (node (lf 9731907719) (lf 106115691405471) (lf 12986944728738600452128) (lf 3408201)) (node (lf 14429905047) (lf 44535120453701) (lf 62129722662989) (lf 3506547)) (node (lf 125905692565637) (lf 53331750395921) (lf 2023603) (lf 16644636744)) (node (lf 62125695639569) (lf 9076798001593970114710) (lf 141303956250817) (lf 62125695639569))) (node (node (lf 96217938927759) (lf 1728707) (lf 1603340847750594596) (lf 3539285)) (node (lf 119859250946194) (lf 1695949) (lf 139104127590573) (lf 3441023)) (node (lf 26940786663433) (lf 132506252353737) (lf 16712130775) (lf 26940786663433)) (node (lf 6863008549520194945170) (lf 68725718605909) (lf 3482023) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a623bfc2b70785 0x16442e547818dca 0xf123c2c25d0f07 0x15141d34787871a) (w 0x17fc378867b0b4a 0x120c35686af0bfa 0x172a3c4c4dd0516 0x19c00a478b8a8a)) (q (w 0x1bbc355478d80c2 0x16fc2a985ba8f1f 0x16fe37d86808b77 0x192c24c854b0439) (w 0x1a242ff86010d76 0xadc0b783c90d0e 0x1e4637d86428bff 0x1bb23c9c4370f09))) (q (q (w 0x1e5e34b87958dde 0x122e24585550921 0x62c12d816b0431 0x17c430d862f02b6) (w 0x42f485ef0bd6 0x157c2b384a48923 0x1e6628485c88c37 0xedc278802f0559)) (q (w 0x15d42ce85b50766 0x29c07e479b8736 0x172c2a3821a8f3b 0x180437f864b0f3f) (w 0x1e8634286890bfa 0xed23d1c54d0789 0xeda1dac3bd0aae 0xef62ba85b50ac6)))) (q (q (q (w 0x1e9606681f50435 0xb623d3c38d0751 0x1ea61eb83d90b02 0x1bac3d5c6fb0df1) (w 0x1ebe2d485cb0f5b 0x33421e87a10789 0x15741ee47b1871a 0x110c16283d787ae)) (q (w 0x1ece15083b887bb 0x14ac2d287950da1 0x1d4c11787228f6b 0x17542e987468f6f) (w 0x1dc42f087548f73 0x15642da45e18f72 0x97c13081968ee3 0x1a0437d86748f77))) (q (q (w 0x1c4409d87528f7b 0x1b9430a413b8ede 0x81408a86158c76 0x8b43db4205848e) (w 0x19ae374866a8f7f 0x1edc3df822b0e51 0x1f0637d86948f6f 0x1f1623087c38df2)) (q (w 0x1b6e30286db0a9d 0x16323e3c56d0b19 0x1b9431d47c98ae2 0x1f3634b845e8f97) (w 0x1f3e35d86d70d0d 0x19da3e8c7910c6d 0x1f5634b87d38dde 0x1a023ebc4c1090d))))) (q (q (q (q (w 0x1a7c34e47c18f82 0xf6a3ecc45f0d3b 0x16442e347db8596 0x1f7e00c820a8fbb) (w 0x82a3f0c6e50cf1 0x1f8e33e86010c7e 0x171a3f2c44507b1 0x1fa61e187e78a8a)) (q (w 0x19dc2fd869708c5 0x1fb614c83b28fd7 0x8623f7c2990769 0xdfc23747f18c86) (w 0x1fd637d86ce8fe7 0x13c42dd47f78d6a 0x15b42ba87668ff3 0x18c4349866e8ff7))) (q (q (w 0x1fa23fec18b05fa 0x18ca19cc3370672 0xeda319c18b0bf2 0x152c24047e98732) (w 0x20062cf81968fff 0xbe2401c5090b99 0x184a402c2f70632 0x1bbc31c46138bf2)) (q (w 0x1c843ad8014900f 0x202627b85ba8eb7 0x202e33e869f0c7d 0x19ea3f1c7e30755) (w 0x12041d586af0dae 0x203e3f583ae901b 0x16ea408c69f0cf9 0x11141eb481389b6)))) (q (q (q (w 0x205e37d86b4902b 0x165c2e548198d52 0x206640c84989037 0x62a40ec59d07e9) (w 0x1fd437c46318c62 0x1fd62e6852f0df3 0x207e1f283210615 0x208630286b50929)) (q (w 0x1bc2411c78b0789 0x20962d487cb8f96 0xed2413c40f0b51 0x1e3414c82fb0636) (w 0x1e361cd839d0616 0x1064282853b0bc9 0xa6414f82eb0616 0x9f43c683b9076e))) (q (q (w 0x30405f80148f1b 0x1e3613e878d1053 0x1d12415c06b01dd 0x16442d4482d845a) (w 0x20c6098845e905f 0x20a41dc881f076d 0x20a61cc83d9103f 0xedc0ff85af0ad5)) (q (w 0xe6441480e501aa 0x1ebe2c887ae8b5f 0x20ce31c86ef0c41 0xd1441ac3ef0899) (w 0x1e3241bc127023e 0x1274027814b058e 0xa7c246478d8942 0x103c41282069073)))))) (q (q (q (q (q (w 0x20f62c8883b8496 0x1a0441fc4310785 0x153410448418c0a 0xbf433586c69087) (w 0x1b94342466b8a2a 0x211e1e186ff108b 0x1a64424c6e50cc1 0x1bfc37286469097)) (q (w 0x21362e582190c8f 0x18bc427c6e30bdd 0x6bc28148518002 0x188a429c487091a) (w 0x60442ac6d30dca 0x4427866c90af 0xaa4429484f85fa 0x216e0fa820690b3))) (q (q (w 0x197a420c8410ce9 0x1fc242ec6770dde 0x1fc632e86058c0a 0x122242fc4fd090d) (w 0x152c10c486189fa 0x21960fa821890c7 0x98a433c1550901 0x98e0938121047a)) (q (w 0x11f22fbc5f90bed 0x19dc35583a70a92 0x16fc37545f98bf6 0x21a634f86888d57) (w 0x19417d486b8c96 0x21be0aa818090db 0x1e22438c3f10ad5 0x16442d2478982aa)))) (q (q (q (w 0x102405d83a890e7 0x21de2be858c90eb 0x164421b825d1099 0x21ee0aa848290f3) (w 0x21f63a4828b0e81 0x5e243fc38d0785 0x8720c4c1c50312 0x1a7c332488190d6)) (q (w 0xd840c282e70c4e 0x22161b384609107 0x1bc2443c28b074d 0x15141d447e18fc2) (w 0x1804378867d0b52 0x180631d863f0bfa 0x17be2f885ef0001 0x15342fe86790751))) (q (q (w 0x18042d482090de2 0x17f62b784868be3 0x18ee1c688410751 0x19e60e381c504e1) (w 0x14e429f831d0a09 0x19f601881628a0b 0x188a420c6330d99 0x180c31446238f02)) (q (w 0x1936301864c8c53 0x19023c0c36105cd 0x21440c546038c06 0x180630082088c83) (w 0xbf2317c62f0315 0x15142d4466d8cda 0x19dc37683a710a3 0x1b5c36a46778bf6))))) (q (q (q (q (w 0x14c4444c69b0dab 0x118c42582e29117 0xb8a446c3610516 0x1024446488f8516) (w 0x198e36b8662911b 0xe9a057c0af03fd 0x17a40004891880a 0x102431d45e98bd6)) (q (w 0x189636b86248bd7 0xf1a449c38d107d 0x31c1e448959102 0x6260a58188912f) (w 0x123244cc1f50439 0x5540c1489b8552 0x8242a385a8913b 0x17ec31c86ed113f))) (q (q (w 0xf243e084608bf7 0xed23e0c4310ddb 0xfb422648a18552 0x16442d548a3868a) (w 0x1bd431f889e8b57 0x8a4116872a913f 0x17ae05d85ea914b 0x2272453c0630129)) (q (w 0x81c31c86ef0c42 0xf9428085bd0482 0x3bc22780530606 0x7fc05780a9023e) (w 0x52c0b4856b03e6 0x7ce0aa84790402 0x171c43785290905 0x1a7c37f86270d62)))) (q (q (q (w 0x223c33086650dca 0x1d0443e875106c2 0x163c31cc15508f2 0x10a422a816903e6) (w 0x218433e848683e7 0xaac246466589fa 0x15ac0ff800502c6 0x19f6332830b0b3a)) (q (w 0xf341e981f30e92 0x634100827d0562 0x71c0e481930322 0x7ce027814b02f2) (w 0x199433e839f0615 0x18e421b870a879b 0x3540ff856b0b1e 0x8040b487a901b6))) (q (q (w 0x1fc444746398296 0x1c2c1b081f504ba 0x49c3a087350ea2 0x71c0f98639079e) (w 0x64c2d783cd0e92 0x9f4100818d0322 0x13c0a581790392 0x174411681690562)) (q (w 0x1d420f9c22f0b1a 0x4ac3a08749111a 0x174411682b103e6 0x64c2c685af079a) (w 0x13c0bc818d0322 0x52c13e8201045e 0xf3637d861e83e7 0x7cc3a143cf8c86))))))) (q (q (q (q (q (q (w 0x64c2c685af045a 0x8bc02781790322 0x1c8c0a5827d0402 0x15f4168822f045a) (w 0x894452849f093a 0x16be2e8853e83e7 0x4cc3e080cd0e15 0x18c03a46398256)) (q (w 0x18e404cc09b0132 0xd2419e82ff0562 0x16c0ef88828c73 0x1d441b086390e0a) (w 0x17543a287410e6a 0x9f416b82b102d2 0x5ec0bc81c5031a 0x1ec231cc04f0296))) (q (q (w 0x18e42c6464384ba 0x5ec0bc81c50b5e 0x9f416b833d0296 0x17ac3a145af809e) (w 0x16bc3df46398e8a 0x894250849d0afa 0x1e3431c41f383e6 0x6240bc818d0326)) (q (w 0xb2c2c6822f045a 0xac42be814b03e6 0x229422a849d009e 0x8b43aa41f3844a) (w 0x10243f588748b5f 0x2c42b54639871a 0x7cc2d7466581fe 0x7cc2b685ae83e7)))) (q (q (q (w 0x177e2ef875483e7 0x180612580bb0c01 0x17c233ec1f510f1 0x13742d246b18176) (w 0x101c12586b08f1b 0x1ac60f9859103e6 0x153c28a81471081 0x91410183330382)) (q (w 0x1e0c267819f0a4e 0x16942d484590b8e 0x1bac34a86ff0dbe 0x1a2437d86e50d3e) (w 0x224c31d86810d0a 0x80e2038591071a 0x21c2199c5a10cc9 0x2bc199c33307e6))) (q (q (w 0x64c0e481c70252 0x8b40bc870b0322 0x804027814b045e 0xfce1168742815f) (w 0xfca293c14b1052 0x149c22683eb103e 0x1154027827d0296 0x8bc0bc4527868a)) (q (w 0x2bc29381930b43 0x13c2be814b044a 0x7cc2c485a3093e 0x7fc19940af8d62) (w 0x71c38580d3024a 0x39c0bc81910392 0x52c112822f045a 0x80a0e3c2010b46))))) (q (q (q (q (w 0x15f40e342038862 0x16240f9849f009e 0x6440bc41c7815e 0x34c2b581ff045e) (w 0x113422883eb01b2 0x52c1e983451146 0x3642d041ff809e 0x7fc0e381930e1e)) (q (w 0x13c2be814b015e 0x16241008455093e 0x8b433e8734815f 0x2be05781f302d2) (w 0x36627282490b4d 0x2ba0e3c35908b1 0x21ac1e340af844a 0x2bc45241ff843e))) (q (q (w 0x13c0a585a0815f 0x171c37c852c843f 0xf4e3e483f28667 0x1d42101c2030e55) (w 0x1cac3a487410f12 0x20b416587bf080e 0x8b42b785050406 0xac4249858d0452)) (q (w 0x64c0e283d30b46 0x2bc112821f031a 0x7cc2be849d0942 0x64e3e88208815f) (w 0xee20e2c8550309 0x104c30041f38732 0x92c20985f08407 0xf4e2a5847e843f)))) (q (q (q (w 0xe94105444d8416 0x169423f84830a96 0x55437586370d52 0x1f842d443a589ba) (w 0x92c05d84130f4e 0x97406681fe88a3 0x127628485c683ff 0x1ff224fc4130751)) (q (w 0x1bfa07bc0f501ee 0x11dc25444a18dca 0xf52293c57d0962 0x10fc1ea45898886) (w 0x1ef41d445a1873e 0x142424d45f18f0e 0x19961a385208c03 0x1a0628885130ff9))) (q (q (w 0x1252342c5490931 0x1b4a344c52d0fee 0x10e43fe46b18dca 0xc44272825704b6) (w 0x14b42e485c70662 0x1b9436786ff0a5e 0x126c35a86b90df6 0xcc6284859102de)) (q (w 0x1e12369c6cf0a5d 0x142429646f9887a 0x107c1ba846e8e1f 0x1ab637286ac8f0b) (w 0x1ae23c4c4db0b6d 0x1b5c35d44a18942 0x1ea61b7846c8d77 0x1ec61b7844308d9)))))) (q (q (q (q (q (w 0x19021e6c3cd0d69 0x3d4079807700f2 0x1de09681190236 0xeda357c6d70d5d) (w 0x1ac433046b58182 0x16c1b282e90a62 0x1ac614184808cc3 0x12a236bc4f10b6d)) (q (w 0x30c1dc47bd808e 0x1f4618e846e8f83 0x3da2fbc5f70001 0x4b4089811500e2) (w 0x44e21f83d680e3 0xba23f5c1a9091d 0x77c38447f180b6 0x207e23984968fef))) (q (q (w 0x1262414c2cf05f1 0x1d92420c2b708e6 0xbe23b2c70703be 0x1ae242ac37f096e) (w 0x10741db46b98dca 0x2186214846a8dcb 0x21ae128824d032d 0x128a24fc0bb093d)) (q (w 0xe342f8487188ee 0x220e01383b88be3 0x1d42228c59108a1 0x2182446c70503be) (w 0xb3c42a486187ee 0x223e2b0848e90ab 0x136429148938b6a 0x147e26c851e8a47)))) (q (q (q (w 0xb6216dc27d05b5 0x9f416b42d984fa 0xabe13d82ae85af 0xab2155c27b0555) (w 0x52c0bc42ad84f6 0x148626c852082f3 0x140a280c4d70a01 0x5240b244d789ae)) (q (w 0x58e0a4816282cb 0x19920b3c14902cd 0x133c27744d989b2 0x13b626784ec89df) (w 0xa5a275c4cf09d5 0x9d4160429784e6 0xb0e13a82c28583 0x145214ac2730529))) (q (q (w 0x134c23a450389a2 0x56e0a2815a88eb 0x226a28ac5771071 0x15ec3e046658aee) (w 0x1f062b988928af7 0x1e6a10fc0bb043d 0x10ec19c479b8612 0x20e62bb88588673)) (q (w 0x1a02330c1df0cc1 0x514248468189a2 0x12462fa8000828b 0x22f6c5ed0001) (w 0x182c05140018be6 0x17d630680a28be7 0x62a051c60f0145 0x18b40c5460b8c56))))) (q (q (q (q (w 0x183633482fc8317 0xbf2307c66f05f9 0x19cc19d42fd8ce2 0x18ae34683e28677) (w 0xf8a316c69107c5 0x1a8c23a43e38d1e 0x19be35384748cd3 0x153a23ac6a508e9)) (q (w 0x1b842a746718dba 0x153e36f854e8ce7 0x17ca19dc6fb0675 0x1bbc31545f38dde) (w 0x19c637786708c57 0x1862304c69f0c11 0x1a7c2fa46198d3e 0x18b634f862c8beb))) (q (q (w 0x28a30bc64f0c2d 0x1b9c30540a38c9e 0x1836373860c8c17 0x62a2f6c6e90bd9) (w 0x1b8c30e418b8dd2 0x193e37186528c3b 0x19a2329c6e30cad 0x1b2c00046578dc6)) (q (w 0x195634986548003 0x124232cc6930cb1 0x1a4c30744918d26 0xc1618280148c1f) (w 0x5213fc27f0029 0x9f400a427b84f6 0xa06140801484fb 0x52180c3010029)))) (q (q (q (w 0x1d5c00a43098612 0x1a3639f80148cd3 0xc2a00ac72d0029 0x1c6418540138026) (w 0x26004830a8d1f 0x1a3a007c00f0615 0x534140430b8e3a 0xa060a3866e829b)) (q (w 0x195a23ac14708e9 0x1c6c3344147828e 0x19a638b868c8caf 0x1e6a00ac7130029) (w 0x554226466f8606 0x5543ff8206889b 0x1a3e03088548d1b 0xed41ce82a104fd))) (q (q (w 0x1a462ba841d076e 0x1a36403878f0d19 0x2400780130eb5 0xa8c17d46938ef2) (w 0x81a34fc4bd06fe 0x180c35683d387a6 0x13742d386f70de2 0x193410d46a382aa)) (q (w 0x1be4353c7030d4b 0x1b2e06681f504ba 0x1b7628081b30b71 0xedc1da83230ac6) (w 0x1b7e20e83bd0aea 0x133c0ce83150ff9 0x17ba370c47f0902 0xf141e483950572)))))))) (q (q (q (q (q (q (q (w 0x1b7636e85b48dc7 0x64e0fa81930f49 0x150c31e86af08fd 0x13740aa86a3040e) (w 0x1ba614183ba8dcf 0x151e35185470dcd 0x163c25685070b91 0xd4404e46a38ac2)) (q (w 0x1bbe32882948dcf 0x1be61c8838f109d 0x200237dc36105d1 0x6a62dd85b90352) (w 0x7a60f481e3032d 0x11cc284816f092d 0x1c66216881a8e2f 0x13ba38ec16f103d))) (q (q (w 0x172a396c60f0d86 0x5bc24c473f8852 0x1e6e16482f28eaf 0x1a4a400c4210fd9) (w 0x19a2427c44b0892 0x2156004800f0026 0x172a42cc16d0439 0x1eac3cf425984b2)) (q (w 0x224e35086950c9a 0x2cc1db489b88be 0x22a626a85a49147 0x21ca455c44b07ad) (w 0x38c3ad487389ba 0x1b0427648ad81c2 0x18d2306c4cf0c1a 0x8620f0c1e10c16)))) (q (q (q (w 0x674276463584ae 0x18d60fc863489db 0x862269c4d308fd 0x133c45448af8376) (w 0x13a414885f89153 0x17e601e849889d3 0x6e60de81b9103d 0x171a0dec03b0bf1)) (q (w 0x172a26ac4d509a2 0xb2c25145f98b32 0x134e26784d29163 0x60a459c03104f5) (w 0xe643ed401d803a 0x5260a488b2916b 0x2152459c42907ad 0xac445948558e9e))) (q (q (w 0x1b2636485029167 0x109245bc5990b91 0x9f245cc3b90642 0x1b0c27548bb8026) (w 0x1b3428148bd8c1e 0x212e42582e8917f 0xe3c1d348c188c2 0x231630c811a9187)) (q (w 0x22b6456884f07ad 0x9c2463c59d0d25 0x126209cc1ef0272 0x5bc239871d066a) (w 0x232e12d86309193 0x1262466c5070b8d 0xb2c17c48cf8d6e 0xddc34948d1896e))))) (q (q (q (q (w 0xc1c21248d386d6 0x235e2cf85b691ab 0xab20a4c00f0291 0xedc1dc83210012) (w 0x236e32686be91b3 0x237621a842d0c1d 0x2152302c6050c3d 0x65a46fc4490896)) (q (w 0x1162470c1eb03ca 0xb3445d484b9096 0x5bc46748bb858a 0x238e444845e919f) (w 0x5e2472c36d05f1 0x239e25484a30396 0xbc2474c7d5075d 0xbc2475c2f9004e))) (q (q (w 0x1f541d448ed855e 0x10c17948ef88ba 0xa741bc82f291e3 0x9043c448f380ca) (w 0x23d61d0827e8f13 0x117622e87c30b8d 0xab23e1c3410a41 0xfc16048f78646)) (q (w 0xa5c32a86c2807f 0x5d410e42c189d6 0x23e618c86928d87 0x11820b2c29f02c9) (w 0xda423648fb86c6 0x1ed247fc44711fb 0x2223dac5090b22 0x2260918121039a)))) (q (q (q (w 0x73628485910665 0x69c014832900e9 0xee2199c0950136 0x175c2da49018ae2) (w 0x241620e83b49207 0xeb2483c4f10b69 0x11c16c49099022 0x1f9606d87e49217)) (q (w 0x15023dec0450f79 0x1e5c22f490d89e6 0x103c12587ae8f2f 0x243e030827e8f5f) (w 0x24461ec834505b1 0x2226297888908c5 0xa5a0b2c2a102c9 0x16f214bc5e90ca2))) (q (q (w 0x1a143bf465189fe 0x128c05784a48d0b 0x244e23b8488815f 0x245625884770bf9) (w 0xed248bc39907b5 0xd4429e416582ca 0x246e15b83c89233 0x15f42588477015d)) (q (w 0x247e28685c6923b 0x143415983390675 0x125219cc7ab0b7e 0xe641d9433b8f9e) (w 0x248614f83b28f9f 0x16ea491c65d05cd 0x12842e44925883a 0x24a614583ae924f)))))) (q (q (q (q (q (w 0x11b2495c47308fd 0x7d4104492d86fe 0x24c62b886b4925f 0x11aa499c22d0e79) (w 0x202c1044935826e 0xfa41f7846a9017 0x24ce4998758926f 0x49a49cc2c70945)) (q (w 0x16041ed493b8686 0x24fe0d78162927b 0xee23edc5810fb5 0x23ac4764941853e) (w 0x1a96352868a91db 0x11b24a1c5750dc9 0x180c359494586e2 0xf641a283da928f))) (q (q (w 0x252e2bf83d89293 0x822415c1331055 0x253e36d894d8c6e 0x1b924a8c4b910ed) (w 0xc841dc46e58ada 0x22e41db4953876e 0x25560fa86709173 0x255e2be84b50b19)) (q (w 0xed243bc4b110ed 0x1341ec49598836 0xb4c1eb495b87aa 0x256a071c0e305a7) (w 0x192a4aec57f0732 0xe7c007495f8c32 0x20141ed83d7067e 0x114025857f05f2)))) (q (q (q (w 0x15fc2ee858c900b 0x1574242858c92c3 0x2502242c3bd120a 0x15d440049058aee) (w 0x250612582089003 0x258e1f883e9076d 0x241a4b2c2cf05ed 0x176c23549078ae6)) (q (w 0x257c10d49678282 0x1f442dd41198232 0x25060fa89408fa3 0x257e07782270189) (w 0x30c4b4c29f0769 0x235e27888d692d7 0x1a7a169c0dd05a5 0xe74482469f80ce))) (q (q (w 0x207621f881c92db 0xeaa36bc5730dad 0x244044496f9016 0x48407780410686) (w 0xecc2b185b48083 0x2262ba8319063a 0x114a048c14108d9 0x164410f4971826e)) (q (w 0xe861d087da843f 0x15fc47388050951 0x1732402c4b90596 0x11dc40247c58f8a) (w 0x25d616382f892e7 0xf5c030833f05e5 0x184077497781ba 0x25ee16c83d492f3))))) (q (q (q (q (w 0x121a4bec39f07b1 0x155c2b2848d127e 0x26061bf82fa92ff 0x14c24b6c0bf12d9) (w 0x1fe24c1c5bd09b6 0x15d41d949858bae 0x6b40b14987883a 0x3e607c823e835b)) (q (w 0x872032c06505e5 0x4c32b49898f46 0x195e3b1800f0012 0xf5c1ec82d511e9) (w 0xec415747638b02 0x160445a402f805e 0x95c12d87fc855f 0x23d60188162916b))) (q (q (w 0x158424485fd0356 0x174427887f90b6a 0x2dc05e85f69317 0x19de2038676931b) (w 0x207620b839f1039 0x3a11ec23d01fd 0x65a4c7c36906ea 0x16e42da81b30472)) (q (w 0x8e611e81208367 0x209e2c8824b104d 0x1fb24c8c2490b51 0x21640ad47ed8836) (w 0x18bc248861d019e 0xf3424b415b8c62 0x264e26d847e8c3b 0xf123f3c7e70789)))) (q (q (q (w 0x11dc45848819102 0x221609888849163 0x171a4cac6470b91 0xb5a4cbc5910862) (w 0xc742434999868e 0x204e12088129337 0x1afa4cec43108b1 0x8b438a499f8c06)) (q (w 0x268619f846e8e2b 0x148a1d0c0d50741 0x268e29c85410682 0xaaa38ac7150e3d) (w 0x107c3e8471f8062 0x11d613c84748fa3 0xa020a3c279028d 0xc84017427984f2))) (q (q (w 0xa062b887e8805f 0x2ba3f4c3991295 0x15dc49040af8afa 0x22618d80889243) (w 0x19ba46bc57311ad 0x1044274466f8832 0x13a6267872c8823 0x1a8a396c56f1315)) (q (w 0xbfc46a46a38ab2 0xce621d833891ab 0x129e253855b0955 0xce2255c4bb0e59) (w 0x101417e433986aa 0x11cc433440587f2 0x52600981488e5b 0x8cc04f81bd0c81))))))) (q (q (q (q (q (q (w 0x60410582070376 0x18a43018865043a 0x1c540b781f50c9a 0x6040cd82068c83) (w 0x7d431486030c82 0x18140c0464182de 0x1c740b781b90382 0x6f404f84908373)) (q (w 0x82c240821d003e 0x187c403878f0f22 0x11cc49981f50c42 0x27e38a816f02aa) (w 0x7d430187df0c81 0xe4433946059266 0x13b424882950b26 0x6c17083150a52))) (q (q (w 0x1acc240847f0dc2 0x60c0c080370c0a 0x182c32a86c1013e 0x126446489330c62) (w 0x7d40dc847302de 0x1c5438e84d102aa 0x166c1cb8672813f 0xa5437c86728373)) (q (w 0x19b4306864f0b2a 0x1bba14ac715062a 0x6e433985e9071e 0x67404f82950b36) (w 0x11fc17083150a52 0x24cc30286b30902 0x60438e84d11192 0x5bc24c8183006e)))) (q (q (q (w 0x51a0dcc71508e6 0x704119862f0d02 0x16943c185c7033e 0x19c431587011152) (w 0x1e1c34188690f2a 0x24cc0fd80c90142 0x232a050c715071a 0x16943c1819f0466)) (q (w 0x21a43ca87011152 0x18ba14ac7150d06 0x1bac26a85a5033e 0x96c33886db0dfa) (w 0xb8638a82150466 0x22a417e81030c59 0x172c37e87010f2a 0xacc15b827905c2))) (q (q (w 0x12442fb82950786 0x1c5449980cf0bde 0x183c08183e285c3 0x182c36084eb0a1a) (w 0x171c0cf823304b6 0x1c0445485a50f06 0x21a442282950f2a 0x28417087870d06)) (q (w 0xa34145838d1266 0x1b6a050c715050a 0x8542fb829584f2 0x1e0c15c82b70192) (w 0x16fc3d583c3078a 0xea2170c7151266 0x1bac33a85a90142 0xe34145828d05c2))))) (q (q (q (q (w 0x9e426e85028143 0x67c2a786330d9a 0xadc10a823304b6 0x13542d285a90566) (w 0xf0c1e287830b8e 0x20442df87ab0dea 0xe3405083a70cea 0x56410540a18e2a)) (q (w 0x8ce38a8296842b 0x262214bc3230b75 0x1c7a170c7910b7e 0x263420243978642) (w 0xe9e38a88870756 0xf8e10589470901 0x1252276c863092d 0xc062454f856e))) (q (q (w 0x137c23e40c58016 0xf7a23ec549050e 0x7ec10e43df873e 0x10c43b6459b8192) (w 0x18364d0846a8c0b 0x13a2315c545123d 0x13a6295852f033a 0x86c10c803b01a1)) (q (w 0x10c02383d681a3 0x111407087628087 0x1ff2023c011000a 0x120423f831509c2) (w 0xa8403240e18e2a 0x165c21c85c680cb 0x10e421d87fc8c5b 0xdc400446418e2a)))) (q (q (q (w 0x13fc2da464f86fa 0x17443e346558dba 0x1c5403b46718afe 0x3de38a80f680ef) (w 0xcc2038c71500e1 0x1c5434043318e2a 0x17a638a85e88ce7 0x17b2000c7150001)) (q (w 0x1c5437c45ed8e2a 0x17de38a85f68d03 0x12422f7c7150bdd 0x1c5431844918e2a) (w 0x18ce38a86328c63 0x182a317c7150c5d 0x1c540c5460b8e2a 0x1b3638a86e28317))) (q (q (w 0x782370c7150ff9 0x1c5445a41e18e2a 0x1bbe38a898c8dc7 0x22c20adc71502b5) (w 0x124431846f98966 0x6bc0d1853a8e2b 0x17a62f486068a77 0x14ba303c3610fe9)) (q (w 0x17dc17e471f86c2 0xd4c15982e28f8f 0x1fd64ca88648fbf 0x144e0b9851304b6) (w 0x108a14bc321052d 0x1ff62db85bb0b3a 0x7d4431c1550415 0x22a60a0846e90cf)))))) (q (q (q (q (q (w 0x2c605883f101fd 0x6460c6819104a5 0xfc6193831d08d1 0xed2458c2850f8d) (w 0x12b245ac2a10182 0x5540c348c982f2 0x164421880a09197 0x21941e781848143)) (q (w 0x247e0b78864879f 0x1b823ccc5910f31 0x67c04f494b89ca 0x7d448f820704ae) (w 0x187c40b8791100e 0x554310878f08fe 0x262e0c0898988e6 0x81a0a1c14308dd))) (q (q (w 0x7d4419c1871066 0xac444b498d82aa 0x9c15648978442 0x122447a8486932b) (w 0x269606483c49343 0x5e20c2c05b0309 0xe644c3404b8096 0x5bc0aa898a934f)) (q (w 0x25ee4ad897a9317 0x1cb232dc5f70cb5 0xadc34249a98516 0x1762f4805c8d0b) (w 0x1a122f4c0db07ad 0x207a342c5bf102e 0x19ca4d5c86f079a 0x92c2a343fb87f6)))) (q (q (q (w 0x24ac0be84968ce7 0x153a0bec78f0d72 0x211435c877f0a92 0x211621889970dfe) (w 0x61a4d6c3611339 0x1e8c35349af829e 0x12724d8c7a10d4f 0x1ae42a74847908e)) (q (w 0x127442386ff0a92 0x81a2a7c2b70a12 0x12416c484782aa 0x1d3e116874e9367) (w 0x81a4dac02d02c5 0x14442e349b783ee 0xffc4614511886a 0x182c36043ff8516))) (q (q (w 0x55c14984808c17 0x23e086808e8d83 0x436317816d0bdd 0x1272461c50f0c5d) (w 0x1d3c3bc49b98b22 0x1de62a184968e9f 0x1a124ddc509093a 0x33c2f7468582de)) (q (w 0x3440008610937b 0x18460cf85308003 0x17ba4dfc0490241 0x33c2fb49c1817a) (w 0xa3415987c69387 0x8de11b86da938b 0x18ba00ec0190039 0x166412c41d783ae))))) (q (q (q (q (w 0xcd42cb82fc84b3 0x17e24e3c5cd0b96 0x5440a245f984ae 0x1420a2c15503ea) (w 0x11d436d49c980f6 0x7740ec862e9397 0x75e0ed81d6939b 0x8ca0edc245136d)) (q (w 0x8ce1d483ab0626 0x26de14282b91389 0x6b201ac0350305 0x6b6247802b8056) (w 0x27160a882470419 0x126a2fac0c90be9 0x273e0b7891f0b8a 0x86c0b785c30529))) (q (q (w 0x5bc24d4295843a 0x170428489ca8b87 0x272e25784868b83 0x272a4e8c4ff02c5) (w 0x1d3c0cb49cb88ee 0x1eee3a787ba832f 0x141241cc74f1071 0x1d3c42945058e9e)) (q (w 0x21ae3a7886a90a7 0x6a2004c74f0011 0x1d3c0f441a98e9e 0x3e3a7800e83d3) (w 0x2362009c74f0025 0x1d3c47048d98e9e 0x22ee3a788ba91c3 0x20120d9c74f0365)))) (q (q (q (w 0x1d3c4b948058e9e 0x263e3a7898e92e7 0x522327c74f0c9d 0x18d40eb41498e9e) (w 0x24cc2f7805d02fe 0x75e0fc823682ff 0x260200ac0090029 0x520fcc06d098a)) (q (w 0x49a00ac013001e 0x8de06b80850472 0x8e606782b9078d 0x1c12262c4dd0905) (w 0xb7c274463586ce 0x1d3e14688b085bf 0x1c5605b80bd0e29 0x9c2458c36b0a45))) (q (q (w 0x136425249d391c2 0x275e00f86fa93ab 0x27661ba829d05e5 0x1e3644387e10f19) (w 0x14243cc84a10935 0x1f8620485f08943 0x276e06980d70eb5 0x1a4a3c6c4130f19)) (q (w 0x1a4a4eec37106fa 0x146c29e49df888e 0x278e2eb890693c3 0x2821e5c2b10795) (w 0x25c423340a1880e 0xbfc181831d08de 0x221a4b8c6dd0b6a 0x66429649e58faa))))))))) (q (q (q (q (q (q (q (q (w 0x142c0b984968333 0x252e271894a8a17 0x1f7a4f3c54301c1 0x26fa3efc3390cba) (w 0x6fc2e449bf809a 0x27a62538774837f 0x214a4f5c01b0755 0xa6c24549ed8556)) (q (w 0xf9421149ef89e6 0xbec19e82da93e3 0xae43e349f385ee 0x27d60fa82028f8f) (w 0x10c441786ab0f0d 0x249c40f46ab880e 0x20be28686e0903f 0x13aa493c17b0f6d))) (q (q (w 0x18d431c44eb8c16 0xcea305c12b0266 0x153c15b877f0a86 0x18d628484310677) (w 0x18e61d487d508b1 0x15023bfc37b08dd 0xdd442a47d586ee 0x8cc01083aa93ef)) (q (w 0x8640387d30416 0x26da119c0810135 0x1a943c343f987f2 0x176c218876e8d4b) (w 0x107c34949f98ea6 0xd0434949fb882e 0x23fc20b869293fb 0x27fe3af878508d6)))) (q (q (q (w 0x5d60ba82bf1129 0x1d7a15fc2d70959 0x1a4a500c76f0f0a 0x27fa501c8ff0882) (w 0x280a4ffc76f026e 0x4dc3af89ff1402 0xae417149ff8ede 0x34c06b86689403)) (q (w 0xcee284833a9407 0x1f4c3318a01074d 0xa2c1c686830d0e 0x28062fb82788d0f) (w 0x25bc4a7828d0516 0x233646680ae940b 0xa4c503c8170371 0x262410583e30c6e))) (q (q (w 0x28260fa815508e6 0x5d20a2c1530289 0x273c1e14175819e 0x273e3c885bf102e) (w 0x282e0aa828b0fc5 0x20441e288610751 0xe3431b863f0b7e 0x16fc4db883e90c3)) (q (w 0x25bc50286370b2e 0xeaa502c38d0412 0x204441f83a907f2 0xe3431b863f0b7e) (w 0x19340eb814487f3 0x21d40ebc67f0cea 0x82c0a985f704f2 0x3240678a0507f2))))) (q (q (q (q (w 0x1f841c681f51416 0x204443a42798862 0x28040eb45f78c7e 0x180c104820b02a6) (w 0x82a0ebc1f50cfe 0x188c0c345f78bee 0x5b415c88948c47 0x8d412d86328fc3)) (q (w 0x86c14a8209138a 0x19d432686030146 0xe341d485f10cfe 0x12c42c640a383ea) (w 0x5fc40889ea846b 0x82c0c081830c7e 0x188448f8257028a 0x7d449980210c8a))) (q (q (w 0xb5a010ca0902de 0xd3c131417f8092 0x149a131c51d0696 0x72c0e781d1106e) (w 0x8d43a442958a42 0x15f40fa838d1416 0x2ec3a589510e82 0x8d649387230ada)) (q (w 0x1d4412083f70ff1 0xadc31a82090c76 0x2204064802107f2 0x7d40ba89330862) (w 0x28243a4816f071a 0x82408283a8869f 0x191440387d30be6 0x7d41c680c90b36)))) (q (q (q (w 0x1834220885487f3 0x9041fb87d108d6 0x1c2c10483a9026e 0x273c0ff86370cea) (w 0x1d1c1fc8021056e 0x5d40b780bb069e 0x7d41168723046a 0x11620ffc927071a)) (q (w 0x1a5c4d6423593ca 0xe9c37787d3080a 0x1f7c343883f0572 0xd3e145838d06c2) (w 0x1cd21d3c3630fe1 0x101611683f9844a 0x18a450341ff83fe 0x55423f86b30d52))) (q (q (w 0x229228ec1f508e6 0x2ec2fb41ff83fe 0xe343a481550be7 0x7d43dc89270e46) (w 0x7fc2ea82250e6a 0x239c06389788bef 0x17ac20482b10be2 0x18ee23b84310176)) (q (w 0x18ea14ac2630529 0x17dc48e829501ca 0x162c2e98927077e 0x1cd4321870b0c16) (w 0x1ee42e88751044a 0x17de0ff85d50e82 0x220406480bb0041 0x5bc31dc1750043)))))) (q (q (q (q (q (w 0x1c8c1c685f70e96 0x7d43dc8431124e 0x7fc2ea82250e6a 0x1a1e4cc88e68bef) (w 0x11dc48e829501ae 0x1d2c13c834f0e92 0x182c2fb82dd0676 0x162c39a86430e16)) (q (w 0x24cc1c683bf044a 0x1c8c2e887510ba6 0x1ee421889270baa 0x7fc2ea872b03fe) (w 0x230402d870484f3 0x161c1148278852b 0x152c40641ff83fe 0x5541458a0b04f3))) (q (q (w 0x9ce139874e869f 0x161e21e825d0d49 0x113610688130899 0x1d322c5c4bf0b19) (w 0x7fe0ff85f7845a 0x82a305c517094d 0x6ac0b14643828a 0x1f7e28b853e8ddf)) (q (w 0x1cec0fa838d0be5 0x89c39981550446 0xd3a440c9270e52 0x2184105434f8176) (w 0x27fc38880cd0176 0x554111873b03ea 0x249c39482270e66 0xd3c440876f0282)))) (q (q (q (w 0x1ccc4938729071a 0x1dba1a7c1ff044e 0x1ca40aa81f50be6 0x176c0ff838d124e) (w 0x1cec1138733069e 0x75a1a7c1ff0446 0x17ac2f8803d0192 0x10c405d88750812)) (q (w 0x249c3948933071a 0x89c39982230e76 0x161a01ec34f03fe 0x94414b4587819a) (w 0x122401888f50556 0x15cc27884af090e 0x51c4aa429788ee 0x16e44e2858f0c5e))) (q (q (w 0x95c12d83f70c06 0x1a942f8868b0d06 0x2ec0fa838d078a 0x1e9c05181d68557) (w 0xe340fa87e10176 0x28c1fb89668147 0x176c2b982ab0852 0xcbc27e88c68147)) (q (w 0x10043a785bb0b72 0x75c1d483ab07ee 0xe3405180cf0192 0x1cec05d85db0ae6) (w 0x89c39987730446 0x171421d82de8147 0xe3410d8787078e 0x10ec43f41d7850a))))) (q (q (q (q (w 0x75c06489b70e9e 0x204411c83a90802 0x18fc3c885bf0daa 0x25bc10486370c7a) (w 0x1dec05d80a30482 0x1c444ff82dd052e 0xf43b785db0b0e 0xe341d1834f0ee6)) (q (w 0x1ca43ba89330b46 0x89c39981f5124e 0xf60ff82230e76 0x161a051c88b1359) (w 0x14344f341d783ea 0x9642e685cb0a1e 0x121c4e8848c84b3 0x75c39d42978ae6))) (q (q (w 0x1843ad41d78446 0x5241b585408557 0x121c2ce88e10536 0x1b5c46b85610912) (w 0xf20a4c4f10ae6 0x6e201ec1ff0eee 0x1e3c31286bb0d82 0x55423986450c92)) (q (w 0x1c0c4dd42df83ea 0x27fc2188020869f 0x1ca40b781d70e22 0x7d40ba8777124e) (w 0x88c39d82270e66 0x860ff803d071a 0x1cec0b781f50c75 0xe3411382230e66)))) (q (q (q (w 0x75e3bb89270e52 0xeae40b87ab1375 0x7fc01089f903ad 0x1cc0384021807a) (w 0x95c3214071822a 0x1afc326891f0176 0x5d43bb85090936 0x7d40b788950192)) (q (w 0x88c39d89cf0c6e 0x1e9a039c38d056e 0x1dec3fc83f70176 0x1aa44d4877300e6) (w 0x88c39d89cf0cea 0x1ca2039c2b7071a 0x24cc0398115924e 0x1ce0ff8021007a))) (q (q (w 0x7fc03982270e65 0x8244e7863680e7 0xe34111873b03ea 0x45439980bb056e) (w 0xf40398241049e 0x1dba039c1ff0042 0x17642ed877b0c6a 0xf40ff838d00e6)) (q (w 0x275425440218042 0x1ce2b98772807b 0x274a08ac4bd0291 0x146443541498f76) (w 0x235c47041758a72 0x93e163860a83af 0xf1e20b841f10a9 0x1f7a200c29b10bd))))))) (q (q (q (q (q (q (w 0x843a9449b86d6 0x13e40cb402183fe 0x12d425b875e83ff 0xaae03382aa8b0f) (w 0x247a2c7c5171271 0x5a425342df85be 0x17c625789128bd7 0x200a2f9c50f105d)) (q (w 0x1b72305c91f0c8e 0x123a31ac5b5063a 0x1543c0463b8356 0x1a0e31686e08c87) (w 0xd5419c850d0da5 0x1a960a8820686ab 0x21c04181d1057d 0x1b062c086f8857f))) (q (q (w 0x93a369c4bd13dd 0x15bc43b424f896e 0x162e2b7858a8df3 0x1a022c7c4b70b1d) (w 0x24cc02e468184ee 0x7ee0fd85f480bb 0x252a11bc00b046d 0x72415f45f5899e)) (q (w 0x6e60aa81b88393 0x38215fc275138d 0xe540fd40e189a6 0x8de183823683f7) (w 0x254215fc4d5057d 0x23fa3a7c56d0ba6 0x167c0ff4787826e 0x25c20ffc5b90b76)))) (q (q (q (w 0x6e23d3c59d082e 0x277a3efc8170c4a 0x18417c47e18882 0x8fe07d823e85f3) (w 0x200e16781770a4d 0x180615b816f0c01 0x192216fc25d05bd 0x17444ab482f8daa)) (q (w 0x17c40d589a090bf 0x9542e641ab88ee 0x129c2b385070442 0xf1415880c70952) (w 0x160c2df87ab107e 0x15542dc42218862 0x1e3c22645678ac2 0x1f22226c155100e))) (q (q (w 0x167436e45cd8ba6 0x16c4016816490c3 0x16342fe8297035e 0xed20b2c29f0a2a) (w 0x16c61548665005a 0x1c443c287e108d5 0x1d4c3b785db0276 0x9c40f181a88277)) (q (w 0x78e0f282708353 0x195a332c081024d 0x145243bc417083e 0x26a43fc4770966) (w 0x22060408127067e 0x222e20c84210d25 0x158c2ce88010d25 0x129c30d8896912b))))) (q (q (q (q (w 0x1e2c2e382550a0e 0x160c21882210a8a 0x18c2110c7ab0b7e 0x1ffa2c1c243048e) (w 0x5660ac8215051e 0x1b341c9847d0cd9 0x16fc2188339078a 0x11f64ea8526842b)) (q (w 0x9ea1e9c15507a5 0xa94185800f0026 0xa1c3e345278552 0xf0a143c2e905ce) (w 0x1b2213ac27504ee 0xf243f386cd066a 0xf140e0878a8787 0x56a1e1c3c30fce))) (q (q (w 0x1b7a0adc15502a2 0xf0a30dc5d30df2 0x186a1e1c5bf0f56 0x56a30dc56d10be) (w 0xf120adc93303ea 0x10e621c83938726 0x14c429784e71185 0xd6e33689cd06b6)) (q (w 0x2692273c1091359 0x5ac43246c9872a 0x88c3a947c784b6 0x6160ef81848fff) (w 0x24a44bc92f0e75 0x33c42c407d80fa 0x172c1e085c090b3 0x95c2cc88b70436)))) (q (q (q (w 0x21643d581450922 0x9ec4c343c183ea 0x24009830b04fe 0x1834337837b001e) (w 0x175c20e87f308de 0x1a3405986e88b83 0x22fa374c575089a 0x13e40a448bf8c66)) (q (w 0x5262dc85bb0b3e 0x230605a80b90921 0x158c156c2ad130d 0x12c423789710112) (w 0x174c3a780c101d6 0x15f430d85cd083a 0x160a2e6c57510be 0x1f1c42c861b9182))) (q (q (w 0x17c62b985f09183 0x218a461c1f5108d 0x4643228103100e 0x5de0bb84a6918f) (w 0x6e246bc61b10c5 0x189435d88630172 0x7d43228649100e 0x23fe19f853c91eb)) (q (w 0xfdc2d9891908b5 0xe2c45181929227 0x1e943258869078a 0xcfc09348a3819a) (w 0x16cc28d80870a7a 0xfbc07f451b9116 0x9ec0418127023e 0xecc35a83b7017e)))))) (q (q (q (q (q (w 0x192c34e89129233 0x15d412e87a51146 0x1cea451c2410862 0x4bc45189138446) (w 0x146412688e10e22 0x492451c72110d6 0x14f4069833f01fe 0x222c2d9851b010e)) (q (w 0xe6c48c40878832 0x22d429f89db11a6 0x3fe28c8721096e 0x49627884af0355) (w 0xa3c15983fd050d 0xd8c1d382e708b6 0x2c408f41ab80b6 0x5a410e80c71232))) (q (q (w 0x4c40d5428783a6 0x1b24143807f0e12 0x1e442df86630d3a 0x211c31b863d0c7e) (w 0x3fc3af81250ee6 0x88c39d81f5010e 0x1eec1158729026a 0x21ac47085191146)) (q (w 0x15d41208251049a 0x1c843bb87590402 0x2e44e240878862 0x140c36385ed0316) (w 0xe42a285cf0386 0x46c1e483c5066e 0x201c30c88690e06 0x192c32680f301ea)))) (q (q (q (w 0x3343d281190c8a 0x1ca448981f504ba 0x1494388812f0456 0x124c21887770eb2) (w 0xcf411b88c88073 0x14f42ac8561067e 0x1eec13084f90b6e 0x145c111813504e2)) (q (w 0x47c41a812681e7 0x14f207ac07f1102 0xeca07fc4f9034a 0x15d42da893111ee) (w 0x49647a891e8237 0x18a4301801d10c5 0x55428e892b0d66 0x17ba00ec16f03ea))) (q (q (w 0x95c31781e100ae 0x166c42c87c7033a 0x23d400e88650306 0x7d40b789891316) (w 0x211a0c5c1551266 0x6960fa801d0f12 0x6ae42083cd1139 0x46e2ac855d0235)) (q (w 0x17020e1c57510bd 0xa0c43d42878282 0xb9e2b184db0776 0x158c2a589931205) (w 0x10742ba86e9108e 0x16e219bc1550f1e 0xcdc120892505ce 0x10742ba844d0166))))) (q (q (q (q (w 0x40c43142e78f1e 0x123c4da83ba8207 0x21ac47089e0866f 0x201c17343a7849a) (w 0xeee0b7884085cf 0x55e0ab828f0901 0xab20ffc86b03fd 0xab620e85750d6a)) (q (w 0xc2c007827b0765 0x158c06080bf0112 0x25c436f846f0f4e 0xf3620e85750282) (w 0x1f6184805f00f9 0x1074226c1410c19 0x107422683cc88b7 0xb9c35b83ba879b))) (q (q (w 0x1edc116872b0e82 0x1206143874a85cf 0x217c240822905cd 0x131a173c4050aea) (w 0x16341df82e70b9a 0x46e2ba841d0236 0x18d404485630559 0x1b92173c41d0aea)) (q (w 0x120620e8575090a 0x692242c30b04fd 0x243a0d2c6bf0c06 0x22d41db80ef073a) (w 0x35c069827a8a07 0x34e45a8503076a 0x3343d086a71045 0x12dc24d40d784ba)))) (q (q (q (w 0x79e0f381968937 0xcee2a785450675 0x1a0a281c16f0755 0x211c26f852903ee) (w 0x7de0ee81d907a6 0x83206bc43d01ad 0x1bea084c10b0212 0x270a1e9c059051e)) (q (w 0xbf410a82750d92 0xce41e9840d07fa 0x13542df8275135a 0x12cc17d43d38f56) (w 0x13560ee86e2887b 0x123c24584770995 0x61c14184db029e 0x77c02d87f10a62))) (q (q (w 0x159424744cb85ba 0x56605c81588a37 0xbea28ec5090c59 0x14a614f806d0982) (w 0x145229fc0c91379 0x1e2c41f45158982 0x153e004827e8a97 0x25fa19bc63b066d)) (q (w 0x176c1e645cd8182 0x584154848e879b 0x1dd400e87328bdb 0x8b4391462d8ee6) (w 0x8b43a0463b8e52 0x1d4a353c75f0d07 0x1caa363c5d10bb2 0x8b43a58749003a)))))))) (q (q (q (q (q (q (q (w 0x1d42316c63b0c5a 0x6ec30d46e58676 0x247c4378863108e 0x1934314860300aa) (w 0x5bc0fa86bf0356 0x1ca43ba87330776 0x6941dd41ab8ee6 0x1d2c3a4872b0ab2)) (q (w 0x6ac11687c90f7e 0x69649985750d4e 0x1dd43bd89f90675 0x1d020d5c6c70ebe) (w 0x1754218874b0dca 0x6ae36381ab0f72 0x6ac31684cf0349 0x6ae1168734834b))) (q (q (w 0x6ee431861b108d 0x10142eac9130ea5 0x1d340c541a5834a 0x1494116874b0e92) (w 0x69426384c90c76 0x10140d284c9114a 0xcea0c5c1a50992 0x197417241a58862)) (q (w 0x1d4c08d874885cb 0x114a08dc5d7050e 0x158c09b82ad05fe 0x1e9c4b8846708de) (w 0xa1e20e857505ce 0xf3414385d30ea5 0x1d4a08dc11b077e 0x8a40c58287844e)))) (q (q (q (w 0x188c230418b8316 0x1c241b1813100b6 0x222c07981d503de 0x21c21881350292) (w 0x55439085750072 0x1d7c3a987290e66 0xe614387730316 0xd844d6810908c1)) (q (w 0x1eac2a540878862 0xac404386950b7e 0x180c4378169094e 0x181c28381550c52) (w 0x166407040f38862 0x1c0c2e587190a86 0x181c28780f30d66 0x3860aa83550862))) (q (q (w 0x18dc079c3d31225 0x199c35086b3010e 0x852084c1550862 0x8843c7873b042e) (w 0x5a402c86970d2a 0x180c4378187010e 0x55407081090c52 0x3863bb87590e66)) (q (w 0x88c4e6853f0e75 0x56410a81f70486 0x180c3c787ab0672 0x1d6435086970d2a) (w 0x1abc07941098eee 0x21c31b863d0cc6 0x1ccc07081550212 0x1dec3b98431050e))))) (q (q (q (q (w 0xe426687290ea6 0xe63af876f0316 0xf4a070c2270bcd 0x18fc33186af0d3a) (w 0x3ce21886370c7a 0x218c350864d1181 0x7d40798087108e 0x179c111873b010f)) (q (w 0x1dec3bb87590ede 0x3843b9873302aa 0x1b1c01c875f0e52 0x206c12c40398072) (w 0x1cf404383f881c3 0x1d443a481550e9a 0x8b439587230e82 0x1d1a043c0390452))) (q (q (w 0x70c04380f3845a 0xe608d818b0072 0x2032043c0df0fb5 0x55414583e30a9a) (w 0x46e1cc83d48213 0xf520a4c51710e1 0x210c1d441598aae 0x70e25c84a28317)) (q (w 0xbfc1bb85230a75 0x5ac08641f7831a 0x180c0ad8206821b 0x11a210ac1f50c9a) (w 0xeca110c441082a 0x11a212cc3b50b9a 0x207a143c4471276 0x5e20b9c25b02e6)))) (q (q (q (w 0xab625284a3009e 0x104c10487cb0b59 0x127a19dc24b0176 0x3f21aac0bb1016) (w 0xf3608e80ab0476 0x6d40d7879d0065 0xbac177827d031e 0x15cc1ea895b0a02)) (q (w 0xf342dc85bb0aa2 0x1d1208ec0ab023a 0xdfc31a858b0afe 0x105c49a42ef8ada) (w 0x4740ca80fc87a7 0x83c129411d8156 0x18d432a823b091a 0x156c17582ed0b72))) (q (q (w 0x4741ec83d70aa2 0x1674181839f103a 0x11ac233837f07a6 0x2c16c411d882e) (w 0x8ec1e680fd07ae 0x16e42a8897a8017 0x9b42dc400b8016 0x1db207ec56d05de)) (q (w 0x11ac2ce80fd023a 0x105c4b3802108ce 0x74114873081fb 0x1ce4393876b09b6) (w 0x894117885f0b6a 0x278c3b687690ada 0x1604073897c823b 0x4741cf881d0016)))))) (q (q (q (q (q (w 0x8409f80fd070e 0x11ac2ce8303060e 0x2e1e9841708ce 0x250c1fa823b0f39) (w 0x3f620b859d0736 0x16e4235826d0e85 0x16743fd85b901fa 0x10fc00583d3082e)) (q (w 0x13e412885ba8017 0x1db401087fa81fb 0x4fe16283d4823b 0x4fa0cac3470a79) (w 0x6dc038413f8886 0x23f2038c24110d6 0x159425641b78886 0xb62107c58107aa))) (q (q (w 0x1c2211dc33d001e 0x18943af877b030a 0x7d40b7821d0c92 0x1ccc39d87b70eea) (w 0x8b411189fb0f62 0x11b411d83d7018e 0x107c20b81410bb6 0x8ee22189fa830b)) (q (w 0x27ea128c22d030a 0x18540384253845a 0x1c4405d812d0412 0x9040fa87770e12) (w 0x1c6499873b0e66 0x1d9412e805b079d 0x1c1c39787370e1a 0x19e4038875d0e4a)))) (q (q (q (w 0x36c10781690096 0xb4423683d70682 0x94c19787b10886 0x176c1fb822d04a2) (w 0x20ca025c1410446 0x26343b087c1029e 0x16c0fa82410eca 0x1f441bd831d0632)) (q (w 0x1c94383872f0e6e 0x22a4111875d0cae 0x504235843f0c1a 0x2ec49740718bb6) (w 0x1f0431289ae825b 0x263410487730c7a 0x9043bd81df0176 0xdec18e831900b6))) (q (q (w 0x1a4c384875f0fa2 0x22a411681f50e52 0x504235843f0c1a 0x88c39d80710bb6) (w 0x12c3998251845a 0x541be804b845a 0x10fc30688a90e26 0x562ed814108d6)) (q (w 0x10fc00a89dd04a1 0x8b40a088a908d6 0x27ea00ac3a30bb6 0x8ec236425186e2) (w 0x8ee2ed822d0282 0xcf41a0820f0309 0x944025814b0616 0x107c1d1822d08ca))))) (q (q (q (q (w 0x5411d8015082e 0x110c4a2804a802b 0x176c20e88770e36 0x269a025c0150282) (w 0x3c009830b04f6 0x52e1be864f0cae 0x1c42e08089070d 0x11ac306843f0296)) (q (w 0x176c00a804b1152 0x1dc200ac2270282 0x32c2f7404b8aa2 0x52e2a8815880e3) (w 0x1a4a00ac22b0029 0x6dc0058785045a 0x562ed8141002a 0xf5c1ed83eb089d))) (q (q (w 0x1bf40be86fe82b3 0x11cc4dc8509039a 0x2294399417d89ba 0x167c12680f8830b) (w 0x6de12486a481f3 0x132a0e6c9370479 0x1b14277420f86ca 0x12c4246422b8c66)) (q (w 0x209c3d689968477 0x16542c985f4847b 0x94e2ee895684a3 0x15bc246893f0bf9) (w 0x194c317426d8976 0x247c46d83ba85d7 0xc2e258847c85df 0x3400380110cd1)))) (q (q (q (w 0xd9627885f08633 0x7d405b80bd0001 0xeee05b89c08003 0x23ea1e6c349024d) (w 0x97448f43cf8262 0xc64116875a87a7 0x1e0068011000e 0x22da006c8e908b1)) (q (w 0xfc24a401184ae 0x1f7c31e403f892e 0x182a1f5c1f50c6e 0x15f4185441784ba) (w 0x119620a846a8617 0x36c40a4469887e 0x128c0e5852088fb 0x1aec1a744958952))) (q (q (w 0x239a1a7c6490c9a 0x8b4334449f8972 0xc0418283090d26 0x15f424f4309800e) (w 0x131e0d187ea893f 0x13262238137046d 0x256a265c44312b5 0x266c42944ef887e)) (q (w 0x58c01282f489f3 0x214c24381af063a 0x178c1c1814285eb 0x140606083b88287) (w 0x14ee25c82c711d9 0x1b7a1aac24b06a9 0xb440a444818902 0x68c0d789a28293))))))) (q (q (q (q (q (q (w 0xc40b341a3831a 0x2482018c3b512d2 0x59c25f829f12fe 0x2262016c031005a) (w 0xa7c4bf403182de 0x2741a1809282cf 0x59e0b38904813b 0x1bb21a1c44912f9)) (q (w 0x149a217c42f06a6 0x1d8c1ed83e5068a 0xf5a1a2c5810732 0x11622a5c3470696) (w 0x16222c9c2e31166 0xf8a2c4c58105a2 0x106c3bf459588e6 0x16560aa85948b33))) (q (q (w 0x16b61b785dd08cd 0x8ee2b784770475 0x14022e5c4490a4d 0x5bc40c45018542) (w 0xfaa2e6c4730e5a 0x7d442385cd051e 0x17362618670851f 0xb6a039c56d00e5)) (q (w 0x10f60018067087a 0x222f3c4fb0fa9 0x14ea2f7c8bb058a 0x70c24a82ff0682) (w 0x14ee15289588387 0x119c073833d07ad 0xab22f8c4430c1a 0x1ae42764607831a)))) (q (q (q (w 0xac423e44ed8c9a 0xd9c41846158b86 0x18b615885c28c47 0x172438184ed0dfd) (w 0x193e4d8878289db 0x622329c1dd0a61 0x62625184a5009e 0x75a251c3771219)) (q (w 0x15aa0ebc1e510d6 0x29405483d907da 0xd14056856a8153 0x2a41db83b907ce) (w 0x11dc2c085770732 0x2b62c081488153 0x149c0a4c4f31395 0x2a600280a883cb))) (q (q (w 0x4821a2c5810235 0x36c4be43e780f6 0x15fc08d43ed8afe 0x6f60de86c28237) (w 0x20aa0ebc5d903ad 0x72c25444a581b6 0x160416584770966 0x243a0e5c51f0a42)) (q (w 0x10b437144a980ce 0x15ae14288908a3f 0xb0a056c4af0159 0xb0e17182e9006e) (w 0xba621a835308b1 0x1f120d8c1b100e9 0xb5449e435384ba 0x195e06088828cab))))) (q (q (q (q (w 0x25743f480a504f9 0x178c2cc40a58236 0x19762b883b28237 0xe6449880a50501) (w 0x2ec4218874814b 0x1a5c3e986a10c06 0x6b60d6832c8ccf 0xd52196c4210b79)) (q (w 0x80c3be4355871a 0x1db2101c7670e66 0x6b233cc7670042 0xca41958325063e) (w 0x2fc0608304864b 0xcae1bb82fa8653 0x13c44e5839706c9 0xdde2ee86f886cb))) (q (q (w 0x1f721cbc2d907b5 0x1a4a0e0c7830382 0x472352c4150836 0x15b442f411d8ada) (w 0x1b0e20e88768d4f 0x10021f6c44907d9 0x15e42f644018ae6 0x3e612f80f88893)) (q (w 0x128a12fc39f09dd 0x174c24044a3897a 0xcb62ba832c8903 0x7fa08ac5d90229) (w 0x133c11541ff8bb2 0x13be26888be8457 0xe9a0dcc1f50371 0x11dc18543a78bb2)))) (q (q (q (w 0x10be159842e8617 0x96213ac2750d99 0x15bc0b242598aee 0xcde2bb833682cb) (w 0x20e1c57d0385 0x134c07040019266 0x83e0bd820e81c3 0x134e2f181411259)) (q (w 0x50426983e50fe5 0x2418445798bc6 0xd4e21b83528bdb 0xf8a362c8af0301) (w 0x60c1f5801b0032 0x7d40b7898910b6 0x258200cc15508e6 0x110423246cd8976))) (q (q (w 0x1b7e261896088cb 0x1252372c0eb08dd 0x9e43f146e985ae 0xe6c20a892084f3) (w 0x1c360b789aa8e0f 0x20da389c5af0ef9 0x7240e782d7009a 0x27b20e4c4d9068e)) (q (w 0x125447382ff0006 0x77c02e42d788ee 0x8d202ec1830302 0x12dc16d423586c2) (w 0x21fc14f82f4868f 0x9ca17ac57708ee 0xebc1d4838f0722 0x1c6612e879e84e7)))))) (q (q (q (q (q (w 0xbf4371861301a1 0x3462a6838f0722 0x55a17ec4310381 0x7b40f341578a92) (w 0x7b62b786cc83cf 0x58a2a6c5730ca1 0xa6c34f81f703f2 0x16920fcc4bd0da6)) (q (w 0xc4620584590622 0x194a309c5d913a5 0x12cc17a44e589ca 0x1ec134812685eb) (w 0x36c1e683c68ca3 0xd244d943c7802a 0xe1419f8236879b 0x17c04d8093063e))) (q (q (w 0x18a4362409380f6 0x16da0b5c16b0c9a 0x2ec4a0431f874e 0x97c265800e870b) (w 0x1e2c31586e2874f 0x18ae05f83088997 0xea2329c0dd0ca9 0x1f2c4c8469f880e)) (q (w 0x7d41aa46c5836e 0x1c6e26d833a8d9b 0x1c862a088b10a71 0x2092160c3150581) (w 0x1dea392c24b0826 0x106c3f74727845a 0x89e11381848e57 0x116027804505e5)))) (q (q (q (w 0x13e25b82cb11d5 0x27620f5c1eb0bcd 0xc0338981068e 0x150214ec29d05fe) (w 0x176425784f103ae 0x8e0118304868f 0xfea2f3c1551079 0xa9426b43fb8816)) (q (w 0x11dc2b7823b0912 0xb5a397c1630962 0x13643e1817905f2 0x15bc2be82ad0616) (w 0x1be42ee84b108ee 0x63429082ac85af 0x1cc6026812689b3 0x8f605785070479))) (q (q (w 0x20e415483271229 0x16c625884770b62 0x1ba2399c4d71341 0x6bc0b182ff0006) (w 0x15f448a823b10a6 0x1ba625884770ade 0x22005c5d30015 0xc8c39942a7854e)) (q (w 0xa8418443239342 0x37407482f70543 0x12e415782cb0742 0x1ce633987228e6f) (w 0x229a39ec5470e91 0x152413c475d827a 0x42614581550212 0x9e628b82d1094d))))) (q (q (q (q (w 0x1ba20e4c1c90929 0xb5c1bb818d0646 0x11dc2b784050426 0x5541f143238962) (w 0x10ac1c946e983ea 0x218c4a384c48727 0x150c2d4442b82aa 0x1d962b887ce8ec3)) (q (w 0x86c10c803b0001 0x1c410d400183ea 0x2dc05e80010cda 0x1a741d783ff05d2) (w 0x1c0432687d30822 0x24cc2e487030dfa 0xa2c2c8840703ea 0xee06e83088003))) (q (q (w 0x21bc02a83bb1399 0x6dc0ed810d113a 0x2f435986290c06 0x13742158483016e) (w 0x55414581f51266 0x6dc0ed871480e3 0x1934301816b10b2 0x24cc43d842b0d66)) (q (w 0x2de0aa81f509ba 0x11f422283c708d5 0xe43a1428b826e 0x1be414587450042) (w 0xa2e3a387b90e9e 0x1d4438284dd0cc1 0x110442a837b06fa 0xeee235846f0c1a)))) (q (q (q (w 0x5543f181b70e29 0x16fc11c88a503ea 0x221c33f86750c06 0x1d0443e83bb07ee) (w 0x4dc3a684051266 0x8e61c686f90e92 0x253c31f847b1211 0x92c05d833b108e)) (q (w 0x11044fb43bb87ee 0x7d41dd846b08de 0xe3411c8787114a 0x1d242c88137080a) (w 0x19cc3a842398df2 0x15c41148253030a 0x1be43a482390e86 0xa1c26c42398e46))) (q (q (w 0x12c42d88a030e5e 0x15f4339874908ee 0x80409b84050426 0xa1e2ee87510e46) (w 0x12c439986870c0d 0x92c2a3874908ee 0x105420d88550992 0x1014109857d050e)) (q (w 0x15c42ee87510e46 0xbd439e42878402 0x106c42a82c70496 0x8043a88723082a) (w 0x21fc339874885eb 0x80414382f5005a 0x17743a88723114a 0x19041e581c2805b)))))))))) (q (q (q (q (q (w 0xa4431784710a7e 0x9242df86db0526 0x11e42a383a5016e 0x12e41c685911266) (w 0x10f205bc40503ea 0x8ec0b1849f05fe 0x200c39983750536 0x15bc23b82d7031a)) (q (w 0x8a40c280b70e92 0x1d3420282130972 0x1d0c3a887450e46 0x70e1148322816f) (w 0x1d040e1878d0e91 0xb43a1838d016e 0x1d1411c85dd0ea2 0xa9c48a402d8b22))) (q (q (w 0x1d4403883f10e92 0x94c3a1874110aa 0xb2c16a82d10cd2 0x111445285570732) (w 0x1f941f6847d008e 0x4dc14585af005a 0x1c8c3a687470e16 0x15f412b825b04ba)) (q (w 0x8b41178255080a 0x12e42588038805b 0x1c60b68714808f 0x2420f863508cd) (w 0xf5c1ec82d10ac6 0xb9c23740b78ec6 0xec3b141c3883a 0x8b411787388077)))) (q (q (q (w 0xab40c685048473 0x76c03841898312 0x1f1c4328863036e 0x7d4499864d0c06) (w 0xd543a2407182aa 0x1e4410d80c707b2 0x10a412588470c6e 0x141c03887030b9e)) (q (w 0x15542ab87430312 0x12d42ee82530f92 0x15f423c82390ea2 0x168c3a6802d0426) (w 0x8bc391840503ea 0x2682038c22d01e6 0xe8c16b818d0e36 0x7d410085a30426))) (q (q (w 0x12c423b856f080a 0x5a428387f48313 0x1cbc0c6830b055a 0xddc0c487430b62) (w 0x1c43a484770962 0xb420282130afa 0x3cc11782010b46 0x1c64528591045a)) (q (w 0x86c063873f016d 0x18dc2a187910f56 0x1d1443183e30016 0x15f4010887d0176) (w 0x7d4353874f0ada 0x101437c874902aa 0x120407581c2816f 0x62405b87428313))))) (w 0x1d3c35386f9114a 0x1c8c03887550bc2 0x8b418c802d01e6 0x2d845e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,170159462495596785519576791298441411485749),(3,163),(4,119860593524869),(5,1139547610023682263),(6,29319919527918515213860884),(7,119860593524871),(8,210014103363639),(9,119860593524883),(10,139103322169537),(12,3800484175735572308009),(14,3984960646211910934569),(16,16979255381),(17,7637681711578803675270),(21,98967322140813),(22,16711999584),(23,125359158239381),(24,11437445226701668032534),(26,10920657160113913782279),(28,9335079439123485098071),(29,8523395679379461914756),(30,74357793388417197140197542),(31,886463599641378489965073776712),(32,67103094448298091678449812),(33,122060220211335),(34,936859236566360199),(35,76473745618639723722768471),(37,1153060609405583580),(39,8892371093253386739845),(46,6003873038891950498664461168066564),(50,7859249834636969386117),(57,16980549732),(59,47522051017481406482645614443572109316),(62,4442283510990026350577335271522436),(67,1040449725517078711),(68,1153060607123661005),(71,673463562138358129496892252168),(72,1153045214564843713),(73,594278926082371302175202746503),(76,62871669684270893737582734),(78,7637744768020833730696),(79,886396201694690895436865437737),(80,4612122915425703501879),(81,279807093454708266414415355952),(82,9187478468785342161058),(84,69823915677937124003561619),(86,1085494519158989007),(87,9187550532977523703905),(88,14161494171),(98,116560313360519),(104,421967748997405545638711451154051078914078),(105,604181237950562666751932489876),(107,5838921759),(108,14020088513050473570349),(112,7748761916058790362494394700169247),(113,999917328669073543),(121,16711942240),(122,37222724788103240020365959704943403144),(123,262466865186185465618499887131),(124,9334921798841399500947),(126,9445872508950931841197),(127,77380587593335930254500013),(129,93091014627378053465317403),(132,3726625148993387438100),(134,2150098843603716459575852614696964),(137,1013430327111630998),(138,76473450452703651844030626),(140,232751467765222564116929134614),(141,8892344070555909496992),(142,16980549846),(146,3800484176835083935785),(150,1387155418501275701),(156,77380144655278989489987729),(157,9335169514964389724190),(159,9076811512392852299977),(161,1085491220019945617),(162,51509734935509093791522631834990166022),(163,218259904036963),(164,9003096602489420095684),(165,134705074331846),(166,124804368744580),(171,13134536689678197006341),(172,74357203016031898994720918),(173,421967749017621098016838501415330152333316),(177,810742502202318980),(178,42041886295825899222089921275677278376),(179,574473397090807682966138028164),(181,15975128093302922223652),(185,4501501006575768625199),(186,42540427911505465924779328036943560866),(187,8781695141206178521223),(188,819750800968704134),(190,4612194981816908365865),(191,963883583378350223),(194,1474612),(196,633901773859764864021004198088),(197,102770058275970783923052564),(200,105565801316527),(201,26296424243129542303277076),(202,77380144848943670346965168),(203,102266259734690),(204,13577312605488510509093),(209,9445818460808271995045),(210,508963389251969097),(212,42540427918928269018182463084981125265),(213,16711598134),(214,40546241087151246336802813209816236200),(216,112162870763652),(217,633901773896676362166604251298),(219,11363757328498919055401),(220,886454532439467932373360123908),(221,6247244631740855145399419461246982),(222,108210298300759652438523911),(223,1720442132025958439),(224,210015110283311),(225,633901773527669425848630968480),(226,1661854653530554376),(227,12986944728738600427593),(228,2743318370206903212432837801457616807915683999),(229,8855513641600037798089),(230,9445746380669547929746),(235,9335137994714264248482),(240,33853833920188962826453008),(241,77380144655278989490118816),(242,604187585475324561788092661965),(243,1085469776657268881),(244,869296994543485073),(245,77380144830927622167339181),(246,1121528813736173783),(249,1098996520874180756),(251,72846340956972236735357093),(252,72846267165503337654722740),(253,15827698258648691277843),(255,76473561187221734990135458),(257,1135043459767762994),(258,227796987340496953565547495436),(263,500950148459655934462586937367972863614993),(266,589386673542727774707744133008072867201028),(271,8389304373),(272,8302021238599640678559),(275,1581108),(277,37480722248663321169739820),(281,62871780364728738858016904),(282,279804977834532950761729048649),(283,999912927468445831),(286,616564265785070669687482409013),(287,75565944255605904046964895),(295,1085494517682479270),(296,37783470270965980770877486),(300,70126147137343280272277672),(303,1108009218089869447),(305,591805161882311353947127013526),(310,616566985794377865346520776836),(313,841831266642862133021270769670),(314,119998505593084561550655492),(316,8892375605649576943782),(317,887298196832829572),(318,896305396087570564),(319,950348591616016516),(320,1121517267924459668),(327,255046176163273525740431646761),(330,3894579199952354384785765004812320),(331,626467786025566774630070681732),(334,8892344071105665376389),(336,959377234770149510),(341,136352931922057),(343,1040449725718405270),(351,15054263590886797008958),(352,33853944789817235360546820),(353,812187196989031197201966637124),(361,122060220784775),(364,1035941177416278150),(365,1035945575865442438),(367,31133566480215799031472159),(368,15237433991081509568534),(370,1855523183349235720),(372,1585320401323024457),(373,1472735356159115308),(375,255046176679795871702692831273),(380,1044949476249747591),(382,1720443783642538031),(384,923326993851793540),(386,932334193106534532),(388,9798992004),(392,114860939934234693262360653),(396,1573027),(399,42540427933790804815619321815931297954),(402,73752924623204366440267917),(404,959380530956247174),(405,8892375591354986168456),(406,9335178530960543686844),(408,20771479608898944531284343423091736617),(409,66800826099900788803485832),(411,39216871107069651019518920144669016232),(412,1860048774350102601),(413,4612235516961259692082),(417,1108005919286091926),(418,1040453574143418566),(419,76473450461726245268234402),(423,1400681613432176678),(425,4058720589364112654367),(429,65804249997893968256935446047940362281),(434,626471413245770012429454573768),(450,1387177410411552821),(457,1540284404982276118),(459,609136020496080757307890385030),(464,127008023060627),(467,9076811512392852275335),(469,1860048775423967270),(474,120960574849172),(478,9445872506202152935572),(480,37728467782934947970384270282890716708979863601156),(481,8376912495708016590183997720674308),(486,126457260597391),(487,1585320401457192977),(489,11437445226701668032543),(491,122060220711062),(494,1013428127551529110),(495,9076798003793328914582),(497,30528992813381748808515604),(499,67101286662872519467475079),(501,93393320049403090404974596),(502,136903896260767),(505,16711843924),(508,16711680054),(509,309518561313305554164122075180),(512,9335097462319832735945),(514,2039862),(523,34155954856761063452778527),(535,3579060206902842753046),(540,188022595969046),(542,567041223198826935265332330629),(548,8707894651364685815941),(550,1153045214430617793),(552,68725315903541),(557,9445872500154369171649),(558,4501501003276764282912),(562,9445746396066267529375),(564,9445746396066402181280),(570,222108194734179),(576,9335174029560744943764),(578,65894242622850078675615876),(581,1062977070777794724),(584,1823994134176776196),(586,74357793388417197140459718),(589,9445818460256972906672),(590,1720442135448969310),(592,4612194981814827728934),(593,9445818459157327061168),(594,968384431474770065),(595,1071984270166769830),(596,950370033166598281),(597,76473745654667421699965096),(610,13134644792563807584292),(611,9003042556542897758381),(612,123708950962311),(613,63472928973486646975964029054664237100),(617,1085491220154228929),(618,18777495598732707710884519303411277865),(619,1135039063399170220),(626,13577366650331427348521),(627,106389641527145023242772501),(628,61147003104704680988997221355635703874),(629,277331515939669825596911108140),(630,4501501006573151379494),(631,33854018585804027250196524),(636,623995533130310267332200112324),(640,1098995421161267333),(641,15237519568273140015145),(645,13208377720165357772847),(648,1720442134777831503),(649,549495783079452719),(650,8449626716386238996644),(653,9003074083390563582116),(654,1720437186975457367),(655,2150175607069564678944540447924268),(656,131957436039342),(657,131407076245678),(659,1031444175731146949),(660,1031441426616492201),(669,1031448024021835924),(671,14647106643980540108804),(675,4612194980714644938793),(677,131406069620886),(678,9335178527112722612397),(679,65894242622850079749456006),(691,1153060608063275196),(693,12544222866021097775177),(700,1085491219952902337),(701,117112082825397),(705,1819512527668027438),(707,132506789404744),(708,1040455223410835663),(709,1153058410315161801),(711,9076883578784056991945),(713,7140220334136456463097944043233348),(714,31133566403653505653219348),(716,9445818456958840709280),(717,1396163716931960851),(720,1108009218089869510),(725,1711436585126035516),(726,9187564039927511089359),(727,16913473660),(733,1153060608667254972),(735,3383639),(736,1139543211977121952),(737,13208364209364596613161),(741,69219231389185426411004063),(742,1139547611097391305),(746,2031670),(751,1157563659411398780),(752,141303955292256),(755,4612140935319623450665),(756,122060220711071),(757,1071984270166769703),(758,981897982155833478),(759,8043748802220925706402),(760,1153045214430683343),(761,279808000481105357465559973932),(762,309519165997544756919495245870),(763,2039915),(764,210013029621815),(765,15385147558008749203476),(766,9187541525778134745284),(767,31133308234815862091358230),(768,108203030283588564769234985),(769,3547445),(770,136353803935839),(772,3514641),(773,34155954856764911877791785),(774,1153045214430617760),(775,14942340130748496445506),(776,13577312588992682000429),(777,626470504780333200254396809376),(778,886433078138501684234761461801),(779,3547421),(780,3514655),(781,32038969464754120205443078),(782,1337629569381580838),(785,12987016787982040137745),(786,3481897),(788,3547433),(789,117107988676740),(790,13208765033581937877033),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(796,29319919527918515348176916),(797,1376296),(801,99136086609449551411879943),(803,3137847),(806,3547447),(807,4612109404625277739030),(808,636368282696837949030854172807),(809,127008023134343),(810,1040449725516660871),(811,1098995421160743045),(812,3318087),(813,1472713363241877508),(814,1121517267790217412),(817,3481929),(818,67103020796430335752716433),(819,1589824000480477237),(820,105562915258500),(821,2271904730338006202848682145497134),(823,9445872508950864896200),(824,1139547611097530583),(825,563012082606710825),(827,15385147560759206117436),(828,139104865665236),(830,4612122897831369687071),(832,32039670540121858879045636),(833,16711745608),(834,124825391327875845084078121),(835,40878608940755437874414784485063458950),(836,34156213174254881468891184),(838,15385039458423552778281),(839,1085494518890438791),(840,76472860084835697019748486),(841,136354073264332),(846,3514721),(847,12544348973407935283220),(849,14094443002827449352254),(850,1117016417478811854),(851,139104932995303),(853,4612122915425703395350),(854,3449189),(855,3481957),(856,1603389776018030628),(858,1098999269653364869),(860,3449191),(861,3481959),(864,1071983720276877513),(865,1139534415615606868),(866,37783433282871452972195881),(867,17249050865),(868,1540282755446136851),(869,562997785868541983),(870,562997787881824309),(873,1085493418036633764),(874,3481969),(875,9445872513900143747260),(878,633901773896676373164203933900),(879,9187577559522687508681),(880,262470492037476332793191841836),(881,262470492037476332793527459884),(882,1153045214430625941),(883,6493974569610130817105),(884,30528992813382848521510932),(886,29319919505397767626555414),(887,851279296895164548),(892,140754200355045),(893,12101573072442572177416),(899,1031448024424554697),(902,33249260523575288963399721),(903,1657386792527913008),(905,2064508),(907,13208377720165559099433),(908,14094708639879320035350),(910,13208364209366676987945),(911,13577312605487772540976),(912,633898146602654646517913485486),(914,1391681012522197045),(915,16107708528),(917,1013427027905683604),(918,13134545706772720951337),(920,67102725648525156399825031),(923,1121523315238412489),(939,13208332681418425950249),(941,136349240836228),(942,7674714809115379597445),(944,1711436584522055740),(945,8523395679379461947524),(946,1121517267924459716),(956,1612356293946564646),(960,12101573072442572193800),(962,9445872500153832251552),(964,9445872513900344090685),(967,3416421),(968,3383607),(969,1720443783642275871),(970,3416445),(971,14056855885013754445856),(972,1720443784716410942),(973,7674777890300112208007),(977,1540282755446104086),(978,11437373172956055117855),(980,9445818456959444705440),(981,3383679),(983,563003286044000309),(984,9445818456958974943392),(985,9002970490153102114949),(986,4612194984565821636688),(987,40),(989,869299742987010207),(990,9076843046387410083975),(991,2039848),(995,1396146124611772457),(996,1153058410315186389),(998,15348127970173423058976),(1000,9445872500153832145056),(1001,3416405),(1003,73753182891143743537709225),(1004,15827743316089871400992),(1005,1040449725517078678),(1008,1117016417612955807),(1010,1108009217821393055),(1011,14094852763866106617878),(1012,1121518367436087446),(1014,9003024534998502449353),(1017,9445818456959310438560),(1019,1116971880008785961),(1020,9445872508951536042172),(1021,16980549716),(1022,633901773675279406685503455420),(1023,2031799),(1024,1139527817807634633),(1026,75264155684704446714396840),(1027,3416373),(1028,9445872508950931939516),(1031,29319845709414273399390228),(1032,3514709),(1033,1153060607592603709),(1035,3383655),(1040,1860047126156558406),(1041,14094852755069543628822),(1043,208915598680117),(1044,8560329696077853819015),(1045,905310946343420049),(1046,16711860310),(1047,3023159),(1051,554661822473859659052858130574),(1053,4612235510911798231076),(1054,563003283292438564),(1058,4612181471017757761609),(1059,11363649245956354228265),(1060,3449161),(1061,29319919527915765965029384),(1062,4501428926438655279142),(1063,1117015317564457119),(1064,1711436584052219964),(1065,623995533130310267332200071364),(1066,119860593524928),(1067,1661854653530554404),(1068,11437373169107428777991),(1069,1387141674270367780),(1070,2793801),(1072,633901773675297423283573186764),(1073,11363649242107862130708),(1074,1396149973036736550),(1075,11363649243207575085076),(1077,1139516821281816738),(1078,8560226109437798129797),(1079,10920927384338698674214),(1081,1711436585461653596),(1082,1531277205324841013),(1084,4612122897831168360479),(1085,13134568224770857803817),(1086,1026930679088848965),(1088,512564606734553706001419346056),(1090,1585329197751713809),(1091,12544240884268099321929),(1092,34156213124709237045723168),(1093,1139547059999383758),(1094,1080969473349263401),(1095,9261364533069014925476),(1097,1589822349669490710),(1098,9335183041157240832201),(1099,11364311342172256772116),(1101,240188780772685948737334542358),(1103,15790975927630359339028),(1104,1031445275242299525),(1106,2039860),(1109,968387732626989206),(1110,9150553446643297149060),(1114,120960574890117),(1116,76171329655755785862004884),(1118,2271899778577775274351287710793772),(1121,11363649245956488470569),(1122,129660762420795607546511374),(1123,3467903368067434568561540783340409361973633046),(1125,10920927384338698674184),(1126,945861454206631246657212915806),(1127,15348154993968733937705),(1128,8892371093253386739848),(1129,1117025213370474697),(1130,138553499295951),(1131,51177428023221085646273462404129300486),(1132,604183655986723406334272274580),(1133,2941239),(1134,14942340134597927993410),(1135,1004420928095387807),(1136,1085473625552068770),(1137,13614134027244725207072),(1138,8560221605838304977032),(1141,1044949476249747589),(1143,29319919527918515347783700),(1144,7674750867053080666247),(1145,923348437818286213),(1146,11474338740137988890665),(1148,1117012568382750917),(1151,77380144857966263838302384),(1152,1121513419298078868),(1153,76473782561672966145056988),(1154,1031441426750709908),(1155,9445872513900143747292),(1157,1035941177416278153),(1160,609136020496080754009288392838),(1161,16644579382),(1163,1108003720128938134),(1165,12618036868861838041110),(1166,1121527164602982497),(1167,11437445230550093045801),(1168,1031445275242807497),(1169,1855527031841275912),(1171,169),(1172,12544240884268099248148),(1175,1387141674270367764),(1176,1121517267790217349),(1177,67),(1185,1139534415078768788),(1188,1108003719927685270),(1190,1855516035382657044),(1191,36875853429412795251048468),(1192,1153058410180960457),(1193,1098995421161300116),(1197,1108007568553951367),(1199,64080189603446211696722052),(1201,1098998719897100436),(1202,8560329692229227577479),(1204,1031445275242733716),(1205,1031445275242733749),(1206,125908377215123),(1209,75264155698215245596508328),(1210,8560329696078257004680),(1211,7933032307332180639879),(1214,1108007568822427798),(1215,70126147096801536703266948),(1217,7464553207370559846349260808912944),(1218,9335137994716412084412),(1220,10957829906074121445417),(1221,3800484172986658979881),(1222,30527590802285351592599560),(1223,1013429776953188487),(1226,1026932878649893001),(1230,1585320401323090000),(1231,2941237),(1232,604186074354943536044875022504),(1236,107598198429891477224464425),(1238,12987016787981905879113),(1244,1720443784716410974),(1247,8191250673024489439367),(1250,1387137825308483604),(1252,59847953106111429574983815),(1259,99136086609449548123275269),(1261,136350113390724),(1265,9335178533710396661980),(1268,9150657044827889516646),(1272,1008928926910283980),(1273,70126184003803232857030790),(1274,68725181440053),(1278,1117024113858846924),(1281,105563787812996),(1284,31133566480215799031472148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2589268,get4 s2589268 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2589268 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c097825d1135 0x194c13d40718852 0xa043b28931017e 0x1eac46640b78732) (w 0xf8c31b854308e2 0xedc14180b310c6 0x55420281f50cba 0x12541a082f883b7)) (q (w 0xe740578669059e 0x229211cc57d0aca 0x10c445a823903b6 0x2dc3a28039008e) (w 0x1d242b68319005a 0xbda023c22f0e46 0xb2c23880e90d62 0x1d0425c88050fb6))) (q (q (w 0x18fc35788111252 0x55405d88630c7a 0x1c8c202821303ea 0xb42048749045e) (w 0x31c06d807083b7 0x76c452407187aa 0x164a0edc0210e8a 0x1c2c331869701b6)) (q (w 0x221c21b867b0fa6 0x1d0443e8361046a 0x76c1c58565100a 0xb420282130812) (w 0x1d1411787510e92 0x11c3a181db8042 0x21640dd40478eaa 0x24cc326860302d6)))) (q (q (q (w 0x23920ddc15503ea 0x1a84311870500d6 0x1d1416384310376 0x1064210873710aa) (w 0x8a40c281db0e86 0x1d243a6802d0972 0x101411787230ea2 0x1c44a4423587ee)) (q (w 0x21543a2839905a2 0x1d0c20c84210072 0x8bc202857d03b6 0x8d43a0836107ee) (w 0x1d540238751005a 0x4ac0998294808f 0x1c413181c880e3 0xa5c38582831406))) (q (q (w 0x1a1c1b0800301ae 0x10c43a181650e82 0x84c2be87450042 0x8bc3918455080a) (w 0x247425884770ea2 0x13f44d04071805a 0x152c2908855031a 0x5962b683ed01b6)) (q (w 0x594385812f06a5 0x1c44b9874106c2 0x12c448e82290a0e 0x84c3aa804708ee) (w 0x1d44016822f080a 0x5540fa883c808f 0x8a40c286f90e92 0x1c8c22a85a30bca))))) (q (q (q (q (w 0x10140168047045e 0xec06a8762808f 0x1c641e87548077 0x8a40c284ab03ea) (w 0x5242448321029e 0x10142b7847709e6 0x11c25a802d045e 0x55435380708293)) (q (w 0x1c8c016840503ea 0x5243a48047045e 0x179c3a44071914a 0x8f4016414988ee) (w 0x61435387550e8a 0x52402384b50452 0xb435387550e46 0x11c114818503ea))) (q (q (w 0x17aa0b2c405045e 0x1c2c46888790a6a 0x25441ed88df01d2 0xb2c2aa856507aa) (w 0xb4109857d100a 0x7d4353875500e2 0x12d40b28229030a 0x3a6202822f008e)) (q (w 0x6140fa81490e45 0x1d54202822f0452 0x526023802d0d4e 0xc442d282e91179) (w 0x2dc3a184070002 0x6dc06383d907ca 0x180c3ca869d0436 0x1c0c37e87010c9a)))) (q (q (q (w 0x1c2c3c9843704ba 0x21541f083ed073e 0x52405785070a2e 0x7d42c880e90e82) (w 0x8a435381850eaa 0x12d40388165077e 0x1c8c3a680470a4a 0x1014499857d0632)) (q (w 0x22aa000c02d045e 0x8b4000402d81b6 0x11e3de88288003 0x153a038c0c71125) (w 0x2be1ba8369131e 0x1d205bc0090909 0x1d604d8095034e 0x3a6009800f0bd9))) (q (q (w 0x17d205bc00f016d 0x108407441498a1a 0xdd407441658832 0x21ec1878530834f) (w 0x248440086dc8393 0x27cc001816683b7 0x448084a90452 0x59e4b6829f097e)) (q (w 0xeca109c57f0b41 0x26fc16d42298a4e 0x15fc1cc813e846b 0x106418188608473) (w 0x8f62a2845c8477 0x25da129c2c50059 0x66423f4263858a 0xa7c12c419989c2)))))) (q (q (q (q (q (w 0xa1e22185ac84b3 0x792145c553111d 0x176407e41e58aee 0xa4606e82ae81fb) (w 0x612061c0c30309 0x5840c242118422 0x8c6100823082c3 0x6120b1c20102c5)) (q (w 0x25ac0c242938af6 0xa5e100897e852b 0x642062c2010189 0x80419b41918402) (w 0x6162248184854f 0x1bba136c20104d9 0x80401542ad8402 0x80e10082028057))) (q (q (w 0x6b2157c2010649 0x8040fc41ad8402 0x806100825883f3 0xfe2398509007d) (w 0x966284861d0305 0x183216ac2570289 0x183407442d7884e 0x69a173c5db0fa2)) (q (w 0x15dc11441a786d2 0x10c41d542f58732 0xc3e28186948617 0xc661f2831b0d25) (w 0xc8e2078797104d 0x159406082ad091d 0x2282156c3b3076a 0x15c436f43258182)))) (q (q (q (w 0xb344788916866f 0x2fc003830086a7 0x1fb42a88353116a 0x1cac1ba82990732) (w 0xf74089800e8603 0xe9c1844113859a 0x2fc45a83010732 0x9ec06e811286a7)) (q (w 0x1c1a985510766 0xc041cc88b5017e 0xe9c15083b48227 0xe6408983b70aa2) (w 0x2ac1fa427b8602 0x9ec009843f12fa 0xedc2a88553027e 0x2ae1cc83010226))) (q (q (w 0x105400980d507b9 0xbaa009c0ab0836 0x1b5401f80110332 0x1bcc40b87ab0d5a) (w 0x21cc0b986eb0de2 0xfe2c8850908e6 0x241417980430651 0x1df401f8773053e)) (q (w 0xefc3bb873b0ef6 0xcbc003839905ba 0xbcc0218022807f 0x1c9c3a840238762) (w 0x161401f87748087 0x8e42218589027e 0x1c07481a70bde 0x105420e83f70732))))) (q (q (q (q (w 0xc1201fc0ab0836 0x52c1cc80230f66 0x110c1698007058a 0xfc1bf80130156) (w 0x2ac01f83370d4a 0x8e1f987668027 0x114401fc0210e25 0x201c3e9818a8157)) (q (w 0xbfc18382d68227 0xebc18a80d0827f 0x6c39640d18752 0x20b43b6401b8306) (w 0x13b435d87788297 0x7c0dc41738c92 0x62e0fa88630e5a 0x5ce0b78173123d))) (q (q (w 0xca0ccc5b309ad 0xce0af848f036a 0x1c243be81df0661 0x1ddc3b687750e76) (w 0x123c015875d02bf 0x1594019893309ae 0x172015c3990aee 0x187c2cd885902b6)) (q (w 0xc2c1a7825b04ae 0x5bc0fa843102e6 0x1dd439d876f0a12 0xac34887770eda) (w 0xac416e863b0e4e 0xca413e8399002e 0xbfc17983490592 0xbec25f84bd0966)))) (q (q (q (w 0xa7c4b684a90a52 0xbec25f8231000e 0x25b42548529053e 0x12fc3a9402b800e) (w 0x25b4254829f05f6 0xae0158223000e 0x5840c281990421 0x9f44b480330056)) (q (w 0x15dc17f82c90652 0x12f417985650ad2 0x25b400384a905f6 0x89c3a9402b853e) (w 0x12a414f82fb097e 0x18ea019c96d000e 0x1ffc1cc893302be 0x58c26380970086))) (q (q (w 0x12fc2108327091e 0x12421e82b1097a 0xbec259839905b6 0x1c254829f05e6) (w 0x2dc2bb8033055e 0x15944b6839b0056 0x88c0af40978a52 0x2564998141012a)) (q (w 0x180c0afc223112d 0x1dbc20785ab0dee 0x1d4c3be824b012a 0x136c27e80430e52) (w 0x25c4b481ad0166 0xb6c0248033055e 0x12cc158802b016e 0xbec17984bf097a))))))) (q (q (q (q (q (q (w 0x159414f85770a52 0x1c25483990736 0x150c3ab402b92da 0x7d42fd883b0d6e) (w 0x1ffc207824b0e76 0x1ed426d848f029e 0x1dbc3ba877b081e 0x12fc25e87290efa)) (q (w 0x15dc05980c1052e 0x2bc1a88565053e 0x25b41cd80070056 0x25618d84248067) (w 0x4bc21987d9113d 0x103c12589db0e22 0x150c2858250812f 0x7d42fd883b0d6e))) (q (q (w 0x88c207824b0e76 0x136c15e848f029e 0x1dd43da80330ea6 0x1dbc3bd840f0966) (w 0x80425f84bd0efa 0x1594499829f0aee 0x2cc1cc814b06a2 0xac057809512d2)) (q (w 0xce003896d0736 0x574469831d09ad 0x15dc28a822f0fae 0xac1cd8565053e) (w 0xcf400440338066 0x92c20785fa8013 0xc7419e80b682bb 0x15dc26087d705ee)))) (q (q (q (w 0x12a41cd8565053e 0x586015896d000e 0xbdc14b84010011 0xab419640098aca) (w 0x15dc05b8165063a 0x16f20c2c39b0ac6 0x14ba0ccc577055a 0x77c284843111c6)) (q (w 0x1dec3ba87090262 0x6b60a587290ede 0x158c0cc820187ee 0x5bc2ea41998732) (w 0x77c29886cf0616 0x1dbc3bd87750e12 0x66426d814b0e52 0x12f4259818506da))) (q (q (w 0xa7c0198009097e 0x2bc1a884a90732 0x25b41cd80070056 0xd44100400982c2) (w 0xdb419e82f70966 0xc6c0b380b706d6 0x58400482950186 0xe64254802b015e)) (q (w 0x25b414f80070736 0x263c3cd80e88013 0x248414f87070836 0x14044b6830900c2) (w 0xcca015c5770012 0x2592019c2f30092 0xf9404a40af8966 0x98c1eb82f302ca))))) (q (q (q (q (w 0x25603080dd059a 0x57409784330f99 0x30e3b7877d0e22 0x1d2c3a3815d119d) (w 0x89439187350eaa 0x3ac09080c3045a 0xfa4238814b0166 0x594074885307ca)) (q (w 0xbb419e804d0092 0xfdc48282930562 0xac04a8061015e 0x15dc280896d0612) (w 0xc6c1a88927053e 0x30a026c0091242 0x25c3a9813d07ce 0x3a418c877d07d2))) (q (q (w 0xd441fb81650712 0x6b204bc76f0636 0xbdc25f809706da 0x2cc1498351009a) (w 0x18405783f7120a 0xc2401580950296 0x24842bb850112da 0x136493829f0012)) (q (w 0x1a5c1b3813108c5 0x4d4019815d0e12 0x25e03083f70166 0x10cc09783230ef9) (w 0xca090c76f0e22 0x4841b38709027a 0x5943be8753012e 0x12fc164876f0ef6)))) (q (q (q (w 0x52c02682fb05e6 0xc24030802b012a 0x140414f829312da 0x2449089050aee) (w 0xbc4030827c8067 0x1b4136404d85f6 0x9f43ad814d05ee 0xa7c149896d000e)) (q (w 0x12f42bb80090a02 0x5bc33e406d8066 0x1c2c3aa874b0e8e 0x3ac11a87230e6a) (w 0xa4c1168225045e 0xf94057837f120a 0xc6c007841907d2 0x15dc280804d06d6))) (q (q (w 0x24490800712da 0x12f403082f7059a 0x30a04ac29f0066 0x52c05980eb046a) (w 0xfa420c82cd012a 0x3c05782f707ca 0x2414149806d00c2 0x248418d835107ee)) (q (w 0x12f4026836b06fe 0x25b42bb80090a02 0x260198007053e 0xce1ce839b016d) (w 0x1360b4816f13d1 0x1eac2df84310fcd 0x84c12f82d880db 0xd6417140958afe)))))) (q (q (q (q (q (w 0xc1c04a4097850a 0x2f432d40958002 0x1bec1618391006e 0xa142b58097075e) (w 0x214028403786c2 0x25e20f8808810b 0x11342e0823b01d1 0x5043c2841d0012)) (q (w 0x840a540af8bb6 0x2dc0578022816f 0x2be00a80b70ff6 0x30e3af891b0ed9) (w 0x19e2090c5db08b5 0x4840a6c015045a 0x8e01080228243 0x158c2ce8527054d))) (q (q (w 0x13c44c289e30ac2 0x8436180230072 0x249c09080af0296 0x5762e086788047) (w 0x8a0b0c43f0d25 0x16741734023802a 0x5042ed811d0b72 0x5405b86c3002a)) (q (w 0x2fc03e411d8242 0x3a401981e91286 0xc9404483870362 0x21ac0a681c308de) (w 0x2dc361811d049a 0x8c00380150282 0x89c05785db0242 0xce09980928047)))) (q (q (q (w 0xe6034806b0071 0x1e443d581bf10c9 0x28401f406984b6 0xc1c181838680fb) (w 0xbfc18384228127 0x2be11e88ee8143 0x38205bc1330cc9 0x236c3ab411d84ba)) (q (w 0x35406e875a8243 0x53621b832281ab 0x1aa405e88170371 0x2f64d48a091312) (w 0x14f20b3c5030c6d 0x1b1c337418589ea 0x108420c800e8333 0x334462864a801f))) (q (q (w 0x16e20d6c4330f4a 0x1ed20d8c88b112a 0x25a0dcc4e30816 0x7f407c40978bae) (w 0x38e22580e281f3 0x4520dfc33f0631 0x1c1a34115800e 0x79617f81e48387)) (q (w 0xd920fec5750475 0x1c01d42018ae6 0x84626784ea8077 0x522117c4d10cd5) (w 0x176418f41498a1e 0x57e116815e846b 0x7220adc15302b5 0x9dc26541c989be))))) (q (q (q (q (w 0x5e60bd81788473 0x7c20b1c17b02c5 0x5ec26641f182f6 0x1be0bd806e8477) (w 0x83a0bdc17b0461 0x6bc0b1420f8a4a 0x1efc2b785fd091a 0x243a141af914a)) (q (w 0x1d02118c7490e82 0x8b43aa87450b9a 0x8b43a5423d8086 0x1b1c3fc424d8002) (w 0x218c098808e84a3 0x188431388070c12 0x7d40ef88cb131a 0x582047c36300b6))) (q (q (w 0x23ac18441618886 0x11dc0e58341008e 0xb2c2c086c10966 0x1bdc3b08756808f) (w 0x72e31b8603102e 0x7ca12fc911122d 0x2dc03742638552 0xf34093426d8cae)) (q (w 0x12a13dc3d704ef 0xe644ad82d3001e 0x113c1a588fe84fb 0x9f627881d704fa) (w 0x58a090c121123d 0x12f419541f783ee 0xe8402342938536 0x97e1cc825e808f)))) (q (q (q (w 0x16da079c0f30edd 0xa56299851910d6 0x8020cac33d0329 0x13c40ba87f9022a) (w 0x14f20bac1d7095e 0x3fe29180ff03e2 0x14f20f8c0230e85 0x3a2100c37b09f6)) (q (w 0x105407442978b32 0x2442cc846b06de 0x11a414b40918282 0x111c07442978f62) (w 0x66c308429f88ca 0x1e54428869e8337 0x1b9a150c4070fa6 0xa9e296852b03aa))) (q (q (w 0xb02156c2bb0c85 0xa8433b85ab003e 0x6da00fc4070f2a 0x8442d242a183ea) (w 0xf3439882d8855f 0x98e2bb82628577 0x60a15ec0c10611 0x84202ac05502e2)) (q (w 0x1c7a0b8c1b7108e 0xc220dbc50f03b2 0x8461cc80bf0ca6 0x2b605681e50d25) (w 0x1cd20f2c44b0b95 0xa0414180b30dd2 0x3a2160c4730eca 0x802162c37106fa)))))))) (q (q (q (q (q (q (q (w 0x167c0cb852303ce 0x25c481819101fe 0xa1c07484f706f6 0x2c2e9856d0002) (w 0x149c0c44097800e 0x17c400587650026 0x204c00c40ff8ba6 0x9540b94189803a)) (q (w 0x215c38741918a12 0x5cc37181dd02a2 0xbd20f3c50902de 0x1dca100c43f0886) (w 0xb4e12582878a8e 0x10a4100817d0e91 0x1c000874b014a 0x136c238868882fb))) (q (q (w 0xac4012848b091a 0xb5e15188eb05f6 0x11c436782b11041 0x69c27c852f0426) (w 0x12fc15182d706a2 0x64415d42138ade 0x4d407181e5115a 0x88c39d877b0eea)) (q (w 0x105a071c2a50012 0x38c3888191886e 0x1cec0fa85950ee6 0xa0c18487750446) (w 0xecc05980bf0422 0x1fec1cc83b70d6a 0x1df43a983f70ece 0x1dbc3db84090ef6)))) (q (q (q (w 0x149c06a894881c7 0x10243b386b50766 0x241c02585630b3a 0x1b1c1fb857309e2) (w 0x11cc374873a8097 0x84414187750446 0xedc35a83b30166 0xfdc3b387fb0732)) (q (w 0xfbc34942bb8ea6 0x1dcc20482ba85af 0x1df407187b70096 0x12e3b7840f0ede) (w 0x169c3bd81490b85 0x247c2f182b104ae 0x205c37b846b07ae 0x18dc30182010f22))) (q (q (w 0x164400c892f0ee6 0x3543ba82230e76 0xfdc05980c10422 0x92c3db81411266) (w 0x1df420987670806 0x38e0258753002a 0x13143bd85e3052d 0x211c0aa863d0d5e)) (q (w 0x15dc14181f50ee6 0x88c1db83b50e76 0x92c3b3839901c6 0x1df40a083f70826) (w 0x12c3db8753002a 0x6640c887508097 0x1d240f285270e16 0xb3411287350582))))) (q (q (q (q (w 0xc2406e89171292 0x1d941408931017e 0x1d0c3aa8399014a 0x15fc1fb8409081e) (w 0x12c1168747049a 0x1d22052c0070f6e 0x5f43a140dd8312 0xf4a071c3f70826)) (q (w 0x1f9431b870b0f22 0x16d41208563025a 0x6243a484fd0b76 0x17c439a874301d2) (w 0x15b4005822501fe 0x1d4407185af0bc2 0xfdc22a824d0afe 0xfe2005c7bf045a))) (q (q (w 0x1d242d7824b0032 0x93400581ed012e 0x2943df822d07ee 0x924317400b8096) (w 0x87c3b3404b848a 0x2960038196812f 0x21aa071c0070f75 0x1c0f440ff800e)) (q (w 0x5f6003827e8293 0x6ca0cbc00711c1 0x1c0ff41b3800e 0x6a600381a883d3) (w 0x2a2069c00701a5 0x1c25440a9800e 0x75e00381d683ff 0x184a100c0070651)))) (q (q (q (w 0x1c11a421f800e 0x9260038294846b 0x9f20bac00702e9 0x71438f4007800e) (w 0x8a20e2c50902de 0xe644a4834302ca 0x5940f283b28453 0x36c1cc802d07ae)) (q (w 0x7941e8827683cb 0x1dd4284817304aa 0x36c09a82290b02 0x7963b387fb0ef6) (w 0xc94054c0a90611 0x25241ec8165089e 0x8a62c083990caa 0x8a4097807108bd))) (q (q (w 0x10dc12e81910eea 0xd8400581e50e22 0x1d9c3bd876f0ebe 0x1ad410840719226) (w 0xd0c0b281e591b2 0x36c1cc85811292 0x76430188d682cb 0x262c4c480550d7e)) (q (w 0x7d40aa80190e2e 0x218c30d88c280ab 0x1a84065860302d6 0x10dc12e845f1126) (w 0x1dd40b28711025e 0x1ddc00581f500aa 0x1dec3af83610eb2 0x1c4489877302aa)))))) (q (q (q (q (q (w 0x1563b787670ff6 0x10b421a828509a9 0xd84057880f1112 0x2044156827280e3) (w 0x44c31f82e90cbe 0x2be05d812d0cce 0xc341e683df01d1 0x10a446e8127016e)) (q (w 0xc3c22c40cb81b6 0x3ec2a680a482cb 0x156403f80e907d2 0x48c09380b7061a) (w 0x59421488dd0196 0x1c2405782410b06 0x95412d80710262 0x2c3ba850902e6))) (q (q (w 0x2ec1b087590eee 0x2192038c0db0ebe 0x9cc274816d0b8a 0x1b44408842d006e) (w 0x116417486450cbe 0x4b433381130c7e 0xb0a01bc0bb06c2 0x196414283af10ba)) (q (w 0x91c05d85830dc2 0x20bc0db40af8486 0x10d405740cb8f8e 0x1eac11c40af885a) (w 0x18e41428695071e 0x91c057800d08b2 0x32c05d8361006e 0x1c4409a8070801b)))) (q (q (q (w 0xefc00684930322 0x1d7c3ac87770016 0x3648984790b46 0x3401bc1090ee5) (w 0x1dec3b780550176 0x363a987b70ebe 0x1e64288851f0e75 0x1dd411181b9093a)) (q (w 0x1d7c1b087590eee 0x2cc45c40558b22 0x1542c0834302be 0x1bdc301824b01b6) (w 0x1df441386eb0f56 0x53202ac3990ede 0x15dc1694071825e 0x1bcc36a84e500aa))) (q (q (w 0x1df40388711104e 0x25c3b7875f06c2 0x30413140558efa 0x3402a87b680e3) (w 0x218a006c7530ef6 0x7d438b8055933e 0x172057c2230e76 0x23d44c48031006a)) (q (w 0x1cec05a80b902de 0x1dd40aa8223015e 0x14043b980d50fb6 0x1d9c3fd83990012) (w 0x14aa01ac2dd0ef6 0x1b3c08884e9062e 0x170c35f88170c2e 0x17a409182b101e2))))) (q (q (q (q (w 0x1424214842d086a 0xc3c22f405d81b6 0x2714068405d80ba 0x180c3e986cf054e) (w 0x1adc40b80290c9a 0x29c2e183090d7e 0x10d42f481230562 0x1ddc00583bf0852)) (q (w 0x5cc12a80bb0eb2 0x64438880db0a12 0x16f2014c1310e12 0x3a4091859d07d2) (w 0x136c115830d109e 0x8244e2852b0482 0xa428186370d9e 0x1c24252806b018a))) (q (q (w 0x4d4129805d0262 0x95412d825701b6 0x7d40c881730e22 0x88c057873b00e6) (w 0xe8c2d187590016 0x812014c5090176 0x79c37181a102a2 0x176284817303ea)) (q (w 0x1bfc17986b90c59 0x165c34985c70536 0x59a053c3e1085a 0x1b8c02e89c508ae) (w 0x5cc3888253014e 0x2bc39d87730322 0xd9c384806b0446 0xa41a8835706ba)))) (q (q (q (w 0x1d643bb800b0a12 0xd43bd87750176 0x1dbc3a9800d0f6e 0x10dc2f487108053) (w 0x23cc349405d8852 0x36c129834312be 0x1c42053c06b027a 0x188c38480a7023a)) (q (w 0x18fc3d586af0d3a 0x7d443186370c7a 0x1d6400582230e76 0x11c3b9805d02aa) (w 0xd405d83a30ef6 0x16043b787530f6e 0x3401483a10596 0x88c2e1873a8053))) (q (q (w 0x1eac4dc805d0562 0x209c28486eb102e 0x1dec3a987750f6e 0x1dec02382d2806b) (w 0xa43be80350f6e 0x1852006c76f001a 0x9743758711102e 0x164439d81730b52)) (q (w 0x2c3ba82230a12 0xea014c0150efa 0x2cc038853b02c2 0x92c1c2892f0ece) (w 0x1dcc37b86031226 0xa42c885470b52 0x543be824b0f6e 0x343bd800b0ea6))))))) (q (q (q (q (q (q (w 0x1dcc13286d6801b 0xf342ac828f024e 0x1d7c1eb83d90562 0x4d406d83990eea) (w 0xecc15287728053 0x265201ac4210312 0x9040f980ef0dae 0xa411b82010ab2)) (q (w 0x36c09a884f07b2 0x14f2014c399001a 0xef42a583d7037e 0x13c410080d5032a) (w 0x1dcc003807103ae 0x1c4412e891f11ea 0x1edc01a86930052 0x3436387fb0332))) (q (q (w 0xe643ba873b0ea6 0x235448540078ece 0x254c1db80ef115a 0x1dcc05980710aee) (w 0x4d43db8019125e 0x1eac3c9871101b6 0x209c37b86eb0c06 0xe64003877d0496)) (q (w 0x1cec3b787530ece 0xad434040078eea 0xa142a481bd0932 0x20441d78875051a) (w 0x4b432286b70c7e 0xa605d81f50226 0x9c400180e7072d 0x148c0c681cf02c6)))) (q (q (q (w 0x15642b1828b0a7a 0x1ff405083210636 0x75c27882510dae 0x1df2001c6c700e6) (w 0x90400180358496 0x2f40b787730052 0x2c00383a30f6e 0x1d4c3af800d0eee)) (q (w 0xe3ba873b0ede 0x1e1cc888b03c9 0x191440381030d19 0x4bc12e81190436) (w 0x7cc21487110506 0x8041a2802d018e 0x1dcc00382d11292 0xe6433780ad0ca6))) (q (q (w 0x7d400687670ff6 0x5d401b40078b02 0x1b1c00383a30176 0x1e3a9875f001a) (w 0x194c05680710151 0x179c3b9402d8732 0x7d43b7800d005a 0x1c3be80970efa)) (q (w 0x1dbc39d80030f6e 0x1e44580fc8007 0xe3a982230005 0x92c39d87250259) (w 0x342f182970ece 0x543be85910282 0x1d4c11187530006 0x97412987108007))))) (q (q (q (q (w 0x23d40c4891f1116 0x1cec00180090ee6 0x31c0948710802b 0x27c448f803104ba) (w 0x18dc483879107d2 0x7440e7812d0b3a 0x1c84251824111a6 0x13c408a85410a72)) (q (w 0x28243b984bd03ae 0x176400a87670176 0x1dd43a98003001a 0x1d9a00ac7b70e76) (w 0x1dcc3018009025a 0x92c41380190dee 0xc39d80150efa 0x88c3b787b70eea))) (q (q (w 0x19c0fb40158ea6 0xb625e82930da6 0x1f6c46981ff11a1 0xe842c080db0686) (w 0x15d4280875a806f 0xee1d082910732 0x5a4063827902b1 0x18dc3c882190436)) (q (w 0x5d405d877310ce 0x1df42ec803b0ece 0x1cec0fa825d0f5e 0xdc3888581096e) (w 0x1edc3b782cb00ba 0x3400180150ea6 0x5642b2858e8077 0xb2c2c080df010e)))) (q (q (q (w 0xc00a80370076 0x28244894015801a 0x1a4c3db81f90ee6 0x5042bc85e30f62) (w 0x4c3b380bb001a 0x1d4c3ba8003002a 0x1a3c027875a806f 0x541bf80370742)) (q (w 0x712001c00d0006 0x226a006c05b03be 0x1b541074015886e 0x38201bc6291092) (w 0x1914326878f0e06 0x97400a403b8436 0x11e3df8002802b 0x4cc13d842902c9))) (q (q (w 0x1c2c12a870501b6 0x1cd40c88173001a 0x1d2c2848361044a 0x8b43a3822d0002) (w 0x111409b827a801b 0x95412e870b01b6 0x14241fc874b02e6 0x3411680010e96)) (q (w 0x360058003008e 0x34023c22d0ea1 0x3600186830006 0x13e0fa80550e39) (w 0x84c446838110d9 0x223202ac4bf0546 0x14c0c082fb06f2 0x53c35f82590c52)))))) (q (q (q (q (q (w 0x13f4238848b092e 0x17614d85090802 0x1543f28565035d 0x3a414d805d0bca) (w 0x974385825307da 0x12fc39a816f02e6 0x14242bf82250b16 0x1561268043045a)) (q (w 0x97405984a50e15 0x1c340b9804f111a 0x1d241fc80430a12 0x8b43df824d00aa) (w 0xa2006c003001a 0x252446c40298496 0x3c25d80dc809f 0x43a585d10ce2))) (q (q (w 0x92c0e58208801f 0x1d2c0fa800f0eaa 0x254c05983f90002 0x97c4a488df0562) (w 0xe642b887e9122e 0x8b400087bf0afe 0xa43aa400f81b6 0x2f43a484bb0ce2)) (q (w 0x1d2c3df874d02de 0x1d0400787430002 0x3e11683f9045a 0x1aec25d818b0e91) (w 0x19c4403878f0c4a 0x8643aa86450c92 0x7d40b7825d10f2 0xfe4014c0010e96)))) (q (q (q (w 0x8b43df800f0e16 0x4842a1884c801f 0x39c075804e80ab 0x2540f685dd052e) (w 0x1d1c2b883990afe 0x2f41fc404f845a 0x1d1c3a181ed0e92 0x8b400087410e96)) (q (w 0x3e3df800f009e 0x23435e88dd0fb1 0x60c04f86310116 0x262c4c4824503c2) (w 0xb43a481550032 0x94c1f680e9061a 0x5bc28986c50e16 0x1efc49981f50052))) (q (q (w 0x16443a680010e96 0xefc292823d045a 0x8b439a800f05ba 0xb7c3854029844a) (w 0x1d2411287e50e6a 0x7b43df87430aae 0x1d2c3a380130dbe 0xa4116857f0002)) (q (w 0x2c001800d001e 0x2e1a686a48007 0x14e42a0808913f9 0xb24042400d8cde) (w 0xe5416a8912801f 0x1e8c1e28823040e 0x193430185bf0f56 0x118415c86a10d2a))))) (q (q (q (q (w 0x1ddc3ac84310dda 0x1d7c1b080030eda 0x4e3bd87530f6e 0x5fa014c69509cd) (w 0x432016c8370692 0x1eac17086c90bf2 0x5440a9894d0b7e 0x1b8a027c43103ea)) (q (w 0x61c37d81dd0626 0x26b41ad827500b2 0x1a7410d84390bf2 0x1eac31286630daa) (w 0x18f431f87910b7e 0xacc027820d0c6e 0x83202ec43103ea 0xf243458603009e))) (q (q (w 0x275a027c43100ba 0x1b541ad827500b2 0xb5442d863d0cc6 0x86c21c86c90bf2) (w 0xa43c885bf0f56 0x10c40fa82b30572 0x1db4111873b009e 0x1763ac87770006)) (q (w 0x1741e485bf0051 0x88c39d804f0862 0x1ddc001876d0ebe 0x4c3a9877b0eb2) (w 0x3fc4c140138f6e 0x20c44a836703be 0x2724028800f0e12 0x276c05f875b059e)))) (q (q (q (w 0x3e09a88b501a6 0xa6032808100e9 0x188c16383510e12 0xfdc445842108be) (w 0x2632027c135001e 0x1db402980390fee 0x1463b980030cf2 0xb1c384836d0051)) (q (w 0x13c44584210262 0x9743888135001e 0x1dd40b480510862 0x1a74018821b043a) (w 0x18f431f87910daa 0x1d4c0fa88c30c6e 0x1dec3b6803f0ff6 0x19e400980090ee6))) (q (q (w 0x244c3db80030efa 0x12bc006400f8ea6 0xf12006c1d709e2 0x1a2c35983c302ae) (w 0x1dcc46181bb0c6e 0x1d642ff8775001a 0x1db429286790eee 0x10c4489875f0006)) (q (w 0xc22014c0030eda 0x2fc0e9804d0092 0x22d4069826b0a32 0x4d444581b103d2) (w 0x9540b48711049e 0x161c10d821d0e32 0x18dc3ba87910f56 0xb740fa88c30032))))))))) (q (q (q (q (q (q (q (w 0xc33c80090ee6 0x1db421880291226 0x3c36387b70006 0x1db43be803f0ff6) (w 0x8ba007c7530006 0x10e40e08335038e 0x1b434e80c30792 0x1bac37a85bf0f56)) (q (w 0x1d7c3ac840f104e 0x1494001876d0862 0x1d9c00482868053 0xc3b6877b0d56) (w 0x4e3db800f0026 0x1a542d3831102e1 0x1b12024c6eb0c6e 0xcd411784ef0816))) (q (q (w 0x16fc03683930792 0x193c12d82570092 0x1812024c1f50b22 0x243b3404d8006) (w 0x230c1508773003e 0x1cec0188645100e 0xa416e85250446 0x124c024401f8eea)) (q (w 0x1d64111801f0e76 0x13429280030eda 0x1d4c00787b70026 0x1a6c01b8772801f) (w 0x221404786a10d32 0x1d7c01f877d0ff6 0x4e001876d0862 0x13f4052823f0d25)))) (q (q (q (w 0x15642af85bd0a9a 0x129c11d8477095a 0x5e407f888b0a42 0x19e401980f51102) (w 0x1db401f877d0ff6 0x28a00fc135005a 0x16dc0d484db07ee 0x524135826f0b3e)) (q (w 0x88c22a801f03aa 0xfc3be87fb026a 0x1db40d2877506c2 0xf200fc75f0ef6) (w 0x159c2ac84ff0476 0x1a8a014c1b30b76 0x26c3d585b7067a 0x2740408695036a))) (q (q (w 0xa41fb888b135a 0x994133803302f2 0x954130826901c6 0x11540098709003e) (w 0x1c4409a87b7018e 0x3c111873b019a 0x1df43fd86790ea6 0x1db40d28775007e)) (q (w 0x7e3af877b0006 0xee41fb82831095 0x18c0be4029876e 0x4c384402d80be) (w 0x3b4014839d005a 0x1cec218801f00a6 0x1fec33c87530446 0xc3b6803f0efa))))) (q (q (q (q (w 0x1edc3af877b06c2 0x1dd400687728027 0x1a5430186851186 0x1db43be86790d42) (w 0x3fa00fc75f0006 0xa60f7813901ea 0x7d415b816f00a9 0x1c1b98232805b)) (q (w 0x7bc33c802901c6 0x1a1414182e4800f 0xe743ba83b9056e 0x3b401c8309001a) (w 0x1c02f806300a6 0x10c400f83cf0e12 0x1fec09a82230e76 0x11543b6875f007e))) (q (q (w 0x1b1c001877d0cf2 0x1c443db80c70026 0x1d4c111873b019a 0xc3b6877d001e) (w 0x21bc0b4804e8027 0x243b981df0262 0xb5a00fc0030cf2 0x2204093811f06f2)) (q (w 0x21940ea82550136 0x1ec4e4816910de 0x1dd4167801f0e12 0x4d43b684310e2e) (w 0xc33c80090ee6 0x2fc0608309003f 0x31c3bd805101de 0x3c0668711026a)))) (q (q (q (w 0x1e443b6803f0ff6 0x1b543128637102e 0x230c31f869d0c7a 0x19e400980090ee6) (w 0x1cec3db80030efa 0x5da014c7530446 0xbc2ce81e90492 0xb3c17c82f711a6)) (q (w 0x3bc05f80c10612 0xbe16e85870012 0x3e444581970935 0x184076875b01a6) (w 0xbe09a802f00ce 0x1dd40b7801b07d5 0x1abc01486c7005e 0x554461863d0c4a))) (q (q (w 0x1fec00980090ee6 0x31c3be803f0cf2 0x1cec06687110f6e 0x1db400787530446) (w 0x1a1449140138006 0x6e1b1805b056e 0x1eac42d85f90289 0x1bdc375864d0c06)) (q (w 0x10c42c8840f0b52 0x33c06487770eb2 0xc3b682230e76 0x4c3a9800f0f6e) (w 0xff4217860e801f 0x4e0858583081a 0x4340ad80b90415 0x1b5412b86c90336)))))) (q (q (q (q (q (w 0x193430185bf05c2 0x1a8434a869b1126 0x26b2014c1f50862 0x1ddc3ac80290026) (w 0xd84001876d001e 0x1cec3db877b0196 0x4e3af87530446 0x118430783390d29)) (q (w 0x42c2c1840d07fa 0x1ddc3ac83610862 0x1edc3bd80cb001e 0x1d4c111873b0ebe) (w 0xafa014c0030eda 0x60c3c08289042e 0x56c24880591096 0x17e40cd86330c62))) (q (q (w 0x18a43d588490daa 0x1a5434c869b0c9a 0xd8421889ad0d42 0xa406780c90196) (w 0x1ddc3ac877b0026 0xc3b6875f001e 0x1d4c111873b0f6e 0x7a407181e28027)) (q (w 0xd64371402981fa 0x1c0c1c9899d1046 0x1dcc0dd868b0d42 0x1d642ff8775001a) (w 0x1f43b384310eee 0xbe001876d0ebe 0x9540e1802d0ee9 0x1c09c83730072)))) (q (q (q (w 0x1e09a80030eda 0x1a8400681bb0ee5 0x1c2400d83cf0eea 0xcbc01780c7000e) (w 0x91c01483f71116 0x9043bb87fb0d8e 0x1f43b38431001e 0x35c38881350ebe)) (q (w 0x11543db82230e76 0x4c3a980030eda 0xbf432387c6800f 0x3c0038034801b) (w 0x14bc1fe85f2800f 0x77c1b386230392 0x1e44312801e8027 0x2fc31b863d0eb6))) (q (q (w 0x22d4069886313b6 0x4d400783f7021e 0x1afc35081f50ff6 0x88c39d81bb0db2) (w 0x1edc00487730eee 0x1df433c876d007e 0xa63a980070006 0x276c415801f0c55)) (q (w 0x21643188491002e 0x1e4431281fb0f8e 0x218c31b863d0c7e 0x7d43fd8101020e) (w 0x4c384806b0d7e 0x6ec35086b30db2 0xfc3db82230e76 0x3c12182470ea6))))) (q (q (q (q (w 0x1df433c80090ee6 0x1dec001876d009a 0x7e00387590eee 0x34c03282c71115) (w 0x1d2017c0e513b6 0x1d6c03d80450532 0xbc41580bf0182 0x7c22f804f06a2)) (q (w 0x4c384806b0052 0x1fec09a804d0eb2 0x1dd436c86b30d42 0x1ddc0dd86bf013e) (w 0x88c39d82470ef6 0xfc3db80090ee6 0x1c12187530eda 0x3c001877d0cf2))) (q (q (w 0x462009c00f0496 0x33412e8015020a 0x97401d401583ea 0x1ffc39d81f5019a) (w 0x1dec3ac87b702aa 0x4c388804d0eda 0x1df433c80090ee6 0x3c12580070006)) (q (w 0xd7c03c80f68013 0x91c00a8119035a 0x1c4438480cd04ba 0x1d640958135027a) (w 0x6c419787530eee 0x3c12080090d8e 0x1df43fd8679000e 0xc3b68431007e)))) (q (q (q (w 0x25d43ba401383ea 0xaac11a898b0a6e 0x9c407c859f03aa 0xdac08a8773043e) (w 0x5600186790362 0x99c24d81250ee9 0x19e40d8801504aa 0x5608a87730006)) (q (w 0x97409788c70435 0x1fec00a8711019a 0x4543b9803f0d8e 0x3c12080070efa) (w 0x1db421880090ea6 0x4c3db81f50006 0xc2003c7531226 0x1a004c09f11b6))) (q (q (w 0xaf2003c00f0496 0x3ec052400f817e 0x49c091869300fe 0x23e2009c133016e) (w 0x56232846f0c1a 0x1f8411086510125 0x1a9415280150a4e 0x18bc21d85f8802b)) (q (w 0x253c23a81470c1e 0x180400a83b30716 0x3642d484e30806 0x1eac03486f70b4e) (w 0x18dc30186a5102e 0x2cc007815f0992 0x5040fa87770eb2 0x1cec36587110b22))))))) (q (q (q (q (q (q (w 0x19cc3b985770496 0x1df43db80ab0ece 0x1db43af877b0046 0x3e003876f0006) (w 0x195c01380250a35 0x38c26b801300de 0x9b434940138aee 0x3bc09189630162)) (q (w 0x1bc00281cc803f 0x119423682c50082 0x4c0c7801f04d2 0x50407785770046) (w 0xed2002c53b0fc2 0x1426486a5002a 0x2ac3b98767001e 0x1b2c38881410ce6))) (q (q (w 0x1c3b780230efa 0x1db439d877b0f6e 0xf02002c7530006 0x180c42d892f016a) (w 0x16a437b86eb0c9a 0x19cc3b9832507ee 0x1db43bb87590496 0x5c2c887b70006)) (q (w 0x1c3b780230efa 0x1b2c38889db0406 0x1cec0fa80030eda 0x1c3b780230efa) (w 0x163a980050ef6 0x50c0c2800b0131 0x1c2428381ef0706 0xa8403b85cf0ee6)))) (q (q (q (w 0x201c30c87031186 0x1914325864d0172 0x33412e87a50326 0x92c21487e10e22) (w 0x46c3be80910b22 0x1d640a080230bc6 0x1edc001876d0eee 0x5ec005c0070ede)) (q (w 0x16002873b0f6e 0x1d9c01f86cd0e75 0x88c001876d000a 0x107433c40058ea6) (w 0x1dcc0158766801f 0x1dbc3db867313ea 0x4e3bd8005000e 0x45c009813b0ef9))) (q (q (w 0x1d4a00ac007000a 0x1b2c3be80178046 0x1c3b780150e22 0x562ea80030eda) (w 0x3c3be80130ba9 0x1c3b78003002a 0x1b4c0f58162801f 0xeb423d8773097a)) (q (w 0xcec4a7863f1022 0xfdc1c680bb070a 0x1f843f98767053a 0x1d4c26985e30016) (w 0x1db400287b703ea 0x5743be85910496 0x1c3b7800f026e 0x134c3a940138006))))) (q (q (q (q (w 0x4e00985d4802b 0x5e00380170edd 0x4fc111800b0e75 0x5042bc85e308a6) (w 0x4c00a80170ea6 0xc003876f000a 0x186c1054005801e 0xc0a54007840e)) (q (w 0x15642ae81da8017 0x1a007c56d0f92 0x95c42c859b02b6 0x182c1a7863704b6) (w 0x1e0fa816f0a06 0x17dc21887b70356 0x2c499824d0086 0x8b43a4400b800a))) (q (q (w 0x5611280048027 0x1d42005c0f30016 0x3ac2358429000e 0x12043db822d0e6a) (w 0x52c01081f1083a 0x115400185af0bc2 0x142fb824d1266 0x5e1168004800f)) (q (w 0x442d3843b0be9 0x1eac37b89b90a3a 0x144c10486370c06 0x462c8850903ea) (w 0x2d405c82570429 0x4425085130d7e 0xadc12585910c02 0x17dc49987b702de)))) (q (q (q (w 0x934001814b0e82 0x1c00b8735000a 0x1402380150016 0x7f40d386e4800f) (w 0x1074240800f097e 0xc0a5802103e2 0x2c00285af0ba6 0x3e3df80048017)) (q (w 0x8c2005c00b000d 0xb741d1822d0ce6 0xfcc4fa81aa8023 0x10c002800f0022) (w 0x2c0028007044a 0x2e116870a800f 0x3a2008c5d10bbd 0x1664232829f0f52))) (q (q (w 0x95c12d81e0802b 0x74177898b033e 0x1c292828f0036 0x1412682b70bee) (w 0xfe4001814b0862 0x58a00bc005045a 0x122424381a30552 0x16bc3e484f10ab6)) (q (w 0x12ec2b880010022 0xaba000c007000a 0x34188825707f6 0x164442282a1005a) (w 0x1bac31b86950002 0x4c11287350d0a 0x1c292822d002e 0x14218824d1266)))))) (q (q (q (w 0x141f980030296 0x1e2400c4001801e 0x130c2c6801d0ab2 0x93400885af0462) (w 0x14003822d0d06 0x400780050ae2 0x14fa008c005080a 0x12c0f0800900ae)) (q (w 0x740ce8183048a 0x2624006801902aa 0x934118816f1316 0xc0a589330bee) (w 0x140038525045a 0x2420280048013 0x1d0c00780010022 0x52000c005045a))) (q (q (w 0x2a004c5dd026e 0xc002814b01ae 0x3cc00380050012 0xfcc00284050002) (w 0xc0a580ab000a 0x89a001c8a50003 0x187530002 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2589268 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R u14 Z2336 14),Z3337⟩,⟨Z335,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u52 52) u58 58),Z3716⟩,⟨(R u14 Z674 14),(R u101 Z1890 101),Z2802,Z3885⟩,⟨(R (R Z1011 u28 28) u52 52),Z2055,(R u121 Z3039 121),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z45 1),Z1393,Z2372,Z3509⟩,⟨(R u1 Z411 1),Z1753,Z2639,Z3764⟩,⟨Z772,(R u101 Z1936 101),(R Z2856 u127 127),(R Z4012 u60 60)⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),(R Z3155 u127 127),(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1500,Z2412,Z3570⟩,⟨(R u76 Z500 76),Z1787,Z2689,Z3810⟩,⟨(R u76 Z822 76),(R u101 Z1987 101),Z2911,(R Z4067 u32 32)⟩,⟨(R u21 Z1144 21),Z2183,(R u63 Z3225 63),(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1587,(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨Z551,Z1822,Z2766,Z3841⟩,⟨Z929,Z2028,(R u121 Z2939 121),Z4116⟩,⟨(R Z1206 u32 32),Z2276,Z3309,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1311 u28 28) u58 58),(R u14 Z2342 14),Z3397⟩,⟨(R Z349 u69 69),Z1725,Z2589,Z3722⟩,⟨(R u14 Z684 14),(R u101 Z1898 101),(R u63 Z2811 63),(R Z3915 u60 60)⟩,⟨(R u92 Z1020 92),Z2061,(R u92 Z3091 92),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 (R u76 Z1436 76) 92),Z2382,Z3515⟩,⟨(R u65 Z440 65),Z1758,Z2644,Z3775⟩,⟨Z776,(R u101 Z1940 101),Z2863,(R Z4031 u60 60)⟩,⟨(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1518,Z2421,Z3577⟩,⟨Z528,Z1798,Z2697,Z3821⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),(R u57 Z2926 57),(R Z4071 u32 32)⟩,⟨(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u92 Z1639 92),(R Z2483 u108 108),Z3661⟩,⟨(R u92 (R u76 Z599 76) 92),(R (R Z1844 u44 44) u52 52),Z2770,Z3868⟩,⟨Z936,Z2042,(R u121 Z2944 121),Z4125⟩,⟨Z1222,(R u101 Z2311 101),Z3317,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1339,Z2346,Z3427⟩,⟨Z386,Z1729,Z2593,Z3739⟩,⟨(R u14 Z693 14),(R u37 Z1908 37),(R u63 Z2823 63),(R Z3978 u60 60)⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1442 92),(R u63 Z2388 63),Z3524⟩,⟨(R u65 Z450 65),Z1765,Z2675,Z3782⟩,⟨(R u14 Z792 14),(R u37 Z1960 37),(R (R Z2885 u52 52) u64 64),Z4040⟩,⟨(R u85 Z1110 85),Z2161,Z3198,(R u85 Z1110 85)⟩⟩,⟨⟨Z139,Z1541,(R Z2433 u127 127),Z3632⟩,⟨(R Z534 u12 12),Z1808,(R u37 (R u21 Z2716 21) 37),Z3827⟩,⟨Z894,Z2011,(R u121 Z2930 121),(R Z4075 u32 32)⟩,⟨(R u85 Z1171 85),Z2213,Z3301,(R u85 Z1171 85)⟩⟩,⟨⟨(R u14 Z261 14),Z1656,Z2488,Z3670⟩,⟨Z618,(R Z1865 u108 108),Z2790,Z3876⟩,⟨Z946,Z2046,(R u121 Z2975 121),Z4139⟩,⟨Z1229,(R u101 Z2320 101),Z3322,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1363 u28 28) u59 59),Z2361,Z3465⟩,⟨Z403,Z1749,(R (R Z2618 u52 52) u59 59),Z3760⟩,⟨Z747,(R u101 Z1932 101),Z2839,Z3992⟩,⟨(R u21 Z1077 21),(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1475 85),(R u63 Z2394 63),Z3564⟩,⟨(R u14 Z476 14),Z1774,Z2681,Z3787⟩,⟨Z811,(R u37 Z1974 37),Z2907,Z4055⟩,⟨(R u21 Z1130 21),(R Z2167 u108 108),Z3207,(R u21 Z1130 21)⟩⟩,⟨⟨Z157,(R u63 Z1569 63),(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨(R u76 Z544 76),Z1814,(R u101 (R u85 Z2742 85) 101),Z3832⟩,⟨Z903,Z2022,(R u121 Z2935 121),(R Z4097 u60 60)⟩,⟨Z1189,(R Z2219 u108 108),Z3305,Z1189⟩⟩,⟨⟨Z308,(R u37 (R u1 Z1678 1) 37),Z2541,Z3710⟩,⟨Z656,(R Z1869 u108 108),Z2794,Z3880⟩,⟨Z983,Z2050,(R u121 Z2981 121),(R Z4157 u60 60)⟩,⟨(R u57 Z1248 57),Z2330,Z3328,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1294,(R u14 Z2339 14),Z3339⟩,⟨Z343,Z1712,(R (R Z2567 u52 52) u58 58),Z3718⟩,⟨(R u14 Z677 14),(R u101 Z1891 101),Z2803,Z3886⟩,⟨(R (R Z1013 u28 28) u52 52),Z2057,(R u121 Z3040 121),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R u92 (R u76 Z1426 76) 92),(R Z2377 u78 78),Z3510⟩,⟨Z429,Z1754,Z2641,Z3769⟩,⟨Z773,(R u101 Z1937 101),(R Z2858 u127 127),(R Z4019 u32 32)⟩,⟨(R u85 Z1103 85),Z2117,Z3158,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u14 Z1506 14),Z2413,Z3572⟩,⟨(R u76 Z501 76),Z1791,Z2690,Z3816⟩,⟨Z823,(R u101 Z1988 101),(R u57 Z2923 57),(R Z4068 u32 32)⟩,⟨(R u21 Z1145 21),(R (R Z2191 u44 44) u59 59),(R u63 Z3227 63),(R u21 Z1145 21)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1601 u127 127),(R (R Z2461 u44 44) u64 64),Z3656⟩,⟨Z556,(R (R Z1839 u44 44) u52 52),Z2767,Z3854⟩,⟨Z930,Z2029,(R u121 Z2940 121),Z4119⟩,⟨Z1216,Z2299,Z3310,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1312 u28 28) u58 58),Z2343,Z3403⟩,⟨Z370,Z1726,Z2590,Z3724⟩,⟨(R u14 Z687 14),(R u101 (R Z1904 u69 69) 101),Z2813,(R Z3966 u32 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R u92 Z3096 92),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u76 Z1437 76) 92),Z2383,Z3517⟩,⟨(R u65 Z443 65),Z1760,Z2645,Z3776⟩,⟨Z777,(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64),(R Z4035 u32 32)⟩,⟨(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),(R Z3182 u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1519 14),Z2426,Z3578⟩,⟨Z529,Z1799,Z2698,Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),(R u57 Z2927 57),(R Z4072 u32 32)⟩,⟨(R u85 Z1168 85),(R Z2196 u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u92 Z1643 92),(R Z2484 u108 108),Z3663⟩,⟨(R u92 (R u76 Z603 76) 92),Z1845,Z2776,Z3873⟩,⟨Z941,Z2043,(R u121 Z2945 121),Z4126⟩,⟨Z1223,(R u101 Z2313 101),Z3318,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,(R u14 Z2348 14),Z3430⟩,⟨Z400,Z1732,Z2594,Z3756⟩,⟨(R u14 Z694 14),(R u37 Z1910 37),(R u63 Z2824 63),Z3984⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),(R u57 Z3111 57),(R u85 Z1068 85)⟩⟩,⟨⟨Z87,(R u21 Z1449 21),Z2389,Z3525⟩,⟨Z459,Z1770,Z2676,Z3783⟩,⟨(R u76 Z808 76),(R u37 Z1961 37),Z2888,(R Z4047 u60 60)⟩,⟨(R u85 Z1111 85),(R Z2164 u108 108),Z3204,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R Z1547 u78 78),(R Z2434 u127 127),Z3635⟩,⟨(R u76 Z539 76),Z1809,(R u37 (R u21 Z2719 21) 37),Z3828⟩,⟨Z897,Z2016,(R u121 Z2931 121),(R (R Z4076 u32 32) u60 60)⟩,⟨Z1180,Z2214,Z3302,Z1180⟩⟩,⟨⟨(R u14 Z262 14),(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3680⟩,⟨(R u14 Z619 14),(R Z1866 u108 108),Z2791,Z3877⟩,⟨Z954,Z2047,(R u121 Z2977 121),(R Z4145 u60 60)⟩,⟨Z1235,(R u101 Z2322 101),Z3323,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1364 u28 28) u59 59),Z2366,Z3488⟩,⟨Z404,Z1750,(R (R Z2619 u52 52) u59 59),Z3761⟩,⟨Z749,(R u101 Z1933 101),Z2842,Z3996⟩,⟨(R u21 Z1078 21),(R u121 Z2096 121),(R u57 Z3124 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R u63 Z2399 63),Z3566⟩,⟨(R u14 Z478 14),Z1775,Z2684,Z3789⟩,⟨Z813,Z1983,Z2908,(R Z4062 u60 60)⟩,⟨(R u21 Z1131 21),Z2168,Z3208,(R u21 Z1131 21)⟩⟩,⟨⟨Z160,(R u63 Z1571 63),(R Z2457 u44 44),Z3651⟩,⟨(R u76 Z545 76),Z1817,Z2753,Z3833⟩,⟨Z906,Z2023,(R u121 Z2936 121),(R Z4098 u60 60)⟩,⟨Z1194,(R Z2220 u108 108),Z3306,Z1194⟩⟩,⟨⟨Z331,(R u101 (R u65 Z1692 65) 101),Z2547,Z3712⟩,⟨Z660,(R Z1870 u108 108),Z2795,Z3881⟩,⟨Z989,Z2051,(R u121 Z2982 121),(R Z4162 u60 60)⟩,⟨(R u57 Z1251 57),Z2332,Z3331,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1309 u28 28),Z2340,Z3341⟩,⟨Z344,Z1723,Z2579,Z3719⟩,⟨(R u14 Z681 14),(R u101 Z1894 101),Z2804,(R Z3903 u32 32)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2058,(R u121 Z3041 121),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),(R u92 (R u76 Z1430 76) 92),(R Z2379 u78 78),Z3512⟩,⟨(R u65 Z434 65),Z1755,Z2642,Z3773⟩,⟨Z774,(R u101 Z1938 101),Z2859,Z4023⟩,⟨(R u85 Z1104 85),Z2135,(R (R Z3179 u58 58) u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,Z2415,Z3574⟩,⟨(R Z510 u78 78),Z1796,Z2692,Z3817⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),(R u57 Z2924 57),(R Z4069 u32 32)⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),(R u63 Z3231 63),(R u85 Z1156 85)⟩⟩,⟨⟨Z180,(R u92 Z1633 92),Z2463,Z3658⟩,⟨(R u92 (R u76 Z594 76) 92),(R (R Z1842 u44 44) u52 52),Z2768,Z3861⟩,⟨Z932,Z2030,(R u121 Z2942 121),Z4120⟩,⟨Z1217,(R u101 Z2304 101),(R Z3314 u127 127),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1314 u28 28) u58 58),(R u14 Z2344 14),Z3408⟩,⟨Z372,Z1727,Z2591,Z3735⟩,⟨(R u14 Z688 14),Z1905,(R u63 Z2814 63),Z3970⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R Z3099 u108 108),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u76 Z1439 76) 92),(R u63 Z2385 63),Z3519⟩,⟨(R u65 Z446 65),Z1761,Z2646,Z3778⟩,⟨(R u14 Z779 14),Z1957,(R (R Z2881 u52 52) u64 64),Z4037⟩,⟨(R u85 Z1108 85),(R Z2142 u58 58),(R Z3183 u58 58),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R Z2429 u127 127),Z3579⟩,⟨Z531,Z1800,Z2699,Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1999 101),(R u57 Z2928 57),(R Z4073 u32 32)⟩,⟨(R u85 Z1169 85),Z2207,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u92 Z1644 92),(R Z2486 u108 108),Z3665⟩,⟨(R u92 (R u76 Z605 76) 92),Z1850,Z2777,Z3874⟩,⟨Z944,Z2044,(R u121 Z2973 121),(R Z4130 u60 60)⟩,⟨Z1224,(R u101 Z2316 101),Z3319,Z1224⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1353,Z2356,Z3454⟩,⟨Z401,Z1734,(R (R Z2615 u52 52) u59 59),Z3758⟩,⟨(R u14 Z697 14),(R u37 Z1911 37),Z2829,(R Z3987 u32 32)⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),(R u57 Z3112 57),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1455 21),(R u63 Z2390 63),Z3545⟩,⟨(R u14 Z465 14),Z1771,Z2678,Z3784⟩,⟨(R u76 Z809 76),(R u37 Z1970 37),Z2893,(R Z4050 u32 32)⟩,⟨(R u85 Z1112 85),(R Z2165 u108 108),Z3205,(R u85 Z1112 85)⟩⟩,⟨⟨Z151,Z1553,Z2435,Z3639⟩,⟨(R u76 Z542 76),Z1811,(R u37 (R u21 Z2720 21) 37),Z3829⟩,⟨Z898,Z2017,(R u121 Z2932 121),(R Z4077 u32 32)⟩,⟨Z1182,(R Z2217 u108 108),Z3303,Z1182⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),Z2511,Z3707⟩,⟨(R u14 Z621 14),Z1867,Z2792,Z3878⟩,⟨Z956,Z2048,(R u121 Z2978 121),(R Z4151 u60 60)⟩,⟨(R u57 Z1239 57),Z2325,Z3325,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),Z2367,Z3491⟩,⟨Z405,Z1751,Z2630,Z3762⟩,⟨Z751,(R u101 Z1934 101),Z2851,Z4008⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),(R u121 Z3137 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1487 85),(R u63 Z2401 63),Z3568⟩,⟨Z479,Z1782,Z2685,Z3791⟩,⟨(R u76 Z820 76),(R u101 Z1985 101),Z2909,(R Z4065 u32 32)⟩,⟨(R u21 Z1133 21),(R Z2169 u108 108),Z3209,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u63 Z1572 63),(R (R Z2458 u44 44) u64 64),Z3652⟩,⟨(R u76 Z547 76),Z1818,Z2764,Z3835⟩,⟨Z922,Z2025,(R u121 Z2937 121),Z4103⟩,⟨Z1195,(R Z2221 u108 108),Z3307,Z1195⟩⟩,⟨⟨Z332,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u52 52) u58 58),Z3713⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 (R Z1888 u5 5) 37),Z2796,Z3882⟩,⟨Z990,Z2052,(R u121 Z3027 121),(R Z4165 u60 60)⟩,⟨(R u121 Z1280 121),(R u14 Z2333 14),Z3333,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1310 u28 28) u58 58),Z2341,Z3351⟩,⟨Z346,Z1724,Z2588,Z3721⟩,⟨(R u14 Z683 14),(R u101 Z1895 101),Z2806,Z3907⟩,⟨(R (R Z1015 u28 28) u52 52),Z2060,(R u92 Z3085 92),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z65 65),(R u92 (R u76 Z1432 76) 92),(R Z2380 u78 78),Z3514⟩,⟨(R u65 Z437 65),Z1757,Z2643,Z3774⟩,⟨Z775,(R u101 Z1939 101),Z2862,Z4024⟩,⟨(R u85 Z1105 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1517 14),Z2417,Z3575⟩,⟨Z512,Z1797,Z2696,Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R u57 Z2925 57),(R Z4070 u32 32)⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u92 Z1637 92),(R Z2482 u108 108),Z3660⟩,⟨(R u92 (R u76 Z597 76) 92),(R (R Z1843 u44 44) u52 52),Z2769,Z3866⟩,⟨Z933,Z2031,(R u121 Z2943 121),(R Z4121 u60 60)⟩,⟨Z1218,(R u101 Z2310 101),(R Z3315 u127 127),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1325 92),(R u14 Z2345 14),Z3410⟩,⟨Z379,Z1728,Z2592,Z3737⟩,⟨(R u14 Z690 14),(R u37 Z1906 37),(R u63 Z2815 63),Z3976⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z3105,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u76 Z1440 76) 92),Z2387,Z3521⟩,⟨(R u65 Z449 65),Z1763,Z2674,Z3780⟩,⟨(R u14 Z781 14),Z1958,(R (R Z2884 u52 52) u64 64),Z4039⟩,⟨(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3187,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1539,(R Z2432 u127 127),Z3620⟩,⟨Z532,Z1801,(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨Z883,(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4074 u32 32)⟩,⟨(R u85 Z1170 85),Z2211,(R u63 (R Z3237 u59 59) 63),(R u85 Z1170 85)⟩⟩,⟨⟨Z190,(R u92 Z1650 92),(R Z2487 u108 108),Z3668⟩,⟨(R (R u76 Z613 76) u108 108),Z1851,Z2778,Z3875⟩,⟨Z945,Z2045,(R u121 Z2974 121),(R Z4138 u60 60)⟩,⟨Z1228,(R u101 Z2317 101),Z3321,Z1228⟩⟩⟩,⟨⟨⟨Z35,Z1358,Z2358,Z3458⟩,⟨Z402,Z1735,(R (R Z2616 u52 52) u59 59),Z3759⟩,⟨Z724,(R u37 Z1915 37),Z2838,(R Z3988 u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2083 57),(R u63 (R u57 Z3117 57) 63),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),(R u63 Z2392 63),Z3563⟩,⟨Z469,Z1773,Z2679,Z3786⟩,⟨(R u76 Z810 76),(R u37 Z1971 37),Z2898,Z4054⟩,⟨Z1129,(R Z2166 u108 108),Z3206,Z1129⟩⟩,⟨⟨Z153,(R u63 Z1566 63),Z2444,Z3645⟩,⟨(R u76 Z543 76),Z1813,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨Z899,Z2019,(R u121 Z2933 121),Z4082⟩,⟨Z1188,(R Z2218 u108 108),Z3304,Z1188⟩⟩,⟨⟨Z305,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3708⟩,⟨(R u14 Z622 14),(R Z1868 u108 108),Z2793,Z3879⟩,⟨Z981,Z2049,(R u121 Z2980 121),(R Z4156 u60 60)⟩,⟨(R u57 Z1242 57),Z2329,Z3327,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1367 u59 59),Z2369,Z3508⟩,⟨(R u1 Z408 1),Z1752,Z2636,Z3763⟩,⟨Z771,(R u101 Z1935 101),(R Z2853 u127 127),(R Z4011 u60 60)⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R u121 Z3138 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2409,Z3569⟩,⟨(R u76 Z489 76),Z1785,Z2687,Z3792⟩,⟨(R u76 Z821 76),(R u101 Z1986 101),Z2910,(R Z4066 u32 32)⟩,⟨(R u21 Z1142 21),Z2170,Z3210,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1582,(R Z2459 u64 64),Z3653⟩,⟨(R u76 Z548 76),Z1819,Z2765,Z3840⟩,⟨Z928,Z2026,(R u121 Z2938 121),(R Z4111 u60 60)⟩,⟨Z1201,Z2222,Z3308,Z1201⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u52 52) u58 58),Z3715⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1889 101),Z2797,Z3883⟩,⟨Z995,Z2054,(R u121 Z3028 121),Z995⟩,⟨Z1282,Z2335,Z3335,Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
