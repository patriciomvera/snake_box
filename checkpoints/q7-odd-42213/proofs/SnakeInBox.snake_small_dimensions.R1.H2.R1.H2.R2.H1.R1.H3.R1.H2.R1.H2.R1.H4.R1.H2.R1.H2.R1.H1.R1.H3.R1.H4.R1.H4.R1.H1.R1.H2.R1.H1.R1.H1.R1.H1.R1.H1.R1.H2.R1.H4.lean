import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2700077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884262) (lf 57349) (lf 57349)) (lf 483375) (lf 7969930299079227113608) (lf 69826438291535)) (node (lf 84122371432581) (lf 132503030849705) (lf 101553901350691461298487312) (lf 69826438225983)) (node (lf 100615582834835) (lf 3959840795) (lf 6376087635) (lf 3195173)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 3244381))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 7315529805) (lf 1144046262788145326)) (node (lf 95117487743109) (lf 3691421747) (lf 8855446076609906966728) (lf 141303419248833)) (node (lf 101715631349911) (lf 12953559227) (lf 12839366271999406669900) (lf 3178801)) (node (lf 30239724216359) (lf 112713432342661) (lf 56631493189671) (lf 3178861))) (node (node (node (lf 9597689991) (lf 125357211287616) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 6376005711) (lf 8892402629997261095088)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 52232641470487) (lf 3227913)) (node (lf 120957017735308) (lf 96114251527134608856891438) (lf 69825364418639) (lf 3326269)) (node (lf 100617059360903) (lf 56629748359175) (lf 132506789404873) (lf 98965710602256))) (node (node (node (lf 40133315338245) (lf 139652204838996) (lf 40133315338245) (lf 40133315338245)) (lf 62125695688745) (lf 16040714383) (lf 1007707)) (node (lf 5704687641) (lf 106115288719529) (lf 123709622509721) (lf 3227927)) (node (lf 15100813465) (lf 35738356260913) (lf 53332690051105) (lf 3293511)) (node (lf 97318121824421) (lf 1035945575462789254) (lf 7584194605) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 8560262142083443753096) (lf 13503584177088541343790)) (node (lf 110511187370117) (lf 106114751766697) (lf 132506252353743) (lf 69826371108926)) (node (lf 118209782161559) (lf 12819325083) (lf 14967087323) (lf 3326245)) (node (lf 99517413531813) (lf 42336097181701) (lf 59930162520133) (lf 3162463))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 7315628109) (lf 62129856946225)) (node (lf 1216014783430647814) (lf 3691405331) (lf 5704933395) (lf 3162371)) (node (lf 972865490711134344) (lf 12953559213) (lf 123709890928845) (lf 3309873)) (node (lf 56628540153895) (lf 125908377247941) (lf 56631426072614) (lf 3342701))) (node (node (node (lf 11208351879) (lf 116561655005256) (lf 11208351879) (lf 11208351879)) (lf 11879702671) (lf 5302181903) (lf 1007715)) (node (lf 188435) (lf 30239925518358) (lf 51682885648406) (lf 3244301)) (node (lf 120958896832652) (lf 11732696719070832541742) (lf 123710025195735) (lf 3309887)) (node (lf 1035923583082487942) (lf 12027664488512367419398) (lf 132506789388457) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 26941055115281) (lf 62128917192783) (lf 8255135803)) (node (lf 1243039680132431876) (lf 106115288703129) (lf 119311307448473) (lf 3162395)) (node (lf 106113677861009) (lf 292768064666468384) (lf 436900847076114464) (lf 3244363)) (node (lf 97318121808009) (lf 40136939708425) (lf 13429734148748914294828) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 181425459019852) (lf 132507192058031)) (node (lf 110512261177481) (lf 132504104607917) (lf 114912724066449) (lf 140754603065566)) (node (lf 963853893275631750) (lf 4362575931) (lf 1810525) (lf 3309863)) (node (lf 125906229469349) (lf 55531042086981) (lf 59380406698052) (lf 3293535))) (node (node (node (lf 1543577607) (lf 125356540198966) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 14027432077) (lf 62129789829168)) (node (lf 44533509398537) (lf 4094074931) (lf 1744981) (lf 3252619)) (node (lf 972878685320454280) (lf 35738356244535) (lf 1008927827197329612) (lf 3227955)) (node (lf 56628540137479) (lf 1026932878649892996) (lf 130857454854310) (lf 3285391))) (node (node (node (lf 13356032135) (lf 126457259802696) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 4058707078566841466894) (lf 811059)) (node (lf 3422740499) (lf 855785096552431766) (lf 999917878962077846) (lf 3178773)) (node (lf 53330676293657) (lf 140200686117047) (lf 140202833862863) (lf 3195205)) (node (lf 22542605918217) (lf 127007486189767) (lf 1049465172316979368) (lf 131951059927056))) (node (node (node (lf 79790579942186610048679940) (lf 131956428636256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62126769446953) (lf 44535388905489) (lf 7315628093)) (node (lf 30238247673863) (lf 833265998702641304) (lf 977398781112287384) (lf 3293467)) (node (lf 1351717) (lf 35738154827808) (lf 123710025212121) (lf 3211601)) (node (lf 6789194545579406164104) (lf 360328107062231048) (lf 131957301805228) (lf 1474612)))) (node (node (node (node (lf 106501) (lf 105565196386356) (lf 106501) (lf 106501)) (lf 7315234853) (lf 14631420108) (lf 140203773452463)) (node (lf 1155085) (lf 132503030800529) (lf 132506252353737) (lf 140203706269886)) (node (lf 1677910025) (lf 4362575917) (lf 53332555767885) (lf 3244331)) (node (lf 810742502202318980) (lf 11953940561512800755716) (lf 1062977070777794724) (lf 3195235))) (node (node (node (lf 4764852231) (lf 109964048269376) (lf 4764852231) (lf 4764852231)) (lf 4228243495) (lf 15906480269) (lf 141303419363561)) (node (lf 2951695242168969052172) (lf 103366442524836) (lf 50583239802948) (lf 3326211)) (node (lf 12550627475) (lf 69823350956079) (lf 53332690001999) (lf 3195197)) (node (lf 100617059377319) (lf 56630151028807) (lf 130857387475110) (lf 3187075))) (node (node (node (lf 40133315338247) (lf 123159530176596) (lf 40133315338247) (lf 40133315338247)) (lf 8781505959783715618958) (lf 14966972615) (lf 1876149)) (node (lf 5704458259) (lf 104465886920854) (lf 123709622509781) (lf 3293461)) (node (lf 1297089473536073752) (lf 864796144299327662) (lf 1144037465621479630) (lf 3162439)) (node (lf 216195324652584968) (lf 127008023109831) (lf 7584194661) (lf 98966247473176))) (node (node (node (lf 92918464454791) (lf 139653278580836) (lf 92918464454791) (lf 92918464454791)) (lf 91882494649641645491191848) (lf 53331750363153) (lf 67077457805372)) (node (lf 47832446984199) (lf 4094124083) (lf 6376104027) (lf 3244321)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 8302034753247350751392) (lf 3342673)) (node (lf 8560118009301034123400) (lf 119310502125705) (lf 62129856897103) (lf 1736788))))) (node (node (node (node (node (lf 155653) (lf 1966192) (lf 155653) (lf 155653)) (lf 163831125229612) (lf 8560226109437932765320) (lf 69826438291503)) (node (lf 92918464454789) (lf 106114751783057) (lf 123709085573321) (lf 69827176546398)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 8255168603) (lf 3227941)) (node (lf 10773132750418941878276) (lf 1613893) (lf 6913040483) (lf 3277149))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 6241755205) (lf 1144045712428351662)) (node (lf 11611021453) (lf 3959857203) (lf 8855378520966094717072) (lf 141304291786976)) (node (lf 119307280507017) (lf 12685107381) (lf 123709890978005) (lf 3211569)) (node (lf 25841275035655) (lf 125908377215173) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 10134560903) (lf 126456722931776) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431820814) (lf 7449747535) (lf 9445818464107209818288)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 47834326425623) (lf 3293449)) (node (lf 120958896832666) (lf 11732696719620923932726) (lf 12913153249393756520526) (lf 3211583)) (node (lf 127005875364007) (lf 56630687948871) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446959) (lf 1712209) (lf 1007675)) (node (lf 5704687621) (lf 106115288719513) (lf 119311441666201) (lf 3277079)) (node (lf 12953329809) (lf 35738356260897) (lf 53332689952801) (lf 3342663)) (node (lf 92919941079177) (lf 1035945575865442438) (lf 62129722466349) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 12483674284) (lf 647245) (lf 13503584176538181550126)) (node (lf 110512261111941) (lf 97318390276241) (lf 123709085573265) (lf 141304358887615)) (node (lf 118209782145171) (lf 104466222637210) (lf 14832853147) (lf 3211559)) (node (lf 95119098552453) (lf 55531042054213) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 14027432133) (lf 62129856716849)) (node (lf 113261375774854) (lf 3959840787) (lf 6107619411) (lf 3187075)) (node (lf 972878685320454294) (lf 12685058221) (lf 15101305045) (lf 3326257)) (node (lf 56627600613383) (lf 117111747289221) (lf 60480052314150) (lf 3162479))) (node (node (node (lf 13355835527) (lf 117661166649416) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 7449862223) (lf 1007699)) (node (lf 417811) (lf 34088551759894) (lf 47834259308566) (lf 3260685)) (node (lf 1318945) (lf 106115691405495) (lf 140202833862875) (lf 3326271)) (node (lf 1035927981531652230) (lf 12027736546106405347334) (lf 128108474212521) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672361) (lf 53331750412305) (lf 8255283293)) (node (lf 1237015) (lf 101716973658265) (lf 123709622395033) (lf 3195163)) (node (lf 123705863905425) (lf 35738289143856) (lf 53332622934048) (lf 3260747)) (node (lf 128104984289445) (lf 44535120453641) (lf 132507057823949) (lf 131951596797976)))) (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 7315267629) (lf 1695949) (lf 140203907735759)) (node (lf 110512261243017) (lf 132503030833297) (lf 132506252353741) (lf 140754603065534)) (node (lf 963870385950048390) (lf 4094124085) (lf 53332555817045) (lf 3326247)) (node (lf 125905424130181) (lf 46734412128261) (lf 59380406698020) (lf 3318163))) (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 15906480325) (lf 508967238280806448)) (node (lf 44533509529617) (lf 3557187621) (lf 6241820755) (lf 3260675)) (node (lf 1269787) (lf 69823350956091) (lf 1826911) (lf 3277107)) (node (lf 10846928735012546469894) (lf 1026937276964839556) (lf 1071984270166769830) (lf 3309935))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 14027448519) (lf 679987)) (node (lf 10403111059) (lf 104465954168998) (lf 122060287959190) (lf 3195157)) (node (lf 53330676293649) (lf 140200686117039) (lf 140202699612375) (lf 3227973)) (node (lf 26940786663433) (lf 127008023060679) (lf 1080992019110232232) (lf 139647641436176))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 62128917192781) (lf 8188166236)) (node (lf 47830433718279) (lf 864792845495894168) (lf 1008925627905540248) (lf 3326235)) (node (lf 29140078370853) (lf 141300197744829) (lf 141302345474265) (lf 3244369)) (node (lf 8560118009301034123428) (lf 40136872591368) (lf 130307430383788) (lf 1490998)))) (node (node (node (node (lf 303109) (lf 109963242962996) (lf 303109) (lf 303109)) (lf 4094009357) (lf 1679437) (lf 140203773255855)) (node (lf 1207006482650996740) (lf 132504104607889) (lf 123709085524113) (lf 141304358904033)) (node (lf 18143619768329) (lf 4094074925) (lf 6510321749) (lf 3260715)) (node (lf 1026915284316102788) (lf 11953940565911115702276) (lf 1892455) (lf 3228003))) (node (node (node (lf 2617434119) (lf 116561118134336) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 8707854109071898083468) (lf 132507192074449)) (node (lf 2951695242168969035784) (lf 1499191) (lf 120960776315076) (lf 3350935)) (node (lf 14698111123) (lf 69823216705591) (lf 69825498701911) (lf 3244349)) (node (lf 127005338443943) (lf 43435608825863) (lf 132506789404901) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 16040714439) (lf 1745077)) (node (lf 5704687635) (lf 106115288719541) (lf 119311441764553) (lf 3326229)) (node (lf 1297089473536073744) (lf 1144019871287689390) (lf 1144036915530088654) (lf 3211591)) (node (lf 22542538801160) (lf 127008023044231) (lf 62129722662989) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 7248511036)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 6241869907) (lf 3293473)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 9445746397716005191840) (lf 3162451)) (node (lf 8560118009301034107016) (lf 128106595147913) (lf 62129856897071) (lf 1753174))))) (node (node (node (node (node (lf 155655) (lf 2080894) (lf 155655) (lf 155655)) (lf 1433773) (lf 8560262138234951729288) (lf 13503584177088541540430)) (node (lf 110510650499205) (lf 132504104607919) (lf 132505178595529) (lf 69827176546366)) (node (lf 100615582834823) (lf 12819341499) (lf 6376087579) (lf 3260709)) (node (lf 10773348923201055662084) (lf 46734412161093) (lf 194620404039779) (lf 3293533))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 7315497029) (lf 1974385)) (node (lf 13758505101) (lf 3557187603) (lf 5839167571) (lf 141304291786944)) (node (lf 119307817394313) (lf 106115557138605) (lf 15101305051) (lf 3244337)) (node (lf 56628003282983) (lf 117111478853765) (lf 60480052543558) (lf 3244397))) (node (node (node (lf 11208302727) (lf 131954281152576) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 6375989319) (lf 9445818464106941382832)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 52232641372183) (lf 3326217)) (node (lf 990895282853200012) (lf 11732696719620923932718) (lf 12913288357932669026382) (lf 3244351)) (node (lf 127005875298439) (lf 56630151012359) (lf 128108608430249) (lf 105562780467216))) (node (node (node (lf 40133852209157) (lf 125358687682646) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688721) (lf 53331750412361) (lf 8523833435)) (node (lf 1243022086067339268) (lf 101717107875993) (lf 123709622493385) (lf 3293463)) (node (lf 15100813457) (lf 35738356162593) (lf 53332555735073) (lf 3162443)) (node (lf 128104447402149) (lf 1646665) (lf 7315693645) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 745549) (lf 140203907735783)) (node (lf 92919001391241) (lf 132503030833321) (lf 123709085556937) (lf 141304358756543)) (node (lf 118209782145159) (lf 1548349) (lf 14967070875) (lf 3227943)) (node (lf 125905692598437) (lf 46734143692805) (lf 55531981545509) (lf 3244383))) (node (node (node (lf 882795696314450053) (lf 117659958689846) (lf 882795696314450053) (lf 882795696314450053)) (lf 15906349229) (lf 14832771277) (lf 62129722499121)) (node (lf 1187857) (lf 11289668611578937106450) (lf 5839151123) (lf 3195139)) (node (lf 972878684850667656) (lf 864795044787683500) (lf 15101305037) (lf 3162419)) (node (lf 30239724199943) (lf 125908377182341) (lf 131407277777095) (lf 3211631))) (node (node (node (lf 11208417415) (lf 123158724870216) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 6375989263) (lf 1007667)) (node (lf 679955) (lf 105015777091735) (lf 51682885550102) (lf 3293453)) (node (lf 35736342700049) (lf 140200686117051) (lf 123710025162959) (lf 3350935)) (node (lf 1384489) (lf 12027736550504854511622) (lf 132506789159081) (lf 125353990062096))) (node (node (node (lf 40134926016521) (lf 125359358771296) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 53331750395977) (lf 8255283261)) (node (lf 30238247673875) (lf 106115288604825) (lf 1008925627905638600) (lf 3244315)) (node (lf 123708011454617) (lf 35738289143840) (lf 53332622835744) (lf 3293515)) (node (lf 101716168319113) (lf 44535120437257) (lf 132507057823917) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 1794253) (lf 140203907735727)) (node (lf 7379454313395251101828) (lf 106114751733905) (lf 123709085556881) (lf 140754602934462)) (node (lf 1253401) (lf 35738221977645) (lf 6510321755) (lf 3162411)) (node (lf 99517413499013) (lf 55531042021381) (lf 55531914428452) (lf 3342687))) (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 13758931085) (lf 62129789599792)) (node (lf 2951623176328392572936) (lf 4094074917) (lf 5704933445) (lf 3293443)) (node (lf 155035032051730) (lf 35738356211759) (lf 53332690034775) (lf 3309875)) (node (lf 10847144907794660253702) (lf 1630279) (lf 127558852591782) (lf 3342703))) (node (node (node (lf 13745036271623) (lf 139651399532616) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 16040730831) (lf 67076786634802)) (node (lf 10335994003) (lf 104465954168982) (lf 118761685827734) (lf 3227925)) (node (lf 1297071879269580816) (lf 140200551866551) (lf 140202699579599) (lf 3293509)) (node (lf 26940786647049) (lf 118210990497927) (lf 1080992018976014504) (lf 1245208))) (node (node (node (lf 79791760605869319544422404) (lf 126459138850916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 62126769446929) (lf 53331750395921) (lf 8188166204)) (node (lf 47832447000599) (lf 1531963) (lf 1008925627771322520) (lf 3178785)) (node (lf 24741763391493) (lf 141300197744801) (lf 141302345441489) (lf 3260753)) (node (lf 8560081976655523119240) (lf 43985364631560) (lf 1957999) (lf 1572928)))) (node (node (node (node (lf 565253) (lf 123157382692916) (lf 565253) (lf 565253)) (lf 7315365933) (lf 5436448837) (lf 1144046262788341966)) (node (lf 1207006484530044932) (lf 8855301943827497320616) (lf 132505178546321) (lf 141304358904001)) (node (lf 2214797321) (lf 11658630518499585720364) (lf 6510321741) (lf 3309867)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 4764917767) (lf 117660629778496) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 1695823) (lf 9445818464107210014928)) (node (lf 6493974569610265067656) (lf 34638307680295) (lf 1761367) (lf 3178761)) (node (lf 119859250946194) (lf 69823216672815) (lf 69825498701903) (lf 3277117)) (node (lf 100616656707719) (lf 56630687899719) (lf 128108608659657) (lf 83572547584016))) (node (node (node (lf 40133852209159) (lf 126458065109076) (lf 40133852209159) (lf 40133852209159)) (lf 35737416622121) (lf 13893165199) (lf 15302557876)) (node (lf 3556974597) (lf 101717107974313) (lf 119311441764505) (lf 3162391)) (node (lf 10805780625) (lf 1144019321196298414) (lf 1843297) (lf 3227975)) (node (lf 26391030841352) (lf 963883583378350214) (lf 62129722662957) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 139653412798566) (lf 110511187370119) (lf 110511187370119)) (lf 91882494649641645491191824) (lf 62128917192721) (lf 2089087)) (node (lf 10256777027746147745798) (lf 4228341811) (lf 8255152219) (lf 3326241)) (node (lf 55528088969221) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3277139)) (node (lf 385069) (lf 114912455598217) (lf 69826572574799) (lf 1835104))))) (node (node (node (node (node (lf 141838207991812) (lf 98967321215016) (lf 141838207991812) (lf 141838207991812)) (lf 1532077) (lf 8560262142083443769480) (lf 13503521126143398363182)) (node (lf 92919001325701) (lf 132503030849681) (lf 114912858284177) (lf 69827176415294)) (node (lf 118207768879239) (lf 12685107355) (lf 4501428942933745877018) (lf 3309861)) (node (lf 10773348927599370608644) (lf 55530505183301) (lf 1876069) (lf 3342685))) (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 5167947789) (lf 62129856946257)) (node (lf 13758472325) (lf 3959873587) (lf 6107603027) (lf 141303352131776)) (node (lf 828750302635278472) (lf 12953559221) (lf 14832853205) (lf 3260721)) (node (lf 30239321546759) (lf 125907571875973) (lf 60480052543526) (lf 3309933))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 7449731143) (lf 9445818463007429755056)) (node (lf 1204243) (lf 34088551858198) (lf 51682885648454) (lf 3178765)) (node (lf 120958896783500) (lf 11732696719620923899950) (lf 12913288357382577635406) (lf 3277119)) (node (lf 819750800968704134) (lf 56630687883271) (lf 132506789388489) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 126458199326806) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 62127843434569) (lf 8523833403)) (node (lf 1243039678253383684) (lf 106115288703145) (lf 123709622493337) (lf 3326231)) (node (lf 15101075617) (lf 35738221944865) (lf 53332622934096) (lf 3195211)) (node (lf 101716705222823) (lf 44535120453701) (lf 7315693613) (lf 125354526933016)))) (node (node (node (node (lf 9798992004) (lf 123156577386536) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 745551) (lf 132507192058063)) (node (lf 110511187435657) (lf 106114751766673) (lf 132505178579145) (lf 140203773386943)) (node (lf 819738705199775878) (lf 35738222026805) (lf 122060556427418) (lf 3260711)) (node (lf 99517145063557) (lf 55530236715013) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 15906513101) (lf 62129789829200)) (node (lf 26940249612297) (lf 1482805) (lf 12470404365078758055954) (lf 3227907)) (node (lf 7969822190145161576584) (lf 1564735) (lf 14832804045) (lf 3195187)) (node (lf 56628540203047) (lf 954875284611965060) (lf 130857454854342) (lf 3244399))) (node (node (node (lf 13355901063) (lf 125357748158536) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 7449731087) (lf 811091)) (node (lf 1812127763) (lf 105015642742935) (lf 122060287959238) (lf 3211535)) (node (lf 53328528744465) (lf 106115691372719) (lf 140202833862871) (lf 3178821)) (node (lf 26940786663461) (lf 118211393167559) (lf 1080992019110461640) (lf 126453501706256))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 62127843418185) (lf 8255152189)) (node (lf 47830433718291) (lf 864792845495992488) (lf 1008925627905638552) (lf 3277083)) (node (lf 123708011454609) (lf 35738289045536) (lf 53332488618016) (lf 3342667)) (node (lf 128105521160329) (lf 43985364631620) (lf 132507057627309) (lf 1376296)))) (node (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 1794255) (lf 140203773452495)) (node (lf 7379454317793297612932) (lf 132504104607913) (lf 132505178579089) (lf 1153061708313116862)) (node (lf 2214797335) (lf 4362575925) (lf 6241869909) (lf 3195179)) (node (lf 125906229502117) (lf 11953868503918762827780) (lf 59380406452260) (lf 3162467))) (node (node (node (lf 2617368583) (lf 139650191573046) (lf 2617368583) (lf 2617368583)) (lf 7449485359) (lf 15906611405) (lf 62129655382064)) (node (lf 2951695233922430500872) (lf 32988906012708) (lf 6241820741) (lf 3318163)) (node (lf 155037179535378) (lf 69823350956087) (lf 69825498701915) (lf 3178813)) (node (lf 10847144912193109417990) (lf 47834058006599) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 117661971955796) (lf 22541129293831) (lf 22541129293831)) (lf 16040452239) (lf 14027448463) (lf 1876181)) (node (lf 3556974611) (lf 101167352037526) (lf 122060220711062) (lf 3277077)) (node (lf 1297089471455625232) (lf 140200551833775) (lf 1008928926708973774) (lf 3342661)) (node (lf 26391030841380) (lf 127007083520135) (lf 1941613) (lf 92369177608216))) (node (node (node (lf 84122371432583) (lf 131956697071716) (lf 84122371432583) (lf 84122371432583)) (lf 91880723694654925561987088) (lf 62128917192777) (lf 8188035132)) (node (lf 47832446984211) (lf 4228358203) (lf 1794139) (lf 3211553)) (node (lf 55528357437477) (lf 7121298999747529801888) (lf 9445746397716005191888) (lf 3293521)) (node (lf 8560118005452542083208) (lf 43985364615176) (lf 69826572574823) (lf 1638472)))) (node (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 3984766962290204639244) (lf 6241787981) (lf 1080995317645164718)) (node (lf 9731940485) (lf 8855234388183685070992) (lf 132506252353681) (lf 141304358772929)) (node (lf 17593863946248) (lf 106115557187765) (lf 6241820749) (lf 3326251)) (node (lf 1368103) (lf 125907840344261) (lf 61029808365607) (lf 3342691))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 5436465223) (lf 9445818464107210014896)) (node (lf 7674566190327676371080) (lf 34638307680279) (lf 52232641470535) (lf 3211529)) (node (lf 103364831690892) (lf 11732417495893935570990) (lf 69825364451415) (lf 3309885)) (node (lf 127005875314855) (lf 47833655336967) (lf 128108608659625) (lf 1179664))) (node (node (node (lf 40134925950983) (lf 131955623329876) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 16040845519) (lf 1040507)) (node (lf 5704458245) (lf 101717107974297) (lf 123709622509769) (lf 3211543)) (node (lf 12953329817) (lf 1581121) (lf 53332690051153) (lf 3260743)) (node (lf 26391030824968) (lf 1035941177416278150) (lf 7584194637) (lf 109961363914776))) (node (node (node (lf 110512261111943) (lf 139654083887216) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783081) (lf 101553901283135817486237712) (lf 69827243532351)) (node (lf 10256777044238822162438) (lf 8254906427) (lf 6241869851) (lf 3178789)) (node (lf 29140078338053) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 3178845)) (node (lf 483373) (lf 8560262142083443769540) (lf 69826572574767) (lf 1867876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1062440c3bd098d 0xcac15c48838aa6 0x63c15c4885832a 0x222632f8686910f) (w 0x4fa445c4a50991 0x12e2446c2270452 0x82a447c6730c96 0x1a1a1a6c34d06a6)) (q (w 0x155426748918c96 0x16a432882c89127 0x225e1de84cc912b 0x80c19e81a10589) (w 0x1ac437f8719030a 0x1c35486af0d56 0x524183813c9133 0x1934163489b8282))) (q (q (w 0x227e32984c8913b 0x19da450c2a1058d 0xf3c26848a38cbe 0x1ec438748a58a9a) (w 0xbac174880a8e1f 0x22a62c185a4914f 0x1ff2455c7bb0ecd 0x1a7c2bd48ad82da)) (q (w 0x22c63278594915f 0x22ce41c84e91075 0x22d640582e5104d 0x22d417182ed1011) (w 0x1f5c17087dc916b 0x16d245ac8b50fb6 0xd4416a48b787a6 0x1fd43f988051173)))) (q (q (q (w 0x22f61e984d49177 0x1a0a45fc65f0d05 0x230e26388c18c96 0x229c3eb82e70fb9) (w 0x215427588728faf 0x1fdc27587fc918b 0x232632f8684918f 0x1a1a465c3d509a1)) (q (w 0x1eec37548cd866e 0x1fd2467c78b0dd7 0x234e09788d182be 0x82a46ac6df01f9) (w 0xbb43f748d78512 0xb1246dc7f511b3 0x12ea11dc23f0476 0xa5c1c0423f873a))) (q (q (w 0x237e24c858091bb 0x1b92470c32f06dd 0xbb440346b78d6e 0x1db2372c8a71032) (w 0x80c208871d0f26 0x23960de82d691c7 0x113e224844f1185 0xae2461c3d5001d)) (q (w 0x1aec38f48e78312 0x19442ca471f8406 0x1b863db86e091d3 0x23ae40382e5102d) (w 0x23ac17582df1011 0x1014215840691d7 0x1b9e35d86e691db 0x12ea477c2210415))))) (q (q (q (q (w 0xdba478c39d0a5e 0xd5410548f3866e 0x23de2ec87e691eb 0x23e640e816d1031) (w 0x165247dc29703f5 0x57c41f48fd8b06 0x5843fe48ff82c2 0x232e2a488ca9203)) (q (w 0x80a481c6650d0d 0x9341ae471d8e3a 0x4ec2874905860a 0x160c2fb85a4920f) (w 0x242e14681fa9213 0x2436144818903f5 0x3a487c15f0261 0x244e08389118206))) (q (q (w 0x24560828101001d 0x245e2e6829703f1 0xb1248cc08f0251 0x9d41b8491b866e) (w 0x104445587ac923b 0x1ef2490c607123f 0x1edc357492380da 0x249e0038719124b)) (q (w 0x104400389250ed1 0x24a615082b6924b 0x164a495c7b70ed1 0x14ec263492d8c92) (w 0x24c615082c4925f 0x1652499c0a5017d 0x1aec35c493582f6 0x12e432785908d73)))) (q (q (q (w 0x24de0bd81d68d77 0x19ca49cc4a5098d 0xcdc498493b8cbe 0x24fe1a5837a927b) (w 0x2506420838b1071 0x250e41885d91069 0x10624a2c4770add 0x191431f84530bde)) (q (w 0x1914112863c928f 0x252631e85f3044b 0x13324a5c31706e1 0x178433a494d81ea) (w 0x254612d8370929f 0x47a4a9c6290ce9 0xe2c25c495581d6 0x1ac4357800692af))) (q (q (w 0x191421785f28d5f 0x176442946b18c7e 0x1bc1f94959909e 0x206c1c5881e92b7) (w 0x257e38f87b492bb 0x2586418838b1051 0x1a124b1c4250ce5 0x11dc1fa4965865e)) (q (w 0x80a4b4c06f12cf 0x11e42b74927924e 0x25b623b83ee92d7 0xb1238cc7190405) (w 0x19242c8496f8ca2 0x1da63b4841092e3 0x82a4b9c31f0415 0x19da4bac32b0646)))))) (q (q (q (q (q (w 0x25e625c89778c96 0x24da4bdc38b07dd 0x11f43e3497d84e2 0x27c0a4497f88ee) (w 0x260e32686869303 0x1a4c2c5190971 0x1332354c6ab0d52 0x14cc2b546ab81d6)) (q (w 0x2626078811e930f 0x904303833312bd 0xb224c5c6830d0e 0x14c08f498d8542) (w 0x132c32982c8931f 0x264e2ec86729323 0x134a4cac17b03b5 0x265e2b580eb0a66))) (q (q (w 0x19da4ccc0a30181 0x1ee4374499b8c9a 0xeb61d684ba8dd3 0x202a4cec06f1329) (w 0x2fa405c827037e 0x4e41ad499f8102 0x178418d86749343 0x1044455878a9347)) (q (w 0x267a4d2c5471157 0xc1c196499f813e 0x269e0498130860f 0xdc24d4c0eb0995) (w 0x17643ff49ab84de 0x25ce1928972935b 0x18fa4d7c3830975 0x2aa217c645085e)))) (q (q (q (w 0x1bc0ee49b1849e 0x26d632785a49367 0xa3c1a649b78996 0xc9c4dcc37b0702) (w 0x26f623d83f49377 0x82a4dfc5f70d05 0xa7a4e0c34b069e 0xdfc1bd824b0446)) (q (w 0x270e2a684ce853f 0xdec11183210415 0x152426749c586fe 0x272608584d4938f) (w 0x1f1a4e5c54f0d29 0x82a4e6c06f00d2 0x169a4e7c3210652 0x1eec3a849d18b06))) (q (q (w 0x274e0b383808ea3 0x18824eac1710571 0x180c47149d788b6 0x193c2d449d98c02) (w 0x2776022812e93b7 0x273a4efc28506fd 0x27861bf8381069e 0xa1410589cf127d)) (q (w 0x160249fc9e10522 0x12242bf49e3891a 0x12242a6857e93cb 0x1524292857a93cf) (w 0x27ae044813093d3 0x16e24f6c5d90ce9 0x22224f7c5f5076a 0x17642cb49f1865e))))) (q (q (q (q (w 0x27d628884ba93e7 0xdfa4fbc47b07ed 0xa4410549f9848a 0xdec1c0834b069e) (w 0x27f60e182d293f7 0x27fe2c183bd0b51 0x132a500c5f50b49 0xd2c1054a0393b6)) (q (w 0x281e1a882d2940b 0xae2504c4d909a5 0x17dc42e4a0b8046 0xef42654a0d90be) (w 0x23be12388ee941f 0x22fa508c0470b69 0x16e42e94a138bee 0xdfc1258692942b))) (q (q (w 0x1ae40034a17869a 0x286603683f68d73 0x18da50dc28512e5 0x27e41694a1d88f6) (w 0x71416b49f9869e 0xdfc1a78972943f 0x126c0614a218702 0x23d61ab88f49447)) (q (w 0xb5a512c25105a5 0x101a513c2d5049a 0x153c2694a2987ae 0x67c19782d09457) (w 0x28be2fb8630945b 0x1a624eac30d13a9 0x9bc3e84a318bea 0x9141684a3384e2)))) (q (q (q (w 0x28de47a82d4946b 0x1f3a51cc5830b51 0x217a51dc87b04e6 0x101a3e4c7c904e6) (w 0x2f251ec4990b82 0x1f1a51fc0450092 0x16aa520c85304e6 0x28d41bf4a438bee)) (q (w 0x9cc4224a35869e 0xf5c51e4a458f8a 0x1044495875287af 0x177c523c3991257) (w 0x286c4fd4a498bb2 0xa441c049fb9442 0x8a40cd4a1b864a 0x1244d8419b804e))) (q (q (w 0x229626f88a49363 0x243a510c2db1171 0xb9c4864a4b85d2 0x267e0ae899e921b) (w 0x1a227c541089d 0x1ab400346b58d6a 0x1e35980068d5b 0x80a359c7150405)) (q (w 0x1c6c10147158e2e 0x1c5e39882ac8407 0xab238dc7330559 0x1cd4156472f8e5e) (w 0xab639682ac8e63 0x1042396c7650821 0x1dac20847338ece 0x1d963b684108e6b))))))) (q (q (q (q (q (q (w 0x12ba208c76f0821 0x1dec25747678efa 0x1dae3cd8584895f 0x16123b6c79f0b09) (w 0x1e742c2476f8f32 0x16163cb85848ef7 0x1d6236ec7b90db9 0x1ee43c447598f72)) (q (w 0x1e263dc87aa8efb 0xab2359c7b90d65 0x1ee439642ad8f72 0x12be3dc84ae8e5b) (w 0x1b4a2c2c7b90b09 0x1eec38046d38f76 0x1ce63dd87388e03 0x1ab23cbc7bb0f45))) (q (q (w 0x1eec38a46ad8f76 0x1cbe3dd872e8e2b 0x1dba399c7bb0e65 0x1edc360476f8f76) (w 0x1b563db86d48d83 0x1c32381c7b70e05 0x1edc3a9470d8f6e 0x1d763db875c8ea7)) (q (w 0x1daa38bc7b70e2d 0x1ec4382476b8f6e 0x1b2e3d886ca8e0b 0x1d7a393c7b10e4d) (w 0x1ec43ba475f8f62 0x1e3d880068eeb 0x1cd2101c7b10405 0x1e4c36147358f62)))) (q (q (q (w 0x1b363c986cc8d87 0x1bc236cc7930db1 0x1e4c37d46f18f26 0x1d563c987548df7) (w 0x1dda3b0c7930ec1 0x1e4c3c247778f26 0x1e463c987908f0b 0x1d9235ac7930d69)) (q (w 0x1d343a547658f26 0x1c263a687088e97 0x1c4a379c74d0de5 0x1d3436247138e9a) (w 0x1b6e3a686da8d8b 0x1bf23a0c74d0e81 0x1d3439546fd8e9a 0x1d360bd85968e57))) (q (q (w 0x1e4e0bd88e9056d 0xf5a3ccc5510831 0xe94007479b80fa 0x12641d384088f3b) (w 0x152c3cc479f8b8e 0x9d42ec8a1c8f33 0x12642e684068f47 0x1ec621288e28f57)) (q (w 0x12b43dbc3bf0d5d 0x21523dcc4c9099a 0x15da3ddc8790716 0x23ba474c5510912) (w 0x7dc526c2d306aa 0x293e0df85c303f2 0xdfa528c17b056d 0xa3c5024a5386a6))))) (q (q (q (q (w 0x28161c0837b0506 0x29564f6864d14a1 0x2f252bc1511289 0x52252cc24704a6) (w 0x19ca52dc2b90336 0x249252ec5930c92 0xfda52fc4a9094e 0x11cc2b74a6188ee)) (q (w 0xae40b8859494c7 0x135a532c4b90c9e 0x6ac4934a678a66 0xa0c1054a69834a) (w 0x3b43574a6b851e 0x29be197837694db 0x1752538c2a70e3d 0x240a539c5b907a6))) (q (q (w 0x11cc20849038a6e 0x19942834a7588d2 0x33e067813694ef 0x18ba53cc6650d05) (w 0x14dc53c4a7b8bb6 0x104253cc62b14ea 0x14f429b868114f6 0xcec38f8a790ada)) (q (w 0x1a14333871e94f3 0x29f6481862b14ea 0x3fa53fc1a913a1 0xd22540c0070dc6) (w 0x772541c7150e86 0x16c2542c11f0586 0x29ce0e6819f14e6 0x5f4543c2a7124d)))) (q (q (q (w 0x29ca544c1db058a 0x6a442e86250bea 0x2a240ea859294e7 0xb1407880ed0ca2) (w 0x216c3148a730596 0xdc2539c26b04c2 0x3644934a8984e2 0x7740bb817d034e)) (q (w 0x1c3714a8b83be 0x2a3e16d87f2951b 0x45c1634a9186ee 0x12e254ac64d1527) (w 0x3c435c4a9794be 0x2a6608f80df01b2 0x2a64031805b0d71 0x14f42084a9b81b2))) (q (q (w 0x29d42b7856d0a32 0xaa41634a9d9536 0x1952550c0ed153f 0x4dc1814aa38b12) (w 0x2a9e0d08718954b 0x15aa554c5130971 0x75a555c5130a6e 0x3643574aad836e)) (q (w 0xd0c1008346955f 0x1fcc1a888048687 0x2ac609e813e868f 0x1fd2559c653058d) (w 0x14645314ab582a2 0x164c0be839694c7 0x6a42d44ab78b22 0x2aee1e788929573)))))) (q (q (q (q (q (w 0xfdc0ef858f0c6d 0xb1255ec06f08ee 0x69c35c4abf8c9a 0xfda561c2cb1583) (w 0xb22562c06f0716 0x69c5434ac7834e 0x2a8416582c701be 0x2b2e16d82d49593)) (q (w 0x1fd2566c1630f7d 0x2aac54e4acf84e2 0x2b46225862e953b 0xb24536c0f114d9) (w 0x2b4c15480e895a7 0x2b5636a81db02fa 0x18ba56bc06f023d 0x146c49d4ad98bee))) (q (q (w 0x2b76415894315b7 0x9ac13081171591 0x2b862ec859095bf 0x2b7456f8a731191) (w 0xe041be82db065e 0x19f4351825b0296 0xe0256fc55d0c4a 0x189456e82db159a)) (q (w 0x29cc3174add84b6 0x216c2ec8a7914fa 0x9cc56f8add153a 0x19f4351826b04c2) (w 0x15ba539c55d0c4a 0x197c4f64a798a36 0x29ce1938a7294fb 0x210441d85d915b5)))) (q (q (q (w 0xc72539c27114e6 0x2b6e3598a9d8e6e 0x2b7633d867305f6 0x20c456fc5d90a36) (w 0x52c1a3837705b6 0x1c7c53a4ae3855e 0x19cc2b7866105f6 0x176428d8ae58cf6)) (q (w 0xd443514ae79062 0x2972574c38106ee 0x19ca575c5d90a36 0x146c331856f0c5a) (w 0x16c06c86af0e32 0x9ac130811f00c6 0x2bb407588ba95db 0x9ac57382db04e2))) (q (q (w 0x9841358ae304c2 0x2ba245dc25b04e2 0x1f2441582db02c6 0x96c312855d1176) (w 0xb223e4c32714e6 0x73c339864d022e 0x22ee28d8aeb0bb2 0x1c640d380df155d)) (q (w 0x29ce32686630592 0x29cc33b82f715b5 0x22ec3ff4a739592 0x19cc3308a749177) (w 0x2a6c28d856f0c5a 0x2b5438c48bb9176 0x198c2c981d5039e 0x22ec3fc4aaf8c92))))) (q (q (q (q (w 0x2b7c41d47c98f92 0x98413587c91082 0x2a723e4c2af04e2 0x11cc33082fb0e5a) (w 0x18dc33d867308d2 0x146c57585d902ee 0x2b2610187469177 0x2b7e17b8ad5868a)) (q (w 0x2b8e15788bb0ffd 0x104431a844b0ad9 0x1f245714ae794ea 0x24ac55b4ae386be) (w 0x182a576c6490cc2 0xc7410082f71112 0x16e40cf81d702ee 0x2adc2c1885d07a6))) (q (q (w 0x1ccc3a0874f0f5a 0x14542af8a750e5a 0x17d457689ed0ce6 0x18c4424846908e6) (w 0x216c2ec8abd0c6e 0x1f24157835f15c6 0x54445d884095c7 0xdbc1208ae495df)) (q (w 0x176445d81770c62 0x1ffc578c51b15d6 0x2b9a577c2af15de 0x90438f8ae50a2a) (w 0x18c4188831908e6 0x5441b8836f0c6e 0x2bbc42d883b0bb2 0xdf23e4c7c915c6)))) (q (q (q (w 0xa41d8485b865e 0x19844d24ae3886a 0x1a12572c8a30cee 0x1d944d2871d05ee) (w 0x1f2632d87c895df 0x77c2cb8063072d 0x2bce17b888880c7 0xc7257ac60b0e3e)) (q (w 0x2bd4100824106de 0x2adc2c1806302ee 0x1ccc3a0874f0f5a 0x15942af8ae70e5a) (w 0x2bb44f686730a2a 0x18dc318846908e6 0x1952031c5d9157a 0x198c33b4ab7854e))) (q (q (w 0x2b9e35a8706957b 0x196c42b4aed830e 0x9841358add0a36 0x21942ec82af04e2) (w 0x2bc40a888ba95eb 0x1f244328af500c6 0x8dc3424063855e 0x8dc34447c9846a)) (q (w 0x1ccc3b848bb846a 0x47c01d81da95e3 0x2bc423f4af580b6 0x2be608b82ca95ef) (w 0x8d41198abf0f91 0x2bee3598720957f 0x742cb4afd84fa 0x2c061e984ce95ff)))))))) (q (q (q (q (q (q (q (w 0x1d5a581c3cf0831 0x2c1600e83970d72 0x1a42583c4db09a5 0x5f457f4b098c1a) (w 0x2c2e35c876295ff 0x2c3617e87170e31 0x1a74587c3510d29 0x2c4e32885a89623)) (q (w 0x2c56086810b001d 0x9f458bc72b0821 0x19cc3e482110bca 0x197c45185370a7a) (w 0xd1c1938a909633 0x2a460a8814b0fea 0x2c6e11a82330595 0x29ce109811714e6))) (q (q (w 0x84454a823515b9 0x2a44539867b0ce6 0x54412d82af1632 0xbe432a4a73829e) (w 0x2bf417c8a92952b 0xb1258ec21315be 0x2abc0e78b1f846a 0x19cc52e82110c9a)) (q (w 0x2c7433b4aaf8cf6 0x2c761098afd0cc6 0x5f418e86af0e75 0x3c432681db0cee) (w 0x2a8416582c50236 0x2c8610082350466 0x2a445578213163a 0x5440a78a731632)))) (q (q (q (w 0x238a539c25b055e 0x1f2458c8aaf8622 0x15bc22088a30422 0x197c33985e50a6e) (w 0x162c2d486069647 0x2bd401d803d15de 0x1a408f80d901fe 0x228c10887c91646)) (q (w 0x1d943d987350dc6 0x197c33985e50a6e 0x104454d856f0882 0x179429b856f0882) (w 0x1952592c65f0ce6 0x40744b278e2e 0x1cd436886e301fe 0x1a408f80c90e5a))) (q (q (w 0x15bc22082af1646 0x197c33985e50a6e 0x1f245574b23964a 0x1952557c2110cbe) (w 0xa9c3038b298b06 0x1d943d988e315de 0x47c06487350ece 0x2c8c5578b1900d2)) (q (w 0x1f2410885e5164a 0x197c45185370ce6 0x2abe2b7844100c6 0x1794253895708fd) (w 0x1df43bb86730a8e 0x2bf439087290cc6 0x19ea3bec44104fa 0x2c662f38aef8422))))) (q (q (q (q (w 0x1cf41c5877508fd 0x2b94253831d0972 0x1dd62b78441134a 0x2c8e2f283910d75) (w 0x2c643be82010ee9 0x11fa3bacb230ade 0x12e438e838b0eee 0x269457284a70622)) (q (w 0xc4455e477d8882 0x9743be856e964b 0x1dd65918b190eea 0x76c54082c10ca9) (w 0x12e42c7858915ea 0x269456e8661094e 0x97c08f80df01b2 0x2c8c3ba806904de))) (q (q (w 0x1dd62b784411632 0x3fc4ad8a7f0799 0x3240748001071e 0x11fc074c06f023e) (w 0x1ddc33986090bca 0x1b4c36e87590f12 0x1c8c39087290cc6 0x110458c827d15fa)) (q (w 0x1cbc32a46d38ade 0xf44ad847f0ee2 0x5f42c7858b1502 0xabc08f81db0192) (w 0x1dc439c831c8dbb 0x256a397c06f08fe 0x1dcc3b1847f079a 0x3c453f86af0d72)))) (q (q (q (w 0x1b74076817d0b1e 0x19cc397811f03b6 0x269457286610a02 0x1b762b78441055e) (w 0x179420e89710ce5 0x8dc11986dc8e5f 0x2c6415786d30402 0x1b4e539856f0e5e)) (q (w 0x1ed423f860901d1 0x1b6435b87610eee 0x1cbc220871d0e3e 0x1b4c12e8b250ade) (w 0x3a65398b19055e 0x1fda369c58b0ca9 0x3ac29987f9160e 0x3a40348479023e))) (q (q (w 0x29cc2b78aaf0eea 0x2bf2074c063055e 0x228c44488bb05ee 0x2c6458e8adc8dbb) (w 0x1dd458c8b208eeb 0x1b74548814f02a2 0x3a42b58151029e 0x96c03182af1632)) (q (w 0x1b7601e85a881d3 0x1dd611b823313a1 0x16923bec5830b25 0x29ce22288bb8896) (w 0x1c9236ec03b0db9 0xcbc1624aaf8d5e 0x22de2e088b695cb 0x191257ac2ff0689)))))) (q (q (q (q (q (w 0x160c2c84b198c1a 0x108c2148596963b 0x2cae19f86849643 0x2cb616982db0fe9) (w 0xccc597c6670d0d 0x2cce25b8b049663 0x1a5a59ac4290b21 0xf4c2d74b378c1a)) (q (w 0x183459dc5c11673 0x2cfe2c186dc967b 0x1c625a0c49d0805 0x1bc1fa4b438662) (w 0x2d1e2f38596968b 0x14f42b684430d05 0x179c10886749693 0x2d3639686d09697))) (q (q (w 0x1b4a5a7c33306d9 0x25c433a46d38cd6 0xfd25a9c6d316a3 0x196c3fc4b5588ca) (w 0x3a5acc51b16af 0x19c42cb4b5b8056 0x3a65ac80e896bb 0x2d2a5afc47907ed)) (q (w 0x26225a5c5e7125a 0x3a43ff4b6180b6 0x2d8e00d81da81d3 0x2bba5b2c4250821) (w 0x18343534aef8426 0x22f25b3c6950d32 0x18342db4b6989b6 0x2db634e837c96d7)))) (q (q (q (w 0x1a1a5b7c2850415 0x14cc2684b71865e 0x364357877296e7 0x1dce02d806908fe) (w 0x2dd620e84210d75 0x2dce07583b516e5 0x12e4281858f0ce5 0xec3578a5f0ed2)) (q (w 0x47c0ef81dd01b2 0x2dd422080df0ee6 0x47a3b9c56f0ad6 0xf9403784f5132e) (w 0x18c2ae81150ee6 0x2d5c2588b5901d2 0x20d414d87c28ee7 0x2cb61a38b2d132f))) (q (q (w 0x1a1a5bbc7af0c0d 0xbdc5454b798a7a 0x25e43298117058e 0x68456e858f0972) (w 0x2a2e0ef817703ba 0x53c0a88b2d1521 0x163c5478a649523 0xc9c548865f0ce6)) (q (w 0x77c0ee819f1516 0x2ad40a882af023a 0x3a4031877316ae 0x199c342406396b2) (w 0x1dce309869081d3 0x2592545c69d1005 0x18c3ff49658bea 0x1074210888e80c7))))) (q (q (q (q (w 0x1d943d385e89523 0x181a5abc21d165b 0x175c3234b7b8f6a 0x2dfe18c892696fb) (w 0x19da5c0c51b0ad5 0x18342d84b838cc2 0xc445a74b858b82 0x974133871c969f)) (q (w 0x2e2619c836e970f 0x1fea5c5c1c30b61 0xf4c26b406380c6 0x2e3e27a84d2971b) (w 0x13525c8c60d0b5d 0x1a525c9c3d5021a 0x129c25c4b9591ea 0x2e661a68694972f))) (q (q (w 0xd343494b9b8d3a 0x16a25cec69d0522 0x6a42c18a7f088e 0x1704306842e973f) (w 0x2e8634e860d173a 0x13425d1c4db1601 0x14dc3b24ba5876a 0x14dc3b44ba78a7a)) (q (w 0x129c5544ba98a7a 0x2eae2fa86889553 0x18da5d6c60b0c61 0x116c34c4baf8bb2) (w 0x2ece23a856e9763 0x15b25b7c29116dd 0xed426b4bb588f2 0x25e25dcc0eb176f)))) (q (q (q (w 0x1aea532ca65061a 0x1efa35dc51b0bb2 0x3024ddc8051376 0x19843394287850e) (w 0x2ef618c83709777 0x2efe47683b30809 0x2f06203802507fd 0x1a5434882550c3d)) (q (w 0x134407582ca9787 0xe842488400978b 0x17d44e84bc7810a 0x2f2e2fb88009793) (w 0x2f361ea810d09a1 0x5224a4c6131291 0x18543494bcf814a 0x2f4e58b827a97a3))) (q (q (w 0x47a5afc06b16bd 0x2c6c1b74bd580ba 0x2f663ba836e97af 0x16425edc3b91175) (w 0x2f6a5eec3870bca 0x29cc2b64bdf8b06 0x2f8601f83c894e7 0x17a41cc87550f4d)) (q (w 0xcd40d782c497c7 0x2f9e0d882c897cb 0x1c7438c86b514da 0x110c21f85a497d3) (w 0x1822539ca7317d7 0x840604bed8f5a 0x154c26740218186 0x2fc610c818297df))))))) (q (q (q (q (q (q (w 0x192434c85f50b4d 0xc5c33a4bf38cee 0x2fde22d83de97eb 0x2fe629485230831) (w 0x17a25fdc0d30279 0x3ea5fec6b30f42 0x2ed25ffc0070dc6 0x1f40074c01829e)) (q (w 0x29961c58a649807 0xe2c602c5d916a1 0x3026084812a980f 0x1a7c1a88a351389) (w 0x302e3068b9c946b 0xf7a606c38b07e5 0x13542a68c0f808e 0x1145084c1189a6))) (q (q (w 0x304e2f586469423 0x134a602c3171809 0x11dc2b64c158212 0x30660408130982f) (w 0x273a60dc47d0c6d 0x15ba50bc329142e 0x11641ef4c1d88fa 0x30861a6837a983f)) (q (w 0x52c4c34c239436 0x30961de83ee930f 0x309e09580430261 0x30a6354874f0731) (w 0xb440cf89db1101 0x222444b832f01d6 0x11dc2b349db877a 0x30b64f883769857)))) (q (q (q (w 0x28925a6c4651699 0x1340e4425584aa 0x30be026800e944b 0x1ae2618c5fd0d05) (w 0x1ee4619c0ef01e6 0x114261ac7690822 0x17f41db8451889e 0x30e61c58594986f)) (q (w 0x72261dc06b13ed 0x12643234c3d848a 0x26f603589bc987f 0x310628a85350ad5) (w 0x310e18c8aef06e1 0xb1c55081af150d 0x12642bf4a878596 0x132a623c4df188b))) (q (q (w 0xb9c46e4c4981ea 0xdec18488ee91bb 0xc5c52a4c4b8702 0x313e32f8654989b) (w 0x19524a9c9530d09 0x137c2bb4c518542 0xe9425d4c538932 0x315e24f857c98ab)) (q (w 0x226a62cc3d10b5d 0x122420c4c5b814e 0x317e2a8869698bb 0x24c0964c618c26) (w 0x312e62582b898c7 0x31960c882e70571 0x1662633c7030309 0x122c2bf4c698746))))) (q (q (q (q (w 0x134c22c84d498d7 0x31be137836e98db 0x2332638c3090d29 0x59c2be4c738cbe) (w 0x133c02784d298eb 0x31e6035811e98ef 0x15e2639c53b18e5 0xe7c2004c7b891a)) (q (w 0x17dc4644c7d891a 0xe8e1d184ba98ff 0x232e45288cb0831 0x1e7a640c2470c85) (w 0x31f4465479f8112 0x31f603e810707aa 0x4a22f8c22f0be1 0xcdc1b54c8380a6))) (q (q (w 0x321e2a5850e990b 0x16da644c0890801 0xc644a745b787a6 0x322e19b82c6929f) (w 0x11ec31a4c8d8542 0x9c431a427584ea 0x324618b82b6991f 0x1cea649c0a50189)) (q (w 0x27c09f4c958daa 0x32660b88598992f 0x191264dc1cd0ba1 0xf7c2674c9d8c26) (w 0x32860af8142993f 0xb22651c51b0971 0x12642044ca581d6 0x32a603e812e994f)))) (q (q (q (w 0xb42655c23d0c11 0x6fc16b4cad86a2 0x32c620a8558995f 0x352659c70d036d) (w 0x1ddc388413b8276 0xc5c1b64cb58902 0x104c2448948996f 0x227c16449498d36)) (q (w 0x14b405281409973 0xcc406489269977 0x32f61628be50592 0x132a46bc27f11ad) (w 0x11c1f14cbf894a 0xf8e1ff840908b6 0xffe21484f90821 0x330619d833d11c5))) (q (q (w 0x16942d4823d0365 0xfd408d856c9987 0x331e0a987be998b 0x1ae2664c1510fa9) (w 0x25e2665c0db01c6 0x123420c4ccd8a36 0x23d434944838906 0x3d444f82c6999f)) (q (w 0x6c35c83fe913f 0x334615b86770cea 0x334e29785270831 0x4c266ac31b0ced) (w 0x23c2764cd789d2 0x134266cc1270256 0x2ff266dc10909c2 0x19d421486d30432)))))) (q (q (q (q (q (w 0x2b1c0c24cdd8cee 0x1c6435a870301f2 0x86433d4cdf8e3a 0x95c230861e99c3) (w 0xc6c67082b699c7 0x1a7c50b837a99cb 0xcb250bc2e306a2 0x132a104c2050412)) (q (w 0xcb607c82c9007e 0x2392673c43f0795 0x153c66d48e5821a 0x33ae2ec8a5c99d3) (w 0x76a460c8c10991 0x18343494ced80d2 0x33c621283ee99df 0xdfa39ac7350ecd))) (q (q (w 0xc941a6476782da 0x197c29d868299e7 0x33de2f4867499eb 0x33e634e860d0d61) (w 0x277a67dc3e70acd 0x308c50d8973069a 0x41403d812693bf 0x308e08b84cc9437)) (q (w 0x269a46fc4eb11bd 0x24c27649a789d6 0x4a267ec12b024e 0x199432a4cff8126) (w 0x10fc325892e9a03 0x5441b84d039692 0x341e08188bc9a0b 0x15fa684c4e31179)))) (q (q (q (w 0x2b8a685c16b093e 0x524686c4bb0cae 0x3446171893e9a1f 0x17c2689c42507ed) (w 0x138c68345f18872 0x1e6e275879a9a0f 0x1e7a474c69b11d1 0xc9c650479f89d6)) (q (w 0x32ee0b28cba9943 0x2c8a50dc2e51435 0x138c63e4b238a3e 0x27ee16d89fa98fb) (w 0x285a4efc69d13bd 0x83c5a54a1782be 0x34561368bbc9697 0x30da51ac1671469))) (q (q (w 0x107c5ba4c378a82 0x1cbe20f872e96eb 0x30da548c51f1521 0x14642084c3788ce) (w 0x160c49a4d178a26 0x273449187de926b 0x185c2a886909247 0x32436e8926939b)) (q (w 0x75c15b823505ee 0x6a415089310592 0x75c10882b69a33 0x34660d482a11a32) (w 0x346268dc77503ad 0x160c0d481db0026 0x182268ec17b1a33 0x347e3d787190bba))))) (q (q (q (q (w 0x34860d5805b03b5 0xb2262bc69b18ad 0x332c68b4d238352 0x12b407784ca9a4b) (w 0x13c2694c3bd1a4f 0x13c62bd857d0932 0x34ae17b82f90589 0x8d44b7c96f0b4d)) (q (w 0xef42d24d2d846e 0x15da698c5831a5f 0x342a2bbc49909ca 0x16aa685c54f09c2) (w 0xefc2fb84cb0076 0x10443b286b90ef6 0x1322699c64f186e 0x59c2c04d3581de))) (q (q (w 0x1264272852b1a6f 0xf0c4924d398d42 0x222c26380ef1a77 0x1ccc3c585449a7b) (w 0x104428b84b89a7f 0x350e35c8c291a83 0x351607b82a90591 0x351e28f89630971)) (q (w 0x12e433b801d16fd 0x1aa436880e496ff 0x352e1758cfc9a93 0xedc49c844107e9) (w 0x353e10781869a9b 0x354613582690901 0x2bb26a9c6ff030d 0x83c06f80e101b2)))) (q (q (q (w 0x2bb603781dd03b6 0x32e26aac1030255 0x5b40984d5781ea 0x20126adc4e71ab3) (w 0x235a6aec7fb0a76 0x228c402431f863e 0x358660b88029abf 0x214a6b1c92d13d9)) (q (w 0x159a6b2c47d08f2 0x3e46a44d678a36 0x135a6b4c0f501ee 0x14b42be4d6b8a9e) (w 0x14042b34d6d8926 0x8f431a4d6f89f6 0x192c6184d718466 0xb840df8a069863))) (q (q (w 0x35d618c86769ae7 0xb1c162803b01f9 0x13402884d09aef 0x10c02384d09af3) (w 0x271e1e989c69af7 0x35f6332853f0d05 0xf2a6bfc89d0d09 0x15044714d818ec6)) (q (w 0x122c20c4d838a7e 0x107c2b54d85892a 0x14242ab4d878ada 0x362623288e28aaf) (w 0x362e35a87110369 0x2192284c5090ab1 0x16f459c4d8d8cae 0x363e1e085a89673))))))))) (q (q (q (q (q (q (q (q (w 0x10426c8c4771095 0x8843204d939996 0x1aa435e42218456 0x2b9e57381848457) (w 0x365638c870d0365 0x2e1a6cbc4770c69 0x36661b683710662 0x291a4e9c9cf13a5)) (q (w 0x58c1be4d9b88ee 0xb2432885a69b3b 0xcf44984d9f8352 0x42c2694da1835e) (w 0x5b427085809b47 0x8bc11681489b4b 0x36a616f8a269b4f 0x36ae0838d7b0251))) (q (q (w 0x36b6396877f0a41 0x6c57344ff89fe 0x28405e4ae7856e 0x128a535c08114d6) (w 0x36be22983df0c1a 0x17f434184410c5d 0xe2c15a85969b63 0x15041db84c69b67)) (q (w 0xefc665876c9b6b 0x60415b4db7877a 0x36ee27189189b73 0x1da26dec0c91a91) (w 0x181a6dfc5390a6a 0x23d434c4dc1846e 0x37161c289249b87 0x371e1d284e90975)))) (q (q (q (w 0x372615080f5058d 0xf726e5c53b1111 0x16ec2d84dcd808e 0x37460bd81de9b9f) (w 0x374e3b4875d0795 0xb126eac10905ad 0x6a41624dd78b3e 0x376e0d481dc9bb3)) (q (w 0x30726ecc2a11bb1 0x17844714c1d829e 0x377e0d48d569bbb 0xb526f0c3130e39) (w 0x772512c2d3144a 0x1ae46c04de380d2 0xb641da86aa9bcb 0xb243298c488d57))) (q (q (w 0x37a625686549bcf 0x19526f5c76b0ca9 0x3dc2644ded8cfe 0x277602689dc9bdf) (w 0x4b2604c2e31811 0x4240974df18206 0x37d65ff84ca9be7 0x31226fbc9830589)) (q (w 0x36e26fcc0f51566 0xcd44714dfb862a 0x37fe26282ca9bfb 0x6c0c14e019472) (w 0x85410e85929c07 0x101e04784069c0b 0x2c4e0d48b131235 0x238a585cb0b0791))))) (q (q (q (q (w 0x38261888e078632 0x2352203c4e3080d 0x382e15488d58d5a 0x280a115c22b00e5) (w 0xdc2501c3c701f2 0x5441b74e0d842a 0x384638187189c1f 0x145c3394e138306)) (q (w 0x38046ef4e158cc2 0x1bc0ef4ddf8352 0x385e06d8bfe9c03 0xcdc5898dff1bed) (w 0x257c3044dff8352 0x386e02883de9c33 0xdc270ec5fb11c5 0x5ec3be4e1f856a))) (q (q (w 0x197c33a4e218bb2 0xef466284cc9c47 0x14ec60b4cc588ee 0x389e19b8c7e9c4b) (w 0x159a714c51513b1 0x38b623b8e2b8a76 0xf7a717c46f0c6d 0x35c5f4404b8096)) (q (w 0x2532719c0dd1c63 0x14542b3494d8a76 0x38de28d8a649c6b 0x16424edc53b13b5) (w 0x249271cc59517e2 0xa8c15b4e3b81ae 0x38fe15382c49c7b 0x390629e86010d05)))) (q (q (q (w 0x249a721cb3f0d69 0x14fc4924e459696 0x392628b8b969c8f 0x2e1c1b84e4b8716) (w 0x5dc13381de9c9b 0x2bc657884809c9f 0x39460be83950b29 0x6ac729c3c71471)) (q (w 0xfdc211856e9cab 0x1745574e5788da 0x3a2557c27b00ca 0x1bec0ad4e598666) (w 0x397608e81de9cb7 0x195272fc2391bc5 0x147c3394e618552 0x399603783f69cc7))) (q (q (w 0x3972733c49b0af1 0x8e40ee4e5d8b1e 0x1c640d386ae9cd3 0x39b6138836a9cd7) (w 0x19ca737c0f51115 0x222a738c66109f2 0x145453a4e73822e 0x19d273ac56b0ada)) (q (w 0x1c6273bc6630626 0xb7416a4e798bfe 0x39f610888e29cf7 0x39fe2c1838b15c1) (w 0x3a0618c826d06d5 0x3a0e31a82130c5d 0x15ba742c151196d 0xcc6f34e878a32)))))) (q (q (q (q (q (w 0x1c2a744c0f5006a 0xcbc1b64e8b8e2a 0x19cc20f862e9d1b 0x11141f74e8f8bbe) (w 0x17643174e918882 0x3a2e74581b49d27 0x3a5653a85df0c5d 0x3a5e19c83330e39)) (q (w 0x12ea74cc4a51a8d 0x19242d34e9b804a 0x3a7e2fb89bf1d3b 0x2eca750c1a91a89) (w 0x90431a4bb38a3a 0x3a9629a84109d47 0x280a753c0f90d5d 0x9042d34ea98362))) (q (q (w 0x6ac6c74eab8472 0x24c40e782b69b1f 0x35da756c2a106d6 0x138c6314a8d951a) (w 0x3abe10e863698c7 0x22c2758c15f0255 0x54c63748b18716 0x3ace2718cfe98df)) (q (w 0x77275ac0e30d5d 0xf2c01a8eb7807e 0x112c22086349d73 0x3af601e8dbc9d77) (w 0x3afe252888b098e 0x39475c80c9197d 0x10443b486db0eba 0x4c0be81de9d83)))) (q (q (q (w 0x3b166e984ca9d87 0x132a763c01f03bd 0x3b2e4458ec9888a 0x1c72766c1a70d59) (w 0x1ad411c82f7042a 0xdbc1b881dd03be 0x3b3e08b811901e6 0x75c08e8e0d030d)) (q (w 0x30a425c4e0d83ba 0x18d4318842107fe 0x1ae43838e0d0b46 0x132c75d83c70d6a) (w 0x37c2528ecf1116 0x132a768c27101b2 0x30cc35c8ed3878e 0x2a442ef86369dab))) (q (q (w 0x3b6627c8b969daf 0x3b6e3ab84110732 0xf1c0ee8031197d 0xbe41b54edd8356) (w 0x164276fc73105fa 0x1da41c884b907fe 0x222c26584450a06 0x36406f84a51d9e)) (q (w 0x1ad43578edf0caa 0x36406f84a51daa 0x141a770c5831dba 0x2cd425c43018602) (w 0x45c7654b358722 0x145c17e876906da 0x198c59283110caa 0x129435a86af0e3a))))) (q (q (q (q (w 0x3502765c0d901be 0x19526a0c7570732 0xf0c45d44fd89fa 0x129476a84111a7a) (w 0x34f622388be9177 0x1cb2771c541098e 0x9747654ee5888a 0x395459a8ee104ce)) (q (w 0xabc770c4a50b06 0x132c02d8eb69dcf 0x3ae2774cc330d72 0x129444584cb088a) (w 0x129477487631d9e 0x1042775c0d901be 0x2dd44ad83b70a2e 0x3bac562838b12ae))) (q (q (w 0x36406f84a51dd2 0x3bbe6e080e89ddb 0x1c62778ce970a82 0x1a12777c7af1dde) (w 0x10446e08b350c92 0x2cd43994ef38f6a 0x181c18187ad0ca2 0x1c7c09b80e90cce)) (q (w 0x19d2779cef30de6 0x76c324858b0622 0x1c2c0db8ecb0e32 0x46407986af0d5a) (w 0x97413380d901be 0x1c6428b8b249deb 0x145c5c14ef78ed2 0x3bce7798d3e9df3)))) (q (q (q (w 0x47c1b283671df2 0x11146f28efb80b6 0x2c8c77a888b0996 0x189406c80df094a) (w 0x3bf6776825d04ce 0xedc35c87790901 0xe2c5ba895b077e 0x36406f8efd158a)) (q (w 0x3bb6776826f0c4a 0x222c76782711005 0x3b3a77ec0d901be 0x2c8c06c80df1dea) (w 0x3ba472584109deb 0x36406f84a51dd6 0x3bec3574eeb9646 0x9c4133825d1dee))) (q (q (w 0x3bd426584451dd6 0x36406f84a51646 0x3b9e7738eed1dfa 0x15ac21f85130ed1) (w 0x12942b684c71b0e 0x345c5ba856e8a27 0x1abc28985391b7e 0x144e0a880f31866)) (q (w 0x14e402d806f1bc9 0x144c44584cb023e 0x3b9c7708151094a 0x144e06c80df055e) (w 0x1d8c2088e4b0795 0x144e28987ee9dc3 0x19d2773c6b91dc1 0x5dc3be4eeb8bce))))))) (q (q (q (q (q (q (w 0xcd419b8d1f0e32 0x377c53f86af0662 0x2dd47734d1f9caa 0x37c2228de5158a) (w 0xd940ee4b7581b2 0x2d840d3805b0596 0x37c06c8d1f16ea 0x222c2528c49088a)) (q (w 0xcd45434d1f81ea 0x144c68f87ee9ddb 0x193418087308a27 0x22ec28b86610caa) (w 0x160c7288b350d6a 0x3cc07782af094a 0xbf439843019116 0x347e56587f285fb))) (q (q (w 0x3bd645f87f5068e 0x76c0ef8233036d 0x3bee29684189def 0x111c77a4efd8a4a) (w 0xc0406f8b231dce 0x131c07580ef01e6 0xc0628984a51116 0xb4a77ac69f06f5)) (q (w 0xbe433b4eff85b6 0x13e428186550e62 0x2cd406c88bb0d6a 0x12942c18e551ca2) (w 0x347a45dc301055e 0x347e265834701d6 0x132c780c03f03b5 0x3bda781c0f300b6)))) (q (q (q (w 0x1ab4265870b0232 0x37c2528f0316ea 0xab454e4f0581b2 0x163433c865505f2) (w 0x13e428184b90b1e 0xbdc3698674953b 0x1c7430380e905fa 0x197c0ad87c904e6)) (q (w 0x144c3fa42fd82ee 0x75417e811e9e0f 0x1bf46198ee90f5a 0x150420887330eca) (w 0x36406f84a50a7e 0x163c49d42fd9e0a 0x3c1425282fd0972 0x111468f42fd9646))) (q (q (w 0x2a7459182fd1a7e 0xabc06c8f0502ee 0x198c18e42fd894a 0x163c3a0867b0ce6) (w 0x146c29c84b90822 0x3c1c5918a9d05fa 0x22ec06c8f0502ee 0x144c15784a50602)) (q (w 0xc063a1834485fb 0x1ab41208681054e 0x39546ef8a7f0592 0x37c07a888b0352) (w 0x360c18048bb81b2 0x5dc11a8b350e2a 0xb2c32882a703ba 0x69c196805b1e06))))) (q (q (q (q (w 0x129462488bb16ea 0x144c17e80f51116 0x381477542fd8fde 0x33da180c53f1982) (w 0x238c3d085138cc6 0x19d245dc5170e5a 0x7f40db4a9d8cc6 0x3bdc6a7818703ba)) (q (w 0x2cc45c38ece966b 0x2dd607780f30d6a 0x7f410a834906d1 0xda66a7818703fe) (w 0xc44331851f0ced 0x16841338b871d96 0xda40ed81df034a 0x1c1c59a87f516ea))) (q (q (w 0x1ab435a870b0e86 0xabc06f81170232 0x3cc07780f505fa 0x2dd625284c71116) (w 0x201434f82db105d 0xc9c67bc37d06ee 0x1c4c77b4d1f868e 0xae2765c4111bbf)) (q (w 0x33da547c171151e 0x96c05480b5159a 0x2a3c0ed81df0466 0x15a449d8347064e) (w 0x12e420e8425084e 0xef41e18d430a3e 0x1b3c3858707166a 0x45c08c86ad0d6a)))) (q (q (q (w 0x3bc0798b7501be 0x129444584c701ea 0x1042213c2fd055e 0x30cc6148b450882) (w 0x1952077c4c501de 0x15a617c80e90b3e 0x144a2cfc0cf0605 0x2e1c13385138622)) (q (w 0x1e9c3fa8ed11d9e 0x1c2c35a8707166a 0x3cc06f80d90d5a 0x12dc1f982af01ea) (w 0xdb2547c4c50232 0x76c19986670ad2 0x1fd47678d4f170e 0x102c28c85698a8a))) (q (q (w 0x45c21384f9151e 0x1c1c59a84a50f16 0x364356870b0d6a 0x3d407980df0232) (w 0x1202547c2af05fa 0xda40ef826f04e2 0x103c29f8b450fea 0x13140778dbf1852)) (q (w 0x1c1c3b887430d5e 0x3d407986ad0d6a 0x45c2b44369855e 0x1ad43838b350f16) (w 0x3cc08c86ad0e16 0x10742b782af01ea 0x12e41b4840b081a 0x109c17e84a5151e)))))) (q (q (q (q (q (w 0x46408b80d901be 0x15a60b387fc86d3 0xae431982db132d 0x2ec0b881870432) (w 0x52412d809903be 0x150419385691a3e 0x13e420884410896 0x19e204cc2af0a22)) (q (w 0x61c05dc219042a 0x15a468f825b03be 0x12e407785030a7e 0xabc2528dbf0132) (w 0x12e204cc0f301ea 0x151428f893b084a 0x3be206840b094a 0x345c25c841d0add))) (q (q (w 0xda404c840b01de 0x1ae4357878b0e0e 0xbf425286ad0d6a 0x3cc06c80df084e) (w 0x3c0a04cc119022e 0x1c2477486b91a9e 0x199c2d1868481df 0x353c5c3836503b6)) (q (w 0x19fc1b543698e0e 0x16840c38655042a 0xda40ee81df1dbe 0x111435a8de50e0e) (w 0x9c43818eee86d3 0x83c12e8d4f06ca 0xda41e38f031d72 0x1d8c2658445023e)))) (q (q (q (w 0x167454a436981de 0x3a5c33380e906da 0x19524cbc267170e 0x383476f867f0b42) (w 0x3794383899706de 0xda402d811d0d6a 0x1e542a287f506d3 0x3bc208841f1cca)) (q (w 0xabc17e80df01b2 0x129404c84cb088a 0x345c25b842709f2 0x3bc21384cb088a) (w 0xbf406f80d90132 0x37924cbc4a5055e 0xcdc6ff82cb034e 0x12dc20f8e650fea))) (q (q (w 0x111427c8545132e 0x3bc3ca84270996 0xbf406f80d90132 0x111420884a5055e) (w 0x36404c80ef0996 0x129415782fd01be 0x3bc68b842709f2 0xabc17e80df01b2)) (q (w 0x129404c84cb088a 0x1c1c59a4997884e 0x2a3e35686b50e16 0x3b6c03783bd077e) (w 0xda25bac545081a 0x111429f8411070a 0x37c06c80ef0996 0x132c2228b75094a))))) (q (q (q (q (w 0x37c06c80ef0f2a 0xe146f24369894a 0x37fc16581a70822 0x132c222853f066e) (w 0x2ec0ef4b75894a 0x684153871d170e 0x1db435a8aed0caa 0x3b6c03783bd077e)) (q (w 0x2dd42a2840d0a06 0x132c22287f506d2 0x2640778795084e 0xabc17e80df01b2) (w 0x2ee25289970972 0xc7410a821103bd 0x353c75c43698cc6 0x1aa438283c71e06))) (q (q (w 0x3bc3b187370e7a 0x1bc20e83988e7b 0x1fd40a8811f0ade 0x26407787570176) (w 0xabc17e80df01b2 0x2ee25289970972 0xabc077851f0821 0x132c22284f9094a)) (q (w 0x265e06f80d9094a 0x1034212893b0a89 0x1d5c26584450732 0x12e415780ef0f2a) (w 0x14fc2084cf7894a 0x77c10b80b69a3f 0x1954153871d04d2 0x2a468f85450a06)))) (q (q (q (w 0x1c1c0ad8b350342 0x2bb436786f70e16 0x47c3b686ad0d6a 0xef41c283e7077e) (w 0x265c25c8cf700de 0x3bc3ca84cb088a 0x129415780df01b2 0xd4477a40a986be)) (q (w 0x21e419382db02ce 0x772367c83110da 0x2b724cbc1db1a9e 0x2b7631b826115de) (w 0xda2576c6590ffd 0x15bc339867b023a 0xe6439e841d084a 0xabc07787570996))) (q (q (w 0xe14208436986be 0x345c25c83690e7b 0x3bc05d80a90a6a 0x36404c84cb088a) (w 0xabc252842701be 0xfa4614409985fa 0x2643f740a9802e 0xe642b084b88133)) (q (w 0x1abc01a83bf023e 0x2ee2528dbf0ea6 0x1cfc18e81fd0689 0x3be35686b50e86) (w 0x26417ec0e10fe1 0xbdc120833e8133 0xda645188bf1112 0x1042213c6b50e61)))))))) (q (q (q (q (q (q (q (w 0x14fc2a0865f1d32 0x38360a8856e99ef 0xb52767c3191dd5 0x2ca41e54ed185be) (w 0x3ba604c87d49dbf 0x2742775c2df146d 0xcac52d4eef8482 0x3c0e2a584189deb)) (q (w 0xba4782c32714b5 0xba447f8f049e0f 0x1c4c59a4f0586be 0x3c262c2876d0dfe) (w 0xb5a5d5cbab0b65 0x19644204f0b85be 0x22ea787c8191e1b 0x3c4628b88e30622))) (q (q (w 0x1c52789c3111539 0x2492289c7970a26 0x32b23cbc38d076e 0x19643674cad85c6) (w 0x205c1718a348d9f 0x1b3e367881d104a 0xdfa51ac8c50255 0x1a7c679c38119e6)) (q (w 0x3c56174816d146a 0x213443785bd0b69 0x131c1da8f051e2a 0x3c663f88f17894a) (w 0x3c6e1e181a511c5 0x3b1a659ccb30e31 0x57c7834ec7802e 0x22e617188b89e0f)))) (q (q (q (w 0x16d278ecf070fe1 0x270416a4f1f838a 0x2d8e0098b629e43 0x3c8e009801b03bd) (w 0x1a3c47a8da70c85 0x59462b869b05b2 0x1f6c3de87eb093e 0x3c2a792c7e50fda)) (q (w 0x2bc41fb4f27833e 0x237c4148f29876e 0x20bc41a81610d36 0x147c28b8f27106e) (w 0x9bc138819f1e4a 0x6c79181db04b6 0x12dc2888ebf0026 0x1294263888b01d6))) (q (q (w 0x1a6c46f87f69e4b 0x2daa793c1611006 0x21bc438884d0b82 0x147c28b8f291e4e) (w 0x67c0d487d5100a 0x3c8c0ed826f04e2 0x144475f80130036 0x129426383b5096e)) (q (w 0x1c2c77b4b6b9e4a 0x168c1618eca9e4f 0x145c45f8889088e 0x3b2e0ed803d0a3e) (w 0x3b2a794c6591e0d 0xabc75f80130036 0x26444584a5098e 0x10fc223862e9d97))))) (q (q (q (q (w 0x3cb612f87189e57 0x12e4263801d1d79 0x26475ec4a51116 0x3b2e76582af1e5f) (w 0x1fc2798c0e31c2d 0x19942084ecb9d96 0x1a2434384471e67 0x3cde10981de9e6b)) (q (w 0x1294263803d1c2d 0x340270bc0e31116 0xe2c1c287971b6e 0x2a3a79cc0db094a) (w 0x3bda547c01d0716 0x2ffa79dc3e9077a 0x2e41154f3d81c6 0x86c7a0c1df1e7f))) (q (q (w 0xcec5974f438422 0xa840b98898965f 0xcf438c489982f6 0x226415b88890636) (w 0x3dc07186af165e 0xf47658e170542 0x264252888b098e 0x3d163868ef69d97)) (q (w 0x9840ee823d0c65 0x3d1e2dd8b908c67 0xef47a4c7650ef5 0xb8c0954f4b876e) (w 0x20dc462816d1e9b 0x23163f6884710e6 0x3d3e13582610e31 0x3d4628f85170ed1)))) (q (q (q (w 0x2102134c2691e59 0x20c443687e7142e 0x8cc11581da9e5b 0x3d4e357871904d2) (w 0x6da71ec3131c79 0xbee10082fb1652 0x2a3e1de83e9151d 0x772594c0b504f9)) (q (w 0x3d4c0eb4f3f9e7e 0x3d5e18d8f5594d2 0x12dc3a686710f25 0x32404c8f3c9eb3) (w 0x222c25284c7007a 0x9c420f8cb49e7b 0x3c8c1fb8ef704de 0x12e475f80130036))) (q (q (w 0x12941db83bd151e 0x3d6e0648bfe996b 0x222c25284c7007a 0x13ac0b589189ebb) (w 0x20743ec881b0f82 0x3c8c25c826f1e4a 0x26465a8f5d003a 0xf406480eb1d96)) (q (w 0x3cf444584a5098e 0x2d4317827c82d7 0x6da2c5c1d50b16 0xedc1de84110e26) (w 0x208c34f88de836f 0x207440d88f90f83 0x161c57f8f050bb2 0x6dc46287d50d9e)))))) (q (q (q (q (q (w 0x14443fa851f0a2e 0x3c8c0ed84b90466 0x3d74009801d0036 0xf40758ecb0132) (w 0x3cf444584a5098e 0x2a9c0eb416b82d6 0x237e0d48cbc8d9f 0x23e66958f4f03ad)) (q (w 0x1b3a48cc1a103ad 0xadc18a830f170e 0x1cf425c4cb58542 0x36dc32a8f510cc2) (w 0x1cf61db84a50542 0xedc39e8f5112ad 0x38c35786b9094a 0x2ca239ec0f701f2))) (q (q (w 0x1c62782cf4103a6 0x19541b582ff066a 0x237c0ab877b04de 0x32d418b81731b32) (w 0x3cfa46fc6f90542 0x195404e8663154e 0x339c3bd840b0892 0x1ae43b186b51bca)) (q (w 0x19ea553c6af0d92 0x350c25c8d99884a 0x1c62792c6af1ea2 0x198c4988f3d846a) (w 0x1dec5538655039e 0x5cc15a8f250786 0x1ad435784a50542 0x3d4c7aa8aa69ebb)))) (q (q (q (w 0x3d7415b83130636 0x129415088df02b2 0x2a9e35786f90d6a 0x5642248f531e81) (w 0x3794673809d0626 0x2c8c15b8cb519ca 0x2a9c0bd8f591a32 0x1d8c36486f90e7a)) (q (w 0x38c35c86af0d6a 0x3e407b80990542 0xb0412187188e7b 0x1fc215fc2a7057e) (w 0xbfc32a4aa785d2 0x193433942ff858a 0x1cf404c8ebe996b 0x5ac44584a5098e))) (q (q (w 0x198c6a8871e9a33 0x104439986550ee2 0x107c7a885170ed6 0x12e479183b707ee) (w 0xb040d481a1003a 0x346400d801303b6 0x12940b5888b098e 0x2dae5b587f08ee3)) (q (w 0x2dac3fa8f190fa9 0x96c07580990ee2 0x76c0d4819f1e46 0x12e4288801b0026) (w 0x131c39e8d19003a 0x12940b58ecb1116 0x238c379859e8ee3 0xedc7258ee10ce2))))) (q (q (q (q (w 0x354610984a50972 0x209440e87c11035 0x1fd43ea88ad1e2e 0x19246a885d916d6) (w 0x1dc47288aff1642 0xb0c0d482c10a22 0x12e412d819f0342 0x7400d8f2303b6)) (q (w 0x131c39e8d190026 0x5ac44580eb01f2 0x5ae7658099094a 0x349239eccfb0971) (w 0x131c01e873d076e 0x350239ec4a51116 0x38c665843f083a 0x1cf428d84b90ace))) (q (q (w 0x129444584c7007a 0x146c0b5473d82d6 0x1dc439e8f2e8ee3 0x1dc60af8d108e7b) (w 0x3d5420883131df1 0x159c2f3843f19ce 0x146c5918a5d12ae 0x38c66580db0ec6)) (q (w 0x5ec44584c7007a 0x1cf40b58099094a 0x1f0617482b88e7b 0x5ac04c851b1d79) (w 0xfd41cc416b8e7a 0xe141df87968e7b 0x206e2758c448f2f 0x76a5b5c0351e01)))) (q (q (q (w 0x2dac265803b0062 0x26864d080d496d7 0x21c44228a171069 0x18da50bc7eb10fe) (w 0x311653a8411084a 0x37d267dcf2d10f1 0xa8c7aa4d19888a 0x16ac12086089a83)) (q (w 0x36dc3bd81a91bb2 0x10342818edb0caa 0x1ed425282a1081e 0x37d675d85e89aa3) (w 0x3cec2654ebf8822 0x19e42128c2917fe 0x1c2c158864d096e 0x12941598b6b0d5a))) (q (q (w 0x3d42765c0db01c6 0x12945b586af1a32 0x12e468cc0db01c6 0x3b2e25282b31d96) (w 0x339433d84251d7d 0xc5c5928b871df2 0x140c32a4ebf8f52 0x132c3cb8db71e03)) (q (w 0x129406d80e317fe 0x20e447f881a9b6f 0x373a78bc7dd107e 0xad433d4dcf8c1a) (w 0xc4c7ab8de49e33 0x2ffc79284cb056a 0x1d5c6db83990816 0x3b2c06d80e31996))))))) (q (q (q (q (q (q (w 0xd1c34a4db7894a 0x17a433d4f179e2e 0x1e9c32a86631e9e 0x1d3c3aa87530b0a) (w 0xfd40ee85ab0732 0x112c26580310076 0x38c69f84450882 0x2dac15a8173096e)) (q (w 0x228c77c8d99094a 0x12dc6db8b6b056a 0x2640b584a51d96 0x1e9c4b385e89e4b) (w 0x291c3b283bf00be 0x14e429a867b084a 0x2dac0b982b51e4a 0x5ac07184b71b6e))) (q (q (w 0x132a6dbc4a50132 0x1b8c792c44501f6 0x129466580070822 0xfca003c0db01c6) (w 0x22ea796c3bf00be 0x22ee28f825d04e2 0x22ec1b58e970a89 0x146c3b287330f16)) (q (w 0xdb245dc51f09f2 0x1bec3a381570692 0x1e921a4c71d0406 0x1954797c5e90ed6) (w 0x9741a48663153a 0xec0ee85ab04de 0x15042658c8f0062 0x22ec22284410896)))) (q (q (q (w 0x22ee28f851b094a 0x17a40d583c71485 0x197c32a86750ed6 0x1ccc3d3878b0a8a) (w 0x146c2528f510eca 0x19d2521c51f09f2 0x20fa647c6551e5e 0x3c5a797c82f1622)) (q (w 0x285e50b8f2f0d36 0x1c641a1c3431549 0x19543b587450dda 0x285c31782610cd6) (w 0xec46281dd0b56 0x150426580eb0062 0x290c22284410896 0xad40038f2d1176))) (q (q (w 0x13e428f8d1902e6 0x3b2c6db84b90a36 0x5ac299809901b6 0x179c6a048bb894a) (w 0x37942c1877d0caa 0x255c20785030996 0x36c68c800717fe 0x5ec5918b6b01c6)) (q (w 0x5ac04c84a51176 0x23160d485aa9177 0x68449882351e7d 0xa840b9809d19be) (w 0xada363c6a90d8e 0x195433186c70cde 0x237c0ac88c50eda 0x1104226844b07de))))) (q (q (q (q (w 0x12dc28f8f51088a 0x1abc35a8ccb0a36 0xcb406d86a90dea 0x1b1e07184a50542) (w 0x3be40d482b511f1 0x140c6a886550eda 0x38c06d86af0d6a 0xa841968ccb19ee)) (q (w 0x246438e48df894a 0x55415a831304d2 0x10942b78ce50cf6 0xa842088545083a) (w 0x37d433d48f98f2a 0xa8415b817303aa 0x8d40eb49198816 0xc6c38e81a11262))) (q (q (w 0x19543318919056a 0xe641fa88c50eda 0x102c22284410896 0x12e475f88df11f2) (w 0x1ea467b86f50d8e 0x1aa435a86af0eae 0x5ac04c80db1996 0x1294150832d01c6)) (q (w 0x8d449846c79176 0x1ad438e81a1126e 0xadc06d83130636 0x38c19686c702f6) (w 0x1b1e25288bb0542 0x132c50783e91669 0x1f9427887ea9177 0x1c3e3878ef689e3)))) (q (q (q (w 0x265c1cc87550e0d 0x132c018803b07ea 0x237e00084450882 0x17c4cb803b0995) (w 0x1d945238707077e 0x22ea47cc00111be 0x22ee06487070e22 0x12945ff8a8f0995)) (q (w 0x1d9445d8919803a 0x129400e838511f2 0x285e00e8a471177 0x37b4521c0f7153d) (w 0x5c0ed4a8f8552 0x2a7e6a286b9003e 0x20944108dcf1045 0x4c1fb481f903e))) (q (q (w 0x69c01a89969043 0x2cd613886369047 0x2a7c3ac81a90795 0xe64384874f1046) (w 0x1a5a411c40d1db6 0x16a42fa865115ca 0x2dd2572c1a9118a 0x2b0e19b8a431586)) (q (w 0x1a525bac01d1ad2 0x35a42654d19865e 0x35465b18d489a83 0x352217fc2a705fd) (w 0x2bd432a4db7803a 0x35145b180e495eb 0x32c57a8a429bdb 0x7454f86b90342)))))) (q (q (q (q (q (w 0x1dac47c8a9f8e96 0x14ec29c84111b7e 0x36042654af58a6a 0x19241968d69153e) (w 0x12941c28e990c9a 0x5ac29d85390d8e 0x129457a801d039a 0x2bd60e686c702d6)) (q (w 0x7f457782151559 0x1d8c39c8713063a 0x36f426583cb0eb6 0x1b5c38281868e73) (w 0x2dac07282151b03 0x19ec3318739000a 0x22ec50b84251d32 0x1b1c04c84a515ea))) (q (q (w 0x7340b585350a72 0x200a39cc01d096e 0x8640c34af593be 0x129439c8ca29beb) (w 0x195417c871a8e73 0x37d437f87050b0a 0x285c2818e711df2 0x2dac002801d0132)) (q (w 0x7340b586c711be 0xfa4784471b894a 0x32406584cb0caa 0x1b1c04c84a51232) (w 0x195248cc01d039a 0xe64065874f0b0a 0x285c28189191a86 0x264363816b094a)))) (q (q (q (w 0x246638d801d039a 0x1c6c48c8f5b1d91 0x73404c801d02d6 0xc44cb471b894a) (w 0x3ae448cc4cb0076 0x132a6a1cb6b1a9e 0x1d7c6a18f5b0796 0x15143c5878f0e02)) (q (w 0x10341c284251276 0x264252871b0816 0x12dc0e686c702d6 0xba43ed471b803a) (w 0x25cc15c8ebf85b6 0x3b2e39c871a9d93 0x1cb438284451231 0x407286d10dae))) (q (q (w 0x313c69f4919800a 0x32c2228dd31e96 0x313e7ad8d490996 0x1c4439986b71e49) (w 0x4c00d8ef70e16 0x1ade48c8c4f0006 0x3b2c25c84f90a3e 0x5ac04c86c7094a)) (q (w 0x208a627c739039a 0x3e447c84cb077e 0x734363816b094a 0xd1417b86769047) (w 0x140c32a876d0e96 0x87466048f99a7e 0x23e429f88a31276 0x32c6a28a430342))))) (q (q (q (q (w 0x132c22288231a92 0x1b1c0b584a51ad2 0x313c39c81cd0132 0x2a7a411c01d096e) (w 0x1c043b7875f1a86 0x15143c5878f0f2a 0xe14212893b003a 0x1294411840b081a)) (q (w 0x1ce40e686c702d6 0x21c23afc4b7189e 0x1dbe436886f1b9e 0x208e27c851f1a7d) (w 0x360c342826b1b81 0x352415382bd1e46 0x6843d98a8f0caa 0x37b43b2876b034e))) (q (q (w 0x197c28f8f510db6 0x26436384a519ee 0x23e60e6816b09f2 0x1ce40e6816b1046) (w 0x1294627875f0972 0x28d478a876e951f 0x1fa23b7c8ad05d2 0x1f9c3f58a359b9e)) (q (w 0x1c7a3b7c76f0fda 0x19543b686f30b3e 0x9ac317866b0ce2 0x167c3b7881e8b3f) (w 0x68416082c30fea 0x3c8c5b1825b033e 0x1ce404c86c71ad2 0x150422584b909f2)))) (q (q (q (w 0x3ac220875f07de 0x5ac54784450996 0x167e2528c4f039a 0x39239cc663156d) (w 0x291c36d8a0f0192 0x353a3afc01d0822 0x1b5c5b58edd0e0a 0x1b1c25280e51a92)) (q (w 0x75a382c1cd0132 0xae41bb817104b6 0x20dc0cf8efe8edf 0xd1c75f8af50ede) (w 0x1c1475087f11e1e 0x2b7433d814b061a 0x1d7c20e84250ade 0x129428d8ca3003a))) (q (q (w 0x14e42cf86c70132 0x7340b585350a76 0x207e45687d48edf 0x111446f8f5b0995) (w 0x2c4443848df8816 0x27e45124a8f905e 0x1a6c40d49f986a2 0x1fc432c8cfa944b)) (q (w 0x2b7632c87e6956f 0x14443f887f51e52 0x197c74c8a170972 0x129455b853f0a82) (w 0x7340b586c70132 0x2646a8476f8ede 0x351450181cd0d8e 0x167e3b7859f0352)))))))))) (q (q (w 0x4ac02983f5118d 0x69475c476f824e 0x1af438a87591407 0x3d6c03984cb0d7e) (w 0x2ade5b581d703be 0x1cc2658a0303b9 0x1b6407280050192 0x1c1c3ac86b30d86)) (q (w 0xd9c55b81870dfe 0x15bc33d81530632 0x285c45d841d084a 0x14d429c86c70132) (w 0x73428d8b2502d6 0x1294651801d0b3e 0xeb3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939239942),(16,7674638256168252850309),(37,1035941177416278159),(49,8412530502476195242009),(76,92364815900697),(84,30225949715258441121996806),(93,136129065584868617096531039755527233093636),(103,155037179535383),(116,69826370846779),(119,2555742085427971425037309714677764),(157,14698070163),(181,756656420283916329),(205,125355601207437),(219,1825632288867770111421064421892102),(257,220455974060076),(260,105565801316527),(272,8892402627796626940069),(274,9445818464106941382829),(277,21761550277852453192908804),(285,30239925592079),(287,990910679573176521),(298,131403989049519),(308,1783457341564592145),(314,508967235931873297),(323,72845455265533976401526924),(335,5192891141994123632034088530215056),(342,14351828127814722674706),(351,980481758603432138102689423374),(381,5963278512146756822074980332527622),(382,12080291865),(383,441397847418920998),(384,21103969137150695109640262649461071927),(387,864795044384964763),(399,869298644079485097),(406,391858251249369095),(417,432886028566170838442820860875521208500242),(419,106115690905654),(420,20937288205884716693054847531952046096),(422,140200686117036),(436,11732701239715171926070),(465,1031445275444158665),(470,1031445275444158597),(491,72846304040972138493051015),(497,591805464962424588981524570308),(511,1837528577726980174),(515,70125630574459423940616337),(520,224306412503116),(531,17531416866987303042596868),(535,9445818464106941358256),(551,69824827482127),(552,38387453479846891496267846),(577,123709689569481),(599,14351972260597132320786),(632,42539799104807621242812792598847815704),(638,441403896880578610),(639,3542193743102302847003),(644,1144037465621504206),(649,118781094298211575895801900),(683,1008928926910300366),(692,12953329760),(699,77380144799411771899814089),(706,213861857525859),(709,227489855797359425006805100850754769338636776033599500),(719,450407797197635625),(731,8781695141207319584934),(760,16108069005),(793,4169450593401734242312),(852,213856219611140),(853,7342659925882056720471),(854,216055242866692),(855,218254266122244),(856,77380144857964065150337196),(857,213858904293420),(858,222652312633348),(859,1137474134024493156790548598837397873068679192),(860,224851335888900),(861,508962289740324932),(864,3252489),(865,3318025),(866,3350793),(867,756652571858739241),(869,3285261),(870,3318029),(871,119685796211885209341468708),(873,4021845122763840700453),(874,3252501),(876,3318037),(877,3350805),(878,56631425687559),(880,3252503),(882,833250047998459944),(883,3350807),(884,3186971),(885,3219739),(888,3318043),(889,3350811),(893,3318049),(894,3350817),(896,3219749),(897,3252517),(898,31133529595751342736031748),(900,3350821),(902,3252519),(903,121198576795374533795184646),(905,3350823),(906,216057927548972),(907,14646976032994075500562),(908,217707194990636),(909,252569994701874663862479274025),(910,222105241501740),(911,224854020571180),(915,3285297),(917,3350833),(918,213861052039244),(919,6778658893),(920,14905230450026009223186),(921,216060075294796),(922,27204004159657838140555282),(924,53881573171255),(926,802215371554238147716746117124),(928,3350845),(933,3350847),(934,486444289657053225),(936,3219781),(937,3252549),(938,3318085),(940,3689785711740225765417),(942,3252551),(943,17115838909546661264241328938004414488),(944,3318087),(946,222657145061452),(947,77379554359468630516039833),(948,217709342736460),(949,218259904036963),(950,224307217989731),(951,55616491349509741895876678),(952,1153054008711504025),(953,1153061708514443471),(954,56631627227183),(955,3318097),(957,222108194734179),(958,59380540940324),(962,3318109),(964,3187055),(968,3318111),(969,454900949786730537),(971,27204041057644087159070738),(972,140202833862860),(973,8892371098750474723463),(974,959377234770149510),(975,8892362091551219982469),(977,508962288129548305),(981,72846082639502610793832584),(984,32946549349750620708782124),(987,14647106647829904506884),(988,14647138180724011745284),(989,9371972920119111884869),(992,869298094323564697),(996,69827176046639),(1003,833265441161150488),(1029,8523260544995784310824),(1037,77380144799411770624311449),(1039,106113677393944),(1040,43985364615173),(1041,4649011904372078714958),(1069,9445602263833278414911),(1088,463922444504809545),(1089,1148540514956067020),(1090,101167217877125),(1091,846777897163497605),(1092,8523595838),(1093,51682885672982),(1094,95118830076058),(1095,59379802611780),(1096,69825297276990),(1097,1148536666665377990),(1098,463909248217432086),(1099,463922444504735766),(1100,2576009637333004807194080471728132),(1101,990911775527551116),(1102,67624126308374),(1103,423386197889835033),(1104,34088551882774),(1105,8523579452),(1106,1013428127551529110),(1107,833265447134036008),(1108,60480052568134),(1109,192970331111500),(1110,106113677860960),(1111,77077323035185857238147232),(1112,454910297179234340),(1113,8006751703236677795904),(1114,833201119059836952),(1115,1085494518219350182),(1116,1148524020133732502),(1118,1040450275608436886),(1119,8523726942),(1120,572017632124526614),(1121,968384434159108228),(1122,495452588557656105),(1123,119307280056392),(1124,8523726910),(1125,68010047315148817164320903),(1126,572024229194113079),(1127,2875675),(1128,10805780544),(1129,7969822186296669438016),(1130,3172948079714691497988),(1131,106115355779241),(1132,106115288473640),(1133,101715093749800),(1134,77380144655277889508679840),(1135,136128733115598012824309536224110482489348),(1136,105007722922016),(1137,3320765255823988736044),(1138,968375087236718727),(1139,846777897163530409),(1140,9408924968811891458255),(1141,833250047327371304),(1142,8560262140434176327816),(1143,105015844151461),(1144,118761551667401),(1145,571992890495336480),(1146,140200551833772),(1147,1026904285508378648),(1148,2576118589658353338040721739276329),(1149,72846340790327503502999688),(1150,56631627382820),(1151,88520954478656),(1152,10805780576),(1153,69825498669118),(1154,1144019321397624999),(1155,122060556427411),(1156,572019281996062790),(1157,72846340749789059542712456),(1158,8560158544446727987336),(1159,972883634733392008),(1160,968358042658717828),(1161,118207768879236),(1162,100615582834820),(1163,72845197092194933510815880),(1164,16617276999079299553541261158869303303),(1165,571992890495352870),(1166,508942496047562769),(1167,201766424133708),(1168,33854018585810625662386222),(1169,900803498021822473),(1170,3320765255821304053764),(1171,2140029502323630850052),(1172,32989040255012),(1173,178676679950412),(1174,67627213692964),(1175,572010484829143110),(1176,34088551882790),(1177,7674768860557446594696),(1178,463926291520200745),(1179,454892702644117542),(1180,51682885673030),(1181,8523710556),(1182,571992890495377446),(1183,9445818439364708327584),(1184,8412616123095850721344),(1185,1080989267109191734),(1186,508960090381426720),(1187,633898146676441616215547707565),(1188,9408924972660719100111),(1189,35737685065760),(1190,4685909891719534927897),(1191,67077793128493),(1192,97311141625888),(1193,4686022496003333521457),(1194,83015275585544),(1195,454914145604223049),(1196,1080989268317151304),(1197,328801260268757017),(1198,8412616116498780954676),(1199,201764276387884),(1200,8412616117598292582454),(1201,67076383940677),(1202,131404458352762),(1203,508960089106333704),(1204,4169401049959085973529),(1205,436899746289025041),(1206,508960089106333764),(1207,495452588020785190),(1208,67627213692996),(1209,106115557138606),(1210,12685058222),(1211,6174695484),(1212,50583239688252),(1213,454910296977907782),(1214,4169419059958408093734),(1215,900799097895395409),(1216,990895282853126277),(1217,69825297104947),(1218,436895898602676292),(1219,122606351818844),(1220,247715573369208839),(1221,314473646348514927369418973228),(1222,30240126844950),(1223,75318694191126),(1224,391851654179504150),(1225,67077793423452),(1226,454892702174330888),(1227,88255274414892394825711620),(1228,7674638263316085088398),(1229,6174507059),(1230,3726571094801937383449),(1231,936832844864536709),(1232,9371810785587945980051),(1233,67077793030189),(1234,4649007398023202455628),(1235,8301940157860812161177),(1236,83018967040070),(1237,292766963879641105),(1238,15301746797),(1239,120960776314949),(1240,13825794191),(1241,328789163828887577),(1242,60480052420678),(1243,495452589698629654),(1244,77380661164111953577377937),(1245,77378373727310567045054480),(1246,508946894765105169),(1247,572024230469492830),(1248,106115691372716),(1249,1013428677844263110),(1250,9445602264933327028384),(1251,8523409192380991725769),(1252,972895730301067411),(1253,1153061707440644286),(1254,1153061707843379407),(1255,12953559214),(1256,60480052568102),(1257,9445746381770670342318),(1258,101167216959525),(1259,1144046262788087982),(1260,38387490413869084560539692),(1261,55617339782617703767531593),(1262,7969822193993922060423),(1263,9408924951217289207968),(1264,9445602261634725052576),(1265,77379554481080115515695264),(1266,77380144799411771631329440),(1267,77380144799408473029337248),(1268,9445746396066469306528),(1269,7969898764533436194949),(1270,67077793423420),(1271,127004733988935),(1272,12818833502),(1273,62129185521700),(1274,118761551593565),(1275,508946894630821896),(1276,633902377621486703160067424416),(1277,9445818439364641202336),(1278,1040435979876753583),(1279,463926292795432998),(1280,131398552535110),(1282,77378373745326616365760657),(1283,1148524020201087142),(1284,1013431976379195542),(1285,846777897163235461),(1286,8855473099851636269140),(1287,463918595878494230),(1288,127558852092039),(1289,69826572509278),(1290,72544330876505513857974438),(1291,1115166582181540846382106797690964256437379096),(1292,360328106927792145),(1293,824251651280019591),(1294,508966136420106257),(1295,1040432681274491015),(1296,1148524020133961878),(1297,68009493737162027396350088),(1298,77077913344508113330634905),(1299,101167352111254),(1300,70126220906302428157116551),(1301,1148541614534877334),(1302,828762946816958503),(1303,572019282331623472),(1304,140202632265839),(1305,1080943079768596521),(1306,77077913362491722225729560),(1307,1148519072331563158),(1308,56631627399206),(1309,8855473062466562695209),(1310,72846304040972138493558920),(1311,6494006103054195196039),(1312,8855337954475728314409),(1313,47832917008403),(1314,8855301925678172479529),(1315,30226466255621554296102916),(1316,34156176199688195116933124),(1317,972883634532065416),(1318,9408668240540501065893),(1319,77077913371508819166044296),(1320,454896551270432809),(1321,77380661164109754017374368),(1322,508962287257034793),(1323,4169401060404647960601),(1324,7047444454062500708488),(1325,68916889132204192324452512),(1326,59380406648868),(1327,3136320334185749331972),(1328,508960089106317320),(1329,508960089911697440),(1330,6789217026189180969033),(1331,118210788769887),(1332,31131979875570177766735876),(1333,477901076598062975933941399685),(1334,1787959290313760772),(1335,7121289990348714803263),(1336,1842002487587225644),(1337,463924644199129120),(1338,1837530776884428881),(1339,4685896383670841393178),(1340,53332018855968),(1341,508967237811044429),(1342,69826572492860),(1343,495452590638030889),(1344,3173083187703512612868),(1345,4648863265240792809516),(1346,19042611016973841802141704),(1347,255034388472332383618454306820),(1348,508942496047636512),(1349,141304358510704),(1350,212944427136656475319624056836),(1351,77077286141682859431952438),(1352,5704917069),(1353,279253416822448153),(1354,549493036112388155),(1355,27808430148951558582222852),(1356,15089819488501457166344),(1357,15089819488502061203481),(1358,7248248891),(1359,67959337110776428974768517025991303174),(1360,34088551653395),(1361,4501496501875354673202),(1362,698235057715145910666859528210),(1363,106115288473652),(1364,53332421550148),(1365,572010485097603104),(1366,727939572700668332718904606726),(1367,18610672678221916912980718385530798089),(1368,8043627195132630155404),(1369,45633893752854),(1370,105559626096665),(1372,463924642386993193),(1373,1148536666665377993),(1374,6174507067),(1375,69822679752751),(1376,15089684372816524361732),(1377,21103421477425145446304637160251375620),(1378,3726625152843020312601),(1379,247725470047715335),(1380,175375997321260),(1381,869299193969549462),(1382,12953329680),(1383,105560699969577),(1384,508966137896763471),(1385,14646962519995230396420),(1386,4648867771589467684908),(1387,328785314934104086),(1388,572019282331623504),(1389,2361457992901419450412),(1390,99516003680280),(1391,4648867771589669011500),(1392,62129185767492),(1393,125357748953229),(1394,77380661294669605875671081),(1395,247606143699950350403966746630),(1396,594278925824170941534547869856),(1397,508962289740324900),(1398,1482852),(1399,6174416941),(1400,33853465129440271045066768),(1401,69825297096763),(1402,9408708773487171600496),(1403,33853243727977340482420752),(1404,279253416017141785),(1405,167679415926828),(1406,33852284393686771224117264),(1407,59380406231045),(1408,1040453574210543817),(1409,981902929958609095),(1410,3099395317541934088198),(1411,999917329072070806),(1412,1153061708514517214),(1413,25994783138088232987705348),(1414,19042574141505591390339090),(1415,1153061707239137463),(1416,1148550411030372535),(1417,4685936903971114770473),(1418,118209782145156),(1419,167681563672652),(1420,77380661380308928101482672),(1421,30239858483222),(1422,59380540940356),(1423,247725470584791078),(1424,55531578957860),(1425,6778691661),(1426,6174548027),(1427,982961267046021349965711179794),(1428,413801968990553399821884927436806659604488),(1429,787368252881775604444546121774),(1430,33853944789827131569438764),(1431,69825297080375),(1432,69825297129531),(1433,3431436710868706017286),(1434,508966136890007593),(1435,9445881516150925017278),(1436,1071983720276877513),(1437,1085498367583903945),(1438,1148550411634532553),(1439,56631627014151),(1440,72846340826363998915141768),(1441,14610114074992051601452),(1442,360328107062009881),(1443,55529900974116),(1444,572024229395554336),(1445,6778396717),(1446,10219933115482406223945),(1447,69823350923296),(1448,59380406452284),(1449,30528808408999653504598053),(1450,436892599463755784),(1451,33853944789827131569438781),(1452,12147499101),(1453,108312969494662),(1454,454914694219014180),(1455,436889300592959505),(1456,247720521641435143),(1457,2751774725),(1458,1837528577391312965),(1459,9408879932265995960510),(1460,1040449725718405270),(1461,391858250309730311),(1462,77077913200375332196450464),(1463,132504104681649),(1464,105011884277854),(1465,972895723387936791),(1466,2576101254568499199988359028441129),(1467,14610325770565971460142),(1468,572024229395554366),(1469,15053047628335000698926),(1470,9445818460806795624557),(1471,2474681778305431527296969128165382),(1472,53332622876704),(1473,6174761020),(1474,1148550411634417830),(1475,1819489987478298665),(1476,571992890025566240),(1477,1071984270166646959),(1478,1040453574143320214),(1479,67708037221178442364682390),(1480,1148550411701772486),(1481,972895730502393991),(1482,1153061707239055532),(1483,50583642480708),(1484,1153061707239137452),(1485,1148550411030372524),(1486,1148550412104114353),(1487,463926292258414633),(1488,9408924972109419585729),(1489,1040453574143418569),(1490,999917878961684551),(1491,1824027674583752780),(1492,1783495277937418316),(1493,70126220825214540153864254),(1494,906210194089666827543604756526),(1495,62129185620016),(1496,1148539964663324862),(1497,53331481591825),(1498,436900845800652817),(1499,122060220317767),(1500,122060219670551),(1501,7248511067),(1502,35737349496864),(1503,574473094970082794893887996036),(1504,8560262142083443769477),(1505,9445881515601102094542),(1506,67103352950434537419497510),(1507,7969916788280344584325),(1508,131398552559654),(1509,126452360945775),(1510,8191327264457543311495),(1511,990904630581133457),(1512,1153061708514181295),(1513,2271852728392916064217720206721040),(1514,328780366661992455),(1515,2398355982998862823446),(1516,3800484178484821090336),(1517,463924644064911433),(1518,55531914502217),(1519,463926293332353097),(1520,12027664488512367419431),(1521,277331515718200808123054522372),(1522,463906499438460975),(1523,463901001544548359),(1524,2089231806845254059076751080964100),(1525,56631426162767),(1526,14462814868921438027822),(1527,1148538315999994054),(1528,10773389459995748507652),(1529,77077212210541897152167974),(1530,67077457584181),(1531,1076486768202145926),(1532,123709890928846),(1533,119859250946199),(1534,33853944789819433645621292),(1535,1992356458997280194564),(1536,436900845800595473),(1537,905307647540011140),(1538,508962287794004021),(1539,508962288934920252),(1540,7969961819877565268121),(1541,1148550411634352305),(1542,454910296508121096),(1543,1035941177416278153),(1544,69521536635570077278847113),(1545,77380144830940816776732848),(1546,999917878961954969),(1547,508960090515644448),(1548,7969822190145161535621),(1549,508966138030718993),(1550,508960090381033489),(1551,1035950523265114246),(1552,77380661164111953577476256),(1553,423386198426525721),(1554,463918595744276548),(1555,972878685320454279),(1556,30225949719762040749342724),(1557,508960090515800137),(1558,58337607600936671668854878),(1559,91819355553924),(1560,572019281391935567),(1561,1842020078028251140),(1562,232759931426677612220204130308),(1563,572019280922140745),(1564,454917444139032612),(1565,508946894630887441),(1566,1035925232349929606),(1567,77380144848956865694474416),(1568,53332421566496),(1569,50581897322528),(1570,123314603001751481291939888),(1571,77380144799411771564171424),(1572,391858252256043033),(1573,77378373745326616231542939),(1574,508962287592579113),(1576,549493036112338997),(1577,77380144799411771899830473),(1578,990910679573143685),(1579,77077913344508114605703313),(1580,1071984270166843593),(1581,8117549289861649940613),(1582,1085491219885859020),(1583,9445881514501254799550),(1584,9445881516150522241214),(1585,7933005276386621071510),(1586,1031430430157873321),(1587,14647165178680061501444),(1588,8707908163812835532964),(1589,77379554490087314904318097),(1590,118761685901462),(1591,436884902143926289),(1592,1153061707239088283),(1593,572010484829003831),(1594,9445746397716005126337),(1595,122060287959175),(1596,328780366661992465),(1597,68010268698602297154412704),(1598,8449622213886123122823),(1599,69826572509246),(1600,77380144857966262831538351),(1601,972865490711134217),(1602,571992890830938160),(1603,1148541614803345562),(1604,65289669010057028514816133),(1605,571992890495352854),(1606,571992890495377430),(1607,2474731301045601835227882839228460),(1608,35737685082148),(1609,7674768869354546274440),(1610,2597141),(1611,846764701211828357),(1612,1062977070777794597),(1613,1049465172316979241),(1614,77380661380308926557970608),(1615,69521425955105635424600198),(1616,990898033041555609),(1617,53332018872388),(1618,83016819294246),(1619,72846340934460285912645768),(1620,65289410679057909309161607),(1621,13503584177088541343783),(1622,9408708772936409096342),(1623,1040432681274646678),(1624,1144037465621381325),(1625,30829748465705265861550086),(1626,7248511027),(1627,35738289086496),(1628,423386197419933718),(1629,123708816703633),(1630,255035295166724126634533765124),(1631,47834460635158),(1632,38386715538020300621275180),(1633,88859848212345678522023942),(1634,34155954870293305093595161),(1635,79171347292193),(1636,83569393803297),(1637,224855832567814),(1638,53332018757692),(1639,1153061708312797356),(1640,302086084451810955135031590918),(1641,14832804046),(1642,67076383744045),(1643,7859218300091178885256),(1644,554661822953447983371139596433),(1645,8302034750497363517593),(1646,302091222534118272647479803941),(1647,16617114660564635238629881849370001412),(1648,50581561778213),(1649,131957436235919),(1650,50581092057133),(1651,12027736547755672788998),(1652,9408852905718818726041),(1653,62129185718308),(1654,184668477859242001),(1655,1153061708514517182),(1656,490936345016475718),(1657,77380661164109754352926880),(1658,69826371133527),(1659,1837538473331581013),(1660,631422266376505428678762954924),(1662,554661822953447988319411708054),(1663,7969898756287098986646),(1664,572011034853392434),(1665,4685909891720273322016),(1666,436884902009765913),(1667,1040449724912705683),(1668,1040449724912705686),(1669,77380661380305078736593041),(1670,990910679573135501),(1671,8117540287063126409376),(1672,9445818439364641030297),(1673,490936345016475656),(1674,62126769414176),(1675,1837521980522930254),(1676,140754602934335),(1677,3800484168587807080484),(1678,463926290647785513),(1679,15053115173532311601228),(1680,463893304023654407),(1681,463901001544704022),(1682,3579087231799477575686),(1683,47833453633555),(1684,463918595274121235),(1685,33539064520742),(1686,463901001477644326),(1687,495452590436966473),(1688,495452590638293065),(1689,21103786592988684213023148394886086660),(1690,423386199231766547),(1691,9445746396616225063105),(1692,1085491219550249153),(1693,255042852133805447216663412740),(1694,69825297244231),(1695,4649011904371877331020),(1696,3210102802481504747524),(1698,47832447107091),(1699,67075914219597),(1700,234200375970807812),(1701,554661822953434477520529596566),(1702,391859902127611912),(1705,14315123789751604518916),(1706,7969961814928219381907),(1707,423386197419933721),(1708,8302007716804031619208),(1709,8301994206005149507720),(1710,139652338819167),(1711,17046405180),(1712,1080917243191697440),(1713,508966138299252772),(1714,1080973868241920017),(1715,53332622876752),(1716,391843407640846340),(1717,1148541614467629206),(1718,9445818456959444689056),(1719,53332421533776),(1720,62127776063527),(1721,1148544911525994665),(1722,67076383842349),(1723,84023517582450822507331602),(1724,999917878961823879),(1725,999917878961578119),(1726,69826371084375),(1727,572017629976780822),(1728,10219946605388084060164),(1729,38386900045993434027507756),(1730,123709689569425),(1731,53332622811168),(1732,240187571441019956135555612716),(1733,30829305680793252013326340),(1734,117662039179350),(1735,463924642588205063),(1736,7896107245602079424593),(1737,3320796782122099974150),(1738,17531416839961858464342022),(1739,508967237542551600),(1740,50582702825532),(1741,2292159902540267738383500297412612),(1742,9445602264933595480209),(1743,495452587550908438),(1744,572013781216305199),(1745,999917878961954963),(1746,77379554481079565961142425),(1747,130306893258912),(1748,824258249356419222),(1749,8191327264454791602311),(1750,3542193746401240399948),(1751,631421661064923781390836826246),(1752,572024230469533775),(1753,3984951630217771196469),(1754,572004986935435337),(1755,310776963201646598),(1756,454896551270432813),(1757,7933005263191407771793),(1758,234200376306352132),(1759,1783478785128718412),(1760,13503521126143398363185),(1761,1148548761762848940),(1762,222854899623056136557652131844),(1763,990909029500002437),(1764,391847256133115929),(1765,69825498636350),(1766,963883583378350217),(1767,1148550411634647206),(1768,454892702644117512),(1769,30830929165428868883472390),(1770,968375087236694169),(1771,4095641109555126394930),(1772,463904850171043881),(1773,463901001410486280),(1774,34156176199688195385278510),(1775,123616428434603792144596998),(1776,1819487788119474220),(1777,216195324652494865),(1778,30830486416546749686530052),(1779,3210048751038498021398),(1780,549493036447842323),(1781,14647264289761727758386),(1783,423386199232012307),(1784,7969961814927749570696),(1785,65289927187904618030112904),(1786,10773389486384832880644),(1787,572008833883758630),(1788,391851654649405465),(1789,454899300049502253),(1790,222852783929048802568889098284),(1791,4685936913316963606569),(1792,328789163828871193),(1793,1315079681447624741),(1794,55531914371117),(1795,27203708975713965023117358),(1796,3320765255824458620974),(1797,25993934493259411985842180),(1798,436899746759057433),(1799,436884902143983641),(1800,161082346160172),(1801,17531343052985563626119172),(1802,7248502869),(1803,3468379745757845430296),(1804,38085295888475773427105836),(1805,1035941177416278183),(1806,279808000370424894123485380652),(1807,292763116058746912),(1808,508963389520125993),(1809,8523710524),(1810,4685981954812271992864),(1811,572019281995767863),(1812,314470321470447075264389660716),(1813,572010485164728400),(1814,4685981954812607651913),(1815,508966136688746544),(1816,2089231806845364757556692634509316),(1817,255033179546553315131432206361),(1818,53332622925904),(1819,6789217026189516513353),(1820,88255311515560969450618884),(1821,27203708975707365537005572),(1822,3959857188),(1823,34088820334630),(1824,572024229798355023),(1825,14942326625993236824068),(1826,30527516988283608685920260),(1827,314465485176787228646323568644),(1828,6107603012),(1829,55531444805705),(1830,14905261978522338271264),(1831,454899299512557576),(1832,454917444138770437),(1833,463926292795146247),(1834,463926292795170823),(1835,436891499951816712),(1836,69826370871355),(1837,1824010629938421776),(1838,32946955137576299659534361),(1839,2324505951910792208401),(1840,549493036112338963),(1841,67077457748045),(1842,360328106927792153),(1843,68010268698602296885641361),(1844,283753167957860360),(1845,143617668984422448746939432964),(1846,508942496182009897),(1847,423386199433338905),(1848,7248535643),(1849,423386199433158681),(1850,1837530776884461600),(1851,7248240693),(1852,14610393325660497461292),(1853,855784546662424726),(1854,27203708975711765798461486),(1855,508963389520388169),(1856,62126769553453),(1857,62129789599789),(1858,436884902144024601),(1859,436895898468458528),(1860,391843405828792327),(1861,30829748429675369062522886),(1862,105007723020320),(1863,67077793497165),(1864,52232104517700),(1865,62129789771856),(1866,15053052131384536809549),(1867,1819524072808636460),(1868,67076048461901),(1869,990910679572619397),(1870,67627347927078),(1871,572019281996005414),(1872,463918594066292755),(1873,508950742586228783),(1874,15052980065543490486348),(1875,14647106637931078631428),(1876,56630687752199),(1877,56631426015279),(1878,2398355985748178935849),(1879,508950742452011053),(1880,972883634733392022),(1881,7933005268139679883414),(1882,1787975784867184646),(1883,319781964573900807),(1884,98531217785703672605704233),(1885,62128782958640),(1886,3468402264857574277144),(1888,1137460521234231970184057332236040194681405444),(1889,55528558764037),(1890,2069028635076703945660931598630918),(1891,37936372719621),(1892,7121258459652958896152),(1894,14499388562457818710020),(1895,67076987822125),(1896,855784546662293654),(1897,463918595878076423),(1898,123616465476733266517180420),(1899,62128111853616),(1900,52232909922372),(1901,1010189298707624892906248667140),(1903,6612367618688432753611712451985414),(1904,1010189903391895629105350631430),(1905,69824827506767),(1906,1751952487889862727),(1907,2069055869152957731257123457777668),(1908,92369177993301),(1909,9408663735841026416790),(1910,2089249138005693364918512594763780),(1911,463926291184607270),(1912,549957119701187065921674457201578011402284),(1913,5624908488673081985938627359446261627037378280062340596858898),(1914,68916889114188144010657952),(1915,88859811120683203371794438),(1916,6107603004),(1917,123709890969806),(1918,15101305038),(1920,441404996392206386),(1921,1148541615004565708),(1922,125063971130019021389704582181217081587246758637604953696617152516),(1923,8412706195644597207193),(1925,824258248752439446),(1926,105565263790144),(1928,2271877491727505767392287643779116),(1929,7248289851),(1932,59379802349605),(1933,2089311044680134223620899460161575),(1934,8412706195643724668980),(1935,1044962120432017543),(1936,869295895434592406),(1937,3221561349),(1939,118478493701241618152095750),(1941,62129655373895),(1944,3136189716049170718726),(1945,1837538475210555468),(1946,15053115172981817532478),(1947,490917101146767368),(1948,2576081446922965011248275169624070),(1950,1783460090947706924),(1951,892127817239097803535266416473704962937896964),(1953,892127819399174433753018773330912479742574596),(1954,119989650975759904620478470),(1955,1148550411634647238),(1956,3763586205431351590988),(1957,30226798351064124178899015),(1958,7969862735186661417110),(1959,1783487578738401321),(1960,217709544120398),(1961,11964228463152678199797037170249744388),(1965,243207575561093124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2700077,get4 s2700077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2700077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36da45dcea10e09 0x280e52182cb034e 0x2c946ba8e9911c5 0x77c6fa867a956f) (w 0x1c0c5c383e90632 0x36fc3b28a4711c6 0x313e59285350a72 0x10942b783630cf5)) (q (w 0x280c19a8c4f083a 0x743ac8d690996 0x5ac252851b1946 0x167c0e680990d8e) (w 0x61c0d281d68eb3 0x2e1c33d83190e2a 0x1e2c3c884250e02 0x5ac38d85451a7e))) (q (q (w 0x7459287590d8e 0x12940e6859f0972 0x280e32c886c8f17 0x145b58d8101c9) (w 0x37d412e81d6989f 0x3b6c2d087090e3e 0x35d42658a0f0caa 0x140c73880c90196)) (q (w 0x1c6c3c58705081a 0x2c943ac86c702d6 0x7342cf84b9003a 0x12e400e88df094a) (w 0x1b1c0b58099094a 0x111469f471b839a 0x12946de878b8996 0x13e43ac80990d8e)))) (q (q (q (w 0x237e28f81cd02d6 0x132c07d85130dbd 0x99c1388f11088a 0x237c0018f2304ba) (w 0x1c6c27c851f1232 0x264363816b094a 0x1512289c59f039a 0x1c643c7876b1e02)) (q (w 0x32c6a281a10406 0x132c2228c4f1a92 0x109469f471b9ad2 0x1c6c18c8ef90cf6) (w 0x111445d8b250eb2 0x12e400e8d690996 0x167c28980990d8e 0x1c6e0e6816b094a))) (q (q (w 0x1b1c2528d690f15 0x5ac27c85130eb2 0x1e3e38d851f039a 0xc443378deb0e31) (w 0x55c37d8b869177 0x22ec647836d0cc6 0x111426582c10586 0x9bc13881a91e22)) (q (w 0x3c8c5b1825d04ce 0x129438d851f0f1e 0x167c0e6809902d6 0x75a160c5130eb2) (w 0x9bc18c894f19ba 0x1cc19c83331d2e 0x16842ce89971192 0x32c2658a0f0caa))))) (q (q (q (q (w 0x1d9448c87051b7a 0x197c74c86b70a82 0x1294363853f0eb2 0xb0467b86c50e12) (w 0x7342cf816b0132 0x99c1388f108a27 0x12e42898f2304ba 0x26436384a5142e)) (q (w 0x3a640b585410a7e 0x7342cf82c10cbe 0x37fc47c84b88a27 0xb042a0851316ea) (w 0x734363816b094a 0x9bc1a442c18b3e 0x55c1b8434984ba 0x167e03681568a27))) (q (q (w 0x132a35bc3350e39 0x19ea362c1dd0062 0x176452e870593aa 0x20fc54788728e37) (w 0x1e3e30688348eb3 0x238a45dce050639 0x179c46fcf1b1a36 0x198c45d867b0b1e)) (q (w 0x132c6e985830caa 0x39400280c90196 0x36fc20886d50e82 0x328c1ca838b0722) (w 0x1b1c25285390a6a 0xb040e6816b0132 0x246678d8d1a91f3 0x132c22288df1ba5)))) (q (q (q (w 0x163c2f38b6b1b7a 0x3be433b867b0cc6 0x73404c86c702d6 0x12e41ca89571646) (w 0x22ea46fc2c1094a 0x32c6a449978cc6 0x163c2c48b6b0caa 0x19ca50bc5031ce2)) (q (w 0x16342c7873f132e 0x3d6c0728b6b0db2 0x34fc22284cb0192 0x1b1c04c88df142e) (w 0x2c8c47c81cd02d6 0xb0425284b9072a 0x394065865491f3 0x33dc49d86db0b12))) (q (q (w 0x12e41ca88f90cbe 0x264363816b094a 0x2ab247cc2c1039a 0x13e469f499784fa) (w 0x5641008b28951f 0x1c9c37c82ad013a 0x1b5c36a86d30d96 0x3945b581dd0da2)) (q (w 0x3247ad803b0062 0x1114220844d0996 0xab62ec85e7151e 0x1bac38a87450685) (w 0x8cc77b870b0e1a 0x39445b186510b06 0x4009801b1d86 0x19ac2f382ad0006)))))) (q (q (q (q (q (w 0x5ac27c84a516a2 0x1b1c160851b0a3e 0x23e425b81cd0132 0xab6064878a8007) (w 0x147c0b584f9094a 0xd0e0e688f90a36 0xec556c03103b9 0x132c100858b1653)) (q (w 0x112c04e831d02b2 0x1be42228441089a 0x1cb436587270e7e 0x1b4436b86d90daa) (w 0x5dc1a180e51a92 0x19c457f85910b2e 0x5ac27c84a50006 0x1b1c160851b0a3e))) (q (q (w 0x23e425b81cd0132 0x8f411c88c88007 0x197c3e481d70687 0x3bdc03689970b17) (w 0x2d444f685e70da6 0xfac31b46d78cbe 0x18ac1fb499783ba 0x1a14303899703aa)) (q (w 0xc7410082f705f6 0x1b5c338859702ee 0x132c32a85831ba6 0x197c00280c90196) (w 0x3bda17dc7650f66 0x4c00d8e510b06 0xbec315c0e50002 0x1c4c36d87410e56)))) (q (q (q (w 0x1294001854119ee 0xb0428f816b09f2 0x12dc0e680990d8e 0x246438e400391f2) (w 0x19ac2f386550556 0x2a8a17dc5830b26 0xc9c1bd46d78cd6 0x90463780728e57)) (q (w 0x140d289d103ba 0xc640728ec10e3e 0x237c36086d5170e 0x1d944ab8b25072a) (w 0x146c6518dbf0822 0x5ac25285390a6a 0xb0459180990d8e 0x68c36246c1839a))) (q (q (w 0x1cb43598b87088a 0x3946a486d10db2 0x197c551893a8d8b 0x285c36280cb055a) (w 0x2c9446f83950632 0x5ac04c84a50972 0x7341608b230d8e 0x9546e148df8d82)) (q (w 0xb7c15c832b12ea 0x1f9440e8873105e 0xb7c275882891f3 0x1fc43ea8a5b0252) (w 0x8e41b789198296 0x1c7477b81d700a6 0x265e0e68711170e 0x14c03989190171))))) (q (q (q (q (w 0x3d1205cc1cd03be 0x974137871900e6 0x1b0c366809d0172 0xc341888319132e) (w 0x161c2c986490cea 0x20d205cc38b072a 0x1f6c41b8829144a 0x1fac34d84f08d87)) (q (w 0x3b443f844f18fda 0x52c36184f10d9b 0xd241b58371065e 0x163432a86630cde) (w 0x1b5c45480b902ee 0x3a4c3fe80eb01a2 0x1104226844b0996 0x12c40028a8f088a))) (q (q (w 0x1b1c04c84a5097a 0x734591816b0a66 0xc46f85110d82 0xd2205cc2c10716) (w 0x2c9c38c4349953a 0x9741a483110cde 0x393c0ee858d0b1e 0x2ffc01d803116d6)) (q (w 0x2e469f84450996 0x26436384a5072a 0x13e436082c11646 0x7340b5800311be) (w 0xbec36985908173 0x8e40db43498b06 0xab2278c1d706d6 0x1c3431542ad89f2)))) (q (q (q (w 0x1c3c371462b8daa 0x2dac6a480fb0026 0x55c586836c8d87 0x7745a8826f0da6) (w 0xec01882010622 0x6c0bb8d490d8a 0x112c26588a90d86 0x18ac37c8f51088a)) (q (w 0x1b1c25280b9055a 0x1b041608b230132 0x5ac00188df09f2 0xbec6e940b9839a) (w 0x19d2156c0050eca 0x132c06886d71c12 0xab632f858b055a 0xaac06889d91d89))) (q (q (w 0x163474b86550d0a 0x12941c582ad02ee 0x2c8c2a087650cbe 0x7340b584f90582) (w 0x3bc427842ab800a 0x179c2ec86711b06 0x1d943d985970b16 0xab627c85411ba6)) (q (w 0x8f40ee859f06dd 0x1a1418888e3170e 0x5dc3698e9716a2 0x132c1a48dd3055a) (w 0x1415580c90196 0x1d9432f86c1094a 0x13e41608b230a82 0x2e467b86fd11be))))))) (q (q (q (q (q (q (w 0x734001816b0132 0x2e42a087690c56 0x1b1c0b588df09f2 0xc1608b230132) (w 0xbdc33c4003839a 0x1d2c54f83450b12 0x374c77085030a7e 0x351452181a10352)) (q (w 0x12e44ab8b23000a 0x111425282c10006 0x77205cc1cd02d6 0xa9c16581771e7a) (w 0xcb40d38b6b006a 0x2e40728d490daa 0x12e41ca8d690996 0x73404c86c7094a))) (q (q (w 0x34fa05cc2c10006 0x5dc5a342ab9982 0x11146e9838b0556 0x351452184cb0352) (w 0x2c8c252800501ee 0x13e428d82c10006 0xafa156c1cd02d6 0x179c36b87391ea6)) (q (w 0x34aa15fc6af0b12 0xc7404e82011e0a 0x1b2431786751e86 0x1924357873b0e4a) (w 0x132c0ac82bf0b26 0x1114220844d0896 0x2dac35786f91ea2 0xc591816b094a)))) (q (q (q (w 0x73404c86c70a36 0xe2c1ca80b9055a 0x193433a42bf8582 0x56479f8235058a) (w 0x22ec220844d0342 0x1cec7a88719013a 0x5ac35786c90df2 0x264363851b1646)) (q (w 0xe5405c82ad039a 0x1ce42c781770716 0xc16082bf0b1a 0x111415542fb894a) (w 0x3e40d384cb0596 0x129415f817705f6 0x146c16080031646 0x7340b580b909f2))) (q (q (w 0x12941558ef2857f 0xc59181cd02d6 0x56405a42fb8582 0x1c7457e86fb016b) (w 0x1bd405a827c82b3 0x33c37786e90e4e 0x132c16181590606 0xbec2228441089a)) (q (w 0x647618b630342 0x19442c18d490026 0x19ac2f385d90ce2 0x1b1c2cb859516d6) (w 0x5ac27c851b0132 0xafc05c82ad039a 0x661608003094a 0x3942658ee50da1))))) (q (q (q (q (w 0xab400c801b1ad2 0x5ac25280b909f2 0x2c8c0e680990d8e 0x1b3a00cc2c10006) (w 0x179c39c80b59ea6 0x2d205cc6af0b12 0x237c00c40b58d5e 0x163c5b580b882b3)) (q (w 0xc4418c80b48173 0x2dac2c986490cea 0x68419a8242816b 0x1c645c3844d0896) (w 0xafe35786b51ea2 0xafc07c8ac30f15 0x2d40bb858d0e72 0x12941ca838b0172))) (q (q (w 0xb040018b230132 0x5ac27c851b0032 0x2d60ac82ad039a 0x1bdc3758aa50e29) (w 0x132c161836d02ae 0x97413782fb088a 0x160c6a48ec316c6 0x1b1c2ca8b6b0ca2)) (q (w 0x13e428d80190132 0x2d415681cd02d6 0x179c3358003094a 0x56433882c10bb2) (w 0x1b4c15386c48173 0x2642f380b90036 0x13e400c8b230d8e 0x56415681cd02d6)))) (q (q (q (w 0xe1608003094a 0x2bfc18883190d89 0xab405a800316a2 0x264252815909f2) (w 0x2c8c0e686c702d6 0x1042001c0190582 0x3641c880199daa 0x26625280df0972)) (q (w 0x20cc4218b1110f5 0x19ec10a8182816b 0x200205cc5d915d6 0xe541c880d90032) (w 0x1fd43f98ca31ae6 0x14e477484a50faa 0x6625e8d5d0a6a 0x194415388bb0ced))) (q (q (w 0x104419687410c9a 0x26462483911ba6 0x643ea89570972 0xabc25285390a6a) (w 0x111422588a88033 0x129425c83911a7e 0xd1c2b4872a8133 0x1d643fa82e70d3e)) (q (w 0x1e3c34b41579d26 0x55a0acc3471ae6 0xe4469f84410896 0x55e29984a50972) (w 0x109c38882010365 0x22a42d383c70d6a 0x394c213416b8b06 0x5ac3048201047a)))))) (q (q (q (q (q (w 0x37c0658ed50f6a 0x160c00184a50caa 0x6ce4c982af02d7 0x2d43fa869f02b1) (w 0x140c0d989930eb2 0x20142998157081e 0x2d600c8ee90faa 0x2a1c38e82bd1ddd)) (q (w 0x1cdc45d86790bce 0x195435486b5054e 0x55e07a8583078e 0x56634f869d10e1) (w 0x5641bf831f06f5 0x47c165814b065e 0x55c7738e89007e 0x37c07a82af05ce))) (q (q (w 0x12e41c880d91892 0x20144c987f5094a 0xe442228d3f0a06 0x2d43ea84b91892) (w 0x6677484a50032 0x2d6193816711b9 0xe440abc32d1b25 0x12943ec8ca30542)) (q (w 0x80617e87d48367 0x9fc4e740198032 0xafe00187ee855b 0x67c3588bc91001) (w 0x173448b890d19f2 0x1a7414b87f70126 0x229c2c38e371006 0x1c0c05c42c18006)))) (q (q (q (w 0x12e41ca83911b7e 0xafc15784a50582 0x2bd2160c0190006 0xb0438d8115103e) (w 0xb0600c8003114e 0xd1c17dc2a10659 0x57c6df837f0d5e 0x38c06d8ca30722)) (q (w 0x2a2c40182970fe2 0x3c6405c42fd894a 0x36fc38185d915d6 0xbf425c83950722) (w 0x6400184a5057e 0x2c8c0ab40b98582 0x2e437288b50542 0x6408a8003094a))) (q (q (w 0x1fda05cc5350a72 0x207c3fe89a712ae 0x11045684157822a 0xb062ec8e711a7e) (w 0xc25281570fdd 0x20520abc0190172 0x255c160880d1036 0xbb44078b230d3e)) (q (w 0x207c2998003094a 0x6405c8157022a 0xbec66540198fea 0x55e4ab88548173) (w 0x308200cc0191009 0x33cc13f828912e6 0x4b41da89a88583 0xbf627580930f56))))) (q (q (q (q (w 0xc7e2b78a631b35 0xd321a4c01915d9 0xe561bd83810512 0xfd21a4c3490401) (w 0x1e5c0aa805980b2 0x311452386fd1996 0x113606d801d1dae 0xbec278cce515cd)) (q (w 0xdfc18683470542 0x1fc406d815f0702 0xa5c1768003094a 0xafc57688030d3a) (w 0x1c622c5c0190692 0x1abc5738d710626 0xd1c15082fb1262 0x96c5778377065e))) (q (q (w 0xbb408a8003089a 0x12e400e831f0296 0x5522cfc0db094a 0x238c37e826584ca) (w 0x2bbc33184250822 0xc7c22686770cf6 0xc3425284b9003a 0x158c3f881150b3e)) (q (w 0x14d425c801d063e 0xafc57684a50a72 0x662c580190692 0xbb41ca869f0ff9) (w 0x132c075876e863f 0x109469f84450882 0x12e433b867b0a06 0x129418f830d05da)))) (q (q (q (w 0xd2415f801902be 0xc41fa4019900a 0x1be41328718863f 0x6600c87f484cb) (w 0x1ffa1a4c2e70fe1 0x235c1bf444d98ca 0xd2c46b458b869a 0x1f6a2cfc38106f6)) (q (w 0x19ae40b862b81c2 0x1aba05cc4a50171 0x364536811f1d12 0x19e633580b90fb2) (w 0xdbc35780f91635 0x1c72358c3351486 0x82c17a86c19886 0xd7c35386990c2a))) (q (q (w 0x844538832c8d87 0x290c1b7836d0d5e 0x1d9435886c3065e 0x10742b18dbf0822) (w 0x14d429c855d0a66 0x1022361c4a50972 0x1f7c048849d0b9a 0x1f9c0a989570f7a)) (q (w 0x12e41c18e0d0ade 0x21444e88a468123 0x10241f385f50d8b 0x78c0f284cb0d32) (w 0xb4c075819f037e 0x1b0c3f98a3711ea 0x6240488463083a 0x14e429982b90cb2)))))))) (q (q (q (q (q (q (q (w 0x12e400e83830a6a 0x3ba41af86a7094a 0x157425884bd09de 0x36fc33c841083c7) (w 0x14d429c841d0ac6 0xa8427841e5803a 0x1f6418b82fb01b6 0x19ac0f28e0d0366)) (q (w 0x12e429a85390006 0x30cc4c741b3894a 0x25843ed85cd0812 0xcc436041e58706) (w 0x1d9400e86b106da 0x13c625284b9083a 0x17d431c83e30d89 0x3ac265869907ce))) (q (q (w 0xb4c16a819f037e 0x10742318383097a 0x104427881e51d1a 0x118c20e85631b7e) (w 0x19640f18091061a 0x14d429c85330402 0x1a9c25284b9003a 0x12f42778ee906be)) (q (w 0x132a0f1c55d0962 0x161c06c8c330176 0x7425281e50fb6 0x157425884bd09de) (w 0x1074208856308c6 0x1b0205dc5390a6a 0xf8e35881e5964a 0x158c6df87650176)))) (q (q (q (w 0x7429a8539083a 0x24205dc4a50972 0x129416e80bb0cb2 0x12c425e84ef1dd2) (w 0x157435382010aba 0x2022048c35f03c6 0xf8c3f940bb87c6 0x1b7466141e3803a)) (q (w 0xed42c184cb09df 0x173452784031002 0x2bb44ab87f70126 0x1c340f182bb0fde) (w 0x10742b18dbf0eca 0x14d429c800308c6 0x1a9c25284b90706 0x78e048835f0aba))) (q (q (w 0x100e04685cd1681 0x13c61c187c312c2 0x1d7c31cc5e70cf5 0xcc41b181b50e3a) (w 0x145218d45066a 0x1d9436a870d01ca 0x7429a85391b7e 0x1f34201884e8cd7)) (q (w 0x100e1c18391070a 0x2340c7809f0059 0x13c450d8cc7001e 0x1b5407280c70cd6) (w 0x132c1da84031b7e 0x1fbc32c8d4b01d6 0x78c2b7814b02a6 0xc25e84b1055e))))) (q (q (q (q (w 0x129425c801d0706 0x4541af855d0d4e 0x6120f1c0190122 0xadc67287030b1e) (w 0x19dc212864d1b7e 0x201c201c3170cf6 0xdc411a836c89e3 0x205c0f2c31703ca)) (q (w 0x129425c801d07c6 0x1d940f287f08cf3 0x14d429c841d0ac6 0x19aa0f2c4a50972) (w 0x10443f986b18172 0x129425c85350a72 0xc5c33d46c1822a 0x2272362c8170d87))) (q (q (w 0x1b1e74c867b06c6 0x12e4212801d1ad2 0x1b3e36286c3094a 0x129425c86c1084a) (w 0x1c76988008d83 0x33642128a4f01d6 0x1fc466386c3011a 0x15bc0a586c10576)) (q (w 0x12c40f184f103ca 0x7429a8003097a 0x157435384a50972 0x64048811506be) (w 0x1d9433580ba83c7 0x7429a85391b7e 0xd8c6b4889c8177 0x109474c856f0cf6)))) (q (q (q (w 0xb7c47580bb083a 0x12e400e82af05d6 0x17a205dc115094a 0x193467282b70b1e) (w 0x23ac36283170cee 0x1e9c33c86b105ca 0x14e46df84110eca 0x13c417281150a6a)) (q (w 0x129425c801d0176 0x15ba0f2c0030032 0x1b0620e84250d9e 0x2ec27882e503ca) (w 0x1a9c312809103c6 0x742ae835f0006 0x24600c84a50972 0x47c35c80350995))) (q (q (w 0x12940a880d91866 0x1b3e33583e283c7 0x10443b281e30fb6 0x7429a85391b7e) (w 0x2b7236bc4a50972 0x1b8e1c8841d1c1a 0x1b8c20881e30fa9 0x12e400e85350a72)) (q (w 0xf8a371c019094a 0x19ac25284b9003a 0xc6df87650fe6 0x129425c85350a72) (w 0x1b8c08a82af0032 0x1ba632c88308cd7 0x129425c84250d8d 0x352c07586e90d8f)))))) (q (q (q (q (q (w 0xe4420e856f0296 0x157425e84b10cd6 0xafc25280190972 0x624485466b8dc6) (w 0x200c04985cd172a 0x1ffc4ab871b0fee 0xafc371866b0cb2 0x2460488533094a)) (q (w 0x614335c64d056d 0xc5c2ec85e10cee 0x1ac440b86c5106a 0x24420187f08d63) (w 0x129425c801d0006 0x35a436340918032 0x1074706856f0fb6 0xc15780bb0dae))) (q (q (w 0x6425284b9003a 0x19e431286b08177 0x10443b281e50e06 0x14d429c80031b7e) (w 0x45425284b9003a 0x1b0400c80bb0366 0x6425284b90176 0xb7477440bb8122)) (q (w 0x107420841b385be 0x12e400e8e0d03c6 0x1d9436741e3894a 0x7429a85391b7e) (w 0xe4432c887883cb 0x129425c82af03ca 0x2e45b286c283cb 0x2ec41b81e5104a)))) (q (q (q (w 0x78c25284b90006 0x2ee00c85390a6a 0x6cc048c0911ab9 0x2420f1c0bb097a) (w 0x78c1004091897a 0x794172809083cb 0x7405d81e309e2 0x6400184a50972)) (q (w 0x2ee62487d48123 0x24469f84450fe6 0x3bb46f241e3894a 0x12e474483e916fe) (w 0x12942658d75164a 0x2a1c77387fe83cb 0x47c1b182cb007e 0x132c3ea80d903ca))) (q (q (w 0xae40c887f31ad2 0x6433b8d75061a 0x129425c801d055e 0x78c281840f1dd2) (w 0x258417e883483c7 0x20bc37485870e36 0x129425c80031012 0xabc2228d4087d3)) (q (w 0x100e25284b9003a 0xfc35983350595 0x13c60728d490da2 0x16242d0871f0ed9) (w 0x290c6a28655066a 0x132c27886798196 0x140c7388d751ad2 0x2c941f484031a7e))))) (q (q (q (q (w 0x7415780910032 0x78c08a84a50972 0x1e343c883e283c7 0x746b485450d8e) (w 0x129425c840d0816 0xabc1f4c6e907c7 0x78c25284b90722 0x2ea0f1c0910032)) (q (w 0x18d205dc4a5088a 0x379477385e907ce 0x2dfc54387a5047a 0xd9c165803f0d5e) (w 0x13c40f2811f06c6 0x35d46b484cb0cf2 0x34fc2818e711df2 0xabc04887f30176))) (q (q (w 0x2c9425284b9003a 0xbac15f40bb8032 0xfa205dc1e30176 0x24400c80bb0722) (w 0x2ee25284b9055e 0x16642d285bf1065 0x34fc41884450896 0x192415b81710b1e)) (q (w 0x175c33b8ef90c9a 0x202440b86c5062e 0x12e41c180910006 0x78e25280190176) (w 0x339415b858f15cd 0xbec15086c3062e 0x79625284b901b6 0x2ec00181e30fe2)))) (q (q (q (w 0x1b0c1f141e38032 0x2440f184250d8a 0x129400c80bb0972 0x78e2758cfe8177) (w 0x1c721f1c5a10369 0x30fa1f4c30f062a 0x62414682b9045a 0x1fac2e6869b172a)) (q (w 0x1f9c4ab871b0fbe 0x8b632c87e50fda 0xfd41cc80991001 0x30cc08c8caf0eae) (w 0x111422084cb01d6 0x12e400e80911a7e 0x26605d81b3094a 0x1a6c2fa862f10ed))) (q (q (w 0xae40c48b951b86 0x21e4436867b061a 0x2641c8841d084a 0x14cc7748659045a) (w 0x6cc25284b90122 0x41451b40998176 0x31c0c78189001e 0x21bc1e386af11f2)) (q (w 0x21344388093149e 0x4540d982af0576 0x269a201c4a512ae 0x22145ca44f182c2) (w 0x31c0b08a1b001e 0x1a6c08a82af01ca 0x1b6c20184f110a6 0x14cc22284110ed2))))))) (q (q (q (q (q (q (w 0xafc25c801d0122 0x1c6c25289570132 0x21ea201c0bb0366 0x28e4437885105fa) (w 0x3ac6578f0b033e 0xafc04884030996 0x1c6c25289570132 0x21fa201c0bb0366)) (q (w 0x100c439885505fa 0x24425289570e36 0x26415f80bb0366 0x213a17ec6590ffe) (w 0x280c32c881109e2 0x26417e8391070a 0x129425c80910006 0x90a04cc0bb0366))) (q (q (w 0xe408f836306ce 0x132c302803f006a 0x1c5c07987af0e32 0x5ac2c48655084e) (w 0x12e400e8b250e36 0x35d433b82af094a 0x3ba411687ff01b2 0x6cc32c82bb094a)) (q (w 0x1fdc53287fe8073 0xafc3fe8161134e 0x140c73886590072 0x14cc0d98099081e) (w 0xe600c80bb0122 0x2663f280e11039 0x19da0b5c0390401 0xbf62c7822d8cd6)))) (q (q (q (w 0x201c201c6c3062e 0x2074278895c884f 0x109c17284030b0e 0x109e01c87f08807) (w 0x1c1c01887550e79 0x111422081850996 0x193469f8ce5056e 0x109433b8ef9000e)) (q (w 0x100c21386c3062e 0x7401c816b022a 0x6400184a50972 0x1e05d82bb0122) (w 0x1f9a00cc3bf0995 0x17d434b403981c2 0x6607c80188123 0x11f405dc15d0f7d))) (q (q (w 0xb4a0b5c14b0ade 0x146c003440391ea 0x1fcc2528c48884f 0x13e469f84450faa) (w 0x13c621380070a3e 0x140e2138823000d 0x1fda2a2cd4b101d 0x269c09380531a9a)) (q (w 0x12c42a282bf05d6 0x3ac4808003097a 0x109c2818445197e 0x109c3fe44f189e2) (w 0x27ac48a812a8a07 0x196477a454589d6 0x39fc0e188128c0b 0x20544088a5b12ea))))) (q (q (q (q (w 0x2e54169869b0cb2 0x1514406860511ea 0x6cc0018ee902c2 0x67c2d588008a8b) (w 0x32fc07582d7195e 0x13e469f84450896 0x14442a280070a3e 0x15160d98533000e)) (q (w 0x239a33cc7031ea1 0x1ac61ab88f512ea 0x13c428184270a89 0x13c6443800e884f) (w 0x4b22a2c1bd1e15 0x1fc2360c09309d6 0xca42c54427884e 0xc8634f83950642))) (q (q (w 0x80202ac055023d 0xe562138201855e 0x612213c1670fe9 0x3a443fb458b8dfe) (w 0x3ac3f784b703c6 0x129469f84450996 0x5842ae84f90006 0x1c28f8503072a)) (q (w 0x85c10780b6800f 0xf8e1f18654872b 0x2012281c5831985 0xb9c4134007800e) (w 0x39cc5ff46c58366 0x131c2b5801d007a 0x129444580c90972 0x205c17088188d8f)))) (q (q (q (w 0x146c36346c58d8a 0x38479846c7800e 0x222c25284c7007a 0x1b5e73787d48d9f) (w 0x3af2363c0070d8e 0x1c2c28146e3822a 0x1ba622d86908a07 0x12c42b5814b19f9)) (q (w 0x222c075855d097a 0x1b1c15f851b05da 0x87a387c7f5000e 0xc542ee818104da) (w 0x26c32a86690e32 0x1b2423f8be50b06 0x1de46f284110542 0xf9c70b86af1852))) (q (q (w 0x74665841d087e 0x12e475e81530192 0x131c01e856b0ace 0x45428d888b094a) (w 0x26e363870f000e 0xb5210fca031039 0x3ac77487f30d62 0x19a63f880071116)) (q (w 0x1fca363c6610a0d 0x1b5c33487f10366 0x24046a54669800e 0x1b2625e84b1101e) (w 0xef440085c31721 0x1b041da88030fee 0x19643e6470f81d6 0x27dc3fb4717811a)))))) (q (q (q (q (q (w 0x6c38789f30e2e 0xf408a84b71b7a 0x3ac09380530d82 0x2382360c901057e) (w 0xbac3f7470f84b6 0x3ac00186c90d82 0x1b8c44584a5098e 0x255c3ff46c18fe2)) (q (w 0x1b0433446c98fee 0x1ff2334c0070136 0x45479846c18136 0x83c05b85128dc7) (w 0xedc5738075042e 0x3d445a9843f0892 0xa840f282b7096e 0x1abc35f86f70dc6))) (q (q (w 0xc5c06480e30d5a 0xf408a8003094a 0x19a400386ce83cb 0xc8210bc0070dae) (w 0x1fbc0b087f505da 0x112610b86c10006 0x222c25281e5098d 0x26c33480070892)) (q (w 0xdba003c805042e 0x6d204dc33504c6 0x351452181e58472 0x30cc21f8410842f) (w 0x37c2b68aab1b0e 0x222c3ea853b022e 0x1294003892f0a76 0x162454a831c8893)))) (q (q (q (w 0x24ec45183990bce 0x3a289c65f0972 0x624790866981a6 0xc9c44381430572) (w 0xefc3f985130a22 0x1cfc3a786af005e 0x12943b2872d0ed2 0x36474c85410a7e)) (q (w 0x197c3ea856901be 0x11260038449057e 0x132c289cc3319ed 0x12943ea80df0892) (w 0x1132224c7f5000e 0x19441658301064e 0x37c35c832d007e 0x1f5407a8c4901b2))) (q (q (w 0x112467b82bf094a 0x1c32f8e990a82 0xb2c1808f0c889b 0x1ae4196803f0ca2) (w 0x3d462480d901be 0x33dc22687dd0603 0x3a642a084a50892 0x11263f880070cbe)) (q (w 0x12943eb82e70601 0x197c74c85410006 0x1b143f8800719ee 0xf8a180c2bf0892) (w 0xb1c164867f067a 0x1d147a8836887c7 0x3243ea80df0d5e 0x1a0c223888b007a))))) (q (q (q (q (w 0x129400384c70cbe 0x2d2180c3010dae 0xe2c4f988030d42 0x1ff44d387ff0fee) (w 0x22b415c8c6502e2 0x2d6003853b064e 0xafa1b4cf4b0ca9 0xc18086e5016a)) (q (w 0xc0205ac7f10fea 0x7a41bb444982be 0x3ac09383270572 0x1c444888b065e) (w 0xc37280b50892 0x1fc43fa82bf0602 0x6d43898cf6816b 0xb2c2d1823d007e))) (q (q (w 0xc0625284cb1afe 0x11261c6801307e5 0x20821c6c38d1b89 0xe4c1e5860708de) (w 0x1ccc35687610f6a 0x6d438587110e26 0x199422385a3047a 0x233407b86891bee)) (q (w 0x131c01e8003066e 0x6d6003888b094a 0xe4e06c80df0d71 0x162432a80cb0e61) (w 0x12dc5238b251276 0x11363b2865f003a 0x16542c8801b17e1 0x16463f387e90b06)))) (q (q (q (w 0x171416989650b65 0xe4c1e38801037e 0x33dc32f83b50fee 0x1c3f984a50996) (w 0x1b041df83928d83 0x33dc3ea87f30366 0x129400384cb057e 0x1c1c98cf68d83)) (q (w 0x1b1636087db01e6 0x11342c8c7090b21 0x14fc00184a519ee 0x197c05a8e990a82) (w 0x37c28946e3800e 0x196400386e30a27 0x6cc36080eb195e 0x1642371c2bf0d8a))) (q (q (w 0xc3f38cf70716 0x1c3718513000e 0x1b040758caf0cb2 0x6ce15f86c50366) (w 0x1c19b80030601 0xc0407a87d48603 0x1a120d9c1b3016a 0x3a5c2f485138bfe)) (q (w 0x35d455b893b0716 0x1e9c25284b7089a 0x113632f8e990eca 0x164610f89a7109d) (w 0x32e00280cb1dbd 0x400d88fd0795 0x19642c880cb01ca 0x16e2065c2eb022a))))))))) (q (q (q (q (q (q (q (q (w 0x20040df82d312ca 0xed40658a0f0fe6 0x1d6c32f82eb0996 0x240429f85410e66) (w 0x407240cb8a76 0x113406580c901f6 0x150429f82bf094a 0x1b9c36d865f1d32)) (q (w 0x2d40d9811519ee 0x269c3fb40cb800e 0x132c01883f2889b 0x11346a54591877e) (w 0xbac25e84b11202 0x1b162248d688d83 0xafc29d80eb0d81 0x2d418084c50d8a))) (q (q (w 0x32e00381b30196 0xce43708f5116fd 0x2cc432f888901f6 0x222c25284c7007a) (w 0x107c1fb40fb800e 0x197c28b83688367 0x37c61942bf894a 0x3a6407d85170822)) (q (w 0x129406484b90cbe 0x22fc22380071116 0x32c00384a5098e 0x12dc5bf40fb816a) (w 0x197c44483390192 0x1294263803d1662 0x3ec00380b51116 0x2d406581b50196)))) (q (q (q (w 0x332c67b40b58fe2 0x1c05a84a50b22 0x3ee10080b48197 0x14ec48082e50899) (w 0x14ec3fe80070196 0x86415b40cb800e 0x1a14314836a8603 0xc5c33a89a31d2e)) (q (w 0x37041b543698cbe 0x32c07d444d8d0a 0x12242be40cb8fe6 0xc06587ee81f7) (w 0x1646350893e8197 0x32a360c7c906d5 0x161c69940cb896e 0x164436487f71006))) (q (q (w 0x19543fa8e99134e 0xc5c48080db01c6 0x129432f88a30562 0x32c17280b5000e) (w 0x1ff4003853f0a76 0xafa065c0070a76 0xafe1c58797054a 0x18c2065c0cb0fe5)) (q (w 0x32c10046c58bfe 0x32e00187ef016a 0x36c07186af1ea1 0x38c49346c98972) (w 0x1b3c05a46e381b6 0x1d0c19f40cb8196 0x145c15f46cf8e2a 0x36d432f8e990d92))))) (q (q (q (q (w 0x36cc6dc42bf894a 0x1c541ff86550eda 0x1c4c11c867f0676 0xf8c16482c70e16) (w 0xa8425284c5077a 0x107c1f746e58a82 0x1ae41c68411083f 0x1b94265844901ee)) (q (w 0x32c25282fb0006 0x1c2a0853f016a 0x19542d083ca8893 0xb1c388867f0ec2) (w 0x150426283e30592 0x150425b86c887c7 0x129405a800705f6 0x78c3fb467f8196))) (q (q (w 0x1b262ae890103c7 0x11241f184cb01d6 0x129417d82a10006 0xf8e06580b5000e) (w 0xbec49c82bf000d 0xafe06580b5094a 0xf8c44580eb0d92 0xf8c33f86d687c7)) (q (w 0xbb467e43e38196 0x2da224c83f1202 0xada10dc21b0422 0x1c640aa821b072a) (w 0x113c19e833b0ada 0x146468b8f35087e 0x86e37c89390542 0x1d410d84490131)))) (q (q (q (w 0x2e435786a90d7a 0x3ac07b82bf01c6 0x19fc73781b51116 0xc25e84b107c6) (w 0x1c25282fb055e 0x1a03ac0cb016a 0x2d406580b919ee 0x24040f184488133)) (q (w 0x34020f1c4b10faa 0x339c1cc84110b06 0x78c2b3843f083a 0x6d44458f3901d6) (w 0x1d5c3b180991272 0x38425c80e30172 0xbec15084bd00ea 0x32c05a8007094a))) (q (q (w 0x2782001c0030fde 0x16c2003c59f055a 0x17c4016407593ae 0x88c47a402d8b32) (w 0x298204cc2d303e2 0x100205ac013003a 0x2b6a05cc48d0742 0x6d612080cb843a)) (q (w 0x16c20f1c5331461 0x54c4b5421b8c22 0xafe21083ee855b 0x264a17dc16306ed) (w 0x25d415c439592e2 0x11263578dbe87c7 0x1042227c7c90d89 0x6bc2d3448d8726)))))) (q (q (q (q (q (w 0x177c6ee459f8bf6 0x1b266b88d8a8cff 0x1b5e31b84430c61 0x1a372c14d18f1) (w 0xe7c2cc400782ce 0xacc2ca47118bd6 0x1b0619c86c08b2b 0x16ca362c2630d89)) (q (w 0x185c1ee47138bea 0x1c961988dfc8e2f 0x72a395c0330b51 0x11742004245848a) (w 0x147c28b88e28e63 0x1cf61868a6e8e6f 0xb2439fc23915bd 0x24723accdc90e83))) (q (q (w 0x124c2c0475f829a 0x1de624786468edf 0xc82003c2e1000d 0x273c1c0432182ce) (w 0xf1c69d478b82be 0x1e3e0d889268f1b 0x612389c3b50e25 0x1c0435f47979c22)) (q (w 0x1ade19886b68f57 0x26da3d9c47907e9 0x22623ebc0f3078e 0x11e450c47d982f2) (w 0x20260368966900f 0x16d2406c24b1715 0xf442d9407580ea 0x204607a87f2901f)))) (q (q (q (w 0x1ca40ac60f18b1 0x67c389407382a6 0x1a0c19989d88e27 0x11ac2b648178d0e) (w 0x206e3b28e969033 0x259a02dc05b023d 0x98c1f4481d80be 0x20862fc8e1c903f)) (q (w 0x4f2411c173056d 0x17c0ee48258a1a 0x226626f89c69117 0x305244ec55309ad) (w 0xb7465748a789ba 0x1c462e387109177 0x342a466c4231665 0x13746f848dd8d36))) (q (q (w 0x20562e0881491bf 0x1642160c2e70581 0xb6c4fc459182ce 0x1ac616e86b091c3) (w 0x85a473c1af1a59 0xefc0db4217800a 0x3be17b80ee836f 0x29aa054c0350151)) (q (w 0x19c49248eb82d2 0x87431848f988de 0xfbc47c83f291fb 0x182e4af860a91f3) (w 0x16d2485c0810251 0x132248bc92f076a 0xc3fc491981e6 0x2496681856c923b))))) (q (q (q (q (w 0xdba49cc25d1711 0x3a5c40fc36d103e 0x8641078636927f 0x25961368e9692bb) (w 0xcbc2fa86ab0b65 0x245c32588910d06 0x54471246ab8a76 0xdb44b28370922f)) (q (w 0x14fc2558a7692cb 0x25c621583b092d7 0x24fc4b281fd07d1 0x25962fa85b8927f) (w 0x263e26689ef1181 0x23024cbc4ad1b15 0xcf44cb49a78e26 0x3d444f8cb90992))) (q (q (w 0x26a601f84cc932f 0xe8a4e3c0f90592 0xe0c3c943a389ca 0x275e0a8836c93a3) (w 0x23043dc844716ed 0x1ab479349ef899a 0x280e08e83f693f3 0xfca50bc74f0735)) (q (w 0x3cc02d4a19883a 0x286e0798bd480b7 0x230426482411121 0x5cc66f489193de) (w 0x26a44cb49ef82f6 0x77a4cbc0f51972 0xccc5c349a99c3e 0x27ba512c37106da)))) (q (q (q (w 0x241c20c49ef8542 0xa401280be948f 0x16623d8058949f 0x14fc535c4ab0991) (w 0x1aa436880e694df 0x18d42f18e7894e3 0x1da47a7846f0c6e 0x29c400d82b68bc7)) (q (w 0x2a1e2568dee94ef 0x29c47ad84ad0991 0xcf40d089309517 0x2a5607c8ac6951f) (w 0x2dea4d7c9af0f25 0xa8453b4a9d8e3e 0x2a7e1508a5094ef 0x348a551c2a51609))) (q (q (w 0x34743ff4aa58542 0xa5c1738378956f 0x2b0e329888085cf 0x2b1e102820706b1) (w 0x1eca568c23315f9 0xe0c3a64add80d6 0x2bd62a58b0895db 0x2c16440864f1a5d)) (q (w 0x37e44db832f0121 0x188c321409181ea 0x24429984cc961b 0xcec38e409181ea) (w 0x2cce2c18a72964f 0x22025a0ca8714e1 0x216a5a3c9bf0c96 0x6a474f485b84b6))))))) (q (q (q (q (q (q (w 0xdb413686b696a7 0x2a8c3c94b6586e2 0xf0c4544aa394a2 0x14ec4924b758bf2) (w 0x1a0c1208606924b 0x2dee35786f896ef 0x1fda5bfcc030801 0x17dc6be4b8b982e)) (q (w 0x2f2648a812c9723 0x1fc25eac15d0f85 0x34c089465b8cb6 0x2fc607b8ea68227) (w 0xb2419a83311d15 0x8f45f64bff9142 0x2fb669889ff0e66 0xfd41f780170735))) (q (q (w 0x300c3a98dbe9807 0x2461de8090987f 0x313e06e80d70d71 0x1d5a62cc3bd12b5) (w 0x2acc5074c659866 0x1ad45f88be69567 0x323e19886b70e32 0x2f22517c20f145d)) (q (w 0x123c20c4ca39b8e 0xf1c2664485890a 0x12b469a4caf81e6 0x330e0b28e66997f) (w 0x37e44db86810999 0x6443f84ccb81ea 0x16c402883dc8323 0xce41b54cd98b5e)))) (q (q (q (w 0x6fc16e82d299bb 0x339e0648a7099bf 0x1aea5dac1531769 0x4246844cf38716) (w 0x153c26f84ce99ef 0x33ee34e8cee99f3 0x5942be4cfd86a2 0x340670d82d099ff)) (q (w 0x19da681c0890259 0x13642674d098a36 0x26ae0a989aa9a17 0x31d2307c60f0b5d) (w 0x2f040074c758d42 0x348e06e86ae9a37 0x104c24786230441 0x540eb4221840a))) (q (q (w 0x34ce0d08e6a9a5b 0x34d63578f5114e1 0x131a69dc4250bd1 0x35065f584410c9e) (w 0x2b4a6a1c5d90c61 0xa8406b80dd1a66 0x352e00187fa95a7 0xfd26a6cc7707bd)) (q (w 0x1efa5dcc11f1772 0x35463fa8d4f829a 0x2c3a6b4c05105b1 0xf3c2674b0f8a96) (w 0x35d64e4800e9ae7 0x1bc4ca823303bd 0x137c6b94d7f82f6 0x17d450a4d738a9a))))) (q (q (q (q (w 0x15346354a15876a 0x240874c6b8832 0x14f42fe86889b03 0x185c1ec85ae9b27) (w 0x17842ec8ae69b37 0x36de009811e9b67 0x36e66218b250e31 0x1efa6e0c16f0185)) (q (w 0x371609887f7011e 0x374e7a380511b9d 0x2a2a411c31b1045 0x175c33d4a8b9682) (w 0x377628a84109683 0x47c01980350b51 0x2c947034b3f967e 0x42c06a4de592f2))) (q (q (w 0xa9c01989269bd7 0xb1c1658db7023e 0x20aa493caa117ae 0x20f25ebc82d0006) (w 0x11cc53d4db78006 0x198c330867e94f7 0x27160b389c49bdb 0x37be255853f1101)) (q (w 0x1c52441c5551105 0x297c17fc75b05fe 0x84c0eb4df18792 0x1c526fbc1770efa) (w 0x1b743d682c9054e 0x37c60018df10c12 0xb1401a80d11615 0x239c7558ddb0596)))) (q (q (q (w 0xc5c1b54b0b8352 0x37f6270857e9bf3 0x131a6ffc52b0af1 0x107a703c4ab09f2) (w 0x18b4601441f8846 0x10a46d6462d8bb2 0x22ae45585429c13 0x19ea70bc2711a85)) (q (w 0x135270ec4bb0a22 0x137408488a7183e 0xe0c2c78e1c983f 0x31ee2968c7a9c3b) (w 0xa8406d80e31519 0x387e22288e2951b 0x38960958eb305dd 0x16aa727c0db1d69))) (q (q (w 0x135a729c1b10782 0x114c1ef4e6787be 0x278e29489e29cd7 0x37f634f854f1bf9) (w 0x3a257dcafb04ed 0x177c4474e6f8676 0x2f842d24e73870a 0x14545dd4be18b4e)) (q (w 0x39e629584ba9777 0x134a504c54f1411 0x148c2bd410f821e 0x1e142904e8d8a92) (w 0xcdc4a98c849d27 0x14fc48c49538cbe 0x35c29086b50956 0x24663c280dd01c2)))))) (q (q (q (q (q (w 0x43c22d83510d2d 0x43e34f854f07be 0x1ad2739c51f1ce5 0x188274cc0d901be) (w 0x3a7e2da85af04a2 0x19aa750c65f1325 0x3a9e4d1831b0302 0x131a759c5f71a5d)) (q (w 0x159a75ac4ab1ce2 0x39e275ec4770a6a 0x153463b4e7989ce 0x3b062a48c769d7f) (w 0x2c22457c16d115d 0x192c2654ec38d36 0x3aec2fe88be9d8b 0x3b4632589569d97))) (q (q (w 0xb6c510804d140d 0x151608285449443 0x2f62769c0d70d59 0x29425ecc5831d56) (w 0x22c425c499b9336 0x3b5e1db87649163 0x11b476dc51d0add 0x183e1ec860e9dbb)) (q (w 0x2f2015c02b0975 0x58c76fc0c508ae 0xa0e14189ce9dc3 0x37e2772c27103ad) (w 0x14e42664df984e2 0xe5e3a983969dcf 0x133a774c2a11921 0x159a22fc5af08be)))) (q (q (q (w 0xec08f45478a8e 0x35c6914eed80ba 0x3bc60378bb89ddf 0xaa4e1c3d91385) (w 0x8f470c402b97f2 0x2fe62c185a91152 0x10623b7c5290edd 0x38664f3876f1d1a)) (q (w 0x3bce10e821306e1 0x22824c4c05d1311 0x34c09f4ef5865e 0x3bfe285813c9def) (w 0x34ca752cea50ad5 0x35c06e8f018626 0xa8416489291046 0x3cc02a827a9e0b))) (q (q (w 0x1c7438a86b50e46 0x3c261b8836d046a 0x15bc2b5844108fd 0x3c36272857888ff) (w 0xc1e0a083070291 0x4a23a0c741058d 0x329602981d1194a 0x134a787c41d0735)) (q (w 0x14ac7864f118a92 0x146c548856e9e1b 0x1de62f787789e2b 0x316e20a852d18b5) (w 0xd7212bc2570155 0xa7c349435d860a 0x121c398899e853f 0x9bc0ee44878112))))) (q (q (q (q (w 0x386626c8e188e63 0x188e31e82850c45 0x34ca78bc9cf06f9 0x294c3c54f1b854e) (w 0x3b44339478b82be 0x378e1398de294a7 0x3b4619d833d15b5 0x18da311c6230c8d)) (q (w 0xa0c5024f2584d6 0x2c2c6f8428393c2 0x304e2478c129617 0x95a793cd4d17dd) (w 0x174357425788c2 0x195c1d8446180ca 0x3ca626e84ce8763 0xf72796c4e31829))) (q (q (w 0x792797cf471ba6 0x3cc616482c70e16 0x3b4279ac69d1611 0x114c4494ed1866e) (w 0x3cee19b86849e73 0x12ea79ec7531805 0x1b745f343b18762 0x16f412885b497cf)) (q (w 0x187630e862107a6 0x32c2310c2a70605 0x29c21d4cb18826 0xa6c6ce40a78742) (w 0x10ee00d81868743 0x183a4c2c3851309 0x2ddc343460f8b76 0x1a0c22383ee96ef)))) (q (q (q (w 0xf326cec53d08ca 0x3cfe1f783f7006a 0x14f47a0c4650acd 0x19cc0da88be9e87) (w 0x197c44488a305ee 0x2a5e06f8a96836b 0xb5a7a2c3db09a9 0xa6c0624f4f8216)) (q (w 0x38147094f5182d2 0x165e10a85969c27 0x6d27a9ceab0d09 0xcfa7aac56b02a2) (w 0x90457988e30632 0x1d2432f8687117e 0x1a843b74f578eca 0x31e60a78c789eb3))) (q (q (w 0x2cda7adc461023d 0x2c44d4b378d3a 0x249e10889269ebb 0x1da27afc1650af1) (w 0x1abc6dc4f6188c2 0x5527b2cbd91ec7 0xcdc6374f6780da 0xe9458a8b689ed3)) (q (w 0x316e0058c5a9ed7 0x10d41d74f6d82c2 0x37476943af8052 0x350621f8d40886b) (w 0x31b426a83fb181d 0x12ac25688f887f7 0x253c3268822981f 0x2bcc120895e9da7)))))))) (q (q (q (q (q (q (q (w 0x14fc6be888916ee 0x193c277495f8cbe 0x238a277c4cd098e 0xf6c78f4af39e2a) (w 0x3dbe7a7800e9e3f 0x287a7b8c00310d1 0x43450f4f73820a 0x3dd600187e2943f)) (q (w 0x29127bbcd4b0ff1 0x248c0ee8a339466 0xb8c1a88376948b 0x3dee3d48d3a9ef3) (w 0x1b1a7bec0e10ff1 0x2482363c4a70a2e 0x8dc314844b09f2 0x10a41b586870d0a))) (q (q (w 0xc5c451865f17ea 0x3e0618b8b509eff 0x1022681c4e91a05 0x123e1ce8409891e) (w 0x19ec11a842111c5 0x310c592837106da 0x19dc17b80ca9f07 0xd401989908197)) (q (w 0x3e16326891a9323 0x19d42268429123d 0x19dc27c865f1146 0x2324444844b0cbe) (w 0x663298018889b 0x247e41f8ec31089 0x32ae51c8cab1151 0x315a67fc49f19fd)))) (q (q (q (w 0x14546c44c5782ca 0x36266c3856b0ada 0x3b0e16381e50591 0x3e1e02e8e990e0d) (w 0x28063248a010d31 0x1ad449d8389057d 0x180c4ec871d083e 0xdac1098674857f)) (q (w 0x375c39c43898632 0x14fc15f84c1054e 0xef44448a431566 0x12ac15f44c19d52) (w 0xcec3408a871102 0xafe1de8ea90982 0x110c2f4838f07dd 0x33c2260c765186e))) (q (q (w 0x2ace20f893b0842 0x1304221831f0d5d 0x131c25584ad11c6 0x360c3d488bf099a) (w 0xc7e38e871f0e32 0x2224260c241117d 0x23ae10388ea99e3 0x304a6ebc16d1bf9)) (q (w 0xf6422f4c138b8e 0x37f61db8ee688bf 0x3892458c38b1161 0x43c1f04e2589c6) (w 0x2fc12480aa821f 0x175c64c4249818a 0xe0c25b86c3045a 0x369c18343e1862e))))) (q (q (q (q (w 0xbac3f845f18be2 0x2bd634d8af485d7 0x149463a4c99900a 0x25ae09a896a98eb) (w 0x2dda6d3cf490ca9 0x347e79987b51a3e 0xc6c71182191251 0x19fc290893a9dcf)) (q (w 0x19da3bfc72d0efe 0x3a1a799c66109f2 0x1741c94e8788da 0x42c7334f499532) (w 0x27041694f89801a 0x2c00680969f17 0x36de6db883a9f1b 0x3a58fcb1f03ad))) (q (q (w 0xbdc1634f8f820e 0x153c63b42f985f2 0xa1e24f82869f23 0x22fa69ec4451a79) (w 0x1ca7c9c4430882 0x9042d5407382a2 0x3c3c1f94f958472 0x35342674f9787ea)) (q (w 0x3e6604481289a9b 0x22527cdc52b18a9 0x31ec58148958352 0x23062d188c09f3b) (w 0xa7a647cbe5191d 0x5e435c429f86a2 0x3e86613800e9f3f 0x2c624c8c0311321)))) (q (q (q (w 0xf4c2034b198d3a 0x22642418bc0880f 0x2c4c1da8bc49f47 0x41c2718ca8978b) (w 0x3e96011800e9953 0x32a47d3cd55001d 0x13840818a2a9953 0x297e7288a5e9f53)) (q (w 0x3eae28b851f15e1 0x297e3278bdd14bd 0x2f7428f864f12ad 0x33043738d769f5b) (w 0x194c25384a90822 0x2ef61338bbc9f5f 0x14d42088a751db5 0x17ca73ace750a72))) (q (q (w 0x388a117c22f0872 0x33c221cc5e71c0a 0x78c31a4edb8a76 0x138c0984fb18ace) (w 0x118450c83f49f67 0x18243d687af0e66 0x15de34d85769433 0x29e27dac91309a5)) (q (w 0x3cac2634fb782a2 0x17645dd8a749f73 0xe1c39783f69f77 0x2d561db8b549f7b) (w 0x1c721d5c3ab0975 0x105c2984fbf9d32 0x1c7c7bd4fc18826 0x3f0e232856c9ef7)))))) (q (q (q (q (q (w 0x385250dca1b0d71 0x3f163d484110bd2 0x24ea7e3cef31c45 0x336a065c65f0196) (w 0x2c3a66dc3d90a9a 0x3e0c2b74b0f8d3e 0x8cc11b85aa9f07 0x3f2e7ca836f1f93)) (q (w 0x14742b384210ce5 0x3f3e05280c09f9b 0x1a7c1908283053d 0xc8619a86b2853f) (w 0x29d45cb801d0731 0x34546dc871f0ea6 0x298e04d8a630ade 0x1886333833b0c41))) (q (q (w 0x9da5cbc5e11e49 0x17ac3204d15815e 0x3f4e29b867e9fa3 0x2f127eac5390acd) (w 0x3f125e2c3370352 0x10ac25d4fd79c96 0x3d7e2958f5e9fb3 0x2bea5e1c4171785)) (q (w 0x2bee31786350426 0x2c7a025c45d0095 0x15444f24b1f8342 0x1fc417489de93cb) (w 0x3ee2a880fa85d3 0x3f6e291854b115d 0x258a7eec6590fe1 0x3e1434249638846)))) (q (q (q (w 0x76a7c2c3370352 0x3afc20c4fdf8232 0x13647464ebf9d82 0x6600c8a949d1b) (w 0x4a4095808d05dd 0x290c19a8b429d83 0x1c1c38186d901ce 0x2a2a36cc01b030a)) (q (w 0x11dc6b34b43938e 0x2f34042800e9acf 0x126c26f89c90802 0x3dac202408587a6) (w 0x126e7a2800e880b 0xeaa5e6c5d90e99 0x41c7a24f6b8a52 0x3c6e1548f1a9e8b))) (q (q (w 0x2a727f0c5531785 0x1f647ef4fe393b2 0x2a9419d80ed01e2 0x33027efc1a91262) (w 0x197c77388891f9a 0x6bc47382429fcb 0x3f9e19e823b0c06 0x241e2a989071185)) (q (w 0x3c1255ec3131579 0x14ac2bd4f0582f6 0x14444cd4fe982ce 0x3fb62128be29fd7) (w 0x8b433d8fef8b1e 0x192c07184b919ca 0x3fc6150851b1a12 0x14443388aed0975))))) (q (q (q (q (w 0x341c1e98b7e95db 0x8e43c74b7f89c6 0x1e3e15088a10592 0x8fa7f9c55309a5) (w 0x27ac654423f8a52 0x3fd60818c629953 0x3fde08484e30255 0x37a27fcc2db0fe1)) (q (w 0x360c4444de9854a 0x3ff62a78b949ff7 0x2f027ffc4370be5 0x16025e0c5c107a6) (w 0x59c4f489e71df6 0x3bee24c84df0d42 0x3e6a3bcc2910ef1 0xc4304f9b89ca))) (q (q (w 0x3dda435c86b2003 0x3bee4018efb1f36 0x3dda4fdc9fb0fe1 0x400e4018f9b9a72) (w 0x2c0a802cf110831 0x137c08589c91e22 0x137c08688caa00f 0x232c803800e9197)) (q (w 0x2e4a465cefb2006 0x17bc5864b9389be 0xd2c4e0834f16de 0x34e432e434b8826) (w 0x2b2c16c8c3d1826 0x126426f8a2b0696 0x2e4c007810b0d42 0xd2c16a82e10b36)))) (q (q (q (w 0x2e4c007810b1456 0x137c24c86a10b36 0x1e3508006961b 0x93c6e08ced0f9d) (w 0xb640cf81c9187a 0x5ec51583fb0696 0x21d45c988130fd2 0x126435085c70b82)) (q (w 0xb6c3f882e309be 0x34da003c0070b22 0x104c24c8623086e 0x1c3bc8ffd09be) (w 0x2c5426f88bd0d42 0x139411f4007961a 0x232c0038f9a847f 0x1e3fb88031df6))) (q (q (w 0xd2e09f8eff0291 0x39dc47143fb8652 0x2b2c08584f0886f 0x18a278c2db11ca) (w 0x188e29d87ef0cb2 0x42c48683f909ad 0x13c400789c11b46 0x35744728327110e)) (q (w 0x188c2e6853305b6 0x3d5433e87f71006 0xfe63f88b590fe2 0x318c278cd070391) (w 0x6543e04623801e 0xf561ea84d4832b 0xb5c6d484e30c46 0x3c844b981950212))))))) (q (q (q (q (w 0x65616d81091b52 0x357432f8b711595 0x1cf445146238cfa 0x65431147799112) (w 0x188e3fb87f10faa 0x24c0fd818f1229 0x204e16d82970b9a 0x196478385110369)) (q (w 0x6543118d5d1026 0x200c1af83f90faa 0x65633e87f10fee 0x1ff20dac4f1001d) (w 0x30f20cac007032a 0x281c1bc82e71816 0x20141a8869d1442 0xb6c4018195064e))) (q (q (w 0x8043fc41958fe2 0xb9e28e8e2885b7 0x28921fcc0dd1c75 0x2b9a278c93907d2) (w 0x1154250462381ae 0x19662a586948943 0x204e06e80d71435 0x2972465cba7127d)) (q (w 0x1282472c17b15da 0x12542c044318862 0x243618c871e8943 0x26ba14fc167053d) (w 0xd5c4fe49739fd6 0x1194409841093fb 0x15ac2b68d870a2a 0x126e58a849a9027)))) (q (q (w 0x358a031c0630fe1 0x3bfc09f4a1b8bb2 0x28964ba81489443 0xc7a576ceed13f1) (w 0x262e4c58b0d876e 0x22f25acc0e100c5 0x2a4447148bd962a 0x29ae29a8a6a96df)) (q (w 0xeaa1cac5d90729 0x13321d5c41919a6 0x39a5b8c0f9077e 0x268c21b4b93842e) (w 0x2a3601d8a8c886f 0x304e19b8c8d127a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,1013416031312281672),(12,391853303446970375),(16,7674638256168252850309),(21,8302007727800624390277),(22,72544109497560029528653957),(28,1026904284635766837),(37,126457260597391),(42,144128933447737351),(44,508946894765039623),(45,391835709717291015),(49,8412152194057900466201),(57,653661659850430338636724617220),(58,9372026980913873535142),(66,571996308418521763055471616145),(72,77380660758732454326886425),(76,631406548569746802203855978632),(77,508942495712141344),(83,8707854109071898124421),(84,3689691127350883926025),(90,62128917127173),(92,68010047270111171421732997),(93,10805780496),(101,4685887361076544569390),(103,155037179535383),(116,69826370846779),(119,311980235037594164794558038020),(125,77380661380305079072579744),(135,42373807876991340385280623517013000326),(137,963870386218524806),(157,14698070163),(171,76774168810667520975085650),(172,1157565304919687264),(181,725163660230271068),(200,125905424130100),(202,869295340913229876),(205,125355601207437),(217,418877101442629640),(218,532374971835372787530464280708),(219,222855504012178968679329153063),(241,140200484135007),(242,10847144917140509089798),(256,10201243701),(257,220455974060076),(260,105565801316527),(267,10847144930335655264275),(269,1085495069048692902),(271,123152013983796),(272,628946386297930151885490462885),(274,9445818464106941382829),(277,21761550277852453192908804),(278,50581561843748),(279,15906668685),(285,30239925592079),(287,123709353992393),(290,1035927981732978822),(292,62871743399174749788635270),(298,131403989049519),(299,16040190086),(306,980482665629869768148489871384),(308,1783457341564592145),(314,508967235931873297),(321,9445602261634724921489),(323,72846082454832482526281868),(335,9408920465210451886263),(341,237713202851774116047855476780),(342,436899746289295377),(351,38387490413867435091746860),(352,9445881489759290073248),(365,14228324405),(371,38387490413872933992087596),(372,9408924951215678365748),(373,101716168220724),(380,33539064520726),(381,7121298999747529801873),(382,4021845122213212553269),(383,98833301684659791205859366),(384,490925348289396781),(387,8117432182528248381580),(399,2576135916889267167259876921819180),(400,14351859657960319279148),(406,391858251249369095),(417,8523210791),(419,106115690905654),(420,106115288604724),(421,846778995265650828),(422,140200686117036),(430,1144019321397625006),(436,1819524076029878325),(452,67074571878445),(454,27203967239142594794635270),(457,224855832338438),(458,62129185718340),(459,14647093138680357363716),(464,9445818439365111021713),(465,1031448024491663561),(469,981903480318443653),(470,1031445275444158597),(471,116561655931021),(472,8117540287063394943108),(490,972895730502123655),(491,72846304040972138493051015),(496,8560320621249775018037),(497,101167217885348),(500,1819489987679658030),(508,3320765255823653019654),(509,7121280977101072253068),(511,1837528577726980174),(513,1148519072331563174),(514,4706091021635264702561671072637064),(515,70126220901798828529885329),(516,72846340893921841952358536),(520,224306412503116),(527,51132458672198),(531,15100813376),(535,9445818464106941358256),(536,8855513638850856026253),(538,216057591832582),(539,302091525724938987123352444974),(540,69825767161901),(541,1315106070263595045),(548,29319956398883712532529156),(550,4685977453959947206716),(551,572024230469533743),(552,38387453479846891496267846),(559,1044962121640239311),(560,1787969185918369801),(575,831929559901807477600748306448),(577,123709689569481),(578,132505782591689),(579,65289632116567778698338437),(582,3320796782122099744774),(583,72846340893926240267346056),(589,8523368657783106977924),(592,77379554481080115515359377),(599,14351972260597132320786),(608,69825297113135),(631,88859848194340626935234600),(632,14905541204447678767136),(638,441403896880578610),(639,3542193743102302847003),(641,118478530806414892184436742),(644,1144037465621504206),(649,572024230469156911),(674,824258248953766023),(675,866596112242166784197556568142),(683,1008928926910300366),(692,12953329760),(699,77077913344508114606137545),(706,213861857525859),(709,14315123785353289572356),(712,1085491218207932599),(714,454917442998018099),(715,486444289657118765),(719,508963389318815791),(731,8781695141207319584934),(753,980486898678163469707078221865),(760,8855504629451437015200),(770,8117396154281052405920),(773,38085258954455229361668140),(775,1085494519158989007),(782,76775645059170552631640265),(784,571990141984759834),(785,247606143699950350403966803974),(789,819738700769837109),(790,802219301633099083632540696625),(793,4169450593401734242312),(796,55531511709741),(812,1153061707440677054),(813,1744948),(820,85222285688964),(821,67623992074276),(828,161084695289934),(831,4169455102501000265774),(852,213856219611140),(853,70126220757660545743331415),(854,216055242866692),(855,218254266122244),(856,1148522920622334121),(857,213858904293420),(858,222652312633348),(859,1819489987813892140),(860,224851335888900),(861,508962289740324932),(864,572024227247915055),(865,59379802447925),(866,572019282331312175),(867,51683154108442),(868,279805279438555332391464910852),(869,3285261),(870,855784544783220788),(871,2361467000100808409132),(873,4021845122763840700453),(874,3252501),(875,62129655373872),(876,2028456387321843234921523932602392),(877,3350805),(878,56631425687559),(880,3252503),(881,3136207730449156767750),(882,328798508603850769),(883,3350807),(884,1153061707239252167),(885,3219739),(888,3318043),(889,3350811),(893,3318049),(894,3350817),(896,3219749),(897,3252517),(898,828761844486996005),(900,3350821),(902,3252519),(903,105015239254048),(904,1085493418036633764),(905,1044962114592628775),(906,216057927548972),(907,77077839584549018143350918),(908,217707194990636),(909,828761844822614108),(910,222105241501740),(911,224854020571180),(914,27203708975713965157310508),(915,3285297),(917,463924642386616327),(918,213861052039244),(919,6778658893),(920,292756518317727752),(921,216060075294796),(922,27204004159657838140555282),(923,3431477246563149266988),(924,53881573171255),(926,7121271971551084273725),(927,4648867771589668995111),(928,38083524775852071021019158),(933,3350847),(934,486444289657053225),(936,3219781),(937,3252549),(938,3318085),(940,20937105661722705870220209271324483606),(942,3252551),(943,508942496047505425),(944,3318087),(946,222657145061452),(947,77379554359468630516039833),(948,217709342736460),(949,218259904036963),(950,224307217989731),(951,77380144799408472895103136),(952,1153054008711504025),(953,1153061708514443471),(954,56631627227183),(955,3318097),(956,58337459990946486665592924),(957,222108194734179),(958,59380540940324),(959,2576145823130181102813050780991534),(962,3318109),(964,3187055),(965,9445881489759491457177),(966,31133160660864922755940356),(967,255033179546553311831286497284),(968,3318111),(969,454900949786730537),(971,30225285519868054475153412),(972,140202833862860),(973,8892371098750474723463),(974,959377234770149510),(975,8892362091551219982469),(977,508962288129548305),(981,2400521),(984,32946549349750620708782124),(985,436889300727111688),(987,14647106647829904506884),(988,14647138180724011745284),(989,9371972920119111884869),(992,869298094323564697),(996,69827176046639),(1003,495452589698260999),(1004,314454301432251563378183651334),(1027,436889300593090577),(1028,4169401049959085973521),(1029,8523260544995784310824),(1030,1044962119425335471),(1031,8781695141206782714022),(1032,100061396803607),(1033,29319919505393918195007513),(1034,132506654990537),(1035,314473646016437503046470606892),(1036,436900846203306001),(1037,38386715538020300755558444),(1038,4169401049959085973511),(1039,14905478154053499658272),(1040,34156250045217882449068076),(1041,29140413947945),(1042,122608030015634),(1069,9445602263832203878449),(1077,139652339761278),(1088,463922444504809545),(1089,140202699579596),(1090,101167217877125),(1091,846777897163497605),(1092,8523595838),(1093,328789163828887559),(1094,95118830076058),(1095,59379802611780),(1096,314470623664994976676645617668),(1097,1148536666665377990),(1098,463909248217456662),(1099,463922444504735766),(1100,1040455223679312073),(1101,990911775527551116),(1102,1148538315932745878),(1103,423386197889835033),(1104,34088551882774),(1105,8523579452),(1106,1013428127551529110),(1107,999917329071923353),(1108,60480052568134),(1109,3542202753600629358668),(1110,106113677860960),(1111,77077323035185857238147225),(1112,454914145604149284),(1113,8006751703236677795904),(1114,833201119059836952),(1115,1085494518219350182),(1116,1148524020133732502),(1117,1040432131384615062),(1118,8523368657784315240580),(1119,8523726942),(1120,38387195225429858958237718),(1121,968384434159108228),(1122,495452588557656105),(1123,119307280056392),(1124,8523726910),(1125,314470925711986937148620578848),(1126,418874352394715142),(1127,2875675),(1128,10805780544),(1129,7969822186296669438016),(1130,3172948079714691497988),(1131,106115355779241),(1132,106115288473640),(1133,101715093749800),(1134,9408924968811555397777),(1135,7933059319581075726472),(1136,633902377621486702610177392800),(1137,3320765255823988736044),(1138,65289853058609664890413097),(1139,56628540219439),(1140,9408924968811891458255),(1141,7121222419309793493125),(1142,8560262140434176327816),(1143,105015844151461),(1144,118761551667401),(1145,571992890495336480),(1146,140200551833772),(1147,1026904285508378648),(1148,2292135137996457148764911801876486),(1149,72846340790327503502999688),(1150,508967235126427693),(1151,88520954478656),(1152,10805780576),(1153,69825498669118),(1154,1144019321397624999),(1155,77077138554231571474866308),(1156,572019281996062790),(1157,7969714099905612619909),(1158,1842007985816551470),(1159,972883634733392008),(1160,968358042658717828),(1161,118207768879236),(1162,100615582834820),(1163,38387564173822132165812249),(1164,1002769818758124531896023425049),(1165,571992890495352870),(1166,1736791),(1167,77077544396099341609861184),(1168,33854018585810625662386222),(1169,900803498021822473),(1170,572010484829118496),(1171,160950945708053964401347338262),(1172,32989040255012),(1173,178676679950412),(1174,67627213692964),(1175,572010484829143110),(1176,34088551882790),(1177,7674768860557446594696),(1178,463926291520200745),(1179,454892702644117542),(1180,571992889958408224),(1181,8523710556),(1182,571992890495377446),(1183,14905541230836763238432),(1184,8412616123095850721344),(1185,1080989267109191734),(1186,508960090381426720),(1187,633898146676441616215547707565),(1188,9408924972660719100111),(1189,35737685065760),(1190,4685909891719534927897),(1191,67077793128493),(1192,97311141625888),(1193,572019279445590071),(1194,83015275585544),(1195,454914145604223049),(1196,1080989268317151304),(1197,328801260268757017),(1198,62127776047141),(1199,314470623664981465878099370028),(1200,8412616117598292582454),(1201,8187912261),(1202,127006881923183),(1203,508960089106333704),(1204,4169401049959085973529),(1205,85233956170207278378991634),(1206,508960089106333764),(1207,495452588020785190),(1208,1026935627428962436),(1209,7969952762092520382505),(1210,12685058222),(1211,6174695484),(1212,50583239688252),(1213,454910296977907782),(1214,4169419059958408093734),(1215,900799097895395409),(1216,990895282853126277),(1217,69825297104947),(1218,436895898602676297),(1219,122606351818844),(1220,328793011515498503),(1221,11602029744235765462314921745657111769399194665004),(1222,30240126844950),(1223,8523143429417253658646),(1224,47832446869511),(1225,67077793423452),(1226,454892702174330888),(1227,314467601055266492132563820548),(1228,7674638263316085088398),(1229,454914143926263849),(1230,3726571094801937383449),(1231,936832844864536709),(1232,9371810785587945980051),(1233,67077793030189),(1234,4649007398023202455628),(1235,574473998380395573308752715798),(1236,2398315446753523138568),(1237,436884902009708561),(1238,15301746797),(1239,66498890031566697129222185),(1240,13825794191),(1241,328789163828887577),(1242,60480052420678),(1243,495452589698629654),(1244,77380661164111953577377937),(1245,77378373727310567045054480),(1246,508946894765105169),(1247,572024230469492830),(1248,106115691372716),(1249,1040455223477985487),(1250,9445746381771073061038),(1251,423386197420032007),(1252,972895730301067411),(1253,1153061707440644286),(1254,1153061707843379407),(1255,12953559214),(1256,887264655956156457),(1257,9445746381770670342318),(1258,101167216959525),(1259,436884902144081945),(1260,38387490413869084560539692),(1261,55617339782617703767531593),(1262,7969822193993922060423),(1263,9408924951217289207968),(1264,9445602261634725052576),(1265,77379554463064067738771616),(1266,77380661380305078804144288),(1267,77380144799408473029337248),(1268,9445746396066469306528),(1269,7969898764533436194949),(1270,67077793423420),(1271,1764713253186938012756388855562244),(1272,12818833502),(1273,62129185521700),(1274,118761551593565),(1275,508946894630821896),(1276,252556090025577527100190015492),(1277,9445818439364641030196),(1278,1148544910922014895),(1279,463926292795432998),(1280,9408839381171007447110),(1281,360328106927726617),(1282,77378373745326616365760657),(1283,1148524020201087142),(1284,1148541614467752086),(1285,846777897163235461),(1286,8855473099851636269140),(1287,463918595878494230),(1288,127558852092039),(1289,69826572509278),(1290,72544146260428394725236807),(1291,14315123807345938309124),(1292,20937612838337926415639070233078210578),(1293,62129185456164),(1294,508966136420106257),(1295,1040449723772100743),(1296,8154307659574887465100),(1297,68009493737162027396350088),(1298,990891435502076044),(1299,101167352111254),(1300,70126220906302428157116551),(1301,1148541614534877334),(1302,828762946816958503),(1303,4685981960860659458085),(1304,140202632265839),(1305,1080969473349263401),(1306,77077913362491722225729560),(1307,1148519072331563158),(1308,56631627399206),(1309,8855473062466562695209),(1310,72846304040972138493558920),(1311,6494006103054195196039),(1312,8855337954475728314409),(1313,47832917008403),(1314,72542928739281935305875494),(1315,999920077381402771),(1316,34156176199688195116933124),(1317,972883634532065416),(1318,9408668240540501065893),(1319,7674732831760427630725),(1320,454896551270432809),(1321,486444291267928137),(1322,508962287257034793),(1323,4169401060404647960601),(1324,7047444454062500708488),(1325,68916889132204192324452512),(1326,59380406648868),(1327,30528513265603572209623046),(1328,508960089106317320),(1329,18777373921610477923294366694851928096),(1330,6789217026189180969033),(1331,118210788769887),(1332,31131979875570177766735876),(1333,53332421566486),(1334,1787959290313760772),(1335,69825095983126),(1336,378315564046663684),(1337,463924644199129120),(1338,1837530776884428881),(1339,25389656068923175989297158),(1340,53332018855968),(1341,508967237811183693),(1342,69826572492860),(1343,495452590638030889),(1344,3173083187703512612868),(1345,4648863265240792809516),(1346,19042611016973841802141704),(1347,51682885427219),(1348,508942496047636512),(1349,3468379745206075965444),(1350,212951378718396210411777228823),(1351,571987392802971689),(1352,5704917069),(1353,279253416822448153),(1354,391843407506776071),(1355,27808430148951558582378502),(1356,15089819488501457166344),(1357,15089819488502061203481),(1358,33854018585804027250196524),(1359,454896551404675113),(1360,34088551653395),(1361,250089278182088114108220383238),(1362,463901001746030614),(1363,106115288473652),(1364,53332421550148),(1365,572010485097603104),(1366,216195324652478471),(1367,18610672678221916912980718385530798089),(1368,8043627195132630155404),(1369,69824156344390),(1370,105559626096665),(1371,1026877343580725289),(1372,463924642386993193),(1373,1148536666665377993),(1374,6174498869),(1375,69822679752751),(1376,15089684372816524361732),(1377,463922444504735795),(1378,3726625152843020312601),(1379,105565935550637),(1380,175375997321260),(1381,869299193969549462),(1382,12953329680),(1383,105560699969577),(1384,33852284393686771089858576),(1385,119988027666791615414214681),(1386,4648867771589467684908),(1387,328785314934104086),(1388,572019282331623504),(1389,2361457992901419450412),(1390,436889300727177233),(1391,4648867771589669011500),(1392,62129185767492),(1393,125357748953229),(1394,77380661294669605875671081),(1395,247606143699950350403966746630),(1396,594278925824170941534547869856),(1397,508962289740324900),(1398,138847336004556071919163742092154506379268),(1399,6174416941),(1400,33853465129440271045066768),(1401,240187571588602907677344235552),(1402,1148550411634614491),(1403,33853243727977340482420752),(1404,279253416017141785),(1405,279807697290302658488111005712),(1406,33852284393686771224117264),(1407,59380406231045),(1408,1040453574210543817),(1409,981902929958609095),(1410,495452590168531017),(1411,999917329072070806),(1412,1153061708514517214),(1413,6328005190341552690588798599800251839134675065161369608568836),(1414,2576135916889377861236767328682028),(1415,1148541614736023735),(1416,1148550411030372535),(1417,4685936903971114770473),(1418,118209782145156),(1419,167681563672652),(1420,77077913376038258994585776),(1421,30239858483222),(1422,59380540940356),(1423,247725470450524196),(1424,55531578957860),(1425,6778691661),(1426,6174548027),(1427,14905541203348301398060),(1428,26391030718471),(1429,787368252881775604444546121774),(1430,33853944789827131569438764),(1431,69825297080375),(1432,69825297129531),(1433,463926293466570784),(1434,508966136890007593),(1435,9408924972110560370878),(1436,1071983720276877513),(1437,1085498367583903945),(1438,1148550411634532553),(1439,3800484196624749502471),(1440,15905554492),(1441,28412966872745219692101636),(1442,360328107062009881),(1443,4685981958111276752969),(1444,572024229395554336),(1445,6778396717),(1446,10219933115482406223945),(1447,69823350923296),(1448,59380406452284),(1449,4685981958111276490793),(1450,436896997912944648),(1451,33853944789827131569438781),(1452,8412152194060115058713),(1453,108312969494662),(1454,454914694219014180),(1455,436889300592959505),(1456,247720521641435143),(1457,2751774725),(1458,14905478154053365456928),(1459,9408879932265995960510),(1460,1040449725718405270),(1461,391858250309730311),(1462,77077913200375332196450464),(1463,27203967252656141717848108),(1464,423386198628032519),(1465,972895723387936791),(1466,508963389520404559),(1467,110621398517234025747955790),(1468,572024229395554366),(1469,158880638222340),(1470,9445818460806795624557),(1471,69823399119555766512722052),(1472,53332622876704),(1473,6174761020),(1474,1148550411634417830),(1475,1819489987478298665),(1476,571992890025566240),(1477,900782054391398432),(1478,1040453574143320214),(1479,67708037221178442364682390),(1480,572019281995980887),(1481,5963711797206095146526713565085700),(1482,1153061707239055532),(1483,62127776047145),(1484,1153061707239137452),(1485,1148550411030372524),(1486,1148550412104114353),(1487,463926292258414633),(1488,9408924972109419585729),(1489,1040453574143418569),(1490,999917878961684551),(1491,1824027674583752780),(1492,1783495277937418316),(1493,70126220825214540153864254),(1494,906210194089666827543604756526),(1495,62129185620016),(1496,1148539964663324862),(1497,53331481591825),(1498,436900845800923153),(1499,122060220317767),(1500,67103315448891718815129608),(1501,7248552027),(1502,35737148137504),(1503,574473094970082794893887996036),(1504,72846304000439192561197189),(1505,9445881515601102094555),(1506,549710667369639997507639894057),(1507,7969916788280344584325),(1508,7969822202789545181316),(1509,126452360945775),(1510,508962287793905705),(1511,990904630581133457),(1512,1153061708514181295),(1513,2271852728392916064217720206721040),(1514,819743653135564816),(1515,117661972742198),(1516,463926291318824992),(1517,463924644064911433),(1518,55531914502217),(1519,463926293332353097),(1520,98531513046213137300832328),(1521,277331515718200808123054522372),(1522,463906499438460975),(1523,463924641380319239),(1524,2089231806845254059076751080964100),(1525,56631426162767),(1526,2555860939762476901350322098241609),(1527,1148538315999994054),(1528,1787976884513071108),(1529,77077212210541897152167974),(1530,67077457584181),(1531,1076486768202145926),(1532,311994743623349224523654709292),(1533,119859250946199),(1534,33853944789819433645621292),(1535,2068966728402263082455494190874630),(1536,436900845800595473),(1537,97926681115946059326627910),(1538,508962287794004021),(1539,508962288934920252),(1540,7969961819877565268121),(1541,1148550411634352305),(1542,454910296508121096),(1543,2292127711867563191954186176897030),(1544,69521536635570077278847113),(1545,38386567995586860485615640),(1546,999917878961954969),(1547,508960090515644448),(1548,7969822190145161535621),(1549,508966138030718993),(1550,508960090381033489),(1551,69521167687169556727668870),(1552,77380661164111953577476256),(1553,423386198426525721),(1554,463918595744276548),(1555,972878685320454279),(1556,30225949719762040749342724),(1557,508960090515800137),(1558,58337607600936671668854878),(1559,91819355553924),(1560,572019281391935567),(1561,1842020078028251140),(1562,232759931426677612220204130308),(1563,572019280922140745),(1564,454917444139032612),(1565,508946894630887441),(1566,1035925232349929606),(1567,2028481149447986733830678185058374),(1568,53332421566496),(1569,50581897322528),(1570,123314603001751481291939888),(1571,77380144799411771564171424),(1572,391858252256043033),(1573,77378373745326616231542939),(1574,508962287592579113),(1575,224853684854790),(1576,549493036112338997),(1577,77380144799411771899830473),(1578,990910679573143685),(1579,9408924968812025708689),(1580,3800421132488487018521),(1581,123708816752773),(1582,1085491219885859020),(1583,9445881514501254799550),(1584,9445881516150522241214),(1585,7933005276386621071510),(1586,1463717709329129476),(1587,14647165178680061501444),(1588,8707908163812835532964),(1589,633893310235221335507496861841),(1590,118761685901462),(1591,436884902143926289),(1592,1153061707239088283),(1593,572010484829003831),(1594,8892344075504651468993),(1595,122060287959175),(1596,436889297707253777),(1597,8302034751047589240992),(1598,8449622213886123122823),(1599,69826572509246),(1600,77380144857966262831538351),(1601,972865490711134217),(1602,571992890830938160),(1603,1148541614803345562),(1604,65289669010057028514816133),(1605,571992890495352854),(1606,571992890495377430),(1607,2089303610390326816050881071562756),(1608,35737685082148),(1609,7674768869354546274440),(1610,2597141),(1611,846764701211828357),(1612,1085494518890586238),(1613,1049465172316979241),(1614,77380661380308926557970608),(1615,69521425955105635424600198),(1616,990898033041555609),(1617,544758907139044811023771181192),(1618,534838459649020275948580544521),(1619,72846340934460285912645768),(1620,7969961824275678888089),(1621,110621361578704934185582662),(1622,9408708772936409096342),(1623,463922444504342535),(1624,139653010940109),(1625,30829748465705265861550086),(1626,7248511027),(1627,35738289086496),(1628,423386197419933718),(1629,123708816703633),(1630,255035295166724126634533765124),(1631,51682885181459),(1632,38386715538020300621275180),(1633,8302034753247350694033),(1634,34155954870293305093595161),(1635,79171347292193),(1636,83569393803297),(1637,4685936913317299150873),(1638,53332018757692),(1639,1153061708312797356),(1640,302086084451810955135031590918),(1641,14832804046),(1642,67076383744045),(1643,7859218300091178885256),(1644,8781695141207252517064),(1645,8523409190181364228249),(1646,571992890830880815),(1647,1040435979809628329),(1648,50581561778213),(1649,131957436235919),(1650,50581092057133),(1651,378315564382208004),(1652,9408852905718818726041),(1653,62129185718308),(1655,1153061708514517182),(1656,8523595823),(1657,508962289740324937),(1658,69826371133527),(1659,1040449724912951449),(1660,1148541614467653830),(1661,1148550411634352318),(1662,1148550411634352311),(1663,9445818456959444811921),(1664,569514685130579030131716055190),(1665,7859218300090709098629),(1666,436884902009765913),(1667,1040449724912705683),(1668,67076719550524),(1669,1013431976379195590),(1670,990910679573135501),(1671,8117540287063126409376),(1672,9445818439364641030297),(1673,490936345016475656),(1674,752686888506613150203798364169),(1675,1837521980522930254),(1676,140754602934335),(1677,70125667467947571359662214),(1678,463926290647785513),(1679,123315119578146137243762764),(1680,463893304023654407),(1681,1787958190802092038),(1682,3579087231799477575686),(1683,47833453633555),(1684,463918595274121235),(1685,33539064520742),(1686,216195324652363781),(1687,495452590436966473),(1688,495452590638293065),(1689,17531453724441157293981700),(1690,3431445691676259041284),(1692,1085491219550249153),(1693,13429734148748914237484),(1694,8523472967),(1695,4649011904371877331020),(1696,56630687965263),(1697,62129789771824),(1698,47832447107091),(1699,67075914219597),(1700,234200375970807812),(1701,1753173),(1702,8486502191785355886792),(1703,79169199546393),(1704,105562780213273),(1705,14315123789751604518916),(1706,7969961814928219381907),(1707,423386197419933721),(1708,8302007716804031619208),(1709,8301994206005149507720),(1710,139652338819167),(1711,17046405180),(1712,1080917243191697440),(1714,1080973868241920017),(1715,508960090515742793),(1716,896320791733518471),(1717,1148541614467629206),(1718,9445818456959444689056),(1719,53332421533776),(1720,62127776063527),(1721,123709488226505),(1722,7969961822626344124548),(1723,84023517582450822507331602),(1724,999917878961823879),(1725,999917878961578119),(1726,69826371084375),(1727,3726571094802340061209),(1728,819738705199775877),(1729,38386900045993434027507756),(1730,123709689569425),(1731,53332622811168),(1732,29319919442335276604948512),(1733,30829305680793252013326340),(1734,117662039179350),(1735,463924642588205063),(1736,7896107245602079424593),(1737,572019281593229374),(1738,17531416839961858464342022),(1739,508967237542551600),(1740,50582702825532),(1741,1148545463832207567),(1742,4686022487208381456452),(1743,495452587550908438),(1744,572013781216305199),(1745,999917878961954963),(1746,77379554481079565961142425),(1747,302088200883787143912926838834),(1748,824258249356419222),(1749,8191327264454791602311),(1750,3542193746401240399948),(1751,631421661064923781390836826246),(1752,572024230469533775),(1753,279807394320928447888084844550),(1754,572004986935435337),(1755,117661972824128),(1756,1783476034336047136),(1757,7933005263191407771793),(1758,234200376306352132),(1759,1783478785128718412),(1761,1148548761762848940),(1762,7969822190145160937488),(1763,990909029500002437),(1764,391847256133115929),(1765,69825498636350),(1766,963883583378350217),(1767,1148550411634647206),(1768,454892702644117512),(1769,1148550411634647175),(1770,968375087236694169),(1771,9408852905719489896601),(1772,463904850171043881),(1773,463901001410486280),(1774,1837521980522872908),(1775,123616428434603792144596998),(1776,1819487788119474220),(1777,508929300431577105),(1778,227808171195749114825434210350),(1779,3210048751038498021398),(1780,549493036447866899),(1781,118209782169747),(1782,554004883889045550),(1783,572013783632502857),(1784,772461571086615318675224158595885870416136884858881622020),(1785,65289927187904618030112904),(1786,10773389486384832880644),(1787,463926289976598566),(1788,508942496181952553),(1789,454899300049502253),(1790,436896997912944662),(1791,8302034751048126169248),(1792,328789163828871193),(1793,1315079681447624741),(1794,55531914371117),(1795,51133398310982),(1796,4021822604766240997454),(1797,25993934493259411985842180),(1798,436899746759057433),(1799,436884902143983641),(1800,161082346160172),(1801,2048766024654777453000669905854468),(1802,7248502869),(1803,508967237810921513),(1804,9445818456958974992544),(1805,1035941177416278183),(1806,7969952762093124419621),(1807,28715308972093318854197292),(1808,508963389520125993),(1809,8523710524),(1810,532374972499518631726086824086),(1811,572019281995767863),(1813,572010485164728400),(1814,4685981954812607651913),(1815,508966136688746544),(1816,2089231806845364757556692634509316),(1817,255033179546553315131432206361),(1818,53332622925904),(1819,6789217026189516513353),(1820,88255311515560969450618884),(1822,3959857188),(1823,34088820334630),(1824,572024229798355023),(1825,14942326625993236824068),(1826,30527516988283608685920260),(1827,314465485176787228646323568644),(1828,6107603012),(1829,55531444805705),(1830,14905261978522338271264),(1831,218258762801158),(1832,454917444138770437),(1833,495452588758982663),(1834,463926292795170823),(1835,436891499951816712),(1836,69826370871355),(1837,1824010629938421776),(1838,32946955137576299659534361),(1839,2324505951910792208401),(1840,549493036112338963),(1841,67077457748045),(1842,360328106927792153),(1843,69521425950597087591841926),(1844,283753167957860360),(1845,1035942826683719814),(1846,508942496182009897),(1847,69826370822199),(1848,7248535643),(1849,62128111853641),(1850,1837530776884404256),(1851,7248240693),(1852,123709353918617),(1853,855784546662424726),(1854,27203708975711765798461486),(1855,508963389520388169),(1856,62126769553453),(1857,62129789599789),(1858,436884902144024601),(1859,436895898267099168),(1860,391843405828792327),(1861,30829748429675369062522886),(1862,9445746396066402181280),(1863,67077793497165),(1864,52232104517700),(1865,14942295096402295554124),(1866,15053052131384536809549),(1867,1819524072808636460),(1868,222656809082886),(1869,990910679572619397),(1870,67627347927078),(1871,9372026980913873797318),(1872,69826572492892),(1873,508950742586228783),(1874,123314012683421475182051360),(1875,62129185398829),(1876,56630687752199),(1877,56631426015279),(1878,2398355985748178935849),(1879,508950742452011053),(1880,972883634733392022),(1881,4685981958111545188425),(1882,59379735519302),(1883,319781964573900807),(1884,98531217785703672605704233),(1885,62128782958640),(1886,4169401060405856100425),(1887,1013428677844238471),(1888,534848132126051359691210145937),(1889,88859811125191751070040070),(1890,67625804152854),(1891,37936372719621),(1892,7121258459652958896152),(1893,69826572312624),(1894,14499388562457818710020),(1895,67076987822125),(1896,4685756755037546512428),(1897,508942495577907241),(1898,123616465476733266517180420),(1899,14942268071505056833607),(1900,52232909922372),(1901,69825498636335),(1902,53331481927712),(1903,7637744768020833730696),(1904,7637821338010592051336),(1905,69824827506767),(1906,508942494772543524),(1907,69822679785517),(1908,35737819324452),(1909,9408663735841026416790),(1910,328784215422476295),(1911,218256615088134),(1912,67103315448891719419166745),(1913,59927746158624),(1914,105007051874326),(1915,846764701010518156),(1916,6107603004),(1918,15101305038),(1919,121508518387858),(1920,151045309478389147428267900932),(1921,1148541615004565708),(1922,3726490030008644608022),(1924,152460957053539787164830354272960368492548),(1925,824258248752439446),(1926,8302034749398523125920),(1927,11953940565911451246596),(1928,1013430327178879126),(1929,7248289851),(1930,53332018831392),(1931,9445602264932790157472),(1932,59379802349605),(1933,2029371555881054167044),(1934,8412706195643724668980),(1935,1044962121572868231),(1936,869295895434592406),(1937,3221561349),(1938,508966136889843753),(1939,631418941461512557183219908808),(1940,999917329072046233),(1941,62129655373895),(1942,999917328266616985),(1943,77077913371533560258347208),(1944,118478493705750165850341382),(1945,6376087612),(1946,1148550411634589889),(1947,490917101146767368),(1948,1148536666665394383),(1949,572024230267854903),(1950,119989577323913041765015622),(1951,98531217821736868141146180),(1952,436900847076106313),(1953,572010485164662857),(1954,1040450275608043655),(1955,1148550411634647238),(1956,15089819498398605377561),(1957,30226798351064124178899015),(1958,7969862735186661417110),(1959,968375087236694163),(1960,72845455346594921403482248),(1961,4686022494356817854511),(1963,38386863166017186210226230),(1964,72846082639509208333557920),(1965,14647043574892045975570),(1966,990911775527501957),(1967,8302034751048126169233),(1968,27203708975718360653381641),(1969,27807692135049229513048068),(1970,255046176864227267147611553796),(1971,87045352525140980528250889),(1972,4685909879623900274705),(1973,1013428677710028933),(1974,123708816695429),(1975,7932928714642998476932),(1976,131955757547605),(1977,1040432681274515591),(1978,117657945415704),(1979,1753300),(1980,77076142290422408846508185),(1981,33853944789815585354924076),(1982,14227513369),(1983,572013232131653685),(1984,486444289657151541),(1985,29319845731931171823517728),(1986,4685968447310448222249),(1987,1319601424962887689),(1988,69521425950597087592112275),(1989,869295895434592422),(1990,900812294652584073),(1991,968358042658816132),(1992,1148541614534877319),(1993,8523489359),(1994,56629546967087),(1995,97926681115942210632744964),(1996,7969898751338826875013),(1998,557140121105163047491669123232),(1999,15089675365617135403014),(2000,7969822190145161543812),(2001,574474001996506921287833665669),(2002,90719508308102),(2003,65289927187891973176475780),(2004,1148541614467260563),(2005,33853465142953269151776784),(2006,55531042086985),(2007,2576078971043255406898245378867224),(2008,77076031272140709898616880),(2009,7933005276386017091720),(2010,999917878961709188),(2011,436895898468360217),(2012,4169450601101000327247),(2013,1837530777152921681),(2014,55530505183240),(2015,3136207726600731697158),(2016,123160135106767),(2017,436900846203641888),(2018,123314566121771383975936044),(2019,571992890830856224),(2020,56629546852399),(2021,463909248888594464),(2022,67076719624269),(2023,7674768869354546274446),(2024,72846562326921515114274992),(2025,314470926154717812563137478702),(2026,436899747228942415),(2027,1010192925337509784204096380972),(2028,990910679573209293),(2029,77077323021672859131453593),(2030,1876020),(2031,4685936895723972141081),(2032,9445881515601102069975),(2033,2576143351783574328584661903982636),(2034,38386973864502624180953141),(2035,572013781216280623),(2036,9445746397715736731841),(2038,33853944789817235360546820),(2039,33853944663714794848952324),(2040,33853502000405471316860981),(2041,1148538315999994006),(2042,7933005276386621071507),(2043,7933005276387560652953),(2044,106115288719412),(2045,38386604848540962192212012),(2046,9445881507353757933740),(2047,130307430523052),(2048,139652204838999),(2050,8302007728900136337558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2700077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa841638a8d0589 0x323407584d6951b 0xb1c78d82ca99db 0x317e30b8c5e9a6f) (w 0xadc6b1c31b1e01 0x35545058fa09b83 0x38a60af8a4b064e 0x17645a88e1d1435)) (q (w 0x28465088a289c3b 0x146c2ec870515d5 0x24b64968bf48e0b 0x1282514c0f50ff5) (w 0x27a463544a182ca 0x295a250c1650942 0x27544f94c6b8a36 0x10424eac38b180e))) (q (q (w 0x35943e84e3b88e2 0x3bee29a8e349acb 0xb1c69b85e11969 0x3c1e2fe867e9e03) (w 0x67c745823100e9 0x37041644f1b8b36 0x29b44504dc18542 0x3e6e56987189eab)) (q (w 0xa8407a82c90342 0x285e3968a169f43 0x19d27f5c4950af9 0x3e82180c31b0602) (w 0x3e6a7d0c2a11046 0x3532801c2a11046 0x3652374c4cf0dd2 0x3536318803f0466)))) (q (q (q (w 0x401e5a884b70cf5 0x401a804c1610afd 0x1d7c3e150078bb2 0x6a4772500b906a) (w 0xc8619883209dcb 0x300a193c3270fe1 0x82806c5d90bbe 0x17b42e8424b8496)) (q (w 0x114c1ec89470c86 0x58c14d8c928ba3 0x2c6e58d8ea2928f 0x324e0d781b11f7d) (w 0x3d5a2dbc5c10b6d 0x159a751c8891982 0x36b27abcf930a7a 0x36b4750500f8a82))) (q (q (w 0x150419e877ea023 0x22fc4648e6f1d1e 0x39aa6bec65f1afa 0x28c4cc80bd008e) (w 0x2d5c49d50138096 0x197c28d8ab31a12 0x3a5a5abc53d0a6e 0x198c6f44fc79f8e)) (q (w 0x18546408692a02b 0x3d866948f609903 0x3c9a80bc5391f85 0x15aa793c4170aa6) (w 0x194c18050198a2a 0x3dae2738f6aa037 0x2acc2668d271c8d 0x17fc3e486349a4f))))) (q (q (q (q (w 0xa8c53e86229c8f 0x407632f89a30626 0x407438c80d70d5d 0x268c69383eb1c8e) (w 0x349e61b805d0cbe 0x19aa665c3bd1995 0x3bcc1b88bf5041e 0x11dc5cb466b862a)) (q (w 0xfda3bfc8e30efe 0x132a779c96308de 0x3e546078da701a2 0x350c1f583ed0d5e) (w 0x144c72385e31d1e 0x30dc32f85ff0f92 0x37a2607c06700be 0x2b6c38f874d0eda))) (q (q (w 0x11bc2fb8f25166a 0x1dfc35789631d1e 0x303c33f8e230bc6 0x19c02f8c370cbe) (w 0x2cd42ec876a8bc7 0x1d1c068833f0caa 0x1c6410186b517e2 0x13241f58b970e3a)) (q (w 0x131c4448b4719e2 0x197c2f184ab0a7e 0x375a2f1c06700be 0xcac3f847479e72) (w 0x6260c487f08657 0x1fc23a6c8850fe1 0xae43f84325864a 0x1dfe44387f08573)))) (q (q (q (w 0x1fc232ec2af0cb9 0xb743f8418f831e 0xb7e16f87f085bb 0x1fc2191c3230fe1) (w 0xabc1784197832e 0xbbe15782ee85e3 0x6720ccc2af0331 0x292c3f8419d855e)) (q (w 0x221e4ba87f0910b 0x1fc24baca0b0fe1 0x26ec3f84a0b9596 0x292e52d87f09377) (w 0x1fc24efc9df0fe1 0xabc1044a5b9896 0x2b2e65087f08413 0x1fc2532ca650fe1))) (q (q (w 0x38dc3f84c0f9b52 0x328673d87f09897 0x1fc26d4ceeb0fe1 0x1c6c3f84e379e16) (w 0x238647087f08e37 0x1fc245dc8bb0fe1 0xb043f84e7b9d92 0x181630287f08583)) (q (w 0x1fc2358c6b10fe1 0x337c3f843e387c6 0x1f063e087f099bf 0xc1a712c2af1c49) (w 0x15143f84307855e 0x17c615785f08a8b 0x1fc2157c2af1d81 0x1c143f84e299c52)))))) (q (q (q (q (q (w 0x27564ea87f08e0b 0x3c9a3f8ca250fe1 0x9cc0ef4a2589c2 0x385422784369d83) (w 0x2c8c32f85d91b62 0x222422588aa889f 0xfd2764c65f0d0a 0x1662775cf931a7a)) (q (w 0x18d41fa819f142a 0x7741c181710bae 0x27dc7608a1d08f6 0xf94312827300da) (w 0x20945e149f7839a 0xcec3ec413d827a 0x191c21585988fb3 0x1f2473e442b8bd6))) (q (q (w 0x36c43188e7105ee 0x3a3c45f88c91c46 0x1cbc47145eb8cbe 0x385c59a82410886) (w 0xe441ca46478bb2 0x176470a873711c6 0xe563588cde8723 0xb4c3bf80d3185d)) (q (w 0x209635882dd1942 0x311c24188991785 0x243250ac54f0afe 0x32245bf490d8622) (w 0x222c35a4b3587a6 0x38446fa4b7f9a66 0x315a5e1c5d90bc2 0x2aea617c54b0a4a)))) (q (q (q (w 0x17642f54abb89b6 0x3afc3ce84ba988f 0x143a644c4df047e 0x10642a484d301a6) (w 0x137c11f8d731912 0x269c266450f8a56 0x33d46be49a79972 0xb143288ab89913)) (q (w 0x337e17582b89573 0xdd634883750d31 0x1a426beccc11191 0x84c7114df58aa6) (w 0x38460b9831b03ae 0x1da273ec5111985 0x37408b86af1b0e 0x3b067ee80629d7f))) (q (q (w 0x12a41648be711a9 0x6a455c4f0b8ca6 0xfee10383fa9573 0x22ba792c1731e6d) (w 0x22be2a78dd7085a 0x2d761c58b5d1161 0x1f427181070251 0x407e4f589149e6f)) (q (w 0x2fd4810c4290bd1 0x238a811c3170cee 0x2f8c70a50259692 0xa141bc4be3881a) (w 0x391c7e950278d3a 0x40a6190858a9fa7 0x40ae0718a8d1252 0x3332816c1711871))))) (q (q (q (q (w 0x75a1f0c31707c2 0x904498502f86ce 0x17643cb4241847a 0x19dc672867b0cc6) (w 0x9841208634a063 0x36466c8856ea067 0xb2c01e82a901f9 0x1b840d48ab91236)) (q (w 0x1b8619b8719153a 0x38f473b817b2041 0x28a4416502183fe 0x13c6b448119022) (w 0x253446089969453 0x230629d80f51aae 0x2d042cc494d81ba 0x2f4634e8bd09683))) (q (q (w 0x131a6abc05b189d 0x14e42fc83c3136a 0x35a624c8f0c936b 0x31827e3cfc706d9) (w 0x3d419f4c618d36 0x347c255874b0992 0xd435c433f9242 0x84c5a790248e97)) (q (w 0x1b041b8851d0a2a 0xc5c4518bf502a2 0x14dc80c42138cbe 0x2e9c26089029a3f) (w 0x1e843d38b2d0d66 0x130633885e91e86 0x2f3a812c2410d09 0x86431850358a5e)))) (q (q (q (w 0x40de18a826d056e 0x130281cc03f1b29 0x24ec7e682f7043a 0x197c4448d090a36) (w 0x238c39b8b828983 0x40ee10789289707 0x40f62a784df1601 0x18ba81fc4411f89)) (q (w 0x119c317504188ee 0x41162708c14a087 0x3982823c0e11519 0x35c474e4e618952) (w 0x3522824c5f71c8e 0x4c08e86b51bc2 0x351c74383f70952 0x874596838508da))) (q (q (w 0x34245ab893b0782 0x197c29b853d0a36 0x1f241198e9c9bc3 0x413630188c8a097) (w 0x2b6a827c10b09ad 0x3c417c82cb035a 0x24c401d88a0835b 0xa84672902aa0a3)) (q (w 0x98c75d502b862e 0x1ea423285e90ace 0x1bfc38486b30e5a 0x8b44c286c3030a) (w 0x342432586610cc6 0x17a607183170b0e 0x17a44c2c64d19c9 0x33322f4c3171a12))))))) (q (q (q (q (q (q (w 0x146c18b86c305fa 0x18263048be085fb 0x3c4c3628db10721 0xe462ec865f129e) (w 0x1afc7488bb500e1 0x36c72786ad0ed2 0x176c55480e10d7f 0x176e23b83ef006a)) (q (w 0x14641f780350d7d 0x146623b8aa914c2 0x165a35fce911e81 0xf346064597843a) (w 0x1d6c71c8001002a 0x129c20887330e12 0x30321e6c64f1872 0x360221fc3f7087e))) (q (q (w 0xd243bf4be18016 0x2dfe5bf871c9873 0xa8400280c917fd 0x36062568a0e97ff) (w 0x2dfa647cc8f0586 0x34ca71cc3350662 0xcf48124e91861e 0x37435a84f09e83)) (q (w 0x21c40a8894aa04b 0x128a829c8450fd6 0x360a20ac417082a 0x284c7478e590672) (w 0x197c4a785f718fe 0x1da45788f3ca0ab 0x18042a0845095e3 0x3e7426844519f26)))) (q (q (q (w 0x3cf618b900689a3 0x2c92661c4df1985 0x4c3a54f9d896e 0x35223a5c3f707de) (w 0xfdc1f78013006a 0xc84071858a9a93 0x3dfa2c5c2a11922 0x3b9c5935057866e)) (q (w 0x146c4154b27867a 0x416e28d87f8a0b3 0x1c72176c2ed11f5 0x1c5c2da48fb9cee) (w 0x153c48f47178b62 0x17d481b491f907e 0xcbc2c586991006 0x2e222c5c2a1058e))) (q (q (w 0x10447e3890d0f92 0x54c5d98d1f0eca 0x41c7584b898cbe 0x3f1e26e8aa71a3f) (w 0x1fba200c4850801 0x10fc52f41fb83f6 0x12163dd88790972 0x4c43ddc32712e9)) (q (w 0x2a9c3fe816d09c2 0x5b47d34a5f8ff6 0x297c3fe84e1154e 0x6443f74a5f8ff6) (w 0x1a8414283808323 0x3e9e6ed8800850b 0x1ff40b684e1184d 0x297e3fd8aa714be))))) (q (q (q (q (w 0x1f4a82ecaa7184d 0x1de4059800f0102 0x416c12d856b0ace 0x2a9c6aa905d0cb6) (w 0x35ec3dd800e8167 0x2a9c6aa80b30a66 0x1eee55387ba8167 0x21546258fdd10f1)) (q (w 0x181a6bdcaa710c2 0x9f40d487210f12 0x5c4342862503b6 0xe0415c832f0d46) (w 0x228c7a1830d06ee 0x96c2ae835f15de 0x416c3fb8abf0cbe 0x2a9c04a80ad1af6))) (q (q (w 0x2cc26e87bb00a6 0x299c3bc427d8fde 0x12123c4caa720b6 0x218442a851b1fba) (w 0x9f401780470f12 0x14c05984dd0246 0x2ce0af825b0fde 0x16c47e0800d1ccd)) (q (w 0x175478e83fb033e 0x48c0cb822903b6 0x1a34345817109ba 0xddc15c8e29069a) (w 0x57c193878b05d2 0x14c2ae8aa70166 0x38a2059c25b0fde 0x1fec05984e3154e)))) (q (q (q (w 0xc9c3e040b394be 0x1fbc0ef81710247 0x3a059c0b300a6 0x3f7441841979a0e) (w 0x196c4158c4b04fb 0x2482174c829154e 0x24ec3e487ff0bca 0x1de429b853d0d0a)) (q (w 0x5c40ec8d7b0cbe 0x76655381151cf6 0x18940ec85110c09 0x5a4502828f0d46) (w 0x166c4ba865b012a 0x7241978fdd064a 0x27041a78351033e 0xba408482d71416))) (q (q (w 0x14c3f7855d154e 0x20a4532883083b3 0xb5c82c882b1fba 0x7640838fc7008a) (w 0xd3c0da41d9954e 0x1fcc08482d71416 0x2cc0ec808900fa 0x2ce52f87fb154e)) (q (w 0x22120dac8a310f1 0x2ce05987fb09c6 0x19a20eccf571f5d 0x196c3fc42e9820e) (w 0xfee7ee87fe869f 0x20d2242c97f1ac9 0x49c084882908ee 0x1ffa334c48502d2)))))) (q (q (q (q (q (w 0x1a2e7ee87f71896 0x297c55380b3069e 0xc2c17481268167 0xd341bb88d703d2) (w 0x57c0918c390312 0x15ba0f4caa7064e 0x230c5df42e9890a 0x17341768fdd031e)) (q (w 0x2a9c7fa84e30126 0x2cc0f487fa85db 0x21e40ab886083d3 0x1ffa0abc8a312ee) (w 0x244c093430b94ca 0x1fe445887fe8f13 0x3f7409181710fee 0x1fec059865b05da))) (q (q (w 0xbb652f865b20b6 0xc9c0af8a5b1595 0x14442ae8aa70d46 0x30e47c78c628f77) (w 0x5a417447c1954e 0x28346cb42e98296 0x2216185886110be 0x48c0f081eb00e9)) (q (w 0x3f743fb888504fe 0x196c3dd8aa704b6 0x2a9c17483808247 0x7841868d5e83c3) (w 0x157435187bb0246 0xc3438d81b48247 0x3fd47ee88030f82 0x7a417687bb0246)))) (q (q (q (w 0x297c3fd8aa70166 0x48e0848c0e8167 0x15aa0dacbf70d31 0x1ffa0f0ce87134a) (w 0x247405941e98e36 0x3e9409840b38cb6 0x196c48e41eb984e 0x1a7c16088e085d3)) (q (w 0x1ee03d87ee8583 0x23ac06284570155 0x2040b48205051e 0x14b42498da482d3) (w 0x115e32b883085db 0x3a2f6c5ed0c85 0x1fba38dc8df1a3e 0x130c47c41f783ee))) (q (q (w 0x1d3c4c684671e1e 0x27bc3548d632066 0xa8454a817902f6 0x130e18984ab095a) (w 0x747798ed707e5 0x2c7c538871d00ce 0x12ac53b83130986 0x208c54a864b095a)) (q (w 0x37b45d644ad8542 0x1ed40e786550cbe 0x1c6438f8d450ed6 0x5ec0bc82a113de) (w 0x177c27c8f4a8987 0x39dc39c86771516 0xa8454a83130cc6 0x9841f581dc8f77))))) (q (q (q (q (w 0x1eec26190330342 0x12b41508823077a 0x1912261c17b02f2 0x18347978c0b08a6) (w 0x1eee2dd869d1e8e 0x379a259c4b30da5 0x16bc2d883b5033e 0x10ba2d7c60d01ea)) (q (w 0x24b2349c6930e1e 0xbdc074470f82f6 0x1f06476841881d3 0x1d1a442c1091b51) (w 0x112c54e474789c2 0x19344c18f3b11af 0x23b62ef8ad891c3 0x414447cc01b19cd))) (q (q (w 0x221a4bfc8a1125b 0x260e16e82d30372 0x228c28b851f1d91 0x3712502c8050006) (w 0x312c3fd87f709c6 0x3f743fc87ff0006 0x54c66482df0cb6 0x12547e74a0b8296)) (q (w 0x187c3cc8698941b 0x2fc149848b092a 0x12402280a3147e 0x127c4998418892b) (w 0x3bdc1a5461f98c2 0xd2e103832b0146 0x49c04c82cf1305 0x52c0c7808719be)))) (q (q (q (w 0x1ac4650409985be 0x2640078101059f 0x3dda04cc7d50a8a 0x1444ee8ce909ce) (w 0xb7c6078e370392 0x283c25287f880a3 0x12963fe84e7118e 0x4c43df80530e61)) (q (w 0xb4c0cf84a51832 0x1fec007874d11ea 0x3ac08481050202 0xb7c3fe880100a2) (w 0x282c3ea80990fde 0x14c51140518296 0x9c44d981dd0fee 0x26634b869b1006))) (q (q (w 0x152c2a88a0d0831 0xd5c12782510132 0x1fbc0cf81c9187a 0x106429687f08133) (w 0xd5c0a5854b0aa2 0x9466a788f50146 0xcac05f8f8d1561 0x11746b540bf8146)) (q (w 0xc3fd88a5017e 0x14ac20c87f90916 0x28c0a485250a5a 0xb6447a83550656) (w 0x353c08a814b0132 0x34510409980a2 0x28c3f880a30656 0x2fe47a835506ae)))))))) (q (q (q (q (q (q (q (w 0x15d430f829d0185 0x153c6bc889d0d2a 0x1fe424a80030ff6 0x11402481c10cb6) (w 0x26405f82d91452 0x1440a5835f1a9e 0x1440a887fd059e 0x12617487fa808b)) (q (w 0x1a642ba82570495 0x221c191813d1e4e 0x330c62b81411136 0x26604f854f1302) (w 0x2fe2a7861b1b85 0x209412b829d0041 0x2fc443813f0d32 0x149477e8d8518c2))) (q (q (w 0x27c1a588f50132 0x153c085810d001e 0x1143fe8d4f0092 0xd7c0a5805102a2) (w 0x200c4b28e168043 0x1fbc0108fdd0ffe 0x116088804f009a 0x82c2b8857318e1)) (q (w 0x7ac0138a4b027e 0x3c1f188870e9a 0x11416f8f7313fa 0x9e0108fdd0296) (w 0x4fc5fd8207199d 0x27f41f188870336 0x16e2022cfdd05be 0x114088804d009e)))) (q (q (q (w 0x9c3068af50d36 0x841ca80210296 0x221c44682b8804f 0x116166835711ea) (w 0x3bf430b85510d31 0x35443ea404d8286 0x152c2a884191976 0x13444386190d32)) (q (w 0x9c08080d3008a 0x9e010814b06be 0x260477e86170d31 0x221c30c8698808b) (w 0x353c1a588f5008a 0x42c08687d5001e 0x52c01381090a9e 0x33243fe40278042))) (q (q (w 0x112026c109008b 0xd5477f4051804e 0x66c2ab813f16ce 0x196c1f18a4b1f82) (w 0x4044fe8395110e 0x52c1af805105be 0x9c02680211fba 0x1fec81e87f6804f)) (q (w 0x14ac3fc800314a6 0x4e400740518a22 0x524051820b1302 0x221c2ec80510286) (w 0x3f743ff81c50386 0x2143fb40519006 0xc52983b30ff6 0x3bfc2ec87f90016))))) (q (q (q (q (w 0x524288852d0a56 0x28c7ee87ff027e 0xd5c47a8251110e 0x200c02882d906aa) (w 0x840a580271a9e 0x35ac2e8841880a3 0x3ff459e8d6d0526 0x1a6c57a860d0a9e)) (q (w 0x22ec6a780510092 0x1f540a58021004e 0x331c3fe4051808a 0x14c42168999010b) (w 0x22347e0850b1362 0x196c1f1860511de 0x38dc60788bb0296 0x36a410382df05aa))) (q (q (w 0x266010802700a2 0x4ac2b989cd1df9 0x36a416f88bb0c0a 0x8401380510132) (w 0x13847bb40278296 0xb7c0a5812b09ce 0x126084804880a3 0x303c1f1405180a2)) (q (w 0xb7c0a581270046 0x268400740998092 0x49c03b8c0f05aa 0x9c0a5808505be) (w 0x264024805106be 0xbd43018fbe8093 0xcbc1ad88c90712 0x43440082d5144e)))) (q (q (q (w 0x197c1af802f143e 0x2cec3fb402f900a 0x1ffc1c889b31006 0x1fec3f781c91fba) (w 0x3a028c19f0006 0xb5c028877f01aa 0x42c64b800e80a3 0xd7c1ad830900a2)) (q (w 0xc3fd8d4f0296 0x15745028367061a 0x1f5419788c90bea 0x14601388050092) (w 0x3c04f89750179 0x289c12982470216 0xcbc502830d00a2 0xbc6a7855d0296))) (q (q (w 0x1243ea80030ff6 0xe444014051804e 0x1de3ff824f050e 0x14440b8902f1145) (w 0x1dfc4c082b90fde 0x3f7404f8077110e 0xb4c085819f001e 0x1fec017805105aa)) (q (w 0x1f546a7814b0006 0xbe01388050092 0xd3a028c53f201d 0x381c6d6402f805e) (w 0x388c1de842908a2 0xbc02240779146 0x258c58e402f8092 0x1243ea40998bca)))))) (q (q (q (q (q (w 0x392c66187f6817f 0x1fec4448ec90a66 0x35d2069cb230006 0x29c2db81c507a6) (w 0x205c20c85f51002 0x330c29985490d06 0x3e4c56287f709be 0x3be45c185d7087a)) (q (w 0xce41b183331c46 0x1fec6a7849f01a6 0x2c8c32f8ecf0006 0x3b2472e8e48814f) (w 0x228c49d836306ce 0xc59180a70a22 0x332416e87ef07f6 0x200c0178027100a))) (q (q (w 0xd3c05f8049008a 0x1fe41c883fa805f 0x9c402802f0cb6 0xbe28787f8804f) (w 0x1f6a024c0651a4d 0x392424640a79c1a 0x34e7999018817f 0x1f52088c5cd0fdd)) (q (w 0x574485413d8166 0x3ee34d80fa8283 0x251a0cdc4e513c5 0x155458041c1892e) (w 0x7ae26f8a148387 0x409a103c4e1115d 0xd4c5e8424786a6 0x93e0b182828497)))) (q (q (q (w 0x3ff2128c4e31951 0x138c59a42538d36 0x5a600481688507 0x3c1a143c2372095) (w 0x146c7d5429d8bfe 0xb3e32f86c0859b 0x27ba16cc3c308a1 0x177c31642e982f2)) (q (w 0xcae2c18b3e85eb 0x25ca1a7c40f12bd 0xa243f7439191ca 0xa2e14587ee8513) (w 0x1fba146c28d0fdd 0x6243f7418b8316 0x9fe13f87ee8313 0x1fba14ac2950fdd))) (q (q (w 0x17243f74297852e 0xece2df87ee872b 0x1fba1e1c5cb0fdd 0x17143f7442d8b86) (w 0xb8617087ee88a3 0x1fba1a4c3490fdd 0xa043f742998532 0x79e0f387ee8503)) (q (w 0x1fba046c08d0fdd 0x21c3f740938126 0x20e04187ee810f 0x1fba03cc0790fdd) (w 0x63c3f7407f80fe 0xb9617287ee831f 0x1fba16ec2dd0fdd 0x6e43f741ef83de))))) (q (q (q (q (w 0x6ee0dd87ee8373 0x1fba0dfc1bf0fdd 0x64c3f7418d831a 0x22e04587ee8327) (w 0x1fba0f6c1ed0fdd 0xbac3f741bd837a 0x7ce0f987ee85d7 0x1fba0f8c1f10fdd)) (q (w 0x7d43f741f983f2 0x71e0e681c683eb 0x6620e4c1cd0391 0x7341794199839a) (w 0x122e0e685d485e7 0x252246c1cd0ba5 0x73404b4095839a 0xbc60e682f0812f))) (q (q (w 0x32220e6c1cd05dd 0x249c1b642ef8006 0x3c94711449586de 0xa5c0fc44a58636) (w 0x14c60df85b48a17 0x20ea2a2c6031ea5 0x20122a4c8410cae 0x23643c545518d3a)) (q (w 0x15c634e82970aaf 0x2dda2b9c0cd14e1 0x9340e34575974e 0x3945a68d48838f) (w 0x392c4ab817d019a 0x2c8c28d838b1162 0x22c415a8ccc819b 0x3912126c38b0a36)))) (q (q (q (w 0x35fc6e88e3d0076 0x16de037817b133a 0x2b422dcc1171e09 0x16fe0ef81db1696) (w 0x143c2a7810f1a15 0xb841bf410f89b2 0x194c5b545c3852e 0x40922e2c2b71546)) (q (w 0x40846dc45c980b6 0x35c35a86af170e 0x355c02d80dd0f52 0xa9c11e88e08b97) (w 0x3e0a2e6c2c70596 0x17462b784411e66 0x174e5dd893b1349 0x15aa2eac32b1ec9))) (q (q (w 0x3b543da46058ba2 0xef45f68cab0956 0x3b3c2e6461b9a52 0x173632f83371e76) (w 0x2dda30fc6f702b5 0x7940ba8e0104d6 0x1ee432583bd1982 0x2dc465c84cd113e)) (q (w 0x1eb43b4870d0992 0x5d607a8a6f0e66 0xfc1de80dd1b15 0xa340c681f483cb) (w 0x8c0f68f6e831b 0xb940438f6e8047 0x142e170850a83db 0x18b6172809303ed))))))) (q (q (q (q (q (q (w 0x2702358c08b1629 0xb840fb82d30316 0x1b061728dd48317 0xde2398cb6b13f1) (w 0x391c471477f8692 0x197c28e853d0abe 0x1ee630088a88f17 0x82a25ac4b51269)) (q (w 0x1b0a105c28d0502 0x734049428d8a36 0xb23f7c12b0252 0x281a1d3c193074e) (w 0x410a3f8c1bf05c2 0x119c60148178bf2 0x118435c87690eae 0x302032c06500ba))) (q (q (w 0x3e5a020c0c50082 0x3746d38c35097e 0x12fe3b4875300de 0x3d462485a11319) (w 0x177c71745a18c9e 0x1e1c390852104ee 0x2012412c71f0d66 0x12456d488d8d3e)) (q (w 0x18dc73282f90422 0x11bc2118ef31c46 0x17f432f8dad0bbe 0x227e53782ef0bfe) (w 0x228c49d82f90539 0x1fdc1778a6f113e 0xd7c44687f31006 0x1fec25886a10aba)))) (q (q (q (w 0x343a17ccf771022 0x195c3ff489f861a 0x227c45dca7d115f 0x200c3fc84e70a56) (w 0x22343fd889f8006 0xbe435087d502da 0x231e0438d5a85f3 0x2452470c1011e99)) (q (w 0x39e47588131004a 0x239627382e302da 0x23be17c87fb123a 0xc7c328831319a1) (w 0x268c2f587d71d1e 0x17dc50983bd1d66 0x1fdc694865f05b2 0x200a485c7d51006))) (q (q (w 0x3e52493c8c91796 0x242c46487f7077a 0x17dc3fd89338d42 0x251e40088ef111a) (w 0x21ec48586031265 0x23bc350894710d2 0x12ac32a488d911a 0x177c48c8dad0ef6)) (q (w 0xa8c73b88a314fa 0x33c444486cf0626 0x1223bdc65f1346 0x2acc77984c500de) (w 0x12fc0c240498cbe 0x360c1518e3d01ba 0x404432f89a31216 0x19f400184bd1aba))))) (q (q (q (q (w 0x1f5402484110e12 0x14fc3fb8c370c4a 0x23be0df82d2897f 0x5bc14a837f111a) (w 0x11ec4d987bf05c2 0x391c3f9832f0472 0x12fc7a087c90a26 0x1ff43b283690fea)) (q (w 0x12f429f8d5d0092 0x30dc32f87d50cfa 0x37461a40498fee 0x1bc0358824897f) (w 0x3bcc3398e7717ea 0x30dc25f85df1f9a 0x2096678865f1346 0x22364d18d230e31))) (q (q (w 0x39dc3bd86271c69 0x5d4079888d1662 0x32fc412840d14de 0x1245a388bf19e2) (w 0x1f543fb865f186e 0x3ac16b40498006 0x3a0bac1bf131e 0x2384206c13100f6)) (q (w 0x139c17288ad118e 0x228c7048bf48c4f 0x197c31387f5062e 0x14fc6ae87f90ffa) (w 0x12f433e82e502ea 0xefc6594627986e 0x177c18f85e303ba 0xb3c769833304e2)))) (q (q (q (w 0x197c18b8f7f17ea 0x3bcc7fd431f8fea 0x178e32f85e30d9e 0x178c4728edb0ff9) (w 0x197c4d188bb0626 0x189c18f835f0ff2 0x14547f2431f8576 0x227c3fe853b1c5a)) (q (w 0x18943f9905711a2 0x12418f8c370092 0xc7e40087f70006 0x249c07582e31459) (w 0x41544db87f50b56 0x12431287f7077a 0x12618f85f70b36 0xc7c2fb82ef0fe5))) (q (q (w 0x6c0c240498092 0x1c0438a8e3d063f 0x178e0af8c088b57 0x1c6a313c5d90721) (w 0x434168470180f6 0x31b4680471b837a 0x284468d477b89aa 0x2ce42de861d08aa)) (q (w 0x334c62a445587a6 0x2fbc29389068b7b 0x50a293cabb0b7a 0x50e186831711fe) (w 0x72230ec31712e5 0x341c7a782d506ae 0x224049807d001e 0x1f021abc109025a)))))) (q (q (q (q (q (w 0x3523e0c1c317de 0xc3415c40d58272 0x3ac44a882e8273 0x224c6368c15076a) (w 0x21bc79384190aaa 0x722412c8630fca 0x195c42c41c99af2 0xea425d488d81c2)) (q (w 0x4243bd43a98a5e 0x224e1978b668ef7 0x7c60b8825b03e1 0x101244ac0870259) (w 0x1c02202c45107a6 0x662004c00911b2 0x62c0ce41998442 0x6fc0fc81f70512))) (q (q (w 0x171c204418b88a2 0x341c22a4221873e 0x102622c8e1a873f 0x135222ac18f0571) (w 0x7b2021c043008e 0x9140fb4459837e 0x205c3b4424583f6 0xcdc4a9844c8e03)) (q (w 0x6fc21681f8913f 0x350c11e89369177 0x2840b4490784c2 0x3a9c73b8ad48143) (w 0x111426441698bb2 0x3e7c208490b8996 0x249e33f85df1c7a 0x24ce5cb860b0c5d)))) (q (q (q (w 0x19ca4a3c7530735 0x22e24a9c5df083e 0xaf4647495f8202 0x2e1c35b8e3e857b) (w 0xecc2da496584ce 0xce48264981837e 0x263e69484609307 0x22a445f8eab1c3d)) (q (w 0x197c2c189d90d0a 0x179c0c085928d0b 0x276629d8cae939b 0x1c6a4eec1890699) (w 0x142a38dc35105c2 0x278e03f8111037a 0x19120cec2270339 0xdd2113c6131e72))) (q (q (w 0xd244ef86130aaa 0x277e0dc82d286eb 0xd243bf89dd0571 0x27f626e8fb493df) (w 0x3c4e484091b45 0x1ec043812503da 0x10b40dd821a824b 0x86e0d4896e83db)) (q (w 0x1662204c26f1bb5 0x327a4b7c3950322 0x33e2502c54f1f22 0x314c29685251606) (w 0x81c20c4a078a9e 0x2845cc4a0d9fc2 0x375c1038fb50946 0x2862a7874709c2))))) (q (q (q (q (w 0xe02251c7471419 0x1062506c8d902da 0xa7a32ccc5f0cb2 0x23643b3429f85c2) (w 0x28460b38d6c8ecf 0x1d1e3a38a250831 0x11c454818d0fcd 0x36bc31d85f5076a)) (q (w 0x30bc63a8df5113a 0x18ac41540478a9e 0x81e1038746831b 0x184c32285ed1935) (w 0x3ac6b545ed8912 0x6a457282cb076a 0x59c78b463b8a9e 0x1dbc7ed84188e8f))) (q (q (w 0x15f2454c4e702da 0x31722a5c5230a96 0x10b414b8b19085e 0x2c222bec60d15ea) (w 0x17bc3214a158a9e 0xb8c463840c8bdf 0x1036273816d11c2 0x12fa2c8c2e10b21)) (q (w 0x1062470c8810956 0xbb420c4a1f8856 0xbb60b689e713d2 0x10340f989050ecd) (w 0x10b414b88d9141a 0x15ec2918482920b 0x66c3cc84e50afe 0x30c21880bc8337)))) (q (q (q (w 0x17d4671863504b6 0x10c6043800e8187 0x15ee093807b80f6 0x8a476f89b10179) (w 0x23414581fb03f2 0xa2e35a881e8453 0x4360de810d05ad 0x17a441841bd85ba)) (q (w 0x20ac41a905919e6 0x29e23ccc8271052 0x207e3fb880308ee 0x1fdc2e7851b0bd1) (w 0x207c0a580850452 0x1fe41728109146e 0x8a63fe87990fea 0xbf442585e910c9))) (q (q (w 0x1fe42e7c0030a36 0x8a611487fd1b6e 0x2214091818907c5 0x8a43f982eb07c7) (w 0x146c6c888688f33 0x9c3fe87f90006 0x1e646db8bd7103f 0xb6e16d82298452)) (q (w 0x146c2b585330dd1 0x1e663fa87f9004e 0x21344388e7f043d 0x13d43cc885910de) (w 0x1a9c11487f305b6 0x87c40f8db6843f 0x1d2a10fc7f305b6 0x3aba114c0db096e))))))))) (q (q (q (q (q (q (q (q (w 0xcbc82342db8422 0xbf428d902a8e97 0x12f440fc1150f33 0x2340618690910b) (w 0x15bc299814b0f7e 0x146c15684771ace 0x1fe43fb86a71006 0xa2a348c7fd0fea)) (q (w 0x31ac3ea428b9542 0x2a5c1c58fc493cf 0x3edc7438c430882 0x5447a489891702) (w 0x1a4428d89e70fd6 0xe6472449e7843e 0x279c3fb49e981be 0x19c43aa8b6493cf))) (q (q (w 0x3aec222881705ea 0x14743538091134a 0x295c0a88c1709f2 0x21243f0885d10be) (w 0x1a4410f867d13ce 0x7ea048c7fd0fea 0xe540c88299011a 0x20c210fc8310f86)) (q (w 0xa6682c85e905fa 0x111618b851b0c09 0x312c17583e3043d 0xf8e28d82eb055a) (w 0x13b4046815d0261 0x1fdc15683e30f96 0x24422282eb0a36 0x312c10f42ad8006)))) (q (q (q (w 0xa6614c8828843f 0xf8e0c287030f49 0x38c1168ccd1a76 0xc5c14682fd0a36) (w 0x18940848a37041a 0xa6614c85cf05ca 0xbac505821f0fed 0x24415681530532)) (q (w 0x25ba10fc003103e 0x1a2a14cc5d70706 0x87e10f82ad85d6 0x1112276c0e10fc5) (w 0x20c22e7c21f008a 0x392c7248e150532 0x110478a8003134a 0x17a628d856f0ad6))) (q (q (w 0x17a416e8fdd0615 0xc2e3fb851b0cfa 0xc2c0a880270fb5 0x385414c87e68617) (w 0xc4d28e4b1c92 0x3d247eb81e08533 0x3c5400186250532 0x15bc2b584411886)) (q (w 0x17547f641e18a36 0x392470a80d901be 0x21443ef8299934a 0x15bc2b5844103c2) (w 0xc3128f151886 0x19f418580450a36 0x24610f80910b9e 0x238a0f0c4fb09f9))))) (q (q (q (q (w 0xcc48148d8917be 0x32dc3358edd01a6 0x6c1508be5062e 0x2443fc421f9dd2) (w 0x3ac5d287b28123 0x300463c806b0a66 0x1ccc59985aa8617 0x34c11a827b0e46)) (q (w 0xc5c742894b0cd6 0x19245f344fd82a2 0x24604887f48b9f 0x1adc8148e430f1d) (w 0xc5c335836d0662 0x2443fe45e99dd2 0x4240b0812e8123 0xb946f9460585ca))) (q (q (w 0x13840b087f30d17 0x20c2348cfa900f6 0x162a3e5c835200e 0x2284198878f1bf6) (w 0x17a40a5812901d6 0x1a4440080db0542 0x153c7d484e100f6 0x1a460488d4b01c6)) (q (w 0x40c2302c4e10c09 0x8e40d8843d1a6a 0x3db44c688a10832 0x36ac094800f01d6) (w 0x454071892901b6 0x207e150807b09c2 0x3ea403d84e10251 0x8e40d886e290bb)))) (q (q (q (w 0x2174075898d1142 0x58440f831b0626 0x289403d8605104e 0x210c422854f1f52) (w 0x80404886911b6e 0xd0656483408c0b 0x4c21e2c3c50b49 0x13840b08dab0862)) (q (w 0x1a462a78fa905d6 0xfea371c0910c0a 0x1efa40fc803180e 0x119c31a485d82ca) (w 0x39cc77c88211706 0x18c42d182c892df 0x253c2f0864d1402 0xcd4198832f12de))) (q (q (w 0x3f744ea887492df 0x12e24f3c83305ba 0x18c432783e70ce2 0x17ec7558fcb0c6a) (w 0xc641b183611506 0x39fc1fd43e78622 0x160c81643fb93ce 0xb747ee88770572)) (q (w 0xc341fd887b106a 0x19c674c86b687f7 0x3efa4f3c3631312 0xb2a505c09b1312) (w 0x282c510c1171926 0x200418c831113ce 0x239c7df43fb87f6 0x200a511c98906de)))))) (q (q (q (q (q (w 0x1b8c3ea881f07f6 0x1fdc3fa8d4b0c0a 0x18162d18a0087f7 0x41121fdc3fb0ff1) (w 0x207e10086e38a9e 0x153c34d84e10dd1 0xfec048862b0dd3 0xf8e1f190228c57)) (q (w 0x272a40fc81f0121 0x1a6c40f862b0e96 0x1fec048800307f6 0x1ba41fd462b8006) (w 0x1a6c34a46e98122 0x31c41ac481f8a9e 0x14946fa8c870c2a 0x32721acc54f0d36))) (q (q (w 0x64421584190912 0x207a215c69b072a 0x4e41b68489865e 0x94c0c4802705ba) (w 0x18ac1fd80910fe6 0x17cc30986428273 0x184e37487d48be7 0x127c21585f30831)) (q (w 0x52c6a7825b1ada 0xcbc1ac836d06d6 0x10ae2a7869b0d2a 0xfec2158ac7103d) (w 0x4e415d80910c56 0x1dcc20c442b8c26 0x1a6c0a58d6d093f 0x17cc51188008be7)))) (q (q (q (w 0xaec2a7832f06b2 0xc442a7869b0d2a 0xfec309842b0632 0x352c3fb81390122) (w 0x3082048c7f50ff2 0x4242bd41398512 0x1fcc0af88d912be 0x393c6d9870086b3)) (q (w 0xfee1508ef901b6 0xa841fd85cf1a11 0xddc12d8fb087f7 0x11dc1fd830d0e96) (w 0x200c73984bd0a36 0x2cc46c815f0ffa 0x2443fb880106b2 0xfd41da84ce86b3))) (q (q (w 0x359c4a28533023a 0x1f54401851b08ee 0xd6427a87f70ffa 0xfee048857106b3) (w 0x802215c9df139d 0x64450f457b87f6 0xa5c3f38375072a 0x26ea1bacf270d3a)) (q (w 0x312c1ba830b159a 0x1a7433e857b0692 0x2441ac83fb09ea 0xe02185c7fd0fee) (w 0x1a7c0b383270272 0x128c10083598692 0xdd6048830b0d3e 0x1a7c0c683510e8d))))) (q (q (q (q (w 0x153c5cd8205052e 0x244185820706ea 0x67c023849e831b 0xcbc450893101d6) (w 0x1a7c3f48a110e8e 0x153c5cd8205052e 0xdd40c680e1040e 0x242023c0910616)) (q (w 0x1fe4185804706b2 0x96c5188d96808f 0x11c6a5409186ee 0x258c7b040478ff2) (w 0x11dc4da8c2507ea 0xf84418418d877a 0xb941ab420585fa 0x81e3f9804709c6))) (q (q (w 0x1fd47d9814b0889 0x1fd444282068617 0x23443f742078ffa 0x81c100437581d6) (w 0xf0c1d3800e840f 0x24c3e58c7d072b 0xe9e7d483170dc6 0xe9c24c869b2011)) (q (w 0x40da1d3c4df0a9e 0x1e3c40189a30c0a 0x22844c6832f0662 0x17a40a58e2501d6) (w 0xe521fdc2a10576 0x3cf40b088751e6e 0x36c07183fb10f6 0xe9c7d480930a9e)))) (q (q (q (w 0x1a6c480857e872b 0x153c2ae83950932 0x81e023820709be 0x8021cac69b140d) (w 0x81e3fc87f5040e 0x3414198826d1c61 0x37404d82a113ae 0xf8c71e426d82a2)) (q (w 0x8d406e8a830cc6 0x5443358d0506da 0x1ed430443a7862e 0x81e1038d4a87c7) (w 0x58404982e50261 0x158467243fb89d6 0x179436144a38cd6 0x81e10387f889eb))) (q (q (w 0xa8436c84a31685 0x2f52251cee90036 0x20bc82c856f08fa 0xbac12883570296) (w 0x175413e457b89c6 0x41640a880d901be 0xae213ec7db105e 0x17445ca830d0312)) (q (w 0xb7428d856b0a66 0x9f43fe857f804e 0x81c02386a70af6 0x1a9c2bf427d8c4a) (w 0x81c13e886f1066 0x63c007427d8c4a 0xbac0838103048a 0x138c175812d020f))))))) (q (q (q (q (q (q (w 0x310c14c42458126 0x5445c084411522 0x416412287db014e 0x29e00183e5105e) (w 0xa6616e84e306ad 0xcac06f80d91ec5 0x3f743ea87ff17b2 0xa643fe80270a36)) (q (w 0x19f44018111014e 0x200413e8207008e 0x5ac12840a78fea 0x298a0b5c51b05d6) (w 0xf94022851b164a 0x167c709427d82d6 0xa662c18ae1003e 0x544381809b1b71))) (q (q (w 0x7c18c87e90306 0x176433d82990d76 0x2c940b5827d15d6 0x81c02387fd0a36) (w 0xc344a8416b814e 0x94415c81fb0296 0xf0c0c8809305d6 0x9120c8c8770fd6)) (q (w 0x64408887d50576 0x392400e8be28323 0x3c546218441134a 0x6440a88fb71702) (w 0x146c00183e50cfa 0x138c08384d28323 0x1d741f142458126 0x160c5ec8db90e3e)))) (q (q (q (w 0x14cc22082450fd2 0xf942b5856f1886 0x19f428d8b250006 0x91615d88030222) (w 0x138c1758107025d 0x9140a580450126 0x64415d88030222 0x3642ea8800820f)) (q (w 0x644083815101be 0x11c0b587fd0a36 0x352c3fa80a7040e 0xbac4808250814f) (w 0x29c02387d50aba 0x2dbc31b4107840e 0x221a097ce150dae 0x1d3415c8dc304aa))) (q (q (w 0x64673e867a82d7 0x35342d34245a016 0x91418c88210b4a 0x2c8c2c18e151e26) (w 0x189441988311286 0x3c0c7816a848b 0x9140de82dd1b46 0x5ae26f854f1fba)) (q (w 0x1ffc3df85d90321 0x64626f854f0ebe 0x1ffc2ec82990ef9 0x3f740c883111002) (w 0x29c023810702d6 0x200a083c7f5040e 0x29c0238107072a 0x41e0b08130814f))))) (q (q (q (q (w 0x2d02053c0a71a95 0x1fe20b5c9790706 0x24c48740a7814e 0x29c27188d90323) (w 0x80400187fb008e 0x30a42fc83c4840f 0x19dc2ef8a490c92 0x146c6668ef90cf6)) (q (w 0x94614a82fa848b 0x94212ac2071fb9 0xae43e68189069a 0xc9c28d8c1d0e0a) (w 0x81c401813d0692 0xd6412a87fd014e 0x9563fc80a7040e 0x59c1bf827f1389))) (q (q (w 0x9fe46c87d484fb 0x7ec0f9807f0395 0x72e14b8111048e 0x3562103c2070ff1) (w 0x91e04988d909d6 0xa5c3bf89dd0395 0x18940ca83490d3a 0x954103832707ca)) (q (w 0x294a023c047014e 0xe2c1fb85db0a32 0x1fdc3ff80e308ee 0xecc053c8030fea) (w 0xf6c12b41958ffa 0x72e4d885b10b6a 0x11c0ca83e10fe9 0x29e07087fd014e)))) (q (q (q (w 0x1f540cac1bf0d81 0x175c5278598840f 0x18d431887c308c6 0x17d4090825b04ea) (w 0xecc2d881f703ea 0xebc05e42558326 0xb420c841503ce 0x3bf47b685790262)) (q (w 0x3ea403d825502c2 0x3ed40c98a2b0396 0xecc6cd84e10a9e 0x28ac075858b008e) (w 0xb62c3854f09c2 0x1fda05ed05115cd 0x200c0538201005a 0x64e79e87fe805b))) (q (q (w 0x72e5a884b312f1 0xa841c58ee9062e 0x64c429883510ee 0x2f2016c7f5005a) (w 0xebc183820d2052 0x58428885f10b32 0x5c4071816b01b6 0x38477483170fc6)) (q (w 0xc02385870766 0x29c5eb8db70542 0x3cf443240a7805a 0x36dc43480a7017b) (w 0x81a016c003005a 0x29e016804701c2 0x13c16b82e509d9 0x6fc1d985b50e2e)))))) (q (q (q (q (q (w 0x21a405e8003008e 0xc01680a71b6e 0x24c27187c0805b 0x1f54053c3d308a2) (w 0x11c01680bd81c2 0x29340fc402d9a96 0x114404982e50c5a 0xf843fe416b837e)) (q (w 0x64e023802d085a 0x20bc4b0905912f1 0x21b41c581ca83cf 0xa847748799109a) (w 0x81c0f341cb862e 0x11c0c983170396 0x2cf43fa80e1097a 0xf820c9c047005a))) (q (q (w 0x82c45d4207885a 0xb4c080835500f6 0x9560df82e505ae 0x38410381e71eea) (w 0x72a0f3c317008e 0x38410381e70006 0x64c01680470ffa 0x79e0df8b848397)) (q (w 0x8140b582fd0071 0x1ff47f8842d040e 0x11c0e583e5062e 0x64c6db802d0c4a) (w 0x5ae34d8a148073 0x18340c9c1bf0b61 0x5ac6a541cb885a 0xb6023802d0072)))) (q (q (q (w 0x11c01cc7f10fe5 0x33cc3f34205805a 0x1b22103c7df0fd6 0x3ec214cc0b508ee) (w 0x24a48239031046a 0xa8425e8091061a 0x52c6b38533016a 0x9fc28d84770ade)) (q (w 0xb40709047065e 0x1fdc1028803097a 0x352c02380bd0ffa 0x37d46cd84188123) (w 0x3cd205ec60d0d3a 0x118c28d85670a66 0xa5c21687fd1632 0x24601680470122))) (q (q (w 0x1a7c2be80a70141 0x352c07087d5040b 0xb6023802d0122 0x24641c8cf31081) (w 0xb4c007874d11e9 0xb740df8f4f037a 0xb402387f304ff 0x60c3d5807085a7)) (q (w 0xeec22385dd04ea 0x119c00a897b1e56 0x3a038c38b087e 0xdba03fc07f0116) (w 0x1d9454c86b70162 0x11d40a8846b0822 0x146c17581e88163 0x11a44ac85d283d3))))) (q (q (q (q (w 0x3edc52b8b811e2a 0x12f40f4820702a2 0x1afc1e641e98a36 0x21dc7d689570716) (w 0x146c25e81e910a6 0x1acc13186d683d3 0x38140c186ff0e5a 0x163400f8e150cf6)) (q (w 0x2c8c57586bb0bb2 0x7e28d8b250fce 0x238c3a98fbb13d1 0x310c2348db90e3e) (w 0x5447db809b1e2a 0x200c28d8b25003e 0x3f740f483e5014e 0x7e01680470b36))) (q (q (w 0x29e18e87030e75 0x19ec3318e051c06 0x1aec2ec89930b1a 0x21147ee884115d6) (w 0xb4c016851b003e 0x11946a4401f8ffa 0x3eb44ab84a9079a 0x146c3ef87e70716)) (q (w 0x96c4498e0e83d3 0x269470a85d70c82 0x3c5423185330882 0x19f40a88fb70ad6) (w 0x81e28d842d0c1a 0x12f42cd82ad03d1 0x12f41038b3d1fba 0x11c00f802d0fea)))) (q (q (q (w 0xa040dd81f8803f 0x7c3fe41e9885a 0xb47ee401f9a96 0x3f7438287fe840f) (w 0xb400f83491006 0x10b421780bc84eb 0xa0614b869d0c1a 0x7c14082750ff9)) (q (w 0x1cb200fcd4b008e 0x60c37f8f87087e 0xc645ae82758036 0x147c34887db16a2) (w 0x250c4188e1514a6 0x9fc41389611052 0x7c0168207207a 0x27544014207808e))) (q (q (w 0x40f43ff87f705d6 0x6c33c818284ff 0x27cc447831900e2 0x1f9c1c58c070bb2) (w 0x19445498a0a80e3 0x2b8418c831113ce 0x1c43ff838b180e 0x165c13a40719006)) (q (w 0x39cc6038e4b13e6 0x247c42089410fba 0x9fc81e855d00e2 0x81c7ee903d0fee) (w 0x1fec00f802d008e 0x52c0a240718006 0xc1434d8db70d26 0x3ffc677822f0612)))))))) (q (q (q (q (q (q (q (w 0x10bc112863d0416 0x3f744a484190926 0x10b457a869b02d6 0xb402380710c1a) (w 0xc944f74047803e 0x153c34a834d0512 0x7c023869f1a96 0x1b4200fc7f9005a)) (q (w 0x6c073897f0642 0x38f42ec831e805b 0x98c384871f1e26 0x5446828e750cd6) (w 0x2ffc0164047862e 0x1620a2c18100e3 0x85c3574183877e 0x36fc60b42078e1a))) (q (q (w 0x1c345c942179dba 0x13c16b42258daa 0x6fc1d985b50e2e 0x6ae0d5888a809f) (w 0x6ac7d885f91a49 0x6ae13884771b2e 0x200471083e10ffd 0x1346dd8cc6845f)) (q (w 0x38422287d50296 0x8bc246804d8fe6 0x3aac541422f9006 0x3dc40018df910ce) (w 0x19dc0b986490cc6 0x8bc28d8317045a 0x8be3fe801f0cfa 0x1fdc6ec832f0355)))) (q (q (q (w 0x29b43ea41ab9002 0x5e402987190616 0x3b946ed833102e6 0x20045f28dd9154a) (w 0xd7c15d81cd0542 0x6ac00f8271045e 0x200c7bb801f045e 0x34646ec41ab8ffa)) (q (w 0x98e1e0881c845f 0x1fda13ac1ab0fe9 0x22e213fc5331ace 0x8043f982ad8212) (w 0x9d600187fb04ea 0x2fcc56f82b5163d 0x19f413f851b1046 0x376419781a90542))) (q (q (w 0x11f46dd87be85a7 0x57c26985330ace 0x3ac16984e30a36 0x6ac3fa8201154a) (w 0xb4e4008275003e 0x2a9413180b511a9 0xf47ca8ade84c7 0x98c07188d5048a)) (q (w 0xa844118e210006 0x38406d8aa51bb2 0xc13a82d310ce 0x200c0d5801f0cfa) (w 0x41143f941ab8ffa 0x8040d582458a9e 0x134c270820084eb 0x153c13a8aa501d6))))) (q (q (q (q (w 0x134a0d5c01f0356 0xb4e552827581d6 0x6ae6a581ab1001 0x346217dc15d179d) (w 0xc161af8df90d4e 0xab618282ad0fe9 0xfd2026c04d04fd 0xc2e233805f0776)) (q (w 0x20e2026c04d0ff9 0x23ac007431f99ee 0x3fdc0e289b1090a 0xb8c4af8cad1e42) (w 0x159c2b5814b063e 0x716084851b1ace 0x1340e288b9107d 0x42415685330aaa))) (q (q (w 0x13600f81ab0fe6 0x3a420e2c305003d 0x38c4be8dfb01b6 0x3332156c2a1153e) (w 0x38e43aa87fd0732 0x37e406d80e30d6e 0x106c1568823062e 0x7142aa85530832)) (q (w 0x134150801f04e2 0x22741ed800e838b 0x2b7a156c419148e 0x198c684430585b6) (w 0x2ab2192c313063f 0x263456a88d504c2 0x36c1928d331262 0x45425e867d1046)))) (q (q (q (w 0x13407181c50542 0x2af438c404d803e 0x1ff20e2c0db0d5e 0x11460b404d809a) (w 0x200c026820086ab 0x5b40f580a0809b 0x3db420c40a18d3e 0x138466d81091fe6)) (q (w 0xcd45bf87f686b3 0x3ab44f580db0662 0x9c418b8ed31202 0xd640e687f30fea) (w 0x13847da80110142 0x1342a7855d0356 0x1fec4018201003e 0xbfc1e4404d8006))) (q (q (w 0x5f42cf8f0b006a 0x5dc2c18b9f1472 0x1ffc7728ddb0352 0x28c2050c2711002) (w 0x6a41658d9f065e 0x2fbc5e3841882fb 0xf4c2718fb50386 0xbfe08e8dda8357)) (q (w 0x15ac19785330d29 0xd6628d827106de 0xb2c00a80351b79 0x3b940d48ddb15ca) (w 0x54413887f31002 0xebe1ac80271a32 0x54097cbc3025d 0x86c7728ddb0bf6)))))) (q (q (q (q (q (w 0xeba1ddce8104e2 0x7c026835f0d4e 0x23c79b8248875f 0x11404280a50922) (w 0xebc2aa888304fe 0xd7c35383590296 0xb7c1ab43af803e 0x2cc3fa435789c6)) (q (w 0xebe1d7804d078b 0x12f40268ec1003d 0xebe1d783cd8faa 0x2cc7ee83570121) (w 0x20e40d587c48123 0xd642b7847708fa 0x7c02680b30d4e 0x1f9a0d5c3af0a36))) (q (q (w 0x269470a85d91fba 0x15ac2b7844108e6 0x6ac28d84bd0cfa 0x12f40268ec1009a) (w 0x9c3f941ab803e 0xd5c048882686af 0xc46de40918166 0x3c045948dbc86b3)) (q (w 0x146c1388d191e46 0x1a9c0488115078a 0x6ac00f804d0166 0x2f1c0cb4091879a) (w 0x65e1e984e31e6e 0x6ae0a5808504fe 0x6ac41c81970f89 0x52c6b3856708fa)))) (q (q (q (w 0x14cc28d80b31702 0x3b043ea41979106 0xebc0488197097a 0x4ba048c01f009a) (w 0x2a2404d83190622 0xc441dd409b84e2 0x26c772412f9cda 0x24604887fc8137)) (q (w 0x19c20cbc27105fd 0x9c4544836f0632 0x25c12441ab96c2 0x149458184ce812f) (w 0xc2434c42498292 0x4fc77e8eff0c2e 0x9fe04f854f0292 0x221c30c8a590d31))) (q (q (w 0x153c040809f04fe 0x70c20c40819f52 0x91404841c39132 0x3ac2a7817c848b) (w 0x25ba17fc54f09a6 0x9c4097809b06c6 0x3ac40087f70fea 0x7c12280b309a6)) (q (w 0x1346d5800f0022 0x2447d4854f09c2 0x1e8c4fb87fe8023 0x1fd43fb80810f7e) (w 0x3c00f80b30022 0x153c270804d1b56 0x282008c0911f52 0x70c1f284bd1fba))))) (q (q (q (q (w 0x7c0088c7b0fea 0x91405981150a9e 0x584026809109c2 0x3fcc26840118122) (w 0xf646b540818a9e 0x137c63d81c28137 0xdbc1f38a888143 0x1fcc01388010fee)) (q (w 0x7c026867d04e2 0x1fcc16087f4825f 0x4be048804d025e 0x1a4124809f0f7d) (w 0x2c54544811f061a 0x3ac3fa87f3004e 0x7ac63d80810d3e 0x1343ea812f09be))) (q (q (w 0x44048854f003e 0xc6472586468103 0xdbc17b87f70ffe 0x3fe43fa8271004e) (w 0x1fdc3ff89d5180e 0x13400f87f31fba 0x2060488081207a 0x153c3f48d190c75)) (q (w 0x1f52097c69f003e 0x1bc7d341c38022 0x70c00f808104e2 0x7ac0cb885083d7) (w 0x70c00f80810356 0x216c4d941978fea 0x20043fb81a90c76 0x65c193812f0d3e)))) (q (q (q (w 0x7c0408011009a 0xbfc400412f8122 0x244040812f09be 0x3fac156412f803e) (w 0x26e2a7809b1dfa 0x9c470081710571 0x7ae1978698832f 0xc344438e6d0c32)) (q (w 0x2442a7804d032e 0xbcc3fb801f025e 0x7c04082bb0022 0x23da040c7f50386) (w 0x65e1398a1d13ee 0x26a122c00b04fd 0x1ef404dc2450696 0xc9c34f87df032e))) (q (q (w 0x18d42458712832f 0x11ec4fb89b3168a 0x26c3df424584e6 0x1fdc193869f048a) (w 0x20434f8b99032e 0x4bc00f80110a9e 0x153c050804d0122 0x3fa026c12f0122)) (q (w 0x109a040c03b097a 0x1b7c0408a8506de 0x47c064803b0d5a 0x5945228a331246) (w 0x1343ea814b01be 0x59c00f80910022 0x2a0a008c04d0122 0xc4418c885d1cbe))))))) (q (q (q (w 0x52c33e8a8906de 0x1340b28a33084e 0xee00f80910386 0x1340a581ab1085) (w 0x70c00884df05fe 0x40f401d801f0122 0x1340b380910022 0x5f2008c8030122)) (q (w 0xf405f403b84ea 0xe2c08f8c0d087e 0x2d8474c404d80de 0x2041b28af88103) (w 0x2060d489b312ca 0x463fc80111a95 0x10da048cd191bf1 0x26e48385d91e56))) (q (w 0x6da050cd571ce9 0x2fe23b8d711df6 0x1acc2c290150d51 0x9840bc839b0e9e) (w 0x2fc4ce89b303b6 0xef423b8b9700de 0xbf877e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(3,1013416031312281672),(4,65289927318514504312086568),(8,17114726612),(12,391853303446970375),(15,17114497064),(16,9408875406115842981921),(17,64986515060305552884154408),(19,100609676443681),(21,8302007727800624390277),(22,207993573673893186987182194706),(23,123709488177236),(28,1148544911524937768),(29,77077212327697060853112873),(32,7674638256168252833927),(33,118761685328007),(34,123155503390753),(35,34155733464312479104696345),(36,900789752046477365),(37,126457260597391),(38,30528513234075623891402777),(39,631419243951199351076136869928),(40,38386936975519726260879436),(42,144128933447737351),(44,508946894765039623),(45,391835709717291015),(49,8412152194057900466201),(50,18777373904276899189622926607334391817),(56,2069013773146144276429607014801432),(57,653661659850430338636724617220),(58,9372026980913873535142),(59,38387195234437059085672508),(60,79723788034088),(61,84122438541352),(63,110510717607976),(64,31132976130367742489731097),(65,79723788017704),(66,123154966519841),(67,84121834528808),(69,110510113595432),(70,84122371432488),(72,77380661294675103098249257),(73,110511187370024),(74,7379346223155702169641),(75,34564106562010543295006309156171841577),(76,67077122334797),(77,302091525466684568991571550249),(80,34155733464305881229557785),(83,10810080291108946346028),(84,3689691127350883926025),(88,1967616586453945731687391428812817),(89,12953264180),(90,62128917127173),(92,68010047270111171421732997),(93,10805780496),(94,77077913376038259464437953),(95,1260124147732403896377210217231034599331930137),(97,39881687938962874232937166036769054800),(101,4685887361076544569390),(102,30528955996465790305247256),(103,155037179535383),(105,53332421345312),(106,12550586515),(116,69826370838587),(119,311980235037594164794558038020),(125,9408924968811891384480),(131,1013428675763445896),(134,968375087236440104),(135,5172583969359257645680422563233926),(136,132506789158952),(137,963870386218524806),(145,968374536943902772),(146,569517405213601089508321861672),(156,633902376256405123707021033512),(157,14698070163),(158,12952436760),(160,972861642219069573),(161,8117261030893900242997),(162,2069055868850246566422063412977688),(171,9371972926721147764796),(172,1157565304919687264),(180,38085332736920228326711342),(181,1148550411634614487),(186,69822255308792517060386856),(193,508954591547760647),(196,95118829191208),(197,4685801179857093708947682840977448),(198,302091525540503078181456650265),(199,90718635196456),(200,7969898769482849132584),(201,1071984270166646824),(202,1040449723704746024),(204,42207877501359258044382718646785843241),(205,9445881507353623863456),(206,1026924629963341877),(214,158475065629483205501621837831),(217,418877101442629640),(218,77077507502615598076510342),(219,222855504012178968679329153063),(220,100617059360808),(221,127005338427432),(222,968374534258720808),(223,127005875298344),(224,1085480223091335304),(226,27808430036345073612931076),(227,860287595594170409),(228,69521425955105633276846121),(229,1148550411634270248),(230,864792845494951977),(236,21103462054624055964331078158848983064),(240,53882311630898),(241,140200484135007),(242,1764750396223819852622602906574866),(243,9408924972109151002664),(244,8892371076208741384232),(245,140203706269759),(246,132506654728232),(247,128105520898088),(248,6789149491433337847845),(249,8560118009300832780328),(250,8560081975006121230376),(251,8560118003803140194344),(252,8560118009300832550952),(253,8560118009300698333224),(256,10201243701),(257,220455974060076),(258,77077544409622790311977000),(259,119989651124386389173518340),(260,105565801275445),(261,132503634845736),(265,572010483352510489),(267,14610330266468010762272),(269,495452588020785193),(271,255044967237431390364206694432),(272,8892362086603686486152),(274,982955222011103912747275059204),(275,633902378027490730761478856880),(276,15089855533794372165685),(277,21761550277852453192908804),(278,50581561843748),(279,77380661294669604869021737),(285,30239925592079),(287,123709353992393),(288,61026586763311),(290,594281041702271853163058503697),(291,1013420430030217256),(293,140203907358895),(294,454916894383218741),(295,1153027619828457617),(296,7121298999747529547816),(297,9408924968811555643564),(298,9408924972107942797352),(299,16040190086),(305,18777434768837475046777791031938318354),(306,980482665629869768148489871384),(308,1783457341564592145),(310,279805582297312136092923109401),(318,9445746381771073060904),(320,9408924972110090608680),(321,8523364150336397279385),(322,72846082535912671599255712),(323,69825900978223),(324,106114751766568),(325,2292073236158125441925010654543876),(326,486442091774746677),(330,106114751537192),(331,132504104607784),(332,279805280065893250236458090502),(334,4685981962510329921594),(335,9408920465210451877928),(341,237713202851774116047855476780),(343,534848132125961283850170671157),(348,103366442385460),(350,2089303612808252278287980057387012),(351,38387490413867435091746860),(358,4132489554010965655568),(359,69823350931503),(361,67103352950382310147399721),(364,69825901289551),(365,62127776178221),(366,101717106917416),(367,101717107744820),(368,106115288719400),(370,101717107744808),(371,38387490413872933992087596),(372,215419098289421144135301373970),(373,101715093651496),(374,77380144799408473029222553),(375,572019282465710135),(376,833265996822650921),(378,97927160843884165281136689),(380,9482639881464035418294),(381,990904630581076113),(382,454916894383153205),(384,67073766473773),(386,38085332642344636151996462),(387,8117432178129396400181),(389,508950193501446151),(399,53332018692155),(400,1751935993403334700),(401,12685107252),(402,53332018683957),(403,12953559092),(405,463926289104052231),(406,391858251249369095),(415,11601918239147480104742537701976965884848447537177),(416,38083524784860919811653676),(417,8523210791),(419,106115690905654),(420,106115287646248),(422,140200686117036),(423,38387527302854182846308396),(426,67705454217577732002881601),(427,35737752207393),(428,234200376306376708),(430,1144019321397625006),(436,1819524076029878325),(442,534850852578089377426034827287),(452,67074571878445),(454,27203967239142594794635270),(456,7969952765943562543145),(457,224855832338438),(458,1148550411231879369),(459,14647093138680357363716),(463,628946084029577262529404018841),(464,9445818439365111021713),(465,1031448024491663561),(467,2555860938855634850078626236661785),(468,125908578640077),(469,981903480318443653),(470,1031445275444158597),(472,8117540287063394943108),(473,128108608659496),(481,128108474212392),(482,10268180532),(490,972895730502123655),(491,72846304040972138493051015),(500,1819489987679658030),(508,3320765255823653019654),(509,1013420429359128616),(511,1837528577726980174),(512,72845824385085578860331144),(513,1148519072331563174),(514,571993588077164205907767263272),(515,70126220901798828529885329),(516,3800322043399268081672),(518,8301994206005082398760),(520,224306412503116),(527,51132458672198),(533,7121299000297285673000),(534,132506789404712),(536,689131016531525672),(538,216057591832582),(540,69825767161901),(541,1315106070263595045),(543,3726625152293264719880),(548,29319956398883712532529156),(550,4685977453959947206716),(551,572019281861713973),(552,128108608430120),(554,846777893941313576),(555,117110202990646),(556,69823399006939383589814312),(559,1044962121640239311),(560,1787969185918369801),(575,831929559901807477600748306448),(577,123709689569481),(578,1080973871396167761),(579,65289632116567778698338437),(580,1148550411231879231),(581,1080992018976014377),(583,72846340893926240267346056),(586,2398355982997856133142),(589,8523368657783106977924),(591,9445881516150321004748),(592,9445746396616225120401),(593,2028481147030024328554839219175448),(594,571986292754423816),(598,2292127712169979114290333222248472),(599,14351972260597132320786),(602,3800484189481346703401),(607,232759931426677612220204359705),(608,38387527293850282596409417),(609,153822086906633893863947879747961661726744),(631,88859848194340626935234600),(632,14905541204447678767136),(634,454914145067212853),(638,2271884920576335199335798223872016),(639,3542193743102302847003),(641,118478530806414892184436742),(644,1144037465621504206),(645,72846340790326953545629736),(647,123709488275657),(649,572024230469156911),(659,9408825884671951413449),(664,1044962120432017448),(674,572024229798363183),(675,866596112242166784197556568142),(676,105559827841088),(677,77380661308244186030014624),(680,141303418986622),(683,9445881489758954397736),(692,12953329760),(696,1148550409083887656),(697,378348000042336260),(698,8215282099975579702837564225994828),(699,77077913344508114606137545),(702,77380661380308377942892584),(706,213861857525859),(712,1085491218207924264),(714,454917442998018099),(720,3800475183379724541977),(725,14499591231038590124072),(727,77077913376038250873282585),(731,250085952787394315655435141124),(732,3726490030008644673561),(734,972894631326457989),(735,277329096538314923719679672328),(737,77380144655278989154451496),(738,2048738796925900810285083424792612),(740,314463066513378650913555816466),(741,2271845296822822887961135153414169),(742,38387527302859678928003094),(745,32644576225837835277156428),(746,255046176864227267148081414148),(753,972895729965523097),(756,255035295166737635233990066180),(757,69826572566636),(758,42540468476322859581028254412111716393),(759,77380144857950869467300013),(773,38085258954455229361668140),(775,1085494519158989007),(781,20937612818534210665140840690178269188),(782,7969952762092855926825),(783,1765463834782605328),(784,571990141984759834),(785,247606143699950350403966803974),(787,7969952768692341612585),(793,4169450593401734242312),(796,55531511709741),(797,633902377437118297076432035881),(812,9445881510652964077758),(813,1744948),(814,15302557749),(820,39881201086846614470294820926169686070),(821,35737685041184),(831,4169455102501000265774),(834,38387195256956705952972844),(837,65289927183388373549121576),(852,213856219611140),(853,70126220757660545743331415),(854,216055242866692),(855,218254266122244),(856,7933005275835657166888),(857,213858904293420),(858,222652312633348),(859,1819489987813892140),(860,224851335888900),(865,59379802447925),(866,572019282331312175),(867,51683154108442),(869,3285261),(870,855784544783220788),(871,2361467000100808409132),(873,4021845122763840700453),(874,3252501),(877,3350805),(878,56631425687559),(880,1416249785051858071799064795492179242675150872),(881,1148541614467506329),(882,328798508603850769),(883,3350807),(885,3219739),(888,3318043),(889,3350811),(893,3318049),(894,3350817),(900,3350821),(903,486444289455726633),(904,1085493418036633764),(906,216057927548972),(908,217707194990636),(909,9408807857626910089256),(910,222105241501740),(911,224854020571180),(914,27203708975713965157310508),(915,3285297),(917,463924642386616327),(918,213861052039244),(919,6778658893),(920,2069021205924277774537687931355140),(921,216060075294796),(922,27204004159657838140555282),(923,3431477246563149266988),(924,53881573171255),(926,7121271971551084273725),(927,4648867771589668995111),(928,38083524775852071021019158),(936,3219781),(937,3252549),(938,3318085),(940,20937105661722705870220209271324483606),(942,3252551),(943,508942496047505425),(944,3318087),(946,222657145061452),(947,77379554359468629978980392),(948,217709342736460),(949,218259904036963),(950,224307217989731),(951,77380144799408472895103136),(952,1153054008711504025),(954,56631627227183),(955,3318097),(956,58337459990946486665592924),(957,569517707998534892515566739609),(958,59380540940324),(962,3318109),(964,7932928701997742358660),(965,314470925711986946496147177516),(966,31133160660864922755940356),(968,3318111),(969,454900949786730537),(971,30225285519868054475153412),(973,8892371098750474723463),(974,959377234770149510),(975,8892362091551219982469),(977,508962288129548305),(984,32946549349750620708782124),(985,436889300727111688),(987,14647106647829904506884),(988,572013784303525958),(989,77077913371533560258298049),(996,69827176046639),(1003,495452589698260999),(1004,314455812589526081664652034054),(1015,534850852578089381280299008053),(1016,1148544911525994536),(1027,436889300593090577),(1028,4169401049959085973521),(1029,8523260544995784310824),(1030,1044962119425335471),(1031,8781695141206782714022),(1032,117659958190103),(1033,29319919505393918195007513),(1034,132506654990537),(1035,508966138433626185),(1036,436900846203306001),(1037,38386715538020300755558444),(1039,1148550411231879358),(1041,29140413947945),(1042,42373807874515460454288265825774542872),(1070,15100813328),(1077,139652339761278),(1088,463922444504809545),(1089,140202699579596),(1091,12685000756),(1092,8523595838),(1093,328789163828887559),(1094,1031447466413039641),(1095,59379802611780),(1096,314470623664994976676645617668),(1097,9408879932265995960383),(1098,7969822186296669413416),(1099,463922444504735766),(1100,1040455223679312073),(1101,990911775527551116),(1103,572013232131637303),(1104,34088551882774),(1105,8523579452),(1106,1013428127551529110),(1107,999917329071923353),(1108,633902378027459203914215727257),(1109,3542202753600629358668),(1110,106113677860960),(1111,1744996),(1112,454914145604149284),(1113,8006751703236677795904),(1114,833201119059836952),(1115,1085494518219350182),(1116,1148524020133732502),(1118,8523368657784315240580),(1119,8523726942),(1120,38386973832958182785490948),(1121,968384434159108228),(1122,495452588557656105),(1123,68009936535594184767217704),(1124,8523726910),(1125,314470925711986937148620578848),(1126,418874352394715142),(1127,2875675),(1128,10805780544),(1129,7969822186296669438016),(1130,3172948079714691497988),(1131,33854018585813373099032620),(1132,106115288473640),(1133,101715093749800),(1134,9408924968811555397777),(1135,7933059319581075726472),(1136,255044061059634071797563301913),(1137,3320765255823988736044),(1138,1013427027100229785),(1139,56628540219439),(1140,9408924968811891458255),(1141,7121222419309793493125),(1142,572019281995890765),(1143,1040435979876753448),(1144,118761551667401),(1145,571992890495336480),(1148,378322711275036678),(1149,1819513626642726956),(1150,508967235126427693),(1151,88520954478656),(1152,10805780576),(1153,69825498669118),(1154,42540448193913558160839751870822162472),(1155,508962286787223593),(1156,572019281996062790),(1157,47834259382294),(1158,224854490456110),(1159,972883634733392008),(1160,968358042658717828),(1161,118207768879236),(1162,100615582834820),(1163,38387564173822132165812249),(1164,1002769818758124531896023425049),(1165,571992890495352870),(1166,1736791),(1168,33854018585810625662386222),(1169,900803498021822473),(1170,572010484829118496),(1171,2292182183344911842926694295027718),(1172,32989040255012),(1173,178676679950412),(1174,25389729855899471699968023),(1175,572010484829143110),(1176,34088551882790),(1177,2555863417153749595076360365522985),(1178,463926291520200745),(1179,454892702644117542),(1180,571992889958408224),(1181,8523710556),(1182,571992890495377446),(1183,14905541230836763238432),(1184,8412616123095850721344),(1185,1080989267109191734),(1186,508960090381426720),(1187,14647165200672710238212),(1188,9408924972660719100111),(1189,35737685065760),(1190,38386973832958183658029081),(1191,67077793128493),(1193,549501282114150470),(1194,83015275585544),(1195,454914145604223049),(1196,1080989268317151304),(1197,328801260268757017),(1198,62127776047141),(1200,8412616117598292582454),(1201,8187912261),(1203,508960089106333704),(1204,4169401049959085973529),(1205,85233956170207278378991634),(1206,508960089106333764),(1208,1026935627428962436),(1209,7969952762092520382505),(1210,846777894210412596),(1211,6174695484),(1215,3099332257800228479000),(1216,1040457421293019176),(1217,69825901109295),(1218,67626139557933),(1219,122606351818844),(1220,328793011515498503),(1221,11602029744235765462314921745657111769399194665004),(1222,30240126844950),(1223,14647178713120658104329),(1224,47832446869511),(1226,454892702174330888),(1227,314467601055266492132563820548),(1228,7674638263316085088398),(1229,454914143926263849),(1230,3726571094801937383449),(1231,936832844864536709),(1232,9371810785587945980051),(1233,67077793030189),(1234,4649007398023202455628),(1235,70126220505419381507285014),(1236,2398315446753523138568),(1237,436884902009708561),(1238,15301746797),(1239,66498890031566697129222185),(1240,13825794191),(1242,508963389251969103),(1243,495452589698629654),(1244,77380661164111953577377937),(1246,508946894765105169),(1247,572024230469492830),(1248,106115691372716),(1249,1040455223477985487),(1251,423386197420032007),(1252,972895730301067411),(1253,1153061707440644286),(1254,55531914305581),(1255,12953559214),(1256,887264655956156457),(1257,9445746381770670342318),(1258,6788910781414049914932),(1259,436884902144081945),(1260,4685936918815997894663),(1261,55617339782617703767531593),(1264,9445602261634725052576),(1265,8892235973168259457064),(1266,77380661380305078804144288),(1270,67077793423420),(1272,12818833502),(1273,62129185521700),(1274,118761551593565),(1275,1031386441974095889),(1276,252556090025577527100190015492),(1277,9445818439364641030196),(1278,999917329071677572),(1279,463926292795432998),(1281,360328106927726617),(1282,77077507516135194125517000),(1284,1148541614467752086),(1286,77379554359467530467352616),(1287,463918595878494230),(1289,69826572509278),(1290,9445881516150925041879),(1291,30226466282644251840389124),(1292,20937612838337926415639070233078210578),(1293,62129185456164),(1296,255041340054112651657076809753),(1303,4685981960860659458085),(1304,140202632265839),(1306,77077913362491722225729560),(1308,56631627399206),(1309,8855473062466562695209),(1310,72846304040972138493558920),(1312,8855337954475728314409),(1313,47832917008403),(1320,454896551270432809),(1322,508962287257034793),(1323,4169401060404647960601),(1326,59380406648868),(1328,508960089106317320),(1332,31131979875570177766735876),(1333,53332421566486),(1334,1787959290313760772),(1335,69825095983126),(1336,378315564046663684),(1337,463924644199129120),(1338,1837530776884428881),(1339,25389656068923175989297158),(1341,508967237811183693),(1342,69826572492860),(1343,495452590638030889),(1344,3173083187703512612868),(1345,4648863265240792809516),(1347,51682885427219),(1348,508942496047636512),(1349,3468379745206075965444),(1350,3173222820734921252888),(1351,571987392802971689),(1352,5704917069),(1354,391843407506776071),(1357,15089819488502061203481),(1358,33854018585804027250196524),(1359,454896551404675113),(1360,34088551653395),(1362,463901001746030614),(1364,53332421550148),(1365,572010485097603104),(1367,18610672678221916912980718385530798089),(1369,69824156344390),(1370,105559626096665),(1371,1026877343580725289),(1372,463909248687333417),(1373,1148536116775346377),(1374,6174498869),(1375,69822679752751),(1376,15089684372816524361732),(1377,463922444504735795),(1382,12953329680),(1383,105560699969577),(1385,119988027666791615414214681),(1386,4648867771589467684908),(1387,328785314934104086),(1388,572019282331623504),(1390,436889300727177233),(1391,4648867771589669011500),(1393,125357748953229),(1394,77380661294669605875671081),(1395,247606143699950350403966746630),(1396,594278925824170941534547869856),(1398,138847336004556071919163742092154506379268),(1399,6174416941),(1400,18611220419660878860834362446597111824),(1401,240187571588602907677344235552),(1403,33853243727977340482420752),(1404,279253416017141785),(1405,279807697290302658488111005712),(1406,33852284393686771224117264),(1407,59380406231045),(1408,1040453574210543817),(1409,981902929958609095),(1410,495452590168531017),(1411,999917329072070806),(1412,1153061708514517214),(1413,6328005190341552690588798599800251839134675065161369608568836),(1414,2576135916889377861236767328682028),(1415,1148541614736023735),(1416,1148550411030372535),(1417,4685936903971114770473),(1418,118209782145156),(1419,167681563672652),(1421,4169324483266855952406),(1423,247725470450524196),(1424,55531578957860),(1425,6778691661),(1426,6174548027),(1427,1819524072674353205),(1429,787368252881775604444546121774),(1430,33853944789827131569438764),(1431,69825297080375),(1432,69825297129531),(1435,9408924972110560370878),(1438,1148550411634532553),(1441,28412966872745219692101636),(1442,360328107062009881),(1444,572024229395554336),(1445,6778396717),(1447,69823350923296),(1449,4685981958111276490793),(1450,436896997912944648),(1451,314470623591221515579541758022),(1452,8412152194060115058713),(1453,108312969494662),(1455,436889300592959505),(1457,2751774725),(1459,9408879932265995960510),(1460,1040449725718405270),(1461,391858250309730311),(1462,77077913200375332196450464),(1464,423386198628032519),(1465,972895723387936791),(1466,508963389520404559),(1467,110621398517234025747955790),(1468,572024229395554366),(1469,158880638222340),(1470,9445818460806795624557),(1472,53332622876704),(1474,1148550411634417830),(1475,1819489987478298665),(1476,572010484225024017),(1477,900782054391398432),(1478,1040453574143320214),(1479,67708037221178442364682390),(1480,572019281995980887),(1483,62127776047145),(1485,1148550411030372524),(1486,1148550412104114353),(1487,463926292258414633),(1488,9408924972109419585729),(1489,1040453574143418569),(1491,1824027674583752780),(1492,1783495277937418316),(1493,70126220825214540153864254),(1495,62129185620016),(1496,1148539964663324862),(1497,53331481591825),(1498,436900845800923153),(1499,122060220317767),(1500,67103315448891718815129608),(1502,35737148137504),(1504,72846304000439192561197189),(1506,549710667369639997507639894057),(1508,7969822202789545181316),(1510,508962287793905705),(1513,2271852728392916064217720206721040),(1515,117661972742198),(1517,463924644064911433),(1518,55531914502217),(1520,100065759912069),(1522,463906499438460975),(1523,463924641380319239),(1524,2089231806845254059076751080964100),(1525,56631426162767),(1526,2555860939762476901350322098241609),(1528,1787976884513071108),(1529,77077212210541897152167974),(1530,67077457584181),(1532,311994743623349224523654709292),(1534,33853944789819433645621292),(1536,436900845800595473),(1538,508962287794004021),(1544,69521536635570077278847113),(1545,38386567995586860485615640),(1546,999917878961954969),(1547,508960090515644448),(1549,508966138030718993),(1551,69521167687169556727668870),(1553,423386198426525721),(1555,972878685320454279),(1557,508960090515800137),(1558,58337607600936671668854878),(1559,1148550411231912081),(1560,572019281391935567),(1561,1842020078028251140),(1562,232759931426677612220204130308),(1565,508946894630887441),(1567,2028481149447986733830678185058374),(1568,53332421566496),(1569,50581897322528),(1570,123314603001751481291939888),(1571,69826572566629),(1572,391858252256043033),(1573,6788856736019498213428),(1574,508962287592579113),(1575,224853684854790),(1576,549493036112338997),(1579,9408924968812025708689),(1580,3800421132488487018521),(1581,123708816752773),(1583,9445881510652964102334),(1586,1463717709329129476),(1587,14647165178680061501444),(1588,8707908163812835532964),(1590,118761685901462),(1591,436884902143926289),(1593,572010484829003831),(1595,122060287959175),(1596,436889297707253777),(1599,69826572509246),(1600,9445881516151260446895),(1601,972865490711134217),(1602,571992890830938160),(1605,571992890495352854),(1606,571992890495377430),(1608,35737685082148),(1610,2597141),(1612,1085494518890586238),(1613,1049465172316979241),(1617,544758907139044811023771181192),(1618,534838459649020275948580544521),(1619,72846340934460285912645768),(1624,139653010940109),(1626,7248511027),(1628,423386197419933718),(1630,255035295166724126634533765124),(1631,51682885181459),(1632,38386715538020300621275180),(1634,34155954870293305093595161),(1635,79171347292193),(1637,4685936913317500477465),(1638,53332018757692),(1640,302086084451810955135031590918),(1641,14832804046),(1642,67076383744045),(1643,7859218300091178885256),(1644,8781695141207252517064),(1646,571992890830880815),(1648,50581561778213),(1650,50581092057133),(1653,62129185718308),(1654,67103315980346163873636405),(1655,1153061708514517182),(1656,8523595823),(1658,69826371133527),(1659,1040449724912951449),(1661,1148550411634352318),(1662,1148550411634352311),(1663,9445818456959444811921),(1665,7859218300090709098629),(1666,436884902009765913),(1667,1040449724912705683),(1668,67076719550524),(1669,1013431976379195590),(1670,990910679573135501),(1671,8117540287063126409376),(1672,9445818439364641030297),(1673,490936345016475656),(1674,752686888506613150203798364169),(1675,1837521980522930254),(1676,140754602934335),(1678,463926290647785513),(1680,463893304023654407),(1684,463918595274121235),(1685,33539064520742),(1686,216195324652363781),(1687,495452590436966473),(1688,495452590638293065),(1689,17531453724441157293981700),(1690,3431445691676259041284),(1691,2287643987311497232388),(1692,1085491219550249153),(1693,13429734148748914237484),(1694,8523472967),(1695,4649011904371877331020),(1696,56630687965263),(1698,47832447107091),(1699,67075914219597),(1701,1753173),(1703,79169199546393),(1705,14315123789751604518916),(1706,7969961814928219381907),(1710,139652338819167),(1712,1080917243191697440),(1713,18438148129684525821345796),(1715,508960090515742793),(1716,8892344075504248758432),(1719,53332421533776),(1721,123709488226505),(1723,84023517582450822507331602),(1726,38387453461827544915828780),(1727,3726571094802340061209),(1728,463918595274096659),(1729,38386900045993434027507756),(1730,123709689569425),(1731,53332622811168),(1732,29319919442335276604948512),(1733,30829305680793252013326340),(1734,117662039179350),(1735,463924642588205063),(1737,572019281593229374),(1738,17531416839961858464342022),(1739,508967237542551600),(1740,50582702825532),(1742,4686022487208381456452),(1744,572013781216305199),(1749,8191327264454791602311),(1750,3542193746401240399948),(1752,572024230469533775),(1754,572004986935435337),(1755,117661972824128),(1757,7933005263191407771793),(1759,1783478785128718412),(1760,16624685559240341772713988),(1763,990909029500002437),(1764,391847256133115929),(1765,69825498636350),(1766,963883583378350217),(1767,1148550411634647206),(1768,454892702644117512),(1769,1148550411634647175),(1772,463904850171043881),(1773,463901001410486280),(1774,1837521980522872908),(1775,123616428434603792144596998),(1776,2576143349366091709815717838266414),(1777,508929300431577105),(1778,227808171195749114825434210350),(1780,549493036447866899),(1781,118209782169747),(1783,572013783632502857),(1784,772461571086615318675224158595885870416136884858881622020),(1787,463926289976598566),(1789,454899300049502253),(1790,436896997912944662),(1791,8302034751048126169248),(1792,328789163828871193),(1796,4021822604766240997454),(1797,25993934493259411985842180),(1799,436884902143983641),(1800,571986292754423846),(1802,7248502869),(1804,9445818456958974992544),(1806,972894625084514364),(1808,508963389520125993),(1809,8523710524),(1810,532374972499518620730500759605),(1811,572019281995767863),(1813,572010485164728400),(1814,4685981954812607651913),(1817,255033179546553315131432206361),(1818,53332622925904),(1821,15052948532648913477649),(1822,3959857188),(1824,572024229798355023),(1827,572024230469304367),(1829,55531444805705),(1830,14905261978522338271264),(1831,218258762801158),(1832,454917444138770437),(1833,495452588758982663),(1834,463926292795170823),(1835,436891499951816712),(1836,69826370871355),(1837,1824010629938421776),(1840,549493036313665555),(1841,67077457748045),(1842,360328106927792153),(1843,69521425950597087591841926),(1844,283753167957860360),(1845,1035942826683719814),(1847,69826370822199),(1848,7248535643),(1849,62128111853641),(1850,1837530776884404256),(1851,7248240693),(1852,123709353918617),(1857,62129789599789),(1858,436884902144024601),(1859,436895898267099168),(1860,391843405828792327),(1861,30829748429675369062522886),(1862,9445746396066402181280),(1863,67077793497165),(1865,14942295096402295554124),(1866,15053052131384536809549),(1867,1819524072808636460),(1868,222656809082886),(1869,990910679572619397),(1870,67627347927078),(1871,9372026980913873797318),(1872,69826572492892),(1873,38386863166017186210226220),(1874,123314012683421475182051360),(1875,62129185398829),(1876,56630687752199),(1877,56631426015279),(1878,2398355985748178935849),(1880,972883634733392022),(1882,59379735519302),(1883,319781964573900807),(1884,98531217785703672605704233),(1886,4169401060405856100425),(1887,1967626491485306554723745220673542),(1889,88859811125191751070040070),(1890,67625804152854),(1891,37936372719621),(1892,4685905389770248912958),(1893,69826572312624),(1894,14499388562457818710020),(1895,67076987822125),(1896,4685756755037546512428),(1898,123616465476733266517180420),(1900,52232909922372),(1901,69825498636335),(1902,53331481927712),(1903,7637744768020833730696),(1904,7637821338010592051336),(1905,69824827506767),(1907,69822679785517),(1908,35737819324452),(1909,69824290562056),(1910,328784215422476295),(1911,218256615088134),(1912,67103315448891719419166745),(1913,549501282114150408),(1914,105007051874326),(1916,6107603004),(1917,53332421566544),(1918,15101305038),(1921,1148541615004565708),(1922,3726490030008644608022),(1924,152460957053539787164830354272960368492548),(1925,2089330851418863430236513182613508),(1926,8302034749398523125920),(1928,1013430327178879126),(1929,7248289851),(1930,53332018831392),(1932,59379802349605),(1933,5152326320672601464858069680054278),(1935,1044962121572868231),(1936,869295895434592406),(1937,3221561349),(1938,490921499461754888),(1940,999917329072046233),(1941,62129655373895),(1942,999917328266616985),(1943,77077913371533560258347208),(1944,118478493705750165850341382),(1945,6376087612),(1947,968384431541919879),(1949,572024230267854903),(1951,98531217821736868141146180),(1952,572024226576769071),(1953,572010485164662857),(1954,1040450275608043655),(1958,7969862735186661417110),(1959,968375087236694163),(1960,72845455346594921403482248),(1962,14646994047942407692292),(1964,72846082639509208333557920),(1965,14647043574892045975570),(1966,990911775527501957),(1967,8302034751048126169233),(1971,87045352525140980528250889),(1972,4685909879623900274705),(1973,1013427027905290373),(1979,1753300),(1980,77076142290422408846508185),(1981,33853944789815585354924076),(1982,14227513369),(1983,572013232131653685),(1984,486444289657151541),(1985,29319845731931171823517728),(1986,4685968447310448222249),(1988,69521425950597087592112275),(1989,869295895434592422),(1992,1148541614534877319),(1993,8523489359),(1994,56629546967087),(1995,97926681115942210632744964),(1996,7969898751338826875013),(1997,17531453764976303055118361),(1998,46733875224635),(2000,3209994707843976339481),(2001,574474001996506921287833665669),(2004,1148541614467260563),(2006,55531042086985),(2010,999917878961709188),(2011,436895898468360217),(2012,4169450601101000327247),(2013,1837530777152921681),(2014,55530505183240),(2017,436900846203641888),(2018,123314566121771383975936044),(2020,56629546852399),(2022,67076719624269),(2024,72846562326921515114274992),(2025,2576168111189524007851115193942074),(2026,436899747228942415),(2028,990910679573209293),(2030,1876020),(2031,4685936895723972141081),(2032,9445881515601102069975),(2033,2576143351783574328584661903982636),(2034,38386973864502624180953141),(2035,572013781216280623),(2036,9445746397715736731841),(2038,33853944789817235360546820),(2039,33853944663714794848952324),(2044,106115288719412),(2048,139652204838999),(2049,2140070039669958844441),(2050,8302007728900136337558),(2054,97927160843884165750923334),(2057,69520614221783755847368849),(2059,436896997912944672),(2060,53332622925856),(2061,67075779764269),(2062,38387564002666652413140998),(2063,65289410679070554162667671),(2064,13429734139950069620777),(2073,4169324478868675223593),(2074,959379433189539985),(2075,4169459592355054501933),(2076,21460573363691889757585447),(2077,270246217769164845),(2079,1010192925669596217375768281132),(2080,508967238280945737),(2083,387356301359243317),(2084,572019281995890735),(2087,999917328065290387),(2088,34088551882759),(2089,72543814182997471216967728),(2090,572019281995948097),(2091,572013232131596341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2700077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39dc07fc6331265 0x2d541de80bf0bbe 0x11dc03789691cca 0xa8454a8a70817f) (w 0x5960bc822a825f 0x1aa20becd2d03b9 0x2a0c3d082391116 0xa340b98d3b1fda)) (q (w 0x12e411682fd1f3a 0x146c07180db12ee 0x36ec3fb4197862e 0x65a0d5c14b010a) (w 0x7c00886250cfa 0xc6431c41978ffa 0x541f68fee8387 0x75c0ee8aa91c2a))) (q (q (w 0x2a0c2208239134a 0x15bc6218f150ad6 0x19f459287f3004e 0x146c00f80110c4a) (w 0x1ff46a58197097a 0x5cc7558340832f 0x8ae33b822d0c92 0xc6c53482b503ad)) (q (w 0x36c07183250456 0x1a743b8422b8a36 0x1f6a124c8430fd2 0x27ea138c8270166) (w 0x4434e8b11130e 0x9d608486cc84e7 0x1fcc13fccfd0fe9 0x8ac07087f30492)))) (q (q (q (w 0x7c33e81970022 0xab613987f48457 0x65c11582c18fe6 0x34ca0cbc7fd0a36) (w 0x208c7bd422b81b6 0xa8417e828d199a 0xc846a9428d862e 0xbcc18c8ce085e7)) (q (w 0x376c0d481d7002a 0x333469d867a85e7 0x40fc2b742ff8a36 0xbfc1b18f150ad6) (w 0xcc4190871f0f42 0x1ffa184c51b066a 0x75c0cf88011b9e 0xc2418c867b0432))) (q (q (w 0xcd4146851b05e6 0x4431281970662 0x39446f842f3803e 0x2e7c2c18a391bee) (w 0x1ca1a0c1a914fe 0x163c07281df000a 0xdc4666867b1e46 0x1636886bd0a36)) (q (w 0x16247638e6101c9 0x238c2e98aa90cc2 0xd8c2b5856f0882 0xcc419086d1000a) (w 0x2c8c28d80cd066a 0x146c25e82f30386 0x65c1988335051a 0x1600f80110c4a))))) (q (q (q (q (w 0x34142c383190611 0xa3425e800500c6 0x18940cb8331066a 0x166a5801f0022) (w 0x38c01880e111a9 0x34cc4c681dd01b6 0xa8419280db1046 0x10ec58f407381c6)) (q (w 0x1e843d486b30e12 0x19dc17f864d0cc6 0x29c0c341c38a36 0x70c17b873f03ae) (w 0x163c58f8ad4814f 0x333433d864d0cc6 0xb220c3c51b0cee 0x3920e1c2a90192))) (q (q (w 0x1cfc0e1831d192a 0x161c031818705ee 0x29e7918073014e 0xfb403681550add) (w 0x1bec74c8399030f 0xd143a187490ea2 0x8640eb81df034e 0x3c8c666867b084a)) (q (w 0xbce0fe81ff0a36 0xe642058a910a8d 0x1d4437d8791030e 0x3bc3a1874901b2) (w 0x385444781a7068a 0x85410e81d703be 0x7fc28d8f2305e6 0x179c52e40ef83fa)))) (q (q (q (w 0x146c05380ef02ee 0x74666407380e6 0x19f425e8072814f 0x65c00f80110c4a) (w 0x2ff2002cd4b000a 0x1ce33b86750a3e 0x4440f80050ff9 0x33ba002cd4b065e)) (q (w 0x272c3fd40ef8d36 0x61e008869b0006 0xdbc1b5831706ad 0x2fca0fec005032f) (w 0xc9453481d7056a 0x85628d80db01c6 0x20020fec1fd0fe9 0x4459b801f042a))) (q (q (w 0x9ce13987f2842b 0x7f43fe851b042a 0x1fcc6888200842b 0x15ac0a580110d3a) (w 0x146c13985330a36 0x7f610a81fd0ffa 0x85679183591bb5 0x9ce3ff80cd0fed)) (q (w 0x34dc10a8b671001 0xc5c1af8e0f1e46 0x7f4002801f06d6 0xbde518821a85e7) (w 0xbcc17b8b6710dd 0x7f4002801f06be 0x6840e18d7685e7 0x2cb447186e7196a)))))) (q (q (q (q (q (w 0x1b1c06684650822 0x4fc07581330356 0x3c8c2b380a51a6e 0xc340a580030a36) (w 0x2141b58311062e 0x106c1b78045022a 0x154c20c87fd010b 0x189417985330aaa)) (q (w 0x7f400f80050022 0x24c4192822a8267 0x210c34e8694827f 0x2cdc5b341ab8022) (w 0x7c00882f70356 0x6ae00281fd0266 0x8ae071813f0ff9 0x110c2ce83eb1615))) (q (q (w 0x376c0d4821b1572 0x33ec3fa421b8006 0x159c10d82f39002 0x189433e851b1e46) (w 0x14cc00f80050022 0x154c2aa84190836 0x7f409981ab0ffa 0x19f41a387f48267)) (q (w 0x17e02f838c8357 0x65e00281970355 0x374c0e341fd8266 0x2e3413981c79b9e) (w 0xaec00882151002 0x7c1b58e0f062e 0x106210dc0eb000a 0x14cc2aa8553010a)))) (q (q (q (w 0x18947918d370436 0x1400f81330022 0x852042c7fd03fa 0x2e3a10acddb0232) (w 0x3b3436f421b8166 0x3243298d77058a 0x18c10d89410972 0x85440081c7171a)) (q (w 0x3c8c15d80030022 0x3ac00f80050a36 0x2e7423185ee842b 0x1fd42b38419069a) (w 0x1a342aa85530d1e 0x3c8c69b82150a66 0x14008851b0456 0x2140fe801f0266))) (q (q (w 0x21600187fb0ffa 0x214002831906d5 0x146c18d822c8267 0xb020fec01f02e6) (w 0x4cc3fe81fd0a36 0xd343fa41fd810a 0x86e1508822842b 0x87633b821d0ce5)) (q (w 0x6a410a82f30021 0x146c10e864d058a 0x4cc042820d000a 0x2163fe81fd003e) (w 0x2002099c197030e 0x1fec099863b142a 0x7c00180850d36 0x2ff2002c0050022))))) (q (q (q (q (w 0x1f9a042ccb51a8e 0xee41f941338166 0x38f42148b2d03aa 0x99c7898b251f3a) (w 0x363a0c3c3171df2 0x1c640398e4f0c92 0xc5c133825d030e 0x11fc2328fc4830f)) (q (w 0xbfc1b38f150ade 0x1acc38f87770f42 0x65e28d8b250e3a 0x161c12e82670ffa) (w 0x7c13780110c4a 0x15c0ed41fd800a 0xad4727824914d2 0x1e8417f80e101c6))) (q (q (w 0x189438c86b315fa 0x1457780db0022 0x15e28d801f157a 0x38433b8e9d0491) (w 0x2a40ed42158a36 0x193c6a384b9056a 0x36c2d38e9d1f92 0x2a611b82330a36)) (q (w 0x1f3c421816316d9 0x97c10a830d0152 0x1fcc02b8233046e 0x7c002825b0022) (w 0x161c16080578356 0x2a63fe81fd0a36 0x2e1c3bb835708fd 0x2c9417e8b23019a)))) (q (q (q (w 0xc28d8b59032e 0x6ae133825d04de 0x44312801f0ffa 0x19520fec0a9000a) (w 0x20cc10ac583096a 0x8ac10a82488457 0x8b4070866d0562 0x7c02b817b14ba)) (q (w 0xab202bc51b0022 0x85603182710a36 0x1ff4001801f00ae 0x2b5202bc0a903fa) (w 0xc9409f8235051a 0x2a628d8aef01c6 0x2d6406683411001 0x9740cb85871646))) (q (q (w 0x146c577800304de 0x4431280050152 0x21209fc67d003e 0x2163268653054e) (w 0xb1456a8adf063d 0x2bbc0d488e7010a 0x3c2c4ab40858a36 0x160c03183411ca2)) (q (w 0x239c04285871646 0x2a409f88010352 0x44312867d0a36 0x1ff4001801f000a) (w 0x9740cb405780ae 0x21628d8aef04de 0x99c0cb85870355 0x3f4209fc26f04ba))))))) (q (q (q (q (q (q (w 0x154c2b3841908c6 0x33f45b341978a66 0x16ec30781970fe6 0x96c02b860d0a36) (w 0x71a0cbc011000a 0x4fc3fd819704fe 0xc312801f000a 0x20e20cbc01100ae)) (q (w 0x57c7bc41ab967a 0x18fc2e088290fbe 0x3842eb81ab0d3a 0x266c0bd830d14ba) (w 0x183412d87ff049a 0x4fc3fd851b00ae 0x44312801f000a 0x65c10a81970006))) (q (q (w 0x44312801f027e 0x34da09fc003000a 0xd9c05380e50192 0x2d64066847f06ca) (w 0x161c59186d50eee 0x21459287190e3a 0x2bbc001826f04ba 0x2a47ee40858a36)) (q (w 0x7c002813f0cfa 0x2102053c0110c4a 0x8d457e40cd8266 0x73c3298d2b058a) (w 0x22c44ab8ccd100e 0x2f2072c51b0716 0x2cc3ef8ba10b82 0x18c06680e50356)))) (q (q (q (w 0x2bbc04287fb014e 0x19f428d813f0152 0x140088625003e 0x1e4a02bc00300ae) (w 0x21618b899b096e 0x10fa02bc0570ff9 0x22c47258de503aa 0x29e591825d0716)) (q (w 0x20a2054c49d080d 0x18944198187072a 0x7c02b80050022 0x2f677e8cfe8167) (w 0x96c00f87c70bda 0x153c008869b000a 0x2f43e740cd80ae 0x18942f680cd030e))) (q (q (w 0x9bc008869b04b6 0x7c02b854f000a 0x440598253072a 0x14b424f40b380ae) (w 0x1a6c3e18cff185e 0x2cc7ee40bd8a9e 0x7c13780cc8167 0x2cc3ff40cd800a)) (q (w 0x144462b87bc8167 0x9bc00880a7009a 0x7c02b8b23000a 0x1341ca80cc809b) (w 0x2f412986e30042 0x7c1378011010a 0x2cc02b854f000a 0x440b580568043))))) (q (q (q (q (w 0xec3e740218042 0x7c00888dd09c2 0x1cdc5f9403b8a9e 0xcbc19883610772) (w 0x1fa40d4863b15ca 0x1362a7826704ba 0x1a6c02680811001 0x9bc010803b0022)) (q (w 0x1fdc02b8005003e 0x2c2402b8011072a 0x15c2a780110d36 0x2c443fa40059a96) (w 0xc3fd854f0fe6 0x160088057000a 0x1a6c40084890c75 0x443fd801f000a))) (q (q (w 0x1fea002c0570006 0x15c001801102d6 0x400a002c7f9000a 0x172a00fc3350662) (w 0x544682802184ba 0x1360bd85c48077 0x6d202bc3171d59 0x20626e8f2918ee)) (q (w 0x1a5426980eb1de9 0x2ce1d487fe814f 0x220c40183171c3a 0x2f600284dd014e) (w 0x1fd2066c97f1dd1 0x196c3f986a7017a 0x23c420c40bd800a 0xc541878e3281cb)))) (q (q (q (w 0x255426b413397ca 0x2aba09fc3b507d6 0x20c007406b80d6 0x35c35a407980f2) (w 0x1a5c2fa90370d6e 0x14cc150828b065e 0x9b2041c151182e 0x1fcc4018801062e)) (q (w 0x196c3fa87d50ffa 0x1f5205ec005017a 0x65e0028187914e 0x6ae26e82e50ef5) (w 0x6d63f583550fbd 0x4b20eac1970179 0x137417281090086 0x6d40fec005183e))) (q (q (w 0x1f9405e81d50a66 0x1920dac0bd03fa 0x35c40b83b90bb2 0x2ee44008edd134a) (w 0x305c4a2847709f2 0x12f400284b10cfa 0x1432d87f702a2 0x2e2a0eac1b51006)) (q (w 0x7f640181510a66 0x1fd43fe81b503aa 0x2c1c2de8b14836b 0x7560028abb09b6) (w 0x340c26a88df1185 0x136c17281090126 0x136c4fa856a842b 0x1fd410a8045073a)))))) (q (q (q (q (q (w 0x3f8420c81d50a66 0x2f40da8abb0d4e 0x1fca05ec7fd000a 0x8d476e88e30662) (w 0x19ac1b680d30fee 0x331a0dac3171296 0x3c21e81b5133e 0x12c735810307be)) (q (w 0x137479484d318ee 0x11410f41d5800a 0x7543ed87df0fd2 0x1fd43fe80050cb6) (w 0x2ee406b806a842b 0x2d7c27e406b88ca 0x3b7471e8e770b1e 0x20cc4148a83074e))) (q (q (w 0x252c74282350cd6 0x2624428422b82a2 0x1adc06b85e90d6a 0x3a14335822b01ba) (w 0x1ff4312867d02a2 0x1210ac215017a 0x85610a822b8cb6 0x136441a8e1d08ad)) (q (w 0x7ae0f588a08467 0x282407583170466 0x61c0028d0b08b6 0x7ac4134233800a) (w 0x3e4411987dd183e 0x281422d8a0901d6 0x196c0028d0b09b2 0x243a119c005017a)))) (q (q (q (w 0x137446c89fd010e 0x92603d890e846f 0x1f5411bc2370009 0x30c34c42338466) (w 0x3ac0f587f28187 0x2814685845b1412 0x7ae00280bd09b2 0x3d7c1d68e1d0f99)) (q (w 0x1fd418b86e50a56 0x200c3fb80eb09b2 0x282411981eb162a 0x13645028d0b08a6) (w 0x1432d80bd000a 0x24a44ae862283d7 0x20040b483050362 0x263411c82a108ee))) (q (q (w 0xed408c83f484a7 0x9b623b80eb09ae 0x19f413682531141 0x1ff40f5823306be) (w 0x94e3fb88030fe6 0x1a7c34a80a7068d 0x1433e825309b2 0x1e4061425383d6)) (q (w 0x11dc63c8acd0f7e 0x3e2473380eb0ffa 0x94c38d83510466 0x27c77040c383d6) (w 0x31e43df829500f2 0x413c26b800f01d6 0x1c6c1a882331762 0x1ff4061825303d6))))) (q (q (q (q (w 0x42c08787f71006 0xd44170871b05aa 0x8cc08a800504a6 0x39203cc22b03d6) (w 0x1455d84db0a4e 0x224c450407980f2 0x137426980eb0fe6 0x3a12061c00500f2)) (q (w 0x1f5441380e59126 0x20a087c0c300f2 0x20e05a81511312 0x2a8449890510531) (w 0x20e04187f483d7 0x1ac47142338d4e 0x83c0698edd0662 0x3ba47428317046a))) (q (q (w 0x8cc422905302a2 0x8cc07288388467 0x145d187d5021e 0x30e3fe80c300f2) (w 0x834745410f846e 0xcbc1a6893120a2 0x18bc2fa82410d32 0x34541fa42339cee)) (q (w 0x112c7958723182e 0x18bc120860b0e2a 0x11dc2ec8baf1cee 0x3c463c8276846f) (w 0xc142d586230e46 0x17642fa8635046a 0x19f411986990bc2 0xcbc23b82a106be)))) (q (q (q (w 0x1fdc03c859b03d6 0x200c03c80051746 0x43c06187f30faa 0x36b467288e28187) (w 0x30e06187fc821f 0x20c2119c6570009 0x94e41389431f02 0x15e423186351005)) (q (w 0x7d40fb825b0242 0x67c34c85f50b5a 0x94c450898d065e 0x106429184bb0706) (w 0x1ec7b586570056 0x342c1028fa91f6a 0x3ac03c84d91386 0xae00280c31412))) (q (q (w 0xc5c1198e1d0fcd 0x30c26c87eb0fba 0x25c2090c02b000a 0x8cc25d857917c2) (w 0x13645048ba30a56 0xac03c80050186 0x21743af88028057 0x4843fa83170056)) (q (w 0x1a7c34a402b8186 0x2284197802b0243 0x30c50480eb0fe6 0x140c3802b800a) (w 0x61e23083f28187 0x1fd406180e500f1 0xac03c87f10ffa 0x39670e87fe8187)))))))) (q (q (q (q (q (q (q (w 0x195c40181f5862e 0x30c26c87f10fea 0x8ac00280790056 0x1e610a87f48057) (w 0x136c29388f11605 0x7de26d84cf0187 0x404a03cc00500f2 0x1f5456e87bf159a)) (q (w 0xed434e82970aae 0x3ac68c88a0840b 0x1fcc3fb820509ae 0x7dc0158b9b0d3a) (w 0x1e600280790ffa 0x3ac4c6819f0b61 0x81600284dd09a6 0x6d4335833500d5))) (q (q (w 0x54418b8e8506e2 0x8143ea87f50fee 0x10b430686250fe6 0x145d1802b0502) (w 0x3ba203cc0790ffa 0x2632038c7dd00e2 0x1e4115421594da 0x252c107807080f3)) (q (w 0x13f2038c7db1dd2 0x1ac40089a5176a 0xac312867d097a 0x19ac1b8836d046a) (w 0x1f5476e831701a6 0x1143fb8005114e 0x1ae03c8005114e 0x8ce0ff8b2d1ced)))) (q (q (q (w 0xd44170832906f1 0x1fd414b869d1736 0x1ff403c802b00d6 0xac0e5800503ee) (w 0x1ae002865b00f2 0x5ac502852b11d1 0xac035850f09b2 0x1a9c053402b800a)) (q (w 0x1ae00284dd0fe6 0x20d441488090f85 0xcbc1a688a111d6 0x3ac1da806b0102) (w 0x31dc2698103001e 0x3ca4025802b09ba 0xf7c2098825000a 0x3ca408a802b097a))) (q (q (w 0x30c00284dd18ee 0x1f72025c0051e52 0x2a22035c7eb0122 0x115a03cc31702a2) (w 0x20641a88331c42 0x1f7c13181a90385 0x1fda048c7eb0fd2 0x29e0158aa504da)) (q (w 0x3bc42dc865710e9 0x14053885108ee 0x408455e40a78056 0x29b44738be90f4a) (w 0x2a9403781dd01da 0x29c43d88530352 0xa8410d809101ba 0xac00284bd0102))))) (q (q (q (q (w 0x140fb804b0ffa 0x20d431388308097 0x365c0e989668103 0x17d44018627109e) (w 0xed4040898d040a 0x122c26980eb1e52 0x2e8c01584dd0cae 0x21c2048c0050096)) (q (w 0x195c048886d0c4e 0x246015800509ba 0x1ac04180791071 0x2e8c04887f30d4e) (w 0x1ae025802b000a 0x198c3a78ef30735 0x35c56a81a70d52 0x135c07588a1131a))) (q (q (w 0x399477883b50b72 0x40cc3ea806f12d2 0x12c433e8477016a 0xd7c01580050436) (w 0x2443f9806b0fee 0x12e02580051746 0x200a00fc01f00ad 0x22ba025c7fd0096)) (q (w 0x27e2035c8011c42 0x1ffc0bd899d007e 0x25a406e80d70cae 0x1fdc2cd82bb00de) (w 0x14025819700d6 0x140fb88030056 0x1d3c7cb404b8ffa 0x2d9c0ea884280d7)))) (q (q (q (w 0x1fcc16988a1065e 0x137426980eb0056 0x326c1134079800a 0x2e6c1488b0907be) (w 0x31dc32b80790d3a 0xac00284dd1e52 0x6a451a40798096 0xb43f381c3033e)) (q (w 0x12c418b8ee9153e 0x1fa2016c21b000a 0x1f7434e822f1612 0xac03c87db005a) (w 0x16dc4a3402d8096 0x35c232895b0ed2 0x3bc409f8edd01a6 0xc5c0a88ad701ba))) (q (q (w 0x1fd401580050962 0x20a400f883880f3 0x200200fc02b00f2 0x1a7401587f3045e) (w 0x2a8406e85b68107 0x71c3f987ff1142 0xac0418b37065e 0x12c016801f0fee)) (q (w 0x1f5200fc00503ee 0x1400f88a700f2 0x7c0258b110fee 0x8ac3fe800503ee) (w 0xb658d8ad4803f 0x209a025c6db0ead 0x20d418b869b1fd2 0x195c418862712e6)))))) (q (q (q (q (q (w 0x744035407989b2 0x1874774832102f2 0xed426c87f50962 0x22844c6821b1a16) (w 0x1450480eb00f2 0xcbc090802b003e 0x282407580791142 0x196c0158005003e)) (q (w 0x7c28787f7000a 0x37fa035c197000a 0x47c5a2814b08c6 0x1364015806b00de) (w 0x342c1da8a0901d6 0x143c3fb801f000a 0xb4200fc005003e 0xb9408481ab037e))) (q (q (w 0xabc1d589128057 0x14cc5da80bb0f7e 0x137400f85530aaa 0x7c2a787fd000a) (w 0x87c038406b8fea 0x1ac3ee87e5008a 0x7c2a787f30962 0x3f0c0da406b800a)) (q (w 0x4541f280450ffa 0x153c299806b0fea 0xeac488406b803e 0x2446c84dd1d62) (w 0x15542a9800509ba 0x2603587d5003e 0x8dc1188e7717d1 0x273c06385d91d4e)))) (q (q (q (w 0x195c81a889b0ffe 0x334c150835f0cfa 0x29440180b50296 0x30040358d610f7e) (w 0x2429980050fe6 0x7c2aa85530832 0x1c600f854f0ffa 0x19141a981ef06fd)) (q (w 0x10406082570156 0x7c2a787fc80f3 0x29403c81c08107 0x125c34e8297159a) (w 0x20c0048c010f7e 0x1064299806b00e2 0x2600f85550aa6 0x6fc44a8f4f0935))) (q (q (w 0x1374035c2e50212 0x153c00287d5017a 0x6e47a74071803e 0x294128889b139e) (w 0xd4401587d480f3 0x241f2800500e2 0xf940fe87f48057 0x3d3a038c01f0056)) (q (w 0x58c060889b1362 0x1f442318295014a 0x305c6698c010ada 0x15542a984190a66) (w 0x20e1708005003e 0x53c3df8cd300f1 0xb841a880830296 0x154c20c800500e2))))) (q (q (q (q (w 0xac004801f0aaa 0xae00f854f0ffa 0xb940868255183d 0x241f280050faa) (w 0x11945e940718056 0x19ac2b69019046a 0xc5c02289d706e2 0x106420d854f0fea)) (q (w 0xac31285550aa6 0x7c2998c01022a 0x7c2a787fd00e2 0x1a74215837880e3) (w 0x1c41708351052e 0x1432d80090056 0x200c62680b28013 0x106400284dd0fea))) (q (q (w 0x2400f85550aa6 0x1f5455a8d608057 0x196c00f85330056 0x274443b402b800a) (w 0xbec32b84bb061a 0x1fac242851109ba 0x1460b856d0ad6 0x15542a984190a66)) (q (w 0x1c600483e5003e 0xa846528a6110ed 0x2041c18929135e 0x343c32b84bb061a) (w 0x7c2aa85e319a6 0x52c004802b07ca 0x1f5400284dd00e2 0x2954337809a8057)))) (q (q (q (w 0x159c28a86570ffe 0xac401847712d2 0x106420d8533000a 0x2400f85550aa6) (w 0x3932015c0050cb6 0x1e8481087f5062e 0x189420d872d0eca 0x15542a984190056)) (q (w 0x15ac28a856d08ca 0x1c600f85330012 0x343c2198c81139d 0x1e634e815f0976) (w 0x154c20c800509ba 0x15b423183e50aaa 0x7c299856b0a22 0x92c05540818056))) (q (q (w 0x58c05280c10082 0x1c404087bd0536 0x14cc2b6846308f2 0x7c2aa85530832) (w 0x25cc45740718056 0x13743fa8081862e 0x20c02287dc8107 0x14bc7ec80788107)) (q (w 0x154c20c800509ba 0xac1f2801f0aaa 0x153c03880830faa 0x196c002801f0012) (w 0x16dc3ff4071800a 0x2b5c06e80d70cae 0x1e60048071000a 0x14bc0208f5d012d))))))) (q (q (q (q (q (q (w 0x1efc24b829b014a 0x45420c814b156a 0x1e432b80628107 0xac0388c010106) (w 0x15542998005097a 0x241f2801f0aa6 0x2600f854f0ffa 0x143fb84db11e1)) (q (w 0x7c2aa85530832 0x24c24740098012 0x8a468b401f8222 0x15bc402853d0ff2) (w 0x200c0048c1708ee 0x24ec66a8b2c8057 0x1e6004880480e3 0x1ec1fa83b5209d))) (q (q (w 0xac3fb408380a6 0x2aac11484108057 0x24629e856f1d0e 0x29e1728109024d) (w 0x1efa059c0bb0fe6 0x304c05980bd811a 0x2ce0488479097a 0x1efc489809f1ea1)) (q (w 0x236405e80bb024e 0x11e423180b30fea 0x1e401587d50122 0x27e04f87888123) (w 0x15ac23c84650599 0xac31280910ada 0xae3fb8f7d0ff2 0x14f432f824d00e1)))) (q (q (q (w 0x23405340718a6e 0x2ce19b90468123 0x304c3df80910fe5 0x1140a9814b097a) (w 0x24601580790aba 0x158c3f98083014d 0x19a2041c14b0a66 0x29e2428845011a)) (q (w 0x29c3fa82970ef1 0x22d4041856708ee 0x2982041c0790296 0x2bec66080af070a) (w 0xcec19e8e830c6a 0x14dc54686811006 0x29e7a184bd0ac6 0xa5446c809f0189))) (q (q (w 0x11dc2428845011a 0x52c053856708c6 0x3cfa04fc0790106 0x2c9c6f083850ec2) (w 0xcf47a18071049a 0x189425e8563151a 0x55437d8b26814f 0x29c2b38479151a)) (q (w 0x20c03c84bd013e 0x1f54048802b0a36 0xae3fc80e10fee 0x39bc19d85f703d5) (w 0x11dc7e98d668107 0x24ec7a188030cbe 0x27e28d8091864a 0xfd2053c0790fee))))) (q (q (q (q (w 0x22c202fc3ef00be 0x2edc02f40af82f6 0x17e29b85331e86 0x189402f846d00e1) (w 0x1fcc0848079014e 0x1304015851b01b6 0x1894015851b015e 0x1fdc1008079014e)) (q (w 0x1c6048807880bf 0x7146b1803d1319 0x228c77384c116ae 0x2a3c05780db01c6) (w 0x146c038862500f2 0x17e3fb805f0056 0x1c64118a5117f9 0x2cb43aa839b1b39))) (q (q (w 0x38f452887a702f2 0xa8c73b83132042 0x145428e865f03fe 0x29e08487d48123) (w 0x1f82057c0930261 0xf041fc40bd8a36 0x6fc7c540c18772 0xa244e040c385c2)) (q (w 0x1a8417640c593c2 0x3444d40d389c2 0xc4c18d8718801b 0x1002086ca6d01db) (w 0x22c1d28417079e 0xfc1fa41218b7a 0x137c4529004824f 0x7ec5ad8ca6827f)))) (q (q (q (w 0x22e088800f0116 0x6620a9c3d31f45 0x171c11087110112 0x69414381dc82c7) (w 0x2e9c53a88ec82d7 0x348435a41978a6e 0x222467886ce8333 0x3d6c6df41a58a7e)) (q (w 0x37f420841ab8ac2 0x6d607a8b71189e 0x70607a82a10eb1 0x70e0df83b30b61) (w 0x1520e2cde917d1 0x382433a4055829e 0x15da0e3c65f1146 0x17e449541cb8a56))) (q (q (w 0x74e31b8635201a 0x31635180c506f5 0xb5a0eac2e502e9 0x66a0f7c2e5037e) (w 0x185c407419b8d3e 0x1ee080807a83ef 0x28c4cc80410155 0x52418382090446)) (q (w 0x2b643a9900c8083 0x23b429b8ba90182 0x2af2055ca1308ee 0x14dc06041018a2a) (w 0x158465f878c83f7 0x3c6452e41fd8a3a 0x81611e85a88403 0x1c92104c55f187d)))))) (q (q (q (q (q (w 0x2fb210fc2c714d6 0x1f9a110c5350a72 0xcf43cb42238cae 0x21b404181eb1dce) (w 0x88c32b887710f2 0xb22111c9290036 0x29b423086af024e 0x11dc0f5833d0e32)) (q (w 0x2014041c2a10106 0x35c494801b1006 0x49e11189290302 0x49c4388a7d10e5) (w 0x29f411141278446 0x49e09387eb0fda 0x37423b82db0105 0x606401808381ae))) (q (q (w 0x2012111c03f1f2d 0x8520c0c7fd0302 0x1d9210ac7191d16 0x1c7428e85151b62) (w 0x197c1898ea10bb2 0x49c0c087d4844f 0x218400d88c0824f 0x606070892910ae)) (q (w 0xac4a6808310d1 0xac0c0886b07ca 0x20e3fe812707ca 0x1f84001805f0fc5) (w 0xf9409380830fca 0x49e8288e8a8107 0x228409b8a6d0dd9 0x2cbc19d83030a6e)))) (q (q (q (w 0x35c494801b0cce 0x2acc5d341818542 0x12c405588028453 0x2ac01587fa8157) (w 0x365a055c3e51996 0x2012115c24111ce 0x86451740ab8156 0x24a400d80d717d2)) (q (w 0x3bbc38c42198542 0x39bc72982a11fce 0x84447e422f8bee 0x3f9c7378219045e) (w 0x2ac43888730bee 0x284a055c0830542 0x39bc38e871f032e 0x11dc2fb822b1d06))) (q (q (w 0x2ac3f587e50fda 0x9dc62240838106 0x118472b8a61029e 0x240c6c9876501ae) (w 0x1c7c35986cf0e42 0x18da055c7190e3a 0x2a042c78c7904ee 0x1d6c39184771e7e)) (q (w 0xadc00d86230d5a 0x35bc257419781ae 0x61437f85850caa 0x9dc6b78b168433) (w 0x163c2c686370caa 0xfd401e8c79070e 0x8640cb805d14c2 0x38415b801b01ae))))) (q (q (q (q (w 0x11dc05586670546 0x17f429e8682832f 0x38d428e84be8433 0x8640cb853b1c5a) (w 0x65e23b80ab0cce 0x1ae43118a7b0821 0x8ae06b82b70036 0x11dc0cb865f1c8d)) (q (w 0xadc32689a2832f 0x65e23b819712ba 0x197c4648e470d9d 0x240c77988e28463) (w 0xc4c07686cf08c2 0xb6c2ff85fd0cbe 0x8de06b8477032e 0xb6c11b80e90461))) (q (q (w 0x20c4018477032e 0x1d842118f3e832f 0x305c49f88cb0a7a 0x54423b8a57122e) (w 0x65e40281971006 0x8c61e0805d07e9 0x26fc72085370455 0x412405586670546)) (q (w 0x11dc11885f71d06 0x3a43678c7e8157 0x17dc8248e830156 0x232a055c80308ee) (w 0x295c60b90410852 0x2ac40181510bee 0x1ff40418197100a 0x60480140838faa)))) (q (q (q (w 0x17e02f87f88157 0x26e04d80dd142d 0x3bcc5308c2b0a2a 0x25a469e865f00de) (w 0x3a429b809a81d3 0x197c04f8ef31a7a 0x20c0378a6112d2 0x20e3fe8803100a)) (q (w 0x1d5435a822303b5 0x2af433b871d056a 0x98473485128137 0x20e04187d4813f) (w 0x204406b81ab0ff5 0x2476e8c17128a 0x339401640e98106 0x11dc15081eb01ea))) (q (q (w 0x6d2016cabd02a2 0x158461585150a3a 0x3a43fd87f3005a 0xb604180090cfa) (w 0x1fd2074c0090ff5 0x3a402388010fe2 0xb6401802d0106 0x400a0cbc9f51579)) (q (w 0x20b20d5c4772066 0x1fea0d5c1ab017e 0x65c0d582bb017e 0x12c433e8a610706) (w 0x20c00484f30022 0xb601683e500de 0x16c40980d70891 0x377a05fc0dd1dba))))))))) (q (q (q (q (q (q (q (q (w 0x30d420883bf02f2 0x159428e851507ea 0x2fc0378b550ac2 0xb601688028357) (w 0x339438c8ad51ea9 0x3b120dac2a1157a 0x263c0c682170236 0x11dc66283f50a6a)) (q (w 0x243fd8803077a 0x3cc2016c02d0106 0xa8407a8989086a 0x11bc2558d3e8107) (w 0xfd462484cd08ce 0x4744c6823903ca 0x46e07a8dc901ae 0x56a016c02d0ff9))) (q (q (w 0x119c5a2418d96f6 0xb43ea41eb876e 0x177c1328636805b 0x15846df8abd19ca) (w 0x1be40aa81831516 0x11dc15080b5044a 0x1d0426189288307 0x12b407b890b0996)) (q (w 0x2e5c15080b5025e 0x145475e422388ee 0xbd45a588fa8457 0x74c50b87530eea) (w 0xfd400b87690eca 0x3d0480e8214802f 0x197c4d1898901ba 0x118c2998dfe83a7)))) (q (q (q (w 0x197c2ff8e47117e 0x388c0618942846f 0x343c18683290cae 0xf940e988010a56) (w 0x20142ae856909b2 0x14ac25087be8187 0x1a9418b875f09b2 0x396a061c0c30fea)) (q (w 0x362c593803f00b2 0x35c08b898d058e 0xa8432f8f4101ba 0x342a02cc55d100a) (w 0x56c29989bd076a 0x1c7436786fb1112 0x30ec30f41d38aba 0x65c53e83830b56))) (q (q (w 0x268c11b81d30626 0x30c02c814b0cbe 0x16640284d90aba 0x228c28884a11a9d) (w 0xd7c18b86a5100a 0x16606184d900b2 0x1c7c69e83ff117d 0x228c3aa82f50c52)) (q (w 0x2fd44a58b4f059e 0x197c4d1831706d2 0x3df402c87fa8187 0x69c3ec4059805a) (w 0x45c4c682c71b82 0x65e15080dd01ae 0x21d41da845f1d3d 0xe0c32b895b0916))))) (q (q (q (q (w 0x35c04d85110976 0x12c403783e501ba 0x1bc32f809f1346 0x16401684d90c4e) (w 0x1663fd8f7d100a 0x27e2d290390b4d 0x1ad41e089091f2d 0x38406e80d7023a)) (q (w 0x17dc72c871d0eaa 0x3e4c03283f4834f 0x3a3c50988ab0182 0x17dc2f585d90cbe) (w 0x47a032c0d701c2 0x3e541e083eb1502 0x3ccc18986cf2092 0x35c061822f00ca))) (q (q (w 0x284c63f80e101ba 0x69a061c65f1346 0x30c32f89a31306 0x11ec1e0818c834f) (w 0xc4c36790491f2a 0x37406b80651e66 0x268c06181a7045e 0x201463f8a130cbe)) (q (w 0x16602c802d0aba 0x162006c00d012d 0x124402405981d2 0xfca032c05907ca) (w 0x25e50b87690f6e 0x29bc0d280f32039 0x25a061c65f1346 0x20a074c0031de6)))) (q (q (q (w 0x119c1fa40838236 0xc7de8dad076e 0x11bc2ef80fe8237 0xc07480970cc6) (w 0x1e02074c1eb00de 0x1984290811b08c2 0x17644f683870d86 0x3fe18b8003180a)) (q (w 0x2f741008eb51b59 0xc2c185d916ea 0x31947cb411b877a 0x20c14f87f2831b) (w 0x1ffa041c67d0aba 0x20c32b87f501fe 0x44016855d01ae 0x21d2041c05900ca))) (q (q (w 0x1f3c51d89f71ba2 0x9143df40ff80de 0x3fe04183e501fe 0x12ac79988110991) (w 0x26e41868a5501d2 0x37433e84bd05e2 0x69e0b7869f01ae 0x14a40528c5b0019)) (q (w 0xd446c2865918be 0x5bc40081a7161e 0x20c1f2869f01fe 0xb402c80650022) (w 0x1954619876c801b 0x19842558f330992 0x374415a82b301d2 0x35c06e806f1c02)))))) (q (q (q (q (q (w 0x19f4041800d159e 0x36b2006c05900ca 0x3ccc4bb85f912a6 0x225c50789b71d8a) (w 0x632008c3bd0006 0xc4c08740658232 0x12ac2fc85fb12a6 0x26dc76280110ca6)) (q (w 0x461de8003141e 0x4406e811b00c9 0xb41de80030aba 0x36401800d00b2) (w 0x1b3c44488d71191 0x56c23883f08023 0x1ea4810402d92c6 0x647d08c4f157a))) (q (q (w 0xacc0d18cd08033 0x150470081dd056a 0x35c0378cf10f92 0x24643d340598cbe) (w 0x20e73b90210852 0x64037809b0022 0x16432f80d701ba 0x38f46c188908137)) (q (w 0x26c0bd85b71f7a 0x3740378059094a 0x3394342405981ae 0x36b404b8653157a) (w 0x104406e898f1daa 0xb646f78ab30ed2 0x1f5204bcd29077a 0x1e43fd400d801a)))) (q (q (q (w 0x20b400488368137 0x7cc78f8022814b 0x10b414b82e10a16 0x1aaa011c7f5037e) (w 0x37457640e9837e 0x5ec06b899d00de 0x46606e889081ff 0x35f208dc6530e61)) (q (w 0x2d245bb86070a6e 0x1eb20b7c65f1dba 0x3b9c0b78989086a 0x2dda0c6c65f1e82) (w 0x2acc1fa8ba71f26 0x8543da811d007e 0x263419d8b270e3e 0x63408b80dd1142))) (q (q (w 0x1ff432f8f411dce 0x1b4a0d1c00d0c4a 0x179c71141a78e6a 0x2ea45bb41d38636) (w 0x68c3f941eb8f5e 0x200401187fa8347 0x340d187fd0426 0x6360cb818c8047)) (q (w 0x5ec6bf8e3d0021 0x1fca0cbc06f094a 0x8c0068625031a 0xd0c0ee418d8ffa) (w 0x2420d1c65f0f92 0x84c0088abd064a 0x7ce03781a3094a 0x65c117c88d10d9))))) (q (q (q (q (w 0x1ff20cbc62503e6 0x3431282bb03e6 0x3862011c023031a 0x1fd4350818d8ad2) (w 0x415c0f9cf7d0aba 0x1fcc3fd800d0046 0x9162c887f4846f 0x92e11b8023001a)) (q (w 0xed476781870e31 0x195c1c185310ffe 0x3dfc19980d70976 0x197c40084d9085a) (w 0xc5c4518511059e 0x92c3fd80e10ff2 0x92e011800d046e 0x8c00681f30ff5))) (q (q (w 0x37441b280fe8047 0x228c214833317fa 0x8c18b8bf51efe 0x12940d182370576) (w 0x34312824b00de 0x17401640238cbe 0x7942a082ab0df6 0x46459386b51dda)) (q (w 0x37406b8a6f131a 0x3b9c07a8dc91e82 0x18943f9865f129a 0x5d2016c023001a) (w 0x1763fe88010a76 0x20fc405842d0d55 0x17207fc2bb1086 0x3401180ff05c2)))) (q (q (q (w 0x382455e405d805a 0x91402e40ff9cee 0x65a016c00d005a 0x16202ec6250032) (w 0xb402e855d0006 0xb600686250046 0x71a02cc2130ff9 0x45c3298a6f1b6a)) (q (w 0x246474b866b0602 0xc5c45184291efe 0x1642ae865f17ea 0x8e011802d01c2) (w 0xb642380091079 0x21ca02ec0230135 0x201208cc8630012 0x64c3f941978046))) (q (q (w 0x10b40cb860d0b5e 0x64e02e800d1002 0x1ffa0cbc17b0b7d 0x2af40cb87f50f76) (w 0x1bc05f81ab029e 0xf9440088050ffa 0x8c02e8019097a 0x65e00681930c4a)) (q (w 0x1a6c3fa834719dd 0x640cb8801100a 0x64c011800d0c4a 0x54405f419780ba) (w 0x8601089a8817f 0x46e0bd811b14a1 0x1ffc29580fb1e5d 0x46c0a58805000a))))))) (q (q (q (q (q (q (w 0x200405f87fd0042 0xc5c00c80dd01ae 0x12f40c9806f032e 0x18941f2802300ba) (w 0xc4c0c04019801a 0x8e1508e328043 0x8477382a11fce 0x10a430084fe80bb)) (q (w 0x39dc55e8e6f0c42 0x17407080230626 0x2fe1508fe71dce 0x1ad444483c10451) (w 0x280a07dc71d0d9e 0x46e2368edd12c6 0x232445f81fb1f29 0x60632f811b0c06))) (q (q (w 0x2af428a81a70465 0x64e1518e3d1cee 0x3043b48a17030d 0x39040e98cd50a2a) (w 0x46c06b80dd01c2 0x6040c980fb0cbe 0x35c06e80e11c82 0x6405f865f0236)) (q (w 0x2fe3fe800d0c4a 0x2cbc21485051d91 0x39dc55e833b0c42 0x37406b8be90626) (w 0x15741508fe71dce 0x6342c8882a8183 0x1fec35080c101c2 0x6400680bf0aba)))) (q (q (q (w 0x3e5a05fc09b0fea 0x1ad423083c10656 0x3e5a060c7190eaa 0x1d5435a80fb8782) (w 0xc0c28281368237 0x1c541518b310cce 0xdac13d87230dd6 0xe1c3dc84808303)) (q (w 0xf0411883f31f2e 0x61e3aa87770d6a 0x260c5a780c10e39 0x6040c38e968183) (w 0x260c060814d023a 0x35c06e831701c2 0x136468640c18426 0x11418387f9029b))) (q (q (w 0x1fec0a5835f07ca 0x384060820d0cd6 0x2fc18b88a30a22 0x26c00686250032) (w 0x225c3008ebe808b 0x34a429d89d9160a 0x2fe00180971bde 0x3e542558bdb1431)) (q (w 0x16846248897136e 0x34a41de80f51b92 0x112c1028a188183 0x283c4db864f0956) (w 0x60669483bd112e 0x3cc03284350a05 0x2fc06e80c10302 0x11400183bd0c4a))))) (q (q (q (q (w 0x46a022c019001a 0x1bc534871d133a 0x2fe06b80dd01c2 0x1e9c354875501f5) (w 0x2af452890210f42 0x189405f82a30626 0x5ac06b80dd01c2 0x168c59540c180de)) (q (w 0x1d5c3a1864d1f2e 0x8446278435056e 0x380469081db0efa 0x3040ff81731e4a) (w 0x5ac7ef80dd01c2 0x233c09b40c180de 0xc0c30085050a86 0xccc3338e5913ae))) (q (q (w 0x3ee18782a31662 0x2fc0b982671c01 0x1bc0b580c101f6 0x64006809b01ae) (w 0x14ec04b40bf808a 0x316420e88e10006 0x25e1de8b451a82 0x60406e861b00c9)) (q (w 0x2d146a0841d012e 0x2fc1de8c590006 0x343128019008a 0xe1c2ba400d8faa) (w 0x197c3d983f71a7a 0x40ec642401988f2 0x4c1f84045862a 0x2fc469e8f93003a)))) (q (q (q (w 0x2cbc4d38b770e32 0x262a009c65f1e82 0xb1a032c65f1b06 0xa8419d8e3d125a) (w 0x414405988f8812f 0xc5c19b8c8d1252 0x2fe0858f208167 0x35f2060c5831399)) (q (w 0xef455982d9057e 0x112c44040fb9bde 0x19243258d351a5e 0x3dc672830102fe) (w 0xc6c1508ea91252 0xaf45218a7681ef 0x3aa4774801b197a 0x46e18b80030542))) (q (q (w 0x283c4bb841f0411 0x4de00183bd112e 0x8b40bfc2091585 0xc1de88f915ce) (w 0xfba0c0c1370192 0x61e236851d1b32 0x63632f901b125d 0x1de18b800300ed)) (q (w 0xa8407b8ec50601 0x1b400c40f7877a 0x1bdc3d6816f02aa 0x38f454787150e3a) (w 0xd0c49b401982f6 0x2af20b7c65f0f92 0x1bdc7b340918122 0x362454e871516aa)))))) (q (q (q (q (q (w 0x3b6c29d8cf50122 0x10a403241978006 0x388c45182cf0666 0x24438e4065889a) (w 0x238a048c0031db6 0x2bc4119806d02d6 0x38f434241a39566 0x1d9404881a302f6)) (q (w 0xc6f782d91566 0x1b45784091877a 0x24406084a5031a 0xc6f782d91566) (w 0x29d431b4091877a 0x68e32885948183 0x49e19b81271279 0x69e43c800910c9))) (q (q (w 0xfa44718ba71031 0x67c2998baa8357 0x79619b893d19da 0x14ec0a88cbf0b91) (w 0x4ce150813283e7 0x24a410783310045 0x544099837106da 0x24ea011c2a117ca)) (q (w 0x2224481829d0f16 0x3eec5d741339192 0x9dc38f86570ffe 0x1c5439180f100aa) (w 0x197c7a080211dce 0x200445b87fa83f7 0x26340cf81fb1006 0x84773821501e2)))) (q (q (q (w 0x3743fb865f1e82 0x7ee07087f9001a 0x136c5b486b10809 0x1fdc40087fb0fe6) (w 0x3840fd87f9001a 0x29f46338e3c83f7 0x30c75186cf0ed2 0x197c7e689a30432)) (q (w 0x3b6c29d888901ba 0x34f461189248187 0x40419f41ff8a76 0x3f3406181ff1242) (w 0x14ec76d8cf51112 0x84c32f81fb129a 0x212c00488548187 0x2b5482882148203))) (q (q (w 0x816061809a83f7 0x271c08f85610369 0x263411c8d8b1d12 0x372407a80dd01ae) (w 0xe43fa42098542 0x20041048039900a 0x2182104c0c3040a 0x11c784420d800a)) (q (w 0xc5c06e833101ae 0x83e0a8866b1d0a 0x11c0f3c1e71005 0x1fdc40088050fe6) (w 0x30c1028209041e 0x17404d4047801a 0x30e1e18c6880bb 0x158c01e8035023d))))) (q (q (q (q (w 0x38f436790491f2a 0x176438386af030a 0x3a3c2f58ba71752 0x17dc63f89bf1346) (w 0x179410040358cbe 0x1c7c17389030822 0x160c2a2809f0d9e 0x27e32f8e411062)) (q (w 0x2724085813b1605 0x136c09088f1001e 0x4863fa89e30ff6 0x27c55e851d0325) (w 0x195c090883103a6 0x37406b80351006 0x1fdc32f8e4100ba 0x3df4258800d008e))) (q (q (w 0x29cc0c940358136 0x30c0d385830bb2 0x35c28e81710bae 0x83455e8e3d1cee) (w 0x8d410981011506 0x3a14682866b0046 0xd418b815101c2 0x228a01ac047001a)) (q (w 0x1abc20880ed0a2a 0x32fc7e680dd189e 0x27647208edb0a76 0x14746ee405d8cbe) (w 0x141c65f8134813f 0x30e29a84ab0cc2 0x27c061867f0181 0x1acc378872104ee)))) (q (q (q (w 0x1caa060c71f0e3a 0x3b5408f83c70c9e 0x37473a8c33189e 0x7f426640c381ae) (w 0x1e32080ca6b0ac2 0x1f5c4db8c4f1d2a 0x45c53580d701ba 0xc6c33d41218186)) (q (w 0x4842fd80c10cfe 0x45c5358101157a 0x26d406e80c3029e 0x15b2060c047006a) (w 0x3f52061c5391a82 0x30cc02a412197d6 0x3a9202ac0dd189e 0x2ecc02a813b813e))) (q (q (w 0x193c395811e80ab 0x1e346278ed51866 0x37428e8515013e 0x22ba0b8c0c301ae) (w 0x15bc29a8af70e5e 0x30c02a81710ad6 0x156001805d041a 0x2fe410085e50f19)) (q (w 0x2af406b80dd115e 0x64e4c28cd48187 0x22bc2c181210185 0x45c53581010326) (w 0x17410680dd00aa 0xd400680c10006 0x5440b84055808e 0x8c11a8a83157a)))))))) (q (q (q (q (q (w 0x5447428d050cd6 0xd402e8055062e 0x1cdc3fc4023808e 0x11e01787fa806b) (w 0x8c00687f70ffa 0x143c117405581c2 0x215414f88288183 0x66c40240c39072)) (q (w 0x20a2080c7f50ad2 0x1fca090c839000e 0x69e3fa8171800e 0x1a0417741fd8ffa) (w 0x3c32102cdc9132e 0x62c25d853307fa 0xb84295865702ea 0x13942b488010fe6))) (q (q (w 0x81402487f90fea 0x15406e80e10ffa 0x3a4c38342058046 0x24a433a81850bbe) (w 0x13ec32589a30382 0x362c0b481b5065a 0x372407a898d0472 0xe440041858542)) (q (w 0x3740708205030a 0xe6011805501ae 0x52c3fe8d690fed 0x3a2c2998033023e) (w 0xcf43fc8997131a 0x372407a8ee70676 0x56a0c2c0dd01c2 0x1bf404e8279016e)))) (q (q (q (w 0x1e0c3c386cb0e4e 0x3fc21484410a42 0xc040e081fb0cea 0x47c27d864b099a) (w 0xdc0da832d007e 0x263411c8d8b0066 0xa846e480f5030a 0x35c01c880303fa)) (q (w 0x8c00680e101ba 0x3740e2403380aa 0x16846d08ee70676 0xde32f82a11b92) (w 0x17dc74787d707f1 0x7f416c865f1722 0x102c07f4037806e 0x1d0c3c383450a42))) (q (q (w 0x7840708435189e 0x26340d881af036a 0x372407a85a101ba 0x40406140398542) (w 0x1894001820d0ffa 0x170a01fc0370072 0x20bc1a3856902b2 0x200c0d3883f10e6)) (q (w 0xcc01b8039007e 0xce011800d00aa 0x1c41b81670335 0x131c07983ca806f) (w 0x103c29f84ab14de 0xe407085208073 0xda42ef87610f0a 0xfe18b88a31c46))))) (q (q (q (w 0x12ec3ff83831809 0x834272852b0746 0xfc3fe87f70006 0x14ac1d187fe807f) (w 0x1fdc2728e1d00ab 0xc82a820d0ffa 0x3a5a01fc317007e 0x1ffc7bf89191d9e)) (q (w 0x228c71184290cbe 0x228c28883a3062e 0xc3fc809d862e 0x201205bc0590fee) (w 0x30e3f9880103ce 0x200c6e4832f01dd 0x1fdc0618801100a 0xcc01f80b70ffa))) (w 0x78205bc00d0046 0x1ffc0e385830346 0xe8c25d8383062e 0x61c51109ca)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,2089172),(3,1013416031312281672),(4,2089175),(6,10201145397),(8,314470623664859852743631028268),(9,4081352191751641187433639924476710785204527148),(11,153824745484334778713953667798286746558517),(12,1416249783556780859729228779376367945950502936),(15,72845750584600684364242984),(16,4685909876325365489689),(17,684600473231360025),(19,100609676443681),(21,7933054824773782511656),(22,105561572687936),(23,123709488177236),(25,684582331289501721),(26,7821838364903041515564),(27,557137400394775984344230592566),(28,98532140231004195574579225),(29,277327888461077072125037453337),(31,34155696570828180781703193),(32,544756489029110619140151935029),(33,118761685328007),(34,571992890495377453),(35,123708547711060),(36,900789752046477365),(37,2662677),(38,250090185171618751255503347753),(39,631419243951199351076136869928),(40,38386936975519726260879436),(42,123709353959524),(43,292768064330965033),(44,1008876139881865241),(45,391835709717291015),(46,4685936918815998124057),(47,968390481539768373),(49,8412152194057900466201),(50,314470623664963443782136070188),(53,8523368657783107035176),(56,2271899769509355743586738420170793),(57,302091223198313650391756423212),(58,9372026980913873535142),(59,38387195234437058347409461),(60,1761406),(61,824242854582886440),(63,110510717607976),(64,972894621862895657),(65,2576143347250213226017295218057241),(66,454910295971110953),(67,84121834528808),(69,4888617852787141672361697098121256),(70,84122371432488),(72,38387527307355582510833705),(73,110511187370024),(74,7379346223155702169641),(75,4685851329530209673240),(76,67077122334797),(77,1032278),(78,37388858032386619682283693754747887641),(79,224306882388046),(80,34155733464305881229557785),(82,100064014549046),(83,118209782145048),(84,72846340961481333920702609),(85,314466088643469260546661228569),(87,7969898764533436194856),(88,1967616586453945731687391428812817),(89,4685860340027999297560),(90,62128917127173),(91,5608269613402008387609),(92,68010047270111171421732997),(93,10805780496),(94,954846690396577816),(95,7932969247590541787283),(96,64987622022540225535189017),(97,306289525001311188739499501174596791967797),(98,5152326318253348458624136374386728),(101,4685887361076544569390),(102,3099345772447535636504),(103,155037179535383),(105,1085491219684401305),(106,12550586515),(114,1026939476591386684),(116,70126220757639103253241896),(118,217707396374574),(123,31133049917338539635613720),(125,4685936913317500477484),(131,1013428675763445896),(134,18438148129687273660932100),(135,1947334176547951975436590399242286),(136,132506789158952),(137,963870386218524806),(140,123153758814294),(141,255041944922882353791269961752),(144,8301935614672255844406),(145,968374536943902772),(146,569517405213601089508321861672),(147,2576118579078961000194774382510120),(151,215426956307248636475016888324),(153,4685981954810594148396),(155,31133529640788440669192214),(156,633902376256405123707021033512),(157,15052980061144839979040),(158,12952436760),(159,1013428127350202518),(160,972861642219069573),(161,8117261030893900242997),(162,2069055868850246566422063412977688),(166,8302025743299115548813),(169,70126220946839223790018693),(171,9371972926721147764796),(177,42207877496407196061632697702633873449),(178,1460464725499939339041032682676230),(180,38085332736920228326711342),(181,572013780679335944),(183,572012681570410537),(184,1013416026547224630),(186,69822255308792517060386856),(190,26391030841349),(191,17115838926879635387460537065482534963),(192,1148624506789749673891048576603679926046097414),(193,1260130955041338176913475651112830322841231384),(195,436891499952128060),(196,95118829191208),(197,4685801179857093708947682840977448),(198,4685909891719534911533),(199,90718635196456),(200,7969898769482849132584),(201,6174449709),(202,1040449723704746024),(203,172882053656823694498536790402594544885784),(204,122407539449927765715992580),(205,9408852904619508506784),(206,1026924629963341877),(210,38386752472034247281393708),(213,1416229364620416470272166362690491355026948113),(214,158475065629483205501621837831),(217,418877101442629640),(219,222855504012178968679329153063),(220,100617059360808),(221,127005338427432),(222,968374534258720808),(223,127005875298344),(224,311987186397950438711348264985),(225,1071983720276615208),(227,4685905389770114711612),(228,69521425955105633276846121),(229,9408924968812025651401),(230,864792845494951977),(233,69825766793261),(234,69822218280196380820168744),(236,21103462054624055964331078158848983064),(241,140200484135007),(242,574474001627490926632710365237),(244,8892371076208741384232),(245,980486899010303955421402611788),(246,132506654728232),(247,1040432129505411112),(248,6789149491433337847845),(249,38386973832963681216176153),(250,8412688192236639756341),(251,9408884439712907468966),(252,8560118009300832550952),(255,572010484829118489),(256,59380406648885),(257,220455974060076),(259,119989651124386389173518340),(261,132503634845736),(262,14228111444),(267,14610330266468010762272),(269,30240126902313),(270,8188035117),(271,1967609156697905367639404285624342),(272,2555860939762476932879918140325961),(273,171521090241202606033428980513644002746392),(274,982955222011103912747275059204),(275,314470925859569888690409160748),(277,508960090314432585),(281,33853612703391211319681077),(285,30239925592079),(287,123709353992393),(288,61026586763311),(291,1013420430030217256),(292,7969862735735947411496),(295,1153027619828457617),(298,9408924972107942797352),(308,1783457341564592145),(314,968378385771470900),(318,9445746381771073060904),(321,8523364150336397279385),(322,72846082535912671599255712),(331,132504104607784),(334,4685981962510329921594),(348,103366442385460),(351,38387490413867435091746860),(359,69823350931503),(364,69825901289551),(366,101717106917416),(367,101717107744820),(370,101717107744808),(371,38387490413872933992087596),(372,215419098289421144135301373970),(373,101715093651496),(380,9482639881464035418294),(389,508950193501446151),(401,12685107252),(403,12953559092),(405,463926289104052231),(419,106115690905654),(420,106115287646248),(423,38387527302854182846308396),(430,1144019321397625006),(442,534850852578089377426034827287),(452,67074571878445),(456,7969952765943562543145),(457,224855832338438),(459,14647093138680357363716),(463,628946084029577262529404018841),(464,9445818439365111021713),(472,8117540287063394943108),(473,128108608659496),(482,10268180532),(490,972895730502123655),(491,72846304040972138493051015),(509,1013420429359128616),(513,1148519072331563174),(516,3800322043399268081672),(518,8301994206005082398760),(520,224306412503116),(534,132506789404712),(536,689131016531525672),(540,69825767161901),(550,4685977453959947206716),(551,572019281861713973),(552,128108608430120),(554,846777893941313576),(555,117110202990646),(556,69823399006939383589814312),(577,123709689569481),(579,65289632116567778698338437),(586,2398355982997856133142),(589,8523368657783106977924),(593,2028481147030024328554839219175448),(594,571986292754423816),(631,88859848194340626935234600),(632,14905541204447678767136),(634,454914145067212853),(644,1144037465621504206),(645,72846340790326953545629736),(647,123709488275657),(676,105559827841088),(677,77380661308244186030014624),(680,141303418986622),(692,12953329760),(696,1148550409083887656),(697,378348000042336260),(702,77380661380308377942892584),(734,972894631326457989),(735,277329096538314923719679672328),(742,38387527302859678928003094),(746,255046176864227267148081414148),(753,972895729965523097),(757,69826572566636),(782,7969952762092855926825),(784,571990141984759834),(787,7969952768692341612585),(813,1744948),(814,15302557749),(821,35737685041184),(834,38387195256956705952972844),(837,65289927183388373549121576),(852,213856219611140),(854,216055242866692),(855,218254266122244),(857,213858904293420),(858,222652312633348),(859,1819489987813892140),(860,224851335888900),(865,59379802447925),(866,572019282331312175),(867,51683154108442),(871,2361467000100808409132),(878,56631425687559),(880,1416249785051858071799064795492179242675150872),(883,3350807),(888,3318043),(889,3350811),(893,3318049),(894,3350817),(903,486444289455726633),(906,216057927548972),(908,217707194990636),(910,222105241501740),(911,224854020571180),(921,216060075294796),(923,3431477246563149266988),(924,53881573171255),(926,7121271971551084273725),(928,38083524775852071021019158),(942,3252551),(944,3318087),(946,222657145061452),(947,77379554359468629978980392),(949,218259904036963),(951,77380144799408472895103136),(958,59380540940324),(969,454900949786730537),(973,8892371098750474723463),(974,959377234770149510),(975,8892362091551219982469),(977,508962288129548305),(984,32946549349750620708782124),(985,436889300727111688),(1004,314455812589526081664652034054),(1015,534850852578089381280299008053),(1016,1148544911525994536),(1027,436889300593090577),(1030,1044962119425335471),(1034,132506654990537),(1037,38386715538020300755558444),(1091,12685000756),(1092,8523595838),(1098,7969822186296669413416),(1099,463922444504735766),(1100,1040455223679312073),(1103,572013232131637303),(1104,34088551882774),(1105,8523579452),(1107,999917329071923353),(1108,633902378027459203914215727257),(1109,3542202753600629358668),(1110,106113677860960),(1111,1744996),(1113,8006751703236677795904),(1114,833201119059836952),(1116,1148524020133732502),(1118,8523368657784315240580),(1119,8523726942),(1121,968384434159108228),(1122,495452588557656105),(1123,68009936535594184767217704),(1124,8523726910),(1126,418874352394715142),(1128,10805780544),(1129,7969822186296669438016),(1131,33854018585813373099032620),(1132,106115288473640),(1133,101715093749800),(1137,3320765255823988736044),(1138,1013427027100229785),(1139,56628540219439),(1140,9408924968811891458255),(1143,1040435979876753448),(1145,571992890495336480),(1148,378322711275036678),(1151,88520954478656),(1152,10805780576),(1153,69825498669118),(1154,42540448193913558160839751870822162472),(1155,508962286787223593),(1158,224854490456110),(1162,100615582834820),(1164,1002769818758124531896023425049),(1165,571992890495352870),(1166,1736791),(1168,33854018585810625662386222),(1169,900803498021822473),(1171,2292182183344911842926694295027718),(1172,32989040255012),(1176,34088551882790),(1177,2555863417153749595076360365522985),(1178,463926291520200745),(1180,571992889958408224),(1181,8523710556),(1182,571992890495377446),(1185,1080989267109191734),(1188,9408924972660719100111),(1191,67077793128493),(1195,454914145604223049),(1196,1080989268317151304),(1197,328801260268757017),(1200,8412616117598292582454),(1201,8187912261),(1205,85233956170207278378991634),(1206,508960089106333764),(1208,1026935627428962436),(1209,7969952762092520382505),(1210,846777894210412596),(1216,1040457421293019176),(1222,30240126844950),(1224,47832446869511),(1226,454892702174330888),(1229,454914143926263849),(1232,9371810785587945980051),(1233,67077793030189),(1237,436884902009708561),(1238,15301746797),(1242,508963389251969103),(1243,495452589698629654),(1248,106115691372716),(1249,1040455223477985487),(1251,423386197420032007),(1252,972895730301067411),(1254,55531914305581),(1255,12953559214),(1257,9445746381770670342318),(1258,6788910781414049914932),(1261,55617339782617703767531593),(1266,77380661380305078804144288),(1270,67077793423420),(1272,12818833502),(1273,62129185521700),(1279,463926292795432998),(1286,77379554359467530467352616),(1293,62129185456164),(1296,255041340054112651657076809753),(1310,72846304040972138493558920),(1312,8855337954475728314409),(1313,47832917008403),(1320,454896551270432809),(1322,508962287257034793),(1333,53332421566486),(1334,1787959290313760772),(1335,69825095983126),(1336,378315564046663684),(1338,1837530776884428881),(1339,25389656068923175989297158),(1342,69826572492860),(1347,51682885427219),(1351,571987392802971689),(1352,5704917069),(1354,391843407506776071),(1357,15089819488502061203481),(1359,454896551404675113),(1360,34088551653395),(1362,463901001746030614),(1365,572010485097603104),(1369,69824156344390),(1371,1026877343580725289),(1374,6174498869),(1375,69822679752751),(1376,15089684372816524361732),(1385,119988027666791615414214681),(1386,4648867771589467684908),(1391,4648867771589669011500),(1393,125357748953229),(1396,594278925824170941534547869856),(1401,240187571588602907677344235552),(1403,33853243727977340482420752),(1404,279253416017141785),(1406,33852284393686771224117264),(1407,59380406231045),(1408,1040453574210543817),(1414,2576135916889377861236767328682028),(1417,4685936903971114770473),(1423,247725470450524196),(1424,55531578957860),(1425,6778691661),(1426,6174548027),(1427,1819524072674353205),(1431,69825297080375),(1432,69825297129531),(1441,28412966872745219692101636),(1447,69823350923296),(1449,4685981958111276490793),(1457,2751774725),(1461,391858250309730311),(1465,972895723387936791),(1467,110621398517234025747955790),(1468,572024229395554366),(1470,9445818460806795624557),(1472,53332622876704),(1474,1148550411634417830),(1476,572010484225024017),(1491,1824027674583752780),(1492,1783495277937418316),(1495,62129185620016),(1498,436900845800923153),(1502,35737148137504),(1504,72846304000439192561197189),(1506,549710667369639997507639894057),(1508,7969822202789545181316),(1510,508962287793905705),(1515,117661972742198),(1518,55531914502217),(1522,463906499438460975),(1523,463924641380319239),(1528,1787976884513071108),(1530,67077457584181),(1544,69521536635570077278847113),(1546,999917878961954969),(1549,508966138030718993),(1555,972878685320454279),(1558,58337607600936671668854878),(1560,572019281391935567),(1568,53332421566496),(1571,69826572566629),(1573,6788856736019498213428),(1576,549493036112338997),(1590,118761685901462),(1591,436884902143926289),(1593,572010484829003831),(1601,972865490711134217),(1605,571992890495352854),(1606,571992890495377430),(1608,35737685082148),(1612,1085494518890586238),(1617,544758907139044811023771181192),(1619,72846340934460285912645768),(1624,139653010940109),(1628,423386197419933718),(1631,51682885181459),(1632,38386715538020300621275180),(1641,14832804046),(1642,67076383744045),(1643,7859218300091178885256),(1644,8781695141207252517064),(1646,571992890830880815),(1653,62129185718308),(1658,69826371133527),(1659,1040449724912951449),(1667,1040449724912705683),(1668,67076719550524),(1672,9445818439364641030297),(1673,490936345016475656),(1675,1837521980522930254),(1678,463926290647785513),(1688,495452590638293065),(1691,2287643987311497232388),(1692,1085491219550249153),(1694,8523472967),(1698,47832447107091),(1706,7969961814928219381907),(1710,139652338819167),(1716,8892344075504248758432),(1721,123709488226505),(1728,463918595274096659),(1729,38386900045993434027507756),(1731,53332622811168),(1732,29319919442335276604948512),(1734,117662039179350),(1738,17531416839961858464342022),(1749,8191327264454791602311),(1750,3542193746401240399948),(1752,572024230469533775),(1755,117661972824128),(1759,1783478785128718412),(1763,990909029500002437),(1764,391847256133115929),(1765,69825498636350),(1766,963883583378350217),(1768,454892702644117512),(1772,463904850171043881),(1777,508929300431577105),(1780,549493036447866899),(1781,118209782169747),(1783,572013783632502857),(1789,454899300049502253),(1797,25993934493259411985842180),(1800,571986292754423846),(1802,7248502869),(1806,972894625084514364),(1808,508963389520125993),(1809,8523710524),(1810,532374972499518620730500759605),(1811,572019281995767863),(1813,572010485164728400),(1821,15052948532648913477649),(1822,3959857188),(1824,572024229798355023),(1829,55531444805705),(1834,463926292795170823),(1841,67077457748045),(1847,69826370822199),(1848,7248535643),(1849,62128111853641),(1851,7248240693),(1852,123709353918617),(1861,30829748429675369062522886),(1862,9445746396066402181280),(1867,1819524072808636460),(1868,222656809082886),(1869,990910679572619397),(1871,9372026980913873797318),(1872,69826572492892),(1873,38386863166017186210226220),(1876,56630687752199),(1880,972883634733392022),(1883,319781964573900807),(1884,98531217785703672605704233),(1889,88859811125191751070040070),(1890,67625804152854),(1892,4685905389770248912958),(1893,69826572312624),(1895,67076987822125),(1896,4685756755037546512428),(1900,52232909922372),(1901,69825498636335),(1902,53331481927712),(1903,7637744768020833730696),(1905,69824827506767),(1907,69822679785517),(1908,35737819324452),(1909,69824290562056),(1916,6107603004),(1917,53332421566544),(1921,1148541615004565708),(1922,3726490030008644608022),(1928,1013430327178879126),(1930,53332018831392),(1933,5152326320672601464858069680054278),(1937,3221561349),(1942,999917328266616985),(1947,968384431541919879),(1949,572024230267854903),(1952,572024226576769071),(1954,1040450275608043655),(1958,7969862735186661417110),(1959,968375087236694163),(1964,72846082639509208333557920),(1972,4685909879623900274705),(1973,1013427027905290373),(1979,1753300),(1982,14227513369),(1983,572013232131653685),(1985,29319845731931171823517728),(1986,4685968447310448222249),(1993,8523489359),(1994,56629546967087),(1995,97926681115942210632744964),(1996,7969898751338826875013),(1997,17531453764976303055118361),(2006,55531042086985),(2011,436895898468360217),(2012,4169450601101000327247),(2014,55530505183240),(2022,67076719624269),(2030,1876020),(2033,2576143351783574328584661903982636),(2034,38386973864502624180953141),(2044,106115288719412),(2048,139652204838999),(2059,436896997912944672),(2063,65289410679070554162667671),(2073,4169324478868675223593),(2083,387356301359243317),(2088,34088551882759),(2091,572013232131596341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2700077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x222408b866b1d2d 0x71c48c853f14de 0x228c711842905b2 0x3c0a077c003062e) (w 0x14ac40281cb11d2 0x3ce401823f09ca 0x1ff4001820d0fee 0x8c01f80b701de)) (q (w 0x1fda019c00d0066 0x384019800d008e 0xfe28787fa8067 0x8e01180330ff9) (w 0xce006803f0fed 0x3df201fcad301d9 0x66400840338066 0x5bc0e98e3d0e3a))) (q (q (w 0x1d92023c86502f6 0x1c742f2890316f2 0x5bc1c88e3d0d9e 0x136c32f87ff02f6) (w 0x2dc0e987fe816f 0x16432b80470ffa 0x89a023c0d701ba 0x197c4d18a55120e)) (q (w 0x3d6367813281df 0x3fe43180ef1b19 0x3fc32b80b70ff9 0x16432f80471346) (w 0x3c140868a9e808f 0x8401f405981ba 0x1643ff40218156 0x218a01fc657151e)))) (q (q (q (w 0x2a3c02c80210182 0x1ec2023c0471dce 0x390449a877d1206 0x74c71e80110d9e) (w 0x16632f817b02de 0xcc01180471ef9 0x2a3c77380208067 0x3401987f68043)) (q (w 0x6942f286848067 0x74c1c88e3d0022 0x11e0bd861d02de 0x195c41880071081) (w 0x27416c80c2800f 0x11c00383171146 0x1e27280030aba 0x1c023c627115d))) (q (q (w 0xcec7cd400789ca 0x1c6e48a8f1dce 0x29bc77181c6800f 0x13c403881170ca6) (w 0x15046188ee280e3 0x1e003891c813b 0x20c214891900e1 0xc5c4518bf5059e)) (q (w 0x1c3fb40718cbe 0x1e00680230066 0x4438c8e550d5d 0x5ec0b781d31c7a) (w 0x1c442c865710da 0x4606b80dd01c2 0x7ac490875d0071 0x14ec02e81ff1f9a))))) (q (q (q (q (w 0xe632f8edb19ea 0xe442c803f0021 0x18a475b401181c2 0x39dc53584cd124e) (w 0x3d465f8117023a 0x33d429d81f30042 0x268c3fe80a11db6 0x1c008809d0cbe)) (q (w 0x1e011800d0066 0x108c1cb40118136 0x27cc076820101ba 0x29540bd89070bb2) (w 0x70401b87f48043 0x25cc18d8003041a 0xc10684e50c3a 0xce001820d115e))) (q (q (w 0x1c3c4cd84290099 0x4401987f6806f 0xce0068023000e 0x8c272862700a9) (w 0x1c0088003041a 0xce00687f70066 0x21b201bc317006d 0xdc32b83170076)) (q (w 0xcc0088023001a 0x2c8402640398962 0x1fd201dc17b1336 0x1abc134403f8072) (w 0x53c06e81df00b6 0xe843fe87bf00d2 0x70401f869d068e 0x201401d830d0636)))) (q (q (q (w 0x8c0bd80d71c7a 0x12c40198011000e 0x1ffc00680391006 0x1480040338cae) (w 0x1c00880330073 0x12c401088ae8067 0x1c01c8033001a 0x1e3ea80230022)) (q (w 0x1b1c0aa846b1fc5 0x2e9c2b58567117e 0x3635986f50e3a 0x1fc65383d70f39) (w 0x2312008c4e50222 0x865a98aa516e6 0x2454082879f07b9 0x116c3fe886903de))) (q (q (w 0x1c0e18981032a 0x1d9c1ae8a0c8047 0x1fd2019c2970d42 0x240f6803320ae) (w 0x17d47374033800e 0x41440cf8f1b0b62 0xe619b8045127a 0x236409581030491)) (q (w 0x28340ce8904807f 0x13614b86a1118e 0x415c3f9405591b2 0x1e402dc007032a) (w 0x1a6069800680bb 0x1fec401805d0fea 0x138c057405d9002 0x34f47c983ee80e3)))))) (q (q (q (q (q (w 0x17602e87fc80ff 0x20e18b8a7d0ffd 0x1fcc00384e100d5 0x176041805c80d7) (w 0x13840b0803f0fe9 0x1fec02e809d800e 0x29f202ec7fb00f2 0x1743fe40a1862e)) (q (w 0x2114019882680bb 0xcc03488028067 0x1fec02e802300b6 0x1fec0048801100a) (w 0xce172804e8047 0xecc004803900d5 0xfe01f80068073 0x189402e80390139))) (q (q (w 0x1e440087fb0046 0x7ba011c7fd0ff6 0x2c3f98007122a 0xb94477400b8022) (w 0x74c0324011800e 0xcbc00888311052 0x1ff418b800b1efe 0xc3fc88030046)) (q (w 0x23fc098400b8046 0x22d40f78915010e 0x1c3fe84e7022a 0x4402688268023) (w 0x45445a867d0ffa 0x10344224011800e 0x1c3fe8011106a 0x7bc03d850a8023)))) (q (q (q (w 0x2f5c6db842d037e 0x12f4005801110be 0x2e01180070006 0x4600382470fe9) (w 0x2acc4c884c51d85 0x1eb40098d831f7a 0x3d0415087150e16 0x20e404b8ee70cbe)) (q (w 0x1c00181151082 0x1a009c00b0046 0x44009403980aa 0x1ff421690570072) (w 0x1fe4401800b0cfa 0x1fd2005c0230006 0x463f98007081a 0x1240b6809319ad))) (q (q (w 0x1c3fe87f511b6 0x1fe400580830046 0x2012005c0230006 0x1062009c00704aa) (w 0x28f400f83d11932 0xc10684e70126 0x252466c401f800e 0x10b400f88050c1a)) (q (w 0x8c3fe800b097a 0x1e8c3fb401f9006 0x7a026c7bf0ffe 0x2c10684e703ea) (w 0x1c01187fd0006 0xc1068011003f 0x13e01187fd0016 0x1fd201cc039108d))))) (q (q (q (q (w 0x83401c869b0afa 0x5b40cd40398006 0x309c089814280ab 0x5b446c852b1d62) (w 0x21e443f88471c3a 0x83415d84e7097a 0x16e00387fd0006 0x1c3fe80550fe9)) (q (w 0x176571814880ab 0xc340b0852b1cf2 0x1c27388411c3a 0x5b409c8a0c80d3) (w 0x392035c69f11b2 0x200c034806b061a 0x13c01c805b00aa 0x2c10684e7003e))) (q (q (w 0x8c00387fd0006 0x373440681f88017 0x70c4c0807508b6 0x7e1d982e5037e) (w 0x7a01cc0491069 0x4ac003401f8066 0x1fe432b800a8067 0x2e40080230006)) (q (w 0xb9408484590259 0x1fec26e8f450fe6 0x4c00f4023800e 0x8c25e87f3000e) (w 0x12607487f2803f 0x166c00583b3003e 0x7c45d7401f8046 0xc5c23b8a1b011a)))) (q (q (q (w 0x1fdc3ff8803009a 0xb9400981bf000e 0x166c00580070fe6 0x2840324013803e) (w 0x20c4414831703a6 0x7c009853b03aa 0x8c2cd800b000e 0x371c0fb8cd28027)) (q (w 0x6fc16b8915100a 0x114400387f305ca 0x4c22880490026 0x4e2cd800b0046) (w 0x51400381150945 0x2c00381151dd2 0x4c258859b003f 0x23e415b40238136))) (q (q (w 0x134a024c007022a 0x14cc6ae804d89ba 0xc3c093823d0d12 0x11448d90510092) (w 0x2c00388a101d6 0x19f415084b10b36 0x4e0118013066e 0x8e3fd84dd007d)) (q (w 0x4540c18225042d 0x122022c00b000e 0x2d0a027c2a101f2 0xadc00d8007022a) (w 0x147455e40558542 0x8e402a8dbf068a 0x1d1402788a1131a 0x45415b801b044a))))))) (q (q (q (q (q (q (w 0x6e00582a1000e 0x11600580b50089 0xfda02dc0130fe9 0xe02032c47900c2) (w 0x1fda034c2970aa2 0x57c0348803008a 0x4c04d801b061a 0x16c46c859b0962)) (q (w 0xdd43a04069800e 0x1c27482a10576 0x1ae258801b0636 0x1c3a080eb11a5) (w 0x57c66b40758542 0x1ac46c80748107 0x13a4258801b0636 0x26c03480070126))) (q (q (w 0x20da00dc0130b36 0x1fc44024069818a 0x6e00d805b0fe6 0x38ac1f88d3d013d) (w 0x36240aa847900c2 0x1bec38f8007022a 0x2cbc7738edb0e3a 0x20e2030c01d0a76)) (q (w 0x3ac03088b30fde 0x3a2c46882071972 0x3b6c773805501da 0x271c15d84b1000e) (w 0x2c29d8b2f0542 0xdec14b86a280c3 0x57c197830d06ee 0x19f42ae888900aa)))) (q (q (q (w 0x1ae00388d90a76 0x6c00984b100c2 0x209a030c59b0016 0x2c00d853b02ea) (w 0x4c03088b50b36 0x30b203ac007022a 0x166c005801b0a76 0xa5c08a8013116a)) (q (w 0x1d4003815f00c2 0x9641b98644810f 0x16cc6e6845d08a6 0x273c0f486110376) (w 0x18445a84bd010e 0x10b400381150026 0xe2043c075052e 0x6c29d808702ea))) (q (q (w 0x18445a859b0016 0x6e00381150026 0x195c049818b0fe5 0x4c03088b50036) (w 0x4e03a8007022a 0x1a00dc15f007d 0x16c009815f0046 0xc41d4013800e)) (q (w 0x1fec002900118e6 0x16009859b0016 0x7943fa402380f2 0x14015845107a6) (w 0x8c2cd800b0026 0x8e0098f76800b 0x8c01584e30321 0x2c003800511b2))))) (q (q (q (q (w 0x1fca002c0130b36 0x14011802b19ee 0x1c2cd800b0026 0x1400f8842800b) (w 0x1d9404f84f48027 0x1adc29c85350e3e 0xc5c06680550662 0x4545f284a31bf6)) (q (w 0x4c3fa82a1000e 0x3e54121401f8962 0x6bc11d88e70482 0x3dc08d40238542) (w 0x1fd43fb8007022a 0x21ea01cc01f0016 0x21f442880450ae2 0xfe1af8005000e))) (q (q (w 0x4540278d8114ed 0x200a022cea9000e 0x1d045f880b50ae2 0x3b41af82a1000e) (w 0x8c07b8045100a 0xfc0038115077a 0x8e01c87f70962 0x3ac450832f04f9)) (q (w 0x23640b684e70066 0x8c3fe82f9000e 0x8e3fd82bb0072 0x195c27480e501e5) (w 0x1ff43fa8317000e 0x20a00fc023003e 0x24c00f803991b2 0x7e3fd80070046)))) (q (q (q (w 0x1c098807b0065 0xfe00288008047 0x225c76289ed0441 0xa8c6ca4045877a) (w 0x8f402286dd0092 0x273469889ff17ba 0xc5c25887f70b06 0x3e5c02580e6808b)) (q (w 0x606480010062 0x604024817f0325 0xef409b81870002 0x1fdc000c007022a) (w 0xfc18b84b1008a 0x8a022c01f0fea 0x1fcc172804b82c2 0x1143fe800709ce))) (q (q (w 0x7c3f94045803e 0x3e0c2888ca280b7 0x18618b800709d2 0x14e42b6846b0175) (w 0x52c0498c4100c2 0x1c17284e90046 0x1d61fd87fc80c3 0x16c02287f500c2)) (q (w 0x15c40034045800e 0x26da03dc045100a 0x1fdc1de889703c6 0x22e401f835101d6) (w 0xc340344083800e 0x5c76e81870296 0x8ac23b89b512da 0x21f442a887f077a)))))) (q (q (q (q (q (w 0x12c4002807b0106 0x10343fe88d9003e 0x5e003804500b6 0x11400b80930071) (w 0xafa00bc7fb000e 0x210c41388391dce 0x37bc471401f99ea 0x20a400082d90bce)) (q (w 0xc5c01f8bf51662 0x3b6c7e6801f18e6 0x197c25880050a76 0x3dc07d4001802e) (w 0x4544138839003f 0x10a40284045800e 0xc5c71188a31112 0x1142588051866e))) (q (q (w 0x1dc414405b8016 0x4005804500b6 0x37bc3994001802e 0x180455984ef0e16) (w 0x20cc41488bf077a 0x116002853b00d6 0x1c08a801f0fed 0x11400587fd0022)) (q (w 0x41af80170962 0x3a8c378896a8003 0x2cbc5938e4105ce 0x4c7738a8700aa) (w 0x14ec32f868719ea 0x74c17388a28017 0x209c22b83171662 0x33d47e6800b1066)))) (q (q (q (w 0x197c25880050a76 0x12c402887f48017 0xe43f980170016 0x600380010126) (w 0x1c17289db0fed 0xb94273804a8017 0xfc00587fd000e 0x2342005c001002e)) (q (w 0xb94274802300c2 0x40058075000e 0x67bb87fb000e 0x2cc3f9400b80f2) (w 0x2c3fa8007022a 0x1a005c001097a 0x138c00d40119c4a 0x1a009c001000e))) (q (q (w 0x137400bc0010036 0x1c00080130056 0x13843fe40138016 0x400380170037) (w 0x4b2005c00b0026 0x42417284e30126 0x4003800b0027 0x22540928bc8802f)) (q (w 0x1401584dd0066 0x1c005810905ca 0x6e41ad401f8002 0x8e7a780d505aa) (w 0x2c08480051821 0x1ff2002c001000e 0x1a2a015c017003e 0x2c01580051202))))) (q (q (q (q (w 0x5c00f8001000e 0x1c00b801f0036 0x73409640018002 0x1fca002c0070002) (w 0x26c3fa800b991a 0x1625e800501d6 0x43f98f690f7d 0x1c081801111a2)) (q (w 0x22403e800f011e 0x1f4a008c007000a 0x21f4052802d0812 0x1f40078d070022) (w 0x14029808f0112 0x400484bd000e 0x3da405d40058ffa 0x2ea008c001000e))) (q (q (w 0x14cc0088829176a 0x46003804d0256 0x1fd400880eb0015 0x17c0028001039a) (w 0x1625e809b000a 0x46441f833700ad 0x4600084bd105e 0x5e26e84e300bd)) (q (w 0x160038011000a 0x14346e38deb1185 0x2445385590a12 0x1c0848c6d09aa) (w 0x6e4d587be8023 0x1c0a08147061a 0xec425d80290002 0x32c42ac85090a1a)))) (q (q (q (w 0x31b445380090022 0x1fd400280070212 0x1c08483d48023 0x361c18a81aa803f) (w 0x449c87bf1356 0xa405680ba8053 0x3c04481290296 0x2cc427b850d1bd6)) (q (w 0x305463685330ab2 0x7c00381090012 0x4402f87f5000a 0x97466e40058ffa) (w 0x1403c40118002 0x1400b8006800b 0x1cdc7658072800b 0x10a4764833306ca))) (q (q (w 0x21477c8e231146 0x4600880010cbe 0x26a002c0050ff9 0x73409580eb0016) (w 0x58427084bd0002 0x252005c007000a 0x53474d89710082 0x14ac73c804318da)) (q (w 0x4a4000850f0cae 0x5e003816109c2 0x1c35281630cb9 0x3c2c08d070002) (w 0x1f47cc84830a5a 0x4a47888009027e 0x42400b816109c2 0x7e002800b000e)))))))) (q (q (q (q (q (q (q (w 0xfcc2788d3d0ec9 0x129421484b70022 0x1fe477c8e231146 0x14c25e855d0fee) (w 0x5c00f8001062e 0x58427081090252 0x1e4002800b000e 0x57c79b40058fea)) (q (w 0x32005c007000a 0x1a0468b85671522 0x192446281351c82 0x1fe45f3803d0dde) (w 0x5cc3ec82030e3e 0x6a46ec81db0676 0x1c08a82a1154a 0x5ac312800506be))) (q (q (w 0x3c0638c830002 0x1fcc55280eb1f32 0x4271800502be 0x2006c0070cae) (w 0x343f98011956e 0x17dc0108000801b 0x3440187f3002f 0x12f404d800709c6)) (q (w 0x2e3fe800b1002 0x3ac4c6819f0b69 0x138c1e985c109aa 0x3bc3ff400d800e) (w 0x24271839f1006 0x343fe8001000e 0x12f404d800b0fe6 0x1c00280d30017)))) (q (q (q (w 0x138c00b8800801b 0x1fcc003800d1006 0x3a006c4bd0136 0x341c271879b1782) (w 0x7e44c8483000e 0xa0c1c18bcd0ffd 0x138c00f8803073e 0x120c00380010012)) (q (w 0x2e005800d1132 0x1c00284e30bc5 0x3602f800b8016 0x4640086570021) (w 0x1c00680d30ff9 0x200a008c011000a 0x460088801002e 0x1374270800d0ff9))) (q (q (w 0x12f404d80070022 0x189c00c40118fe6 0x4543fb86570ffe 0x2c002835f0002) (w 0x26c00384dd0b36 0x410d8011097a 0x3d643138802802f 0x3c4432b84190ffe)) (q (w 0x463688ad0ffa 0x5c00384dd000a 0x3a3435088028033 0x3dac3ff84190c4e) (w 0x3c0b689c30cae 0x1400c81030ffa 0x13740088f450002 0x3400bc017000e))))) (q (q (q (q (w 0x140698802801b 0x36003800d0ffa 0x330200bc0170ff1 0x1dac1858c51094e) (w 0xcec59387190d6a 0x1fdc739904701b6 0x166c00584bd089e 0x38c006821b0022)) (q (w 0x197c0008a8f002e 0x363f984bd0136 0x14241d88e9b0259 0x13744538c6d1962) (w 0x157402f810905c6 0x2c0028009000e 0x4aa004c7fd001a 0xb8c004816d09c2))) (q (q (w 0x1c0068109000a 0x1fec63987f4800b 0x454059883c8013 0x22005c005000e) (w 0x344c75c4009800a 0x74426586c30842 0x15cc04f821f039e 0x1d8429c8aa5131a)) (q (w 0x15447c81790e3e 0x324419a83310d6e 0x1c08a8057062e 0x41508a950436) (w 0x12c4004809b0fea 0xe3c5b58a708013 0x29443c98653054a 0x4003811502f6)))) (q (q (q (w 0x2600487f2801b 0x39e2005c00b0135 0x309c098800f004a 0x24a417480c71202) (w 0x15c18b83350662 0x1c3fe84e70002 0x40e6800b0fea 0x25a004c7f30012)) (q (w 0x122005c007022a 0x4615088a120a2 0x3f9200bc0050ff5 0xb0c53584cd1a7a) (w 0x2a1c38c86af16c6 0x2a3c6e5853b0016 0x41508a950436 0x1fdc5c288008033))) (q (q (w 0x2b7c498819f100a 0x5ec68e8a9f163e 0x410d82a1115e 0x12c41af80170032) (w 0x19457e401f9006 0x1d045f8801d1e46 0x86c150831301da 0x147411940218002)) (q (w 0x29ac56a8539157a 0x84027801100aa 0x4600c80010436 0x55476e90170275) (w 0x8d437a81dd00da 0x24c40bc86b90d52 0x440d08b1f1a8a 0xa8454a8007022a)))))) (q (q (q (q (q (w 0x2c7c01040118002 0xa84000817b153e 0x5c00c801f0022 0x592008c4b106be) (w 0x2c7c0ee847d1a8a 0x45413090330342 0x41508a95000e 0x5a452188cc803f)) (q (w 0x22bc0bd89f319d6 0x4540088223003e 0xa8454a835f000e 0x12c400b80190002) (w 0x200c69c87f68023 0xfdc71d8afc8033 0x740338f231dd6 0x37a432a812f0956))) (q (q (w 0x2c38c871f0ed6 0x3ec32f8a8f0542 0x1c08a80010436 0x1794586810e8017) (w 0x2a7c1c88e3d069e 0x6407d800b02f6 0x86c150835f0962 0x1c00887fd09ce)) (q (w 0x2e00b8001151e 0x1ff427380470001 0x2e008800b000e 0x1a8440289e51151) (w 0x200c00384e702da 0x2400580110ffa 0x1ff42738001008e 0x2600380090022)))) (q (q (q (w 0x384466a8515036d 0x4540488197031a 0x3b6c32f8001000e 0x2600487f28017) (w 0x26004891d002d 0x24541d284870b79 0x13a4008c08f0252 0x13a480f8f4c8033)) (q (w 0x6a00ec15f05c6 0x6e00087fd062e 0x401b8019109d 0x57400b80030012) (w 0x343ff4019800e 0xc5c00186570032 0x106200cc01b002e 0x1a6c4f2876f0a96))) (q (q (w 0x1c27380808037 0x2a00cc0190002 0xaec32f853b1f9a 0x2152005c0170012) (w 0x7434e884f00b2 0x200c46887f51a22 0x400482bb000e 0x1ecc12f81b6803f)) (q (w 0xe1c77d8dd1132a 0x2104403847900da 0x5c00482bb0f8a 0x154468840218002) (w 0x8440180070012 0x1c00f800b11a2 0x22cc008401f8032 0x372a008c15d1072))))) (q (q (q (q (w 0x213c42a803b0e7a 0x93c14d801d0d3a 0x4401801105c6 0x57400b80030012) (w 0x3b7c6694021800e 0x9605182930292 0x2702014c0190fe9 0x16fc1bb8053004a)) (q (w 0x5ec0068e3d061a 0xc14d869d10f2 0x2b400080170032 0x1c171824f02ba) (w 0x67c20140258012 0x2ba412d828f03ae 0x21fc0bd800d061a 0xb8c005802510ee))) (q (q (w 0x7c0ae80210052 0x1ff400c80030012 0x400b8657000e 0x29044ac8c1a8017) (w 0x43fa801d0f8e 0x7e00380090c4a 0x2bfc076851d072d 0x295448389f319d6)) (q (w 0x74427895902f6 0x24003801f0022 0x189400080170006 0x193c29c8fb88023) (w 0x388471e85931266 0x5ec07785d9120e 0x1ffc23b80170002 0x6432b800b0022)))) (q (q (q (w 0x14342ad400b8ffa 0x12646b488150036 0x24d40a188031086 0x152441c89730c4e) (w 0x15740008003000a 0xe0c295816109ce 0x2400388e51cf2 0x600b80190016)) (q (w 0x2104006830d00b9 0x195c00b83e50006 0x39e429588e50002 0x1c00581610012) (w 0x5c00187f90032 0x162998bc48003 0x1b7c133817d0d59 0xa9c06880fd0dc2))) (q (q (w 0x180c48d82cb0782 0x3e1430081a91626 0x47ee4007866e 0x2e000865a8013) (w 0xf12006c0010279 0x258c0d940118002 0x1444440179b5a 0x1b9c3b14005866e)) (q (w 0xaa436e83c901fa 0x246c16586010b3a 0x6a47c280071626 0x2c9414e4007866e) (w 0x6628d893b1192 0x3a6453a872904f5 0x146c2b780b10726 0xdb455f821101e2))))))) (q (q (q (q (q (q (w 0xcdc4798aab092a 0x415c401b82a2 0x7e0008ff8803b 0xc8a010c0010639) (w 0x444340258002 0xae00089748053 0x312a016c00100c5 0x476840338002)) (q (w 0xe600080ca806f 0xc9a01dc00105bd 0x44ea403d8002 0x10600081ac807f) (w 0xd22021c00105d5 0x40c740458002 0x9e0008026808f 0x622024c00105b9))) (q (q (w 0x4091404b8002 0x13e0008454809b 0x9d2028c0010379 0x96c0ee40018002) (w 0xf41d0837d1246 0x235a029c6a102ce 0x222446483110632 0x13e43434055889a)) (q (w 0x15a42c040578cca 0x248445f40598a22 0x16e28f85171156 0x188437980cf1915) (w 0x238c20882a70622 0x17e00887d480bb 0x1fe2030c5c10151 0x13c00740638016)))) (q (q (q (w 0x2e2405d8070809f 0x197c0198b790fee 0xcdc3ff87d50086 0x7644ab40658012) (w 0x3eb432f851b1d9e 0x1efc40080610fee 0xcdc0328c6f000e 0x1f5440187ff0fe6)) (q (w 0x3b22003c0630012 0x1ff2030ce4b1646 0x240c00c4007800e 0x1fcc0318007066e) (w 0x6c3f940078ffa 0x1c3fe8009005a 0x1aba003c7f500c6 0x87401b8ba90082))) (q (q (w 0x37c32f88a31646 0x6401b8aa08033 0x6632f88a3043a 0x1344d08029009d) (w 0x19f43ea81090002 0xb5200dc0510092 0x1f52014c0a713e2 0x1ffa020c0290076)) (q (w 0x3cb43ea404f8012 0x2f2020c0410a66 0x12c4014856b0076 0xc445794029804e) (w 0x12c428d8bbd02ae 0x19f4014853d0012 0x1040138aab1272 0x9c5c0401b8036))))) (q (q (q (q (w 0x3a840198af68053 0x146c7db8f151712 0x2aac014853d0ffe 0xb40248009004e) (w 0x2400380630036 0x1e3fd87f50ffa 0x12c02380bf001d 0x3200dc051008a)) (q (w 0x340034029805a 0x87401b8888801b 0x197c28d8d090032 0x1c004835f0ffe) (w 0x72006c063001a 0x11401e87f30036 0x363fe8007001a 0x8200cc0090051))) (q (q (w 0x29b42c4873b0e72 0x3b2469b85011db2 0x19cc10e80371112 0x2c8c32f88a301be) (w 0x6600c87fc8037 0x56c6f180d91581 0x8620886fd1536 0x1fec0068019000d)) (q (w 0x36005891c800f 0x2be41b74007800e 0x3cec19b8abf047a 0x355421840198cbe) (w 0x10c0b081071b56 0x1c444853309c2 0xcbc0304029866e 0x1fe400982d50fee)))) (q (q (q (w 0x10c2ae87f3014e 0x2c0278029000e 0xc470540138ff6 0x7740eb891b002a) (w 0x1542e6825d0342 0x160278337000a 0x154299859b0391 0x13416b832f1112)) (q (w 0x42401d89390002 0x1fcc00384e1004e 0x4c00384e1000a 0x1f5400887d50ff6) (w 0x1ce451085d48003 0x129c02b858301be 0x64591805d00aa 0xe2446488890896))) (q (q (w 0x40278aa10cbe 0x1a002c063066e 0x9400e4011805e 0x22c007820b008e) (w 0x3c0858022801f 0x12400384df0cfa 0x3e1af87f300a2 0x184725807f1035)) (q (w 0x1c2ae882912c2 0x24591865f1d9e 0xce403f88e28027 0x1fdc030838b1c96) (w 0x197c76780070aba 0x4c0138b4f1646 0x13c007801380c6 0xcac74c400f800a)))))) (q (q (q (q (q (w 0x17040a988bc802b 0x54400401989be 0x2d3c49c871d0032 0x1c00887f3004e) (w 0x3c009865f1d9e 0x16002804f0002 0x16414b8b7d1275 0x1fd4003855d0d42)) (q (w 0x1c24c84df0222 0x1a8402c801a801f 0x126426f855d0fea 0x4008800f000e) (w 0x1a12007c04f000a 0x1c2ae8ec90676 0x160c21c865f0132 0x4c02d80388027))) (q (q (w 0xe2c725833d00fe 0x1c2ae87f700c2 0x140078063009e 0x4e00287f4801f) (w 0x59c01e828513a5 0x1c14b80450d42 0xf940b840158026 0x168c0294019800e)) (q (w 0x22ac19788bf16ee 0x256c39987ad00c2 0x4841c58e4b00fe 0x2c8c00980150032) (w 0x1c2ae80630cbe 0x140278001022a 0x640187fb001e 0x2002c5e51cc5)))) (q (q (q (w 0x1cdc4154001801a 0x17fc2fe83110632 0x24ec2f58e230016 0x3e00086251286) (w 0x1e542a189ad1ce1 0x17fc2fe889f121a 0xcdc71388891192 0x2400080070aba)) (q (w 0x4c004800e8027 0x36c436280348013 0x253c02785d91d42 0x9c000800b169e) (w 0x2122004c65f0012 0x243fa400f8016 0x2e46b984188027 0xf4c4e4849b0056))) (q (q (w 0x5600384df1132 0x42fb8c47009d 0x2c042a68e9e8033 0x189433e845107a6) (w 0x200400384df0002 0x18c01f87f68037 0x13c000801b008a 0x17a009c0190026)) (q (w 0x37c01040198012 0x1c2ae80051c2a 0x197c2ec8db10012 0x9ac0ef40058002) (w 0x39c4444803702ee 0x44007806f002e 0x29f4003855d000a 0x3a8432f85d91b62))))) (q (q (w 0x4009804f0032 0x5440040058fe6 0x7c031803f0fee 0x17ac18685f70fea) (w 0x2402785d91c46 0x343fd80050002 0x832002c09b0003 0x400280030016)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2700077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3974 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),Z1866,Z2823⟩,⟨Z178,Z1215,Z2035,Z3231⟩,⟨Z541,(R u21 Z1464 21),(R u37 Z2287 37),Z3489⟩,⟨Z901,Z1658,Z2487,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R Z2856 u117 117)⟩,⟨Z285,(R u57 Z1239 57),Z2058,Z3310⟩,⟨Z597,(R u78 Z1529 78),(R Z2351 u14 14),Z3545⟩,⟨Z941,Z1751,Z2610,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2908⟩,⟨Z403,Z1355,Z2183,Z3353⟩,⟨(R u78 (R Z719 u74 74) 78),Z1575,Z2399,Z3604⟩,⟨Z979,Z1775,Z2679,Z3901⟩⟩,⟨⟨⟨Z154,Z4123,Z154,Z154⟩,Z1189,(R u101 Z2000 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u10 Z475 10),Z1425,Z2256,Z3425⟩,⟨(R u78 Z816 78),Z1608,Z2439,Z3649⟩,⟨Z1016,(R Z1815 u97 97),(R u62 Z2768 62),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),Z1870,(R Z2830 u53 53)⟩,⟨Z182,Z1219,Z2045,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z548,(R u85 Z1487 85),(R u101 Z2304 101),Z3496⟩,⟨Z920,Z1725,Z2547,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4053,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2863⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1251 57),(R u57 Z2074 57),Z3317⟩,⟨(R Z613 u74 74),(R u78 Z1540 78),Z2366,Z3550⟩,⟨Z945,Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1158 85),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u78 (R Z723 u74 74) 78),(R Z1579 u15 15),Z2409,Z3611⟩,⟨(R Z985 u81 81),(R Z1787 u33 33),Z2686,Z3907⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,Z1194,Z2019,(R u57 Z3124 57)⟩,⟨(R (R u10 Z484 10) u14 14),Z1432,Z2264,Z3441⟩,⟨Z820,(R (R Z1627 u28 28) u160 160),(R (R Z2457 u44 44) u176 176),Z3665⟩,⟨Z1027,Z1822,(R Z2776 u53 53),Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839⟩,⟨Z186,Z1223,Z2050,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z560 u79 79),(R u62 Z1504 62),Z2329,Z3505⟩,⟨Z924,Z1729,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4057,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u101 Z1935 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z372,(R u10 Z1294 10),Z2117,Z3322⟩,⟨(R Z617 u74 74),Z1554,(R Z2376 u126 126),Z3557⟩,⟨Z956,(R Z1761 u97 97),(R (R Z2642 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4107,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u1 Z420 1),(R Z1388 u89 89),(R Z2218 u105 105),Z3412⟩,⟨Z796,Z1586,Z2416,Z3633⟩,⟨Z992,Z1797,(R Z2697 u124 124),Z3914⟩⟩,⟨⟨⟨Z162,Z4137,Z162,Z162⟩,Z1200,Z2024,(R u62 Z3178 62)⟩,⟨Z520,(R Z1444 u124 124),(R Z2273 u124 124),Z3447⟩,⟨Z883,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2462,Z3690⟩,⟨Z1036,(R (R Z1840 u44 44) u164 164),(R (R Z2803 u117 117) u126 126),(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4035,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850⟩,⟨Z247,Z1227,Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u10 Z567 10),(R u62 Z1515 62),Z2340,Z3521⟩,⟨(R Z930 u81 81),(R Z1735 u33 33),(R Z2590 u113 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4067,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2890⟩,⟨(R Z377 u136 136),(R (R Z1335 u74 74) u89 89),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u78 Z650 78),Z1562,Z2387,Z3599⟩,⟨Z967,Z1771,(R (R Z2646 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨Z148,Z4115,Z148,Z148⟩,Z1180,(R u101 Z1995 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u10 Z463 10),(R (R Z1393 u89 89) u123 123),Z2250,Z3418⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1600 u79 79),(R Z2432 u79 79),Z3642⟩,⟨(R (R Z1012 u52 52) u148 148),Z1808,(R u62 Z2764 62),Z3923⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,Z1204,Z2029,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z532,(R u21 Z1452 21),(R u37 Z2278 37),Z3471⟩,⟨Z897,Z1654,Z2483,Z3696⟩,⟨Z1040,Z1853,Z2812,(R (R Z3970 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3977 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1867,Z2824⟩,⟨Z179,Z1216,Z2042,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z542,(R Z1470 u157 157),(R u37 Z2290 37),Z3491⟩,⟨(R Z904 u17 17),Z1712,(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R Z2858 u117 117)⟩,⟨(R u78 Z287 78),(R u57 Z1242 57),Z2060,(R (R Z3311 u124 124) u126 126)⟩,⟨Z600,(R u78 Z1532 78),Z2356,Z3546⟩,⟨Z942,Z1752,Z2613,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z2909⟩,⟨Z404,Z1358,Z2185,Z3357⟩,⟨(R u78 (R Z720 u74 74) 78),(R Z1576 u15 15),(R Z2404 u15 15),Z3608⟩,⟨Z980,Z1782,Z2680,Z3902⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,Z1191,Z2011,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u10 Z479 10),Z1426,Z2258,Z3427⟩,⟨(R u78 Z817 78),Z1609,Z2444,Z3651⟩,⟨Z1018,(R Z1817 u97 97),Z2769,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),(R Z2832 u53 53)⟩,⟨Z183,Z1220,Z2046,Z3246⟩,⟨Z554,(R (R Z1496 u89 89) u125 125),(R u101 Z2311 101),Z3500⟩,⟨Z921,Z1726,Z2548,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2869⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1254 57),(R u57 Z2076 57),Z3318⟩,⟨(R Z614 u74 74),(R u78 Z1543 78),(R u78 Z2368 78),Z3551⟩,⟨Z946,Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3376⟩,⟨Z777,Z1580,Z2411,Z3612⟩,⟨(R Z988 u81 81),(R Z1788 u33 33),Z2689,Z3908⟩⟩,⟨⟨⟨Z159,Z4132,Z159,Z159⟩,Z1195,Z2020,(R u62 Z3166 62)⟩,⟨Z512,Z1434,Z2267,Z3443⟩,⟨Z821,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z1028,Z1825,Z2791,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4027,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2840⟩,⟨Z187,Z1224,Z2051,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z564 u79 79),(R u62 Z1507 62),Z2330,Z3506⟩,⟨Z925,Z1730,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4058,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z373,(R u10 Z1296 10),(R u10 Z2124 10),Z3323⟩,⟨Z618,Z1557,Z2382,Z3559⟩,⟨(R Z957 u17 17),(R Z1763 u97 97),(R Z2643 u113 113),Z3824⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R u65 Z443 65),(R (R Z1389 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3413⟩,⟨Z797,Z1588,Z2420,Z3635⟩,⟨Z995,Z1799,(R Z2698 u124 124),Z3917⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,Z1201,Z2025,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z521,(R Z1445 u124 124),(R Z2274 u124 124),Z3449⟩,⟨Z894,Z1636,Z2473,Z3691⟩,⟨Z1037,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2804 u117 117) u126 126),(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4038,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1084 21),Z1905,Z2852⟩,⟨(R (R Z269 u5 5) u14 14),Z1228,Z2055,Z3298⟩,⟨Z570,(R u62 Z1518 62),(R u62 Z2341 62),Z3522⟩,⟨(R Z932 u81 81),(R Z1737 u33 33),Z2594,Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),Z1957,Z2891⟩,⟨(R Z379 u136 136),Z1341,(R (R Z2165 u74 74) u105 105),Z3328⟩,⟨(R u78 Z651 78),Z1566,Z2388,Z3601⟩,⟨Z969,Z1772,Z2674,Z3868⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,Z1182,(R u101 Z1996 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u10 Z469 10),Z1421,Z2251,Z3420⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1603 u79 79),(R Z2434 u79 79),Z3644⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,Z2765,Z3924⟩⟩,⟨⟨⟨Z175,Z4150,Z175,Z175⟩,Z1205,Z2030,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),(R u37 Z2281 37),Z3473⟩,⟨Z898,Z1655,Z2484,Z3697⟩,⟨Z1041,Z1854,Z2813,(R (R Z3971 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3980 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),Z1868,(R Z2827 u53 53)⟩,⟨Z180,Z1217,Z2043,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u85 Z1475 85),(R u37 Z2291 37),Z3493⟩,⟨(R Z906 u17 17),Z1723,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2859⟩,⟨(R u78 Z288 78),(R u57 Z1245 57),(R u57 Z2067 57),(R (R Z3312 u124 124) u126 126)⟩,⟨Z609,Z1537,(R u78 Z2359 78),Z3547⟩,⟨Z943,Z1753,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4075,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2910⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2188,Z3359⟩,⟨(R u78 Z721 78),(R Z1577 u15 15),(R Z2406 u15 15),Z3609⟩,⟨Z982,Z1784,Z2683,Z3903⟩⟩,⟨⟨⟨Z156,Z4125,Z156,Z156⟩,Z1192,Z2016,(R u57 Z3117 57)⟩,⟨(R (R u10 Z480 10) u14 14),Z1428,Z2260,Z3428⟩,⟨(R u78 Z818 78),Z1614,Z2450,Z3661⟩,⟨Z1019,Z1818,(R u62 Z2770 62),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u37 Z1875 37),Z2837⟩,⟨Z184,Z1221,Z2048,Z3247⟩,⟨Z558,Z1500,(R u101 Z2317 101),Z3501⟩,⟨Z922,Z1727,Z2551,Z3753⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4055,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2875⟩,⟨Z353,(R Z1256 u17 17),(R u57 Z2080 57),Z3319⟩,⟨(R Z615 u74 74),(R Z1548 u126 126),(R u78 Z2370 78),Z3553⟩,⟨Z953,Z1758,Z2626,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u37 Z1973 37),(R u57 Z2925 57)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1373,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3378⟩,⟨Z794,Z1583,Z2413,Z3613⟩,⟨Z989,(R Z1791 u33 33),Z2692,Z3910⟩⟩,⟨⟨⟨Z160,Z4133,Z160,Z160⟩,Z1197,Z2022,(R u62 Z3167 62)⟩,⟨Z515,Z1437,(R Z2270 u124 124),Z3445⟩,⟨Z822,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z1029,Z1831,Z2792,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2841⟩,⟨Z190,Z1225,Z2052,(R (R Z3260 u123 123) u125 125)⟩,⟨Z565,Z1511,(R u62 Z2332 62),Z3517⟩,⟨Z926,Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z375 u136 136),(R u10 Z1305 10),(R u10 Z2126 10),Z3325⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1558,Z2383,Z3560⟩,⟨(R Z959 u17 17),Z1765,(R (R Z2644 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨Z146,Z4113,Z146,Z146⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R Z1390 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨(R (R Z798 u14 14) u15 15),Z1592,Z2425,Z3639⟩,⟨Z1001,Z1800,(R Z2699 u124 124),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z165,Z4141,Z165,Z165⟩,Z1202,Z2026,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z522,Z1447,(R Z2275 u124 124),Z3469⟩,⟨Z895,Z1642,Z2478,Z3692⟩,⟨Z1038,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,(R (R Z3966 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4041,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R Z2853 u117 117)⟩,⟨(R (R Z272 u5 5) u14 14),Z1230,Z2056,Z3299⟩,⟨(R u10 Z576 10),(R Z1521 u14 14),(R u62 Z2343 62),Z3524⟩,⟨(R Z934 u81 81),Z1749,Z2606,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z1958,Z2906⟩,⟨Z400,Z1352,Z2170,Z3351⟩,⟨(R (R Z670 u69 69) u79 79),Z1571,Z2390,Z3602⟩,⟨Z970,Z1773,Z2676,Z3895⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,Z1187,(R u101 Z1997 101),(R (R (R u122 Z2998 122) u124 124) u126 126)⟩,⟨(R u10 Z473 10),Z1422,Z2253,Z3422⟩,⟨(R u78 Z814 78),(R Z1605 u79 79),Z2435,Z3645⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1813 u97 97),Z2766,Z3925⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,Z1206,Z2031,Z3211⟩,⟨(R Z534 u15 15),(R u21 Z1458 21),(R u37 Z2284 37),Z3475⟩,⟨Z899,Z1656,Z2485,Z3703⟩,⟨(R u21 Z1044 21),Z1857,Z2814,(R (R Z3972 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4017,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1062 85),Z1869,(R Z2829 u53 53)⟩,⟨Z181,Z1218,Z2044,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z547,(R u85 Z1481 85),(R Z2299 u173 173),Z3495⟩,⟨(R Z908 u17 17),Z1724,Z2541,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4050,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u37 Z1912 37),Z2862⟩,⟨(R u78 Z291 78),(R u57 Z1248 57),(R u57 Z2070 57),(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z612 u74 74),(R u78 Z1538 78),(R u78 Z2362 78),Z3548⟩,⟨Z944,Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2911⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u78 (R Z722 u74 74) 78),(R Z1578 u15 15),(R Z2408 u15 15),Z3610⟩,⟨(R Z983 u81 81),Z1785,Z2685,Z3906⟩⟩,⟨⟨⟨Z157,Z4126,Z157,Z157⟩,Z1193,Z2017,(R u57 Z3118 57)⟩,⟨(R (R u10 Z481 10) u14 14),Z1431,Z2262,Z3430⟩,⟨(R u78 Z819 78),Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z1020,Z1819,(R u62 Z2771 62),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4025,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),(R u37 Z1879 37),Z2838⟩,⟨Z185,Z1222,Z2049,Z3257⟩,⟨(R Z559 u79 79),Z1501,(R (R Z2325 u105 105) u125 125),Z3503⟩,⟨Z923,Z1728,Z2560,Z3754⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z370,Z1288,(R Z2086 u33 33),Z3321⟩,⟨Z616,Z1553,(R u78 Z2373 78),Z3555⟩,⟨Z954,(R Z1760 u97 97),(R (R Z2641 u113 113) u123 123),Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨(R u1 Z417 1),Z1384,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z795,Z1584,Z2414,Z3632⟩,⟨Z990,Z1796,(R Z2694 u124 124),Z3911⟩⟩,⟨⟨⟨Z161,Z4134,Z161,Z161⟩,Z1199,Z2023,(R u62 Z3168 62)⟩,⟨Z516,(R Z1442 u124 124),(R Z2272 u124 124),Z3446⟩,⟨Z823,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z1035,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2795,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R u101 Z1895 101),Z2849⟩,⟨Z191,Z1226,Z2053,(R Z3261 u125 125)⟩,⟨(R u10 Z566 10),(R u62 Z1513 62),(R u62 Z2335 62),Z3519⟩,⟨Z927,(R Z1734 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z376 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u10 Z2135 10),Z3326⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1560,Z2385,Z3598⟩,⟨(R Z962 u17 17),Z1770,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨Z147,Z4114,Z147,Z147⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u10 Z462 10),(R (R Z1391 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨(R (R Z799 u14 14) u15 15),Z1597,(R Z2430 u79 79),Z3641⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1801,Z2753,Z3922⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,Z1203,Z2028,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z528,(R u21 Z1449 21),Z2276,Z3470⟩,⟨Z896,Z1653,Z2482,Z3694⟩,⟨Z1039,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2811,(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u150 150),(R u37 Z1907 37),(R Z2855 u117 117)⟩,⟨(R u78 Z284 78),Z1231,Z2057,Z3300⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1527,(R u62 Z2346 62),Z3525⟩,⟨Z936,Z1750,Z2607,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u37 Z1959 37),Z2907⟩,⟨Z401,Z1353,Z2181,Z3352⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1574 u15 15),Z2394,Z3603⟩,⟨Z971,Z1774,Z2677,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z151,Z4120,Z151,Z151⟩,Z1188,(R u101 Z1998 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u10 Z474 10),Z1423,Z2254,Z3424⟩,⟨(R u78 Z815 78),Z1606,Z2437,Z3647⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1814 u97 97),(R u62 Z2767 62),Z3928⟩⟩,⟨⟨⟨Z177,Z4164,Z177,Z177⟩,Z1213,Z2034,Z3227⟩,⟨(R Z538 u15 15),(R u21 Z1462 21),(R u37 Z2285 37),Z3488⟩,⟨Z900,Z1657,Z2486,Z3742⟩,⟨(R u21 Z1046 21),Z1865,Z2815,(R (R Z3973 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
