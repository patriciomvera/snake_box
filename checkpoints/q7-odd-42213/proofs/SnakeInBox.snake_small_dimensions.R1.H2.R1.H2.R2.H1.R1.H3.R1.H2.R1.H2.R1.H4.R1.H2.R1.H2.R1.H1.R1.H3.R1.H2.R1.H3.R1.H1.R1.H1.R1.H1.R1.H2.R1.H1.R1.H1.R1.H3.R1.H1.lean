import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1465863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 303139) (lf 5436399625) (lf 130307497500845)) (node (node (lf 2751602697) (lf 10603749406) (lf 2751602697) (lf 2751602697)) (lf 1532077) (lf 6510223437) (lf 2056315)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 6376104027) (lf 3514795)) (node (lf 10268893321) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3457353))) (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 1794253) (lf 16040714415)) (node (node (lf 95117487743109) (lf 1335363) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 6107619411) (lf 14020088513050138345532)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 11363716799950764670996) (lf 53332555767885) (lf 3408153)) (node (lf 1286173) (lf 12819226783) (lf 59930162274341) (lf 3359063))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 14832771277) (lf 16175194289)) (node (node (lf 44533509398543) (lf 16912449571) (lf 44533509398543) (lf 44533509398543)) (lf 11879702671) (lf 102762974726246480931749908) (lf 14093884496544902398014)) (node (node (lf 17044108140551) (lf 15301697636) (lf 17044108140551) (lf 17044108140551)) (lf 12752044182) (lf 121510330736797) (lf 3326247)) (node (lf 8117414157133615939724) (lf 1728707) (lf 15973761190) (lf 3473761))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 7449862223) (lf 679987)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 3288670225) (lf 14430134471) (lf 139654890127584)) (node (lf 10671546503) (lf 68723570860085) (lf 69825498701855) (lf 3506485)) (node (lf 7010483411371519295630) (lf 954875284410613892) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 7047094281) (lf 9298226494919463764140)) (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 6510223377) (lf 8523833403)) (node (node (lf 29138736029701) (lf 1597547) (lf 29138736029701) (lf 29138736029701)) (lf 1532083) (lf 104576584825608357357961242) (lf 3178765)) (node (lf 720660063086346376) (lf 1564735) (lf 15101321437) (lf 3195211))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 1925327) (lf 62129856946225)) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 14295916691) (lf 16980599005)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 103366241173668) (lf 53332555702301) (lf 3522841)) (node (lf 88521223397517) (lf 175926021685296) (lf 107598678076771388835266596) (lf 3490135))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 11745435815) (lf 15906480325) (lf 1007733)) (node (node (lf 114910844559503) (lf 98967321215016) (lf 114910844559503) (lf 114910844559503)) (lf 16040452263) (lf 117112149942421) (lf 17114816703)) (node (node (lf 47830836371463) (lf 139653278580836) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 8265136760400524181660) (lf 3457321)) (node (lf 52231030431767) (lf 6778626117) (lf 7584161893) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 116558702215196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792726454291169416) (lf 14966989007) (lf 2056371)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 14430036119) (lf 3219847)) (node (lf 7895918115861830975622) (lf 4094009373) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 8191210140627843072142) (lf 5839118407) (lf 68727060930637) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1477237857751449608) (lf 62129856700463)) (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 123709085556881) (lf 17114816731)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 14698569883) (lf 3178773)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 15101304993) (lf 3342667))) (node (node (node (lf 10000343173) (lf 125353990062096) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 918828892453707908) (lf 15301640227) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 8043744303020015894674) (lf 16980484285)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 68725718556701) (lf 3326235)) (node (lf 121506572230797) (lf 21475328048) (lf 129757741859012) (lf 3178845))) (node (node (node (lf 2617434119) (lf 10201423896) (lf 2617434119) (lf 2617434119)) (lf 1433767) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 97317584773257) (lf 117659019165736) (lf 97317584773257) (lf 97317584773257)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 140204578824383)) (node (node (lf 10268893331) (lf 16913358972) (lf 10268893331) (lf 10268893331)) (lf 16845889723) (lf 53332690034775) (lf 3244331)) (node (lf 88521357615255) (lf 6778560517) (lf 893035) (lf 3457381))) (node (node (node (lf 1677795335) (lf 10469859356) (lf 1677795335) (lf 1677795335)) (lf 385069) (lf 13893165199) (lf 137454121795762)) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 1761493) (lf 3293443)) (node (lf 1261021641035644936) (lf 68723570810909) (lf 122610245099679) (lf 3473729)) (node (lf 123705863954589) (lf 14430101703) (lf 110016382146554406048989228) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 745539) (lf 16175194319)) (node (node (lf 756688309476966532) (lf 12080021539) (lf 756688309476966532) (lf 756688309476966532)) (lf 12685025453) (lf 1728595) (lf 2072701)) (node (node (lf 83418980840616371454885892) (lf 123159530176596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11363716799950764785700) (lf 53332555817045) (lf 3227927)) (node (lf 102814874558611) (lf 11732696719070832476190) (lf 1876195) (lf 3424597))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855906) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 113810124972175) (lf 1335403) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 12544308438262509879364) (lf 69827243663423)) (node (node (lf 7822230220957885309060) (lf 15772418144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819161239) (lf 121510733455517) (lf 3309861)) (node (lf 121508719730829) (lf 680003) (lf 16040878279) (lf 3318163))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 7449747535) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 15771959336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703087) (lf 12617996332616565440534) (lf 2089185)) (node (node (lf 14429659287) (lf 139654083887216) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 69825498701911) (lf 3375413)) (node (lf 87421577519247) (lf 117111747289221) (lf 1941739) (lf 3309933))) (node (node (node (lf 1677795333) (lf 10603487262) (lf 1677795333) (lf 1677795333)) (lf 483375) (lf 1712209) (lf 7852564565)) (node (node (lf 15944596496403) (lf 14228676692) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026328744) (lf 1745049) (lf 3375365)) (node (lf 153933305774088) (lf 103915996946589) (lf 9371954918371161194702) (lf 3211591)) (node (lf 123705863938201) (lf 963883583311200390) (lf 132507057823917) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (lf 319523) (lf 7047094341) (lf 139104127393965)) (node (node (lf 2751668233) (lf 13087522846) (lf 2751668233) (lf 2751668233)) (lf 1433763) (lf 7583965261) (lf 8523849851)) (node (node (lf 15944596496389) (lf 15301640259) (lf 15944596496389) (lf 15944596496389)) (lf 1482931) (lf 6241869907) (lf 3547567)) (node (lf 10805780629) (lf 1135011022429913244) (lf 193520556818524) (lf 3490121))) (node (node (node (lf 4630585349) (lf 86871082516496) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 1925325) (lf 9372026984762365821102)) (node (node (lf 112709673787525) (lf 1597603) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 5839151123) (lf 114852565098911132447113276)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 68725987057749) (lf 3424537)) (node (lf 51129237069845) (lf 17114325167) (lf 107598678076773038304280644) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 25841275035655) (lf 15906513101) (lf 16175177905)) (node (node (lf 44533509398537) (lf 16912769148) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 12544308438262509764628) (lf 14093884496544365527102)) (node (node (lf 47830836387863) (lf 15772450916) (lf 47830836387863) (lf 47830836387863)) (lf 104465551376534) (lf 139103053717661) (lf 3375401)) (node (lf 8117414155484147122316) (lf 1859779) (lf 15168225446) (lf 3490145))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 7449731087) (lf 111830139851395718072385586)) (node (node (lf 5570224147) (lf 13087703092) (lf 5570224147) (lf 5570224147)) (lf 7583703081) (lf 14430134423) (lf 3162371)) (node (lf 118208171532423) (lf 4094074925) (lf 69825364451415) (lf 3522869)) (node (lf 8191075032088930599054) (lf 1026932878448541828) (lf 68727060930661) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 1477237857751449668) (lf 1957999)) (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 7583965201) (lf 17114833147)) (node (node (lf 46730922074117) (lf 16107044931) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 14967087323) (lf 3293453)) (node (lf 1269787) (lf 4228341791) (lf 1843423) (lf 3244363))) (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 1794243) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 14362632278) (lf 112711552835717) (lf 112711552835717)) (lf 8707709976289488437388) (lf 14698602707) (lf 16980598973)) (node (node (lf 99516071190661) (lf 14362173526) (lf 99516071190661) (lf 99516071190661)) (lf 103366241173652) (lf 68725987057693) (lf 3244315)) (node (lf 121506840682651) (lf 21475344444) (lf 107598678076773038304034852) (lf 3539287))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 11342766215) (lf 13758931085) (lf 958547)) (node (node (lf 97316510998665) (lf 11274838056) (lf 97316510998665) (lf 97316510998665)) (lf 12819226767) (lf 14832804037) (lf 17114718399)) (node (node (lf 10256524826167014998022) (lf 16107044971) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685107379) (lf 9298167940976811278492) (lf 3506473)) (node (lf 10551960982613777399830) (lf 5167947781) (lf 62129454227497) (lf 3375461))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 92919873962120) (lf 16040730831) (lf 1859795)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 118211661586583) (lf 3227907)) (node (lf 1253401) (lf 8389107757) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 8191210140077751713934) (lf 5839052807) (lf 68727060930605) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 1477237857751433224) (lf 13503521126143666798638)) (node (node (lf 92919001391241) (lf 139648580960286) (lf 92919001391241) (lf 92919001391241)) (lf 3020201997) (lf 132505178579089) (lf 17114816699)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834773) (lf 16846119067) (lf 3277077)) (node (lf 87421711769747) (lf 8523341855) (lf 1843361) (lf 3359055))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 9961593105863934074886) (lf 15302156388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 1744981) (lf 16980353213)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 12819259559) (lf 105181121531399715726917660) (lf 3359007)) (node (lf 88521223348365) (lf 1597507) (lf 129757741858980) (lf 3277149))) (node (node (node (lf 4764917767) (lf 15771828248) (lf 4764917767) (lf 4764917767)) (lf 1368199) (lf 1695823) (lf 974931)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 1761367) (lf 1148555359906676926)) (node (node (lf 87421443301511) (lf 17046683755) (lf 87421443301511) (lf 87421443301511)) (lf 12550824091) (lf 69825498701915) (lf 3260715)) (node (lf 105014166282395) (lf 55531042086981) (lf 909419) (lf 3506533))) (node (node (node (lf 2751537159) (lf 131951865233436) (lf 2751537159) (lf 2751537159)) (lf 368675) (lf 16040845519) (lf 8389566565)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 1843415) (lf 3318163)) (node (lf 153933305790484) (lf 103916399665309) (lf 140202699612319) (lf 3506497)) (node (lf 88521357598865) (lf 118211393151111) (lf 110016824868412175078228012) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 12175328519692063703106) (lf 16175194287)) (node (node (lf 9887797121271134814221) (lf 12080930868) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686285) (lf 5839167571) (lf 14020088513050675347548)) (node (node (lf 86321931657363) (lf 125358553464916) (lf 86321931657363) (lf 86321931657363)) (lf 11363716799950764785684) (lf 68725987057755) (lf 3277079)) (node (lf 120407060603027) (lf 12819325087) (lf 1876069) (lf 3473749))) (node (node (node (lf 13221601413) (lf 86871619387416) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 7315628109) (lf 16175194349)) (node (node (lf 927837190414786694) (lf 1925283) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12752142502) (lf 139103053766813) (lf 3211559)) (node (lf 6936696433977169445004) (lf 811075) (lf 15235342503) (lf 3375457))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 5436465167) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 131952670539816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703017) (lf 12618104422856248672278) (lf 2072817)) (node (node (lf 10671546515) (lf 139654889193596) (lf 10671546515) (lf 10671546515)) (lf 4094124085) (lf 53332690001951) (lf 3391797)) (node (lf 105014032031895) (lf 125907840311429) (lf 1958123) (lf 3342701))) (node (node (node (lf 2751537157) (lf 10940039198) (lf 2751537157) (lf 2751537157)) (lf 483363) (lf 6510223439) (lf 7852564533)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328720) (lf 1843353) (lf 3416479)) (node (lf 84122774184073) (lf 139100905971885) (lf 1843297) (lf 3375433)) (node (lf 123705863938193) (lf 7047012421) (lf 132507057627309) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (lf 417827) (lf 5436383241) (lf 8855504637150434525356)) (node (node (lf 79790579942186610048679940) (lf 116558836432926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532079) (lf 62128917192781) (lf 8389615675)) (node (node (lf 29139004497941) (lf 15302418532) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 8255152219) (lf 3383707)) (node (lf 10268876937) (lf 1135011022429847708) (lf 193520556818512) (lf 3539273))) (node (node (node (lf 2483134469) (lf 9663963152) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 1695939) (lf 1974385)) (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 14430150867) (lf 14020088509751603462204)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 99517816152213) (lf 53332555767837) (lf 3473689)) (node (lf 51131384569883) (lf 17114325151) (lf 107598678076773038304280612) (lf 3424599))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 1324083581831888902) (lf 14027432077) (lf 1085498367919390896)) (node (node (lf 10035389090457605734408) (lf 17046683683) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819226791) (lf 14295916741) (lf 14093884494345342271550)) (node (node (lf 47830433718279) (lf 131956697071716) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 139103053652125) (lf 3408169)) (node (lf 8117414157133615890572) (lf 1613893) (lf 15973531814) (lf 3514795))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 100949364644900102929432590) (lf 2056419)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 14967038151) (lf 3187075)) (node (lf 14429708439) (lf 4094074909) (lf 69825364418639) (lf 3277119)) (node (lf 8191210140627843104918) (lf 1026937276495052932) (lf 62129722662989) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 1477224662940811272) (lf 69826572574799)) (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 62128917192721) (lf 16980599003)) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 14832853147) (lf 3326223)) (node (lf 50029725442067) (lf 8523341883) (lf 15101305041) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 117657408552976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 1053962173398220994) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 14430134419) (lf 139105067180221)) (node (node (lf 117110136316053) (lf 15772336214) (lf 117110136316053) (lf 117110136316053)) (lf 99517749035156) (lf 68725718556749) (lf 3277083)) (node (lf 86322065875085) (lf 175926021685296) (lf 125909316706469) (lf 3359067))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 1384615) (lf 15906611405) (lf 958515)) (node (node (lf 114908697043081) (lf 13087604776) (lf 114908697043081) (lf 114908697043081)) (lf 16040583343) (lf 14832803989) (lf 17114587327)) (node (node (lf 10256777031044682629126) (lf 16108052592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107355) (lf 9298154428528259072156) (lf 3522857)) (node (lf 10551960982613777399822) (lf 6778691653) (lf 7047258153) (lf 3391845))) (node (node (node (lf 1140924423) (lf 123155772080156) (lf 1140924423) (lf 1140924423)) (lf 96768366002312) (lf 14966972615) (lf 1859763)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 122609976533143) (lf 3252619)) (node (lf 13745439023113) (lf 8389107741) (lf 123710025195679) (lf 3408193)) (node (lf 88521357631641) (lf 47834057990151) (lf 68726792429645) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 55528357437477) (lf 630851) (lf 13503584176538449985582)) (node (node (lf 684626317392527492) (lf 11274616867) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315365933) (lf 1080987069898670284) (lf 16846119099)) (node (node (lf 83417800140907063963435012) (lf 17047249022) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3326229)) (node (lf 102815008792731) (lf 69823216705567) (lf 1859683) (lf 3375445))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 87420906365063) (lf 876579) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 51132995625029) (lf 1139548160517701820)) (node (node (lf 7822122132367603810436) (lf 125359358771296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819259543) (lf 105181121517887267174711324) (lf 3440927)) (node (lf 103914386137229) (lf 565315) (lf 125909249589412) (lf 3293533))) (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 5436465223) (lf 974899)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719401) (lf 52232641372183) (lf 2089213)) (node (node (lf 10671562903) (lf 17047576702) (lf 10671562903) (lf 10671562903)) (lf 16845856923) (lf 53332690034719) (lf 3309867)) (node (lf 88521357582479) (lf 55531042021381) (lf 876643) (lf 3539301))) (node (node (node (lf 1140924421) (lf 138548935098396) (lf 1140924421) (lf 1140924421)) (lf 483373) (lf 16040714383) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 1761433) (lf 3326211)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 122609976598687) (lf 3522881)) (node (lf 123705863954585) (lf 13893165191) (lf 139104396091621) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 1695949) (lf 17114718415)) (node (node (lf 9887797121271134789636) (lf 548899) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 6107603027) (lf 14020088513050675347516)) (node (node (lf 99516071190675) (lf 14227955796) (lf 99516071190675) (lf 99516071190675)) (lf 11363716796102272647188) (lf 53332555816989) (lf 3326231)) (node (lf 981886983818403986) (lf 17114325179) (lf 59930162520101) (lf 3490133))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (lf 8412526037914533249156) (lf 7315496973) (lf 132507192107185)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 12544308438262509879316) (lf 14093884496544902529118)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 12752142486) (lf 123709890863261) (lf 3227943)) (node (lf 8117288054694580748428) (lf 1614019) (lf 16040648871) (lf 3408225))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (lf 89464347790445215167578120) (lf 7449731143) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 138549740404776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672361) (lf 12618104419007622332438) (lf 2072801)) (node (lf 118208171532435) (lf 4094124061) (lf 69825498701903) (lf 3424565)) (node (lf 105014032031887) (lf 125908377182341) (lf 1925347) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 92369580261406) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 7583965263) (lf 7852433461)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 123159665344664) (lf 3449251)) (node (lf 10268893333) (lf 139100905971869) (lf 53332690051153) (lf 3408201)) (node (lf 1008894837821505688) (lf 4765294601) (lf 139104127590605) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (lf 811043) (lf 7046995977) (lf 9298240007368015970476)) (node (node (lf 84122371432583) (lf 117658348077086) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 7584096337) (lf 8523833435)) (node (node (lf 46731190542357) (lf 1925187) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 6241869851) (lf 3326217)) (node (lf 10805780617) (lf 1135011022027194524) (lf 193520556802128) (lf 3162443))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 1794255) (lf 62129856946257)) (node (node (lf 112710479126669) (lf 14228414548) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14698586323) (lf 16980599021)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 68725987057741) (lf 3490073)) (node (lf 88521223397525) (lf 1144019321196232862) (lf 107598678058756990325784612) (lf 3473751))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (lf 11745435815) (lf 14832738501) (lf 974965)) (node (node (lf 114909770817679) (lf 17046986878) (lf 114909770817679) (lf 114909770817679)) (lf 11745419407) (lf 14295916693) (lf 17114816751)) (node (node (lf 47830836371475) (lf 138553766936676) (lf 47830836371475) (lf 47830836371475)) (lf 4228358203) (lf 9298167940976811344076) (lf 3424553)) (node (lf 1302559) (lf 5704884293) (lf 130857051930790) (lf 3539297))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 96768366002340) (lf 14027448519) (lf 2056403)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 7583703057) (lf 14967038103) (lf 3195139)) (node (lf 14429642887) (lf 8389107765) (lf 69825364418591) (lf 3326271)) (node (lf 8191210140627843104910) (lf 1630279) (lf 62129722662957) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 1477237857080344584) (lf 69826572574767)) (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 132505178595473) (lf 16980598971)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 14967070875) (lf 3440913)) (node (lf 10404224882845128286226) (lf 4228243487) (lf 1843421) (lf 3293515))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 15033720928) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 14698569875) (lf 16980484317)) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 51132995575837) (lf 3293467)) (node (lf 103914386186381) (lf 21475344432) (lf 130307497435301) (lf 3440987))) (node (node (node (lf 1543626759) (lf 125354526933016) (lf 1543626759) (lf 1543626759)) (lf 11342766215) (lf 15906480269) (lf 1007735)) (node (node (lf 97317584773261) (lf 116559507521576) (lf 97317584773261) (lf 97317584773261)) (lf 16040452239) (lf 14295802005) (lf 140204578824415)) (node (node (lf 87421443301523) (lf 16912449643) (lf 87421443301523) (lf 87421443301523)) (lf 16845873339) (lf 1826911) (lf 3195179)) (node (lf 10551960982613777367054) (lf 5704818693) (lf 7584161833) (lf 3424613))) (node (node (node (lf 22541666164743) (lf 125354795368476) (lf 22541666164743) (lf 22541666164743)) (lf 96768365985928) (lf 16040714439) (lf 1728691)) (node (node (lf 12013723795) (lf 15772057652) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 999917328870719638) (lf 3260675)) (node (lf 1261021641035644936) (lf 68723570810925) (lf 123710025097375) (lf 3440961)) (node (lf 88521357631633) (lf 12027664488512300269574) (lf 68726792429613) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 29139809902597) (lf 647235) (lf 17114734831)) (node (node (lf 756683911430455428) (lf 11275624488) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 1080987069898670224) (lf 9372081034554964132026)) (node (node (lf 83418980732527781374738436) (lf 117661971955796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 1810525) (lf 3211543)) (node (lf 120407194837147) (lf 69823216607263) (lf 13060772240729089523746) (lf 3391829))) (node (node (node (lf 10000375941) (lf 139647641436176) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 96217938927759) (lf 1925155) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 51132995510293) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 15033262176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12013854871) (lf 123709890977949) (lf 3522847)) (node (lf 121508719730837) (lf 581699) (lf 129757741613220) (lf 3211615))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 57727649128485) (lf 6376005711) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688745) (lf 12618104422856248672326) (lf 2089201)) (node (node (lf 10268893319) (lf 138554572243056) (lf 10268893319) (lf 10268893319)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3326251)) (node (lf 105014166282391) (lf 125908377247941) (lf 1007723) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 385059) (lf 8781650092566125265038) (lf 8389566517)) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 1843413) (lf 3350935)) (node (lf 153933305790472) (lf 139100906021021) (lf 140202699514015) (lf 3547567)) (node (lf 88521223381137) (lf 14430036103) (lf 132507057823949) (lf 3424627)))) (node (node (node (node (lf 1089541) (lf 83572547584016) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 1679555) (lf 17114718383)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 5704933395) (lf 14020088513050675216444)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025196665124454420) (lf 68725718605909) (lf 3375385)) (node (lf 981886983952621714) (lf 140200551866527) (lf 59930430971941) (lf 3539285))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 14027432133) (lf 16175194321)) (node (node (lf 44531361898505) (lf 16107462768) (lf 44531361898505) (lf 44531361898505)) (lf 12819243183) (lf 12544308434414017740820) (lf 14093884496544902529086)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 11946737814) (lf 139103322218653) (lf 3309863)) (node (lf 8117414157133615939732) (lf 1630403) (lf 15973761222) (lf 3440993))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (lf 10920940888539839889416) (lf 5302181903) (lf 811059)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 12618104422856248573974) (lf 1974497)) (node (lf 14429642899) (lf 8389107771) (lf 53332689936415) (lf 3473717)) (node (lf 122608365592719) (lf 1026937276964839618) (lf 2056427) (lf 3244399))) (node (node (node (lf 1677860873) (lf 98966650126366) (lf 1677860873) (lf 1677860873)) (lf 1433773) (lf 62128917192783) (lf 8523800663)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 1794139) (lf 3482023)) (node (lf 10805780631) (lf 139100905906333) (lf 1585320401457348688) (lf 3424585)) (node (lf 1335331) (lf 7047094343) (lf 139104127590573) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c4aec7fd0f7d 0x8bc1bc833092bf 0xc0c19e4961825e 0x259634186c092c7) (w 0x6ea4b3c49b09b5 0x12e24b4c29f0542 0x1e6c4b5c69b0cb2 0x1f4437e86ff1012)) (q (w 0xf342e485ab0f9e 0x1964360496d8bc6 0x201c3e6496f8ca6 0x13624b9c7e912e3) (w 0x1e8426cc4df0ca6 0x5dc26fc71f0e0a 0x13624bbc55b12eb 0x43418d49798ab6))) (q (q (w 0x25f640987a092f7 0x260626c897f8ef6 0x1ef44c1c8071009 0x160c4c3c69b130b) (w 0x262e2f685271313 0x263622584470385 0x263e03780770011 0x17024c8c2cf0175)) (q (w 0xd340cf49938cda 0x1c7a4cac1bd038a 0x266626d899792fa 0x266e32a866109b5) (w 0x724cec49b0979 0x20424cfc11d0256 0x268e40189a19026 0x19fc2b3869f0d82)))) (q (q (q (w 0x47c0dd49a58d06 0x54c00e49a78326 0x260c3f449a9829e 0xc6a4d5c62f0d36) (w 0x19843258365020a 0xc2c184819c935b 0x25e60a18978935f 0x23c447985f511d5)) (q (w 0x1e8440987949363 0x26d6403876c9367 0x1eea4dbc8010f11 0x26ee40889b99026) (w 0x1fd433149bd8b0a 0x1ff43ae47f58e0a 0x27061d28340937f 0x19742d349c3849a))) (q (q (w 0x271e1d2833c938b 0x1ef44e4c8070f2d 0x26e64dc87a09397 0x26e426b49cd8b02) (w 0x274612685c2939f 0x1dcc4e9c7c50f85 0xeb44ebc58513ab 0x276e4da875a93b3)) (q (w 0x1af24eec7fd0f31 0x278626b89df8cb2 0x1a24f1c8070f79 0x204c3b549e5849e) (w 0x27a638b814a93cf 0x21a24f5c1ed03c1 0x78a4f6c863025a 0x1af41cc49ef83da))))) (q (q (q (q (w 0xc5a4f8c65b05fe 0x1f9a18bc3210c9a 0x1eec2c243219026 0x1e3a4f9c7050c9b) (w 0x9f420d87550f72 0x27de125833e93eb 0x724fcc3070655 0x118c4f049fb8246)) (q (w 0x192c261445f88be 0x1bdc3ab44bb8976 0xc2c19e475784fa 0x27f632f85a693c3) (w 0x1c624ffc389075d 0x4a447247198ff6 0xcaa4f6c9ed024e 0x27541d74a018606))) (q (q (w 0x1bdc38e4a038b0a 0x281614b82888e3b 0x1d82503c8070eb5 0x282e3ce8a098f8a) (w 0x1e6a506c4bf063a 0x12fc507c7d10fde 0x272c2c34a118b4e 0x285612685c49427)) (q (w 0xd0250bc37d0655 0xe741444a19848e 0x28764f388109437 0x276c1d84a1f875e) (w 0x288e50984c29443 0x2832512c7c50f39 0x7b44444a278cfa 0x1a1c36041f983f2)))) (q (q (q (w 0x28ae337833e9453 0x10b2516c68d0a29 0x198425f4a2f8a76 0x28ce3aa827c9463) (w 0xcaa190c3211021 0x66c28a4a358262 0x25bc26d44af895e 0x21ec441801c946f)) (q (w 0x82c106833e9107 0x285e1818a169473 0x28ee0ab81510039 0x26fc4044a3d922a) (w 0x2022520c31b147f 0x4cc4fd4a438ffa 0xb8c510831693f7 0x1b5c4994a458432))) (q (q (w 0x1a9434185e3125e 0x16cc48d4a478d3e 0x49408d801c9493 0x29362d9884e9497) (w 0x2102527c5e10bc6 0x26d44024a51849a 0x1d1252ac3ab14a7 0x96c3ad8a57900e)) (q (w 0x86417185cb0632 0x1d1c3fe876e94b3 0x2976224860694b7 0x11b4287c50f0af1) (w 0xec252fc1e903c2 0x1a543384a6185c6 0x1a7c381880e94c7 0x18e41088a4e94cb)))))) (q (q (q (q (q (w 0x121c17185cf04b6 0x106c4db87dc949f 0x29a61c88a678c26 0x1bfc3a387ed149d) (w 0x1ff43d24a4f8dfa 0xec2536c81714d7 0x7a40f7883906ca 0x29c61c983ae94df)) (q (w 0x2932537ca6f1076 0x18e410882190bc2 0x1bfc3a387ed04b6 0x29363b787710dfa) (w 0x1efc539c7fd0efd 0x161453bc41114eb 0x207a53dc08114f3 0x1fec3754a7d8102))) (q (q (w 0x2a06004875114ff 0x181a541c5b1109d 0x2a162d885b50546 0x181c14e82a304dd) (w 0x2a2634b8670950f 0x1342545c37b0511 0xcb4198866f0d66 0x135c330831c951b)) (q (w 0x1c1437d87a10eb6 0x86412d87430e8a 0xf411b4a8f8cf6 0x213c2d885b50bfe) (w 0x3dc4fd8843151e 0x2a3e42083e7077e 0x1fac548c7fd0e8d 0x84431c825b1527)))) (q (q (q (w 0x2a562d885b50bc2 0x15fc24c851709a1 0x1bf43d087bf09ae 0x19fc3a187470e0a) (w 0x2a344214a978ab2 0x96c42782110432 0xdd45454a8d952a 0x2a3254cc32b1517)) (q (w 0x82c1f38a8f152e 0x19fc2dd80670482 0x189435b86e10ab2 0x2a3642082e30af6) (w 0x2a3e37e87bf0b09 0xf1454bc40b0efe 0x93442085cf151a 0x212c2ac83e7090e))) (q (q (w 0xf9c54b4a8d89e2 0x160a54bc84b0ab2 0x1ba43c4841b0a36 0x1af41c886130fba) (w 0x21443df881712ca 0x1a0c2ac867f108a 0x2453f878a9537 0x12840718a7f8836)) (q (w 0x135c26c807300f6 0x1bf43bf87a5081e 0xf9c54b84811536 0x19fc4228851107a) (w 0x184a54bc84b0ab2 0x1a0c4b286bd0722 0x7ac0f789ae953b 0x2a2254fc33d03d2))))) (q (q (q (q (w 0x20ec54f83330736 0x20f442980090292 0x1a72544c13b108a 0xac12f4aa18bc2) (w 0x1e2c37686eb1512 0x126425080e30836 0x1d1c3d284d709b2 0x101454d881f0dfa)) (q (w 0x214412084810912 0x156433f86b7108a 0x29cc54d4aa390ae 0x8e01183cb0822) (w 0x10e438288030d35 0x2a7420d8811086e 0x1ba437687dd0f16 0x38c54486e70dd6))) (q (q (w 0x214424c864b0942 0x1a0c33f86b7108a 0x10dc2bf43cb90ae 0x1c1437e87bb1536) (w 0x2a962ac87a10f4a 0x29ec26c83cb103d 0x2a8c0118aa509ae 0x156433f83e7152e)) (q (w 0x962011c8571096 0x16143df86fd0e8e 0x6a407a4a9785c2 0x35c09183070162) (w 0x7404c823701b6 0x2a5c40f83cb003e 0x190c10884990276 0x16d426b84d90bf2)))) (q (q (q (w 0xf142038aa50b62 0x90410583e7077e 0x21542ac867f00ce 0x21042e6884f10ae) (w 0x2a6c293857e8353 0x2a721e5c5590f7e 0x1b9c37487dd137a 0x38c26b44078012)) (q (w 0x1364039807b080e 0x1bf43bf87a5081a 0x20f41f381a90796 0x156433f884510a2) (w 0x1a5a071c84110ae 0xc2c338833d06a2 0x2a2400f801d0353 0x106c3c586ed0dd6))) (q (q (w 0x126425084a30276 0x1bf43d284d709b2 0x12042448a9b103e 0xf9c420802301c6) (w 0x211442888530416 0x11c42298427083a 0xefc1fc846d08ce 0x156433f86b700ce)) (q (w 0x1b6c12688571096 0x16ec2788a8d10aa 0x38e4c3857e8047 0xcf21e5c6690da5) (w 0x101e18586710d92 0x261e37d88050d3d 0x2a262c389850d3d 0x102a546c3dd1509))))))) (q (q (q (q (q (q (w 0x20ec2e7855b1302 0x101c0ad88410276 0x131400e8487049a 0xefc5428a8d078a) (w 0x16ec033820b07ce 0x16924c0c85510a6 0xc0c1964a978cae 0x86442189fb1537)) (q (w 0x1bf43a3825b0422 0x210417186390fd6 0x213c2f185c9049a 0x215c42a84871302) (w 0x8c42c86d50dae 0x13c442583f9083a 0x19c120820b077e 0x26062ac84d68047))) (q (q (w 0x17845414aa38cfe 0x1a6c541c3c5079a 0x1c143ca88030972 0x156434184d70f42) (w 0x148c33a849b0cfe 0xf1450984b8954b 0x148c33a8853150a 0x1df2553c84910ae)) (q (w 0x102c554c797100e 0xf342e484b91557 0x21542438aa7109e 0x148c55288590dae) (w 0x212424d88570cea 0x27cc3d04aa587ce 0x156424384d713e7 0x1b6c42c88550cfe)))) (q (q (q (w 0xfe420e8aa50daa 0xf9c1df84d30936 0x8c42485bb00ce 0x210c5268a6e954b) (w 0x90419983370606 0x121c2dd8a5105c6 0x14540cb8838949b 0x1efc2c385170a4a)) (q (w 0x15843bf883b0dfa 0x21040408a7b0822 0xf9c526881f049a 0x1b5442c80231092) (w 0x19c436d8855090e 0xfc421684ab0d1a 0x2a9442583bf10a6 0x173c5284a4d8b76))) (q (q (w 0x293636d8855149a 0xb8c2058a830c71 0x1fb412688410b9e 0x1f0437e86ff0efe) (w 0x16ec1f38a518f7e 0x16c2537c855090e 0xf141e6884f0bfa 0x1ad41ac83ac9507)) (q (w 0x18e431b85e10d76 0x1dfc37e876f0fd6 0x2a9e2e782e30816 0x1612556c3590655) (w 0x2ac61d78aaf8d76 0x1dbc3df87eb0c6e 0xb8c205877f0dfa 0x2a0c12688410b9e))))) (q (q (q (q (w 0x21242dd83e7149a 0x121c36a88590046 0xa22526c6db10aa 0x7141bbc37706fe) (w 0x12e407b85251072 0x1df437d8797097e 0x213c33c85c90816 0x11140638a830b62)) (q (w 0x125421f84410886 0x215424388530af6 0xdfe2a28a2e818f 0x74301803f08a1) (w 0x654073842d0512 0xddc0e281c1032e 0x1a342574a2f86fe 0x29c04f842d003a))) (q (q (w 0x161a559c37f145e 0x2154243852514de 0x20e40f78ab294df 0x2ec05e80c714de) (w 0xf9c1df8a4d058e 0x214c2dd80670416 0x212c1f880231092 0xaaa063c6db154a)) (q (w 0x39c144801d007a 0x1ad40e281c10d1e 0x125422184450192 0x2ec05e83771566) (w 0x3261bf820b058e 0x2104526c2190b4d 0x210c37d82ef0f9a 0xf4097877d0556)))) (q (q (q (w 0x1724144801d0816 0x704427868f01ce 0x2a0c2d886b5038a 0x125421f8443088a) (w 0xdfc42a83e7092e 0x39e4298377077e 0x1614222c9bb0d81 0x72537c3930ac2)) (q (w 0x64c144842d0156 0x7a40f1839b032e 0x1b400440ab82ca 0x2ac517406d80ea) (w 0x82c0738a6f1076 0x215424388590b76 0x197432c86530c96 0x214c42583f10192))) (q (q (w 0x9441df857b00ce 0x2ae37b86f480eb 0x106c206879100da 0x161429084b50aba) (w 0x12743bd87bb0b0e 0x1ffc3c3406d893e 0x10f404e841b0e12 0x18e412e80250526)) (q (w 0x1c3c3f5874b018a 0x1dfc3c186fd0e02 0x21042e780810822 0xf9c35f860d049a) (w 0x68442288510482 0x2a0c553402585ce 0x29ec19e842d0cd2 0x2ec0f585cf032e)))))) (q (q (q (q (q (w 0x93412881651082 0x1c1440880250712 0x20ec0f7881f00da 0xefc1bf807514de) (w 0x214c2dd806707ce 0xfc44228851107a 0x1b5442c8aa51096 0x194c36d8855090e)) (q (w 0x2124063849d0cb2 0x29442c340258046 0x121c01288390a4a 0x16ec1f386db10aa) (w 0x2972012c0231092 0x9bc2da829d0c86 0x168a036c22b0b66 0x1f3425c80758cba))) (q (q (w 0xa2204ec6fb0f2e 0xcb4195839b053e 0x9f205dc30312c6 0xec41c6839105b6) (w 0x2ec42183670756 0x2a742b0883b02ca 0x1ba437987dd0eaa 0x3dc20d87890f1e)) (q (w 0x12e425d8653093a 0x2114428883d10a6 0x216431285230cea 0x31640a876d0dae) (w 0xcac097811f0039 0x210c41c8303018f 0x39e1ac836706da 0x1a54149c3090ce1)))) (q (q (q (w 0x17e421682890956 0xf3442785b10bee 0x31221ec853078a 0x201437d848108f6) (w 0x1a7c40486fd0f32 0x2164341867501ce 0x10f42c385230dae 0x1a7c40286fb0f7a)) (q (w 0x19c10583bf01ce 0x19d442583f10b76 0x210401188490a46 0x21643418aa5049a) (w 0x94401288570dae 0x1efc52787c0818b 0x215424388570b0e 0x215c29185bb0482))) (q (q (w 0x210406280231092 0x16d2011c025049a 0xf142d840258466 0x160a21ec4b9018b) (w 0x25f440144b58f7a 0x1bce3e287a88dd3 0x1a7c40286fb0969 0x1bd608f89f8896b)) (q (w 0x96a37bc11f142d 0x1c3e2e587098432 0x285a4fcc3090511 0x1eec2c14a4f825e) (w 0x29763d0870514a3 0x2a9633f8a8389ae 0x160a553c5230936 0x8644b64ab38a46))))) (q (q (q (q (w 0xfe42728022956b 0x19c1df802308da 0x149408884bc8047 0x1a0c34f4ab78cfa) (w 0x278e4f1875a9573 0x161a55dc4870b09 0x17342d34abd930a 0x202434d4abf8432)) (q (w 0x2b0625e87990dfa 0xeaa561ca550d3d 0x2b1e18d8ac593b6 0x23aa564c4870b0d) (w 0x17842f185b106ce 0x12d2565c69b0d3e 0x25e44974acd86ce 0x29744bc4acf911e))) (q (q (w 0x2b4e23683f895a3 0x1a7256ac6930511 0x19dc1d88ad794a6 0xb8c1304ad986ce) (w 0x10443c187010e96 0x20c56dc5cf090e 0x2b7e468892f15bb 0x1e12570c5cf14f1)) (q (w 0x17ac34e4ae38e06 0x25da572c3670bd7 0x2b9e04189778286 0x223a574c8c910fe) (w 0x1c82575c8db15ce 0x2bb60bc86a51306 0x1d2c577c7c50f05 0x2922579c41115e3)))) (q (q (q (w 0x2bd618c82110432 0x17843b686fb0eb6 0xd9c33b8ad90762 0x1ca6381872895ef) (w 0x4ec0bb4af982f2 0x2bf6246858495f7 0x2bce2e68af304bd 0x218a57fc3cd0971)) (q (w 0x27744044b01820e 0xf1434d84bb1607 0x19d42d985b50bc2 0x1a7c32c84bc960b) (w 0x1bf438088090f3a 0x22583c75d0ec2 0x2c2e3768b098dd6 0x2522583c675160d))) (q (q (w 0x196c1088219160a 0xd9c583831b062e 0x12f2582c5230cea 0x1984586c6fd0f32) (w 0x2c1c34f831b1012 0x2aa42064b0f8cea 0x1c840bc4b118976 0x260258ac6fb1627)) (q (w 0x126c33f84bd1366 0x97c52b8796962f 0x295e1e685cd0976 0x1e5c18e86610979) (w 0xd9c5874b198eb6 0x235456e89449637 0x2c7e0418178963b 0x2c4a590c5cd081d)))))))) (q (q (q (q (q (q (q (w 0x6540f24b138106 0x2a9e2ac8aa69647 0x1914020843f07c1 0x12ac5314b258b66) (w 0x17dc144842d14c7 0x16c2593c5d90bf2 0x20c5904b25964a 0x2ca61e688ea9643)) (q (w 0x1f9258dc10d1635 0x17843224b2b8eae 0x161c34d8b2d88f2 0x1bf43de8809165f) (w 0x19d43cb87990df6 0x4ec0b94b318a46 0x2cd621c869a9667 0x17c2556c0f71559))) (q (q (w 0x1e1c37287d7079a 0x10e42a9855d0836 0x1a6c2c1836b0ba2 0x1c0440287c30d3e) (w 0xebc3b687730df6 0xed429186750d06 0x20143e18b2e966f 0x1db43b986fb0e02)) (q (w 0x2182597c5230cea 0x7408f8b398106 0xca407b803d02f2 0x93459dc3030656) (w 0x1c8c2d88b3d9652 0x11e42c387bf0dfa 0x2cfe1e2820b0c8a 0x2cea59ec20b1679)))) (q (q (q (w 0x97c4644b3b8456 0x2cec1268403080a 0x161c59e85b50422 0x1bec39087450f7a) (w 0x2cfc2f0869b100a 0x2cbc1d5835906da 0x9041058b3705a6 0x1a6437086250cea)) (q (w 0x2c6c1e2857b0d6e 0xcf2597c6830a46 0x2cde105825113f2 0x16c42fc85d909d2) (w 0x258a59dc3c50b76 0xe2459d8b2909d2 0x19c1df8b1b165e 0x148c34185bb0b7a))) (q (q (w 0x15ec35b86990dc2 0x9341e688d4965f 0x2cdc1998b269677 0x17642fc820b04a2) (w 0x108421181a8964f 0x16cc020801d07c2 0x2cfe5938b3d8b62 0x82c1df84e909c2)) (q (w 0x12cc1f885bb00ce 0x15ec35b86990dc2 0x2d0e02083e49683 0x23ac46485cd0815) (w 0x1dfc34f83591402 0x1efc37d86fd100a 0x11e408685870f7a 0x19d459886450976))))) (q (q (q (q (w 0xd441444b458a46 0xc0c33889630bbe 0x3dc25d4b478472 0x2d162918b31168a) (w 0xca25a4c297168d 0x12244144b4b8606 0x202434f8367169b 0x288c26187990dfa)) (q (w 0x1d1a3ccc5230cea 0x2d3e2c3895d92ba 0x1734041848904c2 0x43447588c91052) (w 0xbcc14c8b4b0f32 0x19c23ccc2d30a46 0x2cdc1848b5186a2 0x2d4e128820b0512))) (q (q (w 0x19c458d830311dd 0x2d243cc8b530bbe 0xf9c27484e1168a 0x16ec2de82410416) (w 0x1e66128824d0a46 0x1032477c7030e99 0x725a2c58714ea 0x1a0c3cc4b49860e)) (q (w 0x15ec35b86990dc2 0xa223cccb41165e 0xd441d34b558492 0xc0c4b180bb0ce2) (w 0x16ec10584e904a2 0x168c2e688c896af 0x1f3c5ab88eb049a 0x1bf424c865d01ee)))) (q (q (q (w 0x2cc440484b90976 0x17642f086430d36 0x2cbc5a08b1b0f32 0x8c2de857b0dc2) (w 0x19d434186b70d32 0x138459e47998a46 0x236a597c3bf09d2 0x173c2084b3d8bc6)) (q (w 0x2d5e0418b41890e 0x2c425acc7030ec5 0x2a0413e4b11890e 0x2d6e1188b4a9503) (w 0x16d401a844907c1 0x1b6115806d0b66 0x2cbe033820b165d 0x9625aeca750b0d))) (q (q (w 0x20cc1708489169e 0x2d125a7c08315b6 0x236c413848700fe 0xb1c15e80d7169e) (w 0x2cbc34986d70512 0x108c21f844b0ce2 0xf8404c84ad060e 0x8441158231003a)) (q (w 0x16c42d983c50082 0x90410583e7077e 0x121c46d442380ce 0x35c597cb4f0b0e) (w 0x113c22182c7057a 0x1b5c34986070512 0x2d162ec82410416 0x5dc07b813b01e9)))))) (q (q (q (q (q (w 0x17dc216851302f2 0x237c0418b4112b2 0x1c843be87bd168a 0x1a0434d88050df6) (w 0x26425683070ce2 0x8441188235003a 0x19c10583e7077e 0x2d162f085d90d32)) (q (w 0x11241f0803f1535 0x17640368b450b6a 0x1b634c83bf0846 0x237c47a810d1609) (w 0x2c160868b188847 0x2c660418adb11e1 0x2d1610883c50b69 0x4343cb8b050976))) (q (q (w 0x20c58c810d162a 0xc6a582c5230cea 0x2d7e32d8b4f960e 0x232458d8367021a) (w 0xd9c5af4b618cea 0x2c145b04b1b9636 0x108e29184230dae 0x2c1608686751635)) (q (w 0x2c1258dc675169d 0x9342114b5f8a46 0x9041f3879900da 0xfc425980230b76) (w 0x130a036c5230cea 0x172424383cd1556 0x102a211c9591292 0x2c140114aab890e)))) (q (q (q (w 0x1d4413e4b638a46 0x5e40418b3a96cb 0x161c3df86fd0e46 0x148c33a84871446) (w 0x20c12688da96cf 0x1e5c37d872102f2 0x2d9c4a283cd0986 0x12f25b3c5230cea)) (q (w 0x194c5604b699606 0x1a6a5b5c6750c9e 0x1e5440184bd0cb2 0x195c2d14b6d8cea) (w 0x191459885e116df 0x20c20488df05ea 0x20dc39087d102f2 0x11e424486fb0dfe))) (q (q (w 0x130c51187970f36 0x2d9c36b8949079a 0x102629186750b7a 0x103c261c5cd1289) (w 0x106a598c0831682 0x1e642044b678f16 0xa22204c06d0046 0x2d225b8c37906e6)) (q (w 0x2d26198832b0452 0xa7c27484e1168d 0x20da5a3c20b1536 0x35c59786d70912) (w 0x1bec3de858708f2 0xe4340869f100a 0xc8c11d86710066 0x90410583e70422))))) (q (q (q (q (w 0x9fc1ac85230cea 0x3dc5a382bd058e 0x2dce32c869e965f 0x1bec3cb88050972) (w 0x20c207877d16eb 0x252446f83cd0b9a 0x13943694b778cea 0x121c04188da96f3)) (q (w 0x19a4597832c96f7 0xb145bb8b790cce 0x148c1f38359168e 0x1fbc3f64b2f81ee) (w 0x18e45a3c7c10fdb 0x153c3694b778b0e 0x97c108833096f3 0x2cc43c187010e96))) (q (q (w 0x9044a283cd0b9a 0x2d025bec0830dae 0x20c5be848716ba 0x161c53a840a96fb) (w 0x121c1e68b7f8b92 0x236c5c1c8d51703 0x2df629186d716fa 0x169c5c2c2111535)) (q (w 0x1f3425c865d170f 0x103c3be86fb0f2e 0x237c1e685cd0106 0x9345978b7d1292) (w 0x19d42dd85bd07ce 0x2dfa597c0f70a46 0x2ca436b88f1090e 0x1e6459788f511d6)))) (q (q (q (w 0x148c0368b630812 0x102a036c02307ce 0x2522204c3cd0b92 0x255a3ccc9470daa) (w 0x2d8e36a8b2f8dae 0x2d8c4ad86db12b1 0x1e645bfcb8116fb 0x15cc0cb85149713)) (q (w 0x93446e4b8b8d22 0x9045be8b8d95ba 0x93446f4b8f87ce 0x2b745c786d51723) (w 0x2e3e5be824107ce 0x1c825c9c5251445 0x1df25cac75b100e 0x9441444b9792e2))) (q (q (w 0x2e6e171870e9733 0xf342048b3111b5 0x1efc37e877f163a 0x23bc12f4b9d8b0a) (w 0x2e7e59885cd0f0a 0x1d6c3cb8a310639 0x5e439086fb1743 0x20c58c867d021a)) (q (w 0x2e8633e8ba09747 0x1dd431c87030fe5 0x2e9601e832a8e07 0x218204cc0330131) (w 0x2e0c28b8525038a 0xa8414f803d0466 0x14940838b10974f 0x28bc2288861078a))))))) (q (q (q (q (q (q (w 0x1aa434683a7085a 0x741858671067a 0x125c413807f174e 0x15ec1f383bf01a6) (w 0xa8414b828111b2 0x14945c14a2f8546 0x12cc09c88610462 0xebc4da8ba08273)) (q (w 0x232422882e7078a 0x7bc37b8497104e 0x10b407a80f70272 0x1a341c483a703a6) (w 0xc2c338833d0d52 0x15ec1f383bf003a 0xa8414088d90422 0x201c5d044978546))) (q (q (w 0x2324204810d0efa 0x8cc1178b1d1676 0x9041088add090e 0x77409c80f4845f) (w 0x28bc19e80c9017a 0x8bc00e84970616 0x2b7446c825116a6 0x904105857b07ce)) (q (w 0x26427286db0d6e 0x1b45c784e909c2 0x19c2dd802307e2 0xa7c19540c9877e) (w 0x2c741e68b9e8273 0x8cc5a941dd8106 0x2e8c15180c4845f 0x31610881dd046e)))) (q (q (q (w 0x8bc062823116a5 0x32446d894d03ba 0x16ec120820b07ce 0x13a436d82110046) (w 0xc72062c24d09c2 0x19c2064c67d021a 0x1e02117c3290d56 0x1aae39284978fde)) (q (w 0x5e24dac10d1601 0x2aa425f4a2f8d56 0x2c4604f81c49603 0xf1437d87970975) (w 0x2e0c2c385b50f7a 0x2b744308525020e 0x65c43e4b3b890e 0x2e7421685610a2a))) (q (q (w 0xf9c35a85ff0c06 0xefc46c837f0c4a 0x180e3b783ae86ff 0xaac3bf82d30dfa) (w 0xe2458e80ad0812 0x1a3419e85b3085a 0x2d4c1bf86690d4e 0x189427284e909c2)) (q (w 0xddc1df83f1090e 0x23642dd8b3b04a2 0xf9c1208add0416 0x314011806d171e) (w 0x28bc5a040ad849a 0x17fc2d9437f8106 0x16d41e284be945f 0x23c4181822e9677))))) (q (q (q (q (w 0x28bc58e81dd0432 0x1b6c4a688db16a6 0x13a42dd824107ce 0x196c36041dd89c2) (w 0x93405681dc845f 0x1c82056c023018a 0x77625f80c59392 0x225c1c5210971)) (q (w 0x2cfa371c6e50dc6 0x2a6c47946e58416 0x97c07b810d0422 0x1c04392874b02f2) (w 0x2c843c087830dfe 0x1b944a383cd0b9a 0x237404184e909c2 0x9041f383bf049a))) (q (q (w 0xfc425985bb00ce 0x2e344ab8b8f0d6e 0x9041f3806d015a 0x15ec27e406d8046) (w 0xec259fc4b3015b 0x2dc40634b8d8eda 0x3c433840c78606 0x2e763f78748971f)) (q (w 0x16d44a34b9f8e4a 0x2cfa5d0c2110432 0x4ec26c406d80da 0x2e8e5ac80c8967f) (w 0x7407580e5080d 0xc0c5a5832b007a 0x4ec1c48962880f 0x2b462ad8ad0974f)))) (q (q (q (w 0x2de256ac5df15a9 0x1f0c34f85830d02 0x1dcc37d8701100a 0x2b2a5bcc3b10eda) (w 0x12e43278acb878a 0x1e843cb880509ae 0x1eec3de87050df6 0x126c29186750b06)) (q (w 0x201456584b89753 0x5ca565c6750f2e 0x3225d5c4bd018a 0x31a064c201040a) (w 0x10f2063c20b04a2 0x1a7c49485e10cb2 0x1e5c33a8a470d4a 0x2b7446f443d900a))) (q (q (w 0x2eb65be824d148f 0x1dbc5d7c7fd0e45 0xebc5d9c1731763 0x2ede1f38adc976b) (w 0x2a925dcc06b15f5 0x126c5514aa58ab2 0x24cc4bc88929777 0x2efe1df83f8977b)) (q (w 0xae4309838d1655 0x2b825e0c6bd0d82 0x279c3d04ae1890e 0x2bce10c8af293cf) (w 0xf9c1268add119d 0x1b436d89210482 0x2e9c4b74bc38046 0x204455184d9174f)))))) (q (q (q (q (q (w 0x2b7a5e2c5590f42 0xf9c2ac824d09e2 0x10325e3c6db0482 0x69c03f84d1078a) (w 0x2a7c0f58543104e 0x4ec1c48a5f10c2 0x25bc43e8499135a 0x1dfc4bc8aa309b2)) (q (w 0x1bf43d088110eb6 0x1ef43df87050df6 0x121c46485850f76 0x26b62bd83e715ba) (w 0x26b25e4c28b16a5 0x11c4213824d0482 0x19c1df83f908da 0xa243538292935b))) (q (q (w 0x2a8c4cb81769797 0x19c459b84990276 0xa2434783090736 0x7125e6c2510416) (w 0x20cc1bb80a503de 0x414244851710e6 0x5e42c2858301ee 0x2f025e7c71f0f76)) (q (w 0x1e844088aa30cb2 0x2f341458bcf0e0a 0x23c40418977111e 0x26b446d894b117a) (w 0x10a42298adf0cfe 0xf9c1df84f107f2 0x16ec03382410416 0x2f0c5e386db0daa)))) (q (q (q (w 0x26b6128824d0046 0x2eb25e3c487125d 0x8c12083e7135a 0x2d224d6c6d50d32) (w 0x291c10582491516 0x9041f38b7d12aa 0x19c4fd86d50d32 0xfe2523c3bf0416)) (q (w 0x2a625a4c3bf09e2 0x94454cc20b0606 0x82c03389fb175b 0x2f365e189ad077e) (w 0xf9c5e68add1299 0x2f3636d80230482 0x2f163dd88131789 0xfc456f85590b0a))) (q (q (w 0xf9c46d8b49090e 0x2f3412680670482 0x1b6c5e189ad148e 0x2a9446f49ad8046) (w 0xd2433886d30932 0xa7c2958289069e 0x31c54d832b10c2 0x82c1f383bf0606)) (q (w 0x23642dd85bd00ce 0x23441fc846d04a2 0x82c03389fb09e2 0x26b412688dd077e) (w 0x291e1ee85b491b3 0xec45e1cbb102ed 0x296c12c4bcd8106 0x2f460418176979f))))) (q (q (q (q (w 0x182432282d31799 0x12a409d801d046a 0x1b4c33889630dc2 0x11b4144834f0692) (w 0xfe420e842908ce 0xcac14f84f106b2 0x236412883031536 0x82c2bd83bf13f6)) (q (w 0x8c2dd85bd00ce 0x192c26e48d9935a 0x271c5bc813b0c8e 0x1e842958303074a) (w 0xdb41d8876b0e0a 0x1f0c2c18559124a 0xdb41d887730e02 0x1c062958ad1110a))) (q (q (w 0x24942ac8bc50b05 0x1c0417189210dae 0x29943ba47018a56 0xe2448d83ab0ce6) (w 0x13a427089630dca 0xfc42dd8067077e 0x1b5c49189250d06 0x1c0448b8add1242)) (q (w 0x8c2de824107ce 0x2364491836d0a56 0x233a372c9ad00da 0x23643728701849a) (w 0x31c43446e580da 0x247c03383bf0dca 0x2922372c06d11b2 0x9045db48d98422)))) (q (q (q (w 0x1adc37049fb8046 0x9344fd88ce9493 0xd9c34e49fb80da 0x2b461d286d294cb) (w 0x1c8c5bcc10902f1 0x1bac37e8009131e 0x1d442c286ed0f7e 0xb6c5e0827d08b2)) (q (w 0x1af41c6839115ee 0x247447b88a512ca 0x248436b89250d06 0x1a741698b2c8ddb) (w 0x1eec40183b10b0a 0x51437647518ed6 0x135c26c86610946 0x1d4438287a11022))) (q (q (w 0xd9c341867f0ab2 0x19dc49086d7124a 0xf9c12688cf13f6 0x239401185bb0b7a) (w 0x26b403689230dca 0x11e4579891a8ddb 0xf9c1df8645164a 0x8642e6825e931f)) (q (w 0x27ec593891a93f7 0x1c843a281770276 0x178434e88050df6 0xd9c04186770482) (w 0x2bce36b89250d06 0x1d1c4fd88d904b1 0xb4c1d8876f0dfa 0x24841b38af3131e))))))))) (q (q (q (q (q (q (q (q (w 0x9041df8083176e 0x239401185bb0b7a 0xfc44d689230dca 0x1c0403686ed122e) (w 0x64c0df406d80da 0x1c060338bbe8ddb 0x1a7a46cc0a501b1 0x2bce18d898f8cb6)) (q (w 0x2bde37d875b100a 0x2f1a592c4f10e01 0x282418d4b2787e2 0x2cb63238a098e4e) (w 0x5da5dbc9f309b1 0xf744a346ab8d56 0x122453d84d10b9a 0x20d400e81ab034e))) (q (q (w 0x2a7c337830b135e 0xefc19e8a5f03d6 0x251a0d3c57b07ce 0x1c143a189fb004a) (w 0x13144c0801d0f42 0xa2433884990952 0x69c199839b0d2e 0x90410583e7077e)) (q (w 0x156433f895100ce 0x22444ba813b1262 0x2d8c5be89770ab2 0x11c42368add0106) (w 0x16ec12083e7084e 0x2374011825100da 0xfe44d68931049a 0x1b42788067077e)))) (q (q (q (w 0x69e278806c804b 0xcf414086c90d2d 0x19a433385df16a6 0x13743228ade8357) (w 0x195433085e105a6 0x1dbc18d869d0762 0x1bf43d0875b100a 0x1c8439187050df6)) (q (w 0x6ac09d81730e3e 0x19dc2dd824107ce 0x119c213868106ce 0x93401281a70e02) (w 0x7ae2de8023135a 0x2c7420585c911b5 0x70c42d49af9662 0xa7c0ad80ed14f7))) (q (q (w 0xf742d9801d0542 0x13642be89af153f 0x1b8456f8ad512f2 0x1e041d882d30c8a) (w 0x1bf437f87a10ede 0x1c7c39187250e0a 0x4ec2bd83e7077e 0x199c28b84d1078a)) (q (w 0x156c5bd8bb68dff 0x4ec1f383bf153e 0x2c740418b3c953f 0x1b8456f8ad5153e) (w 0x13442f0857b07ce 0x33c0df4a9f8cce 0xd3c17b8b390386 0x191434b828106aa))))) (q (q (q (q (w 0x1bfc0bb8a9f0dae 0x1a7c34e85170bc2 0x33e09d86810bbe 0x2b7a17bc08310f9) (w 0xe4c4bc8bbd0dae 0xa0430442f785ee 0x177c36b86450d2e 0x1bfc5bd89ae8dff)) (q (w 0x20b24d7c3c507ba 0x35c32a866109ba 0x16d410880390632 0x161c0618b7b0dfe) (w 0x744d784d10a2e 0x1ac16982f702b6 0x1d740bb83ab0762 0x1c843b6877d0f7a))) (q (q (w 0x1c1437d86fd0f42 0x33c40188051012 0x19dc1f383bf0276 0x72061c66706ce) (w 0x1a5c1ee835501ea 0x199c2ef86d70dfe 0x30c0d540cf8cd2 0x11c423381eb01ee)) (q (w 0x82c380841d084e 0x16ec2de80670482 0x944126806d135a 0x30e0d380250046) (w 0x25e45678add10f9 0xeac3b587050f42 0x2b7c3698389074a 0x69e120857b0dc2)))) (q (q (q (w 0x27ec10885b51251 0x1bf43ad87470632 0x1db43b786550df6 0xe4c2b083ab12ca) (w 0x90446888870106 0x7ae1b386770b76 0x21e409d8bc91781 0x25e426c8499111a)) (q (w 0x7ac33f85591302 0x1e844088bbd0d06 0x10a412685bb07ce 0x2b9c49941eb88a6) (w 0x1a74341889311be 0xec416986450bc2 0x7ac382876b1006 0x19dc12685bd07ce))) (q (q (w 0x7ae312846706ce 0x86417bc5b51291 0x1a0c18c88df0422 0x19142f0869d0cb6) (w 0x1dac40183b105a6 0x1bfe1b386770eb2 0xb840f481ef106d 0x1c161d583b10712)) (q (w 0xc644fd821105ed 0x1bec37e875b0e8e 0x4ec382876d0ede 0x193c32c865b09ba) (w 0x252443b85b11542 0x1d1c0bc89fb020a 0x201c3fe88050e46 0x19dc1b3876d0ede)))))) (q (q (q (q (q (w 0xbc00e42f78106 0x7bc0ad80d901b6 0xb8441b82d30e0a 0x14ac57646fb8762) (w 0x178437d8877020a 0xbdc1d882d30c8a 0x237c4998bbd0106 0x19dc1b3820b0482)) (q (w 0xbde37f88130f42 0x7a237dc105163d 0x20c0f781770276 0x134237ec82d10d6) (w 0x145c382c31b01ee 0x2a8c2c186610932 0x201440387bd0ab2 0x1d7640787770ec6))) (q (q (w 0xb8437d86fd03d5 0x8c1f8847108da 0x1a7440288070e42 0x1b8416986450bc2) (w 0x16f4233857b135a 0x9434183670cee 0x178434e875d11a2 0xec41c482d30c8a)) (q (w 0x1e8433b83670756 0xbdc34186ff1026 0xfc42bd89ad0dc2 0x1b4236846708e2) (w 0x19c2dd85bd0046 0x7ae01283e7077e 0x156433f85ef1781 0x1a0c44a88d111aa)))) (q (q (q (w 0x126438246fb8ba2 0x20c4fd46fd8cc2 0x1bec37e8aa31252 0x1a7c2f085170b62) (w 0x1d6c40287470d3a 0x1db43b788070ffa 0x204417b868303d6 0x1bfc31288130f42)) (q (w 0xefc1f382410dc2 0x15ec2de85bb00ce 0x11b4229806d135a 0x8c1f8847108ce) (w 0x7ae012867706ce 0x201c0d587211665 0x414295869f100a 0x1b5c0d386810186))) (q (q (w 0x16f42dd83e703d6 0xfc42368427135a 0x9433b83670046 0x4145bd817883d7) (w 0x16f436b86d30186 0x237a17bc02308da 0x20c237dc8d10ab2 0xf7401a803b01ae)) (q (w 0xbf433884a9003a 0x3dc12b80cf0632 0x5dc0bc840f0276 0x1bec17080831642) (w 0x1a9440787770ec6 0xbdc37086450bc2 0x161c2c1838905a6 0x1df43de83ab0762))))) (q (q (q (q (w 0xf9c105876d0e42 0x16f42dd8067077e 0x107403689ad0af6 0xfc42388467084e) (w 0x9433b83670046 0x2522067c1eb078a 0x1b5c2d988df157e 0x178418c81a70422)) (q (w 0x196c34086570d06 0x1f34402869f0d4a 0xf9c06788070eb6 0x26b401185bd0b76) (w 0x19dc1b383f108da 0x33e0f583c5004a 0x95e254830b0ce1 0x20c5908af113f5))) (q (q (w 0x4fc0a28b0885ef 0x15643c589750ff6 0x240c4a089290836 0x20c17b89491162) (w 0x1f744088a9c85ef 0x1e243a888011026 0x1bec20d867f0d06 0x232c46b88d111be)) (q (w 0x741ee801f05ee 0x69c31286d704ae 0x14ac293851b0186 0x19dc0f583c5019e) (w 0x82c120802506ce 0x16ec03383bf07ce 0x114c03689ad0b7a 0x9601183f108da)))) (q (q (q (w 0x30e28d84a11549 0x1f141b5881b1781 0x160c32587c3096a 0x19fc2ac8683154a) (w 0x4840c980f4819f 0x7ae254830b034f 0x1bac004801f003a 0x218c20d878b0ff6)) (q (w 0x30c067852b0a4e 0x25d409d813f028a 0x20c36b88f50ab2 0x23245748b1915ba) (w 0x23cc44c88e111da 0x82c120802511ce 0x8c03383bf07ce 0x114c03686e5135a))) (q (q (w 0xe7c369402387e2 0x30e56a8289004b 0x1f1a011c24d0045 0xbde07b80cf95f2) (w 0x19c03680231691 0x20343b08af28047 0x13e4011406d8cee 0x1b964ea8586873f)) (q (w 0x23ac20583c51529 0x232420482e30b9e 0x1e84409824d0ef6 0x23c447a8aa3090e) (w 0x239c36d86d50936 0xf9c12088e511e6 0x8c27a839f0b76 0x1bfe24389f28dfb))))))) (q (q (q (q (q (q (w 0x54425847059776 0xd241a789630ce2 0x2a6c195829f0512 0x1bf44cf830304a2) (w 0x13d41fc8429084e 0x16ec03383bf0416 0x2c5a37ec39f0046 0x21d408887518a4a)) (q (w 0x151c4ad81bf0cfa 0x1a4c1aa89231262 0x1d6e2bd868f069e 0x1bec46d870511bd) (w 0x1d42382c8cf11a2 0x1dec20447518cfa 0x1f3629288748ebb 0x20163e287d30b55))) (q (q (w 0x2df24c0c4f50045 0x102c5dd89ad890e 0x2df24d7c77d0f46 0x1d2c3d38bbb1736) (w 0x1e0c3c087c50fde 0x2a561e685cd0816 0x2b6c3fd80731611 0x2eec20d8b7d0f16)) (q (w 0x146429081010226 0x1fbc25c84bf0f4e 0x102c40387810f2e 0x1e0624d867d135e) (w 0x2df45dd855913e5 0x243c46087810b9e 0x5fc3ad4781929e 0xf4258867116a6)))) (q (q (q (w 0xa2411b8309001a 0x2a142d885b50bf2 0x2a544a38781078a 0xefc1f3820b0482) (w 0x94437e830f0b76 0x93446e89310046 0x10145d0825e8f03 0x8da4d7c3c50806)) (q (w 0x190c2fc80db011a 0x352321c5b10b6a 0xf8401d8a9d811a 0x1cc4fd89470c86) (w 0x1e2c3fd86eb0012 0x146408081130836 0x7dc4d784b9097e 0x1d0c3ca8ab710ea))) (q (q (w 0x2df45dd87a11026 0x1204243883512ae 0x237424d87810912 0x2304487894f1262) (w 0x109c20e830f0416 0xfe4229847108ce 0x16ec4c08067077e 0x9041f38023049a)) (q (w 0x2f2a321c6fd0cfa 0x342d98a2f0962 0xf7e1ef83e10082 0x343c0c4b10ce1) (w 0x17fc14482370612 0x26be2d885b50d4e 0x24a443781110ea1 0x121c54a4a9f8f32))))) (q (q (q (q (w 0x108a54ac86110e6 0x2a5408885250ea2 0x20456d44238cfa 0x2a56497882d0ea3) (w 0x70c28b8aa516fd 0x60c21181ed033e 0x1d444184aa18936 0x35c54a8aa1128a)) (q (w 0x34021829f052e 0x10e1408183030e 0x28454f84231529 0x1c145a980430152) (w 0x1b6c238846702fe 0x10741ef89af0daa 0x94412083e70c86 0x34258820b061e))) (q (q (w 0x9344c083f9084e 0xefc2dd80230dfa 0x2a54468404380ce 0x28454f84230307) (w 0x19c43ad82890152 0xbc01b8189066e 0x67a01bc20b0482 0xc24199833714be)) (q (w 0x6ec0e286a90ce2 0xefc10583771496 0x108c54f40a180ce 0x2a740c180a1030f) (w 0x342588043006e 0x1b6c23884670af6 0x10741ef89af0daa 0x109c12083e70c86)))) (q (q (q (w 0x8c4c0806707f2 0x1bf4187824d04a2 0xde10583bf0b76 0x10e0c98199074d) (w 0x70c28b8aa51711 0x61c1bb8a4b0086 0xf9c10582410936 0x1b5436d8067077e)) (q (w 0x10245788b9a8143 0x23444978b271252 0x2a945be418387ce 0x2e0456d88d48847) (w 0x145c0c4806b0846 0x181405786b503ee 0x3d41d386670502 0xddc525804313de))) (q (q (w 0x60c24d81870142 0x28ec00e830b067a 0x1b541ef89af006e 0xc3c10586430db6) (w 0x11b4213841d04a2 0x19c1df83f908e2 0x1bf412685bb1302 0xde011824107ce)) (q (w 0x246c3878a8f0e8d 0x26bc24382e30ab2 0x1b541ef8921124a 0x248c48b88cf0db6) (w 0xfe420e8427006e 0xefc10582411302 0x934128830f00ce 0xfe201bc5bb0dfa)))))) (q (q (q (q (q (w 0xdc214804389ea 0x8c03383bf09f2 0x2864098742806f 0x6fa057c39313b1) (w 0x284c55b4183832e 0x2d3a0c3c49b0a4a 0xf7e33b83710222 0xc62211c6771599)) (q (w 0x2c1c18f4643958a 0x158452e84d8863f 0x1bf61b884b48d53 0x1e02382c5e30d35) (w 0x27bc52f81930666 0x2c3a387c3bf03da 0x1c3c43583710222 0xfe421384710356))) (q (q (w 0x19c1df84f5110e 0x1a64011857b0b76 0x1d4601b85230966 0xdc341854f0ab2) (w 0x184c1038b2a8eb7 0xc4c22c82b90cc6 0x174414a862706c2 0x1a7c2bf86bd12ca)) (q (w 0x1eec40b87f90d36 0x204c3fe87c51006 0x2c5c3d087a50f52 0x19dc33f849b1776) (w 0x10a189c5230d06 0xc4c3a8804388da 0x19c1df83e70eb6 0x1d4601b86830046)))) (q (q (q (w 0x1c3c434852b0df9 0x109c23684710356 0x13e444284f507f2 0x15ec2dd8067077e) (w 0xdc33b86990046 0x1bf63a880370d06 0xe7c3adc4f5122d 0x8c3a886fd0ab2)) (q (w 0x1d460aa88848dfb 0xd4e1aa83530ce1 0x221a1aac5590625 0x1d4427a835502aa) (w 0xdc01183e7073e 0x13b456943558dfa 0x10a41fc439f877e 0x2b9430944ed877e))) (q (q (w 0xe543ee875504fa 0x259440087b9072e 0x205c3c4878f0d7a 0x204c3fe841b1006) (w 0x1e843d285270a36 0x1a0c33b84d90d52 0x229447b891d0cfe 0x15fa1cbc5610626)) (q (w 0x1e2c20d85270902 0x7c00486eb0ff6 0x126425081a9003a 0x205c3fe87a51546) (w 0x1a0c34c83930d82 0x23dc48e867f0ac2 0x5240a3813b114a 0x206c1c989648353))))) (q (q (q (q (w 0xe5c0d487c30f8a 0xf9c105867f0626 0xd542b080370b76 0x114c21384f909da) (w 0x19c1df802307f2 0x245c29184228353 0x1a0c01184f90352 0x13d41aa8561006e)) (q (w 0x1f1403641a98046 0x1b655b81110f3a 0x6ac387887706e2 0x1a642bd85bb02aa) (w 0x2494499849b0a46 0x160c32789ce8627 0x224c1aac55b0846 0x109c23684710626))) (q (q (w 0x148c49983f90936 0x6a427c892509ea 0x8c03383bf07ce 0x126c1aa41a9806e) (w 0xc4e01b852307ce 0x10f440387bd1591 0xc4c1aac92f06ce 0x148c0d486d70b76)) (q (w 0x26dc3db4313806e 0x2a721cbc56b0836 0x148c1aa4423813e 0xd361a6838086ab) (w 0x3640e281bd0532 0x6241868b8e887b 0xaf4065828915aa 0xe7436944ed8416)))) (q (q (q (w 0x2ad443e439d8d26 0xe040df81931116 0x13b406d8093073a 0x10f405286070b62) (w 0x292c211801d07c2 0x19dc18786990416 0x218221ec4b30dae 0x13b6035809315b6)) (q (w 0x35415e829b0185 0x92061c4ed01b6 0x64c0f140258d26 0x11c4211801d1352) (w 0x108e1df846d08ce 0x223c42d8487030d 0x1b2276c1f303ee 0x1b61b3849b0a46))) (q (q (w 0x15ae4398423111d 0x10a403383bf0879 0x11c4233846d083a 0x10f4061885a887b) (w 0x151c276806d0ad6 0x109c236846708e2 0x9041fc8429083a 0x19c1df83e70416)) (q (w 0x12cc34c857b0b7a 0x1b5c18983550a46 0xdc2dd80230352 0x20c417383ac80db) (w 0xf1436985b10712 0x1a7c25c85e10d02 0x1dcc40687970d4a 0x1f0c3de87c5100e)))))))) (q (q (q (q (q (w 0x148c2438b810b0e 0x1f143b983b08187 0x30a189c5870f86 0x19dc2de85bb07ce) (w 0x2512061c03706ce 0x17841e283cd0b62 0x20343cb86a50972 0x1f0c3de87c5100e)) (q (w 0x30c41984890b0e 0x19c1df83f908da 0xd9c29186770b76 0xb841d840c3806e) (w 0x126c03680c2887b 0xdc0d486d706aa 0x1f0c55d406d8b76 0xec4061c7730f8a))) (q (q (w 0x271a1aac2e30ab6 0x22140aa83a50796 0x248412688cf06aa 0xd9c01185bd09f2) (w 0x1b40d486d7006e 0x6a427c89168353 0x202a036c06d0046 0x196c3a4869d0fde)) (q (w 0xd9c33b8a591736 0x2b4c03641a98bc6 0x8c27a8067077e 0x1b4c3408aca80db) (w 0x2ea43de854f100e 0x126c291848d0b0e 0x82c21183f88797 0x672211c067077e)))) (q (q (q (w 0x940f481e7029e 0xfe4213846d08e2 0x7cc03383bf0846 0x941e58828804b) (w 0x156c43f8aa711ea 0xf9c27c88e51752 0x156c43f83a511ce 0x23d436b88f11752)) (q (w 0x16f42dd83e7154e 0x8c27c88e5006e 0x96036898111ce 0xe7401bc29f0709) (w 0x82c0638a9b080e 0x16f42dd8067077e 0x2cdc07884b080db 0xa241a783490ce2))) (q (q (w 0x82c1818a9b053e 0x280412885bb077e 0x267c1fc8429084e 0x82c4c084f9004a) (w 0x8e0118067077e 0x961c18281070d 0xb5c35e83210c61 0x290434e40c78c1e)) (q (w 0xe0e58a8796833b 0x1d243f7872502f1 0x2a121c3c5cf04c2 0x103c1fc83c5083a) (w 0xf2e1df83e709e6 0x16ca203c76f0761 0x103a211c5b50892 0xf3413084ed95e2))))) (q (q (q (q (w 0x2b8c1e5456b8106 0x15ac13089490e9a 0xf9c17180830b9e 0x13dc492895912aa) (w 0x90427d88591722 0x1b7c36e85bb00ce 0x12e21e5c023127e 0x15ae1e686a51606)) (q (w 0x82c4cf804300d9 0x24e436a8067077e 0x10e01183cb0db2 0x20431c8a9304c1) (w 0xa7406b882f0916 0xa2402085b30bc2 0xe741f080350076 0x11b42338471150a))) (q (q (w 0x13d41fc85cf083a 0x10c47481a9126a 0x82c120825109f2 0x16f42dd8067077e) (w 0xb8c36a893d1272 0x1b6401186d71276 0x2a1449a40438796 0x3dc03688e90352)) (q (w 0x24f449c85bb02ea 0x1c94236841d0daa 0x103c1e287490fde 0x9843a587c50f06) (w 0x24ec2e782e30106 0xf9c021884d0dae 0xf2c36c80230482 0x23a41b383b08353)))) (q (q (q (w 0x50c44483a512c6 0x1ff43b781a90276 0x20c2e782610e8e 0x24f412083f1124e) (w 0x1b5c49d82e30daa 0xf2c36c8043109a 0x1a440d541a98046 0x1b542de85bb0da6)) (q (w 0x6a438041ab8796 0x6ae09d81ab09ca 0x19c40a184e1124d 0x1b241d283331112) (w 0x10c42685bb0356 0x6ae01183cb0db2 0xe760868b251231 0x5cc07b806d11d2))) (q (w 0xebc3b787fd0e46 0x24e436a83890d9a 0x213436b893b05c6 0x8c1e586d90086) (w 0xe72036c1ab0352 0x39d8046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(17,13356032097),(18,138551150149788),(27,1135011022429790364),(33,896308145336336425),(54,896321340415393833),(58,107598678076773038304157764),(76,756695457309204614),(78,1032477055597741123325957677124),(80,3367209),(85,3350787),(86,117661972496481),(87,38386973864497125414797343),(93,70728838952525895853850772),(97,176479200354398),(98,2793753),(99,2576168112700828905866535981408297),(100,1387155418031349785),(103,194065480187912),(113,309521886338974382107604516944),(115,58638879681010215896457240),(156,815249400700117140),(193,66499000599473590939918484),(195,3579060210201847570461),(206,309521886338974361763887595540),(211,64383048328718116948459667),(212,932354535480868905),(213,896308143523700759),(238,10367592633716290650132),(245,959354142341644435),(252,725165861937872926),(279,14093884494344268267571),(299,137454121820307),(329,137454121795771),(379,194073801728008),(393,436899746759016496),(395,1387141674136010772),(399,2535588430354003079091302705692692),(400,3137905),(422,1135011022027194523),(425,124258908332187),(426,4169401057654996279327),(443,9335106447525364908189),(447,4169401048307872243732),(449,187468410421256),(451,34153925476212827423408136),(459,2555846082063747991168796903096350),(462,67707446853285740743434261),(463,122608902398086),(485,139651332759678),(495,4612100396325907349533),(515,28186214448),(516,12101573074642400837702),(529,125909249663140),(542,175925887311889),(546,13023973340269748404286),(559,945889557857612051978509737999),(587,3481929),(599,9224371956933029240979),(602,37783433390982036238073916),(605,1531274456545656852),(609,1080989262411538473),(620,1540282755446259734),(623,1265563178176659478),(630,1337626268631859208),(647,9371954918370892693659),(693,309520072655065527037714907196),(757,114852565098911132782395437),(769,28186230832),(801,4279923881266418958372),(806,226505905651792),(853,180871340670984),(881,14351864145614343290884),(882,176478126571600),(884,3121495),(886,66497856775239681491239059),(889,3514711),(890,103366241001619),(891,139100368904339),(893,9371909852130196578344),(895,188573828259934),(897,11843318661460032880688),(898,114852565098911132782731356),(900,89464348029142593159110694),(908,3252503),(910,3350807),(916,3547417),(939,15089914065743839068194),(941,116558500905044),(942,15200626079025605509190),(972,125352782299236),(998,9297861642867715055701),(1014,3481969),(1018,124826092412252981700476978),(1026,129057111374932706155069476),(1089,711649014467035166),(1132,62870636653085369849487502),(1143,3547433),(1198,2892073),(1199,2892057),(1200,99517413433477),(1201,12752167062),(1202,14093884498194169839678),(1203,12618104422856248696854),(1204,6383316631413488566420),(1205,940937193163764747767149928516),(1206,37783212016544551730323492),(1207,1720444882952806462),(1208,3416421),(1209,3023205),(1210,3468379737509561810952),(1211,3579060201952221798408),(1212,12618009843414641926169),(1213,93091568137790504300855321),(1214,3383639),(1215,2810185),(1217,3416445),(1218,3121505),(1219,15385147574505182036028),(1220,37783433390988083753369692),(1221,37783433390984235462672461),(1222,7564052382712138514580),(1223,14020088509750529458227),(1224,1076473570304057478),(1225,15973376166),(1226,544759509646406076895413289100),(1227,2810137),(1228,10367601645863683375126),(1229,1540282755446104086),(1230,12544308438262644121620),(1232,3383679),(1233,3137917),(1234,314474553190408551085338230815),(1235,56826191963905616159858828),(1237,2535603292889062664220725840937040),(1238,69277554843729),(1240,8744567407048492089396),(1241,2810197),(1242,810733700538114069),(1244,2892119),(1245,3137889),(1246,210562987049040),(1247,3449141),(1248,140198873915542),(1249,140199075242134),(1250,107598678058756989319151652),(1251,140199679221910),(1252,3416405),(1253,2892117),(1254,1544788004811014224),(1256,15168225449),(1257,3514721),(1258,2892097),(1259,176478126587984),(1261,2629941),(1262,3449173),(1263,14093884494345342271571),(1264,12751913107),(1265,2892085),(1266,7305671843998910709895),(1267,2810177),(1268,14462382474972792766470),(1269,57429843203460139597349006),(1270,689132662241525788),(1271,67101249760377172994998414),(1272,63477086897170792362012391307194253342),(1273,188572754493520),(1274,2150158270771006118241827568320546),(1275,97867877499015),(1276,1053940730773733538),(1277,10920927384338228887560),(1278,107598678058756988312379428),(1279,21476401200),(1280,12617949332),(1281,436900846270660656),(1282,8633913993345218420898),(1283,3416373),(1284,10367592619970448998420),(1285,2793781),(1286,287227781813447336650000859156),(1287,2924885),(1288,2353017036080758018233946767392788),(1289,187473242849360),(1290,15973531817),(1291,139100368904340),(1292,104465350074518),(1293,9408893424919714824354),(1294,3137857),(1295,25703202864),(1296,20737130544),(1297,35062427851552446051024916),(1298,3514709),(1299,25692699239112873404039188),(1300,14093884494344268505150),(1301,14161330326),(1302,9335052421375286984858),(1303,1139536614974136484),(1304,12544308434413078077460),(1305,14905446625006743552034),(1306,959370086871089309),(1307,945889557857612051978509598742),(1308,1335446),(1310,9371675656706860286078),(1311,3121461),(1313,3432829),(1314,4169419057209629024276),(1315,1031448573777313925),(1316,138554573062271),(1318,881448370657337264748827680809),(1319,139100368904325),(1320,226505905651804),(1321,3121473),(1322,25568985148),(1323,250091696365629113009124311048),(1324,287236244995124885058167840806),(1325,2629929),(1327,5152286701149998147341654684778638),(1328,175929444237353),(1329,1017933926738911410),(1330,14020088513050675347509),(1331,277332120402534598015944507438),(1332,2576143351784164678439316857831487),(1333,3449175),(1334,3137879),(1335,4686022498754461564959),(1336,175930383663135),(1337,3449161),(1338,2892105),(1339,1589827848435712008),(1340,3837359668177857462280),(1341,544750442628953971534915158044),(1342,684626310949175305),(1343,2150158270771006118228631549427716),(1344,2150098843603384418178676142686212),(1345,35666890770370808653692998),(1346,76171182126845240645615812),(1347,76171182140358786830114952),(1348,37783433390982036103757884),(1349,9335106447525834768546),(1350,623994323983116211369488777349),(1352,3449129),(1355,107598936367221066481573924),(1356,9335106443127318438036),(1357,12148048020),(1358,62870046267194771252543621),(1361,12618144956902162448454),(1362,4685909894469455069254),(1363,4686035998007800537158),(1364,2793801),(1365,12101573076292473503812),(1366,99517748191253),(1367,12987079846073605947455),(1368,106397278614312723568787504),(1369,1585335794821480533),(1372,14020097521899197399100),(1373,193521630584926),(1374,209463475404880),(1375,107598678045244540162842665),(1376,309521886338974379358221385748),(1377,4612235521359776038972),(1379,4279923881266418958356),(1380,193521630584924),(1384,1148555359906676895),(1386,1148555905367113890),(1387,11843372712352948256828),(1388,563017030878797872),(1389,4169401048307872350216),(1392,4169401061503958065160),(1394,114852565098911132782338093),(1397,594261999571081930159554084889),(1399,3514697),(1400,2695465),(1402,51180065045998698006471043430981451817),(1403,126035128903311657187844116),(1405,153941761531912),(1406,1585329197751713809),(1407,12544308443210781990994),(1408,12138480064792407605268),(1409,3121493),(1410,563000536660877337),(1413,14647012050793696116740),(1414,15532680978203457241108),(1415,37783433282889045829394452),(1416,66497856775238581375606917),(1417,228701170245652),(1421,37782326446705681499570196),(1424,12101519014403300991001),(1425,67102393593621030745907350),(1428,1026919676791791668),(1430,10367606130769331109908),(1431,140204644991088),(1433,153941761531924),(1434,114852565098911131373248581),(1435,1053946777953427606),(1437,841868446055898499884641828884),(1439,1540314091997552710),(1440,12101573072442370629640),(1441,1026937276495052965),(1442,125909248548901),(1443,3023201),(1445,12617949348),(1446,810727104274112564),(1448,1017928977325973682),(1450,8633913990596103823522),(1451,12101573072442370629657),(1452,3547445),(1453,125906699329709),(1454,180876173082704),(1455,563003285439946777),(1456,54407860551667615931891737),(1457,17113776240),(1458,14610298719827390726178),(1459,14610298737421724516418),(1460,14056941452306693111828),(1461,4612222006162847604756),(1462,15200680126069894455316),(1463,107598936367221066481573956),(1464,8633927506343123763357),(1465,14020088509750529646652),(1466,126035128903311658865688636),(1467,34156139369260889183748144),(1468,1261037034399662085),(1469,8855193813449732988937),(1470,8456732784),(1472,4169419077553211744326),(1473,102762974748764479068676164),(1474,12147916837),(1475,881468017325287038254517600324),(1477,9408830389920510238877),(1478,27917778992),(1481,35062427820024499074736148),(1482,2531609),(1483,2924873),(1484,1053944578930172066),(1485,10920981453922841731110),(1486,3481897),(1487,2433305),(1489,15975263202941212065817),(1490,846776247694696581),(1491,14094127693671948771351),(1493,35062243352584858605109268),(1494,1139539360733257876),(1495,3449113),(1496,2629913),(1497,176473294159892),(1498,279249566853939220),(1499,3579091736498750930966),(1500,153941762449433),(1501,12618144956902162473030),(1503,117661570228358),(1504,63473212966842433723160152819062112290),(1505,176473294159880),(1507,1080981564823355473),(1511,11843025890646184722440),(1512,153934379556886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465863,get4 s1465863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe74272cbb30761 0xb8c36a893d06ce 0x10c42686d71276 0x6a401183cb0db2) (w 0x13a41fc40438356 0x1b402188e912c6 0xf2c36c8067077e 0xec2021c1a90046)) (q (w 0x934469406d86da 0xf2c36c80230086 0x6a629883de8087 0x1b020d5c8130f95) (w 0xcf21cec5670726 0x197c2d243cb82aa 0x1f3c1fcc31d07bf 0x20243bb87fd0ec6))) (q (q (w 0x2c0c34f45bb901e 0xdc40888531133a 0xb1c05e46a98cee 0xe1e04183868d93) (w 0x982366c3f109f9 0x1bf62e786eb8106 0x1c0600c801502d1 0x2042387c5310979)) (q (w 0xc8431b41ab8356 0x9fc14083a68e47 0x1d262cc85c28e8f 0x1d36006800b02d1) (w 0x8f411d829f1401 0x104a3a8c74d0e02 0x290c3e747559552 0x1e062d5869d0ec7)))) (q (q (q (w 0x2d2a3c1c3490709 0x1e5e181878b974a 0x12f2050c0a10f41 0x12fa3d4c9671366) (w 0xdec5cc47c38cf2 0x2da434f437b86ea 0x204634188078a62 0x267e08389818cea)) (q (w 0xa04182823b0651 0x194033833e9353 0x26ce2378622935f 0x17024dbcb97081d) (w 0x1ff43f549cf8b32 0x28ee3f3863693b3 0x1a8a520c9730c61 0x17b42608a439606))) (q (q (w 0x1f3a260c67307a6 0x100431b47cf8ffa 0x283e50785a29497 0x297624d8b29097d) (w 0x171a547c5e30d39 0x2a4e120860b07ce 0x1e061e685e30f01 0x24c44ad85671121)) (q (w 0x1e76402879c952b 0x20162d587630d45 0xda3e8c7ef0fa1 0xde196832b0692) (w 0x18e43bfc9d90efd 0x1fbe040848b0826 0xcea168c0b705a1 0x6541ab49d984a2))))) (q (q (q (q (w 0x2a8630585be953f 0x170a502c2bf1409 0x19b41964aa980ba 0x2ae0558008956b) (w 0x7a255bc253067d 0x19fc1ce4ac5816e 0x2b361a483a69597 0x286a4d2c3931349)) (q (w 0x8d41964a1b8746 0x12e40d181ca959f 0x1ff43ca8735097e 0x136c3d087a51026) (w 0x1cd633c849b079a 0xcfa3d0c2c90675 0x1e961818963058a 0xcb2566c963159a))) (q (q (w 0x2c0420741398272 0xb8c170883295a7 0x2b7e1a7867095bb 0xeb43bac7770ee9) (w 0xd0416381e895c7 0x286c4b142c78742 0x2ba601c81c495cf 0x159c1ce8a6d09b5)) (q (w 0xbe2576c67f0d06 0x2ec5664af3852e 0x2be6181832b0f4a 0x2c1e40f82e510a9) (w 0x27624cfc49b133d 0x18c19d4b098746 0x2c5e1d089d8962b 0x207a3c0c6750f01)))) (q (q (q (w 0xf9c5504b198916 0x19f4088870e9543 0x2c7e2cc85be963b 0x1e023d4c49b0f51) (w 0x1ddc39b4b258d06 0x1dde3ce84b88e6f 0x287a1cec6830739 0x271a3cec39d0726)) (q (w 0x2c9e1818a1f82aa 0x2592595c3cd128d 0xa8411d4b318ace 0x11d44c84b398072) (w 0x1b2603086c89323 0x1a5a59cc2091671 0xf0425845df8bbe 0xf861de83e08963))) (q (q (w 0xf921f1c3bd07c5 0x176c31143e5877a 0x18162ec86048c47 0x1822303c5d90c0d) (w 0x82411d46098bb2 0x8de10482368477 0x8fa11ec2090479 0x82411c423f8412)) (q (w 0x1a5e1de8b428473 0x26ca502c2091409 0x17442f949b38bb6 0x17c62e885f08be7) (w 0xfba122c2030489 0x174c30a43ef876e 0x184e2e986128c2b 0x8822cbc5d50b2d)))))) (q (q (q (q (q (w 0x231c51e42218402 0x2afe33d8abe947b 0xe72387c6750e1d 0x19fc598439d8cfe) (w 0x17662ec8a869663 0x26a22ddc67b0b75 0x172459249a9850e 0x130629684c0950f)) (q (w 0x25b24c5c6731315 0x159422f496d8ce6 0x2b0633a8ac088bf 0x1fba402c6731009) (w 0x17243c042e585ca 0x1e7633f879c8f03 0x39a05dc7a50175 0x1bc400440e7908e))) (q (q (w 0x1b9e37380088de3 0xb2004c6ef0011 0x1d3c13e402d8df2 0x9f63a9827c8ddf) (w 0x106a37cc7870835 0x1e3420d474f8f12 0x1e1e3c7841a8ea7 0x119220dc7910835)) (q (w 0x1eb428444658f26 0x14263d785088f13 0x198a2cbc7c90b2d 0x1fe4331478d8fee) (w 0x1cce40987328cc7 0x1e22232c81308c9 0x1ff43c647899026 0x1c9e3e287268f1b)))) (q (q (q (w 0x1b9a37cc7ff0df1 0x200437746e79002 0x1d3e400874e8ddf 0x2239ec7fb0e79) (w 0x1f8413e40098fc2 0x1d4e3f0875284fb 0x1cba385c7b90e15 0x1ee43da472f8f72)) (q (w 0x1bc63dc86f08f1f 0x1d9a3c3c7b90f0d 0x1da438647678ed2 0x1cc63b487308e1b) (w 0x1c1a3a0c7690e81 0x1da438a47078ed2 0x1096212801c8e2b 0x721e0c3c10039))) (q (q (w 0x227c00e43bd877a 0x1e46484801c8ed3 0x721d9c3b30039 0xf0c00e43bf877e) (w 0x107e20f801c8787 0x72215c42b0039 0x241400e4793919a 0x1ebe47c801c8f5b)) (q (w 0x723dac9110039 0x243400e47b9922a 0x1f2647e801c8f8b 0x723f0c8470039) (w 0x238c00e47ef9202 0x76433801c8fef 0x10b200dc01b0859 0x4421647f99146))))) (q (q (q (q (w 0x5e00b842c8023 0x1da2216c8bb0ff1 0x22e43c8476983fe 0xece45083b28f23) (w 0x165a1e1c20f0785 0x225c3c94597840e 0x1eb645987ac8f27 0x1ed23d7c8a70f5d)) (q (w 0x231c3dc47b59186 0x1f1645f87c48f73 0x1f823e4c8ab0f91 0x22bc3f747e1907e) (w 0x1fde44d87f68fdf 0xd0200ec85f0039 0x19fc22f47f9966e 0x1fee33d8a5888bf))) (q (q (w 0x39a172c5cf05c9 0x19544f840e7907e 0xfe610c83f88ffb 0xc623ffc2190b55) (w 0x21d2400c21913fa 0x2a02409c36506ce 0x8ea423c30105fe 0x219e19681390066)) (q (w 0x19ec50389711001 0x55c0a883bc9003 0xec457b876c913f 0x44433e83650a62) (w 0x1f3c1ef83189147 0x1a74407880916b2 0x19dc10c85cb0bc6 0x23363398a8e9177)))) (q (q (q (w 0xbea471c0370675 0xe1419542fb857e 0x1a4e33486930272 0x23e611583070659) (w 0x27d247eca1b0679 0x169c2e8828f0872 0xfac58549018b4a 0x241626d84d90946)) (q (w 0xcb2484c3cd1291 0x2446181890d8452 0x24561b3836d10c5 0x27c6515824b0781) (w 0x27f60ab81510fed 0x169252cc24d0b81 0x195c3af8a8f8fa2 0x19ec2e588bb0632))) (q (q (w 0x22ec32d85e30432 0xafc16580d29177 0xc1401e832895ef 0x195c34d49a99352) (w 0x19cc4b889830b4a 0x127c24e8a7e964b 0x2cf608384ba966f 0x288a5a1c4870825)) (q (w 0x2b225a4c525020e 0x12ea5a7c6a5130a 0x2d4e0bc80c5818a 0x2dfe2928b69820e) (w 0x98a5aecb5d0825 0x4ec4b14b8991de 0x2e4610885a6971f 0xc6a5ccc54f09dd))))))) (q (q (q (q (q (q (w 0x2e8650389c91462 0x2c3e587865b1635 0x2c6e2f0860b0c61 0xcaa5d2c24104b5) (w 0x7025d4c3051352 0x154c5144bbd8a8a 0x11fc242841a9453 0x2f262aa8582978b)) (q (w 0x18c2557caaf0c6d 0x96a5e5c5d10ba6 0x3d25e6c2030402 0x2aba5e9c4ad02ba) (w 0x1c6a557c7c70fe6 0x14438dc14d0012 0x98408580fd17ab 0x2f34394817902ee))) (q (q (w 0x1f642f94bd791de 0x26ec2c145f38f0e 0x2f6628c85531452 0x14645edc5530b05) (w 0x2f2628c8bc897bb 0x4f607e813d02e5 0x27244d0896f0979 0x2f7e2c187bd0f76)) (q (w 0xc0c07b8211065d 0xeec48184bf0b4e 0x2bca5f0c3b9076a 0x243894be38586) (w 0x2f6e28e8bda8e27 0x98407c810317a9 0x23bc394817902ee 0x2f9607c86f097ab)))) (q (q (q (w 0x2f9e13185a10c71 0x2fa604184870826 0x1834344852113e9 0x28a436286c10afe) (w 0x20c1e6841297d7 0x4400b87b897db 0x12142c34bef92aa 0xe561ca86c0890b)) (q (w 0x506037814102ed 0x80410385a51161 0x243c2f185a297e3 0x2fce1da83bb1206) (w 0x23325fac5230b0d 0x248c48d8bf78d06 0x2fee2eb869a97f3 0x1afa5fec6850d3d))) (q (q (w 0x12e25ffc2b10566 0x16aa600c3b9076a 0xe841684c038052 0xedc1da8b2085a3) (w 0x1c7638e841a980b 0xdea603c5d50b49 0x2fea1bdc20b12aa 0x80412f4bfb8ba2)) (q (w 0xa343524c098406 0x17b41e9809c851b 0x2ff61af8bfc9817 0x5e2389c7130231) (w 0x97a606c0770216 0x86c6014c0f8106 0x10dc21d85aa9807 0x3f407c85349823))))) (q (q (q (q (w 0x2d9c3a98b0b0f66 0x175c2e986bc81f3 0x305621d85a29827 0x1af260bc3590755) (w 0x15742c28c1988b2 0x301e2e88c069837 0x1a7260ec38d0755 0x11ec2084b6f96de)) (q (w 0x308606f8712983f 0xeaa611c0410779 0xcba612c35f0716 0x5c3d64c2781ee) (w 0x1a6a614c0110036 0xa3c1464c2b8be2 0x86c03b8262851b 0x5e40288c20985b))) (q (q (w 0x30be5e6826102ee 0x98a618c1330f69 0x1342619c179173e 0x1b0261ac4a50262) (w 0x8246114c378712 0x30be6168c2e9847 0x53261cc7df0c25 0x17542d1414d8e32)) (q (w 0x1a2435f47198ba2 0x2e424780d89877 0x18641f88476987b 0x30fe2ba80b9091e) (w 0x10c6218843512d5 0x2f240a0813d14fd 0x1f642f84a7f981a 0x1f943094c418f0e)))) (q (q (q (w 0x50409e8a809887 0x1dd43948c25181a 0x27d2622c2db05aa 0x2f245fe843108ae) (w 0x1f1c40785870b06 0xb6c16a8c450f3e 0xdac54044318a46 0x30340a0813d071e)) (q (w 0x1ca41d783b1184a 0x148c2c187c70eea 0x160c4af81768283 0x2a061af8c1c88af) (w 0x307616a82db1465 0x311630d82510b81 0x6c00880170f91 0x29d42094c47925a))) (q (q (w 0x184c3614c498b0a 0x2ff45298c249897 0xdac1c789f5072e 0x2ebc3b783b1075e) (w 0xe621cbc39714fe 0x294c5404a7f8eca 0x296c1304c2597fa 0x29dc2c34c4d875e)) (q (w 0x313e120825e94ef 0x1f741c686891895 0x12e2625c74f13ea 0x1dbc1d54c51893a) (w 0x2ec40bc4c53975e 0x1b1432786c29763 0x1b161d78a1d0d87 0x1af23b1c7630b45)))))) (q (q (q (q (q (w 0x10c40a04c558c16 0x35262bc5610283 0x2e4247854b03de 0x295455c4c59884e) (w 0x3dc5d7817894ab 0x286c1d781390ede 0xe9c19d4c5b8712 0x31761058283050e)) (q (w 0x13c444285611249 0x3dc5a94c5f8dae 0x2fb4108857d1536 0x1c945ce849704be) (w 0xcec09d824102ee 0xf342e6830312c6 0xeac5ba876c98c3 0x2d4c07b832b06b2))) (q (q (w 0x15844ad4c638a46 0x1b6c36b8c631122 0x8ec5a54c658606 0x3192633ca4f06fa) (w 0x19e41e68c610712 0x1dbc60b4c5f98be 0x5dc3d78baf0f2e 0x305e09d816702be)) (q (w 0x2be456689a9074d 0xe4c60b89630f4a 0x13c448f8885124a 0x95418186d718ba) (w 0x148c6258b7c9353 0x160c16a82db0a32 0x1c646048261180a 0x26845ce84970f7e)))) (q (q (q (w 0x1c7c3928baf12e2 0x4ec12081770e42 0x19e418189630676 0xf34624848108f6) (w 0x1e5c11d47198b9a 0x186c2e24c5d9696 0x2f0a634c4e918cb 0xd6456683ab0276)) (q (w 0x1c641c4874718ba 0x31ae31282550dae 0x315a4d4cc5f1352 0x1b5c4a389490cea) (w 0x240c45889410db6 0x31b65d883ae98bf 0x222c2788c5f1235 0xd645a549a99352))) (q (q (w 0x97c1d58c6f8422 0x1c945d78b9d0ede 0x173405d80f702f2 0x258c1c4891b123e) (w 0x31c6181833f0482 0x5e4639cb9f04bd 0x2ec5a580f70422 0x1e9443a895116e2)) (q (w 0x2546181833f0482 0xf345bf8c630db6 0xe2418185cd0cf2 0x13c46388c6392c6) (w 0x12b42774c7582ca 0x1e5c12980230f5a 0x2ebc3b783ab06b2 0x250c05d80f702f2))))) (q (q (q (q (w 0x28e419f838918ea 0xc0c4d4816512c6 0x1dcc4e983969353 0xebc2aa855f0902) (w 0x148c218814116ba 0x10c61e2840e872f 0x8541b585ef1009 0x63c3c487ba8aab)) (q (w 0x1cbc2a9849d17ba 0x11ec2408a3313ea 0x2d4c5ae855501fa 0x2dfc2e685230d06) (w 0x2cdc12182608aab 0x1e7c3b784b91522 0x120416a8bd7075e 0x2d74085855508f6))) (q (q (w 0x17342918b53184a 0x20c4d442438cf2 0x201634184b48e5f 0x139c4b149a98ac2) (w 0x1d1c62e44e78712 0x305c566c963159a 0x139e27886d709ce 0x229c273816518e1)) (q (w 0x31aa273c25509e2 0x222a635c4e70a9e 0x317e2738c6b18be 0x116416a84811895) (w 0x1b0c1d7858517ba 0x2ebc4d0876f0f7e 0x3dc14581790e3e 0x240c4a480bb0512)))) (q (q (q (w 0x318c4a189411162 0x28e43d283890736 0x189462f816512c6 0x139e36b84e70a9e) (w 0x90c61283910aa9 0x1cba121c6790a46 0x2b0a273c08309ce 0xeaa2aac52b06da)) (q (w 0x154c3c3472f95ae 0x154c5b34ac38aba 0x272425f4ad78aba 0x255400d8bee984b) (w 0x2fbe639817692ab 0x97a62fc60b0d85 0x5944e34c63973a 0x130e2e784c298d7))) (q (q (w 0x9845cfcb9f02ed 0xcec4b182410276 0xcfa63ac30318e3 0x305c63bcc4d0482) (w 0xb8c1818c750712 0x305e26184f11242 0x9045d78afb067d 0x31e61d78c4d0ede)) (q (w 0x223c635c30318d5 0xd645f04c7b92b2 0x2f5c4e489710762 0x2fb43c2877d0eea) (w 0x31ac4454be18cf2 0xb8c2438be11292 0x318a635c4c318f6 0x5e45a587250422)))))))) (q (q (q (q (q (q (q (w 0xcfc07b8a8b0482 0x2dfc12189510f4a 0xf3418181650176 0x22f44a688bf111e) (w 0x130c4a2890b1296 0x904626424398d6 0x5945578c76929b 0x240c4458bd70606)) (q (w 0x90c171848717c2 0x3182121c4c318d6 0x2df41cb81410712 0x252c45e83cd0cf2) (w 0x50626189451216 0x1ca41d781c902ed 0x2fb462487850eea 0x72624382e3079a))) (q (q (w 0x25241818c5b18e9 0xb8c0e488b31286 0x1c620a0c4c30282 0x255c4398c670e8e) (w 0xf3433c8c5716fe 0x2514485894b117a 0x158435b81c704aa 0xb8c2438a028393)) (q (w 0x5042b083930392 0x139c0418c170486 0x72607b8a168283 0x2a4453987ed17d1) (w 0x160a121c76f0ee2 0x82419443978a56 0x257c2c244e7841a 0x5da4a8c1790e33)))) (q (q (q (w 0x178c04e47198e32 0x72501c6790a46 0xec25bfc1310266 0x48c5bf4bd794a6) (w 0x2fa65d7860296ff 0x160c60bc9cb0979 0x315e4d086be989b 0x26ee2c189bb0d79)) (q (w 0x31d262dc6830d79 0xb8c12183af0712 0x173404186d7125e 0x2a6a630c1411252) (w 0x155443581310ea2 0x1a0c4438acd0726 0x1d4649486731266 0x318e0988b710655))) (q (q (w 0x203c4b1872915f5 0x14ac2aa8ab90712 0x31ca2aac68306da 0x84419d81770482) (w 0x2be454d83a10276 0x1554435813118c6 0x5ac18184fd0ea2 0x22ac49682550af6)) (q (w 0x318449985cd0106 0x15560a089290ce6 0x5042aa86db1261 0x23bc5ea8c2e8aab) (w 0xe4c5578be10e52 0x121c1718243075e 0x31844998555125e 0x22a418780830b9a))))) (q (q (q (q (w 0x5060a0892911f6 0x90e2b083930d89 0x188a2aac3591469 0x148c4b6475188d6) (w 0x5cc1ac8c26925b 0x2f561f3840c946b 0x2f863e98a250971 0x19cc2f683d312d5)) (q (w 0x1822613c9831392 0x258622483e312c2 0x1702617c2470675 0x1adc2df8c618086) (w 0xe7e032839e98cf 0x2c2635c4890b09 0x2c606c80db005e 0x1cd2639c1270655))) (q (q (w 0x18da63ac3930ace 0x2cc443e4c778fda 0x31ee2f085b69663 0x136a554c05b1551) (w 0x26e426d4c7d8cb2 0x261c40a4c7f8b06 0x8c19f49878d06 0x320e2438a6e9903)) (q (w 0x321631b8b470b0d 0x1a92643c65918fd 0x4e411d4abd957a 0x1a244fa4c89865a) (w 0x1b0c360845d0c1e 0x322e4be89a109ae 0xcea646c4a709a1 0x8c42d94c8f9326)))) (q (q (q (w 0xf343bb4c918bf2 0x2e6624c8b988eef 0x324e2df80230b81 0x2a843614c958c16) (w 0x325e2ad85849543 0x2bfa64cc3a10795 0x16642d94aff8cf2 0x32764be84da9937)) (q (w 0x62238ac7150835 0x16c264fc125011a 0x328e2f08ca18b32 0x1e82652c67f12c9) (w 0x47c3c947a1859a 0x32a658b8168994f 0x32ae09981230f25 0x26bc656c2530e91))) (q (q (w 0xc0c58a8962995f 0x32c60b08ab6962b 0x29bc3dd86591939 0x2cf264ec67f0b0a) (w 0x18c3c94b3d879a 0x18e19e833b01ca 0x324a222c4450b05 0x32d63058cb38b32)) (q (w 0x241409f81450155 0x119265bcb670836 0x25f430683e908be 0x32d435e445f9342) (w 0x32e6190862e88cb 0x13ba65dc67f0f51 0x283c25f4cbd8046 0x330607b8138997f)))))) (q (q (q (q (q (w 0x12ea1bcc37916b5 0x4bc6534b5b879a 0x15442508c7e994f 0x17a45a74cc38a36) (w 0xa341d84b4f8a4e 0x1664338428d86d6 0x331e1b388ba998b 0x1494062c0c502e5)) (q (w 0x1ca40b94cc9820e 0x148c33a8c009997 0xcac1838c229803 0x12ea666c4d10662) (w 0x240a667c1070a4a 0x206c20486c3196a 0x14942c14cd1892e 0x25f45514cd38ab2))) (q (q (w 0x335e2ad8c7e99ab 0xdb466cc53114a9 0x3376115833099b7 0x8da66fc1110635) (w 0x150c35a4ce18546 0x1e544be8bba99c7 0xedc27a84b911f6 0x2932672c3b50772)) (q (w 0x1b0a526c3bb076a 0x1dd41d84ce78c5a 0x33ae5ac87d499d3 0x33b60f980930311) (w 0x33be2ba83f109dd 0x2aaa3eac7750fa9 0x16d2555c3b5076e 0x180411b4cf187c2)))) (q (q (q (w 0x33d630585c499e7 0xee433e810d097d 0x2e5c5f94cf7876a 0xedc48185c90816) (w 0x33543ca4bf3876a 0x33e62f08ce299ab 0x181a67dc1dd02e5 0x16642da4cfd8552)) (q (w 0x17ae1b585ea99ff 0x3406173848b0c6d 0x18da526c67b1499 0x121c6684d0385c6) (w 0x135c47b87a70de6 0x15641dc83b709f2 0x34161b3831899a3 0x16da4dec9bd0d85))) (q (q (w 0x156c2c14d078422 0x342e127826a9a13 0xcfa686c24104c1 0x34461858d0f849a) (w 0x33862da8ce10b61 0xd0a689c24d04d5 0x8b42da4d1593fe 0x173c46585991a2f)) (q (w 0x243c36d890b1556 0x13e447f88f71802 0x1e9c4e4849709f6 0xee41db84dd0f46) (w 0xecc0ac88fb0276 0x2eda68cc15702a2 0x242c68dc55b090e 0x244c27d86d711fe))))) (q (q (q (q (w 0x23ec4408d190cfe 0xedc09d815902aa 0x1b2c15187f89103 0x16646508cb30b6a) (w 0x23fc47d867f1226 0x220448384fb09ea 0x228450d87f89a33 0xa8c2da4d1d920e)) (q (w 0x16644408ca11a3a 0x242c1c48cd09a3b 0x324c151863b0ff2 0x32842da88ff11f6) (w 0x220448384fb09ea 0x347448985991a32 0x244c553890e9103 0x334648586d70db6))) (q (q (w 0x25f455186d51225 0x2aac243877b17e6 0x19e41dc83b70b92 0x13e447b4bf39206) (w 0x244a5f9c88117e6 0x243c2918ce50dae 0x13e447b86790db6 0x22044818bf31216)) (q (w 0x2fce27a88fa9103 0x13ec47f48819102 0x135a440c88119cb 0x34661dc83b70ab6) (w 0x2aac48786db1215 0x347627d88ff1802 0x272460086d5121d 0x1b5c4858aab0efa)))) (q (q (q (w 0xee41db8aa31226 0x2aae67284f911ee 0x272427c8d1d11ed 0x2aac3d384970f46) (w 0x344c4654aab97e6 0x1a5c2e6803517e7 0x2aac440890307ca 0x173c5f9469789f2)) (q (w 0x1042d9863b1216 0xa225f9c599006a 0xcfc1a08309059a 0x241c450824d044e) (w 0x232c2e78cd0920f 0xf8422485b3120e 0x32cc2cc8bf3113e 0x13ec47d88ff0d2e))) (q (q (w 0x22841db8aab09ea 0x1a5e27c88f71102 0x2206115811d0659 0x8da450c73d0489) (w 0x8ac54d49078542 0x2fce274833e9557 0x1eba668c3670755 0x247c00b80110036)) (q (w 0x47409587ae923f 0xfdc05a89e499cb 0x3476161862293cb 0x347e12482eb04d9) (w 0x19d429186831311 0x348e02082369a43 0x34962d985b1053e 0xcb2693c59913a1))))))) (q (q (q (q (q (q (w 0x2aa694c3030262 0x2dd2695c1010226 0x6c3f04d2d8a46 0x214e4298011002e) (w 0x2482697c3490511 0x41408688730a86 0xf401882649a63 0x211e423831a9a67)) (q (w 0x9a269ac12b0271 0x9a6047822505de 0x341610082051a09 0x156433186f312cd) (w 0x81c102849b0cfe 0x22dc0ff8af88cc7 0x126c3fa8a509a6f 0x19fc2ac86750a46))) (q (q (w 0x13d427c88a9114a 0x34e610382050d06 0x14640a5860d0e39 0x205c2bf86bd0a42) (w 0x1fd43c686630f76 0x81c0038005040a 0x126c2ac88b5113a 0x226238ec67f14de)) (q (w 0x22dc0ff867d15f2 0x22523c6c6b701ee 0xff41fd8d271812 0xf9c57f84b91162) (w 0xe4c62f8cb287fb 0x1c5c2d4814b1162 0x12dc35a874f0bc2 0xd641fe85170a42)))) (q (q (q (w 0x259c69b88990632 0x25f44d0845f1776 0x23bc5ac89c912e2 0x8143e387bd0f76) (w 0x81c1008007000a 0x1adc07b88b5113a 0x1a0424d85590cfe 0x1614243871d0d0e)) (q (w 0x229424385590f1a 0x5ac27a84f91152 0x34e446086db117a 0x209404988948297) (w 0x161a2d4c2e705c6 0x1da238bc76113a6 0x1c76045809111f2 0x23bc3f98cb50c6d))) (q (q (w 0x1c7444a82590b9e 0x22c438b8d051132 0x121c33a852312da 0x1ac2d484f9114a) (w 0x22f407b82010406 0x231436a88c10dae 0x173c5e645a98296 0x226466e88950e2f)) (q (w 0x2d641d88d0506b2 0x1f1c458877511de 0x19d4291858712da 0x80427c88a5090e) (w 0x226411588b08e3b 0x2174291811112da 0x13e40fb826f114a 0xb8c41288950312))))) (q (q (q (q (w 0x16a438e82d305ce 0x1b5c36a88bd1182 0x3dc100814b118a 0x16a627d88ac8297) (w 0x19dc682414b8296 0x22a42438c9c8e3b 0x22f43c6c56109ea 0x1b7436d88c5115a)) (q (w 0x55443c813b0daa 0x25f41fe84d891f3 0x1ef43dd88ef1392 0x19d429185830f8e) (w 0x22b4452855b0936 0x13d427d84f91152 0x55443c88f91182 0x21720a5c14b0276))) (q (q (w 0x1ca466981730392 0x259c4be87bb0f56 0x23040e4c67f0ab2 0x34da1fec6630d06) (w 0x5e40bb80f70276 0x13645d384d691f3 0x1f1c604858507fe 0x1ca44be89a1173a)) (q (w 0x20c47c871f0e4a 0x2e9e2ac867f0d6e 0xff40e486751181 0x306c38a81188393) (w 0x1ca43dd881b02e6 0x14ac3d5897d0de6 0xc63f84db0a4e 0x156445a889d000e)))) (q (q (q (w 0xe33f8cc30d06 0x25841f1843f0c89 0x22543708aab05d6 0x145c2688041174e) (w 0x1e841958359096a 0x7fc63181311a52 0x1adc2bd8303116e 0x46646086830ab2)) (q (w 0xff6295836d0969 0x192c24c811910ba 0xc3c46086830006 0xe0e488a50ab2) (w 0xe2408cc24d0675 0x16143dd89a10d82 0x1b6c44a88bd090e 0x156433f8303174e))) (q (q (w 0x136c09d8d0e8393 0x121c2c287bb12fa 0x1b6c44a8659117a 0x19fc1818ba70392) (w 0x318c42e41c98ab2 0xeac559836d114a 0x207440d877513a6 0x258c3d2838912ca)) (q (w 0x72446080030276 0x19fc18188b703fe 0x2a2c3cb40038ab2 0xcec0ad82470ed2) (w 0xe2443c8963162a 0x136c32c896f1596 0x22dc0ff897d1342 0x1da20e4c67f0606)))))) (q (q (q (q (q (w 0x2a2c3cb832b01ca 0x258c58a833b048e 0x126618188b703fe 0x178445e862b17e1) (w 0xca435a86db0456 0x18ae45b81ff1516 0x6440d280c10759 0x73c0e580c18166)) (q (w 0x1cdc31583a110f2 0x106c3d5872d0e1a 0x192422c84db0ea6 0x1b0c4b78a290d02) (w 0x9dc00380050d82 0xc0c45a889d04f6 0x1dac24c83890cfe 0x145c2c284330f96))) (q (q (w 0x15640e487bb0b06 0x1cb438680c0834b 0x116c28387530836 0x142c285830866) (w 0x227413d8277000e 0x274c0e781cb116a 0x207440d87750e6e 0x34cc48840c18ac2)) (q (w 0x18ae02c826c8393 0x1b7445680c10349 0x1da40af88a90183 0x69609d81c90c56) (w 0x1da40e4c12b159d 0x1c56181815702a2 0x2092001c0030281 0x219c01c80d70912)))) (q (q (q (w 0x327409584791536 0x55c0a888a90ed2 0x1584001883d02b2 0x22544e786dd115a) (w 0x4ec43c88c5034a 0xb1416582bf0746 0xc0c3d287a10742 0x3045d441a58712)) (q (w 0x21e409d8389074e 0x1da40b388a902c2 0x1e5c181832b01ca 0x7fc45b81a51516) (w 0xb8c1c340c18d6e 0x22b436f88bd104b 0x47441e82030006 0x93444a80f70ed2))) (q (q (w 0x1b5446280c1067e 0x69454587970656 0x94c18181ff116e 0xc0c46280c1067e) (w 0x2a4437e40c18daa 0x80c41e83af0ede 0x2adc3b4496185c6 0x22544b0811d0e2a)) (q (w 0x30436d822b117a 0x2a2c3cb832b0652 0x22dc0ff8389034a 0xb8c27240c18606) (w 0x3943b4879706b2 0x225409d8b1501ee 0x20f436d88bd0932 0x2eb406089630e2a))))) (q (q (q (q (w 0x304181833b116e 0x5543c68878834b 0x22b445e8003107a 0x258c09d86dd0db6) (w 0x69436a88c5112a 0x12fa060c0c10932 0x5cc39089c9079a 0x231450d83791162)) (q (w 0x21e4454849b15da 0x19d40b08b1502ce 0x4c409788a50ed2 0x30446088b703fe) (w 0x69607280f70276 0x4ec1bccc5302e5 0x69442e836d01ee 0x2c541c480c11182))) (q (q (w 0x1e3614c8d328933 0x27244c18b730e1d 0x19d41b681730e42 0x1da409988a50a62) (w 0x3940d2885d0932 0x4ec06088c101ee 0x3c41a78292834b 0x166412887690512)) (q (w 0x22c458a833b046a 0x97c1d585cd0712 0x1c943938b9d0ee6 0x7fc101808302ee) (w 0xd6409c8201116e 0x69454d83030656 0x1ac47c44998276 0x28143b7826d175e)))) (q (q (q (w 0xe241a48a1b0756 0xc0c45b81ff0676 0x126444a824d06b2 0x69454d81390656) (w 0x121c53b41a58606 0xc0c0d28d0e8933 0x22c41e285b691f3 0x14c40418a5716a6)) (q (w 0xa9c46082010406 0x21741a48289053e 0xc0c5b8803701ee 0x23e444a80c112c6) (w 0x7fc0d287a5116e 0x1da612987688b6f 0x16dc45281230266 0x22dc0ff8b71006e))) (q (q (w 0xc0c19f87a50182 0x31b22dbc1a512c6 0x35a47cc07d05c2 0x1da20d9c0db0366) (w 0xcac3cb833f023e 0x1da60d283030b6e 0x274c29585610b05 0xeac36f8773115a)) (q (w 0x21744b0836d117a 0x23141cd88790ed2 0x7fc1188ae70512 0x23041c4816b116e) (w 0xcfc12688950182 0x1e9418185b70652 0x2fc22dbc1a512c6 0x178c2e583af0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1da6458867305c6 0x1b5c45680031189 0x16dc3b488bd0dbe 0x22541c480c11182) (w 0x258c181833f049a 0x330425e4003834a 0x1ef438a89c915ce 0x156c4b685831162)) (q (w 0x22a433a85230936 0x7fc27c84f5114a 0x23041818201116e 0x20f459388790182) (w 0x16a436b88bd0006 0x20f20d2c003107a 0x26722d4c00309f6 0x1fd457c879501ee))) (q (q (w 0x198c33f849b0276 0x229445486750a46 0x7fc10284f909ea 0xc41e8207116e) (w 0x23040d288c50d06 0xe2d488ad0182 0x27da060c1331219 0xf342d341a582ce)) (q (w 0x16a6095891083ff 0x8a42dbc03104d5 0x1c564d0896e8cc7 0x2f7a3b4c251139d) (w 0x136a3eac5250ac2 0x17d464d487993be 0x243611a83e0916f 0x27924b0c231145d)))) (q (q (q (w 0x16e427749cf8112 0x11241f045b98ce2 0x1a0c2ac86bc93bf 0x27de291899c93cb) (w 0x2efa124c24918c9 0x29de2e08a5788de 0xc44c8a070e39 0xc38e889896e7)) (q (w 0x8041018c0e974f 0x2eb627c883c8407 0x2ebe53086d71179 0x10325e6c7450405) (w 0xf141f485651832 0x17c43eb8ca10df2 0x20c2e685cf1162 0x178445a889d04e6))) (q (q (w 0x1a74281843b179a 0x23143418ab90fea 0x19dc1038205175e 0xd9c40a877d0eda) (w 0x1c745ac880f0eb2 0x9ce001889916e6 0x323a206c4f91149 0xeac305824d0712)) (q (w 0x2f344f288950877 0x22b436b88c506ce 0x1db400188990dbe 0x103441e8b73102a) (w 0x13dc34c8a48881b 0x106a281c40d114a 0xe661cc85570ece 0xeac2c28b4f0a36))))) (q (q (q (q (w 0x140c1b38ac9192e 0x9dc27b88ad090e 0x19dc45a889d04f6 0x1ef43b680031132) (w 0x2dcc20688bd114a 0xd9c21d89e4881b 0xc44c86d7118a 0x22545b988150eda)) (q (w 0x229427b88ad04e6 0xeac1cc858484e7 0x2b2464b851b0a4e 0x32cc30589e506ce) (w 0x22f42e484871162 0x9dc27b88ad04e6 0x226445a889d04f6 0x20543de876d0006))) (q (q (w 0x2eb420688a516e6 0x185c6334273914a 0x804102831e84ef 0x52c00188990cee) (w 0xc7e1f38d2684f7 0x13ec456852304f5 0x9cc001889906ce 0x148c36c88ac84f7)) (q (w 0x19dc3b08a25097a 0xc44c810d0936 0x20f400188990192 0x22643ac80c88733) (w 0xe64462440d8006 0x81420687f50d06 0x226424d8677040e 0x9cc13d883d0006)))) (q (q (q (w 0x9ee69388b084e7 0x20f21ccc5210909 0x814064831d0296 0xc44c867d0402) (w 0x1d7c5ce8716881b 0x10ee45e82e3081a 0x12cc242c4d309f9 0x230438bc6dd0a07)) (q (w 0xf3413d471d84e6 0x28945dd84bf07ce 0x52c3ac876112fa 0x226433e849b081a) (w 0x10ec44a871d0006 0x1b5436d88ad118a 0x52e13988c10dba 0x9ee13986dd1181))) (q (q (w 0x80c2e786db1179 0x199c2684203912a 0x3dc42e854319c6 0xf142f0835906ca) (w 0x169c2d28319063a 0x81c10082050cf6 0x1f1c5ac80031132 0x2a8a100c7bd12e2)) (q (w 0x1194693865907ce 0x229410082059162 0x1b5446285590296 0x9ec45682731182) (w 0x8063dd89a112fa 0x80c10085c90409 0x1eec477897d1342 0x22f424385850f8e)))))) (q (q (q (q (q (w 0x1b5446285590db6 0x9ec45682731182 0x52e0a588a5175a 0x2a8a100c4330a69) (w 0x80e60d84550cb2 0x2e9a102c309153d 0x22c4466880f16b2 0xd9c36b88bd0c9e)) (q (w 0x19fc46286d51182 0x81e00188990296 0xd04139c065177d 0x1874269824d1a4e) (w 0x22b41038cb30d96 0x52c33f88c50db2 0xb8c5108ba6840f 0x23041b38207112a))) (q (q (w 0x226436b88bd0daa 0x52c33f88c50006 0x81e1e28ca08297 0x148c341880f0d3d) (w 0x22b44628b5906ce 0x1b7c36b840d1182 0xc44c867d0db6 0x9ec27888a484f7)) (q (w 0x226213dc14b1152 0x22a2064c0030192 0x2b5a206c14b09e2 0x1b544628561029a) (w 0x161429185211182 0x4342438ac902e6 0x13cc27a88ad107a 0x22d444e8007000a)))) (q (q (q (w 0x52c45480031132 0x1034452827b117a 0xe3b089d30e4e 0xc20680c91149) (w 0xc27a883c8007 0x2112001c14b1152 0xeec2cb40058d2e 0x3262278cfc800f)) (q (w 0x33920a5ccf70009 0x3014002414d825a 0xeee0b189ce84f7 0x1a4a206c67b0ffd) (w 0x14b4613443b8d16 0x1a4e33e8ba08b2f 0x2dd234bc5cd17d9 0x17442f9471d8cea))) (q (q (w 0x27633c809c8be7 0xfe23b3c6751815 0x19cc5b743f98cf6 0x1ffe20e8c588faf) (w 0x21e222fc56508bd 0x156464e483d8cfe 0xc1e1838880908b 0x1d9a42ec67f13c9)) (q (w 0x11f422f47678a5a 0x1464290841a88bf 0xc0818be490f3 0x225622483e29103) (w 0xc7244cc08314f9 0x1d5425c489d843e 0x229650583168eab 0x2bfc25f8d2b10f1))))) (q (q (q (q (w 0x169a454c0030cfa 0x22b633d831d19d6 0x22c60b9899712cd 0x198434f8b030e1d) (w 0x2af245ac6750cb6 0x30a245ec4870bc6 0x1a2c33848c19286 0x256c5938890918b)) (q (w 0x136a4a1c8f310ae 0x22c6854997827e 0x1d3c3db8568939f 0xf242f285a28ad3) (w 0x12e23dbc65d0c96 0x260c4e4852d166a 0x288615b861493cb 0xc37187110229))) (q (q (w 0x15842ad8932822b 0x221c2ac889294fb 0x1b1c3384a7d94fa 0x2af64dc84d88d8f) (w 0x18da54bca971199 0xfe259ac2af056e 0xdac34f43f992e2 0xb2c1528d2e96df)) (q (w 0x7944f781bd037e 0xb2e39186c2854b 0x169421c85e713e9 0x1af2391c0030b4e) (w 0x20f25b9c6870ac6 0x27d25bac1430ace 0x2e8600185630aca 0x25ea5d3cae3101d)))) (q (q (q (w 0x19ac268497b85fe 0x2ebe0a18176975b 0x2f362c284330b05 0x2faa5e0c0031781) (w 0xc4804be58006 0x1b8e00186e29203 0x1b9a004c0030011 0xc59b46e78006)) (q (w 0x2ae00180aa966f 0x1bc2585c0031615 0xc51946f18006 0x1d5e00187569467) (w 0x1bba5b2c00316c9 0xc13e46ef8006 0x2416001890484fb 0x312a38dc0030e35))) (q (q (w 0xc4fa4beb8006 0x2fb60018c1c93eb 0x1c4a07cc00301f1 0xc61047138006) (w 0x30160018c8a97e3 0x211a604c003196d 0xc69548478006 0x302e23d89f48007)) (q (w 0x8ba607c3930755 0x13e4425422f8caa 0x8fa60ec4f11833 0x13d44244c218e8e) (w 0x1b6c4904c27922e 0x13e44904c299246 0x8bc5634c4b90aa 0xe4c2b086c10c92))))))) (q (q (q (q (q (q (w 0x276e4ed831898a7 0x72c0e6804f0155 0x3fe08781a301fe 0x6440e5804f0399) (w 0x3fc10081010006 0x106c37c87310f62 0x160c2c28bcd08b2 0x274c3b587330ba6)) (q (w 0x3840e5404f8ee6 0x2c2c3ef40e181be 0x2a8c22e83eb0c26 0x43e60e8c2681ff) (w 0x23da0d1c22f0c85 0x34640a588fb09e2 0x1db4027897d1392 0x1a2462983ab0ed6))) (q (q (w 0x1b0c4b28a290d82 0x2fca100c5610726 0x233c12685c51326 0x13c4659891b0432) (w 0x24c436d8bc68df3 0x1dcc4e985850df2 0x182c11786430756 0x191c2b083930d86)) (q (w 0x68a37cc2010cfe 0x80432383930ac2 0xf9c035840e8347 0x93453985c504d6) (w 0x167e3b785a10b3e 0x8641d5872f119e 0x32cc48d81a30422 0xe4c361860b09e2)))) (q (q (q (w 0x80432786470df2 0x167c46841a38ac2 0x84410c83ab0e5e 0x68c65989290c86) (w 0x1b0c305822f0df2 0x193c32385610726 0xcfa0d1c2010cfe 0x434563459f9326)) (q (w 0x9e42438bea8b43 0x148c22c804f04ea 0x2f242c18585179a 0xeac563877313a6) (w 0x168400286c30ba6 0x8bc10086470346 0x2962027c3930ac2 0x86446841a38b32))) (q (q (w 0x122441a42019252 0x20743ba83aa84eb 0x13e1c9804f04f3 0x70a2d0c0030835) (w 0x3401e8039033e 0x88437887388df3 0x1cc624382ca8443 0x2f7a39cc4870c6d)) (q (w 0x146462647b18ab2 0x5c3f747df8aa2 0x23ee49c801b0022 0x214a52cc0ab0835) (w 0x102a5e3c5450a76 0xc725e4c47b07d2 0xcc1334bdf8432 0x2c6442a4bf384da))))) (q (q (q (q (w 0x1aa432d81a89633 0x15ae339856a8d53 0xaa615482a70389 0x17145aac20b16a9) (w 0x26de4db85a2984f 0xc6418d80270441 0x27a637389e88443 0x452629c1431161)) (q (w 0x15445b3411581be 0x19fc5144c598aae 0xace15986129453 0xcf44fcc24713f1) (w 0x27e447e4c5f8682 0x286c36949f98682 0x19f41b28cde98cb 0x322e1e38a5898db))) (q (q (w 0x24b2647c13309a1 0x176c6494c9d8432 0x197c55f4cb78bba 0x33762ac8ca49983) (w 0x16fa66fc05d177d 0x17742ed85c100ce 0x33ae394817499cb 0x2cfa67bc9c90971)) (q (w 0xf8259fc34307ce 0x348c2d84cfd807e 0x13cc5df4d058b66 0x348e0aa83409a33) (w 0x1692695c3030675 0xe9a14ac291052a 0xdac4fa4d2f82aa 0x59451584ee9a6f)))) (q (q (q (w 0x34e604182629457 0xec269dc7570fc9 0x1bc439f4d3d862a 0x339468c85be9a7f) (w 0x24e42ee84290bb6 0x15642bf4429996e 0x43434945db890e 0x168c5cb840a8bbb)) (q (w 0x179c2f289f49273 0x32de1ac8c5c972f 0x2bfa672cbb10761 0x350634d8b039606) (w 0x350e10c867b0631 0xec452dca5b04c5 0x351e17f83189a8b 0x1a4a6a4c02917e1))) (q (q (w 0x31426a5c10d079a 0x2fb2628c3cd0a3e 0xb6c1314d4d8de2 0x56c0d34d4f842a) (w 0x161a0d3c4a90616 0x35462408413086e 0x161a6a9c0270b4d 0x305624083c9182a)) (q (w 0x104a61dc38d1875 0xb8c1d44d558106 0x161428d8bc49aaf 0x5140554d598b06) (w 0xd8434e4d5b827e 0xb7c1d44d5d8d0a 0x35861f58b0a9abf 0x1cea6b1c5210b0d)))))) (q (q (q (q (q (w 0xe345194d658dde 0x126c4f24d678722 0x27161e689c493cb 0x35a6037814502e9) (w 0x35ae097811f0f59 0x159426b845d18b5 0x1d4c3d985329adb 0x2ac628841a8a67)) (q (w 0x1ece2f7869c8ea7 0x97c13182af0489 0x35c602a825e9adf 0x252a342c6850d39) (w 0xfa420d4d738c5e 0x35de1db8d5b1aeb 0x35e61b1821d062d 0x2b9a3d9c36b0f65))) (q (q (w 0x10a4181833f0416 0x94c08e87ee9af7 0xcfc69a81391afb 0x35ee49f83031af6) (w 0x29626bfc127142d 0x2d926c0c3cf07d2 0x35fc43b4d839142 0x361e12985c29b0b)) (q (w 0x30de3408c370679 0x3626010802704c5 0x35ba6c2cd8510b1 0x11743174d8b8e76) (w 0xd8c18b4d8d88aa 0x1a241ca4d8f8426 0x1a26343841a872b 0x364636186c108ba)))) (q (q (q (w 0x1e0558753000d 0x18ca6c9c0b500d1 0x18ce16b8261056e 0x2d926cac617163d) (w 0x2d9a6cbc2dd05ae 0x21ba6ccc52d0a3e 0x351a29fc9350a7e 0xe3c5b24d4786c2)) (q (w 0xfac6c0438b8716 0x7d442d4d81878e 0x1360268d7083eb 0x1374028804904bd) (w 0x359c1d5404d809a 0xc5610983151ae3 0x132483c039120d 0x106c3c38003062a))) (q (q (w 0xc4618887f49b37 0x1fd6106820b0675 0x103a6cec6170b81 0x1ed26cfc3eb00e6) (w 0x368e0a88da182ae 0x2b3c09c820915ce 0x251c4ad83031536 0x369621488f310ae)) (q (w 0x32826d3c5ff046d 0xa224d8c8eb1362 0x10a454642898852 0x1fe621487f8951b) (w 0xdda05dc4290175 0x10a45b843778852 0x2a162148a8496e3 0x281254cc4291531))))) (q (q (q (q (w 0x10a450d4a058852 0x2a2e2148a8a9437 0x2b9a57cc42915f1 0x10a447e4ae78852) (w 0x46214801091fb 0x6a00bc429002d 0x10a4631401b8852 0xa9621482a498c7)) (q (w 0x319262fc42918bd 0x10a46134c658852 0x2d562148b54984f 0x27a2214c42913f1) (w 0x1fda4f4c00501be 0x5841a049f98022 0x140a481149b53 0x36b617186389b57))) (q (q (w 0x255a6d7c7a118c9 0x5c4fc4db185c6 0x17e42d949f98036 0x43443f4db3844e) (w 0xd9c3524db59076 0x36e632d83189b6f 0x36ee1ad83631465 0x36f6426810d11d1)) (q (w 0xcb26dfcdb90d3d 0x36ba6e0c20d0412 0x4344784daf8d16 0x4444214dc390aa) (w 0x213a6e2c9b51072 0x21b26e3c8eb021a 0x20820fac1f903ea 0x208a0fcc1ed03e6)))) (q (q (q (w 0x7e60fc885b03ee 0x370409c8daf1515 0x9b26d7c3031402 0x178c2d54dc985ea) (w 0x37361158cfe9b97 0x7641bb82e901a5 0x373e04f81bd038a 0x15a46e8c14302e5)) (q (w 0x140629685230a02 0x15a608d81250fdd 0x374e17582f10511 0x6fc05281950511) (w 0x12fa6eac377038a 0x8ac5a54dd78006 0xe841cd82889bb3 0x376e08989e88737))) (q (q (w 0x2322214ca1b0851 0x2d2a6eec8611afe 0x5c00e4ddf8446 0x16926f0c0110036) (w 0x64c1524de38422 0x47c09787e0854b 0xc2c3fb4de59072 0x2bfc4454de79a1e)) (q (w 0xd8c10e83189bd3 0x37b602c82649bd7 0x24226f7c3d514b1 0x343a6f8c3e71a4e) (w 0x19b44e84df38606 0x115420d4df59a1e 0x16145ee8bcd1ab6 0x37de1db85590216)))))))) (q (q (q (q (q (q (q (w 0xa226d4c24b1b51 0xe6c50c4df986ae 0x53c1524dfb9516 0x37f63478288854b) (w 0x322a691c24d1a45 0xe6c6174c8b879e 0x5843f74c2f96e2 0x4e46fd8dff82b6)) (q (w 0xc0c45789111402 0x3f408580aa9bf7 0x28640ad87e09c03 0x4e4545839b1b52) (w 0x20fc42b89111402 0x285c4374e038606 0x380c41d4e05928e 0x382630786be9c0f))) (q (q (w 0x103a152c0190549 0xe8450c4e0b8092 0x349c4d981a29433 0x383e18f8b289c1b) (w 0x3dc08881f50311 0xe6c59182889c23 0x384e18f84dc9647 0x18c270acbff0751)) (q (w 0x8346874e178c1e 0x35de6bb84d69c33 0x2c7429883711485 0x238e18188e29487) (w 0x386e1048a9b1135 0x23a444481550175 0x30ba70ece1b09f6 0x30be181832b0272)))) (q (q (q (w 0x6ec70fc29904cd 0xe6c0ed89690152 0x5840ad87f70676 0x7c470d824d1c43) (w 0x386c6178d0f1c47 0x29dc2e14e2581ee 0x584713c4d314ef 0x1b7c4d985c09c53)) (q (w 0x38a41638e2b8b86 0x19b412686b70a9e 0x223a712c1f11c4a 0x222c1ac8a870dbe) (w 0xc0c555832b0422 0x238a714c87f1536 0x38946e28e2d849a 0x159c70e86991c52))) (q (q (w 0x21b2712c0f70ab2 0x22244268c2f020e 0x386c70e8e2511d2 0x38762b3855901ee) (w 0x30bc712c6dd11e5 0x285c4484e2f9c36 0x37ec49e4e3190fe 0x38c471788e91bf7)) (q (w 0x56c083801c9c5f 0x36a41e589631c06 0x4e4196839b0452 0x3712701c0f70606) (w 0x41c7034e3389f6 0x38cc701885b09f6 0x2222701c0f71c36 0x38bc70188e91bf6))))) (q (q (q (q (w 0x3dc2ac85671c3a 0x1ac2f189b69bf7 0x9b44ac859507ce 0x252436f85c1184e) (w 0xcec1d182bf1212 0x2dc41b982470f42 0xc0c555832b0272 0x26de36c88f486e7)) (q (w 0x256a701ce1b06e6 0x23ca70eca170db2 0x387447a8e2f8daa 0x29f449f4e039c06) (w 0x2dc4123833b0746 0x38761818c2f0656 0x23d443f83a50231 0x19b419b8e269c6b))) (q (q (w 0x38de5a386369c4f 0x36a471a8e271385 0x23a42ad887f074a 0x134c7018e1d11ea) (w 0xa6450d4e039c36 0x216270ec33b04ca 0x28f471ac877020e 0x38b271cc0f715f2)) (q (w 0x2a6c1148e391b5e 0x348a6d7c54f01ee 0x23a42ad887f074a 0x36bc47a8dc51c66) (w 0x3dc70d8dfb1c06 0x36be59585a69a47 0x329436089470cae 0x2dc4123833b0712)))) (q (q (q (w 0x2aac33f8e1b142e 0x2a6c10883030656 0x56c00e4dfb81ee 0xdc7148531162a) (w 0x126c34c8aed1572 0xcac1ac8a9b0452 0x1adc57c813b0606 0x36bc4a34e2d9c36)) (q (w 0x216a6d7c6570dba 0x41c58a801d02b6 0x2b2c3608e070712 0x2aac71684fb1b5e) (w 0x260c54d82290422 0x25c4379881b1bf6 0x2be409d89670f46 0x19fc07b8e1b0d6e))) (q (q (w 0x14c4291886c9b5f 0x334c49e4e079572 0x334c4444e2d90ea 0x334c00e4e3b90b6) (w 0x38f60ab81510fde 0x38fe43681071099 0x325c439862d0759 0x38ec71e8e3f19a6)) (q (w 0xcec1c483a10d86 0x38b436d8a8b048e 0x206c6fd8daf1c0e 0x1dd44b889830f76) (w 0x1eac3d1897d0de6 0x8a41ac813b12ce 0xc0c54d832b15f2 0x1adc69180f71c36)))))) (q (q (q (q (q (w 0xcdc53b462d8cfe 0x38a40b08e230cda 0x126c269813b15da 0xe2412683409b5f) (w 0xfa43a988ea9bf7 0x259c26b8145063e 0x205c4e489e514d6 0x42c6fd8ca5102a)) (q (w 0x36bc27d884301fa 0x348c07b849b0d06 0x389431688e10cfe 0x4ec63f49e58c5a) (w 0x2a9c1f38df50cfe 0x259a6d7c49b0a46 0x19fc09d86ff8dfe 0x37ee47986db11e2))) (q (q (w 0x1ac53c8e0f1891 0x26ca703c1ed0312 0x343c4c98341059a 0x135a716c24d1bea) (w 0x1bcc4e989671bee 0x38b26fbc67f0936 0x36bc47986db1bf6 0x1adc69189e511d2)) (q (w 0x383c25c49e58c5a 0x14943de8aa51392 0x218c71988e919a6 0x18b624d862d13ca) (w 0x148c25a864f18fd 0xe8c4ad8373127e 0x91c3d2833b0276 0x285c195835916e2)))) (q (q (q (w 0x4621b9c3030936 0x4e41148e391436 0x3dc18183731536 0x12e470784d893cb) (w 0x1ef43dd89c912fa 0x2a9624d85231566 0x381a6d7c13b1c5e 0x33da5a6cced169a)) (q (w 0x2acc6d587bd0052 0x38bc24d8523154a 0x5ac6d78b4d10fe 0x23a40d088f501ee) (w 0xf9c4e84aa5936e 0x16644754b4d89b2 0x31fc3278705169a 0x1ef44c185230936))) (q (q (w 0x2d3655987bb12fa 0x27944db8aa50a05 0x3dc70d8d230c5a 0x2efc66f8d0a936f) (w 0x32cc69382270c3a 0x10a44e484b91652 0x14942c18daf0f7a 0x26dc4318e3311d2)) (q (w 0x348c31689e511ea 0x3dc70d849b09a6 0x18b60a18aec8853 0x377a4dbc4370a65) (w 0x27961d0839b16e2 0x126c6698525182d 0x118c32b8900954b 0x1a0c1b68806982f))))) (q (q (q (q (w 0x220c57687b8900f 0x5440ab83a31b42 0x91c3d2833b0276 0x2a6c5b88c2f0452) (w 0x49c6bf8c731c36 0x148c3d843a38606 0x2bb471488890f63 0x141c60b4c738936)) (q (w 0x73c56583950d86 0x25c440d83ad0396 0x1e8c37987750e6e 0x38c43d489670f56) (w 0x31cc4a3890f152a 0xab4123833b0712 0x30bc108835916e2 0x2aac50b8a9b0656))) (q (q (w 0x1adc18184d31c36 0x37b40b443ad8cfe 0x91c19d89e5057e 0x1fba60bc30316e2) (w 0x5435b87b11c56 0x230c141820f0416 0xc9c60b87f50712 0x4bc08f84d306fa)) (q (w 0x30be1cd81188f63 0xf3450885950b85 0x5a4445824b135e 0x126c2698aed185e) (w 0x88c108813b0606 0x19c41238dfc985f 0xf0c3da83c10676 0x1c8a639c1610736)))) (q (q (q (w 0x195c343860f0c1a 0x206c56583950d86 0x259c3d186f312e2 0x20ec36d856710aa) (w 0x19fc0028857109e 0x211405f80b28e47 0x10dc20d85330e1a 0x141c15d8463076a)) (q (w 0x72c0e784bf0d86 0x1cdc4e4881b02e2 0x1eac3d186f30e52 0x126c2b387a912ce) (w 0x1b7427e40b38cfe 0x1c8c0598891017f 0x5a40228b150712 0x8441118c2f18e6))) (q (q (w 0x1ec45a58dd909ce 0x4ec1d6811f025e 0xc0c21484d30966 0xeb624d83a30342) (w 0xe9c4f883c316a1 0x2be44f2811f025e 0x1e9419f820b0496 0xc0c35b83ad12c6)) (q (w 0x386c7018372875b 0x47c1938c1686e7 0x19c41238ad488c7 0x1ee41e183c10676) (w 0x2842283c1610736 0x25242e185951212 0x2c5412589af1436 0x844111850702d2))))))) (q (q (q (q (q (q (w 0x134c2318b4b1bb2 0x4bc08f83030936 0x1c041d287f488c7 0x118e2698463118e) (w 0x1ee45a5822315cd 0xcfc105824b16e2 0x47c09784630f4a 0x126c1d183ad06e6)) (q (w 0x1f521b9c3030852 0x220c00e87ef0726 0x5540a8815709f6 0x2efa1d6ca9b0452) (w 0x118e2e286dd0d9a 0x1e8431584d30966 0xdc1a48a8b140a 0x2a6c181832b0672))) (q (q (w 0x4642148373075a 0x1e341cd43ad8606 0x464315c3390a0f 0x5f409a87970e9a) (w 0x134c25983ad01ca 0x4d21d6c3730606 0xa1c6e087f51a5e 0xeb400c800f0506)) (q (w 0xa1e35b83730966 0x37ca1d6cc8b097d 0xf043384287850e 0x5440ab843b0786) (w 0x118a366c303147a 0x12cc4718a8b0f42 0x1b34181832b09a6 0x118e1268a9b0452)))) (q (q (q (w 0x1641a48a0504d9 0xcac2318b150496 0x118e1818e1b1536 0x4ac0bd8e1d0f71) (w 0x1b3619380e50606 0x1b3409a862b02d1 0x88c50d46cd81ca 0x1b343cb8b4b0f72)) (q (w 0x93407283030676 0xa1c23184d30966 0x55c09a46cd86e6 0x4d2380c0e50016) (w 0x1c04366800f02fa 0xdcc259846301ca 0x2a2c01b4287850e 0x1b6427e43738656))) (q (q (w 0xa1e1438df288c7 0x73a366c29f1c3d 0x1ca439b8171008e 0x159c05989670f56) (w 0xe041cd869910fe 0x19fc1a483891136 0x1c060eb8e20808f 0xcd419c889b0e8e)) (q (w 0x121c422470d8d6e 0x23c427d88e90e47 0x11c36d887f1086 0x226c38683810736) (w 0x1c361a4813b0342 0x1c3447a86cd1435 0x10a4143889b0672 0x134c0ab8a768673))))) (q (q (q (q (w 0x21fc1c980b28e1b 0x2ce09d804502c2 0x1fdc4c982c317e5 0x1a6438688430166) (w 0x226c21483810512 0xc2c33681a1050e 0xcec366878d8612 0x148c65d47b18672)) (q (w 0x21fc71188e90ab2 0xcdc1bb88f315da 0x10a424d87b1048e 0x91e09d82871136) (w 0xc2436686d50701 0x23d412683818676 0x91e1438339048e 0x3940aa862b026d))) (q (q (w 0x34cc4fe88428673 0xe9c3a382bf008e 0x226c25983490672 0x4da023c6b70276) (w 0x9940bdcd3302f6 0xcec3c6829f0532 0x3940d084b3008e 0x9342148287048e)) (q (w 0xa640bd8e1c808f 0xe0419a8a1b053e 0x934072889b0966 0xa1c123804711ea) (w 0x2bb4380887e808f 0xcd409d889b0936 0x23ac14a8d5e82f7 0x195c28281a313ea)))) (q (q (q (w 0x10dc305860d0c1e 0x12fc36186c1072a 0x1dd44e489711036 0x259c3d587a30de6) (w 0x238424d85671976 0x23cc36d88f10cfe 0x1fdc05481ba848f 0x56c1cd81db03ae)) (q (w 0x5ec123887f02c2 0xa1c44d84290712 0x29da023c0470276 0x134c576887f02c2) (w 0x5ee336813b0936 0x1c3442180b314ed 0x11c19d866d02f6 0x684143842909a6))) (q (q (w 0x23a45a688f2808f 0x1b5c36c88f10daa 0xa1c0238e0311ea 0x16da023c24d0276) (w 0x5541cd8137044a 0x2bb40bd887f0676 0x126c072813b1136 0x5f405f40b38966)) (q (w 0x134c25980b311e6 0x13f2059c047050e 0x23d436c80bf82fa 0xa1c26984b30166) (w 0x9b2023c24d008e 0xa2417880b399be 0x274416689b308de 0xc2433683411326)))))) (q (q (q (w 0x134c35b8137867e 0x5ee02382871136 0x23d4123c6cb1325 0xa1c19f834102f6) (w 0x23a2023c24d008e 0x126c55288071c4a 0xcec6d48e2682f7 0x156c43f83a51382)) (q (w 0x1c3c4e487bd072e 0x1b6436a88e911e6 0x218c0bd88f5049a 0xa1c214849b008e) (w 0x5ee5558e04808f 0x376460b837d1185 0x320c4a242658456 0x1b7436d888b126a))) (w 0x9944a387ad02c2 0x5ec097811f09a6 0x2878342 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,3791296844209622522729891358030568778274750468),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,13356032097),(18,138551150149788),(22,124521868339641412000743429),(27,9298019300196190748820),(33,13356032126),(35,51081396000781924192395316),(38,6937316980619277223369842771656711),(39,572010483016966175),(49,7010564481112278597672),(54,175930249445405),(58,107598678076773038304157764),(76,756695457309204614),(78,126034501659974905484714052),(80,2810153),(85,1842008532686258180),(86,117661972496481),(87,38386973864497125414797343),(88,515044718053547161499015979150),(89,7896134314484145922214),(93,815240603667447956),(95,1008923978503479445),(96,959366238378991749),(97,176479200354398),(98,3394583752915957235732),(99,2576168112700828905866535981408297),(100,138554573168781),(103,194065480187912),(112,10551960982613777358867),(113,309521886338974382107604516944),(115,684620819028484120),(124,168797668150216573936684183442075429158916),(127,465527381714181631174748481261899977211908),(135,5772050456),(138,163423802254450953630540414980),(140,12752142505),(155,9371909852684583452822),(156,99517749108884),(158,1261054626988498963),(160,8412530502476195242009),(165,186922681524277),(166,815235655193903188),(189,6678482544392066072604),(193,66499000599473590939918484),(195,3579060210201847570461),(206,309521886338974361763887595540),(209,15973785769),(210,118209446748295),(211,117108659953811),(212,562996686222671901),(213,3137893),(217,62870636581021727692275848),(228,1031423832416788613),(238,10367592633716290650132),(245,959354142341644435),(250,725163659088871452),(252,725163654659670032),(255,107598678058756990325923876),(256,8412679160296561352741),(257,7748752081750438591184983821000783),(258,9224227824150619873437),(259,15839567941),(272,419247151880939454853230208444748456411142),(279,1720444882952634419),(283,810742502202318980),(284,1026919682631073957),(285,1026915284316102788),(286,1026919682362613892),(287,1026919682631049348),(289,572017632325533727),(290,161631296610310),(291,140200551800998),(292,132504440135849),(299,137454121820307),(306,4645201692283175714049175869079676),(308,779215655408902277),(313,117661570228375),(314,1134986279256858705),(315,17114734818),(316,25703202876),(317,180326685499433),(318,1806001728584532012),(323,246392516776885091082189042828441887211607),(324,102266259734690),(326,14020966716627279904813),(329,137454121795771),(338,549711874266461908909560070291),(340,8744747577974843482260),(345,1648379043718479921),(355,999895335282401430),(357,314470926191642825358326612016),(360,8781442908838572581009),(370,508966136084504593),(379,194073801728008),(381,1080968925809049744),(387,1031423831812808851),(392,8376937259345317282531798990364709),(393,436899746759016496),(394,1000352270494106837875006152725),(395,1387141674136010772),(399,15369314375),(400,3137905),(422,1135011022027194523),(425,124258908332187),(426,4169401057654996279327),(441,57732886409689628006383764),(443,1139514621251829917),(444,279256163923705876),(445,9372085504066173853822),(447,4169401048307872243732),(449,187468410421256),(451,4169180355983011160084),(453,1783483730783207455),(458,14093884494344268242975),(459,1585335794821480477),(460,1585329197751640141),(461,105014904504479),(462,1720444885033213983),(463,14966907031),(465,54710129044208143959736372),(470,462803294968573464477194288853483801165830),(473,80273342496835),(477,968366839288701063),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(485,104465551319193),(495,107598678076773038303895588),(496,116561924366468),(497,125358017388676),(498,125358554259588),(503,1468220762757849094),(508,1032535084037082625523725967380),(510,4612235521360111845405),(515,28186214448),(516,12101573074642400837702),(518,107598382910851808959569961),(525,15053020595190753755202),(527,923326993851793540),(529,125909249663140),(530,932334193106534532),(533,986377388634980484),(534,119860593524899),(536,1477288986652753928),(541,1148555905836744852),(542,175925887311889),(546,38387896309796550080167998),(555,3579091739243838619656),(559,1860056472676393039),(561,140202095575192),(562,115460864954007075964067934),(578,123159530635351),(587,3481929),(588,4169432588352093732872),(599,9224371956933029240979),(600,981902380739747986),(602,37783433390982036238073916),(605,1531274456545656852),(608,309521885785468468857410125844),(609,131956697014313),(620,1540282755446259734),(623,1265563178176659478),(626,270242367599198228),(627,12617949347),(630,1337626268631859208),(640,3122275850878552997594601889804449985849401364),(641,123155503571029),(643,472950222987739239763055648901),(644,126941712488478997090025498),(647,9371954918370892693659),(665,2515281263158786803703400460992540),(671,9335079443514820132892),(682,959366238378893373),(692,8264848494286016135264),(693,37782916814591228576940092),(715,1878069770868924493),(719,15973269654),(720,2150158272886700134584118252052486),(724,99517144965253),(732,75566682269498885455364246),(733,115154169283443240294711316),(748,9298240007366002417800),(749,12987079847173117673559),(750,15384967400829514850329),(751,1144052860663316666),(757,14020088513050675388461),(760,13429734148748914294828),(761,307042076661112988414421516332),(769,28186230832),(770,1080994217999302828),(771,1135039063399170220),(772,1135037413527748780),(777,1648379043718479918),(778,1648386740299874350),(785,1144046262788145326),(790,4686035992509906411545),(793,7464659628803211030386869069488136),(801,4279923881266418958372),(806,226505905651792),(817,815244452427899013),(834,14020088509751603200059),(836,123315119627687931564097602),(841,15384967400829514850324),(843,12101519022650443505689),(852,562997787881807901),(853,180871340670984),(865,1720444884026638398),(866,572017632124321840),(867,1148549311787319474),(868,113260906135695),(881,1751936540138848260),(882,176478126571600),(883,1769950938648330244),(884,3121495),(885,10920940892388331929625),(886,66497856775239681491239059),(887,1769972931565568044),(888,1823994134176776196),(889,3514711),(890,103366241001619),(891,139100368904339),(892,544759510679549850211432243333),(893,9371909852130196578344),(894,10920981424784978264089),(895,35667481079693065753108502),(897,11843318661460032880688),(898,114852565098911132782731356),(899,3350793),(900,89464348029142593159110694),(901,3318029),(905,207993875794555023565875363844),(906,1860056471401291838),(907,139098422173781),(908,3579091732646768853000),(909,25994340227052891329839108),(910,15385147558010427047996),(913,4685981954812271648790),(915,3514649),(916,3547417),(919,4612235521360849780796),(920,314470926191642827008533577776),(921,3383583),(922,2393574425531799634093971609985046),(923,3547423),(924,13577312605488242499632),(926,3252519),(928,3350823),(931,139650795937950),(932,15369552038),(934,963857191877664901),(935,14499618272979467206722),(936,1144046262788169902),(937,3791296844209622527681651515172089877871247364),(938,287233524580101964751369175048),(939,1842030525603495980),(941,116558500905044),(942,15200626079025605509190),(945,115154464449364470646194244),(947,15385147564608570695757),(948,15973785775),(954,3547457),(955,287234733948715500241504845860),(959,3023177),(960,37783433377473435774976036),(961,1135012122142802076),(963,14942340130748496445506),(964,124826092304153396034289690),(965,103366241173637),(967,3318109),(968,80273342496875),(969,756685010740740136),(971,12617949317),(972,125352782299236),(974,572025877991653407),(976,16040476847),(978,12148138134),(980,292188911588520833979833827348),(982,1026900988382969956),(983,954843394345042004),(985,14020088513050675290157),(986,1134987379439861884),(987,13134590744420476936269),(988,1143994578694602878),(993,12544240880419607183380),(994,1080944183911415920),(996,963850593599782998),(998,9297861642867715055701),(999,3449189),(1000,3481957),(1003,940942028867007175288410374204),(1007,35062427847049946270941204),(1008,684627416702812184),(1014,3481969),(1015,1008886589873487968),(1018,1556643),(1019,810728206269186100),(1020,12752093334),(1021,34155880916661281571020838),(1022,7748667831708851914846762539794462),(1023,5111763974927156791759565879345288),(1024,126034354072493372836585513),(1026,38388006981253793082736700),(1027,38388006981247195207147540),(1032,314474553190377023139033096212),(1033,138548934582325),(1042,508929300431577108),(1054,115465033918161135642271766),(1058,4685909891720205819926),(1059,419247152002633912475140212974032112369668),(1065,981897982155882520),(1070,14093884498193632993367),(1075,8412530547011919970441),(1084,123314344747336099095494722),(1088,14942159953224739758086),(1089,711649014467035166),(1098,130307430326404),(1100,83572547723273),(1102,93091568209844249846513669),(1103,887298197302730884),(1104,218256145440774),(1105,562996686222655517),(1106,1535760461839237140),(1108,462801633332184016474644802299873380966406),(1110,257522057164172478927826354196),(1112,35666780058377316552851476),(1114,37782326446705681365180436),(1115,139104396026020),(1117,4612194980714644938793),(1118,37783212016544552065925180),(1120,1026940575633997924),(1122,1148557008368713906),(1126,14020088513050473963580),(1132,62870636653085369849487502),(1143,3547433),(1148,279245718563225617),(1149,1008926177124515936),(1150,1148515773058400406),(1152,3969690553638714945877731433676775144420655140),(1154,983027758704023976657954193412),(1155,98967322140813),(1156,1144039658134085701),(1158,8449563661043385147557),(1160,99517144924293),(1162,98966516506685),(1167,981901280825409620),(1174,4612194980717128228900),(1180,287234733948715503539704086596),(1185,9297726534875873525784),(1190,6161680929068318793736),(1192,3579091732646768836616),(1194,1144034165945630846),(1198,2892073),(1199,2892057),(1200,1139536614974202029),(1201,12752167062),(1202,14093884498194169839678),(1203,12618104422856248696854),(1204,6383316631413488566420),(1205,940937193163764747767149928516),(1206,4612194980716792684580),(1207,1720444882952806462),(1208,3416421),(1209,3023205),(1210,3468379737509561810952),(1211,3579060201952221798408),(1212,12618009843414641926169),(1213,93091568137790504703533081),(1214,3383639),(1215,2810185),(1216,38388006841633956014825492),(1217,3416445),(1218,3121505),(1219,14130777986341454708796),(1220,37783433390988083753369692),(1221,4612235513113774637133),(1222,7564052382712138514580),(1223,14020088509750529458227),(1224,131401304367238),(1225,15973376166),(1226,544759509646406076895413289100),(1227,103367511432038389123325971),(1228,10367601645863683375126),(1229,1540282755446104086),(1230,12544308438262644121620),(1231,38388006850642804537008153),(1232,3383679),(1233,3137917),(1234,38388006981251043833643039),(1235,56826191963905616159858828),(1236,38388006981253792948256799),(1237,2535603292889062664220725840937040),(1238,69277554843729),(1239,13356122247),(1240,7231934393004308856884),(1241,1144046262788087982),(1242,810733700538114069),(1243,2515281263158786803703399991230492),(1244,2892119),(1245,38387896309803697107091548),(1246,4685968444013859700798),(1247,3449141),(1248,140198873915542),(1249,140199075242134),(1250,107598678058756989453492260),(1251,140199679221910),(1252,3416405),(1253,2892117),(1254,1544788004811014224),(1255,92919739654279),(1256,15168225449),(1257,3514721),(1258,2892097),(1259,176478126587984),(1260,12752142511),(1261,11843332145867213127716),(1262,3449173),(1263,130306356584580),(1264,12751913107),(1265,2892085),(1267,2810177),(1268,1106912743459423043588),(1269,57429843203460139597349006),(1270,689132662241525788),(1271,67101249760377172994998414),(1273,188572754493520),(1274,262470492037476332793191841836),(1275,102763306875732796166021140),(1276,981897982156111924),(1277,10920927384338228887560),(1279,21476401200),(1280,12617949332),(1281,1032479775865302696979031826500),(1282,105015844151461),(1283,3416373),(1284,10367592619970448998420),(1285,2793781),(1286,287227781813447336650000859156),(1287,103065206253218178899132484),(1288,2353017036080758018233946767392788),(1289,187473242849360),(1290,15973531817),(1291,139100368904340),(1292,96218610131094),(1293,140200551743650),(1294,3137857),(1295,140199679221913),(1296,1648386740299874343),(1297,35062427851552446051024916),(1298,3514709),(1299,25692699239112873404039188),(1300,14093884482799195054142),(1301,999917328065151135),(1302,9335052421375286984858),(1303,1139536614974136484),(1304,12544308434413078077460),(1305,1819512527466643500),(1306,84631485896109622806388758),(1307,945889557857612051978509598742),(1308,1335446),(1309,15200626083974682902576),(1310,1143998428126150782),(1311,3121461),(1312,13171484235866900856880),(1313,309521886338974375509729124381),(1314,4169419057209629024276),(1315,1031448573777313925),(1316,138554573062271),(1317,111225344864159680812154889),(1318,13134550210372281212969),(1319,139100368904325),(1320,226505905651804),(1321,3121473),(1322,4686036008453496356924),(1323,131406002446470),(1324,262470492037476332790507159556),(1325,11843278096073809494024),(1326,841868142127126952721036771348),(1327,5152286701149998147341654684778638),(1328,175929444237353),(1329,1017933926738911410),(1330,14020088513050675347509),(1331,277332120402534598015944507438),(1332,2576143351784164678439316857831487),(1333,3449175),(1334,3137879),(1335,4686022498754461564959),(1336,175930383663135),(1337,3449161),(1338,2892105),(1339,124259176595590),(1340,3837359668177857462280),(1341,544750442628953971534915158044),(1342,1144031963700273247),(1343,14757962747159198941214),(1344,175930384293947),(1345,35666890770370808653692998),(1346,9298240002969432588484),(1347,38388006967745192619638820),(1348,37783433390982036103757884),(1349,1139514621721690274),(1350,76171182104325592368906373),(1351,128452648465125391567962148),(1352,3449129),(1353,124252263604263),(1354,9372081014208897974367),(1355,63145550647122476797166260155119534116),(1356,1139510223205359764),(1357,12148048020),(1358,62870046267194771252543621),(1359,75564874335441879278280861),(1360,14094330355655180345406),(1361,12618144956902162448454),(1362,38387674854286575228133396),(1363,4686035998007800537158),(1364,15167725703),(1365,125906229469332),(1366,99517748191253),(1367,1069618581506773910340428619824),(1368,106397278614312723568787504),(1369,1585335794821480533),(1370,124806717800596),(1371,11946606727),(1372,14020097521899197399100),(1373,193521630584926),(1374,1589822351347335190),(1375,13134536697924198768681),(1376,37783433354950489835978772),(1377,122408425186410819356295234),(1378,67102393539577835217404049),(1379,4279923881266418958356),(1380,193521630584924),(1381,1720444884831887391),(1382,9371972909676570591382),(1383,1031423832416747653),(1384,1148555359906676895),(1385,287233524321834030322677874696),(1386,1148555905367113890),(1387,119688342092277903713206338),(1388,563017030878797872),(1389,4169401048307872350216),(1390,131951059410985),(1391,1017928977191755954),(1392,4169401061503958065160),(1393,238048428654640),(1394,114852565098911132782338093),(1395,1148517422325842070),(1396,66497856797758229383905413),(1397,594261999571081930159554084889),(1398,4686035992509906411542),(1399,3514697),(1400,2695465),(1401,1080961229026295973),(1402,51180065045998698006471043430981451817),(1403,7047444454062500708488),(1404,1144013822027284628),(1405,153941761531912),(1406,1585329197751713809),(1407,1531279404817883218),(1408,12138480064792407605268),(1409,1715926989540073554),(1410,563000536660877337),(1411,8855121781692070961176),(1412,17114218671),(1413,1787965337157812228),(1414,15532680978203457241108),(1415,4612100396326377136148),(1416,66497856775238581375606917),(1417,228701170245652),(1418,12752167047),(1419,11946811551),(1420,1080947483116970008),(1421,13577880128860883583024),(1422,12544348966810663952413),(1423,15973785798),(1424,12101519014403300991001),(1425,549697972062271710891632468118),(1426,126035128867289459990429732),(1427,140199880548505),(1428,1026919676791791668),(1429,1135032458745126981),(1430,10367606130769331109908),(1431,140204644991088),(1432,945836970728197497618478645288),(1433,153941761531924),(1434,13577312602188096593959),(1435,262468981064678267941168398340),(1436,125355601207437),(1437,841868446055898499884641828884),(1438,12544240884268098887705),(1439,103370500236973927715029079),(1440,12101573072442370629640),(1441,12101573076292473487368),(1442,125909248548901),(1443,3023201),(1444,35062427820024499074736153),(1445,12617949348),(1447,4612208498113080041532),(1449,3394583752915957219336),(1450,102266125492391),(1451,12101573072442370629657),(1452,3547445),(1453,1531279404817883156),(1454,3837359667078345818120),(1455,563003285439946777),(1456,54407860551667615931891737),(1457,17113776240),(1458,1783483730447679532),(1459,14610298737421724516418),(1460,3394583752916225695752),(1461,4612222006162847604756),(1462,15200680126069894455316),(1463,14020088513050675216429),(1464,851279847053607069),(1465,14093884494345342246999),(1466,115465033918161135172050969),(1467,34156139369260889183748144),(1468,1261037034399662085),(1469,8855193813449732988937),(1470,8456732784),(1471,959366236432547868),(1472,4169419077553211744326),(1473,102762974748764479068676164),(1474,12147916837),(1475,881468017325287038254517600324),(1476,15975348768584749056008),(1477,9408830389920510238877),(1478,27917778992),(1479,12752166935),(1480,107600485893721058859302980),(1481,35062427820024499074736148),(1482,2531609),(1483,2292182188181463838263381710028846),(1484,968382781602914387),(1485,10920981453922841731110),(1486,3481897),(1487,163279154626568),(1488,2576128491667288936085707345477676),(1489,15975263202941212065817),(1490,10921224649951651635236),(1491,209461126332464),(1492,1026924081684324520),(1493,35062243352584858605109268),(1494,1022438075987951764),(1495,1261055726500126728),(1496,176473294143496),(1497,176473294159892),(1498,279249566853939220),(1499,3579091736498750930966),(1500,153941762449433),(1501,12618144956902162473030),(1502,76472122102460217629556876),(1503,117661570228358),(1504,7748194942241508022846698342170668),(1505,176473294159880),(1506,123314603042287727034376258),(1507,9335047910074916995096),(1508,12101532540046865457220),(1509,1657386792460812336),(1510,193520556818509),(1511,11843025890646184722440),(1512,153934379556886),(1513,7932901679850289528979),(1514,1477290084553752584),(1515,25568968752),(1516,4686004472810677379134),(1517,1585336894333083677),(1518,1585336894333083733),(1519,93091568209844249846685716),(1520,13171497736768634634308),(1521,1080995314088083621),(1522,285878490688006548379526843899278375733444131217063980),(1523,61150491679154695724429164440912732168),(1524,18858098736),(1525,519972560421519405021911862392804667146284),(1526,1819512527466668073),(1527,31433584114150981452873736),(1528,207993875794555024665588318212),(1529,96768366002309),(1530,1585335794821406800),(1531,14020097521898996146236),(1532,940910600596194861120471334972),(1533,1711436585663029340),(1534,1711436585662906427),(1535,14093884496544902029359),(1536,1531292599292960835),(1537,881448370804924729784841445381),(1538,37726427271556092952993696872520710163372324667436),(1539,13134604256868827963428),(1540,465525886210949823445525536671426419040260),(1541,2150175605558518084890695901233196),(1542,1261054627659587589),(1543,175930383761439),(1544,107598678058756989990314020),(1545,1720444884563615838),(1546,881519697723429898089327763533),(1548,117662039064600),(1549,115465402853049208513765455),(1550,14294892568),(1551,12101532540046328512520),(1552,76775202121113060097900676),(1553,108312969494662),(1554,15385107021765288689684),(1555,1071965575448985769),(1556,116556554960980),(1557,63145712906401119509957550318031568940),(1558,89464348029139843910148101),(1560,76170185763930494244798588),(1561,31433842382078812268691464),(1562,8117535783463230546077),(1563,115461676840445293947175006),(1564,1783487032539594798),(1565,1720444884563640379),(1566,72845418376549429549342860),(1567,1085485721589112977),(1568,2271899778577775274351287710793772),(1569,1837530228068040750),(1570,16175087791),(1571,981902380337037398),(1572,3837359668177857445896),(1573,131948912214040),(1574,35062427860563493932122132),(1575,10921224649951181832200),(1576,12544348983854369562709),(1577,35666780058377316955529236),(1578,14094388902452215595102),(1579,15237582629114894729278),(1580,119687567288493311217205314),(1581,14093884498194169970782),(1582,1026924081281597608),(1583,855778498543108246),(1584,130857051938942),(1585,7859128224801036189853),(1586,9408965508355497230498),(1587,17114710242),(1588,1085485719441686679),(1589,193520556818449),(1590,1387155418031472669),(1591,12147204133),(1592,470471925389291357424700301320),(1594,314472437016799384173266837526),(1595,15680241429891131244592),(1596,53801036174867897788866568),(1597,125907236061293),(1598,12618126954048994861078),(1599,35666890770370808653692950),(1600,109413353570401),(1602,34156213156237184021954608),(1603,37178822821652089652568086),(1604,8412530547011919970436),(1605,262470492295739758674184388614),(1606,990912328840544404),(1607,8117526774614708363397),(1608,1085493419445756077),(1609,15973761121),(1610,15167512673),(1611,1585320400987488287),(1612,97868280225945),(1613,15839568036),(1614,37783101282034714451288105),(1615,5903665252851260727429),(1616,15839568068),(1617,15369535597),(1618,14093884498192559169598),(1619,6678478045741919027240),(1620,64684099178486409255338118),(1621,7859128219301800099880),(1622,15369552007),(1623,15369388167),(1624,11946680455),(1625,15973785697),(1626,15368839265),(1627,1026920232386887741),(1628,14130714927699797540944),(1630,8191322758106854899809),(1631,2353026940507877405000005461770260),(1632,13134536681430517702697),(1633,4612217496515839189014),(1634,137454323122354),(1635,563012082606710825),(1636,3579051193653321211926),(1637,238045945315348),(1638,66498779337639292866560134),(1639,12544222866020157857817),(1640,175930249560117),(1641,12987079838376353505309),(1642,12581251468754743345222),(1643,35666890761360860283920406),(1644,38388006981247193865224221),(1645,4686036008453026594845),(1646,14093884498192760496190),(1647,117661570228361),(1648,8449626707038980866180),(1649,9335178530960543547549),(1650,270242367599181832),(1651,115457101755150248786247729),(1652,29058629680),(1653,1950072384023330824),(1655,968389382498410646),(1656,8449626715836684468356),(1657,71637304344289428509073540),(1658,13288915055),(1660,9335178518314481852525),(1661,35061985084649331207880724),(1662,116561924366485),(1663,15369535652),(1664,1657386792662138897),(1665,13577312605488242360361),(1666,8707894651362471149736),(1667,129757741613093),(1668,1585320401323089951),(1670,10921224649951651635208),(1671,11946762390),(1672,11342626963),(1673,11342741640),(1674,1441249748434731056),(1675,1031448572636504197),(1676,123708884181126),(1677,4169401057655667286038),(1678,1144046262788145329),(1679,132502896582792),(1680,4686036004055785652309),(1682,8707894651363075195048),(1683,15369552041),(1684,117110136406173),(1685,12752167078),(1686,126035128903314407644758076),(1688,76473413523137769741950997),(1690,815249400700018821),(1691,2535563670948496279326199804018734),(1692,10920940892388331913241),(1693,1652879341253935148),(1694,1441181021038223381),(1695,1328598175166021636),(1696,309521886338974384306493497426),(1697,11363649245956354228265),(1698,3837193009700259790856),(1699,11363757363134139375652),(1700,207994783005536658841307095046),(1701,15385039467769401614361),(1702,262463237744567271133242507268),(1703,10920940921525658525704),(1704,12987985065750416695304),(1705,881448370657337264748827418629),(1706,12101532530699741241369),(1707,1441214007326769193),(1708,1010265462141191375150966882370),(1709,15089828501747556081668),(1710,14020088509751603191861),(1712,14647106646730057334788),(1713,1585320400853270605),(1714,1328620168083259436),(1715,1819524075560099884),(1716,10330568516986596392967),(1717,8412530535465772695652),(1718,945889557857643590370040889423),(1719,89471357805394803795492870),(1720,14906410433264178659372),(1721,111230030337156604477898832),(1722,123314344715807602564980802),(1723,465525886210949823445525554685822177042436),(1724,1387164214124453908),(1725,8264956580677140070496),(1726,67706524371959177051930720),(1727,139100368904345),(1728,262470492369558261266127536146),(1729,3910970977696532979718),(1730,9372085499664435216408),(1731,15168225415),(1732,10920940892388331790341),(1733,118485651263122198826647558),(1734,13577312604388730724423),(1735,1387137825308483604),(1736,67798375979971741657494453086925111358),(1737,59847953106111429574983815),(1738,140203907653830),(1739,14610330271413866733609),(1740,119688268305299409180672066),(1741,140706710845975470354440154040564399972346004449486303833373351957),(1742,140203907629222),(1743,12101532534548031938567),(1744,9297848146915528573052),(1745,1134991228871409788),(1746,76167787439489185514684440),(1747,76473302878739515617616004),(1750,13577312604388730732585),(1752,1135039055814598697),(1753,1085493419445690537),(1754,6641539518845151330325),(1755,14020088509751603462197),(1756,11363748355934951743524),(1757,1819512527668027438),(1758,8264952076524132671509),(1759,940927521757207821935511511076),(1760,12148039828),(1761,8855247886883912065045),(1762,810733705034899477),(1763,8412526029114077519893),(1764,1085460430070096008),(1765,881451091183207301929778053156),(1766,125907236200617),(1767,2821343744180241810753128682455294829202047109),(1768,1261055726500126740),(1769,1085469776657326242),(1770,5131994375935408803559223275454609),(1771,8296347362182232346630691140050950),(1772,125906699329705),(1773,25691629156803867679301638),(1774,9334809190150560874524),(1776,981897982155915292),(1777,107600485893723258083909730),(1778,6678405983748827086872),(1779,6641589057344829947956),(1780,102767107094160415769903134),(1781,11363716822490753155117),(1783,17614319690375003757757909580850020358),(1784,9371707167056415219781),(1785,12148088982),(1786,13288939670),(1787,8701468188776658409987367395074069),(1788,619027450555899340452879679642),(1791,1008893737839919200),(1792,15089819494548301324294),(1796,115457101795695841719599151),(1797,12101532525202182955015),(1798,1144046262116794537),(1800,378854991757508693059210297365),(1801,103371606947009767462813718),(1802,945882908765622199109019992111),(1803,111225861386506744799559727),(1804,11342733462),(1814,139654084239510),(1815,140199813152820),(1818,9371648634557662142485),(1819,13023910283276955811888),(1820,628928249827758455618898927637),(1821,871577493332679891421682638878),(1823,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465863 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c5b88dd91ad5 0xa1c3d2833f0416 0xc0c0d083a302f6 0xa1e36e894682f7) (w 0xa5609a824d0cc5 0xa1c55584fb01ca 0x149463f42878966 0x126c43789350ab2)) (q (w 0x2aaa19ac6790c8e 0x4ec1438335017e 0x12cc33a867909a6 0x19d433c817b1be6) (w 0x2fe24d86470c92 0x16a418389cf0785 0x1b7435884fd0b66 0xa520bdc22b1bb2))) (q (q (w 0x2aac072817d04ca 0x61423142658f32 0xe144ad829904de 0x37641a48a8b16e2) (w 0x82c3cc8aab0456 0x9944b187a5067e 0x134c25980bf0606 0x28ba05fc6790cea)) (q (w 0xc7c26b4265844e 0x1564232881714d6 0x1b7436a88e911ea 0x19e405f88f311d6) (w 0x11c32386490cea 0x186c2e040478936 0x6660cc8288817f 0xa1e57f84871425)))) (q (q (q (w 0x1a7a14ac44707c1 0x22c3da43079606 0x53c445408b8122 0x277c2d9414f8f5a) (w 0xcd65858c58863f 0x1fca143c525050d 0x2f842d343398eea 0x272c57f43818cf2)) (q (w 0x21cc2928cd3070b 0x272c2ed43a38936 0x2a8a21bcaff0853 0x32fa231c5db1372) (w 0x33ac3d545058cf2 0x16cc01f89de8b53 0x88c14445b78b6a 0xc161958331060a))) (q (q (w 0x148c5d5462b96e2 0x14f400d46cd8cea 0x283c25c47018a6e 0x1c3e19c83ae8e1b) (w 0x1e3622f877b1791 0x5da3d8c729175d 0x1f5603f82e717d2 0x1042471c3e11509)) (q (w 0xf9c3a449b9892e 0x271c44749cb8482 0x2bfa4efc13b0286 0xf3438649e5944a) (w 0x27c636b895a8e1b 0x2ca0c5c18b0395 0xc244c9846f1ba6 0x2ce1268d0f1bea))))) (q (q (q (q (w 0x87c42383911c29 0x1e7c5ac83171af2 0x12fc349876d102a 0x40400341cb8cfa) (w 0x12fc2d18d8d07d6 0x27743e787ed09ba 0x200c404880b12fa 0x19f43c088cd043e)) (q (w 0x178c2b5852d079a 0xfac3a940078936 0x28943f484dd1b1a 0x1f2c3e9897112fa) (w 0x14142d181010226 0x15ac29680070cae 0x178c33e849b079a 0x259c6c68500800f))) (q (q (w 0x25f43f6872709ba 0xc6c3ac875f0ec2 0x15ae665880e8a03 0x15ac532865b0a01) (w 0x4341b3867d0936 0x18c2280c047160a 0x356c16c841b0c22 0x1fb410f821d108e)) (q (w 0x203c40585bb16b2 0xb6470b45bb828a 0x27d41f684d68c23 0xbfc30888471742) (w 0x1c40ba47538636 0x72c3908781828a 0x27f624d83cd1a96 0x1b644ac8a0f8d06)))) (q (q (q (w 0x1b7c02383671216 0x2aae09d8e2c9427 0xc3c6e18a1310a9 0x382a509c0470dbe) (w 0xf340038ddb07d6 0x20244ee814b14e6 0x200c4d0839d021a 0x43442c8367119a)) (q (w 0x16ec2b54b03808e 0x147c1ea875310b2 0x2b0426084bf1af2 0x27743f6814b1606) (w 0x20244058b5912fa 0x126c466880f1006 0x11c2f183670cfa 0x2164555850087ab))) (q (q (w 0x178c1ea86831226 0x1b7c36c84fb1426 0x1f3c48485a287ab 0x25642f188cd1012) (w 0xf5432786510cfe 0xd9c36f86d90cfa 0xf9c26b43d5808e 0x224454a8c528983)) (q (w 0x16ee4ad867f09a6 0x256c33f890f13f9 0x27f636c8047021a 0x1d845128b2b097d) (w 0x126c4fe865b0636 0x215c023810d0cfa 0x4da4fec3d509f6 0x2cac67d4a13849a)))))) (q (q (q (q (q (w 0x43433e849b152b 0x284418887949607 0x2d92188c67d097e 0x22742ce8b0b0c22) (w 0x197c5ac87ed063a 0x4fc0a2879f0f36 0x2cac58184bf0622 0x19fc487867d0936)) (q (w 0x13ec42b810d12b6 0x1b641ea86df12ae 0x11c4fe835b06c6 0xb643078a4a8b3b) (w 0x1fb44fa817509ba 0x1794394897d08be 0x14143cf87950f36 0x243c24d8b2b097e))) (q (q (w 0x11c086867d0cfe 0x195c4ab84fb10ae 0x1674555895b0d0e 0x1b7c4fe836306b6) (w 0xf5602383d50db2 0x167618784fb1b8d 0x76c05482990381 0x2fcc336833b0736)) (q (w 0x56c0b087ad14ee 0x134c459824d1426 0x222c0f88b050a2e 0x21bc27d884f0c5a) (w 0x1b644a4859d100e 0x167624d80470cfa 0x251a403c13b1425 0x31ea1eac3d50b3a)))) (q (q (q (w 0xfac52c459d878a 0x26fe4df87ea93fb 0x1664525c24d14ed 0x2962555c16114b3) (w 0x134c581cd2700ca 0x2d4641f8a12969b 0xb1c7064be189a6 0x305e1cd8c5e97d3)) (q (w 0x2fa443dc87b1425 0x126c2698be10c5a 0x2fa64638a1297c3 0x164c2c584fb17c2) (w 0x2d3436f86d909a6 0x2aac2dd458b87aa 0x134c27d8857021a 0x134c50945bb808e))) (q (q (w 0x162c2dd8aab9186 0x22221eac3d50db2 0x12d22c5c93f15da 0x259a2ddccd70c9e) (w 0x19fc374cab90dd2 0x148c53e85bb1126 0x162e24d84d30b16 0x1ba629185590dd1)) (q (w 0x19f436b81550b15 0x162e09d804706ce 0x5ac0028367000d 0x1f3c6f14b4d808e) (w 0x194446688091a26 0x2442f18b4d0c9e 0x19f449a87ef1276 0x223a5a6c04706ce))))) (q (q (q (q (w 0x126c66b888b000e 0x5ac002804706ce 0x156c2dd4be18a46 0x178c6f18d128b77) (w 0x222c34f88090f9e 0x16ec44788830122 0x148c5f0864f0ca2 0x5540ab8151169a)) (q (w 0x11c1b3867d0936 0x162e1ea858b0276 0x2d3626988af1425 0x134c5a686e917d1) (w 0x2fa25f0c67d06ce 0x2c32617c4d30cfe 0x2ae402988091bb6 0x19f424d8aa7009e))) (q (q (w 0x2fa2029c52306ce 0x2f845a6805309a6 0x2c360b58047185e 0x2c32029c0530dd1) (w 0xd02586c58b07aa 0x9346878247848e 0x2fa63be840897c3 0x162e2c58be11619)) (q (w 0x24fa586cb9502e5 0xf5447f8367141e 0x178c2804a0f808e 0x283c35b86d71276) (w 0x283e09d83d511fe 0x1b5c40788cd1275 0x19fc18d893f16b2 0x2222466c6550c9e)))) (q (q (q (w 0x178c28081431386 0x2d3435b86d71276 0xd9c46688ff141e 0x2134023867d07aa) (w 0xf541878dbd126a 0x2152280c58b008e 0x1ba442c86d7000e 0x141b3867d0276)) (q (w 0x14a003c04716be 0x2162029c3670cfa 0x2d7c003805317c2 0x193c1834007808e) (w 0x148c5af884f000e 0x126c1b3858b0a02 0x27d2003c0470cfa 0x1b0c22c83078576))) (q (q (w 0x148428c8845039e 0x1cdc40d836306b6 0x1bcc0278cd70726 0x5544b388910f56) (w 0x1564487849b0276 0x162e4d783be8a03 0x1ba633e81111549 0x134c4ad85011425)) (q (w 0x230c1ea893d008e 0x156c37f4501800e 0x2f8409d81551122 0xf5449e850116c6) (w 0x25fc4b34501800e 0x2c2c43c8c591792 0x148408081130006 0x23365058c6c8dff))))))) (q (q (q (q (q (q (w 0x286c19d866d14ed 0x22c6d08d13044a 0x9345f0815702a2 0x134c280867f12b6) (w 0x2a52045c0071186 0x19f424d810d0276 0x1c0458857008e 0x22c0038aaa8117)) (q (w 0x2962003c08b17c2 0x1406269808b82ae 0x1c26984b309fa 0x16746db49c387aa) (w 0x270c5f08b4c8b3b 0x167469649c387aa 0x220c3d1822d1306 0x5540ab81511c26))) (q (q (w 0xd9c291813b0b76 0x12cc27e849b0cfa 0x345c3f0459d89a6 0x20ec0ad81610b32) (w 0x277425c83c50116 0x1674327869f1012 0x126c269813b0b76 0x2d7c29183670cfa)) (q (w 0x1b8446380b28b3b 0x1c2ce8be109a6 0x270c5af805307aa 0x2f846174053808e) (w 0xf544e1859d00a6 0x284a029c047000e 0x134c280859d97c2 0x13f402988c3000e)))) (q (q (q (w 0x1e1ea84d30966 0x27d2029c60d13e9 0x284a1eac52d0a3e 0x16ee26985019c32) (w 0x2c724e1c3c51945 0xe841a148cd919a 0x283e112839a9417 0x2a56104820b04cd)) (q (w 0x2b2a555c9b313a1 0x25c440d85a70cae 0x344c3d186f30422 0xf3409d818112ce) (w 0xf9c67a4b1d8ace 0x10241f588a8969b 0x2c045a14b639792 0x30be32b86c09603))) (q (q (w 0x1b0c22d82bb17d5 0x1bcc39b881b039e 0x335c4b384330f56 0x2f642ac849b108a) (w 0xea2219c67f0726 0xf4c6f7445b8e06 0xbbc17482888e07 0x196c18881ca85d3)) (q (w 0x72e18087030cbe 0xc4625f89b70979 0x22c2381c6f11acd 0x183c3624c53821a) (w 0x13c1b1843298b3 0x31ce00188788867 0x6443b587330399 0xc2405f82888323))))) (q (q (q (q (w 0x7361cd83430cda 0x284a399cce90fe5 0x22bc2698c7b82aa 0x1c844db8c249907) (w 0x201a4dbc1731756 0x1b7436a88af09a6 0x126c4db4ca3800e 0x158c2b288ff0cfa)) (q (w 0x320c426830f1b7a 0x1b5449f85671112 0x11c00386990dba 0x14bc5d049b79946) (w 0x2eac1c6839105be 0x26dc1b2837909ca 0x320c6de884d1946 0x11c33e830f0936))) (q (q (w 0x222436d893b11fe 0x1b7436a893f0ace 0x296449a49b7800e 0x22245098b1d02ae) (w 0x22bc33e84d31906 0x314a58ec93f0cfe 0x2c7442688070cfe 0x24fc457804709a6)) (q (w 0x26dc00386dd0daa 0x29f463d8858936f 0x156436a88c709a6 0x2c740b584fc963b) (w 0x26dc26986dd0966 0x31ec4474b1d800e 0x2e862698855117e 0x134c280c1550a01)))) (q (q (q (w 0x320e00386d518a7 0x1b7426984b309fa 0x10cc5d04ca3800e 0x26dc00386db0daa) (w 0x1bfa5d0c047000a 0x121c1e6840907d6 0x1bfe2cd849b1bd2 0xe4c4228ce714e1)) (q (w 0x222c04581889977 0x208c37f809303ee 0x142698ca310b6 0x2724023811101ee) (w 0x2bf43d384970f46 0x2e8465d897d0f76 0x1eac3ba86f31036 0x26dc58e867f12ce))) (q (q (w 0x1bfc651883a8dff 0x1dd44db8ba11976 0x259c379881b0f56 0x102a37fc67f163a) (w 0x22fc509482387d6 0x134c43d4ca389a6 0x183c16c824290f7 0xd8c1ad86f11466)) (q (w 0x21ea65dc04f0292 0x32ec5a8813b18a6 0x1b6c36a84d31946 0x40400289b7000e) (w 0x1bfc09d80470226 0xf34045888a8dff 0xc1a5a8c15509a6 0xd8c0e786c308fe)))))) (q (q (q (q (q (w 0x13c1c98845072a 0x140443d41cf8cfe 0x344a183c4d316a2 0x1f840478dcf007a) (w 0x7bc41f816102b6 0x20e441d881f1c5a 0x2e8457e81cf060e 0x1400386db0daa)) (q (w 0x146429085250a2e 0x1eac39b89b70f52 0x1bcc40d897d0f76 0x259c3d189c9097e) (w 0x19f424d867f163a 0x16ea0e7c6ff008e 0x2bf2183c0070daa 0xe5624682e71c6e))) (q (q (w 0x73e0e7813b060d 0xfa44e48c730971 0x2edc3de8df107d6 0xc1e33e849b192e) (w 0x134c1838c7b1125 0x2df424388c7163a 0x1b5402389b70d32 0x37c46124307800e)) (q (w 0x126c64b8bb70f7a 0x140464188928a03 0x1458e867d060e 0x1a645be8859090e) (w 0x1b540e78047136e 0x73c4638807000e 0x73e00386d509a6 0xeb2183c48d030d)))) (q (q (q (w 0x1eec4e4845f0296 0x1f7c24385850f7a 0x1a1d6c67d0936 0x1e0e7816b0e2e) (w 0x73e10883c519fd 0x12e4246c4830a65 0x14063ca877b0816 0x272424b88231151)) (q (w 0xf3424d87a30f4e 0x4fc0a283ac8b77 0x315464946ff9162 0x201e1088b3a8f53) (w 0x19f410c83cd1419 0x21ee4ae82629047 0x176a4aec3850afd 0xc4e488790f7a))) (q (q (w 0x16ec55183eb1152 0xf3424d84870f1a 0x126c21484bc936f 0x284432f88228853) (w 0x10de24d84369047 0x17fc5178c230b61 0x11cc4f78b230326 0x5542cc862108ea)) (q (w 0x2efc1648748941b 0x26ca506ca0d0c46 0x94c65683410742 0x259a1d0c155141a) (w 0x272c12f45a98b52 0x1d7c4be8b9d09ae 0x1cf46cb4a0d8eb2 0x208a39ecd6f04c6))))) (q (q (q (q (w 0x208e33e8219079a 0x1ea258ec3b51915 0x16a23d4c6650d02 0x43433f85590106) (w 0x1bc23f80f89677 0x31fc2c2839917ba 0x1ca4085849b02ee 0x259c4be87bb0f56)) (q (w 0x12e207cc5590cfe 0x81e28b86af040e 0x70a1ccc3cd0a09 0x16d20e8c1c503a2) (w 0x170223fc5b11b4e 0x1ef42bf45058c3e 0xb0e16187688d5f 0xc5a5a8c6050d69))) (q (q (w 0x17344114b95972a 0xa245aa85049047 0x2d561708a5a8a0b 0x255630b861912a9) (w 0x90c53882bb0321 0x245f68a330e5a 0xd6c5ec81490de2 0xe4c027843306c6)) (q (w 0x40408986e90ab2 0x646117831c8013 0x8ba102c2050511 0xa5c2d9422f943a) (w 0x8643bb42bb9a0a 0x9044fd472d8cfa 0x1cb62e6872c8eef 0xa225d0c9551925)))) (q (q (q (w 0x3096332868f188a 0x28945e48d9f1151 0xf342e6849b15de 0x23bc4be804c9153) (w 0x376c4b34c538006 0x31ce1cd87f898ab 0x6ae60981ab180d 0xe4c1b18c050ed5)) (q (w 0x156433f804f14e2 0x9044778b9a98f7 0x19a461b833f103a 0x1f603e8c329907) (w 0x136c3068c770f4d 0xc6ed8879178a 0x19fc08680050936 0x1323d3c5190ab2))) (q (q (w 0x132651c7450f46 0x207440b88ef14d6 0x1af43078052997f 0xd8c1ad8657197e) (w 0x328c4b888010b4e 0x148428c8c7b0f4e 0x6ac171849b096e 0x19f433f85cb0432)) (q (w 0x14e08680050ab2 0x1ad42ff839b0409 0x1e9e3c38d66840b 0x126c1db8cd50295) (w 0x51403785a88297 0x18c421a85f28b53 0x1bc0bb4ccb9a06 0x313432489ba99ab)))))))) (q (q (q (q (q (q (q (w 0xa44122825899cf 0x1bc41c8873f1ace 0x5140b683af0762 0x42c07c87730e96) (w 0xb8c34c8df701fa 0x32cc47540f98ab2 0x20c4a8410b8c16 0x1cc69f82448523)) (q (w 0x1fc45cd8263166a 0x1cfe10c88a90e96 0x404089894912a6 0x121c2e7810d000a) (w 0xf345b14b3585c6 0x2724243849b0b92 0x2d8e3df8a730f7a 0xa425a2cb451865))) (q (q (w 0x363c4fa4ceb890e 0x332a676cb5908be 0x1e6c5ac87ed1b1e 0x282a665c2e30f3e) (w 0xf8423f4a0b84a2 0x33960418ce499eb 0x23bc3a482410df9 0x12fc569879f07ce)) (q (w 0xea2569c0830b9e 0x1e7c66587750d76 0x14c21b4cf785c6 0x25f45388c5480a7) (w 0x1f1c3dd83eb0eea 0x19fc24d85db08c6 0x2a8a231c559021a 0xc1f58d9f12fe)))) (q (q (q (w 0x148428c878d0836 0x14c4a08463096e 0x173c08680050936 0x158c284478d85c6) (w 0xd6c20d872b031e 0xc6456580031616 0x114c5ac89a11946 0x27742f2865f0cae)) (q (w 0x23ec3cf87951392 0x14ec57f872d0702 0x19f424d85170a8a 0x40408981110cfe) (w 0x24dc2e7810d000a 0x1e3449a83cd0432 0x17941c58d90831f 0xc5858ddb0bce))) (q (q (w 0x328c26b8967081a 0x27244be89a10fa2 0x19fc24d87950f36 0x44c1e682190b9e) (w 0xe06080810d000a 0xfa423e845f0eb9 0x1cae0aa8c728a13 0x72c5ac889d0109)) (q (w 0x259c024879f0e0e 0x2c0425f8afd10f2 0xf345b185090b76 0x156433f849b0b92) (w 0x19f42148519090e 0x2162e489b68093 0xb8c1bf89cb070d 0x1ac40928ae88397))))) (q (q (q (q (w 0x328423f85b503da 0x81c64b83c51126 0x1fc44e489d3097e 0x32cc3058d030fd2) (w 0x1a645be849b0b32 0x216436a86dd127e 0x126c41189490396 0x61c43b85cf0cfa)) (q (w 0x24fc34c8b7d090e 0x1682103c6d50dba 0x148428c8d9f1792 0x1cc5a045a1896e) (w 0x155c2a88c8b1b02 0x274c2d084b90afe 0x1fac3f889c914e6 0x173c33e849b0fd2))) (q (q (w 0x2cd22ddc101090e 0x16ec39c860b1966 0x254c2e782e3040e 0x1a645be893f1226) (w 0x772103c6d50dba 0x5e423d813f1916 0xa4459d85a90fbe 0x156433f867d0106)) (q (w 0x7b41d041dd8936 0x32cc45f84d30b53 0xf3c01646b19276 0x1bc404d807b042e) (w 0x28cc29089a10e16 0x313417082d50d86 0x5240a3836306b6 0x13c21982430726)))) (q (q (q (w 0x32cc30586b1111e 0x1ba443985590cfa 0x215424d8823128a 0x252c485893b03ba) (w 0x2f2453a8c1a805b 0x197c32b8deb1782 0x206c3b087d30b4e 0x251410c83cd1152)) (q (w 0x2444786b10986 0x1ba4439802d1b86 0x252c485893b0ab2 0x19fc36a86dd0cfa) (w 0xe446764009840e 0xb2c3f987e7071a 0x213c65a802d8e72 0xa4417185cf10a2))) (q (q (w 0xb204dc559090e 0x121c2ac82e30b9e 0x17cc6b3845a805b 0x36ec0aa8c730516) (w 0xb4307860d0f0e 0x25044598c7b1116 0x121c17185cf0d32 0x10a429085190136)) (q (w 0x126c411814b0cfa 0x1f9c4d08c128137 0x173c33f8739005a 0x26a016c55905c6) (w 0x1464016860b1966 0x52c33e84290a42 0x20c5a28ad2805b 0x166417185cf0cfa)))))) (q (q (q (q (q (w 0x26e41186dd126a 0x268422f8b730621 0x126c3f487e71392 0x2e243cf414b8cfe) (w 0x84406e84bf00d6 0xaec0fb80a5078a 0x20bc65085b31a0a 0x18c468084790bc2)) (q (w 0x126c0d0814b1a06 0x23fc17185cf0d32 0x27d20a5c599126e 0x117c6c783c716e6) (w 0xe445ac86931342 0x1fcc3f487e7071a 0x173c33f86370596 0x283418b41dd85c6))) (q (q (w 0xf1420285b50422 0x20545b942cb8b32 0xb2c25f86931996 0x19f434c81dd08fa) (w 0x126c41185cf0cfe 0x18c44df831683bb 0x32842da85e10422 0x158c66584bf078a)) (q (w 0x21b41b281dd0aca 0x173c33e86990296 0x166449b88ff05c6 0x126c411802d126a) (w 0x2724403825a8297 0x7763d587a311de 0x10945918233145d 0x27bc52f8193058a)))) (q (q (q (w 0x19c45781a103ea 0xb2e444847108da 0xf3c6c785f30ea5 0x12fc50387ed0a5e) (w 0x33dc3b68771133a 0xb2c43683650752 0x159c2b186bb0276 0x9040ee84d709ba)) (q (w 0x17041f38067177e 0x52c305860d0b7e 0x134c2cc809b109a 0x19fc36a867d0d32) (w 0x24dc47f82e30b9e 0x1b74103802d126a 0xf2a016c49b1046 0x26e1cd82890612))) (q (q (w 0x1e143bd821318a5 0x168430685f30836 0x340c31c85210a32 0x1a6424d85bb08c6) (w 0x1417185cf0cfe 0x14e0298487021a 0x14c60983211795 0xb8c2e7867f0ab2)) (q (w 0x17945208c1080a7 0x135c2008d028297 0x23bc53587ed04c6 0x2dcc40e88171032) (w 0x173c33f814b0a66 0x25cc6d6414b85c6 0x173c2f284831822 0x554565888883bb))))) (q (q (q (q (w 0x1ad43788c83197e 0x24dc33f83591b76 0x1c0c1d442138432 0x84c400876d1946) (w 0xb8c33f85e10bce 0x376a109c219126e 0x268465189671596 0x10343e5897112fa)) (q (w 0x77429986870426 0xe0457f814b0c1e 0x19fc33e86990936 0x1408081130b9e) (w 0xf3410c8937021a 0x21b42cd818f0a12 0x25a0a5c11100a6 0x199405280a91552))) (q (q (w 0xddc15486b5038a 0x55470882c718e6 0x153c2b3888903ea 0x3dc2cd818f0296) (w 0x444029886d115e 0x183451d40978dba 0x3412054c47d08be 0x120c2f085f30516)) (q (w 0xb8c2e78d030c62 0xfac1c98dda8297 0x268426b89670d86 0x126c0a587e712fa) (w 0x434002867f0d32 0x63e2e782e30152 0x140413080731915 0x135c3d5897d11de)))) (q (q (q (w 0x16fc2e083e70482 0x1a6424d818f0c16 0x404088867f0cfa 0x2a4029810d000a) (w 0x63e2cc85cf05c6 0xf9c2008d0d0e91 0x29ac3f684d71a06 0x207440b881911de)) (q (w 0xb8c2e7867f16e6 0x84e0aa82ca83bb 0x1bcc40d8acb1112 0xf9c03384d7177e) (w 0x77430585bf0b82 0x134c2cc818f0d0e 0x36f449b867f0936 0x14c49a811110da))) (q (q (w 0x19fc24d8d9a831f 0x23bc3ba810d000a 0x7763f3897d0fe6 0x134c1f385a90b7d) (w 0x16642b38889115e 0xb1c241840a858f 0x1fac53981dd078e 0x1434c85990296)) (q (w 0x4444368937021a 0x173c17180a9126a 0x36f404b818f0ac6 0x1b54004802d00a6) (w 0x2efa0a5c2070dba 0x16fc2e080670426 0x22242cc814b0c16 0x25c49a818f0ace))))))) (q (q (q (q (q (q (w 0x4440298dbd10da 0x134c1038009005a 0x1bfa004c6d50dba 0x11fa016c5590cfe) (w 0x16a443e4053878a 0x32cc430889709a6 0xb646dd406791a6 0x51c0a483ac812f)) (q (w 0x12446a8067108a 0x232c46b802d1082 0x1b5446f86e90ab2 0x236c36e88d3090e) (w 0x32ec422402d8012 0x21442088d500ce 0xb408681130202 0x237c46986e9090e))) (q (q (w 0x2446b88cb11b6 0x2972004c6dd0daa 0x23d2016c59b0cf2 0x1b6c00480498daa) (w 0x179c6b38be480cf 0x1ef439c8dad0c1e 0x27243c389a10fda 0x148428c87950f36)) (q (w 0x23844768437005a 0xb8c2e780a90cfe 0x218a016c4870ab2 0x7cc4e98cd30742) (w 0x1ce4414887f0fe2 0x32cc30583950486 0xa44421802d11d6 0x1adc171889b09a6)))) (q (q (q (w 0x23c42e784870ab2 0x210c44d872a805b 0x29c44ea8c96810b 0x2d0c602877a8297) (w 0x624145806b1ace 0x2384476808502aa 0x21642185590cfe 0x36240c7caf11685)) (q (w 0x7b404241dd8042 0x148428c88630f0e 0x126c1e684370a4a 0x173c05488e111da) (w 0x52c43f884301ee 0x27a2042c2e3090e 0x3624551896707d6 0x1fcc3f388ef12fa))) (q (q (w 0x23ac659860b0e72 0xb407c814b010a 0x19fc17188e111da 0x23c42e784870ab2) (w 0x1b74474402d8936 0x24464802d010b 0x1da2004c6db00ce 0x22841c5402d8c3e)) (q (w 0x98c1b1804b071e 0x23bc1d883af1736 0x172c10c82e30eea 0x3e64eb83b080cf) (w 0x2b1a103c1251621 0x14442584213845e 0x1fb46d640f381e6 0xa4c0798356845f))))) (q (q (q (q (w 0xc0c0e442c78612 0xb2e33f8b728393 0x2cda188c5c90f6d 0x19ec44e43218772) (w 0xe0633e897a86af 0x26c208ac0050229 0x19dc57243958d32 0xeb633c8c508743)) (q (w 0x29921e7c6731b95 0x19dc6db44058cee 0x10a63398704881b 0xc1222dcdc10c55) (w 0x370405d430589ce 0x118e33a8d2c8177 0x290a280c5311169 0x17445cb45098cee))) (q (q (w 0x14be6e08af88a23 0x30da299c6791421 0x37041b945a18cd2 0x16a66098bc086e7) (w 0x16bc666800b1129 0x19a435a866f09a2 0x4c419885430656 0x46c152433186fa)) (q (w 0x16be0a18cd6854b 0x8122ddc6731179 0x5841d3420586ee 0x9fc1298b15067e) (w 0x2ea436a8c5d0f72 0xdf437b8a4f0606 0x1b5465787b8874f 0xc0c52786f7074e)))) (q (q (q (w 0x179e36a88de874f 0x35ea2f9c0831865 0x216427d8a3d050e 0x256443b82e30be6) (w 0x2d2c10886d51292 0x18ae26183030f16 0x1e7a358c6d512b1 0x12fc1c486ff95c6)) (q (w 0xdec48486790676 0x1b541ac83031292 0x1b6c31586b105c6 0x182c642437b874e) (w 0x32cc29284870c57 0x21dc49f85cf05c6 0xdec36a86dd16fa 0x126c2f383a70d32))) (q (q (w 0xf343e1437b8012 0xcfc0b08746874f 0x31746f28253162a 0x2a9441c837d142e) (w 0xc0c35b884f0cf2 0x1ac63b883ae86fb 0x1c0e36e816b0a05 0x16cc3f68b1b0b81)) (q (w 0xe1c10887250482 0x20c2cc85f302f2 0x24ea2f9c2e30b9e 0x34d46be43a38746) (w 0x554639852f067e 0x2132382c8af0606 0x2a2c35a437d86fa 0x4ec64c85e10b42)))))) (q (q (q (q (q (w 0x217c42d85171b5a 0x10dc538848709b6 0x19fc24d8559050e 0x10de1718d7f0606) (w 0x2b34444813b18e9 0xe8c21b886d0e0a 0x1dd44be89a10fda 0xe9c3cf87950f36)) (q (w 0x130c35b867f0936 0xe8e381837d1afe 0x222c3ba89ff0795 0xb8c669814b0f8e) (w 0x24d44a2886f090e 0x1c0c1be8d7f0746 0x182c673437d8606 0x21cc2ac8cb30a4a))) (q (q (w 0xe8e33f849b1276 0xe2454c817d0679 0x1e844d987310b86 0x1adc2ac8cb30c16) (w 0x16fa21bc5990606 0x1dac305897d0982 0x159c1c983af0d8a 0xb8c21b87051112)) (q (w 0x13f46bf83a30b9e 0x126c26984b30b32 0x1b6c1be86b70cfe 0xe8e65a8ce686fb) (w 0xf2a1bec6dd06f9 0xe8c46a44378606 0x140c6ee82870a4a 0x19fc24d88d30ab2)))) (q (q (q (w 0xc3c36e86db11b6 0xdee004837b06fa 0x199434782650511 0x17240034265840a) (w 0xe8e4a9895906fb 0x22c50944c18daa 0x231c4a488590117 0x1b6c26086d509a6)) (q (w 0x16861bd84c18e06 0x259a347c07f02f1 0x24ec50985590276 0x25f436d86dd117e) (w 0x134c1d385c90f2a 0x1c1633f86b70936 0x4ec0aa88451115 0x1b6c4a284871426))) (q (q (w 0x1adc26988b3126a 0x296400a808a8e0f 0x134c27e87070117 0x1c1635b84b30e0a) (w 0x1c12385c9f31775 0x22c4a047058dba 0x17442ea88510732 0x126c2698705000e)) (q (w 0xdec2d087030d6e 0x252436d83a286f7 0x134c38384fc8733 0x2cc23782728b43) (w 0x2c8a381c1a31a4e 0x3452382c39b158a 0x34ec30a472b8482 0x281c0c8472d87d2))))) (q (q (q (q (w 0x19c3b6881d0323 0x8641c982e3075e 0x1db44d0819080cf 0x84c1d541918ed6) (w 0xa1c0e489488427 0x5ac4ac8d851c72 0xa1e07b8dc11afe 0x38ec64b848710e5)) (q (w 0x136c4be87bb19a6 0x29f436d82870cfe 0x4ec6bf849b09a6 0xa1e07b852f02aa) (w 0x159c1c987351269 0x1fbc444867f0392 0x554143893f10da 0x14bc09d815102ae))) (q (q (w 0xdec07b80091afe 0x2fb412c40098a06 0x2636a80088393 0x319a0c7c18f04c5) (w 0x1d3212cc5990c3a 0x41c4304735962e 0x1b7400447539082 0x268461785a68013)) (q (w 0x169e3a2874312e2 0xcec136830905d1 0x130626080088ebb 0x4ec0aa8433111d) (w 0x134c49d88bf1426 0x10ce35b816b000a 0x2438b84d30115 0x17242d084c10d6e)))) (q (q (q (w 0x1c5c00484b30866 0x1c1a219c6db0982 0x10cc4a5808b0b92 0x1adc38b800909a6) (w 0x304a219c6db0982 0x252c2ac84871972 0x1c2e885d3126e 0x2421985a18cfe)) (q (w 0x23aa219c6db0982 0x1b6c47885c90116 0x10cc47680470daa 0x13ec004871709a6) (w 0xa1c49d408b8e2e 0x1c1c36d85a10b92 0x5ec1cc850306f6 0x22c36a84b309a6))) (q (q (w 0xf3449c40098012 0x2636e80088117 0xb7c0bdc2d90ead 0xdee5458304850f) (w 0xcf21ccc621177d 0x166469244338cda 0x159c55084d68983 0xe2436145a18726)) (q (w 0x1714336860b0686 0x136c1f3813b0b86 0x15644be89a11546 0x1c5e0b087b88e0f) (w 0x1dee41c8de5142d 0x82c1078d9d118d 0x347c66f8c268f1b 0x14123dbc2850c36))))))))) (q (q (q (q (q (q (q (q (w 0x286c19d866d0612 0xb347064505849a 0x37440a189988f87 0x23242e688ea8fbf) (w 0x1af460d8a688fcf 0x20745e68c1312de 0x201e1dc86590f8e 0xeba40cc99902e5)) (q (w 0x2c3418e41918322 0x16a2411c301027e 0xc7432d885b9836 0x281c4d087c71b1e) (w 0x19ec390871f0e52 0x359c0c8485f8432 0x19ec1ad836317da 0x2fb45c648958432))) (q (q (w 0x84c18b838d140e 0x35a403b86f1112a 0x242c4a5885f02f2 0x86441185590cfe) (w 0xd9429a485f8cf6 0xee420a84191506 0x1dc3c786f1076e 0x6ac619889500de)) (q (w 0x217c2e582e3148a 0x1a6433d82191046 0x6ae2ac867f0012 0x10566b38c591465) (w 0x1066251813f1031 0x14d61ad83630829 0x211a26fc4df02e5 0x19ec6bc8317043e)))) (q (q (q (w 0x14d604b85348f1f 0x30ca1fcca0707f1 0x172c17180830432 0x211e4ac89491033) (w 0x15640d58ceb1289 0x6ac36a88468357 0x1bc429a8d708357 0x5e46bc814500f2)) (q (w 0x1dd43948b5902e6 0x19fc20c85850f8e 0x232c26988df0df6 0x236c36a848711ae) (w 0x31da0d5c1ab11aa 0x9042e287250c16 0x121c1c383e702f2 0x1f9c171837f0106))) (q (q (w 0x1b6c0d588f11192 0x14d636e893a8357 0x14d2423c6dd1269 0x234a40cc8471032) (w 0x206404248478dba 0x6ae36d81ab108e 0x1ff2025c04b0489 0x2684557831d0c4e)) (q (w 0x1d0c4778a0707f2 0x86433d85cb0e8a 0x2e6c02582628c4f 0x1bbc3b2873b0c4e) (w 0xd8c0c8839104fa 0x172c522806706b6 0x19e17182190cf6 0x646377873b0095))))) (q (q (q (q (w 0x2162033c55900cd 0x214403386278daa 0x19c36e884c80cf 0xd8c15a819080cf) (w 0x19c42a419186b6 0x6ac4218841109e 0x11ec3d340678db6 0xb2c14886c3179a)) (q (w 0x1f1c38f89a10ab2 0x2df404181790e52 0x5e43908a071b1e 0x1a64485894b0106) (w 0x1b6c0e58cb30c16 0xad61f384308357 0x6ac36d85f30a69 0x36ec18d41ab80ce))) (q (q (w 0x196c32483910de2 0x1af4361814500f2 0x2d644d0817302f2 0x10643e387bb0e52) (w 0x237c37d867f0b0a 0x1b5446b88cb09a6 0x1b6c30588db090e 0x16640d588471926)) (q (w 0x72c47841ab80ce 0x232436e86db11d2 0x189a0d5c0670356 0x1fc44e985850ab2) (w 0x173c243860b0c6e 0x213442a8cb305c6 0x6ac42086dd0db6 0x38dc2c2406780ce)))) (q (q (q (w 0x16144af81728357 0x10c612882888833 0x359c1d58097075d 0x17ce51c8c72812f) (w 0x2e40f4846901b5 0x2f8470c81368c4f 0x1d9609d86ef849a 0x2b245be47a789a6)) (q (w 0x1f1c2c185590d32 0x145c3d381730e52 0x292c03289d08f4f 0x2fcc151823e8fe3) (w 0xb4c5da47fd84ce 0x1ad419d83890ffa 0x1fc4332866d0b32 0x93426986ef0276))) (q (q (w 0x9f613e8a7e9033 0x1e9c40c484785b2 0xafc14447a780ce 0x83c19d83491033) (w 0x99c3f882990cda 0x84442fc24d0dde 0x134c3d38359062e 0x2ccc37747a780ce)) (q (w 0x1e9c3b0872709a6 0xb4c3fe47a780ce 0x1dcc43683af19c6 0x5cc1bc872706ca) (w 0x37fc134839a8ffb 0x217c3fe4895915e 0x22543a68747047e 0xcec1c487d5105e)))))) (q (q (q (q (q (w 0x4ec332866d0b32 0x1b5429a81370fe2 0x12143d388af0db6 0x1e9e033824d09a6) (w 0x4ec24385590831 0x1b54478813711ea 0x1e9c44d88e90db6 0x4de033824d09a6)) (q (w 0x25f44d0860b1079 0x16141f387bb0b8a 0x201a3d3c559176e 0x136c2c284a1090e) (w 0x1ff63e3867f0ab2 0x1fc24589b90e49 0x1c5438f485f8d1e 0xe4c2b38dd10fbe))) (q (q (w 0x4de36e81368e2b 0x2cfa16fc2df1acd 0xe2430585c51326 0x1c1c32c896f0d7a) (w 0x1c1e4d0897d0ab2 0x27423efcaab0b81 0x1f7a44ac3c3077e 0x1f7e126820f0506)) (q (w 0xe6c44ec2251a25 0x22860b0815b112a 0x28ca3e1c7c30345 0xec2454c35d06d2) (w 0x2d9a16fc3ab05be 0x136c48284a10622 0x25f42ac845f0623 0xb7c1388dba916b)))) (q (q (q (w 0x9c63788097812e 0x22f6565856718f9 0x216409d84870f4d 0x1b5442a86ef109a) (w 0x4dc12686db0dba 0x1bb2033c4d300ce 0x19ec5ef41378242 0x103c00580528ddb)) (q (w 0xf9c2378bbf0b9e 0x1b6c3a485350b82 0xef2029c9350b32 0xf5c21680170036) (w 0x1bc138442d87ba 0x1c1a29ac0fb0212 0x9c249cc67f049a 0x257e07d8109028a))) (q (q (w 0x104c20883c913f9 0x241422e8c3892e7 0x25ee33f84d9107a 0xc424bfc0650681) (w 0x1dac3b6897d12e2 0x1c41f589748623 0xe661cc85c29333 0xb2c514839101fd)) (q (w 0x19fc23d8c090942 0x1b9c6c540ff8ab2 0x26c60a28cd48597 0x25ba4dbc1451331) (w 0x25ec41e84db0572 0x24e4436496f8cfe 0xcec01a88a092f7 0x58453b866d175a))))) (q (q (q (q (w 0x1bbc12688891bfe 0x19fc26988af117a 0x22f64d0897d0dba 0x9c618883eb04e1) (w 0x134c3b289391179 0x1d34610431181ee 0x1ac19d88a11a26 0x1fc40bb866d0b32)) (q (w 0x134c12687df0dde 0x1c7c377813b0d6e 0xc4603384d30622 0x21b44bd855914a1) (w 0xc423b2c5170a86 0x41436e87650db6 0xb4c4ff431180ce 0x1ac415826d0eba))) (q (q (w 0x1c7c3dd817715fa 0x1c1c09d85590ed6 0x9343778c291232 0x134c18888a70dba) (w 0xc4633f80090d32 0x1dcc3aecd3d04c5 0x5dc3928727173a 0xb8c04185cf0ecb)) (q (w 0x22f636e893b0fbf 0x98c120821900a5 0x2a4446985cf0dfa 0x5b44af876f14e6) (w 0x24dc47f806709a6 0x234c45e88d305c6 0xc4403386dd1276 0x9c446a40538db6)))) (q (q (q (w 0xedc2ac867f11b6 0x14d4171876484e3 0x1c9c3948773100e 0xedc4d08c1317a2) (w 0x19fc26d84a109b2 0x9c4261897d0ab2 0x19fc60980fb0212 0x13644d0883d08ba)) (q (w 0x182c659897d0ab2 0x26844be8559107a 0x236c061895e84e3 0x257a061c5591196) (w 0x16141da87c70eea 0x5b42ac84871892 0x15644d08c130b9e 0x3fc2c243b58cfe))) (q (q (w 0x304c57789d31aa2 0x35ba07fc67f0ab2 0x3fc3b9874b062a 0x1bc433f85591826) (w 0x42407d86e70e76 0x1ea41288204862b 0x223c18a84c30e0e 0x242c45f88731a62)) (q (w 0x1564082867f076a 0x5140a189a112fa 0x268460980c302da 0x30e138867f0ab2) (w 0x1c7c0bb8b7b0b09 0x81606185590f76 0x7bc6ea827f18e5 0x22fc439888f1066))))))) (q (q (q (q (q (q (w 0x161428b8489090e 0x81409d81430b06 0x41407b80c30f76 0x14c18880670ab2) (w 0x19fc51b40538db6 0x25f44d0896e8187 0x23ac2e48b42840b 0x1c4c23280290042)) (q (w 0x136c1f586590946 0x25f4470867f176e 0x1efc53987bb1342 0x9c62ac84870b0a) (w 0x232401485cf1aa9 0x4ec0a286ef17e2 0x16143df8a7304e2 0x156447084d3090e))) (q (q (w 0x9c600486dd11d2 0x19fc45a810b1079 0x25f42ac88e111da 0xd7420a410b9342) (w 0x232416f82e306d2 0x4ec0a286ef1102 0x1eec3ba89710216 0x121c2c287c70f7a)) (q (w 0x156447088ed09a6 0x1b7447482710206 0x40c36d88f08207 0x5da029c05300ce) (w 0x2fb2081c2050e3e 0x42e1d883ab071a 0x344a138c4af0035 0x1ee45d68041006a)))) (q (q (q (w 0x1bbc0ad87f102c2 0x1dd4477875c85bf 0x2d5c26a85848623 0x1f7c18887850f8e) (w 0x173c041848705c6 0x134c16f88df062b 0x21dc2a186dd127e 0x8fa16fc0f7020a)) (q (w 0x9b468982ef0e9a 0x20dc377824d1a4e 0x1ac041807f11be 0x1a6416f8b7c876b) (w 0x5da16fc05300ce 0x1f1c1f38729076a 0x134c53e8585176e 0xb7c4d688930286))) (q (q (w 0x14c36e893f0d32 0x82c1078a7685bf 0x1b5416f43b5802a 0x14c36a892485bf) (w 0x12216fc2df0012 0x45a024c2df00a6 0x14e00286e30e22 0x45e58581491209)) (q (w 0x1e9a20ac1ef1ba9 0x134c377824d0276 0x14d636e884d090e 0x1cc26c805115b5) (w 0x128c26d46e387d6 0x772029c05313d2 0x2aba0eec5cf0052 0x14c061836519d2))))) (q (q (q (q (w 0x25f44d086e313d2 0x52c2e785590cfe 0x193417181dd090e 0x215424385590012) (w 0x1b7442685351082 0x19c42c884310aa 0x3e2024c6db0092 0x122033c48705c6)) (q (w 0xb9c41340498daa 0x54468840c385c6 0x52e3a382fa81f3 0x310a0eec0b501a9) (w 0x192c18d42e78eae 0x281c4be84db1336 0xbee0b987210e3e 0x7a229ac17f0ff1))) (q (q (w 0x2dc31381e10a1e 0x189e25386708a1f 0xbec0b986551659 0x1c1e3308aa285f7) (w 0x414388cb9502f1 0x1aac208475d86ca 0x1aae0418bae8823 0x98a3b2c2190eb9)) (q (w 0xf823d4cadd1132 0x13623efc47f083a 0x14a42c348078a9e 0xb541d745298902) (w 0xbb414448278722 0xedc1dc84d685db 0x139e273889a8773 0x45e4828147022d)))) (q (q (q (w 0x2d0a41ec0870311 0x356a440c07b07a2 0xb744fa407780ee 0x304c4a942d785ae) (w 0x22d616d83b085bb 0x184e35e82b90c25 0x35ca35ec2530b89 0x256245ec5d10ba6)) (q (w 0x2de4378495f890e 0x25ee09187b892df 0x16c238bc15b0e2d 0x110e24a8443087e) (w 0x2e2a4d6c6f11151 0x4cc3f049b9894e 0x265e2518996937f 0x37406c80570131))) (q (q (w 0x272e1268d2a80af 0x2faa4eac31506fd 0x2bec57c49d788f6 0x25443e380f70e52) (w 0x21ec2c249ef8b0a 0x25f43fe487b8102 0x1ff60bb871f0e52 0x128c0c6851d0f11)) (q (w 0x36b458586b90a22 0x2d941d786e31102 0x1dd44be8a730fda 0x1f04307836906ba) (w 0x19c3e387bb0f7e 0x156424385850356 0x6362e682e30152 0xd76170848910f5)))))) (q (q (q (q (q (w 0xe3402583631ac9 0xebc13187090762 0x1dd441388ef0432 0x16a43438bea8097) (w 0xda63ba89a1104e 0x1f1c3dd83c907d2 0x17342c28c4914f2 0xda43dd43c98ab2)) (q (w 0x22a41d543698f8e 0xb544eb44a3904e 0x353c294858517b6 0x268454889d304c6) (w 0x17343b5876f0ee6 0x1e1c6b384a28a23 0x11ec240836917b6 0x3fa1b4c5590792))) (q (q (w 0x14444be89a10436 0x15642e6876b0ee6 0x20c3fe40ff8106 0xb8c5f38b428437) (w 0x1fb424b8b9d090e 0x21440c688388793 0x1e5a0c6c855109e 0x22246ff82511516)) (q (w 0xe241c9833d0676 0x2134041830318f2 0x173417184f90092 0x24d4469893f1276) (w 0x128e36a86db115e 0x32ac3dc821b0fc1 0x2a2c54c87970246 0x1fd419d813b04a2)))) (q (q (q (w 0x124181833d162a 0x140c6421b8712 0x21cc07f8368831b 0x4fc485894b128a) (w 0x31e43fe82e305b6 0x130c33f818d0106 0xb8c0418c7881ff 0x130c07f8b7d10b2)) (q (w 0x265c16c89ac81ff 0x1dd44be83af0756 0x1c403c87c70f76 0x121c33f89ef0b0a) (w 0x237c43088410df6 0x235c465889711b6 0x86c18184d301fe 0x1b5434c80490662))) (q (q (w 0x63630581aa81ff 0x1c242058a930e71 0x121c3a2877d0fd2 0xcc64008b8c8437) (w 0x1b6c25184f901fd 0x1bf21b4c6dd01ff 0x1c9c5ce87730e56 0x280a205c2e30e4a)) (q (w 0x151a251c5c9079a 0x6ec220858d0a1a 0x22f2286c0dd038a 0x1cba288c94b090e) (w 0x148c5b5451d86ce 0x1e4456781408a53 0x5640af88d710a2 0x286c5738b151396))))) (q (q (q (q (w 0x24dc18188b90272 0x24722c6c92b09e6 0x1ae6086868789e2 0x23b435c84f510a1) (w 0x254c49580f70b1a 0x1b8e17186308d73 0x166413b81cb1295 0x22b433085328397)) (q (w 0x1cae10c85cd079a 0x24dc39581cb1281 0x214427884f3123a 0x17545f088d709ea) (w 0x2d7c48e41cb92a6 0x24dc36a84f1129e 0x72c0ac885109e6 0x4c443841cb92a6))) (q (q (w 0x26ac291852b123a 0x174c2eb85d10ce6 0x1cbc36a894e8e5f 0x1b5c4a584870b92) (w 0x1b1c27189628e5f 0x25042cc8cb30d96 0x163427989370e5e 0x1ae40e588ed0606)) (q (w 0x23b20e5c9531256 0x13cc495458d880a 0x1cbe30c8b1e8d73 0x1e4228ec3930a39) (w 0xcf23c4c15f02ce 0x15841c4888d02ca 0x2ad216ec2dd0d7e 0x13a42e182290cc6)))) (q (q (q (w 0xc0c687824d0f12 0x174c2eb82dc8ffb 0x4ec57c42dd8d6e 0x1ca40bc817701ee) (w 0x235c04182dd103a 0x1adc49588b90ffa 0x90a323c6470606 0x235c1cd888d05c6)) (q (w 0x2a2c5a58dd90462 0x1b6c4b187a51296 0x1ff649b85d31172 0x1dd43948a35181d) (w 0x15841c986c3103a 0x5943c4888d046a 0xc0c2e987fd0276 0x33223fec93710a2))) (q (q (w 0x293c48e8871079a 0xc0c09d87890182 0x25040a088d71a1e 0x24ac49b83030ffa) (w 0x348448e47fd90a2 0x1e2444680c10ac2 0x50446b8d0f02ca 0x306181892b0ba2)) (q (w 0x145c25283dd191d 0x15846908989123a 0x17440b28789111a 0x3dc29445d78bae) (w 0x17442788af9123a 0x2db2294c6b71172 0x247407b89a10a46 0x17442788af905ba)))))))) (q (q (q (q (q (q (w 0x14a418186b71172 0x1ff44a780c10bae 0x214449589370c8e 0x253c36d894a8183) (w 0x17446908ceb05bb 0x14a647688d7021a 0x2d7c0bc840b05b9 0x22340b284ef0cde)) (q (w 0x434294854f0ac2 0x235c04184f1123a 0x5946fa42dd91da 0x252c24384188a53) (w 0x434690894f0db6 0x37d409d84f1123a 0xb74294888d0ac2 0x383216ec8ed0ba2))) (q (q (w 0x29cc5ab88d71432 0x2b245c087bf1282 0x22a20cc94b0d6e 0x22e2ea85d10b92) (w 0x235a132ca1904c9 0x22c4a0826506fe 0x106428b852510e2 0x253c36d894b090e)) (q (w 0x247433e810d16be 0x1584446816509e2 0x22e1f388ed1172 0x1b6c0418ae11295) (w 0x13a41a0426591ae 0x1adc36d824d0f86 0x1a1a132c3e704ca 0x9944a7837f9a42)))) (q (q (q (w 0x17441bf42658ba2 0x16145a3851086ff 0x1b6c4a584870b92 0x9944a0837f129e) (w 0x24dc06082dd0116 0x72c27a88510d72 0x178c690408b9256 0x24f436f89568183)) (q (w 0x9962e787388397 0x16ea16ec4390be1 0x268c5fc437f8a56 0x18c220cc699073a) (w 0x2efa21cc5e30b96 0xcfc30c84e9135e 0x1a8a288c5c10b86 0x444298831b147e))) (q (q (w 0x16aa294c3710cee 0xce431a45d58b96 0x83410786708673 0x239400488e68baf) (w 0x27ec15782628be3 0x9b2157c2190106 0x3412323cbf3012a 0x10c2343c5b30542)) (q (w 0x10c62cc85c70416 0x1ae66238009123d 0x1a8635086490d49 0x5ca3c4c5391371) (w 0x3512010c1770042 0x106a3e1c2db06d6 0x2ff469b47fd8a36 0x21ee33a89830e3a))))) (q (q (q (q (w 0x14ac3d78c350039 0x4e200ec5170a46 0xcec19f8a1b02fa 0x32cc48d488d8606) (w 0x36b430585e3112f 0x93446785cf1a06 0x121c2c287c10fda 0x1b5c36a89211246)) (q (w 0x287c442888d0ab6 0x13ec48c8303114e 0x94c0a6488d8eb6 0xc0c0aa833f0176) (w 0x54400f87ae9153 0x2d9c57c811702ae 0x160c1cb851b13da 0x11ec2408a6b13a6))) (q (q (w 0xe7453788171036 0x23dc36d89230d06 0x24642ac830f123a 0x1d6c492867f09f6) (w 0x22a444288a7111a 0x2be409d8844822f 0x2234492875b114e 0x248424388a9110a)) (q (w 0x45e27d8919022e 0x45c0be8ab70299 0x22743d741178606 0x3e428281570302) (w 0x13d449288a70dde 0x182c3998d02829b 0xd9c171891b1966 0x121c08b88e5198e)))) (q (q (q (w 0x248c0a688cf0b9e 0x248427d89190daa 0x1c8c0a6c9250dae 0x22140ac89170276) (w 0xb342cf439782aa 0x141613f82510ff2 0x1f1c305804b112d 0x121c2e785850356)) (q (w 0x156450988cf05c6 0x2394453891d09a6 0xe5c0a686b7022e 0x13ec48c404b8eb6) (w 0x9e4652404b8096 0x43c2ac833d0712 0x1b6c491836702d6 0x12c49084fb1232))) (q (q (w 0x9e60a6811711ca 0x217440e8b5915e9 0x19b4649860b0c76 0x5341b3827905fa) (w 0x239436d89230cee 0x43c27d8919022e 0x248405988cf02d6 0x9e627a88a70096)) (q (w 0x22141cbc367009d 0x13ec48c827902aa 0x12c49086db1246 0x12e08b88e5029a) (w 0x2b208bc6d9090a 0x31c20a6c04b09a6 0x24841718c790712 0x1d9447283030dbe)))))) (q (q (w 0x173402588490106 0x1e2c37a87ae84f3 0x2c5419d825116e2 0x2482242c8a70606) (w 0x1244918cc70dbe 0xb8c63c472391ca 0x121436f83891242 0x9e443487230606)) (q (w 0x246402588490106 0x9e648d85cd029a 0x5e409d80f70175 0x141c19d40bb82ee) (w 0x1e5c1148a9b049a 0x1eba242c303114e 0x12146f9816102b6 0x90b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(3,761166618121920597),(4,16979255381),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,4361203391989789400602839052197981),(16,153933305790469),(17,13356032097),(18,138551150149788),(22,17114636463),(27,9298019300196190748820),(33,13356032126),(35,6235476935654773530676),(36,139100301754455),(37,14228332628),(38,6937316980619277223369842771656711),(39,572010483016966175),(41,465525885967543575225663612805292474023940),(43,515036255277630428717780181132),(49,7010564481112278597672),(51,508960090515537961),(54,175930249445405),(58,107598678076773038304157764),(59,123615875086324775648419849),(62,31433842382078812268691473),(66,139100301295668),(69,876630),(75,14906410433264648798261),(76,756695457309204614),(77,783720904035393689),(78,126034501659974905484714052),(80,2810153),(84,4685981958660562739248),(85,1842008532686258180),(86,117661972496481),(87,38386973864497125414797343),(88,515044718053547161499015979150),(89,1085485169283186838),(93,1261107412136566792),(95,132506319184038),(96,38388006967745193425223765),(97,92368641335345),(98,3394583752915957235732),(99,2576168112700828905866535981408297),(100,138554573168781),(103,194065480187912),(112,10551960982613777358867),(113,309521886338974382107604516944),(115,684620819028484120),(121,117661972979867),(124,11342651539),(127,9335079445171671466071),(129,2576143346645528860686810162987012),(133,14906410433264178659369),(135,5772050456),(138,15717068780757343856017412),(139,140201960333396),(140,12752142505),(155,66498779238544706425299091),(156,99517749108884),(158,1261054626988498963),(160,8412530502476195242009),(165,9372026958370261155984),(166,116554742816852),(167,68914417101837637952241694),(189,15089945617330315075628),(193,66499000599473590939918484),(195,3579060210201847570461),(197,10552235719785313460246),(198,72237487154562445416726576),(199,279805884528780543951089467400),(200,3910993503941611020297),(204,6420241645857810899091),(206,309521886338974361763887595540),(209,15973785769),(210,118209446748295),(211,117108659953811),(212,562996686222671901),(213,34156213156237184156172336),(217,62870636581021727692275848),(228,1000345016164209719624771862536),(229,138546787516512),(230,8892105353934249648278),(231,15368495141),(232,66497856770734981949587596),(238,62870046294216368882516103),(245,959354142341644435),(250,725163659088871452),(252,725163654659670032),(255,107598678058756990325923876),(256,8412679160296561352741),(257,7748752081750438591184983821000783),(258,1022576859976990930252071092228),(259,66497856775238581711151237),(265,38387674840762030773149716),(269,69124439885191935344998891139249864745),(272,419247151880939454853230208444748456411142),(279,15680241428791619616809),(283,810742502202318980),(284,1026919682631073957),(285,1026915284316102788),(286,1026919682362613892),(287,1026919682631049348),(289,572017632325533727),(290,161631296610310),(291,140199746388118),(292,132504440135849),(299,137454121820307),(300,17114636495),(306,13577312605487772336169),(308,779215655408902277),(312,75566055071188231870718099),(313,117661570228375),(314,1134986279256858705),(315,17114734818),(316,1026937269112176681),(317,180326685499433),(318,38085074311363110877102110),(323,1842034377115516977),(324,102266259734690),(326,14020966716627279904813),(328,3579091732647842619412),(329,137454121795771),(330,121510263562372),(338,67103500276667713489936531),(340,8744747577974843482260),(343,89464348029142593092001817),(345,1648379043718479921),(346,1477290092405784584),(349,8707894651362471190696),(353,15369380015),(355,75566202618122521378521275),(357,6003850754157854623380473691291652),(360,8781442908838572581009),(363,2292174755704676234238832587186217),(366,13429734148748914237484),(367,9334863232798682423321),(370,508966136084504593),(371,33854018603818425759678508),(372,837766848812695697),(374,8892168410377017901201),(379,194073801728008),(381,28412966764657727445843988),(386,846776247426293908),(387,34155733464323474220883985),(392,130870057134768111030018056),(393,436899746759016496),(394,34155733464305881229500437),(395,1387141674136010772),(399,8449626715836214706308),(400,32039670540121858879045636),(408,31435797858561011438977065),(410,2150175607069896720337864199553028),(412,11843318662559812943920),(422,1135011022027194523),(425,124258908332187),(426,4169401057654996279327),(427,11363649242107861958661),(430,3837359668175239938065),(436,1139536064345866327),(441,7047471485557815869588),(443,1139514621251829917),(444,279256163923705876),(445,9334867748498441519252),(446,6235508461952616292437),(447,4612194980717128024093),(448,11363577188362718978073),(449,187468410421256),(450,1589826199973699666),(451,4169180355983011160084),(453,1783483730783207455),(458,9334935305787561246772),(459,572025878662783007),(460,8818561598408440987782),(461,105014904504479),(462,1720444885033213983),(463,14966907031),(464,14020088513050473570349),(465,76775644743861946215489621),(467,1531279404348096532),(470,1531292599561445461),(473,80273342496835),(474,1753251),(476,1540295950055694403),(477,968366839288701063),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,128452537766644901264826376),(485,104465551319193),(487,107599010140684363212816420),(490,2535563671855448907461402672087084),(495,107598678076773038303895588),(496,116561924366468),(497,125358017388676),(498,125358554259588),(503,1468220762757849094),(508,126034501659974902867107860),(510,4612235521360111845405),(514,1711436586065690677),(515,28186214448),(516,12101573074642400837702),(517,10367871892629395677209),(518,1711436585126035509),(520,3837283093786361249800),(522,626464157218677831915835392145),(524,4624914314597244825634026493018143),(525,15053020595190753755202),(527,923326993851793540),(529,125909249663140),(530,932334193106534532),(532,14020088513050473963612),(533,986377388634980484),(534,1031444175731146949),(536,1071982618684637356),(537,15235268758),(539,104465752645785),(540,111225787599531549271654441),(541,1148555905836744852),(542,175925887311889),(545,8855468603955100655822),(546,38387896309796550080167998),(555,3579091739243838619656),(557,815247201408360596),(559,1860056472676393039),(561,15385147560759206117436),(562,115460864954007075964067934),(575,76473007717332334281031812),(578,954862638147559508),(582,20605326109423714648438051064443846684),(587,3481929),(588,4169432588352093732872),(593,15385147569556373119061),(599,9224371956933029240979),(600,981902380739747986),(602,37783433390982036238073916),(605,1531274456545656852),(608,1062975418825867432),(609,131956697014313),(620,1540282755446259734),(623,3468379737509561810964),(626,270242367599198228),(627,12617801780),(630,1337626268631859208),(640,4612068857384486019092),(641,123155503571029),(642,1433750),(644,37783433354946641343717405),(646,41874982203579477561631076364007342216),(647,345764107516461582118808967110381446242440),(648,132506319208614),(654,38388007008285837146628127),(660,37783433354946639397535773),(663,139650124660884),(665,257522057164249056065618214932),(666,104465148682393),(671,9335079443514820132892),(682,959366238378893373),(692,8264848494286016135264),(693,209458642993172),(709,896314193254432900),(710,14020336212679850819691),(715,1878069770868924493),(718,117659086897302),(719,15973269654),(720,945889561510107924163786850335),(723,49350165501723577501193930111642484772),(724,945824577910340334819348168748),(727,35666890761360860283920409),(731,1031448573710205077),(732,75566682269498885455364246),(733,4612194980717128286268),(746,881448370989410184922258546724),(747,16778936483),(748,9298240007366002417800),(749,12987079847173117673559),(750,15384967400829514850329),(751,1144052860663316666),(755,139099496235048),(757,14020088513050675388461),(760,1139528367697461300),(761,11544027286),(769,28186230832),(770,1080994217999302828),(771,1135039063399170220),(772,1135037413527748780),(776,13577375657532561621039),(777,7748786679091591310113872567451711),(778,1648386740299874350),(785,1144046262788145326),(787,1126024166355148978),(789,72237487154562445282508848),(790,4686035992509906411545),(793,7464659628803211030386869069488136),(801,4279923881266418958372),(803,6494015113552454615174),(806,226505905651792),(817,815244452427899013),(834,14020088509751603200059),(835,8707894651362471116941),(836,123315119627687931564097602),(839,153933305774097),(841,15384967400829514850324),(843,12101519022650443505689),(848,1711436585126035516),(852,562997787881807901),(853,1261055727171264537),(855,1873550777609060432),(856,28454666288),(860,9335034403677772824780),(862,15973531783),(865,1720444884026638398),(866,572017632124321840),(867,1148549311787319474),(868,113260906135695),(870,37782510914158511343714324),(881,13577312605488510992425),(882,176478126571600),(883,1769950938648330244),(884,4685909891720541544477),(885,10920940892388331929625),(886,11363649242107862130708),(887,14362681494),(888,1823994134176776196),(889,3514711),(890,103366241001619),(891,139100368904339),(892,544759510679549850211432243333),(893,9371909852130196578344),(894,10920981424784978264089),(895,187470893776944),(896,1013431426018943123),(897,1085493418640351394),(898,549697367230418014353709252753),(899,12618144956902162350131),(900,89464348029142593159110694),(901,38386973864500975383478342),(902,287234733948715503540509515858),(903,24763678768),(904,2213847999418284015624),(905,207993875794555023565875363844),(906,4686004467309092216852),(907,1144001726661034110),(908,3579091732646768853000),(909,25994340227052891329839108),(910,15385147558010427047996),(915,3514649),(916,3547417),(917,3726683702385613021204),(918,311994441502511731064739053612),(919,132506520772806),(920,314470926191642827008533577776),(922,7896008200498829254789),(923,3547423),(924,13577312605488242499632),(926,6003873049170144345216839091027974),(927,84566322337540276985908180594356853680754320476356612),(928,3350823),(931,139650795937950),(932,15369552038),(934,963857191877664901),(935,14499618272979467206722),(936,1144046262788169902),(937,6198808653876867432469),(938,287233524580101964751369175048),(939,1842030525603495980),(942,238710573406298120),(945,115154464449364470646194244),(947,15385147564608570695757),(948,15973785775),(954,3547457),(955,10921224648302719737864),(957,9334867736401463705624),(959,3023177),(960,1261055726097432583),(961,1135012122142802076),(963,14942340130748496445506),(964,1148538315798208669),(966,16174571646),(967,6247244631740855176926266120110086),(968,80273342496875),(969,756685010740740136),(971,12617949317),(972,125352782299236),(974,572025877991653407),(976,16040476847),(978,12148138134),(979,6124891042956400263190),(980,89469365773264254690205732),(982,1026900988382969956),(983,954843394345042004),(984,1950106469487812616),(985,14020088513050675290157),(986,1134987379439861884),(987,8892294527109704286377),(988,1143994578694602878),(993,4612154417530397818888),(994,1080944183911415920),(996,963850593599782998),(998,9297861642867715055701),(999,3449189),(1000,3481957),(1002,508940844431228945),(1003,940942028867007175288410374204),(1007,626466879220458554868463108228),(1008,684627416702812184),(1011,1026919682362122292),(1014,3481969),(1015,1008886589873487968),(1016,124259176620183),(1018,1556643),(1019,810728206269186100),(1020,12752093334),(1021,34155880916661281571020838),(1022,1010196854899879905402200621122),(1023,5111763974927156791759565879345288),(1024,126034354072493372836585513),(1026,38388006981253793082736700),(1027,1540353673946251286),(1032,314474553190377023139033096212),(1033,138548934582325),(1036,860289795288826018),(1041,35062058741003644666282003),(1042,508929300431577108),(1043,175930383654953),(1054,5903647236803349586055),(1058,4685909891720205819926),(1059,311995045965313444840839938078),(1065,981897982155882520),(1069,7748752016770491319466175593431084),(1070,14093884498193632993367),(1071,4169432573504190054417),(1075,8412530547011919970441),(1084,123314344747336099095494722),(1085,567611759361722722525695781234740327628846),(1088,99136086640990143778201605),(1089,711649014467035166),(1098,761197407266455684),(1100,83572547723273),(1103,887298197302730884),(1104,7047417433565187727496),(1105,562996686222655517),(1106,1535760461839237140),(1110,257522057164172478927826354196),(1112,35666780058377316552851476),(1114,175925887344681),(1115,139104396026020),(1117,4612194980714644938793),(1120,1026940575633997924),(1122,1148557008368713906),(1126,4612068869479248314397),(1132,62870636653085369849487502),(1137,76171182104325592301797508),(1143,3547433),(1148,279245718563225617),(1149,1008926177124515936),(1150,1148515773058400406),(1152,3969690553638714945877731433676775144420655140),(1154,983027758704023976657954193412),(1155,98967322140813),(1156,1144039658134085701),(1158,8449563661043385147557),(1160,99517144924293),(1162,98966516506685),(1174,4612194980717128228900),(1180,1860079563360182359),(1185,9297726534875873525784),(1190,6161680929068318793736),(1192,3579091732646768836616),(1194,1085498916467212414),(1198,30528956037008634526974032),(1199,1144046255203950673),(1200,1139536614974202029),(1201,12752167062),(1202,14093884498194169839678),(1203,12618104422856248696854),(1204,6383316631413488566420),(1205,940937193163764747767149928516),(1206,4612194980716792684580),(1207,1002816059063739968965534875654),(1208,3416421),(1209,3657466509564609364549745593785629328673931268),(1210,3468379737509561810952),(1211,3579060201952221798408),(1212,12618009843414641926169),(1213,76774648673737808026828926),(1214,3383639),(1215,109414159007879),(1216,38388006841633956014825492),(1217,3416445),(1218,3121505),(1219,14130777986341454708796),(1221,4612235513113774637133),(1222,7564052382712138514580),(1223,14020088509750529458227),(1224,131401304367238),(1225,15973376166),(1226,544759509646406076895413289100),(1227,12618104422856248205331),(1228,423386195406536711),(1229,1540282755446104086),(1230,12544308438262644121620),(1231,38388006850642804537008153),(1232,3383679),(1234,38388006981251043833643039),(1235,56826191963905616159858828),(1236,38388006981253792948256799),(1237,2535603292889062664220725840937040),(1239,13356122247),(1240,1261055727171215367),(1241,1144046262788087982),(1242,810733700538114069),(1243,51682885181447),(1245,38387896309803697107091548),(1246,4685968444013859700798),(1247,64381978300462753186365464),(1248,140198873915542),(1249,15368822853),(1250,107598678058756989453492260),(1251,140199679221910),(1252,3416405),(1253,12752167081),(1254,1544788004811014224),(1255,92919739654279),(1256,15168225449),(1257,3514721),(1258,34155733464315227883773977),(1260,12752142511),(1261,11843332145867213127716),(1262,3449173),(1263,77077876239290302634074135),(1264,12751913107),(1265,2892085),(1266,1932099771653857362),(1267,2810177),(1268,1106912743459423043588),(1269,57429843203460139597349006),(1272,138554639368316),(1274,262470492037476332793191841836),(1275,102763306875732796166021140),(1276,981897982156111924),(1277,10920927384338228887560),(1280,12617949332),(1282,105015844151461),(1283,3416373),(1284,10367592619970448998420),(1285,97868280225942),(1287,7047417435214656561285),(1289,1144031964439003286),(1290,15973531817),(1293,140200551743650),(1294,3137857),(1295,140199679221913),(1296,1648386740299874343),(1297,35062427851552446051024916),(1298,3514709),(1299,25692699239112873404039188),(1301,999917328065151135),(1302,9335052421375286984858),(1303,1139536614974136484),(1304,12544308434413078077460),(1305,1819512527466643500),(1308,1335446),(1311,3121461),(1315,1031448573777313925),(1316,138554573062271),(1317,124259176620166),(1318,13134550210372281212969),(1319,139100368904325),(1321,3121473),(1322,4686036008453496356924),(1323,131406002446470),(1325,11843278096073809494024),(1327,5152286701149998147341654684778638),(1328,175929444237353),(1329,1017933926738911410),(1331,277332120402534598015944507438),(1333,3449175),(1334,3137879),(1336,175930383663135),(1337,3449161),(1340,3837359668177857462280),(1341,544750442628953971534915158044),(1342,1144031963700273247),(1344,175930384293947),(1345,35666890770370808653692998),(1346,9298240002969432588484),(1347,38388006967745192619638820),(1348,37783433390982036103757884),(1349,1139514621721690274),(1350,76171182104325592368906373),(1351,128452648465125391567962148),(1352,3449129),(1354,11812544675),(1355,63145550647122476797166260155119534116),(1357,12148048020),(1358,62870046267194771252543621),(1359,75564874335441879278280861),(1361,12618144956902162448454),(1362,38387674854286575228133396),(1363,4686035998007800537158),(1364,15167725703),(1366,99517748191253),(1367,1069618581506773910340428619824),(1368,106397278614312723568787504),(1369,1585335794821480533),(1371,11946606727),(1372,14020097521899197399100),(1373,193521630584926),(1374,1589822351347335190),(1375,13134536697924198768681),(1376,37783433354950489835978772),(1377,122408425186410819356295234),(1379,4279923881266418958356),(1380,193521630584924),(1382,9371972909676570591382),(1383,1031423832416747653),(1384,1148555359906676895),(1386,1148555905367113890),(1387,119688342092277903713206338),(1388,563017030878797872),(1390,131951059410985),(1391,1017928977191755954),(1395,1148517422325842070),(1397,594261999571081930159554084889),(1398,4686035992509906411542),(1399,3514697),(1401,1080961229026295973),(1403,7047444454062500708488),(1404,1144013822027284628),(1407,1531279404817883218),(1409,125908444061847),(1410,563000536660877337),(1411,8855121781692070961176),(1412,17114218671),(1413,1787965337157812228),(1415,4612100396326377136148),(1417,228701170245652),(1418,12752167047),(1419,11946811551),(1420,1080947483116970008),(1422,32039855016569794759639046),(1423,15973785798),(1424,12101519014403300991001),(1426,126035128867289459990429732),(1427,140199880548505),(1428,1026919676791791668),(1429,1135032458745126981),(1431,140204644991088),(1432,945836970728197497618478645288),(1433,153941761531924),(1436,125355601207437),(1438,12544240884268098887705),(1440,12101573072442370629640),(1441,12101573076292473487368),(1444,35062427820024499074736153),(1445,12617949348),(1446,11140980807),(1447,4612208498113080041532),(1448,626473226597592430477972045996),(1449,3394583752915957219336),(1450,11843278092225183096840),(1451,12101573072442370629657),(1452,3547445),(1453,1531279404817883156),(1454,3837359667078345818120),(1455,563003285439946777),(1456,54407860551667615931891737),(1459,14610298737421724516418),(1460,3394583752916225695752),(1461,4612222006162847604756),(1463,14020088513050675216429),(1464,851279847053607069),(1466,115465033918161135172050969),(1467,34156139369260889183748144),(1468,1261037034399662085),(1470,8456732784),(1471,959366236432547868),(1473,102762974748764479068676164),(1474,12147916837),(1475,881468017325287038254517600324),(1477,9408830389920510238877),(1479,12752166935),(1480,107600485893721058859302980),(1481,35062427820024499074736148),(1484,968382781602914387),(1485,10920981453922841731110),(1486,3481897),(1487,163279154626568),(1488,8892348576904248279137),(1489,15975263202941212065817),(1490,10921224649951651635236),(1491,209461126332464),(1493,35062243352584858605109268),(1494,1022438075987951764),(1495,1261055726500126728),(1496,176473294143496),(1497,176473294159892),(1498,279249566853939220),(1499,3579091736498750930966),(1500,153941762449433),(1501,12618144956902162473030),(1502,76472122102460217629556876),(1503,117661570228358),(1505,176473294159880),(1506,123314603042287727034376258),(1507,9335047910074916995096),(1510,193520556818509),(1511,11843025890646184722440),(1512,153934379556886),(1513,7932901679850289528979),(1514,1477290084553752584),(1515,25568968752),(1516,4686004472810677379134),(1518,1585336894333083733),(1520,17114144918),(1521,1080995314088083621),(1524,15348200031615281922118),(1525,519972560421519405021911862392804667146284),(1526,1819512527466668073),(1527,31433584114150981452873736),(1529,96768366002309),(1530,1585335794821406800),(1531,14020097521898996146236),(1533,1711436585663029340),(1534,1711436585662906427),(1535,14093884496544902029359),(1536,1531292599292960835),(1537,881448370804924729784841445381),(1539,13134604256868827963428),(1540,465525886210949823445525536671426419040260),(1541,2150175605558518084890695901233196),(1542,1261054627659587589),(1543,175930383761439),(1546,881519697723429898089327763533),(1547,774712055513211030),(1548,117662039064600),(1549,115465402853049208513765455),(1550,14294892568),(1551,12101532540046328512520),(1553,108312969494662),(1554,1139548710608666786),(1557,63145712906401119509957550318031568940),(1558,89464348029139843910148101),(1560,76170185763930494244798588),(1561,31433842382078812268691464),(1565,1720444884563640379),(1566,72845418376549429549342860),(1567,1085485721589112977),(1568,2271899778577775274351287710793772),(1570,16175087791),(1571,981902380337037398),(1572,3837359668177857445896),(1573,131948912214040),(1574,35062427860563493932122132),(1575,10921224649951181832200),(1579,15237582629114894729278),(1581,14093884498194169970782),(1582,1026924081281597608),(1583,855778498543108246),(1584,130857051938942),(1585,7859128224801036189853),(1586,9408965508355497230498),(1587,17114710242),(1588,1085485719441686679),(1589,193520556818449),(1590,1387155418031472669),(1591,12147204133),(1599,35666890770370808653692950),(1600,109413353570401),(1602,34156213156237184021954608),(1603,37178822821652089652568086),(1604,8412530547011919970436),(1606,990912328840544404),(1607,8117526774614708363397),(1608,1085493419445756077),(1609,15973761121),(1610,15167512673),(1611,1585320400987488287),(1613,15839568036),(1614,37783101282034714451288105),(1615,5903665252851260727429),(1616,15839568068),(1618,14093884498192559169598),(1619,6678478045741919027240),(1620,64684099178486409255338118),(1622,15369552007),(1623,15369388167),(1624,11946680455),(1625,15973785697),(1627,1026920232386887741),(1630,8191322758106854899809),(1632,13134536681430517702697),(1633,4612217496515839189014),(1634,137454323122354),(1635,563012082606710825),(1639,12544222866020157857817),(1640,175930249560117),(1643,35666890761360860283920406),(1644,38388006981247193865224221),(1645,4686036008453026594845),(1646,14093884498192760496190),(1648,8449626707038980866180),(1650,270242368672964628),(1653,4169401061502011777044),(1655,968389382498410646),(1656,8449626715836684468356),(1657,71637304344289428509073540),(1658,626466879220458553219195666564),(1660,9335178518314481852525),(1662,116561924366485),(1663,15369535652),(1664,1657386792662138897),(1665,13577312605488242360361),(1666,8707894651362471149736),(1667,129757741613093),(1668,1585320401323089951),(1671,11946762390),(1673,11342741640),(1676,123708884181126),(1677,4169401057655667286038),(1678,1144046262788145329),(1680,4686036004055785652309),(1683,15369552041),(1684,117110136406173),(1690,815249400700018821),(1692,10920940892388331913241),(1696,309521886338974384306493497426),(1697,11363649245956354228265),(1699,11363757363134139375652),(1700,207994783005536658841307095046),(1701,15385039467769401614361),(1702,262463237744567271133242507268),(1703,10920940921525658525704),(1704,12987985065750416695304),(1705,881448370657337264748827418629),(1706,12101532530699741241369),(1707,1441214007326769193),(1708,1010265462141191375150966882370),(1709,15089828501747556081668),(1710,14020088509751603191861),(1712,14647106646730057334788),(1713,1585320400853270605),(1715,1819524075560099884),(1716,10330568516986596392967),(1717,8412530535465772695652),(1718,945889557857643590370040889423),(1719,89471357805394803795492870),(1722,123314344715807602564980802),(1723,465525886210949823445525554685822177042436),(1724,1387164214124453908),(1725,8264956580677140070496),(1729,3910970977696532979718),(1731,15168225415),(1734,13577312604388730724423),(1735,1387137825308483604),(1737,59847953106111429574983815),(1738,140203907653830),(1740,119688268305299409180672066),(1743,12101532534548031938567),(1744,9297848146915528573052),(1745,1134991228871409788),(1746,76167787439489185514684440),(1750,13577312604388730732585),(1752,1135039055814598697),(1753,1085493419445690537),(1754,6641539518845151330325),(1756,11363748355934951743524),(1757,1819512527668027438),(1758,8264952076524132671509),(1759,940927521757207821935511511076),(1760,12148039828),(1762,810733705034899477),(1764,1085460430070096008),(1766,125907236200617),(1771,8296347362182232346630691140050950),(1776,981897982155915292),(1779,6641589057344829947956),(1785,12148088982),(1788,619027450555899340452879679642),(1791,1008893737839919200),(1792,15089819494548301324294),(1796,115457101795695841719599151),(1815,140199813152820),(1818,9371648634557662142485),(1823,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1465863 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212433f80f70e29 0x141e0258485110a 0xd6420c86dd1245 0x248424288851402) (w 0x233c0a689190dbe 0x141c08b892504f2 0x9e44678117124a 0x2fcc178839a890b)) (q (w 0x228404787ae8a0f 0x1f54442882b02c2 0x1a0c2f183890a3a 0x19b449189210676) (w 0x9343f880490dbe 0x212426988a70276 0x246408b89250096 0x19ec13c88cf029a))) (q (q (w 0x284c48d848511ca 0x233c08b84d3114e 0xd9c20c408f84f2 0x1b7c49188851242) (w 0x229c509804902b6 0x239449284d30096 0x9e44678485011e 0x23e08b814d1232)) (q (w 0x225208bc0350bb1 0x93413589cf0122 0x1824322409181f2 0xd2450286e1029b) (w 0x239c195832d0d66 0x160c3dd897d09b2 0x9ae28b874714fa 0x23c443f8d1b11cd)))) (q (q (q (w 0x9ac36b8a1b0272 0x4ec1f38cb30676 0x3bc00c846709ee 0x32cc1f184d10046) (w 0x2efc20e800d08de 0x56c07880e500ca 0x1cac32e83a681df 0x82c10785c284d7)) (q (w 0xcb60ac8a3884f3 0xed220cc3670751 0x11be41f832d865a 0x16ca242c0730641) (w 0x139a2ecc20f0412 0x108a273c35906ce 0x1c6a211c20f0412 0x1c3c39c460980aa))) (q (q (w 0x1c3e26983b48d67 0x1c56107820b0b81 0x26cc34584e10bad 0x1c3c3e4871504f2) (w 0x5400780190c4a 0x139c1d544e18506 0x138446187c70eea 0x129436389b289cf)) (q (w 0x1ebc38a83b504f2 0x230c2738ac90a46 0x83400c862509c2 0xa0c1078015001e) (w 0x541c487f4802b 0x148c25186ae802b 0x434135420d890e 0xf1c2f4896a841f))))) (q (q (q (q (w 0x12961c48cd08507 0xd5a270c657151d 0x19ec503897107be 0xb8c619421f843e) (w 0x5427988ae86af 0x5943824015876a 0x139e27a885287bf 0x128c2ebca851181)) (q (w 0x13c43d78ac90f7a 0x10ac20f84250786 0x541de801d0c4a 0x1b5427988fb0f6a) (w 0x5420f842b084a 0x1f845af87ae803b 0x743fb84f509e2 0x1b543da84f311f6))) (q (q (w 0x5420f842b084a 0x17a618188c4803b 0x1eec4d08c950d85 0xf0c2b084870b0a) (w 0x743dc88830726 0x7427988fa803b 0x5420f84250856 0x1abe00a8894803b)) (q (w 0x1bac0bb80fd0c11 0x20c67585cf16ae 0x1abc3c982e3181a 0x1efc39488ef14e6) (w 0x1ebc24385850f8e 0x13cc2a784f111f6 0x740e3816509de 0x10941df842b0766)))) (q (q (q (w 0x134c00a83c1083e 0xa0e2968282803b 0x109420f801d09cd 0x188a00ec0150856) (w 0xb262e185bf0592 0x10941df83c30c4a 0x189454243b3802a 0x1e6a273c3bd0786)) (q (w 0x12f625e8ac109c2 0xe841b7821d1b71 0x2dfc26843a18cf6 0x1e4a270c5170a56) (w 0x17242e788c11b9a 0x107c21283bd0856 0x10c411d4609802a 0x318c09c82850f42))) (q (q (w 0xc0c6f08b7f1a52 0x2b2417b84d08863 0x68434c84e10a96 0x13862f482c885ef) (w 0x10c427082f70f69 0x20c1df83c30c4a 0x13e43f086af0f26 0x13dc47d83bd0782)) (q (w 0x54215841f084a 0x178c65088c085ef 0x32cc11d44318bc2 0x3dc3058a9b0272) (w 0x148c2438ac11356 0xb22270c3030cea 0x10c427088fb0db2 0x189418186710d02)))))) (q (q (q (q (q (w 0xf041df83bd0786 0x1ebc24d86af0c12 0xbdc35c87b5188e 0x109420f842b003a) (w 0x19d46a042f7802a 0x121c2518be88863 0x331c003879289c3 0x311c00487b50f22)) (q (w 0x10ac20f8425003a 0x139a2a5c5c9002a 0x109400e8c470012 0x139e00a842b083e) (w 0x1fdc273854b0f59 0x13dc3d744e785ee 0x35a439e454b89ce 0x1f8439087450106))) (q (q (w 0x1e4407b812907f2 0x311c2e784e70f5e 0x10ac20f8425003a 0xbdc3fb8219002a) (w 0x18ba094c6af0f26 0x1fa43198b410e5a 0x2c9404187450efa 0x134427c85170fc2)) (q (w 0xdbc1b08de10252 0xef43c888bb06e2 0x173c27387af0782 0x23ec243801d188e) (w 0x10ac20f84250a96 0x8641d986b7002a 0x1abc3c982f70fee 0x189434c85d70bc6)))) (q (q (q (w 0x109420f83bd0786 0xda2094c0150856 0x1abc09487b508fe 0xf0c17b84e70f5e) (w 0x109400e8c47077a 0x4a600a842b083e 0x34245e683e90ff9 0x5e217bc55b12f2)) (q (w 0x189a1b0c1771a92 0x1924386436f8d22 0x1a6c1d9c6590cae 0x47409587c88783) (w 0x5440ab87c887f3 0x31b40888a30883f 0x1b9a215c9c9140e 0x260c350447f81f6))) (q (q (w 0x294c53044e78eda 0x350a2a5c36d0d42 0x175e5038983131e 0x17a650389831b7d) (w 0x182607d82191045 0x189e004852312b5 0x13c442c82df1265 0x216216fc8f509f2)) (q (w 0x24086893309ea 0xb7e47a82df124a 0x27244b889c50971 0x13e4492462f8cf2) (w 0x231c38b8c168c67 0x3dc63183728caf 0x1ca42e281710f42 0x31ac5db87c707ce))))) (q (q (q (q (w 0x1ee2357c3030912 0x9b42e2805901de 0x24fc14482e90f42 0xc0c278859d09ee) (w 0xba646388f5049a 0x1f1c6e4895f0b09 0x5c43dc87290112 0xd2418280f70246)) (q (w 0x1abc41b82e9050a 0x167409d824d1266 0x29f446388f51396 0x13dc49f865709e2) (w 0x2edc5a681aa8113 0xbd44ac85c9090e 0x1fc136883705a6 0x4ec53e808900d6))) (q (q (w 0x231c2ce8657049a 0x13c449984f7127e 0x8ac11482231292 0x18cc42c88f5124a) (w 0x2e74627833a80ff 0x134c0b487250736 0x504006800b02ee 0x231c2cd85cd0476)) (q (w 0x20c191829f0422 0x22642c813b11be 0xd3c58a82570f71 0x1e84631828906e6) (w 0x252411a85991966 0x2be4191829f0112 0x296a044c327118e 0x25642e78a6105c6)))) (q (q (q (w 0x844044893f0dbe 0x237c42c808306b2 0x8ee27b893e8113 0x94c142c717067d) (w 0x48c09983250f72 0x2e7c13142e99402 0x155c1f489748647 0xc9e2938586864b)) (q (w 0x50c357c0830e31 0x24fc4ac848711be 0x1d041ff8d6e8d73 0x2e743e382f70b0a) (w 0x1c7c392872912fa 0x256c5d789771332 0x244c4a986b90db6 0x50c49f88df0106))) (q (q (w 0x24cc174889314fa 0x84427b84f1127e 0xfc439742e990b2 0x1fc04482e885ef) (w 0x1fe49288f50c66 0x98c5ce877114c1 0x256c17185cf06ce 0x20c36f86dd12b2)) (q (w 0x22642c88df0422 0x256c33b83670bd1 0x145c3ae88770a86 0x18ce18a835685d3) (w 0x328235cc3670e21 0x1c1611b86c78546 0xc3c01e84cf047a 0x25dc1f38cac8e1b))))))) (q (q (q (q (q (q (w 0x66c0cb87b91126 0x1a643708c9312aa 0x66e42c8083127e 0x66c5be85cf0c65) (w 0x20c3ae8877127e 0x16b41eb81c310b2 0xa7c15086c70996 0x24cc044830f046e)) (q (w 0x1d7443b870d09e2 0x237c42c80830422 0xa865aa843c8337 0x129c2d885f71741) (w 0x16b61ee84d1175a 0x20dc319c7ff1125 0x1c84008843d175e 0xba429c85410eda))) (q (q (w 0xd9c18a89590b5a 0x21dc49f86990d72 0xc5642c80830eba 0xe418a804912b5) (w 0x224187819b0066 0x84438684f11266 0x7bc0cf419b91be 0x13440e281c3094e)) (q (w 0x445d78632862b 0xba429c85410e42 0x25641508837062a 0xcc0208cc706ce) (w 0x256c140829f001a 0x3fc11c823d0b9a 0x21dc0cd89491672 0x22418782110eba)))) (q (q (q (w 0x216404184f11266 0x16c2044c70d11be 0x7b40e240ff8bee 0x19dc1b386428337) (w 0x1224372843c8473 0x22627c8088847b 0x231c1428a0f0675 0x155c23d8bb6850b)) (q (w 0xba618780488543 0xba617484f11265 0x8ec2bd86250dc2 0xc56492807f09f2) (w 0x9342ce8bf30e2d 0xec416984f1118e 0x1db418a8b7d06ce 0x249403f8089140e))) (q (q (w 0x92c0f587b8862b 0xbf41b2833f10ee 0xa122d6c31d062e 0x1ee418c824b05fa) (w 0x21dc4ad81eb06ce 0x8442d6810505be 0x252438b867b061e 0x21dc2a181d083d7)) (q (w 0xd641b3836512b6 0xc6417e811883a3 0xf41cd8c5f03a2 0xc540f58039044a) (w 0x84446389490cf6 0x1fc04484f910b2 0x89c32b41d1924a 0x1fc04481d1045a))))) (q (q (q (q (w 0x13e417441d1924a 0x15ec31286e083d7 0x33444f3899a844f 0x1c0c11f424b8472) (w 0xe2c1458c5f0e9a 0x424585824b0712 0x50c17d899901f6 0x2564278893314fa)) (q (w 0x244c4a988c7044e 0x224c42c830f0422 0x7ac11d895b06ce 0x1fc0e884f90112) (w 0x1440bb407f924a 0x2e7c4fd405180e2 0x14e400840898106 0x3b40dd41d18a82))) (q (q (w 0x7b415241eb81ca 0x6f41a681c4844f 0x92e23e848c8477 0x297c28782bd1b25) (w 0x19842844285816a 0x318458f42a58cb6 0x25a411b42bd8b32 0x209c5618a3285bf)) (q (w 0xbee2ac880485d3 0x239218ac2cf0179 0xecc218434d808e 0xe2e3308afe86cb) (w 0x134c2f884f90091 0x26cc2cf448d91e6 0x26f2284c4e90a0a 0x5941c4887f0ac2)))) (q (q (q (w 0x19b43058d0f0232 0x93428489d10b8a 0x12344738e2f11ea 0xe52287c8f1090e) (w 0x14946678b3d078a 0x23cc36d850e872b 0x23cc1c183948a1f 0x189428788c90106)) (q (w 0xe0e431816b1b8a 0xe0c47880cf1591 0x20c0b58dc50a4a 0x33e431850f1192) (w 0xe0e24684f111cd 0x33c1cac4f111c9 0x2d0a067c48d11ce 0x13d44214485890a))) (q (q (w 0x33e24688e7019e 0x23b4594848515fd 0x12162e788eb1102 0x12141c1c38311c9) (w 0x29cc65988eb0bca 0x1efc305860d1392 0x161c6428b770f7a 0x23242e78e2f11ea)) (q (w 0xb8c47884870a1e 0x121628788c911e2 0x1bac25b805106c1 0x210c0418d5502f2) (w 0xb8c24385cf11c2 0x1fcc47787291192 0x13d42d6c7eb14e6 0x68424688e71a06)))))) (q (q (q (q (q (w 0x232424385cf019e 0x1cc1f740cf8a1e 0x121c2e784091686 0x1dd43e08ab08be3) (w 0x17c2319c785092e 0x1484594874f0ef2 0x23ac47688e10a32 0x183465986330706)) (q (w 0x23d424280cf0c16 0xb8c243848d1c5e 0x1b6c28788c911e2 0x216479808511e6) (w 0x239a067c77f1b59 0x23b427984f7069a 0xe0e32984b8869b 0x16cc2da8449022d))) (q (q (w 0xe0c2324117845a 0x32844e489a1078a 0x23ac2f087bd0f76 0x19d410680e30afe) (w 0x121c04286830a46 0x10a423288ea81c7 0x1ef43dd89831342 0x19fc04286830bb6)) (q (w 0x1e42e484128707 0x119460488eb07a2 0x25f44d0845f14e6 0x23b447087bb0f7e) (w 0x149c33f84870d06 0xe0e04283830a36 0x23921c2c6530709 0x19743b140e381c6)))) (q (q (q (w 0x264c0b08a568827 0x8e011833b0682 0xc52214c16509dd 0x1c4585431588ea) (w 0x15ac34f445f80f2 0x26c41b08d5488cb 0x18ec35a43618106 0x15841c986c2890b)) (q (w 0x143e2b08584891b 0x15ae337833709dd 0x1b022bfc3c71705 0x7bc1ef45db8c26) (w 0xc2c0af833e87bf 0x148c24d85ae8be3 0x62e39b818a8b5f 0x158443f81ef1229))) (q (q (w 0x9a40e646138b06 0xb343114269849a 0xec22583e08c67 0x178c03a83a68c87) (w 0x1d64b889c9079a 0x18c415b847d13e9 0x195e17186fd1aaa 0x80a23fc10908fd)) (q (w 0x16144d0897d0cfe 0xa6440c42038ab2 0x198c54d42998692 0x99a331c229049a) (w 0x272c4538b4b0532 0x23c48b46b9849a 0x3943d781670d8f 0x8ac1148df3060a))))) (q (q (q (q (w 0x272c14c82bf0d72 0x4144354229914e 0x532082c8e71096 0x9243db841d08ce) (w 0x324c3368c6305d6 0x24c6e4414d89e2 0x1ae60b28d0e85d7 0x28e1ec80a308a1)) (q (w 0x8c42d982a71695 0x1da4166834287b3 0xd2419546e584a2 0x3c44b147038606) (w 0x258a078c0eb0e06 0xd3c1a88a0101ca 0xc0c2cc80f10ce2 0x9441ec828881e3))) (q (q (w 0xd3e07880190b32 0xd3c18180e5067d 0x16cc153832e87b3 0xe7444447038462) (w 0x1e84144470d924e 0xd3c2e083d90e06 0xc0c2cc801901e2 0x8d42db8ace8033)) (q (w 0xa242588ade81e3 0x16dc2fc8427065e 0x2c11a85b3177e 0x121414a85b0869f) (w 0x188c54585f5184a 0x170403283f50dca 0x258418182530b86 0x243e442958b32)))) (q (q (q (w 0xa5600c82950f5e 0x82400a88b7117d 0xe643b443d99186 0x16dc1978a8b04a2) (w 0x166414a800b046a 0xdd414442958606 0xf6c381832f0c0e 0xd3c2da85b30b6e)) (q (w 0x82c12983bf046a 0x16642e085bf0ed2 0x37e21a7c0190606 0x187c50d80f31516) (w 0x258414a88c50d16 0xa561a783030b32 0x181c542890d0b65 0x2b5433884b10842))) (q (q (w 0xa5400c83030b32 0x1c0a14ac34f0c2e 0xc0c2cc82310b6e 0x12161818cae8733) (w 0xb242fac63b0b61 0x12141df8425077a 0xa541a780190b32 0xc0c2cc80f10732)) (q (w 0x1b9413985c281e3 0x166407882510c42 0x16ca078c34f0606 0x82400a88bf0c76) (w 0x3c62cc834f01e2 0x129c21680ff002d 0x1941a183510ce2 0xa2418185bd177e)))))))) (q (q (q (q (q (q (q (w 0xed42cc8c451922 0xef2139c61901e2 0x17d214ac5b5148e 0x170c12982951846) (w 0xed400c859904e6 0x8d414a427381e2 0x17042df8253077e 0x3c41da80190b32)) (q (w 0x109609487c4869f 0x16d2242c295046a 0x19c411887030992 0xd0c4d986d11436) (w 0x94c2e180650dca 0x641818599090a 0x9cc1a780f1076a 0x18ec2df40f1869e))) (q (q (w 0x8d461183bf0b62 0x166400c8295090a 0x176431d85c08463 0x8c41058015117e) (w 0xfdc6c3420b8b32 0xdd430c86068463 0xf6c19785b30022 0x16641de803f1846)) (q (w 0x7431d87c484e7 0x9cc2da85b1046a 0x9441cc828914c6 0xc0c2e185bf04f2) (w 0x3c4118820b0032 0x1ab4303401d8b32 0xa243388251017e 0xcbc0088a630956)))) (q (q (q (w 0x16d42d985b707b6 0xc0c1cc83bf046a 0x1664118820b0032 0x66078801d07e2) (w 0x3c104842319e1 0x3c4118820b0032 0x5445f40198b32 0x765e18a60802b)) (q (w 0x237a05fc40b02f1 0x109c31140f1873a 0x1aac46d420b8bbe 0x1b8c42a4235925e) (w 0xdbc00b42739082 0x55c55b42798c3a 0xcbe0b38ab6852b 0xc0c09c88fd0a5d))) (q (q (w 0x47c0978424869f 0x2fe04180be86df 0xdd642480091095 0xe66467800911a1) (w 0x102e33886d10685 0x108e4698d031275 0x12160d481110a01 0x109216ec7db05b9)) (q (w 0x10b42d844c9995a 0x23740d488608a03 0x126c46641a9919e 0x24844ab8873125e) (w 0x10b43828cfe8b6f 0x6436c84fd0dde 0x1094264806507ee 0x94c12389ae87ef))))) (q (q (q (q (w 0x1094264824780ca 0x14046798cfe8993 0x3282216c599085a 0x992225c44f0896) (w 0x22645838b410efe 0x2f8c06b444f90aa 0x113e3058841089e 0x27d2280c123137d)) (q (w 0xeac35282b1086a 0xa361468bfd0762 0xac620e84210af1 0x13421d5c1531079) (w 0x249447a8c8f12f6 0x161428d8c0a886b 0x1a722bccbcd0b06 0xa3e1b583a9051e))) (q (q (w 0xae665282b918b5 0x79a2ecc8a5097d 0x1e3400a45f5832a 0x107e0ac841e8c3b) (w 0x81a096c12d0a01 0x19dc6ae420783ee 0x7fe33c81fe8a03 0xb9a1b8c3710909)) (q (w 0xfa415042e78ba6 0x121633b85e88543 0x9a22f4c3cd0c5d 0x37041a7400f801e) (w 0xd3e1dc890484d3 0x208a03ec2e100f9 0x19cc2eb43b981f6 0x176633e85d88baf)))) (q (q (q (w 0xf0228ec6770a39 0x17341e443c18cf2 0x12f633a84bc8793 0xa322d0c67f0b41) (w 0x172c10d428d97f6 0x35416080bc8437 0x43447940bd81ba 0x178468342c190ae)) (q (w 0xf1425b840d090a 0x71225bc3671306 0xa7e483823b053e 0x32606482a90475) (w 0x116a154c5d10b19 0x2c26442498492 0x4e2cc8a4b0026 0x16646e6822b063d))) (q (q (w 0x106c2b185da8457 0x303a18fc6890fca 0x30aa22dc39d143a 0x148c3418675051e) (w 0x20544c1881d0eea 0x13262408d62851f 0x7dc4268dbd1049 0x158e48c88d30a1a)) (q (w 0xa222c6c0a50381 0x174633683091b66 0x1fea1a3c34705cd 0xf42da89471026) (w 0x255c0c48125007e 0x1ed430b8991011a 0xbf4334830b15a2 0x27044e3824100c2)))))) (q (q (q (q (q (w 0x256c1d281e90866 0x20d201fc8dd02aa 0x7b40f98875060e 0x1b645be803f127a) (w 0x126c1d3403f92b6 0x236461859c80c3 0x2c0c4a3412591ba 0x13dc49180070b92)) (q (w 0x72c09288dd129e 0x49627989310af6 0x289a067c0cf0d2d 0x982183c72b0cbe) (w 0x13d449840a18142 0x2dc465482688b6b 0xcac43a800d0016 0x230c07b81071912))) (q (q (w 0x176e042830310ae 0x1b7c1208db10dd5 0x23bc0ba813b067e 0x176c030879f0e52) (w 0x20c12a89470b9a 0x24c427d8857024a 0xc0c27b892309e6 0x176e0428019010a)) (q (w 0x7c466285130df1 0x70c14f80f306a6 0xbf443a8359007a 0xc743ae8317046e) (w 0x328410889070546 0x26741e2851719fe 0x1c8450389c9097e 0x20c12a859902f2)))) (q (q (q (w 0x13cc498849b024a 0x13ec42b810d061e 0x13dc49185db0cfa 0x2cac10c8306863b) (w 0x176c086831d128e 0x13dc49889230936 0x13ec42b812509e6 0x1e7c32f8ba2824b)) (q (w 0x43410c820f0e56 0xc1e1ac8ce4841f 0xb2218ec241070d 0x197c2994387977e) (w 0x2ecc5384513944e 0x187e09d81651122 0x14560cb85370a29 0x7040f1850b0a8d))) (q (q (w 0x188618583ca8a8f 0xe241c983cb1121 0x144612685108c5f 0x1c7c39487c70405) (w 0x185c2e789568cd3 0x2374092893d1966 0x185c2e689468c2f 0x18bc360461791ba)) (q (w 0x1e5417e865b1342 0x1a2633e84bf144e 0x3cc0cf830b1989 0x21d414f898d03da) (w 0x177c34480f70222 0x13f41f08421088e 0xf1410880410502 0x13046508c9b1a0a))))) (q (q (q (q (w 0x12cc26986e10c76 0x256c2ac867f0936 0x49449e8cb30c2e 0x251c00c88f30b32) (w 0x1d3458b8b70833f 0x67a30bcc890656 0x27c20cfc8dd0b9a 0x1a2e092893d0ab2)) (q (w 0x111234ec48712b9 0x49c43a8aa50c92 0x1926092893d01ee 0x1eaa352c1270f9a) (w 0x259c44881bd0316 0x5446d0817f0072 0x9a454d813b02aa 0x145c2928875024e))) (q (q (w 0x22420c5c125127a 0x9a409d815519ae 0x13f4317818b0c92 0xc0c24d84b309a6) (w 0x2df42ac867f010a 0x62e092893d0c4a 0x281c6ca86ed128d 0x19fc1f3872112b6)) (q (w 0x22c426f81730caa 0xc3c42b82c10d16 0x81a160c8dd0316 0x204c13a82078a2e) (w 0x13c4228cd706b2 0x368444889f10cfe 0x4ec160815502a2 0x62c092893d0936)))) (q (q (q (w 0x2fac1b188b4809f 0x1dd4150882717ba 0x206c4be87bb0f56 0x1e8c4e4857f0de6) (w 0x19f42ac867f12ce 0x243c4a789f10936 0x62c3128125127a 0xfa438542c191ba)) (q (w 0x49449e855908f6 0x3745548c2289bf 0x10fc15d85b3044e 0xf8422484470562) (w 0x327c2cc8ce10c86 0xcfc2d38776844f 0x21c3da830b0c5e 0x7dc64f818900d6))) (q (q (w 0x20d407b811110ea 0x2cac10c835d0a26 0x1d52043c67d128e 0x21e420d806b0902) (w 0x19f407b80030312 0x21e410b80aa8563 0x2c741588c4d0d12 0xe4c0a4814717b2)) (q (w 0x67c24d890f129e 0x19fc46e818b0cfa 0x137c092893d0ab2 0xd740e78c48828f) (w 0x24f441a82750102 0x73e46e819f024a 0x7dc0a382271121 0xb0418784b309a6))))))) (q (q (q (q (q (q (w 0x13c33f8087039e 0x126c46e819f0316 0x49449e85590d6e 0x13c3748874809f) (w 0x27c40c58125127a 0x49425984d309fa 0x86c2ca81fe809f 0x8643cd89c90fa2)) (q (w 0xfc4484087879a 0x49449e854f0ab6 0x49c3e68c4c807f 0x50c134885701ee) (w 0x156c042849b0276 0x1852093c125127a 0xe9c3f180e1071e 0x1cdc4e487870156))) (q (q (w 0x148443c807300f6 0xa843e387bd0a32 0x325c34e8c490356 0x243c4a7855b024e) (w 0x2374171819f0936 0x21400c89470cf2 0x255c092893d090e 0x494524407b809e)) (q (w 0x49428140e1809e 0x36941e6807a824f 0x5ac070830f1286 0xb8c39f4147824e) (w 0x634659418b890e 0x253c0c5818d928e 0x2374171819f121e 0x255c092893d090e)))) (q (q (q (w 0x384093803f009e 0x51c47981010226 0x21c030414781ee 0xb8c0cf803f031a) (w 0x24f424380e111ba 0x49c0278957024a 0x2cac03d403f828e 0xfc04289430032)) (q (w 0xfe070812702d6 0x1e01f894f000d 0x134c2e48013128d 0xfc09286250dc2) (w 0x2a9443a4013800e 0x49449e80f70236 0x1ec0a8818880f7 0x193203dc8570cfa))) (q (q (w 0x37409d8479040a 0x7c01e80390312 0x24f45be8559121e 0x24c17a826f024a) (w 0x38601f895710ae 0x1ec070824f0f69 0x215c01f809305d6 0x1ee0098b7d12ae)) (q (w 0xfa41fd8dd7063d 0x25f44d0857f1776 0x16143de87bb1392 0x19fc33e849b0912) (w 0x134c04640938ab2 0x9d4422408d807e 0x23409d81551122 0x49449e8b7d00f6))))) (q (q (q (q (w 0x160203dc01310ae 0x25f43de8bbb07fe 0x2362ac87951392 0xfec20189cd1775) (w 0x156424d808d0972 0x3860098b2e811b 0x224442281490125 0x7dc0f6883504ea)) (q (w 0x253c046852510ea 0x19f4092893d121e 0x1ec070895b000e 0x49a003c8570026) (w 0x1e003801382d6 0x251c2cc81170455 0x253c02389570b92 0xfc00380850966))) (q (q (w 0x6040c2826880f7 0x14bc4888da2811b 0x4c42b862f0d4a 0x256c2ac867f0606) (w 0xfc042807b0dae 0x1e092893d000e 0x4e25585710851 0xa1201fc1251279)) (q (w 0x1c2da407b8aee 0x195a049c4f91246 0x19e42f182830d0a 0x1fa457783cd0b9a) (w 0xeb43e8880b12e2 0x2bfa070c7d3144a 0x17345ae41178cba 0x24a424483cd0102)))) (q (q (q (w 0x5cc03b8178824f 0x17bc27383b080ef 0xc9a0a3c2db06d6 0x155c2a8841b178a) (w 0x156415c41499ab2 0xe345d38684830b 0x2e942e0418b86be 0x169421c85950c16)) (q (w 0x202c47787cf0fda 0x17ac10a880f1012 0x1a0c2f186730b96 0x67e27b88e4831b) (w 0x156406380a913e9 0x23b4474851b0a4e 0x23d433f868311c2 0x172c0cf84f111ce))) (q (q (w 0x23d40c5818d11ca 0x21433985e305c6 0x18e427c85ac818f 0x172c12a852b090e) (w 0x239417180850bc6 0x63436c88e8831b 0x121c5bb40c7818e 0x172c063819f11d2)) (q (w 0x31e17180850bc6 0x23a434b84fb1085 0x1fa43f584a314e6 0x2142f185cb0c72) (w 0xab40cc87f6831b 0x1d5c022809f014a 0xdac58581bf038a 0x366420d835906be)))))) (q (q (q (q (q (w 0x3dc60180fd0a2e 0x1d404e83ad0fae 0x226c4e489711306 0x19cc2e588e111da) (w 0x12e204ec0850bc6 0x384512835f07aa 0xc842ca85a30fa6 0x15430582b70b8e)) (q (w 0x2c8421c824107ce 0x1fa461686eb1a9e 0x19cc2e587450efa 0x15604182e30bc6) (w 0x1d44da81fb0139 0x20a427d884300aa 0x120c23e848b11d2 0x23b4594818d090e))) (q (q (w 0x19cc2e5859b11c2 0x27606382e3010a 0x10c2063c5230729 0x307a070c5ed0a5a) (w 0x27447540fd87d2 0x1d2415a8cfe831b 0x98469c82410422 0x6660418a731522)) (q (w 0x173c0cc82e30c05 0x23ac17184fb1086 0x1724475419f813a 0x6ae44d859d1606) (w 0x23940cf88c9008e 0x67e26988ed09ee 0x6ae26981ab0699 0xaec34381fb00ad)))) (q (q (q (w 0x178441484790b66 0xb8c3188d010c6e 0x23242e7809d11d6 0x90405084d680af) (w 0x170433f86bb07ce 0x15c30582bd163e 0x1dbc3f5806d10c6 0xb8c0cf85990332)) (q (w 0x20c2e7809d11d6 0x232427d8843010a 0x13dc472849b0356 0x371448a8ce480af) (w 0x23c2050c843010a 0xbb202bc0570dbe 0x3714408419f85e6 0x6ae0428863122a))) (q (q (w 0x15e02b84f311cd 0x2120e7c5610889 0x31e02b88e9018e 0x7b656484a30f79) (w 0xb9a10bc393039d 0x2a0c1af839108ba 0x26ec0a382fb088a 0x156433f86830ce6)) (q (w 0x1ecc6b68bea8457 0x260c4be89a1104e 0x1f1c3de87bb0eea 0x93e33f86830ce6) (w 0x27d440e87751501 0x29b4551426197d6 0x161433f84551836 0x2f5c3d9426f8ab2))))) (q (q (q (q (w 0x9d6339836b05b6 0x9846528a1d104d 0x93c13787871ace 0x2384476822b0a36) (w 0x1a0c13a85591316 0x8ae042805711d2 0x19fc4138a1d0309 0x1dcc4e982028507)) (q (w 0xdb41bf42b18ed6 0xdb42958312856b 0x156c55e8d08856f 0x148c3158cb28583) (w 0x121c04284f911ca 0x23ac02b88e911e2 0x23c404e82e30b9e 0xa408a42eb8dae))) (q (q (w 0x29ac4ce84b909b6 0x16a440a88171392 0x21fc0aa85f30516 0x85c07183eb07d2) (w 0x19fc2ac8aa707fa 0x148c33a816b0d06 0x126c02b88e9010a 0x13d447384f911ca)) (q (w 0x23d43f88be08053 0x17244758599022b 0x232402386d711e2 0x239401488f505d6) (w 0x23b427a84f911ce 0x340c0cc87ea8053 0xb8c2438cb30c16 0x23240c680478b9e)))) (q (q (q (w 0x1adc13b88f1022a 0x45602b884311d2 0x23a42ac83831575 0x9140e4418d80ae) (w 0x1dc1418a81004e 0x1672000c0010e82 0x117c00088c90fe2 0x106c3c38b671812)) (q (w 0x274c4cb858508f6 0x1dd439488ef14d6 0x205c40d851b0a4e 0x182c42e89bb103a) (w 0x1a0c33f85591926 0x226c473811511ea 0x210c04288e111da 0xb72000c05711d2))) (q (q (w 0xe4457f84b90eae 0x182c62d86c30ca6 0xdac4e489a11926 0x12d43de87bb06be) (w 0x23b40718ab31a42 0x239433a805711d2 0x23aa013c0850d06 0x2bfc25c869b1386)) (q (w 0x19d406389c91306 0x38e04284f111ca 0x17e46d980990b65 0x2640198de6822b) (w 0x203455c83590556 0x2bfc2188a250bc2 0x29406e811511d6 0x8c41ef81ef05e6))))))))) (q (q (q (q (q (q (q (q (w 0x23c423c84891052 0x38c3de8ac917ea 0x226c32981ab02ca 0x21434188e50cea) (w 0x9c2b0887f0a9e 0x23a400084f1018e 0x2fcc3fb411580ae 0x93460b85f105e2)) (q (w 0xba20d5c89b02ca 0x295440e835f0eea 0x12045618d670d7e 0x1f9c041814716ba) (w 0x182c11881ab1192 0x7b41e688f11926 0x19d447088ed0b36 0x21fc042868311ca))) (q (q (w 0x13c406380270ac2 0x51e02b88e91086 0xa3c4c18b6f1acd 0x1f643418675102a) (w 0xf7c11e88288393 0x359c050828b06d6 0x72461d86bf17da 0x2384476889b1586)) (q (w 0x1a0c27888e5018e 0x158443f854f010a 0x286464805711d2 0x1efc0098a7317a9) (w 0x12041e384c913f2 0x239402b88e9085e 0x232404180a109e2 0x31c013856110fe)))) (q (q (q (w 0x32cc305884309e2 0xbdc312805711d2 0x21fc0d5814711d6 0x15c47482310ac2) (w 0x4e27880c7004e 0x1b82013c0471191 0x1a6447a81150026 0x4e000808500ae)) (q (w 0x210c02b802711d1 0x2f842748d26804f 0x7b447580270143 0x2394009827711e2) (w 0x21400084f1018e 0x2392000c05711d2 0x21427880c703da 0x1fda009c05711d2))) (q (q (w 0x28543a689af01de 0x2f8408c86cb074a 0x239c27e818d11ea 0x23a404e88c90026) (w 0x23ac336884300ae 0x4e01480010b32 0xf4413383ff1721 0x29ac1a782f509b2)) (q (w 0x122440b8b671052 0x3294661898b0f96 0x19fc2ac89390f4e 0x23d41c482a10d06) (w 0x167436b81190276 0x2384476889b049a 0x214339805711d2 0xfa453c402791ce))))) (q (q (q (q (w 0x456130809d88f6 0xa0c13a898b0942 0x23b434185590456 0x15c474808511c2) (w 0x1b5c47a41198106 0x9c46487e70232 0x239c47888eb1086 0x1ef432980e2804f)) (q (w 0x15c4748ab3088a 0x1a0c27888e5018e 0x194c5ff4119810a 0x38c43d89a1075e) (w 0x1ef43dd87750b2e 0x31c47088ed0f8e 0x21434184f111ca 0x21fc0b2843281c7))) (q (q (w 0x17ec32241478726 0x65c0ec89f90b72 0x1ac5a980f70376 0xa2405280dd01b2) (w 0xab461f8613033e 0x11e424489f51052 0x38c54f8bf50992 0x15842ae855310fe)) (q (w 0x24541af836b0a9e 0x51c52a811906b2 0x23a447088ed1136 0x31c335866d00ae) (w 0x1b5c47a84f111ca 0x2142cc88eb0ce6 0x320421440858cca 0x153c2b0887f02ca)))) (q (q (q (w 0x23a404283890232 0x23d4335866d00ae 0x13c44728b290dae 0x166400988f1004e) (w 0x210c000866d0b2a 0x15f420840018052 0x356c055845f136e 0xa2456a82928027)) (q (w 0x13bc2de86d2804f 0xdb414685868053 0x146c53340578a56 0x31e0918c30810b) (w 0x53a071c55b0d5d 0x1eb208cc1c702a6 0x64c14488c100f6 0x27ac0f48195032e))) (q (q (w 0x29408c81ef1166 0x22cc1cd407b814e 0x129c1a580f4828f 0x2d446082890f5a) (w 0x22cc0f080b9016e 0x54e0b087ac829f 0xf8c268418d834e 0x1e242bb88c0833f)) (q (w 0x6d40c6814e8357 0x6bc0f780a5013e 0x15bc460414f814e 0x5743d641af8ada) (w 0x15c4460415d82c6 0xe6c0a741b58aea 0x11da0a7c0a51166 0xb3403480cd819a)))))) (q (q (q (q (q (w 0x5c0f483f3058a 0x6fc3d6819702c6 0x53c04f81ef026e 0x58e05381b5016e) (w 0x58c0d8815d03c5 0x27c05381ef036a 0x6340f1415d816e 0x27c0c641638362)) (q (w 0x17602e80cc8363 0x174034846701b5 0x7a416282cd057e 0x1eb40cb80170362) (w 0x7bc0b18137037e 0x2dc0a7809f014e 0xafc0c68284802f 0x60a02ec09f03de))) (q (q (w 0x16c16840698a72 0x17406d40cd8196 0x6ac0ae80b7019a 0x23042348473035e) (w 0x29c0f7814f00d2 0x69c3d64017802e 0x78200bc09f002e 0x6540a3805d831a)) (q (w 0x29445980170512 0x1a446080b9013e 0x5e05381ef029e 0x2d40d681ef00b9) (w 0x27c00b81210f5a 0x5e05288b30736 0x193c34f89cb196d 0x1a65c78c7e80bb)))) (q (q (q (w 0x43de898300ba 0x22cc1cd8b5f1566 0x19d424d854f014a 0x24a400489470a46) (w 0x29c0d78935036a 0x1ea00bc0171236 0x2dc1a087ad00b6 0x22cc1cd809b0c42)) (q (w 0x29c0da81af014a 0x27c00b884f0232 0xc340dc8a9e802f 0xa243d68695095e) (w 0x2e405b80b51182 0x27c05380a51166 0x64c0a9405b802e 0x7bc02d81e703d2))) (q (q (w 0x2941cd8017013e 0x2d7c4a340179166 0x145429d805b926a 0xa241a483510382) (w 0x2dc00b81ef1166 0x1c0402d405d83be 0x408d884f0a76 0x1ee090891b023e)) (q (w 0x1afc5ff846107a9 0x1dd44d083a912ca 0x3102052c80f1006 0x1afc23089f51c12) (w 0xb6462040a792ca 0x35dc4b340cd93ea 0x13cc49480cd0aca 0x1a4c53583a90056))))) (q (q (q (q (w 0x207440a88170eea 0x19840528405014e 0x240c4a083810636 0x14b45af89350cfa) (w 0x18a4620402b960a 0x1afc1d4840508c2 0x26843b6880f12ca 0x2963ac8a0716b2)) (q (w 0x14b4052802b062d 0xae4818941160a 0xac33f84f31251 0x1a041ac8b5f126a) (w 0x9c40e08949128e 0xa2c03d8b8b145a 0x7bc46084ff00ba 0x2e41c48193002e))) (q (q (w 0x246c07580f703be 0x408d884f0242 0xf94228402b823e 0x7041a48289054e) (w 0x202ec7010922 0xddc5de407b96be 0x17449a807b128e 0x47c48d884f0056)) (q (w 0x7bc45981210236 0x2dc05c8193002e 0x268466e89288057 0x2ae4185880317a6) (w 0xe944a4405d8712 0x251c49a867700ba 0xddc28b87010002 0x6ec0de835916e2)))) (q (q (q (w 0x22cc05c80b70056 0xae0c9801703de 0x36422084691181 0x6ec0de82990a16) (w 0x24494405d9166 0x5c0d781b50a8e 0x29648d81ef03c6 0x151449a807b128d)) (q (w 0x1740db80a50a7a 0x246c0f7801703c6 0x24d424881ae80f7 0x364035847912a2) (w 0x1ec0e0829901a6 0x48408d811f109e 0x78c2a7805d01ee 0x5c0f788b30056))) (q (q (w 0x213a015c15b0326 0x150448d8b5f0c42 0x142c38088c1126a 0x2dc400080b903ca) (w 0x78405b8377128e 0x17645981ef0326 0x1740de80e90679 0x64c00b81ef02b6)) (q (w 0x151402d405d8056 0x230448d884f0e02 0x4090811b0172 0x6ec0f281e10a16) (w 0x1740f581c1134e 0x5c0f781930056 0x322408e8424802f 0x24c400389228057))))))) (q (q (q (q (q (q (w 0x17631e82ba80b7 0x1ee0b3815f0849 0x181a052c09310ad 0x166467f85b307ae) (w 0x101451f8316814f 0x29e11b80a6816f 0x33620c8a530809 0xc62069c3390761)) (q (w 0x205c5ac8a6b0e0e 0x3a633b885d103a 0xba44fa847b0521 0xd6c1c040eb904e) (w 0x363c2648bdd01d6 0x1ca450387730f8e 0x4340bc87210e4e 0x209c3ab40eb8106))) (q (q (w 0x1dcc18f8d8f1876 0x19a42408a071342 0xa44390871f0e4e 0x156433f808302f2) (w 0x209c6dd810a8233 0x274c5e6831e8217 0x1dac3b982b11342 0x3ec37880ab0216)) (q (w 0x15644db81190212 0x248c27889310cfe 0x4664a7890f01d6 0x9dc4ad86250c16) (w 0x6400085991926 0x1744288411b91ba 0x24c42b811b0243 0x46e2cc8c4507b2)))) (q (q (q (w 0x31143208a950241 0x25fc65641218b32 0x308c1c4813784a6 0x417e830b0472) (w 0x29ea0a3c2110032 0x29f444283fd0996 0x57c072815b01da 0x1dac32a8c5681db)) (q (w 0xcf41c48cd10472 0x51c65783bd01da 0x84403f8683072e 0x16cc26086870082) (w 0x9dc305863b0b62 0x166464981210cee 0x3b600c800116be 0x3b445384f10769))) (q (q (w 0x3b600c800116be 0x16c42d984cf053d 0x207c2f0851703de 0x20e421e84050d3e) (w 0x20541fe87751306 0x21742ac883b103a 0x210442c8683072e 0x41b3867709f2)) (q (w 0x54e0258848829f 0x21da0aec10f029e 0x342442e88930336 0xf843de8815088e) (w 0x1a1c1e2804108c6 0x18ec2d885b30982 0x166413b8c930c16 0x2c3c07b83710966))))) (q (q (q (q (w 0x6400083670a46 0x21644c3885c82c7 0x9dc649860b02c6 0x41b386770b32) (w 0x14320b1c5230032 0x16cc26086870132 0x15c442940998b32 0x2642fc85f707be)) (q (w 0x20ec11e881f03de 0x20e442583970462 0x17430c884110b2 0x3dc1b884b308de) (w 0x41b38523161e 0x182c13b815d02c6 0x324c09080ed0032 0xb7a04cc11b0b32))) (q (q (w 0x221c113804103b2 0x16c42d98d0511b2 0x18fc1cb882d03f2 0x21ac468823d0c76) (w 0x58c04c84f51266 0x148c1b88b0f01ee 0x174076815d0966 0x324c305857b0242)) (q (w 0x46c1b3859904ee 0x34a02ec0190002 0x233c490848705c6 0x11c468409987ba) (w 0x1664118892f01db 0xc6c07d82208237 0x14ac3c4886082bb 0x274c4bc8ac910fa)))) (q (q (q (w 0x5743ac876112fa 0x19dc2cd80471196 0xf9c4ea415d86ce 0x640008cad0236) (w 0x58e46e805d12ae 0x1c72023c04711b9 0x99458787e9096e 0x212429182e306ce)) (q (w 0x32b412386e08307 0x1b820c6c05d0af6 0x15ec0a8833d0d96 0x54618585991926) (w 0x1a4412c842d10a5 0x13f44258257029e 0x640c6842502a2 0x1664649860b0af6))) (q (q (w 0x1fc4377414f80ba 0x5440a780a482a3 0x10b400d414f8b32 0x95c105869104b2) (w 0x29c140827f0b32 0x574575401b8032 0x9e417e89c102c6 0xf9c4d983f70842)) (q (w 0x32b41fa80650236 0x6c212804504a6 0x13f4053827f0516 0x40a8814f02d6) (w 0x1664649857b0032 0x181c68240a780ba 0x102c3678cbc8237 0x19c4471841d0c46)))))) (q (q (q (q (q (w 0x109418584ad0dca 0x29c278823100f6 0x29e02e85991926 0x286c33784e30679) (w 0x53e2cc802d004e 0x5764ab8b5f1241 0x2d7c56c86831249 0x113c0ae80c3008e)) (q (w 0x347416783e701ae 0x13c40a786230592 0x112c00a8c9309ea 0x16642bd841d0886) (w 0x328430085e100ba 0xf6c67f822d0066 0x58e00c8001014e 0x2b641d8865b13b5))) (q (q (w 0x636023867706ce 0x29458c836701a5 0x324c30580c3031a 0x33fc11682110bc2) (w 0x12c427c80190002 0x328430082c9004e 0x2efc2e1825107b6 0x542cc800b083a)) (q (w 0x340b1842100ba 0x2f3c21e40d3814e 0x20cc1b3889915ba 0x844069895711b6) (w 0x640008cff045a 0x9c25884f90482 0xf6c65086010592 0x10745df85c304a2)))) (q (q (q (w 0x17400a85990016 0x29c00681630842 0x1b240ea89c681a7 0x19bc06980dd01ae) (w 0xb24128802715e6 0xcc0b18bbf0b86 0x328467f8601045a 0x107422583db0886)) (q (w 0x17400a857b0b32 0xa2069c0a70016 0x75427e89c10956 0x15cc06e869103e6) (w 0x110c0088623074a 0x324c2bd8475062a 0x1252014c00b0b32 0xa406b40dd88d6))) (q (q (w 0x15ec2cc8c9301ba 0x3760ae88548053 0x57605281831081 0x11c1b38b5f0131) (w 0x324c30580dd02ba 0x344c2d985e1151a 0x34c5428c23006a 0x2c006805d0b32)) (q (w 0x11e00c8001014e 0x24bc46880c304c9 0x20244ee84b90936 0x148c231840d0fd2) (w 0x24c025867706ce 0xa74014804709ea 0x344c2f0860704fe 0x308c01a803b0b66))))) (q (q (q (q (w 0x34c5428a8d078a 0x324c30580190002 0x2c006805d0b32 0x2842844047814e) (w 0x16641268d2702a2 0x2662de850880bb 0x1dc43f684870c69 0x30c3fc8389075e)) (q (w 0xa6662802909c6 0x28bc2f086a705f2 0x308c01a803b0b66 0x13f41188c930c16) (w 0x6467a800d0af6 0xee2cc804700ba 0x241c0198af30051 0x33fc2f085ff0d4e))) (q (q (w 0x33d42b5803b1942 0xb24128841d08e6 0x15ec27e80990b86 0x11c2cc8c930c16) (w 0x11c36a801900ba 0x17407588da8053 0x256400c80011216 0xa442a89210daa)) (q (w 0x11c00c80490116 0x188c11987de8053 0x5542f98505145e 0x24cc1718243110e) (w 0x1741cc8009125e 0xa427a804b0daa 0x1664649860b0032 0x1740764029808e)))) (q (q (q (w 0x11c024884b125e 0xa427c84f10032 0x20aa014c0470db6 0xee467892105ca) (w 0x8dc20e800b070d 0x328467f8a850546 0x66440440478b32 0x1a0c17184050b9e)) (q (w 0x234c49d884d127a 0x427a84f3127e 0x26600c8ca10bc2 0x173c06b885f105d) (w 0x213448c8443021a 0xb3c27988d31276 0xa4c14482c30ed2 0x17f4008868d0956))) (q (q (w 0x427a80150b32 0x8dc01984f1120e 0x33fc00c8ca10546 0xd0a050c3f107ce) (w 0x286c021866f09d6 0x26435b802d004e 0xa8c00a85990142 0x1f2013cca119fe)) (q (w 0x2464417810d0b9e 0x13cc469893b109a 0xb243a8847501ae 0x16fc1288af3029e) (w 0x13c401980270b86 0x84448382a3046e 0x42cc8ca119fe 0x9e27a80150032)))))))) (q (q (q (q (q (w 0x20c2e784ed0df9 0x234c49d884d05c6 0x16fc12083e709e6 0xf1427a85990b82) (w 0x92c211402d804e 0x12fc25d8367093a 0x1df44e4842b0d26 0x173c086867d11fe)) (q (w 0x170a021c93b11a6 0x10c20783e7063a 0x20c2e781990fd6 0x213448c82e3021a) (w 0x13cc27888d31276 0xf14016860b0b32 0x134c27a808b004e 0x9e01480190002))) (q (q (w 0xb649380490dc1 0xc6c2f0865b0809 0x8445ac880d0b66 0x12fc2ec879f144a) (w 0xd9c33b810d0936 0x173c0cc84068087 0x249a03ec2e306ce 0x20ea04cc0490dba)) (q (w 0x2864208b070f3a 0x284021845b1109 0xccc2c981e906ce 0xa7433880d7066e) (w 0xa0425885b30bbe 0x46c0068041006a 0x11b41e283e10c86 0x1074213846708e2)))) (q (q (q (w 0x427b8d19008e 0x94c15e85bf0032 0x28637085990b82 0x20840d482e50b6d) (w 0xec0f4899506e2 0xccc06b85930b1e 0x178414e82fd066e 0x82c25885b3198a)) (q (w 0xa040068041006a 0x11d408d88e319fa 0x1074213847308d6 0x16642e182c904a2) (w 0x11c32183c50002 0x46a01dc4f70032 0x26cc13f8d050892 0x642cc80470076))) (q (q (w 0xee01f80a10dc2 0xf5c546801b0849 0x16641e280431232 0x6e01f80190002) (w 0x173c0cc87eb0c61 0x32b400d8ca10bc2 0x24ec46982e30c16 0x8dc0058bbe808f)) (q (w 0x646508cff0546 0x1ec43c240a184b2 0x173c4e0840f1112 0xf1400d80650106) (w 0x11c1f385bd0142 0x319c469893b109a 0xec36c85990076 0x212a00dc029004e))))) (w 0x6c49788d100fa 0xfc01380190002 0x1b8052 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1474612),(1,15089819494550180372486),(2,548888),(3,138546787311701),(4,16979255381),(7,8892091839286271418501),(8,119860593524869),(9,556767917331556939934404151844797021306884),(10,1966243),(11,68914638489795267929342052),(12,1876149),(13,1135039062862004376),(14,4169234399177667166216),(16,153933305790469),(17,963879734416236641),(18,138551150149788),(19,131956765024424),(20,1876065),(21,594280134307223653600313000068),(22,76775644991608309534621792),(27,9298019300196190748820),(31,16912449632),(33,567044846913590270780946948121),(36,139100301754455),(37,14228332628),(38,6937316980619277223369842771656711),(39,9298244473027109249109),(40,153934245339143),(41,465525885967543575225663612805292474023940),(42,4638725161255325708640665357193801070226513945),(43,63145470000283397705507921640647311389),(45,138552828133500),(46,16108003497),(48,1531279404482338836),(49,7010564481112278597672),(51,508960090515537961),(52,470471923175650568674353012818),(54,175930249445405),(58,1032479775976023695467471347732),(59,123622995624126564679229460),(61,131955824976004),(63,139649050722388),(66,20771459338869648335870904060812476462),(67,6916581480729896099687284418674729),(68,3726481016212118773782),(69,876630),(70,12147957897),(71,125358553358420),(72,92919739728025),(73,16912687228),(75,14906410433264648798261),(76,1139528365549748320),(77,783720904035393689),(78,3837359668178327298056),(81,71334740884036637108084869),(82,16912449560),(84,4685981958660562739248),(85,1842008532686258180),(86,117661972496481),(87,38386973864497125414797343),(88,515044718053547161499015979150),(89,1085485169283186838),(91,37783433354932895502073876),(93,1261107412136566792),(94,515045321926098099812703469702),(95,6567716492309864587284),(96,38388006967745193425223765),(98,3394583752915957235732),(99,9298118379386046562428),(100,623994324093756118122775158932),(102,4612235516959716188208),(103,279807093713003214743483523097),(112,4612235513112969232461),(113,29319661219434095207194646),(115,684620819028484120),(116,2576175537922622588514282166984740),(117,314468810091757570052927594521),(119,64685390558657409956192308),(120,115461787475859993350438943),(121,117661972979867),(124,11342651539),(126,12101532540046865457160),(127,1085493419445952708),(129,2576143346645528860686810162987012),(130,7896017197252722999317),(133,14906410433264178602025),(135,5772050456),(138,95044101696332307155545814380199863582271922302713864),(139,1531279405287702613),(140,5111481694371032407599835938889753),(141,623994323798635247736668389544),(144,132507192041641),(146,16913277052),(147,564565339024565516764923109393),(148,80273342496881),(150,959366236432547864),(155,15369486471),(156,99517749108884),(158,1261054626988498963),(160,8412530502476195242009),(163,1031432628577017981),(164,1010265462141191375150966825026),(165,9372026958370261155984),(166,343044673677457042470742916329455033229409),(168,15168356521),(169,14227767320),(189,15089945617330315075628),(194,115457101809206639528173615),(195,3579060210201847570461),(197,4686036008454570074160),(199,279805884528780543951089467400),(200,3910993503941611020297),(206,309521886338974361763887595540),(207,68916889244808478203216004),(209,15973785769),(210,118209446748295),(211,117108659953811),(217,62870636581021727692275848),(229,138546787516512),(230,8892105353934249648278),(231,38387896309796549945704479),(232,995412629462950021),(238,62870046294216368882516103),(245,6936696433976968110220),(246,4612194980717128286293),(250,725163659088871452),(255,13134550210374361849892),(256,8412679160296561352741),(257,15238595941778422685775),(258,1022576859976990930252071092228),(259,6936682920978659975261),(262,4612194980717128302677),(263,454910295165706265),(265,38387674840762030773149716),(267,4686022498754461663263),(269,8438041978172732971549025261453353),(271,126034501659974902866935813),(276,954862638684512340),(279,15680241428791619616809),(280,15168364679),(282,84633662774042109564674073),(285,623988277361513036796581281932),(286,436899745416683537),(287,1026919682631049348),(289,572017632325533727),(292,8892222455771368235156),(295,32245796141092947130034014981911542796086915121193),(300,17114636495),(308,12147933332),(309,12544240880417660805140),(311,106390158148574576292544591),(313,911196410662007376466395594776),(314,563017030408970281),(315,17114734818),(317,180326685499433),(318,38085074311363110877102110),(321,4686035998007800225833),(323,1842034377115516977),(324,102266259734690),(328,3579091732647842619412),(330,11946631303),(332,105016045478050),(335,623988277361495025147052269716),(336,53332153065494),(338,4612172453919945285661),(340,1711466822836895851),(343,89464348029142593092001817),(344,1445725305884565583),(345,1648379043718479921),(346,563012082607071261),(347,563003285104361501),(348,115457101809206639326847023),(352,3579082729298824781846),(355,75566202618122521378521275),(357,6003850754157854623380473691291652),(363,2292174755704676234238832587186217),(370,508966136084504593),(371,4132570614954423861292),(381,38388006981253792948478012),(386,846776247426293908),(387,851206720603758612),(392,130870057134768111030018056),(395,1387141674136010772),(399,67798375979971741878909431214751973442),(400,32039670540121858879045636),(401,31433842382078812268707848),(402,3579060206899621445640),(406,1335449),(407,14429864071),(408,31435797858561011438977065),(410,2150175607069896720337864199553028),(419,33854018477709390057422892),(423,119998505701174801837768708),(425,124258908332187),(426,4169401057654996279327),(427,34155991511547983381561352),(432,446496990489709761856502486681107944407065),(434,37782916828106975731163218),(436,1139536064345866327),(439,1080963426908545158),(440,68725181423645),(441,7047471485557815869588),(442,1139528367697231896),(444,279256163923705876),(445,9334867748498441519252),(446,6235508461952616292437),(450,1589836096182386773),(453,1531279404817883187),(459,572025878662783007),(460,1139528367697362984),(461,105014904504479),(462,1720444885033213983),(463,14966907031),(464,114859316620751259287593005),(465,76775644743861946215489621),(467,1531279404348096532),(469,5903674260050381250695),(470,1531292599561445461),(473,4538385488073689104469),(474,1753251),(476,4280036467407671468051),(477,968366839288701063),(478,887298196832829572),(479,896305396087570564),(480,114852565035854140124397653),(481,124804368744580),(484,15680241424942858838024),(485,104465551319193),(487,107599010140684363212816420),(496,116561924366468),(497,125358017388676),(503,1468220762757849094),(508,7896021699202881994838),(510,4612235521360111845405),(514,1711436586065690677),(516,12101573074642400837702),(521,115154464449364470646071364),(522,626464157218677831915835392145),(525,15053020595190753755202),(527,84122774044758),(530,131951194325124),(536,37783433354955438108090450),(537,15235268758),(538,628940038625567274414075707444),(539,104465752645785),(540,111225787599531549271654441),(541,1148555905836744852),(542,175925887311889),(546,38387896309796550080167998),(555,3579091739243838619656),(557,572025877991751711),(559,1787965337627672585),(561,15385147560759206117436),(562,309521886338902304167970390036),(567,1335320),(575,14499438108649850052614),(578,15385147558008749203492),(582,1720444884026662943),(587,3481929),(588,4169432588352093732872),(594,175934679261237),(602,37783433390982036238073916),(606,2535568626940742411793932958859284),(608,1062975418825867432),(609,131956697014313),(620,1540282755446259734),(624,4612194980717128228934),(626,270242367599198228),(640,1711436585125765173),(643,72844828049217172188422277),(647,1585336894332993567),(648,132506319208617),(654,4686036011753104908319),(660,37783433354946639397535773),(663,139650124660884),(665,257522057164249056065618214932),(666,104465148682393),(671,9335079443514820132892),(677,4612194984565083021341),(682,959366238378893373),(689,1544923141259591385534772899164267777418380128208489807910),(692,8264848494286016135264),(700,7139717697535322645810782765695020),(709,896314193254432900),(710,66497856833787026402918545),(718,117659086897302),(719,15973269654),(720,115465034364026844130983967),(724,945824577910340334819348168748),(727,37783285731455555479003161),(733,4612194980717128286268),(746,881448370989410184922258546724),(747,126035128835757662777286697),(748,25692699239116721896062996),(749,138553565610036),(750,15384967400829514850329),(751,1144052860663316666),(755,139099496235048),(756,15385052987366524493860),(760,14429765779),(761,11544027286),(762,67102393593621030745907342),(770,1080994217999302828),(772,35062575402969442786942995),(776,13577375657532561621039),(778,1648386740299874350),(779,37887338763713381454345414669430349972),(782,1335422),(783,623986765134124680453202059284),(787,9371513496330056687701),(790,4686035992509906411545),(793,1144046262788145343),(801,14228693133),(803,6494015113552454615174),(817,12148088965),(820,1265581320789745743),(835,8707894651362471116941),(839,153933305774097),(841,15384967400829514850324),(848,1711436585126035516),(852,562997787881807901),(853,1261055727171264537),(856,28454666288),(857,4169459613798484131888),(860,118209446748319),(862,15973531783),(866,572017632124321840),(867,125358688600148),(870,37782510914158511343714324),(883,1769950938648330244),(888,1823994134176776196),(890,103366241001619),(891,139100368904339),(893,9371909852130196578344),(895,187470893776944),(900,89464348029142593159110694),(902,115460680878399298263294048),(904,2213847999418284015624),(905,207993875794555023565875363844),(915,3514649),(916,3547417),(919,132506520772806),(920,314470926191642827008533577776),(922,7896008200498829254789),(931,139650795937950),(934,963857191877664901),(935,14499618272979467206722),(936,1144046262788169902),(937,6198808653876867432469),(942,238710573406298120),(947,15385147564608570695757),(954,3547457),(957,9334867736401463705624),(960,1261055726097432583),(961,1135012122142802076),(963,14942340130748496445506),(967,6247244631740855176926266120110086),(971,12617949317),(972,125352782299236),(978,12148138134),(980,89469365773264254690205732),(985,14020088513050675290157),(988,1143994578694602878),(993,4612154417530397818888),(999,3449189),(1000,3481957),(1002,508940844431228945),(1003,940942028867007175288410374204),(1008,684627416702812184),(1014,3481969),(1015,1008886589873487968),(1023,5111763974927156791759565879345288),(1024,126034354072493372836585513),(1027,1540353673946251286),(1043,175930383654953),(1059,311995045965313444840839938078),(1069,7748752016770491319466175593431084),(1070,14093884498193632993367),(1075,8412530547011919970441),(1098,761197407266455684),(1100,83572547723273),(1103,887298197302730884),(1104,7047417433565187727496),(1105,562996686222655517),(1110,257522057164172478927826354196),(1132,62870636653085369849487502),(1143,3547433),(1148,279245718563225617),(1149,1008926177124515936),(1152,3969690553638714945877731433676775144420655140),(1155,98967322140813),(1156,1144039658134085701),(1174,4612194980717128228900),(1180,1860079563360182359),(1190,6161680929068318793736),(1198,30528956037008634526974032),(1201,12752167062),(1203,12618104422856248696854),(1206,4612194980716792684580),(1207,1002816059063739968965534875654),(1208,3416421),(1209,3657466509564609364549745593785629328673931268),(1214,3383639),(1216,38388006841633956014825492),(1217,3416445),(1218,3121505),(1221,4612235513113774637133),(1222,7564052382712138514580),(1225,15973376166),(1227,12618104422856248205331),(1231,38388006850642804537008153),(1232,3383679),(1234,38388006981251043833643039),(1236,38388006981253792948256799),(1240,1261055727171215367),(1241,1144046262788087982),(1243,51682885181447),(1251,140199679221910),(1252,3416405),(1253,12752167081),(1256,15168225449),(1257,3514721),(1258,34155733464315227883773977),(1260,12752142511),(1262,3449173),(1263,77077876239290302634074135),(1264,12751913107),(1265,2892085),(1266,1932099771653857362),(1268,1106912743459423043588),(1274,262470492037476332793191841836),(1275,102763306875732796166021140),(1277,10920927384338228887560),(1280,12617949332),(1283,3416373),(1284,10367592619970448998420),(1285,97868280225942),(1289,1144031964439003286),(1290,15973531817),(1293,140200551743650),(1294,3137857),(1295,140199679221913),(1296,1648386740299874343),(1297,35062427851552446051024916),(1298,3514709),(1301,999917328065151135),(1305,1819512527466643500),(1318,13134550210372281212969),(1319,139100368904325),(1322,4686036008453496356924),(1328,175929444237353),(1331,277332120402534598015944507438),(1333,3449175),(1337,3449161),(1342,1144031963700273247),(1346,9298240002969432588484),(1347,38388006967745192619638820),(1348,37783433390982036103757884),(1349,1139514621721690274),(1352,3449129),(1355,63145550647122476797166260155119534116),(1357,12148048020),(1358,62870046267194771252543621),(1363,4686035998007800537158),(1364,15167725703),(1366,99517748191253),(1367,1069618581506773910340428619824),(1369,1585335794821480533),(1371,11946606727),(1372,14020097521899197399100),(1375,13134536697924198768681),(1377,122408425186410819356295234),(1379,4279923881266418958356),(1382,9371972909676570591382),(1386,1148555905367113890),(1387,119688342092277903713206338),(1395,1148517422325842070),(1398,4686035992509906411542),(1399,3514697),(1403,7047444454062500708488),(1407,1531279404817883218),(1410,563000536660877337),(1412,17114218671),(1413,1787965337157812228),(1415,4612100396326377136148),(1417,228701170245652),(1418,12752167047),(1419,11946811551),(1424,12101519014403300991001),(1426,126035128867289459990429732),(1427,140199880548505),(1432,945836970728197497618478645288),(1433,153941761531924),(1436,125355601207437),(1438,12544240884268098887705),(1441,12101573076292473487368),(1444,35062427820024499074736153),(1445,12617949348),(1447,4612208498113080041532),(1448,626473226597592430477972045996),(1452,3547445),(1453,1531279404817883156),(1455,563003285439946777),(1456,54407860551667615931891737),(1459,14610298737421724516418),(1460,3394583752916225695752),(1461,4612222006162847604756),(1464,851279847053607069),(1466,115465033918161135172050969),(1468,1261037034399662085),(1470,8456732784),(1471,959366236432547868),(1474,12147916837),(1475,881468017325287038254517600324),(1481,35062427820024499074736148),(1484,968382781602914387),(1485,10920981453922841731110),(1486,3481897),(1493,35062243352584858605109268),(1494,1022438075987951764),(1495,1261055726500126728),(1496,176473294143496),(1498,279249566853939220),(1500,153941762449433),(1503,117661570228358),(1507,9335047910074916995096),(1510,193520556818509),(1512,153934379556886),(1520,17114144918),(1527,31433584114150981452873736),(1529,96768366002309),(1531,14020097521898996146236),(1534,1711436585662906427),(1536,1531292599292960835),(1539,13134604256868827963428),(1542,1261054627659587589),(1543,175930383761439),(1546,881519697723429898089327763533),(1548,117662039064600),(1550,14294892568),(1561,31433842382078812268691464),(1566,72845418376549429549342860),(1570,16175087791),(1572,3837359668177857445896),(1573,131948912214040),(1582,1026924081281597608),(1585,7859128224801036189853),(1586,9408965508355497230498),(1587,17114710242),(1588,1085485719441686679),(1589,193520556818449),(1591,12147204133),(1599,35666890770370808653692950),(1603,37178822821652089652568086),(1604,8412530547011919970436),(1606,990912328840544404),(1609,15973761121),(1614,37783101282034714451288105),(1615,5903665252851260727429),(1616,15839568068),(1618,14093884498192559169598),(1619,6678478045741919027240),(1624,11946680455),(1632,13134536681430517702697),(1633,4612217496515839189014),(1635,563012082606710825),(1640,175930249560117),(1643,35666890761360860283920406),(1644,38388006981247193865224221),(1645,4686036008453026594845),(1648,8449626707038980866180),(1650,270242368672964628),(1655,968389382498410646),(1660,9335178518314481852525),(1663,15369535652),(1666,8707894651362471149736),(1668,1585320401323089951),(1671,11946762390),(1673,11342741640),(1684,117110136406173),(1690,815249400700018821),(1692,10920940892388331913241),(1697,11363649245956354228265),(1699,11363757363134139375652),(1701,15385039467769401614361),(1702,262463237744567271133242507268),(1703,10920940921525658525704),(1704,12987985065750416695304),(1705,881448370657337264748827418629),(1707,1441214007326769193),(1709,15089828501747556081668),(1712,14647106646730057334788),(1715,1819524075560099884),(1716,10330568516986596392967),(1717,8412530535465772695652),(1718,945889557857643590370040889423),(1719,89471357805394803795492870),(1722,123314344715807602564980802),(1724,1387164214124453908),(1725,8264956580677140070496),(1729,3910970977696532979718),(1734,13577312604388730724423),(1743,12101532534548031938567),(1750,13577312604388730732585),(1754,6641539518845151330325),(1757,1819512527668027438),(1758,8264952076524132671509),(1762,810733705034899477),(1764,1085460430070096008),(1785,12148088982),(1791,1008893737839919200),(1792,15089819494548301324294),(1796,115457101795695841719599151),(1818,9371648634557662142485),(1823,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1465863 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180422685350191 0x1b2c00c8ca1150a 0x13ec370859918ce 0x227c4f084248077) (w 0xb944174047802a 0xa7415385e10ac6 0x10401a811b0b66 0xf14321804707b6)) (q (w 0x2efc2e182410076 0x21b436581370ad2 0x1b84354825918ce 0x12c469893b124e) (w 0xfc00d84fb09f2 0x9c00c80010b32 0x24493401b8052 0x26427d84f90096))) (q (q (w 0xa400c80270036 0x94c07a83bc8037 0xa240e6830906a6 0x74c09b4027988a) (w 0x69c14f81c30fde 0x1a1c108875d10da 0x9c2fc85b30982 0x132c26283dd1bfe)) (q (w 0x234c04188af099e 0x9dc49f845b1112 0x249c1b3884d0b32 0x13e436d803f09e2) (w 0x9e27b80190002 0x7bc11d87ff03a1 0x21b43ba843d105e 0xcc202875d101e)))) (q (q (q (w 0x17e41088907007a 0x328467f8ce10bc2 0x116c0418889004e 0x249c49f83670d06) (w 0x13dc27888d3109a 0x9dc00c800109f2 0x9e36d803f0b32 0x36f427a809b0e19)) (q (w 0x200c5ac89a1062e 0xd9c3418405101e 0xce000893f1232 0x168442c810d1249) (w 0x1014401897d1342 0xc6418b865b0cc2 0x216201ac3670cee 0x2684393839d0d56))) (q (q (w 0x3c201dc7590ec2 0xd43ac803b1342 0x24cc341851c806b 0x1a0c05b4035806a) (w 0x224c4428db50077 0xd60008367006a 0x17d400884710e5d 0x1a5416340118a6e)) (q (w 0x162400880250a9a 0x4600c85990b22 0xd9c43b8dc50075 0x7c411d403b8002) (w 0xec1528528808f 0x20c3ae403b8002 0xec4348849119e 0x11c01282c70d02))))) (q (q (q (q (w 0x13cc01a839b0022 0xf4144803309f6 0x17e41048211120e 0x33fc67080ff0bc2) (w 0x9dc00c80011942 0x1b6c01f8599188a 0x126c4934011804e 0x21344ee84f50972)) (q (w 0x19dc55c8b051012 0x17e4260402586ce 0x7d407b809b038a 0x27741ce84bf1112) (w 0x311440188091342 0xdc443688af0cee 0x213424d80250a2e 0x9dc49f80430c86))) (q (q (w 0xfc36f83c51232 0x166400c80010db6 0x19c2012c011004e 0x26342ef80f3028e) (w 0x17641f080f70842 0x130410880410502 0x10142f085b31a0a 0xd9c493849b004a)) (q (w 0x24641b8886d0d06 0x1b7c2cc8277127e 0xfc00883c5004e 0x9600c80010db6) (w 0x21346de86931625 0x24641b3802509ea 0x441e286df11a6 0xfc00c8001004e)))) (q (q (q (w 0x46014801b0db6 0x440d1812100b9 0x274427481508023 0x1b2c19d80198cda) (w 0xd0200dc24d17c2 0x66126833b0032 0x24646de83cd0189 0x9628b853f109a)) (q (w 0x9e09d810d1769 0x20ec2e485610e61 0xa6427885510b2 0x9c49282431109) (w 0x15240d080250052 0x1d1c37086050d6a 0x2fcc00082d30532 0x13cc515807b0cc6))) (q (q (w 0x93400a84f509e2 0x109c20e860b0712 0x4ec332863308e6 0x26cc4e8866d1a1e) (w 0x4400d8019059a 0x24bc2e486b2804b 0x1b8401680491252 0x133414b8b50804f)) (q (w 0x1b84013837b0652 0x9e169801509fa 0x7fc03085c9125d 0x25245ba888a8053) (w 0x25f44d080291252 0x1c8438f89c912e2 0x222c24d862c8053 0x223a016c9291292)))))) (q (q (q (q (q (w 0x25f44d0895916ea 0x18429987950b92 0x14ca019c3cd0936 0x25b42e4852d0642) (w 0xf34019808b125e 0xa40b8802d00f2 0x21441be884a8053 0x114014884f10aa)) (q (w 0x84414b83c30736 0xc1419480f701ca 0x165422986630452 0x49427b8d0f0276) (w 0x5414c80270dba 0x2744332866d004a 0xb34319841d1366 0x641c4860b0036))) (q (q (w 0x1bfc03040298022 0x32c44a81eb1b8a 0x1d1c11f8d1300b2 0xb4c1c4874d0296) (w 0x164c00c80150532 0x1b74092800106ce 0x21644c088388067 0xc40df8dc506f2)) (q (w 0x56c0ed88a10786 0xe2424d803302c2 0xa643368d0f0276 0x163c2c98019002a) (w 0x1b74092800106ce 0x332019c4f7011e 0x24bc49985e30d06 0xb4c00c83890066)))) (q (q (q (w 0xce00086dd024a 0x76c1cd858d1061 0x267c01687d510de 0x251448d884f1292) (w 0xe241b380331252 0xa643368d0f0276 0x49427b8019002a 0x42c785930dba)) (q (w 0xa6401380290067 0x10743058389002a 0x274433686650c66 0x6c00c82cd1366) (w 0xc12012c0250022 0x1d1c144823f0692 0x16444a815b01ca 0x945f9826704da))) (q (q (w 0x19b4687824d002a 0x6416689b313a2 0x2a72012c0110036 0x9b444a814b0072) (w 0x5540bf818102ae 0x343c012809101f2 0x1d4423a89d10cda 0x6c16686331366)) (q (w 0x6e00c824d002a 0x9b401c80d50295 0x5540bf81810b16 0x93400a809101f2) (w 0x212c0828bb4804b 0x9e01986e10092 0x7ac16980190712 0x8fc68980d10196))))) (q (q (q (q (w 0x52c3a380e51402 0xa6409d874d02d2 0x9a014c019002a 0xc401781390376) (w 0x75c450839b0b16 0xa64014815b03b6 0x4ec1c4801505a6 0x2efc2338471004a)) (q (w 0x9e00c806509d2 0x24bc4998a87122d 0x2a1c44240299252 0xbe447888b1126) (w 0x23c24d8aed0745 0xb442740318052 0xbc0148031011e 0x6e437085db033e))) (q (q (w 0xc3c05880d90dee 0x1bdc370402986b2 0xcac014859303fa 0x56c0728747047e) (w 0x99c32383bf0422 0x54012802717e6 0x4ec3358019049a 0x2efc2388467083a)) (q (w 0x252012c06509d2 0x934689826705de 0xa62e48498804f 0xd9c0bb84850e41) (w 0x223a016c84d007e 0x222a018c92f0582 0xc401489290582 0xa4108802c8053)))) (q (q (q (w 0x9c14b826d00d6 0x3e427e84d10a2e 0x93400a83bf07c6 0x9e5df841d07ce) (w 0xa63a682250121 0x39409c80270001 0x1b641d28029077e 0x4ec0128c650daa)) (q (w 0x19427486650cd6 0x17042cf8993073e 0x93400c801b142a 0x7b200dc0150022) (w 0x17241b240258a46 0xd9c2dd40278bc6 0x3ec6b080128053 0x1df45a140138212))) (q (q (w 0x1e41e88109043e 0xf9c5cc402d8b92 0x148c270820d004e 0xce56180968063) (w 0x359c32986591c11 0x17746bc83a71b76 0x1db44d08a071392 0x14840198ac30ed6)) (q (w 0xf3424386791446 0xe9c24f86f08067 0x1e43ba89c9012e 0x31243e387bd00e2) (w 0x121c2e480330b0a 0x1e043c74033879a 0x1fac5398360806b 0xad41e48dad0e4a))))))) (q (q (q (q (q (q (w 0x178c2e58141090e 0x33a01cc30f0106 0x148c013403b8b96 0x1066638000807b) (w 0x1f5a021c7c10b09 0x1e6c51287d1101a 0x1765438858808f 0x47420f8ab70251)) (q (w 0x222a030c3030256 0x19609d815515da 0x444278531004d 0x13ec279884b0936) (w 0x2d2a03ec4f702a6 0x96c156821116e2 0x1d3c3ee8a210c2a 0x1fa4139863908b2))) (q (q (w 0x214400280150e8a 0x2e12048c84105c6 0x25c403a83cf01ee 0x17203ac3cd0cf2) (w 0x62c4fa836b042a 0x24430886b70152 0x14b428f80750fd2 0x214400282e3004e)) (q (w 0x178c42085cb0cf2 0x20e442080410936 0x54c427884b00fa 0x4427b84fb09e6) (w 0x19640ce405d8036 0x1f61b386770cc2 0x17241e68047074d 0xd9c086807d0bc6)))) (q (q (q (w 0x13dc46740478bc6 0x2982023ccc7008e 0x4341b380831762 0x11c46a84f71236) (w 0x11e02e801b0022 0xcac1088359150d 0x234203ec3031536 0x2adc0b083891662)) (q (w 0x4bc1b7806309e6 0x235418188df00fa 0x205436c84f7119e 0x23542e488cf00ea) (w 0x7ec57b406389ee 0x355c3b78a910f52 0xd645b889d90712 0xcac43382111672))) (q (q (w 0x130c00a83031536 0x3dc1718bb480fb 0x4ec1b78b150712 0x18c03e836f156e) (w 0x4402380010606 0x11e02e816b0036 0x5843a3878318b9 0x18e1818b15156e)) (q (w 0x21bc43483cd079d 0x2e744b8877100da 0xcec120825b0e8a 0x1a6454d80370422) (w 0x1e5a036c2e30606 0x1b407b82e3060e 0x17402384f70986 0xe244a6407d8022))))) (q (q (q (q (w 0x4d40728963067e 0x13dc036808300fa 0x5ac00884c305c6 0x1b6181804700ba) (w 0x20342d58c6f0d45 0x2cf43cd8a250fa2 0x233c1e685310766 0x178c2e484f70ce6)) (q (w 0x4403688d510c2 0x176023805d0036 0x21ba01ac2d90069 0xdc4467406d998e) (w 0xb8c451891a80fb 0x218203ec07d198e 0x427b807d00da 0x6c008804700ba))) (q (q (w 0xdd41078916808f 0x49202ec3991252 0x2152023c0470dba 0x4107806d89f6) (w 0x13dc49088db128a 0x2462988b6880fb 0x1e5c37a8cb10849 0xc0c00a8b1716e2)) (q (w 0x2c847008d74812f 0x125c1d684bf1b3e 0x1c8439289c90ece 0x21cc04b888f046a) (w 0x2424d81250122 0x252c48584f3125e 0x25141e686790986 0x248403e88db0106)))) (q (q (q (w 0x44023806d09ee 0x2b9c29740478036 0x1f627c804a80db 0x2943d185230bd1) (w 0x312c33f800912ce 0x236c261894512b2 0x156c09d8a9b0422 0x223c49d8159125e)) (q (w 0x4ac69a806d02aa 0x5418182950056 0x193c643409190aa 0x2dc4439852b07fa) (w 0x24c50d867313b2 0x223c2ad80910daa 0x4ec0ac8155125e 0x1e5c0958d3500da))) (q (q (w 0x5442a82950056 0x1b6181893b128a 0x259c32c83fd0e25 0x1ca463f802102e6) (w 0x1eec4be89970f8e 0x242c22b806f0b06 0x318c439402192ae 0x16bc1bc892106da)) (q (w 0xe9409c888f01ee 0x277c00a83891436 0x1f1c02b406f8606 0x1c9c39489830ee6) (w 0x842ab8bd10e42 0x255c661890b0a56 0x2dc419540219276 0x84439836f00af)))))) (q (q (q (q (q (w 0x255c187806f162a 0x277c00a893b1612 0x3dc36640218606 0x318c5b889210656) (w 0x1ca45e8406f802a 0x14ac1b6869f101e 0x193c329806f10e6 0x255c49d89df0042)) (q (w 0x19cc0a083031612 0x24ec4a286d512ae 0x24ea010c06d11b6 0x1b603688db0282) (w 0x2482037c6990dc1 0x255a048c00906d2 0x84036809100de 0x262c28d81148043))) (q (q (w 0x156434182fb0506 0x1dcc252833a80db 0x2f4404487270482 0x1f0c036895913be) (w 0x242c1b384c30106 0x251410c867b1296 0x84000893b12ae 0x6c04888db008e)) (q (w 0x175c40a406d8022 0x15644908ca50a46 0xf2c4ac84f90712 0x255c1b3893b143e) (w 0x2acc2eb87bc8113 0x312c2ad83670a46 0x1b442a8089111e 0x446d893b128a)))) (q (q (q (w 0x2444ab80470042 0x1da036c0110036 0x11ec5b3841b0026 0x160c2c28bcd0a36) (w 0x26c46a88b79066a 0x13e442a80830772 0x1d8424b872713a6 0x242c1b383190ebe)) (q (w 0x130c4ab88db1296 0x236c4a282190cf6 0x1d82009c2fd0122 0x148c1b38d4313ca) (w 0xbf400989210936 0x2514048895700da 0x8400088db1276 0x4e008801b008e))) (q (q (w 0x1f44291811703fd 0x1b63b08a250ebe 0x1de10784f510a9 0x251403b84f11241) (w 0x11c010800111b6 0x4c49780110036 0x34e432f89008027 0x350c28d80fd055e)) (q (w 0x175c5398a911a8e 0x1db43b78a0712e2 0x8604182190cf6 0x274c2c284d50039) (w 0x1dcc243808313aa 0x331c1b38a611252 0xc8c26a8042803b 0x121c04189d50792))))) (q (q (q (q (w 0xb8c4a389310432 0x199c67c401d803a 0x2984268863906b2 0x1dc41e287f30a86) (w 0x63c18880f7020a 0x121c04183570792 0x124100805d1252 0x7600082e3003a)) (q (w 0x211a021c0fd12e5 0x2ebc6a38bf70742 0x2d644c183b119a2 0x1e143be87750e52) (w 0x172433d83b90086 0x178c0168367090e 0x211a02ec0290a36 0x33445d78bf70a02))) (q (q (w 0x1dd439489830762 0x178c1b387850efa 0x3ec504816e80ef 0x1dc021813f0602) (w 0x172433d805d043a 0x178c0168367090e 0x522021c0290a36 0x1f1c280863902f6)) (q (w 0x1c9439489830fda 0xa845b3405d8e42 0x1de07d816d08be 0x1dd45ac80350761) (w 0x5cc6ad81490f8e 0xb62f1802d06ce 0x5241d88501050d 0x2d644e9876d101e)))) (q (q (q (w 0xd61b38761140e 0xebc5cd819104c5 0x8643b6874514c2 0x54a044c2e30b96) (w 0x24e080809189e2 0xcc204cc1130121 0x26e17185cb079a 0x359c3078ad70d89)) (q (w 0x142f286d510b2 0x2841e685d48143 0x24404d83631b76 0x19ec00286f11616) (w 0x26404982e30432 0x2f1a049ccc710ae 0x19ac505841519de 0x21c13540998cda))) (q (q (w 0x232c019409b8b96 0xf2455786b08067 0xb8c24380830622 0xcc46f40a18b96) (w 0x2182019c8d5119e 0x331c49140a7856a 0x83c4a340a99236 0x2352054c0a916be)) (q (w 0x13c44674025804a 0x9646e80250163 0x1de41f7860d0919 0x29cc09e84090dce) (w 0x1e403887291342 0x31243e387bb0f7e 0x121c2e485610a1e 0x232c26985e7079a)))))))) (q (q (q (q (q (q (q (w 0x4086803280e3 0x1b545a48861012e 0x19e41e6807110fa 0x9424384f1119e) (w 0x13d4420402591aa 0x4c00d8011004a 0x24a012c4d30116 0x26c019c07312e2)) (q (w 0x15840008c490112 0x22c00d8859159a 0x43c1e684c3038e 0x121c008884f09a6) (w 0x13d4012801305c6 0xc442b40718daa 0x13d4087884f00e2 0xc626980130022))) (q (q (w 0xf0401e83cd0825 0x213c33985e30a46 0x213c2e5809100e3 0x1e62698c1c80e7) (w 0x22404d8033031d 0x172c269808b05c6 0x4c03c8153079a 0xc40ac884f0432)) (q (w 0x85a019c0250022 0x15844ae86530cb2 0x1b543bd88590a4a 0x1e40a980330002) (w 0x213c0398857090e 0x44018815902ce 0x2e4a018c0250026 0x4b40a98679079a)))) (q (q (q (w 0x9a455b883901ee 0x20ec0b28097090e 0x9a2019c303109e 0xcc039c15900c2) (w 0x17a410d403389a6 0x226420a80990a2e 0x26c0c780f71b8a 0x410c85cb05c6)) (q (w 0x1c442b83cd02ca 0x5942f9827f021e 0x13d4427883b0b96 0x5400880310066) (w 0xc601284d30026 0x439280a102f1 0x20c49281410792 0x1c60a080008067))) (q (q (w 0x4401884d3041e 0x3ac3cc4079804a 0x240c0a0800116be 0x134c045801100f2) (w 0x2a203cc031004a 0x50401980010daa 0x4427880791236 0xc401284d30026)) (q (w 0xc6278891a804b 0x72019c14301c5 0x94009801b02d6 0x7600884c3061e) (w 0x1e6004836902a5 0x2460a98369021d 0x24466384f910ad 0x54c00980110036))))) (q (q (q (q (w 0x13e44274091803a 0x4400e81530122 0x327c00b81288123 0xd5444581550756) (w 0x8f407b883103ee 0x21bc1b38523161e 0x24a40048187128e 0x81a00bc487109e)) (q (w 0x22419885e906b2 0x21ac0fb8189083e 0x9ac41680f70222 0x63c043806b0102) (w 0x241ba808b05c6 0x86464e83cd00b6 0x130c04884b3002e 0x440098025003a))) (q (q (w 0x23441b48398802f 0xb46bc805c803b 0x10c5a7851b00ee 0x19ec01a802906ce) (w 0xa624385c90bc6 0x237c2c2898517ed 0x2102016c4870df6 0x232c46b84f90052)) (q (w 0x9400e88dd11a2 0x4400b88d50026 0x126c01e40298036 0x7446e8029119e) (w 0x4400b88d511a2 0x5e01280130036 0x84449684f902a5 0x1e409588dd1536)))) (q (q (q (w 0xc0c0b582950056 0x1554430401d91aa 0xda446e82b5005a 0x2372014c8d111aa) (w 0xa41cc88cf0182 0xa646a86fb11be 0xb607b80570ea5 0x16bc09d89c710f9)) (q (w 0x148c0168b6b1756 0xb642083030936 0xb44678c63014d 0x2c2446e85e30ce6) (w 0x235418180290daa 0x54468801d11a2 0xa445568066803b 0xe44ad4029890e))) (q (q (w 0xa42ac89491226 0xa61b484b30606 0x15642c2822f0f81 0x29442c84870bc6) (w 0xda42618029109e 0x3062014c01d09f2 0xa600e80290282 0x121c4438a7d015d)) (q (w 0xcac134835902aa 0x504171884b00c2 0x2522016c3031266 0x55401789a5004e) (w 0xd6454d82690422 0x1e5c09586750a46 0x1e4015849b000e 0xc0c0b582950096)))))) (q (q (q (q (q (w 0x13f400e8029005a 0x12f2013c0010052 0x2d2c195821101ee 0xb5c21c40298606) (w 0x153c2a886d30c16 0x301c26e89671b1a 0x4ec2d283450ca2 0xdcc21d82110512)) (q (w 0xf4c54d813904d2 0x30044fb84b901ee 0x25f44ee87cf0fda 0x1a8440188091016) (w 0x178c014835916e2 0x19d424d83030b96 0x193c54440298a46 0x2c9c445848719ae))) (q (q (w 0x213c08384e4805b 0x2dc409d886f005a 0x19d424d832b04d2 0x2c2401482e30a46) (w 0x2ccc427402d8606 0x34244458b27138e 0x1e7c4e487290f7a 0x148c33a830313ee)) (q (w 0xcac1ac802c805f 0x54014802f01ee 0x1e00383031612 0x21bc1718487056d) (w 0xb6295854a8053 0x178c01688650071 0xb415a8838805b 0x23c63184f90052)))) (q (q (q (w 0x1b5400383031612 0x2ea003c01d002a 0xcc1e488910e4a 0x251c05284870106) (w 0x1e36a801d000e 0x36b42958b250fd1 0x8445b8848710d6 0x212c0308a9b0656)) (q (w 0x24c40a085cb0bc6 0x1b5458480071252 0x4181801d004e 0x540088025002e) (w 0x1e00980470036 0x19cc4b88983152d 0x201c36940178bc6 0x10e46d6860b0802))) (q (q (w 0x1d143d187e904ba 0xcec1088241002e 0xd6450d8ad51536 0x4ec3cb8d350256) (w 0x5414a8d7b0056 0x1adc49a85e30b96 0x234c17183031612 0x2464631886c803b)) (q (w 0x1d1400b807506da 0xb8c18185cb1a72 0xd6407b8ce4802f 0x5c1088b4b1536) (w 0x24d400a801d109a 0x234c17183031612 0xaa00bc06f124e 0x246200ec303052a))))) (q (q (q (q (w 0x5c49e800906d2 0x38fc5da4017924e 0x4ec0ac8389109a 0x2a2c3d289d905c6) (w 0xc0c00a8797149e 0x213200ac4f11232 0x322400e80f7017e 0xc0c469801500f6)) (q (w 0x120c02a4015802e 0x172c01d807508fa 0x213200ec5e3079a 0x5401f801d00e6) (w 0x5c26984f11232 0x234c49b88ff126a 0x234c49a8041002b 0x83c27a884c802f))) (q (q (w 0x24f40048927003b 0x44698935002e 0x13e448c4017802a 0x4400d8013002e) (w 0x234a012c007008e 0x6c00a8001198e 0x4400389350026 0x13c44934027808e)) (q (w 0x94013893d0092 0x4c00a80171232 0x6c02380070022 0x742788918800f) (w 0x10f2009c011126a 0x9541b4803f06ce 0xf341b38800802b 0x540478009009e)))) (q (q (q (w 0x98c3a28b9d0ee2 0x95410c82e10102 0xc7a00ac9350b9a 0x1a0c33f8d6d01c2) (w 0x1b5c6cf893f0006 0x20043be87a3102a 0x126c1e683670bb2 0x23fc3128009009e)) (q (w 0x173412a8219126e 0x165423f88ac8007 0x360c2e1873b05fe 0x2c846cf83e71ade) (w 0x20c12f8241055e 0xb2a004c5cd0432 0x5e0ba8d69027e 0x2efc0e88bad0b85))) (q (q (w 0x1143f7809f187a 0x5c07b80fb0596 0x69c00483c507a2 0x2224169824103de) (w 0x2ebc69c825f1a9e 0x23fc39087450efa 0x249c2e68219126e 0x2e446c40098106)) (q (w 0x28c11d88fb05e6 0x36a00bc1ef013e 0x2aa40ee81cd0536 0x1fbc6ff8253016a) (w 0x116c44481ef002e 0x12a425385e1127e 0x2eb4268840504ee 0x145c1e2865b01ee))))))) (q (q (q (q (q (q (w 0x12144008d43062e 0x22bc0048a071306 0x20bc2e68219061e 0xd9c27c884d002a) (w 0xc48c8369007e 0x4c4938007126a 0x323200bc2550022 0x145c1e288fb01ee)) (q (w 0x20042478493062e 0x2400b8a07090a 0x20c1b3875d10da 0x13e41b4884d007e) (w 0x5441780031232 0x1c00989270b9a 0x4449a821904aa 0x59400788948007))) (q (q (w 0x1a3c444882f0776 0x352c3b68721181e 0xc3c457884d1b7a 0x13c42f8891909ea) (w 0x1b5c49f8367049a 0x37fa004c6db007e 0x6422d88890a0e 0xd9c004859d124e)) (q (w 0x9340088935115e 0x1b5c49f86db007e 0xe003800311a6 0x285450080e50b15) (w 0x272c18186410532 0x29ac26c40099be6 0xe742b383e7102e 0x57c01b89270492)))) (q (q (q (w 0x9b402c83c301ca 0x4ec44485110012 0x272c3318df31bfe 0x72c18188af049a) (w 0x1b5c49f86db0c4a 0x18fc0d9882e801f 0x16402f85c511f2 0x21341c9825300c6)) (q (w 0x5f444487ef0b16 0x32246ff80f701ca 0x1b6c18188af0022 0x3c46986d7127e) (w 0x4e00380030002 0x21b448c853108c9 0x4ac0978133109a 0x20c5f7401581ee))) (q (q (w 0x222200bc13b0b9a 0x10dc2988927134a 0x213427c804b09ea 0xdc19d8241002e) (w 0x19cc36b893f10da 0x234c36d86250396 0x8441818359001e 0x126c02540179536)) (q (w 0x249c0b48aed09f2 0x94458b8c691112 0xd6400a801716e2 0x4c006800b0f2e) (w 0x19cc18188af0276 0x24fc3418011126a 0x1b6c31281cb0dae 0x2e00380030002))))) (q (q (q (q (w 0xd644368cd91231 0x363cb812f0266 0x48c4368cdb1231 0xe2400687ef023e) (w 0xc0c4b18269156e 0x1fbc2c586bc801b 0xc0c4578c8901ca 0x27645b880168027)) (q (w 0x1e5c1ac8299002a 0x4ec00586410026 0x19cc341800f001a 0x1b6c36b81cb127e) (w 0x24d400180010606 0x1c3128011115e 0xc36f80068007 0x20243e78abe8007))) (q (q (w 0x126c2ac895c8017 0x3e127826e801b 0xe343c789e30af1 0xd9c33982130722) (w 0x359c1588cd08027 0x3ec05586f10836 0x1a0c4c580130212 0xbec28d8559136e)) (q (w 0x212009c67306ce 0x61410185831316 0x1a0c2ac867f10ba 0x20344e988031342) (w 0x5e30d814c802b 0x19cc00980150f65 0x24a41c58d428027 0x26844ee885d11a2)))) (q (q (q (w 0x203c401880916b2 0x6e1b385231572 0x367c3848d471a99 0x8643a2877d00da) (w 0x24cc46f84630b9a 0x6c4a489531212 0xd9c58781010226 0x3544561401d8a46)) (q (w 0x1f0c08588270af2 0x305418f40258106 0x25c44d089d30156 0x1d143a1874b0212) (w 0x8641dc8d391866 0x2744db867f0cf6 0x9e04185cd0ab2 0x27d42bc855f04f9))) (q (q (w 0x146c1578cd1004a 0x1dcc3e38d470a4e 0x281c2eb8b9d092e 0x1c8439287270e52) (w 0x20c3e183670cee 0x14416540298b9a 0xae04185cd13f6 0x216a005c00b0d3d)) (q (w 0x1bc2016c7bd102a 0x28cc4fa810907da 0x260c6a383170552 0x262c28d802d140e) (w 0x182425a82750506 0x1564341867706ce 0xedc00082190cfe 0x198420b800e805f)))))) (q (q (q (q (q (w 0x281c6a38d4305ce 0x9d44c585d3005a 0x19fc10c802f01d2 0xd9c25a851b0506) (w 0x156400086770d06 0x42c50e885c801f 0xbe141878714ce 0xa4406f896f0215)) (q (w 0x11ec19282b10cd2 0x2504293851b005e 0x3c25a89b71206 0x1a0c000867706ce) (w 0x2352007c0830ab2 0x281c6a340138026 0x9a439a8c88805f 0xce181813118c6))) (q (q (w 0xefa01ac0ad0005 0x2744118864117e6 0x17c400180071926 0xae41a3869e8073) (w 0x26844068ca510ba 0x2bfc2f78795144a 0x3424d847b0862 0x1a0c33985590cfe)) (q (w 0xe14559400d8a46 0xe2453e8887039e 0x1a0c19f833b02aa 0x182c00d403b8a46) (w 0xc0c64981510002 0xc33a80110cda 0x55459c80bc8037 0xfe41348a9b02fe)))) (q (q (q (w 0x40468127105a 0x182c30c863f003a 0x19d429186d70022 0x904001816b000a) (w 0x1c27a824d11a2 0x29f41fe886a803b 0x9a4195815516e2 0xd9c005403d87f2)) (q (w 0x324c2ca803d0002 0x19d429186d7003a 0xa540018007065a 0x9344688251079a) (w 0x1c36b803b09ea 0x13d400d80030d06 0x2e00884f51252 0x1c200dc4b30069))) (q (q (w 0x27741c5401d96be 0x1a7c03688090632 0x148c00083670432 0x2e1a01ac5cd0cea) (w 0x2bfc5ad865d01ee 0x1a7c40489dd0f9e 0xd4181832f01ce 0x148c00885cd003a)) (q (w 0xd61e686750006 0x21f41c4816512c5 0x218201dc9a914aa 0xd641b6832b194e) (w 0x2d84181832f0076 0x148c34180351082 0x144201ac6750006 0xc0c331832f0786))))) (q (q (q (q (w 0xee12685f1000e 0xf635c866d0071 0xe5c5af883b08de 0xc126803b0002) (w 0x235400e884e807f 0x2c00d803f006a 0xaa005c0110006 0x1c843a2877d04f6)) (q (w 0x1dc4012401b8432 0x1d2c5ce8aef13a6 0x351c52680290056 0x42400d8a0712e2) (w 0x173410c871101f6 0x961b386770106 0x440a080010062 0x2c4001800b0116))) (q (q (w 0xae005810f0016 0x212c468802500e1 0xc008802b1252 0x92401b40258116) (w 0x16444a812301de 0x22ac363800904da 0x198c4e58df30076 0xc00880010606)) (q (w 0x2612680070db6 0x58400c85071129 0x22ac509888702b6 0xae12680070dae) (w 0x13c4453803d1109 0x93400483970056 0x92004c00b0006 0x26005800900fa)))) (q (q (q (w 0x410784f11245 0x215c00889470282 0x1c36d893109ea 0xb4c5f9400b8006) (w 0x343c08688950c3e 0x19b40008923034a 0xe401d84f10be2 0x215c00588dd049a)) (q (w 0x24461893109ea 0x3722004c0070db6 0x1eec63588351772 0x93449c8a130e3e) (w 0x2941da85590dae 0x1c36d800909a6 0x7c081400b8006 0x31c1348c890276))) (q (q (w 0x44181803300c6 0xed42ac86d70c4a 0x20c00184f9121e 0x16c052800b11ba) (w 0x1c36d800909a6 0xe3423f8ac6804b 0xb9c3ee82ff06b6 0x9c16d82d50566)) (q (w 0x4643058c930b2a 0x189401280010cf6 0x2744db894f121e 0x20c00889470b9a) (w 0x1564052800b11ba 0xc00386db0012 0x1a0c46b80128017 0x643b584a48027))))))))) (q (q (q (q (q (w 0x2c00480031272 0x944658012804b 0x1c3128011001e 0xc004830f0016) (w 0x2104006807c801f 0x1c312801111aa 0x4e00580090006 0xf44330804d00a5)) (q (w 0x20045358d43062e 0x205440b88ef16b2 0x9e10c85cd103a 0x200c3dd87b30af1) (w 0x4ec3f0801f040a 0x8c2e2843304a6 0x214400284d30c4a 0x61441c883b034e))) (q (q (w 0x324c652838d0712 0x213c013885d0c16 0x4c259801109f2 0x1a0c1fe800f004a) (w 0x19fc1cb83670cee 0xc004800b0ab2 0x27a41024013800e 0x2c3c1f588030226)) (q (w 0x54c2918aa70d3e 0x189400780050026 0x1a0c0048559000e 0xd9c33b8003072e) (w 0x88c00b40058016 0x13f40198d2918c6 0x1b6c001857b0022 0x3e0038303076a)))) (q (q (q (w 0x21bc0328d6b04d1 0x19d424d800d07fa 0x5ac27c829502a6 0x242ac86250022) (w 0xc0c00586830006 0x3600380050002 0xc0c1348ab716fd 0xffc6a981708027)) (q (w 0x161422f865d07a2 0x265c26d84d9069e 0x206c3948a6b13a6 0x2d9c2d4881d102e) (w 0x4c09d82a11986 0x543d9802d12e2 0x21bc43886731316 0x19fc2ac883910ca))) (q (q (w 0xe2403440138d06 0x14ac1fe84450c96 0x3427e800f0026 0x2c34180050002) (w 0x2426985590cfe 0xc2bd86250022 0xec46f4005800e 0x445af801d0002)) (q (w 0x143128b7d0006 0x2626980070dae 0x2e1b38cc11a85 0x34d414a811d0f71) (w 0x2c000830304d2 0x5542ce85f311be 0x1f443de8d091126 0x1e7c3cd89c916b2))))) (q (q (q (q (w 0x2424313849b15fe 0x13e427a804b1266 0xc3128b7d0c3a 0x1b5c00280111292) (w 0x2ff46a6400b800e 0x1ca440683af181a 0x289409f81450eea 0x3dc4fb86cd0f3e)) (q (w 0x148c4b182690712 0x365af80010936 0x1b3407b86171c69 0x4181800d0276) (w 0x2d7c00e80090936 0x19cc4a989130c3a 0x444a4862516fa 0x2c42c82550006))) (q (q (w 0x3600386d7000a 0x133c26684c70869 0xc3c0198a9b00c6 0x2c30e86db0022) (w 0x2494278807f04aa 0x1c36b8005001a 0x6c017827c801f 0xec45bc8baf05aa)) (q (w 0x8401487c319a2 0x41b382190c12 0x24cc04185cd001e 0x244c006892509e2) (w 0x18945be867312a6 0x2c42c80111292 0xc00386d7000a 0xe6c3a680948003)))) (q (q (w 0x6417882f500b2 0x13c41338d130166 0x2c30e892500fe 0x1400088df049a) (w 0x13f2000c0070dae 0x216400084b30012 0x15ec36b80050016 0x70006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h64 h91 h92 h100 h115 h116 h122 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),(R u36 Z1825 36),Z2798⟩,⟨⟨(R u36 Z160 36),Z3967,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1062 85),(R u36 Z2022 36),Z3105⟩,⟨⟨Z469,Z4086,Z469,Z469⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3337⟩,⟨(R u108 Z600 108),(R Z1548 u96 96),(R (R Z2457 u16 16) u44 44),Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3896,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,(R u101 Z1891 101),(R u115 Z2851 115)⟩,⟨⟨Z285,Z3991,Z285,Z285⟩,(R u85 Z1108 85),(R u57 Z2076 57),(R Z3182 u64 64)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R Z1314 u28 28),Z2340,Z3433⟩,⟨Z671,(R u91 Z1596 91),Z2560,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u101 Z1933 101),(R u128 Z2894 128)⟩,⟨⟨Z363,Z4013,Z363,Z363⟩,(R u85 Z1158 85),Z2142,(R Z3234 u64 64)⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2373,Z3506⟩,⟨Z721,(R u101 (R u65 Z1703 65) 101),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1199 32),(R u108 Z2198 108),(R u128 (R Z3314 u96 96) 128)⟩,⟨(R u91 Z555 91),Z1507,Z2392,Z3569⟩,⟨Z771,(R Z1760 u100 100),Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1837 36),Z2804⟩,⟨⟨Z173,Z3972,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),(R u57 Z3118 57)⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,(R u121 (R u91 Z1274 91) 121),Z2299,Z3372⟩,⟨(R Z612 u92 92),Z1553,(R u108 Z2462 108),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,(R u101 Z1896 101),Z2863⟩,⟨⟨Z290,Z3997,Z290,Z290⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u128 Z3187 128)⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R (R Z1336 u92 92) u122 122),Z2344,Z3439⟩,⟨Z699,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2566,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u115 Z969 115),(R u101 Z1937 101),(R u57 Z2915 57)⟩,⟨⟨Z389,Z4017,Z389,Z389⟩,(R u85 Z1168 85),Z2152,(R u128 Z3241 128)⟩,⟨⟨Z530,Z4147,Z530,Z530⟩,(R u85 Z1475 85),Z2377,Z3512⟩,⟨Z743,(R u36 Z1724 36),(R u36 Z2659 36),Z3774⟩⟩,⟨⟨⟨Z139,Z3950,Z139,Z139⟩,(R Z1038 u116 116),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u108 Z2205 108),Z3320⟩,⟨Z560,(R u32 Z1514 32),Z2406,Z3613⟩,⟨Z775,(R u36 Z1770 36),Z2767,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R (R u36 Z1843 36) u44 44),Z2816⟩,⟨⟨Z181,Z3979,Z181,Z181⟩,(R u21 Z1081 21),Z2052,(R u121 Z3143 121)⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,Z1293,(R u101 Z2320 101),Z3412⟩,⟨(R Z643 u5 5),(R u32 Z1562 32),(R u108 Z2474 108),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z927,(R u37 Z1906 37),(R Z2881 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4001,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),Z2112,(R u128 Z3199 128)⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,(R (R Z1340 u92 92) u122 122),Z2348,Z3449⟩,⟨Z706,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2588 u116 116) u122 122),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 (R u91 Z980 91) 115),Z1957,(R u57 Z2920 57)⟩,⟨⟨Z396,Z4024,Z396,Z396⟩,Z1180,(R Z2168 u122 122),Z3252⟩,⟨⟨(R u91 Z541 91),Z4159,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1488 85),Z2383,Z3521⟩,⟨Z751,(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),Z3780⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3955,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1221,(R u124 (R u108 Z2252 108) 124),Z3325⟩,⟨(R (R Z587 u16 16) u44 44),Z1519,Z2421,Z3617⟩,⟨Z807,(R u115 Z1808 115),Z2776,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z898,(R u37 Z1882 37),(R u115 Z2838 115)⟩,⟨⟨(R Z191 u100 100),Z3983,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1104 85),Z2064,Z3158⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,(R Z1310 u28 28),Z2330,Z3425⟩,⟨Z650,(R Z1579 u27 27),(R u121 (R u115 Z2516 115) 121),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,Z931,(R u37 Z1911 37),(R Z2885 u64 64)⟩,⟨⟨Z335,Z4007,Z335,Z335⟩,(R u21 Z1144 21),(R Z2138 u44 44),Z3226⟩,⟨⟨Z511,Z4136,Z511,Z511⟩,(R u91 Z1384 91),Z2362,Z3495⟩,⟨Z717,(R u37 (R u1 Z1677 1) 37),(R u115 Z2632 115),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,(R u32 Z1191 32),(R Z2192 u44 44),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1500,Z2388,Z3563⟩,⟨Z761,Z1756,(R u101 (R u85 Z2736 85) 101),Z3816⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3961,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1050 21),Z2011,(R u57 Z2954 57)⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,(R Z1230 u96 96),(R u124 (R u108 Z2265 108) 124),Z3329⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,Z2429,Z3644⟩,⟨Z816,(R Z1813 u100 100),Z2792,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R u36 Z1830 36),Z2799⟩,⟨⟨(R u36 Z161 36),Z3968,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1065 85),(R u36 Z2023 36),(R u57 Z3106 57)⟩,⟨⟨Z470,Z4087,Z470,Z470⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2281 37),Z3339⟩,⟨(R u108 Z604 108),(R Z1549 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3897,(R u1 Z39 1),(R u1 Z39 1)⟩,Z920,(R u101 Z1892 101),Z2856⟩,⟨⟨Z286,Z3992,Z286,Z286⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z3183⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,Z1319,Z2341,Z3434⟩,⟨Z678,(R u91 Z1597 91),Z2562,Z3718⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z942,(R u101 Z1934 101),(R u128 Z2900 128)⟩,⟨⟨Z372,Z4014,Z372,Z372⟩,(R u85 Z1159 85),(R Z2143 u44 44),(R Z3235 u64 64)⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R (R u91 Z1393 91) u123 123),Z2374,Z3508⟩,⟨Z722,(R u101 (R u65 Z1704 65) 101),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),(R u37 Z1974 37),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1200 32),(R u108 Z2200 108),Z3317⟩,⟨Z556,(R u32 Z1511 32),Z2394,Z3570⟩,⟨Z772,(R Z1761 u100 100),Z2764,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R u36 Z1839 36) u44 44),Z2806⟩,⟨⟨Z175,Z3973,Z175,Z175⟩,Z1076,(R u36 Z2030 36),(R u121 Z3132 121)⟩,⟨⟨Z474,Z4095,Z474,Z474⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2304 101),Z3378⟩,⟨Z618,(R u32 Z1556 32),(R u128 (R u108 Z2467 108) 128),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u101 Z1898 101),Z2865⟩,⟨⟨Z292,Z3998,Z292,Z292⟩,Z1128,(R u121 Z2102 121),(R u128 Z3188 128)⟩,⟨⟨Z499,Z4127,Z499,Z499⟩,(R (R Z1337 u92 92) u122 122),Z2345,Z3445⟩,⟨Z701,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2567,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z970 91),(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨⟨Z391,Z4020,Z391,Z391⟩,(R u85 Z1169 85),(R u108 Z2154 108),(R u128 Z3246 128)⟩,⟨⟨(R Z533 u27 27),Z4154,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1478 85),Z2379,Z3514⟩,⟨(R Z747 u16 16),(R u36 Z1725 36),Z2660,Z3775⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,Z2211,Z3321⟩,⟨Z565,(R u32 Z1515 32),Z2408,Z3614⟩,⟨Z776,(R u36 Z1774 36),Z2768,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R (R u36 Z1844 36) u44 44),(R Z2829 u51 51)⟩,⟨⟨Z184,Z3980,Z184,Z184⟩,(R u21 Z1082 21),Z2053,(R u121 Z3144 121)⟩,⟨⟨Z479,Z4101,Z479,Z479⟩,Z1294,(R u101 Z2322 101),Z3417⟩,⟨Z645,(R u32 Z1563 32),(R u128 (R u108 Z2480 108) 128),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,(R u37 Z1907 37),Z2882⟩,⟨⟨(R Z323 u5 5),Z4002,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),Z2117,(R u128 Z3200 128)⟩,⟨⟨Z505,Z4132,Z505,Z505⟩,(R u91 Z1378 91),Z2353,Z3460⟩,⟨Z708,Z1659,(R (R Z2589 u116 116) u122 122),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 (R u91 Z982 91) 115),Z1958,(R u57 Z2921 57)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,Z1182,Z2170,(R Z3263 u123 123)⟩,⟨⟨Z543,Z4160,Z543,Z543⟩,(R u85 Z1490 85),Z2385,Z3522⟩,⟨Z753,Z1729,(R u37 (R u21 Z2716 21) 37),Z3782⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3957,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1045 21),(R u101 Z1998 101),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,(R u124 (R u108 Z2255 108) 124),Z3326⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,Z2424,Z3618⟩,⟨Z808,Z1809,Z2778,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R u37 (R Z1888 u5 5) 37),(R u115 Z2839 115)⟩,⟨⟨(R Z271 u5 5),Z3984,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1105 85),(R u57 Z2067 57),(R Z3179 u64 64)⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,(R Z1311 u28 28),Z2332,Z3427⟩,⟨Z651,(R u91 Z1591 91),Z2541,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u37 Z1913 37),(R u128 Z2887 128)⟩,⟨⟨(R Z349 u69 69),Z4008,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),(R Z2139 u44 44),Z3231⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2365,Z3500⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R u115 Z2636 115),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),(R u37 Z1962 37),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,(R u32 Z1193 32),(R Z2193 u44 44),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u91 Z550 91),Z4167,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u32 Z1501 32),Z2389,Z3564⟩,⟨Z762,Z1757,(R u101 (R u85 Z2742 85) 101),Z3817⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3962,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1053 21),(R u36 Z2016 36),(R u57 Z2955 57)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R Z1232 u96 96),(R u124 (R u108 Z2268 108) 124),Z3331⟩,⟨Z593,Z1544,Z2435,Z3652⟩,⟨Z818,(R u36 Z1821 36),Z2795,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z847 1) 21),(R u36 Z1831 36),Z2802⟩,⟨⟨Z162,Z3970,Z162,Z162⟩,(R u85 Z1066 85),Z2025,(R u57 Z3112 57)⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3341⟩,⟨(R u108 Z606 108),(R Z1550 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3898,(R u1 Z41 1),(R u1 Z41 1)⟩,Z921,(R u101 Z1894 101),Z2859⟩,⟨⟨Z287,Z3995,Z287,Z287⟩,(R u85 Z1110 85),(R u121 Z2093 121),(R Z3184 u64 64)⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,Z1322,Z2342,Z3436⟩,⟨Z681,(R u91 Z1598 91),Z2563,Z3719⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R (R Z962 u27 27) u51 51),(R u101 Z1935 101),(R Z2908 u116 116)⟩,⟨⟨(R Z379 u16 16),Z4015,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1166 85),(R u108 Z2145 108),(R Z3236 u64 64)⟩,⟨⟨Z521,Z4144,Z521,Z521⟩,Z1447,Z2375,Z3509⟩,⟨Z723,Z1712,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),Z1983,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R u108 Z2201 108),Z3318⟩,⟨(R u91 Z557 91),(R u32 Z1512 32),Z2399,Z3610⟩,⟨Z773,(R Z1762 u100 100),Z2765,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),Z2814⟩,⟨⟨Z178,Z3975,Z178,Z178⟩,(R u21 Z1078 21),Z2031,(R u121 Z3137 121)⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3390⟩,⟨Z625,(R u32 Z1557 32),(R u108 Z2472 108),Z3666⟩⟩,⟨⟨⟨Z61,Z3908,Z61,Z61⟩,Z925,(R u101 (R Z1904 u69 69) 101),Z2869⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,Z1129,(R u121 Z2106 121),Z3193⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z3446⟩,⟨Z702,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2577,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u115 (R u91 Z971 91) 115),(R u101 Z1939 101),(R u57 Z2918 57)⟩,⟨⟨Z392,Z4021,Z392,Z392⟩,(R u85 Z1170 85),(R u108 Z2156 108),(R u128 Z3247 128)⟩,⟨⟨(R Z538 u27 27),Z4155,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1481 85),Z2380,Z3515⟩,⟨(R Z748 u16 16),(R u36 Z1726 36),(R u36 Z2663 36),Z3776⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3952,(R u36 Z148 36),(R u36 Z148 36)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2214,Z3322⟩,⟨Z567,(R u32 Z1516 32),Z2412,Z3615⟩,⟨Z804,Z1783,Z2770,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z896,(R u37 Z1874 37),(R Z2832 u51 51)⟩,⟨⟨(R Z189 u100 100),Z3981,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1085 21),(R Z2058 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z480,Z4102,Z480,Z480⟩,Z1305,Z2325,Z3420⟩,⟨Z647,Z1569,Z2488,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,(R u37 Z1908 37),(R Z2883 u64 64)⟩,⟨⟨Z331,Z4005,Z331,Z331⟩,(R u21 Z1140 21),Z2122,(R Z3209 u122 122)⟩,⟨⟨Z507,Z4133,Z507,Z507⟩,(R u91 Z1379 91),Z2354,Z3463⟩,⟨Z714,(R u37 (R u1 Z1666 1) 37),(R (R Z2591 u116 116) u122 122),Z3747⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u37 Z1959 37),(R u57 Z2922 57)⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,(R u32 Z1187 32),Z2188,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u91 Z544 91),Z4161,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1493 85),Z2386,Z3524⟩,⟨Z755,Z1732,(R u37 (R u21 Z2719 21) 37),Z3783⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3959,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1046 21),(R u101 Z2000 101),(R u57 Z2952 57)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,Z1227,(R u124 (R u108 Z2259 108) 124),Z3327⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2426,Z3619⟩,⟨Z810,(R u115 Z1810 115),Z2790,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z901,(R u101 Z1889 101),(R u115 Z2849 115)⟩,⟨⟨(R Z272 u5 5),Z3989,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R Z3180 u64 64)⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,(R Z1312 u28 28),Z2333,Z3430⟩,⟨(R Z669 u69 69),(R u91 Z1592 91),Z2548,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z933,(R u37 Z1915 37),Z2889⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R Z2140 u44 44),(R Z3232 u64 64)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2370,Z3501⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),(R u115 Z2639 115),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3941,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1012,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4032,Z405,Z405⟩,Z1195,(R Z2194 u44 44),(R u128 (R u124 Z3302 124) 128)⟩,⟨Z551,(R u32 Z1503 32),Z2390,Z3566⟩,⟨Z764,Z1758,(R u101 (R u85 Z2745 85) 101),Z3820⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),(R u57 Z2956 57)⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,Z1235,(R u108 (R Z2271 u100 100) 108),Z3333⟩,⟨(R u108 Z595 108),Z1545,Z2437,Z3653⟩,⟨(R Z826 u96 96),(R u36 Z1822 36),Z2796,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1834 36),Z2803⟩,⟨⟨Z172,Z3971,Z172,Z172⟩,(R u85 Z1069 85),(R u36 Z2028 36),(R u57 Z3117 57)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3359⟩,⟨(R u108 Z609 108),(R Z1552 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u101 Z1895 101),Z2862⟩,⟨⟨Z288,Z3996,Z288,Z288⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R u128 Z3186 128)⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,Z1331,Z2343,Z3437⟩,⟨Z698,(R Z1603 u96 96),Z2565,Z3721⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3927,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z967 91),(R u101 Z1936 101),(R u57 Z2914 57)⟩,⟨⟨Z388,Z4016,Z388,Z388⟩,(R u85 Z1167 85),(R u108 Z2147 108),(R u128 Z3239 128)⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R u21 Z1449 21),Z2376,Z3510⟩,⟨Z724,(R u36 Z1723 36),(R (R u115 Z2646 115) u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1202 32),(R u108 Z2203 108),Z3319⟩,⟨(R u91 Z558 91),(R u32 Z1513 32),Z2401,Z3612⟩,⟨Z774,Z1765,Z2766,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R u36 Z1842 36) u44 44),Z2815⟩,⟨⟨Z179,Z3977,Z179,Z179⟩,(R u21 Z1080 21),Z2047,(R u121 Z3138 121)⟩,⟨⟨Z476,Z4099,Z476,Z476⟩,Z1288,(R u101 Z2317 101),Z3394⟩,⟨(R Z639 u5 5),(R u32 Z1561 32),(R u128 (R u108 Z2473 108) 128),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,Z926,Z1905,(R Z2880 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4000,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R u128 Z3198 128)⟩,⟨⟨Z502,Z4129,Z502,Z502⟩,(R Z1339 u122 122),Z2347,Z3447⟩,⟨Z705,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2586,Z3737⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z972 115),(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨Z393,Z4023,Z393,Z393⟩,(R u85 Z1171 85),(R u108 Z2158 108),Z3251⟩,⟨⟨Z539,Z4158,Z539,Z539⟩,(R u85 Z1482 85),Z2382,Z3519⟩,⟨(R Z749 u16 16),(R u36 Z1727 36),(R u36 Z2666 36),Z3778⟩⟩,⟨⟨⟨Z149,Z3953,Z149,Z149⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1220,(R Z2222 u123 123),Z3323⟩,⟨(R (R Z586 u16 16) u28 28),Z1518,Z2417,Z3616⟩,⟨Z805,(R Z1791 u51 51),Z2771,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z897,(R u37 Z1878 37),(R u115 Z2837 115)⟩,⟨⟨(R Z190 u100 100),Z3982,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1103 85),(R Z2062 u100 100),Z3155⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,(R Z1309 u28 28),Z2329,Z3424⟩,⟨Z648,Z1573,(R Z2511 u51 51),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3917,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,(R u21 Z1142 21),Z2135,Z3211⟩,⟨⟨Z509,Z4135,Z509,Z509⟩,(R u91 Z1381 91),Z2359,Z3467⟩,⟨Z716,(R u37 (R u1 Z1672 1) 37),(R (R Z2593 u116 116) u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1002,(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1189,(R Z2191 u44 44),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u91 Z546 91),Z4163,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1496,Z2387,Z3525⟩,⟨Z756,Z1755,(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R u21 Z1049 21),Z2009,(R u57 Z2953 57)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R Z1229 u96 96),(R u124 (R u108 Z2261 108) 124),Z3328⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,Z2428,Z3620⟩,⟨Z814,(R u115 Z1811 115),Z2791,Z3837⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z903,(R u101 Z1890 101),(R u115 Z2850 115)⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R u85 Z1107 85),(R u57 Z2074 57),(R Z3181 u64 64)⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,Z1313,Z2335,Z3432⟩,⟨(R Z670 u69 69),Z1595,Z2554,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3921,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R u101 Z1932 101),(R u128 Z2893 128)⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,(R u85 Z1157 85),(R Z2141 u44 44),(R Z3233 u64 64)⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2371,Z3505⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3942,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1013 u28 28),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1197 32),(R Z2195 u44 44),(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u91 Z554 91),(R u32 Z1504 32),Z2391,Z3568⟩,⟨Z770,(R Z1759 u100 100),(R u101 (R u85 Z2746 85) 101),Z3821⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3964,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1060 85),Z2019,(R u57 Z3011 57)⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,(R u57 Z1242 57),Z2276,Z3335⟩,⟨(R u108 Z598 108),Z1546,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z830,(R u36 Z1824 36),Z2797,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
