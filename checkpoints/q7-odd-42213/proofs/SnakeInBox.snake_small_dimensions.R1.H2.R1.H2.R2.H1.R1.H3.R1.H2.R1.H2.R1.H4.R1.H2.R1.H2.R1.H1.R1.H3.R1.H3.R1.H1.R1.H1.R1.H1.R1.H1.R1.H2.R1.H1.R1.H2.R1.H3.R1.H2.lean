import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455112319016) (lf 57349) (lf 57349)) (lf 11879702695) (lf 5436465225) (lf 141303419347177)) (node (node (lf 9887797121271134789636) (lf 139651399532616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 104465887019158) (lf 16711885015) (lf 1153061709118554302)) (node (lf 12483518610) (lf 565315) (lf 55531914428452) (lf 3293509)) (node (lf 8486322021408760414342) (lf 40136872591368) (lf 68727060930661) (lf 876572))) (node (node (node (lf 2483101701) (lf 15772057652) (lf 2483101701) (lf 2483101701)) (lf 11215841098488869093392) (lf 131955422773452) (lf 2056371)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 1810525) (lf 3195139)) (node (lf 1351717) (lf 97926681079912863791333380) (lf 60480052543526) (lf 3309923)) (node (lf 792726454291169416) (lf 8560262142083443769480) (lf 132507057627309) (lf 15301640222))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (lf 92484965266054652776169490) (lf 51132995624981) (lf 8523833403)) (node (node (lf 14295408773) (lf 16644923512) (lf 14295408773) (lf 14295408773)) (lf 139100906021045) (lf 121510666338508) (lf 3277079)) (node (lf 125905424130181) (lf 1630279) (lf 128108608659625) (lf 245776)) (node (lf 1532079) (lf 1053962173398220994) (lf 110621361578709332567834702) (lf 1335363))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 99517816152213) (lf 1761367) (lf 563017030879117372)) (node (lf 14429642887) (lf 12819325111) (lf 5839118367) (lf 3244331)) (node (lf 56628540203047) (lf 118210990497927) (lf 136904835670185) (lf 16643981328)) (node (lf 12684992677) (lf 14832738445) (lf 9372026984762365821102) (lf 16107044899)))) (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 5436448841) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 31339772813353) (lf 1117012018962530504) (lf 141304359002361)) (node (lf 33537050976269) (lf 1614019) (lf 128108474179749) (lf 3342663)) (node (lf 26940786663433) (lf 119310502125765) (lf 68727060930605) (lf 16912449564))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 16174686383) (lf 5704933395) (lf 137454121795762)) (node (node (lf 46731190509587) (lf 15772450916) (lf 46731190509587) (lf 46731190509587)) (lf 1548349) (lf 68725718605909) (lf 3293443)) (node (lf 55528894308389) (lf 112713432342661) (lf 131407277777095) (lf 3342701)) (node (lf 1044931881915957384) (lf 876621) (lf 9298240007368016167084) (lf 16107044894))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 12550856883) (lf 50583239802900) (lf 16980598971)) (node (node (lf 1237015) (lf 17047576702) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 745559) (lf 3178789)) (node (lf 125906229436549) (lf 56630687899719) (lf 136904835915977) (lf 12080021520)) (node (lf 1053944579064430754) (lf 7315529805) (lf 132507192058063) (lf 14227767331))) (node (node (node (lf 40134925950981) (lf 16913031292) (lf 40134925950981) (lf 40134925950981)) (lf 99517749035156) (lf 119311441649815) (lf 141304224522429)) (node (lf 963870385950048390) (lf 17114325167) (lf 753744) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 127007486173319) (lf 9150634525732254580904) (lf 286748)) (node (lf 15906218125) (lf 5436465223) (lf 62129722499121) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 7583965257) (lf 1007699)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 4228358203) (lf 1007707) (lf 17249067257)) (node (lf 303139) (lf 1613893) (lf 1044961022799544484) (lf 3293515)) (node (lf 252224121671548936) (lf 119310502125705) (lf 110016382146554406048989228) (lf 11274616862))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (lf 16174686377) (lf 14698586323) (lf 17181909224)) (node (node (lf 46732801187861) (lf 139653278580836) (lf 46732801187861) (lf 46732801187861)) (lf 33538661785629) (lf 6241820701) (lf 3326217)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 1071984270166999238) (lf 3309935)) (node (lf 385059) (lf 1679555) (lf 1957999) (lf 11274616867))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 33538661834773) (lf 117112149942421) (lf 9372081034554964132026)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 69823216705591) (lf 1040471) (lf 3326245)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 132506789388489) (lf 13422362640)) (node (lf 7315267629) (lf 7315628109) (lf 132507191861423) (lf 15301640227))) (node (node (node (lf 13490004103) (lf 117661166649416) (lf 13490004103) (lf 13490004103)) (lf 30239992635415) (lf 972895731106496662) (lf 1139548160517701820)) (node (lf 1777815) (lf 1564861) (lf 15504023779) (lf 3277117)) (node (lf 100616656707719) (lf 8486430125394151096454) (lf 909419) (lf 12214255644)) (node (lf 4228259887) (lf 7449731143) (lf 62129789599792) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 62125695688721) (lf 101553901283135817486237712) (lf 679987)) (node (node (lf 10403111059) (lf 14362173526) (lf 10403111059) (lf 10403111059)) (lf 8254873627) (lf 14832853147) (lf 17249050865)) (node (lf 1351843) (lf 46734143692805) (lf 61029808365607) (lf 3211615)) (node (lf 92919941079177) (lf 128106595131529) (lf 132507057823949) (lf 1597470))) (node (node (node (lf 13221798021) (lf 12214689846) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 14698569875) (lf 2056315)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 11658617006051033448476) (lf 68725718556749) (lf 3227925)) (node (lf 95119098552453) (lf 7822338331541218279556) (lf 1071983720075411622) (lf 3219847)) (node (lf 1417379) (lf 1794255) (lf 69826572574799) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 270246767524986900) (lf 990910679573217428) (lf 68726792364093)) (node (lf 10256777031044682629126) (lf 11732696719070832541742) (lf 1040415) (lf 3309863)) (node (lf 56628003282983) (lf 118211393167559) (lf 128108474212521) (lf 15435874320)) (node (lf 7315234829) (lf 15906513101) (lf 140203773255855) (lf 876579))) (node (node (node (lf 110512261111941) (lf 15772221512) (lf 110512261111941) (lf 110512261111941)) (lf 279253966913847318) (lf 136903762043093) (lf 8523735103)) (node (lf 1777801) (lf 2105533) (lf 55531981545509) (lf 3326271)) (node (lf 127005875298439) (lf 40136939708425) (lf 1958123) (lf 14227767324)) (node (lf 7449468967) (lf 16040730831) (lf 132507192107217) (lf 109962437656616))))) (node (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 12819243183) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 13691363460) (lf 117661971955796) (lf 13691363460) (lf 13691363460)) (lf 100617260679318) (lf 14564368585) (lf 140754603163838)) (node (lf 14631002258) (lf 581699) (lf 59380406452260) (lf 3342661)) (node (lf 8486322024707295297670) (lf 43985364631560) (lf 62129722662989) (lf 1925148))) (node (node (node (lf 4630585349) (lf 131953475846196) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 1728595) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 6241869909) (lf 3227907)) (node (lf 29140078370853) (lf 97926681115943859833552900) (lf 56631426072614) (lf 3342691)) (node (lf 1044931881915957412) (lf 8560262142083443753096) (lf 139104127590605) (lf 15435874334))) (node (node (node (lf 4764803079) (lf 139650191573046) (lf 4764803079) (lf 4764803079)) (lf 12282405043) (lf 46734814781461) (lf 114248139091603012690067514)) (node (node (lf 14295670933) (lf 16912449643) (lf 14295670933) (lf 14295670933)) (lf 12685058221) (lf 138553297944788) (lf 3326231)) (node (lf 99517413499013) (lf 47834058006599) (lf 136905372803303) (lf 286736)) (node (lf 1925295) (lf 1679437) (lf 110621361578709332567638062) (lf 1597603))) (node (node (node (lf 22541129293831) (lf 16643981379) (lf 22541129293831) (lf 22541129293831)) (lf 103915996881045) (lf 47834326425623) (lf 68726725247036)) (node (lf 14429905047) (lf 17114325179) (lf 8523538463) (lf 3260715)) (node (lf 56628540137479) (lf 127007083520135) (lf 9150666052579048063176) (lf 16912449552)) (node (lf 11611185293) (lf 15906480269) (lf 9372022478413690945710) (lf 16107462768)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 15772319828) (lf 3422724115) (lf 3422724115)) (lf 66524279136309) (lf 761947) (lf 141304359002353)) (node (lf 414364153013288972) (lf 1630403) (lf 130307497435301) (lf 3162443)) (node (lf 26940786647049) (lf 128106595147973) (lf 68726792429645) (lf 17046683676))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 11879686313) (lf 6107619411) (lf 2039929)) (node (node (lf 46732801122323) (lf 131956697071716) (lf 46732801122323) (lf 46732801122323)) (lf 33539064504349) (lf 68725718605853) (lf 3326211)) (node (lf 55528088969221) (lf 125908377215173) (lf 131407277777063) (lf 3211631)) (node (lf 1044931881915941000) (lf 745551) (lf 8855504637150434525356) (lf 16643981342))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 12282388627) (lf 46734747664404) (lf 17114816731)) (node (node (lf 30238650327059) (lf 136355548954736) (lf 30238650327059) (lf 30238650327059)) (lf 1135011022429913260) (lf 1040475) (lf 3195173)) (node (lf 6641602578041397330052) (lf 47833655336967) (lf 136904835915945) (lf 12214255632)) (node (lf 1417261) (lf 6241755205) (lf 132507192058031) (lf 14228414548))) (node (node (node (lf 40134926016521) (lf 17046683715) (lf 40134926016521) (lf 40134926016521)) (lf 846776247694688404) (lf 118211661586583) (lf 1153060609606910172)) (node (lf 1237141) (lf 140200551866551) (lf 1859683) (lf 3326257)) (node (lf 100617059377319) (lf 127008023044231) (lf 9150666052579047833768) (lf 1335324)) (node (lf 8707709976289488437388) (lf 663631) (lf 62129789829200) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 5436416017) (lf 1007667)) (node (node (lf 10403094675) (lf 139652204838996) (lf 10403094675) (lf 10403094675)) (lf 4094124083) (lf 8255135771) (lf 17249067249)) (node (lf 319523) (lf 46734412161093) (lf 1062975421309026468) (lf 3342667)) (node (lf 252227970163589128) (lf 128106595147913) (lf 110016824881924623630434348) (lf 12080021534))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328744) (lf 14295916691) (lf 17181909208)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810925) (lf 8389369933) (lf 3178765)) (node (lf 88255274378863047984037892) (lf 117111747289221) (lf 1071984270166999206) (lf 3342703)) (node (lf 483375) (lf 1794253) (lf 69826572574823) (lf 11275624488))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (lf 29140480991253) (lf 121510599237829) (lf 2072701)) (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 34638307647519) (lf 712735) (lf 3211559)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 132506789388457) (lf 14227767312)) (node (lf 4094009381) (lf 7315496973) (lf 140203773452495) (lf 15302156388))) (node (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 279253966913945638) (lf 118761685827734) (lf 1153060608667254972)) (node (lf 1220745) (lf 1564849) (lf 8634112179769926238370) (lf 3326269)) (node (lf 127005875314855) (lf 8486466157489704943750) (lf 876643) (lf 548892)) (node (lf 7449485359) (lf 909391) (lf 62129655382064) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 132505178595529) (lf 67076786634802)) (node (node (lf 12013723795) (lf 15772336214) (lf 12013723795) (lf 12013723795)) (lf 4501284810151336230938) (lf 14698569883) (lf 17249018097)) (node (lf 1368227) (lf 55531042086981) (lf 56631493189671) (lf 3318163)) (node (lf 128104447402149) (lf 8560262142083443769540) (lf 132507057823917) (lf 13422362654))) (node (node (node (lf 7231862348606289805445) (lf 15772074038) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187603) (lf 8043744303020015894674) (lf 8523849851)) (node (node (lf 14295408787) (lf 139653412798566) (lf 14295408787) (lf 14295408787)) (lf 11658900734477227884572) (lf 68725718556701) (lf 3326229)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 132506789404901) (lf 3309947)) (node (lf 1532077) (lf 1925327) (lf 69826572574767) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 1597547) (lf 13355901063) (lf 13355901063)) (lf 252230719546621972) (lf 972894631594852500) (lf 68727664902236)) (node (lf 12282159251) (lf 11732696719070832541726) (lf 8523571287) (lf 3326247)) (node (lf 30239321546759) (lf 127007486189767) (lf 136905372803273) (lf 876560)) (node (lf 11879686309) (lf 14832738501) (lf 9372026984762366017742) (lf 1925155))) (node (node (node (lf 13490266249) (lf 131954818023496) (lf 13490266249) (lf 13490266249)) (lf 100617327796375) (lf 14564384981) (lf 69827176546366)) (node (lf 118757323341960) (lf 2105521) (lf 59930162274341) (lf 3350935)) (node (lf 6715398561535624495238) (lf 44535120453641) (lf 1925347) (lf 14362001436)) (node (lf 4228243471) (lf 16040714439) (lf 132507192107185) (lf 116559507521576))))) (node (node (node (node (node (lf 286727) (lf 15771959336) (lf 286727) (lf 286727)) (lf 16040468655) (lf 7583965263) (lf 9445818464107210014896)) (node (node (lf 13691617421) (lf 125358553464916) (lf 13691617421) (lf 13691617421)) (lf 104465886920854) (lf 16711885013) (lf 140754603065534)) (node (lf 14631256219) (lf 680003) (lf 125909316706469) (lf 3211591)) (node (lf 1384489) (lf 43985364615176) (lf 62129722662957) (lf 16107044892))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 11879702697) (lf 5839167571) (lf 1859763)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 8389369947) (lf 3252619)) (node (lf 55528357437477) (lf 117111747322053) (lf 60480052314150) (lf 3178861)) (node (lf 8560081976655523119240) (lf 647245) (lf 139104127590573) (lf 876574))) (node (node (node (lf 1543626759) (lf 13422362691) (lf 1543626759) (lf 1543626759)) (lf 12550840499) (lf 51132995510293) (lf 17114833147)) (node (node (lf 117110136283269) (lf 16913358972) (lf 117110136283269) (lf 117110136283269)) (lf 16980091061) (lf 138553297944780) (lf 3277083)) (node (lf 125906229502117) (lf 56630151028807) (lf 132506789404873) (lf 1335312)) (node (lf 1532067) (lf 5436448837) (lf 110621361574202983892762670) (lf 13422362659))) (node (node (node (lf 40134925950983) (lf 16644595832) (lf 40134925950983) (lf 40134925950983)) (lf 103366241173668) (lf 5839052823) (lf 141304224768189)) (node (lf 118209782145171) (lf 12819292335) (lf 12913288354633530064926) (lf 3309867)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 9150666052579048063144) (lf 17046683664)) (node (lf 15906218149) (lf 8707854109071898083468) (lf 1974385) (lf 16643981347)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 7583965261) (lf 9445818463007429755056)) (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 66524279136297) (lf 8255152219) (lf 17249067261)) (node (lf 4228112407) (lf 1728707) (lf 1062977070778040516) (lf 3195211)) (node (lf 252227970163589156) (lf 110514274869385) (lf 68726792429613) (lf 286750))) (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 5839151123) (lf 141303956185305)) (node (node (lf 29139004465157) (lf 136354743648356) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860085) (lf 6241820749) (lf 3350935)) (node (lf 55528894341157) (lf 117111478853765) (lf 128108608413863) (lf 3244399)) (node (lf 385069) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 16912449566))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 6863008549520194945170) (lf 50583239688212) (lf 17114816699)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 745503) (lf 3227941)) (node (lf 8412490009117514285188) (lf 56629748359175) (lf 128108608430249) (lf 548880)) (node (lf 3288703013) (lf 7315497029) (lf 140203907735759) (lf 14362001443))) (node (node (node (lf 9740205138888510980100) (lf 17047249022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103366241058964) (lf 118761685926086) (lf 1153060609606910140)) (node (lf 14563860629) (lf 140200551833775) (lf 6913040483) (lf 3326259)) (node (lf 96218610196615) (lf 8486466157489772093634) (lf 9150666052578913616040) (lf 11274616860)) (node (lf 1433647) (lf 7449747535) (lf 62129789829168) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 62127843385361) (lf 811091)) (node (node (lf 12013707411) (lf 125358687682646) (lf 12013707411) (lf 12013707411)) (lf 8254890043) (lf 14832853203) (lf 141304224751857)) (node (lf 417827) (lf 55530505183301) (lf 1062977070777794724) (lf 3178833)) (node (lf 252227970163572744) (lf 128107132035269) (lf 110016824868412175078228012) (lf 12214255646))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 14698602707) (lf 16712007896)) (node (node (lf 10182836931262867980292) (lf 131956831289446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570810909) (lf 6241755165) (lf 3326221)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 1044962122311188646) (lf 3252619)) (node (lf 10994736881380318609442) (lf 1925325) (lf 62129856897103) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 33538661720085) (lf 119311307415701) (lf 68727732019261)) (node (node (lf 47832446984199) (lf 139654889193596) (lf 47832446984199) (lf 47832446984199)) (lf 69823216672815) (lf 1040463) (lf 3227943)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 136904835899593) (lf 14362001424)) (node (lf 7315234853) (lf 14027432133) (lf 140203773452463) (lf 15435874339))) (node (node (node (lf 11342520453) (lf 126457259802696) (lf 11342520453) (lf 11342520453)) (lf 279253966913945622) (lf 118211594469526) (lf 2089087)) (node (lf 1777813) (lf 2105535) (lf 1876069) (lf 3211583)) (node (lf 127004935774343) (lf 1646665) (lf 1007723) (lf 1597468)) (node (lf 4228243495) (lf 647183) (lf 132507192107241) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 62125695672361) (lf 132505178579145) (lf 2056419)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 12819341499) (lf 16846119067) (lf 3162371)) (node (lf 1466531) (lf 55531042021381) (lf 61029808136231) (lf 3195235)) (node (lf 128104984289445) (lf 7969930299079227113608) (lf 139104396091597) (lf 14227767326))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 1744981) (lf 8389615707)) (node (node (lf 117110136283283) (lf 16107044971) (lf 117110136283283) (lf 117110136283283)) (lf 12685107381) (lf 139103053766869) (lf 3211543)) (node (lf 99517145063557) (lf 8412670170696942895236) (lf 136904835916005) (lf 3342715)) (node (lf 1925293) (lf 1794243) (lf 69826438291535) (lf 548899))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 270245118056103956) (lf 990909030104334484) (lf 68727664902204)) (node (lf 14429642899) (lf 11732696719070832476190) (lf 6107619359) (lf 3162411)) (node (lf 56628540153895) (lf 113812943986823) (lf 136905372803241) (lf 1925136)) (node (lf 11879686285) (lf 15906480325) (lf 9372026984762366017710) (lf 1335403))) (node (node (node (lf 900812293645844612) (lf 136352864600136) (lf 900812293645844612) (lf 900812293645844612)) (lf 105015642742935) (lf 136903762043081) (lf 140204578824383)) (node (lf 32437673631771) (lf 140750240579760) (lf 59380406698052) (lf 3178821)) (node (lf 8486322024707362447522) (lf 44535120437257) (lf 2056427) (lf 15301640220)) (node (lf 7449600047) (lf 1071971074416623758) (lf 132507192074449) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131952670539816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 5436465169) (lf 8892402629997261095088)) (node (node (lf 360314359609671692) (lf 126458065109076) (lf 360314359609671692) (lf 360314359609671692)) (lf 855784546461073558) (lf 16711885001) (lf 140204511707326)) (node (lf 119859250946194) (lf 811075) (lf 130307766132901) (lf 3227975)) (node (lf 26940786663461) (lf 114912455614661) (lf 68727060930637) (lf 16643981340))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 132503030849705) (lf 6107603027) (lf 1728691)) (node (node (lf 29139004465171) (lf 15301697636) (lf 29139004465171) (lf 29139004465171)) (lf 9224227824150620029082) (lf 6241869853) (lf 3260675)) (node (lf 29139809902597) (lf 125907840344261) (lf 495452590436827174) (lf 3309933)) (node (lf 1044928033423917192) (lf 745549) (lf 130307497500845) (lf 1925150))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 12148170899) (lf 50583239802948) (lf 16980599003)) (node (node (lf 954862087049461892) (lf 17046683755) (lf 954862087049461892) (lf 954862087049461892)) (lf 16980091053) (lf 138553297895628) (lf 3326235)) (node (lf 125905692565637) (lf 43435608825863) (lf 132506789404841) (lf 11274616848)) (node (lf 1925307) (lf 6241787981) (lf 140203907735783) (lf 13423108168))) (node (node (node (lf 40133315338245) (lf 16912449603) (lf 40133315338245) (lf 40133315338245)) (lf 103366241173652) (lf 47834259308566) (lf 139105067180221)) (node (lf 118209782145159) (lf 17114325175) (lf 761937) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 8855486620552901755048) (lf 245788)) (node (lf 15906349229) (lf 1695823) (lf 62129856946225) (lf 16644333688)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 5436448785) (lf 1007715)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 66524279119913) (lf 745555) (lf 141304358969585)) (node (lf 1335331) (lf 1859779) (lf 1062977070778040484) (lf 3244363)) (node (lf 216195324652584968) (lf 128107132035271) (lf 68726792233005) (lf 1335326))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (lf 16174686381) (lf 14430150867) (lf 140754200363224)) (node (node (lf 46731190509573) (lf 138553766936676) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860061) (lf 8389369941) (lf 3178761)) (node (lf 55528894275589) (lf 125907571875973) (lf 131407143297191) (lf 3285391)) (node (lf 483373) (lf 1695949) (lf 9298226494919463764140) (lf 17046683678))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 1482805) (lf 121510330785941) (lf 16846119099)) (node (node (lf 30238650327047) (lf 139654083887216) (lf 30238650327047) (lf 30238650327047)) (lf 34638576148511) (lf 712783) (lf 3309861)) (node (lf 8412526037914533249156) (lf 56630687948871) (lf 136905372803301) (lf 1597456)) (node (lf 4094042157) (lf 5167947789) (lf 140203907735727) (lf 14362632278))) (node (node (node (lf 11342520455) (lf 116561655005256) (lf 11342520455) (lf 11342520455)) (lf 1499191) (lf 118761685926038) (lf 1153060609606779068)) (node (lf 1237129) (lf 1144019321196298414) (lf 106993846205060452603936802) (lf 3244349)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 893035) (lf 12080021532)) (node (lf 3288719399) (lf 647239) (lf 508967238280806448) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 7583965201) (lf 811059)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 16846135515) (lf 17249050873)) (node (lf 811043) (lf 55531042054213) (lf 1892455) (lf 3293521)) (node (lf 97318121824421) (lf 119310502109321) (lf 139104396091621) (lf 548894))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 14430134419) (lf 140754200363224)) (node (node (lf 10182981046450943836164) (lf 136354877866086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570745373) (lf 8389369885) (lf 3178773)) (node (lf 99517413531813) (lf 125908377182341) (lf 1071984270166769830) (lf 3187075)) (node (lf 1433773) (lf 1695939) (lf 62129856897071) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 270246767524986916) (lf 990910679573217476) (lf 68727731888189)) (node (lf 10256632915856606773254) (lf 69823216672799) (lf 647199) (lf 3260711)) (node (lf 25841275035655) (lf 98531217821735768159698950) (lf 136904835899561) (lf 15301640208)) (node (lf 7315365933) (lf 14832771277) (lf 131407143362735) (lf 15436374118))) (node (node (node (lf 13490004101) (lf 13422649416) (lf 13490004101) (lf 13490004101)) (lf 252231819058266134) (lf 119311441764553) (lf 8523833455)) (node (lf 14563844233) (lf 1548465) (lf 59930162520133) (lf 3277119)) (node (lf 127005875364007) (lf 44535120453701) (lf 1941739) (lf 13422362652)) (node (lf 3154436111) (lf 14027448519) (lf 141303419363565) (lf 13087604776)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 62125695639569) (lf 114912791199944) (lf 2056403)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 12685107379) (lf 1126020867820241050) (lf 3187075)) (node (lf 1859747) (lf 97926090784102505085681668) (lf 60480052543558) (lf 3228003)) (node (lf 128104447385737) (lf 8560262138234951729288) (lf 139104396091565) (lf 14362001438))) (node (node (node (lf 1543577607) (lf 136351656640566) (lf 1543577607) (lf 1543577607)) (lf 3691405331) (lf 51132995625029) (lf 8389615675)) (node (node (lf 12147925125) (lf 16108052592) (lf 12147925125) (lf 12147925125)) (lf 16980091067) (lf 139103053717709) (lf 3227927)) (node (lf 125906229469349) (lf 8412670172895966150788) (lf 128108608659657) (lf 229392)) (node (lf 1433763) (lf 1925339) (lf 69826438291503) (lf 1597475))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 270246767524872212) (lf 990910679573102740) (lf 68727664771132)) (node (lf 12282159239) (lf 11732696719070564040734) (lf 8523538511) (lf 3195179)) (node (lf 56627600613383) (lf 127008023060679) (lf 132506789159081) (lf 16107044880)) (node (lf 15906250925) (lf 15906611405) (lf 8855513644349823500462) (lf 1925283))) (node (node (node (lf 9887797121270329483268) (lf 138551887888456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 104465887019174) (lf 14564384969) (lf 140754603163886)) (node (lf 10404369013426501148690) (lf 1597507) (lf 59380406698020) (lf 3227973)) (node (lf 8486285992611741450374) (lf 43985364631620) (lf 1941613) (lf 15435874332)) (node (lf 4058562945784431820814) (lf 1712209) (lf 132507191877809) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa02321c5750c85 0x184422348d78486 0xba40e448d98cb6 0x185c13b48db85c6) (w 0x55413948dd8a46 0x1b8409981b505aa 0x1a8c34f86a50d92 0x14ca46fc0070d3a)) (q (w 0x16cc33d48e18c4a 0x239630f867e91c7 0x11642cb80370675 0x10c4323866b08ae) (w 0x23a6049810091cf 0x34c475c23704e9 0x23be322866a91db 0x116a478c4250891))) (q (q (w 0x23d606288f3865a 0x147a36bc72f0dad 0x1a3433748f789da 0x30c22c48f98c8a) (w 0x1a4434b88d491f7 0x23fe39c870c91fb 0x17a480c2c511f1 0x1a34469490386c2)) (q (w 0x18da482c8fd11a2 0x20fc41789078ac2 0x242e30a85009213 0x1432484c9090fe5) (w 0xa2c12d490d8ab2 0x24461af8534921f 0xa66249829901fd 0x115a249c35f08e1)))) (q (q (q (w 0x19143364913864a 0x245e1b08472922b 0x1de248cc6bd01ad 0x72248dc76f0186) (w 0x236c449491d8456 0x9ca48fc7cb1116 0x243a0fdc1fb03ee 0x30c40a490f846e)) (q (w 0x165c339492190de 0x2496310866c9247 0x249e41480c31125 0xeb4372871b0e21) (w 0x5c41414929836a 0x24b62b086349257 0x6a497c23105f9 0xb14337493186c2))) (q (q (w 0x6d435686e69267 0x24d621784588dcf 0x4dc49bc8db05f9 0x185c2804939858a) (w 0x24f62cf81c89277 0x99a35fc7350d7d 0xf541d0493f8486 0x1ab43614941873e)) (q (w 0x250e0ed81c88d87 0x21963f388650035 0x251623f8487113d 0x251443e848110e1) (w 0x25260b58284928f 0x18c2175c2eb0391 0xc2c498494b8d12 0x253611881aa9263))))) (q (q (q (q (w 0x253e08c811b034d 0xa0a4a8c57f0ce5 0xbd414049538c4e 0x255e313826492ab) (w 0x6d24acc6190895 0x5d40d446e58dca 0x4dc0d5495b8a9a 0x1e6400d495d8456)) (q (w 0x38406e87998f1e 0xa0c3dd495f8f3e 0x6a4b0c11b023a 0x6a24b1c0df01b6) (w 0x210a4b2c55f0462 0x197a4b1c86d12c6 0x125c3144967896e 0x25ae19b845a92d3))) (q (q (w 0x3ea4b6c6911125 0x25c6064896f814a 0x18a24b9c32b0a21 0xad412b464f8c9e) (w 0x25de30c825892eb 0x25e61d688ff0e55 0x19fa4bdc31106fd 0x1cd4351497d8c8a)) (q (w 0x260600386e112ff 0x143428881e50b59 0x77c0f281aa9307 0xb240e449858b5a) (w 0x2626250845c930f 0x1c3a4c3c2c1130d 0x25fe1d6800712fe 0x95a4c5c3371305)))) (q (q (q (w 0x1cd4387498d846e 0x264630784fe931f 0x14324c9c2450391 0x168c28749958b46) (w 0x26661548266932f 0x14024cdc23704e5 0x1ab4355499d8252 0x1ab612380a28d57)) (q (w 0x267e223861509f9 0x6324d0c2490c51 0x9240e449a38252 0x269e31d865a934b) (w 0x11224d4c6470c51 0x197a4d5c4b10162 0x160441e49ad8c76 0x104427449af906a))) (q (q (w 0xfdc2d083c09363 0x26ce185860b0c0a 0x111a4dac64d0391 0x184422449b7862e) (w 0x1a8c00349b98cbe 0x80417e46a38d4a 0x186422446a5840e 0xf642d749bb84b6)) (q (w 0x21ea4dec6050c16 0x193a4dfc8730b02 0xc5c417464f886a 0xf3432d49c1906a) (w 0x5dc4d282809387 0xe419e49a58236 0x271e1218264938b 0xe0a4e4c16f0391)))))) (q (q (q (q (q (w 0xc6443949cb8822 0x26040da49cd863a 0x273e2bf865a9303 0xdfa4e8c145138d) (w 0x1b840da49d38822 0x275630b82728dc3 0x275e22486110cb5 0xeb24ecc60f09f9)) (q (w 0xaf40e4470f8e1e 0x2776308865e93b7 0xc5c1bf49df888e 0x278e4ac825a93c3) (w 0x1d424f2c1e104cd 0x143a4f3c411082e 0x12b422349e98b4a 0x1a7c34e800693d7))) (q (q (w 0x1a7e25884488d3b 0x15f44da49ed8f12 0x27be3228680936b 0x1dea4f8c4b10ee1) (w 0x8dc13b49f38962 0x27de26c879c93eb 0x197a4fcc3370a21 0x27f612c89fb8c26)) (q (w 0x11724ffc33708bd 0x13444064a01814a 0x18a2502c7fd1407 0x18d2503c4330496) (w 0x12c43b64a09890a 0x283634b86309417 0x18d2507c9ab0f11 0x121c31a4a118902)))) (q (q (q (w 0x285624386369427 0xad450bc0b104b1 0x12bc25b87789433 0x28762c0865a9437) (w 0x197250fc42f08dd 0x1c62510c5890566 0x139627283ad11fe 0x20a238cc52d1421)) (q (w 0x134c3d748ff89a2 0x1e7a512c4d11447 0xb0c4ed4a2789b2 0x28a651388a293b7) (w 0x1a4438c8a2b944a 0x28b6069879c8e33 0x18c2517c4d11125 0x143a38cc7190a5a))) (q (q (w 0x117a518c51107ba 0x10bc22d4a338622 0x28de30b84fe946b 0x12ec4784a3984b6) (w 0x181251ec0b11477 0x18d251fc60b07b2 0x185428f4a4188f2 0x12ec2244a4388ce)) (q (w 0x14f42788534948b 0x29262ea81c8948f 0x292e16288c513b5 0x6ec122814d04c9) (w 0x16c02e8282949b 0x2946090826c949f 0x24a2529c3fb0bc1 0x148a2dec5bd0b7e))))) (q (q (q (q (w 0x13c42994a558c2a 0x29662a4863494af 0x254c140820702fd 0x15fc3364a5b8c4e) (w 0x297e071896094bb 0x298642182891051 0x14e2531c5810cb9 0x117a532c5b10682)) (q (w 0x14f431a4a678942 0x19bc310826694d3 0x188452e850294d7 0x29b613682670242) (w 0x119a537c17704fd 0xb9c13f4a5594aa 0xac016826c94e3 0x9f402c817a8057))) (q (q (w 0x165c336427d840e 0x22342d9888694e7 0x250e101894294eb 0x116a53bc0510a69) (w 0x18941324a798186 0x29f6188838494f7 0x9a253fc4150709 0x10bc53c4a818c4a)) (q (w 0x2a1610286809507 0xe12355c6ab000d 0x5e41414a8780d6 0x20f406987a89513) (w 0x2a361a485249517 0x9a2175c2ed05d5 0x16c43404a8f8292 0x2a4e104827e9523)))) (q (q (q (w 0x90c46b82070505 0x10542d985f0952b 0x2a662768520952f 0x9a254dc3630741) (w 0x2407449e593ca 0xaa45284a9d8016 0x2a7e151862894a3 0x148a550c2eb11ad)) (q (w 0x2a961a48aa389da 0x1a02553c2e711ad 0xcac0a64aa9936a 0x2232555c26908b6) (w 0x1ea2556c753043e 0x87c3ab4aaf8b02 0x9bc52f4ab19156 0x2ace25089ac94bf))) (q (q (w 0xafe16382bf0391 0xb2a55ac0b11489 0x1a02165c1b70382 0x13c42984ab78c42) (w 0x2aee017845a9573 0x2af6412828d101d 0x2afe1478289107d 0x173c4da4abd957a)) (q (w 0x1bfa560c6850d06 0xc844c7c3ad131e 0x1eb406988409587 0x2b1e30e8512958b) (w 0x2b2643f8317115d 0x2b2e121824701d1 0x2b3601981e30299 0x2b3213ec11b04f9))))))) (q (q (q (q (q (q (w 0x46c0c04acd8232 0x5f608d817c8303 0x1942126c11d0499 0x15e42f146518afa) (w 0x176e2bc85da8bc7 0x177a1b9c30b06e5 0x15e42ee45df8af2 0xdb6185836c8bbb)) (q (w 0x13ca1b8c30b06e1 0xc2c1b744f3861e 0x10ee186843a86df 0xce219fc309067d) (w 0xc2419d43398612 0xcf6184833c8677 0x60a0bdc11b02f5 0x46c0bf41838236))) (q (q (w 0x17862bc85e082ff 0x16b22d5c5770b55 0x15dc2d445ad8aee 0x16be2bb85ae8b53) (w 0x52a0a6c1190299 0x4640a7414b8232 0x54608c8150829f 0x2a0a4e2c3091389)) (q (w 0x4644a14a8388f6 0x294e2bc8a529287 0x164a2cac56f0b29 0x15bc2c845938ade) (w 0x59608981648b23 0x59a0b4c11302d1 0x45412041678226 0xc8e18083228483)))) (q (q (q (w 0xd4a190c3010641 0xc0c1ab43538606 0xd56181835486af 0x170a098c1110261) (w 0xc0418f45c38ae2 0x17162b885c4863f 0x13ba2e0c5710b81 0x44409944ef8ae6)) (q (w 0x4d608881348267 0x258a4adc07312b5 0x6f44d949638fde 0x26162bb8984837b) (w 0x239a4d9c1c51499 0x15c42de48e7877a 0x24e608c89388b7b 0x1a46fc11111bd))) (q (q (w 0x1a8400346a98d52 0x1e35380068d43 0x6d2353c6dd0369 0x1b8c0da46dd8dbe) (w 0x9063768240836b 0xeb236fc70b0759 0x1c441d646e38e1a 0xeb638983ac8ddb)) (q (w 0x13ba385c71f09dd 0x1c74277470d8e46 0x13be39084ee8e23 0x190a389c73d0c85) (w 0x1cdc35346438e76 0x1b7e39b86de8d4f 0x1a82365c7390d95 0x1ce436e46a18e72))))) (q (q (q (q (w 0x1b8e39c86e28dbb 0x1ae2388c7390e21 0x1cd436646b98e6a 0x1b5639a86d48d9b) (w 0x1c1a37fc7350dfd 0x1cd438547078e6a 0x1e39780068e17 0x1c020dac72f0369)) (q (w 0x1c6c38b47018e36 0x1aa638d86a88e2f 0x1be2376c71b0dd9 0x1bec36846f98df6) (w 0x1b1e37d86c68da3 0x1ac236dc6fb0db5 0x1bec35d46b18df6 0x1bce37d86f28d77))) (q (q (w 0x1baa35ac6fb0d69 0x1bec12046eb8df6 0x1bee42e801a8483 0x6a1dbc3b70035) (w 0xc2400d430d861a 0x1c6e3df801a8613 0x6a38ec85b0035 0xc2c00d42ff85fe)) (q (w 0xc3e187801a8617 0x6a1d8c3b10035 0x1fdc00d43bd877a 0x1c86429801a8e3f) (w 0x6a391c8470035 0x21a400d472f9096 0x1cde436801a8e6b 0x6a39cc8610035)))) (q (q (q (w 0x20b400d473b909e 0x1efe42b801a8e7b 0x6a3fbc8130035 0x1dd400d474f8e9e) (w 0x6600c83c08037 0xf023bac7c30781 0x541e0400f801e 0xf063ef8774802b)) (q (w 0x13ca37dc7df0df5 0x43c38d44f3823e 0x1c763ee871c8e37 0xc3a17fc7c105fd) (w 0x45c386430f823e 0x13be08b84ee8e1b 0x1c2a388c1170e21 0x1ecc38f470b822e))) (q (q (w 0x1c863e987208e3f 0x1cba391c7c70e45 0x1fac39a472f8f96 0x1cde3f787368e6b) (w 0x1cea39cc7e30e71 0x1eec39e473b8f9e 0x1dd63eb87be8e7b 0x1d3a3dfc7b70fed)) (q (w 0x1dac00d47458e8a 0x1d3e4d282848037 0x28e23e1c3b311cd 0x4a428147df8252) (w 0x4a449d82568fef 0x8ec11c89809027 0x2794016814c905b 0x64432484784d2)))))) (q (q (q (q (q (w 0x212e460800f002a 0x213e06f80db10c9 0x3ea429c1730a69 0x79c3374857953a) (w 0x217614588ec90b7 0x8dc12c486185ae 0x9a2436c28b10d3 0xa02473c13f048e)) (q (w 0x30438f493b85d6 0xd2440e49a58176 0x171c3024a39902a 0x16cc40e4a4d8a8e) (w 0xc5c4404acf9046 0x4f41344ad19162 0x23ec219830895a7 0x10542f94ad588be))) (q (q (w 0x2b66094825695af 0x2b6256dc31108b9 0x11c256eca630c26 0xd41324adf8192) (w 0x26ce4d9824515c3 0x196a571c6fd063d 0x25fa572c4ff0c1e 0xe124bfc429084e)) (q (w 0x4842804ae78822 0x111c052861504da 0x7942d54ae9889a 0x11e43194aeb87be) (w 0x5640af898095db 0x2bc6322868295df 0x99c01a81e50299 0x19cc337862104ca)))) (q (q (q (w 0x9144d9826695e7 0x2bd616b879c9367 0x2bde202840d0759 0x11c257cc5830bd5) (w 0x57454c4afb8c3e 0x2bfe2d8867e95fb 0x2c062b785710bd9 0x2c0e08981110319)) (q (w 0x165637687270b29 0x111a582c23f04e9 0x12844a84b078946 0x13f42bf89149613) (w 0xc04183885110d6 0xb6c0d982de9617 0x1e5417387ae85b7 0x2c361ef85aa85bf))) (q (q (w 0xcea587c4f70c35 0x5742914b118072 0x2c561ef866e9627 0x244a58bc35908d9) (w 0x3242374913897e 0x2c6e0ad82769633 0x232400780150e6d 0x2c7e3468af0963b)) (q (w 0x147a590c57f0bd5 0x13a2591c4ed0b66 0x13fc3e84b25881a 0x186a593c111022e) (w 0x2944c44b298886 0x2cae07387369313 0x2144433858109f9 0x230a596c301060e))))) (q (q (q (q (w 0x2cbe2b785750cba 0x2cc62c084af15c9 0xa4416e81b50ded 0x2cd617386869667) (w 0x197a59bc5750cb5 0x2cee1578b398c7e 0x2cf60f881f30cf5 0x2cfe1828301088d)) (q (w 0x167c5a0c68d1229 0x167c46d8af09687 0x164a5a2c6991682 0x2d1e2b786df0e4a) (w 0x88e11186a70dd1 0x1c52374c0270a05 0x11b238ac4190dbe 0x1aac3814b4986be))) (q (q (w 0x2d2e1808027063e 0x2d36217847708dd 0x20f25a7c68b12f9 0x210c41d87bb168a) (w 0x2d462b984fe968b 0x2b025a9c68b15e1 0xb9c5aac2fd0586 0x7bc13c4b578d26)) (q (w 0x7c41394b5983e2 0x2cde2b78b3696b7 0x2d7608981110321 0x267a5afc1cf0cc5) (w 0x148a5b0c58b0636 0x7bc54c4b638092 0x171c45c4b6583e6 0x2da6162826a96cf)))) (q (q (q (w 0x25fa5b5c4ed09fd 0x2cfc224844d0636 0x2dbe1f9851e96db 0x24fa5b8c2c50f11) (w 0x11c5b14b73858a 0xc7e1e2831e96c7 0x24425bac2cd04e5 0x233c44088bb0a8a)) (q (w 0x2de614b82dc96ef 0x13f25bdc5c70c15 0x4ac3744b7d89da 0x2dfe16289148dd3) (w 0x2d125c0c2c5138d 0x140a5a2c841058a 0x217a5c1c3cb07a2 0x231a5c2c8670d32))) (q (q (w 0x233a5c3c8c31202 0x23525c4c68d0d32 0x2e265c488cd0d26 0x14c25c5c5c70d09) (w 0x171c2a28b8d86be 0x2e462768b62971f 0x2d425c9c57f0cd5 0x73c32e4b518ade)) (q (w 0x276432e4b958b1a 0x2e6601c8308972f 0x2e562c689911729 0x1c825cdc0250321) (w 0x2e760078019002a 0x124a5afc1d116bd 0x292a5cfc42f08ee 0x14da525c2c50fd6)))))))) (q (q (q (q (q (q (q (w 0x4645cc4ba18b8e 0x2e8e1a084729733 0x2e962b7857309f9 0x14025d3c6410cf5) (w 0xf6c2624ba989d6 0x24525d6c45b1757 0xc2a5d7c2c90b3e 0xf2446c4bb18032)) (q (w 0x1c9c2c84bb3878a 0x15fc3064bb58dda 0x2ee631e865e976f 0x2eee2e581770a65) (w 0x2b025dec68b175d 0x1a4c1738b57045e 0x3c00a873a96af 0x14c25dfc89b0032))) (q (q (w 0xd7c2e384750c46 0x18743434bc18a8a 0x2f04298827d1787 0x2f061af85c71742) (w 0x91c05e89e51555 0x39c2384aab91ea 0x10bc2364bc586c2 0x109c2234bc786c2)) (q (w 0x1a4c46d8ac09793 0x8a446d8aa89797 0x1402554c693045e 0x5740c84bcd89da) (w 0x2f062a28bc0979f 0x148a5e8c8e508d9 0x5742768afd07e2 0x15142e38a3e97a7)))) (q (q (q (w 0x2f5634985c71552 0x2f5e23b842f1691 0x2f662a2835f0741 0x2f6e20d841d1095) (w 0x116422d83db0675 0x2f7e00580bd17bb 0x224a5f0c6490cd9 0x23525f1c79d09b2)) (q (w 0x19b25f2c7ad09b2 0x2f9e0e489870b3e 0xcea5f4c0151731 0x116422d83db001e) (w 0x135426586ec97d7 0x1354265870e97db 0x2c1e2138b0697df 0x2c7646480191639))) (q (q (w 0x245256fc34115bd 0x17142f64bf18d12 0x2fd62c085f297e7 0x13a25fbc3fb0d0d) (w 0x8a40e44bf9881e 0x19fc4644bfb845e 0x4641324bfd8afa 0x15e45fe4bff823a)) (q (w 0x3006209875297fb 0x9a2601cbaf11b5 0x2fec17e4c058c42 0x236c2ea8684980f) (w 0x2102604c2c313b6 0xaa44ef4c0b895e 0x16044cf4c0d95d2 0x31400d4c0f895e))))) (q (q (q (q (w 0xd641b08bb09823 0x304e05e830a9763 0xe8a60ac42f11e9 0xd7c23943298652) (w 0x250419f839e982f 0x304605e8c109833 0xc2c08e89a90781 0x8240bd49a9861e)) (q (w 0x108260dc5350a62 0x13ca60ec3a11282 0xbc1cd44f38af6 0xcfc1cd457b8742) (w 0x308605e845a983f 0x9bc235896114b5 0x296e570826692c3 0x25f4570c20d0bbd))) (q (q (w 0x2c545f84c2395e2 0x30962d88a98962b 0x11ca613c4970ca1 0xc32614c36101ce) (w 0x173c3404c2b886e 0x167425f88ee985b 0x301e4d98c06985f 0x2dba618c3f90bc1)) (q (w 0x162c27e4b6f868a 0x2cfc4244c33862a 0x30de1a0846c986b 0x1c9a61cc04b06a5) (w 0x30ee2c883210e02 0x147a61ec16304ed 0x59261fc3ed07d2 0x5ac13f4c41869a)))) (q (q (q (w 0x31162bf86629887 0x311e2e385450a61 0x183c34385b10a41 0x14ca624c65f0c72) (w 0xdc2625c5310e32 0x313e2948c4d87f6 0x130a628c4810c65 0x1e42261c4c70766)) (q (w 0x30c13344c789a6 0x315634d863698a7 0x19aa62bc5b30bd5 0xe40a64c598b2e) (w 0x31762e38aa898b7 0x145262fc3170701 0x13c53b4c618afe 0x318e2cc860c94ef))) (q (q (w 0x1d1a632c6910c65 0x31944064c678826 0xa0c02780fa98d3 0x1db425b880a98d7) (w 0x1e4426c8c6898db 0x31be34b863298d3 0x1ff4638c0e308dd 0x31d63c88c7389a6)) (q (w 0x31de21784d30ff9 0x1fe263ac79118ea 0x31dc3c84c798826 0xbf42fd8b4098ef) (w 0x31ee4f785cf057e 0x20241458c750fe5 0x108c6394c7598d2 0x31ce3b68791156a)))))) (q (q (q (q (q (w 0x1fea63ec4c70ff9 0x2032639cc7518e6 0x31d63c884d9163e 0x174104852f02fd) (w 0x320634689ee98ff 0x31ce6398c751015 0x203463ac4d90f21 0x31cc642c2e71907)) (q (w 0x38c4a9847098e7 0x322620b85f2990f 0x18d2645c0710619 0x31a44044c8d8aaa) (w 0x31a663987f30516 0x31ce269846f0ff9 0x134c63984370ff9 0x324621b846e991f))) (q (q (w 0x324e2da83450a3d 0xbf434282050465 0x20142d2859711b6 0x1a341628b410f66) (w 0x325620b84e88467 0x300c6034c97900e 0x1a341198747192e 0x12c43d98805058a)) (q (w 0x127a119c7fb0eda 0x79413688e912ae 0xecc32585af0376 0x19fc2e6801491d3) (w 0x2fc05c86210e3e 0x7942d0826d04ca 0x1ecc4028c0711b6 0x1ecc60348e991d2)))) (q (q (q (w 0x58454c4957900a 0x18245e085b11002 0x135c1ff87fd1252 0x13a426687f909a6) (w 0x2d846068b3b062e 0xbcc46d87f30396 0x23a43c8895705ce 0x200c3fa87b1100a)) (q (w 0x1ffc40584b10f66 0x173c174868491d3 0x1ecc40288e913b6 0x255e06e8c7c91d3) (w 0x9b428782a91889 0x301e54781490c4a 0x1fe264bc0e118f9 0x134c20987fd122e))) (q (q (w 0x1d1a64cc7910e8e 0x325c64c4c7998f2 0x323e64787909933 0x2fc07d807718f1) (w 0xe8a63ccc8f0e3e 0x1a4c474832f0aa2 0x105c20988070ff2 0x8cc26180ef0e8e)) (q (w 0x31e44ab871f07fe 0x1db425884e91932 0x8ce3fd8c690fe2 0x13a24abc0bf180d) (w 0x8cc6414c078826 0x31a416287f08467 0x7942858c5a98f3 0x1884313866d14f2))))) (q (q (q (q (w 0x30c63c826704da 0x142e63487f10466 0x3843fe868d1405 0xe419d807101f6) (w 0x1a644d888069407 0x12fc501832b0ff2 0x29e447d8b990942 0x99c1368627048e)) (q (w 0x31a43f882330186 0x31a43f882c50a16 0xe4284814c8a17 0x316e25084e89407) (w 0x31a43f8823311f6 0x189c17c826698f3 0x14140a64c8f8186 0x141613489e50c52))) (q (q (w 0x1fe43a3841318f1 0x1fc453c814d0656 0x3ea63cc23318d2 0xcec64bc071192e) (w 0x1fc40a28c789933 0xbe41364c7998d2 0x1c7c64c8c791937 0x125c0618505048e)) (q (w 0x142c53c83db098a 0x1fc41198c8f11f6 0xe464d450598d2 0x323c53c85051933) (w 0x31a43f882330186 0xd2457f851e8a0b 0x11b40708c4c991f 0x10bc3c88c730cfe)))) (q (q (q (w 0x18e43078c8f0ffa 0x31ce1ba88010cbe 0x31cc3d988051811 0x142c40585050552) (w 0x320c63487f10466 0xf6c63c833a9813 0x9b43138a790072 0x1fc411980c304ce)) (q (w 0x99c31388fb18d2 0x31a43f882330186 0x31b62858c6c98e7 0x31b41ba8c0918e5) (w 0x29e464b8b989813 0x99c1368627048e 0x31a43f882330186 0x2032604cc090ff2))) (q (q (w 0x136424b82f10d06 0x23ec1ed8791098a 0x1fc4119850514f2 0x31dc604850b18d2) (w 0x2a0428842338466 0x1a7437e83208a0b 0x30264f2814c8a17 0x31a6119847f18f9)) (q (w 0x321423d8b1f1409 0x31fc6408c8298db 0xa14140862708ea 0x3214315848901c6) (w 0x2bc4502448998da 0x122440484810d2e 0x12266348233190a 0x13a2636c6910d05))))))) (q (q (q (q (q (q (w 0x31de2088c73896e 0x12244058c690ff2 0x38c14044898eda 0x1a0c63e862118f3) (w 0x31d440682e70d26 0x23a2244c489100e 0x9b43b684c3028a 0x1fc44ed8baf01ea)) (q (w 0x20245e5828b036e 0x201423d84810ff6 0x12243f982330f66 0x13a2244cc7d0d26) (w 0x282c2744805895e 0x104463e847b0ff6 0x1fe41198489100e 0x514287423398d2))) (q (q (w 0x8cc64144898b36 0x23a624087fc8467 0x143a505c5430c61 0x153c3184baf89e2) (w 0x2a4e1068a9298d3 0x1c7a642c42f08e1 0x291a647c0c5017a 0x300c63d4c9782f2)) (q (w 0x2ade55b8a709937 0x5fa64ec1770baa 0x14f43184c9f80b2 0xb9449e86729943) (w 0xbf249ec2e105e2 0x10bc22b4ca383be 0x155423e8634994b 0x296623e8a58994f)))) (q (q (q (w 0x5fa654c3170a01 0x39c6424cab8402 0x32b618b844c990b 0x1122657c63b0cf5) (w 0x9ca247c48b091e 0x1162658c113022a 0x21aa659c457006e 0x12043cb8c6509b2)) (q (w 0x2cfe2578b3e996b 0x9b413382471731 0xbfa65cc45d196f 0x2c4c3fa4cbb8126) (w 0x217c2a1855d10aa 0xc04181837f0822 0x34c3cb4cbd860e 0xc141818cbf88ce))) (q (q (w 0x330e24386329983 0x330c4228cbd0c61 0x1a444354cbd9056 0x32d44268cbd09a2) (w 0x32f62e78684996b 0x116423d8cbf1099 0xc0c12c80a5197f 0x330e1458237060a)) (q (w 0x212265dc0c11975 0xaa43b989ab1986 0x13444264cc3860a 0x331665d845908f6) (w 0x331442489ab0ee5 0xc1466188f910d6 0x330e43384990936 0x79417f81490b55))))) (q (q (q (q (w 0x3316133826d048e 0x331405c80bf05fd 0xb1433786710d32 0x12741d98cc31022) (w 0x215224ec8670932 0x19fc2d885c70a3e 0x217c30d863b10d6 0xc1c1828303165a)) (q (w 0x32ec65f4b2d8ca6 0xc141818b3f1092 0x127624d8499093a 0x213465fc4d30f2d) (w 0xc0c1bf4cc388f6 0x12744314cc58602 0x274a24ec82b196a 0x2142663c3010606))) (q (q (w 0xc042bf859709fa 0xc0427e4cc9860e 0x33362c08ccb860e 0xd6e2e9835b0a61) (w 0x19fa667c13f04d9 0x3c17f4cd18b8e 0x104c3a64cd38032 0x41a662ccc519ab)) (q (w 0x128461a41078542 0x524280885099af 0xbfc083826d0242 0x41e65d83070602) (w 0x27c13382a10209 0x213204fccbb020e 0xa8623d810789a6 0x1e5c150846f020d)))) (q (q (q (w 0xe12083c0990142 0x41c08142a18826 0x2672083c49d19ae 0x52a3cbc3070602) (w 0x33044264cd983ca 0x1dca66ec47b19b7 0x30d64248c350962 0x2640814cdd99ba)) (q (w 0xc0c1c0806101f6 0x3ea66fccbb0602 0x2643fa8ce180f6 0xcb442882ff0f2e) (w 0x204466f88450656 0x337465d845f013e 0xc1c1818b128133 0x20ac04c8c34813f))) (q (q (w 0x116a04cc107093a 0x15ec60f41078656 0x1914163866c893b 0x18e430d45a58b4a) (w 0x11ba60fc307060a 0x12046374cbb88f2 0x338e2428c6e99bf 0x339622c83db08b5)) (q (w 0x11b25d6cbad08b1 0x1a446284ce786ca 0x11b402d846e99d3 0x11ca676c42f19d7) (w 0x12043174cef86ce 0x10bc23c8cea99e3 0x33d619c851099e7 0x1642384997932e)))))) (q (q (q (q (q (w 0x169e2d3814a99ef 0x2b8633f8ae10d05 0x24b266accd506fd 0x1bc0d44cf9890e) (w 0x189c334826699f7 0x244a67eca7908be 0x9d267fc42f08ee 0x11fc2394d018c26)) (q (w 0x341611b861a9a07 0x245a683c307060a 0xad412c4d0981c2 0x10bc23d846e9a17) (w 0x343e21e8c349a1b 0x3846878d0d1091 0x344630f866e9a1f 0x211204ccd0f0131))) (q (q (w 0x26466d4d0f998a 0xd8c1cf40999056 0x345630f8cea9a27 0x342a68bc2b50ee5) (w 0x117a68cc2370516 0x28a68dc0c30656 0x37405c8247086e 0x334e00a8cd28147)) (q (w 0x27e42a809f0fe9 0x334a42ac59717c1 0x384677485990b2 0x334e0f485ac97c3) (w 0xe72677c433020d 0xd7c29b4d1d80ee 0x348621a8cea9a3f 0x124a691c54b0c69)))) (q (q (q (w 0x1a6c50a4d25886e 0x1a6c3184a158ab6 0x34a620d860a9a4f 0x211260ac4831829) (w 0x10bc23d8cc7162e 0x1544195839a9a57 0x180a696c3590836 0x34b46874603970a)) (q (w 0x2164695885f08f6 0x180a696c4bf097a 0x194c1fd83f71992 0x28c17f460390be) (w 0x1fd43cb88110af6 0x106c1d0807100f6 0x2643018cc5108a 0x151404f460390be))) (q (q (w 0x6142b4409f8abe 0x180c04f8d0e998b 0x34ac42f8d2d10a2 0x12f442c882b08f6) (w 0x3304415409f897e 0x27e04f884d0c07 0xbfa42cc0e108e5 0x2cb2660c0e101ba)) (q (w 0x13d431c82370d26 0x18ec4358ccd10be 0x219c596c82b1a0e 0x3044b5409f813e) (w 0x11ec217846f1982 0x27c428882b19b6 0x330448b82fe813f 0x1d34209884511ea))))) (q (q (q (q (w 0x26421780a309d2 0x2044661882b19b6 0x11b204cc4a1013e 0x13141dc809f86e2) (w 0x26466b474d99ca 0x25ae2418d1a8133 0x25ac660ccd51089 0x332604c83010606)) (q (w 0x23ea666c4af088d 0x264134862719ba 0xc1c28081210186 0x20ac66488510602) (w 0x33264338b3f1092 0x20440528d1710d9 0x218c433882b1992 0x2cb44284cd5996a))) (q (q (w 0x335404c845f0656 0x33244088b3f1092 0xc041818cc110ce 0x219c59f88491986) (w 0x2cfe2bf8cca965b 0x2944d589351091 0xc14154886d0ee6 0x26466e8603109a)) (q (w 0x19c44158cb510c6 0x2cb411b8c1f0132 0x24d23b9cb3f1056 0x30d4431c0c308f6) (w 0x21443b98811126b 0x1dce301884d0132 0x180c42680991269 0x307c5c2866a90a3)))) (q (q (q (w 0x20ac4288811046e 0x217c2cb86530132 0x3292415cb2d0ee6 0x211423f8c350656) (w 0x21343b9882b198e 0x11ba04cc0990c06 0x92c1414603886a 0x144466c850c8ee7)) (q (w 0x2ec677482b8c46 0x214606f8c6a908b 0x18c249ac2f50509 0x1a2c3354b2d8d22) (w 0x148a59fc6450b2e 0x1a243194b8582a6 0x31ae3488a52983f 0x18ca652c07b12c9))) (q (q (w 0x12845c94cb5890a 0x150c62a4b9389fa 0x330e34a86309983 0x28d2663c68f0c61) (w 0x38c6864cc988f6 0x32fc42680991997 0x33561738284997f 0x11ba61accbf1869)) (q (w 0x5cc1414cbf92a6 0x3366061826899af 0x336e017803701f5 0x33760278051190d) (w 0x3ec66e838d00f9 0x30c5b94cdb99b6 0x328e651891499bb 0x9a2677c4871919))))))))) (q (q (q (q (q (q (q (q (w 0x52a683c13f0172 0xf7419f4d0f83c6 0x1cba19fc39b0af6 0x222c00a800f0032) (w 0x11bc1b58c2a9a2f 0x9141324c2b88e6 0x2472695c13f1a37 0x89c0d4491d844a)) (q (w 0x122c1d64d2d82de 0xb544944d2f87a2 0xe40a54d3185a2 0x34d627888529a67) (w 0x34de05580b30d55 0x1ab24efc4af13bd 0x72205ec433017a 0x19bc33581e7053a))) (q (q (w 0x943558d2e8d5b 0x95c32f82590cba 0x20b641682589a73 0x259a69dc43508d9) (w 0x34f631d8967856a 0x34d269fc2b30cbd 0x2c6c0994d358a82 0x1b8435486cd01aa)) (q (w 0x7543314d418dca 0x119a6a1c2b304ae 0x351606a82770096 0x1e326a3c2470e35) (w 0x352e3f68d4989b2 0x1bc03a88e70e35 0x99c048871a9a9b 0x354605f8a8e9a9f)))) (q (q (q (w 0x310a6a9c0f518dd 0x134c3e64c4385ca 0x355e3c68c511aab 0x45c08983490a45) (w 0x356e3488d569ab3 0x352a6aec48514f1 0x38c2384d5b9ab6 0x35862d985209abf)) (q (w 0x99c1548ab308b9 0x11fc3e24ab38186 0x2b4e0628ad29ac7 0x359608b81111951) (w 0x2c9a6a7ca5b1a9d 0x2fc38d4d678afe 0x16045724d698172 0x23d624188f49ad7))) (q (q (w 0x2a543c680e31aa9 0x295e0bb8a569aab 0x276c12180df1a9d 0x353e0878d550fb6) (w 0x353e6a78aa71a95 0x9da6aac62704d1 0x27a26b6c1150226 0x134c3c64d6f828a)) (q (w 0x10bc23b81069ae3 0x27be2e389ee9ae7 0x99a358c6b100d9 0x25746b481c9048a) (w 0x43c03d895b1a5a 0x256e2a382310fb6 0x2c0c10982c505f9 0x353c3dc8cb1059a))))) (q (q (q (q (w 0x35d616b878c9607 0x2dfa6bbcd4f0f72 0x45c08884ff0afe 0x1ee46588d770fda) (w 0x34ac48e4d779a9e 0x35dc3e882c505fa 0x32c41668b030f62 0x353c3dc87db021e)) (q (w 0x169448e89369607 0x24542bf8b271a56 0x1ec41628d490fda 0x355c3f28b03051a) (w 0x353c3dc87db021e 0x99c09b8992926f 0x264e3ed810f04da 0x24da581c4370e35))) (q (q (w 0x13c45c649378d1a 0x24de49b8d4a9963 0x331a6abc5b10d09 0xf7419c4cc78aba) (w 0x35e630f84749aef 0x33a46a54d7b8d0e 0x454212861a9afb 0x121c6324d7f822e)) (q (w 0x360e2c084fe9b03 0x156c2aa87e10fa2 0x24dc3f481170222 0x1e36069878c9b0b) (w 0x35643ea4d8784ee 0x35f43e685431ab3 0x360a6c4cd850f8a 0x24dc3f481170222)))) (q (q (q (w 0x1d0a6c1cd890fc2 0x14f46ac474380d6 0x35f43e68d830fa2 0x35826accd850f8a) (w 0x1fb26b0c1170226 0x1f346ac84d1165a 0x1bc38d4d599afa 0x5bc0d04d7d80ea)) (q (w 0x4f413689db05ee 0x43c06e871b00ea 0x360e1b58d690fb6 0x276a606c3171819) (w 0x4fc6a681a702de 0x30343e88541199e 0x11bc23d87c9095e 0x1fa43ed810f1b06))) (q (q (w 0x35a41af87c5126e 0x1d0c5ae4d8386d6 0x1f946a787b9051a 0x360c3d887439ab2) (w 0x255a6c1c35f0f8a 0x359425787d10a82 0x37423d871b0f92 0x1fa423a846d01c2)) (q (w 0x360c3a187b1126e 0x36166b48d4c92af 0x255c3e2847f08d9 0x21646b449579b06) (w 0x14d410489db04ce 0x189c3ed810f0a62 0xd7c23f89570c46 0x1f846b587d09b07)))))) (q (q (q (q (q (w 0x4446c185450a7e 0x10bc3e487690976 0x360e49b87e912ae 0x9a43a1813f0f61) (w 0x30343e88a45014a 0x24dc3f487690976 0x10bc3e48d830f8a 0x255e4ab86270846)) (q (w 0x5bc4ed8d2b0391 0x43c118859b0346 0x13c409f850f0fb6 0xac6a34d838a82) (w 0x5d40b789db04ca 0x1f6c08781a30356 0x362606484749a8f 0x1ec4ad8d2d13b5))) (q (q (w 0x256e2a387db021e 0x1ee408a81131b0d 0x361e4ab87cd1a9e 0x30c3e48a3b0ed1) (w 0x362e49b87e9014a 0x2612555c4331555 0x14446a6898587ba 0x26142884d4d8a1e)) (q (w 0x4fc6a649858a1e 0x1ec449b84f10a82 0x353c3dc8d87051a 0x2c9a6a6cd590fca) (w 0x35346c6c7d10b02 0x24dc3f487e11b16 0x264a6a6c9570f9a 0x1ec43ed810f13b6)))) (q (q (q (w 0x1f946a787b9051a 0x2acc3f649939ab2 0x181438d86930866 0x5bc2e58cfb11c2) (w 0xc446a3813d1326 0x3594280857f0f92 0x1fa408b8111164e 0x1f442a38231126e)) (q (w 0xa343d88d4d1b06 0x1f946a787b91b0e 0x255c3e68d8b1ab2 0x1a4c2e389bc92af) (w 0x255c4ad87c49327 0x1ee46c3828d0f62 0x256e6ac87e51a9e 0x1fa44ad8d8d0fc1))) (q (q (w 0x4fc4c24d47926e 0x1ec4ad8d4709e2 0x1ec44ab87c50a9a 0x353c3dc8d87051a) (w 0x255e6ac87e5126e 0x1fb24adc2bd1a55 0x255c3ea8d610d0e 0x8246b482690c42)) (q (w 0x36124c2c13f02da 0x81c4c24d4780de 0x247409f8d470342 0x26163ed810f12b6) (w 0x1da451d84750f99 0x29406186270f92 0x333c132805900ba 0x6844c289db0306))))) (q (q (q (q (w 0x247409f8d4f1a8e 0x1fa43ed810f12b6 0x6aa4c2c957126e 0x26143f085531a8e) (w 0x43c09f895b123a 0x1e343dc49858fb6 0x1d0c6b1478d9a9e 0xa345ae806101f6)) (q (w 0x35643f28d4f0f72 0xde468187c48e87 0x1f243b484bb089a 0x1f343a180a50186) (w 0x2d7429183410f1a 0x45c0898d6d0192 0x1ee414689370fd2 0x1f544c287b11a9e))) (q (q (w 0x1d0e6ac87e512ae 0x1b8c31e84270c35 0x1f2418b83530e0a 0x1408a84611506) (w 0x2c9c2c587d90f7a 0x1fa408885010622 0x148c29083f1126e 0x1f543a187d1022e)) (q (w 0x170a002c11312ae 0x6c431d863d12f2 0x16042c587d90f7a 0xfc449b87e9164e) (w 0x1f4408b85230a42 0x44c4ab87d50e86 0x1f242418a788363 0x6c430d8d7f0846)))) (q (q (q (w 0x143e683490f8a 0x1f4428085230622 0x44c4ab87d50e86 0x1608b8111022a) (w 0x6c629983fb06dd 0x6aa3a1c5cd1a51 0x1c6c0e480750272 0x9240b8816b123a)) (q (w 0x43c14082850496 0x1ee23c6c2e70fb6 0xf6428647bd84ee 0x24de2a18a088fb3) (w 0x9724abc24904fd 0x44408a82b50162 0x25424bcc0050f6a 0x12b459249518552))) (q (q (w 0x44408a825a930b 0x1da251dc0050f6a 0x2945194b258162 0x34a62e782be9a07) (w 0x1d407787730e35 0x151c0b981a919f6 0x1a3c50547738462 0x336e66d84708d1f)) (q (w 0x1ef606480e30f79 0x352a584c2a91611 0x35c43e680e30f1a 0xa2c3dc828f0f62) (w 0x356c3f280050f6a 0xcbc03b839e9a8f 0x349606e8d249a9b 0x353469288590e35))))))) (q (q (q (q (q (q (w 0x1c6e6b887cd06be 0x21666b88d090f99 0xd046a68b0308e1 0x216408b81130a46) (w 0x35c43e6871b0faa 0x1f3408a81130f7a 0x25f238dcd471ae2 0x1f440898a990b62)) (q (w 0x1c6e6b087ed0e36 0x1ef608a81130f79 0x11cc42ccd710f9a 0x1f546b887cd06be) (w 0x11ba38dcd470e36 0x35c43e68b038c3e 0x351c62d866e9a8f 0x216412b82a90822))) (q (q (w 0x143da8111022a 0x238417285e09a8f 0x321c141828506ca 0x1f526a6c0e302e6) (w 0x1e343f68d4d1ac2 0xa2c3d887b901c6 0x1c6c3e28d47051e 0x1f946b887cd0fc2)) (q (w 0x1c6e00287b51ab6 0x181430683f90bc5 0xb840e4859f1a9b 0x353e3ed810f05ca) (w 0xbf4142816b057d 0x8c43b98d4f9a9e 0x1ec43dc80e30f1a 0x1f6c087828f0516)))) (q (q (q (w 0x35c43e680050f6a 0x353a6accd5b0fca 0x1f6c08782310f1a 0x96c030896e8f1b) (w 0x4543c687b116ba 0x356400287b50222 0x336c22d478d8e36 0x29405887c9085e)) (q (w 0x35c43e680050f6a 0x1da43c6877304b6 0x143da8111022a 0x1fb23b9c71b1ab2) (w 0x266c1668d7515e2 0x1ed408987730f72 0x1dce38d8d59000a 0x1dca3c6c42f11e5))) (q (q (w 0x1c6e38d8d5910b2 0x13a23b9c0390671 0x10443b488f38962 0x1f1423d87c90fc2) (w 0x1c6c6b887cd08fe 0x2d765928a3a92df 0x11ec3e4896f1ab2 0x1ed46b887cd0e36)) (q (w 0x35f40d0471b800a 0x72448e866d03ca 0xb84310824b057e 0x38c142828305ca) (w 0xa2c3d887b902e6 0x1f6c0878a3b051e 0x356c3f280050f6a 0x352a4b7cd710f9a))))) (q (q (q (q (w 0x5cc071828505ce 0xa3c14587b10f72 0x356c3f28d710f9a 0x1f2251dc0050f6a) (w 0x124a592c47b164a 0x187c52e4cdb88fe 0x1f1429f8cdb164e 0x45412b82a91a8e)) (q (w 0x1ed46b887cd0222 0x2c9438d8a3b000a 0x143da8d710f9a 0x1f343de87e112de) (w 0x14823deca3b1ae2 0x191408b811315fe 0x1ef43ea8d610fda 0x167433641138fc2))) (q (q (w 0xa0449e82f10982 0x38c08987db021e 0x10bc21a8d710f9a 0x38c237861f0c4e) (w 0x19b2087cd710f9a 0xaa430f8a731ace 0x45442c825708de 0x1ed46b887cd0222)) (q (w 0x1ee41458113000a 0x1ed46ad87e5021e 0x2d743da410f800a 0x43c23d87c9000a) (w 0x1f4208bcd710f9a 0xa3c3d885531aca 0x11fc3e487c5022e 0x143da810f08f6)))) (q (q (q (w 0x356c3f28d710f9a 0x43e3f481130e36 0x1f32089c0c11759 0x95a08bcd711996) (w 0x1f2408b87b90516 0x4543b482b512f2 0x1ed46ad87e50222 0x43e0878005800a)) (q (w 0x43a088c2e70501 0x43e6a487ed0d1a 0x1608780050fd1 0x1c2a087c30709dd) (w 0xc1c3864115860e 0x13be1838710822f 0x32ea2cec3e319a5 0x1a342d2470b885e))) (q (q (w 0x1c3634589ee8b4b 0x3492388c4831089 0x151c696471b88fe 0x1ec62a48a128ed3) (w 0x1f0a3dac56f1a5d 0x5c55547b9897a 0x1f0e25c8b608f7b 0x24e23e2c6451629)) (q (w 0x30c56a47c98d1a 0x16562b785948f9b 0x32623e8c477178d 0x1a4c60147d5806e) (w 0x1f860e68b948fb7 0x31ea3f2c6931935 0x91c68347e98d1a 0x21162198bde8fdb)))))) (q (q (q (q (q (w 0x2f523e2c6890f89 0xbb464e4859876a 0x24f625c8bb29273 0x2e024b7c129121d) (w 0x12b41d64979826e 0x13b44ce49ef8946 0x284e00c8be8933b 0x204c4db8b090fed)) (q (w 0x2d8c4c04a3b851e 0x95c0f882910112 0x266c13b818d04b6 0x2606002815d046e) (w 0x26040c681cf04ad 0x96a4c0c15d046e 0x26411b8981003e 0x13b40ae819104de))) (q (q (w 0x2bf42b889818252 0x1b842c285c294bb 0x1cb6002872d0ae2 0x2aae05980af0571) (w 0x142a56ac12f04b5 0x1574661450b800a 0x2c261ee867295ff 0x9ca3b9c3db0ee5)) (q (w 0x148258ac2910526 0x7cc0f88b2593aa 0xe4284833a964f 0x30c53c8ce516bb) (w 0x2e562c0866296c3 0xb4423806f0619 0x147a423c1190c4e 0x2f1e2768bb38692)))) (q (q (q (w 0x18a2454c8a91739 0x18542244b9d8c8a 0x1bc0b881a697ab 0x38406e873697bf) (w 0x4400480c697d3 0x31ee1a484669807 0x1162062c0c51825 0xe26062845d0712)) (q (w 0x111a609c43508e9 0x1aac28583ad0952 0x8fc13b4c99800a 0x270c2234c9b819a) (w 0x7e42e24c9d8972 0x1a7435b80b49977 0x73409a4cc3800a 0x30c6048cd899a7))) (q (q (w 0x276c0b7874c9813 0xbdc1df8a9d0342 0x3465980fb175a 0xb1412180750012) (w 0x23d4061813d04da 0x2123a6cad30c4e 0x114c01d8d0787c2 0x34b626c88a29a4b)) (q (w 0x1e6a697c34906fd 0x35264408d4789b2 0x22ec6a5c4d90f45 0xffc5148d491a5e) (w 0x82434085630c12 0x12dc6034a2982de 0x21e43c1875d1a5f 0x16bc51489db1496))))) (q (q (q (q (w 0x117418883370666 0xbe40d081ab1a4a 0x1d400682f105ee 0x9b416282c30c42) (w 0x189c47a80c3027a 0x23d6242847b15a6 0x2474514c2090341 0x1d32569c57913b6)) (q (w 0x131422e474d91ea 0xec41de830911eb 0x353e19d845c9a4b 0x198a6acc4d31145) (w 0x2e5444e4d5b896e 0x358625b84d3112a 0x35866b084d30ef5 0x1d9c3d484b71ad5))) (q (q (w 0x22826b0cd610f42 0x35846b1c7ad09a6 0x35963408a2a9ac3 0x1bc56982f105f2) (w 0x188408e86271a4a 0x30c3f6813f04d2 0xaf4162847b0e9a 0x15dc20f86089acf)) (q (w 0x158c4ed83b50776 0x6840d5817502da 0x1bc56982f705f2 0x47431382471a4a) (w 0x120c3a680c304d2 0x2b4e15e82c5090a 0x232417882f90d01 0x23143c184b7135a)))) (q (q (q (w 0xb14154857d0af2 0x1eac26c88d29ad3 0x14a41fd836c9adb 0x33ec6b2820f00be) (w 0x14a630f830d02da 0x83c2e8836d00bd 0x17443428a2a8ba3 0x35822e8c16d0ac6)) (q (w 0x5b467d85d10ed2 0x11ec24185291a4a 0x48416282a9090a 0x1d346b4891d13b6) (w 0x359c5698119057a 0x30c07882f905e2 0xecc24c8d4e8a53 0x14a421980bd020a))) (q (q (w 0xaf4241874d0186 0x349205ecd6701e2 0x14a608c80c3108e 0x1d7a2e8c33b11e9) (w 0x1da627484110826 0x211e39f84b70ec5 0x6a205ec0f90179 0x1da247ac22501f2)) (q (w 0x5b465c87230942 0x99c12386270906 0x175434347698186 0x70c51588db1456) (w 0x1d343b488f50ac6 0x333c242847b0906 0x4dc133862117fe 0x70e06180bd04da)))))))) (q (q (q (q (q (q (q (w 0xcec2088c5b08b9 0x7241da8879117e 0x333c241874d0386 0x99c122862717fe) (w 0x30c05e826d026e 0x15dc33685d08387 0x28aa2e8c3b5077e 0x17423b4c2fd11b6)) (q (w 0x189c3108ccf0e9a 0x13122e8c0c304ce 0xcec22e85d10d32 0x120c3a683b5077e) (w 0x2f41338627199e 0x28aa2e8c1c30186 0x70c23d88bf8d26 0x70c11885d10ed2))) (q (q (w 0x2f45ff826d026e 0x68205ec47b0186 0x3c4142416d82da 0x298a0e1c2e502d6) (w 0x1fb442245d19322 0x23d617c8cb48ed3 0x26463d584d3113d 0x14a2531c58116d5)) (q (w 0xb143a681a919f6 0x1ec4224529827e 0xbdc09f81a90a52 0xdcc60e4529817a) (w 0x24740b681c895a7 0x2eb469283bf00de 0xaf408e8627048e 0x9b413482c3058a)))) (q (q (q (w 0x5b605e874d0186 0x2b4a67dc30d1a49 0x724104816f137a 0x3745d683bf0772) (w 0xbe467d8433108a 0x4643a682c5057a 0x66c0cb8137027e 0x5b40cc80fb00b2)) (q (w 0x2b2a569c0bd0186 0x2b4c1338cb71506 0x30c0cc80fb00b2 0x2272565c16d017a) (w 0x2abc5724ad39ad6 0x1e82557cad309a6 0x2abc44a8ad389a6 0x12840908aaf9ac6))) (q (q (w 0x4fc19d896511f6 0x3ec0708acb19ca 0x189c22d830900de 0x1d341338247017a) (w 0x3496061816d0232 0x3846928b411455 0x1bc4b280fb0b56 0x339422d83090676)) (q (w 0x30c1338627048e 0x4fc08c80bd0e9a 0x3496565816d026e 0x353e30f86831455) (w 0x358655784a111f6 0x35844b28d4f16c1 0x4fc162812101c2 0x67c07d82f905e2))))) (q (q (q (q (w 0x5b45658d250a52 0x2aba5b0c0bd0186 0x128442280dd12ca 0x3ec5b087cd19f6) (w 0x34941628529033e 0x464090813f1596 0x30c3a680bd02da 0x14e42bc8a48817b)) (q (w 0x105c209887a82db 0x3c00c87448a53 0x330a3a6c75d002a 0x25fa3e6c0cd01aa) (w 0x161c224844d0632 0x17c2524c0050cb2 0x29c2557c1ef03f2 0x7442ca4acb82e6))) (q (q (w 0x3625b0c5eb0be2 0x33ee13a8273008e 0x349602c805d08e5 0x136026805108e5) (w 0x13fc1e685851251 0xd526a7c0050a02 0x142de4d618e12 0x2bbe0028aee8b7b)) (q (w 0x1a34ec0050d39 0x143504007800a 0x25fe002897e8d43 0x1a8a355c0050d55) (w 0x1435446a3800a 0x1b9600286e48d53 0x1b82373c0050dcd 0x1435346e1800a)))) (q (q (q (w 0x1b7600286dc8d4f 0x2db20dac0050369 0x144944b6d800a 0x88e00282229253) (w 0x2cca5a5c0051695 0x146984b33800a 0x20b6002882c9a63 0x34da69cc0051a71)) (q (w 0x146a04d37800a 0x35062ab8634800b 0x3596242847b113d 0x22326b3c4811105) (w 0xcb41cf4d69890a 0x1aa436c81669ae3 0x32c629f8cb09aeb 0x359a6bec6a90dc9))) (q (q (w 0xa0a6b3c62b1aca 0x15042994d7f91c2 0x1ff26c1c4f102e6 0x6826c2c8950252) (w 0x104c3b14d8782a6 0x34dc1d64d8b90fe 0x363e34e86ae9b1b 0x364609986a90d9d)) (q (w 0x59637086d502c9 0x32a26c9c4110be1 0x1aac1d64d9589da 0x36662088ac29b2f) (w 0x366e13b86170a41 0x367621b80e508dd 0x1302584c3db1611 0x367e33686730c8e)))))) (q (q (q (q (q (w 0x32026d0c12904b5 0x162c4944d299a52 0xb40d14da38c7a 0x18843354da58352) (w 0x272608d89c89b4f 0x384692804d1205 0x36a63138c789207 0x95c12c80251b21)) (q (w 0x16e41f585ea9b57 0xd2c69b81168b73 0x1a8448c4dad8692 0x133c264870e9233) (w 0x12ec05889fc9b5f 0x36ce17586869b63 0x3a6dac1e90109 0xc4c6cb4db797fa))) (q (q (w 0x36ee241845e9b73 0xa9a6dec32d0182 0xdba6dfc61d0c4a 0x14ec2994dc180a2) (w 0x37163138a789b87 0x371e387870706a9 0xa0a6e4c28d0319 0x5744cd4dcb81c6)) (q (w 0x238e31d88e29b9b 0x27e679842f013d 0x24a25d1cba30a49 0x5740c94cf38b12) (w 0x13643d34dcf851a 0x327c1404dd19192 0x38c1424c9f84fe 0x32262c08c889ba7)))) (q (q (q (w 0x35826eac2fb0d01 0x104c3ae4d618d56 0x143c699850c8ebb 0x375e2a48a089a67) (w 0x3ea462c6711189 0x1e9a6ecc0dd0176 0x24c1854ddb89a6 0x9542264093806e)) (q (w 0x74c0eb84fe9bbb 0x378635587089bbf 0xc5c4ce4de386a6 0x363e6c7806c9bcb) (w 0x29561a880d514a9 0x196a6f3c6cd0dc1 0x32126f4c63d0952 0x5f60bf817d00ba))) (q (q (w 0x24a2642c05d19ed 0x11e40be4cf78b6e 0x37ae0948b6a82fb 0x18ec32e4ded8b02) (w 0x2ff62688bfc9bdf 0x2ff65fe8c511135 0x5742928adf04ed 0x2ff43488dd095bf)) (q (w 0x37c6262845697fb 0x16162c285831251 0x3032533c31114cd 0x8e412b4df3895e) (w 0xc5c2548bc89beb 0x37e635387249bef 0x4ae095831d0a01 0xd460af83511545))))) (q (q (q (q (w 0x37ee370815b0d45 0x37f631e848b0cb5 0x37fe31f82ad0cb9 0x7442f54e019252) (w 0x12b42744e038be2 0x196c1e385ea9c0b 0x15f459a43c78b0e 0x109464e4b358af2)) (q (w 0x3826154826c9c0f 0xe361c9838d0a29 0x95a1c9cd010cbd 0x183c2904d01839a) (w 0x6842a381829c17 0x12cc5fc4e0d8356 0x383e06a86a297f3 0x295269ccb331a71))) (q (q (w 0x7f42904e1182c6 0x30407d4e1383ea 0x33ec00386c09c2b 0x386623f8ce09c2f) (w 0x1dc37d81050145 0xefc0e380fb00e2 0xffc1ce41c788fe 0x231615a88c49c37)) (q (w 0x2ba270ec1d70be5 0xc5c4854e1f862e 0x1d763ae84e89217 0x15e62bc857d0d0d) (w 0x37423aec75d10f1 0x34344454879966a 0x2cd62098c5a9117 0x11ba6e8c1531335)))) (q (q (q (w 0x294224842301ea 0x1e0c2588ddb1136 0x38840e3875c9c43 0x1e0c2588ddb1136) (w 0x96415488c4838f 0x15dc2be828b046e 0xed42608bfd1182 0x208405883bf087a)) (q (w 0x20ea0e3c783038e 0x226c44581c710f2 0xbd42bc41c79bb6 0x1bec26c88c91b6e) (w 0x71c07080dd0f4e 0xeec1da8ddb1136 0x2cc35141c7877e 0xeee07480fa876b))) (q (q (w 0xd54021804b0325 0xfcc1f585f0877f 0x15e61f784668aef 0x1c0c1d68321160d) (w 0x1bee2548bb88afb 0x1c241d68df706a9 0x1e0e18d84468ebb 0x2bf464d85711b2d)) (q (w 0x7bc0b447a782ba 0x642410c191032a 0x1bd416e483b8096 0x64c0d681688deb) (w 0x6b64108cd3026a 0x1e2a43cc5eb1179 0x186a445cc590c8a 0x1b3c0d646438c86))))))) (q (q (q (q (q (q (w 0x226e35086a90da6 0x64a460c1cf0be5 0x142a462c19119a6 0x1bc2464c02306f2) (w 0xeb215dc2bb036a 0x136c26f863b1c0e 0x1bc60c38a9889bf 0x6425fec0710e69)) (q (w 0xd240ae850b0052 0xd0c6cb4c599192 0x5644944cd38632 0xa5430d434f869e) (w 0x376e258876e9b6f 0x37de3c489010f15 0x5e429a4e078ede 0xb9408d81c89c43))) (q (q (w 0x71c140828305c2 0x2e6e00f8b9a9c47 0x389600f80250329 0x389e2ba85730c35) (w 0x17aa5d0c5451741 0x1b821f4c3e907e2 0xc5c44d4e29842a 0xd24410489b804e)) (q (w 0x21c6c74e2b86f2 0x28ee18b8a3a9c5b 0x4a411b812311bd 0x38be0e7818c91bf) (w 0x38c629d85c71571 0xd24719c6ed021d 0x1bb43214e358686 0x1b82321c3431c6a)))) (q (q (q (w 0x1c3a71bc21d042e 0x38a271cc4b90952 0x154428a4e298436 0x363c0c84e3b8b2e) (w 0x1a8c3708e2903de 0xab46fa4e3d986a 0xd241bc889a9beb 0x18fc15786609137)) (q (w 0x38b67168192855f 0x30d45778e3d0319 0x38b661a8e2c9c7f 0x2c5658a8e370319) (w 0x39060598127121d 0x1b82721c3cd0cc5 0xa5c30d4e4583e2 0x207a724c2731c8f))) (q (q (w 0x184c32d4b87970e 0x962726c2731c97 0x334c11d86431b6e 0x1dda6dbc4251c6a) (w 0x2cfc4114e3b9c76 0x2cfe414881b104e 0x9b2703c4b11c0d 0x12847034a4b9496)) (q (w 0x36de1a58db69c0f 0x334e189834b19a5 0xeb423380d11a6d 0x2ac212831319a6) (w 0x20ea727c4e109ba 0x344233883b8086 0x138426e83ad1a6e 0xfc0c840d1884a))))) (q (q (q (q (w 0x20ee41d8467008e 0x1eb2728c0b10ecd 0xcc6874e5389a6 0xb9c58f40338a26) (w 0x2bc272ac8351a1f 0x46c13f4e5785ce 0x1a345154e59823a 0x28ac16f8b1e9cb7)) (q (w 0x118426989ab0f12 0xac412f4e5d884a 0x134472e4e5f8246 0x1ed411d86aa9cbb) (w 0x112c3ef825b063a 0x119a730c1290892 0x8ec1f784e11232 0x112c12d8e61063a))) (q (q (w 0x96e0948c35084a 0x119a730c2391c7d 0x2b0c3518db7019a 0xf2c26784d11b5e) (w 0x3904224844b091e 0x109411b8d451c4e 0x5746b04db7851e 0x7f42e14e6384ee)) (q (w 0x43c0ae8dcd0a4a 0x12442be861b1b5a 0x8dc71383ab074e 0x398a087c733084a) (w 0x38ec54543a788ca 0x61c2f78ac50f42 0x171412b899b0242 0x1c4c0d98295052e)))) (q (q (q (w 0x8dc13781170c36 0x26142e141b38e66 0x5746e6852503fa 0xf341d384670366) (w 0x111c1888313078a 0x13442648daf13de 0x1a8c39984d3099e 0x36dc05880ab1a6e)) (q (w 0x35147138e41186a 0x39741478425046e 0x36bc4f787828367 0x2ac69b86a3099e) (w 0x35140d98129121e 0x397411b8e411c4e 0x6ce1478c35084a 0x112214bc5770b21))) (q (q (w 0x15f621283a7895e 0x142c48c8e2b08cd 0x19842b783cd01a2 0x1b4c1288613088a) (w 0x1094129883b0d42 0x171661a80ab0166 0x34471c89190af1 0x2cc212883b0d46)) (q (w 0x17be25c8c350156 0x109414785c51999 0x124430d45c58afa 0x24642338cd31b5a) (w 0x2ac0598c351c9e 0x370a3c1c4251c4e 0x1a0a545c4f10b8e 0x9543314dad85ce)))))) (q (q (q (q (q (w 0x1b40fb80869b6f 0x38fc71e8821031a 0x95c15682b30dca 0x1abc354828f1b6e) (w 0x30d435086d30d3a 0xc841e283cd079e 0x30d469b87030f06 0x171471380ab0166)) (q (w 0x21e2be8445084a 0x19439389cb0b21 0xf3456186ed0696 0x95426784c90cc6) (w 0x1114043883b0246 0x389c2be80b3186a 0x109414781b30b8a 0x138406b8466810f))) (q (q (w 0x1c1d686c107de 0x2cc61a84251a6e 0x21c66640d78156 0x3982043c4250366) (w 0x13b45b5861b0b1a 0xeac24884671ac2 0x17bc06b8919136e 0x96c05980ab01a2)) (q (w 0x4a43e18b511076 0xa3c61a8425010e 0x57429240878366 0x266c0f88e2c81a3) (w 0x48c040800502aa 0x30d434e86b3046e 0x20432b82568103 0x34408b861b0c7e)))) (q (q (q (w 0xfac1fa83f306fe 0x111425c8e3907de 0x1a8c69b8e27156a 0x8dc6a2857d0156) (w 0xa3c7208c35084a 0x57412a8b148103 0x43c30d81170df6 0x2ac35186a90922)) (q (w 0x15f469b84df1c82 0x109411b8e271a8a 0xf1427440d7851e 0x30d40fbc3ad021f) (w 0x62c14b866284b7 0x8dc14782570246 0x7c40c6418b874a 0xacc37281551336))) (q (q (w 0x186c31f818b04aa 0xc841c180d1022e 0xe941f783eb07e6 0x20422380d704b6) (w 0x34dc35487030e52 0x6cc61a857d0156 0x8dc6a28e271c82 0x206043828f084a)) (q (w 0x5544d181f11335 0xab415986a90dca 0x4a448782570156 0x39047138d450102) (w 0xa3c0d98087046e 0x6b2040cc35084a 0x21e2338c7b06f2 0x23c404084d11c0d))))) (q (q (q (q (w 0x62e38086ce81af 0x11c1c188c50642 0xfbc1f58467007e 0x11c23341ad8002) (w 0x1b3c1a58065118a 0x40d686ed1586 0x1b3c36c8086835b 0x226c23340878112)) (q (w 0x9c61a84251232 0x20a472b880e8367 0x1bb404381b284b7 0x10940138313035a) (w 0x9c61a8ac3186a 0x6ce2698792810f 0x2940d98b730f29 0x1a3412d429789a6))) (q (q (w 0xa5c3d6425b9052 0x20406b829789a6 0xeae29d850c81af 0x642270c0cd1609) (w 0x326c35580290046 0x9c6698d608b8b 0x1ace02188c48bdf 0x1acc23346d382b6)) (q (w 0x1b2c35080d502b6 0xeae27883aa8d67 0x722365c1c711b5 0x71c3e441c9838e) (w 0x1e0e0e3898a8e03 0x26f23a7c1c70e9d 0x71c4c147c9838e 0x226e0e389da9043)))) (q (q (q (w 0xbaa46dc1c71285 0x71c15f42eb838e 0x24660e38986857f 0x24ea4a1c1c71541) (w 0x71c007493b838e 0x560e38014801f 0x2aa200cc1c70031 0x71c5f34983838e)) (q (w 0x262e0e38bea930f 0x1f924dec1c71795 0x71c3f447e5838e 0x276e0e38bfa8fd3) (w 0x31723edc1c70fb5 0x71c5d84aa1838e 0x1ab60e386ac9553 0x284a48ec1c71239))) (q (q (w 0x71c4c94a13838e 0x2c160e38db29327 0x34a24e4c1c71391 0x73411141c7838e) (w 0x8f43668b591c52 0x351441d86d3077e 0x1acc38285ef19a6 0x38da58ac027084a)) (q (w 0x1b4c1df823d0d9a 0x17bc66987051a8a 0x1ace01384250d66 0x2da2369c23d0c35) (w 0x8d4138818d0242 0x2da611e8e4896b3 0x1c4c7148b590c35 0x194c4628d8f16d2)))))))))) (q (q (q (q (q (w 0x1a7436486a30d56 0xa540854b59986a 0x9c430d87130532 0x1b14355865316b2) (w 0xc4c1e78c35000e 0x17bc08b83ad08ce 0x133c2698cc30d56 0x111405284c909a2)) (q (w 0x194c06b828d004e 0x9c62128c350102 0x35423386b31629 0x30d4040842504e2) (w 0x133c32980d7051a 0x9c626987a50992 0x1be414acb790c35 0xa66382870909de))) (q (q (w 0xc4c71a8e470c85 0x389c0aa829906aa 0x22c64d84e108ce 0x1e4c1388003019a) (w 0xa3461a8081084a 0x133c269865301ae 0x7da138c4c909a2 0x171422284c9099e)) (q (w 0xa340ae8c3514aa 0x3420fbc65301ae 0x7dc1d4857118b2 0x9c40ae8c9b14aa) (w 0x194c06b828d186a 0x2e2444588ce83ef 0x194c5b0877d1202 0x326c5cd80b484e3)))) (q (q (q (w 0x32ec13887928533 0x1adc14c827182ba 0x2e1c37686df0e62 0x128425884e7095a) (w 0x20421281f7088e 0x194c06b828d186a 0x132426884cf09a6 0x1cc413885c483ef)) (q (w 0x2e1c37681ad13de 0x128425884e7095a 0x10940fb84490896 0x35c1468c350102) (w 0x134426784d30ca6 0xa5427040d78992 0x171435581550116 0x6b40fbc6f9004e))) (q (q (w 0x134c1d68daf022a 0x6b626484d1099e 0x230a138c445021d 0x9c40d64295966e) (w 0xa5461a8081084a 0x21a0d6c0d7088a 0x20414a81ad021e 0x132426784d301ae)) (q (w 0x75409a4087888a 0x119c1bb84e8835b 0x2b0c21286ab0112 0xa5413883ad004e) (w 0x133c26480d7088a 0x235c3a54299986a 0x324209874905be 0xd2c03284670706))))) (q (q (q (q (w 0xa541388ac30532 0x11140138087051a 0x35c61a8081084a 0x132426884cf09a6) (w 0x21c66687ac810f 0x21e06b842509a6 0x1f5a138c35508cd 0x1f4c3f787e31516)) (q (w 0x8d44cc42998236 0x15d440f8e270cc2 0x18fc369434b8ade 0x197c15b859086ab) (w 0x2d8c4e5860f0cb6 0x31ec1a480650e4a 0xeb456186df0d56 0x133c61a80a9021e))) (q (q (w 0x333401384af0992 0x22405a43a9884a 0xeb456186bb18f6 0xea40878027186a) (w 0x10942578ccd0696 0x133c04380a50102 0x35c26987ad0992 0x3c3df40878afa)) (q (w 0x35c0438e52821f 0x85c10a8714810f 0x484136879281af 0xea601f834b831e) (w 0xea423380430695 0x24a4274815701ae 0x29461a82a9056e 0x35e06b84e88697)))) (w 0x1be416d804503fe 0x1bb439885c1075a 0x22c157186a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(21,103366240837765),(25,71335072983970160288530573),(34,772461570629884898470771692740506041005511088033025417223),(38,118761685328007),(64,544983389372325929),(67,544990536332386345),(73,7342691439533838475398),(76,1491011),(79,75264118746180303827091656),(81,118209647952019),(94,14295670953),(98,7859209291242790887558),(104,495452588557656105),(107,17614137148686455198734776110776967209),(131,8449581680390569533588),(135,65894058146388948185825332),(136,140200014921878),(137,9298140916629932490885),(138,218259904036963),(139,224307217989731),(149,454917444138770437),(152,10773132750418941878276),(153,10773348923201055662084),(154,10773348927599370608644),(165,810742502202318980),(166,1026915284316102788),(167,1026919682362613892),(168,1026919682631049348),(178,262460819745340580137078677510),(179,10847144907794660253702),(180,10847144912193109417990),(182,631419243840446821342454792354),(189,819750800968704134),(190,75264118741675602070536359),(191,1035923583082487942),(192,1035927981128999046),(193,1035927981531652230),(197,2662693),(214,10773389486384832880644),(216,574474002033391393989526339718),(217,12080308276),(218,1806001728584532012),(222,633898146676441616215547707565),(225,119309293969577),(227,9408979020801499439266),(228,102266259734690),(251,37361040684623858126630092098522500491532384247814),(253,252231819058339855),(273,33853833920188962826453008),(281,11274756136),(288,15089697890763104739346),(294,837769598330101906),(301,1139509670227394612),(312,807167736432570919158875865094),(318,105014636109975),(330,16912310364),(331,558494186174054421),(332,734156016010969188),(336,40136737955848),(343,563009333223710749),(349,37480611392548597035008028),(351,139100905914530),(357,138551150149807),(365,1432213954964668446),(367,105011816611870),(373,1148522920622260386),(383,80273342496835),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(399,11953868506667541897220),(400,11953940561512800755716),(401,11953940565911115702276),(404,70125667467949770584162437),(412,954875284611965060),(413,1026932878649892996),(414,1026937276696404100),(415,586853704731496090487578239174),(421,51427340962585009704555417307342594228870919257256584159235842055),(423,144296839210555928168030771995941166981159),(424,463926292795170823),(425,12027664488512367419398),(426,563003834994483255),(427,12027736550504854511622),(429,9408884439714182586569),(438,1035945575865450695),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(452,544758000333999643855835906182),(454,8707894637619850805385),(457,37782326343122890271416342),(467,68725181661204),(469,1085497268072390852),(470,15053020595190753755202),(472,923326993851793540),(474,119989023840511190087385094),(475,932334193106534532),(477,65289890285390028963119238),(478,986377388634980484),(479,807167736100484485986466005033),(480,119860593524899),(483,563017031214809165),(500,62129655373895),(541,981902380739747986),(580,8892375604550803300525),(583,6107602964),(585,8523368657784919367830),(590,574473094970082798742581878982),(609,16913244372),(611,11275001896),(623,123315119636695131422892098),(624,391847256200241171),(626,311992929754936902669436469278),(633,15436906723),(642,8560320682280187363476),(645,247610980104290664207699984388),(660,131954817769489),(699,7583948848),(700,47834259382294),(701,8560262142083443769477),(706,2292182188181463838263381710028846),(712,13429734148748914294828),(713,13429788193594314162220),(714,307042076661112988414421516332),(718,138554573168781),(722,140204712960173),(723,71637304344289428509073540),(724,1135039063399366828),(725,1080994217999302828),(726,1135039063399170220),(727,1135037413527748780),(732,69826572550223),(734,314470321470415540720478142508),(737,13503584177088541343790),(744,4612194984565687156772),(749,1144046262788341966),(750,1144046262788341934),(751,1080995317645164718),(752,1144046262788145326),(753,1144045712428351662),(769,120411020517526),(807,1017933926738911410),(808,1144052860663316666),(839,140204444623079),(846,1751936540138848260),(847,46734747344916),(848,1769950938648330244),(849,1787965337157812228),(850,140750106255527),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,77380587633858430155210914),(856,15089760920264280948740),(858,3350797),(860,3252501),(863,3252503),(865,3350807),(867,3350811),(869,140200551743650),(870,3252517),(872,3350821),(874,3252519),(875,3285287),(877,3350823),(878,1769972931565568044),(879,14352044320389790793794),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,486444287844851717),(885,3350833),(886,14942340130748496445506),(888,4058747622506346389541),(889,3350845),(890,14462814841979846115358),(892,3350847),(893,68725584339004),(895,3252549),(896,9408978987815210918053),(899,3252551),(901,136903627808918),(902,1148557009375518910),(903,14610298737421724516418),(904,125908377215123),(907,3318097),(908,136904701436071),(909,127008023060627),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(913,900800198816596040),(918,980486596373007170792585642030),(919,954843394345042004),(922,1134987379439861884),(923,1143994578694602878),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(929,77380661380308926490812592),(930,80273342496784),(934,119860593524752),(935,1040435979809554582),(942,555361594152593699966346006912925086269446),(948,7969952816526467080339),(953,995412079304810661),(954,1035908187637710950),(961,623994323909329235074650570885),(966,7969961830873889407109),(971,55529833930793),(972,80273342496798),(979,1148625866756142866285768114191956277628813316),(984,16711999689),(986,1837528577592639554),(988,77380587593325485431103688),(990,7969952817076222886035),(991,810728206269186100),(993,68726255427661),(994,1148557009912176828),(996,633901471333153050184327233708),(998,215421516141055859897210675204),(1000,118211795820679),(1002,141300466098309),(1004,8560320698774741164228),(1005,9408979020801566482594),(1007,3984951614273510252564),(1008,68726255132717),(1010,1148557009375109282),(1012,1148557009375183010),(1014,125906229469331),(1019,486444289657053225),(1026,8389304400),(1033,3726548580653097984041),(1040,76171182117838041390874820),(1045,70126147096801536703266948),(1046,17613609731753707957505723450309787652),(1053,3210102794783983697927),(1058,8412688192242479177875),(1059,16912195600),(1061,1117012568181407864),(1063,1116993323036344440),(1064,972878136772558983),(1065,8560329705973257527465),(1066,9445872508951535780027),(1067,7969957310228274937989),(1068,9408924972109419585698),(1069,9445872513899875238061),(1070,4464503913093844607007),(1072,4686017978109585170463),(1073,120960709206197),(1074,1116972980930379896),(1076,270246767659229204),(1078,544968543952085012),(1084,1080924390957080656),(1101,103915996954786),(1108,1026940575633997924),(1119,17248952534),(1120,508966136889974829),(1122,722987208154421992249087819780),(1124,247610980067397176060280905734),(1131,104465887043734),(1132,563009333223923780),(1133,105015844151461),(1134,3800344561948100444182),(1135,1416241610797576531044503415009550893200752644),(1136,1071984270166614182),(1137,572025879736934462),(1138,140754603065555),(1139,1031423831812767891),(1140,1121515615501860904),(1141,279253966913970198),(1142,3210012722792375951391),(1143,1153061709319864540),(1144,50583374045204),(1145,5704908829),(1146,16711852221),(1147,60480052568134),(1148,140204712886460),(1149,990910679573217461),(1150,141303955308668),(1151,139650057035828),(1152,140204712886453),(1153,972895730502058119),(1154,141295700902008),(1155,1153058408301666473),(1156,77379222268497217418870824),(1157,454910297179234340),(1158,8707894651363880632489),(1159,544965795038658580),(1160,8560329705974398525606),(1161,9335025395928628043977),(1162,1153061709319864508),(1163,972895730502123655),(1164,1139514621721690274),(1165,81919253839900),(1166,102266461036706),(1167,954868135906754644),(1168,900801844728102964),(1169,9445872508951536042172),(1170,1153060608666992819),(1171,1143996227424780340),(1172,262470492037476332793191841836),(1173,824256599686299783),(1174,136903694819497),(1175,1153054008510218409),(1176,7933005284632488460420),(1177,1153060609606779061),(1178,141299526451350),(1179,136905372786901),(1180,1153061707843035311),(1181,9408663734191759048854),(1182,68725181653069),(1183,103366375415956),(1184,8560262140434176327816),(1185,9408663735841026490518),(1186,119310501478486),(1187,119305065381960),(1188,855784546259771542),(1189,140204713124072),(1190,1085495064887853192),(1191,127554691555464),(1192,1153060607592603709),(1193,116010759012502),(1194,141299526549654),(1195,104466155495590),(1196,46733808001044),(1197,125906632220841),(1198,1044934630963486856),(1199,83021986971678),(1200,69521167678161807717236870),(1201,1143997327339405366),(1202,1085478022457639048),(1203,68727664451613),(1204,1017935026519163058),(1205,1031445275242733749),(1206,1157562007659987028),(1207,4464566959640202780692),(1208,118756382793749),(1209,8560320698775009566884),(1210,4611938249146934525981),(1211,373831758179115028),(1212,1139511323186798761),(1213,108307264643142),(1214,140754603188462),(1215,262468981064678267941168398340),(1216,32040334703961209678766121),(1217,1148550412103983266),(1218,7583998029),(1219,633901773896662832675353378978),(1220,959382182504931349),(1221,564566552341255224669725327508),(1222,270246767659229220),(1223,11990861078954968186946),(1224,16644751480),(1225,631425591254555267487008948396),(1226,9335097462319832735940),(1227,626467786025566783427505848452),(1229,279253966913970214),(1230,463926291520200745),(1231,486444291267928132),(1232,1126024165750956215),(1233,3726494533608741871654),(1234,959359089606967336),(1235,69827377856604),(1236,626461136084909589234153734276),(1237,46734747541533),(1238,69827377725500),(1239,8855464076159572877366),(1240,7584055369),(1241,1026924081684324520),(1242,1148555905367113890),(1243,454914145604223049),(1244,563000536660934676),(1245,3394583746320766631956),(1246,140203907186850),(1247,8855464086055177527368),(1248,8412616117598292582454),(1249,563017029805252677),(1250,1026937276696404133),(1251,103366375415972),(1252,1040433780048076967),(1253,62127306489864),(1254,1026930671908069381),(1255,130300517498972),(1256,1031427681043259565),(1257,62127306489924),(1258,445890451728687142),(1259,563009333223923732),(1260,67627213692996),(1261,132503634845858),(1262,68725651431484),(1263,68725181546556),(1264,454910296977907782),(1265,3136252768095167610900),(1266,99517749108884),(1267,13422698577),(1268,9335097462319832473764),(1269,46734747738180),(1270,1134975281523212308),(1271,15053020596840490975298),(1272,100061799948342),(1273,117653986000981),(1274,252231819259592726),(1275,14228119636),(1276,8560320698775009263749),(1277,68725651243059),(1278,4612100382582213353492),(1279,8449599696438547349637),(1280,990909030104334357),(1281,1049447026616762533),(1282,139652339400744),(1283,1126024165952250003),(1284,16712007893),(1285,140754200436967),(1286,16980582632),(1287,1134975281523212341),(1288,16712007895),(1289,981897982156251301),(1290,16712081609),(1291,3136216739298148761629),(1292,4612068855185597153309),(1293,14228103261),(1294,563017031214735452),(1295,118761685950614),(1296,563017031214342189),(1297,17046683735),(1298,2080855),(1299,14362337366),(1300,8818336396986193051784),(1301,2080982),(1302,954810955395948567),(1303,139652204519508),(1304,1044961022799618212),(1305,990910679572709445),(1306,972895731307806868),(1307,59380406312996),(1308,8486403092793753395252),(1309,5192923292768438699446070352977961),(1310,562997787881807901),(1311,9445818464106941358256),(1312,136904768676053),(1313,495452589698629654),(1314,562996688168656916),(1315,1121523316177813670),(1316,170159961016954809447304334504568998232070),(1317,815247201072742524),(1318,77380661380311127124476073),(1319,109413689344135),(1320,99515734925349),(1321,1144046262788087982),(1323,8781695141208258961583),(1324,136904701567177),(1325,103366241173637),(1326,3800484173536549052457),(1327,14429905059),(1328,9371765743541136334889),(1329,563012082741321764),(1330,1040455769877504071),(1331,972894627433259077),(1332,136904701681880),(1333,9445872497403912167572),(1334,77380587354613809895219268),(1335,1040435979809603759),(1336,140200014921894),(1337,9445872513900143747260),(1338,8855473099851636269140),(1339,1044962122310688903),(1340,972894631594852533),(1341,124807187701924),(1342,108307264643080),(1343,508946894630821896),(1344,124806717800596),(1345,118211795779765),(1346,9445881521095975510191),(1347,360328106927792145),(1348,1040432131183132807),(1349,1148550411634647206),(1350,495452589698654246),(1351,1031423832416747653),(1352,1153061709118161007),(1353,131403921899695),(1354,100617462079638),(1355,4685981958109867147281),(1356,60480052568102),(1357,70126220906302428157116551),(1358,117659959222405),(1359,1017928977191755954),(1360,1148550411634221218),(1361,56631627399206),(1362,463926292795432998),(1363,140200014946454),(1364,65894390187793823386845316),(1365,95508275970799701485330437),(1366,1080980464439009321),(1367,62127776063527),(1368,1080989261605773353),(1369,64383048409795006278131837),(1370,562996688168853533),(1371,9445881514498905792678),(1372,1071984270167023814),(1373,7969952822021810364549),(1374,1116992775226073129),(1375,1116992766971650089),(1376,9445881516148173144226),(1377,2150183033198643116711202311913476),(1378,1135007169977704471),(1379,1130533264211607716),(1380,9298185943824139460677),(1381,1148544910854865065),(1382,125355601207437),(1383,8855473082259450224692),(1384,9371972920119111884869),(1385,15301640279),(1386,3726494533608875917317),(1387,508966136420106257),(1388,3726512549656854413353),(1389,990909030103941189),(1390,37783101282014371540017193),(1391,4381532852078317802456612310761513),(1392,9445881521099331387598),(1393,14315051745353585434628),(1394,563009333827960868),(1395,62127306473480),(1396,6936790978778857381956),(1397,1080994217999442085),(1398,140754200223957),(1399,2150190453584585897409895756611588),(1400,140754603188414),(1401,77380587534779238151790760),(1402,954832945628569655),(1403,15053052129185043718210),(1404,508967237811044429),(1405,1130522268155822230),(1406,495452590638030889),(1407,139104932995241),(1408,7584178224),(1409,138003206561942),(1410,9408965508352879984802),(1411,6107603012),(1412,1153060606586691772),(1413,9445872501801958228035),(1414,1080994217999442092),(1415,4501496501875354673202),(1416,1026932878649893029),(1417,463924642386993193),(1419,972895731106570441),(1420,118761685925911),(1421,2066283061725517496327),(1422,1144034165945630846),(1423,17114833086),(1424,130299712094288),(1425,572019281996062790),(1426,4058747601066339524646),(1427,3800281511003158863910),(1428,4501446953482488004629),(1429,76774722469722402436710526),(1430,17114800360),(1431,16912310332),(1432,563012082606972964),(1433,38085074311364760144543774),(1434,14831656977),(1435,8389484636),(1436,68725651243067),(1437,68725651234845),(1438,69827176046639),(1439,66497561474192870334038068),(1440,140204713017532),(1441,1148557009375166637),(1442,6715430063640385814582),(1443,307042983687519092713074475052),(1444,1040450275608510665),(1445,25390246441303524251942918),(1446,118211795820694),(1447,140204713058542),(1448,7181475876),(1449,140204713058494),(1450,77380661380285835001594018),(1451,1148550408413028514),(1453,2066283061726054572070),(1454,1049450876786745509),(1455,68725651152941),(1456,2515298598550835422096582739853378),(1457,56631425687559),(1458,56631627227183),(1459,9408974517205159870566),(1460,3615931166055868063782),(1461,59380540940324),(1462,262473817100029646078455365636),(1463,56631426146377),(1464,103915996545052),(1465,139100503318676),(1466,860218318844739622),(1467,628941852198629024707126280264),(1469,77380661380308928101482672),(1470,59380540940356),(1471,1153061709319864501),(1472,139100503318692),(1473,55531578957860),(1474,91816133935174),(1476,141295700902000),(1477,1153061708514517182),(1478,8781695141208057897161),(1479,9408924972110828986569),(1480,56631627014151),(1481,77380587633793002971570244),(1482,563012082607030332),(1483,563009333827764284),(1484,108312969494662),(1485,252224121671426053),(1486,1148557008368713906),(1487,1040449725718405270),(1488,9408924972109151125670),(1489,7969961796233165856806),(1490,7181475908),(1491,69826370846779),(1492,124801348304932),(1493,138553297944773),(1494,9298140916629932490900),(1495,1062977070912282788),(1497,495452590436966473),(1498,2271899778577775274351287710793772),(1499,9445818460806795624557),(1500,68725651497020),(1501,8892375605650314944687),(1502,1148557009375109293),(1503,981902380337037398),(1504,9408924972110090674344),(1505,140203706310846),(1506,7969961829224622252167),(1507,495452590638293065),(1508,50583642480708),(1510,56631627382820),(1511,3800281511002621902856),(1512,9445881514500650885318),(1513,463926292258414633),(1514,54432000286740),(1515,127008023158985),(1516,72846304000439192561197192),(1517,9150670547930928717944),(1518,68916741670855888258367620),(1519,1044935730206638215),(1520,118761685901447),(1521,17047388244),(1522,17047715964),(1524,1144032512986611838),(1526,1824027675187576898),(1527,1783495278541242434),(1528,1148557009912430780),(1529,906210194089666827543604756526),(1530,563012082606932016),(1531,1148555357826113726),(1532,8389238801),(1534,9298064316948259307644),(1535,12617949347),(1536,116553870352457),(1537,116560313360519),(1538,138000857333908),(1539,6174613521),(1540,8412674663849934520452),(1541,1135007167897313334),(1542,6678284360167790911561),(1543,563012082606972996),(1544,959366236432547868),(1545,120410953269398),(1546,968391031363379333),(1547,1040450275608436886),(1548,574473094970082794893887996036),(1549,70126220951332925597876358),(1550,72544109439018734414512264),(1551,140204713124056),(1552,7969952822025031950483),(1553,9445881522748598829262),(1554,131398552559654),(1555,1144052860663341242),(1556,972895730502393991),(1557,8523368657781697724548),(1558,9445881521099398168751),(1559,9445881522748665798861),(1560,1144046262788169902),(1561,563005485335814217),(1562,67),(1563,118761685925959),(1564,12027664488512367419431),(1565,277331515718200808123054522372),(1566,3800281511003225767943),(1567,56631426162767),(1568,727939875633203098366972854311),(1569,100617260753065),(1570,130300517253180),(1571,9408924972110828871878),(1572,77076031326187203961782310),(1573,1121527164670107874),(1574,1076486768202145926),(1575,1076488417469587590),(1576,17181909207),(1577,117110606307506),(1578,136905372795096),(1579,572019282331623504),(1581,1810512),(1583,454910296508121096),(1584,1044961020786016365),(1585,77380144830940816776732848),(1586,17114800344),(1587,92364413149224),(1588,140754200436965),(1589,9482747982151360766126),(1590,140204511797438),(1591,16980582616),(1592,118761685926071),(1593,8389263389),(1594,11275329576),(1595,68727060635677),(1596,118210252169394),(1597,463918595878494230),(1598,14362673192),(1599,131404995559591),(1600,140204713033918),(1601,17047027752),(1602,972895731106242695),(1603,972895730301067430),(1604,563012082606669841),(1605,7785431311700773118084),(1606,136904567357641),(1607,7859128219301800099880),(1608,118761685434515),(1609,508963389319012425),(1610,7584055313),(1611,9187519006128649724039),(1612,1393940871248812579427992966671942448186441732),(1613,391843957598109715),(1614,563017029335531597),(1615,8486358058452854882472),(1616,140754200355045),(1617,9445881522745243041965),(1618,132504641413286),(1619,136904567349449),(1620,454917444139032612),(1621,1035925232349929606),(1622,454914145604149268),(1623,69827377872958),(1624,1071983720276877513),(1625,990910679573217413),(1626,17181909205),(1627,887312492832915590),(1628,66498779337639292866560134),(1630,1153061708514181295),(1631,972895729294295190),(1632,136905372786904),(1633,19949194611137382822494212),(1634,9150634525732254580777),(1635,140204444623017),(1636,118211795779732),(1637,14430150839),(1638,68725181661252),(1639,1031427680908943508),(1640,1153061709118578919),(1642,140200014823574),(1643,1040432131183288470),(1644,117110136520868),(1645,1040449725517078678),(1646,139102516601013),(1647,16980582615),(1648,972888031773245588),(1649,16980582613),(1650,972894631594926228),(1651,1040450275608510671),(1652,17114800343),(1653,118761685926023),(1654,118761685950599),(1655,16711983305),(1656,140754200363223),(1657,20771479616327491572077834781940203566),(1658,574473397570472581674774593668),(1659,18777597050402363529304283675741339692),(1660,16711753897),(1661,688320656035441644330211852306),(1662,77682818935635852163195028),(1663,1139528917520589001),(1664,2213861519564692922413),(1665,990910679572062229),(1666,549493036112338997),(1667,14832468109),(1668,118761685852295),(1669,4611938249146934468628),(1670,14430150806),(1671,17114833079),(1672,1153060607593439420),(1673,70126220906298579530875015),(1674,138003206561927),(1675,981901280825409620),(1676,4612230984222426505236),(1677,103366643851428),(1678,7969930299079227113605),(1679,8781695141207319584934),(1680,120411020517511),(1681,136904701575337),(1682,118761685573767),(1683,16712081640),(1685,1031427681311695017),(1686,139652338728991),(1687,68724375920657),(1688,2576128490155799620174094440783916),(1689,71335183677961894102401192),(1690,1040457421293019305),(1691,15089819494550180372486),(1692,772471299846329192722094700071144404278735602705764597766),(1693,120411020517574),(1694,69827377405981),(1695,563017029805056045),(1696,136904567357609),(1697,4612100380382988746797),(1698,3210102794784923336711),(1699,13422813256),(1700,17047289928),(1701,15436079206),(1702,633902075796053850299794063534),(1703,18777495625973433720823837405930176548),(1704,125906229543045),(1705,16980582549),(1706,116010624778388),(1707,140754602672239),(1708,139652339056671),(1709,68726724984861),(1710,1121513419298078901),(1711,972895731106496695),(1713,16913186940),(1714,119311306784854),(1715,136903760986196),(1716,1121528263174127700),(1717,563012082607030308),(1718,17047683192),(1719,9335097462319832539309),(1720,70125667490465569496432773),(1721,1031442526463664276),(1722,252559716987521837668862312452),(1723,1067469673342738564),(1724,138003139313814),(1725,9408911452513974599830),(1726,262463237744553761983627837444),(1727,8781695141205171814550),(1728,17114800329),(1729,1071983720276615337),(1730,8412679160296561352741),(1731,792726454156722215),(1732,118211594469399),(1733,138551887888465),(1734,2150158272886700134584118252052486),(1735,21763099804354644795244548),(1736,247607956756593339174915981316),(1737,62129789542448),(1738,463926292661215268),(1739,262470492037476332790507159556),(1740,18777495623495135458572459769307086852),(1741,4058747597767737393174),(1742,118761685704851),(1743,9445872506201615990972),(1744,3726494533608876089364),(1745,20771682440423528494610438377968091180),(1746,1044931881915957381),(1747,1153060608667254963),(1748,118211661512887),(1749,16616688734915021052845882554951286790),(1750,140754603163831),(1751,1783483732394082370),(1752,4612068857384821760029),(1754,15906472077),(1756,17614096571487847391846150224063021060),(1757,990909029500354708),(1758,120960574890117),(1759,1022421581635739802),(1760,963883583378350217),(1762,972894630655205555),(1763,2150187984958800258232302042628102),(1764,4464359790208247709732),(1765,118209782366374),(1766,3800308533151081603113),(1767,4464575966839121977352),(1768,752135226389880885),(1769,118210252169382),(1770,1148555359906414769),(1771,136904701550793),(1772,972895731307405448),(1773,98962288320564),(1774,3394583752918373408805),(1775,55531914371117),(1776,1472713363241877508),(1777,212949263467218831024366600196),(1778,3800484189480675614761),(1779,1319612968828518444),(1780,68726725238869),(1781,486445391383273513),(1782,4612194981816908029993),(1783,69827377856572),(1784,76170370389032406965911748),(1785,815220258809487433),(1786,562982392772861988),(1787,990891432280555548),(1788,1643872141999194156),(1789,17613609726801645310645872814238875652),(1790,8389492827),(1791,68726724976693),(1792,20771378196846996932004104412875571244),(1793,62129789599789),(1794,5704908877),(1796,99516809379901),(1797,67627347927078),(1798,596742111554383391329491157126),(1799,119989097627488584571437060),(1800,56630687752199),(1801,56631426015279),(1802,972894627567829125),(1803,14290539747243178506192709895837499396),(1804,968384432145875092),(1805,7969898772232433369169),(1806,508950742452011053),(1807,6936790978778857381961),(1808,8560329705973257527431),(1809,100617260728470),(1810,252227970163449861),(1811,7181320242),(1814,108902321602596164992292633561186384789508),(1815,2250755003313461444644),(1816,1148550411634647238),(1817,262474119626695511910847709250),(1818,2150183035919168982243682177048642),(1819,14610330271413866733609),(1820,119688268305299409180672066),(1822,144291687802958393858488603419412491452420),(1824,4464494902046164852741),(1825,563000536124137532),(1826,14610298722576975142956),(1829,68726725247027),(1830,37782916774042337309810726),(1832,46732801196053),(1833,16912449623),(1834,1148557008502030390),(1835,140754603188407),(1836,12752183459),(1837,17249050838),(1839,2066274051777483743252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a1d4ca710e79 0x114233804301ae 0x16342c0892902ae 0x30d41a5866309f6) (w 0x36bc35183511676 0x30d426984cf0992 0x2b945288662808b 0x2a4040804481af)) (q (w 0x21c4db87c3015e 0x2c3a022c425088e 0x18ec26f89a70482 0x10942238b3b008a) (w 0x2a40438c350102 0x63e6ef82b8808b 0x1e2c34286930f51 0xd3c54c85b105be))) (q (q (w 0x63c331858d0b02 0x371c276861b0c7e 0xc044808b08ce 0xeb435c86f3016a) (w 0xc7418b831b1b5e 0x133c26884c9199a 0x30d4040842509a6 0x1164788045010e)) (q (w 0x1120c7c03f0325 0x134c3d24045895e 0x1982022c0450483 0x7dc16e84f70522) (w 0x137424884db0df2 0x5540ae8dc70eba 0x30d40018c9b09c2 0x26dc22487c3051a)))) (q (q (q (w 0x10940438045088e 0x39140c941f787de 0x10c11e8279024a 0x1ae46a2815b1076) (w 0x119c0fb80b51986 0x1124223831d0f9a 0xa3461a8081084a 0x197205ac087008a)) (q (w 0x12bc05a41f78c26 0x1b840aa8dc8816b 0x16341aa82dd9c7a 0x30d4351828d09ee) (w 0x1a8c14682dc85bf 0xadc33042dd986a 0xabc27f82dd0c1e 0xabe146883b05be))) (q (q (w 0x1f0c27d8dfd0e1d 0x2bc1578c350d46 0x26dc2238a450152 0x21c21280b50976) (w 0x12ec33142dd808a 0x38b40f88e4c85bf 0xfac1fa82df0212 0x1a8c370815505ba)) (q (w 0xd54092828d186a 0x2bc15784fb09f2 0x111c4db8a450152 0x11405a84bb084a) (w 0x392c6a24109810e 0x2bc15784fb0212 0x29144db84470152 0xa3421280b50976))))) (q (q (q (q (w 0x3822022c087008a 0x12ec5228661014a 0x207c5a881210f02 0x1094022856f0aea) (w 0x23c2022c0870102 0x2be0228081052e 0x9b205ac0a511e1 0x1e9c1384109858a)) (q (w 0x1b92001c003019a 0x9e409283bf03e2 0x20ec1a88467047a 0x1a8c06a8d4502b6) (w 0x36bc37687070006 0xc7414684cf0992 0x26dc223831b186a 0xe0578087084a))) (q (q (w 0x1e4a043c25b104d 0x134c26884b11bee 0xc25080450102 0x11600c87348007) (w 0x3c00c80150ee9 0xe12080028103 0x2cc433181d30261 0xc3c840af8b02)) (q (w 0x1f2461287a28263 0x25944ae899302a6 0x8c43cd807b0abe 0x13d46f987a90d26) (w 0x2bc3d6425b8f5a 0xc7418d8daf0d9a 0x30d4212825b088e 0x2be0018131049e)))) (q (q (q (w 0x1e4a06bc58101ad 0x23c405781319ca2 0x3662057c4d30f5e 0x96e18084e9130a) (w 0x9c609f85530a09 0x43e00c8015021d 0x1a0a001c003098d 0x1884365829785f2)) (q (w 0x4fc66782690586 0x9c2157c8ab0fc6 0x1eb43d08ccd0622 0x96a138c42509a6) (w 0x133c2648447004e 0x9c4157425b884a 0x1e1212dc0a504b6 0x134c09842718162))) (q (q (w 0x2894057800304b6 0x4c08d83a8815f 0x4c600b811d001a 0x2b02057c0af11e1) (w 0x91448e425b85ce 0x2ffc13682670e02 0x1f6c49742af858a 0x3c00c871e85bb)) (q (w 0x2ffc34682dc85bf 0x2d415742dd858a 0x1d9c05888f0816b 0xc05a87930697) (w 0x6aa001c0af09a6 0xc51240af8276 0x2d630982568007 0x11600780150089)))))) (q (q (q (q (q (w 0x140a1a7c0b50cbd 0x12c43b343a98b02 0xe00184d3077f 0xf3e4058d0f0fe5) (w 0xb7a1f7c24b19ad 0xb840e442df802a 0x1246258878a87eb 0x214a26dc5b70be1)) (q (w 0xb1453544dd8c4a 0x138615381c889bf 0x256c2ac891d0355 0x134400144ef827e) (w 0xfd617283f48007 0x360a27bc3191b71 0x17b227ccd3514a6 0x106c2f145058b76))) (q (q (w 0x170605887708afb 0xa2e2c1cf1a01 0x6c429a40038482 0x90652985328363) (w 0x167628a859d0075 0x1e622f7c4d30f55 0x310c44d464389b2 0x1ace4d888228cc3)) (q (w 0x18c2330c2430cc1 0x172c29946b98a96 0x1a4c1188b548d77 0x1b4e00185ee8d8b) (w 0x143a37cc4b10f0d 0x722380c5970aa6 0xf6c19c470993d2 0x34ac53d87088e27)))) (q (q (q (w 0x69c0d582011232 0x1c564ec8a1c8e13 0x349a398c4af136d 0x152c596475d8aba) (w 0x1f3621287308f4f 0x12c413682a90cc5 0x222e27a8cc7137e 0x2cc2478c0f518c9)) (q (w 0x23c4445895b8242 0x22043bb8cc710f6 0x222e36984d10f9a 0x23c603a806f0e69) (w 0x21fc3c484b1136d 0x16b2445c4251116 0x79c1ee86310d36 0x333c54085110a1e))) (q (q (w 0x13a21eec13f0aae 0x331c45584110976 0x21cc3be84d11162 0x2941d3499987ba) (w 0x1b4c44584251332 0xf74052869e9333 0x222c4cc88af0f12 0x1b4c67c86d3084a)) (q (w 0x4266a9810887bb 0x29b2445c54b1419 0x1b4c18b82c50d2e 0x16ac5f8499987ba) (w 0x134c3cd49bf8f8a 0x22ea4ccc99913b3 0x27646ca888b09a2 0x1e8a445caff137e))))) (q (q (q (q (w 0x98c44549e989a6 0x42409b81211332 0x42656986d307ba 0x98e09f894f0e11) (w 0x1d4037830f132d 0x155c09f87ed04c6 0xf74369843d0212 0x1412084c6d319f2)) (q (w 0x2abc0b343dd967a 0x143c01b8d768a0b 0x7b40e447098a22 0x265e0b085209117) (w 0x161c67949998b6e 0x206c3e68814941b 0x294608488270212 0x155c2688b2d1051))) (q (q (w 0xc084882514a2 0xc67c882494a3 0x2782528ca510212 0x1ae44118a390822) (w 0x13444148689198e 0xc4128a51102a 0x18da344c1091036 0x1a242b084870d2e)) (q (w 0x4245288003104a 0x155c4a588fe8d13 0x294400188250d12 0x2e4c22341098212) (w 0x27865578d748d13 0xfb62f983ed0bd9 0x18c251cc3391041 0x3d41574a518aae)))) (q (q (q (w 0x1d4037830e94ab 0x1fb42a982630e02 0xc9c28a4263827e 0x29ec38447018b32) (w 0x121c48347ed999e 0x112c1298500920f 0xfdc1b942538c36 0xc2a280c39f0746)) (q (w 0x8040c14a4f949e 0x2bfe0d581a714d7 0x12a625c84a91251 0x9dc587c1f51665) (w 0x2d566fc8590962b 0x1ea25accb3b1251 0x2e1e4678b7989b2 0x2e4e36986911449))) (q (q (w 0xa0a5d8c41d0c19 0x37c3914bcb81b6 0x134c3d44be781b6 0x2fee058877697d7) (w 0x1f34612c90713b1 0x68a621c6d31726 0x6a262cc1190236 0xe460b988530722)) (q (w 0x1df262ec4e30f35 0x310c5694cbb8162 0x394c3698b9314a2 0x310e0b18d7c9727) (w 0xbf2661c1d30575 0x3336118859f07ea 0x2e4e5c986970da5 0x94e12986390d11))))))) (q (q (q (q (q (q (w 0x94a344c0b10f15 0x94e21284ed062e 0x4245c98a5115a6 0x30945c986b913d2) (w 0x49c46f41099726 0x1dfc650877c8d73 0x2e4e0358a7e91bf 0x1dda612c413150d)) (q (w 0x1b2a669cc6f090e 0x33ce3418cd78b4a 0xc5c48a857f0fed 0x1b2c2ea86809a03) (w 0x1dfc3b58d27857e 0x237a694c645058e 0x237e694876d1a02 0x1dac680c6cb15e1))) (q (q (w 0x34ae3be85a51a53 0x34a269ac06b1395 0x94c6954d29858e 0x2c4669868911be) (w 0x17d457041098212 0x23e426083b90cfe 0x94e32289150f8a 0x1f1666984251355)) (q (w 0x109447c84a10891 0x334e18b844a91bf 0x191445287d31a4d 0x1f5c6804d27858e) (w 0xb1c3188d270a7a 0x237e21288df19a6 0x34a2129c2530c61 0x145c12984251356)))) (q (q (q (w 0x1f1451288df087a 0x2202084c4d10212 0x1f16637848709a2 0x29b246fc2c511fd) (w 0x141c49248ff862e 0x23fc458826d04ce 0x237c31884d11052 0x141e08487c51aa6)) (q (w 0x79407a826d0365 0x94c29e868f137e 0x10f44a58c6f122a 0x94c16281b284a7) (w 0x42634b81090a0e 0x327a129c30109ed 0xa1227bc27f0d4a 0x25443ef45078412))) (q (q (w 0x8242ef463184be 0x1f162cf86ca8d1f 0x340246fc1e10295 0x42436945a58b4a) (w 0x23fe26888d28213 0x171c38687c50c09 0x1ec4ae49259542 0xcbc0a4851092a3)) (q (w 0x284c20d860c92bb 0x143432389db064e 0xa3c11949bf8a1e 0x253c48e81a89427) (w 0x215430e89be929f 0x32024dfc59714e6 0x17542994a6d8baa 0x1ec4e4894e9a4f))))) (q (q (q (q (w 0x34ae17387e89a53 0x29b2120c2410a69 0x29b615f82c70d96 0xfd24dfc551137d) (w 0x54391497992f2 0xafa6b0c019001e 0x276a2e5c6050b96 0x4fc3f64d7590aa)) (q (w 0x7244e48d268fdb 0x265619389949393 0x349e2e385c91639 0x14da6bbc59f0391) (w 0x7226bec5b102a6 0x365630e86491776 0x272a5d7c53b175d 0x16d467b4d9980ca))) (q (q (w 0x36ce091825699ef 0x286050849b0875 0x36d224dc0650325 0x90c6a843e387c6) (w 0x1c062a887009aa3 0x3762481c47f1205 0xc144bf4db588f6 0x142e180850a92ff)) (q (w 0x363a04fc479013d 0xc0c4644d8f986a 0x232634989248607 0x2972492c54d1a51) (w 0xc045614d298512 0xc1e1838e348603 0x28321c8c54d0721 0x15bc2c24a0d8ade)))) (q (q (q (w 0x2b0e34c8ccc8b0b 0x2c9a666c57119ed 0xa2435c4b2782c2 0x33de5a88d4e8d73) (w 0x373264cc97f1931 0x10c1814d4f8512 0x36de15a8db08607 0x2922183c573060d)) (q (w 0x7943364a498ade 0x102c0348d969b73 0x19cc3248d769b87 0x370c1c046498cde) (w 0x1ca42c94d7786fe 0x371e20887849b87 0x1a126e4c2c11365 0x165c2a886050406))) (q (q (w 0x191453989190b9e 0x174c62542038d16 0x20526ecc4f10a7a 0x1dfa6efc7770162) (w 0xf5419c4df38162 0x18941404387870e 0x37de1b1830a87ab 0x47c3f785c70a65)) (q (w 0x3c1874df98236 0x2722703c0150032 0xbac13f86250492 0x83427c49c982e6) (w 0x382603d887a89f3 0x5a2318c1290c61 0x12fc16f41698082 0x29b447c42df897a)))))) (q (q (q (q (q (w 0x38ae01a845e9c53 0x216e322885b11dd 0x38b608e811b0505 0x25ca71ac1770391) (w 0x144a71dc4f10a7e 0x17ca71ec5a30662 0x5420e6c1d5039a 0x36960d18da503ca)) (q (w 0x38fe25e84bf1095 0x3916278814113f1 0x391e187830b10a5 0x1b9227cc4f91b05) (w 0xc226c1c2ab0562 0xcc41e080150032 0x16c1424e49866e 0x393e37e83229c9b))) (q (q (w 0x8dc09481230009 0x43a002c26f0132 0x2da728c4bd097e 0x2de61a869d0d6e) (w 0x1ade05b802504ad 0x397616a81551335 0xfba730c4b51251 0x35458d43ef81b6)) (q (w 0x4a451b8ad881ab 0x2b6e0528ada946f 0x97a58dc6311026 0x1d3a681c8131a06) (w 0x2b43544e6387ea 0x2b62732cd83014e 0x2b456a4e67846e 0x39ae2e9897c9cd3)))) (q (q (q (w 0x39b612f823b1695 0x39be25e843108ad 0x2cca738c0bb0e71 0x1f1417e4e738562) (w 0xbc40e347c59682 0x39d611887c5038f 0xaa45398d290f41 0x39e665e82be9cef)) (q (w 0x39dc56c87a114e6 0x39d43c88d4f059a 0xa2c11b864509a6 0x134c3b349e993d2) (w 0x39de269878e9ceb 0xbc473c49e993d2 0x39ee26987949cf3 0x27a64f481311a56))) (q (q (w 0x27a64f4864519a1 0x32f2695c62704fd 0x104c43a4e7d8d96 0x17ec3424e7f8eb2) (w 0x2d042cf86cb0f8a 0x1f1673b85fb9cf2 0xbba56dcadb0fed 0x2fc273cc1b70376)) (q (w 0x2fc60e386cb0b3e 0x8ca740c4170ead 0xaa43364e838512 0x3a1e18887f69d0b) (w 0x992324c2bf0c91 0x3a2608c811d058a 0x292a489c4831225 0x16ac0db81e50186))))) (q (q (q (q (w 0x3a2e6ab8a429497 0x3a364038a371155 0x2d2c5e385b11901 0x4244368e11014e) (w 0x182227ec4ed09fa 0xf041864e8f8bc6 0x23b6476879c9d23 0x2a940fc8b6f0e59)) (q (w 0x9c5a586a3178e 0x2b6412f808b0472 0xf342bf8b410552 0x4a41a8899d09fe) (w 0x19d4084879709da 0xd463e28a248117 0x1024396c4b509d1 0x1bc63788b6a8f2f))) (q (q (w 0x1db440084fd079d 0x20343f886cb1c52 0xaa432987ff0f66 0x79c2d583c30afe) (w 0x13f63658c80879f 0x13f42d88ab10bd9 0x3a3451b87d31162 0x16ae0f3857f0552)) (q (w 0x13f641487b709f9 0x13f42d886f10bd9 0x1edc4148e29103a 0xf3c2d588231036) (w 0xf3e26881e70afe 0x22c44068b1b1051 0x19ac30f82a909a2 0xd4416283cf11de)))) (q (q (q (w 0x13f620b8748879f 0xba42d5c5d90d09 0x1ecc16f82bf140a 0x29b4040466b88c2) (w 0xf040878b1d0116 0x1b2c2d5408b9152 0x1eea2d5c2c7057e 0x16ac3e987b71cce)) (q (w 0x33da2d5c2a91cae 0xafc30b823903da 0x20a4467812915b2 0x16ac45887ef10d6) (w 0x133c26482a90116 0x12fc33582c509a2 0x22e1a883cf097a 0xb1455e8d0f1051))) (q (q (w 0x13643c942398466 0x8e41628a13079f 0x22e315808b1426 0x8e65098adb0c61) (w 0x188411c8c531051 0x19bc458857f0c3e 0x371a11cc8f90ce6 0x1bfc355831f014e)) (q (w 0x18546d783ad1076 0x2d4427f86e9078a 0x133c09487df0fee 0x134c3d087930992) (w 0x28ac08489150afe 0xc7e2748b0b08c2 0xc7c509828d010d 0x131c11c84a10ca6)))))))) (q (q (q (q (q (q (q (w 0x12fc5258914863f 0x131c11c831f0ca6 0x22c26884611456 0x120c22b408b86a2) (w 0x134c3c785a48473 0x22e2688a230116 0xc7e62984831b89 0x9fa11cc32b0471)) (q (w 0x2ffc3db435182f2 0x18c624181068b57 0x11720dac1b50ded 0x1034396466b8186) (w 0x2b6473688128e5b 0x118472d47c58252 0x245634688c68fef 0x15aa045c7f70115))) (q (q (w 0x484289851509e2 0x17cc0ca83110afe 0xdd410f806b150e 0x28161958dba8fef) (w 0x28de08d8ca50f8d 0x39c242dc85b1a01 0x1adc4364a4b8182 0x2ac605d87368d6f)) (q (w 0xe8a56dc55f0355 0xcac241807b0ab2 0x2c6e05e87929617 0x5c00680130e89) (w 0x2d2e2418ce0963b 0x216a5b7c0cd1c1d 0x1184515878f0d1a 0x15c443c4bff89a6)))) (q (q (q (w 0x8c19148798ade 0x21b2670c38306fe 0x12845ff4cf7814e 0x1d043d4841709d2) (w 0x27a6269868d13d2 0x2c6a5ffc6231329 0x28ac269808b13d2 0x8dc35b408b88c2)) (q (w 0x25e434c892e8d6f 0x15644b94979858a 0xcac6fb839e93d3 0x3914241807b0e22) (w 0x244a58dce3b0232 0xfdc1b9801517fe 0x1ec5858e6f073e 0x255a489c32b0906))) (q (q (w 0x20aa5ffc94f05c2 0x3a243db4d018182 0x106c20e800e9b5f 0x371604480b69b77) (w 0x2b626e3c08b0bdd 0x1fa26fbcda11cca 0x339458847e997e2 0x9b4133862714f2)) (q (w 0x3362588c0c3090a 0x23ec22f86271406 0x30c58882c90cd2 0x371a334ca09090a) (w 0xfec2ef48fb99c6 0x303e18b8c0e97e3 0x72266dc0e319b5 0x19345dd8531037a))))) (q (q (q (q (w 0x2a84340861d0c96 0x6f617386930b8e 0x1d6a26ec4dd1595 0xd7c26e8803043e) (w 0x226446388bd1602 0x38c46b44dd9072 0x13fc094881f1597 0x153429f8803114e)) (q (w 0x21e4208887709ba 0xb9c2b9856f117a 0x20e444c88c71166 0x24e444d82fc89bb) (w 0xb9c26e86931542 0x20e446388b30fba 0x229c0948b509b8f 0x13740de853b1c1f))) (q (q (w 0x20e446388b30fba 0x22f420888789c8b 0x39b60948ca89cb7 0x1f7426e85470379) (w 0x200c4598839118e 0x371c40f44dd9c8a 0x1dc70a44dd89ba 0x231c48a8e569b8f)) (q (w 0x39162408c1e922b 0x149a48ac9151071 0x11cc65f834102a6 0x149e07185730ae2) (w 0x11ec44484af0529 0x137448a88c30a4e 0x1e9226ec8991072 0x15c4290452789b2)))) (q (q (q (w 0xc5c5d248398ae6 0x2ae62e48ab8922b 0x13725d2c57b0611 0x15c428f44dd8a4e) (w 0x25dc22445278ae6 0xbf415389da92ef 0x37ee0aa8dfa9caf 0x1c3c71c84ab016d)) (q (w 0xa6a255cc350d46 0x340422b40fd81fa 0xf4c03f429b88be 0xf4e1e6859080ff) (w 0x5ea2f6c5810bd9 0x3406299853100ba 0x38e608e811f0c51 0x39be2cf82c70ce5))) (q (q (w 0x39c640b81091031 0x3a3604581090e5d 0x5c00680130f9e 0x2df618b8b7c9d27) (w 0x13c429c811b1c69 0x2efc0848d169c6b 0x11b431185389a2f 0x3a5e311846c9d2b)) (q (w 0x3a661fb801506e1 0x14c274dc21f0be1 0x36aa74ec5d306ca 0x131274fc5890b02) (w 0x125622f845b092a 0x3a86718805d1515 0x33926d9c2b31b65 0x189c2364ea38c4e)))))) (q (q (q (q (q (w 0xc2c186846c9d4b 0x20cc08488309d4f 0x1fde20a87f69d53 0x314257cc40d15f1) (w 0xad456e4eab85ea 0x3abe29e85109d5b 0x269a758c4d30f39 0x8346bf4eb3896e)) (q (w 0x1d3e0db81770e9e 0x314275ac24913b5 0x157462a4eb78d36 0x315631e8a0c8abb) (w 0x3ae625b8b3b0cbe 0x31b262ac63f18a9 0x31b617381110c42 0x391a75dc1390341))) (q (q (w 0x5cc0d38bdf00ea 0x47c29a43ef87de 0x1f3c1af8bdf8236 0xe6c6428ba49c8f) (w 0x2e961af871b08fe 0x3af640c808b1ce1 0x1b7262cc23118b1 0xd4c4bf870516d2)) (q (w 0x2dac0e8818c96d3 0x8f436e41d1824a 0x170c5b1872b04ee 0x378a5b4c00316d2) (w 0x9e41398043011e 0xa345938e131b9e 0x46c29c4de382ba 0x165c5d74ebf823e)))) (q (q (q (w 0x3b0e2178e389d83 0x47c08d80130361 0x16042f48ce08363 0x3b0e3228ec28bd3) (w 0x3b1622f84a10cc5 0x3362763c0030f95 0x3b12764c119023a 0xdfa762c31109f6)) (q (w 0xcea61fcc3f068a 0x10d41e0433b99ca 0x19143458a728783 0x4642cb85129d97) (w 0x2cc70b4ecd823e 0x9da70bc2370156 0x1a8c09981631722 0x1f743e086e10d9a))) (q (q (w 0xed605583b48267 0x2e460b1834d0a49 0x2ac767c4290891 0x4642a889729da3) (w 0x342c00d4973823e 0x2cec05381329a17 0x12dc436898d1a86 0x3b4e11b8e69056a)) (q (w 0x342a76ac2b50035 0x4c0068017014a 0x27d60ae89f49a17 0x4243f58a3d0035) (w 0x28f6009800d002e 0x5c0308a7f0e89 0x1fba76bc013001a 0x3b6e6328ed989b2))))) (q (q (q (q (w 0x5c51e873b0902 0x28f63c78013001a 0x28f439784851db5 0x1e3c009800d002e) (w 0xd245a587c6947b 0x355c68587b31486 0x9dc16687eb02ba 0x34c42e808b0e6e)) (q (w 0x9bc3e780e909c6 0x5c006872f046e 0x6a074c28b0026 0x28dc3f189991da6) (w 0x1c842768a5d0f66 0x3400b87c71ae6 0x6a769c28b0026 0x68411887e318ee))) (q (q (w 0x464009800d002e 0xc4422d4c778236 0x3b6e23d842f1dae 0x1d142098c370705) (w 0x3400b8c7700c2 0x1fac23d842f0026 0xb346ab4c379d86 0x30dc38f8d4f15be)) (q (w 0x8dc009800d002e 0x1fac769847b085e 0x1fac685828b1d86 0x3a414582371d86) (w 0x4c00b800d0e5e 0xbec0d040e99db2 0x4646a787b300f6 0x342c7694adf8236)))) (q (q (q (w 0xb5c39b8ec30fd6 0xa2c11b87c715be 0x4c00b800d0e5e 0x1fac76d8c76986f) (w 0x4346a74c779d86 0x31dc38f815d04ee 0x1a4c3f587e31a16 0x3a461b82371d86)) (q (w 0x4c00b800d0e5e 0x1f3a074ced90516 0x21943c780e909a6 0x4c00b800d147a) (w 0x13a42668af681d3 0x350c63bc6e7186f 0x1fac3f18d0b895e 0xb4c39b868d0d26))) (q (q (w 0x1f0456f82cf05ae 0xa2c3c782370fba 0x3451e886501d2 0x342a56fc013002e) (w 0xa2c11b87dd0f82 0x1daa685c2d3059e 0x1cdc57887eb1432 0x1e3c11b82cd05ae)) (q (w 0x28f443280e90516 0x2b7c0098017001a 0x3240638e1895bf 0x2b7c6a782750f66) (w 0x10f41458237049e 0x219407480030e76 0x4c00b800d147a 0x17341b8847495bf))))))) (q (q (q (q (q (q (w 0x3b4e34186850c3e 0x3b4a76cc0b10ed5 0x1a4c16685170192 0x4c00b82d70e6e) (w 0x2c400d4edb801a 0x24bc154886d1dbb 0x3b6c13b815d0f66 0xb3416b87370d26)) (q (w 0xc39d878f046e 0x21941458adf01d2 0x4c00b800d147a 0x1c9c1aa85929db7) (w 0x4bc09986a912fe 0x32a41c283c9025a 0x184276831716fa 0x8c42a981a10e42))) (q (q (w 0x32c067816118b2 0x353c13a899b0f66 0x46c08c85e51db6 0x1e3c11b87dd0f82) (w 0xa2c56f872301d2 0x5c0068a3d10ca 0x3b7422441338026 0x146c4bf8d05091a)) (q (w 0xe0c18c831304a6 0x68420a80611dae 0x1f7408d8119163a 0x266c09987e301d2) (w 0x8dc13a80cf0196 0x1c8c6a787b30f1e 0x28f4432828b15be 0x12360098017001a)))) (q (q (q (w 0x1cdc2d8868d12f9 0x3400b84d91b26 0x2ca4524451b8026 0x147474f8c5506fe) (w 0x1fac2f88ad70a32 0x84c3a284150a36 0x32c0678161091a 0x1f046a782751336)) (q (w 0x1c8c074878f046e 0x28f4432828b15be 0x1f8c0098017001a 0x342c07444158266) (w 0x4cc3f18a3d10ca 0x4c00b878f082a 0x2c7c3f540e9801a 0xb3416b873701d2))) (q (q (w 0x3400b878f082a 0x138c3cc40e98026 0x297c3e781310fde 0x4c00681318e7a) (w 0x138c3c74133802e 0x3a409844158f9e 0x3a6009800d002e 0x29422482a913b9)) (q (w 0x46408e82690b56 0x1f2c3f584af0f6e 0x46407487b719b2 0x3a60748daf023a) (w 0x3a607484d70f1d 0x28c2098c06b0e89 0x26a2246c11f0232 0x5c29c83650782))))) (q (q (q (q (w 0x47c08d8013001a 0x138e59085128783 0x14667468a5f0e75 0x144a28dc0e90ee9) (w 0x1daa28ec34112f6 0x11ec39d45938962 0x4c00680171cee 0x37fc54187b68b57)) (q (w 0xdfc18883151252 0x1cec217846d0682 0xfcc0f985ab1cee 0x37f42f985eb0fc2) (w 0x3400b87210b02 0x10443ee87c10026 0x304413543158fd6 0x12cc4948dff0f6e))) (q (q (w 0x197432d82a9096e 0x1f0408c8013023a 0x11ec23645ab8fba 0xc441bf83410e4f) (w 0x47c08c857f0a26 0x5c006873b085e 0x23042d5497b8026 0x18e4208897b0cba)) (q (w 0x3439d842f1c72 0x1fac18a8013002e 0xfcc72484e28b57 0xf9e08f811907ce) (w 0xf9c2d584cd0f1d 0x1cec2178e390c96 0xc540098017001a 0x7cc2f543e78822)))) (q (q (q (w 0x10441f3897b0be6 0x146a1f3ce77062a 0xfce009800d002e 0x17842d6851d0a71) (w 0x38e432883b90766 0x134439d842f07e6 0x179418a83e70fde 0x4c00680170372)) (q (w 0x6fc08f811b0232 0x1c9a18ac411038a 0x6fc2f283c114a6 0xc5408f81191c7a) (w 0x1fbc268873b085e 0x146c0098017001a 0xf9e009800d002e 0x138e7618e770f9d))) (q (q (w 0x161428ec2d1174d 0x13b42d989990bd6 0x4cc20887c10eea 0x1c843f784d50996) (w 0x5c18a84e307ce 0x16122d5c013001a 0x19ec2f582d105aa 0x266c02081668b0b)) (q (w 0x6146d786d90516 0xd042b68bed0706 0xf0429c85330786 0x16142d885bb0cf2) (w 0x1f0408f811b0c56 0x132c09984110fba 0x145c1f3872109aa 0x10bc2d58e390c72)))))) (q (q (q (q (q (w 0x138c3f784d10e76 0x5c00685e506ea 0x1f9a020c3150026 0x10618a804119c6) (w 0x10602085930f95 0x2362099c28b11d5 0x11d20b3c3130b0e 0x26c218ac687189e)) (q (w 0x31ac31b40418082 0x1f5c2a485350a66 0x6fc08f811b01d2 0xf0615a876a837f) (w 0x1043e38bd70a35 0x5c0068e8d0e76 0x5c00688650026 0x30e428f43e78026))) (q (q (w 0x3b644b744e38a42 0x11fc643873d1b5e 0x153429f871f0e42 0x3a43eb8e4706be) (w 0x3a3439d83e70f96 0x219402087c70236 0xf9e0098017001a 0x14fc71d8ec71c8d)) (q (w 0xf043df451b8232 0x1fac08c82a904da 0x3400b80a507ce 0x284c56e43c18026) (w 0x164e25780d68b0b 0x16143db8cd90f96 0x1c7c28d87210782 0x6e407487d7124a)))) (q (q (q (w 0x1f1c0e28119023a 0x5c00688650082 0x2941f387eb0026 0x3a428d87d68783) (w 0x219402087c70fa6 0x146e0098017001a 0x275a2c2ca130fbd 0x33643e585ab895e)) (q (w 0x249438f85850f6e 0x5c0dc80e90fae 0x464009800d023a 0xf0428d8581038a) (w 0x5c43283e70fd6 0x1043e38013001a 0x47424381be823b 0x1062f280410f8e))) (q (q (w 0x257a08ec4b902cd 0xc34185847509b2 0x8242f0416788c2 0x116a0dcc5350a62) (w 0x11f449641bf88f2 0xf9e07184748783 0x1cf223ec30d0616 0x2bb21f3c28b07ce)) (q (w 0x3c423644b98d22 0x146e186830b08ea 0x188414045858082 0x4b405a46379b5a) (w 0x1cba05aca210566 0x1c7e43286d98006 0x16145df84d30f31 0x1041de83b1076e))))) (q (q (q (q (w 0x152e2a58a088ed7 0x37c23e0c4d10e6d 0x5cc2b647d3890a 0x119a3eec5390a62) (w 0x1f6441048c18c22 0x30422d47d98736 0x2a9c02c8a7091d7 0x2fc39d40598486)) (q (w 0x37c39d49258172 0x2d7422d495f81b6 0x26a6136897b99ca 0x2b62518c9fb04b9) (w 0x2ad446a49fb93f6 0x235251ec109084a 0x99a524c109095e 0x111a332c6210cca))) (q (q (w 0x15845044ab59216 0x2b5c1628b1095af 0x14c1fe4adf827e 0x12f400a85dd01f6) (w 0x1ec41ca838b0732 0x19a43388cb71d46 0x6dc16481e513ca 0x282467e8a030a12)) (q (w 0x2b7c65a86650d2a 0xea44584053890a 0x156c1888509119e 0x189c31a8d5d1352) (w 0x2354242812118a6 0x3572029c8f500a6 0x14a164c4850676 0x14e4148893124e)))) (q (q (q (w 0x13a219dc3430dd9 0x2ae21a1c4090966 0x7946a6438b86ca 0x234a1cac1b703b6) (w 0xe4715405380a6 0xff6195882a8733 0x76c1ca8d270c09 0x1a6c63441db83ca)) (q (w 0x17762cc850c8a13 0x1e2c25b82b5069d 0x199667188d50242 0xbd4142817d1455) (w 0x3a0c5308963196a 0x52c5348665036e 0x93c242880d029e 0x116c2178a2a82fb))) (q (q (w 0x12140be80c10072 0xff61fe810682fb 0x234a332c3d70841 0x38c6ac417d82fa) (w 0x32d4504819b126a 0x1a5615a878a8cd3 0x356212ec0a504ba 0x1584075897b085e)) (q (w 0x158650487af090a 0x234c47aca411455 0xbf412e8904926b 0x6dc0dd81e105de) (w 0x24d42ab819d02a2 0x8dc2b080fb0182 0x93c09086691086 0x234c0be87af090a))))))))) (q (q (q (q (q (q (q (q (w 0x6740cf88f4833b 0x6fa0bec8d302fa 0x5f4029419d885e 0x9240e440539126) (w 0x66c141417d9c46 0x12fc25e862103b6 0xb9456186490cda 0xad417e88d507ea)) (q (w 0x67e11887ef0552 0x243c39b8bc51085 0x14c09089270e22 0xd40528477085e) (w 0x2d320dfc8931ae6 0x210c5e287370122 0x29423b842f121e 0x332c487884283b7))) (q (q (w 0x48444980a5124e 0xe14440425d80a6 0x22043b2841300c2 0xe45f4831101f6) (w 0x974217847b08b6 0x2caa0dfc893037e 0xd422d425d81ca 0x11ec5f480390ac3)) (q (w 0x2f3445d4669885e 0x2f74188849311eb 0x93c493847b1506 0x22c42178121029e) (w 0x19a644981bf0cd2 0x19a401a80391991 0x38645ee46699126 0xe45f48039085e)))) (q (q (q (w 0xdac558493588f6 0x23d24bdc42f08e2 0x6fc45883110242 0x23d422a897a91eb) (w 0x6fc33489350072 0x6fe01c8be91126 0x249a22ac42f0ac1 0x48422a845b03b6)) (q (w 0x224c02981bf085e 0x115c25089b083b7 0x97a22ac8cf085e 0x48449380a50d2a) (w 0x224c0df842f08b6 0x210c12e819e8ac3 0x1a64493825f121e 0x19a401a80a50242))) (q (q (w 0x116c3c5889300a6 0x1154217856111aa 0x224c0df81db1102 0x20a20cfc89308f6) (w 0x210a0edc28b1506 0x6fc0cf81db1996 0x3082029c0531126 0xab46fd419f8866)) (q (w 0x13a41f58418837f 0x14c51288a283b7 0x97658a827480a7 0x106638784ab1771) (w 0x3aba22ac3c50645 0xcb447544ab89e2 0xd404a830a8ac3 0x12bc49e84e8812b))))) (q (q (q (q (w 0x1a565f686e48cd3 0x1312475c5a11761 0x3a47ac3af0772 0x116249acaa906b2) (w 0x10f425084b71236 0x38406e87be92f7 0x121460f88269407 0x29047228e709483)) (q (w 0x337c4134a41904e 0x2aa63838bee94c3 0x20a453084d11031 0x12046914a419482) (w 0x1d3c5298d7e94c3 0x26145f7446988d2 0x2ac603283568e9f 0x20a255cc06b1b9d))) (q (q (w 0x2c8c40e4ac3879e 0x17ca56fc34106be 0x8f46fd4aed89fa 0x173c47589b4847b) (w 0x276c3a1860b021e 0x19363db864d0c96 0x2092588ceb505f9 0x6cc40c4b1599d2)) (q (w 0x18ba58acb15163b 0x2b0a317c69b0a9e 0x1a6c5054b15962a 0x2ca620885ea9643) (w 0x17ca271caa909c5 0xc58a421d843a 0x206c1a088f69553 0x18342d88599067e)))) (q (q (q (w 0x2f0440e843d147e 0x10740c28aa91032 0x2f4c6f18b68867f 0x7440958afd0a46) (w 0xcfc2a8881b09da 0x179440f88110786 0x11fc1ba862b157a 0x2f0440e880f02ba)) (q (w 0x61455488191052 0xd045e8412b962a 0x57457e8aa30b62 0x34ec1a080d0867f) (w 0x1d0c302810f0b62 0xcfc40d85510b36 0x6145e0881d101e 0x1edc5548819137a))) (q (q (w 0xcfc11789bc867f 0x1c0440d433f8f6e 0x6342d881211532 0xcfc09582131306) (w 0x11fc5e0881d02ba 0x206441481850f6e 0x203c3158abd1552 0x2ae43a4412b962a)) (q (w 0x1edc1098aa1103a 0x201459f433f962a 0xf5c3a48c25062e 0x123a380c5e507fe) (w 0x1b2436f869d0112 0x204418c8379118a 0xde61a2815d103e 0x1c3c5cd80890d45)))))) (q (q (q (q (q (w 0xd141bc8b070896 0x366c2928b910c2a 0x171c40e815d0a42 0x206c2cc86090b62) (w 0xde61e1881f1022 0x123e30685c70ad1 0x260e18b8c250e91 0x2af419f870106f2)) (q (w 0x4ac40a8b150c56 0x20521bcc829101e 0x14ec30247019306 0x362413c49838b8e) (w 0x1824166864b1d32 0x2a8e342867f11ca 0x43c06483411825 0x16c42e68d9b0a4a))) (q (q (w 0x260c40e815d1546 0x1c0440d49838b36 0xcfc1bc89bd1306 0x203c55e812b102a) (w 0x20a458a862b0f6e 0x18da095caa91032 0x20a409582e701c6 0x318a095caa91032)) (q (w 0xafc6ba433f883a 0x24423743798452 0x30ac04d86288c6f 0x10bc31b8459092e) (w 0x16641d5463789e2 0x2c31b47019c92 0x34ec69083708c6f 0x2a8e69787489307)))) (q (q (q (w 0x1c9a554c4d70759 0x5044f44727885e 0x2cae1ff84e89573 0x334259fc47f18e1) (w 0x3a841b74b5d8d26 0xf5c2624b699c62 0x10a46fd8276898b 0x12845954b918c32)) (q (w 0xfe41fb8bd0974f 0x2d8e5b18c3c9763 0x2f4634c82bf137d 0x17de33885f70cdd) (w 0xc021bcc69906f1 0x376c2744c11804e 0x16c46588ace983f 0x1d2420b8c1e959f))) (q (q (w 0x1a346794c1f902e 0x1edc61cc6451843 0x9ec23a4c3d9586 0xd0428f4c4f8c4e) (w 0x108c30a846d18c7 0x14fc104853498d3 0x176c2f0835f09e2 0x321e038839c98d7)) (q (w 0x322a654cb99073d 0x32543a44c8b80ee 0x3af42178c1e99b3 0x307e3298a41104a) (w 0x3af460f8b17021d 0x33ce3298a41104a 0xd7c56f8c231051 0x209475e8d3b15bf))))) (q (q (q (q (w 0x30f440d86531482 0x33ce67983b90bca 0x179461e8adf1035 0x29044128ebd075e) (w 0x307c2364adf8ca6 0x194c52088251d7a 0x20a256fccf315be 0x2b7c3468c1f89b2)) (q (w 0x209475e847f0f26 0x307a56fc6531482 0x206c47b85b1169e 0xd0456f8823187a) (w 0x209475e835f103a 0x23de3c986531482 0x10dc1ed8c8b0739 0x1edc69d846d021e))) (q (q (w 0x20945d38ebd11ee 0x3af423f86531482 0x1ab43298a41104a 0x2d3c5a9820d0f6e) (w 0x2b7c411868b0c8a 0x2d3a087c3cf1052 0x43c56183db8b9a 0x112a087cadf1046)) (q (w 0x1ab609a8319004a 0xe2a47bc31313d5 0x10c1ab438b8a76 0x205a4f5c37f070a) (w 0x13a42588d2508f6 0x290608788150826 0x209c4818d2f1029 0x15602a87491482)))) (q (q (q (w 0x1e4c02a84d31031 0x34bc41340558ede 0x105c4114a419d7a 0x205425b896509d2) (w 0x118475e8a41104e 0x287c0634a41962a 0x2400880e101f6 0x290440c40c780de)) (q (w 0x1dbc02a806f018e 0x12c460340c78e92 0x11ec23f8817102a 0x1d240638a411032) (w 0x15603780550ede 0x181c30686930bc5 0x178e34c85fa818f 0xa0a2fdc36b08e1))) (q (q (w 0x21a520c24b01ca 0x30455d408789b2 0x2a8e551876e9577 0x104441183db183d) (w 0x32cc2508e5109d2 0x11ec2178aa3104e 0x3322551c7931406 0x3045518815065a)) (q (w 0x140a551cd0d1406 0x24c24f4adf83a6 0x192c570409388ae 0x2e2e3498b8a983f) (w 0x216a617c68b185d 0x359422c468b8d16 0x332610685e0987b 0x33ce343862104fd))))))) (q (q (q (q (q (q (w 0x11fc38d835f1951 0x183c5b18e9e9953 0x21b4053865f0cc6 0x33f615a828b046e) (w 0xdba019c03307c9 0xd8c7104bf797ee 0x10e621c89689a17 0x51428781e7138d)) (q (w 0x295c106828692d3 0xa7449f4d2382ee 0xa7404e88d6853b 0x24446b4097812e) (w 0x18a415182a5127e 0x25e12184f1012e 0x13c40bb89690391 0xa0a04ec097002e))) (q (q (w 0xa7604e82430122 0x51428781e704d5 0xa8c54981c88547 0x25c04e8533053a) (w 0x25e12184f1002e 0x5244ae8709151d 0x6e40bc83b6813b 0x13c404e8a4f0a6a)) (q (w 0x2a7a0dcc0970486 0xee413581c90876 0x143c1b787090b36 0xa76004814912ba) (w 0x36542fb87130a19 0x348c2f089190b2e 0x14d4299805b06d2 0x35bc1218d0b02f2)))) (q (q (q (w 0x3b043f1436989e2 0x14322fbc1190082 0x6e41b485970612 0x90c27885f7013a) (w 0x1f0439d41b9812e 0x25c527853502f2 0x2762788243013a 0x27604e84150fdd)) (q (w 0x7221b4c5f70fd5 0xa8c13585ad0582 0x14442878709066a 0xc2c0a4895d053a) (w 0x14c452b811b02f2 0x25c12184f10a66 0x28448c84e0853b 0x2e7432285d505d6))) (q (q (w 0x90c2788d6f0372 0x342c19c40a1853a 0x208428781491732 0x18a421d83b30b5a) (w 0x25c12184f1136a 0x28614e85c70142 0xdc3848d0b0611 0x13c40a282a30a22)) (q (w 0x2720dcc0970486 0xdba050c1b90142 0x14d402d830b12ba 0x2840bb85d71a46) (w 0xa7404b824309e2 0x1f8c2e3809c8143 0x27614e80a10082 0x1043f189730361))))) (q (q (q (q (w 0x39242ee80148143 0xa1c15286290862 0x90c297836f00b6 0x13c45dd84890392) (w 0x6c62e4809d0142 0xa7628889f90611 0x2e642cb8ab30e69 0xc342e3843d00a6)) (q (w 0x14d40bc829d0292 0x13c412180970362 0x2e64286809d0142 0x6c429a8179053a) (w 0x274050809709e2 0xc2c0a4829c8363 0x13c4299853102f2 0xa9604e80a1012e))) (q (q (w 0x5241d9c76b0e71 0x11442884415853a 0xbac31481450546 0x348c1438a530cfa) (w 0x10540bc853500b6 0x28404b824309e2 0xe6a143c2a5013a 0xc2c28685f90906)) (q (w 0x6c4685895d0656 0x27405082a5050e 0x2a0a04ec09709e2 0x27404b829d1732) (w 0x309c43140a189e2 0x1043f185f71516 0x18a4050811b038a 0x13c4121809d085e)))) (q (q (q (w 0x6c61b58e208143 0x3c16085c90b59 0x2e6419a826b0a1e 0xde2788309006e) (w 0xec439c81671a4d 0xdc28881490b0a 0x5dc0dc81c90c9e 0x90c29a853117be)) (q (w 0x2740d880a1012e 0x199c2d6403789e2 0x72431481770d76 0x9ac007864f086a) (w 0x14442878709066a 0x90c0dc830b0292 0x13c40d880a1012e 0x27401b836506be))) (q (q (w 0x4642468cf4812f 0xdc1af8097001a 0x13c404e81b10142 0x25e02087e2806f) (w 0x2760a483350a25 0x90c6a88bcb149d 0xdc29d80970a5a 0x59e06488c08143)) (q (w 0x226c0dcca931c69 0x90c49f89e5057a 0x28401b853b012e 0x19441dc85e0838b) (w 0xa1e25f867084d7 0xa761fa889b13a1 0x25c12183511526 0x5e429c80370a76)))))) (q (q (q (q (q (w 0xa72151c0a109e2 0x14ec04b88d7152a 0xb0c0dc42a5806e 0xecc52d82bd1136) (w 0x71415182a50122 0xdc29d80970486 0x4243fe40378142 0x392428640918ff6)) (q (w 0x228450c877a8143 0x1dda0dcc8831032 0x21bc43f81c59432 0x209400188188547) (w 0x169c25542a5902e 0x14f42788e490142 0x2ec06083b68583 0xd4612488da866b))) (q (q (w 0xe7a20ac4831b8d 0xc2c18483b30a8a 0xeac3b98ec088a3 0x91c3b544898b2e) (w 0x1236136814904ce 0x1f1c3d9813118bd 0x3afc5c785470682 0x1f5c14c8df90b8e)) (q (w 0x3400b867501d2 0x1043f1811f0026 0x263476a87ea8263 0x1ecc39d81291d86) (w 0x37e4145854710ba 0x3b243eb82990f6e 0xb3433a891f01d2 0x1f8c009800d002e)))) (q (q (q (w 0x1b2c3dd878f0082 0xc3e744e185ce 0x4c636584e10262 0x4642cb85510a1d) (w 0x47e02087e3023e 0x25a020c0410531 0x25cc04b42999d9a 0x14b651b809689c3)) (q (w 0x25a03fc1d900fd 0x38c4af41d998b2 0x25608c80948b0b 0x25e22d3c2e51291) (w 0x156458d45dd9d12 0xcfe2a8833e8bef 0x26fa14ec2e50539 0x1a6432445f98d32))) (q (q (w 0x193e1448e5c8c93 0x2e922fbc5f71225 0x30c16446518236 0x199e18b8ab48593) (w 0x385a002c2890009 0xc145c8467d986a 0x1c4e0c287f6860b 0x111c2248b371821)) (q (w 0x14cc1008d008e73 0xbac4ab42018c0e 0x1dce09886848c0f 0x186a3c7c00f0765) (w 0x197a3e0ce271c66 0x357c39e47e3895e 0x197a3f5c30b061a 0x38123fbc63d0916))))) (q (q (q (q (w 0xfd413f485d8812 0x236e31d8a1c9183 0x1d52489cb5b0319 0x25263bd89199a5e) (w 0x154c3f6495790e2 0x34bc20887570ebe 0x1cfa3f6c4e9181a 0x33aa3f6c7ed180e)) (q (w 0x1ddc391869f0846 0x30c05f80a50fda 0x3d400189570172 0xa4c14882748d3f) (w 0x13c429f89108527 0x244605f826c8fdb 0x1a642cb8ac714e5 0x4fc1c3820092af))) (q (q (w 0x2ebc27885310292 0x221a100c53b0756 0x23721c3c1090116 0x11fc60b43ab82ba) (w 0xe442348dc08a63 0x214c48e894f07f6 0x189412488e10c6a 0x1e221c8c173165a)) (q (w 0x92c08848538162 0x12c43c448e181b6 0x257e05289ec92bb 0x31924b4c07717f9) (w 0x105c3b1497381e2 0x2634732890e92f3 0x1a4c5bd49bf8516 0x38406e873493a3)))) (q (q (q (w 0xb243138c0893cb 0x25a2164cdd714d2 0x30c07d8b4b0f7a 0xbc026807c8f7b) (w 0x3ec72988a11506 0x3ea4b4c7bd0186 0x25a4061876911e2 0x362c27447698f7a)) (q (w 0x2794250832d0f7b 0x394c45088631506 0xb46aa47698ed2 0x358a478c0c31576) (w 0x293a3b4c76908f6 0x25a612180bf0172 0x11fc05c89170e69 0x2fc72988a113ca))) (q (q (w 0x9b409e89e493db 0x394c45089ed1c32 0x6ac2ff8b8c9433 0x17fe2af8aff0af6) (w 0x25e6466897909d1 0x157c2ff835f15fd 0x25e42588b708bff 0x279409e8a810bfe)) (q (w 0x11fc70c80e301c2 0x1da44488e531142 0x17fe4f68a1900f6 0x17fc6c588f30f11) (w 0x23522ffc7691122 0x13643d649ed98ca 0x109c21482529433 0xa0a51bc44d0892)))))))) (q (q (q (q (q (q (q (w 0xb439a4a4f8486 0x11bc02684371aaa 0x12046328be4805b 0x234452bce531142) (w 0x228401680fa94e7 0x108c237402d9ca6 0x224472988a112be 0x2a3a016c02d0ed2)) (q (w 0xe0c56483411d4a 0x21fc6c5806b184a 0x17fc4058e531142 0x257e3b488910ec6) (w 0x187c13382f1052d 0x22e254fc46d1d4a 0x2a7c1a0835f0756 0x3ac420828d12be))) (q (q (w 0xb406480e313ca 0x17fc4058e531142 0x11fc3de402d94e6 0x12c472988a1005a) (w 0x2f943b488910f12 0x57454588b8805b 0x3c463645ff82a6 0x25cc088476998ca)) (q (w 0x257e1638ca28f7b 0x113466983d112fd 0x1b0c67d4973862e 0x109c21483ad1a62) (w 0x5cc5ff46c38c32 0xfd448e8eba93cb 0x13345544ab385c2 0x2ad663f86869553)))) (q (q (q (w 0x2aee34687b710b5 0x128435987b70bc5 0x1ace08788151576 0x1d2255dc62b1629) (w 0x16045768ac7843e 0x43c5c9881495db 0x205440b83170e92 0x209c75e810f1546)) (q (w 0x2bb655d882515da 0xea2571c6df15c5 0x5642904aff8622 0x37f457b45b78b6e) (w 0x12bc50e4b158b02 0x37f44948ae30c7e 0x135c4944ae38b02 0x1efc20e83289637))) (q (q (w 0x10dc6458361126a 0x1edc23784730c06 0x177c4da86868653 0xeb42c88de88bbf) (w 0x4ec1f747bf8e52 0xfbe2a089c90a82 0x26824e4c53b0379 0x1a1a4d0c1c9136a)) (q (w 0x4aa297c4750a5e 0xca2095c6750d26 0xfac1d643298abe 0x7bc0f9852496b7) (w 0x1364095882896e3 0x21a5bdcc951046 0x188455a408784de 0x36a40888cd508ea))))) (q (q (q (q (w 0x36b255ac2e701c6 0x20a42af86930c9a 0x136441187f1102a 0x32545bd83ff0826) (w 0x1d2404384af09d2 0x134c40c8aa3102e 0x19366d48b3e810f 0x2ada043c0870f25)) (q (w 0x4ac561479385ce 0x33ea095c7f1102e 0x231255bc6190852 0x1b34351815b00ca) (w 0x2aec55e880f1022 0xd5c6bb48c5810e 0x8fc46280010632 0x19e433b8ab70f82))) (q (q (w 0x1afc3838b610b66 0x1d3c26c84d5095e 0x1044265885d09d2 0x2bb44078811103e) (w 0x4ac41188170006 0x209404387f1157a 0xf1c34a40019576 0x18ec4d3858905aa)) (q (w 0x209c657851d095e 0x440a810f159e 0x205c4078811103e 0x208c576881b054a) (w 0x2aec04387f10256 0xa4463b8b328003 0xc840c581ac86af 0x64c0c68bc90042)))) (q (q (q (w 0xb4c0aa857709ca 0x196c0eb8357042e 0x203c408881f0cbe 0x21c55e800315da) (w 0x209c2578abb104a 0x38da0c5c815021e 0x9c2bb83210dfe 0x18fc22484470e72)) (q (w 0x1fc21abc6110c7a 0xa40ca43c7958e 0x13f42f845778046 0x20721e3c823078e) (w 0x203c0a9815d0fda 0x179c0c744fd810e 0x111c01383c70a16 0x9e430c823f0892))) (q (q (w 0xd5c32d818b04e6 0x21c55e880f103e 0x43c41384af1576 0x2bb440d881509fa) (w 0x209c33487f11046 0x2012087c815021e 0x162410e418b8822 0x1acc0c58826843b)) (q (w 0xa940008829021e 0x2aec40b812b1046 0x45518b1c8003 0x43e2658a0c8003) (w 0x2064000847f0651 0x301c3a4412b8366 0x2a8c40b876f0962 0x4ac40a81b31032)))))) (q (q (q (q (q (w 0x1d409c8e0c8257 0x26f40db812b1406 0x21c3db80550462 0x20641e788290002) (w 0x336441140018366 0x205c3b784b10002 0x60d988191546 0x68c0d5804f0305)) (q (w 0x8b42a9813b00ab 0x4ae1dc8c1e810f 0x6ce12380b904cd 0xb141bc89b313b5) (w 0x248c57942a58462 0xbf43ed8a2a8653 0x1f3c1628699054a 0x3cc56d869e86af))) (q (q (w 0x28ac365813704da 0xb425b82310f9e 0x2f4441877b06ae 0xf1c3ae889e878f) (w 0x1b1445143c7925e 0x1f3c178879f09b2 0x18121e3c8bf078e 0xaa444d85cf188a)) (q (w 0xfdc5df43cf8d26 0x1564486839f07b2 0x244a27ec32b1616 0x14ec68045e782aa) (w 0x144a34ac5c709e2 0x226c000469f8b32 0xd5e1ab80008d67 0x270a35fc2c50001)))) (q (q (q (w 0x192c34143cb8796 0x1d3e26a8a368e93 0x1dbe1bf8a650be1 0x5cc13f83ef09f1) (w 0x13e607085fa87df 0x1d9a11ec23f0479 0x1ede3c5823f89b2 0x1f6e4678a151101)) (q (w 0x1fc63d48a150f35 0x18ac4a3848713b1 0x13643f8480f98ca 0x36823edc80f0fb6) (w 0xf4c22647f1846e 0x20461038182901f 0x15f6306857d0c09 0x16fc0b08b2703fd))) (q (q (w 0x223216ac2d503f6 0x2ce240ac08b0212 0x7d46614817855a 0x9d414989ab1033) (w 0x11b4064842304ee 0x206240dc23708e6 0x206613b82750526 0x27ec40ecb4b100d)) (q (w 0xd845258d731156 0x207e217847f08e2 0xec0d081dd1a0d 0xd3c13b812102a6) (w 0x27ec40341dd846e 0x22ac1968dbd03ba 0x3740708d730766 0x207c06480ef01d6))))) (q (q (q (q (w 0x23341458785096e 0x207e1e68c3a83bb 0x350c1a7866309f6 0x27f430880b3088e) (w 0x8dc14584af0fc6 0x20965f5889c9047 0x21ec411888d03ba 0x7763ed88cb119a)) (q (w 0x128432c8e8708bd 0xa427d8c3a9047 0x209e48789d7089a 0x23340ee82b50f09) (w 0xd7c64383b283bb 0x206a414c47f0e36 0x206e23f88bd06be 0x4cc13b81f51885))) (q (q (w 0x22d458c82370516 0x108c21480291036 0x12c415589ab089a 0x243c43681d30f0a) (w 0x194c42f88bd04e2 0xa2c40a889d08fe 0x292c3c683b284e3 0x1e3623f80e101ba)) (q (w 0x22ac188899d1039 0x22d423f8d73146a 0x292a40dc78d173e 0x22343c6881b122e) (w 0x205444e847f04e2 0x21ec3ed88cb03ba 0x9c665b8a3483bb 0x1e3605c80dd1c31)))) (q (q (q (w 0x233a40ac47f1a11 0xbc410484d90d02 0x30140d082f91136 0xecc05f813d04da) (w 0x1ea404b878d102a 0x77443d8e090002 0x20541d9481b904a 0x346c09e878d103b)) (q (w 0x25c40d82f7123a 0x20940ee800110f6 0x217e26c88ce9037 0xeac589810d13a9) (w 0xd041af88b502ba 0xeae403828d153e 0x405f80b91039 0x11fc465885f0756))) (q (q (w 0x2bac13643ab8002 0x20761628b411202 0xeaa45ec6e71551 0x77441287a91036) (w 0x217a0eec87b0fb6 0x134c44e43ab8222 0x2cfc31383aa9037 0x20f443d881b01c6)) (q (w 0xe720eec7a903ba 0x13da1d5c05d009e 0x8bc47544f79622 0x20962a28e469037) (w 0xb944ed85a11d1d 0x16861d782e107ea 0x182c30485990ad1 0x22fe26c888090bf))))))) (q (q (q (q (q (w 0x231617e879b05ce 0x21fc489cddf1371 0x231415482c70586 0x23163bb84b1045e) (w 0x244e3bb84b11225 0x2f9c0758a8f0ad1 0x220408883cf0cc2 0x90c17b879b09b2)) (q (w 0x1ddc25887c71226 0x71c45f43cf8552 0x1f1c1e7887f0f36 0x13de49784f6879f) (w 0x1f1c46283f5079e 0x38c4ec8870879f 0x244e3498d488ad3 0x1f1e3e38e63118a))) (q (q (w 0xf3a462c2b51371 0x1f6c2b487c71226 0xb9c5c543cf83ba 0x332c26988708ad3) (w 0xf3e1e7886f0f36 0xeb23e3c9870001 0x1c6c0bf4913899a 0x50e0a18910930f)) (q (w 0x50c6ce8c291d4d 0x297c54a817d1136 0x28aa4e1c0e308fe 0x44e189d58cea) (w 0x157c4a849c3879e 0x261e4c387ea92a3 0xbf44978aa11955 0x285608d8b569407)))) (q (q (q (w 0x1cac371858f0db9 0x148429183f10b86 0x197c59d860f0c7a 0x1e2c45d84b70cc6) (w 0x2854463886b11aa 0x226c1fa81ed14de 0xaa412181530236 0x1fbc46043f18586)) (q (w 0x90c16183f114e2 0x9bc52d896287e3 0x261a2c7ca4f0486 0xb94137847f1852) (w 0xfd44a881430fde 0x14c4e345c38fde 0x228c2e18aca8e57 0xfc42c7872b0006))) (q (q (w 0x280a2c7c1dd079e 0x1a4c02c8a711cb2 0x270c1f8858f05ce 0x166000824303ba) (w 0x107447585450b41 0x33746cf43f185ce 0xbf40a6859f07e2 0x2e041528a5b0bf2)) (q (w 0x36bc34c85dd058a 0x774000824300b2 0x120c22d4059879e 0x53e0a780350072) (w 0x5fc22d80f10505 0x20c004832d0062 0xb942a2814f03d6 0xb844ed83f507e2))))) (q (q (q (w 0x2efa018c6210c3e 0xc4306841b1996 0x276c1f882e517a2 0x22c336864705c2) (w 0x367c34c83f50b3e 0x167c17089db07e2 0x164127869907ea 0x2792018c1dd079e)) (q (w 0xc42af857d00f6 0xf3c1fa89db0b3e 0xb9417081dd0d32 0x3400985188063) (w 0xafc0184083802e 0x225a018c2e50106 0x8a417e4083870e 0xf3c3268a2a829f))) (q (w 0x1a442f040318062 0xcc42d642298d36 0x14f427884ab0a1e 0x1a4465042e18296) (w 0xcc426888428663 0xcc424088328663 0x393464b433194d2 0x38782f2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,8120885333),(2,17614035657403322253988199937570127876),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(21,103366240837765),(22,16912916604),(24,9372085500763611988040),(25,4787215711312213236697871265726632),(27,127008962437301),(32,89618654216292),(34,1135026966690889852),(38,118761685328007),(41,139649050722388),(42,70126183859674299409703076),(44,824225259779063860),(63,1207024624592855044),(64,1035947774888738918),(65,1139537163924217958),(67,72846267165479696074121385),(69,139102516093015),(72,1139528367697362984),(73,41542837540674451456251830144590848134),(74,896314743211597958),(75,1966243),(76,1491011),(78,8707894651364148945029),(79,9187514494833447780552),(80,71335183677961896652873934),(81,118209647952019),(87,8560320671284534255752),(90,4612194980714376503341),(91,3099179116718851145732),(94,14295670953),(98,7859209291242790887558),(99,596758434119235748101247860910),(104,495452588557656105),(106,3209985700644520271879),(107,6678387956154769383516),(116,1335399),(126,36874525164759746403885085),(131,8449581680390569533588),(132,16979255381),(135,314474553079804642889212313646),(136,140200014921878),(137,9298140916629932490885),(138,218259904036963),(139,224307217989731),(142,563012081533165641),(143,139103590490275),(149,1153061708447400155),(152,140200551743609),(153,544969643463712790),(154,10773348927599370608644),(161,103366241132677),(165,810742502202318980),(166,1026915284316102788),(167,1153054008510218415),(168,1026919682631049348),(178,262460819745340580137078677510),(179,83021383000134),(180,10847144912193109417993),(182,631419243840446821342454792354),(189,819750800968704134),(190,824254400864469142),(191,1035923583082487942),(192,1035927981128999046),(193,1035927981531652230),(197,68727060734025),(199,2066251531580122259463),(206,1121514519011033236),(207,972894630655205523),(214,10773389486384832880644),(216,8560329705974398378119),(217,12617949331),(218,1436706559140151340),(220,76170222797047268515446834),(222,9408924972660920082594),(223,170158797070203461017491916287379673071620),(225,119309293969577),(226,60450903049595440626835506),(227,1148557009375174818),(228,102266259734690),(230,62127776047141),(232,3800484173535877865510),(236,15570641059),(237,12396716471273719922704),(238,16107044936),(251,68726724984883),(253,252231819058339855),(256,596759038729724023150413791413),(257,77078356138427324688670882),(270,563012081197359145),(273,33853833920188962826453008),(276,1157562009472581806),(281,11274756136),(284,1031445275242807497),(286,262463237633895815541051154436),(287,1040412),(288,76775645027646455489609894),(294,837769598330101906),(297,262470492295739760873408970758),(301,9445881516147703382178),(302,2555846071786624006220452909531158),(305,1139543212245295273),(309,76776087835077566113726638),(312,65289927318511757412171910),(318,105014636109975),(323,9335178530960543686844),(329,274752016621166614),(330,16912310364),(331,140204511314109),(332,139103590449315),(333,574473397349129672136303476904),(334,1031429330310701218),(336,40136737955848),(337,76170148955968402507604018),(338,1139543209024037026),(343,1148557005348479124),(349,37480611392548597035008028),(351,139100905914530),(352,41376907172466382389112919395623305348),(356,75264155639667349586772100),(357,138551150149807),(362,4685936896273862246447),(365,1432213954964668446),(366,1148557009375109289),(367,9335047913926496157736),(368,41875732781497202035038913498015137924),(373,1148522920622260386),(383,80273342496835),(384,262473514794756239832910438404),(385,3689691127350883926025),(386,17613995154482023720002075248344350724),(387,30226798351064124178899015),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(394,5172633489378680686613728836370566),(399,959377234703384757),(400,11953940561512800755716),(401,11953940565911115702276),(404,77380587593326033307607208),(408,1121523316177682486),(410,959380530956247174),(412,954875284611965060),(413,1002763471676183598563062243394),(414,1026937276696404100),(415,9445818459157327061168),(417,8389238857),(421,414379000178581534),(423,4612100382582213353508),(424,860288146155643045),(425,12027664488512367419398),(426,563003834994483255),(427,1139543211237883956),(429,9408884439714182586569),(436,127008962273404),(438,1035945575865450695),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(444,1139543212245262498),(451,9187519006128112853127),(452,544758000333999643855835906182),(453,1085494519158989007),(454,8707894637619850805385),(456,616566683673625936982728581282),(457,37782326343122890271416342),(458,77380624486820780614983845),(460,990910679572848773),(467,68725181661204),(468,563012082606833700),(469,7969930299079092658311),(470,15053020595190753755202),(472,923326993851793540),(473,131951194325124),(474,14647097636781151133702),(475,932334193106534532),(477,65289890285390028963119238),(478,986377388634980484),(479,6241820702),(480,136903627710633),(483,1085485170088550486),(485,68727664648261),(489,13429734148748914237484),(490,124807321936022),(493,140204713058511),(494,572024230469533743),(497,1941645),(499,4361238059448824124612709951414325),(500,62129655373895),(502,62129655373872),(503,72544072604064736223764642),(505,1884323),(506,105015642783906),(510,4706086069875033720009534223843460),(522,117111478468741),(524,539028040540329225041730897541738329587716),(540,1017935026518900883),(541,981902380739747986),(552,571993587560425658023180025988),(554,11953940565911451246596),(564,5152326320672602181024429347627174),(574,7932924199497156837508),(580,76473450461726246140805320),(582,8449455562004655816817),(583,348491517900040971826519837403558551355560),(584,139646433206357),(585,8523368657784919367830),(586,9298131907780806213780),(589,2693476862731758125063),(590,574473094970082798742581878982),(596,2535563671855448907461402672087084),(604,140204444410069),(609,16913244372),(610,138553297944785),(611,11275001896),(621,508963388110798895),(622,7181353014),(623,1153060607593193620),(624,125908377215139),(625,21103725760616362950399457160535277634),(626,311992929754936902669436469278),(631,8449514108801221148808),(633,15436906723),(635,77380144821912175702892706),(636,1040450275608510599),(638,38053735743720789158238119791346909270),(640,574473699433001609407595872390),(642,88860217165247047841144838),(643,1076464776828543126),(644,16712081637),(645,30225949719762040749342724),(653,968362990125498500),(654,69826370822199),(659,7181492294),(660,131954817769489),(662,11342733384),(663,631424986422634005957142962326),(664,127008023060630),(677,136904701550761),(686,136905372663977),(688,972894631594893445),(692,140203907670199),(699,310779163835703301),(700,47834259382294),(701,8560262142083443769477),(706,100615448461398),(712,13429734148748914294828),(713,6678387956154769383509),(714,307042076661112988414421516332),(718,5111761501465224958596606862622853),(722,1153061709319807138),(723,100617059377302),(724,1135039063399366828),(725,68726725189652),(726,1135039063399170220),(727,1135037413527748780),(731,508963389318750249),(732,69826572550223),(734,314470321470415540720478142508),(736,819701865049923605),(738,252230719546728493),(741,5192923329041194570895913798467746),(744,4612194984565687156772),(749,1144046262788341966),(751,631421964071150937843950780578),(753,140204713058466),(755,2066283061725920305188),(756,6571810230749138735093132105924657),(758,563012083211083824),(759,16643981399),(763,76473118411317473239965865),(764,9335137994714801209506),(765,8523368657784918950023),(767,631425591254541697852643811367),(769,120411020517526),(771,9408681751339047633058),(791,136905372770520),(792,1031441426750709908),(795,571997517233665424539738456211),(801,80273342496895),(804,1139543211641258146),(806,118210990424247),(807,571987392802971689),(808,70126220901799928511668391),(816,851280947035054242),(818,131956228104398),(819,454914145604149284),(820,8389304397),(821,990909030104334517),(830,1744497694461138658196322716393478),(836,1143983580289343509),(837,1148557009375428770),(839,1080995317645164711),(842,77077913371533558110601384),(846,1751936540138848260),(847,8892362092101244584100),(848,1769950938648330244),(849,1787965337157812228),(850,140750106255527),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,722987209224468274106188791845),(856,15089760920264280948740),(857,103915527094324),(858,3350797),(859,2454379554104405642466611991560198),(860,21103644531929143198848045331077283846),(861,8892375605650314879142),(863,16980090932),(865,1416241614121194212421805985906661911161045022),(866,9408924949567820341410),(867,3350811),(869,140200551743650),(870,3252517),(872,3350821),(873,16643711061),(874,3252519),(875,3285287),(876,7822077086474584399959),(877,3350823),(878,1769972931565568044),(879,14352044320389790793794),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,486444287844851717),(885,3350833),(886,14942340130748496445506),(888,4058770141607484596265),(889,3350845),(890,14462814841979846115358),(892,136347495669845),(893,68725584339004),(895,3252549),(896,72846304058987637320040653),(899,3252551),(900,70126147164364328548991125),(901,136903627808918),(902,1148557009375518910),(903,14610298737421724516418),(904,125908377215123),(905,614090803483843226753248337937),(906,4612194984565687418948),(907,3318097),(908,136904701436071),(909,127008023060627),(910,80273342496875),(911,9150539903954282643543),(912,1026900988382969956),(913,900800198816596040),(915,14430150854),(918,7583932445),(919,954843394345042004),(920,563005484463439945),(922,1134987379439861884),(923,1143994578694602878),(924,2535548816272930526969178511474760),(925,963850593599782998),(926,819735405523927094),(929,77380661380308926490812592),(930,80273342496784),(932,140754602909886),(934,119860593524752),(935,38387305896886002583240710),(942,16712081577),(948,17114800311),(949,80273342496881),(951,571996608583481896766594908208),(953,1153061708312707193),(954,1035908187637710950),(961,623994323909329235074650570885),(966,968384432951337107),(967,8855419053362740609158),(969,1153061708312797350),(971,5167980573),(972,80273342496798),(979,140204444541097),(984,16711999689),(986,1837528577592639554),(987,2080796),(988,77380587593325485431103688),(990,140204444147890),(991,67793163363561775000773786327532978220),(992,2474706541639984282934696663859250),(993,68726255427661),(994,2048731366867665830776191452520454),(995,633901773896662832674883518516),(996,633901471333153050184327233708),(998,563005484597682249),(1000,118211795820679),(1001,76171514096172176212852932),(1002,141300466098309),(1004,5111761501465225093733186543337668),(1005,16711024712),(1006,5030631864864080937448332884230327),(1007,3984951614273510252564),(1008,68726255132717),(1009,68727664713788),(1010,1148557009375109282),(1012,1148557009912471714),(1013,65289927088805083517845558),(1014,1040457422434017446),(1016,3726494534708589043732),(1019,8389353532),(1026,8389304400),(1031,901254202544546668358113001492),(1032,1035932929870848134),(1033,3726548580653097984041),(1034,14430052487),(1035,68725651234869),(1036,2515281252579320665372557937180694),(1037,9445818460806594502829),(1038,9408979020254293696660),(1039,33853944789817235360546820),(1040,76171182117838041390874820),(1041,4381527881580363850244113905917993),(1042,1085494517279514710),(1043,170161290305763160852958467449831540752404),(1044,72544072541028086879649924),(1045,70126147096801536703266948),(1046,17613609731753707957505723450309787652),(1052,7181492262),(1053,3210102794783983697927),(1058,8412688192242479177875),(1059,16912195600),(1061,1117012568181407864),(1063,1116993323036344440),(1064,972878136772558983),(1065,1134975281522974741),(1066,9445872508951535780027),(1067,7969957310228274937989),(1068,9408924972109419585698),(1069,1153061709319733410),(1070,5704884297),(1071,42540326499458052055446463126814720168),(1072,4686017978109585170463),(1073,120960709206197),(1074,1116972980930379896),(1076,270246767659229204),(1078,544968543952085012),(1084,16107003984),(1093,102266125434927),(1108,1026940575633997924),(1118,32039338422156341312585759),(1119,139651399090207),(1122,4612100396325907177492),(1124,9408979020804318355618),(1131,104465887043734),(1132,563009333223923780),(1133,572025879736918108),(1134,3800344561948100444182),(1135,851279296895164548),(1136,17114259603),(1137,572025879736934462),(1138,140754603065555),(1139,1031423831812767891),(1140,1121515615501860904),(1141,77380144830927622167199917),(1142,64076278551380629039538229),(1143,1153061709319864540),(1144,972894629648212101),(1145,5704908829),(1146,16913244367),(1147,46734747738185),(1148,140204712886460),(1149,16980287575),(1150,141303955308668),(1151,139654620708951),(1152,140204712886453),(1153,118210990030983),(1154,141295700902008),(1155,140754200109225),(1156,77379222268497217418870824),(1157,454910297179234340),(1158,8707894651363880632489),(1159,544965795038658580),(1160,103366241058949),(1161,15053020588593549688863),(1162,58830650777673),(1163,972895730502123655),(1164,963839045505982493),(1165,81919253839900),(1166,102266461036706),(1167,954868135906754644),(1168,900801844728102964),(1169,9445872508951536042172),(1170,963869836059918422),(1171,1143996227424780340),(1172,262470492037476332793191841836),(1173,824256599686299783),(1174,136903694819497),(1175,1153054008510218409),(1176,7933005284632488460420),(1177,1153060609606779061),(1178,8043748802220925706402),(1179,136905372786901),(1180,1153061707843035311),(1181,9408663734191759048854),(1182,68725181653069),(1183,103366375415956),(1184,8560262140434176327816),(1185,9408663735841026490518),(1186,119310501478486),(1187,119305065381960),(1188,117656133484617),(1189,140204713124072),(1190,1085495064887853192),(1191,1044937379474096264),(1193,116010759012502),(1194,141299526549654),(1195,9335137994714465665188),(1196,46733808001044),(1197,743162665576996949),(1198,138546787360853),(1199,1153061709319487661),(1200,69521167678161807717236870),(1202,1085478022457639048),(1203,68727664451613),(1204,896316943308701845),(1205,1031445275242733749),(1206,1157562007659987028),(1207,4464566959640202780692),(1208,118756382793749),(1209,2211045120614873819911350741155844),(1210,4611938249146934525981),(1211,3394583748519991353364),(1212,138554572243036),(1213,7969952822020266500148),(1214,140754603188462),(1215,32039670540121858879045636),(1216,32040334703961209678766121),(1217,8486488680986473775304),(1218,7583998029),(1219,35893517101962003942278245138759188534),(1220,959382182504931349),(1221,564566552341255224669725327508),(1222,270246767659229220),(1223,11990861078954968186946),(1224,16644751480),(1225,631425591254555267487008948396),(1226,9335097462319832735945),(1227,495452590436704303),(1228,508963389318815791),(1229,279253966913970214),(1230,463926291520200745),(1231,486444291267928132),(1232,77077359874610465344946338),(1233,3726494533608741871654),(1234,959359089606967336),(1235,69827377856604),(1236,576945348160505239364223541396),(1237,46734747541533),(1238,69827377725500),(1239,8855464076159572877366),(1240,7584055369),(1241,1026924081684324520),(1242,1148555905367113890),(1243,454914145604223049),(1244,563000536660934676),(1245,3394583746320766631956),(1246,140203907186850),(1247,2454434025279486026121456887504902),(1248,8412616117598292582454),(1250,1026937276696404133),(1252,9408924972111030050978),(1253,62127306489864),(1254,1026930671908069381),(1255,130300517498972),(1256,9408924972660920287408),(1257,62127306489924),(1258,1753215),(1259,563009333223923732),(1260,13422485576),(1261,132503634845858),(1262,68725651431484),(1263,68725181546556),(1264,2292164849161604518157858751168516),(1265,3136252768095167610900),(1267,13422698577),(1268,8449626716386238996644),(1269,98531217821736868141146180),(1270,1135044009791570044),(1271,15053020596840490975298),(1272,100061799948342),(1273,117653986000981),(1274,3800281511003427250198),(1275,14228119636),(1276,8560320698775009263749),(1277,37782658519624205864443945),(1278,4612100382582213353492),(1279,8449599696438547349637),(1280,990909030104334357),(1282,1031445275242733716),(1283,1126024165952250003),(1284,16712007893),(1285,140754200436967),(1286,309519165997544756919495245870),(1287,1134975281523212341),(1288,16712007895),(1289,92367097372725),(1291,3136216739298148761629),(1292,16912474236),(1293,14228103261),(1294,563017031214735452),(1295,118761685950614),(1296,563017031214342189),(1297,17046683735),(1298,2080855),(1299,14362337366),(1300,8818336396986193051784),(1301,2080982),(1302,954810955395948567),(1303,139652204519508),(1304,4612100382582011887636),(1305,990910679572709445),(1306,972895731307806868),(1307,32039928803546089866297350),(1308,5111761501465225093730987721425028),(1309,5192923292768438699446070352977961),(1310,9371513490831961399325),(1311,9445818464106941358256),(1312,118209782268051),(1313,495452589698629654),(1314,562996688168656916),(1315,1121523316177813670),(1316,1143983580826493013),(1318,77380661380311127124476073),(1319,100617462005910),(1320,140754200338601),(1321,1144046262788087982),(1322,1148557007764496553),(1323,16913473660),(1324,136904701567177),(1325,103366241173637),(1326,3800484173536549052457),(1327,14429905059),(1328,136904701567145),(1329,563012082741321764),(1331,972894627433259077),(1332,136904701681880),(1333,1035927981732978822),(1334,1148557008704086178),(1336,140200014921894),(1337,16912449656),(1338,8855473099851636269140),(1339,1044962122310688903),(1340,972894631594852533),(1341,124807187701924),(1342,108307264643080),(1343,508946894630821896),(1344,124806717800596),(1345,118211795779765),(1346,9445881521095975510191),(1347,360328106927792145),(1348,1040432131183132807),(1349,1148550411634647206),(1350,495452589698654246),(1351,1031423832416747653),(1352,1153061709118161007),(1353,131403921899695),(1355,4685981958109867147281),(1356,60480052568102),(1357,70126220906302428157116551),(1358,117659959222405),(1360,1148550411634221218),(1362,463926292795432998),(1363,140200014946454),(1365,95508275970799701485330437),(1366,1080980464439009321),(1367,62127776063527),(1368,807167736395659413864101257225),(1369,57732960156129128151580805),(1370,140202162446504),(1372,8449626716386238996613),(1375,1116992766971650089),(1376,9445881516148173144226),(1378,1135007169977704471),(1380,9298185943824139460677),(1382,125355601207437),(1384,9371972920119111884869),(1385,15301640279),(1386,3726494533608875917317),(1387,136903493492905),(1388,3726512549656854413353),(1390,37783101282014371540017193),(1391,486444289657118765),(1392,9445881521099331387598),(1393,1393950400152331871193190347785276088467685380),(1394,563009333827960868),(1395,62127306473480),(1396,6936790978778857381956),(1399,2150190453584585897409895756611588),(1400,140754603188414),(1402,954832945628569655),(1403,15053052129185043718210),(1404,62129789771853),(1405,1130522268155822230),(1406,495452590638030889),(1407,887277853652852772),(1408,7584178224),(1409,138003206561942),(1410,9408965508352879984802),(1411,6107603012),(1412,1153060606586691772),(1413,1031441426616492201),(1414,1080994217999442092),(1415,38085074311364760010285086),(1417,463924642386993193),(1418,123315045795675641995731010),(1419,972895731106570441),(1420,118761685925911),(1421,262470491963644316103228096543),(1423,17114833086),(1424,16712081639),(1425,572019281996062790),(1426,4058747601066339524646),(1427,463901551636127791),(1428,62129789829193),(1429,1712220),(1430,17114800360),(1431,16912310332),(1432,563012082606972964),(1434,14831656977),(1435,8389484636),(1437,68725651234845),(1438,69827176046639),(1439,118211594494135),(1440,140204713017532),(1441,1148557009375166637),(1442,6715430063640385814582),(1443,307042983687519092713074475052),(1444,1040450275608510665),(1446,118211795820694),(1447,140204713058542),(1448,7181475876),(1449,140204713058494),(1450,277331515939669825596911108140),(1452,20771337597365468528672608820727742493),(1453,15053020595190955081794),(1454,140204511731943),(1455,68725651152941),(1456,2515298598550835422096582739853378),(1457,3800470662737666916359),(1458,56631627227183),(1459,9408974517205159870566),(1460,77077913371533560258347208),(1461,59380540940324),(1462,262473817100029646078455365636),(1463,14647106643980540108804),(1464,56629546852399),(1465,139100503318676),(1466,860218318844739622),(1467,628941852198629024707126280264),(1468,16107167856),(1470,486445391383535689),(1471,1153061709319864501),(1473,55531578957860),(1474,91816133935174),(1475,17047617648),(1476,141295700902000),(1477,140203907670206),(1478,8781695141208057897161),(1479,9408924972110828986569),(1482,563012082607030332),(1483,563009333827764284),(1484,108312969494662),(1485,252224121671426053),(1487,1040449725718405270),(1488,9408924972109151125670),(1489,7969961796233165856806),(1491,1810641),(1492,124801348304932),(1493,138553297944773),(1494,9298140916629932490900),(1495,1085497268072390820),(1496,9445881502405955821775),(1497,495452590436966473),(1498,2271899778577775274351287710793772),(1499,9445818460806795624557),(1500,68725651497020),(1502,1148557009375109293),(1503,981902380337037398),(1504,9408924972110090674344),(1505,140203706310846),(1506,7969961829224622252167),(1507,495452590638293065),(1510,56631627382820),(1511,3800281511002621902856),(1513,463926292258414633),(1514,54432000286740),(1515,127008023158985),(1516,72846304000439192561197192),(1517,9150670547930928717944),(1518,68916741670855888258367620),(1520,118761685901447),(1521,17047388244),(1522,17047715964),(1524,1144032512986611838),(1525,16107044951),(1526,1824027675187576898),(1527,1783495278541242434),(1528,1080995317645107374),(1529,906210194089666827543604756526),(1530,563012082606932016),(1531,77078245336349749439611014),(1532,8389238801),(1533,900766659550552085),(1536,116553870352457),(1537,116560313360519),(1538,138000857333908),(1539,6174613521),(1541,1135007167897313334),(1542,6678284360167790911561),(1543,563012082606973001),(1545,120410953269398),(1546,968391031363379333),(1548,574473094970082794893887996036),(1549,70126220951332925597876358),(1550,72544109439018734414512264),(1552,1148557009979482274),(1553,9445881522748598829262),(1554,40136738152465),(1557,8523368657781697724548),(1558,9445881521099398168751),(1559,1148557009375371469),(1560,1144046262788169902),(1561,563005485335814217),(1562,67),(1563,15053052129185177813023),(1564,140204712960162),(1566,8117526774611486638166),(1567,463924642991120452),(1568,727939875633203098366972854311),(1571,9408924972110828871878),(1572,77076031326187203961782310),(1573,1121527164670107874),(1574,1076486768202145926),(1575,968382783818195111),(1576,17181909207),(1577,117110606307506),(1578,37783470270965980770877486),(1579,572019282331623504),(1581,1810512),(1582,109959686316104),(1584,1044961020786016365),(1585,109408789782626),(1586,17114800344),(1587,92364413149224),(1588,972895724394831955),(1589,76775645059170552631640265),(1590,140204444147862),(1591,16980582616),(1592,118761685926071),(1593,8389263389),(1594,11275329576),(1596,118210252169394),(1597,463918595878494230),(1598,14362673192),(1599,131404995559591),(1600,140204713033918),(1601,17047027752),(1602,972895731106242695),(1604,563012082606669841),(1605,950370033166598281),(1606,136904567357641),(1607,7859128219301800099880),(1608,118761685434515),(1609,508963389319012425),(1610,7584055313),(1611,9187519006128649724039),(1612,170158797759864815615706548080821821030404),(1613,391843957598109715),(1614,563017029335531597),(1615,8486358058452854882472),(1616,140754200355045),(1618,132504641413286),(1619,136904567349449),(1620,70126220901794977823129734),(1622,454914145604149268),(1623,69827377872958),(1624,1071983720276877513),(1625,990910679573217413),(1626,17181909205),(1627,887312492832915590),(1628,66498779337639292866560134),(1629,1026875696326549525),(1630,1153061708514181295),(1631,972895729294295190),(1632,136905372786904),(1633,37480611392548597034950684),(1634,9150634525732254580777),(1635,140204444623017),(1636,1144046262788145343),(1637,14430150839),(1638,279808000370424893023302664236),(1639,1031427680908943508),(1640,1153061709118578919),(1641,454910297112125460),(1642,140200014823574),(1643,1148557008569884834),(1645,1040449725517078711),(1647,16980582615),(1648,97926681115946059326627910),(1649,16980582613),(1650,972894631594926228),(1651,1040450275608510671),(1652,17114800343),(1653,118761685926023),(1654,118761685950599),(1655,16711983305),(1656,140754200363223),(1657,1148548759615365286),(1659,4464382312055480492051),(1660,16711753897),(1661,688320656035441644330211852306),(1662,20771641885506934479092479140827562013),(1663,1139528917520589001),(1664,71939646596776408078729384),(1665,4462664967279365184575812112031780),(1666,549493036112338997),(1670,14430150806),(1671,17114833079),(1672,1153060607593439420),(1673,70126220906298579530875015),(1674,138003206561927),(1675,9335034403677772824780),(1676,4612230984222426505236),(1678,7969930299079227113605),(1679,8781695141207319584934),(1680,120411020517511),(1682,118761685573767),(1684,463926290647785513),(1685,116011228913830),(1686,139652338728991),(1687,68724375920657),(1688,2576128490155799620174094440783916),(1689,71335183677961894102401192),(1690,508946894765236241),(1691,15089819494550180372486),(1692,772471299846329192722094700071144404278735602705764597766),(1693,120411020517574),(1694,69827377405981),(1695,563017029805056045),(1696,136904567357609),(1697,4612100380382988746797),(1698,3210102794784923336711),(1699,13422813256),(1700,17047289928),(1701,15436079206),(1703,463904850171043881),(1705,16980582549),(1706,116010624778388),(1707,140754602672239),(1709,68726724984861),(1712,981897982156275784),(1713,16913186940),(1714,119311306784854),(1715,136903760986196),(1716,1121528263174127700),(1717,563012082607030308),(1718,17047683192),(1720,70125667490465569496432773),(1723,153825243944818340661019213899207897399302),(1724,138003139313814),(1725,9408911452513974599830),(1726,1044962120431427623),(1728,17114800329),(1729,14905446626656480772125),(1730,8412679160296561352741),(1731,792726454156722215),(1732,118211594469399),(1734,2150158272886700134584118252052486),(1735,2656412220204165152772),(1736,247607956756593339174915981316),(1737,62129789542448),(1739,262470492037476332790507159556),(1740,508946894765236231),(1742,118761685704851),(1743,9445872506201615990972),(1744,3726494533608876089364),(1745,20771682440423528494610438377968091180),(1746,71637415128336662732808358),(1747,1153060608667254963),(1748,118211661512887),(1749,16616688734915021052845882554951286790),(1750,140754603163831),(1751,16979877940),(1752,4612068857384821760029),(1753,4611938249146934599721),(1754,118211795378312),(1755,562996686424023069),(1756,9445872513896586518693),(1757,1085487370991116421),(1758,120960574890117),(1759,1022421581635739802),(1761,15053101672080754704428),(1762,3099179117818564100100),(1764,1139536062601142440),(1765,118209782366374),(1766,3800308533151081603113),(1767,4464575966839121977352),(1768,752135226389880885),(1769,118210252169382),(1770,1148555359906414769),(1771,136904701550793),(1772,1148554809681158351),(1774,3394583752918373408805),(1776,1472713363241877508),(1778,3800484189480675614761),(1779,1319612968828518444),(1780,68726725238869),(1781,486445391383273513),(1782,4612194981816908029993),(1783,69827377856572),(1785,1035883995092918293),(1786,562982392772861988),(1787,17614319630945116237413140402324873222),(1789,2150098843603716459575852614696964),(1790,8389492827),(1791,68726724976693),(1792,20771378196846996932004104412875571244),(1793,62129789599789),(1795,124809201172684),(1797,67627347927078),(1799,125351506649129),(1800,56630687752199),(1801,56631426015279),(1802,972894627567829125),(1804,968384432145875092),(1805,7969898772232433369169),(1806,508950742452011053),(1807,6936790978778857381961),(1809,100617260728470),(1810,252227970163449861),(1812,1148557008704340130),(1814,12282257558),(1815,2250755003313461444644),(1816,1148550411634647238),(1823,9335169515514951745656),(1824,4464494902046164852741),(1825,563000536124137532),(1828,1031444175731146949),(1829,68726725247027),(1831,14315123807345938309124),(1833,16912449623),(1834,1148557008502030390),(1835,633900866870027045895014727834),(1837,16107003977),(1839,2066274051777483743252),(1840,2150165702038093076343659325390877),(1841,1040432130780577942),(1843,3726512549656988655657),(1844,3726494533608875991045),(1845,1153061709319823567),(1846,3726683702386955296809),(1847,1153060609002799277),(1849,311992928758700118952527511581),(1850,712732),(1852,139650796011693),(1853,12214526006),(1854,9445881516147166511266),(1855,126457259802705),(1856,125351909687377),(1857,92362802389045),(1858,1153060609606910013),(1861,77380661150554418940788758),(1862,9334710100518767632471),(1864,65894242622850078675615876),(1865,139102583545977),(1866,8781690629361354981542),(1867,124809067028678),(1869,508967236401438737),(1870,9408884439714182652111),(1872,1148550411634647175),(1874,118761685827763),(1875,7969961802832651796612),(1876,1139528367697477686),(1877,16711868607),(1878,37783101282012172315336733),(1880,14227791956),(1881,69827377856541),(1883,16712081623),(1884,309519165997490707126494281757),(1888,1139543212379906212),(1890,534854477731978009061391564837),(1892,14295670947),(1893,1148557009375502524),(1895,50583239294995),(1896,50583239565331),(1897,5192928280801130274909892851712134),(1898,5387052824449413259317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c41af832f0fb1 0x37641608018879f 0x13c4503826b0c96 0xdc17081bb036e) (w 0xb862d68d328583 0xeda1f8cc7f08d1 0xebc64b87830582 0x14f4278822914a6)) (q (w 0x32843488697012e 0x291c1c3836e8583 0xb040bb85d7041a 0x5de53484791bae) (w 0x25c29e839107dd 0xdbe29e8a108583 0x10ec0058cef1471 0x6ec135862906de))) (q (q (w 0x8a41d783b905c2 0x5dc34880371526 0x1a5c2788c4b0582 0x28aa01bc53d1942) (w 0x14d20bbcca10d22 0xdc0bb83f1189e 0x29a465086910582 0x14f42788c4b0a12)) (q (w 0x29441140378662 0x5de0948ae50fbe 0x12bc4db87b1105d 0x20d40848e53084a) (w 0x337c42041bb806e 0x20cc52c882f181e 0xdc41a883d0376 0x13646328842806f)))) (q (q (q (w 0xdc41884850f2a 0x1614544876a806f 0x6ee12180bf0172 0x8a63bc81090ef5) (w 0x27ea135c1291a05 0x3142135c26b0942 0x1c64238862712aa 0xb0475582848583)) (q (w 0xb9c4af42c1806e 0x38c24082c085c3 0x185422542c1806e 0x319451543319cda) (w 0xe1e2c08eb286df 0xdc16087691455 0xb062c085d0806f 0xda198c3170661))) (q (q (w 0xd9429b43919416 0x1a6c1c843ef8b92 0x1cc44404037806e 0x29a431a88b10a92) (w 0x228c21281091ca6 0x22044d888ce8723 0x228c1c88a49090e 0x29a445843919642)) (q (w 0x228c51e878a87e3 0x233c60788fc8837 0x284453485431162 0x22041c88c510902) (w 0x16ba1c8c39114b2 0x355422c41e783ce 0x4a41d4441d890a 0xfc663788d507e2))))) (q (q (q (q (w 0xfc400089270839 0x233c1c880531126 0xc441c88893090a 0xfc42a5880c87e3) (w 0x224c49b83911126 0x160438a43f18722 0x10963ea8000883b 0x224c1f884531981)) (q (w 0x1074482443b8722 0x1284188862b1162 0x29a421d88cf07e2 0xfc41c8889308a6) (w 0x224c1f884530c66 0x17ec39b43f18722 0x10bc05d80c117d2 0x224c1f8819d08f2))) (q (q (w 0x38020ceca2b0722 0x13440ce43919442 0x67221dc7a707e3 0x10ec3d38453944e) (w 0x9cc023867c8877 0x10ea234c23704ea 0x374237443b94c2 0x12ae07083b288f3)) (q (w 0x26413a823d04f1 0x23ec3ce423d84de 0x12ac61545198212 0x179c06a8df68a6f) (w 0x4a411b826f0132 0x9c613880008a87 0x9bc04c82b3037d 0x30aa2a4c257037f)))) (q (q (q (w 0x1d9a29bc53701ba 0x120466087a9070e 0x13643d0438789b2 0x120453483870a97) (w 0x15f6632819c870f 0x22421c3c481070e 0x12e45f2458f92ba 0xe1c53944b99122)) (q (w 0x358a1c3c62b19be 0x14622d0c38718de 0x12146b3889109a6 0x2c419845198b42) (w 0xb142588e1e8b43 0x225411485a10002 0x4240488ca1128e 0x10f46b1869718de))) (q (q (w 0xe1c21d862b0a32 0x14f459684528123 0x2c8444e8c0f112a 0x8a624283871106) (w 0x8a46b487cd1155 0x286c27442c59642 0x2441628411090a 0x328434883f0858b)) (q (w 0x8a60488229058a 0x121c11489d9128d 0x31740ce42298c56 0x1ec41c3887118ca) (w 0x22746078894833b 0xb14268857c858b 0x6746608a69070e 0xfc41148c64858b)))))) (q (q (q (q (q (w 0x2447883ba87e3 0x9bc16480c3108a 0x1dea164ca69006e 0x8dc7418d8512ea) (w 0xfc444182c90002 0x29a41c3843b006e 0x8a40ce82c506ea 0x2cc0df40378122)) (q (w 0x3b1416040918156 0x2a6a0cec581172e 0x99c000422994ee 0x1fe418b87fa84cf) (w 0xd8c53b839e8583 0xb260078e90858b 0xd8e00c80150f1d 0x1eb41c3c4af11b5))) (q (q (w 0x14a43af43bb8f52 0xb2600a82c887e3 0x10ee25e84bf06c5 0x152413b44539c52) (w 0xeec3d04519846e 0x1b7c72743bb8f3a 0x236c25984e28a53 0x138e2d984ed09aa)) (q (w 0x191c25e809308b1 0x16042c38ce08127 0x51416182648a7b 0x131e26388e88a93) (w 0x31922bec2131b25 0x27a263cc83098e 0x324c51b409f91ea 0x11b41fd897c8b43)))) (q (q (q (w 0x16bc16f885a8b5f 0x1a3404587fd085e 0xb7e26388090f66 0x10bc67589a51469) (w 0x323c67284948b87 0x1a0c1668392892b 0x26945d68459092e 0x3246758233056a)) (q (w 0x202c25b842f08de 0x1b2c1618cb68727 0x2eb422c84970d06 0x170c1c98001191e) (w 0x10bc67582df0f66 0x125417c8cb68727 0x10bc67582df191e 0x2e543ff44958726))) (q (q (w 0x269429b8a35066e 0x415a8cfd1002 0x20243d987f5092a 0xb7c40584b7098e) (w 0x1a4c403842f19d6 0x4ca16fc80d0726 0x162c3874393859a 0x2b46a286a31b56)) (q (w 0x198c308863d014e 0xad46a1865f10da 0xa5c18f4495846e 0x192c5d644978656) (w 0xb7c63e45c38c3e 0x131c001880885bf 0x201c64a87468b93 0x291455586a28ba3))))) (q (q (q (q (w 0x186404780cf0cbe 0x58413982790c26 0x1b9c5e082d31002 0xeb43fc81cb0de6) (w 0x135c20989bd0e1e 0x19a43c88747099a 0x1fd459d85d109d2 0x12c43d988030466)) (q (w 0x267a047c5c90ffa 0x4ac3ff835f0582 0x130461085e31a76 0x2dfc480857f07be) (w 0x191434687fb0f66 0x108c58c81328467 0xb0658f89ab059a 0x22e8cb6312fd))) (q (q (w 0x23c40582330582 0x1fec25885c90ffa 0x131c404880d05be 0x202400187fc811f) (w 0x319c2744233898e 0x11fc3fc42c18962 0x31f2119c2330582 0x23c11987fb08f6)) (q (w 0x182431c89ce811f 0x363451b42338cfe 0x23e047876c8583 0x1fca16fc2e71b51) (w 0x296c00044c7956a 0x131e2638c7c8b93 0x131a2ebc61f08b5 0x23e63a880d011e)))) (q (q (q (w 0xa6a263c5451a3d 0x258214dc4830656 0x31c465f847300ba 0xee44c145dd81c6) (w 0x91e12380008bc3 0x16ee2dd8b3d0be1 0x17ee461808b1111 0xe12306c6991cdd)) (q (w 0x2e7a205c3cb0816 0x7ec0ff463581c2 0x4de09b800083f7 0x20ffc24f0499) (w 0x9a4000424d84ca 0x9a615e800084cb 0x215ec2c30001 0x9b400040c38186))) (q (q (w 0x2e605c800084db 0x205fc0bf0001 0x90c000413d827a 0x98613080008487) (w 0x2122c2450001 0x514000413f827e 0x5260a48000828b 0x5420a5c24f0295)) (q (w 0x2a9c0004151849e 0xae01580008587 0x2323ca790001 0x250c000467d9506) (w 0x1bce54780008dbf 0x238aca7b0001 0x93c16547199502 0x1cae4d980008597))))))) (q (q (q (q (q (q (w 0x2398cae90001 0x2d14000474791ce 0x1e0e46b80008ed3 0x23c7cb730001) (w 0x24fc0004791977a 0x1ec648080008f4f 0x23d9c7e50001 0x32e400047cd92d6)) (q (w 0x1f6666780008fab 0x23efccb70001 0x28c00047e59266 0x1fbe127882a8147) (w 0x23f9cc150001 0xe2400047f590c6 0x2f605e80008713 0x23fccc0d0001))) (q (q (w 0x93c60140c5818a 0x35e06b80008ff7 0x2362c6c50001 0x13bc00046618cc2) (w 0x137e26f800089df 0x2157c2af0001 0x295400042dd85ba 0x98e13180008fff)) (q (w 0x2400cdc90001 0x80c000480398a6 0x201e1278da48407 0x218fc31f0001) (w 0x26a4000480d9d92 0x19ae33580009047 0x2415c24f11bd 0xa74000419f833e)))) (q (q (q (w 0x27604e8000853b 0x6e2019c24f0065 0x123400041b9849e 0x8061008000891b) (w 0x2422ca4f0001 0x3014000402d805a 0x21ae6aa800090c7 0x244dc9110001)) (q (w 0x23c400048c192d2 0x6ee0dd800091af 0x246fc9250001 0x50c00043c7878e) (w 0xa9615280008287 0x2194c3290001 0x93c1fe41b38366 0x1e363c6800087fb))) (q (q (w 0x240ec81d0001 0x152400045938b26 0x624b80008a93 0x2b52127c24f0535) (w 0x285a14dc31d12b2 0x87c0ca431d846e 0x37a41ee8390892f 0xf7631d85810b72)) (q (w 0xf7225dc4bb1189 0x2440c843dd8f86 0xb4c37248c5921e 0x1aa436080d9059e) (w 0x18ac38948e7800e 0x169445147138bca 0x381a2d2c6970f9e 0x1252474c533147e))))) (q (q (q (q (w 0x15d426784b70516 0x9bc04c84b70cbe 0x4243cf4495856a 0x126408245758f3a) (w 0xd7c68e88288933 0x241453686729053 0x19ce33a87e711a2 0x153474a827d0d0d)) (q (w 0x187c239835b0ba6 0x9f61af846d0c46 0xd6e6fd849b0d51 0x16042c48de70359) (w 0x10bc23b8b16835b 0x30441585128ba7 0x20ae22b845f0c46 0x2c4a478c0c113fd))) (q (q (w 0xbf247dc2730c2e 0x23f6449891f0d1a 0x24063ce84d31105 0x244633f82f50d0d) (w 0x21248fc3611831 0x1c6415e83e3013a 0x1dc197826d0076 0xa3c1a740858292)) (q (w 0x34c4657409d856a 0x269c26581d70b7a 0x1f2c4de43e3935a 0x19fa492c893111a) (w 0xa2c13b467f8c96 0xe5c2364927846e 0x424729438d871a 0x9967528264872f)))) (q (q (q (w 0x12bc22683cb104d 0x1dc6b848278c76 0x1076571841c9267 0x9dc1398b6311cd) (w 0x23ea49bc6190852 0x355c06848fb82ba 0xb8249fc8fb059a 0x201446842e18d1a)) (q (w 0x104c26c88d305c2 0x201448249438ec2 0x188426c88d30d02 0x5f471182850412) (w 0x1d84209894307ea 0x20fc44f87e701c6 0x33c13b480589a6 0xf34361494382b6))) (q (q (w 0x1ff24a8c449089a 0x25560378755184a 0x606185c30001 0x1d540008d2f10e1) (w 0x1afc450877b05d2 0x21c2000c7cf0d66 0x228400084831232 0x53a000c6bf0ef6)) (q (w 0x31cc3bd414f8d26 0x170e17e868d1142 0x105c2e182051ba9 0x7240a78755113a) (w 0x51431082450d96 0x1f3c000826d04ce 0xa3424b40018186 0x170e438820580d6)))))) (q (q (q (q (q (w 0x227c6b288231411 0x34bc3bd48238186 0x22741ab88a11233 0x30c13681210b86) (w 0x18c4411875510e2 0x99c3d386271066 0x170e05e87fd0186 0x425b89ad1145)) (q (w 0x1afc450877b0552 0x57449340018b86 0x1ff41fe853f112e 0x13f4419889f0192) (w 0x322c4288c8d01f6 0x1cec31386230862 0xff63e787110c62 0xb3425b8b1f1141))) (q (q (w 0x1364451827509d2 0x8dc43884130516 0x299c27444fd9066 0x32407d89550b87) (w 0x21441b7889f09fa 0x104c3bd879f0c4e 0x11621b7c8710eaa 0x1d54209836f18b6)) (q (w 0x1bb21b7c8710002 0x13f62748409099a 0x18c627484130ea9 0x10cc22c88238942) (w 0xff4438836f0e76 0x18c4438436f8002 0x10ce47884a107fb 0x31fc64f852b1265)))) (q (q (q (w 0x24441738a711526 0x105455c8a9d1456 0x188c31385d70866 0xdbe1b7833708b6) (w 0x359a087c5bb021d 0x29443198895181e 0x14ae0908a308867 0x2fc46f85851255)) (q (w 0x1f3c33087a70486 0x18ce3de8a2a8baf 0x220a330c89f04f6 0x116c45087bd981e) (w 0x18b434b8039112a 0x253c17e81a10aae 0x9fc6958249123a 0x161403a86611566))) (q (q (w 0x227467c88710f9e 0x28aa2abc89f0eba 0x155e44f855718da 0xafc45082f90865) (w 0x33e443887cf0b4e 0x155c44f875d113a 0xb2c0e18c6e8cc3 0x24740d081390392)) (q (w 0x18cc03a824904f6 0x1f3c2ab86610b0a 0x2ba0e1c89f0bae 0x169c0be88950456) (w 0x3dc076862d070e 0x10cc34888a31ace 0x1f3c0e18d531142 0x33e4438875d113a))))) (q (q (q (q (w 0x160462b40af913e 0x228c0578d41112a 0x354c45084330d22 0x1d74438889d0822) (w 0xdc44b81c319f2 0x104462b40af913e 0x138a0e1cad710e2 0x12bc656427b981e)) (q (w 0x135469888e2870f 0x315c2c485870996 0x22744a388a30822 0x29442848d410d22) (w 0x2bc419884d1132 0x2be44f8037112e 0xf1c3bd80b1070d 0x359c4a38c0f113a))) (q (q (w 0x21c21c3c89f112a 0x22544838cb50f7a 0x2bc1c3855d113a 0x70c4414433913e) (w 0x10cc34888a304f6 0xe1c2ae889d0b02 0x213444c80af112a 0x2be44f8037112e)) (q (w 0x228c15780b10899 0x1e7c07a84d90ef6 0x251c5288895062e 0x1a5c6378d6713e6) (w 0x2be44f80af1142 0x252c4a285a50acd 0x228c057803718de 0x1fa445084d9113e)))) (q (q (q (w 0x1f3c45084d91146 0xc5c54341c3913e 0x1f6c44a83878826 0x2272219c5e50a12) (w 0x220c50d8433192a 0x1ff43488cb50eaa 0x28ac0e1889f015e 0x185449b40af8f3e)) (q (w 0x7e40fe899a8387 0x85c2f881fd8516 0x29468c877a8867 0xfa46704557815e) (w 0x196c15b8bb48b0b 0x228439c86110cbe 0x21c4207889d0406 0x13a42668c9509ae))) (q (q (w 0x12c451388a30c62 0x220c3aa877b0f3e 0x21343e788990002 0x361404e420389ea) (w 0x103e2af85510ffa 0x96c325881b177d 0x16420787431b5a 0x228448c84b710e2)) (q (w 0x1a4c3e782f7038e 0x1d543bd80af113a 0x1a4c173856909ee 0x239a12dc7cf113a) (w 0x21b412b8b9b0246 0x26fa207c28b046e 0x9cc34a81551b0a 0x213444c82cd05d2)))))))) (q (q (q (q (q (q (q (w 0x20cc11b87fd051a 0x228431c89668b13 0x250c2c4870d0d02 0x1ff41468693046e) (w 0x34022c4c5c71066 0x79c0f281b70e2a 0x21642a286050f92 0x80c450891910e2)) (q (w 0x2a842e3858906ae 0x2bc3cf86930f9e 0x18220f3c7550ef6 0x9cc725857f1656) (w 0xd5c45082fd059a 0x9cc39589da84e7 0x1ff414686930f9e 0x368a139c203015e))) (q (q (w 0x1acc32f866303da 0x2f4c2d882730552 0x12dc0e88b3b1532 0xd5c10188a1112a) (w 0xa3442687cf1132 0x7463fe815d015e 0x26fc091812711cd 0x249c4a182d30196)) (q (w 0x5740e882371a9e 0x213444c81e7112e 0x1ff4146877b0f3e 0x356a0e8c0af1066) (w 0x7b645081e7856a 0x29342a3857f1192 0xf1c11886930f9e 0x249c06588e684e7)))) (q (q (q (w 0x13fc0a9812d1336 0xa2c302857f100e 0x1284306877286af 0x21c448c86311142) (w 0x39a45b183570abe 0x213444c889509da 0x8c43aa879f0d26 0x2bc1e3828b046e)) (q (w 0xd5e3bd8273112e 0x18142bf859703d9 0x1dec34983570aa6 0x26320f6c3c70462) (w 0x4c4090892f0552 0x1a4c2a9808700aa 0x2bc1e3828b0462 0x21e3bd82731066))) (q (q (w 0x228425085f511dd 0x48448c863100aa 0x58465289bf10e2 0x13b454c8b6302a6) (w 0x16c42e78087112a 0xa2c139889703da 0x7441e38231046e 0x96c419877b0eaa)) (q (w 0x1a4c4268899015e 0x7a401d4055913a 0x215a01dc1470a26 0x22c47f4087960a) (w 0x187c043836f11ea 0xfec1d18555085e 0xcd4185803b140a 0x322c241839d06ba))))) (q (q (q (q (w 0xcac311871109c2 0x16c06180fa828f 0x14fc217814706e6 0x120c195839d0746) (w 0x74638884e11916 0x16c241844f01f5 0xe8c29f842f06e6 0x322c241832b073a)) (q (w 0x7a6388814709c2 0x21b412c81f71081 0x1dc415a884083db 0x574069892683ef) (w 0xad43bf876d0ece 0x2b14493425b8aae 0x228440588b902ba 0xa0c0f681f704b6))) (q (q (w 0x10bc3138a13014a 0x1e1c0f388d083db 0xcc2bf85a303da 0x16c0e881e9140a) (w 0x51c16483730756 0xe8c1ce85550a7e 0x188c241832b1616 0x1384645842f0862)) (q (w 0x15542f740338e22 0x10bc057824f00b7 0x51e2188033098a 0x4ec5ed83d90b59) (w 0xcac4f48cf9121a 0x51c01984310c46 0x7461fb800e828f 0x7a601984310989)))) (q (q (q (w 0x49c30b85b71059 0x7b612f82590246 0x283212dc21709b5 0x87c39f42738992) (w 0x133c12d82730be6 0x7b415a82ad0ef6 0x12dc4fe435787fe 0xd5c3c2436f856a)) (q (w 0x21e41b7877f0eda 0x39821abca1307fe 0x96c15584e9094e 0x1e2472f84cf03da) (w 0x2284466880b1172 0x14fc01e83571186 0x93c18680a50aa2 0x284c0f48dbd140a))) (q (q (w 0xcc1ff842f186a 0x51e0a3871109c2 0xe7c1ec83f70591 0x120c1958559121a) (w 0x138464584310c46 0x7420f4c0330e22 0x188c1cf87ef132a 0xf64415828683a3)) (q (w 0x10c430f82c90876 0xa1e4158670849f 0x17c434685b300a5 0x1ff444e8755043e) (w 0xd5e21e808b0106 0x1eac41f82d71a9d 0x194c07d8905109e 0x134404388d28757)))))) (q (q (q (q (q (w 0x202445b83ab0076 0x144c2178357015e 0x187c143844f0c46 0xa1e26880ae810f) (w 0x22743aa85b31d35 0xa1c04580830ffa 0x144c043897d00a6 0x21e2178623087a)) (q (w 0x22743aa821f0be5 0x25f2143c08b0ffa 0x2bc26888d3120a 0x21c2bf828706af) (w 0x154429f824f07f2 0x51c32981d10aaa 0x322c21784830656 0x10c4270803307fe))) (q (q (w 0xd5a043c1e90e22 0x13120a3c4c50ca6 0xfe40a380010116 0x1f341eb8cef0592) (w 0x10c42178033010e 0x16cc45140018e22 0x87c15485f11682 0x22743aa857f03da)) (q (w 0x22c04182870ffa 0xf5c43c842111ea 0x2282019ca1307fe 0x17ca043c77b06de) (w 0x105c10f825b04e6 0x1db43c2873f099e 0x27f41b782ad0efe 0x10ec0438a1312f2)))) (q (q (q (w 0x1284019839d06ba 0x30d42418a13007a 0x344a019c071014a 0x1f4401940878a7e) (w 0x2c2c47a86648067 0x191c01985590bee 0x1f440388087020e 0x120c2b087110766)) (q (w 0xce19580010472 0x8e41eb83f70841 0x16c1cf40878002 0xcc0578071010e) (w 0x158438883b30fa2 0x21e19580010906 0x2bc043805b0745 0xecc03887d10066))) (q (q (w 0x120c2b0832b0e22 0x1c418540338002 0x8e202dc3a30736 0x15842a8805b174e) (w 0x401984e10e22 0x18a2000c32b0906 0x1a4c6164033848e 0x21e175868080b7)) (q (w 0x592083c0430d55 0x12a45dc404b8096 0x52444d41479252 0x59624085dc8293) (w 0x16cc2dd8aaf1c15 0xc4c204837e83a3 0x2cf40f78e0a83d3 0xe3c1f2893483db))))) (q (q (q (q (w 0x266c02381328473 0x93e3098d42808f 0x10a402180b31bc1 0x7a42268ae713d6) (w 0x10e208831311ee 0x2b7a12dc0b30535 0x3774333427383ae 0x1c1427389ea850f)) (q (w 0x12b45a386e316fa 0x39e417e429b89aa 0x21dc48a88a68593 0xd5e09e826c8657) (w 0x245a1aec20d05dd 0x384230887d128e 0x19b4586866e871f 0xeae26b84fc8737))) (q (q (w 0xe141bf801f020d 0xf1e6058830820f 0x1b92210ca1b0b1d 0x27c441844319bfe) (w 0x224c08488a2889f 0xebc1dc84c08953 0x13f64a1879e89b7 0x353c13b80a7081e)) (q (w 0x20cc11b886d02ba 0xa3c42688991a1e 0x29b4041877b0552 0x41fe40838f9e) (w 0x26fa1fec8f90942 0xff46c285e709fa 0x1dec0c2884d1132 0x20c6878833046e)))) (q (q (q (w 0x1d2426043fd851e 0x335c5a088f907be 0x1dec25889bb1b0a 0x20c34681850f9e) (w 0x20e14783fd1106 0x220c04180b10ef5 0x12dc64a408387fa 0x228410f8c8887fb)) (q (w 0x30c05e881d011e 0x80e10188950bca 0x105c10188f31105 0x228c02a877b0eaa) (w 0x1264051420393aa 0x20343ef830904d2 0x103e061867d0fea 0x30c070804d01f5))) (q (q (w 0x1ecc40e449988f6 0x6ae0d5808e8983 0x2d0227ec6bf04cd 0x154635f87b107be) (w 0x2f3a2aac62504cd 0x184037808f051a 0x162609f808e8aaf 0x1e2a2c7c8d7081d)) (q (w 0x168e44087651a5e 0x1e6a2d2c62704cd 0x13643b387411a5e 0x10822d6c5a30b4f) (w 0x16de23784e9085e 0x8cc59385c70eb1 0xeac5af8b3b0dca 0x1d04423873f0d26))))))) (q (q (q (q (q (q (w 0x279c209875f0eb6 0x84c32985b707fe 0x13a420389128757 0x16de37384b717f2) (w 0x86c10a84b71676 0x21dc3cd87510eee 0x30d407780f90756 0xeae04785ad051a)) (q (w 0x1e8c59d82150b6d 0x194c14a877f0eb2 0x30b22d6ca1b16be 0x9b443186b305e2) (w 0x16b40ae81910242 0x30d43498bc107e6 0xeca2dbc08f051a 0x3bc07985b71922))) (q (q (w 0x11fc2c7807700c2 0x1d022dbc3ab00e2 0x175e3b285cf89b2 0x13a42038b590f15) (w 0x224c2578669099a 0x177661a84d9118e 0x16b43348b3b07c5 0x12bc38d84d50ece)) (q (w 0x1ebc3d2879d0f32 0x175c10d82150bba 0x1c42c785b7186a 0x80c1d5807708fe) (w 0x190c39b421b811e 0x1dd408280a28757 0x21ac136849304d2 0x1c407780f30c06)))) (q (q (q (w 0x2492051c07708fe 0x6b41f583c9028e 0x198c274863f03aa 0x2cbc50d89ad0cbe) (w 0xbc15482bd0cfa 0x194c61a801d0056 0x373c09080a300fa 0xa340ca819302aa)) (q (w 0x21aa00ec08f00c2 0x384026847501ee 0x654090801d00a2 0x86c030808f051a) (w 0x34bc3b8401d8406 0x1f2017c82f0e96 0x1e0c1fa82bd0056 0xae0178a5f01c6))) (q (q (w 0x3840278845005d 0x374648402b8056 0x1c403b847f0e7a 0x1e0c1728986809b) (w 0x13452f80e3108a 0xac03b847f00e2 0x306200ec203003a 0x30c46081bb0aca)) (q (w 0x3ec14e85e5017e 0x297c071878300b2 0x80c23f83750c56 0x2e448b87ea8057) (w 0x1eec23f80fb017e 0x13e15e8142809b 0x325441e8059937a 0x1fac26c874b1086))))) (q (q (q (q (w 0x12dc02680dd01c2 0x11fc3dd87710f2a 0x9945cc839c809b 0x1f607080dd08fe) (w 0x28e3d184d916ed 0xd0427483ff00f9 0x26f4051815d11ba 0xfcc06483750bca)) (q (w 0xa3405f808509e6 0x13c3f98a1b011e 0x2ab4644888480fb 0x3a0427440a38ea6) (w 0x23c0ee80a30b26 0x4164d688b081ef 0x3dc070818100f9 0x2fc3f980851436))) (q (q (w 0x80c00e802b009a 0x2cac1ce404d86ea 0x103c18583091436 0x7423f83f3009a) (w 0x13610180e101ba 0x1f622888250765 0xd7c60d8ca90e31 0x50c2a280f68287)) (q (w 0x2fc3f980851436 0x374070804d00fa 0x74015847f06ea 0x24c4239402b8406) (w 0x2e429883f3009b 0x11fc01580fb017e 0xb0a00ec01d0406 0x1cf439b802b81c6)))) (q (q (q (w 0xe9a07bc0b9017e 0x29446084750846 0x13a20a1c0e10026 0x137401e8a370802) (w 0x6060618a1b014a 0x2e405f864301ed 0x50c0c0882e81ef 0x1b0a07bc20301ee)) (q (w 0x50e61a84d909aa 0xd041b58b1310e9 0xa4c182418188ea 0x1c26b86c101b2) (w 0x3840c08319146e 0x11342b78c35007a 0x112421486150846 0x34bc3a2400783ae))) (q (q (w 0x80c003801b0e46 0x275c22486110cbe 0x2fc05280f7051a 0x1e0618a1b0172) (w 0x21bc48d8d2f0ea5 0x7404780070186 0x36626c8842800f 0x2eb43a489ad0b45)) (q (w 0x25ec21282a905e2 0x10bc24c8271081e 0x3de329867d08f6 0x10840c0cc0109d1) (w 0x194c07b886f035b 0x6ee4f383f081ef 0x86e2eb84131a91 0x8cc0a281e5091d)))))) (q (q (q (q (q (w 0x1a4c15e822f04da 0x3a45c587d68467 0x86c11989bd0262 0x18ac27483ff0376) (w 0x13a207bc0f7095e 0x13643ca421b8376 0x3da134c84304cb 0x1e101801d000e)) (q (w 0x230407180f508e5 0x766d786bf0f4e 0x1cc461284b10e7d 0x152c45840f7862e) (w 0xa4c07b8d488527 0x1c01686bf011e 0xa76479877681ef 0x1dc2161c3f50f05))) (q (q (w 0x23cc39f8785040a 0x514161829d040b 0x11d2161c1bb0242 0x1c24313856b06d6) (w 0x3841618715049a 0x23c05f80b90766 0x3dc21e8daf0d7e 0x18ac1018007005a)) (q (w 0xa7409082048587 0x6ec161878f04da 0x1c01686bf011e 0xf5c1ae885e840b) (w 0x367c17e801d0912 0xa942cb88550652 0x80c07b82050d32 0xb46d786bf0c56)))) (q (q (q (w 0x13f207bc43d000e 0x9c2102c0b9048e 0x9c6061847b0932 0xb410186bf17c6) (w 0x2dac6a5429d800e 0x2dac45d42c38526 0x19b42bf82c31162 0x226c2e481210c42)) (q (w 0x83448184c71d4e 0x200417786a50416 0x1a6415285f905fa 0x1afc00e847f040a) (w 0x12c464a401d9b5e 0xa963b2878b0417 0x13a426c84170e81 0x774152823f0962))) (q (q (w 0xa7407b8375003a 0x761018007005a 0x130402780f50a6d 0x4ac5788c210262) (w 0x19142a884db06c6 0x743d9868d0f62 0xb435f8daf04e2 0xd8a003c203000e)) (q (w 0x154407584db0c06 0x2f415787ff0f62 0x3ac04b804c803b 0x4dc027826d01ef) (w 0x11fc3c6813105e2 0x740168a1b0436 0x2fc07b412b817a 0x1a0207bc47f0f1a))))) (q (q (q (q (w 0x1acc17c82f71452 0xecc09e835710c6 0x4ac07b8e1901c2 0x286c10d878d00f6) (w 0x2f404b801d005a 0x4f44988c18803b 0x157c296894d09de 0xdd43c6847f00f6)) (q (w 0x46409b89bc8257 0x3d4692429d803a 0x1b14178881104da 0x25340d085470236) (w 0x74118802b053a 0x301a015c0070406 0x1c8c3978745095e 0x10dc07c846e8237))) (q (q (w 0xac037811b01ba 0x7409582dd005a 0xae1018007017a 0x74015800d00b1) (w 0x220200ec0070406 0x27744588893136e 0x154c50d802b935a 0x4f41ab894d0552)) (q (w 0x16f209ec0bd017e 0xc4c2908b3b056e 0x1df445888a5084e 0x1fe4224844d17aa) (w 0x60650d8c350302 0x135401e89cd12fd 0x1c8c224844d0f86 0x604490888110e6)))) (q (q (q (w 0xaa413680a50172 0x154c0a982950056 0x8c44a681a10a8e 0x80c095813d0ca6) (w 0x1c05e8a1b003a 0x2f8c3fc82928057 0xac09f8a1b1a92 0x7410180bd0256)) (q (w 0x199c3a9402b800e 0xa4c6a484e90826 0xb405e82630256 0x3ac58140b98242) (w 0x4f626f87e501ea 0x81c31082450f8d 0x128405c81a1049a 0x36bc34c82fd027a))) (q (q (w 0x80c015802d0d7e 0xae0038231003a 0x36bc102830b08e5 0x2b4415087648173) (w 0x4f62d388931102 0xb409e87470235 0x3cc07780f90172 0x1bc03080bd0256)) (q (w 0x74003820300ea 0x12c43bb402b8056 0x12c43db40b990de 0x3862077c0bd17c6) (w 0x13208dc3570956 0x11fc08d80bf01d6 0x3ae10286bf012e 0x3ac095c0ef0435))))))))) (q (q (q (q (q (q (q (q (w 0x223453a8d9281d7 0x35c082413d9126 0x3dc0ee811b0552 0xdd43c6807b09de) (w 0x3bc075802d0256 0x1c00e802b012e 0x13643d540078406 0x3ae1e08d6c8057)) (q (w 0x21cc01b84e310e9 0x3be43e88771102 0x2f432984d90775 0x25b460788b081ef) (w 0x3de05e8c5101ee 0x3dc46988db1159 0x1c0758c3501de 0x3502075cb870406))) (q (q (w 0x3ac6b680f78902 0x35b2075c203000e 0x1c075802d19be 0x1be444740eb8406) (w 0x3ac21080bd19be 0x3ae05e80070406 0x1c075875d1ad9 0x4160038d6c81d7)) (q (w 0x46e06e80e110c9 0x722095c245054d 0x4ac02b82110a92 0x11cc2ed81030c4e) (w 0x34846758d251a2a 0x120401b83f317c2 0xecc07082f505f6 0x314417c869b0366)))) (q (q (q (w 0x15c026856680af 0xbe40d983b301c2 0xdc1f98a110902 0x8e2026cc510d36) (w 0x2b340808ea5093e 0x189c12285670b52 0x17240a4889b0c42 0x2c01b83f31422)) (q (w 0x109433e84c3009e 0x1204628869b19be 0x414628804d05f2 0x1a1a005c20301d6) (w 0x1884752804d989a 0x2fc00480850de6 0x15c5ca88ac80af 0x1b2c35f802d0552))) (q (q (w 0xaf43f389bd1196 0x187c14b405799d2 0x1b2c02b811b08de 0x1e1c25b87e7057a) (w 0x15e35f802d19d2 0x15c2ea82f90d09 0x1f9c15e86cb0d66 0x26c4465405799d2)) (q (w 0x1f9c15e89bd010b 0xb46748787096e 0xe1c04740bf8d7e 0x2fc4a340eb915a) (w 0x1c101800b00ae 0x4dc0a280ea80af 0x3d43b0826d137a 0x33a4138888f0fce))))) (q (q (q (q (w 0x232c4d88946817f 0x80c6748947017e 0x2fe02b80070016 0x128425787b10059) (w 0x308c027853681d7 0x1ecc57884db0d96 0x19d401689050f62 0x13e1388ce90fce)) (q (w 0x52444d895b1159 0x2194042838e820b 0x13c46581050366 0x9c444780eb017e) (w 0x1c0058ce900ae 0x6cc432404f8406 0x33a43f3805919d2 0x53c4da8e5680b3))) (q (q (w 0x32b445681450d96 0x40c3498261071e 0x16400880e10c06 0x9c444780eb017e) (w 0x1f9c02780a500ae 0x1c101800b19d2 0xc5c34f88ac8023 0xd9c425844d0622)) (q (w 0xe3c05280e108e6 0x38430180110e2a 0x223c07580bf00b2 0x33a4027805704e2) (w 0x4600382030016 0x3ec02885a508e1 0x13c02c80e10022 0x9c444780eb017e)))) (q (q (q (w 0x1c0058ce900ae 0x188413340078406 0x223421080d68017 0x3ac2008c003110a) (w 0x200c027c0070006 0x72454282fc80a3 0x4dc2b340578d96 0x1a442438057028a)) (q (w 0x16601b8b2d18ca 0x1c13382450bde 0x179413681190016 0x91408c8058810b) (w 0x171c57e88b680b3 0x22b404789110b62 0x1a4c02b8145026e 0x46400588cb107e))) (q (q (w 0x90c122808504da 0xe1c3a640bf84ce 0x17f424f83e51152 0x23c08089110b9a) (w 0x240426181e503c6 0x331c28487b3138a 0x1f6c2ad848500ae 0x2cb4632869100b2)) (q (w 0x189c1228247017e 0x1c230808504ce 0x16613681190016 0x2162698bcd0f45) (w 0xc441ff831f0465 0x13c090808509d2 0x4dc56985c70c56 0x9143498057028a)))))) (q (q (q (q (q (w 0x16400380510016 0x9b408c87b3005a 0x34c1468274809f 0x13c25b87710ece) (w 0x276c17e82cd046a 0x1a4c02b8137011e 0x1ecc016800b048a 0x46402c80510486)) (q (w 0x2c488800704da 0x128457f845c809f 0x2b4c5f5801101ae 0x2163298121028a) (w 0x194c05e87d90021 0x4602c8007009e 0x1c04281310d0d 0x144313826d0016))) (q (q (w 0x320205ec04f00b2 0xb205fc81d19ae 0x46402780bf017a 0xf7c33540bd84da) (w 0x1d6205fc50d1042 0x1841468557092e 0x3ae64a874a81a7 0x9dc0ae8c950eb1)) (q (w 0xa34069805f0192 0x392424f84a101d6 0x42b5836d017e 0x534047862b08c2) (w 0x35a02fc1210012 0x12343ea8ad30942 0xc5f58eb100be 0x1a3401681010022)))) (q (q (q (w 0x1754104820f0bb2 0x2c2aa81c900ae 0x8d4003826d0232 0x91c12182450c4e) (w 0x2f4027805900a2 0x1304042802c8017 0x464003800b028a 0x164028862704da)) (q (w 0x1344003400b809e 0x2c008c0071446 0x17bc00180068017 0x26c43d4404f800e) (w 0xb450d84d300a3 0x2764003843d0d7e 0x1b2c3598007197a 0xaf4027803707e6))) (q (q (w 0x360402740578016 0x39f4359404f80ae 0x1f2a02bc00b057a 0x13e0278057101a) (w 0x1d0202bceb1000d 0x2fac269876707fa 0x2c02786bf005a 0x133c75c404f800e)) (q (w 0x4202cc4b70cc6 0x2e00582f9009e 0x4600580c300ad 0x2c07a8c651449) (w 0x1b4c008400b800e 0x23a003c00b000e 0x36dc3b3400b80de 0xd2a027c4d30023))))) (q (q (q (q (w 0x15e257800709a6 0x18ac33a892d01dd 0x15c1e080ae80bf 0x3194440406f8c56) (w 0x3dc02f806f010b 0x12040038c351d06 0x1f6c3158057015e 0x1c11b81c480bf)) (q (w 0x1df2037ccf900be 0x229205ecded1b6e 0x329c05e877f1d5a 0x2bc01b8007017b) (w 0x1204042862b00ae 0x1f6c3158057015e 0x216037808f00be 0x23c04280bd1a8d))) (q (q (w 0x2bc01b800700de 0x17c3ed862b00ae 0x1e6c63288be80bf 0x24b40b2406f8902) (w 0x2bc0378481006e 0x2422042c62b00ae 0x298c42181290d22 0x21441b883504f6)) (q (w 0x17c26e806f194e 0xdc0038c350fb6 0x18ac02b80af0902 0x22c2037c18b00bf) (w 0x1574317808f070e 0x15c0578481119e 0x1204632805f0c56 0x1bc3158057015e)))) (q (q (q (w 0x1bc632876480df 0x18ac02b80af0902 0x15c75b80ae80df 0x303c02f40858c56) (w 0x2f6042806f16f2 0x2143d484d900dd 0x1d0410f8a96810b 0x2fe04780370f46)) (q (w 0x2bc05f80f70f41 0x21405e862b00ae 0x1bc26c805f00de 0x2bc66f8a1880af) (w 0x27b402b862b072e 0xe5c0578cdf0902 0x12e202bc0570c56 0x295a02fc05719be))) (q (q (w 0x3ac4057406f99c6 0x15c037862b00be 0x1be4fb896c80bf 0x2ba042c0571d61) (w 0x1bc315808518a2 0x34f43b3405780ae 0x17c042c4d900df 0x31943d740bd800e)) (q (w 0x134c05e8057090a 0x2f45f4870a817f 0x2fc057848518ca 0x32ca05ec0570c56) (w 0x17c3298561013e 0x18ac05f80af085e 0x2f401b8057090a 0xfcc67587ea80af))))))) (q (q (q (q (q (q (w 0x297c3f5405f9b6a 0x13e402f409f8e7a 0x23a02fcdb5013e 0x259404740af834e) (w 0x2fe0528da0817b 0x23c1458237146a 0xc24185839f0abe 0x1c841d9807d07e6)) (q (w 0x1c0008db519d6 0x1f2061c47f08c2 0x1f623f84610e36 0x100c22a84631aed) (w 0x6fc21986fd124e 0x49c09480050d3a 0x10b4145823701aa 0xe02069c2ad0856))) (q (q (w 0x1a4013840b0676 0x243c2f380b70dca 0x10ac35b82ad01a6 0x35461a8611085a) (w 0x34e14582371b66 0x186c31d8c5517e5 0x326c08a8733030e 0x8dc00286e10dce)) (q (w 0xc1a06bc129024e 0xd5432f85870916 0x3ae156863f1bfe 0x55410b837b0325) (w 0xd2407580d70866 0xa2c11b8db3186a 0x182a06bc12901a6 0x171c5b48aa107ee)))) (q (q (q (w 0x3ae29d86931c62 0x3be74e861d16b9 0x3d65c7835f1d2d 0xcc422082871025) (w 0x23c5098a3b062e 0x40607186de81ef 0x10bc67f80931269 0x8bc0f5409386c2)) (q (w 0x4ae2c38c56820b 0x3aa2012c0251b89 0x306a09fc8330116 0x3dc39141458a8a) (w 0x3a3439d847f0293 0x2bec742414d8e42 0x249c2bf80c9131a 0x514040815d1bd6))) (q (q (w 0x1fac13780f71ac2 0x1cec18783b3029a 0xef41db830b1d1a 0x23c39081290762) (w 0x8dc05f40819426 0x1cbc23d87eb08b6 0x3a3439d8a130102 0x23c3908309061a)) (q (w 0xecc41283f28103 0x1dac3ed40bf8612 0xcf207bc33d06ea 0x3dc38f40bf817e) (w 0x151c0ec40bf817e 0x30943a240f787e6 0x209439180f7011e 0xc2418883b307e6))))) (q (q (q (q (w 0xa3c76a8812828b 0x1c841d980f7011e 0x22c39a880d0622 0x2fc0a2805710ca) (w 0x3dc04740bf8612 0x15fc5d783f2828b 0xfca0a6c4af11b2 0xc2405f816586d2)) (q (w 0xc441d9872f029a 0x53618480bf1732 0xdfc26887071561 0x1294273870f070a) (w 0x13542bf89a70966 0x3dc0208baf011e 0x1c741d980e907e6 0x13d45cc831105fe))) (q (q (w 0xc240a684e10e46 0x2fc1848165017e 0x5364b98b7c817f 0x243a0b2c0f70765) (w 0x11ec39e8a35014a 0x4a44328e9314be 0xa64390880d00ae 0x5943e5808f017e)) (q (w 0x20940a441658e6a 0x15c1f980f710ca 0x2fc14c8721000e 0x5941cb83b30d32) (w 0x361c4cd40f78e6a 0xaa449782cd01e6 0x8c4487812104b2 0xecc34c80f70102)))) (q (q (q (w 0x15c432828b0e6a 0x2060528007046e 0x144c0a4c121121d 0x28d405280810b2e) (w 0x22c39d847b0fd6 0xecc003805710ca 0x1cd407b80bf061e 0x5962af808e8103)) (q (w 0xef4040851b1a2d 0x3dc1db83b10e6a 0x6061cb85fa8103 0x17e207bc01701ed) (w 0xebc380411f823e 0x6ce1448e66834f 0x53a0e2c4830ac1 0xba402d414f85d2))) (q (q (w 0x76614487f080b7 0x14da0bece2d02f9 0x11fc41441e3812e 0x80e2b78b5483d7) (w 0x2ed201bc0370fb9 0x2cc56a42058ade 0x7b60f981ec8413 0xf3a107c2891301)) (q (w 0x49c00242118a7e 0x8ce2c385e8800b 0x9aa11acc3511cd 0xa2428c417782ee) (w 0x8ae115808e8473 0x23a116c22d011d 0x4dc04741398272 0x896112808e826f)))))) (q (q (q (q (q (w 0x23a118c231011d 0x150404742438aa6 0x9362ac808e848b 0x23a130c547011d) (w 0x65c04742638a9a 0x89e113808e832f 0x23a03dc07b011d 0x1cc047407580ea)) (q (w 0x5ae0b5808e80e7 0x23a0b7c16f011d 0x5cc047417582ea 0x4ee09d808e82e7) (w 0x23a0a0c141011d 0x664047407980f2 0x66e0cd808e8333 0x23a0b8c171011d))) (q (q (w 0x68404741a38346 0x6a60d4808e8343 0x5ea047c1a5011d 0x6140bf417b830a) (w 0x52e0c2814a82ff 0x15aa0d2c1850ad9 0x6142b24267830a 0x353c0868926830b)) (q (w 0xeac00e826d82ba 0x11843cc847d0e7a 0x14ec2a788650eea 0x144200ec3b30486) (w 0x280448742718b12 0x1a6c1d9427b8942 0x52a143c86519e2 0x52e286851103ca)))) (q (q (q (w 0x7405f830f000e 0xa4e11881a88513 0x11ec3978db70035 0x2fc1388ea70102) (w 0xa1a14bc01d061e 0xf9c1384287803a 0xc3418580bf061e 0x1a00ec287003a)) (q (w 0xa1c00e8299851e 0xe7a00ec289052e 0x594143c47f00f6 0xc2c1d980bf0e46) (w 0x16fc709867a8513 0x1ec0b2839e852f 0xa861218510853b 0x107a079c0f30355))) (q (q (w 0x4641db83b10906 0x1c8c552873a854b 0x31c152829d0fd6 0x6dc0f2818304de) (w 0xc2c39080bf0766 0x66c0a98119076e 0x1a063c517032e 0x269a063c0c702a2)) (q (w 0x38c42bf873704f6 0x20400381510142 0x48418780bf0766 0xedc1de830b061a) (w 0x3b544c641978232 0xe7a13dc28b0102 0x9ec39e42a58906 0x4dc063877502e6))))) (q (q (q (q (w 0x65a09bc1210276 0x31a0cbc1370336 0x65c3ba827b0b12 0x26d404341978242) (w 0x149402985b10d26 0x6c15a81191bde 0x28413883490afe 0x1dd466580c70e76)) (q (w 0x65c39e817302d6 0xc3c1d98081026e 0x54c21e83b7077a 0x6640cd82a50e46) (w 0x31e05f81190616 0x2fc06387d310c9 0xec418680810ca6 0x1faa063c119077a))) (q (q (w 0x11fc1448721041e 0x1c001873b003a 0x311c3ba83750e3a 0x4de1d9830f0616) (w 0x65e173869309ed 0x9ac69482a90e7a 0x1c84323829d051e 0x4dc39780010906)) (q (w 0x2fc1d98c470eea 0xc2c1868081061e 0x66617384f6826f 0x65e1d982a9032d) (w 0x54c135c6930f25 0x1cec5e38aa50b62 0x4dc39183b31996 0x1a8c59d86e084e3)))) (q (q (q (w 0x4b40128089096e 0xa2c4c6886d025e 0x9ee76a80808113 0x11ec4948ec5187d) (w 0x186c1aa873b0c7a 0x30cc38e82ff18f6 0x2da152c08109da 0x2344ee82a7896e)) (q (w 0xbfc04482a4811b 0x234052812d0e3a 0x2d8c436898d025e 0x10f4276828b046e) (w 0x7f44cb40898102 0x1cf413d8089011b 0x13b409b872304e2 0x133c69c4089800e))) (q (q (w 0x36cc3078c9b03fa 0x5740688d4f04da 0x8dc70883491626 0x59c14242718516) (w 0x4ec2bf81310cba 0x90c15080a1018e 0x20418780bf0766 0xd3c4c4825e818f)) (q (w 0x197431c808682cf 0x15fc30085f50b36 0x52c0b381210a26 0x1cec1a480c7051e) (w 0x65c39087231996 0x2fc1d98089026e 0xc3428b8081061e 0x21e07483b7077a)))))))) (q (q (q (q (q (q (w 0x21c39b8d3d0035 0x34bc00d40878102 0xa7200dc7450102 0x6c39140898906) (w 0xecc0a2830b0112 0x2f5c3ba4089817e 0x1c8c000872114ba 0x27c044828f0036)) (q (w 0xa9a00dc73b08f6 0x186411d80271076 0x2b6440989fb04be 0x31e21e80810252) (w 0x21c39e84d104e1 0x14ec3ba871d05fe 0x1c8c18780bf0296 0x20404483b30002))) (q (q (w 0x81c0bd40878036 0x52e30a84fe826f 0xa3c0408ed5018d 0x22404387210036) (w 0x31844d3401b800e 0x3a41f980410a76 0xc39d801d0232 0x20405f83b3095e)) (q (w 0x106390801b0e5e 0x266c043c03f0469 0x27c46280910472 0xd3c39181d708fe) (w 0x2cc055866715ca 0x1b6439d84af1376 0x1c7414780410252 0x1c00d872f0102)))) (q (q (q (w 0x277c12a8cac8083 0x22618b84af0cce 0x204144801d0e42 0x74001873a803b) (w 0x514003801b0e5e 0x219200dc3b30082 0x20ea00dc01b00ae 0x7612b87c50c32)) (q (w 0x1066fe89a709c9 0x20603a8a410035 0x2bc13f813907e9 0x27e1a2814c8123) (w 0x14ba05fc1710035 0x36a466a81110c42 0x3a62dd8928818f 0x26ea08cc14b0891))) (q (q (w 0x4a44ce843f0886 0x8b411381c88297 0x504197859c829b 0x65e0b98a7082cf) (w 0x904299820d1ba5 0x682106c17309e2 0x16040bb42278272 0x183c631847282ef)) (q (w 0xb5c099867b0192 0x39c142422d8b66 0x2ec00d40e782e2 0x8a42bd801a8473) (w 0x14fc2788c6b07f2 0x5da114c35f1962 0xbb40bf423b851e 0x1c6c1258a410502))))) (q (q (q (q (w 0x1dc03d80710036 0x2a62038c0e301f6 0x4440a986211522 0x336a120c2e719aa) (w 0x2dd4343425f85be 0x34458985b10c2e 0x1d470a40d182ba 0x37c0b88cd484e3)) (q (w 0x21b4052819c81bf 0x9ee6428182833b 0x914278814113f1 0xbec34781a084ff) (w 0x3ec57080351222 0x187c23583591262 0xcdc51a4035886e 0x32fc0a98ba28513))) (q (q (w 0x92404842a18b66 0x8ac11281510392 0x98c0b981a9015e 0x336c0b989528123) (w 0x9240a642a581c6 0x8a20a6cdcb0352 0x5cc04042298e36 0xa04103817e8103)) (q (w 0x39612580e51482 0x81e0d58a6b015d 0xa1414183510351 0xa140b581c8854f) (w 0x92649d82eb0492 0x6a20b8c1710525 0x268a149c17304c2 0x7e610b85ed03f2)))) (q (q (q (w 0x6c1158075044d 0x1894313824b1342 0x89e0cb80df02e6 0x9e0148027121d) (w 0x12014c6dd0de9 0xabe4878869055a 0x5b4299826317ed 0x7042ea86210c4a)) (q (w 0x65c06f8173036e 0x2ba0b6c2e7044e 0x66c1ca41c1854e 0xf846658d9e8337) (w 0xfd4306859f020a 0x88a082c23105fa 0x37ec4d1819100c6 0xac415589bf014e))) (q (q (w 0x6cc0948da10bce 0x25da113c2371cd2 0x71c76542b7851e 0x3400980f6857b) (w 0x2c425889ba81ef 0x23a161c129051e 0x5944de82310272 0xdc4609407980f2)) (q (w 0x23e21a8b3f01c6 0x395216ec1c70331 0xb7e14788a51b9a 0xaac351808d0dc1) (w 0x82409689771d9e 0x13b411b828b121e 0xb9c073408d8162 0xac418c8d9081cf)))))) (q (q (q (q (q (w 0x243c4bb844d1d9e 0xb4058808d0516 0xf446188671172 0x210443f87890842) (w 0xf621e8d6301ce 0x5d433f83ef11d1 0x8c401e85c704c2 0xb0c016403d9ac6)) (q (w 0x37ec49b4209915e 0x26ac76788410c2a 0xac415581270332 0xa3c15b89bb0552) (w 0x3a8445c80070162 0x219c07b803d0412 0x10f421083971186 0xe941a9403d8f12))) (q (q (w 0x2bbc28587050a46 0x113476786a10c2a 0xaac4dd81271356 0x2c414782b70562) (w 0x1cc0b281708413 0x216433f804482e3 0x5fa172c0f70b8e 0x188402d86810b8e)) (q (w 0xb9c6e980e30222 0x140c1e88dc280b7 0x2ac0ad86670d56 0x4a4198899b0166) (w 0x131c4578ac910fe 0xba40e5817b1516 0x171c5c582cd0262 0x2104003828f10ce)))) (q (q (q (w 0x283a0bfcd6300b6 0x1a142d885210c2a 0x22e40ae899b059a 0xa3c02d884102fe) (w 0x182a0bfcd63000e 0x53a174c5cd1762 0x3c4124414f8596 0xb2e145898c81e3)) (q (w 0x31e4420828b12ed 0x72417e829f0552 0x1e24058814f0262 0x60a14fc0f70462) (w 0x23ac0d48045011e 0x59403d874305ca 0x5240d040458462 0x23e17388111082))) (q (q (w 0x60c172c0e31da5 0x23c17e81e10342 0x53c02287890162 0x32b4457408f8462) (w 0x243c09081a30486 0x6c47088410306 0x1e24058808f00ea 0x8c40a7804510fe)) (q (w 0x23e16382c8808b 0x542164c28b1335 0x54c0d481a300ea 0x47c24441518592) (w 0xb262cb85cb1246 0xb3417e82a912ed 0x1a2425882c902a2 0xa2c130878b087a))))) (q (q (q (w 0x8c404780071086 0x1d40798bdc811f 0x6ac217847b00f6 0x8c402988931d82) (w 0x2c040415184c2 0x8c40a8808f0526 0x3e46ce801a811f 0x41207cc00b00ea)) (q (w 0x5ac15f817d0336 0xbc46dc410581c6 0x374c0d0862107ea 0x38c07c81050506) (w 0xc444ab40f98462 0x32b422682a91162 0x2204487812112ee 0x5240d541058516))) (w 0x12c4082816500f6 0x1e2c11880070d12 0x20b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15369674953),(1,8120885333),(2,2150150837085366486082543937691666),(3,52),(5,9195020328),(7,119860593524869),(8,562996686424023070),(10,119860593524871),(12,119860593524883),(13,9798992004),(14,16783268224416979437855405065973866532),(18,3099219652964123844614),(19,544973491754409989),(20,38085074311363110877102110),(21,16644038776),(22,16912449588),(23,109963377614902),(24,9372085500763611988040),(25,1126024165750628404),(26,347127895764719844133232931197197155893288),(27,594283158466672309414565298359),(29,69219341984059481622904965),(30,5192928284126082039630011724406869),(32,2535568627544873253182474316955678),(33,18777414474048471445079018092441911349),(34,191585238100803033996288575381962897350009183663464488),(35,4464391319804625461255),(37,262464748901864310168371920935),(38,77078245408407343477538950),(39,562997787881832501),(40,131947569946654),(41,139649050722388),(42,140202094755926),(43,249),(44,37783101218967275560091677),(45,77380661380299579030814761),(47,65289927318523849020047414),(55,69827377405982),(56,9408812373322373718164),(57,110510113611816),(58,9195003944),(60,77077913236390933330698280),(61,13490004008),(62,8523364146483743998084),(63,1207024624592855044),(64,8523364136588206456872),(65,77078356016770753403199529),(66,8523849781),(67,2150148362716445149295238034038788),(68,563005484463366197),(69,139102516093015),(70,164714279950016647324077080819438209703942),(71,42540448223627141639607834080126640168),(72,571997214337979086298971283496),(73,76472528052456169189990562),(74,896314743211597958),(75,1966243),(76,1491011),(78,37783396389383304949039133),(79,2150190464163683073838761944072196),(80,71335183677961896652873934),(81,72543961847007210101178409),(87,1044926384022028328),(90,4612194980714376503341),(91,3099179116718851145732),(92,116561655078984),(94,1085478022256066600),(95,824250550828695592),(97,532378599941145806468939718711),(98,7859209280796557885492),(99,9408879927316046078102),(104,77078244836378712948006953),(105,1393961290351249271869179787538116998861234204),(106,3209985700644520271879),(107,93547158655446499615967799774044585943688127980019740),(108,139650190983199),(111,140200014569512),(114,8486470648441458442281),(115,1148536114761490472),(116,172883715414947215111206113860832301891628),(117,77077913371533560258298018),(119,9408924972660920344783),(120,9408816859327868715048),(121,1044931881580273704),(122,9408924972110157897929),(123,1335420),(124,5192925808548235058925092465819688),(126,36874525164759746403885085),(128,9408807852128613974068),(130,628950013406961968551266017320),(131,123615616863447787264712722),(132,16979255381),(135,2576175541549990442253218965110842),(136,140200014921878),(137,9298140916629932490885),(138,218259904036963),(139,224307217989731),(140,3984951634066866995220),(141,1117010915222388856),(142,563012081533165641),(143,1139543212245459132),(149,4686036006804967260237),(152,140200551743609),(153,544969643463712790),(154,10773348927599370608644),(155,860287595594170409),(156,95118829854760),(157,125905692565544),(158,76775645018628801344118832),(159,1139528365683712054),(160,125905155432488),(161,2576128488947132086507191679770668),(162,16174571560),(163,20771337580030681127386425495774412844),(165,31133566480231192395685929),(166,596757224566015142690764685352),(167,1148556459619246133),(178,132506789158952),(179,5111761501465224981105808101122088),(180,10847144912193109417993),(181,100617059360808),(182,9408879926765820330024),(183,127005338427432),(184,1085478023396909096),(185,127005875298344),(186,127004801294376),(187,534854476883373738474351271977),(189,819750800901324841),(190,100616992293014),(191,42540468503560861633629297070907760681),(192,68177841971287),(193,1035927981531652230),(194,9150666052579048063017),(197,68727060734025),(199,2066251531580122259463),(203,1148544910854864936),(204,77380661380307825703968930),(206,4381527874628892867554999982809141),(207,972894630654926900),(208,792724804889280552),(209,1044931881714614312),(210,9150666052578913615913),(211,8892371100950639321293),(212,1044931881714384936),(213,1044931881580167208),(214,138552692867145),(216,8560329705974398378119),(217,454896551404675113),(218,1436706559140151340),(220,76170222796995589455650866),(221,16107765841),(222,9408924972660920082594),(223,2535563662182935433296210846433284),(224,8560113500202573299752),(225,144296839129421340108702620626270984388612),(226,117112082866309),(227,1148557009375174818),(228,102266259734690),(230,62127776047141),(232,572019281995890735),(236,454893802491289620),(237,12396716471273719922704),(238,16107044936),(241,1080990918659203204),(243,68726724927517),(244,46734412161094),(245,8855477605105967636676),(246,69825900978223),(251,1135007165749575733),(252,37783101282012172315385897),(253,272365549059270748956002738214),(254,544996581498593327),(255,837769598262722613),(256,596759038729724023150413791284),(257,33853944789819433645621292),(258,277331515718263861816842534956),(259,70126183859667699789512744),(260,11053788212023427829510461250848036184078936154118),(261,62128111460369),(262,628946084066479765022903296040),(263,3911173669917072728105),(264,623994323872435741429807521925),(269,16107765852),(270,563012081197359145),(273,33853833920188962826453008),(274,11879702568),(275,20106845328596277705425901093080342557),(276,76775645023141755679858889),(277,11879686184),(278,4381532826993512918884513342726175),(280,16174686248),(281,802222928558244474498472001585),(282,2150148362716445149295238034014212),(284,117107988676740),(285,534854476883409773871459901481),(286,262462028744987703457804894212),(287,1040412),(288,9445881484259651018853),(289,132506789388328),(290,128108608659496),(291,12013690932),(292,9408663730892552978472),(294,128108474212392),(295,4612240011762847883309),(297,262470492295739760873408970758),(301,454910295367131141),(302,2555846071786624006220452909531158),(303,1148544913002537143),(304,132506789404712),(305,128108608430120),(306,12214853686),(307,9150666052579047833641),(308,17047142454),(309,1148550412104032422),(310,4464575966839457521695),(312,972894627567804456),(313,55529901105197),(317,69521204589670400892715175),(318,9408879927867479810249),(319,1040457422299242536),(323,8560257634635324358696),(324,8449581681490282053765),(330,16912310364),(331,572024229798363183),(332,8120639529),(333,11602052044980465512154759361256157945656364253228),(334,8892303531561723658280),(335,2854842515301749579654839908335128041987940392),(336,65289927183382874245963879),(337,76170148955968402507604018),(338,1040449724912951336),(339,70124449793667727749087272),(343,170161290184056315065168550072900196139026),(347,36573400627091052324790292),(349,37480611392548597035008028),(350,1148557009375502498),(352,17614137148688570892724096254611988486),(353,4464566976132877197341),(354,70126220951342822477824135),(356,5192923329041046992438626526560418),(357,544968543952085028),(362,4685936896273862246447),(365,1432213954964668446),(366,77380661434357071364939938),(367,5172640916112701248654971790336041),(368,140204712583341),(370,5192928280801130274909892851982470),(372,633902378027490730761478856880),(384,262473514794756239832910438404),(385,3689691127350883926025),(386,17613995154482023720002075248344350724),(394,5172633489378680686613728836370566),(398,3136216739298283003933),(400,11953940561512800755716),(401,11953940565911115702276),(405,125357748215893),(408,3726625148993387438100),(410,959380530956247174),(412,954875284611965060),(415,9445818459157327061168),(417,8389238857),(423,4612100382582213353508),(429,4516045194556569908258661319476825997241892868),(433,131956026753228),(439,562980743303897108),(440,1035941177416278150),(441,1035945575865442438),(444,1139543212245262498),(452,544758000333999643854560608308),(453,1085494519158989007),(454,584376917478918245403633942665),(455,1117010914148548680),(456,170161456479584663999728471862468642512942),(457,860254052972666902),(458,77380624486820780614983845),(459,8322211925),(460,990910679572848773),(461,77380587633869427754631340),(467,68725181661204),(468,563012082606833700),(470,15053020595190753755202),(473,131951194325124),(474,14647097636781151133702),(479,6241820702),(483,1135023666544484406),(485,68727664648261),(489,13429734148748914237484),(490,124807321936022),(493,140204713058511),(494,314474553079791144735989055541),(500,62129655373895),(502,62129655373872),(503,8892375605649576943782),(522,117111478468741),(524,539028040540329225041730897541738329587716),(525,1144031961552691253),(526,1393950400152331905856116058273194488789041156),(528,16913170525),(536,122106119953543011462660140),(537,36574175367821401210085417),(540,1017935026518900883),(541,1139542661952872654),(551,116560447119414),(553,77078356133924825378439330),(564,212951378718400715111855800341),(572,118761685926035),(584,139646433206357),(586,37783396366866407129153565),(589,2693476862731758125063),(590,574473094970082798742581878982),(596,1144053407936053374),(605,562996686222499860),(610,138553297944785),(621,14832795855),(622,7181353014),(626,311992929754936902669436469278),(633,15436906723),(635,77380144821912175702892706),(636,1040450275608510599),(640,574473699433001609407595872390),(642,88860217165247047841144838),(643,1076464776828543126),(645,30225949719762040749342724),(654,69826370822199),(659,7181492294),(660,2150183033198864486649485104529412),(661,6087988544859135189012),(664,127008023060630),(670,802222928558244474498941788230),(673,262473816915431588309997264925),(692,140203907670199),(698,139102583947294),(699,310779163835703301),(700,47834259382294),(702,97314363261001),(706,6571780518676706570057120712589385),(712,13429734148748914294828),(714,307042076661112988414421516332),(720,2292174759634423089817366191833094),(721,139651399532669),(725,68726725189652),(727,77380661434343326463181007),(732,69826572550223),(736,819701865049923605),(737,972894627433152581),(738,252230719546728493),(743,1040400),(744,144296839372810255352965477643950070579204),(745,118211795869897),(751,631421964071150937843950780578),(752,1035948325315731656),(753,140204713058466),(755,2066283061725920305188),(767,631425591254541697852643811367),(771,9408681751339047633058),(774,139104395952301),(792,117653918892105),(794,1040449725718405255),(795,571997517233665424539738456211),(804,1139543211641258146),(806,118210990424247),(807,571987392802971689),(808,70126220901799928511668391),(818,131956228104398),(820,8389304397),(825,77078171648469690242531448),(830,118211795779636),(831,140754603065563),(836,1143983580289343509),(837,1148557009375428770),(846,1751936540138848260),(848,1769950938648330244),(849,1787965337157812228),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,722987209224468274106188791845),(856,15089760920264280948740),(858,3350797),(860,21103644531929143198848045331077283846),(861,8892375605650314879142),(865,1416241614121194212421805985906661911161045022),(867,3350811),(869,140200551743650),(870,3252517),(872,3350821),(874,3252519),(875,3285287),(877,3350823),(880,1783483730447679532),(882,1819512527466643500),(883,1842030525603495980),(884,486444287844851717),(885,3350833),(886,14942340130748496445506),(888,4058770141607484596265),(892,136347495669845),(893,68725584339004),(895,3252549),(899,3252551),(903,14610298737421724516418),(905,69215467793950251789131793),(907,3318097),(909,127008023060627),(915,14430150854),(918,7583932445),(925,963850593599782998),(929,77380661380308926490812592),(932,140754602909886),(935,38387305896886002583240710),(948,6715182364560563028020),(951,571996608583481896766594908208),(968,1148557009375043636),(971,5167980573),(986,1837528577592639554),(988,77380587593325485431103688),(991,67793163363561775000773786327532978220),(992,2474706541639984282934696663859250),(993,68726255427661),(994,2048731366867665830776191452520454),(1000,118211795820679),(1008,68726255132717),(1009,68727664713788),(1014,1040457422434017446),(1017,968391031362986036),(1018,120960709206068),(1019,8389353532),(1021,116558232870965),(1026,9150125539249365631007),(1031,901254202544546668358113001492),(1033,3726548580653097984041),(1034,14430052487),(1035,68725651234869),(1036,2515281252579320665372557937180694),(1039,33853944789817235360546820),(1041,121510396870729),(1043,21104030033901338507432948574762401812),(1052,7181492262),(1061,1117012568181407864),(1065,1134975281522974741),(1069,1153061709319733410),(1070,5704884297),(1072,4686017978109585170463),(1078,544968543952085012),(1093,102266125434927),(1118,32039338422156341312585759),(1122,170161290184051364816205585569282032697352),(1124,9408979020804318355618),(1132,563009333223923780),(1133,572025879736918108),(1134,3800344561948100444182),(1136,17114259603),(1138,140754603065555),(1142,64076278551380629039538229),(1145,5704908829),(1146,16913244367),(1149,3800344565246702575657),(1150,76472380356886046662705236),(1152,14363033684),(1154,141295700902008),(1157,454910297179234340),(1159,544965795038658580),(1167,4706083593995028985776417889378436),(1170,954857687459168340),(1171,544965795038674966),(1172,262470492037476332793191841836),(1176,7933005284632488460420),(1180,1153061707843035311),(1182,68725181653069),(1183,77380660758723107337199657),(1184,8560262140434176327816),(1185,2066283061725517570055),(1188,117656133484617),(1192,11601884781222373273130096394551459177497670959124),(1193,116010759012502),(1195,9335137994714465665188),(1203,68727664451613),(1207,4464566959640202780692),(1208,118756382793749),(1211,3394583748519991353364),(1214,140754603188462),(1215,32039670540121858879045636),(1218,7583998029),(1221,564566552341255224669725327508),(1222,270246767659229220),(1223,11990861078954968186946),(1224,16644751480),(1225,631425591254555267487008948396),(1228,508963389318815791),(1229,279253966913970214),(1230,463926291520200745),(1232,77077359874610465344946338),(1233,3726494533608741871654),(1235,69827377856604),(1237,46734747541533),(1238,69827377725500),(1239,8855464076159572877366),(1240,7584055369),(1244,563000536660934676),(1245,3394583746320766631956),(1246,140203907186850),(1247,2454434025279486026121456887504902),(1248,8412616117598292582454),(1252,9408924972111030050978),(1253,62127306489864),(1256,9408924972660920287408),(1257,62127306489924),(1258,1753215),(1260,13422485576),(1262,68725651431484),(1263,68725181546556),(1264,2292164849161604518157858751168516),(1265,3136252768095167610900),(1269,98531217821736868141146180),(1271,15053020596840490975298),(1273,117653986000981),(1274,3800281511003427250198),(1275,14228119636),(1277,37782658519624205864443945),(1292,16912474236),(1293,14228103261),(1294,563017031214735452),(1295,118761685950614),(1296,563017031214342189),(1298,2080855),(1299,14362337366),(1301,2080982),(1302,954810955395948567),(1303,139652204519508),(1305,990910679572709445),(1306,972895731307806868),(1307,32039928803546089866297350),(1309,5192923292768438699446070352977961),(1311,9445818464106941358256),(1312,118209782268051),(1313,495452589698629654),(1326,3800484173536549052457),(1334,1148557008704086178),(1338,8855473099851636269140),(1342,108307264643080),(1343,508946894630821896),(1349,1148550411634647206),(1350,495452589698654246),(1356,60480052568102),(1367,62127776063527),(1375,1116992766971650089),(1376,9445881516148173144226),(1390,37783101282014371540017193),(1392,9445881521099331387598),(1394,563009333827960868),(1395,62127306473480),(1399,2150190453584585897409895756611588),(1402,954832945628569655),(1403,15053052129185043718210),(1404,62129789771853),(1408,7584178224),(1410,9408965508352879984802),(1411,6107603012),(1412,1153060606586691772),(1415,38085074311364760010285086),(1418,123315045795675641995731010),(1419,972895731106570441),(1421,262470491963644316103228096543),(1423,17114833086),(1425,572019281996062790),(1426,4058747601066339524646),(1427,463901551636127791),(1428,62129789829193),(1429,1712220),(1431,16912310332),(1432,563012082606972964),(1434,14831656977),(1435,8389484636),(1437,68725651234845),(1438,69827176046639),(1440,140204713017532),(1441,1148557009375166637),(1443,307042983687519092713074475052),(1444,1040450275608510665),(1446,118211795820694),(1447,140204713058542),(1448,7181475876),(1449,140204713058494),(1453,15053020595190955081794),(1455,68725651152941),(1456,2515298598550835422096582739853378),(1457,3800470662737666916359),(1458,56631627227183),(1459,9408974517205159870566),(1461,59380540940324),(1462,262473817100029646078455365636),(1463,14647106643980540108804),(1464,56629546852399),(1470,486445391383535689),(1473,55531578957860),(1474,91816133935174),(1475,17047617648),(1476,141295700902000),(1477,140203907670206),(1478,8781695141208057897161),(1484,108312969494662),(1485,252224121671426053),(1488,9408924972109151125670),(1492,124801348304932),(1493,138553297944773),(1494,9298140916629932490900),(1495,1085497268072390820),(1497,495452590436966473),(1499,9445818460806795624557),(1505,140203706310846),(1506,7969961829224622252167),(1514,54432000286740),(1515,127008023158985),(1516,72846304000439192561197192),(1517,9150670547930928717944),(1521,17047388244),(1526,1824027675187576898),(1527,1783495278541242434),(1528,1080995317645107374),(1530,563012082606932016),(1532,8389238801),(1533,900766659550552085),(1539,6174613521),(1548,574473094970082794893887996036),(1550,72544109439018734414512264),(1553,9445881522748598829262),(1557,8523368657781697724548),(1559,1148557009375371469),(1560,1144046262788169902),(1562,67),(1563,15053052129185177813023),(1564,140204712960162),(1566,8117526774611486638166),(1568,727939875633203098366972854311),(1571,9408924972110828871878),(1572,77076031326187203961782310),(1574,1076486768202145926),(1575,968382783818195111),(1588,972895724394831955),(1597,463918595878494230),(1600,140204713033918),(1602,972895731106242695),(1608,118761685434515),(1609,508963389319012425),(1610,7584055313),(1612,170158797759864815615706548080821821030404),(1613,391843957598109715),(1614,563017029335531597),(1622,454914145604149268),(1624,1071983720276877513),(1625,990910679573217413),(1629,1026875696326549525),(1633,37480611392548597034950684),(1634,9150634525732254580777),(1636,1144046262788145343),(1637,14430150839),(1638,279808000370424893023302664236),(1640,1153061709118578919),(1641,454910297112125460),(1642,140200014823574),(1643,1148557008569884834),(1648,97926681115946059326627910),(1651,1040450275608510671),(1653,118761685926023),(1654,118761685950599),(1657,1148548759615365286),(1659,4464382312055480492051),(1661,688320656035441644330211852306),(1662,20771641885506934479092479140827562013),(1666,549493036112338997),(1670,14430150806),(1671,17114833079),(1672,1153060607593439420),(1674,138003206561927),(1676,4612230984222426505236),(1685,116011228913830),(1686,139652338728991),(1687,68724375920657),(1688,2576128490155799620174094440783916),(1690,508946894765236241),(1691,15089819494550180372486),(1693,120411020517574),(1694,69827377405981),(1695,563017029805056045),(1697,4612100380382988746797),(1699,13422813256),(1700,17047289928),(1701,15436079206),(1703,463904850171043881),(1707,140754602672239),(1709,68726724984861),(1713,16913186940),(1714,119311306784854),(1717,563012082607030308),(1718,17047683192),(1724,138003139313814),(1725,9408911452513974599830),(1726,1044962120431427623),(1729,14905446626656480772125),(1732,118211594469399),(1735,2656412220204165152772),(1737,62129789542448),(1739,262470492037476332790507159556),(1740,508946894765236231),(1743,9445872506201615990972),(1744,3726494533608876089364),(1747,1153060608667254963),(1748,118211661512887),(1750,140754603163831),(1752,4612068857384821760029),(1753,4611938249146934599721),(1754,118211795378312),(1755,562996686424023069),(1757,1085487370991116421),(1758,120960574890117),(1759,1022421581635739802),(1765,118209782366374),(1768,752135226389880885),(1769,118210252169382),(1778,3800484189480675614761),(1780,68726725238869),(1781,486445391383273513),(1782,4612194981816908029993),(1785,1035883995092918293),(1786,562982392772861988),(1789,2150098843603716459575852614696964),(1790,8389492827),(1791,68726724976693),(1793,62129789599789),(1797,67627347927078),(1799,125351506649129),(1801,56631426015279),(1805,7969898772232433369169),(1806,508950742452011053),(1809,100617260728470),(1810,252227970163449861),(1812,1148557008704340130),(1815,2250755003313461444644),(1823,9335169515514951745656),(1824,4464494902046164852741),(1825,563000536124137532),(1833,16912449623),(1837,16107003977),(1839,2066274051777483743252),(1841,1040432130780577942),(1844,3726494533608875991045),(1845,1153061709319823567),(1849,311992928758700118952527511581),(1850,712732),(1853,12214526006),(1855,126457259802705),(1861,77380661150554418940788758),(1872,1148550411634647175),(1878,37783101282012172315336733),(1884,309519165997490707126494281757),(1893,1148557009375502524),(1895,50583239294995),(1896,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc03d81c50185 0x9c406489268187 0x36d40d0801b02a6 0x29f451a414988f6) (w 0x6c3b280bb0826 0x22040a4806100ea 0x224c23d8ced0186 0x3e4421810500a6)) (q (w 0x1860038231011e 0x23e094890b1475 0x3e61bc853b0591 0x4846cf8b0912ad) (w 0x165c15b89bb0552 0xb0c25880b11162 0x1aea082c28f087a 0x32b20a8c26102de))) (q (q (w 0x22ac3c284b10162 0x39ac229419b800e 0xa4e0ae8b2484e3 0x3c00a80190035) (w 0x34009801a801f 0xad418e400d802e 0x2c03a801a8027 0x77c0f281aa802b)) (q (w 0xa9c09c80be802f 0x2fe12580148033 0x20ca0efce5b10ed 0x41a0f2c8310006) (w 0x2b9a083c0ab088a 0x32c35582530042 0x21b44878819019e 0x135c25889ef020e)))) (q (q (q (w 0x9bc04c84e9099a 0x92e20882370516 0xaea153c1cf1c39 0x11b215fc2cf05a6) (w 0x1a1430f8d15189a 0x6d416c42c98d06 0x104422784e8836b 0x6aa16ccd0f107a)) (q (w 0x4e41158621062a 0x6c00a82490502 0x39c47080e31b52 0x25c16c884105ce) (w 0x21fc687882e85d7 0x92a175c2eb05df 0x68a178c7850f02 0x158c4cd822b02a6))) (q (q (w 0x2c7c61c82cd0262 0x1c14580970c56 0xbc4058890f0242 0x324c12942f1800e) (w 0x10a4213844d16c6 0x26ac25880b10c2a 0xbc43d487a50ece 0xbc6003828b046e)) (q (w 0xaac15889990dcd 0x26ac18e8c370c2a 0x7743cd87770172 0xa2c61a82f110ee) (w 0x1e8a178c00705d6 0x22d445988750496 0xbc6175800705e2 0x21fc17cc24b0f59))))) (q (q (q (q (w 0xbac17888cd1186 0x12bc64a42eb800e 0x12ea178c7850e7e 0x1c17882ff8162) (w 0x33c0b188dc85e3 0xbc41754307869a 0x113c16e842085d7 0x32b441a42f18d26)) (q (w 0xbf442085c119ae 0xc2634980070332 0x71c01e8045053d 0x51400382f10612) (w 0x11617586930462 0x1a4c43f82dd105d 0x1161758145008a 0xa7e3c482bd0ef9))) (q (q (w 0x13a451b83770a4d 0xa7c05884b1089a 0x217426b8b4716fa 0xbf409881cb099a) (w 0x1e2216ec6930bca 0xbc615481c7063a 0xaf4258808d0f41 0xb743d687a50ece)) (q (w 0xbc417e82cd008e 0x23ca046c28b0d26 0x2c6a16ec77f1cfe 0x113415588730636) (w 0x2e415e84cd10da 0x21fc3cd8bfb0eee 0xb740b0808d10ee 0x4c40e582cd1336)))) (q (q (q (w 0x1a4c14582f105fa 0x51461a8007008a 0x6aa022c2eb0462 0x54046c2490032) (w 0x1df447080e30486 0x1c17f80890ee2 0xb920a2c231028a 0x51441782e701ce)) (q (w 0x19a43df40e78d26 0x2241838a371a6e 0x1dfc3b3878109ae 0xa2c6db82a31a86) (w 0x179425780e7046e 0x194c1758c35000e 0xaf43d04045808a 0x29fa073c0f70f5a))) (q (q (w 0xad462440f780ce 0x22443bc842102a6 0x20c416c82e71ba6 0x128442d4145910e) (w 0x10443e5868d09d2 0x586022886f111a 0x2b9c010801f121d 0x108467e4021804e)) (q (w 0xb6644888490ef2 0x221c437814502c2 0x6b20a2c045111a 0x1a4c3e58199038e) (w 0x183459a875282c3 0x1f2c33a81c711fa 0x2b40538d96835b 0x224415a8d190fee)))))) (q (q (q (q (q (w 0xc1c26b8797035a 0x212444487790f3a 0x584418828b0462 0x1144378887028a) (w 0x27cc3184045800e 0x516022800310e2 0x17940b0c00300a9 0x1140a28900835b)) (q (w 0x4840a981a0808b 0x229c5b58a990426 0x5162b785711602 0x30e216ec4af1371) (w 0x11e449842e5812e 0xe8c1d0832f006a 0x25c21084e907fe 0x1ec12682e508fe))) (q (q (w 0x82c3aa4035808a 0xc01a82eb8ef6 0xd6022837503ba 0x108c3468b171845) (w 0x1dc417f89ab1082 0x243c065881885e3 0x2d8c69b86a310da 0x96c27683ad0e1e)) (q (w 0x1d9c3be84cd09ae 0xc264c282370516 0xac42138ccd18d1 0xc2418e89ab0556) (w 0x194c158c28b130a 0x13b44cc841c8613 0x350c202877d04b6 0x261415884e91b6e)))) (q (q (q (w 0xc2421082370516 0x1ec0a2847f06ea 0xdd40ee82f1008a 0x11423f80350132) (w 0x2db41668046828b 0x135c09788b9163e 0xa2c48782ff0962 0x22943d18df30efe)) (q (w 0xd40a288b3106e 0xdd40ee800305d6 0x8ac0794035808a 0x38c03882490032) (w 0x25c03d88e108fe 0x4ec303888a8033 0x147c28a81530096 0x196c666857f0a42))) (q (q (w 0x184430a84270796 0xe9c15682b30622 0x12bc13782dd089a 0xb9c32680448097) (w 0x2940254071806a 0xb9400d8d6302ce 0x25c03d88e101be 0xdd40ee8c35006a)) (q (w 0x1c400188971132 0x1122025c045049a 0x2cc4331861104aa 0x2962578a1d0b02) (w 0x22540528d0f1ac5 0x1c401a80030096 0xd6022837503ba 0x1404076822b0491))))) (q (q (q (q (w 0x50419781670356 0xd601a80068097 0x221c41882e505b1 0x1141ba81dd006a) (w 0xb94025801a80e3 0x1ec47080df0032 0x1c400cc24d012e 0x33dc351404b808a)) (q (w 0x1c6494870f0556 0x1e7426b872d099a 0x1de473489bf025a 0xa2c11b899916c6) (w 0xdd40ee88491112 0x12c44284ed008a 0x79a052c035110e 0x343c44880ed8b02))) (q (q (w 0x77405288310ef2 0x12c442804506ea 0x26f201ac007006a 0x2edc08c404b8276) (w 0x12c41a84e907fe 0x6ac2e0844f0242 0x8c4022816500f6 0x12e00680350d26)) (q (w 0x166c0d5838d0a29 0x3c21a89bd0276 0x5941188743067e 0x25c413b40a58d26) (w 0x6a40908153121e 0xa2c03d847f0356 0x8c4079c165046e 0x12e01a80450096)))) (q (q (q (w 0x6ac2e081f70a55 0x13a08cc3c700f6 0x46402a83970516 0x12c02a83970212) (w 0x8c402281650bca 0x38c046404b806a 0x594027c07b11c2 0xa72046c00d0462)) (q (w 0x6ac5cc81e101e2 0x5c40b2807b11c2 0x234078c3730462 0x1140b881650e86) (w 0x8c4349800d0332 0x112025c04b006a 0x20c401a823101e6 0x12e02589010096))) (q (q (w 0x5c40cc804f01e1 0x8c43a1800d0096 0xd4349804502ca 0x2040e04035800e) (w 0x13c40d8817301c6 0xcbc03e4045848a 0xd7c131807b050e 0xd8a025c7ed02ea)) (q (w 0x11fc69d827d1282 0x2361af826300f6 0x27042e0844f0899 0x16c410985f081e3) (w 0x335c5368c8105fa 0x210407884110d1a 0xd4006883d105e 0xb9c0b98dd281e3))))))) (q (q (q (q (q (q (w 0x3c601a80f101e7 0x3cc07882ff0ee1 0x16c42be40f1806a 0x1a345368c8105fa) (w 0x32c66987a081e7 0x278208cc0ab0852 0x9bc04c80210822 0x266c02381330232)) (q (w 0x2e464a87508233 0x335c08c412f90f6 0xa2c28b80f3059a 0x3cc0ef82f881e7) (w 0x3ce006803501e2 0x233408ccc390335 0x30e2079c00d01e6 0x3cc0974145801a))) (q (q (w 0x36dc0c5878481e7 0xa8c07980f10516 0x8dc14580f30ca6 0x3c601a808d01e2) (w 0x34ac31282e11341 0xb9c0b981971272 0xbac44e40f38d1a 0xb72097c0f1072e)) (q (w 0x340b685c103ee 0x4bc32980f1006a 0x39d411b81b882cf 0x59c1458db70ca6) (w 0x3a078c0f1025e 0x171c349867f01de 0x1a4c51f81ad01df 0x3c411882610b8e)))) (q (q (q (w 0x28fc07740f1806a 0x8c434985c704c2 0x3c60788006825f 0x266c02386d50a09) (w 0xb3439684a70e1e 0x104458f84e909ae 0x145c046886f0f3a 0x1de444688491112)) (q (w 0xd407988310516 0x3c448080f1001a 0x5cc6e9816c81e7 0x864494416785ce) (w 0x16045fa80b51bfe 0x1bfc38389eb0646 0x135c1a184a50e1e 0x84208828b09d2))) (q (q (w 0x104421084e8816b 0x3cc446808d10de 0x1de20bac0f1006a 0x5d44418197892a) (w 0x3cc44881671062 0x3ce0788035001a 0x6f20bac035025e 0x66e1308199801a)) (q (w 0x22420d6c03501e6 0x98400688c9032e 0x5d4441803501e6 0x3c607881ad1062) (w 0x1a079c00d02cd 0x141c58240f181e2 0x313a0b3c1b705da 0xa14140868717e2))))) (q (q (q (q (w 0x35e4341416782ce 0x24fc16680c90682 0x2c7a0bacd4f13ea 0xd346cc4197859a) (w 0x30e404782de835b 0x194c006868d05de 0x12720d8c19701e2 0xebc1ac83f908fe)) (q (w 0x30e4611897d030a 0x1a34078800d0c56 0xa3c0ba41b18362 0x6e608480830d1a) (w 0x1e8c45986530495 0xfe424e42198372 0x25f40c283af06b2 0x1a340068c391846))) (q (q (w 0x86443a847f0497 0x20c31581b10372 0x22aa084c0f10212 0x22d40ee8de51872) (w 0x426078800d0212 0x6b426b84cd0581 0x4762578c35023a 0x47445787130ec5)) (q (w 0xc26e828f1bca 0x36dc3bb411d81e2 0xa3c084811d10fe 0x11fc178411d81e2) (w 0xb9c32641b1823a 0x1eb208ec11d0362 0x42408e80118022 0x1dea08ec0f1051e)))) (q (q (q (w 0x4746b181b19b6e 0x3c4001828f0212 0x22e46db877e823b 0xa3c084811d0373) (w 0x9b40dc411d81e2 0x474078828f0212 0x187c1a080d0823b 0x42068c46f08e6)) (q (w 0x4740788109051e 0x4766db87848023 0xa3c0848011119a 0x324068401181e2) (w 0xb0c3b840d193ea 0x4260788145106a 0x4244208db70ee1 0x31a084c0f1051e))) (q (q (w 0x44063c0e305ce 0xd1c1c141098212 0x1df20dcc40300ca 0x3c40a2868d011e) (w 0x3240cb8132811f 0x4404787770a62 0x104428540118212 0x3b442748985024e)) (q (w 0x12c4161890f089a 0x8dc14789430162 0x23c0088788811f 0x266a008c10901e2) (w 0x10446fd84331ce6 0x65e155828f1cb6 0x1d9c16181450f41 0x4600887ad01e2)))))) (q (q (q (q (q (w 0x10142068b151931 0x250c0c584e90d56 0x2cdc7208237186a 0x51614784af1da2) (w 0x62e156863f0fc5 0xa411a8217031d 0x62c6fd899b124e 0x12bc59b8ed1028a)) (q (w 0x118433a80111b66 0x390411b828f186a 0x7ea008c0f10212 0x5540fe821705a6) (w 0x1b82084c237051e 0x30d476886a3102e 0x3408c81dc828b 0xa3c08e8011119a))) (q (q (w 0x20c008c01101e2 0x6c208cc0f10006 0x358c0788003051e 0x4600380110232) (w 0x8f416782d30dc1 0x47603281908233 0x59a0c7c3431179 0x44431082e7018e)) (q (w 0x20c4063c00d01c6 0x8443741678022 0x32c4df8531016e 0x4a46d081550192) (w 0x2214443899b0266 0x2c7c61c8175059a 0x1a344248889001a 0x1e74146888d1286)))) (q (q (q (w 0x44003823701e2 0x179c4df417582ce 0x1d4a0d8c28d046e 0x2224437826d016a) (w 0x28a05ac88d1092 0x34444381e30422 0x2d423f8891111a 0xa340ba889108c2)) (q (w 0x44003816701e2 0x49c5cd890e8147 0x27d40ae80cb046a 0x8dc14689431a9e) (w 0xb142ea817a816b 0x32c43f6853f09e2 0xc440f540d1864e 0x44051879c82cf))) (q (q (w 0x16041f483908147 0x44480417583f2 0x2dc15740118146 0x28e147823701aa) (w 0x64a05bc1271b1d 0x135c376417b9b1e 0x278a0fdc4cd10ba 0x84609380b30aee)) (q (w 0xf210ccb530021 0x374c6d48c8508fe 0x3c410c884100b6 0x179402a86751712) (w 0xb3401ec3970022 0xb43c881008433 0xe5c02a800d0ed2 0x40600885e50cea))))) (q (q (q (q (w 0x183c0918e130369 0xe9a11ac65f069e 0x384c0c6861504aa 0x8d415981b515de) (w 0xa3c76882110316 0x135c1024235895e 0x198c1a783cd0246 0x8f625789df0df6)) (q (w 0x109c26b849b04a5 0x16ac1d3844d103e 0x7d40c6812704aa 0x8f415982ad036a) (w 0x12bc1478ed1186a 0x7d415981b4847b 0x4a44d189fb1bea 0x19d414784af047a))) (q (q (w 0x137400885e501e2 0x1e820dac00708c2 0x5a211ec7951392 0x4a44d1819503ea) (w 0x5a411e877e82d3 0x440068c35046a 0x1bdc36b846109ba 0x36dc33a81b505b6)) (q (w 0x1c10c80f1051e 0x5a600885e502c2 0x198a0dac0ab1bf5 0x86625789df07a6) (w 0x3446182bd114d 0xc7414f42358022 0x44078828d001a 0x12c476786a8847b)))) (q (q (q (w 0x250c15f86e50162 0xa34137809905a6 0x39c14882371c82 0x440788235047a) (w 0xa445a881b481cf 0x6cc094896f1346 0xa34137809901ce 0x6d607881691c82)) (q (w 0x340da81cb1581 0x442f286751712 0x2d4c01641b5859a 0xb3400881b5046b) (w 0x3b447208086836b 0x64c14682371b66 0x3b446d98dfb124e 0x26472082370316))) (q (q (w 0x194c257829504de 0x1ab42f34087851a 0x1ca440f86a70da2 0x3894309863f0e4a) (w 0x277c10c866313ba 0x12bc14a89b90cbe 0xc8211ec28d0ca6 0x24f437e844703f6)) (q (w 0x13a435386e5060a 0x9bc04c82d3021a 0xa3432984af052a 0x203c2d541fb8522) (w 0x18c0ed4253895e 0x2a434e835b0cd2 0x1ca437782b904a6 0x1b3c36886cd0e2e)))))))) (q (q (q (q (q (q (q (w 0x6340c981350d92 0x9bc04c81fb161e 0xa3432984af052a 0x1132054c23d0522) (w 0x1b209ac5771c4a 0x56c27486af080e 0x6340ca86a7028e 0x18fc18b84fb0bce)) (q (w 0x197c4ef86630c26 0x194c14a826f0132 0xa343e184af026a 0x26416988bc80db) (w 0x2c1a0a3c29104de 0xfac02084e509f6 0x51c587818d09d2 0x26405487c300da))) (q (q (w 0x21c329829504de 0x10614684af026a 0xc0438184070d61 0xa54274837d0642) (w 0x13a2036c653095e 0x56c036408786fa 0xf340ea818d032a 0x4d44ef86fb0cc6)) (q (w 0x1b2054c28d095e 0x56c25784e9127a 0x6340ca8de911b2 0x4d405481d303ae) (w 0x2b92036c28d095e 0x10403681250b1a 0x179433a8461095e 0x6d40b480f10022)))) (q (q (q (w 0x10600885e502c2 0x18541e583030a45 0x954224844d0c22 0x268c0c681931892) (w 0x3b44108818b15de 0x30d43bf84af051e 0x1374078828f1b6e 0x1c0088b8b0006)) (q (w 0x3246bd406d807a 0x23ec13c85b10682 0x1a12054c15d0526 0x2e245a980a916ce) (w 0xa3400885e50cea 0x3b446fd40a981e2 0x264146899b0316 0x194c257829504de))) (q (q (w 0x4d60038e41024b 0x104078806d0152 0x2a6173877080db 0xaf466882df0586) (w 0x2e24078800d0c8a 0x40400885e50cea 0x40417388408203 0x51e03680410203)) (q (w 0x3c41478db70151 0x1b60368147000e 0x2a65458ea1026d 0x4400685e31171) (w 0x5fa09bc0f11a9e 0x25f4472847506d6 0x4cc06481370b8e 0x179433a8b8901e2))))) (q (q (q (q (w 0x4d409bc0070022 0x15403680f10082 0x1b600180110bca 0xd3a09ac1010079) (w 0x48c09a84af0566 0x10400380f1051e 0x4dc02a413580da 0x4de00180110bca)) (q (w 0x26f20a3c2371b65 0x51c0034161801a 0xa340368041026e 0x3ba020c13501e2) (w 0x642036c2010b32 0xed43bf8aef00c6 0x94c10c80b304aa 0x1b8435382230e4a))) (q (q (w 0x30d417f80110bca 0x205c0208b5f1da2 0x18e25780f1051e 0x12bc32f8e0b0efd) (w 0x95418181908167 0x18541d38c9d088e 0x3b442908e0b16e2 0x7cc0f784af051e)) (q (w 0x7cc10a80b30eb2 0x1374020806303de 0x18e07882ff0006 0xf601e82cd0201) (w 0x1dfc276814b0c35 0xd3c4dd865504a2 0xbfc031812915ca 0x1c25780f1051e)))) (q (q (q (w 0x1bc44594063807a 0x2ce2b78571114e 0xa3402085c501cd 0x185c01680e781e2) (w 0x17fc34285b10a42 0x3427a82bd1172 0x179433a8b8901e2 0x18c09b82cd0022)) (q (w 0x1e8c0e782be805b 0x39c10781b30586 0x3c40318041046e 0xb3401680b3046a) (w 0x3c40318041026e 0x434014402d8022 0x4946fd81f1124e 0x264720818b1da2))) (q (q (w 0x2d7c329829504de 0x19d4059c007095e 0x18c01680f10082 0x4dc1668b8a805b) (w 0xf601e8011005a 0x14ec00681bd0ee1 0xf417f8011005a 0x18c0de806c80c7)) (q (w 0xb42e3800d0a76 0xc00885e500aa 0x18142a2877680c7 0x4a4572857f0d26) (w 0x84c17f877d0112 0xf4257802d0b8e 0x18c00880f10082 0x3c433a80b3000e)))))) (q (q (q (q (q (w 0x72016c03d0082 0x11fc07a401d8252 0x44402e8c4e807b 0x1a4c071805b1ba6) (w 0x240417380f10022 0x2d43ce4041805a 0x72c2308889000e 0xb40788675124a)) (q (w 0x27d202ec0110bca 0xb414c8007145a 0x20c402e888301e2 0x10601688870082) (w 0x7c1a080270701 0x6cc4b78539037e 0x22143ce81530196 0x2a4437899b0266))) (q (q (w 0xf4448861d059a 0x22245a78cd10d0a 0x171c07882990d26 0xb400388310022) (w 0x5e402d401f8082 0x1a4c078801f04d6 0x7e00880410b8e 0x1c5c582cd11d9)) (q (w 0x4402080f10532 0x20c4016801f1106 0x440208569005a 0x16c6d48bc48023) (w 0x13200fc69305ce 0x11ec217872719d6 0xf60648392805b 0x11ec217846f005a)))) (q (q (q (w 0x11ba016c6450022 0x4421782c9007a 0x10bc049846c807b 0xe72020c477012e) (w 0x131449883b300e6 0x10bc3f98457033e 0xd8c1928477012e 0x11c46da8930809b)) (q (w 0x10bc071807b082a 0x12f4007405b88ee 0x30bc1ed868b001f 0x1fd42f08baa80bb) (w 0xdc2031c47b0cfa 0x1b623d872719da 0x210423d868d0b5d 0x23d45194073885e))) (q (q (w 0x33b41a0833513a6 0x233443f847b0e4e 0x440368073005a 0x1b4008402d801a) (w 0x33b419a8bac80db 0xee4008842f08f6 0x1b6329806d001a 0xb60088ccb005a)) (q (w 0x8ac11281310bbd 0xb40034089801a 0x11d404d81fe805b 0x13cc17183fb0c52) (w 0x30e43468b1f12fa 0x24e006842f0c8a 0x5243c48121137d 0x264461801100f6))))) (q (q (q (q (w 0x4cc493816303ea 0x10445c88410192 0x224217847719d6 0x440168b4d0ba6) (w 0x26bc0f38770812f 0x2a600880010137 0xb2c64a82b50e7d 0x5246de81210942)) (q (w 0xdd40ee83b300f6 0x25c05480dd0022 0x11dc67585d30112 0xb40088b4d085e) (w 0xca044c0111996 0x4498864b09e6 0x11b404487f3009a 0xb423b85d30082))) (q (q (w 0xb60068011085e 0x78c673843b1965 0x9c2019c42f08f6 0x356a026c00d0d1a) (w 0x21044d7877103ee 0xbec3a483628113 0x4cc0a48333059a 0x13a4250839908be)) (q (w 0x1345eb81bb0112 0x11bc0648ce709f2 0x30403a827f085e 0x4423d802d03c6) (w 0xb600380111996 0x210401ec47b0079 0x174349802f0022 0xf40068011005a)))) (q (q (q (w 0xbe01686930022 0x9ec03c80dd1261 0xbc23b8b4d08da 0xb421789bd036e) (w 0x14ca017c00d0022 0x249c16681531786 0x11ec23780c904ea 0xa2c11b8011085e)) (q (w 0xb4097802e807b 0x91c21c8bac805f 0x13cc49880c50712 0x43f98ceb08da) (w 0x3402e842f08ee 0xbc016805d00c6 0xb4097800d0022 0x6bc1028dfe805b))) (q (q (w 0x44665802c805f 0x1cc4fa88b8805b 0xa3c23780c90126 0x33ac3938371005a) (w 0x1b4008842f08f6 0x61433283a2809b 0x46de832d00ee 0x37400d804d0ba6)) (q (w 0x18ac23d846f19d6 0x1360168011085e 0x233420885c313a5 0x5dc41a405d90fe) (w 0x272a031c28f107a 0x21cc6c9806d8312 0xb3c0c740738476 0x16c4039887b0f52))))))) (q (q (q (q (q (q (w 0xf40a381df02aa 0x1740318133124e 0xd040198099051e 0x10bc23780c90e4e) (w 0x78c0608289034a 0x2f5c016862b08f6 0x1aa2019c011009a 0x3ae405386e50372)) (q (w 0x12dc1b781e71676 0x332c019403d856a 0x331417440338022 0x19fc4c5404d86e2) (w 0x8bc02685c719ce 0x3041448693137a 0x11bc67580dd0036 0x10bc315847b0e4e))) (q (q (w 0x34019802d0022 0xce0e2801a805b 0x11dc5a68ceb01ba 0x1c008842f005a) (w 0x136060801a805b 0x19dc0228d050f29 0xc5c5b087a1022a 0x2fbc38389eb087e)) (q (w 0x145c230879d095a 0x11626c84d50822 0x27a02ec4911125 0xc5c59180f7069a) (w 0x364c7018b610442 0x1bac08385b303a2 0x217425889ef0efe 0x147462040638822)))) (q (q (q (w 0x24a436d8b231532 0x380c25a87b50b2a 0x29d43bc81ed1652 0x1354031813d110e) (w 0x396c20884e900ba 0x5cc4a9847480c7 0x26c2039c36501c6 0x1d601688cf00ba)) (q (w 0x13a450d848b0089 0x122c50d80630822 0x30d4016841109d2 0x12c410d40459cb6) (w 0x1d4022888d0f0a 0x52022c02d1a92 0x9840b9814d1482 0x243c661886c80c7))) (q (q (w 0x3434c806080eb 0x1e2c17f88d500c3 0xefc2744079805a 0x1bc3d6408989b2) (w 0x22420985ce80df 0x2f8a022c04500f2 0xb46a48045005a 0x113401386a0808b)) (q (w 0x11c67d84690d7a 0x3b4411b828b186a 0x22618986c280f3 0xeb422381070895) (w 0xf0c1a2806912fe 0xce4583837f070a 0x143c28680390622 0xc4c265859480d3))))) (q (q (q (q (w 0x324c2908189070a 0x380c2bf806909d6 0x6b42d98d931652 0x1a620884f5186a) (w 0x1ea431d8411021d 0x62c4d384d909aa 0x6b42d04093895e 0x1a2446788bb17aa)) (q (w 0x1a204bc88100ba 0x214c51b40698ca6 0x1a421084d50126 0x3a2034cc35035a) (w 0x184421382ab0626 0x26ac4bb844d09aa 0x1dfc6f984b11cbe 0xa3c61a841100d2))) (q (q (w 0x1a604b862b04ce 0xaac18982971251 0x11345ea8611084e 0x397c4d584d5056e) (w 0x1e1445a84b10162 0x25c1478c3500d2 0x18540af852080d3 0x21d44d582090b66)) (q (w 0x1a43bb80b910f6 0x137404b8c3509ea 0x1a6016804508c2 0x1df465d84b10e9d) (w 0x2292049c1ad1bca 0x22aa04cc77f0586 0x21ca049cde50126 0x26404987770586)))) (q (q (q (w 0x114016809700d2 0x64a034c46109ba 0x1ac6c983411afa 0x13a2035c21f1a6a) (w 0xaac074409380ba 0x25dc30884270086 0x2c472f89ab09aa 0x1cfa021c4110962)) (q (w 0x24c28b80430e26 0x118426e80690822 0xb4022828f186a 0x694035873e812f) (w 0x10440498043012e 0xa3c61a802d0c56 0x145c23084dd008a 0x35240168b8700d2))) (q (q (w 0x9cc4094043805a 0x128c25783170536 0x1ae59e819280d3 0x18346d380e31c45) (w 0x1a43be85970d32 0x17421084b1089e 0xa3c61a802d0942 0x179423084dd008a)) (q (w 0x2e2408240698086 0x17943c582ff11aa 0x48415489568127 0x55c03540978622) (w 0xc4c15580651252 0x11344bb8a370c22 0x1d9c0588e5f1356 0x137426a84cb09b2)))))) (q (q (q (q (q (w 0x30d4034828f08c2 0xb402280430126 0x21cc04b887e80cb 0xbfc22689bb12ee) (w 0x1ddc05c8bfb0586 0x114147804300ca 0x11c4bf87c08087 0x190416884d51a9e)) (q (w 0x12bc720823700ea 0xa3c32784ad0946 0x1aac0ad811c80cb 0x128c69889ef0246) (w 0x25bc0324069895a 0x11a426a806880cb 0x1e0403284d90156 0xb4230805d0962))) (q (q (w 0x10c720828f186a 0x23c0cb4065808a 0x24c72f831d119e 0x3904147878b0d12) (w 0x26ac044844c80d3 0x135414780b11cbe 0x1132035c4d90ece 0x2c418e890f012e)) (q (w 0x396c3c0832b052a 0x194768806900d6 0xa3c61a802d08c2 0x21ea032c0450086) (w 0x25441e289570bd6 0x19e45f681210622 0x21cc03c82a909aa 0x13646c1890f089a)))) (q (q (q (w 0x193c1618e5f063a 0x1ddc05c8bfb0546 0x8dc03288771102 0x30d401684610086) (w 0x18a021c045051e 0x343454063801a 0x2ec27c801a80cb 0x9142874069885e)) (q (w 0xe2c0d3884a80d7 0x1e6122820c80eb 0x8e2044cadd1159 0x359461e8cb319da) (w 0x1be4230888f085e 0x1b82049c0570942 0x19204bc2ad0566 0x1b2a032c3db1c7e))) (q (q (w 0x340e44099801a 0x2a60068c2a813f 0x38a2055c00d14d9 0x3432440b3801a) (w 0x3160068e628173 0x13da073c00d0c6d 0x3407540e9801a 0x3be006816c81d7)) (q (w 0x292027c00d009d 0x340a640a5801a 0x246006809081e3 0x3e207ac00d038d) (w 0x3412440f7801a 0x36006805a81f3 0x21f446580931361 0x40640287aa80b7))))) (q (q (q (q (w 0x1a2073c0e70035 0x46a034c98b1966 0x10bc50f85e10226 0x22b2082c4611aca) (w 0x304144410781da 0x33b46da80328183 0x1ec23f888f085e 0x2c5c1638d108067)) (q (w 0x2c7c570809909b6 0x234c482808d0c8a 0x11fc019843d0056 0x223a019c65300b6) (w 0x92c46940418082 0x10421e847f0056 0x14c2019c05b0066 0xf5c339404181c6))) (q (q (w 0x212c58481eb07b2 0x241413e80ab1a76 0xcc1af802b11a6 0xce02d847f0ca6) (w 0x50408d8c910035 0x11fc1ba838f040e 0x41c00c824d00f6 0x232c3d584d911a6)) (q (w 0x20fc55f831c8033 0x444780c7056a 0xac4698ded115a 0x232c3c388b70032) (w 0x2360468d6c8033 0x22b47568041157d 0x31e465847f0452 0x97c55f80d10111)))) (q (q (q (w 0x31c13e8d3b1096 0xad400c835f011a 0x16c23f803311a2 0x59a00cc8cb0f0e) (w 0x2c44bb403387fe 0x64032810480b7 0x262044c02b11a6 0x1a4c07a82fd1686)) (q (w 0x60a04cc231011b 0x2e0d181ab0016 0x90c005813b02c1 0x32b4456400b8462) (w 0x24c04c814f0016 0x2e3c380b10032 0xaa415a8ecb11a1 0x2afc0ec88ad00b6))) (q (q (w 0x22444780b10016 0x1e1c049802b11a6 0x2e41f887d0032 0xae00c812f1ad9) (w 0x35942178e3f00d1 0xd94393405b88c2 0x1ee403a805b00d3 0x64230888f1aca)) (q (w 0x3dc19888ac80b7 0x1a6402d843d0162 0x16e43e80190f0e 0x13e403a80c101cd) (w 0x1d621784611aca 0x1d445682b50365 0x1d646880190f0e 0x234403a8db7111d))))))))) (q (q (q (q (q (q (q (w 0x2c0158abf00b6 0x223a005c787107e 0x9bc43e8ccb0202 0x1f4448f400b8016) (w 0x2340a781830012 0x6a46b680a5009e 0x640b2823100f6 0x1f12015c00b08fe)) (q (w 0x37ac15a858b1286 0x19445687ab11a2 0x643c3843d0002 0x13e11b800b06ea) (w 0x234202dc0f5023d 0x764456805b0026 0x2afc027888f0162 0xac6b6801f107e))) (q (q (w 0x2c23f80190f0e 0x2f6c3284013916e 0x311c5d08d3b0c46 0x4c2a2835f1ada) (w 0x2e005847f0032 0x4e06780cb0d45 0x4aa005c0570015 0x662658bed15ee)) (q (w 0x264200fc4f100d5 0x5c1cd400b8016 0x191413180ab1682 0x14f42da898e8057) (w 0x1812027c5f30be2 0x8c42e38993002e 0xa9c15d40178d26 0xa0c05f81c080b7)))) (q (q (q (w 0x132032c26102e6 0x15c005404d8176 0x220400088b08017 0x12942dc86ec80af) (w 0x236c2c086e50966 0x2c9c6c9406b855a 0x1d6005828b03fa 0x22600580431125)) (q (w 0x2363c4808b0ef5 0x2632049c3491d15 0x15e4233825d01ae 0xf405180d3019a) (w 0x8dc26980210866 0x104410e828f186a 0x1f84218403d8016 0x14a437f8b650466))) (q (q (w 0x8c38786ed009e 0x15445140238706 0x20cc0168842809f 0x22ec016889680ab) (w 0x235401688a08133 0x2c02188868147 0x1e7c01687ae814b 0x66403188a28157)) (q (w 0x4fc420406384c2 0x21b40e9890e8177 0x12f405c40bf8016 0x13c42cb81510142) (w 0x249a050c2610716 0xfbc1b281531b12 0x28407b40b98016 0x390c1bf40a18d32))))) (q (q (q (q (w 0x3a063c4090966 0x37f45ad400f897e 0x2c001820319c2 0x33e37387030692) (w 0x12cc1bf80870705 0xd2461a80cf0812 0x33e6ab8a8c810f 0x346458802d1129)) (q (w 0x34e44e802d119d 0x12a206bc1811131 0xb444040e78022 0xb43bd40f590e2) (w 0x93c69f40f78f16 0x2b740fc806a8203 0x72035c63b1442 0x7609489fb1706))) (q (q (w 0x4163728c3517d9 0x6841b581390035 0x332400a822b006e 0x374c52080c50c4a) (w 0x38c15280731b96 0xde005802d02e6 0x14c06d8015015d 0x9840b9819b00ca)) (q (w 0xa1c196807c80cb 0x98c03d835f0c6a 0x38c04080fa80e7 0x95c012825880fb) (w 0x228c41180b2804b 0x128460387648103 0x33b4016804d08b2 0x2c040847b085e)))) (q (q (q (w 0x2ce01685a28103 0x7c0688581009e 0x79c1a7857f0242 0x28c14584b7056a) (w 0x7e00580f50102 0x672015c68d0055 0x179401580a3056a 0x1ec06888a3009e)) (q (w 0x7c241800100e6 0x394a00fc00b01ee 0xae005801f0116 0x19e20980670709) (w 0x20600584951ce9 0x6aa00fc02b003e 0x5e118801700a6 0xae3b880ef0f15))) (q (q (w 0x8c44218b2b13a1 0x20f2029c06504c2 0x19625b882f1362 0x14c03280ef1455) (w 0x7c21e802b096e 0x5c04d402b88c2 0x403d82630122 0x22c00f843d0056)) (q (w 0x3bc42040178016 0x1184045801711aa 0xda00bc01f0016 0x3cc03188a300f2) (w 0x2c00f801700aa 0x5a00fc4d1002f 0x5c31d8967047e 0x1ee405c898a8057)))))) (q (q (q (q (q (w 0x10bc13086990142 0x289c23d8ced009a 0xac50c8017003e 0x289c00b402b802e) (w 0x1364028401f803e 0x1346a384590942 0x7c23d842f19da 0x28aa015c0170056)) (q (w 0x5c33a802b00e6 0x13403e82648057 0x5c00f847b19da 0x106c44940178056) (w 0x7e00b800b0022 0x2184513402b810a 0x5c0158d630aea 0x36fa00fc01f0016))) (q (q (w 0x27c5c683b90206 0x8ac17b8c31183a 0x6ac0b782f30462 0xa1c60c8039015e) (w 0x1c6c1af8941093a 0x11fc025807b04c6 0x5c008801f008a 0x44515401f8016)) (q (w 0x152015c00b002e 0x118402282a504ca 0x2c00b801f0056 0x22c0408e52802f) (w 0x7344df401f8016 0x1cb426b830700e2 0x843cf84cd00ea 0x3d4027877b0822)))) (q (q (q (w 0x30d400f88990132 0xae005828b002e 0x84c1668dd10341 0x160c2d885f30d0a) (w 0x135c266807115f2 0x105c07688a10d1a 0x26fc3aa8121025a 0x1dec4cc879f1cd2)) (q (w 0x3442768b63009e 0x7c45188990132 0x8dc015800100f6 0x2c00b8c350516) (w 0x274c1a18022803f 0x8e2648411099e 0x1d62015c01f1cf5 0xde43a877f1a5e))) (q (q (w 0x33c0d5824310e5 0x5f4120815303c2 0x238400a823119aa 0x1a4c00b82e701d2) (w 0x32404989d88073 0x1a4c0a780370072 0x22c2d1801705ce 0xda01cc00b0056)) (q (w 0x2e146794037802e 0x31ec52186150b62 0xb9c06489d90692 0xcdc01d4037806e) (w 0x8ac09c81ab0ac6 0x6c01b80f907aa 0x2384173804d002a 0x5c005862b01be))))) (q (q (q (q (w 0x233c1a48022806f 0x77c01b88bb1102 0x10f400b8c350072 0x2c0458d630056) (w 0x13a41b98e1a8047 0xcb46de84a111ea 0x5c06f88e10036 0x22c515848300f6)) (q (w 0x2c00f80231cf6 0x8c4a480f48047 0x343c450402b8016 0x7c41988a30056) (w 0x19941ce402b8046 0x343c47a403786e6 0x120c1968dbd006e 0x1cec00a85e50056))) (q (q (w 0x20cc06f88e1009e 0x5c00f80231146 0x5200fc4d1002b 0x289200ac01f144e) (w 0x2c00b8015006a 0x220c17f877a803f 0x358a011c015003e 0x54011802b8aea)) (q (w 0x5c01a88a309b2 0x560058015003e 0x266c0ee81530179 0x2c14582d7045a) (w 0x1ec00a847f06ea 0x54061800a803f 0x2d8c01386a28047 0x3b4430a844d0dc2)))) (q (q (q (w 0x26ac05880bf0556 0x8c3ce831d0962 0xb5400f87a50ece 0x2c1458237186a) (w 0x1d0200fc0171a96 0x116425084e90826 0x33b402684d90f36 0x7c022847b085e)) (q (w 0x174200fc00b002a 0x113430a8027078a 0x2c44d584e909ae 0x22ec11b889300ba) (w 0x5c016828b118e 0x2c00a846101ee 0x7c23080ab0046 0x34a011c00b002a))) (q (q (w 0x1284274841100c2 0x10bc016846108b2 0x11ec676804d0016 0x168c0514035802a) (w 0x8c02280f5006a 0x2c00a802d08c2 0x540168269003e 0xbd41ca401f8016)) (q (w 0x5ac04a817d0502 0x59407881ab08e6 0x38c03d80fb0462 0x1e7410587408047) (w 0x8c0ee84d90ece 0x1ec00680fb0ff6 0x2c00b802d06ea 0xd600a801f01c6))))))) (q (q (q (q (q (q (w 0xd401bcccb0089 0xd600f80150016 0x34a011c1710045 0x8c02e8765192a) (w 0x118400f8017001a 0x2c00a802d006a 0x7c0058015006e 0x11ec23f8044801b)) (q (w 0x3600a800d0016 0x1ae432082ab01f9 0x250c13a81b10196 0xa3c61a823705ae) (w 0x39200ac00b001a 0x3403b801b0e36 0x1dc38d801a802f 0x8e00a877e803f))) (q (q (w 0x26ac0588e5f0385 0xb5c3ce87671c82 0x30d40ae8d4f1072 0x994005800d051e) (w 0x1e8201ac4610002 0xa3c6a78a5d05ae 0x28d201bc00b001a 0x1dc41618831009a)) (q (w 0xdc41a899d0622 0x2c006847f006a 0x48c717898c806b 0x2ac02a80b502ba) (w 0xb42308035118e 0xd6005800d051e 0x20dc011c8b30045 0x205401a87a31176)))) (q (q (q (w 0x2a201ac00b005a 0x2623f800901c2 0x1e8429a81291751 0x4cc49382d702a6) (w 0x11cc188832f0192 0xd7c0068545073e 0x2400f871b0036 0x9ca01bc00b08fe)) (q (w 0xb4415d805b0066 0x76403582c308d2 0x13643d0879d0366 0x7743278461186a) (w 0x11fc1148e0f06ea 0x34005828f005a 0xd41328bd7006e 0x36ec21a8b488067))) (q (q (w 0x23c07b403797b2 0x2ac02a803703ba 0x6c5eb80331126 0xd438d8009003e) (w 0xb423f837508c2 0x17a004c00b001a 0x10bc6768415002e 0x5e071826f08fe)) (q (w 0x352a00fc4d900dd 0xdd400f80310542 0xb400480e308fe 0xc4051401f8016) (w 0x1d94058836f192a 0x7c44980f700ba 0xb4230800d051e 0x2400b83750016))))) (q (q (q (q (w 0x287a004c0090082 0x3414789f50192 0x8c3d140178016 0x2bd46a74017802e) (w 0x3400580a50086 0x11ec00b401f8012 0x48c4df4017803e 0x2ac4a180b505a6)) (q (w 0x231c45d8d4f01ee 0xb42308c35002e 0x8dc005800d051e 0x2c01680d8802f) (w 0x5e00b801f8f2a 0x1e943d082270ecd 0x4cc00d82d70182 0xa3c61a80c901ba))) (q (q (w 0x8e23d800b001a 0x1e8409481b10ecd 0xb5c0ad80c103be 0x4cc493801b0bca) (w 0x343406480dd0046 0x2c0068009186a 0x11ec00b842f09f2 0x1164034800e8037)) (q (w 0x2c230801b0146 0x5c21784f9009a 0x2cc005400f88f6 0x3e00780850012) (w 0x10c01689f70111 0x7c007800b0012 0x22402189f6801f 0x24005802d1996)))) (q (q (q (w 0x22c3d64009801e 0x3e004800b0f3e 0x2406b80150119 0x20c45140158016) (w 0x5426988a1002f 0x3c005800d0012 0x56004800b0176 0x196449486ff0b09)) (q (w 0x6e61a82ad012e 0x61c37f83230edd 0x94493811902a6 0x12cc252801b131a) (w 0x424208802109d2 0x225400084f110e2 0x26411b8943087a 0x136444c8147016a))) (q (q (w 0x24005800d051e 0xfb403689268037 0x24a4009887102ea 0x120c6fe86e90796) (w 0x35ac6fa80970cae 0x8ec2c081f90752 0x30d409481b303b2 0x2c006828f028e)) (q (w 0x21c2009c0091132 0x425b801f9362 0x13c00988950036 0x92009c00909b2) (w 0x341478133008e 0x1e7a00dc2370016 0x39d4009c0090026 0x7c45fc817a8043)))))) (q (q (q (q (q (w 0x37ec394899b0b22 0x2b440b80050d56 0x12dc0f381b1014e 0x30d401085431a32) (w 0x8dc00980d5028e 0x16005800d051e 0x9c71280670445 0x9740668b6f055e)) (q (w 0x8dc61a82ad012e 0x2c006828f028e 0x205c259802e8047 0x6c2648029099e) (w 0xa3c0a38c350046 0x134c268800b001a 0x133c26483ac8037 0x326c09386ab0686))) (q (q (w 0x30d400d81550bce 0x34147823701aa 0x179c011401b8016 0x3414781290366) (w 0x31a011c2370016 0x1ca4493859108ca 0x2b440b86ab1bf6 0x12dc15a81e7014e)) (q (w 0x14011801b1a32 0x8dc06a8147186a 0x1344005800d051e 0x1621e801309a6) (w 0x64c20b8c9b016d 0x85c21981550bce 0x34147823701aa 0xad402c401b8016)))) (q (q (q (w 0x6c0108023986a 0x13440068005007a 0x22ca002c43d0026 0x21dc0ef8bb301d6) (w 0x15cc4638e0f0002 0x4c26880050ae2 0x1062002c00d0012 0x52009cc350d46)) (q (w 0x134c4194005800a 0x143ca8009000a 0x358c26c84a8800b 0x2c00280110012) (w 0x14004802a802b 0x209a00ac0150037 0x2314082825503d2 0x514493803f0092))) (q (q (w 0x193c4d68ed11bf6 0x228c257818b1c82 0x4461a88991106 0x140f28015028e) (w 0x2c006828f0012 0x860018a2e802b 0x2c0028011002a 0x140088d2c802b)) (q (w 0x6e00d800b0012 0x45c2c381431a09 0x1b9437389a70032 0x18ec257818b07ba) (w 0x228c327801b028e 0xa3c61a88991106 0x540f28011001a 0x840058009000a))))) (q (q (q (q (w 0x1600580050022 0x24027800913a9 0x5c26c800e802b 0x220c450800b001a) (w 0x13642ba40178012 0x5c21e88a101ce 0x1dea00bc00b0012 0x400f40198012)) (q (w 0x12dc00a8add112a 0x24005800d051e 0x600b8019056a 0xad40008db11105) (w 0x3414780170032 0x39d4000c0090016 0x4269800e8013 0x18e43498dac801f))) (q (q (w 0x34f44b3801d00ae 0x140ee800f056a 0x24006828f0006 0x42a00ac00b0002) (w 0x1ad426980ff00fe 0x161c31e83ad0d8e 0x205c64a80ad014e 0x79c4b38b2f099e)) (q (w 0x3c15a84b706de 0x341478c35002a 0x2c00080090116 0x85c24d8012802b) (w 0x8c2678587155e 0x56404340138822 0x1a4c1738759019e 0x143ab8765175e)))) (q (q (w 0x2cbc00a8d2f1a7a 0x40415a89fb0116 0xa3c0f3857f102e 0x3c25b809d0242) (w 0x2c0008009001a 0x3c00a8d2f0ebe 0x2b405380130012 0xad41b781e7165e)) (q (w 0x341478015001e 0x2400580010116 0x140088a2e800b 0x1c000800b0006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h47 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4027,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1156 85),(R u48 Z2016 48),Z2896⟩,⟨⟨(R Z272 u5 5),Z4113,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1390 u92 92) u123 123),(R u76 Z2259 76),(R Z3259 u123 123)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3639⟩,⟨Z986,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2764,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u32 32),(R (R Z2061 u72 72) u112 112),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4131,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2329,Z3319⟩,⟨Z883,Z1735,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨(R Z1036 u92 92),Z1869,Z2795,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1256,Z2124,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z500 76),Z4157,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1533,(R (R Z2377 u78 78) u112 112),Z3427⟩,⟨Z925,Z1765,Z2677,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),Z2827,Z3991⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1322,Z2170,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u76 Z547 76),(R u96 Z1580 96),(R u47 Z2400 47),Z3521⟩,⟨Z954,Z1800,Z2693,(R Z3915 u72 72)⟩,⟨(R u85 Z1107 85),(R u101 Z1940 101),Z2856,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4031,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u48 Z2022 48),Z2909⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1396,(R Z2270 u112 112),Z3291⟩,⟨Z688,(R u101 (R u65 Z1692 65) 101),Z2583,Z3651⟩,⟨Z995,Z1846,Z2768,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1217 96),(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z466,Z4143,Z466,Z466⟩,Z1500,Z2335,Z3325⟩,⟨Z898,Z1751,Z2626,Z3817⟩,⟨(R Z1040 u92 92),(R u37 Z1876 37),Z2801,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1544,(R u48 (R u47 Z2383 47) 48),Z3488⟩,⟨Z929,Z1773,Z2681,(R Z3901 u72 72)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2838,Z3995⟩⟩,⟨⟨⟨Z157,Z4100,Z157,Z157⟩,(R (R Z1338 u92 92) u122 122),Z2205,Z3200⟩,⟨(R Z564 u79 79),(R u96 Z1588 96),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3545⟩,⟨Z962,Z1810,Z2697,(R Z3941 u78 78)⟩,⟨(R u85 Z1112 85),(R u37 Z1959 37),Z2875,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R u48 Z2028 48),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1449 21),(R u47 (R u37 Z2290 37) 47),(R u96 Z3297 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R Z2591 u122 122),Z3668⟩,⟨(R (R Z1013 u52 52) u148 148),Z1853,Z2776,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1226 96),(R u121 Z2096 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,Z1517,(R u48 Z2342 48),Z3359⟩,⟨Z904,Z1755,(R Z2641 u123 123),Z3824⟩,⟨(R u21 Z1049 21),(R u101 Z1890 101),Z2806,Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1294,Z2152,Z3155⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,Z1566,(R u48 (R u47 Z2388 47) 48),Z3496⟩,⟨Z934,Z1785,Z2685,(R Z3906 u72 72)⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2842,Z4001⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4104,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1355,(R Z2220 u123 123),(R Z3209 u122 122)⟩,⟨(R u80 (R u76 Z598 76) 80),(R u96 (R u80 Z1635 80) 96),(R u121 Z2516 121),Z3602⟩,⟨Z970,Z1814,(R u37 (R u21 Z2716 21) 37),(R Z3945 u78 78)⟩,⟨(R u21 Z1131 21),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1192,Z2034,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1467 21),(R u101 Z2311 101),(R u96 Z3305 96)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1727,Z2607,Z3752⟩,⟨Z1018,Z1860,Z2791,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3105⟩,⟨⟨(R u76 Z488 76),Z4152,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1521 u32 32),Z2346,Z3415⟩,⟨Z921,Z1760,(R Z2646 u123 123),Z3868⟩,⟨(R u85 Z1061 85),(R u101 Z1895 101),Z2814,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1311 u58 58) u154 154),(R Z2166 u122 122),Z3178⟩,⟨(R Z534 u12 12),(R Z1575 u32 32),(R u48 (R u47 Z2392 47) 48),Z3505⟩,⟨Z943,Z1796,Z2689,(R Z3911 u72 72)⟩,⟨(R u21 Z1086 21),(R u101 Z1934 101),Z2852,Z4005⟩⟩,⟨⟨⟨Z183,Z4109,Z183,Z183⟩,(R (R Z1366 u59 59) u155 155),Z2252,(R u47 Z3231 47)⟩,⟨(R u80 (R u76 Z609 76) 80),(R u96 (R u80 Z1648 80) 96),Z2551,Z3612⟩,⟨Z982,Z1822,(R u101 (R u85 Z2742 85) 101),(R Z3950 u78 78)⟩,⟨(R u21 Z1142 21),(R u101 Z1987 101),Z2888,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),Z2017,Z2906⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4114,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R (R Z1391 u92 92) u123 123),(R u76 Z2264 76),(R (R Z3260 u111 111) u123 123)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3641⟩,⟨Z988,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2765,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1206 u32 32),Z2064,(R u121 Z2942 121)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u85 Z1482 85),(R u48 Z2330 48),Z3321⟩,⟨Z894,Z1737,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩,⟨(R Z1037 u92 92),Z1870,Z2796,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1265 121),Z2126,Z3129⟩,⟨⟨(R u76 Z501 76),Z4158,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1537 96),(R (R Z2378 u78 78) u112 112),Z3430⟩,⟨Z926,Z1770,Z2678,(R Z3898 u72 72)⟩,⟨(R u85 Z1068 85),Z1905,Z2830,Z3992⟩⟩,⟨⟨⟨Z147,Z4097,Z147,Z147⟩,Z1331,Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z548 76),(R u96 Z1583 96),(R u47 Z2401 47),Z3522⟩,⟨Z956,Z1801,Z2694,(R Z3916 u72 72)⟩,⟨(R u85 Z1108 85),(R u101 Z1941 101),Z2858,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),Z2023,Z2910⟩,⟨⟨(R u1 Z414 1),Z4119,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1398,(R u47 (R u37 Z2278 37) 47),Z3292⟩,⟨(R (R Z695 u16 16) u142 142),(R u101 (R u65 Z1698 65) 101),Z2586,Z3661⟩,⟨Z1001,Z1847,Z2770,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1219 96),(R u57 Z2076 57),Z3052⟩,⟨⟨Z469,Z4144,Z469,Z469⟩,Z1506,Z2339,Z3327⟩,⟨Z899,Z1752,Z2627,Z3820⟩,⟨(R Z1041 u92 92),(R u37 Z1879 37),Z2802,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,(R Z1551 u78 78),(R u48 (R u47 Z2385 47) 48),Z3489⟩,⟨Z930,Z1774,Z2682,(R Z3902 u72 72)⟩,⟨Z1076,(R u37 Z1910 37),Z2839,Z3996⟩⟩,⟨⟨⟨Z160,Z4101,Z160,Z160⟩,(R Z1339 u122 122),Z2211,(R Z3205 u122 122)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1592,Z2488,Z3551⟩,⟨Z967,Z1811,Z2698,(R Z3942 u78 78)⟩,⟨Z1128,(R u47 (R u37 Z1960 37) 47),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u48 Z2029 48),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1452 21),(R u37 Z2296 37),(R u96 Z3299 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,(R Z2592 u122 122),Z3670⟩,⟨(R (R Z1014 u52 52) u148 148),Z1854,Z2777,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1231 u72 72),(R u121 Z2100 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,Z1518,(R u48 Z2343 48),Z3372⟩,⟨Z906,Z1756,(R Z2642 u123 123),Z3825⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),Z2811,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1296,Z2154,Z3158⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,Z1570,(R u48 (R u47 Z2389 47) 48),Z3500⟩,⟨Z936,Z1787,Z2686,(R Z3907 u72 72)⟩,⟨(R u21 Z1081 21),(R u37 Z1915 37),Z2849,Z4002⟩⟩,⟨⟨⟨Z177,Z4106,Z177,Z177⟩,(R (R Z1363 u59 59) u155 155),(R (R Z2221 u111 111) u123 123),(R Z3210 u122 122)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u96 (R u80 Z1640 80) 96),Z2537,Z3604⟩,⟨Z971,Z1817,(R u37 (R u21 Z2719 21) 37),(R Z3947 u78 78)⟩,⟨(R u21 Z1133 21),(R u47 (R u37 Z1972 37) 47),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1470 u157 157),(R u101 Z2320 101),(R u96 Z3308 96)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,Z2610,Z3756⟩,⟨Z1019,Z1865,Z2792,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,(R u57 Z1245 57),Z2112,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z489 76),Z4153,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1524 u32 32),Z2348,Z3420⟩,⟨Z922,Z1761,Z2674,Z3871⟩,⟨(R u85 Z1062 85),(R u101 Z1896 101),Z2815,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1312 u58 58) u154 154),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R Z1576 u32 32),(R u47 Z2394 47),Z3506⟩,⟨Z944,Z1797,Z2690,(R Z3912 u72 72)⟩,⟨(R u85 Z1103 85),(R u101 Z1936 101),Z2853,Z4006⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4110,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1381,(R u76 Z2253 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u76 Z615 76) u92 92),(R u96 (R u80 Z1652 80) 96),Z2560,Z3613⟩,⟨Z983,Z1825,(R u101 (R u85 Z2745 85) 101),(R Z3951 u78 78)⟩,⟨(R u21 Z1143 21),(R u101 Z1996 101),Z2889,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4029,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1159 85),(R u48 Z2019 48),Z2907⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4116,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R (R Z1392 u92 92) u123 123),(R u76 Z2265 76),(R (R Z3262 u111 111) u123 123)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u37 (R u1 Z1677 1) 37),Z2577,Z3644⟩,⟨Z989,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2766,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1213 96),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R u85 Z1488 85),(R u48 Z2332 48),Z3322⟩,⟨Z896,Z1749,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3810⟩,⟨Z1038,(R u37 Z1873 37),Z2797,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 Z1268 121),Z2135,(R u121 Z3132 121)⟩,⟨⟨Z505,Z4159,Z505,Z505⟩,(R u96 Z1539 96),(R (R Z2379 u78 78) u112 112),Z3446⟩,⟨Z927,Z1771,Z2679,(R Z3899 u72 72)⟩,⟨(R u85 Z1069 85),(R u37 Z1906 37),Z2832,Z3993⟩⟩,⟨⟨⟨Z151,Z4098,Z151,Z151⟩,(R (R Z1336 u92 92) u122 122),(R u47 Z2188 47),Z3188⟩,⟨Z554,(R u96 Z1584 96),(R u47 Z2408 47),Z3524⟩,⟨Z957,Z1808,Z2695,(R Z3917 u72 72)⟩,⟨(R u85 Z1109 85),Z1957,Z2859,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),(R u48 Z2025 48),Z2911⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1403,(R u37 Z2284 37),(R u96 Z3294 96)⟩,⟨(R u47 Z743 47),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3663⟩,⟨(R (R Z1011 u52 52) u148 148),Z1848,Z2771,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R u57 Z2080 57),Z3095⟩,⟨⟨Z476,Z4145,Z476,Z476⟩,Z1507,(R u48 Z2340 48),Z3328⟩,⟨Z901,Z1753,Z2630,Z3821⟩,⟨(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),Z2803,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1282,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,Z1553,(R u48 (R u47 Z2386 47) 48),Z3491⟩,⟨Z932,Z1775,Z2683,(R Z3904 u72 72)⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),Z2840,Z3997⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4102,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2217 u111 111) u123 123),(R Z3206 u122 122)⟩,⟨(R u76 Z595 76),Z1597,(R u57 Z2490 57),Z3561⟩,⟨Z968,Z1812,Z2699,(R Z3943 u78 78)⟩,⟨Z1129,(R u37 Z1961 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,Z2030,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z440 65),Z4125,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1456 21),(R u101 Z2307 101),Z3301⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,(R Z2593 u122 122),Z3689⟩,⟨(R (R Z1015 u52 52) u148 148),Z1856,Z2778,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4057,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,(R u121 Z2102 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z480 u12 12),Z4150,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1519,(R u48 Z2344 48),Z3380⟩,⟨Z908,Z1757,(R Z2644 u123 123),Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z2812,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1305,Z2158,Z3167⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,Z1571,(R u48 (R u47 Z2390 47) 48),Z3501⟩,⟨Z941,Z1788,Z2687,(R Z3908 u72 72)⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),Z2850,Z4003⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4107,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1364 u59 59) u155 155),(R (R Z2222 u111 111) u123 123),Z3211⟩,⟨(R u80 (R u76 Z604 76) 80),(R u96 (R u80 Z1642 80) 96),Z2541,Z3608⟩,⟨Z972,Z1818,(R u37 (R u21 Z2720 21) 37),(R Z3948 u78 78)⟩,⟨(R u21 Z1140 21),(R u47 (R u37 Z1973 37) 47),Z2886,Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1195,Z2049,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3317⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,Z2613,Z3767⟩,⟨Z1028,Z1866,Z2793,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u57 Z1248 57),Z2117,(R u57 Z3111 57)⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,(R u96 Z1527 96),Z2361,Z3424⟩,⟨Z923,Z1762,Z2675,Z3872⟩,⟨(R u85 Z1064 85),(R u101 Z1898 101),Z2823,Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1313 u58 58) u154 154),(R Z2168 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z542 76),(R Z1577 u32 32),(R u47 Z2395 47),Z3517⟩,⟨Z945,Z1798,Z2691,(R Z3913 u72 72)⟩,⟨(R u85 Z1105 85),(R u101 Z1937 101),Z2854,Z4007⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4111,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1384,Z2257,Z3252⟩,⟨Z621,(R u96 (R Z1654 u92 92) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3632⟩,⟨Z984,Z1831,(R u101 (R u85 Z2746 85) 101),(R Z3953 u78 78)⟩,⟨(R u21 Z1144 21),(R Z2009 u111 111),Z2891,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4030,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R u48 Z2020 48),Z2908⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4117,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R Z1393 u123 123),(R u76 Z2269 76),(R (R Z3263 u111 111) u123 123)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),Z2580,Z3645⟩,⟨Z990,Z1845,Z2767,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1215,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,Z1496,(R u48 Z2333 48),Z3323⟩,⟨Z897,Z1750,(R (R Z2620 u59 59) u179 179),Z3816⟩,⟨(R Z1039 u92 92),(R u37 Z1875 37),Z2798,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨⟨(R Z510 u78 78),Z4160,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u96 Z1541 96),(R (R Z2381 u78 78) u112 112),Z3449⟩,⟨Z928,Z1772,Z2680,(R Z3900 u72 72)⟩,⟨(R u85 Z1073 85),(R u37 Z1907 37),Z2837,Z3994⟩⟩,⟨⟨⟨Z154,Z4099,Z154,Z154⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3193⟩,⟨Z558,(R u96 Z1586 96),(R u48 (R u47 Z2437 47) 48),Z3525⟩,⟨Z959,Z1809,Z2696,(R (R Z3940 u78 78) u79 79)⟩,⟨(R u85 Z1111 85),Z1958,Z2863,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),(R u48 Z2026 48),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1409,(R u47 (R u37 Z2287 37) 47),Z3295⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3665⟩,⟨(R (R Z1012 u52 52) u148 148),Z1850,Z2773,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1223 96),(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z477,Z4146,Z477,Z477⟩,Z1510,(R u48 Z2341 48),Z3351⟩,⟨Z903,Z1754,Z2639,Z3823⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),Z2804,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1288,Z2150,(R u121 Z3150 121)⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,Z1565,(R u48 (R u47 Z2387 47) 48),Z3495⟩,⟨Z933,Z1782,Z2684,(R Z3905 u72 72)⟩,⟨(R u21 Z1078 21),(R u37 Z1912 37),Z2841,Z3998⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4103,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1341,(R (R Z2219 u111 111) u123 123),(R Z3207 u122 122)⟩,⟨(R u80 (R u76 Z596 76) 80),(R Z1605 u79 79),Z2511,Z3601⟩,⟨Z969,Z1813,(R u37 (R u21 Z2710 21) 37),(R Z3944 u78 78)⟩,⟨(R u21 Z1130 21),(R u47 (R u37 Z1969 37) 47),(R (R Z2882 u52 52) u184 184),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,(R u48 Z2031 48),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),(R u101 Z2310 101),(R u96 Z3303 96)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1726,Z2594,Z3694⟩,⟨Z1016,Z1859,Z2790,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z481 u12 12),Z4151,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1520,(R u48 Z2345 48),Z3412⟩,⟨Z920,Z1758,(R Z2645 u123 123),Z3866⟩,⟨(R u85 Z1060 85),(R u101 Z1894 101),Z2813,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1310 u58 58) u154 154),(R Z2164 u122 122),Z3168⟩,⟨(R Z533 u12 12),Z1572,(R u48 (R u47 Z2391 47) 48),Z3503⟩,⟨Z942,Z1791,Z2688,(R Z3910 u72 72)⟩,⟨(R u21 Z1085 21),(R u101 Z1933 101),Z2851,Z4004⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4108,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1365 u59 59) u155 155),Z2251,(R u47 Z3225 47)⟩,⟨(R u76 Z606 76),(R u96 (R u80 Z1646 80) 96),Z2547,Z3610⟩,⟨Z980,Z1819,(R u101 (R u85 Z2736 85) 101),(R Z3949 u78 78)⟩,⟨(R u21 Z1141 21),(R u101 Z1985 101),Z2887,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1201,(R (R Z2059 u72 72) u112 112),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4130,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1478 85),(R Z2325 u111 111),Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),Z1734,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3769⟩,⟨Z1031,Z1868,Z2794,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4062,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1251 57),Z2122,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z499 76),Z4155,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1530 96),Z2372,Z3425⟩,⟨Z924,Z1763,Z2676,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u85 Z1065 85),(R u101 Z1901 101),Z2824,Z3990⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,(R (R Z1314 u58 58) u154 154),(R Z2169 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z546 76),(R Z1578 u32 32),(R u47 Z2399 47),Z3519⟩,⟨Z946,Z1799,Z2692,(R Z3914 u72 72)⟩,⟨(R u85 Z1106 85),(R u101 Z1939 101),Z2855,Z4008⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4112,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1389 u92 92) u123 123),(R u76 Z2258 76),(R (R Z3258 u111 111) u123 123)⟩,⟨(R Z644 u5 5),Z1659,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3635⟩,⟨Z985,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,(R Z3954 u78 78)⟩,⟨(R Z1154 u151 151),Z2011,Z2895,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
