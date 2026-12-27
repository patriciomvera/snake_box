import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2598594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661166649416) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 936859236700815496) (lf 1957999)) (node (lf 110510650499205) (lf 3288719375) (lf 114912858284177) (lf 16846119099)) (node (lf 46731190542357) (lf 828761849185206420) (lf 123709622493337) (lf 3309867)) (node (lf 120409073885339) (lf 35738221944865) (lf 6376054863) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (lf 95668787273862) (lf 7315497029) (lf 1144046262788341966)) (node (lf 1171471) (lf 35737416622121) (lf 14430150867) (lf 2089185)) (node (lf 86321931657349) (lf 4228358203) (lf 8255135771) (lf 3227973)) (node (lf 4228128791) (lf 117111747322053) (lf 53332622934048) (lf 123155503644696))) (node (node (lf 9597689991) (lf 97318121808009) (lf 6375989319) (lf 811091)) (node (lf 2951623176328392572936) (lf 91882494649641645491191824) (lf 990910679573217428) (lf 3195139)) (node (lf 5838675991) (lf 35738221977645) (lf 12839366271999406604316) (lf 3211601)) (node (lf 4362346521) (lf 56630687883271) (lf 61029808365639) (lf 1376296))) (node (node (lf 40133852209157) (lf 3288703013) (lf 62127843434569) (lf 16712130775)) (node (lf 10134659219) (lf 12550824083) (lf 9076798002144061571222) (lf 3277077)) (node (lf 17593863929864) (lf 12685058205) (lf 14832738461) (lf 3195245)) (node (lf 88521223381137) (lf 1035945575865442438) (lf 62129454243881) (lf 1638472)))) (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 647245) (lf 69826572574799)) (node (lf 92919001391241) (lf 7449468967) (lf 114912724066449) (lf 1941725)) (node (lf 29139004465157) (lf 106115288703129) (lf 123709622395033) (lf 3244337)) (node (lf 51129237069845) (lf 292768064666468384) (lf 123710025162959) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 14027432133) (lf 62129856716849)) (node (lf 113809185431687) (lf 62126769446959) (lf 14430134419) (lf 17114734817)) (node (lf 117108257235077) (lf 4228341811) (lf 14967070931) (lf 3162439)) (node (lf 4228079639) (lf 13490495621) (lf 1859683) (lf 139648178307096))) (node (node (lf 10134610055) (lf 792726454291169416) (lf 7449731087) (lf 2056439)) (node (lf 6493974569610265067656) (lf 97318390276241) (lf 1761367) (lf 3293443)) (node (lf 118207768879251) (lf 11658630518499585654812) (lf 123709890977949) (lf 3277139)) (node (lf 6510092321) (lf 118211393167559) (lf 495453140528414758) (lf 123156577386536))) (node (node (lf 40134926016521) (lf 7315234853) (lf 62128917192781) (lf 2039929)) (node (lf 12013756563) (lf 33538661834773) (lf 123709622509781) (lf 3178789)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 69825498701915) (lf 3211631)) (node (lf 123705863938193) (lf 40136939708425) (lf 66528037642313) (lf 1884262)))) (node (node (node (node (lf 872488965) (lf 131955623329876) (lf 872488965) (lf 872488965)) (lf 56628003282983) (lf 1695949) (lf 13503521126143398363182)) (node (lf 7379454317793297612932) (lf 12819243183) (lf 8855446076609906966728) (lf 2089087)) (node (lf 83417800140907063963435012) (lf 136901614280857) (lf 8265118743802991411352) (lf 3178813)) (node (lf 51131384569877) (lf 12953559217) (lf 1144037465621479630) (lf 139647641436176))) (node (node (lf 13221798021) (lf 468400752277372964) (lf 14832738501) (lf 4169459615997977296944)) (node (lf 26939175854089) (lf 35737416605713) (lf 51132995510293) (lf 2040001)) (node (lf 117110136348821) (lf 8254873627) (lf 1810525) (lf 3342663)) (node (lf 423372451980984334) (lf 954875284611965060) (lf 15906414757) (lf 109961632350236))) (node (node (lf 13356032135) (lf 385069) (lf 16040730831) (lf 2056419)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 51682885648406) (lf 3211529)) (node (lf 1253401) (lf 12685107381) (lf 123709890928845) (lf 3277149)) (node (lf 35736342732817) (lf 118210990497927) (lf 1108016365720846534) (lf 1474612))) (node (node (lf 79791760605864921497911300) (lf 12685025453) (lf 62127843385361) (lf 8523833435)) (node (lf 15944596496403) (lf 32988906012692) (lf 123709622509769) (lf 3211559)) (node (lf 7969822190145161576584) (lf 8523341883) (lf 6510338135) (lf 3342703)) (node (lf 1351717) (lf 468418346611163204) (lf 1941613) (lf 109964048269376)))) (node (node (node (node (lf 4630618117) (lf 131955757547606) (lf 4630618117) (lf 4630618117)) (lf 96218610196615) (lf 5436448837) (lf 132507192058031)) (node (lf 95118293082253) (lf 16040452263) (lf 5704933395) (lf 69826371108926)) (node (lf 117108257235091) (lf 864792845361676440) (lf 6241869907) (lf 3326269)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 53332689952801) (lf 1245208))) (node (node (lf 4764803079) (lf 101716168335525) (lf 1695823) (lf 1085498367919390896)) (node (lf 26940249612297) (lf 62125695639569) (lf 50583239688212) (lf 16175079617)) (node (lf 1237015) (lf 1548349) (lf 53332555767885) (lf 3260747)) (node (lf 2214830097) (lf 56630687899719) (lf 129757540286628) (lf 131951865233436))) (node (node (lf 40133852209159) (lf 1433773) (lf 16040845519) (lf 1859763)) (node (lf 1812127763) (lf 3557187603) (lf 122610110881991) (lf 3244301)) (node (lf 18143619751945) (lf 12953559221) (lf 15101304989) (lf 3162467)) (node (lf 53328528744465) (lf 127007486173319) (lf 1108016365720617126) (lf 126455917625396))) (node (node (lf 110511187370119) (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 2089211)) (node (lf 46731190509587) (lf 99517816152213) (lf 119311441666201) (lf 3162411)) (node (lf 6107144219) (lf 1581121) (lf 69825364451415) (lf 3277179)) (node (lf 1315075283132653572) (lf 110514274869385) (lf 1974509) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 123158724870216) (lf 155653) (lf 155653)) (lf 12148088997) (lf 972888033719779464) (lf 69826572574823)) (node (lf 92919001325701) (lf 7449485359) (lf 123709085573265) (lf 2056429)) (node (lf 29138736029701) (lf 846776247694688404) (lf 136903762026697) (lf 3326251)) (node (lf 119859250946194) (lf 292768064666468384) (lf 8523604055) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 126455515504774) (lf 5167947789) (lf 1080995317645164718)) (node (lf 3154255887) (lf 26941189333009) (lf 14698586323) (lf 2089153)) (node (lf 99516339658901) (lf 4094124083) (lf 4501428942933745877018) (lf 3260741)) (node (lf 6375612439) (lf 13758963909) (lf 53332622835744) (lf 126454038577176))) (node (node (lf 10134560903) (lf 101716168319113) (lf 7449731143) (lf 811059)) (node (lf 2951695233922430500872) (lf 106114751783081) (lf 972894631594852500) (lf 3227907)) (node (lf 47830433718279) (lf 35738221977629) (lf 12839352759550854397980) (lf 3244369)) (node (lf 6509830169) (lf 12027664488512367419398) (lf 56631493189671) (lf 105564391079976))) (node (node (lf 40134925950981) (lf 4094042157) (lf 62128917192783) (lf 17114783975)) (node (lf 12013707411) (lf 102266662445202) (lf 9076770979996205891734) (lf 3244315)) (node (lf 88520954929301) (lf 12684992669) (lf 8265136760400524181660) (lf 3260781)) (node (lf 106113677893785) (lf 1646665) (lf 66527500755017) (lf 1736788)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 12148056197) (lf 745549) (lf 69826572574767)) (node (lf 110511187435657) (lf 7449600047) (lf 132506252353737) (lf 1941693)) (node (lf 46731190509573) (lf 136902151184565) (lf 136904298930329) (lf 3326257)) (node (lf 51129505521685) (lf 35738289045536) (lf 140202833862871) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 14832771277) (lf 62129454063665)) (node (lf 113811198713999) (lf 35737416605737) (lf 14698569875) (lf 17114603713)) (node (lf 117110136316053) (lf 4228341787) (lf 16846151899) (lf 3211591)) (node (lf 4228046863) (lf 14295867589) (lf 23757373539) (lf 92369446043676))) (node (node (lf 13355835527) (lf 828755251310133384) (lf 4058707078566841466894) (lf 2023651)) (node (lf 7674566190327676371080) (lf 106114751766673) (lf 47834326425623) (lf 3326211)) (node (lf 118207768879239) (lf 11658617006051033448476) (lf 14832853205) (lf 3178845)) (node (lf 18143888220177) (lf 127007486189767) (lf 468430992672604198) (lf 126455112319016))) (node (node (lf 40134926082057) (lf 7315365933) (lf 53331750395921) (lf 16711884985)) (node (lf 14161240211) (lf 29140480991253) (lf 119311441764553) (lf 3309861)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 6510338139) (lf 3244399)) (node (lf 106113677861009) (lf 57729796874311) (lf 66528037642281) (lf 1966192)))) (node (node (node (node (lf 1409359877) (lf 139652204838996) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 1794255) (lf 13503584177088541343790)) (node (lf 24740957888517) (lf 16040468655) (lf 1728595) (lf 69827176546398)) (node (lf 83418980840616371454885892) (lf 106115288604825) (lf 9150593986187843141784) (lf 3244349)) (node (lf 2213753419977885646860) (lf 7121298999747529801888) (lf 1843297) (lf 85772107743256))) (node (node (lf 1105927) (lf 468396903785332744) (lf 15906480325) (lf 508967238012370992)) (node (lf 44531361898505) (lf 62126769446957) (lf 50583239802948) (lf 1974497)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 53332555817045) (lf 3162443)) (node (lf 423372451980951566) (lf 1630279) (lf 15839543492) (lf 117658213859356))) (node (node (lf 7305658333200028598407) (lf 483373) (lf 14966972615) (lf 2056403)) (node (lf 7674638256168252833928) (lf 8855301943827497320616) (lf 47834259308566) (lf 3227913)) (node (lf 18143619768341) (lf 12685107357) (lf 15101305045) (lf 3293533)) (node (lf 53328528777233) (lf 127007083520135) (lf 1108016365720846502) (lf 105565196386356))) (node (node (lf 84122371432583) (lf 15906250925) (lf 62128917192721) (lf 8523833403)) (node (lf 29138736029715) (lf 29140413874196) (lf 136904298930391) (lf 3227943)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 69825498701903) (lf 3252619)) (node (lf 29140078370853) (lf 468414498119122952) (lf 62129722466349) (lf 116561118134336)))) (node (node (node (node (lf 2483200005) (lf 136353804124246) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 6241787981) (lf 140203773452495)) (node (lf 112710479126669) (lf 12819226767) (lf 6107619411) (lf 9408965512754617893054)) (node (lf 99516339626131) (lf 1116998273120764072) (lf 8255152219) (lf 3244351)) (node (lf 8117414157133615890572) (lf 46734412128261) (lf 53332555735073) (lf 105563317338136))) (node (node (lf 2617434119) (lf 101716705222823) (lf 5436465223) (lf 1007715)) (node (lf 44532435656713) (lf 62126769446929) (lf 117112149942421) (lf 1144050660901912768)) (node (lf 1677910035) (lf 35738222026805) (lf 53332555767837) (lf 3293515)) (node (lf 4362346525) (lf 47833655336967) (lf 15839297700) (lf 136349911810076))) (node (node (lf 40134925950983) (lf 1532079) (lf 16040714383) (lf 1728691)) (node (lf 3422740499) (lf 1378133375302656018) (lf 122609976533143) (lf 3244303)) (node (lf 17593863946260) (lf 12953559213) (lf 14832804045) (lf 3228003)) (node (lf 53330676293657) (lf 127008023044231) (lf 9076870067985174806694) (lf 131953475846196))) (node (node (lf 110512261111943) (lf 1433647) (lf 101553901350691461298487312) (lf 2056411)) (node (lf 46732801122323) (lf 101716973625493) (lf 136903762043033) (lf 3195179)) (node (lf 6107389979) (lf 35738356260913) (lf 6376087639) (lf 3309947)) (node (lf 1315079681447600132) (lf 119310502109321) (lf 16175177933) (lf 136352327729216))))) (node (node (node (node (node (lf 155655) (lf 126457259802696) (lf 155655) (lf 155655)) (lf 11342749829) (lf 972891882211819656) (lf 62129856897103)) (node (lf 110511187370117) (lf 4228243495) (lf 123709085556937) (lf 2056413)) (node (lf 46730922074117) (lf 846777897163456660) (lf 119311307448473) (lf 3178801)) (node (lf 1286173) (lf 35738289143856) (lf 8523604047) (lf 1179664))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 7315628109) (lf 1144046262788145326)) (node (lf 9961593105863934074886) (lf 62125695688745) (lf 14295916691) (lf 17114800353)) (node (lf 117108525703317) (lf 4094124059) (lf 14967087323) (lf 3293509)) (node (lf 6375858209) (lf 14295834821) (lf 53332488618016) (lf 131951596797976))) (node (node (lf 11208302727) (lf 6789194545579406164104) (lf 5302181903) (lf 679987)) (node (lf 2951695242168969052172) (lf 106114751783057) (lf 990909030104334484) (lf 3252619)) (node (lf 5838659603) (lf 35738221912093) (lf 123709890978005) (lf 3293521)) (node (lf 4362346513) (lf 12027736546106405347334) (lf 61029808136231) (lf 109962437656616))) (node (node (lf 22541666230281) (lf 7315267629) (lf 53331750395977) (lf 17114783959)) (node (lf 10403111059) (lf 1482805) (lf 9076798002144061472918) (lf 3326235)) (node (lf 101715094462613) (lf 1564735) (lf 1826911) (lf 3309933)) (node (lf 123705863938201) (lf 44535120453701) (lf 66527500754985) (lf 1753174)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 745551) (lf 69826438291535)) (node (lf 110512261177481) (lf 4058562945784431820814) (lf 123709085524113) (lf 1810621)) (node (lf 46732801187861) (lf 101716973658265) (lf 136903761928345) (lf 3227955)) (node (lf 51131384602653) (lf 35738154827808) (lf 140202699612375) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 15906513101) (lf 508967238281003088)) (node (lf 113261375774854) (lf 26941055115281) (lf 981902380739747986) (lf 2040049)) (node (lf 99516339626117) (lf 8254906427) (lf 14698569883) (lf 3227975)) (node (lf 6375858199) (lf 13758931077) (lf 1892579) (lf 1277980))) (node (node (lf 11208417415) (lf 828759099802173576) (lf 14027448519) (lf 2023635)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 52232641372183) (lf 3350935)) (node (lf 83573018345606) (lf 106115557187765) (lf 121510733455517) (lf 3195229)) (node (lf 35736342732825) (lf 113812943986823) (lf 495453140528185382) (lf 131952670539816))) (node (node (lf 79790579942186610048679940) (lf 3984766962290204639244) (lf 62128917192777) (lf 136905708208312)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 136903762043093) (lf 3326245)) (node (lf 7969822190145161576596) (lf 69823350956079) (lf 53332690001999) (lf 3285391)) (node (lf 123705863905425) (lf 44535120453641) (lf 62129453998121) (lf 2031736)))) (node (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 1324083581899038726) (lf 14631420108) (lf 13503584176538181550126)) (node (lf 9887797121271134789636) (lf 12819226791) (lf 5839167571) (lf 69827176546366)) (node (lf 86321931657363) (lf 136902151184553) (lf 1794139) (lf 3277117)) (node (lf 6936696433977169445004) (lf 1613893) (lf 53332690051153) (lf 92369177608216))) (node (node (lf 1543577607) (lf 468400752277372936) (lf 13758931085) (lf 508966138500743216)) (node (lf 44533509398543) (lf 35737416572945) (lf 50583239802900) (lf 1974465)) (node (lf 6641530511650192507012) (lf 12550824091) (lf 53332555816989) (lf 3195211)) (node (lf 1318945) (lf 47834058006599) (lf 15839543460) (lf 123155772080156))) (node (node (lf 1122313) (lf 483375) (lf 16040714439) (lf 2056371)) (node (lf 1204243) (lf 1466419) (lf 51682885550102) (lf 3293449)) (node (lf 13745439023113) (lf 106115557138605) (lf 123709890928797) (lf 3342685)) (node (lf 53330676293661) (lf 127008023109831) (lf 1071983720075411622) (lf 109963242962996))) (node (node (lf 110510650499207) (lf 12684992677) (lf 101553901350691461298487368) (lf 8255135803)) (node (lf 46730922074131) (lf 270245118056103956) (lf 123709622509721) (lf 3309863)) (node (lf 1946378259) (lf 11732696719620923932718) (lf 6510338127) (lf 3187075)) (node (lf 29139809902597) (lf 468418346611163144) (lf 200118633341004) (lf 123158187999296)))) (node (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 7315529805) (lf 140203773452463)) (node (lf 918828891648401540) (lf 16040452239) (lf 5839151123) (lf 2089209)) (node (lf 117108525670547) (lf 1116998273120665752) (lf 6241869851) (lf 3350935)) (node (lf 2214813719) (lf 1459208065542299652) (lf 53332622934096) (lf 109961363914776))) (node (node (lf 4764917767) (lf 101716168335497) (lf 6376005711) (lf 1007699)) (node (lf 44533509398537) (lf 91880723694654925561987088) (lf 121510330671253) (lf 3162371)) (node (lf 47830433718291) (lf 35738222026781) (lf 53332555702301) (lf 3342667)) (node (lf 6509830173) (lf 56629748359175) (lf 1892455) (lf 139648446742556))) (node (node (lf 13745036271621) (lf 12483674284) (lf 1712209) (lf 1126035161941164210)) (node (lf 5570224147) (lf 12550840499) (lf 9076798002144061571270) (lf 3293455)) (node (lf 13745371906056) (lf 12953559197) (lf 121510330736797) (lf 3309923)) (node (lf 53330676293649) (lf 963883583378350214) (lf 66528037642343) (lf 139650057355316))) (node (node (lf 84122371432581) (lf 3288719399) (lf 123709085573321) (lf 2056379)) (node (lf 15944596496389) (lf 846777897163571364) (lf 123709622493385) (lf 3244331)) (node (lf 10404369013426366930962) (lf 35738356260897) (lf 8523604059) (lf 3342715)) (node (lf 99517413531813) (lf 972891882211819716) (lf 1941709) (lf 139650862661696))))) (node (node (node (node (node (lf 141838207991812) (lf 131954818023496) (lf 141838207991812) (lf 141838207991812)) (lf 99517413499013) (lf 972891882211803272) (lf 62129856897071)) (node (lf 110512261111941) (lf 3154436111) (lf 132505178579145) (lf 2056381)) (node (lf 46732801155093) (lf 106115288703145) (lf 136903762026649) (lf 3211569)) (node (lf 33537051025429) (lf 35738289143840) (lf 123710025195735) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 6241755149) (lf 1974385)) (node (lf 96216999387271) (lf 35737416622097) (lf 14698602707) (lf 17114800321)) (node (lf 99516071190661) (lf 8254890043) (lf 16846135515) (lf 3342661)) (node (lf 1812127759) (lf 117111478853765) (lf 8302034753247350751392) (lf 136349643374616))) (node (node (lf 13355786375) (lf 828759099802173604) (lf 7449862223) (lf 67076786634802)) (node (lf 2951695242168969035784) (lf 106114751766697) (lf 990910679573102740) (lf 3260675)) (node (lf 5838659591) (lf 33538661785629) (lf 15101305051) (lf 3342673)) (node (lf 6509830161) (lf 12027736550504854511622) (lf 495453140528414790) (lf 117659019165736))) (node (node (lf 40133852274697) (lf 4094009381) (lf 62127843418185) (lf 16577781975)) (node (lf 12013723795) (lf 33538661834789) (lf 9076798001593970114710) (lf 3244321)) (node (lf 119307280490633) (lf 4362592315) (lf 53332690034775) (lf 3342701)) (node (lf 106113677893777) (lf 57729259987013) (lf 57731273269289) (lf 1835104)))) (node (node (node (node (lf 9798992004) (lf 126458065109076) (lf 9798992004) (lf 9798992004)) (lf 1368103) (lf 181425459019852) (lf 69826438291503)) (node (lf 110512261243017) (lf 11879702695) (lf 132505178546321) (lf 137454792966332)) (node (lf 46732801122309) (lf 136901614280873) (lf 9150593986187843240136) (lf 3309875)) (node (lf 51129237020685) (lf 12953559225) (lf 140202699579599) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 139654620758136) (lf 13221666949) (lf 13221666949)) (lf 216195324652584968) (lf 14027432077) (lf 508967238281003056)) (node (lf 9346855575561) (lf 62125695672361) (lf 1744981) (lf 2040033)) (node (lf 117108525670533) (lf 3959840795) (lf 9224371956933029675162) (lf 3293511)) (node (lf 279240770828025870) (lf 14295801989) (lf 15906660549) (lf 105563585773596))) (node (node (lf 13355901063) (lf 828759099802157192) (lf 14966989007) (lf 2023603)) (node (lf 7674638256168252850316) (lf 132504104607913) (lf 51682885648454) (lf 3178761)) (node (lf 117657878806662) (lf 12953559227) (lf 14832853149) (lf 3244381)) (node (lf 53328528777241) (lf 127008023060679) (lf 127008828350631) (lf 139649252048936))) (node (node (lf 79791760533807327459983364) (lf 11879686309) (lf 53331750363153) (lf 2056315)) (node (lf 1220629) (lf 32988906012708) (lf 119311441764505) (lf 3162407)) (node (lf 7969822186296669536392) (lf 8523358271) (lf 69825498701911) (lf 3309935)) (node (lf 123708011454617) (lf 44535120437257) (lf 66527500509225) (lf 2080894)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 1324114368627269638) (lf 1679437) (lf 132507192058063)) (node (lf 86321394720901) (lf 11745419407) (lf 6107603027) (lf 69827176415294)) (node (lf 99516071190675) (lf 136901614182553) (lf 6376104027) (lf 3309885)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 53332690051105) (lf 98966247473176))) (node (node (lf 2617319431) (lf 468400752277356552) (lf 8707854109071898083468) (lf 132507057660081)) (node (lf 18143082815497) (lf 62126769446953) (lf 46734747664404) (lf 1843393)) (node (lf 7822122132367603810436) (lf 16845856923) (lf 51133398294557) (lf 3244363)) (node (lf 2214830105) (lf 56630151028807) (lf 15168209060) (lf 126454307012636))) (node (node (lf 22541666164743) (lf 163831125229612) (lf 13893165199) (lf 1859795)) (node (lf 1543675923) (lf 3959857203) (lf 119311441748167) (lf 3326217)) (node (lf 18143619768329) (lf 106115557138589) (lf 123709890863261) (lf 3318163)) (node (lf 35736342700049) (lf 118211393151111) (lf 1108012517094375590) (lf 123157382692916))) (node (node (lf 92919001325703) (lf 15906218149) (lf 101553310987325458780586000) (lf 1702429936633724986)) (node (lf 29139004465171) (lf 32988905898004) (lf 136903762043081) (lf 3326247)) (node (lf 3959660571) (lf 139650796044462) (lf 8523620447) (lf 3219847)) (node (lf 29140078338053) (lf 468418346611146760) (lf 200118431744044) (lf 126456722931776)))) (node (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 6241755205) (lf 131407143362735)) (node (lf 918828892453707908) (lf 1450033) (lf 12470404365078758055954) (lf 2089201)) (node (lf 117110136283283) (lf 1531963) (lf 6376087635) (lf 3178821)) (node (lf 2214780943) (lf 1459212463857246212) (lf 436900847076114464) (lf 117657945423896))) (node (node (lf 4765048839) (lf 101716705222821) (lf 7449747535) (lf 1007667)) (node (lf 44533509529617) (lf 91882494582086001678942224) (lf 990910679573217476) (lf 3187075)) (node (lf 1677910023) (lf 33539064504349) (lf 51132995575837) (lf 3178833)) (node (lf 2214797329) (lf 56630687948871) (lf 61029942616135) (lf 98967321215016))) (node (node (lf 22541666164741) (lf 1417261) (lf 53331750412361) (lf 16712130791)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 8191327264458147414166) (lf 3178773)) (node (lf 17593863946248) (lf 12685058221) (lf 14832803997) (lf 3342691)) (node (lf 87046201075363972785569808) (lf 1035941177416278150) (lf 62129454243913) (lf 1572928))) (node (node (lf 92918464454789) (lf 4228259887) (lf 132505178595529) (lf 17114816731)) (node (lf 29139004497941) (lf 846777897163571348) (lf 136904298930389) (lf 3260715)) (node (lf 102814874558611) (lf 35738356162593) (lf 69825364418639) (lf 83572547584016)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 1941677) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a418c3b9099d 0x1faa419c3bf0ada 0x134241ac7e90bba 0x18f434b4837892a) (w 0x60e12d81829073 0x20ee03c8085001d 0xbc241ec57109a9 0xc2417f483f820e)) (q (w 0x1372421c3571083 0x174a422c6650b1e 0x1a52423c64f0cb2 0x80c18148498c06) (w 0x1342425c65b0976 0x474007484d8c8a 0x214632984c0909f 0x1382429c4950969))) (q (q (w 0x193427248558cca 0x16241e484df89be 0x4cc1d384c289cb 0x20f60a0883c90af) (w 0x216635886af0fe9 0x216e18683090f85 0x1ff242ec12b0981 0x1d8a42fc69d0d62)) (q (w 0x177431947638eda 0x20bc35187fa90c3 0x14143f9486390be 0xc4c3e048658fe2) (w 0x1e64434c7df10cf 0x21b61e785d690d7 0x1a4a437c3cf09c5 0x21ce26788718c7a)))) (q (q (q (w 0x1fd243ac3a1097d 0x137a43bc7f10a12 0x193c17f487987a2 0xb1e163825c90f7) (w 0x1efa43ec3a1098d 0x216e42d87d30626 0x21fe3ee812b1025 0x22063ed812b1021)) (q (w 0x103c38087570e75 0xb7c17f488384ae 0x221e08f800e910b 0x1126222844910e5) (w 0x1c0a439c3d1001d 0x1302381c2570d9a 0x157c26048898942 0x1f4418687c09117))) (q (q (w 0x223e167824e911b 0x22460f281e30fe9 0x21e2449c495096d 0x19c434b48798b0e) (w 0x225e33d852e912b 0x12da44cc54f0829 0x1c0412b489b8c8a 0x227610e824c8e03)) (q (w 0x10c629284310829 0x52c44fc149001d 0x228e2bb85a29143 0x221a452c25b05c5) (w 0xeac20a41338266 0xe842ad84c6910f 0x1972453c4a3082a 0x3c20a82df0a4e))))) (q (q (q (q (w 0x130c26083a70742 0x21f2453c133114e 0x10ac263487d8aba 0x105441d83a1080e) (w 0x130a454c4a3094a 0x22a645488ab874a 0x22b60948119001d 0x15420348a99152)) (q (w 0x130a458c45d115f 0x10c426048b3875e 0x128427088ad0986 0x10a421685b28863) (w 0x1f4245bc491116b 0x22ee3cc88b98622 0x130417186850cb9 0x128421881650292))) (q (q (w 0x10c61d584be82cb 0x1a160908115001d 0x22a245ec12102e5 0x16da454c0510796) (w 0x1a0432e48bf874a 0x229e28188a68d03 0x3a460c64505e1 0x156c21848c381c2)) (q (w 0x23160e485a08863 0x724463c36f0715 0x232e3b986c29193 0x16ca466c0070dfa) (w 0xd7c12e48cf872a 0x232c39b435f86a2 0x133a465c40f000e 0x17f42d948d18ade)))) (q (q (q (w 0x23562fe85b491a7 0x235e170867d0cb9 0xeb40ff800f04ba 0xeb62fe85b30b6a) (w 0x23661a9836304b9 0x1b2a44cc5611131 0x1c7c1ce46cb8d9a 0x103c39986cd8d7e)) (q (w 0x221608d888491b7 0x197246ec495099d 0x43425a48df8cf6 0x17f420a48e18a76) (w 0x23960ed85a091c7 0x239e083864505e5 0xfd2474c46d0b49 0x11b403588eb8bda))) (q (q (w 0x57a477c3b311db 0x8d2478c1c30282 0x23d615b88f38bda 0x1f8447bc46d0b45) (w 0x23ee23985a291f3 0x1b0e36286c3000d 0x16ea362c6450969 0xbca47ec5f103e2)) (q (w 0x15dc2d046c58d8a 0x2406032815e91ff 0x1dc2481c0310419 0xc3c3e849058e06) (w 0x242608387d0920f 0x972485c2df001d 0x11b4475490d8436 0x2336466825691d7)))))) (q (q (q (q (q (w 0x243e17f820b1215 0x8ba488c4330761 0x1ac47a878f056a 0xadc032822e9227) (w 0x8be48988070f12 0x1f6a362c1070d89 0x244e03587d311ea 0x197248ac63f05e1)) (q (w 0x1a9c3f7491785c2 0x246623683f08d4f 0x1a6a37ec6fd04ad 0x1ac1f9491b86ca) (w 0x1cde39b840e923b 0x242a48fc34d04b9 0x242e18282ff0402 0x248634e86ad1059))) (q (q (w 0x242a491c06b11e9 0x3bc08387dd061e 0x97425488d6924b 0x249e10281ff001e) (w 0x6643de853b0971 0xbc015865d066a 0x97420a83b1094e 0x17fc2fe8395124a)) (q (w 0x16dc34586890d06 0x1f3c10d89270b6a 0x248434e88091246 0x144107865f10be) (w 0x12bc1ea83cf0b9e 0x248613a820c90bf 0x1fc43e188ed0ff1 0x24a644d82f2924b)))) (q (q (q (w 0x1ac489810702c1 0x10d404880cc9227 0x1faa048c0310852 0xecc49287e11246) (w 0x1ac435682390f82 0x24ae3cc820f079e 0x2494491c9230f81 0x1ab4358820f0766)) (q (w 0x24963cc83cf0fc2 0x1a0c11088a50cb9 0x2c01885b30416 0x24411748a58cbe) (w 0x16cc20a8297051e 0x1974341867b0442 0x2294007891305be 0x201c3fc87cd03b6))) (q (q (w 0x173c028820f124a 0x7c41ea83cf0f32 0x19b426b86ad0d62 0x249a048c65f1256) (w 0x86c2e780510cbe 0x41c17940918122 0xa5e35687ea845f 0x972074c0e905c5)) (q (w 0x17fc297865d066a 0x16d420a86890d06 0x173c10d8051075a 0xf5433684d909ae) (w 0x76c45143ad8cbe 0x11cc3c444d78fbe 0x33426b84d988da 0xec40158491015a))))) (q (q (q (q (w 0x8ec11e85b711aa 0x173c0288593075a 0x2441ea83cf095e 0xa5c31386b10436) (w 0x66a048c79910be 0x248c3ef423b812e 0x135e0e188a2875b 0x1e641d988ed0f81)) (q (w 0x17fc2da40918122 0xf3c04887e08a5f 0x76c0e787ae8123 0x246048829690bf) (w 0x12ca14bc63f0d2d 0x1af400348a58a72 0x1b3435e46bf8d7e 0xecc41e46bd800e))) (q (q (w 0x244e29d85a08d9b 0x1f9246ec56f11b9 0x2463cc80910d9a 0x1f7a366c1c302bd) (w 0x1a743f749238d62 0x249e29d87ac924b 0x2412495c14102b5 0x1a5c145861106d2)) (q (w 0x1840b049058d26 0x24604887e2925b 0xe1a497c5cf117d 0x23dc3f5493186de) (w 0x1f7c0ed87e11267 0xc6411c892f126b 0x15dc356865f0cda 0xc663cc86b10122)))) (q (q (q (w 0x15dc18c85031269 0x24435686b10f32 0x24be2b8881c8633 0x242a18cc3191249) (w 0x242e10d830f06be 0x14432f83cb114d 0x23bc3f548a78b9e 0xc6435688a70fc2)) (q (w 0x19b2477c7990122 0xeb43e249358a06 0x242c10787cd114e 0x24418c813311de) (w 0x1e6402886b10d5a 0xc66252800e8123 0x16da1d6c20b001d 0xc400748a7875e))) (q (q (w 0x242e081816091df 0x202249bc5710b45 0xebc263493988da 0x24f61d284be9277) (w 0x1f1e3e3856f0f9d 0x197c28388bb0cd9 0x24249fc09102a2 0x23743f149419172)) (q (w 0x13ec3f287ef1287 0x197c33683b30d3a 0x24fe49f89410122 0x2506086853b10a5) (w 0x16ca283c5070cd9 0x17f446a89039206 0x8341d885b6928b 0x19ec32e82e30016))))))) (q (q (q (q (q (q (w 0x12424a3c945082a 0x252606880c9085e 0x25144a384a70829 0x88412c825b02ca) (w 0x13ec1ea866d062e 0x2442e780510cbe 0x250a0b2c93f05ca 0xc5c28387e50766)) (q (w 0x141e0b280910cbe 0x1eb41a1836f0711 0x1e1406881b503c2 0x1f8447a805500d2) (w 0x115c22687eb056e 0x8843e0828f0d5a 0x24fc048820f0a0e 0x248c028816507ba))) (q (q (w 0x23ec3c24165924a 0x250c1e787e487bb 0x1a7445487ef0766 0x24604881650a1a) (w 0x16820b2c10d05e1 0x12842704457837a 0xcdc19a865c8a0f 0x173e286866c866f)) (q (w 0xe1a454c36f0d2d 0x231247ac36f0392 0x23c0b9493f8ae2 0x19b2286c50d062e) (w 0xd5448f49438622 0x25161058300923f 0x12da4a3c60b0d25 0xe54263494b8c7a)))) (q (q (q (w 0x253e2f8862e929b 0x130a4a8c1c102bd 0x160c45449538942 0x2556276866c9153) (w 0x1442479c06b11e5 0x171a4abc3d50796 0x1eb24acc4d30c82 0x180c349495b8202)) (q (w 0x5dc0bc888292bb 0x5e62d685d682ef 0x162426e495f8cbe 0x258e22a862492c3) (w 0x2596306860f1105 0x171a4b3c6410b95 0x197c33649698c76 0x25b6091830492d7))) (q (q (w 0x141a4b7c3b909a9 0x94182450789d2 0x179440249718046 0x180c40749738bde) (w 0xee440349759022 0x11c2eb49779032 0x25ee09584c292f3 0x175a4bec65905f9)) (q (w 0x11c41fb497f8cc6 0x260e32c83009303 0x1a4bdc4a112f5 0x199c2eb46cb8d96) (w 0x1a41fb49858b5a 0x26261d984ce930f 0x18ba4c5c3d30809 0xad43c7498d8c06))))) (q (q (q (q (w 0x19bc347498f856e 0x122c20249918be2 0x264e2a984c08917 0x26562f785eb100d) (w 0x3a2272c4f109c9 0x19844aa40e9866a 0x2556277897a866b 0x2272421c1231085)) (q (w 0x15fc224489d80f6 0x1b2636480068893 0x1a360c6c1000d 0x1be412b40078d8e) (w 0x1be637d82568d8f 0xb6a12bc6ff04ad 0x1c3c16d46fb8e1a 0x1bfe399840e85b7))) (q (q (w 0x103a386c735081d 0x1cec207470f8e72 0x103e39e840e8e67 0x16aa24fc749093d) (w 0x1d7c2d547358eb6 0x1cee3ae85aa8e73 0x19da2d5c7590b55 0x1df433b473d8ef2)) (q (w 0x19de3bd86768e93 0x1ca2377c7750ddd 0x1dd436347298eea 0x1bfe3ba86fe8d8f) (w 0x1d322d5c7750b55 0x1ddc3b0474d8eee 0x1b063bb86c08eb3 0x1c3237cc7770df1)))) (q (q (q (w 0x1dcc369470d8eee 0x1bce3b986f28da7 0x1cb2390c7730e41 0x1dcc37d472d8ee6) (w 0x1cd63b987348df7 0x1a391c76d0e45 0x1db412b40078eda 0x1c3e3b6870e84af)) (q (w 0x1b7236ac7570da9 0x1d5c39246dd8eae 0x1cbe3ab872e8e4b 0x1d4a3a2c7570e89) (w 0x1d5c36447538eae 0x1cce3ab87328d93 0x1b92376c71d0dd9 0x1c7437b46e58e3a))) (q (q (w 0x1b5e38e86d68def 0x1c2a38cc71d0e31 0x340c1470b8e3a 0x1c7632182f28307) (w 0x1d5e16c82d71199 0x1d6e17b82f103ea 0xc023aec3430719 0x3a3afc20305be)) (q (w 0xd0c49847618252 0x12741dd86c28edb 0x1cca3b9c4d109aa 0x1fba3bac5810af6) (w 0xaec1c5477786de 0xc6618c885c8ef3 0x23a23bdc3950989 0xa6c064477d83b6)))))) (q (q (q (q (q (w 0x125c46542918522 0x11b41fb497b8932 0x14ec08084b8932f 0x266e44d82f09333) (w 0x233610882131199 0xb2e16582c504b9 0x22524cec3cf09cd 0x11a420748958ad2)) (q (w 0x3f40b0499f88c6 0x268e2b585a09343 0x17da4d2c2b70719 0x12da4d3c7330eca) (w 0x14cc25949a981de 0x26b62b485a09357 0x14cc4d149af8a66 0x3d409d815a9347))) (q (q (w 0x26ce2c684149363 0x1c524dac055046d 0xd2e1a5825784ae 0x26b2370c0070dc1) (w 0xf341ff49ad8a6a 0x157c09884c0936f 0x26ee1e488449373 0x1b2243ac55b10e9)) (q (w 0x264434949bd81e2 0x34a4dfc62d1323 0x1692040c0970102 0xdc434b49c188d2) (w 0x15c09f815e9387 0x271e035815e938b 0x1a6a4e4c4eb0981 0xa0c34a49cb8cca)))) (q (q (q (w 0xa0c34c49cd84fe 0x1b1c38249cf84fe 0x1cfa4e8c2c10e0b 0x275623c89d38dfe) (w 0x275e33383cf09b9 0x172a089c6e10225 0x4140b046e1807a 0x111c2e349d980be)) (q (w 0xec37049db8882 0x27761af83028dc3 0x1faa4efc45f0e6d 0x278e3ef89e18d6a) (w 0x1d4407a80f10a85 0x279639b870f0d86 0x1a5a4e4c4a11391 0x1fe24f3c3690ce6))) (q (q (w 0x20b24f4c69f0d46 0x27a43fe89eb8d6a 0x27be1e785d093db 0x64a4f8c4a10989) (w 0x1ac1fa49f3867a 0x168c21f869293eb 0x6c11949f78ae6 0x1284275886e93f3)) (q (w 0x128409884c493f7 0x27fe1b5838a93fb 0x1e02500c6730d29 0xaac3804a038abe) (w 0x12842734a058542 0x28264f38882940f 0x275a505c67d0d1d 0x10524ebc4eb0942))))) (q (q (q (q (w 0x1b0a506c47f090e 0x27164e289b113b2 0x283e2b985690e65 0x28462b985690e6d) (w 0x13024d5c4971355 0x57a509c4a109da 0xecc2734a15835a 0xf2420a4a178272)) (q (w 0x286e25088569433 0x175c2e882990441 0x113e22784048443 0x2876202802707f9) (w 0x3a50fc11f0985 0x26c0cd4a218952 0x289622886249447 0x27fa513c05902bd))) (q (q (w 0x276c2d142a7854e 0x27fe01f83c293b7 0x1d961ce87250ec9 0x922514c261057d) (w 0x10ec2e34a2b80aa 0x276e4ed8a2d887e 0x168a517c2b10719 0x11541ef45758aea)) (q (w 0x76423785a287bf 0x28ce0ea89129463 0x5ca51ac079001d 0x131a51bc085024e) (w 0x1144bc4a398aa6 0x1f603e8172808b 0xedc2e349798242 0x180c34c4a3b8c0a)))) (q (q (q (w 0xdbc51fc577147b 0x1f142f187ca9483 0x5b402181729487 0x291e32585b6948b) (w 0x110c30586731105 0x292626786990d2e 0x1f324b3c9671061 0x16c42624a4b8bd2)) (q (w 0x293632a865b0d1e 0x2442e94a4f85fe 0x72449b40918ba2 0x29462d685b4926f) (w 0x138a529c5ad0b65 0x46c0074a558942 0x29661d284c694af 0x296e32f85ad0121))) (q (q (w 0x1b2a52ec6090d25 0x1dcc52fc13d0286 0x112a530c737081e 0x112630483b50892) (w 0x12fa225c395097d 0x13dc3364a638942 0x24f627e893c94cb 0x2222533c4fd14b1)) (q (w 0x4b452b4a6989d2 0x145c28f84b4825b 0x29ae2d6865c94af 0x29b625f802f0981) (w 0xc1417f82df11dd 0x29c607f815a94df 0x28ca539ca6f0989 0x71c47d4a338ade)))))))) (q (q (q (q (q (q (q (w 0x2176280885c94eb 0x186c1e5c3cb0ba1 0x80c1824a778cc6 0x168253dc30d14f3) (w 0x13240a74a7d8ae2 0x2a0633384e294ff 0x5ba541c2770419 0x199c4374a85811e)) (q (w 0x80c183830490df 0x2a261e78402950f 0x5aa545c55f0d1d 0x86090819b0042) (w 0x2a36270845309c5 0x2a3e33084ed09c1 0x1682422c3d51089 0xad41c54a918386))) (q (q (w 0x137402784e09527 0x198425084ed152b 0x2a662fc85b4952f 0x2a6e25084eb10e9) (w 0x128427781251115 0x2a7e23f8406953b 0xf4c2d6821d12fd 0x2a8624285a692ff)) (q (w 0x2a8e24283a307fd 0x2962552c1c1070d 0x21e420a4a598256 0x1294260487989ca) (w 0xf445518878954f 0x5aa43cc0790296 0x12944554aa381de 0x2aae2d685b69553)))) (q (q (q (w 0xff244bc587112d 0x11c43194aad874a 0xadc3194aaf8576 0x21be254886e9563) (w 0xec4345802f0609 0xcd42db85b511aa 0x294a19ac30f0406 0x11fc5564ab3874a)) (q (w 0x7541c34aad8792 0x22ce09488b2956b 0x296255bc21d0495 0x13bc4444a598a0a) (w 0xe9453148898256 0x2ae60e288c694c7 0x16ca55dc4a709c1 0x2a0c2d94abd8cae))) (q (q (w 0x2afe32b8a838b6e 0x5c2554c1191551 0x17c431a4ac180f2 0x23c2034ac38d1e) (w 0x2b1e2a984be958b 0x1db2564c5650b4d 0x14c4347476d8376 0x80c08b83009597)) (q (w 0x11ec3a286f4959b 0x13841ed8a20959f 0x1892510c66709be 0xb7417e4ad18526) (w 0xb0c1634ad38406 0x173e32f85ce858f 0x103a56ac6630ba1 0x27ea56bc4250a2e))))) (q (q (q (q (w 0xa2410a49fb8cce 0x168a56cc5c70b96 0x28ea0abc3f502ae 0x23645054a3b8bbe) (w 0x43c36548d984ba 0x129c44b4a0b81f6 0x121420a45478a8e 0x17a4413447d88fa)) (q (w 0x6dc53844858bc6 0x1d5e3ab82f0912f 0x2b6e23781c70b45 0x2b7624a814109a1) (w 0x188a0bcc3cf02f1 0xf1256fc29d08b6 0x20e42684ae18876 0x23c2571c58306de))) (q (q (w 0xe542dd48f180d6 0x286e2758a1a95cb 0x342573c14115c5 0x21c42684ae983da) (w 0x2bae032816090e3 0x14ba576c5531111 0x13ac4554aef8412 0x4ac5434af18942)) (q (w 0x17c419c868e950f 0x169431a838d0a62 0x2bce15d847303ba 0x2b4a4f7c5ad13dd) (w 0x58257ac307069a 0xf942ce41cb8396 0x2be603b816895ef 0x29f257dc3a50989)))) (q (q (q (w 0xf4c2eb4a7d8386 0x5a4047850e95fb 0x14e44e04aff82da 0xe7439187149383) (w 0x23c0b547158692 0x2c0e20d85429603 0x2342472c56f11c9 0x27de4fb843b0c7a)) (q (w 0x100a582c45d0b45 0x5244374b078766 0x1284274899290df 0x2a3e2508a8e9613) (w 0x2aa2531c4eb14c5 0x13e44374aa98a0a 0x24632f809090df 0x2b32556c4eb1559))) (q (q (w 0x7141534acd861a 0x21e627c8878854f 0x11220c1c4130305 0x15bc2d144498afe) (w 0x175432585d89617 0x176616f8acc8bab 0x103a224c4610891 0x26f2566c5330a72)) (q (w 0x25cc52149bd81fa 0x84c02b823292e7 0x127409e84d29487 0xee42e34b0d8772) (w 0xfc4249877a961f 0x6ac199477b899e 0x232a0bdc67502f6 0xee42694b11877e)))))) (q (q (q (q (q (w 0x1afc36f81109627 0x1b7e1868afe8223 0x1f258ac26103f5 0x45c0b6407d824e) (w 0x260c4534b178292 0x2c66184812b0402 0x24ba58dc1bd11ed 0x80c122492f8aee)) (q (w 0x2c762ec800e848b 0xc241224b1f80ee 0x91410c8b1c848b 0xb1c48f8b19163e) (w 0x1e0210cca87069a 0x201a122c1bd038e 0x18ca1a6c47308de 0x297248fc27d0512))) (q (q (w 0x13a45634a5d8c7a 0x18cc13289a6950f 0x147c24f4b198c5a 0x147e0eb8a2e893f) (w 0x28be021804709bd 0x2c7633885790d25 0x2c860a0858310e1 0x2c8e0a0857b09a1)) (q (w 0x20fa592c7310789 0x195c262483f85ae 0x25460a08950964f 0x2ca62d1841b0b41) (w 0x1fa2552c36f1549 0x1342595c66d0cbe 0x1c3c3a84b2d8272 0x1daa598cb03165f)))) (q (q (q (w 0x110c1dd86110d86 0x220a599c83111a2 0x168c59489d50562 0x2cde05281b0966b) (w 0x9be13b826f0c71 0x1c435fc6bf0d9d 0x1bf437982148d9f 0x2cee2bf86989673)) (q (w 0x168259ec46d0c65 0x1a6259fc5670a66 0x1cf6323873d0ade 0xfc25a0c07702e1) (w 0x28da5a1c45f076a 0xed42674b458612 0x282c39c4b478afe 0x24aa5a4c3b90776))) (q (q (w 0x4fc3614b4b8382 0x2d3e1ed85d6969b 0x4425a8c667043a 0x159c39b411181ae) (w 0xa0c3084b538ada 0x5961a1816496ab 0x131a5abc3971195 0xe9c0948b598a0a)) (q (w 0x174c02885d096b7 0x1cdc39683c496bb 0x1cd639a873696bf 0x74c5b0c53b0b49) (w 0x2d96083815c96c7 0x2b92532c66114c9 0x1b2c5924ae583e2 0x240e48185b4964b))))) (q (q (q (q (w 0x5ba5b3c1bb118d 0x168208cc1490232 0x7044634b698a62 0x2a1e2508a8696d7) (w 0x2db62a984a114d9 0x1c0a5b7c2df05f9 0x23325b8c33b0682 0x1cc25b9c2d705b2)) (q (w 0x7d411b4b758d96 0x259e1dc896696ef 0xe3235fc6bf00dd 0x76c1c54b7984ce) (w 0x2df6035895096f7 0x20dc25a81391545 0x1ac11b4aa3892a 0x2e06466823096ff))) (q (q (w 0xee42ef815709a9 0x1b2437a415788da 0xbda5c2cad91707 0x15bc2ce4b8783e2) (w 0x41c4cd4b8988da 0x2e3603981709717 0x232a5c7c02d0419 0x18343494b9181e6)) (q (w 0x1c9c1cf4b938ae6 0x274c23d4b958d96 0xfdc20f85a493a7 0xda45004b9788ca) (w 0x10ec52e84ce9733 0x2e6e4e286fc94bb 0xfda5cec9c50e6d 0x12342d34b9f80d6)))) (q (q (q (w 0x27be33389ee9743 0xd945d1c2b70709 0x2e9e30586fc974b 0x2c825d4c2b30709) (w 0x9943164b218c06 0x2eb64cf8bab8c66 0x1bf25d7c3951125 0x109431646d38da6)) (q (w 0x2ece16b83329763 0x18d25dac5390b49 0x11041f84bb78836 0xda43804bb9887a) (w 0x25a44244bbb86da 0x2efe221840e977b 0x85249dc12f1275 0x48c36f4bc18dee))) (q (q (w 0x2f1631d85c89787 0x220a5e3c60312ba 0xce453d4bc9887e 0xa1414585c894f7) (w 0x2f360de89129797 0x18d2542c4f91509 0x7745494bcf84d6 0x59432288e097a3)) (q (w 0x15c0a1815c97a7 0x2f5e01f823497ab 0x18ca5ecc3c50072 0x1de25edc447087a) (w 0xd145dd4bdd83ae 0xf40884bdf871a 0x2f8624a8837099e 0x1c025f1cb7515c1))))))) (q (q (q (q (q (q (w 0x2de40fd4be584ce 0x2de611a823102b2 0x1c9459dcbbb1675 0xe125f3c39d11b6) (w 0xca616d83290646 0x2fa638787510a81 0x133a5f5c40d0a81 0x15c5eb4bed95c2)) (q (w 0x2f5e52f86cb09a6 0x1cda5f7c51713c9 0x2ca42d0843b0a66 0x2fc624a85a3099e) (w 0x8cc11b827d042d 0x2fd6032823697e7 0x134c5fbc03f0465 0xb6a5fcc14300ae))) (q (q (w 0x1a4a5fdc1fb04a6 0x1fba5fec68f0cde 0x30063f58bff8d3e 0x7ec11a8251042d) (w 0x2fca0fdcbf3162a 0x10f42074c038dee 0x4f452f86bd13ea 0x17c46d4c05899a)) (q (w 0x134c0ae844100d6 0x12dc52b841f0282 0x301e56e8495096a 0x2f5c3658b1517f1) (w 0x1a843fe4bd78dda 0xc940d74bf98fea 0x28140528367070e 0x19dc32341af8542)))) (q (q (q (w 0x1bc437581fa8cef 0x191a604c6c10d92 0xca419085c30e92 0x6bc1c6838b16f2) (w 0x271436d80651646 0x1b243758bd70382 0x12542698057164a 0x1ac17280f5020a)) (q (w 0x15c42c18bf912a2 0x5042698441180e 0x1fba0d7cadd092a 0x2c5411a43298d46) (w 0x1aac3f74b798466 0xe5c20746ab8fce 0x15c42c186aa97af 0x1af20d7cadd035e))) (q (q (w 0x236a5fcc01707d2 0x574220801707d2 0x20dc52b8c0789a6 0x125425a84b7083e) (w 0x2b9c3e74c0b8282 0x6be0d787c0981b 0x279c5028bdf0715 0x95e12b834897bf)) (q (w 0x2fca607c5c50d31 0xefc4414c118b8a 0x2f546028c069827 0x12d425b841f14ae) (w 0x6bc4848add092a 0x27640d1815c97ab 0x2b745ea810500be 0x2c6437b8c1093b3))))) (q (q (q (q (w 0x2efa58cc233081e 0x2eec34b86990a36 0x41c6054bbf8d92 0x6be0d789d90f7e) (w 0xf144ecc5c10c8d 0x2f56206851b163a 0x2f7c0fd81d100dd 0x2f5446d8541077e)) (q (w 0x1ca437686d70e9e 0x1c9c39287210dde 0x1af41ce80db0e3e 0x746267803d083e) (w 0x1cdc37486f303f5 0x171410b46d78dfe 0x51435e47298462 0x301e37b81fa980b))) (q (q (w 0xed41f483b90dad 0x1ce43748c069823 0x30440e84c078b56 0xf420f88a90a36) (w 0x125441b87df099e 0x85c5ea8c1283a3 0x1be437886fd0df6 0x279c1558a050e5e)) (q (w 0x8dc119827d0fbe 0xc1cc8017003e 0x133c01e841f03a2 0x30120e8c837092a) (w 0x1b5a37dc03d083e 0x36c60386470a36 0xfa41dc86d79812 0x107c24a86fb076a)))) (q (q (q (w 0x300c39c46fb807a 0x300239cc2330b86 0x1f7c5eac237056e 0x20dc37d8017003e) (w 0x7460e88495099e 0x1bee1cc83b51195 0x125425a81d1096d 0x170c5bc41d1835e)) (q (w 0x146c39386470dda 0x1af446d839d01b6 0x2082600c03d083e 0x11da601c6b70d6a) (w 0x8dc58c8c078572 0x2c7437f873f1806 0x300400f82330b8a 0xee441b803d083e))) (q (q (w 0x2c6624a84cf077e 0x146c32385c11639 0x5c5fc88db01b6 0x107c1dc83bf1632) (w 0x20dc24a84cf007a 0x1bbc37681fa9633 0x1bb61ce871f0e4e 0x300c15785f70c59)) (q (w 0x1cbc1e28ae10886 0x2fcc37886f50eb2 0x1bb6376801f046e 0x1bb41cc83b50dad) (w 0x1bb601e841f092a 0x2c64376814517f1 0x1254267803d083e 0x12dc0e88329106e)))))) (q (q (q (q (q (w 0x2efa0e8c495096a 0x84444146ed8d96 0xc9c3234759877e 0xed41f486d69633) (w 0x107c24a88310732 0xadc23c46d7807a 0x7c49b8237056a 0x1bfc46d873f002e)) (q (w 0x24da39fc533083e 0x1f7c39f8bbf8876 0x20dc24a84cf0dae 0x300e2218b5e9803) (w 0x3016267803d1809 0x30461c981e30f59 0x1a6422185c516bd 0x8cc14f8c1106ca))) (q (q (w 0x301400b801f046e 0xf43cc83590612 0x1b5c19487d1099e 0x133c41b81af1802) (w 0x14ec299841f092a 0x125425a84b703a2 0x1b5e2218bfc83a3 0x42c29b853f1195)) (q (w 0x27e600989f89803 0x3016009801b046d 0x1bcc5f9836f181d 0x8cc15082ab0dfa) (w 0xf4009801b180a 0x62c0c88930981f 0x1f7c4f38c0f0222 0x133c01e81d1035e)))) (q (q (q (w 0x1f9a608c837092a 0x30563f78c138d42 0x1aa63f386a90fd5 0x301415b8c178fde) (w 0x3140374c1997c2 0xd9c10b8a05046a 0xed41df81b106d6 0x1bc4600843b088a)) (q (w 0x62436086c90da2 0x3064085818b031e 0x1254267803d01ae 0x30443ef8189906e) (w 0x1f9a0c7c1d1035e 0xb940c78c118d6e 0x2f7e0dd8bde831f 0x133c01e86c90fbe))) (q (q (w 0xfa443b8aa29833 0x125426784b300aa 0xf460c811090ef 0x63c259801d099e) (w 0xb940e8883701ae 0x1bf20c7c495035e 0x30440c742a38546 0x7cc1a082f6831f)) (q (w 0x30660a286ec9547 0xbdc11b837b052d 0x306e00b801f05e6 0x12dc20f8aa31832) (w 0x20dc24a84cf007a 0xa2437e4c198f2e 0x1a6417683410462 0x1b24502836f070a))))) (q (q (q (q (w 0x307608780fb0d86 0xf460e8c190969 0x1e5c41b8495099e 0x306c3764c1993ce) (w 0x1bb625b8aa3083e 0x63c0d78c190f35 0x4443648bde9833 0x279c06b803d181e)) (q (w 0x63c0d781d10fa6 0x63e41b8495099e 0x2f7e0f9826305ed 0x1bf24e1c6731385) (w 0x103a607cbdf139e 0x1a6434b84430ce2 0x7cc5fc82369837 0x303c60d83730dfa))) (q (q (w 0x12d425b841f1386 0x133c01e86cb0d86 0x2fa2607c837092a 0x1a5c34c86710886) (w 0x20dc0a28c0e983f 0x1bcc4ae8bf29843 0x9f435986fd0ff2 0x1fd431f82d704c6)) (q (w 0xbcc17b82370466 0xc0fa80170dda 0xf425a84b71842 0x308641b8495099e) (w 0x1a64359860b0ff1 0x308e0f986fd06e6 0x1bf41778373052d 0x1fe2612c7130692)))) (q (q (q (w 0x30a61578c278d66 0x309a394c2510e52 0x1504212841b0c5a 0x308c6128729163a) (w 0x1254267803d1386 0x8da394c10d106e 0x270c6118c251852 0x1ebc448872910ee)) (q (w 0x279c60e4729821a 0x1d54361872910ef 0x3ec36086f11416 0x20dc24a84cf007a) (w 0x191a394cc21021e 0xe5c37d8b490ce2 0x1fd260ec0fb092a 0x63c610872910ee))) (q (q (w 0x1254267803d1832 0x74604418f906e 0x21de35987ea8e53 0x30261f483b917e5) (w 0x63a60cc0c50d7d 0xd220c7c7e70d6e 0x1c445f987590a6e 0x2f7c37e86c70de6)) (q (w 0x8dc16b871184fa 0x5c17982f70466 0x20dc267803d03ea 0x125425a84b7083e) (w 0x1d643798bf29843 0x168a3acc2330dfa 0x275434c8c238342 0x309641988310b8a))))))))) (q (q (q (q (q (q (q (q (w 0x308e60d843b1845 0x2fcc37886f70e1a 0x1d6415782ad184a 0x26ac4e785391386) (w 0x6c60282330966 0x2f345f08013003a 0x20dc24a84cf007a 0x1bde0c781af03a2)) (q (w 0x3096419883111b5 0x309e33983210d2d 0x8d45dd82890d31 0x1c641f489cf0692) (w 0x2b345af87331106 0x30a661385390a66 0x110c1da8be70e29 0xbc46128c271852))) (q (q (w 0x7d40f98c0f05b2 0x238441b84cf007a 0x12d429c8533096e 0x30846074715892a) (w 0x1c5417982d90dda 0x1254267803d096a 0x308c56646ed906e 0x106460d47158a72)) (q (w 0x12cc2d0859d0342 0xf43768a0b0e2a 0x1bdc41b8495099e 0xa24318418f831e) (w 0x1af2318c2a5046a 0xdac1c246ed9812 0xb5c17386fd140a 0x1bec39d851b0c8e)))) (q (q (q (w 0x1b0c36486bd0772 0xf420f849503ea 0x302435f823685cf 0x1bf43788a05054e) (w 0xf436186c10d92 0x103428e8b368def 0xdec1c087590dba 0x8dc13e8a05056a)) (q (w 0xb5c37b80170466 0x2a8c17382f305ee 0x27b2173c03d083e 0x17dc16b86fd0c62) (w 0xf9439d851b0c8e 0x1af43b383b90df6 0x1b2c36186c917f2 0x107c24a81f503e6))) (q (q (w 0x1b0437886ec8c63 0xf425a84b7083e 0x1b7641b8495099e 0x5c1198711046d) (w 0xbcc17b82d70dba 0x12dc20f82e70c62 0x1254267803d096a 0xee439a4631906e)) (q (w 0x11d406246dd876a 0x1bb611a862f00de 0xed436e87330ced 0x20dc0a286308cef) (w 0x18c60c781af03a2 0xdac35f81c50705 0x1b0c50286fd046a 0xd9c19947118d92))))) (q (q (q (q (w 0x2d2439d85c30e22 0x125428d851d0c8e 0x7cc08780fb0d92 0x1c4238ac2ed05d6) (w 0x146c3a44711919a 0x1cd617786470676 0x2f9e3d6835d0fbd 0x303e15782a50df9)) (q (w 0xa8a610c4250bed 0x17e42dd42a3855a 0x28141368710855b 0x308e36482d705d2) (w 0x8ca614c1df166d 0x1bf4151827d0d7e 0x1afc5f94c2b8d86 0xd9c1b586fc985b))) (q (q (w 0xa1c35f8234985f 0x61c37e81b10146 0x30bc0dd8383067a 0xfa439441878d86) (w 0x8b41fb43838772 0x30bc2a083850836 0x4340f982ed0e2a 0x1ca62588a0b0eaa)) (q (w 0x8c41c2836b042d 0x1cd416b82e9140a 0xee450584950e52 0x2f1419947299692) (w 0x67459287358c26 0x102411382a1140a 0x30bc2a08385070e 0x7cc17582ed0e2a)))) (q (q (q (w 0x35c08786c90d86 0xf450587550ee2 0x10245f54715821a 0x191c174838c97d7) (w 0x8c435f85c3038a 0xcec5d94c31846e 0x30c41558a05185e 0x1b24361851b0a3a)) (q (w 0xcec5028b809767 0x109461182ef0682 0x1b245d98541084e 0x2e8a5c0cbeb164a) (w 0x7cc1768715185e 0x43424a87291702 0x282c3aa86c90d86 0xf408786c10de2))) (q (q (w 0x28141c2471581ae 0x191c37d8c2f0cea 0x30240f982eb05da 0x1b0c24a8b49072e) (w 0x43c36086f10d92 0xadc0ce87348e53 0xe141c38255044e 0xbac1768c2f0e22)) (q (w 0x1c4606b86c303e6 0xbbc1a0833b0ded 0x108c59287111846 0x1ca435e84090842) (w 0x282c3b880d7021e 0x125438a84b3007a 0xfdc0348c288def 0x150412a832d0836)))))) (q (q (q (q (q (w 0x1d5428d87490662 0xa1414381b08e23 0xa0413f81b0850f 0x2cda38ac2870462) (w 0x5f2394c71506ea 0x1a40ef87290a3a 0x191c16b82eb17e6 0xed41dc8b490e22)) (q (w 0x1c6c5058495099e 0x1b0c37386e30db6 0x43408786c10de2 0x68414647118962) (w 0x8d435f80a30dda 0x6c239ac6c10da2 0xa8c140827f03be 0x1b9c37e87350503))) (q (q (w 0x1cd636186d9012a 0x11d623a80c10581 0x8b423a8c070c59 0x5ec19981a10dda) (w 0x170c2e0873504aa 0x25428d851d0c8e 0x1c2436c85410bee 0x2c9436086d10d86)) (q (w 0x3120bdc03d17d6 0x1afc051828d0342 0x191c2e08281046a 0x1d2446686fd02fa) (w 0xf436186e70dc6 0x67460c82348147 0x191c19985c3034e 0x67c061428d807a)))) (q (q (q (w 0x31c05240c383be 0x172411480c30362 0x1b6c146863b0662 0xf459286c30dce) (w 0x170c11a40a584aa 0xcb406286470d7e 0x184c05281a10356 0x95401e8b250c6a)) (q (w 0x184c15c8c28814b 0x191c2e48331065a 0x67419940c584aa 0x69c19940c78342) (w 0xb0406380c10356 0x31431d85c10c5a 0x9540528227045a 0x109420d80a38146))) (q (q (w 0xbb40bd840b084e 0x1d9c3a381f305d6 0x1c2437386db0ee2 0x1d545f58b250d86) (w 0x8c2052c0d7007a 0x9b2060c8cd1856 0x2dc062c6330bea 0x2cc06240b78176)) (q (w 0x171405b81b1015e 0x2be11b82310d7e 0x2ce15181df0e51 0x3041288375015e) (w 0x1b6c38d82d705d2 0x2be59286c30dce 0x2c415183210361 0x170c35f82310172))))) (q (q (q (q (w 0x2bc17786470e72 0x1b0c2a0851b0a3a 0x9b2057cbeb164a 0xba40be80c10166) (w 0x1b8c36d871b05ae 0x8c2059c6c30dce 0x1d2413186470b86 0x2c40d840b78692)) (q (w 0x170c35f82310172 0xc8419286470e72 0xbbc05b80b1864e 0x102c21384250166) (w 0x2fac59280a5015e 0x1b0c38987670eaa 0xa1a052c03d01ae 0x1c4405240af8186))) (q (q (w 0xf406b810f1416 0x20dc24a84cf0dee 0x2bc11a40a5821a 0x148433a86fd0502) (w 0x7cc17580950c8e 0x2d241cb8c090df6 0x43424a83e907ca 0x1bc436186e70db2)) (q (w 0x35c01e810f0d82 0xbac17680a2812b 0x1b9c36d877103e6 0xf459286c30e12) (w 0x1c4c05b40a381ae 0x2cc17780b10d86 0x10842118b250146 0x1af4204840b0832)))) (q (q (q (w 0x282c05284b3012a 0x1bdc06b803d021e 0x43441b8495099e 0x256318818f035e) (w 0xad415b841b159d 0x6c60283f717e6 0x12cc6008be10026 0x12541da83b90706)) (q (w 0x29619e83868147 0x1b0c0c38c2f140a 0xe32057c1bb0d92 0x2bc058c2ab068a) (w 0xf406b8be10376 0x2be41b8495099e 0x2bc00e81890965 0x35c0c781af0146))) (q (q (w 0x1254267803d0c62 0xb0204ac095106e 0x1aac3ef40a38c5a 0x25604a818f015f) (w 0x12d425b841f0d79 0x2de5eb84b28167 0xbc205ccaf70965 0x1bec16c86771632)) (q (w 0x282c25b84950dba 0x12542998539159a 0xf405c80c1876a 0x2e624a8837099e) (w 0xcec1be85ab0e79 0xbc42d1871f0e46 0x20cc21d8443073a 0xb9c39f800305b2))))))) (q (q (q (q (q (q (w 0x14cc41b8495099e 0x30e05c84b10a72 0x31635e8bf916ed 0xc9c3238c250e75) (w 0x1c940f987190692 0xe7417882f30e4e 0x1d62063c00305b2 0xbcc11982d704fa)) (q (w 0x2fe406281f517be 0x12c406180c70d7a 0x1254267803d11c2 0x14e429980b9106e) (w 0x1b0c0e48bf08187 0x133c01e80d7021e 0x12dc41b80c5892a 0x85a063c4950186))) (q (q (w 0xbac0be82310e2a 0xcb40d8417b85ae 0x5ec32387490662 0xbac12a873c82f7) (w 0x1afc11a8237042e 0x1c0bd81a1038e 0x1b0437886c30dc6 0x110c222873b01ae)) (q (w 0xf406b86c91066 0xa8c616417b899e 0x1bc436182d705d6 0x71c05141878d82) (w 0x94c12a81b11842 0x191c3a48331065a 0x1b0c3848767030e 0x5ec06b86c90e76)))) (q (q (q (w 0x20cc21d8443088a 0x43c50580c7159a 0x238429980c3096e 0x20dc24a84cf007a) (w 0x10642ce40a38172 0x12cc06b810f0d7a 0x133c01e80a3096a 0x25405c8837092a)) (q (w 0x2f52051c1af031e 0x6bc5f080130036 0x74404a853b031e 0xca43ef401b8146) (w 0x6e0c7801b0173 0x1af40de84190b3d 0xf400e80d70706 0x12cc267801d17c2))) (q (q (w 0x2540d78495106e 0x6e00d80a303a2 0xc1204ac9dd0fa5 0x15c435440a38612) (w 0x1acc2b888248187 0x1bea061c0c3105a 0x282a063c3970776 0x31c20784d3028e)) (q (w 0x15ec07d8495072e 0x30c00d417b8b02 0x134c01c8bf68187 0x160c00d4187828e) (w 0x1ad43fa40c38186 0x6941c241898d66 0x16545f483430eba 0x2a8c20f89a70c6a))))) (q (q (q (q (w 0x2f6c25a84b714ae 0x108431a418f856e 0x236c0cfc419033b 0x15ec0878bdb02f6) (w 0x2fa42128bb682f7 0x15ec0bd84b3034f 0x5ee0868bdb092a 0x69e5ed8517034d)) (q (w 0x6764cf819d081d 0x166431a8421134d 0x61c0f982ed071a 0xadc5ed819d1416) (w 0x6762b38495031e 0x282c1c682ed030d 0x6742598acd0b2e 0x12540c782b717b6))) (q (q (w 0x125415b818f02f6 0x1fd2061c0c30036 0x2ba0bdc6a30d42 0x30e061801b0ae2) (w 0xbda0c7c05b07e9 0x30a0cec1f3068e 0xfca061c01b0b06 0x7ea0d5c3bb00b6)) (q (w 0x6be2698b1307d2 0x36e1ce86cb01b6 0x6ec05cc5830171 0x1c3c3a885410326) (w 0xb6c19783230ae2 0x1c7c06d80030032 0x1bfc20786eb0dea 0x12dc20f8a570e66)))) (q (q (q (w 0xe2c08495096a 0x63a06dc6eb17f5 0x1ccc1ce8441087a 0x40c380db0e4a) (w 0x295c20f8003000a 0x6c24a84b5096e 0x51406f40038186 0x5dc4f9400582ea)) (q (w 0x8dc10882ab140a 0x5c00c8bf30466 0x6ec00286cb003e 0x1ccc2078be90dea) (w 0x295c0018581083e 0x125425a84b70036 0xe7439286ea8007 0xd401d83f516f2))) (q (q (w 0x4220843d09a6 0x2de401d84d2800b 0x236c37583bb00b6 0x1600080050e66) (w 0x107c00280030171 0x30c25b8a57096a 0x6c2b884950036 0x134c1e08bd88007)) (q (w 0x61c0d58147162a 0x1cac07c810b1802 0x1ccc3868be90dd6 0x69a00cc4b1092a) (w 0x305c15b80190a7e 0x232a00cc5170b02 0x2e62bd8581000a 0x35c37586f5035d)))))) (q (q (q (q (q (w 0x2e43ba800511b6 0x67c2bd8581003a 0x642598c17056e 0x30443ef4005892a) (w 0x1f9a002c0050033 0x3e460040b990ee 0x6c2c1800481b7 0x6c2b880030186)) (q (w 0x1600983f68007 0xe1a00dc2b70c69 0x12061c1910316 0xa0c30a40058836) (w 0xa06fc62d0c6a 0x36c25b4003844a 0x5de08384b482eb 0x1f020c3c9090f31))) (q (q (w 0x1324497418f8006 0x67e08387988323 0x1e220d3c6e115b1 0x142458041ab8112) (w 0xcec1a08700835f 0x1e8408387d683a3 0x1424047848a83bf 0x1e9408387da83f7)) (q (w 0x1fbc2b88c12844f 0x9b620c89a684a7 0x2c7a140c6df0f91 0x80c555428d8106) (w 0x23c284816e8547 0xb9e0a0889685b7 0x29e2174c6a30fbd 0x2b743cc42eb86c2)))) (q (q (q (w 0x2bfa192c2530647 0x3bc2d08327836a 0x19a426484af10a6 0xcb641b81390b26) (w 0x1af2197c01f0165 0x35c00e841907ca 0xf4429859d0966 0x7641b8495099e)) (q (w 0x1faa198c4730f09 0x1a7c0da81e107ba 0x164c33484c91786 0x1eb409c84af0fa2) (w 0x14ec41b80030f82 0xcce1298325003a 0x5f414386070b91 0xbdc16b83411106))) (q (q (w 0x12dc00f82f30e3a 0x1b0c5af86e51416 0x5145f8843b133e 0x1a7c3e681c9126e) (w 0x20dc24a84cf007a 0x7429d85390a66 0x20dc01e80c10006 0x741998495099e)) (q (w 0x1002143c25305d2 0x133c1d985a308ba 0x23c24a84b7072a 0x30406281c90fc2) (w 0x12542678837007a 0xa1c192801d0666 0x1e62060c25305d2 0x5043cd425392b6))))) (q (q (q (q (w 0xc9609c8836850f 0x5d2060c0c11825 0x14dc24a83b5018e 0x12dc19782f282eb) (w 0xcce3008aae865f 0xe341c382b1185d 0x7b43c04375838a 0x7441ba438383ca)) (q (w 0x14ec3de4375854e 0x30606087ee876b 0x3021eec6070c65 0x10ec20743e98b06) (w 0x168c4d78b2914be 0x10262b78153020a 0xc8a205c1410f39 0x1b2c05b442187d2))) (q (q (w 0xb1c12740b781b6 0x2da06dc20315ea 0xcb205bc10b01f2 0x7bc3f381e3124e) (w 0x1084001885b031e 0x1dc06d40f987d2 0x36e08b8127001e 0x164c41b813915fe)) (q (w 0x108e33484c9095e 0x132425783250501 0x108c35b80030cd2 0xc42d83e901f2) (w 0x63c06d818f0842 0x1f7c001842110b6 0xe645ab40db8fa2 0x3d408286ca81f3)))) (q (q (q (w 0x108630586948503 0xeec269803507e5 0x108e20d83f68777 0x12cc0888005183d) (w 0xdbc33880f9016e 0x35c267803d1152 0x30424a8b47106e 0x1606d83e902a2)) (q (w 0x164c287828d02dd 0x19a426484af000a 0xc341f488370272 0x307a002c3e3031e) (w 0xf41b7814502ea 0x164c19385a2816f 0x12dc20f83e5016e 0x1324257800510a6))) (q (q (w 0x4e424a84cf0cd2 0x30406d83e9106e 0x133a002c18f061a 0x12dc20f8837016e) (w 0x3040778853092a 0x3bc25b83e5126e 0x12541f484cf000a 0xb6c3f0400581b6)) (q (w 0x63c05bc30d0fce 0xfa441b80050272 0x5d653d83888223 0x5f423c81b1016a) (w 0x1b943a08a4106de 0x10ec566870d16be 0x14cc57f81b50b46 0x164c519801d0a72)))))))) (q (q (q (q (q (q (q (w 0x132425780d70222 0xf409c89e70cd2 0xfa441b8495099e 0x63c18680c101b6) (w 0x4e405b401d800a 0x183c59a8174816b 0x2d7c520836f0d32 0x2bfc0da85a30876)) (q (w 0x107c05a85930a66 0x12bc00e8853096e 0x4e44f386690992 0x20dc24a84cf007a) (w 0xc3406080db07d2 0x25da00ec005031e 0xc340b885090d66 0x1e240fd878e816b))) (q (q (w 0xa341d980b503da 0xd141c482b10fce 0x6ec5af8a3d12ca 0x19c434c8c1f0886) (w 0x279c26488a906de 0x1254267803d0272 0x2d620f80c1106e 0x12dc05a8a330f59)) (q (w 0x74077812310a6 0x12541f4818f000a 0x1e62002c0c101b6 0x1406d80c115ce) (w 0x761758252800b 0x12da002c0050fa1 0x182c31740b5830e 0x5a41fb81aa816f)))) (q (q (q (w 0x306c03683830836 0xb6c0a8836f06ea 0x44635b87de81b7 0x1b421140db81b6) (w 0x21a41b783751836 0x1b440d787e101b6 0x1b2436186cb03ca 0x43c01e87ad0d82)) (q (w 0x133c07780fb021a 0x125441b8139096e 0xfa400280c10006 0x78c57f406d82a2) (w 0x314077886b0fbe 0x20dc3d68139096e 0x54403687e70a76 0x19a424a84c9095e))) (q (q (w 0x2d41f480050006 0x1b600282e5092a 0x107c3b6836f183d 0xfa424a84cf0182) (w 0x133c1f28937000a 0x1a6205ac3e9092a 0x23d2062cbbb12ca 0x2fa439980c50682)) (q (w 0x2d7a062c3bf083e 0x442062c0c5177e 0x3a06dc06d016a 0x3540f180211682) (w 0x133c06387ad17ce 0x1f9c28785330a76 0x36c09c88690fbe 0x12bc1f18837016a))))) (q (q (q (q (w 0xc33484950992 0x86036853107d2 0x12542848b07099d 0x23c036839507d2) (w 0x31205ac0210fc2 0x14ec299841f13ce 0x2b442ea40c5807a 0x2d7c44e821d0872)) (q (w 0x31e1d987e10fd2 0x2f1c56682851781 0x189c06383bf147a 0x48408a800f13c6) (w 0x21a43ef81e315fe 0x4e4267803d018a 0x14cc29d88370f5a 0x12bc01080b50fce))) (q (q (w 0xc33484950992 0xfa400280c10d22 0xfa4191806d083e 0x18fc0d485228043) (w 0x2d1c60e80f91836 0x282c07d84b3072e 0x125425a84cf007a 0x1b0c364837480db)) (q (w 0x784448803d0f16 0x43c57f87b5099e 0x4e407780fb021a 0x12bc41b8853065a) (w 0x125400286690992 0x3160f281ae816b 0x1f9c05a88c510d1 0x1eb403687e1018a)))) (q (q (q (w 0x214c09c80ef021a 0xfa40608003106e 0x1401081770f32 0xe00187c1092a) (w 0x16178826703f1 0x1e82010c41b07e1 0x133a036c7b50202 0x2d624a88370812)) (q (w 0x2fa2060c1bd11fd 0x7fc29740c7883e 0x40630c85d281b7 0x25a20bac077001d) (w 0xd844b641778c06 0x6ae297825c831f 0x6aa0d7c0030fd9 0xa3c1af8ad312fa))) (q (q (w 0x23c0d5c24b049e 0x79c1c941bb8406 0x5d6041817483cf 0xc144c1868b0b69) (w 0x6ae10181aa83f7 0x24420bac5d902ea 0xa362db85b5005e 0xac6325864f0602)) (q (w 0x19b416dc6af0a21 0x132425782030562 0x3a175c175035e 0x46c3d643238ebe) (w 0x28cc3f7411b801e 0xd645b7411b8236 0xc8c08d87df001e 0x1ec04386af0fce)))))) (q (q (q (q (q (w 0xbac10181ab0d3a 0x18ba08dc7d1035e 0x1fb2175c635087e 0x1f44001811b061e) (w 0xc8e2d68a988237 0x10520bac30d02e9 0x11341f04327879a 0x266a196c403080e)) (q (w 0xdc2e54375803e 0xa3c111438387e6 0xe263618c2e8447 0xbd21f0cbed0b39) (w 0xf0458842f583e2 0x7760ee87788783 0xbc4179834103f1 0x1adc2b7882283f3))) (q (q (w 0x2cea1f2c7fb10c6 0x31c2a086090ea6 0xfa62288414818f 0xbda204c36f1479) (w 0x1abc3f34423802a 0x642222c1af084f 0x11d60d784450d3a 0x16841a085391491)) (q (w 0x72447a836f167e 0x11d4222811b092a 0x1f7c0d786ad0fd6 0x1a743f781af0d62) (w 0x4343de411b835e 0x11d62b78adc888b 0xf0223cc0691301 0x1f42245c8d1163a)))) (q (q (q (w 0xd643e844d390f6 0x143e0ec89008a13 0x1f42288c1d915d5 0x118c4f2430b8616) (w 0x14862ef87ea8a3b 0x16cc01486890335 0x248c0d7452f8b6e 0x15ee49187ec835f)) (q (w 0x14be1d481210a5d 0x175a2c0c07902d1 0x3c12e83d3043e 0x5a22cac64f05ba) (w 0x16da1fdc16d07f6 0x1cc22ccc3a90416 0x125425a83e11416 0x167e2f5886887c3))) (q (q (w 0x1f022d5c9950f89 0x1ee22e0c7eb0bd6 0x16da2ecc7ab0bd6 0x20b22efc395170e) (w 0x174a2fac7cf0bd6 0x17ac3d246078c3a 0x17ac3df46158f2a 0x80c19146198fb6)) (q (w 0xb1c48682468c63 0x16b457a820301b6 0xb1e2cf89e2848f 0x2a0c1ca89a907f5) (w 0xfee09c81e30a5e 0x15bc47088370f72 0x1adc35a84951042 0xfec3d5452f85ca))))) (q (q (q (q (w 0x1f242b788e1106e 0xb94163852f0bd6 0x17d42d586b7092a 0x1652163c6a30d6a) (w 0xfee1848843110a 0x35c085803d17c5 0x12d446888370b3a 0x42e29d856f092a)) (q (w 0x1adc41083fb0bb2 0x166457786a30bea 0xfee35a85ad0b56 0x221409c8581001d) (w 0x1eac41b81e30246 0xc243e4856f0216 0x14bc2f583fa8a5f 0x16b416386190b32))) (q (q (w 0x1a8c2fa85ab0d6e 0x17ac41342c78d6a 0x1a2c48143fb8f96 0x16b4163835b06b2) (w 0x15ec0d7861507f6 0x81455542c78d6a 0x2b2c2d0452f8752 0x1e1420081c70b62)) (q (w 0xb341618a250c92 0x87444e85d50bae 0x1a8c35a8ab707a6 0x160604785ad0626) (w 0x12bc08a832515fd 0x160400743258992 0x15bc192852f0b03 0x1eb40f183130d6e)))) (q (q (q (w 0x1f8435b87e71282 0x16022cac7d11246 0x13240f1892f064a 0x14bc18986a30d6e) (w 0xc9447087bc864b 0x165405788090fba 0x91c3518923092a 0xc9616387990626)) (q (w 0x1e843c989410f2d 0x1f544a087b08b03 0x9342c0808f1006 0xd741ac838f121a) (w 0xc941ad8391069e 0xb1e35b82c70fd2 0xb1c192c5e913c5 0x278a0d7c1af0af6))) (q (q (w 0x6bc2bd80030bba 0xb1e16c80b2835f 0xe6c2998c030d25 0x2cc25a863f11a2) (w 0xd3e24a8893065e 0xd6e18382471069 0x1a4c2df834f0fcd 0x50c09e832f0c7e)) (q (w 0xc24a8837099e 0xcbc2b787e6865f 0x15ec0d789090fa2 0x11d4410432f8d6e) (w 0x1f021a7c0030bd6 0x6bc197834f06b6 0x1adc35a857b0006 0x70c47b43298652))))))) (q (q (q (q (q (q (w 0xf944158823065f 0x1ad419481af1246 0xc9400141af8d6e 0x6be3ef8329035e) (w 0x198c12e890d0c0d 0xca61d188d2864b 0x14c4259434f882a 0xe3e30b83ca86b7)) (q (w 0x1a3a1c8c6ad0fd9 0x7421cdc67b0a9e 0x118c4d343cb8d92 0x11d61b6875a87cb) (w 0x6bc2a7c2b71191 0x1abc3f387c10fd6 0x180c52d87e88af7 0x15ec49245818c02))) (q (q (w 0x15bc05a457b8722 0x16560358160816b 0x17b452d86011561 0xec4541459f88da) (w 0x181e02d88ea8beb 0x74230bc36f0d31 0x72458546198552 0x122404d84368c97)) (q (w 0x10de2fe83a30ac2 0x12b211dc1210475 0x8d2075c0eb0a5a 0xf642eb405b80b6) (w 0x14b62748b6c895b 0x2c8a08cc4ef0231 0x17744c645618936 0x6ee18681ba8ceb)))) (q (q (q (w 0x29d2186c5ed08f1 0x10f452e44798aee 0x1aa61b088848cef 0x4c4182855f149d) (w 0xe45fc46ab86c2 0x91e18382468d7b 0x1b661b0812310f5 0x18ba36dcb4b0f31)) (q (w 0x11342e846dd84d6 0x1b8e03188ca8dbf 0x1b6e0d783170db5 0x1ab43f48a410fd5) (w 0x6bc3f087990b9e 0x1abc3f38c0b0db6 0x1e622e7c9250af6 0x19c0b046db862e))) (q (q (w 0x2caa376c1d70dcf 0x2372290c6ad0a42 0x12543f384b707ce 0xf9c285879887cf) (w 0x46c60586db0a42 0xf9e2bd85cf124a 0x7ec336816705b5 0xc3c0d582030562)) (q (w 0x7ee2c1840882cf 0xac629886510d1d 0x2f9216dc3e70fd9 0x7340ad43e78d92) (w 0x14860fa82f28a17 0x173e0ea81db0f25 0x1bde264892f0b45 0x1eb22bdc57b0fd9))))) (q (q (q (q (w 0x1bfe3e886fb821a 0x2122222c4450fb9 0x61c16d4709978a 0x78419886f68e1f) (w 0x1a743f386ff0fd6 0x15ec28681b50d5a 0xcc638782db01de 0x46c325862b1191)) (q (w 0x6bc2bd8803100e 0x46e35689250662 0x1fac3f3846d0c95 0x46c3568925035e) (w 0x3bc00e411b8d5e 0x15ec08d830f05b6 0x13240dd8166803b 0x7408d857b095e))) (q (q (w 0xaa4381401d8fda 0x17943e6411b8566 0x179441441678bba 0x292c2d541bb8f9e) (w 0xdf448a42db932a 0x12545df88d08663 0x14e42998b5e8a1b 0x1254268803d07c2)) (q (w 0x15bc468850d07c3 0x1114449450d892a 0xe3c19484150736 0xe543e785ef1012) (w 0xc48182750b66 0x17e452885ad003a 0x2ff422189048737 0x6bc24a856f11a2)))) (q (q (q (w 0xd3a222c68f0cde 0x10521a7c5ad071e 0xe3e324867b071e 0xd6e2fc835b0d1d) (w 0x4341a185df1125 0xe6e34f839a8af7 0xe6c13a864906b5 0xe5452884951206)) (q (w 0xe6e2fc85ad0b66 0x20922d5c5ef1005 0xca41c7462b8d3e 0x17bc1b0880906b6) (w 0x14ec34f87cf0f7a 0xe541cd862b0966 0xc24a85ad0b66 0x6ea1c7c5f9003a))) (q (q (w 0x74001838f0d3e 0x1f241a785aa871f 0xd6c22286490cf6 0x16f4313825f04ea) (w 0xe54259853114a2 0xc2fc85ad0b66 0x97e00e838f092a 0x1eb45af83610dad)) (q (w 0x26ac29c84d1007a 0x16f42b788d10216 0x42e24a84b30a62 0x16cc1ca83e30fce) (w 0x16b412f8903071e 0x17bc3e0434f8bf2 0x16b42d983950216 0x42e00e80030bf2)))))) (q (q (q (q (q (w 0xd3c08585ab0f91 0xc2d6825f1206 0x42e1c785f9003a 0x110c2df83e10fb1) (w 0x17943e0425f8006 0x74001810b0fd2 0xf4c007410b8d66 0xc08585c0869f)) (q (w 0x14343f3410b803a 0xfac49b438f8b7a 0x12541c787e711a2 0x6bc5ff87d10006) (w 0x97a1c7c6b3003a 0xdbc49b869907d6 0xc24a856f11a2 0x133a12fc01d035e))) (q (q (w 0xdbc2c186990b7e 0xc24a825f103e 0x2ffc1c7801d035e 0x1af4468425f8d66) (w 0x168409e853902c2 0x12540ed889302b6 0x94c449438f8ade 0x19441ca835b06c2)) (q (w 0x5d41018a99055a 0x97e12f810b092a 0x105400784ab122d 0x198c53b832512fe) (w 0x14bc19487ef0cf2 0x1fac2f487e10a1a 0x36c2de825f035e 0x74001810b0b5a)))) (q (q (q (w 0xc41a87d10fce 0xf121adc25f003a 0xa5c01e8bbb0e5e 0x10342bc8837099e) (w 0xd0435087ef018e 0x17a40f882f705e6 0xe543f5841f1556 0xc24a8893096a)) (q (w 0x16f41ad859304be 0x740d785ad0af6 0xe6e12f87ea818f 0x13420cfc19f018d) (w 0x1fbc06281390b06 0x12540cf87ad0fc2 0x16b42bd810b06b6 0x17a406380ef035e))) (q (q (w 0x1a8400e80030736 0xc41a87d106b6 0xa8a062c01d04be 0x31e08580c5175e) (w 0x67e3d2808f100d 0xb7c007890d15f9 0xc0c297864f05ba 0x94c2f483610fc2)) (q (w 0x16b406d82030fd6 0x97c00e800301de 0x5d408580c5018e 0xc41a80c50216) (w 0x201200ec01d04be 0xbca062c8070bba 0x4f40ad40c785b2 0x6be0a1815a8217))))) (q (w 0x1ccc5708519099d 0x50c26842538e5e 0x97e39982530a32 0xdc10b435b88c6) (w 0x152c2ad84148737 0x474252888a87c3 0x81b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,88253540411941717050294276),(3,220453289377796),(12,786496),(13,4169450606598088564777),(14,712789),(16,3837341644433029382212),(34,1108012517093875847),(45,3837251556495415623687),(54,8264843990133075779605),(62,65288783476248604302254213),(64,62871559003799854209179781),(72,1121527164602957921),(74,58035007166108946034851892),(81,7121289988698641997972),(82,292768064599228445),(87,8456503360),(88,292758717542432797),(89,25692699257109127823933444),(90,4685909891720541315093),(91,4685981960860726591535),(92,917600),(96,69825498677277),(97,418870503634346005),(98,8855473093254163800136),(99,29139474219027),(109,15168020649),(111,906210194089666828644727259214),(116,12081062043),(117,117661972979867),(124,27203967239142594794635270),(128,9076883578784056729766),(133,391830761445163027),(136,1843264),(137,25389360799403214108672004),(140,7933059319581075726472),(141,1842034374364053553),(150,99516339626118),(153,117110136283270),(171,34155954870293305093595161),(178,382841706011574301),(179,1080956277666685031),(186,12148088985),(187,4686026999605779816518),(188,1108012516356202662),(189,17113546816),(193,113811198795911),(195,98966247743509),(196,16174022720),(199,828761848245624985),(200,139644487065687),(206,238715522013962260),(207,8855198339041673674776),(211,88859885128367218314510359),(213,101167217844360),(215,391830761445163015),(221,9371981909726180876393),(229,130618134431408136),(232,1819489987679658030),(238,508960088569397265),(239,8264952076524132671509),(243,58337681405931764137042065),(252,88253983147315782721110020),(253,572019281995948097),(268,959372835650085017),(272,9076838540037124849798),(273,126455716831366),(275,8855247886883912065045),(279,382835108740366361),(285,66497856775238581711151237),(290,85771571437601),(291,127006546501801),(297,67294236325151776657194310137004228614),(299,2361457992901016780828),(303,67294236325151776657194310137004228633),(310,4021795576570601578540),(311,1085498366040055973),(320,1842018978516606982),(323,864774697177841687),(326,1017930077441392789),(328,7047444454062500708488),(331,69825297104947),(337,127006747828393),(339,4362461201),(342,16174842020),(344,129757607329885),(355,210474592314386612064247398404),(357,106115355779217),(365,1080973873006977129),(371,47832312815641),(372,2089024),(373,508966138500735024),(378,743126927422144532),(389,136902151184436),(390,508946894631018513),(396,66498890031610683836121220),(401,16175128740),(402,9408879933363091505321),(403,981896882443313287),(404,15168282825),(406,69521204585161854402232454),(407,508960090515644441),(408,4538191810746502094868),(409,8818052631170562662417),(410,9187496480434065678505),(411,1108009767241474203),(421,2250764014361342476316),(422,1080973868241920017),(423,1040442028197036164),(429,551276211826406741100651624529339508916249),(431,12685058222),(442,3136216737647807332357),(449,31435871780652443064893447),(452,2398360480549229871108),(455,38386973832974677137629204),(456,1974392),(461,1324114368627269641),(470,99516876472454),(474,9371648620262064889941),(477,3837314625584044212231),(480,31133160660864922755940356),(485,19647295310230786880356356),(494,4169432591649823129647),(495,1076486768202145926),(496,14832804046),(498,34156176231219990182330412),(499,18438258778621570254422020),(500,131406270963916),(509,8855473075661977755750),(516,572019281996005441),(517,900803494196871191),(518,118761551274131),(519,224306412503116),(528,572024230469156911),(529,270245116042616837),(531,2039904),(536,118761551708365),(539,112713432014993),(548,572019280922140745),(549,990910679573217349),(551,8228220748206916026504),(555,53332622934045),(570,2576026970911664750211264705363974),(572,69826572460049),(574,123709689569481),(578,1080990362527146057),(581,2576138397605823842787032280743940),(591,14757823148216879308818),(598,9076838540037728813191),(617,1112492474402766900),(619,69825498578969),(620,900799097895395409),(623,999917878962077846),(626,1013428127551529110),(643,9076811516241478590614),(644,12953559092),(645,292749920375586836),(647,436871705521209361),(648,436871705521192977),(654,18777313064477542043534285155434807300),(655,292766964148019217),(656,238718270792957957),(662,123709488275589),(663,127007083274373),(675,123709756727450),(679,572019281593114665),(688,6107619353),(698,53331683303456),(704,1121466133787828321),(714,328785314934104084),(716,124258304303237),(719,75264155175732809044598825),(736,131952670613609),(743,702645111263600673),(746,130857387475110),(748,8855193845888011018268),(751,1017851452963856404),(762,68312131146558088448114820),(771,4169401049959085973511),(778,8855193843688987762712),(779,69826371108929),(780,14905478154053432549425),(792,132506654777513),(826,4686017992406793510960),(827,572019280922157135),(832,9076816018191502762162),(834,86321931657350),(851,16711688318),(852,101167217746067),(853,117110337872029),(863,21761550277852453192908804),(864,216055242866692),(865,218254266122244),(866,414377898519330841),(867,213858904293420),(868,222652312633348),(869,224851335888900),(870,53327991848968),(871,21762140573662811898560516),(873,145689183371308),(874,3318025),(876,1112490275178258585),(877,136901614182424),(878,4169459613796068098093),(879,9076870067985174896847),(880,468430992672219143),(881,222852783929084819268595425286),(882,3350811),(883,328780366661976081),(886,328798508603834385),(887,3186983),(889,3252519),(892,216057927548972),(893,85767611654165),(894,217707194990636),(896,222105241501740),(897,224854020571180),(898,167679415926828),(900,38387564232378275183706150),(901,3350833),(902,216060075294796),(908,3350845),(912,3252549),(914,3318085),(918,3252551),(921,222657145061452),(923,217709342736460),(930,3318097),(934,3219805),(937,3318109),(939,18135842856281024290144260),(941,18135842856281025699545094),(942,292763116058705949),(943,828761848581095571),(944,959350843269857414),(945,3285357),(946,1643855650264489988),(950,69823350874141),(953,14647138180724011745284),(955,17046183999),(957,4462657519994195737160312458649670),(958,4169401060404647960601),(995,9371909852130196578344),(1048,463922444504809545),(1050,131956831363177),(1052,69825297276990),(1053,110511187443849),(1054,53332152991769),(1055,382838957635182617),(1056,7121289988699581522068),(1058,9408879927867479834831),(1059,130857387319462),(1060,572024230469492798),(1061,7859263343236157448361),(1062,51682885394454),(1063,959353042293014660),(1064,1130524467246309524),(1066,9408839395470833500310),(1067,7969952822025367494789),(1068,16710893632),(1070,8302025742199402438809),(1071,864776896871931929),(1072,4464621033075656753200),(1074,8006751703236677795904),(1075,106115288473640),(1076,101715093749800),(1077,101709120864280),(1078,9076838540038265970854),(1079,1040449724912705683),(1080,572017632124526614),(1081,968384434159108228),(1082,972894631594926281),(1083,1843312),(1084,1013428127148482695),(1086,7969952819276588228756),(1087,9371635122109512581172),(1088,8855126288044705611828),(1089,3320765255823988736044),(1091,119861063303365),(1092,990910129817165977),(1093,972894631594533012),(1094,101715093651496),(1095,8892199939422498881672),(1098,69825498669118),(1099,29139004497942),(1100,14832746653),(1101,46733808001044),(1103,968358042658717828),(1104,118207768879236),(1105,69825498578976),(1106,436895898602676292),(1107,124259109470341),(1108,69827176357953),(1109,972894631594893460),(1110,117108257235078),(1111,972891882211803145),(1112,972888033584619529),(1113,972894631594500229),(1114,15168315597),(1115,8855455092055700259016),(1116,136901614051380),(1117,136901613223960),(1118,65288783381671362859958405),(1119,124259109773476),(1120,45633759518740),(1121,83023128215684),(1123,69823350833184),(1124,69825498456112),(1126,31131979875570177766735876),(1127,15839543365),(1128,572010484829143110),(1130,15168282788),(1131,1108009767241474195),(1132,1062970470016843933),(1133,3320765255824928448516),(1135,1108009767845642418),(1136,436895898602479645),(1137,15906586830),(1138,4685909894469454929945),(1139,382851601616109593),(1140,508960090381426720),(1142,4169401049959085973529),(1143,108312969494662),(1144,436896997510029337),(1145,4169292949822187552793),(1147,508960090515644448),(1148,900782054391398432),(1149,508960090515308561),(1150,13154230309),(1153,1062973768954380456),(1154,314473646348514927369418973228),(1155,136901614182452),(1157,238708374114467845),(1158,1040433780048076967),(1159,6936804533563104067718),(1161,436900846605959197),(1164,4169432588350818664516),(1165,9408965512754617892927),(1166,3837251568591855493145),(1167,508963937866604583),(1168,851279296895164548),(1169,2039872),(1170,2039934),(1171,85768417288277),(1172,382843355278901268),(1173,47830903496724),(1174,328780366661976069),(1175,139652338819167),(1176,69823350931488),(1177,1080917243191697440),(1178,1121531561441304760),(1179,53332153073729),(1180,9371846778646742966353),(1181,990910679572783237),(1182,1013430876733325513),(1183,53332488675393),(1185,1121531561642467481),(1186,828761849185075333),(1187,572024230469419055),(1188,4868332964281059952614886513688712),(1189,67625669918740),(1190,990910679572709445),(1191,1067415241476603952),(1192,47833118089224),(1193,972895731307806868),(1194,968391031027835033),(1195,69823731201487537983512728),(1196,4058752127208035762198),(1198,572024230469492830),(1199,136904701427878),(1200,74357239914028594649227462),(1201,1144046262788087982),(1202,38387490413869084560539692),(1203,3837386689776091471910),(1205,136904701575352),(1207,463922444504735766),(1208,846777897163235461),(1209,1035937876733272169),(1210,8855473099851636269140),(1212,65288783381671362860032133),(1213,3136320334185749331972),(1214,1022420481855627428),(1215,1148544912062750855),(1217,1022418282630906004),(1218,127008023036070),(1219,3837283095438514528273),(1220,109407715909714),(1221,8523368653936024158343),(1223,1080943079768596521),(1224,8117414138988519596126),(1225,1013428677710069908),(1226,1080973869852729385),(1227,4169432588350818648072),(1228,436895897662758937),(1229,382843355748802580),(1230,74357461301979076928020630),(1231,1837530776884428881),(1232,144131132672245765),(1233,53332421550112),(1234,508942496047636512),(1235,490941842641748012),(1237,53332421550148),(1238,572010485097168925),(1239,572010485097603104),(1240,46731391868947),(1241,1148540514956067020),(1242,617050326775963684),(1243,65289669037080275546341511),(1244,972894631594729629),(1245,9408812373322977894601),(1246,1823973793681547270),(1247,544750441485071170487064445008),(1248,508960089911697440),(1249,8523595835),(1250,1787975784061992985),(1251,328785314934104086),(1252,990910129817329812),(1253,9408965508355497582782),(1254,69827176046639),(1255,69825296998447),(1256,33852284393686771224117264),(1257,33853465129440271045066768),(1258,33853243727977340482420752),(1259,1040453574143418569),(1260,4501505510174121058354),(1261,3837386691975785865248),(1263,14610258205025279508553),(1264,1581168),(1265,917568),(1266,230284051016056423103342886916),(1267,69825297129531),(1268,17113677888),(1269,139650929770608),(1270,8456634432),(1271,130857387614409),(1272,990910129817288852),(1274,3837283095438648746009),(1275,4685909891720273322016),(1276,468396903785209861),(1277,1040449725718405270),(1278,8117535783463230546077),(1279,12027664488512367419431),(1280,69826370846779),(1281,995412625301143568),(1283,9076798001594171441302),(1284,314465183056012789434441646124),(1285,1842018980395655174),(1286,132505782591689),(1287,1824027674583752780),(1288,1783495277937418316),(1289,1121517267924459668),(1290,427876601364160520),(1291,9076798001593969074199),(1292,981902929958609095),(1293,968391031363379333),(1294,972891882211819653),(1295,7969952822025031950483),(1296,8523395679932774531204),(1297,66498484090639526938181777),(1299,328780366661992455),(1300,91882494582086001410482192),(1301,792726454291169289),(1302,468430992672694351),(1303,999917878961578119),(1304,436900845800595473),(1306,905307647540011140),(1307,65289410679069454651039877),(1308,1013428677709955220),(1309,508963389319012425),(1310,572019281996005438),(1311,572019281996030014),(1313,3837386660635610390535),(1314,7969822190145161560199),(1315,16577495204),(1316,2576145822525718206518734099038252),(1318,8117526762518939476116),(1320,15839584420),(1321,15839584452),(1322,9076770979996407218326),(1323,52232909922324),(1324,990909029500231833),(1327,1842020078028251140),(1328,232759931426677612220204130308),(1329,120960709206217),(1330,136903627710648),(1331,1013430876733251732),(1332,1013430876867567764),(1333,1126035162276708530),(1334,990910679573217413),(1335,7268863942938726662278),(1336,238708374383042582),(1337,544758000333941088814342766726),(1338,62128917299217),(1339,1148544913740783817),(1342,53332488675353),(1343,83022926889047),(1344,8523368657784919343254),(1345,1017921280006226052),(1346,64987179224159199817810068),(1347,123709488275652),(1348,8523368657784315347080),(1349,1126029663510429853),(1350,9076770979996205965462),(1351,1121518367436087446),(1352,53332622934041),(1353,292768063391268881),(1354,9076798002144061571207),(1355,1121518367436087431),(1356,16175087780),(1357,118211795853513),(1358,118211795460249),(1359,8892303534860459868296),(1360,68010268698602297154412704),(1361,292763115857453076),(1362,69823350931481),(1363,990910679572709523),(1364,117111478493331),(1365,15503753380),(1366,1085485721992159433),(1367,4169459613796873543697),(1368,4169459613797343305769),(1369,129757875970249),(1370,436884902144081949),(1372,69823350833169),(1373,9076798003793396162710),(1374,15839420612),(1375,950367285595668612),(1376,65289410679057909309161607),(1377,75565981140045614954446896),(1378,7969930299079092674713),(1379,1013428677710069956),(1380,8302025743848535490655),(1381,137454792704093),(1382,1837521980522930254),(1386,1148548762367180998),(1387,1837528577726980174),(1389,53332622778385),(1391,131957436235919),(1393,69824827367446),(1394,15838257189),(1395,69824827367449),(1396,68009751991575211039375496),(1397,184665178586120209),(1398,1013428127954018457),(1399,15168086189),(1400,118211795820692),(1401,9223881000793783410705),(1402,106115422920873),(1404,55616823422429918951276679),(1405,990909030104375444),(1409,12839352759550854438940),(1410,114905475432480),(1412,123709488275604),(1414,463918595274121235),(1415,4058752127208774099017),(1417,463918595878494230),(1419,65289927187903518518485139),(1421,508960090515644445),(1422,69826371084375),(1424,572019281995948057),(1426,30830486416546749686530052),(1427,1022438075987951764),(1428,53332622811168),(1430,83019436843090),(1431,191870819483724),(1432,28110846098320300186370076),(1433,172882053839365383047538598453573272616964),(1436,2140029502325107515398),(1438,4169459613798484222000),(1441,3837359664329499680836),(1442,65289410719601851297374341),(1445,47833118089236),(1446,1787942797505085444),(1447,9076838540038265684103),(1448,1040455773166313607),(1449,1783478785128718412),(1450,13503521126143398363185),(1452,8117526769666905809044),(1453,990909029500002437),(1454,1108016365720846471),(1455,30830929165428868883472390),(1456,436895898468089885),(1457,436895898468065297),(1458,382835107062530056),(1459,69823350833181),(1460,121502545199136),(1461,69823350833177),(1464,1842007985816510510),(1465,31131795439656287464644612),(1466,179771359150084),(1469,436884902143983641),(1470,391853304118059033),(1471,3837251556495415607321),(1473,162179173105668),(1474,257522661627091286292695138308),(1476,4685981954812607651913),(1477,382843355748802585),(1478,65288783381669163635449991),(1479,810742502202318997),(1480,222852783928994738480156295172),(1481,572024229798355023),(1482,3099395315889243996164),(1483,3837359658831538552840),(1484,69826370871355),(1485,25691813696313195137073177),(1486,27203967239144242183143449),(1487,3837283095438514528281),(1488,68010268698602296885641361),(1489,508942496182009897),(1490,860249655597301801),(1491,14610393325660497461292),(1492,508942496182009901),(1493,508967238012370989),(1494,123314603060305974304391213),(1496,4169459613798215843917),(1498,436895898468458528),(1500,468426593351049284),(1501,1819524072808636460),(1502,38387564232378275183771710),(1506,554003234286264358),(1507,4685981958661636603942),(1508,33551012273072582468943916),(1509,468430992672546863),(1510,53332622876701),(1511,4169432579004164341805),(1512,436884902143926289),(1513,436895897461628957),(1516,807168341448865030987638505513),(1518,508942496181723153),(1523,12684099612),(1525,1567305453124837404),(1527,235236717867562655174820413444),(1529,88859885123832280323784710),(1530,3837138962656105013265),(1534,8707854098071546609758),(1538,468400752277233669),(1542,9371702642014968676377),(1543,1783487578738401321),(1544,1581152),(1546,1032288),(1552,200118431883308),(1555,69825297096763),(1559,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598594,get4 s2598594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc453802d098d 0x126c365899e888b 0x168c2318b2511a2 0x126c46844958ade) (w 0x18422f83ed14c2 0x14664fb85a28a1b 0xf9e190801507cd 0x156e1c386190715)) (q (w 0x16b445f45799776 0x17f41d585b88af7 0x9a413086348b57 0x18ae22f8a608c33) (w 0xe340b0829f1455 0x1af61598bba8c97 0x229a36bc53114f9 0x1c0237bc5ad040a))) (q (q (w 0xe3237fc33d068a 0x1c0235ec3870d7a 0x7421a3c33f068e 0x15e62bc86bd04a2) (w 0xf9a387cb4b0fbd 0xe417882f30516 0x2134438849d1072 0x1fbc2b784d109aa)) (q (w 0x1f9c0a0815d0d46 0xf9e3e8870f0d6e 0x1c3e19c83811585 0x1e62388c2d705e1) (w 0x9841c643e787ce 0x18b2389c34105ee 0x115420a47158bd2 0x24341d585d70ba6)))) (q (q (q (w 0x194c33e867b098a 0x1f7a262c5ad0c92 0x3fc3d6464995ce 0x2ca41ad85788cf7) (w 0x168c236856f03b6 0xd6e0ed856f0b42 0x2c9233ec1db070d 0x135443884430072)) (q (w 0x15bc079810302aa 0x22541b68b328e37 0x117c530849b163a 0x54c24a471d8ade) (w 0x1b3407981030286 0x304432444958e36 0x12561f184948d9b 0x54c38dc49309a1))) (q (q (w 0x1f8428988f71116 0x1fac24a80ef0992 0x1ad435b85bd0cf6 0x7436687e30ade) (w 0x25320a9c64907ce 0x1ac2f689970a26 0x10641f9449587c6 0x19ee0a18a268c93)) (q (w 0x21c4221849b13a9 0x15bc26a850f09a2 0x54e0a987d08887 0x1faa287cae310b1) (w 0x143c2b788710b02 0x54c35681530282 0x2e5c38e85a282a7 0x54c60a450f8ade))))) (q (q (q (q (w 0x1b36145894e8b03 0xaec15381d10719 0x37a38ec6c90d9e 0x23a406fc76915ae) (w 0x56436086cb09a2 0x265c5a183bb02aa 0x222c2638493072a 0xf8c2f4846d0a26)) (q (w 0x3cc08180ef0992 0x1c720aac55f0b26 0x5664a8883d0072 0x57c01c846316bd) (w 0x158441e85a31652 0x13240e1892f0282 0x2c9238ec82d0b7a 0x55438e471f88c6))) (q (q (w 0x16f441787bd105a 0x16041f380ff02a6 0x1b0436580de8e3b 0x13041ca84930776) (w 0x23dc289856d098e 0xf8c2f4846d0efa 0xf2a06fc5930992 0x8dc1188057050a)) (q (w 0xadc5bd838d05da 0x3cc08187ab0bb2 0x217c07f87af0f72 0xbb4112815885db) (w 0x1a8c3d7885f01be 0x3cc08180ef0b7a 0x1b5c07f87bb0f72 0x1fb40aa87ea81bf)))) (q (q (q (w 0x54c2c080df0b7a 0x2bea0aac71d07ce 0xe438f41598abe 0x15c441e815f0b46) (w 0x1c6a176c5bd0386 0xbb440381590ae2 0x3cc08180ef0282 0x54c2c080df02aa)) (q (w 0x147206fc71d07ce 0x57c2d18b290072 0x15c441e856114fa 0x37c40881410386) (w 0x16041f38103003a 0xe421d89e481bf 0x29f40af85a31652 0x5040e1883d0ac2))) (q (q (w 0x40c34f84c9125e 0x37e06f858107ce 0x37c34e81530fdd 0x54e32b832881bf) (w 0x2e9a0aac0df0fa1 0x119c31a86330be6 0x1dca0acc737181e 0x1e620a3c6c3028e)) (q (w 0x26b44ef42ed82aa 0x220a1ddcb290b46 0x19c452443cb8a7a 0xdf423386971072) (w 0xe121bec5e90e1e 0x1e0a1f3caa308ea 0x1f3223ac2b70576 0x7b43ae8475131e)))))) (q (q (q (q (q (w 0xd041be4475836a 0x22a446383850cde 0x14a1bec58306de 0x14e1ec85db08b6) (w 0x134424d877302b1 0x16063b687ac8a3b 0x17ce09285d98fde 0x14c443466f85da)) (q (w 0xebc007821d00ee 0x129432b864d1472 0xbb428089930946 0x14e1bc831b0cde) (w 0x5b42ecc1e50bb1 0xbb428080530be6 0x29fa029c7d10222 0x14042f98993094a))) (q (q (w 0x10a41f4466f85da 0x15942ec85a687d3 0x1342ed83e909a2 0x195c251866f009e) (w 0x264c51c864d0926 0xbb428085530be6 0x1f4408880530272 0x22aa027c4270fce)) (q (w 0x14e2fc83a5157a 0xfa62a584a3097d 0x1eb22ecc641099d 0x21022f9c7df0686) (w 0x141443a466f8256 0x87c1ec85da8daf 0x1214062421f8c3e 0xf6622885d0818b)))) (q (q (q (w 0x22a2242c0ef02b9 0x176e3e288310c7a 0x119429ec53d0b49 0x1c3e150838a8c3f) (w 0x28d238dc0fd14bd 0x1c76260816b094a 0x103c4ea805d0d95 0x3fc0b0810b035e)) (q (w 0x15bc2d18b29135a 0x14145ad871c8217 0x1c6e38d8510835f 0x2f441c68bcb0dfd) (w 0x75439989d5056a 0x220c1a2851e8e3b 0x26b44fb851f93aa 0x15bc4f385a31652))) (q (q (w 0x1c3e1b6870e8e3f 0x1eba391c1bd0f79 0xe6c1184729837a 0x1e4c0e9877e8737) (w 0x124c4c483fe8e5f 0x1cd636b85050116 0x1eb239cc28b0c5d 0xdc35f473b837a)) (q (w 0x8dc118810901ee 0x220c0f982af033a 0x27dc59489ad05ce 0x23dc2f589c30b46) (w 0x3a35fc56f11f6 0x2d6c1f483ff064e 0xc9e0458aa90e6a 0x1fc41d2801d10ca))))) (q (q (q (q (w 0x1cf62498b2c8e6b 0x257439fc63d1061 0xe9428284be8e8f 0x26b44fb87328e93) (w 0xaac5dd85a31652 0x1d662b7838d070e 0xc9e1d28505064d 0x1b2a3b8c54f0f81)) (q (w 0x8c407b81090426 0x103c4d381f3033a 0x19d458e8633083a 0x268453040f78c06) (w 0x273c5bd47758a1a 0x27dc3ba871f06da 0x1f1c4d68b290b46 0x1324313869f0f9e))) (q (q (w 0x1b34347471f83aa 0xe345bd83390dfe 0x440c946cd83aa 0x14f2008c0fd02c2) (w 0x158459840fd88d2 0x16842d184630ef3 0x76c3e6801d1652 0x1dcc0a281468eff)) (q (w 0x1dce5978542828f 0x103c221871b13a9 0x2ca42d189f70eea 0x110e2b781cf135a) (w 0x1414260873d035d 0x6340c582f68e37 0x1cf603981688317 0x110e4f684430f49)))) (q (q (q (w 0x56c0af805713c9 0x17c4d0477594be 0x242a3bac7750f07 0x15c365479780be) (w 0x297c0ad815f01e2 0x73c07e840f0f06 0x1e6a3dfc7a90f77 0x27b43df86a30f76)) (q (w 0x1efe17687f68f77 0xd1438789ad1411 0x7542b787590a32 0xda41b6851e8eb3) (w 0x168c4ea82b50716 0xad60ed856f135a 0x2ca228fc56f0a31 0x2a0a3ebc56f03aa))) (q (q (w 0x1f761d28a5916b6 0x18423fdc62713c5 0x20e4411c6930516 0xc9c3c8482b8c7a) (w 0x1cd43c343279012 0x301413581928e6b 0x1c0415780930cea 0x19cc0a281a90916)) (q (w 0x257443882110c7a 0x1ccc3018bc7147a 0x168429a85a308c6 0x18f44a386be8127) (w 0x134401e8b5e828b 0x5143ea4193899e 0x1cf4539414591ee 0x7ac1ac812b0612))))))) (q (q (q (q (q (q (w 0x4e43a48789028a 0x1a4c3148bd909aa 0x24c0c9863d0926 0x1a8c193870d0e56) (w 0x23dc23984630e6a 0x14c429a845d0fd6 0x24e2b885a10b46 0x118c3cc8775081d)) (q (w 0x16842d184430a6a 0x159c3dd41458126 0x24c0a2856f0ada 0x1cd435183268127) (w 0x1a8c0a087a8828b 0x126c2688145050e 0x23dc23184731662 0x1174298801d13da))) (q (q (w 0x64e23687ea828b 0x6ba0d4c7fb1265 0x1e920d7c12503c6 0x1ee440381af0282) (w 0x14141fe41af8272 0x1002143c7e1074a 0xe942bd81f1136a 0x85c02f8234864f)) (q (w 0x102c19387a314be 0xf1437a8731050e 0x6bc4ae862904a6 0xa2c1d9803d0352) (w 0x225458e84cf09a2 0x1aec598849b0ce2 0x11740a286910a32 0x742d085a30a62)))) (q (q (q (w 0x1f043fd80930cd2 0x131a049c5710b26 0x15c45944145824a 0x1a243ee40938126) (w 0xfec1d285ad0b66 0x2acc3fb41a985b6 0x6be35a85f90fe2 0x17ac2f285ef0fd6)) (q (w 0x6f4049c7c10126 0x22540d084d0842f 0x1f3c26487c70936 0xe4a129c7c30d46) (w 0x54441c836510d6 0xa1e3e1835d0f9e 0x134409c886b02d1 0x265c14f8055050e))) (q (q (w 0x1dcc212841f0c6a 0x85c3d5812504a6 0x1f345c4844908da 0x1a8c35a87cf0f8e) (w 0x6d400e84c90f86 0x1472129c1510126 0xfc403184cb1386 0x126c3b9841f132e)) (q (w 0xe5447e428788da 0x1a44c38635046e 0x51c0ac43c58572 0x107c4cb80631386) (w 0x11b42ce84490ee6 0x68444a440b803a 0x6f414384d10816 0x11b42ce87ef0892))))) (q (q (q (q (w 0x94c049801d13c6 0x1324351892f0d46 0x1ccc3b7882a84a7 0x94e12987de8817) (w 0xee4249844b07e5 0x4c417644439062 0x1ef40ab84951052 0x14c42c984c90f52)) (q (w 0x17420abc46d0b3a 0x26fc4dc86010c9a 0x1e8c1ae85ad05da 0x4c455f444b8f26) (w 0x1eb2245c7b71276 0x12fc24582ed0262 0x112c5cf8495072a 0x1d1c14384cf0766))) (q (q (w 0x167429881570892 0x1a8c3e0846d003a 0x164c26486690a26 0x121424a415787c6) (w 0x1ac476855f099a 0x55c2b787a90f7a 0x1a8c4f087c1037a 0x132433482530126)) (q (w 0x4c43df41578b26 0x278c47684950772 0x1f0c3cd885f0abe 0x19a4264825302ae) (w 0x1c6a0abc0930b26 0x6f43dc855f024a 0x15bc0da86b5100e 0x62c22b425393da)))) (q (q (q (w 0x4ac09287d30f5e 0xe94156805303e2 0x94c3f888650ff2 0x24c00e89ed0ade) (w 0x120420a418b82ae 0xa1e2af814484a7 0x20243de83a50a0a 0x131c09287ac8897)) (q (w 0x101a22bc505074a 0x280c1f0808b0902 0x22e28283a508ae 0x2d6c3a48a59157d) (w 0x22c239859d0a62 0x85c0c587e1074a 0x85c225856f02ae 0x1eba045c1570d46))) (q (q (w 0x21941d281bd050e 0x24c00e808b0fe2 0x70c3cc408b82ae 0x1852045c0930116) (w 0x1ad40b381a90386 0x17bc0d787f882af 0x55c3e185eb0bca 0x184a045c0930116)) (q (w 0x259c32085c70422 0x1faa049c8310772 0x2d5434c41578d3e 0x1f3c2ed836f16ce) (w 0x2fcc0f88a508317 0x1d6404980631052 0x1dbc0a380010316 0x17e439987370dea)))))) (q (q (q (q (q (w 0x14d422f81570d76 0x15c449f893711ee 0x187c1bc85930cd2 0x19040d384d48127) (w 0x22a0c5c8310772 0x14d42d040938126 0x269c39c41a78ace 0xe2c1a2833d0e06)) (q (w 0xadc4d2899f08c6 0x20220d7cb290b46 0x6bc40387590d3e 0x15c410bc1a71652) (w 0x24e04580930f8a 0x133c1d98a3507fd 0x11745ad87490926 0xe942d085a30a62))) (q (q (w 0x1d6a143caa90a0a 0xd0c3ae87130542 0x3c3ed80ef0066 0xe945ad8a59098e) (w 0xa1a22bcaa90a0a 0x24e04984858ae2 0x2cc428d88a90fdd 0x2ca4049801d08be)) (q (w 0x1f842d1808b0b42 0x15c447c857102ae 0x1e0c5304093890a 0x201c3e687a508be) (w 0x122e38f8794890b 0x1ea43c1862b042d 0x121434f848b0eb2 0x85e59485a3034e)))) (q (q (q (w 0x10ec01c83c11649 0x24ac41e895101e2 0x1f343d28783034e 0xf061f18b290b46) (w 0x16b441489db0e39 0x122c2d987590b52 0xe941e0869f0bf2 0x168c594821707c6)) (q (w 0x15c404581a70126 0x135401c89e4842f 0x4452f850b02be 0x1bfc441867d0656) (w 0x1ccc36682a90566 0x3f40d38795133e 0x168c23185a10a62 0x19e42b881a7035e))) (q (q (w 0x19a410b86270d76 0x24c04583790b26 0x1f3434f8c0c8023 0x2fca0d3c08b0f2a) (w 0x297c0f889db00be 0xe9415686410286 0x1ea440484cf09aa 0x146422f843b0dde)) (q (w 0x2c0c3b9874b0eaa 0x6be59485a3003a 0xd844dc86531515 0x6bc2b08798842f) (w 0x20f20d7c69f0b42 0x6bc3d287790876 0x44049801d034e 0x69e2d185a11652))))) (q (q (q (q (w 0x24c045877f0f29 0x6be0d386270022 0x5413386d300dd 0x1e8c2e282350462) (w 0x15841d9879d064e 0x17c401e862f0516 0x126c34784d1099e 0xe2c59883390642)) (q (w 0x19e40d782b7134a 0x23dc23984630d76 0x14c422e81a70c4e 0x742d085a31652) (w 0x22c1bc85930cd2 0x462b880110126 0x42037c3a516b1 0x1f82008c08b0392))) (q (q (w 0x1f0414380938bde 0x2acc3d841a78022 0x17bc0d381d50f6e 0x4404587c10bca) (w 0x1bc3f041a78bf2 0x17bc2af806f824a 0x69e0d380110f82 0x440d381670351)) (q (w 0x1e5438f87aa834f 0xad20d4c1a70116 0x20240d7c7d70a3e 0x1eda118c79d0f62) (w 0x16b40dd87a3035e 0x179411883a50b66 0x22c0d485cf0bde 0x1a7c31381a70022)))) (q (q (q (w 0x85c17641a98bf2 0x19a426489730a26 0x4c41b1820c835f 0x19445938a8b025e) (w 0x6bc1d282ad0b66 0x164c2fc81a90abe 0x2bea097c1a70022 0x10520d4c65d05f2)) (q (w 0x29dc34481a90946 0x15ec17683290b66 0xe9433c85ad0cc6 0x59c16d86bb07f6) (w 0x164c33481a7025e 0x15c4008808b06f2 0x168429a899e8023 0xdcc34c408b8b46))) (q (q (w 0x69e24d840a825f 0x2c0a0d4c1470e6d 0x62c24d86f10e9a 0x9fc514418b9062) (w 0x1d74084838705ee 0x278c3e881470686 0x14d420787370e16 0x1684594845f08de)) (q (w 0x189c0ba82250b46 0x24ca084c011037a 0xe32084c109037a 0x18041a08639053e) (w 0x1f7c3f78b1d120a 0x1f4434f87730a36 0x117422f818b0d6a 0x742d185a11652)))))))) (q (q (q (q (q (q (q (w 0x189c0ba85f9044a 0x5d60e487fa828f 0x51e0848011028e 0x3940a7418b8fd6) (w 0x17540b480e5843a 0x71c3c287e90112 0x1fbc4df8601036a 0x1f7c351835d032e)) (q (w 0x4943bd83b30772 0x11b42ce85310f5a 0x89426488690316 0x4240a38933036a) (w 0x51c49981c90022 0x21941d28ac48213 0x101a0a3c6b50fe2 0x201c0a7c3a50a0a))) (q (q (w 0x2b120c5c151033e 0x11740cfc3a50a0a 0x14c42af859d0f62 0x12241f48252835f) (w 0x1e041d28505033e 0x67c3f041bb8f62 0x85e00885a308ba 0x1bc0dd42318212)) (q (w 0x8c40de81af038e 0x1eba037c0110212 0x15c403741098d56 0x40c07986ca80df) (w 0x168c1f684d4835f 0x27920ddc61f16a6 0x2ca426a843b0a6a 0x14f2118c5a30b42)))) (q (q (q (w 0x1c41188b5308d6 0x1b0c36086d10376 0x1e62078c01301e2 0xe9420041bb80de) (w 0x20f41df8b308463 0x168459482e70ac2 0x1f440dd801d0b46 0xa1e35187f684a7)) (q (w 0x146415ac2e70ef1 0x168459482871052 0x7412987d90b46 0xa1e03782ed0376) (w 0xb9e03d8087001d 0xe4078849d0225 0x56c26884d50026 0x118c15a40f182be))) (q (q (w 0x2ca400e869f104e 0x1f640dd85a10b46 0xad603782ed04a6 0x58448580f30a1d) (w 0xbe659485a30a1a 0x225458e836d0c21 0x97c085876f1662 0x20a428f835b05f2)) (q (w 0x2ca412987d9056a 0x7414385a30b42 0x15c403782ed0376 0x740a080f080df) (w 0x4403782e5044a 0x6ec0e185710376 0x1bc2ee89e880df 0x1bc2ee89ea81e3))))) (q (q (q (q (w 0x1e94582818a8377 0x10520c5c5e30bba 0x11fc243825387d2 0x21943f88147074a) (w 0x740c586b50f36 0x51e03785e30022 0x15bc3ef80f10375 0xbb43d140f1828e)) (q (w 0xe941a78402828f 0x1bdc282808f1552 0x1fa412fc7e10377 0x1bc00889e10bd2) (w 0x1fc2078c0f1028e 0x1f7a143c5e90376 0x1ad441a40f181e2 0x3c40a8815500de))) (q (q (w 0x15c40c540f18fbe 0x62e03780110d3e 0xad63f585e90fc1 0x442d1845d033e) (w 0x51c34f857100de 0x64410b418b8316 0x62c3cc806f0bc6 0xfac0d384ce8323)) (q (w 0x15bc28f85a31652 0x1fa40dd87ef0fc2 0x51c0c5806f0022 0x97a0c5c6270322) (w 0x1bc00887eb0bd2 0x6440a3818b0fd2 0x2c742df88d0828f 0x2ca408587730936)))) (q (q (q (w 0x1fbc2b7851f11ca 0x189c0a380f1003a 0x1f4434f806f0bc6 0x5543f485dd0fd6) (w 0x3c6037814702a2 0x1f8410183a50559 0x3c403780110bc6 0x42c31887e88217)) (q (w 0x22fa085c0f10022 0x80c1ac830712fa 0x177406287f9028f 0xa1c3fc41558b7a) (w 0x1fdc0a380c48317 0x91c3fc414782aa 0x17a412387f082ab 0x51c101857b02aa))) (q (q (w 0xb74425865c828f 0x19e4331832506a2 0x17a41d287e082ab 0x42c41a87eb0546) (w 0x3c6037801101e2 0x54c36b410b82ea 0xfa4201844d082a 0x1414047819f02a7)) (q (w 0x20d40374175874a 0x17a43dc41918216 0x394126419f8f62 0x27404482cd02d2) (w 0x66c0cb8a8b0bfa 0x157c092835d098a 0x62c18981bd033e 0x1bdc17680db0376)))))) (q (q (q (q (q (w 0x13240c881470b5a 0x3c40da806f0022 0x4607881c90216 0x2d2a037c42302c1) (w 0x443f340e581de 0x42e1dc891c81e3 0x512092c6b301e1 0x160c39f41458a0a)) (q (w 0x62e40181479152 0x1faa0c8c5830e8d 0x6443f8419f9642 0x1adc05787f70ff2) (w 0x69e07881250022 0x19d4319841d0e19 0x2ce410a82b30de2 0xec424836906da))) (q (q (w 0x25642e68b1d0c76 0x1f3c2248603161e 0x20c201dc3b90f9a 0x190422e81ed1592) (w 0x2abc5878ab10f22 0x16cc32b8ac68377 0x6c1f885f1072a 0x127437086e28037)) (q (w 0x25bc22186410936 0x7b42d385651062 0x117423384710f22 0x14040dd86050036) (w 0x2e5200dc3b90aa6 0x8dc2338213003e 0x1ac08589f511e6 0x1ea20ddc3b9161a)))) (q (q (q (w 0x20b415b81bb0036 0xb6c01d8147003a 0x2ec11b401b8d42 0x9ac1348477071a) (w 0x19dc38689a70e82 0x2c7433a8ab1083a 0x202401dc603056e 0x1a8400d87c5100e)) (q (w 0x3c409282db0022 0xdf43ec401b834e 0x1a8441482b70aa6 0x69c3e58827100a) (w 0x2ee078801b024a 0xb4c1b08183032d 0x120c06580d1013e 0x1e34054807303da))) (q (q (w 0x2bbc443830d0632 0x128c1ca83ab075e 0x4ac42e8a390cae 0x154c3d185010176) (w 0x209c3e581a706f2 0x494078801b100a 0x6c350882915ce 0x257200dc0f1034e)) (q (w 0x18cc2bf8a2d0c76 0x2f2a05dc60301ee 0x11c1fe40cb8c86 0x2ba43c340f7880e) (w 0xffc14f82b90096 0x1ebc03c847d0176 0x29640a2800f0fa6 0x1adc057879b16b6))))) (q (q (q (q (w 0xfa40b380110fd6 0x24f425284fd074a 0x2c843fc404b8aa6 0x4402586b7015e) (w 0xf9c1bf82968097 0x169c2b2845705e2 0xcc23e834308ea 0x2d6c0a2800f0f72)) (q (w 0x13f43d28881105a 0x3bc49e84a5074a 0x32c3ad40bb94ce 0xd0c019838505e2) (w 0x1ea45ad844b001e 0x2e3a065caa307c6 0x17c42dc868f04ea 0x59c17280cb0cea))) (q (q (w 0x32e15b80ef074a 0x1a3a0a2c87f0f51 0x10542fe85ab1242 0x1e423e83ff079a) (w 0xfa45ad8a59001e 0x195c32984fd074a 0x51e2a9893d094a 0x2ec065803b0289)) (q (w 0x59c1f18011003a 0x13f41d283e914ce 0x24f425286570ca6 0x1a845a5804b0aa6) (w 0x154c53380ef0096 0x6c09287c101e2 0xec35b881e8077 0x2d2c3d1404b8022)))) (q (q (q (w 0x3bc02587f7028e 0xec40f855314ce 0x1faa00dc0110036 0x2c345c2403b83f6) (w 0x7a45d0404b8772 0x2be00880ae8177 0x32e07886a10fdd 0x3c2092c1911041)) (q (w 0x5d40c541458222 0x32c00d80110f42 0xec0654147828a 0xee0a386b3028a) (w 0x32e49e8657117d 0x3c4359819f015d 0x1fc410180ca815f 0x2bc01d40cb8fa6))) (q (q (w 0x184320804a815f 0x5044a88b1300b2 0x299c3f0404b844a 0x3c42a9804b01ca) (w 0xee01d80af0036 0xb9c025c47d080d 0xe9449e83e9094a 0x1acc01d80c509fa)) (q (w 0x1fa400d80f10aa6 0x5040db815e8037 0x2be15c8bf48077 0x1b22052c3690149) (w 0x4f4072c9bd125a 0x1c020a3c50b0dfe 0xd1415487e101ca 0xe1c1c58143027a))))))) (q (q (q (q (q (q (w 0x2960e6850b014a 0xc243378a4d0609 0x16c4181413d86b2 0x16520b3c68f0287) (w 0x5ec0274175836e 0x1a3a0c1c01b0022 0x87c1af80950b62 0xeac1d7800f082a)) (q (w 0x194c32d84a50946 0x217409e8a390c9a 0x154c2d685010256 0x1ac01d409585ca) (w 0x25435b87c30f36 0xee00d80f10306 0xec35b831d0211 0x3c40c180950cd2))) (q (q (w 0x1adc3f8403b8036 0x13a01dc0f10076 0x4600d80110d42 0x59c007821f06bd) (w 0x129425183af110e 0x28e432686530cb6 0x16b4280812b10ba 0x2df43cc404f8aa6)) (q (w 0xec008804f0f82 0x202204ac01b01e2 0x1e74350810995ce 0xec008804f012a) (w 0x3c201dc0f10036 0x87425640118022 0x1294251800f110e 0x16b44c98a390c9a)))) (q (q (q (w 0x13e280812b0dee 0x211c04ac2930491 0x4f6486825d008a 0x192c35e867b1379) (w 0x1eb43f587ef039a 0xd441b0890d0f32 0x80c2d680db0672 0xb7409e800e8307)) (q (w 0x59a09ec64f05be 0x13c2a984c50306 0x3c43598155028a 0x4410182a3027a) (w 0x16b401d86f701b6 0x51c325413d8036 0x1fbc0e680a506da 0x8743cc87ad0fd6))) (q (q (w 0x47c098800f0066 0x1acc0aa813d01de 0x80c15180db0dee 0xec008804f0b5a) (w 0x2960a2801b01e2 0x1e7406581550211 0xa8c35b804f014a 0xec06d801105ca)) (q (w 0x6c2d680f10aa6 0x11f41e983fc8077 0x299c1f4811f001e 0x82c078855309fa) (w 0xec2bd83a50022 0xda444140118036 0xee0e185948037 0x1372027c5e50b8d))))) (q (q (q (q (w 0x56a052c4a109d2 0x12fa065c1a5035a 0x287400740f1910e 0x4f646084b48213) (w 0x2cf20a2c10702b5 0x10f42ec41478bda 0xd1c3ab4155945a 0x57c50b83f482cf)) (q (w 0x4ec09f86ca8307 0x1940e5418b881e 0x6461e484dc80cb 0x6420cbcbc50d29) (w 0x10820c8c58909e2 0x113420a419f86e6 0x138c2948590834f 0x182434c41ad89be))) (q (q (w 0xf5456a41bb8ae6 0x19e435d41fb8c36 0x4c453442158d1e 0x193c32d84dc842f) (w 0x1f9400e87e2843f 0x97e23883c4848f 0x9d638187670bed 0x2032143c56f0e8d)) (q (w 0x26ca151c01d0022 0x107c01042d38b1e 0xb6e2ab8aa08043 0x3ec173c4990969) (w 0x110431d869285f3 0x1c1415e430d8b92 0x17244ff85c68633 0xc9e2c58506863b)))) (q (q (q (w 0xec421a842901a5 0xd3e333886c868b 0x57210bc555042d 0x4143644037806e) (w 0x13a426140f581ea 0x174414c862486b3 0x1cb418e435b8bae 0x1ac5b243638e6e)) (q (w 0xdf627484be86d3 0x2a52197c577065d 0x161c54a437f8b12 0xf0609484c2877f) (w 0x2a540a488b3001d 0x226a1e2c4ef09c2 0x1b020b2c165021a 0x1a1c17f43c981e6))) (q (q (w 0x114c44343d38caa 0x128451084e30a4a 0x116426f43e78cce 0x1ac0c143eb88aa) (w 0x199c1ea896087f7 0x9ac132838c8803 0x10762528a1e8817 0xe7a211c5ef16fd)) (q (w 0x13ec4a144298832 0x110e07986c8887b 0x13021d3c3a70781 0x98417b43c18a9a) (w 0x714549444984c6 0x1136617838a8897 0x5aa229c0e115e1 0xa7405644578242)))))) (q (q (q (q (q (w 0x11be338895c88d7 0x1cac396870d1422 0x27044ed836288e3 0x11d6004813486c7) (w 0x1692075c0eb066d 0xb8407641c7838e 0x1384295865c81db 0x1972070c0e101c6)) (q (w 0x130c29383e701ce 0x199c25080e10982 0x39e00580e18b5a 0x11aa1f3c57711ed) (w 0x164361445b88b6 0x13bc26e446b80c2 0x7542d244858942 0x122e3018bbc8913))) (q (q (w 0x185a244c46d0911 0x15dc48944958aee 0x298c4dd83e0893b 0xa642eb44ad8942) (w 0x189433383cf0b5a 0x26bc1b144c58c42 0x132e1cb88a486c7 0xf1a266c8230d2d)) (q (w 0xf1e1f883f70072 0x133e2b9845f0b39 0xeea268c3db1501 0xf3411843bb8d86) (w 0x15dc58d423180f6 0x2a5c4618a8e89ab 0x141e2a884148a03 0x11d2286c5771521)))) (q (q (q (w 0x10a41f9400d801a 0x117c2ba442987ea 0x2b614d80ac88eb 0x36a14dc46b0e6d) (w 0x10d41d8450f8b5a 0xfe455544358056 0x16b411e82430bae 0x40c1e4423d8cbe)) (q (w 0x55621d81548793 0xfe63cf80ff0f65 0xe2609d813f0711 0xe1c1c6815f0556) (w 0x4ec5a6443b8382 0x12ae25586808a27 0xeb61d688a7001d 0xfce03585ef07e5))) (q (q (w 0x1e2a28cc4a711bd 0x221c2d941c5838a 0x72e07f81ca8a37 0xc9a28ec90f0609) (w 0x198421e43278cca 0x8ee0f0823a887b 0xd621dfc4a7077d 0x179c08543598942)) (q (w 0x147e0a5800e8217 0x10ea20dc41b1661 0x17b40ac443b80d6 0x14962f287e882b3) (w 0x16da293c4651769 0x199c0bc45298752 0x28e09380a282f3 0x14ae332858b1529))))) (q (q (q (q (w 0x169a08ec11d154d 0x103a241c4830b12 0xa2c2e6453d8e32 0x21422b4285850a) (w 0x115e15b8b6a8517 0x24f216dc2db1431 0x29c22aac4a30a8a 0xdbc2254557839e)) (q (w 0x125c24c80f88897 0x2b022b0c4b9096a 0x3a2b3c14b09f2 0x2d142b3c567162e) (w 0x27f22b6c4f90612 0x11cc0e345718abe 0x11ac32483f4838f 0x184c3b4876b0e1a))) (q (q (w 0x11364e2844c87eb 0x29922bdc70f1735 0x22fa2bfc1511176 0x9632b8abf004a) (w 0x27d22c1c45f0b45 0xdb436345918bde 0x57c09f828086db 0x103c39b846b02c2)) (q (w 0x268c29384751362 0x7c11b42818386 0x13c416d45ab802e 0x18cc132831885b7) (w 0x25ec25b42658c5a 0x344217809e8633 0x27e12c82c50522 0x2ca42d182631791)))) (q (q (q (w 0x12544e788951386 0xdbc0e4838b1262 0x100c21681a6858b 0x2bd43e841a78b66) (w 0xefc1bf8414885b 0x5de0bb895c86ff 0x20421dfc14b09a1 0x2aea24ac011003a)) (q (w 0x159a268c6650b1a 0x29140074567946e 0xf361e683fc8b73 0x203a2dfca6f12a5) (w 0x28a2e7c817003a 0x8c00740a3840e 0x17461518814840f 0x3c07088e30a35))) (q (q (w 0x115417687e516a2 0x197c11c895f0ba6 0x25ac18783170b5a 0x38c32e40e18dee) (w 0x2d442508a13001e 0x1a0c34482ed0fca 0x197c37b80e10b6a 0x25ac18783170b5a)) (q (w 0x12a422784dc81c3 0x3c11e83cf098a 0x2d444b5865f0762 0x5341f540e38b5a) (w 0x6640748519082a 0xbc01589990f5a 0x2d4404880e30016 0x91c34586890fce))))))))) (q (q (q (q (q (q (q (q (w 0x16d41ca84330d5e 0xc5c2d6865f1556 0x3843f1869d0db6 0xbca017c96b061e) (w 0x1f44341865d05aa 0x334373878481c7 0x12a407185b3086a 0x76c00787e1116e)) (q (w 0x91c3f38b51069e 0xc543ef86db0d5e 0x3843f18317030e 0x90c10281f1061e) (w 0x258c14e8455047e 0x8e42e9869d12be 0x16b432f896b005e 0x1ab43f587710d5a))) (q (q (w 0x1ac43ef86af0fce 0x1f02017c69d0fde 0x15bc30b40cd8b3e 0x244300869d0fde) (w 0x16b401784ed0fca 0xb8c28c40e19246 0x255c4b1841504b6 0x17d400580090442)) (q (w 0x240a005c2470b5a 0x10442fe862504b2 0x12e2005c5ad0016 0x5362988689119e) (w 0x81400784a901c5 0x61c5298aab03e2 0x1a740058b510fc6 0x164c04884fb0d5a)))) (q (q (q (w 0x91c2d6865f005e 0xa7c46440e381c2 0x16c41d88027049e 0x1540b042218bfa) (w 0x236410d8293049a 0xe544cc87ad0442 0x2c287814d01c6 0x19ac356869d0fde)) (q (w 0x2442c9865f030e 0x1f7c0ed87e30b5a 0x91c27d87990d62 0x1faa005c02f01c2) (w 0x16b43568335019a 0x1f7c3f080e1048e 0x91a005c00b0d62 0x91a048c50309ee))) (q (q (w 0x2c3f384ff09e6 0x2e42005c02f0122 0xcec41f402f8206 0x33625584148123) (w 0x38621784510921 0x174a071c7031599 0x256486825d012a 0x1f420a6c51f1441)) (q (w 0x52451041878b7e 0x128c1e0414d829a 0x116022898a8443 0x2c5c091807d0b71) (w 0x7843e884fb0622 0x196c25d814280fb 0x8e61a6878e8287 0x12a066c2e10199))))) (q (q (q (q (w 0x1052025c3a50aaa 0xd5c3e8423d8b0e 0x9661d78952847f 0x18ca12dc45b0191) (w 0xb12149c60b139e 0x85c3e8429d8aee 0x4c609887d0842f 0x1f42091c1230fa1)) (q (w 0x273431942c585be 0xc243e842d58c16 0x9a6134867485bf 0xb860e680ff0e25) (w 0x93612482fb0499 0x1f420fec1fd0fa1 0xc043e842e385fa 0xbf617f87d085f7))) (q (q (w 0x1f4217fc3550fa1 0xc0c3e8412b8256 0xc0e18287d08603 0x1f4209ac2e50269) (w 0x47c3e84117822e 0x49e09387d0823f 0x1f42182c3070fa1 0xb743e842018402)) (q (w 0xc1e1a887d085bb 0x1f42101c2030fa1 0x82c3e842098412 0xc26172831a8417) (w 0x1f42106c2e50419 0xb94074430f86c2 0xc464b887d081d3 0x1f4218ac9550fa1)))) (q (q (q (w 0x25143e8431786be 0xcd64be87d08637 0x1f421a6c9830fa1 0x1d7c3e8434f9372) (w 0xd5642b87d086a3 0x1f42099c1330fa1 0x2bb43e8412d825a 0xd7e1728abe86af)) (q (w 0x1f421b0ca1b0fa1 0x8643e843c19112 0x77e17281de8433 0x1f42113c2e5044d) (w 0x1b643e8418f831e 0x10be35487d087d7 0x37a21ac5990fa1 0x6ac3e840df85ca))) (q (q (w 0xbb617282ec8357 0x1f4221ec43d0fa1 0x10743e843d387a6 0xeb61d687d0883b) (w 0x1f42006c2e50019 0x15c43e8444f8a3a 0x96172802488b7 0x1f42172c56d0fa1)) (q (w 0x28c3e844ab8ace 0x50e0a187d08147 0x12da126c24d0fa1 0x5c00a84bb91ce) (w 0x17ac15c8236802b 0xae62d68528802f 0xdd6087837505ed 0x72a12fc5e904bd)))))) (q (q (q (q (q (w 0x40c290406780ce 0x198c33c869a8397 0x13a425080f089bb 0xeb432b88aa81e3) (w 0xff420380470266 0x19945034133883a 0x105422984e489ef 0x114e53185510a8a)) (q (w 0x22ac1ff8a2f040d 0x28642c484a1074a 0x1514278841508fa 0x81e2298a630aa2) (w 0xbea1ffc4c513dd 0x17ec2d944538c9e 0x15c11b43a38746 0x11f610185ba80af))) (q (q (w 0x63a272ca0d080d 0x2c400d44fb8406 0x6e0ea8ab50e1e 0x13fe187812305f9) (w 0x1f9228dc2c505f9 0x20ec0a7451d8022 0xa941ee414f9552 0xf2e29a83ca87bb)) (q (w 0x195c28283a5034d 0x53c554883b0946 0x69e24089b6829f 0x2aa4007807902a5) (w 0xe940a78505074e 0x2aa40078079080e 0x53c28283a7074a 0x54e12285a4829f)))) (q (q (q (w 0x1052203c72f0b49 0xff4215847f0a96 0x22c40b043fd874a 0x2ab41f0442b8b4a) (w 0xe9454d82528a43 0x73c2154253955a 0x14841fc87b30f3e 0x14c40a783a50022)) (q (w 0x10ae2a985d087f3 0x21c01180251155 0xfe42154023874a 0x10ae10387e6804b) (w 0x92106c2410419 0x18e2012c3f90856 0x1154196826f041a 0xf8406f8a0d005a))) (q (q (w 0xe941f480530bf2 0x206c0a787a707fa 0xe941568253004a 0x3402940258d5a) (w 0x4d2006c14f004a 0x131c32b84a5088a 0x53c1d2800d097e 0x1ec54f8414801b)) (q (w 0x128c1af800f0746 0x12fc49d811d0cae 0x8c2012c00d074a 0x10541af800f08fe) (w 0xf32016c3a5094a 0x22aa029c41508fe 0x1534029802d109e 0xe9400680250aba))))) (q (q (q (q (w 0xb401184e4805b 0xe9400680250a9a 0x14c21a800e801b 0x21f445582210cae) (w 0xe94006841d0262 0x3420e800e8047 0x121c07b4025874a 0x195c1aa402d80a6)) (q (w 0xb40124053886a 0x960068053074a 0x1f22016c4070f41 0x54c3da878b00ca) (w 0x8c0a7845d005a 0x14c445580ef0aaa 0x14c00780f7091e 0xe9400684bf083a))) (q (q (w 0x932032c0250946 0x144032847d0c6e 0x14c00780f7008e 0x9425188ab083a) (w 0x1e2a028c3a5001a 0xb40b081bf048a 0x144201805508ba 0x3bc2aa8023029e)) (q (w 0x128c25f85311156 0x9400780f7091e 0xe94006841d00a6 0x34275851c801b) (w 0x3600685030fda 0x3a011c075034d 0x965788361023e 0xb61148b7305e5)))) (q (q (q (w 0x57a028c0390d95 0x15dc4e140538a26 0x1d629880c080cb 0x1c4206fc03f1671) (w 0x9ac1c240f78676 0x1c5208ec2b30c5e 0x1184316413588da 0xe540f884ba82a7)) (q (w 0x69e08385b30b6a 0x836039814b02d1 0x180c16a891f1789 0xe5c23283f08443) (w 0x15f42c2840e8453 0x18ec395831c8463 0x90650086950df2 0x9364e6827d1789))) (q (q (w 0x126401c810f16e9 0x8a425c8997078e 0x8a623683970996 0x16a129c60306c5) (w 0x3a428c405b8bde 0x114436f40e98a8e 0xc14100830284df 0xab6301870884fb)) (q (w 0xfdc1f8801300a1 0x146189888e8027 0x36c32782dd0129 0x81455580270b5a) (w 0xc7633382468627 0xc4c1808307012a 0x16b4297828d01b6 0x81455580270dee))))))) (q (q (q (q (q (q (w 0xc4e37b831c860f 0xd4c196c9270fc5 0x36c37b8313012a 0x81455580270b5a) (w 0x3ac0fd841486ab 0x1fba075c1990302 0x66c07581b507ce 0x25419687eb0fc2)) (q (w 0x235454c80db0a62 0x1bdc2d6852f051a 0x814555802b004e 0x3ae37b831d06aa) (w 0x606409801d1039 0x124c19b83530329 0x6d425c84b30df6 0x1fac3f0846d0b4a))) (q (q (w 0x9c01580950fc6 0x14bc555828d072a 0x1bdc2d680db1532 0x9e18980eb040a) (w 0xc1a015c3a91511 0x743f24027804e 0x36e10187c0812b 0x3ae20884130ac5)) (q (w 0x11c52a850909a5 0x4ac16f814b02de 0x93c3e0419589de 0x93e28482fc8333) (w 0x6aa183c1170a35 0x196417e407980f2 0xbf632d82fc8357 0xbea189c86f001d)))) (q (q (q (w 0x28a18ec117058a 0x136411c40a385fe 0x64e0c987e08473 0xbfe3d88b630f11) (w 0x1a3c0cd85fd0139 0x139c2b2859d0a62 0x3c0a58169008e 0x196c10582090472)) (q (w 0x63c1f586b507a6 0x48c0f1842f09fe 0x1ee204ec50905be 0x167429d878104be) (w 0x5a402384e70aca 0xb14105800f0296 0xc0c26982ff0cb6 0x27428482df049e))) (q (q (w 0x1a400b41698472 0x1e4200bc7810f72 0x16942b081d3099e 0x7c417f80170a76) (w 0xcd414640698472 0x3c01980690337 0xb7c0778127022e 0x27425785090f82)) (q (w 0x5a019cc110fca 0xbfc0f881b516c2 0x8e4019830302d2 0x27428487c105be) (w 0x5e35a87e51822 0x1ee2019c0c10f61 0xce019846d0182 0xce019893913d9))))) (q (q (q (q (w 0x16942ce85770e45 0x304435a83790066 0x45c162824e8067 0xcb4019406985be) (w 0x27a019cc11095e 0x240398377014e 0xa4412e409d83d6 0xc4405180290726)) (q (w 0x83416e800f0596 0xcc09184ff031e 0x1f9416f801703d6 0x61a00bc0690a12) (w 0xb7c09584ef032a 0xa63f285090fc6 0x1e443de853b038d 0x78c23c87808067))) (q (q (w 0x14ec060409f83d6 0x1fac019809f0147 0xb940f181eb0d6a 0x1f946088029002e) (w 0x8e42d240178d46 0x80c02880168053 0x45c1a84033802e 0x20c03b82df001e)) (q (w 0x2be2019c0170066 0xb7c13e800f0296 0x1ec2028c0690a12 0xcb204fc7ff0a76) (w 0x29e10c82df09f6 0xb7c13e851f1509 0x49c03c800e822f 0x1a428482df022e)))) (q (q (q (w 0x6d40f5802880f3 0xa208bc079014e 0x272014c123048a 0xa41668393085a) (w 0x3c091850905be 0x45c0288069024e 0x1a8c01980a700f2 0x1fb460887e5002e)) (q (w 0xa643984e2802f 0x5e3f2843d002d 0x2e32019c3df0d35 0xbf4271405183d6) (w 0x11e0a5816f008e 0x5c034c0110fc5 0x1e435887ec80f3 0x1f8a00bc017003a))) (q (q (w 0x6e43c5401d829e 0xa03cc2450f6a 0x1dc3e0409d8bd6 0x29e14387e880ef) (w 0x1f8208bc7eb0fce 0x23dc0ab4169829e 0x159443987e70fc2 0x52c332885514aa)) (q (w 0x2b6c3f0416f801e 0x1f9c3c28577029e 0x6d40f7816f0fde 0x3c0a5817100a2) (w 0x92c3e040518232 0x6561908a0082df 0x1d5a0dcc39b046d 0xd41c382e104fe)))))) (q (q (q (q (q (w 0xd0c0b0815b071a 0x7043d041c781fe 0x7240e241d38392 0xc94066800e838b) (w 0x143c4bf832914ee 0x20d42e086630b5a 0x20d42e082b5004e 0x220c30086dc804f)) (q (w 0x16842b2856b0d36 0x19942d2846308d2 0x9c3f585310cf2 0x1f940088246819b) (w 0x1a7c3f380cd03d7 0x1a7434787ed0d42 0x1a6a066c3390cf2 0x17f4317860105a6))) (q (q (w 0x9c0f586650cf2 0xd943bb87eb06f6 0x267c2ba40278be2 0xd045b881ef9106) (w 0x9c06642038392 0x7241b3836b06f6 0x1ddc1b286a10fce 0xacc38181ee804f)) (q (w 0xdac29c8533071a 0x1fac3f1802706ce 0x1ddc35087e70392 0xd9c4d18882819b) (w 0x16941c3846308d2 0x7be15982a90392 0x2b2104c2810fc5 0x5c3cc40498092)))) (q (q (q (w 0x82e28283a6815b 0xf72106c4f90955 0xa0c12642198bc2 0x5608280148497) (w 0x1f02082c2c90f81 0xb0c3e041fd83fa 0x93e16687c0849b 0x1f0212fc2cf0f81)) (q (w 0xb443e0427d860a 0x22604487c084ff 0x1f02046c08d0f81 0x20c3e0408f811e) (w 0x1fe03f87c08107 0x1f0203dc07b0f81 0x86c3e042018402 0x87610e87c08437))) (q (q (w 0x1f020ffc1ff0f81 0x21c3e04205840a 0x90e12187c0810f 0x1f02141c9070f81) (w 0x89418442498492 0xa1e06d85b6844b 0xa4627c808f0805 0xe72161c645058d)) (q (w 0x1bc0e342c7883e 0x734037c0ff0686 0x3d417386c8838f 0xb2616a888281eb) (w 0x5b40b58225011d 0xb362fe82148597 0xeac3f284a106f9 0x18140a942cf8aa2))))) (q (q (q (q (w 0x34c02080ce82a7 0x126c0e581a88083 0xbb400885ce819f 0x13240f541a98992) (w 0xb5603b805085a3 0x2ea216fc0ef06b1 0xf642d342e18682 0x1144022810885cb)) (q (w 0x199c4f785ad098a 0x3cc0634045879e 0xe401e815c818f 0x3b60bf80ec8073) (w 0x3bc0838af11019 0x5fe1d783148213 0x49c0b1865b0051 0xa6183830305c6))) (q (q (w 0x58e2d68205114d 0xb9e401800d1041 0x10e1e8804314a9 0x24250886705a9) (w 0xbb6093831a85ab 0x49e09382010605 0x298a100c0db05f5 0xb1410042fb8abe)) (q (w 0x1dc3424201911a 0x5ba17ec16d02e2 0x274a111c1990446 0x49440f42ff8832) (w 0x17742f182e6824b 0x86c08042e7903e 0x2403f825a8203 0xc1606d85ba84b7)))) (q (q (q (w 0x33e4188645019d 0x322183c00d0fd5 0x218414f80d101c2 0x156a070c60115be) (w 0x23dc39985651236 0x72429389a308ea 0x26408282788613 0x384184410583fe)) (q (w 0x11b457987850112 0x1f7c3f087e30fd6 0x19e433280c50fce 0xcb424487ac81c3) (w 0x1f9c3ef87e10fd6 0x17fc0ff85b484f3 0x1dc041800e83ff 0x9cc13b819880ef))) (q (q (w 0x1e14199830884e7 0x1fa4070827903c2 0x1f7c3f087e30fd6 0x199433c80c50fce) (w 0x36c0c740e183d6 0x386070888d04f2 0x1f9c3f082090f31 0x9de364855a8413)) (q (w 0x70c0a243098712 0x82188c7f30f36 0xa04405431b8766 0x38410443259002) (w 0x1f8c00187e481c3 0x46e08d840e8667 0x4e07d84b10025 0x38219bc263179d)))))))) (q (q (q (q (q (q (q (w 0x76c3cc40e18d3e 0x38635080e08687 0x34404d80a90829 0x1a8c07040418082) (w 0x3860f188bc8153 0xaec0ee80270719 0x6d40f0878503bb 0x1021a8c7eb0fce)) (q (w 0x29d42d1878508ba 0x3c43984df0aca 0xb2c268828b022a 0x7243f584f90cd2) (w 0x7240ee428b8fbe 0x1242b289ca83bb 0x1204064825b0b46 0x3c040809708ba))) (q (q (w 0x23c145814b0292 0xe2a024c7df0392 0xa7c1c68081804e 0x7240ee87850092) (w 0x1fac3ef8bd30f5a 0x2f4c3d683510cf2 0x2a434f87e70fbe 0x32623185748093)) (q (w 0xd9c101811b0719 0x324399855b06d6 0x1c020eec9a31382 0x5436486cf054e) (w 0x26c40b08713027e 0x89c101c091028a 0xf8c0e981dd0f4a 0x1cdc00a8512844f)))) (q (q (q (w 0x268c06489c102c2 0x1e6c08383110386 0x12405482270ff2 0xe245ee86ce844f) (w 0x1c4c4d88015006a 0x1e840e9816102b6 0x89c3fa882103be 0x12602480a907c6)) (q (w 0x1220efc1070405 0x7040ef40498d3e 0x1f8c350804883bf 0x89e0e481dc8093) (w 0x412024c0490129 0x1243f141058bfe 0x5bc14783168093 0x23c06d81990052))) (q (q (w 0x2234106888d09f2 0x3340f740298cca 0x3363138387071a 0xa5414c82d31395) (w 0x92421b810504ba 0x1eb4046867901b6 0xaa408d86ff063e 0xce40138b7b053e)) (q (w 0x3243c28733019a 0x1f9c57989c11346 0x74c33c86270f32 0x55c02480a90052) (w 0xb6a013c3330fbe 0x2ec0f484050a92 0xa6278848d011a 0x20d2013c6a1004d))))) (q (q (q (q (w 0x1a8c3f180270d3e 0x3244d1818a804f 0x79a024c1c3028a 0x5402440a9849e) (w 0x2ee4e081610093 0x236127808d0331 0x1f9a066c1cf01f9 0x1f7c082c7eb044e)) (q (w 0xea4189411b8d42 0x5e410e83cf0522 0x3c10282b882af 0x105412e84a711ae) (w 0x8742d6832903fe 0x16b453b81790436 0x1a7c08d416f8cc6 0x18745ae411b8d46))) (q (q (w 0xb740fe800f04ba 0x10bc0c781270356 0x198c187812309fe 0x46c0138279111a) (w 0x1a7c013816f0412 0x1ec043800e804f 0x1a8c01381ea810f 0x16a013c7e30d42)) (q (w 0x74c226405b8426 0xbcc57284b88237 0x5be1de8606824f 0x416350810505d1) (w 0x63e0e08aa30899 0x1e120d5c1e11445 0x79e11287ad12f2 0x26920c7c2b7031d)))) (q (q (q (w 0x1f9c15b81c90102 0x5c3ef4081804e 0xd2a040c1050102 0x1804317826b06d6) (w 0xe2c1b283211396 0x17ac15b81d3134a 0x19e408280270102 0x188c13d8274820b)) (q (w 0x18bc2f8868f01d6 0xcf41b289cb0c02 0x2694058838b0672 0x4140c281d501fa) (w 0x19e401385eb056e 0x734058811a81d7 0x20407587a1020a 0xb32058c027056e))) (q (q (w 0xde433485a10a62 0x11da075c9a50672 0x1d0c057842305d6 0x271419b826704d6) (w 0x269415b87a10236 0x3ac057c5eb03a6 0x159416981d3082e 0x2c601380810162)) (q (w 0x269c2fb87651355 0x2cf4317846304d6 0x268c5ce40eb90c2 0x9c082c9c10192) (w 0x46e04087990386 0x5ea082c1c30209 0x2672058c0b10236 0x12d409c88030926)))))) (q (q (q (q (q (w 0x2264036815b0b2a 0x18bc2f8868f0a62 0x199426e86010c36 0xd944d283390cf2) (w 0x17ac3d082b70716 0xb4c20b80ae80db 0x2bc0e9806c815f 0x46c0588081004e)) (q (w 0x1b435187f480db 0x113a036c6a10236 0x1b43f54081825a 0x20611f808080db) (w 0x9c04e806d0fc9 0x1a7c013c7e30fd6 0x27605687de80db 0x4ac3468047030d))) (q (q (w 0x227a023c4ef0782 0x14c42708a9514da 0x11b447b85a50aca 0x1f9c3ef87e10392) (w 0x2b627784a10fd6 0x19942428a950065 0x2b2019c4ef0942 0x1b40a7806d0cca)) (q (w 0xd940798276815b 0x180409c89cb02b6 0x10941d9862d09ee 0x60c03080590042) (w 0x2be332806d0942 0x1d4420587631841 0x2bc3b9854302a6 0x1bc47b85650a2e)))) (q (q (q (w 0x1e64236877d03b6 0x1f9c3f487df0fc2 0x31403684af0fd6 0x2be056806f8cf2) (w 0x1a6c4f286011761 0x145c33c83650196 0xc6c39b40b18aca 0x32e09c851309ce)) (q (w 0xeb4124804d09ed 0x16c406a83b30b5e 0x27944f881130042 0x32c0ad80ef0186) (w 0x2dec19c829f042a 0x19a423a80b10cfa 0x15428b8531095e 0x15940c1806100b2))) (q (q (w 0x199403684a111ee 0x1f9c3f5846d0fbe 0x1f843cc83430efa 0x2b43f587e70fbe) (w 0x12b2010c0af018a 0x84036804d89d6 0x156c221815a8043 0x16403080b10196)) (q (w 0x23a423685170306 0x1b4250866511ee 0x1d5a02ac1db0192 0x4ec03086c903a2) (w 0x1c4c0ad8161027e 0x56c09d8308815b 0x58409f80610e26 0x1a8401040af82b6))))) (q (q (q (q (w 0xf8453640218d46 0x1284277814d108a 0x1f8402a87de8163 0x843f5806d13ae) (w 0x8403680b10f32 0x844eb82b50fce 0x53202ac6a300da 0x39c00740b189de)) (q (w 0x10041678163082a 0x132402a84e90a56 0x15603680210942 0xb14007821d169d) (w 0x16dc443867f14d6 0x58c06d85ad03f6 0x1284332802100aa 0x1f7a010c69f00da))) (q (q (w 0xcc2f987eb174a 0x840368679153a 0x1bc036814f0d46 0xce036804d0d46) (w 0x13bc0a6812904b1 0xfea026c03300da 0x1a8c23687df03b6 0x19943f587e10f32)) (q (w 0x275c4ca80558942 0x134010806d0066 0xf12019c69f0fce 0x1e6403684a10cca) (w 0xe5448c87ea809b 0x1b424283150766 0x15401085ef0cca 0x842f7803300da)))) (q (q (q (w 0x9202ac7e10d3e 0x199402a84eb152a 0x1f9c019806d0942 0xe5416f815c8067) (w 0x8402683f300d6 0x2941d983270272 0x1f8403686650066 0x860368033040e)) (q (w 0x1f7c34f81c91265 0x842c585650fce 0x136218806c8067 0x15608c876102e5) (w 0x152019c6a30065 0x13bc0da82450112 0x1be54d879c80ab 0x105403684a10099))) (q (q (w 0x13bc010858f0b1a 0x163420a806d00de 0x13601980210b1e 0x1ca2019c0330fc1) (w 0x22bc0b0406f8392 0x14c422e84c701de 0x1342b285a10b46 0x163420a83a109d6)) (q (w 0xcc03680210b1e 0x162c3f3804d0386 0x15dc3fe40218042 0x15dc0ee88128067) (w 0x23dc019802111ee 0xa7441640338042 0xce01080330ff2 0xf9c026c0210fdd))))))) (q (q (q (q (w 0x6c406c817c814b 0x2861b280a10366 0x22412780a91292 0x168c20782390dca) (w 0x15dc03284750a4e 0x294408882d06ba 0x145420985930042 0xcc0f18867030a)) (q (w 0x30e1da88128067 0x28e41680a30f71 0xf9c01080c30b49 0xcc062c7eb08da) (w 0x1ea41f387a48067 0x132019c0210066 0x15dc41640cb8aee 0x45407640d58042))) (q (q (w 0x3c06cc4a90292 0x2ac04c825d012e 0x93c02080d101a6 0x2240f0829d0ff2) (w 0x3542d1845d0472 0x97204bc021105a 0x2ac04c800f01b2 0x10406880d30476)) (q (w 0x1e92020c24f06ba 0x105406280a5012e 0x228c40440338066 0x15dc40440978042) (w 0x28406840998042 0x219c1ae824f0152 0x26403282270fe2 0x267c04481e10dca)))) (w 0x164c24880970472 0x8440489af100e 0xa1830a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,88253540411941717050294276),(3,220453289377796),(5,2040039),(6,16174981321),(8,14295179351),(9,1012666387638228292889693560853),(10,382835107062423557),(11,12953264180),(12,786496),(13,2576106207235092483328596299292701),(14,13490135124),(16,17114521721),(17,7969925795479465107591),(18,968391031362994228),(19,140203840405625),(20,68010268676076049458667560),(21,8523368657784314855557),(22,255031667983396377978766172164),(23,27203708975707365537128454),(25,2676382101887906779134869566790161742449344536),(27,175654130839355399),(28,39034340671495),(29,436889298781020180),(32,2453378733789545244391755542996088557682098216),(33,74356907868130568133746823),(34,76775645023134608787054738),(35,9076766475295321694260),(36,34155733455311327163785225),(37,1013428677709996168),(38,14429438073),(39,4464607518428148318249),(40,4381532852988701921376667887009924),(41,1787946645929918468),(42,4361245482858188488694122246635553),(43,3837138962656105013255),(45,4464575976734726627335),(50,8523620411),(51,328791911802544145),(52,8120885332),(54,17114497145),(55,105563586043937),(58,121504558489629),(59,84122438541352),(60,123155772473377),(61,110510113611816),(62,9187446908949172985908),(63,79723788017704),(64,869295893689450548),(65,84121834528808),(67,110510717607976),(68,84122371432488),(69,15053052124237509427229),(70,7416460413525399052328),(71,110511187370024),(72,382841706414252057),(73,109959283810345),(74,1753173),(75,64987142046904688556179488),(76,7933000738147545112648),(78,4295393304),(79,7822320292946741272648),(80,179608962420727443690778435400377319543481906533564448),(81,9372026939124445093973),(82,7932644949378936152096),(83,8486074293187987038281),(84,58337681405931762861875240),(86,22065294523412635845861396),(87,34154847921511150764892180),(88,8523395679382884524164),(89,25692699257109127823933444),(90,4685909891720541315093),(91,4685981960860726591535),(92,917600),(93,34155733455298681370779668),(96,69825498677277),(97,9371900838335818244189),(98,594276206441908933591403405344),(99,29139474259987),(100,62128917176352),(101,118205620953183),(102,508960089374433305),(103,2089320948200522316165638569402393),(106,8855405495828439900255),(109,11073388584),(111,2619698892536864374823),(112,65289115531151080688779397),(113,29319882602901320635891756),(114,122406432604747098205863942),(116,9076816021490641854517),(117,164715443166497257316252088277833697591300),(120,8302025744948517314766),(122,14942277077601376845828),(123,35738087759892),(124,27203967239142594794635270),(126,508960089374457885),(128,9076883578784056729640),(130,508960089911402521),(132,67707778903647234107318293),(133,3800421132488487018521),(136,1843264),(137,25389360799403214108672004),(139,8855473106448705839177),(142,4169459613796336648237),(143,117107988783156),(145,86321931657268),(146,72544035688027798838632521),(147,8707277580689427808276),(149,117108257234996),(151,69826371108911),(152,117108525670452),(153,7969952820925855989812),(154,4464621033075992436809),(158,414377898989232148),(161,8744716073670656098356),(162,382835107532316694),(163,4169459609948582707241),(166,8523395679932774555780),(167,14295834777),(170,468430991934496847),(171,1040449724912705576),(172,980486898678163469707078221865),(177,127007888285736),(178,382843356084346909),(179,1000271571706995785064201109508),(180,14295441480),(183,4169428084751191056391),(186,328785314732777492),(187,4685981958661636603974),(188,127008023060646),(191,968391028141760564),(192,139652339761278),(196,16174022720),(197,3320765255821773955076),(199,34155290643368920398110740),(200,9076811512392852299977),(201,131954817900625),(202,69826370838587),(203,4685968447862754230310),(204,828759099466383400),(205,64080447983982726102556724),(206,238715522013962260),(207,69827176570927),(211,1062973762578063385),(212,684613670659612725),(213,66498484090637877402304657),(214,628947897159993720095716720790),(215,1842001386330562566),(220,88859885123836129285840932),(221,572019281593229374),(226,123154966519841),(227,35737684910105),(229,238718270792998917),(232,1819489987679658030),(239,3136270787441479450649),(243,41210449345224118584502896648593309712),(245,1753209),(252,88253983147315782721110020),(255,15168020520),(256,689132116713570344),(257,210471569741583152412868419604),(259,123709488275657),(260,123159531028632),(261,959382182840967301),(267,1013428127953821748),(268,508963388110790697),(269,127005338427432),(271,999917878962077875),(272,4685981958661636489263),(273,8486331026406911295528),(274,1116998273119723561),(276,153824911881255357140351893032896446406709),(279,382835108740366361),(280,224308895670348),(284,1080973871396167761),(285,8117414155484079988869),(286,1013432526134952140),(287,106115556941876),(288,21103725755664602350500046195415957548),(289,101715899654184),(291,1753300),(292,792724804889280552),(293,572014334193311791),(294,106114751782952),(295,106114751537192),(297,21103786602893413748318751897244205088),(299,2361457992901016780828),(303,132504104607784),(306,2292184663456304618860934349520912),(308,38387859393793699971702821),(310,4021795576570601578540),(311,1108012517094465743),(313,1067454278367510568),(314,490934144717930540),(318,106115287646248),(319,132503030603816),(320,53332018798617),(321,136901613223976),(322,468430990793498671),(323,124257967702056),(326,1017930077441392789),(329,4685981958661032509487),(331,69825297104947),(333,27203708975718360653381641),(334,8523620417),(337,123153423269975),(342,4685981958661636341798),(344,129757607329885),(346,131954818097257),(353,25692330236676303277309956),(354,12013690932),(355,1459217411391135748),(356,21103969166863069256719845256314961964),(360,991319),(362,65289927318514504312086568),(366,12550823988),(368,508942496181952557),(369,846777896962129972),(370,40878446666621514653350485470360420512),(371,8486511197329034125408),(374,828760198239789108),(378,743126927422144532),(380,50583239565331),(381,118211795820701),(382,65288783381671362860073000),(383,33853465129440271045009424),(384,846774597487591476),(385,846777896022474804),(386,129755525840936),(387,14295834736),(389,136902151184436),(390,38387453524891683795820582),(391,12684861492),(393,8523364146484884848772),(396,25692551701197325070286852),(398,828752501658509364),(401,16175128740),(402,7896161336626363678745),(406,116558702321757),(407,572019281593180185),(408,4538191810746502094868),(410,1022420481855488052),(411,508963937866719277),(418,524947030216791854562606645380),(419,1819487788119474205),(421,2250764014361342476316),(422,1022418281489924148),(423,972894631594532916),(427,1013428127953788980),(429,76775866424604137023455430),(436,3136275284443231625238),(438,14352138882237063446572),(442,46733271146501),(447,74357239914028594649202823),(449,31435871780652443064893447),(455,38386973832974677137629204),(456,1974392),(477,2576106208443833637324310746021892),(479,8523368657784918974599),(480,990910129816936500),(483,807168341448901064183173947460),(484,1769943792292634630),(485,29319882571365127322697757),(496,14832804046),(498,34156176231219990182330412),(499,572019281593180192),(500,120411020501188),(505,4464440867097980248089),(506,171520924371698959144977193805692927156242),(511,9372026980363044241609),(516,572019281996005441),(518,118761551274131),(519,224306412503116),(525,3431499767861364768796),(528,572024230469156911),(529,4464440855001540362265),(531,2039904),(532,97926828689894800309157892),(533,118211795820640),(538,124258303909940),(541,2693517401725474119684),(548,29140346839060),(549,69823350775825),(553,1112490274037334068),(555,572019279445434393),(557,968391031027638324),(565,1787969185918369801),(567,572019281996005467),(568,98834371735454046510235724),(570,53331616145440),(572,69826572460049),(577,68010194893611054184792209),(580,4169401060404647960605),(581,4685981958661636407358),(586,131949516423255),(590,572010484694515741),(591,14757823148216879308818),(610,9372026984761090752713),(614,110621398517234025747955790),(615,572010485164662857),(618,572019281593180189),(619,69825498578969),(623,999917878962077846),(640,9187478466036428349572),(643,1013431426824708302),(644,12953559092),(645,292749920375586836),(646,69825498677273),(648,436871705521192977),(649,218254736023556),(654,14363041913),(658,126451958226985),(659,436895898267099168),(662,123709488275589),(670,174278633439308),(679,572019281593114665),(683,436878302859436054),(700,14905541230836763238432),(701,314462462050491363246976794649),(703,1121514518205374516),(704,85770430324789),(705,436900846203641888),(712,4464472393944773500953),(714,328785314934104084),(725,468412297619251205),(744,123159664599136),(751,1017851452963856404),(761,105563585749045),(780,508963937866588197),(783,436891499951816733),(834,86321931657350),(851,16711688318),(865,218254266122244),(866,414377898519330841),(867,213858904293420),(868,222652312633348),(869,224851335888900),(874,3318025),(878,4169459613796068098093),(880,468430992672219143),(886,328798508603834385),(889,3252519),(892,216057927548972),(893,85767611654165),(894,217707194990636),(895,1819489987679600669),(896,222105241501740),(897,224854020571180),(903,571992889958408224),(905,292763115857379348),(912,3252549),(913,1144000075715584033),(914,3318085),(921,222657145061452),(925,10469777441),(930,3318097),(937,3318109),(939,18135842856281024290144260),(941,18135842856281025699545094),(950,69823350874141),(955,17046183999),(961,184665178854596613),(971,238713322386694149),(1021,1974336),(1050,131956831363177),(1055,382838957635182617),(1064,1130524467246309524),(1071,864776896871931929),(1075,106115288473640),(1077,101709120864280),(1079,1040449724912705683),(1083,1843312),(1084,1013428127148482695),(1089,3320765255823988736044),(1091,119861063303365),(1093,972894631594533012),(1094,101715093651496),(1098,69825498669118),(1099,29139004497942),(1104,118207768879236),(1110,117108257235078),(1114,15168315597),(1116,136901614051380),(1123,69823350833184),(1126,31131979875570177766735876),(1130,15168282788),(1132,1062970470016843933),(1133,3320765255824928448516),(1136,436895898602479645),(1140,508960090381426720),(1142,4169401049959085973529),(1143,108312969494662),(1144,436896997510029337),(1147,508960090515644448),(1157,238708374114467845),(1161,436900846605959197),(1170,2039934),(1172,382843355278901268),(1176,69823350931488),(1178,1121531561441304760),(1189,67625669918740),(1196,4058752127208035762198),(1198,572024230469492830),(1202,38387490413869084560539692),(1207,463922444504735766),(1210,8855473099851636269140),(1213,3136320334185749331972),(1218,127008023036070),(1223,1080943079768596521),(1224,8117414138988519596126),(1227,4169432588350818648072),(1229,382843355748802580),(1235,490941842641748012),(1237,53332421550148),(1238,572010485097168925),(1239,572010485097603104),(1240,46731391868947),(1248,508960089911697440),(1249,8523595835),(1250,1787975784061992985),(1251,328785314934104086),(1252,990910129817329812),(1255,69825296998447),(1256,33852284393686771224117264),(1258,33853243727977340482420752),(1259,1040453574143418569),(1260,4501505510174121058354),(1264,1581168),(1270,8456634432),(1271,130857387614409),(1272,990910129817288852),(1276,468396903785209861),(1277,1040449725718405270),(1280,69826370846779),(1284,314465183056012789434441646124),(1285,1842018980395655174),(1287,1824027674583752780),(1289,1121517267924459668),(1290,427876601364160520),(1296,8523395679932774531204),(1302,468430992672694351),(1304,436900845800595473),(1309,508963389319012425),(1310,572019281996005438),(1311,572019281996030014),(1313,3837386660635610390535),(1314,7969822190145161560199),(1315,16577495204),(1320,15839584420),(1321,15839584452),(1323,52232909922324),(1330,136903627710648),(1336,238708374383042582),(1347,123709488275652),(1349,1126029663510429853),(1350,9076770979996205965462),(1356,16175087780),(1357,118211795853513),(1358,118211795460249),(1361,292763115857453076),(1362,69823350931481),(1365,15503753380),(1372,69823350833169),(1381,137454792704093),(1382,1837521980522930254),(1395,69824827367449),(1397,184665178586120209),(1400,118211795820692),(1412,123709488275604),(1414,463918595274121235),(1417,463918595878494230),(1428,53332622811168),(1436,2140029502325107515398),(1459,69823350833181),(1460,121502545199136),(1461,69823350833177),(1471,3837251556495415607321),(1473,162179173105668),(1477,382843355748802585),(1481,572024229798355023),(1484,69826370871355),(1489,508942496182009897),(1493,508967238012370989),(1494,123314603060305974304391213),(1500,468426593351049284),(1501,1819524072808636460),(1506,554003234286264358),(1507,4685981958661636603942),(1510,53332622876701),(1523,12684099612),(1525,1567305453124837404),(1527,235236717867562655174820413444),(1534,8707854098071546609758),(1544,1581152),(1555,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14c42bc80410fe1 0x2240f080990b42 0x1ccc04b845d0472 0x270405084130872) (w 0x8440489af100e 0x1ec404f80c08083 0x20243ce8041012f 0xce01080330ffe)) (q (w 0x10601082811025 0xc6204fc033065e 0xa0440840a187de 0x27e019809f0157) (w 0x1ffc40381070175 0xce019809f0177 0x34c127829d0ff1 0x8e4044809b03c2))) (q (q (w 0x20b406a85a308ba 0xcc01080a50f4a 0x27c1978041013f 0x1fc2020c09f0156) (w 0x1ccc069824f0af2 0x118c044809b03c2 0x2642d1845d0472 0x201c05d879d135e)) (q (w 0x8402087ff1012 0x314019c033082e 0x202424e87b08083 0x8401980410ffe) (w 0x2eec4e7838a8067 0xe0a020c7331412 0x18fc32184cd077a 0x282c258826105de)))) (q (q (q (w 0x1041a08713071a 0x1ccc3b7840f0b42 0x149c4d785a308be 0xcc31380cb0ff6) (w 0x1ad43f94041809a 0xcc0268041053a 0x1060e480338fc2 0x4c2db833705e9)) (q (w 0x1fa456685ad1106 0x1a6451e81bb0c16 0x2a41a28365052e 0x1e14044824f0476) (w 0x2f9c3f5847900ca 0x14cc29881850fbe 0x165c2cd81b50a72 0x134020886b0066))) (q (q (w 0x22402087fa8113 0x16743fd81928113 0x104044804d0aee 0x20fa020c7e10f32) (w 0x70c0204089984e 0x1a62020c7e30066 0x1cea04cc6930662 0x132019c0330082)) (q (w 0x1fec15a4041853a 0x2362019c0410066 0x26e2fc81ff0202 0x103c2598013096d) (w 0x105c1db806312f6 0xec44d583f107ee 0x16d42d98031072a 0x15a429985228027))))) (q (q (q (q (w 0x25ec3398a010656 0xe5c1cc8275134e 0x28ec2e4822b07ee 0x2eac2f880130b52) (w 0x180c10c8147026a 0xcc3f4846d02de 0x4e3f0804d0fd6 0x1f7a018c19504ad)) (q (w 0x264409a4063853a 0xabc0f981b8813f 0x18240ac88830de6 0x14c42998539013e) (w 0x15dc032859d0526 0xcc031835d08da 0x1fac02680130b7a 0x1c8c2d2409f8fc2))) (q (q (w 0xcfc16440a58186 0x4f431e84970452 0x4340ce88e1099e 0x16f43d6846d0a76) (w 0x4c04f846d014a 0x28c01080330992 0x2022009c09f0042 0x8404f8013012e)) (q (w 0x4c14e87fa8027 0x18ec0274013809a 0x13e5c9860d076e 0x1fa204bc9250fd9) (w 0xdbc3f6800b147e 0x27e1c887eb012e 0x69a051c5f90c71 0x1f9a052c5ad0bf2)))) (q (q (q (w 0x27e3f686af013e 0xbe1db83bd005d 0x3c200fc01f073d 0x1f7a054c5870b12) (w 0x27e3f686b1013e 0x382055c9d10469 0xbf40a488a100ee 0xf542c482e48177)) (q (w 0x92c11a40c38cce 0x2e6406f40c58422 0x34608387e28197 0x14b42a980a90a01) (w 0x162428380a881a7 0x3c0a58a8c81ab 0x3860b4879881b3 0x1052073c6af0fd9))) (q (q (w 0x1f82011c3e90046 0xa242e5400d801a 0x3c613186dc81db 0x40630485730d25) (w 0x1fbc086c32f0fd5 0x58409d829a8233 0x3fc0e78557135a 0x1bf423580528237)) (q (w 0xcec154810301e6 0x24c446380af05c2 0x4643f3412986de 0x144c0ac41198f32) (w 0x270c30486710396 0x68c34c8697052e 0x840f5412d8342 0x1f9208cc119013e)))))) (q (q (q (q (q (w 0x1fa209ac09f0042 0x3bc58441478cce 0x2c2407780ae82a7 0x442057c6b70fbe) (w 0x2bc0acc1190382 0x186417b40af8232 0xa4c37e416f866e 0x226083816f0112)) (q (w 0x16142be80f9078d 0x144c36587310112 0x17a40ad87ef1362 0x41c0b0806100b2) (w 0x119c0504089813e 0x164030808908c2 0x2bc3f1810702c2 0x22d413784148113))) (q (q (w 0x222050c5ad01d2 0x59a044c7e502b2 0x4ec09f806101ca 0x2be07f889702c2) (w 0x58402c80610ead 0x2bc018815300b3 0xbda072c1290c06 0x3e604f844904d2)) (q (w 0x27c2f480f102a6 0xbc0b0413b8c06 0x18ec33885c707da 0x17a4110819f08ce) (w 0x162017c603013e 0x2bc3f18031020e 0xbc094860301ca 0x4ec06880f8805f)))) (q (q (q (w 0x27c2f4802f01e2 0x22408c87e50c06 0x171c06f85c8805f 0x2be1de842880b3) (w 0xb5c02c40e58d92 0x16601882f10c86 0xbc439987170691 0x1184233863f0ce2)) (q (w 0x16412a8221033e 0x4a604f86030bd2 0x4a4078c0f101f1 0x3e6301809f0bd2) (w 0x3bc0838b090fc5 0x7040db87e501f2 0x1fbc0448119005e 0x1f8c58487e4805f))) (q (q (w 0x2262ca80ef020e 0x3c207cc0310eb5 0x54c3f140f18c06 0x4b43f2836902ba) (w 0x4643f7806b0112 0x27a017c135005e 0xbe017808985a2 0x3bc0838b091021)) (q (w 0xbe01787ea8233 0x1e62056c24b0159 0xcc405402f805e 0x1f92094c09f101a) (w 0x157c04d404d809a 0x1fec0e387ad0b5a 0x1f9401787e90cce 0x26c05281288137))))) (q (q (q (q (w 0x1acc01787e907c6 0x26e04f81a9005e 0xfcc10783b31309 0x294c0f883950466) (w 0x1ac2f785f90646 0x1fa43f2809f0253 0x27c0d4809b005e 0x4e00987e28137)) (q (w 0xba096c04d013d 0xcc19241358d6a 0x11d408d413b813e 0x46e0e185771652) (w 0x19c434986010145 0x1e1c13f811b0836 0x117409d84af026a 0x143426b84751462))) (q (q (w 0xbc1f181c30aee 0x1acc01740a38fce 0x28e04f804d0146 0x178c0e080ad16d5) (w 0x2b604d80a3013e 0x1c94364846b015d 0x1c9407240af8dfa 0x178c057870081cb)) (q (w 0x92c1b9838a815f 0xcec04f85e3015e 0x40c08381c1154a 0xd04552411b81e6) (w 0x26c05180ad0236 0x1a404f40a3825a 0xe04f85e30006 0x126c22380ed07e9)))) (q (q (q (w 0x25bc58989590c82 0x27c58683b90bc6 0x26c00180a280d3 0x28e22482568007) (w 0x2b60f9844916fd 0x3b612b81a3184d 0x1d6c0ae859502ea 0x1ac06280ad077a)) (q (w 0x16540e0809f0bc6 0xbc432186e08237 0x3d400f41358eb6 0x1c94211805b0b56) (w 0xcfc1a3818d13a2 0x2b409a859500ce 0x10642f1806b02ba 0x3b404f83f30b22))) (q (q (w 0x2b406281350b2a 0x46c2f1806b02ba 0x2fac17c401f813e 0x16ac361842908f6) (w 0x1c943a2875300b6 0x3dc0e883810dfa 0x106400f81c70dda 0x165408d859107e6)) (q (w 0x2b406281350076 0x27c2f1806b02ba 0xbc04f8627009a 0x2ba00fc0030136) (w 0x178c03580c500ca 0x2334055403b813e 0x1a4c24f864680b7 0xb0411a85c50b86))))))) (q (q (q (q (q (q (w 0xef41e480070e0e 0x16c33982d7020e 0x1ac08180f3018a 0xea02dc09f0bc6) (w 0xee0798103020e 0x270c500849f13b1 0xb5c1de800706e2 0x6bc11840078ce6)) (q (w 0xfcc20c813f1386 0x57c05780070b22 0x3140798103020e 0x1e04f85e300d6) (w 0x27c2f180e50e01 0x3cc081810700d6 0x164417f83f280cf 0x270c02d857d0b0a))) (q (q (w 0x189c01d8007037e 0x178c03580c500ce 0x69450a4007813e 0x10a42e286950d26) (w 0x6bc17787270c7e 0x2dfc521823304c6 0x40c083800703e6 0x1e04f85e300d6)) (q (w 0x2dfa01dc33b1549 0xec03381f30556 0x27c2f180c5000e 0x189c4f6400780d6) (w 0x8d202dc0070077 0x178c03388cd0542 0x3cc081806b013e 0x19c19d843a80cf)))) (q (q (q (w 0xea02dc10300b6 0x16c0f98b7f0556 0x178c017801f000e 0x1e001809f0136) (w 0x33c2b786b30545 0x16440aa810b0832 0x7e04f83b90bc6 0x189c00f814100d1)) (q (w 0xbc04d8003000e 0x283c2c187328007 0x1e62003c61f135a 0x75400340038006) (w 0x1fa44f787e4800f 0x242c029401f8fc2 0x18bc15e80bf017a 0x1c1c37e82750c5a))) (q (q (w 0x15dc097402f8df2 0xb5c19f82f08077 0x1c04507808a80a7 0x73c06680530e06) (w 0xd40b0405b81fe 0xd24178406782b6 0x2254399863f0e2e 0x1a612a81bb0842)) (q (w 0x168407785311391 0x2064010882c8117 0x201c10388108137 0x22e045815a8157) (w 0x275c09c85650386 0xec07140ad93f6 0x10e412e831f0a1a 0x7fc10d86010fc6))))) (q (q (q (q (w 0x16b40bc89ef098a 0x189c01087e1015a 0x1ad43f840af813e 0x1ad405287f2817b) (w 0x1fac05e87eb015a 0x2be3f48003015e 0x275c09c85650115 0xa74057408b93f6)) (q (w 0x2f635987e6815f 0xaec374836d0715 0x5403882c303f2 0x56c0b086d5006a) (w 0x1c604881070af2 0x1f9c3d680290f09 0x7c30080990aca 0x1f8c083807103ae))) (q (q (w 0x80a014c1c70856 0x204441081190382 0x26605287e280e3 0xa4215800300e2) (w 0x1fa405787e10032 0x1f9404f804d0006 0x1f82014c09f05a2 0x70c3f340718006)) (q (w 0x27ec09c820702b6 0x3fc44587ac814b 0x128427580a501de 0x1f8c02489e0814b) (w 0x70c59481610fbe 0x12606880190aee 0x295c2a087210e9d 0x1804349841f073a)))) (q (q (q (w 0x18fc0fb813d1336 0xbdc0ed87e3003e 0x13240e3871305e2 0x29402480d10682) (w 0xc01487e900e2 0x7e04f84c9009a 0xa61ca81f11555 0x7e04f801f03d5)) (q (w 0x182c05b83e50c65 0x16c07e89ad054a 0x12604f85eb039e 0x29610380ad0fcd) (w 0x41c36280290971 0x10fc01d86fc8053 0x135c08289c513aa 0x14e429981c300ca))) (q (q (w 0x1f8c08385110052 0x40429e40298006 0x62056c5330692 0x22a014c0a50052) (w 0x22e10387e703b6 0x1c400f829d0051 0xadc40840af8fd2 0x2fe4068b6b0d66)) (q (w 0x2fc066c1c10af5 0x2fa067c08b01ee 0x22c05780cf020e 0x7c3f480710052) (w 0x22e0c7882c8053 0x132404f80290099 0x15c02f8b828053 0xabc2f582370372)))))) (q (q (q (q (q (w 0x15e0f98251013e 0x29402b80990fd5 0x1fa403881f3018e 0x33200fc029003e) (w 0x2b2014c0911546 0xbdc31f82d7083e 0x41c17986c51252 0x27c00f81ea80af)) (q (w 0x92c1f280b6803f 0x26b4078805b0442 0x177407f81cf01fa 0xbec3d6405b813e) (w 0xc00f87e100b6 0x1c600187e1060e 0x132048ca8d07c1 0x162038c09f00e2))) (q (q (w 0x180c04f85dd01e2 0xa1401c83c280b3 0x11a4231806908e2 0x177407880590442) (w 0x106a034c05b013e 0x15dc26b80c908de 0x41c04cc1c30a1a 0x7c001805b00d2)) (q (w 0x49c19c8aca80b7 0x69c328810705e2 0x1a3c19c837480d3 0x107c298853311b6) (w 0x19145c984b7096a 0x69c32880690c7e 0x29608387eb0bf2 0x49c0d383390561)))) (q (q (q (w 0xd416185f905e2 0x70c0a28161002a 0x16c3f587e3020e 0x27c02680710006) (w 0xd604f82d10fca 0x12202dc4af0131 0x16c024c0ff033a 0x1faa02dc01f006a)) (q (w 0x134001805b001a 0x262006c09f0022 0x16e00f80350092 0x190c11680eb05e1) (w 0x179412989c102c2 0x7d40838603013e 0x88423480ea80e3 0x180c2f28031054a))) (q (q (w 0x18fc2cb895c8063 0x1c401882f1027a 0x41c078805703ea 0x27c2f2804900b6) (w 0xc00f80350992 0xc405287e28063 0x134001801f001a 0x27c0f5809f0992)) (q (w 0x27c264804d053a 0xc60f5809e801b 0xc201ac06d0301 0x10ac3f0400d801a) (w 0xb0c002822e8093 0x26c436486eb020e 0x41c0b08067002a 0xbc20c8264800b))))) (q (q (q (q (w 0x56083860301e2 0x18ec3388a2d04d9 0x92c0cf8221016e 0x5608380f1002a) (w 0x1243f181b70009 0x15e0c487ea805f 0x252a02dc09f0bba 0x16412a819f002a)) (q (w 0x6fc02d810700ae 0x1243f1802f000a 0x1732002c09f03d6 0x14fc4b288db061a) (w 0x37417c84b70a6e 0x1c0430785c8802b 0x5405986c90c82 0x5840338797005a))) (q (q (w 0x41c029819d14e2 0x1f8c0db809f0bca 0x27c00281eb0092 0x8dc16b80a2802b) (w 0x7d40e58375018a 0x27c08385e500be 0x2e2c39282c6805b 0x41c12b8701027a)) (q (w 0x290c161822e805f 0x14e04f81070bca 0x183c1088373032d 0x17e403440578bca) (w 0xdc434a86030fd6 0x7cc01782d70ce6 0x54016805700a6 0x27c0f580490fc6)))) (q (q (q (w 0x7ac264804d000a 0xab415f4005813e 0x58402e836f16d6 0x1c1c0008b390382) (w 0x172a000c0f70df2 0x1b2401c86e1006e 0x40fc864305b2 0x3dc38086c70dd2)) (q (w 0x42248b6a8003 0x200a00ac0050003 0xd04120402d8212 0x20444ba84090b0a) (w 0x2c241b78aa50d66 0x16f400a80ef005a 0x7c00680050992 0x92c5b540158006))) (q (q (w 0x540838000805b 0xc0068005005a 0x13f40254015803e 0x1ecc27e840d010e) (w 0x1744400876d1016 0x145738005013e 0x41c0168000805f 0x340028015005e)) (q (w 0x2032000c003003e 0x1acc055401585ce 0xc00685bd002a 0x7c04f80010bba) (w 0xc006800503be 0x1acc24a4015803e 0x177400a85d10fca 0x7c006809f0002)))))))) (q (q (q (q (q (q (q (w 0x1f8410380be8003 0xa200ac0050fce 0x7ac0028015020e 0x7c0068001013e) (w 0x81c40940018006 0x560108809104a 0x174400886a11039 0x5604f8015006a)) (q (w 0x22a014c00503be 0xa403688250d66 0x400a84af020e 0x7c001800d000a) (w 0x2f143494001813e 0x3e2001c60f0422 0x1eca002c60301e2 0x1e62006c7bd0042))) (q (q (w 0x12a40c840018002 0x13c433383ff008a 0x2c42c380d4802b 0x219c05d401f82c6) (w 0x1bec2ef81648053 0xb61bc87ad0be6 0x23540b5824302d9 0x10541ed84db0d0a)) (q (w 0x15642d380c306b6 0x284074802d03ca 0x13d404f80210fc6 0x400f85ad0cce) (w 0xa60148000803f 0x21dc313801f0221 0x7e3f387e90fca 0x4404f402d8112)))) (q (q (q (w 0xb414e812c805f 0x13201ac0890b7a 0xa201bc09f005e 0x1d4260402983c6) (w 0xbe01787e48073 0x97c03b88ef0331 0x135454687eb0292 0x130c26087ad07c2)) (q (w 0x51c45687e1153a 0xbc27784a105aa 0x21ac01b85bd005a 0x401a87df02a2) (w 0xca017c001029e 0xbc123403582ae 0x16f4016802f006a 0x2022016c001013e))) (q (q (w 0xa74026402f829e 0x27c0208030806b 0x882020c7df006f 0x159406f85a708ba) (w 0x122c15682e11732 0x79405c86030812 0x1db41b787ad0ab2 0x1f9c27a84c9003e)) (q (w 0x1f7c02080010062 0x27c01884c9009a 0x177414e80b8803f 0x7c016809f0fd2) (w 0xc4264804d0fbe 0xa4000401f813e 0x82c02840298062 0x15dc48987e30942))))) (q (q (q (q (w 0x23c01487ad037a 0x400f886709f2 0x27c01880210fde 0x13042bb8b688053) (w 0xb5454e88ad00aa 0xa401984ef0942 0x1fbc000801f10ce 0x6404f80310042)) (q (w 0x13200cc01f06f2 0x1f9c04f84c900c6 0x422581e6803f 0x13404f80190cd2) (w 0x5b45228149001e 0x132400c8669044a 0x7940c284f5013e 0x1e12014c001003e))) (q (q (w 0x1cc359898f1572 0x13d4334822502e2 0x64007814b03ca 0x408a8121013e) (w 0x1324026801f0052 0x843f78581013e 0xc4a00fc7df013e 0x1ad400f4029810a)) (q (w 0x282c5d688cc805b 0x2f34002810f01f6 0xfc301803b0032 0x25743388bc702ee) (w 0x1fac032801d0aee 0x400f8379005a 0x1fa404f84c9009a 0x11644f740058fce)))) (q (q (q (w 0x240a58a21035a 0x261e7866709f2 0xa4437802b001d 0x8427c80098012) (w 0x1adc0028001013e 0x642928005803e 0x13e40108009013e 0x1fac35c809f0002)) (q (w 0x27c00c80050bd6 0x3bc0ce4005803e 0x30429883cb0982 0x42508a9d0f5a) (w 0x27c01087ef0032 0x14009809e8013 0x4c27780088027 0x13c2bb80650006))) (q (q (w 0xde400081110fce 0x843f78019003e 0x1fa400287e1013e 0x1eb445680388007) (w 0x13bc2508a9d077e 0x408887e70026 0x1fbc001801f06f2 0x14049809f0042)) (q (w 0x27c0f5809f0032 0x22341a68a988003 0x6a001c00101b6 0x1c3c4d680070dfe) (w 0x7540b485a508ca 0x10e42988a9d0f5a 0x1600083c107c2 0x1eba003c0210fde)))))) (q (q (q (q (q (w 0xc00387fd0182 0x14c454e80170256 0xe00080210782 0x2234100845301b1) (w 0x1284277812b01b6 0x1f9a003c00102fe 0xe00083570006 0x3401784891059)) (q (w 0x14c454e84c9000a 0x1600080210782 0x1fe4236806f0b49 0x14c454e80050fe2) (w 0x1f9c00080170782 0x1c1ab814f0006 0xe00083c107c2 0x445c8661008d))) (q (q (w 0x2a2a001c0030fda 0x1472002c001061e 0x5c35d40078006 0x41c886910b26) (w 0x5a405387ea8013 0x25c1c880090016 0x39c3f340098fca 0xe00180070012)) (q (w 0x13ac1e8807b0805 0x1e00083a5004a 0xc02004c0030f31 0x4e000868f097a) (w 0x1f9a00bc24d04b9 0x4c284804d00c6 0x2a6418286510cb2 0x36c00886b30bf2)))) (q (q (q (w 0x164c35d40138002 0x14540c5401986f2 0xfc44438bb908ce 0x1841d983d702ee) (w 0xdfc0b084df028e 0x142c00781cd0272 0x2a43d683950756 0x13a454380ef023e)) (q (w 0x2c242968553042e 0x128433480190fce 0x1fac008804d0042 0xcbc3f340198002) (w 0xad400c87df0d6e 0x4c3f087eb009a 0x7ac0048011000e 0x1e2c03c8aea800f))) (q (q (w 0x13ac07781310046 0x2bc454d83a5004a 0x1e12009c001040e 0x3bc01180130a22) (w 0x2a6c1d2802509d6 0x3843f0800115e2 0x17144fc4013800e 0x614187811317fa)) (q (w 0x1e0c1dd401b8002 0xe541f9801b0f5e 0x3bc06b813f13e2 0x14342ca89c70a62) (w 0x17bc25781c30aee 0xa7409485f90fee 0x4c00380090d6a 0x2fba00dc0210fde))))) (q (q (q (q (w 0x23dc474803d0882 0x1e0c30f8595138e 0xe5422d800d039e 0x43404d88ed132e) (w 0x2403580110036 0x400380130bde 0x62008c0bd001b 0x3460887df0bde)) (q (w 0x4400380130012 0xa0c336400783d6 0x10c201400d8002 0x13b41d2802507a2) (w 0x32008c0010cc2 0x1c3f684ed0cc2 0x1e840698b088027 0x1e9434e87a90a9e))) (q (q (w 0xc3d3879b0d5a 0x1fb2001c013000e 0x153c4034007800e 0x1a7400888090fe2) (w 0x24450940118d5a 0x5844e380ef0272 0x198442f801100d6 0x427684a1069e)) (q (w 0x4c0018007084e 0xc35880068007 0x140a184c68007 0x157c098830f1116) (w 0x157c09888510002 0x291c49a40058002 0x414180db074a 0x4408b87e08023)))) (q (q (q (w 0xc3f2800b0d5a 0x168a008c0070d5e 0x1422e87ad039e 0x1f8428183a50266) (w 0x1abc3f3856f0002 0x144788124800b 0x2400580110d5a 0x1c35780030fca)) (q (w 0x16d2001c007124a 0x404e4005866a 0x3c0418222800f 0x27401a87ec8013) (w 0x12005c0890002 0x36c0cc827104e6 0x2d41c740058002 0xd403687e30fde))) (q (q (w 0x1fec008c0030016 0x66400280168027 0x204171807b05ba 0x413e80db047e) (w 0x1419685a4800b 0x2343c281d908e6 0x8243f580db04fa 0x164c009800b02a2)) (q (w 0x400180110fbe 0x1f8c00987eb020a 0x2e3f6800b0006 0x66c18140118d5a) (w 0x4600887ea8027 0x4e00080030025 0x164c037807d0389 0x91a00bc00106f2))))))) (q (q (q (q (q (w 0x1e6400580030afe 0xf9c04b40198002 0x2c00c87e10cd2 0x27400580170022) (w 0xc12380010f32 0x299419787e0802f 0x5c00187e3012a 0x2c01b87df0616)) (q (w 0x1f7c35380010022 0xb8a005c00b006e 0x418040118002 0x660008302802f) (w 0xb7200dc0010589 0x4284401d8002 0x860008334803f 0x10d2011c0010695))) (q (q (w 0x409140258002 0xae00082868053 0x2232016c00101b5 0x413e402f8002) (w 0xce000831c8063 0x22000c00105d9 0xb4017803310f2 0x294434580128013)) (q (w 0x532009c02d005e 0x13d411d81ab047a 0x32014c4830052 0x2e2006c66109e6) (w 0x9409b40358016 0x3a002c003000a 0x137c10f814b0002 0x159431d85c70766)))) (q (q (q (w 0x63018a3d0d2a 0xa2004c0150011 0x22007c1ed09ea 0x1fb403680350c4e) (w 0xc00587e7001a 0x1fa43bb80008013 0x13400482b50026 0xbc01987ed00da)) (q (w 0xd4313802d001a 0x13d400384c90006 0x600587e70f32 0x2e8c08e80570045) (w 0x17ac15b836f16ce 0x263018b990c06 0x243f48559001d 0x1eb43c28ba30672))) (q (q (w 0x1f9c3f68b671572 0x1abc3f7836f056e 0x2c00387e70f32 0x1fb2000c001006a) (w 0xc00080270d4a 0x2c3f380350c4e 0xacc15482408003 0x10245b5836f0b0a)) (q (w 0x6c00240078c06 0x7c00c80110042 0x1f7a002c02d0062 0x1fa441a8005000e) (w 0xd431383e3002a 0x1324026806d02a2 0x2c3f3800d0fda 0xab2002c0030002))))) (q (q (w 0x1e301848b0196 0x92410d81ff04b9 0x5c1d8801d00fe 0xac2da828d0866) (w 0x1e1400387e90b5a 0xaec15982a90672 0x2dac1b78aa5053e 0xd431382b5005a)) (q (w 0x2c3f381110006 0x343f6804d000a 0x4264800b0fce 0x1422b8034800b) (w 0x132409640018002 0x2c3f381110002 0x3048e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h62 h64 h91 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u126 := (R (R (R Z4063 u27 27) u62 62) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4104,(R u1 Z3 1),(R u1 Z3 1)⟩,Z923,(R Z1867 u116 116),Z2806⟩,⟨Z180,(R u21 Z1132 21),Z2044,(R u121 Z3150 121)⟩,⟨Z472,(R Z1338 u122 122),Z2262,Z3524⟩,⟨Z654,Z1620,(R u15 Z2400 15),Z3896⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z983 u81 81) u91 91),(R u37 Z1911 37),(R Z2853 u117 117)⟩,⟨Z300,Z1187,(R u121 Z2093 121),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z496,(R u21 Z1449 21),(R u37 Z2296 37),Z3635⟩,⟨(R u15 Z730 15),Z1749,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3931⟩⟩,⟨⟨(R u65 Z115 65),Z1027,(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨(R Z375 u136 136),Z1206,(R Z2166 u122 122),Z3319⟩,⟨(R u15 Z519 15),Z1511,(R Z2353 u62 62),Z3690⟩,⟨(R u15 Z783 15),Z1785,Z2606,(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z156,(R u21 Z1077 21),Z2017,(R u121 Z3028 121)⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),Z2219,Z3417⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u126 Z1545 126),(R u126 Z2375 126),Z3811⟩,⟨Z814,(R Z1817 u97 97),Z2654,(R (R Z4053 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z927 114),(R u37 Z1873 37),Z2814⟩,⟨Z184,(R u21 Z1142 21),Z2050,(R u128 (R u126 Z3198 126) 128)⟩,⟨Z476,Z1432,Z2267,Z3547⟩,⟨Z678,(R (R Z1630 u64 64) u160 160),Z2413,Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u101 Z1932 101),Z2869⟩,⟨Z333,Z1191,(R u121 Z2106 121),(R u128 Z3298 128)⟩,⟨Z500,(R u21 Z1458 21),(R u101 Z2313 101),Z3642⟩,⟨(R u15 Z736 15),(R u114 Z1754 114),Z2488,Z3939⟩⟩,⟨⟨(R u65 Z125 65),(R Z1038 u116 116),(R u37 Z1974 37),(R u121 Z2935 121)⟩,⟨Z400,Z1220,Z2170,Z3325⟩,⟨Z542,(R Z1524 u62 62),Z2359,Z3703⟩,⟨(R u15 Z787 15),Z1796,(R (R Z2616 u59 59) u179 179),Z4025⟩⟩,⟨⟨Z160,(R u21 Z1083 21),Z2025,Z3052⟩,⟨(R u65 Z449 65),Z1294,Z2250,Z3488⟩,⟨Z612,Z1557,Z2385,Z3820⟩,⟨Z818,Z1822,Z2664,(R (R Z4058 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,(R u101 Z1889 101),(R Z2829 u53 53)⟩,⟨Z191,(R u85 Z1157 85),Z2058,Z3211⟩,⟨Z480,Z1436,Z2271,Z3598⟩,⟨Z690,(R u128 Z1647 128),(R Z2432 u79 79),Z3917⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R Z2882 u184 184)⟩,⟨Z359,Z1196,Z2135,(R u128 (R u126 Z3303 126) 128)⟩,⟨Z504,(R u21 Z1467 21),Z2329,Z3651⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1760 u97 97),(R u114 Z2586 114),Z3949⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1044 21),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z404,Z1227,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨Z565,(R u126 Z1533 126),Z2366,Z3746⟩,⟨Z791,Z1800,(R Z2641 u116 116),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z164,(R u85 Z1104 85),Z2030,(R u57 Z3117 57)⟩,⟨Z460,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2254,Z3500⟩,⟨Z616,(R u15 Z1569 15),(R u15 Z2389 15),Z3825⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),Z2753,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4129,(R u1 Z42 1),(R u1 Z42 1)⟩,Z968,(R u37 Z1906 37),Z2839⟩,⟨Z287,(R u85 Z1168 85),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z489,(R Z1441 u91 91),(R u37 Z2281 37),Z3604⟩,⟨Z722,Z1727,Z2444,(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1017,Z1958,(R Z2908 u116 116)⟩,⟨Z370,Z1201,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3310 128)⟩,⟨Z512,Z1500,Z2340,Z3666⟩,⟨(R u15 Z779 15),Z1773,(R (R u114 Z2592 114) u122 122),Z3957⟩⟩,⟨⟨Z150,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),(R u57 Z1245 57),Z2201,Z3375⟩,⟨Z576,(R u126 Z1539 126),(R u126 Z2371 126),Z3765⟩,⟨Z795,Z1810,(R Z2645 u116 116),Z4043⟩⟩,⟨⟨Z176,Z1128,Z2034,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z466,Z1322,Z2258,Z3517⟩,⟨(R u15 Z622 15),Z1606,Z2394,Z3870⟩,⟨(R (R Z906 u17 17) u50 50),Z1848,(R u126 (R u114 Z2790 114) 126),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4105,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z924 114),(R Z1868 u116 116),Z2811⟩,⟨Z181,(R u21 Z1133 21),Z2046,(R u128 (R u126 Z3186 126) 128)⟩,⟨Z473,(R Z1339 u122 122),Z2263,Z3525⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1627 u28 28) u160 160),(R u15 Z2401 15),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z988 u81 81) u91 91),(R u37 Z1912 37),(R Z2855 u117 117)⟩,⟨(R u15 Z308 15),Z1188,(R u121 Z2096 121),(R u128 (R u126 Z3294 126) 128)⟩,⟨Z497,(R u21 Z1452 21),(R Z2299 u173 173),Z3637⟩,⟨(R u15 Z731 15),(R u114 Z1750 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3933⟩⟩,⟨⟨(R u65 Z116 65),Z1029,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨(R Z376 u136 136),Z1213,(R Z2167 u122 122),Z3321⟩,⟨Z521,Z1512,(R Z2354 u62 62),Z3691⟩,⟨(R u15 Z784 15),(R Z1787 u33 33),Z2610,Z4019⟩⟩,⟨⟨Z157,(R u21 Z1078 21),Z2019,(R u121 Z3036 121)⟩,⟨(R u65 Z440 65),(R (R Z1282 u81 81) u91 91),Z2220,Z3445⟩,⟨Z592,(R u126 Z1546 126),Z2377,Z3814⟩,⟨Z815,Z1818,Z2655,(R (R Z4054 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z929 114),(R u37 Z1875 37),Z2815⟩,⟨Z185,(R u21 Z1144 21),Z2054,(R u128 (R u126 Z3199 126) 128)⟩,⟨Z477,Z1433,Z2268,Z3551⟩,⟨Z684,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u101 Z1933 101),Z2878⟩,⟨Z336,Z1193,(R u121 Z2109 121),(R u128 Z3300 128)⟩,⟨Z501,(R u21 Z1461 21),(R u101 Z2316 101),Z3644⟩,⟨(R u15 Z741 15),(R u114 Z1755 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3943⟩⟩,⟨⟨(R u65 Z127 65),(R Z1039 u116 116),(R Z1983 u167 167),(R u121 Z2936 121)⟩,⟨Z401,Z1222,Z2185,Z3327⟩,⟨Z547,(R Z1525 u62 62),(R u126 Z2361 126),Z3742⟩,⟨Z788,Z1797,(R (R Z2618 u59 59) u179 179),Z4027⟩⟩,⟨⟨Z161,(R u21 Z1085 21),Z2026,(R u128 Z3097 128)⟩,⟨(R u65 Z450 65),Z1296,Z2251,Z3495⟩,⟨Z613,(R u15 Z1561 15),(R u15 Z2386 15),Z3821⟩,⟨Z820,Z1824,Z2665,(R (R Z4061 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u101 Z1895 101),(R Z2830 u53 53)⟩,⟨Z264,(R u85 Z1159 85),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z484,Z1437,Z2274,Z3601⟩,⟨(R Z692 u142 142),Z1653,Z2435,Z3918⟩⟩,⟨⟨Z88,(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z360,Z1197,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u126 Z3304 126) 128)⟩,⟨Z505,(R Z1470 u157 157),Z2330,Z3661⟩,⟨(R (R u15 Z749 15) u143 143),Z1765,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3951⟩⟩,⟨⟨Z139,(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨Z405,Z1230,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨Z566,(R u126 Z1536 126),(R u126 Z2367 126),Z3747⟩,⟨Z792,Z1801,(R Z2642 u116 116),Z4035⟩⟩,⟨⟨Z172,(R u85 Z1106 85),Z2031,(R u57 Z3118 57)⟩,⟨Z462,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3501⟩,⟨Z617,(R u15 Z1573 15),Z2390,Z3854⟩,⟨Z894,(R (R Z1842 u44 44) u164 164),Z2769,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u37 Z1907 37),Z2849⟩,⟨Z288,(R u85 Z1169 85),(R u57 Z2076 57),Z3263⟩,⟨Z491,(R Z1442 u91 91),(R u37 Z2284 37),Z3609⟩,⟨Z723,Z1730,Z2450,Z3925⟩⟩,⟨⟨(R u1 Z102 1),Z1020,(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨Z371,Z1202,Z2152,(R u128 Z3315 128)⟩,⟨(R u15 Z513 15),Z1501,Z2342,Z3668⟩,⟨(R u15 Z780 15),Z1774,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3958⟩⟩,⟨⟨Z151,(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R (R Z1256 u17 17) u27 27),Z2214,Z3385⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u126 Z1541 126),(R u126 Z2372 126),Z3769⟩,⟨Z796,Z1811,Z2646,Z4046⟩⟩,⟨⟨Z177,Z1129,Z2035,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z469,Z1328,Z2259,Z3519⟩,⟨(R u15 Z634 15),Z1608,(R u15 Z2395 15),Z3871⟩,⟨(R (R Z908 u17 17) u50 50),Z1859,(R u114 Z2791 114),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4107,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z925 114),(R Z1869 u116 116),Z2812⟩,⟨Z182,(R u21 Z1140 21),Z2048,(R u128 (R u126 Z3187 126) 128)⟩,⟨Z474,(R Z1340 u122 122),Z2264,Z3545⟩,⟨Z671,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2402 15),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R u37 Z1913 37),(R Z2856 u117 117)⟩,⟨(R Z323 u5 5),Z1189,(R u121 Z2100 121),(R u128 Z3296 128)⟩,⟨Z498,(R u21 Z1455 21),(R u101 Z2304 101),Z3639⟩,⟨(R u15 Z734 15),(R u114 Z1752 114),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3936⟩⟩,⟨⟨(R u65 Z117 65),Z1036,(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨(R Z377 u136 136),Z1216,(R Z2168 u122 122),Z3322⟩,⟨(R u15 Z525 15),Z1514,Z2356,Z3694⟩,⟨(R u15 Z785 15),(R Z1788 u33 33),Z2613,Z4022⟩⟩,⟨⟨Z158,(R u21 Z1080 21),Z2022,(R u121 Z3037 121)⟩,⟨(R u65 Z443 65),Z1288,Z2221,Z3449⟩,⟨Z594,Z1553,Z2382,Z3816⟩,⟨Z816,Z1819,Z2656,(R (R Z4055 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),(R u37 Z1879 37),Z2823⟩,⟨Z186,(R Z1154 u151 151),Z2055,(R u128 (R u126 Z3200 126) 128)⟩,⟨Z478,Z1434,Z2269,Z3557⟩,⟨Z687,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2420,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R (R Z352 u69 69) u79 79),Z1194,(R Z2112 u97 97),(R u128 (R u126 Z3301 126) 128)⟩,⟨Z502,(R u21 Z1462 21),(R u101 Z2320 101),Z3645⟩,⟨(R u15 Z743 15),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1040 u116 116),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨Z402,Z1225,Z2188,Z3328⟩,⟨(R (R Z559 u79 79) u91 91),Z1527,Z2362,Z3743⟩,⟨Z789,Z1798,(R (R Z2619 u59 59) u179 179),Z4030⟩⟩,⟨⟨Z162,(R Z1102 u150 150),Z2028,(R (R Z3102 u116 116) u122 122)⟩,⟨Z455,Z1305,Z2252,Z3496⟩,⟨Z614,Z1562,Z2387,Z3823⟩,⟨Z821,Z1825,Z2666,(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z957 u17 17) u27 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53)⟩,⟨(R Z272 u5 5),(R u85 Z1166 85),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z486,Z1438,Z2276,Z3602⟩,⟨Z718,Z1712,Z2437,Z3922⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z363,Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z506,(R u85 Z1490 85),Z2333,Z3663⟩,⟨Z777,Z1770,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3952⟩⟩,⟨⟨Z141,(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨Z406,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357⟩,⟨Z567,Z1537,Z2368,Z3749⟩,⟨Z793,Z1808,(R Z2643 u116 116),Z4038⟩⟩,⟨⟨Z174,(R u85 Z1107 85),Z2032,(R u57 Z3124 57)⟩,⟨Z463,(R (R Z1313 u58 58) u154 154),Z2256,Z3505⟩,⟨(R u15 Z619 15),(R Z1575 u27 27),(R u15 Z2391 15),Z3866⟩,⟨Z897,(R (R Z1843 u44 44) u164 164),(R (R (R Z2774 u50 50) u53 53) u62 62),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u37 Z1908 37),Z2850⟩,⟨(R Z296 u69 69),(R u85 Z1171 85),(R u57 Z2080 57),(R u128 (R u126 Z3291 126) 128)⟩,⟨Z492,(R Z1445 u91 91),(R u37 Z2285 37),Z3613⟩,⟨(R u15 Z725 15),(R (R Z1735 u33 33) u50 50),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3928⟩⟩,⟨⟨(R u1 Z103 1),Z1023,(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨Z372,Z1203,Z2161,Z3317⟩,⟨Z516,Z1503,Z2344,Z3670⟩,⟨(R u15 Z781 15),Z1775,Z2594,Z3960⟩⟩,⟨⟨Z152,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z421 1),(R u121 Z1268 121),Z2217,Z3388⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u126 Z1542 126),Z2373,Z3773⟩,⟨Z797,(R Z1813 u97 97),Z2652,Z4049⟩⟩,⟨⟨Z178,(R u21 Z1130 21),Z2042,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z470,(R Z1336 u122 122),Z2260,Z3521⟩,⟨(R Z643 u5 5),Z1609,(R u15 Z2398 15),Z3872⟩,⟨Z920,(R Z1865 u116 116),(R u126 (R u114 Z2796 114) 126),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z926,(R Z1870 u116 116),Z2813⟩,⟨Z183,(R u21 Z1141 21),Z2049,(R u128 (R u126 Z3188 126) 128)⟩,⟨Z475,Z1431,Z2265,Z3546⟩,⟨Z677,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2409,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u37 Z1914 37),Z2859⟩,⟨Z332,Z1190,(R u121 Z2102 121),(R u128 Z3297 128)⟩,⟨Z499,(R u21 Z1456 21),(R u101 Z2310 101),Z3641⟩,⟨(R u15 Z735 15),Z1753,Z2483,Z3937⟩⟩,⟨⟨(R u65 Z118 65),(R Z1037 u116 116),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z379 u136 136),Z1219,(R Z2169 u122 122),Z3323⟩,⟨(R u15 Z530 15),Z1517,(R u126 Z2358 126),Z3696⟩,⟨(R u15 Z786 15),(R Z1791 u33 33),(R (R Z2615 u59 59) u179 179),Z4024⟩⟩,⟨⟨Z159,(R u21 Z1081 21),Z2023,(R u121 Z3039 121)⟩,⟨(R u65 Z446 65),Z1293,Z2222,Z3471⟩,⟨Z606,(R u15 Z1556 15),Z2383,Z3817⟩,⟨Z817,Z1821,Z2657,(R (R Z4056 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4117,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨Z187,(R u85 Z1156 85),Z2056,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z479,Z1435,Z2270,Z3560⟩,⟨Z689,(R u128 Z1645 128),Z2425,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4166,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1935 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z354,Z1195,Z2117,(R u128 (R u126 Z3302 126) 128)⟩,⟨Z503,(R u21 Z1464 21),Z2325,Z3649⟩,⟨(R (R u15 Z745 15) u143 143),(R u114 Z1758 114),(R u114 Z2573 114),Z3946⟩⟩,⟨⟨(R u65 Z129 65),(R Z1041 u116 116),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨Z403,Z1226,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R (R Z564 u79 79) u91 91),(R u126 Z1530 126),(R u126 Z2365 126),Z3745⟩,⟨Z790,Z1799,Z2636,Z4033⟩⟩,⟨⟨Z163,(R u85 Z1103 85),Z2029,Z3105⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,Z3498⟩,⟨Z615,(R u15 Z1563 15),Z2388,Z3824⟩,⟨Z822,Z1831,Z2667,(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z962 u17 17) u27 27),Z1905,Z2838⟩,⟨Z284,(R u85 Z1167 85),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1440,(R u37 Z2278 37),Z3603⟩,⟨Z720,Z1723,Z2439,Z3923⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1015 u28 28) u148 148),Z1957,Z2901⟩,⟨Z364,Z1200,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z507,(R u85 Z1493 85),Z2336,Z3665⟩,⟨(R u15 Z778 15),Z1771,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3954⟩⟩,⟨⟨Z149,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),Z2198,Z3359⟩,⟨Z570,Z1538,Z2370,Z3756⟩,⟨Z794,Z1809,(R Z2644 u116 116),Z4041⟩⟩,⟨⟨Z175,(R u85 Z1109 85),Z2033,(R (R Z3129 u53 53) u62 62)⟩,⟨Z465,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2257,Z3506⟩,⟨(R u15 Z621 15),(R (R Z1605 u79 79) u91 91),(R u15 Z2392 15),Z3868⟩,⟨Z900,(R (R Z1844 u44 44) u164 164),(R (R (R Z2778 u50 50) u53 53) u62 62),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,(R u37 Z1910 37),Z2851⟩,⟨(R Z298 u69 69),Z1182,(R Z2086 u33 33),(R u128 (R u126 Z3292 126) 128)⟩,⟨Z495,Z1447,(R u37 Z2287 37),Z3632⟩,⟨(R u15 Z729 15),(R (R Z1737 u33 33) u50 50),(R (R Z2457 u44 44) u176 176),Z3930⟩⟩,⟨⟨(R u1 Z104 1),Z1026,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨Z373,Z1205,(R Z2164 u122 122),Z3318⟩,⟨(R u15 Z517 15),Z1506,Z2347,Z3689⟩,⟨(R u15 Z782 15),Z1782,Z2600,Z4017⟩⟩,⟨⟨Z155,Z1076,Z2016,(R u121 Z3027 121)⟩,⟨(R Z429 u137 137),(R u121 Z1271 121),Z2218,Z3412⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u126 Z1544 126),(R u126 Z2374 126),Z3774⟩,⟨Z803,(R Z1814 u97 97),Z2653,(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨Z179,(R u21 Z1131 21),Z2043,(R u121 Z3143 121)⟩,⟨Z471,(R Z1337 u122 122),Z2261,Z3522⟩,⟨Z650,Z1614,Z2399,Z3895⟩,⟨(R u114 Z922 114),Z1866,(R u126 (R u114 Z2797 114) 126),Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
