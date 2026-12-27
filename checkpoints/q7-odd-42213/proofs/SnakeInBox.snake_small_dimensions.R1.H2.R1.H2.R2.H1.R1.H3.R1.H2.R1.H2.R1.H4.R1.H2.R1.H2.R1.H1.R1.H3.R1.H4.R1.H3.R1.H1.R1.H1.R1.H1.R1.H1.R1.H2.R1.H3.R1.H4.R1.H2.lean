import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2744487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 15906349229) (lf 15101206729) (lf 68727664902236)) (node (lf 112710479093893) (lf 34638307680279) (lf 53332555767885) (lf 3342661)) (node (lf 963870385950048390) (lf 69823216705591) (lf 8634112179769926238370) (lf 12080021534)) (node (lf 8412490009117514285188) (lf 360328107062231048) (lf 140203773452463) (lf 126455917625396))) (node (node (lf 873787397950718084) (lf 11745419407) (lf 8043744303020015894674) (lf 69826371108926)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 139103322218701) (lf 3244397)) (node (lf 1286173) (lf 581699) (lf 495452590436827174) (lf 12080021539)) (node (lf 127005338427527) (lf 1695939) (lf 1007667) (lf 139650191573046))) (node (node (lf 1105927) (lf 11879653521) (lf 51682885648454) (lf 3252619)) (node (lf 10182981046450943836164) (lf 16845856923) (lf 69825498701903) (lf 100065222246416)) (node (lf 253969) (lf 112713432342661) (lf 1925227) (lf 15302156388)) (node (lf 97318121808009) (lf 15906611405) (lf 1859795) (lf 16913031292))) (node (node (lf 11342520455) (lf 29140480991253) (lf 6376104027) (lf 3227941)) (node (lf 117110136283269) (lf 103915996946589) (lf 140202699579599) (lf 100066027552796)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 16980484269) (lf 117659019165736)) (node (lf 1925307) (lf 16040845519) (lf 16577650871) (lf 14227955796)))) (node (node (node (node (lf 286727) (lf 138553766936676) (lf 286727) (lf 286727)) (lf 4228259887) (lf 1728595) (lf 141304224653533)) (node (lf 95667176464518) (lf 30239925518358) (lf 68725987057693) (lf 3195211)) (node (lf 12349259924) (lf 69823216607263) (lf 59930162274341) (lf 13422362654)) (node (lf 30239321546759) (lf 936859236700815496) (lf 16040960177) (lf 139650057355316))) (node (node (lf 4630683653) (lf 16040452239) (lf 50583239802900) (lf 9445881521099733975230)) (node (lf 14161207443) (lf 12416622761) (lf 121510330736797) (lf 3244399)) (node (lf 846763051944411276) (lf 1630403) (lf 1071983720075411622) (lf 1597475)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 2023669) (lf 14228676692))) (node (node (lf 9597689991) (lf 3959857203) (lf 423386199232135190) (lf 3326211)) (node (lf 99516339626131) (lf 8389107771) (lf 69825364451359) (lf 116557896908816)) (node (lf 6509797393) (lf 125908377247941) (lf 1007723) (lf 1335403)) (node (lf 828755251310133384) (lf 5436465223) (lf 16980549861) (lf 117661166649416))) (node (node (lf 110510650499205) (lf 29140413874196) (lf 14832853147) (lf 3309863)) (node (lf 47830836371463) (lf 851282596235411612) (lf 1843297) (lf 116558702215196)) (node (lf 55528894341157) (lf 127008023060679) (lf 9298226494919463764140) (lf 11275165736)) (node (lf 4094042157) (lf 1712209) (lf 8389615675) (lf 123159664394326)))) (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 6107619411) (lf 9445872513900345000124)) (node (lf 936828446616682632) (lf 101717107859607) (lf 139103322218715) (lf 3211615)) (node (lf 10404224882845128286226) (lf 105015844192430) (lf 1062975421309026468) (lf 15301640222)) (node (lf 88859811084653856798556166) (lf 114362699776136) (lf 140753462198480) (lf 116560447045686))) (node (node (lf 11074084997) (lf 3288703017) (lf 121510330671253) (lf 17249067261)) (node (lf 1220629) (lf 4501284810151336230938) (lf 8265136760400524181660) (lf 3187075)) (node (lf 8117414155484147122316) (lf 46734412161093) (lf 843877) (lf 13423108168)) (node (lf 3288670245) (lf 7315497029) (lf 2007219) (lf 15033983072))) (node (node (lf 10134610055) (lf 12282405043) (lf 122609976533143) (lf 3326229)) (node (lf 12147990677) (lf 8389107765) (lf 69825364353055) (lf 126453501706256)) (node (lf 303139) (lf 7822338331541218279556) (lf 2056427) (lf 17046683683)) (node (lf 1433773) (lf 7449731143) (lf 16443547829) (lf 13422649416))) (node (node (lf 11342585993) (lf 103915996881045) (lf 14698569883) (lf 3260715)) (node (lf 10256777031044682629126) (lf 4228341815) (lf 1153045214564942032) (lf 126454307012636)) (node (lf 95119098552453) (lf 118211393151111) (lf 13503516619794991923246) (lf 100067638165556)) (node (lf 7315365933) (lf 15101206735) (lf 16980599003) (lf 15772336214)))) (node (node (node (node (lf 1335431) (lf 17046683755) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 14295916691) (lf 2089087)) (node (lf 1543675923) (lf 9076653869361651925158) (lf 139103053766813) (lf 3342691)) (node (lf 102265051635858) (lf 499761) (lf 1892455) (lf 16912449566)) (node (lf 100616656707719) (lf 1695949) (lf 140753461969072) (lf 126456051843126))) (node (node (lf 11074183301) (lf 11879702673) (lf 1098995421161226388) (lf 3162371)) (node (lf 46731190509573) (lf 16845873339) (lf 69825498701915) (lf 9663963152)) (node (lf 4228112407) (lf 55531042021381) (lf 827465) (lf 14362632278)) (node (lf 92919941079177) (lf 15906513101) (lf 2023603) (lf 15436636262))) (node (node (lf 13355901063) (lf 12282388627) (lf 1108003719927611542) (lf 3293463)) (node (lf 14295670933) (lf 68723570810909) (lf 123710025162959) (lf 10469269532)) (node (lf 1351843) (lf 47834058006599) (lf 16980484325) (lf 11274838056)) (node (lf 1433763) (lf 16040730831) (lf 17114783959) (lf 117661971955796))) (node (node (lf 7379454313395251101828) (lf 9002839869819446395028) (lf 53332555817045) (lf 3350935)) (node (lf 14429642887) (lf 8523341879) (lf 140752589668560) (lf 139648446742556)) (node (lf 125905424130181) (lf 8486466154191170060422) (lf 17114718415) (lf 116560312827956)) (node (lf 12684992677) (lf 14027432137) (lf 16846119099) (lf 126458870415456))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 15906218125) (lf 123709085524113) (lf 68727664902204)) (node (lf 112711552966797) (lf 30239992635415) (lf 68725987057749) (lf 3227975)) (node (lf 10134659209) (lf 69823216705567) (lf 1876069) (lf 12214255646)) (node (lf 8412526040113556504708) (lf 114912455614661) (lf 9372022478413690945710) (lf 12080472116))) (node (node (lf 1409359877) (lf 16040452263) (lf 1744981) (lf 141304358756543)) (node (lf 14161191059) (lf 101717107974313) (lf 123709890863261) (lf 3309933)) (node (lf 4093878293) (lf 680003) (lf 131407143297191) (lf 12080930868)) (node (lf 127005875298439) (lf 1794255) (lf 811059) (lf 13422362691))) (node (node (lf 2617434119) (lf 797232803100295312) (lf 51682885648406) (lf 3260675)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 69825498701855) (lf 9664225296)) (node (lf 6509813777) (lf 125908377215173) (lf 893035) (lf 15435874339)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 1859763) (lf 17046683715))) (node (node (lf 13490004103) (lf 33538661720085) (lf 4501428942933745877018) (lf 3309861)) (node (lf 1237015) (lf 139100905971885) (lf 1008928926708973774) (lf 10469531676)) (node (lf 29140078370853) (lf 118211393167559) (lf 15906480301) (lf 123156577386536)) (node (lf 1053944579064430754) (lf 14966972559) (lf 2056315) (lf 15772319828)))) (node (node (node (node (lf 286739) (lf 139653278580836) (lf 286739) (lf 286739)) (lf 7449485359) (lf 5839167571) (lf 139104127525053)) (node (lf 113261375774854) (lf 34088551759894) (lf 68725718556749) (lf 3244363)) (node (lf 101165137297544) (lf 96114251522628260181950494) (lf 486444291670442020) (lf 14227767326)) (node (lf 56628540153895) (lf 936859236700815496) (lf 17248936145) (lf 12214362166))) (node (node (lf 4630814725) (lf 1450033) (lf 46734747664404) (lf 9445881521099197104318)) (node (lf 12013756563) (lf 101717040857256) (lf 139103053717661) (lf 3285391)) (node (lf 990878240020267148) (lf 1728707) (lf 1108012517094375590) (lf 1335363)) (node (lf 1384489) (lf 5436448837) (lf 2056437) (lf 14362001475))) (node (node (lf 10134560903) (lf 3557187603) (lf 122609976631495) (lf 3350935)) (node (lf 117108525670547) (lf 68723570860085) (lf 69825364418639) (lf 117657408552976)) (node (lf 794653) (lf 117111747289221) (lf 1941739) (lf 1925283)) (node (lf 828759099802173576) (lf 6376005711) (lf 16980549845) (lf 123158724870216))) (node (node (lf 11342520453) (lf 32988905898004) (lf 14967070931) (lf 3162411)) (node (lf 47832447049751) (lf 1135011022429913260) (lf 6510338141) (lf 117658213859356)) (node (lf 55528894275589) (lf 118210990497927) (lf 1957999) (lf 15771959336)) (node (lf 7315267629) (lf 123709085573321) (lf 8523833435) (lf 125358687682646)))) (node (node (node (node (lf 1335429) (lf 139653412798566) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 5839151123) (lf 9445872513899808129212)) (node (lf 936845489248256140) (lf 135802102669479) (lf 123709890977949) (lf 3318163)) (node (lf 102814874558611) (lf 139650796044462) (lf 1099004218327990436) (lf 15435874334)) (node (lf 100617059377319) (lf 745549) (lf 140753462198448) (lf 117659958689846))) (node (node (lf 13221568645) (lf 3288670225) (lf 1098999269653364932) (lf 141304359002337)) (node (lf 29139004465171) (lf 12819341499) (lf 9298154428528259072156) (lf 3219847)) (node (lf 990895282651824268) (lf 55531042054213) (lf 6913040425) (lf 14227767331)) (node (lf 216195324652584968) (lf 7315628109) (lf 2056439) (lf 15301640259))) (node (node (lf 11208351879) (lf 12550840499) (lf 1108007568553951430) (lf 3162391)) (node (lf 14295474325) (lf 8389107757) (lf 105784551419033653416149022) (lf 15771762704)) (node (lf 319523) (lf 8412634141899923931268) (lf 1941613) (lf 17046986878)) (node (lf 1417379) (lf 7449862223) (lf 16443416757) (lf 15772221512))) (node (node (lf 13490069641) (lf 6936804533563976614036) (lf 16846119067) (lf 3309867)) (node (lf 12282159251) (lf 8523341883) (lf 123709958095056) (lf 10469859356)) (node (lf 125905692598437) (lf 127008023044231) (lf 17114718439) (lf 12080144436)) (node (lf 11879686309) (lf 123709085573265) (lf 16980598971) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 17047576702) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 14698602707) (lf 69827176546398)) (node (lf 3422740499) (lf 9076653869361651925142) (lf 123709890928845) (lf 3228009)) (node (lf 119857237680274) (lf 4161241136) (lf 7449927751) (lf 17046683678)) (node (lf 127005875314855) (lf 1679555) (lf 140753327751344) (lf 12214689846))) (node (node (lf 13221666949) (lf 97318390276241) (lf 9003002017000365523092) (lf 3187075)) (node (lf 46732801187861) (lf 12819325083) (lf 53332690001999) (lf 10939924496)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 827433) (lf 15033172003)) (node (lf 101716705222823) (lf 14832738501) (lf 2056419) (lf 1925187))) (node (node (lf 13356032135) (lf 12550824083) (lf 1108007568553853078) (lf 3326231)) (node (lf 99516339626117) (lf 103916399665309) (lf 140202833862871) (lf 10940022812)) (node (lf 1368227) (lf 56630687899719) (lf 15906676941) (lf 13087604776)) (node (lf 1532079) (lf 14966972615) (lf 17114783927) (lf 123159530176596))) (node (node (lf 86321394720901) (lf 9002857884217955877012) (lf 68725987057755) (lf 3178821)) (node (lf 14429905047) (lf 4228243487) (lf 140752589652176) (lf 286750)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 17114718383) (lf 117659824472116)) (node (lf 11611185293) (lf 114912724066449) (lf 9372081034554964132026) (lf 15033262176))))) (node (node (node (node (node (lf 286725) (lf 15301697636) (lf 286725) (lf 286725)) (lf 1433647) (lf 14027399313) (lf 68727664771132)) (node (lf 918828891648401540) (lf 34088551858214) (lf 53332555767837) (lf 3293511)) (node (lf 101165137297544) (lf 69823216672815) (lf 7315693637) (lf 548894)) (node (lf 1368103) (lf 110514274869385) (lf 17248936173) (lf 15772057652))) (node (node (lf 4630585349) (lf 12819226767) (lf 51132995510293) (lf 9445881521099734106334)) (node (lf 10403111059) (lf 12416639157) (lf 139103322218653) (lf 3342701)) (node (lf 6241361941) (lf 811075) (lf 1108016365720846534) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 1925327) (lf 679987) (lf 13423370312))) (node (node (lf 4764917767) (lf 1466419) (lf 47834259308566) (lf 3293443)) (node (lf 12147925139) (lf 1548349) (lf 69825364451415) (lf 13087408144)) (node (lf 794655) (lf 117111478853765) (lf 909419) (lf 15436374118)) (node (lf 828759099802173604) (lf 8707854109071898083468) (lf 1728691) (lf 17047249022))) (node (node (lf 110512261111943) (lf 32988906012708) (lf 14967087323) (lf 3211559)) (node (lf 30238650327059) (lf 139100905971869) (lf 1144037465621479630) (lf 13087506460)) (node (lf 29139809902597) (lf 127007486189767) (lf 139104127590605) (lf 125355600674856)) (node (lf 1417261) (lf 16040714383) (lf 8523849851) (lf 138552693194836)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 6107603027) (lf 9445872513900345131228)) (node (lf 114910844559501) (lf 101717107957927) (lf 68725718556701) (lf 3293515)) (node (lf 12349259912) (lf 140200551866551) (lf 1099008066820260036) (lf 14362001438)) (node (lf 56628540203047) (lf 110514207752328) (lf 17248919761) (lf 13087719478))) (node (node (lf 9463472261) (lf 3288719401) (lf 414377900465750036) (lf 9445881518900173848766)) (node (lf 14161240211) (lf 4228358203) (lf 139103053652125) (lf 3342703)) (node (lf 990895282651873428) (lf 1859779) (lf 1108016365720617126) (lf 1597603)) (node (lf 26940786663461) (lf 7315529805) (lf 2007267) (lf 14362894422))) (node (node (lf 11208302727) (lf 3959873587) (lf 118211661586583) (lf 3178773)) (node (lf 117110136283283) (lf 4094074925) (lf 52232641437727) (lf 123154966773776)) (node (lf 794641) (lf 125907840311429) (lf 1958123) (lf 16912449571)) (node (lf 828759099802157192) (lf 7449747535) (lf 16980549813) (lf 125357748158536))) (node (node (lf 13490004101) (lf 103916265447589) (lf 16846151899) (lf 3195179)) (node (lf 47832446984199) (lf 1135011022429847708) (lf 53332622934096) (lf 123155772080156)) (node (lf 88255274378863047984037892) (lf 127007083520135) (lf 69826438291535) (lf 138549740404776)) (node (lf 4094009381) (lf 14027448521) (lf 8523833403) (lf 126458199326806)))) (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 14430150867) (lf 9335178535360133824700)) (node (lf 936845489248256136) (lf 105015642742935) (lf 139103053766869) (lf 3228003)) (node (lf 120407060603027) (lf 4228358193) (lf 9003074083391570215076) (lf 876574)) (node (lf 96218610196615) (lf 876635) (lf 130857723101360) (lf 123157516910646))) (node (node (lf 11074117765) (lf 97318524493969) (lf 990909030104334484) (lf 17249067233)) (node (lf 46732801122323) (lf 12685107379) (lf 1826911) (lf 85771570872336)) (node (lf 2080595991) (lf 46734143692805) (lf 843849) (lf 14228414548)) (node (lf 97318121824421) (lf 14027432133) (lf 2023651) (lf 15302418532))) (node (node (lf 13355835527) (lf 12148170899) (lf 999917328870719638) (lf 3211543)) (node (lf 12147925125) (lf 8389107741) (lf 123710025195735) (lf 139647641436176)) (node (lf 417827) (lf 8412670172895966150788) (lf 68726792429645) (lf 98967321215016)) (node (lf 1532077) (lf 14027448519) (lf 1135041811574325428) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 9002857885867424759972) (lf 9224371956933029675162) (lf 3326251)) (node (lf 14429642899) (lf 4228309039) (lf 140752589668572) (lf 15771861020)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 16040911055) (lf 13087703092)) (node (lf 12685025453) (lf 14027448465) (lf 17114816731) (lf 139652339056726)))) (node (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 14430134419) (lf 69827176546366)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 139103322218709) (lf 3342697)) (node (lf 981886983818403986) (lf 1597507) (lf 6912794663) (lf 11274616867)) (node (lf 127004935774343) (lf 1794253) (lf 1007715) (lf 15772074038))) (node (node (lf 13221798021) (lf 11879686313) (lf 1098999269653250196) (lf 3195139)) (node (lf 46732801122309) (lf 16845889723) (lf 69825498701911) (lf 92368640737296)) (node (lf 253981) (lf 117111747322053) (lf 598057) (lf 15033720928)) (node (lf 97318121824393) (lf 15906480325) (lf 2056403) (lf 1925315))) (node (node (lf 1122313) (lf 1482805) (lf 9076798001593970114710) (lf 3293467)) (node (lf 117108525670533) (lf 139100906021045) (lf 140202833862863) (lf 92369446043676)) (node (lf 1466531) (lf 47833655336967) (lf 15906676909) (lf 109962437656616)) (node (lf 1925295) (lf 16040714439) (lf 16577781975) (lf 125358553464916))) (node (node (lf 95118293082253) (lf 9002857885867424645268) (lf 68725718605909) (lf 3227973)) (node (lf 118209782145171) (lf 8523341871) (lf 106993846205060452603936802) (lf 1335326)) (node (lf 125906229436549) (lf 1646665) (lf 16040714415) (lf 123157382692916)) (node (lf 15906218149) (lf 15101206733) (lf 2072701) (lf 15772418144))))) (node (node (node (node (node (lf 155655) (lf 15772450916) (lf 155655) (lf 155655)) (lf 3288719399) (lf 15101206673) (lf 68726725247036)) (node (lf 96216999387271) (lf 34088551858198) (lf 68725987057741) (lf 3342663)) (node (lf 10067542152) (lf 69823216672799) (lf 6778560549) (lf 1597470)) (node (lf 30239724216359) (lf 114362699792580) (lf 16040960209) (lf 138550545711156))) (node (node (lf 2483200005) (lf 16040583343) (lf 50583239802948) (lf 9445881521099734106302)) (node (lf 12013723795) (lf 12416639145) (lf 139103053717709) (lf 3211631)) (node (lf 103914386186381) (lf 1614019) (lf 1108016365720846502) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 1794243) (lf 67076786634802) (lf 14227767363))) (node (node (lf 4765048839) (lf 3691421747) (lf 51682885550102) (lf 3318163)) (node (lf 14295408787) (lf 4094124085) (lf 52232909938719) (lf 109960827043856)) (node (lf 237585) (lf 125907571875973) (lf 876643) (lf 1925155)) (node (lf 792726454291169416) (lf 1695823) (lf 9224480056518695862450) (lf 116561655005256))) (node (node (lf 9731907717) (lf 32988906012692) (lf 16846135515) (lf 3227943)) (node (lf 47832446984211) (lf 139100905906333) (lf 1144036915530088654) (lf 109961632350236)) (node (lf 55528894308389) (lf 113812943986823) (lf 139104127590573) (lf 126455112319016)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 8389615707) (lf 139652204838996)))) (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 3154436111) (lf 5704933395) (lf 9445872513900345131196)) (node (lf 792713258540826760) (lf 105015777091751) (lf 123709890978005) (lf 3342667)) (node (lf 12349243528) (lf 140200551833775) (lf 1099008066820260004) (lf 15033171998)) (node (lf 56628540137479) (lf 114362699792520) (lf 17248690353) (lf 109963377180726))) (node (node (lf 10000343173) (lf 3288719377) (lf 50583239688212) (lf 9408965512754617893054)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 9298167940976811344076) (lf 3252619)) (node (lf 990895282651873420) (lf 1613893) (lf 9076870067985174806694) (lf 13422362659)) (node (lf 3288670247) (lf 6241755205) (lf 2007251) (lf 15033172035))) (node (node (lf 13355786375) (lf 3691405331) (lf 135804653068487) (lf 3293461)) (node (lf 10537312389) (lf 4094074909) (lf 69825364418591) (lf 125353990062096)) (node (lf 1335331) (lf 125908377182341) (lf 1925347) (lf 16912769148)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 16443547861) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 101716973625493) (lf 14967070875) (lf 3244331)) (node (lf 10256632915856606773254) (lf 1564735) (lf 141302345490653) (lf 125354795368476)) (node (lf 99517413531813) (lf 127008023109831) (lf 69826438291503) (lf 139649252048936)) (node (lf 7315234853) (lf 114912858284177) (lf 17114833147) (lf 14362173526)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 4058562945784431820814) (lf 14698586323) (lf 9445872510601273245884)) (node (lf 936845489248239752) (lf 7010591510958326464662) (lf 121510733455517) (lf 3309923)) (node (lf 120409073885339) (lf 516157) (lf 1099008066820014244) (lf 1925150)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 125356540198966))) (node (node (lf 13221601413) (lf 11879702697) (lf 1098999269653364884) (lf 17249050849)) (node (lf 29139004465157) (lf 12685107355) (lf 53332690034775) (lf 9663922192)) (node (lf 4228112411) (lf 55531042086981) (lf 843817) (lf 14362001443)) (node (lf 101716168335525) (lf 14832771277) (lf 2023635) (lf 15435874371))) (node (node (lf 11208417415) (lf 12550856883) (lf 1108007568553951382) (lf 3277079)) (node (lf 14295408773) (lf 68723570810925) (lf 140202833862875) (lf 10469228572)) (node (lf 811043) (lf 1630279) (lf 13429720636300764741676) (lf 100066832859176)) (node (lf 1925293) (lf 14966989007) (lf 17114783975) (lf 139651399532616))) (node (node (lf 13490266249) (lf 9002857885867424759956) (lf 1810525) (lf 3277119)) (node (lf 12282159239) (lf 4228309023) (lf 1153045214564942032) (lf 138548935098396)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 16040911023) (lf 109963242962996)) (node (lf 15906250925) (lf 123709085556937) (lf 17114816699) (lf 125359358771296)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 14698569875) (lf 69827176415294)) (node (lf 10403094675) (lf 9076653869361651826838) (lf 123709890928797) (lf 3178861)) (node (lf 119859250946194) (lf 565315) (lf 61029808136231) (lf 11275624488)) (node (lf 127005875364007) (lf 1925325) (lf 1007699) (lf 138550679928886))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 1761367) (lf 3227907)) (node (lf 10182836931262867980292) (lf 12550824091) (lf 53332690001951) (lf 98965710602256)) (node (lf 6509813789) (lf 125907840344261) (lf 1621351947657871400) (lf 15301640227)) (node (lf 101716705222821) (lf 13758931085) (lf 2056371) (lf 16912449603))) (node (node (lf 9731907719) (lf 33538661834773) (lf 1794139) (lf 3178789)) (node (lf 117110136348821) (lf 139100906021021) (lf 140202699612375) (lf 98966515908636)) (node (lf 1859747) (lf 56630687948871) (lf 16980484301) (lf 116559507521576)) (node (lf 1532067) (lf 13893165199) (lf 16577781943) (lf 126458065109076))) (node (node (lf 112710479126669) (lf 1499191) (lf 68725718605853) (lf 3293509)) (node (lf 118209782145159) (lf 8523341855) (lf 15504023779) (lf 11274616862)) (node (lf 6641602578041397330052) (lf 4899528773) (lf 140203773452495) (lf 125356405981236)) (node (lf 12684992653) (lf 123709085556881) (lf 68727732019293) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110240fc35b0881 0xa7a1afc35f0976 0x9f214bc2970b72 0xa6a139c2730b62) (w 0x179430f427d84a2 0x110a410c307053f 0x167c30f48238816 0x209e1df8084904b)) (q (w 0x184e30b85ab0c25 0x185e2ec84e108a5 0xa82414c4c31041 0x78c18786270446) (w 0x20ae30982df05ce 0x144628885ad0a2d 0x145e2dc85c30a4d 0x20b62db85bd0c49))) (q (q (w 0x10dc2ac803b06a5 0x172c2f8860d0866 0xadc08f482f882e 0xa1a418c12b0266) (w 0x20d630f88338b42 0x10d241bc5a50885 0x10da21ac43d0b5e 0x91c143443d8b7a)) (q (w 0x183241dc0eb1073 0x10a241ec5cb0bde 0x176422b483f8816 0x210e2f286049083) (w 0x102c07584cf0885 0x11542db845a908b 0x116e26c836308ab 0x384423c3450871)))) (q (q (q (w 0x87c14781a89093 0x1e1c2ac877e9097 0x1f942ac87dc909b 0x214606c8436909f) (w 0x13c2344c6b30d11 0x17bc30848538802 0x215e2ac850c90ab 0x116242cc3690a55)) (q (w 0x167c30d485b86d2 0x217e19e843290bb 0x2142430c5ef0c1d 0x201c0f148518ba6) (w 0x218e0ac816f02ee 0x187a432c36b08a9 0x18cc42a486785f2 0x21a629887f690ab))) (q (q (w 0x1ba2435c65501dd 0x9da436c6df01b2 0x83c142486f8b72 0xcf421a420f8426) (w 0x21c620084fa8427 0x184a439c24704d1 0x191c32c48758ab2 0x1e2406c87e68c8f)) (q (w 0x19cc349868c8cb3 0x78a43bc1cf072e 0x95413b48798af6 0x21f61b5802090f7) (w 0xa6a43fc16f04e5 0x192c33a488185de 0x105421b4675839e 0x22162ed829a9107))))) (q (q (q (q (w 0x1842443c8250881 0x78a444c2e50b9a 0x34c3bc488b8be6 0x10da436c86d01a2) (w 0x1dc2446c4ab0b96 0x1d5a447c755054e 0x223e44782a9054a 0x224636e82a70dc1)) (q (w 0x224e1c683b5071d 0x78a32dc64b0cb5 0xa9c3cd489583e6 0x157c30948978ed2) (w 0x32c21a4899895a 0x8244dc33d0952 0xb9413b489d84b2 0x228618681e2913f))) (q (q (w 0x72243ec32910f9 0x10aa451c15902b6 0x135443248a58816 0x229e2f5861e90cb) (w 0xa72454c5590b21 0x13c2455c5b70b8a 0x176c14e48ad8942 0x22c62d2842a915f)) (q (w 0x72a339c673039d 0xf742c148b3833a 0xdb444e829c916b 0xea244ec19b0bbe) (w 0x13ec1ed84650776 0x16c430648b789f2 0x45423a482b9056 0x8f42cd48b9883e)))) (q (q (q (w 0x209422148bb8ac2 0x1bf43838020917b 0x22fe07c80f50e0f 0x178414e48c18e1a) (w 0x56c0ae87271187 0x9442e6889e918b 0x3dc0798020913f 0x1f22463c7c50f42)) (q (w 0x171a464c36f06ca 0x12a410948cb88ce 0x233e0a586ea919b 0x2346375813d0e19) (w 0x1c32469c073020d 0xbe414248d5828a 0x2366067810e91af 0x144a46dc2f70e15))) (q (q (w 0x17e42e348dd8686 0xe5c34486a691bf 0x17bc31246a78ae2 0x238e357863e91c3) (w 0x239616e82e303c5 0xe5c00688e30d15 0x239e123826491c7 0x1102474c6af0d15)) (q (w 0x159428648eb897a 0x23be123828491db 0x23c616f82e703c5 0x1922479c2210115) (w 0x95405746498c96 0x23d612b85c68c97 0x143247bc41b0bf2 0x21ea47cc427065e)))))) (q (q (q (q (q (w 0x95c0f1487b8192 0x23f62f2860091f7 0x171a47fc2f911dd 0x2ec21449018be2) (w 0x99a482c4851207 0x102c220490785a2 0xf542b183a89213 0x242e19485990b26)) (q (w 0x24362cc81f70b21 0x692487c5910ad2 0x78a488c2190376 0xccc21349138bee) (w 0x190431f800c922b 0x190620d88de8c7f 0x1e3a48bc6750d59 0x180248cc7970666))) (q (q (w 0x23ec14d491b8762 0x9d248ec15b033e 0x65c0f1491f84a2 0xce419a87cc9243) (w 0x24962a986009247 0x1802337c66f039d 0x24a621489278b3e 0x78a345c68b072d)) (q (w 0x1812495c2e105b6 0x24be213892d8b3e 0x9da498c4c30dfd 0x159c287493383f2) (w 0x24de2d0861e926b 0x1204213493991ae 0x18ec31c800c9277 0x18ee17b87188c73)))) (q (q (q (w 0x244a49ec0e3088d 0xcbc21349138aa2 0x250617f870c927f 0xa2a4a1c2ff0e01) (w 0x17bc313494585ee 0x24460ad8910928f 0x245a4a4c40b11d5 0x187c10a857105e6)) (q (w 0x51438d49178c36 0x253612382889297 0x11124a7c34f0a25 0xb4430149518b4a) (w 0x255603e809292a7 0x255e13385a10c09 0x10d24acc23f0125 0x4f4380495b869e))) (q (q (w 0x257e16a860692bb 0x1c624b0c14b0dbd 0x19c0484963828a 0x259e0a286fe92cb) (w 0x1c0a4b4c1450e11 0x1c404a496b828a 0x25be255843692db 0x23ba4b8c0bb04cd)) (q (w 0xbfc30f497385ee 0x25de20a845692eb 0xafe16082bf0b8d 0x412160c0eb0e35) (w 0x25e605880e300ba 0x1a261cb86890d21 0x2592348c221011d 0xadc175496580f6))))) (q (q (q (q (w 0x25f603b810e92f7 0x1c2a4bfc59f0881 0x5143804981828a 0x25b6120896c9307) (w 0x13da4c2c5e510cd 0xdc048498788ee 0xef428740918066 0xf5427949898a26)) (q (w 0x263617b870e9317 0x263e376813d0e1d 0x25d24b9c9730e1d 0xee42c94975899e) (w 0x123441f49918b32 0x16fc0f982749327 0x10a24cac1f70c1e 0x7541894997891a))) (q (q (w 0x16040f1499983a2 0x267626c84529337 0x267e20d84d508a5 0x178407e841d08b1) (w 0x94c0c082749343 0x16c14e49a383aa 0x15bc43b49a580b2 0x13fc29349a78ada)) (q (w 0x26ae026810c9353 0x354087803104f1 0x20862678820935b 0x23124d7c3f109f1) (w 0x136427c48c581f6 0x128c27d49b187e2 0x86407b81a69367 0x26d614c829b02b6)))) (q (q (q (w 0x14ba46cc06d11b1 0x4224dbc56b06ae 0x9ca4dcc10d005e 0x67c14c49bb81a2) (w 0x26fe2b58524937b 0x270629e85370f9d 0x22524e1c5590c1d 0x13c29548958436)) (q (w 0x271e06c8438938b 0x27262d685c304e9 0x272e2d685c304f1 0x271a4e6c5dd0a5d) (w 0x324e7c5d3082a 0x175c29346498c92 0x274e26a845493a3 0x275627f85dd0a55))) (q (q (w 0xc4a4ebc1a30539 0xc3c45043138566 0x27660ed82ec9143 0x9e24edc48d0c0d) (w 0xa624eec5d102fa 0xc3c31389df8446 0xa724f0c5db0bde 0x278e128827d043e)) (q (w 0x26f24f2c3f10b31 0x177c13e49bd8bbe 0x9f44f1831293cf 0x24ce49982788627) (w 0x4024f4c4db1081 0x171a4f5c011001e 0x228413e49ed8572 0x27c62f1861493df))))))) (q (q (q (q (q (q (w 0xc4e128831304ed 0x23924f7c5db13dd 0xe3a4f0c25113c2 0x9fc46249f38802) (w 0x27d624e8436918b 0x27de2ad833f0a19 0x26fa4fcc4b509e9 0x2ec4cb49bf86ae)) (q (w 0x27ee27f8524932f 0x18724fec0330871 0xdb44f949ff8bca 0x280e2f289749403) (w 0x18b4314857b1225 0xe5c474867c940b 0x3ac3cf467d8676 0x16ec28a48e98e32))) (q (q (w 0x16cc3164a078c1a 0x7ec0c0462b8c56 0xdc413462d806a 0x23ce02988f2904f) (w 0x17ea316c1590c59 0x15342c145fb8aa2 0xdee194837a8b07 0x14021bbc32906ed)) (q (w 0xca41ba4501865a 0x1086195842086eb 0xd421aac32706a9 0xc9c1a94351864e) (w 0x6960ad81a486a7 0x69a0d4c15b0351 0xca41bc41a782b6 0x15a62a5856886f3)))) (q (q (q (w 0x5fa0c0c1590301 0x5640c1417f82b2 0x212e0ad884a8307 0x225245ac54d1169) (w 0x150c2ab489582b2 0x6460a981908aaf 0xd8219dc31f0675 0x15142b843618642)) (q (w 0x13f62a384fc8ae3 0x22ca0b6c15102d9 0x1d4c46348b380ca 0x23762e788dc918f) (w 0x253a49ac5c91269 0x174c4e3494f8b9e 0x25160758944938f 0x2652503c5c9140d))) (q (q (w 0xc9c45b499585c6 0x24762ef891c916f 0x268a485c1d71215 0xe9c41749a383be) (w 0x2276194889c905f 0x20aa4d3c545134d 0x1914006482b8bde 0x18f631e800c8c8b)) (q (w 0x73a006c6430019 0x19b40e746438cd6 0x73e33881ce8cd7 0xe5a336c68d072d) (w 0x1a5427e43978d1e 0x1a3634c84fc8ce3 0x194a27ec69709f9 0x1ac432146538d62))))) (q (q (q (q (w 0x18f6359863c8c87 0x1982335c6b30cd5 0x1abc33346618d5e 0x1a0e35786828ccf) (w 0x19c2347c6af0d35 0x1aac00646718d5e 0x73e35581ce801b 0x1972327c6930c9d)) (q (w 0x1a4c33f465d8d26 0x1a1634986848cff 0x19b2322c6930c89 0x19e4328466d8d26) (w 0x19e63de80208ca3 0x821d0c3a10041 0xc9c010432b8656 0x1a4e3948020864f))) (q (q (w 0x8218ec31d0041 0xcb401043298652 0xe6e1cd8020865b 0x821d3c3a70041) (w 0x1ed401046958eb6 0x1a663d280208d2f 0x8234dc7a90041 0x1f1401046ab8f82)) (q (w 0x1ac63d680208d5f 0x82359c78d0041 0x1ec401047298f72 0x1dd63ba80208eb7) (w 0x82362c6c50041 0x7c1d440218dca 0x1b9639683a8803f 0xea200ac0150751)))) (q (q (q (w 0x1d2c372401b8036 0x19e63a586788753 0x1a4a280c15f0a01 0x1cac18e4693829e) (w 0xcb60af832c863b 0x13f2346c1570d19 0x55c33844fd82ae 0x1a5638f86948ce3)) (q (w 0x1a6234bc7410d2d 0x1cd434d46998e62 0x1aae3a786aa8d37 0x1ac2357c7530d5d) (w 0x1c9c35946b18e72 0x1b963a287288d67 0x1dd2394c73d0eb5 0x1aec362472d8e46))) (q (q (w 0x8636d80208d77 0xa5a362c5cd1329 0xe74417474b923a 0x1dd62ed882a8eb7) (w 0x1bda3c6c0631401 0x1f323d2c2cf05a2 0x1eb629e87a98a76 0x6023d8c3430721)) (q (w 0xd1c1c841818062 0x3cc19347b58802 0x3ac14347b981ee 0x177c29547bd85ee) (w 0xba23e2c19b0f83 0x18342cd85f3047a 0x20ae2e485590c26 0x143c129855d05d9)))))) (q (q (q (q (q (w 0x17444e5827304f2 0xff42c8482f82ee 0x137400d491d8ab6 0x804308499589ae) (w 0x7240f981829413 0x20ea0c1c19d1166 0x95413c483b860e 0x22844424a0b82ee)) (q (w 0x31c06b8694941b 0x28462b98592941f 0x238431482270621 0x131c3364a138bde) (w 0xbdc3d044c7899a 0x91c3de44cd85fe 0x1ee4194838c942b 0x9e250bc0f301ee))) (q (q (w 0x17341288a1982ea 0x1f5c29c880a9437 0x1c4429c8708943b 0x1e5c29c878e943f) (w 0x1f7429c87c69443 0xb4416a86de9447 0x22ac0cc832a944b 0x28a61f884f0944f)) (q (w 0x10641934a2b89ba 0x28be21a8851145b 0x28c63bb85390efd 0x28ce40485390fa9) (w 0x72414c830d1129 0x176c2b985170396 0x3cc3964a358336 0x66c2934a3781ee)))) (q (q (q (w 0x13fc51dc5731473 0x17b44334a3d8bb6 0x94c01c8274947f 0x18b409949a39346) (w 0x10344714a4184e6 0x22c413348e3881e 0x18440fb888a9163 0x17bc31441f78c26)) (q (w 0x94c4d182769117 0x12e625c88a69347 0x109a453c24f050d 0x17644454a4388f2) (w 0x291e2f98610948b 0x292618384c30c41 0x116425a80e31069 0x37c21b4a4b88a6))) (q (q (w 0x293e1e08610949b 0x217a528c3630c2d 0x16841424a53894e 0x295e0c4828894ab) (w 0x206c00a801b0d5d 0x1ec034809694b3 0x296e23b842880d3 0xc0c30f4a5d8c2a)) (q (w 0x152430188148607 0x2c421b4a5f8a86 0x298e2a4860094c3 0x2122532c5e90c09) (w 0x82c30e48498ba6 0xc7c2134a678412 0x29545334a698646 0x114a52ac209040e))))) (q (q (q (q (w 0x2382533c5dd06d2 0x18c45224a6b8c62 0x824103828a948b 0x298e2a18a628413) (w 0x29920f4c1e90c0d 0x15cc2cc4a6d8592 0x15242a2861a94df 0xbcc2f6861e94e3)) (q (w 0x29ce1b4852485e7 0xf41934a758ae6 0x7c00d869694ef 0x7ac0f44a79802a) (w 0x29ee2b9862e83d3 0x14b253ec41510b5 0x10ea53fc5d90ae6 0x187a540c41501be))) (q (q (w 0x56453b4a8385de 0x2a162f1862e94ef 0x2382543c4ab0dad 0x15844304a898af2) (w 0xca2545c5cd05c6 0x1ab42b84a8d803e 0x2a462b98526951f 0x2a4e11682310ce5)) (q (w 0x2a562bb819f0a4d 0x1ac254bc6311515 0x1fc400f80150036 0xc2e33b830a9533) (w 0x17841b580ff08b1 0x2a2c45086288cef 0x109a545c5ef0c62 0x17cc30a4a9b881a)))) (q (q (q (w 0x299e20a8a66953b 0x14ac292822303c5 0x18442b085bb0be6 0xda41c74a9f8c26) (w 0x10e41dd83529543 0x440668aa3886e 0x2a9e2f9860e954b 0x29da554c5770a59)) (q (w 0x541a94aab8036 0x2ab621b84390776 0x2962521c40d1485 0x188252cc81b003e) (w 0x56413a4aaf8ad6 0x17042954ab182ba 0x120c3cf445d88ba 0xd8c1b58a8c9567))) (q (q (w 0x224c1aa838c951b 0x20d617c8834956b 0x14ac29282230349 0x14062a78500956f) (w 0x2ae61c78033070d 0xe2255dc355070d 0x3fc22a4abd8096 0x107419540ff86d6)) (q (w 0x2b062f2861a957f 0x4ca561c579121d 0x129c41e4ac580fe 0x24ac13b4ac78abe) (w 0x29a43d34ac981be 0x2b361de83529597 0x155c19d867f0d45 0x10a40f880290cff)))))))) (q (q (q (q (q (q (q (w 0x2b3e0d481c68d47 0x2b4617a818d0509 0x24a569c18f0511 0x181a56ac095005a) (w 0x66c53f4ad78aa6 0x137c2294a7f86d2 0x29d62ec8a7495b3 0x123c04e80150651)) (q (w 0x16421984390936 0xf6c228837495b7 0x29408f4add80b2 0x2b86076819095bf) (w 0xdea571c0d104ed 0xf6c1bd4ae587be 0x1b406a810e95cf 0x2bae2ed894695d3))) (q (q (w 0x1102576c6370c19 0x127421a4aef896a 0x2bce2ac860c95e3 0xdda4ebc5df13ad) (w 0x116426c8af5809e 0x1344e24af788ae 0x2be62ad859a938b 0x115a57dc59f0885)) (q (w 0x19c0874afd81f6 0x3ec455845895ff 0x2c0e031832a9603 0x208a582c3db06ed) (w 0x14d43b34b0781d6 0x43a585c75d1613 0xcea586c1090096 0x143a33dc6390cf6)))) (q (q (q (w 0x1a52587c55d02f6 0x143a588c0c3019e 0x89c4ef4b1389fe 0x2c5620a845893bf) (w 0x10ca58bc057034d 0xd0c2194b19882a 0x2c76200859a9637 0xa1258fc40109f1)) (q (w 0x99a590c15302aa 0x5143824b23848e 0x2c9e2f285a6964b 0x29a2594c13d0e09) (w 0x133c2244b2b8906 0x2cb604f831c8893 0xc8422280eb0e09 0x2c943d74b2f8646))) (q (q (w 0x2ca659486e29663 0x10d2596c0d71659 0x10da599c0dd068a 0x1e8a59ac4570b52) (w 0x10da59bc7b30686 0x2ce62348471165a 0x13da59dc1410e09 0x1b0c31b8b3d880e)) (q (w 0x1efc234846f1676 0x1b0a59fcb250f5e 0x11bc2798b3b080e 0xbdc41c4b4188d2) (w 0x115c07187051687 0x2ce442885a90ee6 0x2ce6234846f08e2 0x2ce45a2cb2f0f55))))) (q (q (q (q (w 0x2d043d78b2b0f4e 0x1492595c78b167e 0x175c2bf8b3986ca 0xaa40bb8272967f) (w 0x175c2b986249683 0xc7426c801e968f 0x10041a2833d09e6 0x14e43d14b498f76)) (q (w 0x173c3d98b491697 0x10545968437086a 0x136c14f87c2965b 0x14d43db4b49896a) (w 0x2d3e3d185dd169b 0x20c24c5c4d91315 0x46c00a8b518102 0x1eca5a9c7bb063a))) (q (q (w 0x178c29c85c709fe 0x2ac22b84b50c3e 0x262c1bb8b53014a 0x2d4a055c7a31496) (w 0x27a422980a51316 0x14e43d94b5589b6 0x115c5a487bf0b92 0x2ac4c58b53014a)) (q (w 0x1e8c5aa87c31496 0x2ae5a7870505ee 0x20c403d81410d85 0x107419587050236) (w 0x10aa055c72b0156 0xc8c055898b8162 0x2ae59687a7063e 0x292e26c83eb09e5)))) (q (q (q (w 0xc7408d80cf16a5 0x2cec3614b2d9496 0x2940838b3b80e6 0x27e0558b2d013e) (w 0x3ac19183210891 0xc8c19084448157 0x2cb629e87588893 0x91c5934b4980d6)) (q (w 0x18d43b987bf0f86 0x14f43ac82a90c6e 0x2b2a593c3250646 0x1e9c18f88a5024a) (w 0x2cc404f8b4496a7 0x18aa04fc78b1656 0x2d562bc8b2b89ba 0x2d5e00f80150639))) (q (q (w 0x127c5944b5987e2 0x2d76598809f16b7 0x1e9c534c47714d1 0x1e9a04fc09f16ba) (w 0x282a534ca6916b6 0x177422c4a0b8ba2 0x2d7603b810a96b7 0x2d6242dc5dd10b5)) (q (w 0xd0c21c4b5987fa 0x1edc42d87a296bf 0x172c255861496c3 0x2aee55c8aba96c7) (w 0x33c099802d020d 0x115c1ed8458805b 0x2ae055870496cb 0x2d9e21b83bb0871)))))) (q (q (q (q (q (w 0x2d625b4c36f0c2d 0x28543d54b598f76 0x1f0a5b5c4db0e0a 0x12d45b58b6d930a) (w 0x2dbe17c861c96d7 0x10d25b8c47709e5 0x16422b4b738936 0x34c08d4b7588a6)) (q (w 0xdc61b8845496ef 0x144a5bcc5590a1d 0x15c22c4b7b86a2 0x91c17c828696fb) (w 0xf5c1fe801a96ff 0x2e0627a84fb08de 0x2d7a5c1c2f90c41 0x172c5294b5f8b9e))) (q (q (w 0x17cc239811c94a7 0x172c069896e88e7 0x41a5c2c41512df 0x2e1e18f83231316) (w 0xc8c5c4c2470b4d 0xdac4494b8b864a 0xba42388850971b 0x183415b8201023a)) (q (w 0x172c24e84730c22 0x18cc05587c2823b 0x27c00b811d0157 0x47659287af0f16) (w 0x1b8a239c5c915e5 0x110208ec11d16a6 0x1294191832113f2 0x2ac59287af023a)))) (q (q (q (w 0x2ae59287af0f16 0x46a08ec5bd0c21 0x18dc5c0411b88de 0x5c3dd811b094a) (w 0x1e8c1b98b4c93f3 0x27e407c845506d6 0x1ebc04f80ab0f56 0xdac5a740ab964a)) (q (w 0x2d1407c8b7513a6 0x1dca4fcc46f08e2 0x11545b5811b01a2 0x5c07c836b020e) (w 0x2ddc3d3411b80c6 0x1eac18f80b1114a 0x27ca08dc0170236 0x18c08d810700b2))) (q (q (w 0x1ebc05589f90f7e 0x46e3c5809f164a 0x38c07c84490f55 0x1dcc5128b228893) (w 0x2c43d380d901a6 0x2cb24fcc107170e 0x112622489f900c2 0x2ac3df811b0f46)) (q (w 0x13ca04fc78b013e 0xcfc1c440ab87ee 0x2c4452411b87ee 0x2bce10e859093f3) (w 0x18dc31a8b6d0f7d 0x2c9627984fb096a 0xfc45a2c01b16b1 0x183427d85f107fa))))) (q (q (q (q (w 0x2d3e3dd86370ab2 0x1eac3e188210e09 0xfc45a284d509ae 0x1eec27d84f507fa) (w 0xd440668a2e8f87 0x1434224817d14ee 0xff42c687a30a1e 0x1f0c3958b250802)) (q (w 0x11262e88b4f0f7e 0x3642c6c3430869 0x1126224878a8f87 0x2d3e2008b250f15) (w 0x1edc5a785350f45 0x6a224c44909fe 0x10da432c45b10ca 0x2d3c5a54b538832))) (q (q (w 0x2d5a224c4490f66 0x15645534b4b8036 0xfc43dd8b44954f 0x11265348448968b) (w 0x165a534c7bb1695 0x3e41b84b4b8436 0x2d3e03687b486e3 0x3e41b5811b10c9)) (q (w 0x2c4083411b80c6 0x2d5e20c8b5e90cb 0x270a5acc4ff0a25 0xc8c4c549c38b92) (w 0x2c925b6c7a7063e 0x1efa5bbc3fd0946 0x2c9c2ac84f516d6 0x2d243d9810f0a22)))) (q (q (q (w 0x209c0428539006a 0x7fc20084070f46 0x4ac5bb8b25025a 0x10ac23b80bb0dc6) (w 0x27c18f83231596 0x11245b687a70ee6 0x136453441ff8f16 0xbe418d47bf89aa)) (q (w 0x135422087aa9597 0x2e2c2f18475096a 0x105c04f83230642 0x2ddc24f8b25168a) (w 0x7fc3c584490ee6 0x135c2fa8474813f 0x27e04f8b2883ff 0x11262ee83690a59))) (q (q (w 0xc723c5c41b16e9 0xb443034b25818e 0x2ca61688264964f 0x216a5a2c4bf0e09) (w 0x35c5924b49883a 0x17bc17289c2964b 0x2db627f850c96d7 0xd0c1c34b778686)) (q (w 0x14425c0c36307da 0x15f42c94b8b82c2 0x2e460a587ae971f 0x115403183d70711) (w 0x18c1d04b9381f2 0x27e04f8b30972b 0xc725cbc5790b31 0x220a5ccc06100d6))))))) (q (q (q (q (q (q (w 0xd0c58c488381b2 0x26845ca838c9633 0x1eec3958a8d14d2 0x4fc3714b95813e) (w 0x1c1412c80af0186 0x11bc3df831d0f5e 0x2e5420d84570cee 0x11be04f80fb0bc2)) (q (w 0xfdc361814d0f5d 0x2cec237839107f6 0x1b0e20d845688df 0x17841fb8a690f7e) (w 0xe341ea8b31013e 0x27c07d806d0722 0xdbc5a6446f88de 0x1e8c04f80fb08aa))) (q (q (w 0x14945a647bf88de 0xf841ed84590b82 0x27c2f080fb0f7e 0x22523dfc46f0f46) (w 0x72c14e829704ae 0x1d640cd82a70392 0x1eec29a853d0f6e 0x173c2194b31813e)) (q (w 0x115c2328b870f4e 0x3ec3df8a690836 0x2e423dfc09f0bc2 0x34c21986e30936) (w 0x2cee20a85cf0872 0x1efc59d8b870f4d 0x2cb23dfc09f01f6 0x96414e4b2d854e)))) (q (q (q (w 0x1d640cd8b991677 0x27c29a853d0f6e 0x1e8c3df80fb169b 0x2cb404f85e108de) (w 0x11be04f846f0f46 0x1114220813b0e09 0x1efe20083908e0b 0xc8c1908b450881)) (q (w 0x1eac1908704965b 0x1eda237c32308de 0x66c0e447058bbe 0x2d5e0638b56968b) (w 0x2e4607b80630219 0x215a5cac0e30211 0x2d3459848578b92 0x2d3631b88749663))) (q (q (w 0x17bc2ac86310c19 0x14ec3ac4b998b92 0x2e7604f8b9b854e 0x3ec29c853116c1) (w 0x66c3ac4b61813e 0x27c298853b0f6e 0x3ec5b088ab173f 0x2cb43d58b9d013e)) (q (w 0xe42596c46f0f66 0x2e762008b6180ee 0x14e429d87a30eb2 0x2cb43d7846f0f66) (w 0xa9c4dc8a2688df 0x12742e58432965b 0x1274319883c9743 0x2e960cd829c9747))))) (q (q (q (q (w 0x2e9e06c85d304f1 0x2ea6019803b0215 0x1784026804f1601 0x2eae1ce84e49603) (w 0x2cc24bbc5e112ed 0x1c1604f85350e0a 0x14aa598c4b509e5 0x1edc3ac85c3113a)) (q (w 0x2e7c298853b053a 0x1e8c1a183450f66 0x11bc04f872b0e0a 0x1c142988b36973f) (w 0x27c5cf85df0f6e 0x14f459b470588de 0x1c1415387590a76 0x1eca382c46f013e))) (q (q (w 0x1c143dc834f1736 0x43c237872b013e 0x3dc3dc8b250066 0x11bc04f872b0e0a) (w 0x2c9623b86148e0b 0x2cde12885d104f1 0x17440bb80c504f1 0x2e7e03b810c9737)) (q (w 0x1ee4019803b021d 0x424237809f0e56 0x1e9c18f83231316 0x136c312498b8e0a) (w 0x2a2626e8a88975b 0xc725d7c1fb02fd 0xda44ea89a10346 0x1e8c1a385370f6e)))) (q (q (q (w 0x1d6429d87b30a7a 0x11bc04f898b054e 0x107c08a80ae9763 0x14942ba8a691767) (w 0xc740618107070a 0x177c19f828d0346 0x1ee429b87b709fe 0x1ecc29e87a3068e)) (q (w 0x262c15387590a76 0xa36237872b013e 0x1e9c2958385170d 0x1edc27f85df0e0a) (w 0x1e8c1a387b90a6e 0x1d6429d87b30a7a 0x1cac04f898b054e 0x2ec371828d08de))) (q (q (w 0xc7c5d887ab114a 0xa943b987050f4e 0x9da146c09f1316 0x5dc59b431d8546) (w 0xef41aa43858546 0x2b0a237c3871572 0x1b8e31a839907e2 0x1a6a382c8370511)) (q (w 0x1f8c00d8015003e 0x115c1b98abe8f47 0x1a6a3d3c5dd08aa 0x187a3d5c0c3019e) (w 0xbe42f2884309d6 0x5dc12982748f67 0x15dc11b85928f6f 0x72a4c5c61311e2)))))) (q (q (q (q (q (w 0xa62534c197046e 0x102c2224abf8bbe 0xf74027837a9587 0x14925c3c3870722) (w 0x11841cb4bb18bae 0x177453e4bb58766 0x23d62ef88f494fb 0x2ede2b985d70a59)) (q (w 0x1f125dcc03d02fd 0x51435b4bbb89fe 0x23c454e4bbd829a 0x2f43244bbf83c6) (w 0x120c4974bc1816a 0xfac1fb801a9787 0x2bae4508aea978b 0x183410082b303c5))) (q (q (w 0x19245da4bc78c22 0x18141338603004e 0x173c58c4bc984ca 0x176420d8ad89633) (w 0x2f2e16b860495b3 0x217a5e6c0fb08a9 0x295c0b6485f8936 0x19bc322866101da)) (q (w 0x7bc3034a578ce6 0xbaa5e7c2d704ca 0x11125e8c1d103b6 0x2f4e0768289008e) (w 0x22f25eac3c906c1 0x1bea5ebc2f9097a 0x2f6e4118bd9897e 0x2ca25eec7bd0df5)))) (q (q (q (w 0x1bea5efc15102aa 0x1cfa5f0c73b028a 0x14dc298871d070a 0x2f96079869297c7) (w 0x3cc34980d513b9 0x28625f3c25101ee 0x2f32070c5d301c2 0x6643494a1989b6)) (q (w 0xe145cd829d01aa 0x1bea1c2c25117ce 0x35450d4bcd85fe 0x3dc5f24a1b8546) (w 0x5dc298873e97cb 0x1a4c0cc80610392 0x1d0c15180c501aa 0x177c3a18be30bbe))) (q (q (w 0x2fae298874297d3 0x2f940ba806b168a 0xa8c5f483850e7e 0xa740cd8bea968b) (w 0xe1439f8251168a 0x1a4a1c2c2a317d2 0x2f8c3a14b4581aa 0x14ec39f4be38bbe)) (q (w 0xe1438e89e317ce 0x10042ca4be397c6 0x26a60cf89a897cf 0x14b404e80591689) (w 0x177c0cf89df13c6 0x1d0a4efcbe304a2 0xe1438e89df0a6e 0x2d161b489d493bf))))) (q (q (q (q (w 0x14f429d872f0e7e 0x1aa634186a897c7 0x7a4efc2a513bd 0x29dc19f841d1202) (w 0x24062ac850f0a1a 0x186c20484b508a5 0x24043a685e50b4e 0x14943a8856b0aea)) (q (w 0x2f8c1b48a750346 0x177c0ab874702aa 0x1d0c29d873f09fe 0x240629e872f0a6e) (w 0x2c6c28684771249 0x102420587330686 0x15cc3a885e50b4e 0x249627f815702aa))) (q (q (w 0x1a4c0f185f9003d 0x14340be817b0ab6 0x102c399834311ba 0x53c0aa85e30b4e) (w 0x17444ef81570e8e 0x14941b285270346 0x177c29d873f09fe 0x14dc3a1853d0e5e)) (q (w 0x1cea5f1c3850e3a 0x1d44416863517b2 0x169c22085e5096a 0xd5c5f185c70812) (w 0x55c0aa89250a4a 0x14dc3a184ff0bbe 0x240439b853d0e5e 0x1c7429d873f0ba2)))) (q (q (q (w 0x109a204c251070a 0x2c962058925964a 0xd0c0f187330be6 0x143c286817b065e) (w 0x10243a688e50ab2 0x1d1c0a789010e6e 0x13fc2e889df04a2 0x14dc3a1853b0e7e)) (q (w 0xe1438e853d0e5e 0x10262038094870b 0x29d242ec85d0885 0x156458949df89fe) (w 0x171413c4bd982ee 0x6c00f869297c7 0x5ec49a4be9802a 0x2fb620a8b5e97d7))) (q (q (w 0x2fbe2b985d7128d 0x2fc659082f70df5 0x29ca5f9c14d0d71 0xef41a84a7389fe) (w 0x179425e861a97eb 0x20fe241883e97ef 0x1c925fcc2f71641 0x6a1c2c38517e2)) (q (w 0x65c5544bf187c2 0x149c1ee83749553 0x3dc030810497f7 0x1ac12c869297fb) (w 0x66c5fe8105053a 0x25945f94bff8bbe 0xf7c1ea8bff17ca 0xdf421f837906ea))))))))) (q (q (q (q (q (q (q (q (w 0x2f7c3904bf397fa 0x2fec3e24bdf870a 0x300612b829897ff 0x1cba49fc477127d) (w 0x11cc438873f0a72 0x2ec36c4c038c6e 0x1c8423b84a50852 0x2f7c3a68c03070a)) (q (w 0x55c0aa85a70bc6 0x2eec39f41578816 0x14d429c8bf30e86 0x2f6e0718bda97e7) (w 0x1cbc03b8c03820a 0x2e541444bf397e6 0x5540a98bf30e4a 0xc540d94b958e76))) (q (q (w 0xa24071810500ba 0x5440aa81531642 0x1b45f28108862b 0x1c94601853d0e5e) (w 0x2e5438e8265062a 0xe14390815102aa 0x1cc35c43158e76 0x6cc29e82330e5e)) (q (w 0x54c5ed810700ba 0x1c740ab873b02a2 0x1c9418b8b2080bb 0xc54132805d054e) (w 0x241436c815502a2 0xe1439081570e76 0x554134405d8816 0x55e1c2872102a2)))) (q (q (q (w 0x17602e83158162 0xb3c30884ab0db1 0x172c1c28721058a 0x2e5603b81068d73) (w 0x27d25edc15517b9 0x4762e5849d023a 0x1d4425e83170c3d 0x1d3435c85e30bde)) (q (w 0x99402e873317be 0xe14390815102aa 0x27d61eb84fa8d73 0x47406982cf0db1) (w 0x9941c28721058a 0x5440aa86b90e76 0x1743998bdf0e9a 0x1d3208ec3850e42))) (q (q (w 0x1ae608e8bdf0c6e 0x51418b80ef1179 0x1d4425e800b0012 0x30432686530c62) (w 0x1cec0ab8265059e 0x5545ed811d0d72 0x1d340a8800b000a 0xe14390805d17be)) (q (w 0x262ef89a8800b 0x2e1ed819b06ed 0x5540a980e30511 0x216c3a1405d8e4a) (w 0x47629c85310e5e 0x176002873700ba 0x424153853b0e39 0x194e002873701f6))))) (q (q (q (q (w 0x1cdc02e80fb0239 0x172439f85af000a 0x4763a38be880bb 0x1ae61a3806d0719) (w 0x2fc236cc0f51691 0x216c22a88930836 0x1b6434980f9138a 0x13fc1b485250d72)) (q (w 0x1439b87470bba 0x3ec14487248d73 0x1cdc0aa815301c6 0x1ae43974733800a) (w 0x1ae629d853d0e7e 0x1c744e185bf1201 0x42432982a70e7e 0x2c402e80050e6e))) (q (q (w 0x54413282c502ae 0x1c940aa83850e42 0x136c5f0405d9642 0x1d420a8c0050e6e) (w 0x1740a88385979a 0xbbc522838482a3 0x1439b815100ba 0xf41a8405d8e66)) (q (w 0xe162b0861282a3 0x194e2af83fd0b35 0x13ea390c40709f1 0x1cee250872f87fa) (w 0x1765ef805d0e99 0x1cfe24f85cf086d 0x96422b800b0539 0x1ac349841d1342)))) (q (q (q (w 0xa9c0858b0100ee 0x1ccc46b87250bc2 0x1439b815502a6 0x42a005c1570162) (w 0x289c0a9c06b062a 0x10740a780fb054e 0xe6a0aac0050e6e 0x47412c819902a6)) (q (w 0x137c2708885052e 0x3ec15388410c46 0x1439b814f02aa 0x16005875100ba) (w 0x1bec0028bf90e49 0x14dc35c8742800b 0x13f2002c0050e3a 0xc94338400b864a))) (q (q (w 0x476192868c80bb 0x220a0a7c63117dd 0x18d451541538ba6 0x55e2e98a8082ab) (w 0x2c6a18ac5d71475 0x172455344fd8b9e 0x19c63188b6a8c47 0x1eda346c5431769)) (q (w 0xaa45cd46938ba2 0x1bee1538bfc8d73 0x2a9238ec4950eb5 0xe9437147258ba6) (w 0x60e00781828dc7 0x2a2a399c0d9145d 0x174c56447378bb6 0x1d1e2eb8a7a8e87)))))) (q (q (q (q (q (w 0x14a629485b50a59 0x1c92296c2550d71 0x1940c146b98832 0xe3401d8ab48307) (w 0x14dc29d88028e4b 0x1b3c29886d08e9b 0x11e424083968ea3 0x1ede00f8aaa8eb7)) (q (w 0x12ac06f843d1111 0x2704585443d8b96 0x192408e85a69107 0xd741ad80e70502) (w 0x27c2208443053e 0xccc19a800504fe 0xa0620584270816 0x23821adc0050cf5))) (q (q (w 0x18d459e467b8c66 0x268652d860c9203 0x184a4d4c18b0511 0xeec0a84a27877a) (w 0xab415782849457 0x28be4038a78855f 0x28ee2f785db0b8d 0xb8e2b082e30c25)) (q (w 0x291624884a1145d 0x15ec1008bc71409 0x157c51784d711c2 0x2a2452288550c1a) (w 0x29162f78741100e 0x2b8a53cc4db0e41 0x6640e44a7b8552 0x3d43574a8180c2)))) (q (q (q (w 0x14ec3b74a8b81f2 0xe5c23e8426954b 0x2a9e002864906b6 0x2aae073824f0511) (w 0x246e245891b084d 0x1431c864d017d 0x2b8e06a8afe9593 0x2bfe07a80c50211)) (q (w 0x2c2e26184bf0fe9 0x2c2c38684bd0e35 0x133c18388bc9617 0x3cc39448bd81d6) (w 0x1adc0a486d69637 0x4fc0a186b49643 0x15344cd413f9642 0x16a41538ba48287))) (q (q (w 0xb443d9499b8b62 0x27d64fa84f48f67 0x2c8607380ed1591 0xc7259ec4a50c29) (w 0xb4c302431d84a2 0xa1402180f09693 0x13c22a4b6b850e 0xda44cf4b9b8096)) (q (w 0x131430d499f8bba 0x1a1c1b04bb58bd6 0x16b42e0843a979b 0x245e002891697b7) (w 0x18e24d3c005134d 0x140064639800a 0x18f6002863c801b 0x1922471c00511c5))))) (q (q (q (q (w 0x1431f4649800a 0x191600286448c7f 0x19d2339c0050ce5 0x143374675800a) (w 0x190e00286428cdf 0x73a335c0050cd5 0x1443b41cf800a 0x2a4e0028a9290ef)) (q (w 0x2f025e4c0051791 0x1452b4bc1800a 0x295e23284e2800b 0x6425eec2d11085) (w 0x1e625efc6450cd2 0x1e7a5f0c7970a62 0x11942724be5854e 0x2fbe28b829c97d3))) (q (q (w 0x78a5f8c4ff1471 0x16fc2f9829d0326 0x7cc2ca4bf38b66 0x191433141fd83fa) (w 0x132c3104bf982da 0x5400d872897fb 0x1642601c7fd003e 0xe5a602c55f07f2)) (q (w 0xc144774c078c92 0x3f422b4c09831a 0x166a605c41d0bc2 0xeec5134c0d8ab2) (w 0x24860ad8920944f 0xa944f14c0f8a52 0x25de07d897693c7 0x994133802717f1)))) (q (q (q (w 0x132c1ac844097f3 0x21ae31e886a9823 0x14aa609c2a3123d 0x30562ee819d06e6) (w 0x1a2a60bc0991591 0x15c260cc4bb096e 0x64c47d4c1b8416 0x255a47dc297141a)) (q (w 0x277260ec48d0176 0x18ba60fc0d5054a 0xb3c4b84c219142 0x308e1988c0692e3) (w 0x10d25d2c5df1749 0x382612c34501ae 0x66c29740e18546 0x15342008590984f))) (q (q (w 0x177c5f84c298a96 0x30ae027837497e3 0x149251cc5df1471 0x1534616c52700b6) (w 0x1a0c1b04c2f8a9e 0x3ec14e46838d16 0x179425e82809863 0x43404e810e8503)) (q (w 0x30d60c588ee9867 0x187414f84c9134d 0x30e614c879c986f 0xa6a61dc0c70cf1) (w 0x43a58bc299162e 0x175c3134c3d81ae 0x2f363248bcc987f 0x24f615083571279))))))) (q (q (q (q (q (q (w 0x310640b8b630de9 0x2ee62878bb90a19 0x26aa621c0e70885 0xbfc38b49ab80ae) (w 0x311e07d810c988b 0x31261b4853d0fa5 0x31243f88a030e2d 0x206c31b88170ed6)) (q (w 0x152c20385910c6a 0x7740eb82430a9a 0x1fc445e87169893 0x177c2ee879d1897) (w 0x18d440d854f0a4a 0x15342a584070b22 0x31240ee81d70486 0x31260a287168487))) (q (q (w 0x90e1218c4d8ffa 0x41c06780c30651 0x201c431850e989f 0x153c2a581e103ba) (w 0x153c2a68a3890c7 0x36c06486789473 0xb1416a82730dea 0x18bc40b82ef0636)) (q (w 0x15342a885d70cf6 0x6ec0ce8c4d0456 0x1c5a064c243036a 0xbe449c828b0276) (w 0x3260c280c91036 0x175c2ee8c4b1035 0x153c2a680c90a4e 0x149c2d48b3c8193)))) (q (q (q (w 0xb3c0c288170dea 0xc6c47782c505a2 0x153c2a5854d0aa2 0x175c317467b8456) (w 0x154417782f91036 0x19ec3c24c4b8a9a 0x3266258c4d0192 0x1e7233dc8ab08ad)) (q (w 0x90c0648c4b9472 0x206c17c88868193 0x149c3ce88878bae 0x16c1b987f11472) (w 0x12d4121854f0a9a 0x3132628c3570192 0x24e2626c0c909b6 0x3134629c81b05f2))) (q (q (w 0x149c0c280c9096a 0x312c2ee854d0a9e 0x90c1d28c5106ea 0x15342ef8c269897) (w 0x15342944c278a9e 0x6145d88c52989b 0x1534613879d189a 0x32425a82430a9e)) (q (w 0x42c06b8c3a984f 0x1c1448480e30fc6 0x6f43f88357096a 0xda41b681850376) (w 0x312c51c879d0192 0x149a484c243184e 0x1fc43ce8909110e 0xd5c62583691472))))) (q (q (q (q (w 0x90c06484b5184e 0x1b4a064c54f0a9a 0x1ff40a682438482 0x205c16887848da7) (w 0x51c37a8b3d14f6 0x16e42d4854b0aa2 0x90c18d86d3058a 0x2972121cc450456)) (q (w 0xb543f188170816 0x9dc37a80b101b2 0x152c2a882a914f6 0xbdc38b46d3858a) (w 0x90c40d85db0f3a 0x1c5c369831a8e2f 0x17643f885b90456 0x1b4e2d482431036))) (q (q (w 0xb1416782d11881 0x203a38bc54b0aa2 0x1f8a443c0c90a62 0xb4438b8817164a) (w 0x5841978265058a 0x221c403850f0a1a 0x1e743698785048e 0x206c2ec85db0fe2)) (q (w 0x152c2a885a90486 0x24fc30a42438a9e 0x1f8c2e4840b0a1a 0xb141688717102e) (w 0x1b4e2a7854b0aa2 0x99412282471871 0xdea443c161037e 0xd441c7810700b2)))) (q (q (q (w 0x209c03d808d00e2 0x2c423b86f50266 0xbac452892f183a 0x172419787e3102e) (w 0x221c28785110b9e 0x10fc369831b05de 0xe941cf81e103ae 0x90c115854f0a96)) (q (w 0x209a046c0c904ba 0x2c437a81330482 0x24bc4588c1d08ee 0xcbc3f1881705d6) (w 0x143c28885cf0b92 0x75c18d82ef110e 0x8ac2a7854b03c2 0x3d433c41d784ba))) (q (q (w 0x10bc058810b01f2 0x7040bc832f08ee 0x143c2868615037e 0x1c5c40b87e30b92) (w 0x1fc40eb82c505a2 0x153c2a58551011a 0x14c4403408d8486 0x23604680c9101e)) (q (w 0x218a0e0c2510531 0x14c40ebc8070ba2 0x324407808d0f0a 0xdc01d8830811b) (w 0x15442ec8bac83c3 0x132c5e442438a9a 0x1546039838e873f 0x21da324c6490d0d)))))) (q (q (q (q (q (w 0x14dc3b546d385a6 0x236064880f011a 0x164237ac0e30541 0x11f430047178c6a) (w 0x2bd408347e38bce 0x6f40d3482788b2 0x16c5be41bd809a 0x152c0da850e9063)) (q (w 0x1ab2431c08d0a9e 0x11dc09948878cea 0x3f4440831a9213 0x6a41bd867905a2) (w 0x16c42e4805b102e 0x1e144f987b50b52 0x75c3e981bb10c6 0x14c429a876b100e))) (q (q (w 0x6f411583a50a6e 0x32440781dd011a 0x32631a8c28811b 0x236624808d0ff9) (w 0x23fa0dec5e50c05 0x28e4293879d030a 0x269a0eec54f0a9a 0x58413545b188f6)) (q (w 0x1ed620584268cf3 0xdda403c16704c9 0xccc215486380aa 0x75e0eb876a8667) (w 0x186a440c24904c9 0x1a7a260c4c10ada 0x100c2794a5d8c86 0x19bc0c4863e94f7)))) (q (q (q (w 0x2bd602c83748313 0x1992592c32f1149 0x246a59ec1910cd6 0x3744ad4b7d8816) (w 0x14f429c81d692b7 0x152c2a68be683af 0x75c3e987fd011a 0x1f4e5f387d283af)) (q (w 0x2342a5854d0a7a 0x14d43e94bad8ffa 0x1ff4046854b0a9a 0x10c073839e8fa7) (w 0xb4447f8287053e 0x164c31b88170bca 0x152c2a0854d05f2 0x91c3fe808d0f76))) (q (q (w 0x1f4c4078a390f3a 0x75c3c28bad0ed6 0x1fc42ee81dc811b 0x1dac3e9880f011a) (w 0x2360eb8785175a 0xe9421f80c906e9 0x175c5d88c2f0ffa 0x203c2a7808d1036)) (q (w 0x90a064c54d0fa6 0x206c06487f10c6a 0x23662487fd011a 0x12fc07588370f79) (w 0x75e076863e8193 0x23ba0eec2f10cdd 0x195a121c31b035a 0x2412006cb6b001a))))) (q (q (q (q (w 0xc6a1cfc9710b4a 0x19245ea41238246 0x17342ed8a44874b 0x1e5c3fb88091016) (w 0x11041e88ac08a83 0x2f54220454b8996 0x153e2f386048a9b 0x178c30d464988fa)) (q (w 0x17a430146578c2a 0x150c2a489528bd3 0x1e1620083868ed7 0x227a3cec0630d55) (w 0x14a23ddc0d1054a 0xa9445747d3955e 0x17a616485e88fe3 0x1ff619a8359180d))) (q (q (w 0x19f432d800301dd 0x11e41d7828d0eb6 0x196e1e8865681df 0xa6a407c1a30a55) (w 0x205e2d985e31506 0x169a40dc2510fe1 0x9aa51cc5490a8e 0xc0a522c163059a)) (q (w 0xab430f43038bda 0x13fc5d842ad8bda 0x19b400545ed8ae6 0x297c16888149507) (w 0x122c23e868a955f 0x1f2c25286e6975b 0x2f562ac85109793 0xac2440c2cb1101)))) (q (q (q (w 0xd6a09ac139026a 0x4e6214842b075e 0xac62e4860b0a29 0x281a1d7c5a10c01) (w 0x156443a82c50cf2 0xcc41ae87fc8cf3 0x238415988788ffb 0x5640fc85b5140a)) (q (w 0x15642e48bd50a1a 0x21e604685ef1386 0x2eba5f3c4a510e1 0x56c14c4baf806a) (w 0x15cc61f4c0782ba 0x175c27f8a90984f 0x155c02e86a09853 0x3dc394405d8b4e))) (q (q (w 0x30be1ee85908d43 0x143261cc4cf0e01 0x18dc3ca4c3b8b76 0x229e07388a6987f) (w 0x1ff601487fd1799 0x30a2620c56702fd 0x2340f14c45830a 0x1dd6046877483c7)) (q (w 0x1d2a45bc08d116d 0x234478474b811a 0x24ae046892a91e3 0x2252487c08d121d) (w 0x2344504895811a 0x239604688e49143 0x27ba4f0c08d13c1 0x23450649ef811a)))))))) (q (q (q (q (q (q (q (w 0x28d60468a34941b 0x7da00ac08d0029 0x23400d41f7811a 0x7e046801e8037) (w 0x1cda4cac08d1329 0x23454f4737811a 0x2ab60468aac953f 0x2b6a3a1c08d0e85)) (q (w 0x2345464adb811a 0x46e046811a951b 0x2baa5e3c08d178d 0x2344c54aeb811a) (w 0x2f160468bc49317 0x1eda5dfc08d177d 0x23461047b7811a 0x303e0468c0e9843))) (q (q (w 0x23ea490c08d1241 0x2345f948fb811a 0xa340a58ac8811b 0x2fce53188149593) (w 0x21aa350c0f30d41 0x1d12624c28d0132 0x56c3a087531852 0x313631a8b1e9897)) (q (w 0x305a628c0150e59 0x19ca60bc28d01d2 0x7c3594c5385ea 0x4f43764c55802a) (w 0x316600f86aa98af 0x5400f801b0dc9 0x31761238bd298b7 0x6c6284c5f9782)))) (q (q (q (w 0x15742874c61803e 0x1442632c17318c7 0x1a52633c1730aba 0xc72634c015003e) (w 0x284a18ec5cd13c2 0x9dc4f0c5b904a6 0x21ba18ec31d0b9a 0x102c62f486f8b52)) (q (w 0x31ae2d0826498bf 0x243a636c14d0da9 0x6c62c4c6f8ae6 0x79c18d4c59802a) (w 0x19ca638c26517f2 0x1812639c2c7059a 0x1dc4f94c6b98d6 0xd761ae844498eb))) (q (q (w 0x1c1a63bc14b0dc1 0x31e600d8015003e 0x31ee0ae815904f1 0x31f636e813d0dfd) (w 0x31fe377813d0e21 0x21e2640c7bd0e35 0x3b41ae48798c62 0x32061238c809907)) (q (w 0x9040e54c858f12 0x17440bb8b58990f 0x322609e86dc96b3 0xc3c450892b10fd) (w 0x1fc60cc87f090ff 0x78a645c1410d7d 0x5b2646c237047a 0x3a41ae4c8f8cbe))))) (q (q (q (q (w 0x1af453d875c81d3 0x17440bb8c1286bb 0x324605e8c489827 0x222c4a383e109c5) (w 0x23ee45088fa9927 0x23923bac5610ee9 0x183c2cd8c95843a 0x17342af83f9180a)) (q (w 0x32342bd8596992f 0x183c1db82dd11ca 0x17342f7855f0c1a 0x1dd631887749933) (w 0x326e0a684050d7d 0x5400f801b0041 0x327e0fc8612993b 0x5740ad88af0e4d))) (q (q (w 0x32862f38462915f 0x16623f8c2510fe1 0x5a41324ca38802 0x9645d24ca5859a) (w 0x15cc11e8592994f 0x31a600d8c689953 0x3152655c2a70e05 0x9445d24c558036)) (q (w 0x2e942e187c4995b 0x8361068190995f 0x164a658caab114e 0xcd4611484d909a) (w 0x308e50186fe866b 0x227e408889f0de1 0x28a2659c1ef04c9 0x2aa45e34cb58c6e)))) (q (q (q (w 0x15642e48c3a996f 0x22746574cb988e6 0x168418b8266913b 0x32f630d86211977) (w 0x22825fdcbfb0a55 0x176c14c81c303ea 0x33060a58020997f 0x1df2661c9830ef9)) (q (w 0x30ac0e54cc5828a 0x33260b98934998f 0x149a643c075190d 0x101c27d4ccb8aee) (w 0x15f42cb4ccd8c6e 0x15f6472860b046e 0x11ca305c2e51375 0x159c0f149bb8c6e))) (q (q (w 0x334649a81e2999f 0x139a669c3bb06a1 0x13c41aa83db073a 0x18dc5ce8c750802) (w 0x139c250835489cf 0x32641aa44e7973a 0x334266ac633173a 0x86447286931392)) (q (w 0x1dc668c1c9039a 0x4f438c4cd782ee 0x120c1404cd98dee 0x336e4b487ca8503) (w 0x337603580610d55 0x1fdc66fc1450e21 0x338e5fa850e99c3 0x3396068892b04e5)))))) (q (q (q (q (q (w 0x339e3fc814b0de1 0x33460bb88a319a1 0x2fd2674c0471799 0x2fd6289850f0076) (w 0x33ae2da85b904f2 0x78a17ec2fd053d 0x9dc139825302de 0x7a677c92b19db)) (q (w 0x1872678c4930946 0xfc42be4cf38422 0x1ac030832c8afb 0x5dc2968cd116f2) (w 0x27ae4f58ba899eb 0x33de2ad833f0a21 0x18aa67cc4b5168d 0x32342bd81cb043e))) (q (q (w 0xaa418e82dd11ca 0x78c4908cca863b 0x6a67dc5bb0be6 0x15ec4264cfd86ce) (w 0x1c8c16f88f1191a 0x1284630484d8bfa 0x32346634cff8922 0x32bc12b851707ba)) (q (w 0x2e72657c19b174a 0x211438c4cc7865e 0x340e1ab84409a03 0xdea680cd010f3d) (w 0x34161c6839107aa 0x1442683c56b0a51 0x22c2684c179068e 0x2c45ca4d0b8056)))) (q (q (q (w 0x16a42da85129a1b 0xa241e78ce89a1f 0x33a620584451046 0x1ffa688c9a50651) (w 0x8640d44d1392c6 0x122c23e88769a2b 0x297652e85569a2f 0x100463a88b71739)) (q (w 0x15362a684ec9a33 0x166a68dc3f11855 0x3dc34c4d1d87f2 0x5143894d1f81e6) (w 0x3062691c7f91a43 0xd5c6834c198cce 0x4e4015842a9a0f 0x50c28b413984d2))) (q (q (w 0x19f20a1cabf04ae 0x10a40018d258902 0x349209cc1390856 0xbc462940018002) (w 0x26ec2dd8b7898a7 0x5cc0464d258b92 0x17242ac8aed1a4a 0xfc41fe87b6811b)) (q (w 0x34944158cb90be2 0x30ec306482b9376 0x349e2e48565067e 0x2a7e55488f1153d) (w 0x1be2694c8f10c21 0x5645bc4d2b8176 0xf6c1ea84f69a5b 0x30d617c8c349a5f))))) (q (q (q (q (w 0x17bc31383e11115 0xcd618f83349117 0x2282698c5750a51 0x5fa699c14f0ac2) (w 0x15d42c84d3583f2 0x143462085129a6f 0x5f42894c418b92 0x15c2954d39868e)) (q (w 0x15345e086869a77 0x1fda2a6c40b0852 0x34f63b186878a76 0x1d045bcc5c916f1) (w 0x5640af871f0a76 0x2a96552880a9a7f 0x228e39880771145 0x1d526a0c5810a4d))) (q (q (w 0x1ff26a1c77f0a76 0x17445ec47fd87a2 0x2e402283a497b3 0x23ac41184ed0132) (w 0x121425e840b0852 0x1c6c5858b068173 0x16ec47c43a5887e 0x156443a89c308ee)) (q (w 0x100460648f98b92 0x5400d86989a8b 0x141c4524d47803e 0x2e243c14d4990e6) (w 0x2e261b28d308f07 0x32a2283c50704d5 0x24846a04ca98ac2 0x23b2698c5d703c6)))) (q (q (q (w 0x15d452c48ed867e 0x15840f14d418ae6 0x15840fa85929a97 0x2fbe2ef8bee9a9b) (w 0x16bc2d5811708e9 0x2ce62ba8b389a9f 0x332c6a8c2190b25 0xb9c2bd8aea9aa7)) (q (w 0x88c6a842e791e2 0x2ee40f9850e8447 0x17c424c86149aa3 0x355e0c28d069aab) (w 0x17cc6acca9503c5 0x21143874d5b8b76 0xf5c2c84d5d8f2a 0x1264509857b18aa))) (q (q (w 0x1b8447882df095a 0xb7e2ac87270f42 0x200225fc4bf0dfd 0x191463947279296) (w 0x333e2f98cce9abf 0x4e421480010855 0x1594256860c8003 0x12b603986b68273)) (q (w 0x23c43088ccf0c25 0x1be409e871a999f 0x358e15982e89ac3 0x24d62b38c9f1269) (w 0x1d8a64fc24712e1 0x12946674d6592ce 0x359e0b18264999f 0xb0c05684710841))))))) (q (q (q (q (q (q (w 0x1eaa056c25711ea 0x94407042c381a6 0x11c62ee8a7281c3 0x32b23d5c251183d) (w 0xa9c54048f58546 0x2a063198a8894e7 0x194a53cc63514f1 0x18dc5f346538c6e)) (q (w 0x2f9e0af8d2c9513 0x351260fc5d11a71 0x177c54a4cad8c6e 0x4e62e48138952b) (w 0xd6a191c32311c5 0x176c610435b863e 0x11762ee845c91c7 0x21aa33dc5e10cf5))) (q (q (w 0xc845e6486b851a 0x30863188c98979b 0x33ba64cc2a919ad 0xaa467a4cd798f6) (w 0x2ac65588cec99df 0x333a173c63105cd 0xc7c33e4ccf8b92 0x1a0e19086828cfb)) (q (w 0x21fa4f0c25113c1 0x74c3ba487f8546 0x33ae2d48cea8eeb 0x32c240bc5bf102d) (w 0x18c44264cb1800e 0x15f631b857c909b 0x2a9a48bca71122d 0x2cbc67443238646)))) (q (q (q (w 0x1734172887a954f 0x9dc2e2843690f7 0xb9406f85cd0956 0x2f9e2e48be681bf) (w 0x2132674c5c919dd 0x52c36e484d85ca 0x33be422871099db 0x1b5a67ac3d50a49)) (q (w 0x34e60a58d2d828a 0x352a6a2c96b0f29 0x23c430886130be6 0x352e2dd86148c27) (w 0x2eec65783dd15e9 0x16447d4af597e2 0x31d451a88bb06f6 0x2a0431980770802))) (q (q (w 0x30ec30a4a358bb6 0x15c261dc477065e 0xfac00a46a98d52 0x15dc4724d6987ee) (w 0xd441fe8a270b22 0x13fc589850d02fa 0x289e2ac86370b9a 0x2e72527ca4f10c1)) (q (w 0x164266accd513d6 0x26fc3104c95992a 0x1564617837a9ad7 0x139a617c9f30802) (w 0x33524f5cb9d13d6 0x268a64cc2a91932 0x30a24d1c5cd05ba 0x11943154cd5843e))))) (q (q (q (q (w 0x325c2c984b10436 0x15ec33884730ab2 0x18c42f789c311ca 0x325e03381068963) (w 0x35b637380bb0eed 0x1bc2695cd2b0f11 0x31426b7c7810176 0x137426b8995003e)) (q (w 0x2ac64728ab098a3 0x1d724f5cc9913d5 0x14ec3884c998f5a 0x1d9a6b9c6ff1ae3) (w 0x35d63a687650a62 0x102c4528c3b0851 0x1d8c29b87f89877 0x1b7429d86ee9aef))) (q (q (w 0x2b0a6bccd3d0296 0x16641ab821b0dea 0x177c0cf85770a52 0x326429c87648deb) (w 0x14dc4094d7b8f5a 0x16b43074d7d8ede 0xa3c2b08d4d0a4e 0x18c40a785731142)) (q (w 0x32ea307c5df0bde 0x51430d86211922 0x110c475804507a2 0x1a0a65dc40b097a) (w 0x1142a6848108f2 0x1d9223cc40b0886 0x11e23b2c5390a7a 0x102c25e88eb1976)))) (q (q (q (w 0x34f45448c7e9a9b 0x146414688051a9a 0x350c3b28c991aea 0xb3c28388a498ff) (w 0x2a2444885078176 0x14ec3b48d4d0ec6 0x350c3078aa518fe 0xa3469f827f054a)) (q (w 0x1d9464c8d750a32 0x12d458387969aff 0x35d42f78631168e 0x14ec583888e9b03) (w 0x2d1c6b984b51b02 0x9746ba85ef0c62 0x18826c0cd7f0556 0x12f447589391aae))) (q (q (w 0x33be67787969aaf 0x223c6c1c8451ae5 0x36045528cef0a76 0x33be6bf82ab04ba) (w 0x29646aa8d2b1149 0x14f43eb8b3911da 0x7e4286832f0ede 0x156458984ff1772)) (q (w 0xf4448b4d7f8b92 0x102c25e88eb0cae 0x300a32bc6150bc6 0x13fc2e48b3911da) (w 0x2ec09986ec922f 0x11dc31b86570efa 0x2294058842711f2 0x7940fc81fb1afe)))))) (q (q (q (q (q (w 0xa942ef860f1772 0x2c4c28c8d3f0816 0x172427f850d065e 0x29620fdccef0ab2) (w 0x183e2d985f11672 0x24926c0c477084d 0xd42492c5590b92 0x16541c1c383076a)) (q (w 0x332c29281a11222 0x16cc2f981e30aee 0xaac5f5826d124a 0x1434197803d03f6) (w 0x102c21184ff1626 0x33bc2ac85c91a7e 0x102c6b784288343 0x22420fdcb9908ee))) (q (q (w 0x7ec29b888f1206 0x2e644e1847705ce 0x34fc20585ef0c62 0xa9413f81a119de) (w 0x35bc5928b8683f7 0x18dc2008a890b22 0x1e044068d4d1aee 0x220c1be828d087e)) (q (w 0x168464880009207 0x2ed4310861b05fe 0x32ec41180450a36 0x620584bd11d6) (w 0x22445c380bb1649 0x18dc2008a890b22 0x1da444780010ec6 0x7ec6be89030a6e)))) (q (q (q (w 0xa3421f827f054a 0xdf467785590a06 0x16420fdc1a11106 0x270c20088e50af6) (w 0x15642f786310962 0x24943fe8c3a9123 0xb9425c86210bc6 0x1bc417c886701ce)) (q (w 0x52c2ac85c90f32 0x110c475804514e2 0x223a25cc40b097a 0x12e429b851b1706) (w 0xa3420584bd11d6 0x325447c47fd84ba 0x35dc31b8401195a 0xaac4488d7d0ffa))) (q (q (w 0x15640d0888303f6 0x34fc205842319de 0x7ee20589048343 0x1ff625e8a711a99) (w 0x219e25a8d031761 0x153401480991591 0x2f1c23b84270852 0x2edc5d8821f0b5a)) (q (w 0x11041908357008a 0x146469f840b0886 0x12d42b9814f0eca 0x35d42f78631168e) (w 0x28bc29d8c688a9b 0x153469e8a8109ae 0x15cc5a385d7180a 0x32646ba85ef0c62))))) (q (q (q (q (w 0x14ec3cb454d8eca 0xbe46ab49038eae 0x240c3dd8d42920b 0x29c419089051a9a) (w 0x34f46bc84bd11d6 0x35d428c87650816 0x14ec28386dc9223 0x32646a18a8918fe)) (q (w 0x153455289110eca 0x1b142cd450784fe 0x94437a81e30ac2 0x68469f85071346) (w 0x244420086371aea 0x1d9464c854d154a 0x141c6c189028a0f 0x35fa283c54d154a))) (q (q (w 0x15642e48d511422 0x24922a6c50709fe 0xcbc5f588e51ab6 0x177c2ac85c90a1a) (w 0x1532362c4ff152a 0x24922a6cd7f0c62 0x2ee42a681f90b66 0x14341978b130816)) (q (w 0x141c2ac85c909fe 0x11cc2d98cca8a9b 0x109c47284770446 0x13fc286832f11f2) (w 0x1f2a111c5590b92 0x1d8c25886f58a7a 0x183a258cd3f1002 0xb943eb892511da)))) (q (q (q (w 0x18c43b786f90a7a 0x12c42138223090a 0x13fc286832f0a9a 0x172469f840b0846) (w 0xd6a258c5070ab2 0x13b404c80450756 0x21e425a84430882 0x10a42138029065e)) (q (w 0x35f41be8b9908ee 0x102c25888831aee 0x1bd21adc5070a06 0x16cc2f88763122e) (w 0x7940fc89250cae 0x109c23b8b130a32 0x172427f850d065e 0xd6c20585070ab2))) (q (q (w 0x1a0c172865a8757 0x29c422180450dc2 0x241405c8a430902 0x11dc28c84bd11d6) (w 0x2e604f840b084e 0xb946aa886f122d 0xdf405c81250dda 0x229405884270342)) (q (w 0x1b141ad850d065e 0x172427f83ab1772 0x102c69f85070ab2 0x2e429e87568903) (w 0x13fc286832f120a 0x141c36285590b92 0x1d8a05cc40b1a7e 0x2ee424080b90dea)))))))))) (q (q (q (q (q (w 0x15642e484ff0756 0x1e0205cc35b0a0e 0xc841e8851b08f2 0x16d42e1829a8757) (w 0xcbc0fc89248537 0xa6c286850f1772 0xa6e2ac85c9102e 0xbe43cc85370ead)) (q (w 0xeac31082ef0536 0x220c1be85070342 0x110c0718a7111d6 0xd6c05c8d77097a) (w 0x9c461d429b8816 0x14342da83130162 0x15642e481a117aa 0x110c07186190a0e))) (q (q (w 0xd6c05c8d77097a 0x1b721d5c29b0816 0x2c4172889f0a6e 0xeac19788a5124a) (w 0x141c0d085fd102e 0x12f422180e30296 0x102c1ad80b91aee 0x2e0c3ab43ab8536)) (q (w 0xeac25c85370a36 0x12f447583210536 0x102c1ad80b91aee 0x14dc63440b98a0e) (w 0x1244250857918b6 0x35f42008b990b22 0xa6e31b85591106 0x164457684911a81)))) (q (q (q (w 0xcfc20088910c1e 0x13fc2a6850d144e 0x172469f84230536 0x2e431b85070ab2) (w 0x2c4c0fc8bb88537 0x2c5c381432189fe 0x16d42e182ef05fe 0x354410e831b1596)) (q (w 0x100465685910456 0x15642e483211106 0x32b21adc2c50c6e 0x2394441840115e6) (w 0xa6c47c835b0446 0x141c2ac80b90c6e 0x2e60d08d3f0816 0xa3420589050ff9))) (q (q (w 0x133c6b584408343 0xdb4194422385fe 0x53c65488a08537 0x242c698435b8c62) (w 0x219c5a343ab991a 0x1c9c2f786310ae6 0xf1c5e644798816 0x138c04c837f0052)) (q (w 0x11dc2328429084e 0xd5c0228aa9178e 0x2d1c25a84430882 0x57c3938631029e) (w 0x11e42da85bb0b5a 0x146405c840b087e 0x12065448d2a88f3 0x28742408cc71149))))) (q (q (q (q (w 0x23bc62a44b18172 0x16b45e384a119fe 0x2aa40c2815b0336 0x11041ab8bb71762) (w 0x2a0417784b509ae 0x53c2b98b470bae 0x11e431b84b10bde 0xc5223cc0b90816)) (q (w 0x204a18ac35b02be 0x1e021adc80b0a62 0x348a258c77f0a62 0xa9c47d44b98a62) (w 0x11e425c8ce089c7 0x153643487f88a0f 0x1f3c6a48a891add 0x183e29c85310f32))) (q (q (w 0x12d422180e309c5 0x100445d88a1140a 0x14c43a287cf09c7 0x18c405c840b0a72) (w 0x138c3e646578bb6 0x195c40187410a6a 0x18c405c840b0bb6 0x28543cb44e386b6)) (q (w 0x12c4271860f0e22 0x188223cc50708f2 0x170c2b582a105de 0xd5c071852b0a52) (w 0x12f42ef88eb0886 0x142a283c7f709c7 0x167419b84270d1a 0x2ff430e8263072e)))) (q (q (q (w 0x8445658bb50c42 0x2f45e08bdf14aa 0x23fc6a48c5d114e 0x6843fd879505f2) (w 0x14e404f85190816 0x1dc4482877c84c7 0x1fdc4828796866f 0x98e205833704c6)) (q (w 0x170c15380e31749 0x1c3c26782230886 0x177c28c840b0342 0x66c66185070a72) (w 0x2e40d5840b04c6 0xd5c54f41a188f2 0x18dc68c80b884c7 0x11042d682628a0f))) (q (q (w 0x133c1118bc90dce 0x141c3988a1f027a 0x18dc27480b90816 0x68423c85df0a72) (w 0x109c25a898684c7 0x2e741ab832f0882 0x141e205840118ea 0x141c5108845143d)) (q (w 0x18dc23c80b904c6 0x38c65742638342 0x1e5c68c82a70886 0x1d043888845099e) (w 0x10fc0d0863704c6 0x68623c80b90816 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,172881056756116696078350647709571796615221),(2,1182075622925584638699248678375628351238979588),(4,1071983720276615343),(5,222108194734179),(6,1744450652739608897727085804568580),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(22,990895282651840645),(46,302090316577803481804960055340),(52,7674750854955835465861),(70,5132016674272060070902829747028118),(72,936857034120347781),(79,1491011),(85,1013431976714674377),(86,41543324348218522390642658449754120375),(92,139099495915605),(100,53332152868895),(111,1139527816062607517),(112,959367338091946117),(116,391858252457172999),(119,1182075624587667325345406371240480246419611654),(127,999917328266616967),(141,1031448024156020871),(142,224307217989731),(145,34088081924117),(154,4501275802401721540631),(156,9445872513899338244253),(159,10470162529),(161,631419242512218195991316447394),(167,140204712976574),(168,954875284611965093),(169,120960709206197),(170,140202833838287),(171,8117535783463230546077),(182,10773348923201055662084),(191,810742502202318980),(192,1026915284316102793),(193,69823878703367138647023751),(196,17613609726801645310645872814238875652),(200,10847144907794660253702),(208,9335092958167361577045),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(222,69827377856572),(224,9076653869361651949734),(231,1806001728584532012),(235,119989097627488584571437060),(238,14610298722576773791788),(240,8117549285463402102917),(241,102266259734690),(244,68725651152941),(251,633901773675207329297907171490),(253,436896998315434013),(254,130855843766437),(255,9408852908469007302810),(260,30239858483222),(262,10847144917140509089798),(263,30239925592079),(265,990909029768831124),(273,74357461319945088670515231),(289,2287666511357753499685),(313,846777897163456660),(318,9076653869361651949718),(320,38388006895679902000422967),(326,67),(331,855785096552431766),(333,8523301094991194112132),(335,69827377741886),(342,69825297096763),(343,33539064520742),(344,76473007717346079250292900),(351,9076897086833086128283),(352,1143983580423577623),(353,86321663098964),(367,42540427923882750291431278327376560156),(369,1153060607593193645),(371,9408978992213727133853),(377,8523595835),(382,69827377741871),(385,69825297080351),(389,120897230824728158263427102),(393,628947897897719350262158770324),(394,1148557008704037033),(398,5192928284427612432709169383112840),(400,73753182900152591254454440),(401,170158797759864815615706548080821821030404),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,454910297112125460),(410,262470492295739760873408970758),(411,571996004711169666825209921588),(413,11953940561512800755716),(424,954875284611965060),(425,1026932878649892996),(426,1026937276964839556),(429,139653413634174),(430,68010268698575899948548112),(431,463924093772251215),(432,12027736546106405347334),(440,122060220784775),(442,963883583378350214),(443,1035941177416278150),(444,1035945575462789254),(445,1035945575865442438),(449,954878033323925636),(450,1153060607593250989),(459,15053020595190753755202),(461,923326993851793540),(463,53332018634781),(464,932334193106534532),(466,9371513496329654018103),(467,986377388634980484),(468,119860593524899),(469,42540468468895521613713903614246068386),(471,68726725247027),(516,1013406682913554568),(528,981902380739747986),(538,120960574849172),(542,1153060607123431581),(548,1071983719337238694),(554,122060220711062),(557,1013428127551529110),(558,8523395679381877997718),(567,8744783628215560773830),(568,1071983720276877513),(569,1153060609606852828),(572,9335079420976576520277),(576,628950012817003960602957881365),(598,110510112751632),(600,126459139489844),(604,15436873829),(607,756658070088245288),(608,572024229798355023),(611,122407650373614628820762655),(614,139650191056927),(625,69822218338743176177311826),(627,5152358505904476406855615020081284),(638,1031445275242807497),(640,15436906723),(648,129757741613220),(651,130857387319462),(660,130857387475110),(662,125906229469331),(672,633894215564121611023648817206),(677,572025877991931983),(678,126459139850336),(679,68725651497020),(680,114362699792529),(683,1639370194458083372),(692,1135037413527748780),(696,1648378493358686254),(702,626465670110148971608518500514),(705,1144045712428351662),(710,1031445275242733716),(728,21104030009139818081447655068085469228),(756,8389492795),(758,140203236565190),(765,1144052860663316666),(773,1139511872942538909),(777,77380587606836831250038941),(779,1148536116574019782),(785,1153060608197230779),(789,1153061708313116862),(790,125355601207437),(796,1751936540138848260),(797,138546787115063),(798,1769950938648330244),(799,1787965337157812228),(800,74357940935341591244529842),(801,1751958533056086060),(802,1823994134176776196),(803,3318039),(804,68725584339004),(805,7748447747163028619411),(807,3318037),(808,3350805),(809,139103322087600),(812,1143996227424780340),(814,3318043),(816,3252517),(819,3252519),(821,1769972931565568044),(822,14942340130748496445506),(823,1783483730447679532),(824,1148557008569802909),(825,1819512527466643500),(826,1842030525603495980),(827,968389382095954055),(828,77380587539282838314983444),(829,8191322743814277611670),(830,262473514794756239832910438404),(831,32946918275626545650696196),(833,262474119257666047147497807878),(834,3318087),(835,125359358738473),(836,12950091770787864870978),(837,14610298737421724516418),(839,3252585),(840,6494042135699504857224),(841,8449455565305607004329),(842,756685010740740136),(843,1026900988382969956),(844,900800198816596040),(845,954843394345042004),(848,1008906931979452512),(849,2211030262614319319231187575676989),(851,274854729019115366590001463342),(852,1472738107891236910),(853,1134987379439861884),(855,1143994578694602878),(856,963850593599782998),(857,819735405523927094),(860,1026937826452086931),(861,657604719426961424),(865,1108007568822427798),(873,2535563670948496279326199804018734),(876,127008023060627),(881,1148556458747240655),(882,1035908187637710950),(890,123158724870185),(893,100616656552071),(898,423386197419933718),(899,80273342496798),(907,1148548762702717136),(910,1153060607526346952),(912,140752589668497),(914,8412670171246765449352),(915,17047486590),(916,1008886589873487968),(918,810728206269186100),(919,140752589652173),(921,8117526758669507674244),(923,9408979010355669147810),(925,140754468741325),(927,8449622212787215507604),(929,64382089111547529435299997),(931,1148555359436914878),(933,8523251547150365327510),(934,15436906537),(936,126459139194896),(941,123314344747336099095494722),(949,8389484597),(954,77078356043826441867206806),(961,6641377364520427208759),(962,123708548628676),(965,1108007568822427783),(966,127008694149255),(974,9298064316948259307644),(977,981901280825409620),(978,138548934582325),(979,8523395679379461947524),(980,125357747929129),(981,125906363785349),(982,15302459433),(984,1031441426616492168),(985,572025878662799413),(986,50583374045252),(987,981897982156251301),(988,887309742778802308),(989,139100503318685),(990,47832447205407),(991,123708548612232),(992,1040455772025577638),(993,1031445275242733749),(994,1040455772025577641),(1001,8523287566048020906046),(1009,68726725238869),(1016,9408663735840825065607),(1027,454896551270432809),(1031,9076838540037124972679),(1037,1148518522441482390),(1039,463922444504809545),(1040,572025877991710751),(1041,51682885672982),(1042,69825297276990),(1043,609136020496080757307890385044),(1044,572025878662799391),(1045,633901773121827542677144805532),(1046,1153061708313116883),(1047,76170776073269245562290324),(1048,1108003719927357575),(1049,67624126308374),(1050,69825297047574),(1051,51682885394454),(1052,34088551882774),(1053,572004985123282975),(1054,9445881522748330311893),(1055,563003285574426644),(1056,1148539965200285846),(1057,69827377725500),(1058,572004987136565279),(1059,9002970490153102114949),(1060,959382182841196677),(1061,1035932930072174726),(1062,77078355904207155763118132),(1063,1067469668241670228),(1064,120960574963893),(1065,1153045214564942025),(1066,9408979022453115945148),(1067,139103590695108),(1068,9076838540038265970854),(1069,1040449725517078678),(1070,572017632124526614),(1071,9003024534998502449353),(1072,9445881522748867313852),(1073,1035941177416278159),(1074,10067443733),(1077,1992383480595044417540),(1078,81919253839900),(1080,140752589652169),(1081,30240126828564),(1082,1153060608197492924),(1083,262470492037476332793191841836),(1085,1139511872942481555),(1086,7933005284632488460420),(1087,631407152995754114171500994708),(1088,68723436593188),(1089,15436677288),(1090,9408695262688423854230),(1091,1652879341253935148),(1092,9445872513898734067869),(1093,9445881522749001294014),(1094,1139527817807241364),(1095,101708449873960),(1096,77078356084374783311388834),(1097,112713432350856),(1098,105015844151461),(1099,101712006660136),(1100,1153060606586618013),(1101,959379434061930643),(1102,571989053461507392895953584260),(1104,1148522920622260386),(1105,101166412488776),(1106,47834460618772),(1107,47832917008403),(1108,1153060608801546448),(1109,950360688727212182),(1110,9445872500154973159629),(1111,1148519070989205558),(1112,382843355748802580),(1113,8523301086745796616327),(1114,1144045712428294318),(1115,1153045213625245893),(1116,9224371956933029240979),(1118,69824827285535),(1119,118207634505758),(1120,83021986971678),(1121,7932928714643804045462),(1122,118209849516195),(1123,1143997327339405366),(1124,1040445326731427912),(1125,74357940935342691024781490),(1126,959379434061930644),(1127,117658213949526),(1128,14362574934),(1129,110510986133649),(1130,14362091606),(1131,69822679760934),(1132,110513267908741),(1133,116553870204983),(1134,1031448573777617060),(1135,74357940935341590908985522),(1136,9445881522749001547998),(1137,77078245444448234050519202),(1138,1139514621721690274),(1139,32989040255012),(1140,1135007169977704471),(1141,572010484829143110),(1142,9335151505515361181897),(1143,34088551882790),(1144,1139514621251829917),(1145,13825794191),(1146,1040432131384615062),(1147,74357940935341591244529847),(1148,9445872502351713706066),(1150,69827377856604),(1151,69822679785510),(1152,1148541614937571473),(1154,8522967772538641989687),(1155,68723033915412),(1156,846763051541692509),(1158,140753461969069),(1159,9445868003702574022860),(1161,1148555905367113890),(1162,454914145604223049),(1164,8412616117598292582454),(1165,563017029335531597),(1166,1153052361860325581),(1167,9002857885867559002276),(1168,1040433780048076967),(1169,1026930671908069381),(1170,76473782494089824541753412),(1171,68726725247059),(1172,563009333223923732),(1173,851279847053607069),(1174,68725651431484),(1175,563000536661000252),(1176,756674562896945192),(1177,9002839869819446468756),(1178,9445872502354264948909),(1179,69825297104947),(1180,572008833883758630),(1181,436895898602676292),(1182,609126650398519927660924878935),(1183,121509256011858),(1184,117656267702335),(1185,98964569841716),(1186,47832447107103),(1187,9445881522749001547966),(1188,572010484829167686),(1189,17046683745),(1190,30240126844950),(1191,1031448573777313925),(1192,47833453846550),(1193,68727664902197),(1194,7674638263315883761806),(1195,563000534983155732),(1196,936843839980814476),(1197,1031445275242373253),(1198,12080021533),(1199,68726725247005),(1200,98966516277300),(1201,16912449633),(1202,936835043887792261),(1203,11275083816),(1204,13422567496),(1205,12214607926),(1206,114360551874702),(1207,139102516822173),(1208,46732801359901),(1209,1008859096780546086),(1210,69827176357919),(1211,122060220833975),(1212,101156613431305),(1213,1135011022027194523),(1214,110513268007060),(1215,67626274054214),(1216,14227873876),(1217,12080390196),(1218,69827377741879),(1220,1099004218328064164),(1221,633901773380108981306104496285),(1222,123151745278007),(1223,15033663584),(1224,140753461944496),(1225,562997787881611284),(1226,1148541615004549255),(1227,562996688168853533),(1228,17047216301),(1229,1103508914581086358),(1230,9076811512392852299974),(1231,1040455223679312073),(1232,633901773896676370955582980116),(1234,9076694401758298259591),(1235,314470321470415540720478142508),(1236,463901001544704022),(1237,12349399175),(1238,1098979476296319109),(1239,140752589668559),(1240,140752589611215),(1241,1153045213625295005),(1242,609136019573626447386241278120),(1243,9076838540034976899143),(1244,12349259909),(1245,1139548160047980764),(1246,8523251547150365376687),(1247,1108012517093662791),(1248,15436677161),(1249,1153060609606852796),(1250,1108012517093875847),(1251,117112082825397),(1252,1022420481855627428),(1253,1022418282630906004),(1254,8781690634858913120422),(1255,118211795779765),(1256,1148548762367180966),(1257,1013430327111630998),(1258,1040457422433992870),(1259,8523224525002509566087),(1260,1135011021691650204),(1261,563009332753956893),(1262,8449437547608159715461),(1263,1148544913942175945),(1264,9445881522747390468275),(1265,1107986125795221654),(1266,1153052361591742640),(1267,8523251547150365401238),(1268,1148541614467727510),(1269,344403642885941658366237708823332425900194),(1270,74357940935336641697374386),(1271,77075810226509984157679766),(1272,9335151509363249086587),(1273,123708548628616),(1274,140752589652175),(1275,1099004218328064201),(1276,81919455436868),(1277,1108016365720871110),(1278,9002970490149545255045),(1279,69827377872958),(1280,1040455222470705287),(1281,69827377684511),(1282,77380661402821425928437922),(1283,77380587570812985120686244),(1284,77380587633871627382128813),(1285,8449437547607555735699),(1286,77075810226508334890238102),(1287,959359089606967336),(1288,1153061708178972848),(1289,77380661434359819607163062),(1290,47832447229983),(1291,7416415365433624952964),(1292,1148541614467629239),(1293,1139511323186765957),(1294,139653279187070),(1295,15302459422),(1296,125357748830262),(1297,125358554284116),(1298,98966516506685),(1300,1153045214564942031),(1301,995412079304810661),(1302,7859263343234412232836),(1303,1026940575633997924),(1304,125357748813876),(1305,138553767559292),(1306,5172640914601027825636779253637282),(1307,824257697989820468),(1308,7181320242),(1309,77078356151936474907336882),(1310,1148544913941913769),(1311,69825297080375),(1312,564567155771016743521914953876),(1314,29140078370836),(1315,9445872510600199241915),(1316,572017632325591071),(1317,1013430876867518665),(1318,9003002017000365400221),(1319,77380661434362020106969276),(1320,1148536116574019785),(1321,1139527817807634633),(1322,69822679752751),(1323,1008928926910300366),(1324,1144034165945630846),(1325,121501739794452),(1326,32947139744644019507281964),(1327,16912310332),(1328,1098999269653364757),(1329,8389484636),(1330,68725651243067),(1331,1040453574143418569),(1332,1040432680737775752),(1333,1148557009711120606),(1334,8389361723),(1335,1153061707843240112),(1336,8523702366),(1337,100616656683143),(1338,1148544913740849353),(1339,108312969494662),(1340,140202833797265),(1341,1013431976714641553),(1342,1040449725718405270),(1343,9408879927316784275625),(1344,1148557009711014095),(1345,262474119626695511910847709250),(1346,9408947493956987895931),(1347,1139532216054038556),(1348,139103322054813),(1349,1144032512986611838),(1350,65894390187793823386845316),(1351,1837529677708247086),(1352,1148553160413692070),(1353,1819512527466668073),(1354,127008761110703),(1355,140204712566957),(1356,981902380337037398),(1357,50583642480708),(1358,9335151509363249086651),(1360,1040449725382860936),(1361,73752887671172173986431108),(1362,139653278924926),(1363,2069021206831636285093404989341700),(1364,1108012515215138985),(1365,47832447107091),(1366,604183655986723406334272274580),(1367,16912310325),(1368,626471411142615977805137330324),(1369,9297978721614351212598),(1370,8412670171246765342852),(1371,74357461319984127709347974),(1372,114362699792517),(1373,8412670175095459225798),(1374,7674750867053080666247),(1375,8523251547150365376678),(1376,69827377872990),(1377,47834460635158),(1378,8117490733720443977873),(1379,1153061709319676109),(1381,69823015346224),(1382,1067478469435760772),(1383,569507430690105025281710424198),(1384,56628540227631),(1385,463901001544548359),(1386,936845489248256133),(1387,130300517253180),(1388,140202431144134),(1389,4949465080691734459407733284421783),(1390,122608969900183),(1391,119859250946199),(1392,727939573918184966781059522583),(1393,101167217647749),(1394,1035945575395221638),(1395,1035950524204638342),(1396,110513268105349),(1397,77380661434355418943291554),(1399,122601385640006),(1400,1139534415078654100),(1402,571997517049125909164161573026),(1403,609136020865038158979241525385),(1404,1153047412648550576),(1405,67626274054166),(1406,1108007568553951415),(1407,118209849499795),(1408,968375087236456583),(1409,7785431311700773118084),(1410,1035950523265114246),(1411,423386199433338911),(1412,126455112081448),(1413,139652338819167),(1414,12349243527),(1415,1099004218327867565),(1416,756691059061342248),(1417,1099008066954502308),(1418,1108003720128938134),(1419,609136019573626447386241253544),(1420,1031445275377049801),(1421,8264965586775809491040),(1422,1153051262080065712),(1423,140752589668553),(1424,215421516141055859897210675204),(1425,32989040254996),(1426,108307734503444),(1427,68726725247029),(1428,68723033915428),(1429,9445881514501254799550),(1430,7785350250756844994706),(1431,5839020087),(1432,123709823778911),(1433,990909029500035205),(1434,67103500524395383366008980),(1435,8449437548707872800916),(1436,1108012517094449353),(1437,9076626847212990808211),(1438,262474118076930293647676858374),(1439,1148544913740783817),(1440,1031427680908943508),(1441,30240126787606),(1442,1040457422434017446),(1443,1153061709118496990),(1444,68727664771117),(1445,9445804952206936891567),(1446,1139536614907412668),(1447,125909182521477),(1448,66498963782544987180384389),(1449,1098999269652856979),(1450,1153061707440578750),(1451,125908377215123),(1452,1040457421158785193),(1453,1040449725517054102),(1454,905324691513852052),(1455,1031441426750709908),(1456,114362699776169),(1457,9335178530960543547549),(1458,1108003719927685270),(1459,1098995421161300116),(1460,1148544913002610895),(1461,84023517582450822507380754),(1462,1099008066954502340),(1463,69827176546359),(1464,123709957996637),(1465,1013427027905642644),(1466,1108007568553951367),(1467,9003074084491283308745),(1468,139103590695076),(1469,604183958513321708272353575044),(1470,563017029469773901),(1471,69822679785494),(1472,1031442526463713481),(1474,139102651064477),(1476,127007486189734),(1477,129757741613093),(1478,968386633316499591),(1479,1153051260871901359),(1480,110513268121735),(1481,7933032307332180639879),(1482,110512261218452),(1483,1153061706299728048),(1484,140204712960220),(1485,122060220211335),(1486,123708548612265),(1487,110513268007062),(1488,1139534415078768836),(1489,1148557009039925461),(1490,8523224525002509721750),(1491,959367887847833764),(1492,108314244595845),(1493,1144037465621381325),(1494,119688268305299409180672066),(1495,98967322140813),(1496,1148548762367180998),(1497,8080475631340185878675),(1498,69826371084375),(1501,1040457421293019305),(1502,1179745),(1503,626471413061253001856599474333),(1504,15089819494550180372486),(1505,563003285440069692),(1506,1013429776953188487),(1507,633901773896676362166604251298),(1508,9335047906772287815708),(1509,563017029805056045),(1511,563000534513369133),(1512,138551150149807),(1513,391858251249369095),(1514,139103590449316),(1515,572010484828921878),(1516,1139537714687156393),(1517,1022438075987951764),(1518,69827377725493),(1519,252559716987521837668862312452),(1520,126459139506230),(1521,9002961468658854166676),(1522,1135008822265348150),(1523,16980418723),(1524,1144037465621504206),(1525,1139536614974202029),(1526,1031442526463664276),(1527,8781690611767021191318),(1528,1071983720276615337),(1529,16912310364),(1530,73752924623208216073109653),(1531,572025879535558743),(1532,2028404386586195586886435954900998),(1533,74357461319992925010313350),(1535,4990044759108665685488665401540742),(1536,9076653871010986516646),(1537,1008926177124515936),(1539,1107989974287311011),(1540,572013781216305199),(1541,122060220588179),(1542,1153060608197394608),(1543,8781690619463803961513),(1544,572004986935435337),(1545,1031427681043259561),(1546,1040455773166313607),(1547,26296055177628833498177540),(1548,89162190343223924555874370),(1549,1648378493358686257),(1550,562996686692458525),(1551,1031448572972146821),(1552,9408979001009685995682),(1553,756674564775927848),(1554,120960574890117),(1555,1153061709118496958),(1556,140203236565158),(1557,963883583378350217),(1558,1108016365720846471),(1559,5192923325716390281004109198852230),(1560,9076766459352336187558),(1561,12349235336),(1562,572013781216305193),(1563,21104030036374498170841165133007650847),(1564,810717758291107892),(1565,626471413061293541944122318868),(1566,117110337503365),(1567,1157564204669730870),(1568,76473007717332334281031812),(1569,423386199232012307),(1570,140203236565031),(1571,118209849516168),(1572,1992383480595245744132),(1573,89618654216292),(1574,140202833854665),(1575,7342533810797765787782),(1576,9408852910117267865652),(1577,1819512527802261548),(1578,981897982156128310),(1579,123155772080159),(1580,1135026966690889852),(1581,1035947774888738918),(1582,391858251249393671),(1583,123615875171906914477318165),(1584,981897982156111924),(1585,1099004218327802020),(1586,1099004218327802025),(1587,125907236135081),(1588,981897982156013608),(1589,563000534983155748),(1590,139647641436257),(1591,77380661429847974045417676),(1592,2028404387190916764624879892971526),(1593,1819512527668027438),(1594,123708548628649),(1595,100066027905078),(1596,119860593524766),(1597,1098979476296196244),(1598,11275567144),(1600,1143983580423577653),(1601,391858252457369607),(1602,1144013269855035447),(1603,905324691513983121),(1604,92369446043679),(1605,98965710602271),(1606,102266461036706),(1607,14315123785353289572356),(1608,25691666153878105062809606),(1609,633902378470275643323539177662),(1611,82473305383045),(1613,941362835119415348),(1614,981897982155915292),(1615,46732935602205),(1616,4612109407376003186714),(1617,1153052361591693488),(1618,55528894382125),(1619,8523224525001905586323),(1621,101716167409694),(1622,1139536614907257008),(1623,571992983060721462096155656342),(1624,10847144930335655264275),(1625,490925348289396781),(1626,1139534415682830543),(1627,348491185633619225716220577145691166810274),(1628,1153060608197492932),(1629,38386973832974678077390901),(1630,572017632124248084),(1631,42372976196676532995588376372647837832),(1632,702641815212294241),(1633,15033860148),(1634,123157382332447),(1636,1139536614974136489),(1637,1108012517094187174),(1638,139103322210449),(1639,77380587539285585618550941),(1640,9335083926778918805640),(1641,995412079304810628),(1642,1148544913941979311),(1643,73751264213558706180432020),(1644,16912711804),(1645,15034024008),(1646,1135000024628928636),(1647,15301640289),(1648,15302656100),(1649,604183958513321706073128992900),(1650,6789217066326187851933),(1651,126458870857830),(1652,139103590326441),(1653,74659618924862195027583140),(1654,92369446510632),(1656,1013431426018943123),(1657,572024227046481959),(1658,9076870067985174896847),(1659,125907840344228),(1660,1153061709118496863),(1661,76473819464162810965336226),(1662,981896882443313287),(1663,9335065932723052249140),(1664,9297978738109106020437),(1666,8486466154740724072582),(1667,127004733988935),(1668,1062975419631083653),(1669,3136216737647807332357),(1670,110512261218325),(1671,135805055565988),(1672,609126650177158998776142250116),(1673,16913268860),(1674,1035927981732978822),(1675,2535563671855448907461402672087084),(1676,140752589496489),(1677,8301998718401944019081),(1678,1153051260737888432),(1679,900820540922560584),(1680,15435874401),(1681,15436873830),(1682,1139536614907412644),(1683,9445872502353862172873),(1684,633901773896676362165463302301),(1685,9371756723147742289941),(1686,10469777436),(1687,1153045214430617799),(1688,77077544414110445611589794),(1689,9408979018605227597986),(1690,851279296895164548),(1691,1153051262482776271),(1692,1278049),(1693,9076838540037124710535),(1694,125359359328352),(1695,16979919011),(1696,1076487319165960318),(1697,125356406538292),(1698,15033876534),(1699,981897982156275784),(1701,9335151509363719110844),(1703,9039904516195933970589),(1704,73753182891143742128267432),(1705,77380329325407001470845103),(1706,9335151509363181977757),(1707,69820151992636555179573303),(1708,74357461319977530706722978),(1709,76473819464162811703558306),(1710,8264961069979492081749),(1711,262463237855265752722788368388),(1712,17046929534),(1713,860291444757594268),(1714,15033761832),(1715,270245118056177705),(1716,1013429776953188485),(1718,7379508363184359145493),(1719,8486313007608073199637),(1720,15301156894),(1721,15302197278),(1722,15436906664),(1723,126458870956128),(1725,15302459560),(1726,139653413142654),(1728,121501739794500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744487,get4 s2744487 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744487 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4475851d11fd 0x200c40287f70a6a 0x12c425c828d0816 0x1f3a000c4790342) (w 0x2e429c85311a32 0x34643e642638c6e 0x18dc13188030a6a 0x605c81a10002)) (q (w 0x23ac221804510d5 0x1be20d0c4bd120a 0x200449281fb11e2 0x177c51e8a951ab6) (w 0x2e46648be70816 0x156427f850d065e 0xe943d042638b92 0x102c21384771732))) (q (q (w 0x30a40da8a10874b 0x15642e48b130c62 0x98c1d2880088f3 0x13fc286832f0f12) (w 0x423c85c90ab2 0x88c38742638172 0xe962ef819b09c6 0xe946ae81450341)) (q (w 0x102c45280b5017a 0x1ee444e8af48343 0x68419b83a5854e 0x2f9c205843f04c6) (w 0xcbc05c8b1302f2 0x17242ac84ff0a1a 0x12944c541a18002 0x98e31b8be70ab2)))) (q (q (q (w 0xd443db84011a6d 0x98c41584910942 0x14340bc81a10c6e 0x2e421184ff1626) (w 0x68600085590b92 0x1e841af8c5f0eb5 0x11dc5cc88191026 0x420588a5084e)) (q (w 0x357a131c09f0342 0x2b4413280b5017a 0x1e84123887318ba 0x27c20588191026) (w 0xb1447382de866f 0xcdc3188b9910c2 0x2f5428681610b6a 0x17240fd8263065e))) (q (q (w 0x98e0d080010ab2 0xb7e5bc816104c9 0x18c443082e71a59 0x15642e481fb1296) (w 0x26820fdc00117ce 0x218417386ed0176 0x7ec40085ef0c62 0x2f9c2ac85c90816)) (q (w 0x285438741fb8002 0x7ec1318795066f 0x2184426896083f7 0x7ec3c4877d0c62) (w 0x42ac85c90a06 0xdfc07741fb8172 0x11464884290856 0x32ec5388443028a))))) (q (q (q (q (w 0x140c20584bd11d6 0x9ac0b08bd481df 0x30ec21582c5065e 0x98e2ac85c90816) (w 0x1884215c51b0881 0x1fe438782ff099e 0x12e6205827f01de 0x188428e821117bd)) (q (w 0x20d402282f911fe 0x102c25e88eb01de 0x3be14680b90356 0x31740c68d5f18e1) (w 0x1e5417c88ff048e 0x12e407787f90ff6 0xa3413180b5017a 0x140c05c81ab0816))) (q (q (w 0x3be0fd81a10002 0x23ac28d89430c41 0x7ec3be84bd0816 0x3be07781a10f02) (w 0x12442508a8118b5 0x7ee4098b990bb6 0x32b412081410da9 0x7ec29a871b0fae)) (q (w 0x2e400081a101de 0x141e2f789a08973 0x15642e4840b0972 0x12e607786370002) (w 0x28d2240c4810fad 0x12045cc8bc9054e 0x7ec29a84b90176 0x2e40008be7087e)))) (q (q (q (w 0x7ee07784e90342 0xb7c62d85b51501 0x91c24884a1058a 0x204c3cc8b9910c2) (w 0xb7e31b85590b92 0x164411b88b518e9 0x15643eb8401195a 0x7ec16f85350c6e)) (q (w 0x2e400081a101de 0x15642e485068903 0x33f461744b98c6e 0x12e46b68c7500ee) (w 0x2e6424884a1094a 0x7ec16f85350902 0x405c840b087e 0x7ee07786370342))) (q (q (w 0x32e437d80f314ed 0xa9c046cd25011a 0x18dc5f38d6f094a 0x129404642df8162) (w 0x236153863717ce 0x342403b8a1716b9 0x14d4153808d1ada 0x2c45f3855905be)) (q (w 0x91c62e8c70811b 0x2a243c742df85f2 0xb7c3cc86e10a6a 0x2d447c82c5011a) (w 0x7ec14682630176 0x140c05c81ab0816 0x3bc31b81a10002 0x7ee0a386de811b)))))) (q (q (q (q (q (w 0x90411b86bf199e 0x1e0429a8777195a 0x6840778637011a 0x605c800117ce) (w 0x23613f8a1b118d 0x200450e8c8718d9 0x3be151819b062a 0x2bac1f0846b18b5)) (q (w 0x18c43a287371842 0x11ac51741a1952e 0x1cdc6108aeb07c2 0x2a5c0d085310e82) (w 0x14041ad8a3b0c62 0x3be2e6825101de 0x98e53480d119ad 0x121415480770df2))) (q (q (w 0x102c4008a1d0852 0x11dc1ab8cb685bf 0x2e420584290882 0x175c0a780010b9a) (w 0x17bc3188b47096a 0x56c0af85268903 0x15cc2eb84810973 0x2e400085cd05be)) (q (w 0x1dc5348ab085bf 0x17343a98a1d0552 0xb7c05880b90002 0x141e2e68ab08903) (w 0x2aa403b83db1855 0x10fc154850714d2 0x2d1c05880010172 0x12e42eb85ef0c62)))) (q (q (q (w 0xb7c24085730bae 0x121444486d685bf 0x120631885ef08ee 0x12d43a880710639) (w 0x16641f484ed029a 0x31ec28382370af6 0x120421480b10552 0x18c42a68be10192)) (q (w 0x102c07782df06b6 0x3be00085cd0172 0x2e40cd840b09c5 0xb7c50d86a085bf) (w 0x405c88f501de 0x1b8403b826285bf 0x102c45289051232 0xe2a131c2a90296))) (q (q (w 0x22cc1b681f70b1e 0x141c06a80c50e52 0xaa403b8a6911ca 0x2294197842908ee) (w 0x1cf43fb85390f96 0x173405c840b04c6 0x7de16f80ef0002 0x29a403b89051441)) (q (w 0x102c1548c7b0a0e 0x2c400085cd0172 0x1dc534850684c7 0x14e43e582a9063b) (w 0x2c4131873d0fee 0x405c82df03ee 0x14c437741f781de 0x15340a587bb19ce))))) (q (q (q (q (w 0x1c4a131c1f70002 0x211449c88eb0a3a 0x12f41318be105f2 0x102c07781f70a9a) (w 0x3be00080b919d2 0x14041ad81a11475 0x23d20d0c2510b9a 0x14c40d08315011a)) (q (w 0x405c85fd0a82 0x9fc077863709d2 0x239452381e2811b 0x14c43a241a18b9a) (w 0x14e468f41f78e82 0x3cc07b869709ce 0x14e429887ce84c7 0x1f3429a880285bf))) (q (q (w 0x23d427382df85be 0x23430c8a1b04c6 0x405c8423087e 0x15cc4e8408d81de) (w 0x98e0ad815f0ea6 0x15dc5348c2b181d 0x14e4451438b83b6 0x328c68d43e98e82)) (q (w 0x15dc5348c0f0b32 0xb8c0d081db046e 0x18dc205843f14b6 0x415483e901de) (w 0xaa44f541db8172 0x15dc4f2838a8903 0x2c428381d1046e 0xfa424082df03b6)))) (q (q (q (w 0x108c21f808d0552 0x3bc31b80010172 0x7c00a832c811b 0x16ec4e1857d0036) (w 0x34945bc84910942 0x18dc046817717ce 0x605c800101de 0x2afc2e182571a61)) (q (w 0xd82046c19b1142 0xbfc37f40b98d0a 0x76e2f8860c81df 0x2374620803915e1) (w 0x2d321c5c4ff0686 0x2232240c5590642 0x10d225cc0cb0832 0x282441e44e78072))) (q (q (w 0xa82283c5cb0bde 0x13fc46e450b848a 0x15061eb80948a37 0x172c2b283490a29) (w 0x25d42678afa8a2b 0x73e0e7830a8afb 0x2ffa10dc21b03c5 0x253a185c19b0bbe)) (q (w 0x24f22c7c4ff02f2 0xbbc2b585290a2e 0x138c2cf88250c36 0x1f12271c5df097a) (w 0x118a2cec32d0652 0x118e26284110bd6 0x99a2f5c3b506a5 0x170c55f42498492))))))) (q (q (q (q (q (q (w 0xd5c2b582ef0a5e 0x110c223885d104a 0x100c1c8460f8bbe 0x20946ab46578686) (w 0x11c223465b897a 0x23fa346c0ed0512 0x34a2350cb7f15c2 0xdd2362c5cb0956)) (q (w 0x14ac29383dd0036 0x17c421d89210692 0x172c2d985bd0be6 0x7c19346dd89fe) (w 0xd3c1a483a90036 0x1cde0cd84e28df7 0x160b381630009 0x1c2a3adc57d0e1d))) (q (q (w 0x91c002457d8afa 0x7a002c27f013e 0xb9c44c47659172 0xade15b82e88eff) (w 0x110a048c09106a5 0x199c35044118822 0x6b40c846678cde 0xb3c091826514aa)) (q (w 0x18f432686650182 0xbe4123828d0c72 0x1934060412391fe 0x310a0d6c28d0c72) (w 0xbe432d46398826 0x312420984428d43 0x341c4754413835a 0x235c4128621030a)))) (q (q (q (w 0x11023e2c2f9097a 0x4f438347fd936e 0xa9c0798ca6902f 0x1d6e071875a9057) (w 0x1ff641287fd0c41 0x20f606380d70e51 0x2e82426c5e312e9 0x7c1d4832b064e)) (q (w 0x1c741fe801b002a 0x127443884fb13ea 0x1b4086471d8c6e 0x21761538caf113a) (w 0xefc02f81d50109 0x41c20b8729023e 0xb4099812d086a 0x1bb4069896f0972))) (q (q (w 0x2982016c2c5059e 0x58430a826b0b7a 0x34f42ac8b130642 0x1652016c5cb005a) (w 0x13fc2ac8d5119ea 0x129c60185751a7a 0x10fc42e802d092a 0x1d6c2ef873d0b96)) (q (w 0x1d6e33a8a8e805b 0xb43ca883b0e1d 0x9940138122805b 0x2002091c2471646) (w 0x1df2016c71d005a 0x15f2016c02d0e3a 0x32b41a8457d81c6 0x14346a884a1007a))))) (q (q (q (q (w 0x172427f84811626 0x1d7c29d884f0fba 0x17f421f857d10ba 0xb43f387db0e6a) (w 0x22f438544818002 0xb43f384810f22 0x172458944818002 0x125420b84328afb)) (q (w 0xf6c1ba483b8b96 0xc862ac832090bb 0x171a188c21f0621 0x141c28082e9056a) (w 0x324c24a84171732 0xad62f785cb029e 0xba62b081f50b2d 0x15ec30886c50569))) (q (q (w 0x172c6498947092a 0xf5c17442b58bde 0x32e42f886fa85d3 0x2c433c450788e6) (w 0x165a2b0c5cb0876 0x19e61f88cb507c2 0x176c57582e911c1 0x135c5a342e98af2)) (q (w 0x219e1f6838e8d8b 0x15343e5836500ee 0x263a434c7f70a72 0x129c601486b8956) (w 0x2e3c0f1486f892a 0x16ec2f98cc9191a 0x2e82283c5070ab2 0x25bc15b48718656)))) (q (q (q (w 0x215420b81ff10a2 0xcaa15bc5cb093a 0xb8c0d048558752 0xb8e48688a08343) (w 0x1bf2180c3010ce5 0x14ec4b34879828a 0x22366708d3d1113 0x8441e886a906c1)) (q (w 0x24dc14288eb0a3e 0xbe407688250c42 0x220a1e8c4bd17ae 0x97419085610686) (w 0x21d423985bd0b96 0x281c138843a8ac3 0x10f467642718b96 0x1e0221dc5610eaa))) (q (q (w 0x21d42e583210a6e 0x354a21dc43b0ac2 0x34fc44181a10aea 0x10ec13883430df6) (w 0x16cc2dd85bd0be2 0x10ee2ac847310ea 0x10ec0a2814b150d 0x8e40f1443b911a)) (q (w 0x9741908d768473 0x10f6446843b0b96 0x1df413883430de9 0x156423985bd087a) (w 0x9c621d8763111a 0x14f42c883ed0f95 0x10ec4358270887b 0x35dc2ba843c84e3)))))) (q (q (q (q (q (w 0x9c443a886f0ec6 0x9c644685590876 0xac221dc6390359 0x5437d801f065a) (w 0xac625384950036 0x41221ec0730721 0x29c440c456180be 0x21ae4448cde8d53)) (q (w 0xd0c3e18c251881 0x186c10a85709113 0x110c02286828ae3 0x34c21a488d8882) (w 0x1f5c37c83430956 0x1bc45bb86e6913b 0x33b429b853d0296 0x227e43585590b96))) (q (q (w 0x1eec190884d16c5 0x15642e588bd0eae 0x9c4318876f0dfe 0x34c2c6888309d2) (w 0x2136435889f0956 0x1634426853d12d1 0x21ac44f84ab01a6 0x18c4064871a8b1b)) (q (w 0x18841088666909b 0x48c47f82f9059a 0x1c4a091ca7105e6 0x51438187370a6a) (w 0x21ae1a18b608ccf 0xfec41d83ef1939 0x1b9c35a834310d6 0x31dc5c88cc087df)))) (q (q (q (w 0x25f461980d701a6 0x39c0eb43fb80ee 0x227e178866a83af 0x23b2459c2a901bd) (w 0x21c38348b58b82 0x25425584b90c26 0x1dc120840500d2 0x1c2437e8bbd0dae)) (q (w 0x1b9a034c14b0b96 0xfea043c7771166 0x19a225cc9691956 0xa6c1c646138d0a) (w 0x163c03b8b570686 0x19a629887108537 0x1a161dc83b50a19 0xa6e28d81590535))) (q (q (w 0x1be425586dd16c5 0x99405882c5059e 0x10fc12388730f8a 0x1b762c684ff1992) (w 0xc723e2c5b51115 0xaa41be80d91146 0x1c1428e8446863b 0xe3c02a8ae4888f)) (q (w 0x1d4403b840512da 0xf4444e405585be 0x16341f784ab1732 0x1a3431c812287df) (w 0x91c5cc8813097a 0x437887810956 0xfba091c58d0356 0x1540a581230a6a))))) (q (q (q (q (w 0x48e21f858d029a 0x5143cc85350971 0xfbc674812287df 0x5342c6843f00aa) (w 0x48e0a28a1e80ab 0xdf41e8884d00d1 0x1a60a2858d0246 0x58436e86a10f11)) (q (w 0x11e42ac829b1626 0x1c0c2c685cb00d2 0x1bba034c055028a 0x37c04383d18a72) (w 0x2f6412e82a9063a 0x16340a5805500d2 0x6c45a8a5280ab 0x20ec1c683d506f6))) (q (q (w 0xd0c2e5807710d6 0x2f9c1d2850c80d3 0x21e2ac84ff0b1e 0x9fc16f82a707f5) (w 0x358a06fc58d00aa 0xad417482b103f2 0x18c45cc88610956 0x2f9c2ac85cb0bb6)) (q (w 0x204c29a87d68563 0x163413f8666856b 0xac415a896900aa 0x10fc274805501be) (w 0x1e0429a87768563 0x10fc03482b085d3 0x712158c58d01be 0xb744728c8d0326)))) (q (q (q (w 0xac415181771826 0x1542c680df17ce 0xac639b8a1c81bf 0x60c2ce80d712f9) (w 0xa9c41583e90562 0x163402a80df062a 0xfa407b859c8307 0xa8c07088f51056)) (q (w 0x163402a80df0306 0x172c21f80df010e 0x35dc02ac0550b1a 0x167c40f40878e3a) (w 0x1c3a06fc975099e 0x34d430a4183928a 0xd9c00d85650a2a 0x1cb40318bc50712))) (q (q (w 0x20ec2e58c250f86 0x10642e085bd0686 0x1c4a158c49d09fa 0x15419b4315827a) (w 0xcde02a854c863b 0x19bc32281d715a5 0xcda0ebc2f118a6 0xfe400a43378e3a)) (q (w 0x141c4dd436787da 0x2bc21d2cbe7093a 0x18cc4fa82b70df6 0xfa65d18567093a) (w 0x6c37d83a910e1 0x27d415b80c701ae 0x159424e863307d2 0xe9215bcba30ace)))))))) (q (q (q (q (q (q (q (w 0x1a43e543a58c6e 0x21c19b8535074a 0xcda034c43f00aa 0x21c03487f9074a) (w 0x2d4c394406980aa 0x16c1ba4087907a 0x76a19bc5250a4e 0x14a4601858b0b0e)) (q (w 0xdb40ce8893071e 0x1dc4378c25010e 0x1f2c69e85cb10d2 0x1a402a87f70a72) (w 0x177c0e040878e3a 0x1cc20e0c19b0546 0x6b20edc7410a72 0x14f43b142a38132))) (q (q (w 0xe9602a87cb00aa 0xc743ca82a70119 0x15439e877d005a 0x1a404384ff1992) (w 0x33440308728811b 0x163c04682a90a5a 0x1a40438055074a 0x15415b802c811b)) (q (w 0x26ea016c08700d2 0xb424e88510b7a 0x71a016c08d010e 0x78c4e28517043a) (w 0x95412983271242 0x182413840558b72 0x14341c5808d9112 0xa6c27f85cb0686)))) (q (q (q (w 0x9c6016808700d2 0xd0c28682b10119 0x1a414d84ff0b96 0x9c412e802d010e) (w 0x1dbc17c8756805b 0x19ac163826480d3 0x6445ef866502d6 0x229c14380ed194a)) (q (w 0x70a043c24711de 0x5d467282350d22 0xaa4038801300f6 0x1f4453f87ee811b) (w 0x1da43cd8819101a 0x64607d885a82d7 0x1f4211ac1450e29 0x28f423887690a7a))) (q (q (w 0x8d43fd42718ae6 0x20341388804846b 0x9c63cd87ef1032 0x9c429d853902d5) (w 0x19ec0c2852082d7 0x151c2a28357089a 0x120c302427189b6 0xac620a84528537)) (q (w 0x27a215bc537112d 0x8d407d8a1904e2 0x1e6c40c816b056e 0xbfc38a416b8fde) (w 0x8d62a285490c3a 0x27ea138c41d15ed 0x16bc22942b78aea 0x5ae11a816a863b))))) (q (q (q (q (w 0x7f211acab9064d 0x7441cc83f90b06 0xe2e4ae86de83fb 0x254a0c4c1870311) (w 0x11fc0d643a58aa6 0xa3431f868b175a 0xfa607d82a0835b 0x6921f7c3b10aad)) (q (w 0xfee293852500b6 0x1c2a226c49109e9 0x11fe3748479827a 0x1dea255c13d0dd1) (w 0x1a6a25cc7790002 0x114a27ec02d0002 0xcaa283c4d906c6 0x141c07f8c0b1572))) (q (q (w 0x13642f083eb06c6 0xc9c546878481ff 0x145600d801f002a 0x148654c80010f45) (w 0x177422985c10a5d 0x113626a844c8a5f 0x139218ec5a90639 0x11ae22a845908d6)) (q (w 0x15962bf836f1761 0x18d42f6885d0c55 0x2b0468384408b1b 0x144c01981c68b97) (w 0x1cc3bb460982f2 0x12b438446338d7e 0x16c61444ad821e 0x126c21946458bda)))) (q (q (q (w 0xb5c6b346678df6 0x104e21d84128cd7 0x8223dc47b072d 0x120c244869b02ae) (w 0x514383415788ee 0x1e4c00087908cf7 0x1c164c087da8dbb 0x67c3a5822717dd)) (q (w 0x26ac0d3471583a2 0x16841d285108e6f 0xb44135826702c2 0x29cc035859c874b) (w 0x20ac153819b0392 0x401687da8b3b 0x56c0af852a8e83 0x1ce42ee83690e97))) (q (q (w 0xe1c41882348f87 0x8d61b485dd0db2 0x12e63bd802d0971 0x273240fc4930751) (w 0x1bf2418c15f02b6 0x15642be483b85ee 0x20f615388c48afb 0x1d3c0ac857d03b5)) (q (w 0xfa441d86b283b7 0x4c0ae801d05de 0xfa60ad85dd0032 0x98a40fc4a3103d) (w 0x1774293856b13fe 0x76c1f4815b02be 0x645fd41db8e8a 0x1c1a1f4c15f02b6)))))) (q (q (q (q (q (w 0x177c3a986b3117a 0x76c39c83e90bae 0x7400c80130e8a 0xfa634484d283b7) (w 0x1cf2269c3ff09e5 0xbe4359468990f2 0x98c45182a713fe 0x4c00e853b0e3e)) (q (w 0xbfc37e42638032 0x98c4ff8c4a909b 0x312a42ec74506fa 0x1d14131885d109a) (w 0x1f0a131c1db06fa 0x15ac131874f09fa 0x1d1400c8013003a 0xda4418426383b6))) (q (q (w 0x1d3c41086fc9063 0x64418873909fa 0x1acc3a28013003a 0x4c00e85270bbe) (w 0x1d140af815b0032 0x20c44e886ae9063 0x56c3a281db04c6 0x64009801d02be)) (q (w 0x98e46e81f683b7 0x76c28c815f02b2 0x75c4848bce8e8b 0xc6c36d80b5004e) (w 0x2c8c1238ad111ce 0x1acc04282d1132e 0x8ac120872d05d6 0x228c0e382a9054e)))) (q (q (q (w 0x7dc38f8cf700ee 0x1d1439a840b0a6e 0x77c0ad815903a6 0x76c28c87490e56) (w 0x4c00e84fd0e9e 0x34120ebc37d0032 0x14dc197871f00ee 0x10fc28c8019114a)) (q (w 0x98c34d41df8162 0x57c0ac81d703be 0x4c00e81db0a32 0x14d434c41d78032) (w 0x4c00e81d703bf 0x11620ebc1db0032 0x178407d8977160a 0xaa44514263882a))) (q (q (w 0x13f629a85370e3e 0x1c1c395c1410d75 0x76c27e87228e8b 0x17bc31889c289fb) (w 0x20f429b86948e93 0x4c00e86b103b6 0x128c05548318032 0x2d405e800c8157)) (q (w 0x33dc398400d848e 0x14640ac853503ee 0x1cc641d831a83ef 0xaaa0fbc1f703b5) (w 0x154241dc109172a 0x1cc04a808b07be 0x77c0ec80190806 0x5140a0873d0d76))))) (q (q (q (q (w 0x76c398822b0dfa 0x4c0eb88310d66 0x113204ac01d0032 0x32d20ecc3a90c6e) (w 0x1a2425281d909b2 0xb44167874f0db6 0x1ac427e81f7012a 0x64009801d03ae)) (q (w 0x75e2078428812b 0x26220ecc3d506ed 0x10d20afc15f02b2 0x123c27a41db893e) (w 0x34bc1ba41df89aa 0x126c24783a883ef 0x13f62e78438881f 0x2dd2344c8170041))) (q (q (w 0x13545ba46bb89b2 0x17dc1d58bb08db7 0x2d1c2b985bb0bea 0x167c22243ab8c6a) (w 0x1cc606b84388dfb 0x205e06280d50d61 0x1ac23f8c0f70fe1 0x1ac2418c0f301ee)) (q (w 0x18e241ec06100d6 0x2072426ccb11832 0x21a6000885d8906 0x139a15bc36f056d) (w 0x156c28644e7807a 0x13fc60a876e90df 0x21c63eb82b50a7a 0x21c43b781790d5d)))) (q (q (q (w 0x1e82438c7d70a7a 0x2d5c43986af0cee 0x2c420a81610cb2 0x19de3f38bed0072) (w 0x19dc3f380c710e1 0x11941ed86fa90e3 0x177443cc7a708b2 0x10dc01e8a8b056a)) (q (w 0x173c20a87530872 0x19de43886770fce 0x21c62ee841510f1 0x5243ccd3b156d) (w 0x2672444c4a9092e 0x2a92445c5dd06de 0x116c3db48978cee 0x13542478b34913b))) (q (q (w 0xcf450e48a3882a 0x116422b83db0f6e 0x1ede45184150b52 0x1edc5b3889d1545) (w 0x1ede01e84151146 0x227620a885b06b5 0xe641ce84e508ad 0x227455183530b52)) (q (w 0x2a2c01e84150f6e 0x31c3574353807a 0x10542ee845906e6 0x19dc1ad8353007a) (w 0xd4e01e8a8b0fce 0x2164232809d17b5 0x12c0dc8a590d5e 0xe341f683f90062))))))) (q (q (q (q (q (q (w 0x29f41b48a67070e 0xd4c50e835b0bba 0xd4e3f38677112e 0x1f02272c49b0e5d) (w 0x294094467789fe 0x11a408f47b7813a 0x11a61238b28823f 0x110242cc0630d5d)) (q (w 0x216244bc3c90796 0x14f455287d716ae 0xa9c08248598ede 0x43a44ec7a1118e) (w 0x207423487890552 0x204a44ec89d005a 0x16dc2e0818b10f2 0x1ccc428894500b2))) (q (q (w 0x231c3dc82ab0e36 0x127c0878107086a 0x62e3b780d30ea6 0x139c399c49f0e4d) (w 0x139c0c5872689cf 0x14f43eb418b8fea 0x139c42c818a8e4f 0x62e6b087e706a6)) (q (w 0x358406981611139 0x4ac4bd813289cf 0xd40ba81710257 0x3584069802d09ce) (w 0x1c6a01acd610e66 0xd403886d50282 0xd4c3fa87e70316 0x5c626a86c2806b)))) (q (q (q (w 0x1cc20c5c3690f09 0x125c21b4353868a 0x76e06981da89cf 0x28b2398c49f09e5) (w 0x2c3408784370066 0x3364399c49f03b6 0x216631a8a6e8ea7 0x5244ec0f508b1)) (q (w 0x3182451ca8d06c6 0x22ce23283d7076e 0x2dca45aca030e01 0x123c63048bb8692) (w 0x23760a08700918b 0x23d61ce84a316a1 0x41a47cc7211915 0x8a404548fb819e))) (q (q (w 0x240e0a386be8453 0x1c0246ec8dd0d7d 0x1cbc63048f991f2 0x242611381e2920b) (w 0x2412485c4eb0c41 0x241622689b119fe 0x24461f883fd18c1 0x166c2cc82011211)) (q (w 0x26fc22049098566 0xfe457c49179582 0x2be12d80ae9233 0x62c4cf833d18c1) (w 0x2312490c4151116 0x173c58c8b8110be 0x231620a89210962 0x199e2e7866718c1))))) (q (q (q (q (w 0x123c0b8809d086d 0x30542c7872d0cce 0x13fc44585cf0eaa 0xba4518853d0bba) (w 0x199e20a88c50eee 0x28422b846d0b8d 0x29c2e340a1813a 0x10dc21c846710e2)) (q (w 0x17742e784150142 0x177415b40a189fe 0xade2ad8b6c814f 0x29c63084398df6) (w 0x30542c7872d0142 0xba429e84ff0eaa 0x119e2e787230eee 0x299c1b488b3070d))) (q (q (w 0x125c0a486de88db 0x10141fc86bf18c2 0x1d544358b191702 0x2c6423687810a6e) (w 0x2a820a4c4670686 0x12c46a18c9b00ee 0x1df20a4c1491462 0x2820a4c1490cce)) (q (w 0x1e2c1bb40a18022 0xf94114437795b2 0xf9620082e88453 0x12941f989030dbd) (w 0x12644b044679986 0x33fc3be83b718c2 0x178457e446788ce 0x17b4322837488db)))) (q (q (q (w 0x318424981fa8b1f 0x101c35f83b707d6 0x289442141fb9986 0x24441d584930f12) (w 0x7ec3bb853d0eaa 0x1e1c45984770e46 0x7ee66183e508ce 0x185a1f2c5dd0561)) (q (w 0xf661ec83d5105a 0xa1c4d385a51235 0x119e2f282f916de 0x1842047c067011d) (w 0x19f22c2c6150b0a 0xda422a46118052 0x1b7e0368b028ccf 0xf12396c3991755))) (q (q (w 0x29aa1a0c3410102 0x21ae2bc84e10bb2 0x187a198c3311275 0xdcc5ad45718ae2) (w 0x96407e829c90e3 0x35c4fe48b38bc2 0x240e0698106918b 0x1b4a488c5dd08ad)) (q (w 0x187c5608215055a 0x136463046d38bca 0x18c4563492189aa 0x2f1c11388e0924b) (w 0x86a470c5ef0c52 0x33c47a49378576 0x13fc664493b8022 0xdc1df8350927b)))))) (q (q (q (q (q (w 0x1ddc06886e6806f 0x18942fb8c8c877f 0x3cc34d45f78b32 0x7d410d495d81ee) (w 0x16a4548421b8566 0x2b7415049618b5a 0x177c0cd85170a52 0xab410a888692eb)) (q (w 0x13145da829f0ae2 0xdb440742158bca 0x107c46542ad8bbe 0x237e20f88de9197) (w 0x94413b82910c95 0x2411382a08523 0xdd2113c5df033e 0xf74325c01f13ee))) (q (q (w 0x5c2e884ff0f82 0x9da4bdc41f083a 0xa3e12882b3051e 0xd444becb39003d) (w 0x9b4289850f077a 0x13fc2ef80ad13ce 0x10642de80110ba2 0x2a620f80a9083a)) (q (w 0x2a4147897b0a4d 0x174427f85df0146 0xf7407e864a8147 0x5c3e085270542) (w 0x28c2e382bd0bf2 0x17442ef84ff04a2 0x143c1de897c8153 0x279c1378bf50a26)))) (q (q (q (w 0x2a414880cd013a 0xafc15c85f9057a 0x13fc2ef80a30b8e 0x9ea051c5d104a2) (w 0x5ec2878201018a 0x94427f819f03c6 0x2a6051801d0ba2 0xa740f1826f18c5)) (q (w 0x1744128809d044e 0x13fc05480a3003a 0x80413d409d8bbe 0x2b62e8817b0a1e) (w 0x78a07eca030e1d 0x2a404e80ad1996 0x13fc2ef801d0146 0x2fd44ee401d84a2))) (q (q (w 0x2762e8817d183e 0x9ec0f1842113d9 0xdd45fa855d0746 0x3c0be8c1f0a1e) (w 0x334c28640a38ba2 0x23942ac8d5b0b0a 0x1f042938059044e 0x9442ef82ad0346)) (q (w 0x2a627f8beb0ba2 0x2a42ac83270a19 0x13fc04a82a5013a 0x27600e85d104a2) (w 0xca2054c7270edd 0x240ad81a30146 0x13fc2ef85270a4a 0x15cc051c01d04a2))))) (q (q (q (q (w 0x2fd415683268403 0x5ec05685130076 0x742e8825109fe 0x1f0415289a48077) (w 0x94427f85df0346 0x186c2678706815b 0x1ac435786ab0bca 0x28c2b5801d015a)) (q (w 0x2763d58201013a 0x6a051c5d1161d 0x171c20b86fb10de 0xdd402c82a1057a) (w 0x78c2e882510a46 0x25427f8a950146 0x2b62ba85df013a 0x806289894f064d))) (q (q (w 0x2eec34a853d0d31 0x14ac0d1820102fa 0x13fc2e8801d015a 0x2b62ef809d012a) (w 0x68c194817d0401 0x174427f85270a4a 0x177c04e8095003a 0x14342c383868347)) (q (w 0xab460f83430652 0x27404a81a3015a 0x27600e85d109fe 0x741008a77139d) (w 0x2542e884ff013a 0x177c1b9880e815b 0xd342ba80148347 0x14f434a4201864e)))) (q (q (q (w 0x1ca40ab88fc844f 0x1aac11386990a2a 0xe6c1d08d410ab2 0x144c286817d0aa6) (w 0xec0f186410402 0x2eec292874b033e 0x174412885df0a56 0x2740d180ad003a)) (q (w 0x19046ac415789fe 0x5f4289834d002a 0x9442ef803b0652 0x68c056801d0ba2) (w 0x2740ab836f09fe 0x5640af8b7a803b 0x55c1b4801d0026 0x13fc04e81a3015a))) (q (q (w 0x36c01f40138ba2 0xee07b89d6803b 0x9444998a0d0625 0x2763d28264807f) (w 0x2b636681410e1d 0x2ebc1e240db827e 0x103423e8ca082af 0xf4c23086a682b3)) (q (w 0xc6c30f861d0416 0x254c1d985fd14be 0x57e16888430bca 0x806247849b18d1) (w 0x72c105c2571129 0xa9c03b8ba5052e 0xc9c1c642278b3a 0xfe41c8426d8652))))))))) (q (q (q (q (q (q (q (q (w 0x89a147c33d04df 0x184c10642278336 0x28ac2be429186c2 0x24aa150c55916da) (w 0x2d044178527032e 0x17440bb8bf519d6 0xa2215ec2a909fe 0x221a106c287041a)) (q (w 0x180a15fcc1b14aa 0x7ae169831b03d6 0xd3617c82d50635 0x177c02982210349) (w 0x14e292852907ce 0x23b21b0c0fb1061 0x106c36d43bd8b92 0x107e20e889c881b))) (q (q (w 0xf62210c41509f9 0x172419043d989c2 0x11862d98cfa8643 0x242227ec01111e9) (w 0xb6460e45238436 0x11e02382908b0b 0x19e2148c5450eb5 0xea428a45878c6e)) (q (w 0x56e0ad82348753 0x163201fcc7b007d 0x2d9441342358c8a 0x1560ae80548a2b) (w 0x1b4a006c28d0019 0x14d4408415d94e2 0xf43df458d8faa 0x89c2ce8a170b7b)))) (q (q (q (w 0x19a438945f980ee 0x204429888088c27 0x192e20088588c37 0x19a63c785350f31) (w 0x15242a387830f35 0x1b4e59283a48cf3 0x2c9c63585531715 0x1096168832f084a)) (q (w 0xaa419789f904f1 0x2d640518c1f00aa 0x15627f85d102ee 0x23a236dcc5f1149) (w 0x109c22084cb175a 0xd5c1978ac30cf2 0x102c0008c75173a 0x1a3c2ce828d0e4f))) (q (q (w 0x146428181ab0a7e 0x1d2e1be809500aa 0x1e823adc4d70755 0x7c3ad87890db6) (w 0x16741368365065e 0x31d45ce8b4f0f1a 0x1a7467b874b00ee 0x146428181ab0a7e)) (q (w 0xdf404a828d00aa 0x207423487a08d3b 0x441587270f12 0x1dc3c6826c8db7) (w 0x1b6e14686db012a 0x1b6c42c81b51851 0x100434e816102f2 0xdf40d5853f0d1e))))) (q (q (q (q (w 0x15602a85190a06 0xbbc071850b0b4d 0x102c2f289ff1586 0x151c1928a828a17) (w 0x2ed42f2850b16fa 0xc9620584410996 0x55e2ad815719ed 0x177c20582230e31)) (q (w 0x1842111c00109fe 0x14fe213842914c6 0x12d426284cb16e2 0x88c2f28b7d122e) (w 0x10041be840b0bbe 0xada111c4ff0a06 0x468044cb867e 0x1aa444642238446))) (q (q (w 0x14fc23b8b310a8f 0x1a3e23b8b308c23 0x1464200837d0c21 0x152c2f28b7d0c32) (w 0x7c410a469d8816 0x1a741ca86490fc6 0x140c20582230a96 0x1a8c54d42158a32)) (q (w 0xe4c23e86490fc6 0xca42f642238816 0x296400f801b002a 0x12d4583871a8727) (w 0x2cfc02987a1072b 0x10046a0839306ca 0x85404a805509fe 0x149c10c83fa80a7)))) (q (q (q (w 0x265c37c469d8b2a 0x15cc40e87890d47 0x17440ab84a30d3a 0xcfc2ad84cb0b52) (w 0x1004205800100a6 0x14e10a805509fe 0x1c5a354cd2b0851 0x11dc25186a90ae6)) (q (w 0xe4c19f855b02ae 0x14c00985df1672 0x15427f84010816 0x1b12029c215012a) (w 0x2eca02ac6350bea 0x231c357815784b2 0x207436980b1169e 0x13fc156827f0002))) (q (q (w 0x85402980550f12 0x4c3c486a30026 0x14c02a881d0816 0x3582351c001042a) (w 0x1aa610a805300aa 0x124c200839509e5 0x1a8c3d086a9072b 0x14e10a805300aa)) (q (w 0xcbc37c848d084d 0x20743d08b9d072a 0x85620580011afa 0xcbc02c88651149) (w 0x1dc63a8b9d06f6 0x152c29f4395887e 0x14dc38946a396fa 0xe5445e86ff0d53)))))) (q (q (q (q (q (w 0x11021cac0530746 0x152c1ab853f0d1e 0x14dc5be875718ea 0xe543cf87990bca) (w 0x10041be840b0002 0x85422f80530a06 0x135c626421580a6 0x24fc2784215842a)) (q (w 0x10042058b9d072b 0x7cc1ca85108d1f 0x254450855d163a 0x176c2fa84d70c52) (w 0x2e7a1cac4010c6a 0x2d845f286c58f72 0x204429b8b4f0eda 0x1b6e13f84010e9e))) (q (q (w 0x2541a382a70d89 0x35f2362cb9d042a 0xe5429b86c51846 0x14c10a86db0816) (w 0x152c30846c58002 0x1b1440985e516fa 0x102c00083950db6 0x14c281840106fa)) (q (w 0x2b0210ac21508be 0x228450243958856 0x18464508c008857 0x1b1600080530db5) (w 0x1b6e3cf88bd0e31 0x2652362c0010d8a 0x2e743478ae7067e 0x207431a843f18ea)))) (q (q (q (w 0x204429b876d0d8a 0x10aa347c0530002 0x254450442b8bb6 0x31a423b81548d8b) (w 0x35f4197833f084e 0xe541ab8c750f0a 0x854029840b0882 0x2dc238bc5370d1e)) (q (w 0x1bfa393c4b50802 0xec430382d5182e 0x2b0c1bd83c70a7e 0x1efc1ab8063084a) (w 0xcbc0148b9d0f0a 0x1c5c3938429084e 0xdf4205843f0446 0x14dc34780530a06))) (q (q (w 0x22940718d0c86f7 0x2e741ab832f1586 0x1794351471798ea 0x1c9c58f86351afa) (w 0x14c38b840b096a 0x1a3c1be85030446 0x122c1e3888c8e4f 0xcbc19f842718b6)) (q (w 0x1c9c22083570f0a 0x140c1be840b0446 0xdec406868f042a 0x141454d405380a6) (w 0x85623e87e30446 0xdee02987171ae9 0x2df42a384cf1ae5 0x102c10a85e50a96))))) (q (q (q (q (w 0xdec28c805306fa 0x14ec3b6468f8c32 0x2bbc27847279012 0x164423783c106ae) (w 0x2a942b98635121e 0x108c38b87270d1e 0x14c200840b0002 0x864293405386f6)) (q (w 0xdee2eb85bb1226 0x351c1c98539145d 0x15448683f107fa 0x74c31a86190ae6) (w 0x212c149862883a7 0x135c0e381cd0352 0x3c00a80330bea 0x166c1f883fd06a2))) (q (q (w 0x8f42ae8c6702e6 0x7440e9888305be 0x50436841d38c6a 0x1c4c1fe8af90482) (w 0xa4e44182df18b6 0x15cc4ba82351af5 0xe4e0a086c6846b 0x351c1fe8af90482)) (q (w 0xb7c14985350e12 0x137426b82351106 0x25421f842b0d8a 0x108c02981d30c6a) (w 0x1c240758446846b 0x1c4a149c0530a6a 0x14c3348293160e 0x287c5838a208527)))) (q (q (q (w 0x12d426e82930b1e 0xa4e11a8053087e 0x18ac6bd8cd51225 0x2542b983ab168e) (w 0xfc41f343ab8c6a 0x156c0da8b7a888f 0x432237c5910b32 0xff41a88513036e)) (q (w 0x18942d485b508de 0x244c007804d00ae 0x18ac211821f0352 0x124c04e41b78c6a) (w 0x4ca237c2470002 0xbac08c88730162 0xba423781ff0576 0x1894687816102ee))) (q (q (w 0x6c1a880850bea 0x41f883fd080e 0xeac33482df1106 0x18d4315882d046a) (w 0x108c02981d30526 0x7fa00bc00f002e 0x2c4094411988de 0x13dc21184b310e6)) (q (w 0x5840bb82e90232 0x16d41a880850a26 0x156c12089370b52 0x16442cc85f70a46) (w 0x220c000800f002e 0x8d41d5866905be 0xa4c31a862b105a 0x108c02981d3012a))))))) (q (q (q (q (q (q (w 0x316c29a8d46802f 0x89412080888233 0x8961f883e70b32 0x27612380010139) (w 0xe9c04e846f0ec9 0x5840bb817905d2 0x46433482df1106 0x36040ff409d80a6)) (q (w 0xcbc1a88609126e 0x16a42da809d0a26 0x89408c85f50c4a 0x6dc00b8379123a) (w 0x102c21f862b105a 0xb7c4418635012a 0x108c0e982930756 0x1bc200bc053046a))) (q (q (w 0x1c6204ec6e70a6a 0x102c0008997142a 0xdc09841b7813a 0x7fc2e08bf50a26) (w 0xacc15d84931a9e 0xba41548692806f 0xb7c4418037036e 0x15e408c82350cd2)) (q (w 0x78c15982930756 0x108c0e980170af6 0x4ba01bc053012a 0x6dc2378901010a) (w 0x5840bb817905d2 0x220c15d82b3006e 0x78c11a866905be 0x15e408c80950af6)))) (q (q (q (w 0x74c14983ab002e 0x6da01bc0530846 0x272042c053022e 0x7fc24988730176) (w 0x5840bb82e9010a 0x8d433482df1106 0x15e408c857b03c6 0x28142db83ab002e)) (q (w 0xa4c21181d3006e 0x21631a8053012a 0xcc2c4800f159d 0x214687850f06a2) (w 0xdc50285a90b6a 0x220c11a8635012a 0x74c14983ab05be 0x5c2bd80530846))) (q (q (w 0x18d41fe84f6802f 0x21ca01bc293002e 0x5840bb82e90176 0x128c1dd809d0a22) (w 0x19a400b855b006e 0xa4c1d5888305be 0x14c21181d3046a 0xde0888462802f)) (q (w 0x21651c8a830b4d 0x17445ac817719c5 0x15ac285411189fe 0x2eec5f885df06ae) (w 0xcd45e088a4822f 0x45c33c878f072e 0x172c5be854b098a 0x92c2d185a10816))))) (q (q (q (q (w 0x2f9457a4117851a 0x421f81170f3e 0x4440ce80410032 0x2bd208bc423001e) (w 0x46621f87a1054e 0xd5c2b5832517c9 0x2eec5f88af50bbe 0x140c28c8001087e)) (q (w 0x6de262866c8263 0x169c0058c110b96 0x1e7c3cd85e516fa 0x45c098809f0f1e) (w 0x146420580010232 0x660ce85030032 0x2c2e5854b036d 0x17945be86790b4e))) (q (q (w 0x2e04f85190816 0x2c42280010e31 0x3c088819d0a06 0x6413f82470846) (w 0x2072005c053002e 0x83208bc0010da6 0x2d431e86650582 0x27c0058117017a)) (q (w 0x5c00c827f048e 0x6ac020851900a6 0x1e1c61c85ca8017 0x674088800b0f12) (w 0x5c20580010846 0x1bfa005c00f00a6 0x18fc01380230366 0xafc34582110033)))) (q (q (q (w 0x2dbc0f585450522 0x27c020851905f2 0x21412685e504fe 0x172c2a58b7d098a) (w 0x27c28c840b0bca 0xbe4453884504fe 0x1f5429e876c8047 0x140c0008023022f)) (q (w 0x62011c0530016 0x1514126868b057e 0x2dbc0f588d7098a 0x61455582f9130a) (w 0x2df402085190046 0x2084205854b0bca 0x14c0058117165e 0x1da419a40198002))) (q (q (w 0xa0c0d940238eba 0x2b0c01580251526 0x1f4434183230cda 0x93412780230a7a) (w 0x2294214847d010a 0x10428c8b2f0032 0x152c2f28b7d0a06 0x4029800b022e)) (q (w 0x4c3bb40198816 0x4c3aa40238f1e 0x8e011853d0eae 0x8c00086d3022d) (w 0x97c52f8396804b 0x4742b885a7098a 0x941468bc10d5a 0x2df42a580190046)))))) (q (q (q (q (q (w 0x10428c840b0bca 0x14c00581170a06 0x14c00580a90002 0x133c50f400b802e) (w 0x28cc50e819d0b96 0x102c000800b1af6 0x155a005c01700a6 0x6b435288fd1796)) (q (w 0x179405e80b51782 0x28cc5018a1e8033 0x14c00b8a1d0002 0x21404d8334804b) (w 0x10a41bf847d1586 0x14e45be840b114a 0x10fc18587028083 0x9427f800b00a6))) (q (q (w 0x320c074853d0dfe 0x133c38440858816 0x152c5be85470137 0x2a63eb82230bca) (w 0x14c00b840b010a 0x21601285030a32 0x3a63b4830b0f35 0x1794452831f0081)) (q (w 0x732020c40b0a96 0xaf428780330b12 0x17445ac81770222 0x25e41c0403389fe) (w 0x19941ac8897041a 0x109c31f863d175a 0x1b4c21280bd016a 0x108c0198789048e)))) (q (q (q (w 0x25428c840b0002 0x44629e876f1032 0x1e8408882a91909 0x13fc005876f0616) (w 0x5c012828d010a 0x44629e843f00a6 0x19e402080190e01 0x152c14682a90233)) (q (w 0x9fc2f28b7d0816 0xcc08c411d9042 0x14640008423023a 0x102c2a5828d0a06) (w 0x9fc04a85e516fa 0x14f441086ff1042 0x1dc444780328233 0x10400c80230616))) (q (q (w 0x10fc04a811901d2 0x140c28c80010846 0x152c29e828d09fe 0x4442f28b7d0816) (w 0x14c01280850016 0x14c00b840b0152 0x6601285030a32 0x13fc21f830b1a01)) (q (w 0x9408b881d0016 0x400c8053002e 0x163450187128017 0x5c02982b50002) (w 0xe5200cc00b0a6a 0x163400c87cf0136 0x14c00b800b056a 0x239a005c0010816))))) (q (q (q (q (w 0x5e16b81bd03de 0x29c4cf833f0751 0x7444ec40198316 0xce00087dc804b) (w 0x10604185630789 0x1ca2029c3470a25 0x2dd2041c0f501f2 0x2d4a042c5d909b6)) (q (w 0xe0c34e409b8196 0x1774292817d02ee 0x17445b68b1309fe 0x32e28e8aa68153) (w 0x3a6000802d0fbd 0x13ca088c4a51999 0x1c4a08cc3f309b2 0x44408ec6d10282))) (q (q (w 0xf341e58ac08223 0x95c63281e28263 0xb43af418b8b86 0xf6427c41ad8eda) (w 0x13d41db84f88367 0x74603688fa836f 0x74e1c383bb1575 0x2cca0f7c8b70f7d)) (q (w 0xd3c21041ff893e 0x2ae05588a28447 0x147402383311099 0x39c55588a71586) (w 0x2c68940478816 0x896036879c81cf 0x8d646285c51359 0x2d7a125c3690aa1)))) (q (q (q (w 0x316435584170072 0xe441c683ed06da 0xd0c28d8b57044a 0x39c3f285cf0996) (w 0x45c3b685371022 0x292438c40398e4e 0x2074238856b0f3e 0x643ff84ff14ea)) (q (w 0x204439380390fe6 0x89608b876d0a6e 0x93e19f83f9070d 0x93c62c841b0321) (w 0x1fcc1b480a7044a 0x45c29b88110072 0x1aaa01cc76d0e4e 0x214208bc0f901ea))) (q (q (w 0x1d4a112c417091e 0x93e06c85d30e9e 0x1ffc12782a90071 0x174c11a424f92c6) (w 0x3540628d10846b 0x16bc5f1425f84a2 0x43c57f8cdc8507 0x93c3f280e70fe6)) (q (w 0x45c08642938552 0x31466e82a901aa 0x1f9407387f30526 0x9444614117849e) (w 0x3d420e89e8849f 0xe608b80388527 0x45e10183c30ad1 0x23e2101c4bd05f9)))))))) (q (q (q (q (q (q (q (w 0xaf631a84e518a2 0x1c0215fc63510a5 0x254414342c1917a 0xbae1a5843485d3) (w 0x313a11cc23f0471 0x12ba11fc36b00e6 0x1ed217ec3990746 0xb043bd430b8906)) (q (w 0xc7e2e78b128583 0xa7a191c07d12b1 0x8a192c4b51286 0x1df40d5827f0032) (w 0x8c31986568663 0x6ac0a086bf0a7a 0x9fc380800b0ef2 0x350c3be83310ef6))) (q (q (w 0x1e1a011c9830356 0xcc63bd84b9116a 0x1c0451885f91989 0x1c8c2ce8a3702f2) (w 0x28c219ac0230eaa 0x266c5d287150316 0x1d544478335044e 0x8e13f87230046)) (q (w 0x6ac0c5c27f111d 0x260c15e877c844f 0x29d42e08190866b 0x2cb429b87548697) (w 0x302c01187810e46 0xd662f080fb08ae 0x2d3c0fe8b9d02fd 0x12c41bcccf7067e)))) (q (q (q (w 0x136c49085350eee 0x3314011878106b2 0x1dec0058cc48047 0x33c64b40238046) (w 0x8e011870086b3 0x1de4198c1490661 0xaf43c443818046 0x8c3bc8cc30702)) (q (w 0x13b41d686008047 0x52c59042bd890e 0xbd432143819586 0xeae25e8984872f) (w 0x2c3bd84db11f1 0x330c31a83350ef2 0x12e431b8904866b 0x25b464543ad9986))) (q (q (w 0x24840fd845507be 0x330c251849318c2 0xa420fdc38b0e02 0xa2c264821108ce) (w 0x181416482d3106a 0x1c040fd80e313fe 0x128c2498c61078e 0xbe4661877308ee)) (q (w 0xe2c2f280230ee2 0x5243bc83ad0f0e 0x23720a4c3350f12 0x330c19284f3080e) (w 0xcd43c483ad0f0e 0x8c3b882c10292 0x1e02011c3350f12 0x1ddc29b8d430032))))) (q (q (q (q (w 0x1de4005877b0a7a 0x8c19887551986 0x21d2011c3350f12 0x1340d441498642) (w 0x7ee1ef88628353 0xa7a160c6371151 0x21da09dc2ff0276 0x169412682111236)) (q (w 0x27fc09d82870516 0x132426885e503d6 0x26ba09dc2ff053e 0x86c2cb424d89ba) (w 0x13742bc83f10c56 0x270c24884a11532 0x17bc39c89bb0ab2 0xc860a787ec8593))) (q (q (w 0xc9626b84dd1531 0xcc620686bb0035 0x1f9219ac4ff0145 0x18dc456438b890a) (w 0x16dc152803e875b 0x1c415543c38b5e 0x7721e2c1070212 0x193c06088a705ea)) (q (w 0x9c0b686630cc2 0xf2e346841283bb 0x239a019c02d0065 0x3d40b842438486) (w 0xf6607c8870879b 0xf9e25e854b1119 0x10363f980e70fc9 0x85a209c4830851)))) (q (q (q (w 0x83c2b7818d14aa 0x22e443e420f860a 0x299210bc5f509be 0xec433f44218596) (w 0x31ac30385090853 0x167c05e8427179e 0x91c241829b12ae 0x176426f86c288c7)) (q (w 0x84e24d821288cf 0xf042b4446f81b2 0x1fd400587e68783 0x1bac00586e8890b) (w 0x2a6400587a2895f 0x1fb400587de8963 0x120c24486e88967 0xbe01783a08973))) (q (q (w 0x1fa2262c0e90fd9 0xcc3f544c98e82 0x133e24385b08067 0x142e1b9887910e1) (w 0x24f423082a108e5 0x146e46f801e88c3 0x26ca28ec5a112a5 0x50436043ff87fe)) (q (w 0x151e06987328a47 0x99a2a5c1410dfd 0xc3c4de45518a3a 0x15a608f81288aaf) (w 0x15be25184930029 0x32420f7c40103dd 0x91c4834045808a 0x441f80e68ae3)))))) (q (q (q (q (q (w 0xd6402f832a8b13 0x12dc2084359820e 0x16764458aac8823 0xbae00a888905d5) (w 0x32043c207010d 0x23fc13482078086 0x168e12382f916fe 0xa122d3c0010e19)) (q (w 0x81e1238287040e 0x61422e45b1828a 0x11765bf88ff01c6 0x6222bfc57f1655) (w 0xb44121418981ca 0x139e20b84e68b6b 0x2f0a2dac2f90b69 0x33c419445c5858a))) (q (q (w 0x35a455c456f8ade 0x17de00a88548b97 0x17da2fcc2d50dd5 0x96c28d45f78036) (w 0x146e09e86ea84b7 0xb5e16b8cb30c05 0x91c421812504cd 0xcbc1d2412585aa)) (q (w 0x127c04d43a59162 0xe5e17883968137 0x180e000899301cd 0x1a2a304c6fb0865) (w 0x2f4c31f8bf90aaa 0x167c2f380b3016e 0x2f3c3028b230c0e 0x25fa059c24705b2)))) (q (q (q (w 0xb6405986050792 0xf2606988cc816f 0x2df430085050a7d 0x32c144453f8816) (w 0x2b0c014853f0b42 0x120c1858589008e 0x13ec26e8200808f 0x135c27a40cb89f2)) (q (w 0x32c1f8820118d2 0x56443b40cb89ca 0x7c418481370262 0xa7c30284ed057a) (w 0xc0c24185e511fa 0x113463441318986 0x5661b18b92826f 0x35ea0f8c99f0b95))) (q (q (w 0x10da184c883014e 0x173c100850b141e 0x35ec2ee888b09fe 0x1d8a100c4151106) (w 0x1cec63444fb828a 0xff41d6450b9362 0x15ec5a58626875b 0x34606880228a7f)) (q (w 0xdda2bdc2d112ad 0x8a1bbc3a309be 0x169416b425584aa 0x10e62e7843885af) (w 0x32e3b786350195 0x172e40a802d0fc1 0x8a2f3c0f914f9 0x5bc01142e185c2))))) (q (q (q (q (w 0x9d613a802282df 0x8a13cc2790045 0x9dc011427d84fa 0x36606c802284ef) (w 0x8a13dc27b0045 0x314011427384e6 0x3360668022818b 0x8a06ac0d50045)) (q (w 0x9742ea45cd8b9a 0x174e2e980228bab 0x8a2e8c5d10045 0x5d401142a98552) (w 0xa96152802282eb 0x8a128c2510045 0xb6c011425384a6 0xb7616e802285b7))) (q (q (w 0x8a0bbc1770045 0x5f4011417b82f6 0xaae12e82aa82fb 0x8a0bfc25d02fd) (w 0x214401142e585ca 0x18ce48f80228c57 0x8a327c92b0045 0x273c0114657938e)) (q (w 0x198e47280228cc3 0x8a189c3130045 0x26b4011467f93de 0x1a2e4e480228d07) (w 0x8a347c9cb0045 0x1ae401146939416 0x1ab642480228d4b 0x8a35cc7430045)))) (q (q (q (w 0x2ba401146bb9482 0x19c633880228d7f 0x2f42369cba70045 0x2cdc011470184ba) (w 0x54e0a980228e2b 0x8a296c52d0045 0x2b8c011471795fe 0x38607080228e47)) (q (w 0x8a393c9e30045 0x1eec01147338f56 0x1d0640d80228e77 0x8a3a1c9e10045) (w 0x3394011474b90fe 0x1d4e67580228e9f 0x8a305c60b0045 0x307c011475590f6))) (q (q (w 0x1dc644880228eb7 0x8a240c25d0901 0x68401141c18382 0x23604680228343) (w 0x4aa3b9c25d1075 0x1fc4011412b84ba 0xfe01f80228eef 0x19e200ec01d0045)) (q (w 0x28c011467984ba 0x4e00980228147 0xde2112c2250045 0x9740a4437984ba) (w 0x2a605480228293 0x8a127c24f0045 0xa0c01140398072 0x97e12f80228507))))))) (q (q (q (w 0x8a11ac2350045 0xf0c0114779902e 0x97612e83c48787 0x8a1e2c46f0045) (w 0x29340114335866a 0x14e27f80528047 0x187414f83d307d1 0x59443943e98bca)) (q (w 0x342c135446f817a 0xed4288477b817a 0x2ca1dac55b0b36 0x2dc27640b38912) (w 0x18142a480b30976 0xb6413f809f0912 0x2de2d3870a8167 0x9ea276c74b0381))) (q (q (w 0x2c7a2d3c25305b6 0x173c304477d89b6 0x1a3c2894609882a 0x1e0e20a8a508f03) (w 0x2c523c2c0950735 0xca23c3c36b157a 0x1e2661280c7012a 0x1e1c61280c70f09)) (w 0xcf4109885f0b52 0x6a19ec41507ee 0xfde1b5845b13a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,17614035657403322253988199937570127876),(4,1071983720276615343),(5,15100207189),(6,212951378718396210411173224454),(9,127008962437172),(10,119860593524869),(11,572025875844210733),(12,1040457423105220809),(13,119860593524871),(14,59243416400315122732539956),(15,119860593524883),(16,702641815212294172),(17,9003002017000365203508),(18,138551150108828),(22,16980287575),(23,7637681711578803675270),(25,139103523487844),(26,139649050722388),(27,5719953972808401096545890828779538),(28,16912449588),(29,1040432681274720391),(31,74357940746170611323273268),(32,8117504253867792375965),(34,25692293347692855668432917),(35,1393940870750453505438183859510239184206233622),(41,9003051565391755378821),(42,140203236532443),(46,302090316577803481804960055340),(52,1144014372185038888),(65,1008924524165496928),(66,1148541614467727495),(67,144296673280162957671068393711234342780967),(70,761194658420269108),(71,792713258540826757),(72,68916446482412814499717262),(74,163),(77,1099002018432000147),(78,126457260245020),(79,1491011),(80,69823915677937124003561619),(81,125909249400884),(83,127008962699471),(84,589330793846625478553500041268),(85,557140121105158536195325837469),(86,15033565280),(87,7748474768760792842387),(89,37782510923150869070675997),(91,139102583947294),(92,14942322109752514502662),(98,10000425012),(100,53332152868895),(101,1013427025422041128),(102,117107988783156),(104,10537312308),(106,10000310324),(108,14295408692),(109,15033663632),(111,572013783363952671),(112,959367337286344756),(115,138546787311701),(116,139103656788055),(119,92367500075048),(126,1008876143908749399),(127,8302003220902126739618),(136,1139537164662710374),(139,138554371768461),(140,1013430876867518609),(141,1031448024156020871),(142,15436218470),(143,121508518387858),(145,15302459489),(146,572025875844210717),(149,76170443977819527712964661),(152,38388006936217796204838943),(154,4501275802401721540631),(155,633901772974208546396223897640),(156,9445872513899338244253),(157,38388006936211197859913759),(159,10470162529),(161,631419242512218195991316447394),(164,77380587548294986983604277),(167,140204712976574),(168,954875284611965093),(169,120960709206068),(170,140202833838287),(171,8080498149338322731155),(172,968387732828618887),(173,8523364151436378710183),(174,314474552378742799696000467005),(175,4686036000755170132021),(181,7181353014),(182,10773348923201055662084),(183,95119098552372),(184,1108009218089869462),(186,92919806599220),(187,125905424130100),(189,125905692565556),(190,125905155432500),(191,774711505958502453),(192,1026915284316102793),(193,1008859098928046118),(196,17613609726801645236845384620470099972),(197,101717106917416),(200,1040449725517078711),(208,9445872497402972487732),(209,1040455773166428295),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652233),(214,756672912958324776),(217,9445881507354227957967),(219,140752589668557),(222,69827377856572),(224,1040435979809529908),(231,311992928758686608703401328670),(232,110511455912069),(233,8412710709691397251270),(235,50583239294995),(236,1035942826683719814),(237,123709353918621),(238,17614299400537456790225941803330404373),(239,1153045214363574485),(240,8117549285463402102917),(241,102266259734690),(244,68725651152941),(245,68727664525357),(247,1153045213155483784),(248,8523409190180961697925),(251,77379554481079015668506758),(253,126457260597391),(254,9371981930072179581093),(255,1013427027636887685),(256,68010010412651270192300072),(257,572025878663061551),(259,25995041347460474903707669),(260,30239858483222),(261,860288146155643045),(262,88859811125191751070040070),(263,572013781216280623),(265,1013427027905683604),(266,562999987039543368),(267,5172559208745083154613084496306308),(269,105016045478050),(273,1031442526463230085),(274,123709756710964),(275,101717107875892),(276,16040190086),(282,959367884894674996),(284,102266460979345),(287,64987179291709346206105745),(289,279256165937225769),(292,32989308690452),(293,1040449725382860945),(294,140754602959055),(295,7932928714642998607924),(296,12282388532),(297,12550823988),(298,12013690932),(301,74357940935334443680751763),(302,819737605486813237),(303,74356280539203978268942388),(305,8486470664937690030214),(310,7416320781044350500996),(311,112713432334472),(312,609136020865038153478327918729),(313,846777896022474804),(314,9002857885867223318580),(315,9002857885867223187508),(316,9002839868169239298100),(317,9002857882567748780084),(318,9076653869361651695668),(320,38388006895679902000422967),(321,950360687451996212),(326,67),(327,117111747321992),(328,4095636594410358423596),(329,140202833797267),(331,855785096552431766),(333,563017030140862524),(335,69827377741886),(336,76473561142190688398115016),(337,3099179117818564100100),(338,12416639028),(340,12416524340),(341,101717040758837),(342,1040455772226904199),(343,33539064520742),(344,1108007568553976006),(346,139653413404798),(347,1099005318041018564),(350,563017030140936269),(351,1148541614937571529),(352,1139541562978214096),(353,86321663098964),(356,77380661434350473959882838),(363,563017029201076269),(365,103916399468596),(366,139100906020916),(367,15436906696),(368,103915459944500),(369,77380661366784932395278498),(370,139100905775156),(371,9408978992213727133853),(372,391851654649405462),(373,8043739796118229385349),(377,8523595835),(382,1135030266232471759),(384,122106193731488467680346156),(385,69825297080351),(388,118211393159336),(389,563003285574426692),(392,105015844192423),(393,628947897897719350260078379060),(394,15435874333),(398,134705074331846),(399,1062976521022120100),(400,9408979005958091751510),(401,936843840786145422),(402,9408852910117939150934),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(408,9076811512392852275335),(409,454910297112125460),(410,127008962355252),(411,74357719596934553090506952),(413,11953940561512800755716),(414,8302025743299115589833),(416,71334740861516989435453573),(421,1148544913002537143),(422,572025875844169757),(424,954875284611965060),(425,1098995421161267333),(426,1026937276964839556),(428,63776814436899185663033489),(429,139653413634174),(430,68010268698575899948548112),(431,463924093772251215),(432,100615448461398),(435,119860794826885),(440,122060220784775),(442,963883583378350214),(443,9408947489558740263112),(444,76775276079250882472517685),(445,77078282337941328869294242),(448,1967609158813304195539720588140548),(449,954878033323925636),(450,1153060607593250989),(453,9298113844446847803421),(457,109960827043871),(458,4686036001306805198930),(459,1751958533391704108),(461,923326993851793540),(463,53332018634781),(464,932334193106534532),(466,8449171782445667098644),(467,986377388634980484),(468,8302016736099391078601),(469,572025878663061559),(470,139103322226893),(471,68726725247027),(474,1153047412446986404),(478,1139536614974398665),(479,900801843922632732),(480,1135037413527888044),(481,950360136756658228),(482,1013427027905683508),(484,117111747322013),(485,1906761929699564254970670710169604),(486,1108009218089869459),(488,125354795147292),(492,127008023134343),(498,1040453574143418566),(499,21104029996760115457125443911306281032),(500,21104029996758301810123584488713207838),(503,1639370194458026028),(507,8302003219252859027591),(509,74357719596934550942761128),(511,1153045213423575185),(516,1013406682913554568),(518,138552828133500),(519,1013431426489106595),(520,53332421566486),(521,563003285440184340),(527,135254360244371),(528,68725651234869),(530,8449171782446271078421),(532,4021840607618468773892),(533,9445881505702342918306),(538,120960574849172),(540,8523427206229543993549),(541,232759024621528827622867386372),(542,114362699776145),(547,8781663611061588770958),(548,1071983719337238694),(550,1153060607929049303),(554,122060220711062),(557,1013428127551529110),(558,69823657405496341939281973),(560,5192923329947704454644905079546018),(561,37782510914153016134656053),(563,140202431144086),(564,68723168157732),(565,76775866352537745550262422),(566,122060220809399),(567,382836208453361669),(568,1071983720276877513),(569,1153060609606852828),(572,14227767325),(573,1010196854899879905402200621122),(575,14228357204),(576,9372085527150213128245),(578,1144038014773264510),(597,116558702215199),(598,828743700128710672),(599,1013427578130890780),(600,8302016735550037934284),(601,1035951623716372582),(604,954848891298914397),(607,756658070088245288),(608,572024229798355023),(610,139103657705574),(611,122407650373614628820762655),(612,139103255052384),(613,1099005318041018569),(614,139650191056927),(615,2576175538225075449395465035399212),(617,1013431976714674321),(625,8523220012053610373207),(626,140752589594829),(627,1098998719897116820),(630,631419242253896213419093295156),(637,123156576927775),(638,1013422626637512837),(640,15436906723),(643,9076811512392852299977),(645,77380587521267341569884200),(648,129757741613220),(650,74357424376962982666748052),(651,130857387319462),(653,117658213859359),(654,68726724927539),(656,9335034403677772824780),(657,100065222246431),(660,130857387475110),(662,125905423982644),(663,8781690632659889864870),(671,77380661420849021664755887),(672,8228180198764080906376),(675,9003024534996757266589),(677,11274616849),(678,126459139850336),(679,68725651497020),(680,563009331076177940),(683,9408879910273146044591),(688,828744804741554311),(690,1148544913740849359),(692,66800088347235828980924556),(695,68010231742054406217244806),(696,68723168157716),(701,68725651185684),(702,139103724937380),(703,9445881510652964102334),(705,1144045712428351662),(706,68725181423645),(707,9335115474518916325552),(708,53332153114644),(710,138553901777020),(711,9408879935014238273736),(718,40546139672627045694669582568007467156),(721,38386567995581362793119774),(723,9002853371271070253108),(728,29319624348475492407877653),(730,572025875844210729),(734,1013420428151029893),(738,851249055560015940),(741,68176902283348),(742,16980549684),(744,16443547700),(745,16443416628),(746,1135041811574325301),(755,1040449725718405255),(756,8389492795),(757,1026935627428962436),(758,140203236565190),(763,981900731069595794),(764,963856090553565245),(765,1144052860663316666),(769,47834460299284),(772,8449599697538193727694),(773,1139511871801630772),(775,571983915489803958286568579094),(776,631423775873361286408464285858),(777,15436906526),(779,1148536116574019782),(781,138553902006396),(785,1153060608197230779),(789,120960574963764),(790,125355601207437),(793,9002857885867558862900),(796,51682885427219),(797,138546787115063),(798,1769950938648330244),(799,1787965337157812228),(800,74357940935341591244529842),(801,1751958533056086060),(802,140203236565127),(803,3318039),(804,68725584339004),(805,1148544913673625776),(807,851275997957562420),(808,3350805),(809,139103322087600),(811,117112082825268),(812,1143996227424780340),(813,8522967772538641825847),(814,3318043),(816,118211795779636),(817,1139514621251829812),(819,1040453574143320214),(820,126457260458038),(821,562979093835259945),(822,14942340130748496445506),(823,1783483730447679532),(824,1148557008569606196),(825,1819512527466643500),(826,1842030525603495980),(827,1040457421293019302),(828,100062739447861),(829,80273342496865),(830,262473514794756239832910438404),(831,77075810226505035684167732),(833,1098979476094623796),(834,1099004218328096973),(835,125359358738473),(836,85771705958532),(837,1022420481855488052),(838,423386197420032007),(839,1022418281489924148),(840,6494042135699504857224),(841,8449437541009076674612),(842,756685010740740136),(843,1026900988382969956),(844,900800198816596040),(845,954843394345042004),(846,609138439122577824249869156520),(848,1040401339421220919),(849,21104030036373592066880364656596762696),(850,1026937826451808308),(851,274854729019115366590001463342),(852,15435374622),(853,1134987379439861884),(854,959382182840803380),(855,1143994578694602878),(856,963850593599782998),(857,819735405523927094),(860,64382089098034530724585524),(861,564567155771016736374351102004),(863,110513267712052),(865,1108007568822427798),(866,140200551833772),(873,959367887646392372),(876,127008023060627),(877,1135007170179334231),(878,1139528367697477686),(879,950370033166598281),(881,1148556458747240655),(882,1035908187637710950),(890,123158724870185),(893,1031444175731146949),(894,67625804152854),(896,138551150108725),(898,15034122324),(899,80273342496798),(906,8449437548706731819060),(907,118209849221172),(910,16980386005),(912,140752589668497),(913,101164801630260),(914,8412670171246765449352),(915,1107986125392363572),(916,1008886589873487968),(917,657604719426961439),(918,139653010940109),(919,140752589652173),(920,1013431976244936861),(921,125906363392052),(923,1035929081043288231),(925,139100503121972),(927,8449622212787215507604),(928,1148518521434718260),(929,9445881522747390451764),(930,80274013601924),(931,1148555359436914878),(932,140204712960188),(933,631407152995700067127346233396),(934,15436906537),(935,6789185535631103860788),(936,126459139194896),(937,74659618924862195027443764),(938,1139511871331786804),(941,1031448572971753524),(946,75566055071188231870718099),(949,8389484597),(952,77078356084374783311233076),(953,905323590727139381),(954,77078356043826441867206806),(955,1148518521635921972),(956,963852242866847796),(957,46733271146501),(958,1153061707440644297),(959,77380661434337277001351325),(960,73752924488084831673155636),(961,1148536116775346377),(964,8117526769667107102854),(965,1108007568822427783),(966,127008694149255),(979,8523395679379461947524),(980,125357747929129),(982,15302459433),(984,1031441426616492168),(985,572025878662799413),(987,846763051743076492),(988,887309742778802308),(990,47832447205407),(991,123708548612232),(993,127007083225174),(994,9445881522747726225598),(1001,8523287566048020906046),(1022,609136323133165828765366542398),(1027,454896551270432809),(1039,1013431426018992285),(1040,572025877991710751),(1041,51682885672982),(1042,69825297276990),(1044,572025878662799391),(1049,67624126308374),(1051,51682885394454),(1052,34088551882774),(1054,963863238788849750),(1056,1148539965200285846),(1057,69827377725500),(1059,9002970490153102114949),(1063,1067469668241670228),(1067,139103590695108),(1068,1148544913673683120),(1069,1040449725517078678),(1070,9372080965826292457557),(1072,9445881522748867313852),(1075,113812943978632),(1076,9371513496330056687701),(1077,140204712845519),(1078,81919253839900),(1079,1099004218328064196),(1081,30240126828564),(1082,1153060608197492924),(1083,262470492037476332793191841836),(1086,7933005284632488460420),(1088,68723436593188),(1089,15436677288),(1090,9408695262688423854230),(1092,995412629462950021),(1095,101708449873960),(1097,112713432350856),(1100,1153060606586618013),(1101,959379434061930643),(1103,14499618258134516482092),(1104,1148522920622260386),(1105,8043748802220925706402),(1107,47832917008403),(1109,950360688727212182),(1111,1148519070989205558),(1113,968375087236694163),(1117,1031448024021835924),(1118,69824827285535),(1119,118207634505758),(1120,83021986971678),(1124,1040445326731427912),(1125,74357940935342691024519315),(1127,117658213949526),(1128,14362574934),(1129,110510986133649),(1130,14362091606),(1131,69822679760934),(1132,110513267908741),(1133,116553870204983),(1136,633902378470275654318923940002),(1137,77078245444448234050519202),(1139,32989040255012),(1141,572010484829143110),(1143,34088551882790),(1144,1139514621251829917),(1145,13825794191),(1147,74357940935341591244529847),(1150,69827377856604),(1151,69822679785510),(1153,117108525678728),(1157,572017632325902398),(1158,140753461969069),(1160,1040453574143393942),(1161,1148555905367113890),(1162,454914145604223049),(1164,1153047412447191216),(1165,563017029335531597),(1166,1153052361860325581),(1169,1026930671908069381),(1170,140204712829133),(1171,68726725247059),(1172,563009333223923732),(1174,68725651431484),(1175,563000536661000252),(1176,756674562896945192),(1178,9445872502354264948909),(1180,572008833883758630),(1181,123708816728197),(1184,117656267702335),(1186,47832447107103),(1187,9445881522749001547966),(1188,572010484829167686),(1189,17046683745),(1190,30240126844950),(1191,1031448573777313925),(1193,68727664902197),(1194,7674638263315883761806),(1195,563000534983155732),(1197,1031445275242373253),(1198,954863736451006548),(1199,68726725247005),(1200,140204176105638),(1201,16912449633),(1202,936835043887792261),(1203,11275083816),(1204,13422567496),(1205,12214607926),(1207,139102516822173),(1208,46732801359901),(1209,1008859096780546086),(1211,122060220833975),(1216,14227873876),(1218,69827377741879),(1222,123151745278007),(1223,15033663584),(1224,140753461944496),(1226,1148541615004549255),(1228,17047216301),(1236,463901001544704022),(1237,12349399175),(1239,140752589668559),(1240,140752589611215),(1242,609136019573626447386241278120),(1244,12349259909),(1248,15436677161),(1250,1108012517093875847),(1258,1040457422433992870),(1261,563009332753956893),(1263,1148544913942175945),(1272,9335151509363249086587),(1273,123708548628616),(1275,1099004218328064201),(1279,69827377872958),(1280,1040455222470705287),(1281,69827377684511),(1286,77075810226508334890238102),(1289,77380661434359819607163062),(1290,47832447229983),(1294,139653279187070),(1295,15302459422),(1296,125357748830262),(1297,125358554284116),(1300,1153045214564942031),(1303,1026940575633997924),(1305,138553767559292),(1311,69825297080375),(1314,29140078370836),(1317,1013430876867518665),(1319,77380661434362020106969276),(1320,1148536116574019785),(1323,1008928926910300366),(1326,32947139744644019507281964),(1329,8389484636),(1331,1040453574143418569),(1334,8389361723),(1338,1148544913740849353),(1339,108312969494662),(1340,140202833797265),(1341,1013431976714641553),(1344,1148557009711014095),(1346,9408947493956987895931),(1348,139103322054813),(1349,1144032512986611838),(1356,981902380337037398),(1358,9335151509363249086651),(1360,1040449725382860936),(1361,73752887671172173986431108),(1367,16912310325),(1369,9297978721614351212598),(1370,8412670171246765342852),(1375,8523251547150365376678),(1378,8117490733720443977873),(1381,69823015346224),(1382,1067478469435760772),(1384,56628540227631),(1386,936845489248256133),(1387,130300517253180),(1388,140202431144134),(1389,4949465080691734459407733284421783),(1391,119859250946199),(1395,1035950524204638342),(1408,968375087236456583),(1412,126455112081448),(1413,139652338819167),(1414,12349243527),(1416,756691059061342248),(1417,1099008066954502308),(1418,1108003720128938134),(1419,609136019573626447386241253544),(1421,8264965586775809491040),(1424,215421516141055859897210675204),(1425,32989040254996),(1427,68726725247029),(1428,68723033915428),(1432,123709823778911),(1433,990909029500035205),(1436,1108012517094449353),(1437,9076626847212990808211),(1438,262474118076930293647676858374),(1439,1148544913740783817),(1441,30240126787606),(1442,1040457422434017446),(1443,1153061709118496990),(1444,68727664771117),(1447,125909182521477),(1450,1153061707440578750),(1451,125908377215123),(1455,1031441426750709908),(1458,1108003719927685270),(1459,1098995421161300116),(1460,1148544913002610895),(1461,84023517582450822507380754),(1462,1099008066954502340),(1463,69827176546359),(1466,1108007568553951367),(1468,139103590695076),(1471,69822679785494),(1474,139102651064477),(1476,127007486189734),(1478,968386633316499591),(1483,1153061706299728048),(1484,140204712960220),(1485,122060220211335),(1492,108314244595845),(1502,1179745),(1503,626471413061253001856599474333),(1505,563003285440069692),(1511,563000534513369133),(1513,391858251249369095),(1518,69827377725493),(1520,126459139506230),(1524,1144037465621504206),(1527,8781690611767021191318),(1529,16912310364),(1530,73752924623208216073109653),(1531,572025879535558743),(1532,2028404386586195586886435954900998),(1537,1008926177124515936),(1539,1107989974287311011),(1540,572013781216305199),(1541,122060220588179),(1542,1153060608197394608),(1553,756674564775927848),(1554,120960574890117),(1555,1153061709118496958),(1556,140203236565158),(1558,1108016365720846471),(1560,9076766459352336187558),(1561,12349235336),(1562,572013781216305193),(1563,21104030036374498170841165133007650847),(1566,117110337503365),(1567,1157564204669730870),(1570,140203236565031),(1571,118209849516168),(1577,1819512527802261548),(1578,981897982156128310),(1579,123155772080159),(1582,391858251249393671),(1588,981897982156013608),(1589,563000534983155748),(1591,77380661429847974045417676),(1592,2028404387190916764624879892971526),(1593,1819512527668027438),(1595,100066027905078),(1596,119860593524766),(1598,11275567144),(1600,1143983580423577653),(1604,92369446043679),(1607,14315123785353289572356),(1615,46732935602205),(1618,55528894382125),(1622,1139536614907257008),(1630,572017632124248084),(1631,42372976196676532995588376372647837832),(1637,1108012517094187174),(1645,15034024008),(1647,15301640289),(1648,15302656100),(1656,1013431426018943123),(1657,572024227046481959),(1659,125907840344228),(1660,1153061709118496863),(1673,16913268860),(1674,1035927981732978822),(1675,2535563671855448907461402672087084),(1678,1153051260737888432),(1680,15435874401),(1681,15436873830),(1683,9445872502353862172873),(1689,9408979018605227597986),(1692,1278049),(1698,15033876534),(1699,981897982156275784),(1701,9335151509363719110844),(1703,9039904516195933970589),(1706,9335151509363181977757),(1712,17046929534),(1714,15033761832),(1720,15301156894),(1722,15436906664),(1725,15302459560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744487 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c58a81030719 0xcf420a83310f12 0x40e04a80c7184a 0x10cc19380f907ed) (w 0x31c04a81030b52 0x40e19e8415184a 0xd141fbc095064d 0x16a419884350f0b)) (q (w 0xcf420a8103086e 0x1b0c05284748663 0x141c198801f09aa 0x40c21b85a90b56) (w 0x30da052c415067a 0x3d422d41038bca 0x29424d848f003e 0xe245cd802e8663))) (q (q (w 0x211c1d0402f8862 0xd8c18e8415005e 0x29426c8371012a 0xe1a017c4010662) (w 0x103c00a8329064e 0xcc4200802f0036 0xbe052848f0936 0x29606a82a904e5)) (q (w 0x17642fa84df0c49 0x39e00080e6863b 0xcc623680fb0785 0xcf62d485b904f1) (w 0x4ca0d9c4db0365 0x30c1cd43898ad2 0x50438643c3819e 0x1fa2218c6cb081f)))) (q (q (q (w 0x1064551450791aa 0x16e61cb8c8e8ad3 0x1b0e05e85b111ce 0x164a3c3c73306c1) (w 0x2f0a10dc9470436 0x120c2bd82d1084a 0x9444d487928b27 0x9da3c4c761048a)) (q (w 0x15823cec2e501a2 0x50414386cb01c6 0x9543c986b105ee 0x9dc0be824504a2) (w 0x146a2b0c5d104e6 0x146e162856101a2 0x1cc2b0c0d1021d 0x50409e86cb0dd6))) (q (q (w 0x146c38647a38f92 0x41406886ea8a37 0x1c34296883d027a 0x1de438a81008f4b) (w 0x40402b81c88203 0x5dc296883d0f4a 0x51420487e88203 0x50418d86cb0456)) (q (w 0x14402588c105ee 0x31143f6404b801e 0x1fd412287890512 0x914071828705f2) (w 0x1e4c025877904f2 0x12e2e8851b0202 0x5f4460853d0f45 0x4043b087870096))))) (q (q (q (q (w 0x344468404b8212 0x344084404b8096 0x406244860480a3 0x1ec2122c0d316bd) (w 0x12265ab80950dbe 0xe341dc83d50bed 0x17041a185cf0a1a 0x2d5c04a86df082e)) (q (w 0x18c19443b98912 0x36a1c3c391070e 0xe1c2028401048a 0x2545ab85cf06a6) (w 0x17da122c3430772 0x14421a1c419082e 0x154c47e435395ae 0xee601688d4870f))) (q (q (w 0x189a20bc51f11d5 0x39c0d644899142 0x146e2008730835b 0x31a20d6cc230359) (w 0x220c6bd83090872 0x177407d81708613 0xbc44182010612 0xc2631a8b548403)) (q (w 0x32c10081ad0ec1 0x130c18140cb9aca 0x80607c8b64835b 0xa7a28fc2c70491) (w 0x113428540ef81de 0x1d844b387630c6e 0x1d7c07780e70eda 0x464634450b8196)))) (q (q (q (w 0x136c2ec8a7b06ee 0x153a08cc6bd09a6 0x462269c8771a2e 0x1d8c28c84db0a96) (w 0x466285876f12ce 0x142e065800b0ebd 0x1d8c08c800b0ec1 0x466065875f12ce)) (q (w 0x68227bc63709ed 0x194c1608149043a 0x172427f86850c6e 0x18d448e8c688293) (w 0x1d84053857300aa 0x686065875f0016 0x1db431b8149026d 0x2c3b080a701de))) (q (q (w 0x1d9c065875f0e3e 0x3592077cd650232 0x1d9c077876f0342 0x79c47340ef8232) (w 0x1dbc03489fe8233 0x1a62b5876d0ae6 0x1a409bc5930025 0x1a63b680cb0ebe)) (q (w 0x32c3af81370ed9 0x1804542876e826f 0x154c054414991fa 0xfec10f85930292) (w 0x12d40348527026e 0x120c2ee84ff01de 0x1a6065875f0eda 0x1a44988b990edd)))))) (q (q (q (q (q (w 0x23dc0f1406981de 0x262ee84ff0012 0x134418386a713fd 0x1d5c0d282050dfe) (w 0x23f422f848b0012 0x156c3b6876f18d2 0x154c2ac81a10aba 0x3bc3ac871f0ed2)) (q (w 0x1d8c065875f0a32 0x14941b78c2d00d2 0x262ee84ff0a4e 0x29dc1c18c0b0d39) (w 0x24286850f007a 0x149406580ef096a 0x262ee84ff185a 0x16bc07784b508d9))) (q (q (w 0x23fc3b741378012 0x1d5c0d2821f0c5e 0x242d585d1026e 0x12d46168527030a) (w 0x262ee84ff01de 0x12d4279858b09e9 0x24034876301de 0x1a609d86fe8013)) (q (w 0x1af209bc0091611 0x130c3b18a7b0282 0x1d7407786ff096a 0x1a144514137826e) (w 0x144c018838d0722 0xd1c20d85c10b5e 0x3e422a40318e3e 0x1074018832b06d6)))) (q (q (q (w 0xc607784b50e3e 0x49c13d85c30eb5 0x20463485f508ea 0x12d42e8817d003a) (w 0x33c41c834701de 0x1a5403680e314a2 0x17645ba884101ea 0x12d4236875705ee)) (q (w 0x4dc3b786ff01de 0x7637f8c890062 0x1d9c00e85350eb9 0x12fc3b140098012) (w 0x243b080ef0016 0x1d5a004c0cb0ebe 0x210c168833100d2 0x32c3af87590ed2))) (q (q (w 0x2c4426c800908ee 0x12943b684d906e2 0x24251849318d2 0x18d40d9401d98fa) (w 0x24251849318d2 0x142c3b0801d0ede 0x10c41c400998fa 0x2f3c361401d91de)) (q (w 0xc6168857b048e 0x74a004c0091ac9 0x124c63488a307d6 0x24065871f0946) (w 0x13540a0835c8087 0x1bfc34a84fd18d2 0x10c525837d01ea 0x246ba40439622))))) (q (q (q (q (w 0x10c0e886950db2 0xdac0318ab48087 0x240658043001e 0x31aa021c6ff09f6) (w 0xb445938bc30a12 0x14fc47840698906 0x2061fc855f1132 0x2602180091af5)) (q (w 0x1d82021c4d709e1 0x11a004c0090a16 0x162459088230976 0x246b2404781ce) (w 0x16944b8400998fa 0x5f41a840cb885a 0x3be09e80b6819f 0x227a093c01d1679))) (q (q (w 0x83441c866505ea 0x1e12380070132 0x20e209bc5390065 0x18dc230413b91b6) (w 0x17241be8535098a 0x24000802d0e6a 0x23ba0a4c1370a7a 0x39a0bec30519e6)) (q (w 0x120c49441a18502 0x74e17c815e8367 0x79e18280170601 0x23ba106cab30f21) (w 0xe2c37b421d8c76 0x43fa427b8972 0x51405b42818fce 0xc162c987e68603)))) (q (q (q (w 0x1e4a195c927084d 0xcc63ca87910016 0x187a065c0bb0195 0x1fd423985e31282) (w 0x2342164c6370592 0x12d41648351894a 0x10c2164c3fd09ee 0xb2454c85870472)) (q (w 0x1ce423985f10be6 0xb261a885590c6e 0xd463f585390f91 0x2a24468435d8592) (w 0x734004435d86ba 0x2434987f68707 0x9da1c5c53d0a72 0x221c8c5ad0b86))) (q (q (w 0x27544e0417782ee 0x95413c43eb8f5a 0x1f0c13643fb818a 0xf461e886e684db) (w 0x9da185c30b01cd 0x1e5a216c5ab0b7e 0x1fdc40587cd0342 0x18603080088343)) (q (w 0x117e3cb82450f1d 0x9b20e4c1c90011 0x23ba136c43f0db2 0x6140c14087810e) (w 0x1fdc29c87ca88c3 0x3ec152867e88db 0xa8e01382a288eb 0x193a25cc839003a))))))) (q (q (q (q (q (q (w 0x94460382990326 0x1ec0474227844e 0x3dc07982210e0e 0x19fc11389b50532) (w 0x944170864f0d8a 0x12b2047c2a50bb6 0x9dc2e887110a72 0x1adc1528251011e)) (q (w 0x53404a86d701a2 0xe22047c14b028a 0x754170807d0f6e 0x8ec0b781cc85c3) (w 0x1c1a0e6c071054a 0x1ddc09e823b8e46 0xa940e6867f01e6 0x12bc3764389812a))) (q (q (w 0x23cc204408d811a 0x1c439483a10482 0x12fc070808c897f 0x19fc14c80f30712) (w 0x9440e688a108ea 0xa9404780950bb6 0x12bc06d408d8eee 0x32fc07d8295044e)) (q (w 0x38403580a5020a 0x176c12880d502ea 0x31408440a5854a 0xa94052874501e6) (w 0x4f435b40a58eee 0x23405280db828e 0x1cdc3a0408d812a 0xa942ed80a58e4e)))) (q (q (q (w 0x3dc079823a81c3 0x51c09e86b701c2 0x1c420e6c08d054a 0x3cc38387330a66) (w 0x2438980e101ee 0x1ee40ed895c81c3 0x89e07980f70042 0x89c39182350d91)) (q (w 0x8ee152886d021e 0x2c36587230d61 0x3dc07d82a50476 0x50404a823b81e6) (w 0xa5604681cd01c2 0x26d414c8691162d 0x1ec17080671142 0x1bb4366872901a2))) (q (q (w 0x94407b80f3052a 0x50415280950bb6 0x23c04681cd01c2 0x176c152808d014a) (w 0x2b7c0ea848880f7 0x193c3168129085a 0x25406885570e9e 0x4c2ed8251054a)) (q (w 0x1ec2b980550c6a 0x254068874a811b 0x23603d808d0382 0x23e09e81410475) (w 0x1c1c0a387230d6d 0x25404740a58dae 0xa9401d80f3014a 0x23603d8251011a))))) (q (q (q (q (w 0x4a43a3830d023d 0x1aec17e862d14ae 0x193c35c874f085a 0x1cec068855709da) (w 0x944152809501e6 0x23407d807b0026 0x29669c898e811f 0x2b2046c08f011a)) (q (w 0xa94028408f977a 0x354062868880a3 0xec0288109015b 0x94403d808d054a) (w 0x1c2c005870c8077 0x51c03386b680f7 0x1ad2046c6d70e0e 0x4f40a0802100ce))) (q (q (w 0x2c3408780f3011a 0x36c25740218212 0x26ac086824f00be 0x8406c80ad01ee) (w 0x2c3644021854a 0x6e40c0405f8d96 0xa742e8874f1332 0x944189872704fa)) (q (w 0x2360688095054a 0x89a028c0510041 0x1ea056c3610016 0x19c11a805f0282) (w 0xa9402880fb015a 0x43c0108121012a 0x86152802101a2 0x23a028c67b0e51)))) (q (q (q (w 0x3dc07980510e46 0x1c3a028c021054a 0x34469c40678042 0xa94028810880f7) (w 0x1fa2033c06700f6 0x17843e587f901be 0x41404680730bbe 0x23c376880101a2)) (q (w 0x144033813d028a 0x8601d82a50042 0x293a01dc4010581 0xb436e40518bde) (w 0xc6412140678f26 0x31e4039872a80f7 0xe841948327071a 0x1df2046c39b074e))) (q (q (w 0x25404640db8c6a 0xe9c1cd83a11a8e 0x215c34b408d812a 0x1aac1fb832d0a72) (w 0x39c2e5408d811a 0x47e26d832481c3 0x10e206ec0dd05d5 0x174c01141298732)) (q (w 0x6062ec83768047 0x1e720dcc81f0add 0x9143b841c18b9a 0x7562e482a0839b) (w 0x122211dc2a504bd 0x150c52e424f8bb6 0x9f62e8878084bf 0x154210ac21501cd)))))) (q (q (q (q (q (w 0x440f0429585a2 0x86e318821a83c3 0x2832002c1650009 0x596128827f115e) (w 0x2211ec23d0011 0x904004416f82de 0x6d60da80088483 0x2211bc2370011)) (q (w 0x1c400441bb8376 0x1d603a800880e3 0x2203bc0770011 0x194004406b80d6) (w 0x5d60ba800880cb 0x2214cc2a70011 0x65400441938326 0x65e0cb8008832b))) (q (q (w 0x220cec19d0011 0x5cc004419b8336 0x5e60bc800882e7 0x22037c06f0011) (w 0x66400441bf837e 0xa8615480088333 0x220e2c1c50011 0x72c00441c38386)) (q (w 0x260e380088397 0x69a0d2c1ab0349 0x6ac0bf41a78356 0x1e60d5807882ff) (w 0x300a0d5c1ab0555 0x5dc28941c7828a 0x14d437242a78ba2 0x1acc18389fe8553)))) (q (q (q (w 0x1494357819b0ad6 0xcb42f685dd0a56 0x1c1c19482a9011a 0xea40e342a98a7a) (w 0xe9c1cd853d0d32 0xe320e3c7070742 0xb0634c82ab80ee 0xca41fb81c70552)) (q (w 0xca41fb82c0838f 0xb0628e8b288553 0x19ec39481db0d11 0x91434c42e187ee) (w 0xbae29d853d0d2e 0xaa210fc21f0349 0xa9c34b80950a72 0x14ec153c3f7065a))) (q (q (w 0x17b447e86ae85fb 0x14dc28686e50aa6 0x71c25887290906 0xa9c17e86970ba2) (w 0xca41cd83a70742 0xcb41fb808d012a 0x232153c2e10d36 0xa9c170869b0b26)) (q (w 0x2540e3408d8d2e 0x234394800b0d62 0x14ec170869b0d2e 0xa9e1838838811b) (w 0xaa40e385390d2d 0xe8433d87290962 0x23404a839b074e 0xca4292408d85c2))))) (q (q (q (q (w 0x1abc1968573012a 0xaa635785d7038f 0xa6403588b30119 0xa6403b81c885c3) (w 0xc4e2008aa085fb 0xc962f082991861 0xc9e11e823703c5 0x3c432f800302d9)) (q (w 0xb1c16686470c86 0x63c133826918e6 0x91c1428207050e 0x3c62418b268007) (w 0x1dfa0b6c077071d 0x54046418f8c62 0x21ba00ac01f0036 0x173c1a484330b82))) (q (q (w 0x131c339401b8936 0x124049401f839e 0x3dc0464049812e 0x1ff204bcc33021a) (w 0xa5c14e82ef0b86 0x177c0cd860f01c6 0x25c030808c839f 0xca601687c684d3)) (q (w 0x57a196c0c30119 0x1c408642ff85fe 0x424580832c86ef 0x1e52196c0fb021a) (w 0xa9e07180fb054e 0x85a1c4c8891665 0x1e0c1c48ad9092e 0xe6e079808c842f)))) (q (q (q (w 0x22cc442830f034d 0x18c04686d904b2 0x3ec085806d00ee 0x2be08980ae834f) (w 0x23423388a3083d 0x44e2ec873d0106 0x3ec3a38d4f0621 0x119c26f85f509ce)) (q (w 0xc3e0698181092e 0x2da4188c5350ff1 0x10543e5830f1806 0xe9e4b2808e861f) (w 0x2d941ea83df0106 0x1fa42ec84150c2e 0x16b429343a98fb6 0x300c0c084e70ae6))) (q (q (w 0x34c2ec830f0752 0x1a1a187c7db0fd2 0x34c20a8b670b9e 0x2bc19385948753) (w 0x18642b983d9038e 0x17ac1d485150bb2 0x173c21a8083159a 0xe745b384a901ba)) (q (w 0x105439e830f0732 0x1f6c3f480d30bb2 0x300c2708454838f 0xc3e233873d1146) (w 0x1be03780650119 0xd2625483490869 0xdb61b6819d0a51 0xe76046806b021d)))))))) (q (q (q (q (q (q (q (w 0xea627f8179129d 0x5fa153c2a70e1d 0x90404741fd83fa 0x6440cd88aa87ab) (w 0xc9a0c8c29901f6 0xa6419281cb04ae 0x9be19f826e87ef 0x1cf460188a310cd)) (q (w 0x5842d18176885b 0x10d61a786608867 0x9ca21ccc3d012d 0xb8223ac0d502ea) (w 0x5dc13c42e18336 0x174c15086a504aa 0xe0c68a81c88913 0xa7410581ca897f))) (q (q (w 0x64c0f1420b852e 0x28344508257052e 0x95e11e83828327 0x2cea14bc9ab097d) (w 0x184035808d01e6 0x132407e87fe8987 0xe4429540fd887e 0xd5c3fc82a10bae)) (q (w 0xba40c2818d030e 0xbd438780eb128a 0x25820c3c0fd1002 0x1fdc2a6853b0336) (w 0xa9412882770ba2 0x4120c6c0fd1002 0x1b3407182a100e2 0xc6c0a38209045a)))) (q (q (q (w 0x6340c38794820b 0x1f6c30186ec830f 0x63605880d901a2 0x843ca82f50209) (w 0x61c162864f0dda 0x416102873d031a 0x229c568808718e1 0x91c121801d0636)) (q (w 0x66c0e5408785ea 0x66458d8192830f 0xe0c0e5817302f2 0x61c3fc85310fee) (w 0x8ac11786cd00e2 0x1c3a104c2990e7a 0x824117c31b05f6 0x8b4117420985a2))) (q (q (w 0xb4404387950412 0x1ffc3fd87af020a 0x3f4400843f0992 0x41612287ca810f) (w 0xae015802910e5 0x110a104c2cb0491 0x64a117c445079e 0xe0c0b981790736)) (q (w 0x153429a87cb00ee 0x1cf40cd81990ff2 0x130c0e542438532 0x20042ed82990486) (w 0x6341c5424381fa 0x5843e5808d08d2 0x714030807700d6 0x10fc26487ff0396))))) (q (q (q (q (w 0x1fe461487f6831b 0x1dc3e585350a72 0xa8423481610012 0x10fc26487ff031a) (w 0x90c3ca80fd1002 0x636121879508c2 0x632121c5db0c21 0x91437a418d87aa)) (q (w 0x63429d818d0fee 0x98402e42498fb6 0x244c471405d82c6 0x1e5412f819f03ca) (w 0x17fc02e84691102 0xc6a02ec7f90e7a 0x58c0d88005003e 0x12d402e82c10bd2))) (q (q (w 0x24bc1ab848b0882 0x10942b98c290bda 0x14ec29b87f70ff2 0xb44124840b016a) (w 0x3f440087fb0f5e 0x13243ff818d010e 0x60c3ca4005887e 0x1fe46148013030a)) (q (w 0x200429d85370fee 0x1e5200fc18d01fa 0x1400f405d8042 0x59c1d9825e800b) (w 0x291414a89570412 0x1400f82d104d6 0x13243ff8087031a 0x66c33b4005887e)))) (q (q (q (w 0x21e10581c8803f 0x412032c19900ca 0x4163fc854d0a6a 0x14fa0b1c4ff10ad) (w 0x1443068663076e 0x1462e685ef0abe 0x12645098d4f11c1 0x14020b3c5d909be)) (q (w 0x15cc1b641838e92 0x78c0b78382831b 0x7120cac195009a 0x9142c6419982de) (w 0x65c66541b18c36 0x128424880148413 0x2de432981508417 0xae42dd83270a1a))) (q (q (w 0x156404a887508e6 0x136451441518b92 0x14bc11080888493 0xdbc223872106e2) (w 0x8dc2c1408989b2 0x10aa130cd1d0b22 0xf40bf426b870a 0x4c054403d926a)) (q (w 0x8f42cd42778ab2 0x5dc28842958aba 0x2d3c08d808c854b 0xb06486837a8573) (w 0x2e5a165c57310b2 0x6540e242e987e2 0x10e2478042832b 0x165a17dc3f10029)))))) (q (q (q (q (q (w 0x521b6c3fd0ac6 0x26c40ef837b89ca 0x5cc2ae831e83bf 0xe2e26b8014870b) (w 0x17242b381730a1d 0xece035808c8737 0xf3e12c83b780c2 0x594331816f0c65)) (q (w 0x17342ec80fb0e4e 0x31401f41658542 0x1a0c134403f81e6 0x1fa2134c2510542) (w 0x120c0184425800a 0x11064b1803180d2 0x60a072c0e517f1 0x1d0c50985c705ba))) (q (q (w 0x14400a84df0836 0x21ac2e681650c62 0x5962ec80950bde 0x60e12080710705) (w 0x63c3ba849918f1 0xa6407d81931a72 0x51404a886b0e06 0x9a2221c1450e1a)) (q (w 0xa642ed85d1007e 0x9a62c9858c807f 0xfc13480010885 0x1712134c2df0cd2) (w 0x5dc13e8273065e 0x154c19782a484fb 0x110e29c87ea854b 0x2de417787c50029)))) (q (q (q (w 0x5842d881390932 0x327c4738b23013a 0x2e6431880010bde 0x4e616f8749058a) (w 0x4e415081650095 0x10ba09cc2df0002 0x9f405881b3054a 0x163424185930542)) (q (w 0x4e613482df0272 0xe0a0b2c0510029 0x169c11b81950766 0x17441fd80d10e9e) (w 0x26020cac1770542 0x6544c741398272 0xc443e541b38e7a 0xa6462341398272))) (q (q (w 0x1b040a0870284d3 0x12e150804a84fb 0x38c09d42a58fd6 0x26bc0db80148277) (w 0x4e426d86350302 0x6de29a87c88303 0x4e400581810966 0xed417480148273)) (q (w 0x4da0c0c63502ee 0x14d43ef41378592 0x1e5a09cc1390f8e 0x52164c0690b26) (w 0x18c443581670102 0x9a46a240818bde 0x19ea0b3c13900ee 0xd1c08988a3083e))))) (q (q (q (q (w 0x17640b98511067e 0x2062ec80808227 0x204557843f0881 0x59c69c827f012a) (w 0x2d0c38741738272 0x1534137830f01c6 0x4e403b816702e6 0x137c24c826a82cf)) (q (w 0x21ac0c782e7002a 0x36c0b341738c62 0x20437441678272 0x25416882cf0fca) (w 0x1942ae81128103 0xa6407d84670326 0x1f7404a87910bb2 0x9fc09d877280cb))) (q (q (w 0x20412382670162 0x4e4298806504fe 0x4e406d81670fbe 0xd7c1d8867c80cb) (w 0x85418580f10ed6 0x51438680e70816 0x1d243f540818ef6 0xb1416880e7081a)) (q (w 0x36c1be808081b7 0x164c40140818a62 0x204262881100d2 0x2060328139084a) (w 0x1dc14c88d9012d 0x44e0f7816c812f 0x20431a840100ee 0x285438540818272)))) (q (q (q (w 0x59e2758bce8277 0x12ba0c7c555164d 0x7be04b819388f2 0x91c0ee81670795) (w 0x59e2b88469004e 0xc9c0df81b50485 0x135c258891919ee 0xa54362842b0612)) (q (w 0x1e420dac4010c6a 0x1f7438281b50276 0x2043ef87d90a62 0x19609c809500ca) (w 0x3d425f81750119 0x1c92040c2a101f2 0x1dc01f81a70476 0x95a01fc18b0bb2))) (q (q (w 0x204086413b82de 0x2aa040c0770542 0x1d453d838f0926 0x276a055c0950806) (w 0x2020d3c4af0bf2 0x19409c8095007e 0x120c4968412807f 0x24bc19783528103)) (q (w 0x1faa0dfc2d5036b 0x131433881dd8a62 0x2540ca423b8002 0x16240148046832b) (w 0x1fb2121c2150616 0x120c531824303ba 0x95e04f854d17c2 0x9ae090837d032a))))))) (q (q (q (q (q (q (w 0x9aa14ac2370705 0x4e411d840d0042 0x77211dc03f00ca 0x25400084c5039a) (w 0x9d416281b48003 0xe0c13d832704a6 0x25403b84250542 0x7362e88177081a)) (q (w 0x7342a6814b04ad 0x4010840d06fa 0xfc03281390476 0x12cc29882a48003) (w 0x19401f80010016 0x1dc15085608003 0x1960328139007f 0x12aa09cc2970391))) (q (q (w 0x6000870b00ca 0x16e0e4805b097d 0x149c29583730451 0xb84043406591e6) (w 0x68c0cd80fb0532 0xd1c13641cd89fe 0x6741b480770556 0x1b140a14229968a)) (q (w 0xa6417e81cb03e6 0x2e620a1c19b00ee 0x8743cf423b83aa 0x95e2c98794843b) (w 0x87412b859312e5 0x8ec614819b030a 0x145c192421d8002 0xf544c842578336)))) (q (q (q (w 0x21ac318831d002a 0x9ae00085731a26 0x11b213ac5390fed 0x288214bc76b0062) (w 0x874135829704ae 0x87621f80010ae6 0x18c4699821b10c1 0xd9a10dc5730bae)) (q (w 0x1dc0ad826d15b2 0xda42b98449031a 0x8740adca750b82 0x8ec221421d8002) (w 0x4073840d0f92 0xedc193818684af 0x2fbc55f80f3061a 0x15cc0cd85170532))) (q (q (w 0x2542c98a2104d7 0x16e2152c2570002 0x14e433c8c71179e 0x2d405e840b17a6) (w 0x9fc123846908c6 0xa94146857b052e 0xb4421284830b26 0x141a12bc21d04ae)) (q (w 0x50c164429781ce 0xa5c168842508c6 0x404a825706fa 0xff400a421d843a) (w 0x2d1c2dd82cb0aca 0x95e02a863509b6 0x93c08f823d06d9 0x66c29385bb0c4a))))) (q (q (q (q (w 0x8f631a85730bae 0x17b40da847703ed 0x58422186350c8a 0x4dc20682d108d2) (w 0x25412b800b0f92 0x192c1208430826f 0x2c11e8793026e 0x254000821d04ae)) (q (w 0x78c2c08c2c826f 0xe44129816f0552 0x7043aa860b08ea 0x175c30c82e501a2) (w 0xcbc195416f8542 0x174428785130aa6 0x520dac4ff02ee 0x21ac3188051063a))) (q (q (w 0x78c129827880a3 0x5dc2e8820917ea 0x70604a84ff066a 0x175c2b980510071) (w 0x120c0da812283ef 0x2540fb815b0247 0x6ca0fbc001026e 0x65c0e541b3826e)) (q (w 0x6cc13a4197846e 0x40ad81f70f96 0x10340b788ce82b7 0x4dc000809501ce) (w 0x1044023416f82b6 0x52c12141b39642 0x7de180840c8397 0x48e00081370245)))) (q (q (q (w 0x2cfc0f1825b0551 0x174426580530412 0x186427f833502ee 0x25aa029c18d0bae) (w 0x404a81230286 0xdfc1c0412382de 0x257a0a1c27f013e 0x50c3e681b30a0a)) (q (w 0x27c18585891246 0x17f42418bf304fe 0x50e24181b506a2 0x2fcc13f809f0395) (w 0xdf446a85fd0906 0x56c09b81230286 0x56c212816f0002 0x18d454081648247))) (q (q (w 0x14c0dd81c08287 0x175c04a8c290302 0x4bc0d3405380aa 0xff42c885530016) (w 0x45c15d82b30c6a 0x164419383c1184e 0xff44c8890d0596 0x103402986e3002a)) (q (w 0x15431a82570286 0x42eb80950ae6 0x1c1408bc123026e 0x12e41cb864c8247) (w 0x5a400380270182 0x28541358790800f 0x48c38582570fb2 0x30608b80950002)))))) (q (q (q (q (q (w 0x25400082570e09 0xc9c0cc412f822e 0x66c55f830d1142 0x20da09bc2510316) (w 0xff414382cb19f2 0x1c2c25880eb05ee 0x18d402981430dc6 0x1f642eb812300aa)) (q (w 0x30409b8791025e 0x14e08b80950002 0x75a060c1450d51 0x108433740eb816a) (w 0x45e14680eb0c7e 0x3512091c4ff0779 0x844b5412f8042 0x50e3458bf4826f))) (q (q (w 0x1fe20adc2530c81 0x14dc0a287ff029e 0x10320b2c05305de 0x53c3ea41698642) (w 0x5be029853d1382 0x14ec3a6814f1011 0x5cc36b418180a6 0x25438687190e06)) (q (w 0x62e4ef871282e7 0x39c387814b02e5 0x277c3fb416582ca 0x14ec3fc81738f96) (w 0x14c0a285370a7a 0x1e5a0c6c145084a 0x10a4078419993be 0x24bc2d081a7979e)))) (q (q (q (w 0x2f429e853b0536 0xb44029848312ae 0x5960c6870f02ca 0x6363c781990f31) (w 0x4da0ccc34b0f59 0x27dc00a413782ca 0x6d635480528367 0x1760b2813700b9)) (q (w 0x14dc0b7818b0301 0x17417b82ef00a6 0x19ac1d8825e826f 0x91c03480f11786) (w 0xfbc30340f185a2 0xc5c0b2c4831786 0x120c5f983970d3e 0x1124384416f8bfa))) (q (q (w 0xa240c287130ae6 0x1a0432880bf0132 0x168401483b10676 0x2045e186070296) (w 0x14ec0b782d31692 0x120c07885370a7a 0xbc417b8053026e 0x5a209bc05d05ea)) (q (w 0x14c17780e70a6e 0x30a43f54181826e 0xa2411781850fda 0x1a0432880bf0132) (w 0xa41d8867d0676 0x181c0a585a10b3e 0x2d240408bc30c92 0x14f429d816f05a6))))) (q (q (q (q (w 0x120c0788bf30a6e 0xbd409b81810bfa 0x20602e805305e2 0x176040898d00b9) (w 0x1f2c3fb89df0849 0x14f429d87f90103 0x5fa04cc0530a6e 0xb0432540bf83e6)) (q (w 0x100431a8573184e 0x16ec2fa81b281e3 0x18a43a689c10b56 0x2542ec84db04ae) (w 0x4de184863500a6 0x4dc25980f10f91 0x14c04a85370a7a 0xbbc02e800b01e3))) (q (q (w 0x30a4322821e80bb 0x14ec2c98cde826f 0x60629b8d2282df 0x8ec3ea418b80a6) (w 0x16b410d41b393be 0x6cc3d6880914ea 0x14c29d853d012a 0x5bc00981988377)) (q (w 0x6340c581730376 0x14c29d853d0a6e 0x17406d831a8027 0x4c09780530a76) (w 0x36e09b87968027 0x14c29e89df0e11 0x97a097c0531ae2 0x16842d283af1236)))) (q (q (q (w 0x6140d28285040a 0x5be13f8c290c8a 0x5ba0b9cd7100a5 0x1034157848305a6) (w 0x5cc6148749030a 0x51416281b5025e 0x26429d805d0636 0x2702009c01300a6)) (q (w 0x14c29b84b30efa 0xb8a02ec0130c6a 0x95c06d87c90802 0x14f404a805d0ae6) (w 0x3c431a80530a76 0x1faa04cc0130016 0x17412b80db826e 0x2c078809904fe))) (q (q (w 0x14c04a853b0026 0x1a7c18c81648027 0x1762418a6d0c86 0x204204cc6311819) (w 0x1b44202809900ba 0x2034119822d0462 0x14ec3a689c10ff2 0x4c11580530a6e)) (q (w 0x7a4116805c8133 0x172410d405d8906 0x144177807a81e3 0x1462b985d7029e) (w 0x63203dc4050495 0x14ec29e85190376 0x3c43f5412f80a6 0x2540978793081a))))))))) (q (q (q (q (q (q (q (q (w 0x2022078c0530a76 0x14604a81b300a2 0x14428c80db02d1 0x26407380f104fe) (w 0x14c009853b0a7a 0x120c5f9805c80a3 0x4c29d80510bfa 0x14f429d808100a6)) (q (w 0x1b42028c0530132 0x25429b825714f2 0x4c029823300a2 0x13e41ff811e80bb) (w 0x101c31a800b11a2 0x4c029823300be 0x2604009c05d00a2 0x1b22028c0130fb6))) (q (q (w 0x144009814114f2 0x1c82029c0130e16 0x50436480510c6a 0xffc374405d8026) (w 0x137426b84b1027a 0x18d40a086c900ba 0x14c385801300a2 0x247400a40138026)) (q (w 0x1462b9863500aa 0x11a2029c34102fd 0x4a02ec5710972 0x125400a408192ee) (w 0x34e44b28bbc8133 0x7ec0ec80f5011a 0x1764158845716ea 0x315a06dc013082a)))) (q (q (q (w 0x36c078c70f038e 0x36e21f80130846 0x228a097c13d0de1 0xe2410b887d1136) (w 0x114c05280950f06 0x40616c8100814b 0x36415084890739 0x184a0a7c41507b2)) (q (w 0x41406d8245028a 0x2d0c51040db8026 0x3d404683a9143e 0x17641ec845701c6) (w 0x36c0098a67082a 0x5940a7801282cb 0x20400980db14ce 0x20431a81de8103))) (q (q (w 0x36e29e80818026 0x23406b82230f51 0x36c22b8b7501ea 0x20400984150bb2) (w 0x4c20a85d9014a 0x35c11187ac814b 0x2140408293011a 0x4c052802f082a)) (q (w 0x344c49280128103 0x138426f801509b6 0x35c04640858102 0x97406e88be814b) (w 0xbdc05886b70dae 0x52c02e8571029a 0x20426f84e10846 0x351421180f10026))))) (q (q (q (q (w 0x10fc04084db06fa 0x98a042c0850026 0x9a2058c09504d6 0x4c058808500c2) (w 0x2d9a042c08506fa 0x2c62e9841501b2 0x138426f8015010a 0x21629e80130102)) (q (w 0xb3c3ff8b850dd9 0x1dc14740d785a2 0x34e41e4896881b7 0x138426f80150026) (w 0x1f2a06ec0850102 0x136c04280dd01b6 0x20427084df002a 0x4a43fb40858026))) (q (q (w 0x136c009853b020a 0x20427084df002a 0x1be2040c08501ba 0xeda042c7e7073e) (w 0x3760cd83f71166 0x15242a28b6f02d5 0x4a6040894a81e3 0x1954217802b0c79)) (q (w 0xa3400e8b6b040e 0x732015c0eb048e 0x1c0c50f87130bba 0x514075c7090a6a) (w 0xe6c1048bbe829f 0x20740ea85c90ab2 0x287401885dd09fe 0x20421f8819056a)))) (q (q (q (w 0x2de2018c095029e 0x16342e485591a96 0x13ac65e416585be 0x59428c8b3d0422) (w 0x5840f682c5058e 0x81c2d184771646 0x51447f801d0056 0xc407882f90f66)) (q (w 0x212018c14f087e 0x15f2042c0310102 0xf4404e86f70866 0x21464f87b3028a) (w 0x26040a78031087e 0x19ac403825e8063 0x37604a80dc810b 0x1bba020c04100a5))) (q (q (w 0x10467b405381a6 0x4443fc4041867e 0x53e39780148223 0xcb20b2c63703bd) (w 0xa6407d89b90532 0x1134124801482d3 0x1f9a0b5c637075a 0xf8c2a0416f90ba)) (q (w 0x135426c860882e7 0x12a424b80148317 0x116c0b88014831b 0x6ce04a81e28333) (w 0x198a0dac0951225 0x2543dc41bb812a 0x72e04a83a0838f 0x2b6a0ebc0950d71)))))) (q (q (q (q (q (w 0x25445141d9812a 0x78e04a87a683bf 0x3fa0f4c09511c5 0x25405040ff812a) (w 0x7b604a86de8143 0x8fa0f9c0950471 0x2541ac41fb812a 0x86e04a83c2842f)) (q (w 0x21f210ec0950a8d 0x254056421f812a 0x88e04a8226815b 0xb2a113c09504d5) (w 0x62c0b54095812a 0x18dc0a8422d893a 0x7c2118c4a502ca 0x5e428941f186d2))) (q (q (w 0x2342d785c11752 0x13641b88b651816 0x5e614c80fb0bc2 0x22206ec29901b9) (w 0x1b40fe40898aea 0x5b20fec26f19ee 0x7a2119c3ed06c6 0x126c00a41b5836a)) (q (w 0x62e26c818b03d3 0x25da0e5c2010395 0x7ec22c418b8316 0x7140d4838283f7) (w 0x1e642da88108353 0x13fc0cd8526838b 0x8de24f82be8403 0x21a0e7c299039d)))) (q (q (q (w 0x177c0cd829d079e 0x31c05242398532 0x24bc03481a6814b 0x120c2bd80bd05a2) (w 0x1dc14c843880d3 0x32e24680ca817b 0x69e21c80f3076d 0xedc06380f30211)) (q (w 0x2554024808a818f 0x4ac38081f500fa 0xd0c21b40498266 0x26c10b843680fb) (w 0x2440f085cf0446 0x4841cc83a307c6 0x34c0ed87310846 0x48612288088123))) (q (q (w 0x1c42038c0710871 0x914405412b848a 0x243436241338fae 0x2320edc3090af2) (w 0x4843ea41e18ad2 0x85e16883a48243 0x802111c077021d 0x131440842018bbe)) (q (w 0x8f62cf83328477 0x8fe3ed80310fb1 0x90e3c980810f41 0x92640980810fd9) (w 0x92e31b81d502a1 0x1fca127c4d50029 0x138a128c81d0102 0xbfc38142578336))))) (q (q (q (q (w 0x1c34040871a84bb 0x1fa4040880084bf 0x12603f804884c7 0x1e7a135c3fd05f5) (w 0x464565427580ce 0xb5c4754119859a 0x82c01e42858bca 0x15f42ac85c916da)) (q (w 0xf631b80a709fe 0x4da04cc4a70131 0x163c1f8857f03b6 0x44437841378c6a) (w 0x49c47f41db9022 0x2043f5412785f2 0x7c3c842879016 0x12d43e942898fba))) (q (q (w 0xbe447f845d030a 0x1f2407387c6851f 0xa5e1dc83008527 0xa02070c0e10fdd) (w 0x4143ed429d8026 0x1b9c11887cc820b 0xaa619487c8854b 0xaae3e480810fad)) (q (w 0xabe37c80810dd5 0x11ea159c0130fcd 0xbc38542bb890e 0x8dc0aa838a8583) (w 0x556109849f0e36 0xafc371848f03d1 0x136412741e9848a 0x1d603a80ab04de)))) (q (q (q (w 0xa3a055c48317b9 0x28043c2423786d2 0xe52037c06f0f7e 0xd42127c0e70816) (w 0xb2605e82bf81ba 0x1fe43f6802f05bd 0x16f41b042c98592 0x64417e8087084a)) (q (w 0x177c0cd82bf00ee 0xcbc06540878532 0x25c03b87bf0de2 0x21c3fc87df05be) (w 0x2d3c1ba42bf8592 0x8e41b080f781ee 0x7c0e683dd084a 0x4720e6c5df0402))) (q (q (w 0x7343f680fb06ee 0x98215fc299057e 0x18dc20081990abe 0xb7c07d85e101fe) (w 0x4c11d88110ff2 0x542043c2c9010e 0x5c410580151a4e 0x5e42f08637045a)) (q (w 0x8ec40887f901f6 0x21e15f8087039a 0x15407fc1d30fe9 0x1e4c4f988c9002a) (w 0x1dc043828d084a 0x30920a8c37d01b6 0xc4c119826d17d2 0x1dc04085e714ce))))))) (q (q (q (q (q (q (w 0x1c740a887f282f3 0x1e4a0a8c179084a 0x5e6009828d01fe 0x73613181d30f29) (w 0x1dc14681790626 0x1fca0a8c08702a2 0x216a0bcc42506ba 0x98c216841b054e)) (q (w 0x5e41b483131126 0x10220a8c07702a2 0xa340e9422d8482 0x20450e8a2104c3) (w 0x224105814e854f 0xa9c5198637089a 0x11b40a88351010e 0x327c0ed408982a2))) (q (q (w 0x1e6401787df04c2 0x1fe412487ed05be 0x5e2044c0870112 0x8a4009879301fe) (w 0x6f20a7c28d048a 0x9940b0831f0aa6 0x2d1a0a8c24705a2 0x47c1f88095812a)) (q (w 0x1fd42c786350036 0x4c07f401b82a2 0x10943c981790036 0x21c044814f051a) (w 0x23445d825a8037 0x10540d983d9014a 0x29c2e783a9070a 0x3fe2ee84ff0412)))) (q (q (q (w 0xa340af84cd01d5 0x31c2075c2430102 0x1c6c05a84cd003a 0x9843f382d1042e) (w 0xa3407f80eb048e 0xa340e680810a06 0x21c00d8089029e 0x18841fe8b30816b)) (q (w 0x5c40dc856b002a 0x61407186f70a4e 0xdcc47f8b7f12e2 0x1f9417c8247051e) (w 0x3fc12582510f3e 0x3ae2ee84ff014e 0xb1406b81d50c29 0x6cc0b085f311ce))) (q (q (w 0x17242ac839b0afa 0x3ac3ca87ff0412 0x53c00d85dd016a 0x6e044808709fe) (w 0x76a044c1b90ec9 0x1e6413080b5862a 0x6e043801b0492 0x4b2043c0770625)) (q (w 0x25206bc0c3022a 0x57a04ac3f109ba 0x8e2075c28d1282 0x8b429140ff838e) (w 0x82407f87030116 0x123c21b85a90b5a 0xd940088419002a 0x36c03787bf014a))))) (q (q (q (q (w 0x4603b878d13e6 0x288414c81a70471 0x4600d80050022 0x61c120814100bd) (w 0x8e44ae806b0e16 0x10fc00883310532 0x4600d80050016 0x9fc037c2610db5)) (q (w 0x456008801b005a 0x47e13084810819 0x45430c801b087e 0xedc0e440118022) (w 0x89c11c803501e6 0xdea079c2990336 0x45602a86350dc6 0x82436a808b0459))) (q (q (w 0x10dc2d485ad0282 0xd0c02a848f0e36 0x36c0528365002a 0xacc03b878d13e6) (w 0x45450e40558016 0x2c159802d00aa 0x4600d80050022 0x15d415b834303b1)) (q (w 0x80400f823901fe 0x9d200fc3a90b9e 0x1bc21f828d04ba 0x6c0168005003e) (w 0x254028401f8022 0x32043d040518c6a 0x4400580f300a2 0x7e00f801b000a)))) (q (q (q (w 0x1460ce80590a55 0xf7411c80f712b9 0x140c19882890402 0x4c08f87e680ab) (w 0x2c008801f00aa 0x4600d843f000a 0x12cc14c80710239 0x6c0088005087e)) (q (w 0x1e6450a8712803f 0x4600d8011003e 0xa6407d82e10215 0x10541ec80a512d6) (w 0x51412f401f91aa 0x146400f801080ab 0x14644b58010803f 0x1c0a02cc42301e6))) (q (q (w 0x4402c814504ae 0x59a00fc01f0a32 0x15c400380c90166 0x1e00884690166) (w 0xb40648aaf0e32 0x7c21185190022 0x1be0a2801080b3 0x146402c807184be)) (q (w 0x994151826680b3 0x2c2c20a89108117 0x49c1088621096a 0x74078808b058e) (w 0x38c0a5811911ae 0x108c28c80111072 0x7c17c8619048e 0x16417c865b00b2)))))) (q (q (q (q (q (w 0x7e00f85190022 0x16612380ed0115 0x994013868d0875 0x682013c24704ce) (w 0x1f5c2058593122a 0x13a41d587e702de 0x22e2fe827f0026 0x4c04580eb0fe9)) (q (w 0x22e00f85190022 0x15f40be823d0fd5 0x168c28f8161024e 0x196c00e823f001a) (w 0xa0417c81450232 0x22c206829301c2 0x146400884e90026 0x1a43f3400d803e))) (q (q (w 0x74c034c2470026 0x844485408b851a 0x81c015851f024e 0x46446b865b0fb2) (w 0x384140806f05f2 0x341be808b081a 0x7c00985190022 0x10fc038400d848e)) (q (w 0xc2015c519001a 0x4400f800d046e 0x1e42006c02b0a32 0x340e7802b8156) (w 0x146400884bd003e 0x44009894a80df 0x1032038c01f0a32 0x3ac038801f00de)))) (q (q (q (w 0x1c400f8519081a 0x7c28c80110602 0x1624022882280df 0x11625e828d0262) (w 0x1e444a4879b081a 0x6444b540718dba 0x7c006806f0062 0x63a006c5190022)) (q (w 0x12dc33a866d0576 0x9c1788c530976 0x59c65282d100ba 0x2cc123828d15a2) (w 0x108c0168aaf000e 0x163400fc2470f7a 0x1c2202ec02d001a 0x4450a806f8a6a))) (q (q (w 0x14d4155405d80ba 0x176006805d0492 0x34408880d000d 0x1b8c26b8a2e800f) (w 0xd6c29881e901b6 0x914006801f084a 0x108c016800700ba 0x7e016800d0362)) (q (w 0x1741228531050d 0x7e006801f0492 0x4202ec0c70871 0x25a2045c00d1a42) (w 0x172045c08b0a6a 0x34334805d8532 0x2b9c1c74095803e 0x10940f48401132a))))) (q (q (q (q (w 0x343d080db12d6 0x25403b802d003e 0x2ac05e80948157 0x7c02e8792812b) (w 0xeac334401f812a 0x1ba04ac01f001a 0x1e3a037c0111042 0x254008806f0a6a)) (q (w 0xb400f86db003e 0x57432e803680df 0x28fc0f384c1099e 0x208400b8639004e) (w 0x187c5fb828d000e 0x184a003c4bd0bca 0x7c03782451042 0x9140068be1001a))) (q (q (w 0xb400681b100de 0x9140ee401f80ba 0x343f685350f92 0xeac015401f803e) (w 0x4941688058804f 0x1094198800b16fe 0x7c00082b5004e 0x14d41494027801a)) (q (w 0x3400f80270476 0x39c0348424804f 0x43f384850f42 0x9c1be800d003e) (w 0xa340e987988057 0x93c0038790806f 0x4043b582bd006e 0x17f400f800d097a)))) (q (q (q (w 0x1c2a003c02b0bca 0x1094198800b1042 0x1e015801f000e 0x24e43108825082d) (w 0x44a01bc2f9097a 0xdc26486370802 0x1c206823b04ea 0x9c03b801f001a)) (q (w 0x164c1ad40078056 0x1f9c24280e7084a 0x9e006801f0002 0x1c2a015c0451291) (w 0x7c16881450536 0x1f1a022c0270bca 0x109400581ef0a6a 0x1c00f80450022))) (q (q (w 0x11600f81f70023 0x9c3e380df016d 0x1034073800d0476 0x12ba013c01f0022) (w 0x1324013809701de 0x7c008840d008a 0x4d45bf4007800e 0x11f42b684d307d2)) (q (w 0x5c30289ff0916 0x17946048247051a 0x4617c82d10f66 0x43fa87ed0fde) (w 0x1c00f87d9001a 0x1bac04b81b68003 0x43c987ed0b0a 0x1c006801f0fb2)))))))) (q (q (q (q (q (q (w 0x1c18081788003 0x6000801f081a 0x30c10f40078252 0x10043b981d102da) (w 0x2200fc0010dee 0x25bc377400987aa 0x3420a81b1048a 0x2e143ea40278002)) (q (w 0x40068031013a 0x83c07880028063 0x14d401880270e16 0x51417c82470a62) (w 0x1c4c000843f0296 0xae2001c00d028a 0x1ffc30d801f01ea 0x39200fc001001a))) (q (q (w 0x4645bf801d058a 0x1564137842d1aaa 0xa342a686ed0b92 0x14c417c8247001a) (w 0x1dc000843f0036 0x11340ef816c803b 0x1bbc31b840104de 0x1dc00f801d1512)) (q (w 0x421f801b0a62 0xa943e5401d8006 0x14d4298801d0faa 0x421f80030036) (w 0x2a2436b401d827a 0x1f2a00fc01f0e1e 0xb7c04e87d50462 0x6c29a800d003e)))) (q (q (q (w 0x41200fc001087e 0x2c8a013c00d193e 0x401382c10176 0x7400f8709059e) (w 0x10fc001801b0a6a 0x30fc22640038002 0x8cc62a896b0f2a 0x19a45f0807704de)) (q (w 0x400680030f3e 0x4200ec7b30007 0x6c00681050ff6 0x1b2200fc001087e) (w 0x1ba43ee814100ea 0x1d42013c001005e 0x11440fd819906f2 0x13cc225844f0282))) (q (q (w 0x204006840102da 0x1bcc00840318002 0x9c5ee84770062 0x10fc00d8531003e) (w 0x34c39f40278002 0x443e34031882a 0x2743e587d10062 0x14d4006802705be)) (q (w 0x4f4000843f0036 0x135413780148023 0x3420084f30c26 0x11dc0008a4b00ee) (w 0x44384801f17ba 0x10fc00e801b0a6a 0x1b82008c0030002 0x115c06585b30112))))) (q (q (q (q (w 0x135407a816d065e 0xae408d84010f7e 0x31542c9841b0f2a 0x91413782330f22) (w 0x443348be100ee 0xe001800d0002 0x32c128820b02d5 0x115c2d98089055e)) (q (w 0x1354545816d065e 0xae408d84010f7e 0x106c0038263169e 0x1f9c1378233002a) (w 0xd6c15a824500ee 0x20421f800d0006 0x1dc13440038002 0x460008003000f))) (q (q (w 0x6e00081690005 0x17840068271076d 0x9a4000800301f6 0x315c0008003001b) (w 0x6e008808b0036 0x6c008808b0e1d 0x440008003001a 0x14042ea85c68003)) (q (w 0xe00085fb03fa 0x3612f813d055d 0x2bc0cc86d90005 0x23403c8259083a) (w 0x17840b880810002 0xfaa001c0fb020e 0x40278063009a 0x11ac2ee8d228023)))) (q (q (q (w 0xdac22a838f07ae 0x3e400085370102 0x29c235401b8022 0x27043d685dd06e6) (w 0x3e404080010036 0x3e4008810c8037 0x14dc0e28812803b 0xd1c670401f8002)) (q (w 0x14ec6918369071a 0x14f466d80010a6e 0x1b6469140278002 0x429b806d011a) (w 0x429e8cdb0063 0xf42da87d4808b 0x1363d682ab0f1e 0x13e03686d90119))) (q (q (w 0x348c013826d19b5 0x7429b853d008a 0x9b2013c0010356 0x444097404583e2) (w 0x429b8713003e 0x1160278044803f 0x9c274801f009a 0x7429e8081087e)) (q (w 0x200ec0010356 0xf5c235401f8302 0x7c1b48667071e 0x6e040801b0062) (w 0x1d32008c0111719 0x664008804503fa 0x3ec2f080010102 0x4607d85e10036)))))) (q (q (q (q (q (w 0x128c10d80490005 0xff409e86e71276 0x5c401e818b002a 0x178438481450f96) (w 0x68c053853d01f6 0x444e087ad09fe 0xd52001c01d0002 0x1cb41f0815908e2)) (q (w 0x3e42f381e308d6 0x3e1b485dd001e 0x1c22008c78d0089 0x34c1a4401b8256) (w 0x13140b0857c803b 0xa040008c350b46 0x103400187d90026 0xc0bc401f8006))) (q (q (w 0xc61228032804f 0xf624f83f30121 0xf6c1ef83230369 0x30a42f683f5033e) (w 0x52022c5730b1e 0x18d412684e50086 0x1cc05689028087 0x4f400d404983fe)) (q (w 0x13e2038042809b 0x14f400180310551 0xc621180010a76 0xc3e482450fd5) (w 0x176000853b0a7a 0xd5c1e382850521 0x117c2ef8525066e 0x14dc00188290606)))) (q (q (q (w 0x12f412289c109fe 0x1745fb856b0406 0x14ec29e80310242 0x14ec29e801b0002) (w 0x1644a640638002 0x1b9c36380450f1e 0x614168814b029a 0x270403181331852)) (q (w 0x1742118003048a 0x14ec29e80310242 0x1ef402e40458002 0x14c2564059848e) (w 0x1140a581ab029a 0x14ec29e845f00b2 0x71c08340598002 0x1cc202843d068a))) (q (q (w 0x52c0a680530d9e 0x14ec02287ad00b2 0x16d409940458002 0x9144e0813700a7) (w 0x14ec29e80310242 0xc02284250002 0x14c31a8c6e80b3 0x1e3420080a50426)) (q (w 0x48402c87ad0e9a 0x429d853d0062 0x14e0018045084a 0xf4069801d00f9) (w 0x210c36386e708ee 0x117c1688141027a 0x173c018812100a6 0x9144e081370266))))) (q (q (q (q (w 0x14ec0018045084a 0x14f400d80010a7a 0x1bba00ec0010a76 0x50409e86cf0092) (w 0x117c00e87ad0036 0xc022842500a6 0x76000853b0a7a 0x23bc41c81e50311)) (q (w 0xc1c0d6834702fe 0x7c0b1857d08de 0x8ec070828d0fb2 0x74206829d0a6e) (w 0x8ec35080010006 0x103414e80010a6e 0x32b200fc003003a 0x10945a7857d017e))) (q (q (w 0x103411d8275003e 0x7400085370006 0xc62c987d8803f 0x10201ec003003a) (w 0x1c2020c55b07f2 0xc00e80010b6a 0x4c182801f007a 0x121201ec01f003a)) (q (w 0xf421283310b6a 0x4c0008003003e 0xf9c212401f803a 0x2c10a85e51236) (w 0x1f1c3e887d70816 0x14dc29e82930f92 0xc00e80130002 0x80c2418116807b)))) (q (q (w 0x103400b8c5d084a 0x1e5c205800b08de 0x201401987eb1016 0x429d801f0fba) (w 0xf4001801d0026 0x7e0018296802f 0x9642f888cb0c29 0x5fc53b852103f2)) (q (w 0x58c2be8b39068e 0x172429d80e7109e 0x177c00e840d0246 0xf400b84ff055a) (w 0x429b80030476 0x8b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,15033172055),(3,118210990366760),(4,1008897587003064360),(5,15100207189),(6,10470015062),(7,9371986444118107168903),(8,127008694264009),(9,2089172),(10,14631420108),(11,1490997),(12,1040457423105220809),(13,117104699834398),(14,1744949),(15,16979337269),(16,1499188),(17,990909030104014900),(18,138551150108828),(19,68176164077621),(21,314474552821496187610827505717),(22,16980287575),(23,123709488275657),(24,69218899334232914929565749),(25,139103523487844),(26,139649050722388),(27,572013784035156023),(28,16912449588),(29,1139541562978214089),(30,1638453),(31,110511455109160),(32,69219120663678387520708649),(33,140202833780944),(34,125902403592245),(35,1182071540036068083312607901778413882047692804),(37,1031441968183803944),(38,117104699834397),(39,140202833780881),(40,9076838540033970462760),(42,8456511574),(45,69520577260744911948415016),(47,1013427578130792464),(48,9195020328),(50,9076838540038266011791),(51,139102583701558),(53,9195003944),(59,13490004008),(61,127008023060625),(65,1008924524165496928),(66,2535571094356827459098052686889001),(67,1040455223410761768),(70,9798992004),(71,1835152),(76,139103053717710),(77,1099002018432000147),(79,1491011),(80,8523427206779434082451),(81,125909249400884),(83,127008962699471),(84,589330793846625478553500041268),(88,118211795853364),(90,126452159529056),(92,14942322109752514502662),(96,15435833385),(98,10000425012),(100,53332152868895),(102,117107988783156),(103,69218825511269061469970484),(104,10537312308),(106,10000310324),(107,990912327162503315),(108,14295408692),(110,127008022913064),(115,8322211925),(116,139103656788055),(126,123153825923159),(129,2576175535806227546357594954498079),(142,15436218470),(153,1144031411797000264),(156,8486331036304395010088),(157,828757448319205416),(159,10470162529),(161,4949474983909448271591759215239220),(164,1139534415144869961),(169,120960709206068),(170,68009936571608138043605022),(171,8080498149338322731155),(173,74357940935341591244529716),(178,139103322169557),(182,114362699792424),(185,1004416528169443464),(186,90718635196456),(187,125905154768936),(189,125905692565556),(193,101166076796968),(198,121510330744989),(201,1013427578130890836),(202,125904617898024),(203,1040432680737505320),(210,819750800901324841),(212,69520023849412203543560232),(217,12483674284),(221,139100905914420),(223,8449347444823514849309),(224,609136323244053498928696819752),(225,6789194543930004275240),(228,828753601908244520),(229,9076766473647597699204),(234,9335092958719869878472),(235,7859141735599918260276),(240,73752887671166672938516612),(245,68727664525357),(246,116011966808201),(249,12483698833),(257,572025878663061551),(262,9298113876332685008950),(266,50033618231368),(270,1099002018432221341),(271,968384434159108228),(273,110513267834920),(274,123709756710964),(276,1040457422434017320),(279,47834259382294),(281,118211393167400),(282,959367884894674996),(288,11879456808),(290,15369674953),(297,12550823988),(298,12013690932),(305,123153758814294),(309,15101280465),(313,846777896022474804),(314,117659959001142),(315,76473339781261803480842292),(316,9002839868169239298100),(317,1135023664799686749),(318,12214992950),(321,950360687451996212),(323,125352782102614),(326,67),(328,4095636594410358423596),(329,963886881912619080),(330,828758549710569512),(334,139102583947390),(335,69827377741886),(336,12415565864),(340,1139528366891368520),(341,109959619199048),(342,1040455772226904199),(344,1108007568553976006),(345,14228111444),(347,1099005318041018564),(348,1031448024156020882),(350,563017030140936269),(353,86321663098964),(365,103916399468596),(366,139100906020916),(367,15436906696),(373,959346993972412457),(377,8523595835),(383,4686036000755170058271),(408,963886880704430134),(410,127008962355252),(414,1112490274037334068),(422,572025875844169757),(424,125358688501846),(430,139103322161238),(449,828759099466383400),(451,130300651741276),(457,109960827043871),(462,828743705095618600),(467,1008920676277534853),(469,572025878663061559),(471,68726725247027),(473,80273543839784),(479,900801843922632732),(482,1013427027905683508),(486,1108009218089869459),(488,125357748617244),(492,127008023134343),(498,1040453574143418566),(509,1098979475155214388),(516,1013406682913554568),(518,138552828133500),(519,14362001425),(527,135254360244371),(530,15034138720),(538,1031442526463107124),(547,8781663611061588770958),(559,959366782899519542),(570,846777893941313576),(575,14228357204),(578,1144038014773264510),(580,7859213776699468972072),(599,1013427578130890780),(600,8302016735550037934284),(601,1035951623716372582),(607,69520023849405603923410984),(613,1099005318041018569),(643,15034138710),(653,1013431976244879517),(688,101165606961204),(702,139103724937380),(708,53332153114644),(713,1031393040654835765),(718,40546139672627045694669582568007467156),(723,9002853371271070253108),(744,16443547700),(745,16443416628),(756,8389492795),(777,15436906526),(785,1153060608197230779),(789,120960574963764),(811,117112082825268),(812,1143996227424780340),(813,8522967772538641825847),(816,118211795779636),(820,126457260458038),(837,1022420481855488052),(839,1022418281489924148),(848,1040401339421220919),(849,21104030036373592066880364656596762696),(854,959382182840803380),(863,110513267712052),(873,959367887646392372),(876,127008023060627),(893,1031444175731146949),(894,67625804152854),(898,15034122324),(907,118209849221172),(914,8412670171246765449352),(934,15436906537),(937,74659618924862195027443764),(941,1031448572971753524),(956,963852242866847796),(965,1108007568822427783),(966,127008694149255),(982,15302459433),(1049,67624126308374),(1076,9371513496330056687701),(1095,101708449873960),(1117,1031448024021835924),(1118,69824827285535),(1129,110510986133649),(1130,14362091606),(1141,572010484829143110),(1150,69827377856604),(1175,563000536661000252),(1193,68727664902197),(1197,1031445275242373253),(1198,954863736451006548),(1205,12214607926),(1218,69827377741879),(1237,12349399175),(1248,15436677161),(1250,1108012517093875847),(1272,9335151509363249086587),(1279,69827377872958),(1281,69827377684511),(1294,139653279187070),(1295,15302459422),(1296,125357748830262),(1297,125358554284116),(1334,8389361723),(1358,9335151509363249086651),(1361,73752887671172173986431108),(1370,8412670171246765342852),(1378,8117490733720443977873),(1381,69823015346224),(1386,936845489248256133),(1414,12349243527),(1417,1099008066954502308),(1424,215421516141055859897210675204),(1436,1108012517094449353),(1444,68727664771117),(1447,125909182521477),(1462,1099008066954502340),(1463,69827176546359),(1468,139103590695076),(1474,139102651064477),(1476,127007486189734),(1513,391858251249369095),(1531,572025879535558743),(1558,1108016365720846471),(1577,1819512527802261548),(1579,123155772080159),(1595,100066027905078),(1656,1013431426018943123),(1692,1278049),(1712,17046929534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744487 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1034022801f004d 0xc400fc01d0006 0x212013c003003a 0x1694168895305e6) (w 0x15ac292835711d6 0x2fdc27f85df057a 0x1f7c2f284bd0406 0x7c00b85370fce)) (q (w 0x9c00e80130002 0xbfa013c01f0b26 0x7c0098485051a 0xc00e8027084a) (w 0xc38680010a6e 0x55c02084b0803f 0x177c59c82c319e2 0x2c5a7808d12ba))) (q (q (w 0x5c27f82ad003e 0x9c21284b3007a 0x429b8003003a 0x109400f800b0326) (w 0x7e001801d004e 0x1034005802b0849 0x201401987eb1016 0x5c13f801f0fba)) (q (w 0xc29d801d0026 0xcf40e540018002 0x3640bb82a10912 0x421a8415048a) (w 0xdbc20f808c8007 0x270200bc5dd07b2 0x26400b8003048a 0x105421a803902a6)))) (q (q (q (w 0x14f4154401d8002 0xe4016804b0846 0x76000801d048a 0x8200fc00102b5) (w 0xb7431140218002 0x11943c540278002 0xcf41fd8015011a 0xa840018153086a)) (q (w 0x4025400381b2 0x5dc2e880028057 0xac00080b10002 0x65405182ec8007) (w 0xeac00e40318002 0x42a01ec0030067 0x23403081c300ae 0x94c176834f03ea))) (q (q (w 0x9e410e83fb0cae 0x36415082730506 0x5dc00e85fd0ba2 0x10fc01e84250002) (w 0x5c37d40038006 0x10541ec808d0142 0x270400084350cc2 0x14f43e4403d848a)) (q (w 0x914001803d0083 0x18ac2db8c2c807b 0x26c24f895b05d6 0x9144e084ff0ba2) (w 0x13437340458002 0x14f44e08575008a 0x89400a82450a06 0x3f400080d91176))))) (q (q (q (q (w 0xe001803d0066 0x1b4c018c2530061 0x1a3c139801d0bfa 0x415080d902ee) (w 0x91429e82aa8067 0x140c064801a807b 0x14f40018033007a 0xe4c00d40458066)) (q (w 0x4cc1228503009e 0x114002853d0a06 0xe0018033007a 0x412a80cd04f1) (w 0x9cc34780308037 0x17f406c888f0da6 0x760008177003a 0x74281853d08bd))) (q (q (w 0x8a001c0210006 0xa8200ec001093e 0x1dc09c40238002 0xc600081770452) (w 0x1841c18241027d 0xce000819502ee 0xf6046806b097d 0xf2022c1bf0df1)) (q (w 0xc43a981c10066 0x5dc00185d107f6 0xc601580230002 0x1b643ad800f0119) (w 0xe1a007c00109fe 0x2dbc2b580a909d6 0x400185e5130a 0x12629e878e8067)))) (q (q (q (w 0x12e274800f0181 0x12a026ca9d0365 0x152025c0030026 0x12c01c89c10066) (w 0x2c4c4e040338002 0x13e00085590ba2 0x9dc2bb81bb0099 0x13c0bd89c103aa)) (q (w 0xc2e880330ab2 0xc44b580010096 0xa540dd403191aa 0x2de401e868b00c2) (w 0x5dc2e883fb0afa 0xeac63b40338002 0x12c02287e68097 0x654019803904f6))) (q (q (w 0xc00981770046 0x3a2019c0010062 0x103417c85370cb6 0x116001843f0756) (w 0x179429e82150d45 0x9d4033820d0816 0xc28180450f22 0x2e46294045887e)) (q (w 0xb4c5e98833045e 0x181c1d78b210dfa 0x16242a980290c02 0x14dc197881316da) (w 0x102c0a584270a7a 0x1e8440c88690072 0xcc022829d0fce 0x4c21f809f0ba2)))))) (q (q (q (q (q (w 0xa600080310006 0xc2e8814304e5 0x14dc0ca40318002 0x51c36440338002) (w 0xf403083830482 0x17440bb82a107f6 0xc01986e90a32 0x1b22019c5370002)) (q (w 0x65437481470306 0x400181770542 0xd740a48292808b 0x6cc2bb82770076) (w 0xc01c8637004e 0x35a013c001066a 0x2e2456584b1058a 0x187a01dc185035e))) (q (q (w 0x1f1c20084f3096a 0x1f6c15985e505f2 0x12e014853d0006 0x86422384ef0b31) (w 0xd945c481a50442 0x1362ba83f10f1a 0x154c58980cf16d9 0x124c00a804d11fa)) (q (w 0x174402584770946 0x1f7c15980290fb6 0x9c23f80010006 0x1f6c01987df008a) (w 0x312019c0290006 0x406a40458002 0x13600085d28097 0x94a027c0010ba1)))) (q (q (q (w 0x416d40538002 0x16600081ba80af 0x1ab202ec0010d1d 0x40eb40638002) (w 0x1a600086be80cf 0x1c5a036c00102a5 0x43a9406f8002 0x1d6000865880e3)) (q (w 0x2a203cc001077d 0x401c407d8002 0x20600082828073 0x1de2042c0010469) (w 0x41e240898002 0x24600083348117 0x34204ac0010449 0x406c40978002))) (q (q (w 0x27600085a68133 0x5da050c0010679 0x402340a38002 0x2960008174808f) (w 0x652054c00107f5 0x413b40ab8002 0x2be0008474815b 0x158201fc001007d)) (q (w 0x409d40b18002 0x600081c08167 0xf403089ab0391 0x28c011804f0152) (w 0x27c201ec5370a32 0x15ac2bb861d00b2 0x13c2ac80ad03aa 0x8140d940598006))))) (q (q (q (q (w 0x17a400a8291003e 0xf4c03e85530ab6 0x27fc4c281eb0ad6 0xbe402c80390bca) (w 0x17740098263001e 0x1427f8091014e 0xc02787f9084a 0x2d2007c03d0052)) (q (w 0xd32013c029004e 0x1bc440981a90456 0x1c40188001004a 0x8c05580a90572) (w 0x17f4001804f0146 0x114469811c804b 0x6600c82b901ea 0x1fc04683cd0029))) (q (q (w 0x10240498ad5138a 0x2b12018c4070bba 0x15c00a82b70776 0x1b1c01881f3003e) (w 0x13c03287090282 0x25c2ee80a709fe 0x7c09e86e6803f 0x644e0853d0e12)) (q (w 0x9c0018013004a 0x200cc03d001e 0xea000c0030046 0xd3400a84af0926) (w 0x12140c281af1712 0x7e3c6808d0026 0xbe408380e30515 0x1cc207805e804b)))) (q (q (q (w 0x2240098485004a 0x2d3c00f80030f1a 0xc013804f0996 0x2c00c87ed0056) (w 0x10401e800f0066 0x3c00580190056 0x4334400f8066 0x8c05482b900e2)) (q (w 0x1e54001804f0146 0x9f2000c00f0052 0xae407a804511a6 0x12400780290f2a) (w 0xc198800f0002 0x6ca000c029001e 0x2c400400380a6 0x14131400f8026))) (q (q (w 0x601080008033 0x2a8c00fc085021d 0x26420a804d0466 0x9e000874c804b) (w 0xac41f183d7074d 0x9c2ee801706de 0x1b40118415031a 0x940c640299a72)) (q (w 0x5a012c00100da 0x6340128027003e 0x34e40368099082a 0xf9200bc8d50052) (w 0x40c0c687f906de 0x2d2425a85550dda 0xa7c47e813d14da 0x1b423b82f90bca))))))) (q (q (q (q (q (w 0x315a00fc0010fee 0x1c3c00f8039170a 0x27c00b87950fd2 0xe7200bc0210e0a) (w 0x26408480f901ea 0x1ec047401f8046 0x5140008a1f0c26 0x12c10f8724804b)) (q (w 0x403b810b008a 0x2940c28008804f 0x9c07180830516 0x14ec3e5802300ee) (w 0xbe43fb84230a72 0x5c01280010f2a 0x232004c5070042 0x843814017814a))) (q (q (w 0xb40044025828a 0xae01b80088053 0xa400486a10fbd 0x2407380390056) (w 0x2cc00180668053 0xeac0044003832e 0x843cb40298052 0x9601480248057)) (q (w 0x1601280050011 0x5a004c13d0ddd 0x9c1b5805b01ea 0xbc200816d00ee) (w 0x14dc16f80178046 0x143f5827f0a32 0x2542ce40258002 0x13420a802f0132)))) (q (q (q (w 0x2c341d940278002 0x25c014c0b100de 0x8c388813d0dde 0x443d6402f8002) (w 0x140128803005e 0x401580010fd6 0x4445e87108023 0x46000802b0002)) (q (w 0x9602680230439 0x4f437880270dd5 0xae00280250a62 0x1438680270e25) (w 0x14ec00885310056 0x21c00b40278022 0x1e401483d0802f 0x5c29c8a1f027a))) (q (q (w 0x14011801104fe 0x5c51040298002 0x37416f40178002 0xa40008017000e) (w 0x2240874007800a 0xd4425980770f1a 0x8c00880050a62 0x14ec01380070002)) (q (w 0xd9400a40078022 0x288c026821c802f 0x5a013c001007e 0x184c200816d0116) (w 0x280c0008095143e 0x64c002802d0072 0x140058027087e 0x4429d80070046))))) (q (q (q (q (w 0x1e04c8222800b 0x3243fb821d0011 0xa1c4058013009a 0x1c4400280010046) (w 0x2600087970002 0xfc006400b8a62 0x14e4155400d800a 0x14004800d0023)) (q (w 0x1e01180068013 0x2a006c96b0031 0x15400c400b8042 0x143fa82b302ca) (w 0xda40348ab4802f 0x108c50e800100ee 0x1fd40058813002e 0x5e00080050046))) (q (q (w 0x2bc19782c5125d 0x6455a838d0906 0xacc043807706d2 0x7c00880050002) (w 0x2c4098017103a 0x1401187f51016 0x14404640118002 0x8c03b80630216)) (q (w 0x284040805d143a 0xd403a804d0036 0x8c00588130566 0x11a00bc001000a) (w 0x52c10a84270672 0x102c007853910d2 0x1440588190846 0x1e8400880170002)))) (q (q (q (w 0x4a007c005013e 0x782003c00f000e 0x134001806b00c2 0x400980990046) (w 0x324003800b0e26 0x32436b800f0012 0x941e840038012 0x3c00980030032)) (q (w 0xe0028001000e 0xc37080250019 0xe002800f0026 0x1c000813d143d) (w 0xaca001c0210006 0x3243884007800a 0x260028001050e 0x64004853b0005))) (q (q (w 0x1400c896b000a 0x7cc0b940098042 0x5040f6851b0daa 0x55404d801d013a) (w 0x2540458015009a 0xd403a8d61000a 0x2e00280090fae 0x2404a826b0085)) (q (w 0xa003c0070016 0x1e21180070a7a 0xc002853b1015 0x380130002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h60 h64 h76 h79 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),(R u120 Z2054 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z291,Z1353,Z2340,Z3641⟩,⟨(R Z564 u79 79),Z1566,Z2537,(R Z3964 u79 79)⟩,⟨Z932,(R (R Z1840 u44 44) u164 164),Z2850,Z4043⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),Z2112,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),Z1393,Z2369,Z3813⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨Z981,(R u101 Z1894 101),(R u57 Z2925 57),Z4064⟩⟩,⟨⟨Z88,(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z481 u12 12),(R u85 Z1493 85),Z2390,Z3902⟩,⟨(R u32 (R u16 Z785 16) 32),Z1751,Z2700,Z4002⟩,⟨Z1027,(R u101 Z1939 101),(R u121 Z2942 121),Z4100⟩⟩,⟨⟨(R u76 Z175 76),Z1296,(R u37 Z2278 37),Z3491⟩,⟨Z505,Z1543,Z2425,Z3945⟩,⟨Z883,Z1788,(R u120 Z2794 120),Z4024⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u121 Z3041 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1131 21),Z2064,Z3198⟩,⟨(R (R Z347 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,Z3663⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1573,Z2560,(R Z3969 u79 79)⟩,⟨Z944,(R Z1866 u108 108),(R u120 Z2889 120),Z4049⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3260⟩,⟨(R u65 Z447 65),(R u76 Z1434 76),Z2373,Z3821⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2643 u116 116),Z3990⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121),Z4082⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R (R Z2196 u59 59) u171 171),Z3327⟩,⟨Z491,(R u32 Z1504 32),Z2398,Z3907⟩,⟨(R u16 Z792 16),Z1755,(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨(R Z1039 u116 116),(R u37 Z1959 37),(R u121 Z2977 121),Z4104⟩⟩,⟨⟨Z180,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3505⟩,⟨Z530,(R Z1547 u96 96),Z2435,Z3950⟩,⟨Z901,Z1799,Z2804,Z4028⟩,⟨(R u21 Z1078 21),Z2011,(R u57 Z3112 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),(R u57 Z2076 57),Z3207⟩,⟨(R Z401 u80 80),Z1375,Z2358,Z3752⟩,⟨(R Z639 u5 5),(R (R Z1600 u79 79) u96 96),(R Z2590 u116 116),(R Z3973 u79 79)⟩,⟨Z959,(R (R Z1870 u108 108) u116 116),(R u120 (R Z2906 u116 116) 120),Z4054⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1193 32),Z2161,(R u120 Z3292 120)⟩,⟨Z459,(R Z1470 u157 157),Z2377,Z3866⟩,⟨Z722,Z1723,(R u60 (R u52 Z2649 52) 60),Z3994⟩,⟨(R u52 Z1002 52),(R u37 Z1911 37),(R u121 Z2934 121),Z4086⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1265 121),Z2214,Z3420⟩,⟨(R u76 Z497 76),(R u32 Z1513 32),Z2402,Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),Z1760,(R u101 (R u85 Z2746 85) 101),Z4015⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R u121 Z2981 121),Z4108⟩⟩,⟨⟨(R u76 Z184 76),Z1331,(R u101 Z2320 101),Z3522⟩,⟨(R Z534 u12 12),(R u32 Z1554 32),(R Z2482 u108 108),Z3954⟩,⟨Z921,Z1809,(R Z2829 u56 56),Z4034⟩,⟨(R u21 Z1085 21),(R u120 Z2045 120),(R u121 Z3137 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R u121 Z2100 121),Z3211⟩,⟨(R u1 Z408 1),Z1389,Z2365,Z3774⟩,⟨(R (R Z665 u69 69) u79 79),(R u32 (R u16 Z1620 16) 32),Z2594,(R Z3979 u79 79)⟩,⟨Z970,(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120),Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1218 120),(R Z2167 u108 108),Z3317⟩,⟨Z477,(R u85 Z1482 85),Z2385,Z3898⟩,⟨(R u16 Z730 16),Z1732,(R u60 (R u52 Z2661 52) 60),Z3998⟩,⟨Z1018,(R u101 Z1934 101),(R u121 Z2938 121),Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),(R Z2220 u108 108),Z3428⟩,⟨(R u76 Z501 76),Z1519,Z2413,Z3941⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,(R u120 Z2790 120),Z4020⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z3037 121),Z4114⟩⟩,⟨⟨Z190,Z1338,Z2330,Z3613⟩,⟨(R u76 Z547 76),(R u32 Z1560 32),(R (R Z2486 u80 80) u108 108),Z3960⟩,⟨Z925,Z1815,(R u120 Z2840 120),Z4039⟩,⟨(R u85 Z1107 85),(R u120 Z2049 120),(R u121 Z3150 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1112 85),Z2055,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z293,Z1355,Z2341,Z3645⟩,⟨(R u76 Z593 76),Z1569,Z2541,(R Z3965 u79 79)⟩,⟨Z934,Z1845,Z2858,Z4044⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1168 85),Z2117,Z3247⟩,⟨(R u65 Z441 65),Z1422,Z2370,Z3816⟩,⟨(R u16 Z683 16),(R u37 (R u1 Z1677 1) 37),Z2639,Z3984⟩,⟨Z982,(R u101 Z1895 101),(R u57 Z2927 57),Z4079⟩⟩,⟨⟨(R u1 Z102 1),(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u76 Z486 76),Z1496,Z2392,Z3904⟩,⟨(R u16 Z786 16),Z1752,(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨Z1036,(R u101 Z1941 101),(R u121 Z2943 121),Z4101⟩⟩,⟨⟨(R u76 Z176 76),Z1305,(R Z2299 u173 173),Z3495⟩,⟨Z512,Z1544,(R Z2430 u79 79),Z3947⟩,⟨Z894,Z1796,(R u120 Z2795 120),Z4025⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z3105,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4147,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z3204⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2346,Z3665⟩,⟨(R (R u76 Z615 76) u108 108),Z1579,(R (R Z2566 u58 58) u178 178),(R Z3970 u79 79)⟩,⟨Z945,(R Z1867 u116 116),(R u120 Z2893 120),Z4051⟩⟩,⟨⟨(R u1 Z45 1),Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3261⟩,⟨(R u65 Z449 65),(R (R Z1442 u96 96) u124 124),Z2374,Z3823⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1703 65) 101),(R Z2644 u116 116),Z3991⟩,⟨Z989,(R u37 Z1906 37),(R u121 Z2931 121),Z4083⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),Z2207,Z3328⟩,⟨Z492,Z1507,Z2399,Z3908⟩,⟨(R u32 (R u16 Z793 16) 32),Z1756,(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨(R Z1040 u116 116),(R u37 Z1960 37),(R u121 Z2978 121),Z4105⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3517⟩,⟨Z531,(R Z1548 u96 96),(R u16 Z2439 16),Z3951⟩,⟨Z903,Z1800,Z2806,Z4029⟩,⟨(R u21 Z1080 21),Z2042,(R u57 Z3117 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3208⟩,⟨(R Z403 u80 80),Z1376,Z2359,Z3756⟩,⟨Z650,(R (R Z1603 u79 79) u96 96),(R Z2591 u116 116),(R Z3974 u79 79)⟩,⟨Z967,(R u37 Z1875 37),(R u120 (R Z2907 u116 116) 120),Z4055⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),(R Z2164 u108 108),Z3293⟩,⟨Z465,(R u85 Z1475 85),Z2380,Z3868⟩,⟨(R Z723 u80 80),Z1726,(R u52 Z2651 52),Z3995⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1913 37),(R u121 Z2935 121),Z4087⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),(R Z2217 u108 108),Z3422⟩,⟨(R u76 Z498 76),(R u32 Z1515 32),Z2404,Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),Z1761,Z2753,Z4016⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),(R u121 Z2982 121),Z4109⟩⟩,⟨⟨(R u76 Z185 76),Z1335,(R u101 Z2322 101),Z3524⟩,⟨(R u76 Z541 76),(R u32 Z1557 32),(R (R Z2483 u80 80) u108 108),Z3955⟩,⟨Z922,Z1811,(R u120 Z2837 120),Z4036⟩,⟨(R u85 Z1103 85),Z2046,(R u121 Z3138 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4161,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z420 1),Z1390,Z2366,Z3795⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u52 Z2600 52),(R Z3980 u79 79)⟩,⟨Z971,(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120),Z4059⟩⟩,⟨⟨(R u65 Z70 65),Z1220,Z2168,Z3318⟩,⟨Z478,(R u85 Z1487 85),Z2387,Z3899⟩,⟨(R u16 Z731 16),Z1735,(R u60 (R u52 Z2662 52) 60),Z3999⟩,⟨Z1020,(R u101 Z1936 101),(R u121 Z2939 121),Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R Z2221 u108 108),Z3430⟩,⟨Z502,Z1532,Z2414,Z3942⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,(R u120 Z2791 120),Z4021⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z3038 121),Z4115⟩⟩,⟨⟨Z284,Z1339,Z2332,Z3632⟩,⟨(R u76 Z548 76),(R u32 Z1561 32),(R (R Z2487 u80 80) u108 108),(R Z3961 u79 79)⟩,⟨Z927,Z1817,(R u120 Z2841 120),Z4040⟩,⟨(R u85 Z1108 85),Z2050,Z3155,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1129,(R u120 Z2056 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2342,Z3649⟩,⟨(R (R u76 Z612 76) u80 80),Z1571,(R u52 Z2553 52),(R Z3967 u79 79)⟩,⟨Z936,Z1848,(R u120 Z2887 120),Z4045⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1169 85),Z2135,Z3258⟩,⟨(R u65 Z443 65),(R u76 Z1423 76),Z2371,Z3817⟩,⟨(R u16 Z684 16),(R u37 (R u1 Z1678 1) 37),(R Z2641 u116 116),Z3985⟩,⟨Z983,(R u101 Z1896 101),(R u57 Z2928 57),Z4080⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u76 Z488 76),Z1500,Z2394,Z3905⟩,⟨(R u32 (R u16 Z787 16) 32),Z1753,(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨(R Z1037 u116 116),Z1957,(R u121 Z2944 121),Z4102⟩⟩,⟨⟨Z177,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3500⟩,⟨Z524,Z1545,(R Z2432 u79 79),Z3948⟩,⟨Z897,Z1797,Z2796,Z4026⟩,⟨Z1076,(R u101 Z2000 101),(R u57 Z3106 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3205⟩,⟨Z395,Z1369,Z2348,Z3668⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1592,(R Z2588 u116 116),(R Z3971 u79 79)⟩,⟨Z954,(R (R Z1868 u108 108) u116 116),(R u120 Z2899 120),Z4052⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1187 32),(R (R Z2142 u58 58) u170 170),Z3262⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2375,Z3825⟩,⟨(R Z720 u80 80),(R u101 (R u65 Z1704 65) 101),(R Z2645 u116 116),Z3992⟩,⟨Z990,(R u37 Z1908 37),(R u121 Z2932 121),Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),Z2211,Z3412⟩,⟨Z495,(R u32 Z1511 32),Z2400,Z3909⟩,⟨(R u32 (R u16 Z797 16) 32),Z1757,(R u101 (R u85 Z2742 85) 101),Z4013⟩,⟨(R Z1041 u116 116),(R u37 Z1961 37),(R u121 Z2979 121),Z4106⟩⟩,⟨⟨(R u76 Z182 76),Z1325,(R u101 Z2316 101),Z3519⟩,⟨Z532,(R Z1550 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952⟩,⟨Z906,Z1801,Z2823,Z4032⟩,⟨(R u21 Z1081 21),(R u120 Z2043 120),(R u57 Z3118 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),Z3209⟩,⟨(R Z404 u80 80),Z1384,Z2361,Z3769⟩,⟨Z651,(R u32 Z1608 32),Z2592,(R Z3975 u79 79)⟩,⟨Z968,(R u37 Z1885 37),(R u120 (R Z2908 u116 116) 120),Z4056⟩⟩,⟨⟨(R u65 Z67 65),Z1214,(R Z2165 u108 108),(R u120 Z3298 120)⟩,⟨Z469,(R u85 Z1478 85),Z2382,Z3896⟩,⟨(R u16 Z725 16),Z1727,(R u60 (R u52 Z2655 52) 60),Z3996⟩,⟨Z1016,(R u101 Z1932 101),(R u121 Z2936 121),Z4088⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R Z2218 u108 108),Z3424⟩,⟨(R u76 Z499 76),(R u32 Z1516 32),Z2409,Z3917⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2770,Z4017⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R Z2998 u124 124),Z4112⟩⟩,⟨⟨Z186,Z1336,Z2325,Z3525⟩,⟨(R u76 Z542 76),(R u32 Z1558 32),(R (R Z2484 u80 80) u108 108),Z3956⟩,⟨Z923,Z1813,(R u120 Z2838 120),Z4037⟩,⟨(R u85 Z1104 85),(R u120 Z2047 120),(R u121 Z3143 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1391,Z2367,Z3800⟩,⟨(R Z669 u69 69),Z1659,(R u52 Z2604 52),Z3981⟩,⟨Z972,(R u101 Z1891 101),(R u57 Z2923 57),Z4060⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1221 120),(R Z2169 u108 108),Z3319⟩,⟨Z479,(R u85 Z1488 85),Z2388,Z3900⟩,⟨(R u32 (R u16 Z780 16) 32),Z1749,(R u60 (R u52 Z2667 52) 60),Z4000⟩,⟨Z1021,(R u101 Z1937 101),(R u121 Z2940 121),Z4094⟩⟩,⟨⟨Z141,Z1288,Z2222,Z3447⟩,⟨Z503,Z1533,Z2416,Z3943⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,(R u120 Z2792 120),Z4022⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z3039 121),Z4116⟩⟩,⟨⟨Z287,Z1340,Z2335,Z3635⟩,⟨Z554,(R u32 Z1562 32),Z2511,(R Z3962 u79 79)⟩,⟨Z929,Z1818,(R u120 Z2842 120),Z4041⟩,⟨(R u85 Z1109 85),(R u120 Z2051 120),Z3158,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4143,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z332,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,Z3651⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1572,(R u52 Z2557 52),(R Z3968 u79 79)⟩,⟨Z941,(R (R Z1865 u108 108) u116 116),(R u120 Z2888 120),Z4048⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u65 Z446 65),(R u76 Z1428 76),Z2372,Z3820⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R Z2642 u116 116),Z3986⟩,⟨Z985,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u76 Z489 76),(R u32 Z1501 32),Z2395,Z3906⟩,⟨(R u32 (R u16 Z791 16) 32),Z1754,(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨(R Z1038 u116 116),Z1958,(R u121 Z2945 121),Z4103⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3501⟩,⟨Z528,Z1546,(R Z2434 u79 79),Z3949⟩,⟨Z898,Z1798,Z2797,Z4027⟩,⟨(R u21 Z1077 21),Z2009,(R u57 Z3111 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1141 21),(R u57 Z2074 57),Z3206⟩,⟨(R Z400 u80 80),Z1372,Z2356,Z3670⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1597,(R Z2589 u116 116),(R Z3972 u79 79)⟩,⟨Z956,(R (R Z1869 u108 108) u116 116),(R u120 Z2905 120),Z4053⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1190 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3263⟩,⟨Z455,(R u21 Z1452 21),Z2376,Z3854⟩,⟨(R Z721 u80 80),Z1712,Z2646,Z3993⟩,⟨(R u52 Z996 52),(R u37 Z1910 37),(R u121 Z2933 121),Z4085⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),Z2213,Z3418⟩,⟨(R u76 Z496 76),(R u32 Z1512 32),Z2401,Z3910⟩,⟨Z830,Z1758,(R u101 (R u85 Z2745 85) 101),Z4014⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u121 Z2980 121),Z4107⟩⟩,⟨⟨Z183,Z1328,(R u101 Z2317 101),Z3521⟩,⟨(R Z533 u12 12),Z1553,Z2464,Z3953⟩,⟨Z920,Z1808,Z2824,Z4033⟩,⟨(R u21 Z1083 21),Z2044,(R u121 Z3132 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u151 151),(R u121 Z2096 121),Z3210⟩,⟨(R Z405 u80 80),Z1388,Z2362,Z3773⟩,⟨Z654,(R u32 (R u16 Z1609 16) 32),(R Z2593 u116 116),(R Z3976 u79 79)⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z4057⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1215 120),(R Z2166 u108 108),(R u120 Z3304 120)⟩,⟨Z476,(R u85 Z1481 85),Z2383,(R Z3897 u79 79)⟩,⟨(R u16 Z727 16),Z1729,(R u60 (R u52 Z2656 52) 60),Z3997⟩,⟨Z1017,(R u101 Z1933 101),(R u121 Z2937 121),Z4089⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R Z2219 u108 108),Z3427⟩,⟨(R u76 Z500 76),Z1518,Z2411,(R Z3940 u79 79)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R Z2776 u56 56),Z4018⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z3036 121),Z4113⟩⟩,⟨⟨(R u76 Z187 76),Z1337,Z2329,Z3610⟩,⟨(R u76 Z546 76),(R u32 Z1559 32),(R Z2485 u80 80),Z3959⟩,⟨Z924,Z1814,(R u120 Z2839 120),Z4038⟩,⟨(R u85 Z1106 85),Z2048,(R u121 Z3144 121),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),Z1392,Z2368,Z3810⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),Z2613,Z3982⟩,⟨Z980,(R u101 Z1892 101),(R u57 Z2924 57),Z4063⟩⟩,⟨⟨Z87,(R u120 Z1224 120),Z2170,Z3321⟩,⟨(R Z480 u12 12),(R u85 Z1490 85),Z2389,Z3901⟩,⟨(R u16 Z781 16),Z1750,(R (R u52 Z2670 52) u56 56),Z4001⟩,⟨Z1026,(R u101 Z1938 101),(R u121 Z2941 121),Z4099⟩⟩,⟨⟨(R u76 Z172 76),Z1294,Z2276,Z3488⟩,⟨Z504,Z1536,Z2420,Z3944⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u120 Z2793 120),Z4023⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u121 Z3040 121),Z4117⟩⟩,⟨⟨Z288,Z1341,Z2339,Z3639⟩,⟨Z558,(R u32 Z1563 32),(R u121 Z2516 121),(R Z3963 u79 79)⟩,⟨Z930,(R u52 Z1821 52),Z2849,Z4042⟩,⟨(R u85 Z1110 85),Z2052,Z3166,Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
