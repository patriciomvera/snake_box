import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2518309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664593936) (lf 57349) (lf 57349)) (lf 483373) (lf 7449862223) (lf 893035)) (node (node (lf 900799099506311300) (lf 1925160) (lf 900799099506311300) (lf 900799099506311300)) (lf 3691405331) (lf 990909030104334484) (lf 2023669)) (node (node (lf 10537312403) (lf 125358553464916) (lf 10537312403) (lf 10537312403)) (lf 1564833) (lf 123709890978005) (lf 9445872510601273245884)) (node (lf 423372451980984334) (lf 8486466157489704943750) (lf 9445746397716005126304) (lf 3178813))) (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 113809185431687) (lf 16912449588) (lf 113809185431687) (lf 113809185431687)) (lf 34638307581975) (lf 118211661586583) (lf 958565)) (node (node (lf 14429642887) (lf 126458870415456) (lf 14429642887) (lf 14429642887)) (lf 1728707) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 319523) (lf 936859236700815496) (lf 4280131071041755185188) (lf 3162443))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 6493974569610265067656) (lf 13423370312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685107355) (lf 8255135771) (lf 8523849851)) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (lf 125908377215173) (lf 6376087639) (lf 3326217)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 468430992672604198) (lf 3228003))) (node (node (node (lf 11208417415) (lf 1335408) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14698586323) (lf 508967238281003088)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 16980091053) (lf 68725718605909) (lf 68727731888189)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1843297) (lf 3211559)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 7047274537) (lf 3342715)))) (node (node (node (node (lf 286739) (lf 10940022812) (lf 286739) (lf 286739)) (lf 1433773) (lf 14027448519) (lf 1941739)) (node (node (lf 86321394720901) (lf 442420) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 1098999269653250196) (lf 2007219)) (node (node (lf 14295408773) (lf 14227996756) (lf 14295408773) (lf 14295408773)) (lf 2105533) (lf 121510733455517) (lf 69827243532351)) (node (lf 53328528777233) (lf 44535120453641) (lf 6913040483) (lf 3211583))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 53331750395977) (lf 110016824868412175078228012)) (node (node (lf 9346855575561) (lf 13422362678) (lf 9346855575561) (lf 9346855575561)) (lf 34088551759894) (lf 999917328870719638) (lf 8389566549)) (node (node (lf 10805764233) (lf 138553498501216) (lf 10805764233) (lf 10805764233)) (lf 55530505183301) (lf 9298167940976408625308) (lf 3162371)) (node (lf 1368227) (lf 1044949476249731208) (lf 9003074085041039229124) (lf 3293515))) (node (node (node (lf 1543577607) (lf 14362632278) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 123709085524113) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252850312) (lf 14362894422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33539064504349) (lf 16846135515) (lf 8523833403)) (node (node (lf 33537051025429) (lf 16913358972) (lf 33537051025429) (lf 33537051025429)) (lf 117111747289221) (lf 8523604055) (lf 3326223)) (node (lf 125355869642914) (lf 1679437) (lf 8781695141208057757862) (lf 3309933))) (node (node (node (lf 22541129293831) (lf 17046986878) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 14698569875) (lf 508966138500743216)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 4228341815) (lf 68725987057749) (lf 563017031416119356)) (node (lf 4228128795) (lf 98531217821735768159698950) (lf 53332555735073) (lf 3162411)) (node (lf 126455045701766) (lf 13758931085) (lf 7047258185) (lf 9664102416)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 14966972615) (lf 1941613)) (node (node (lf 112710479126669) (lf 14227767348) (lf 112710479126669) (lf 112710479126669)) (lf 270245118056103956) (lf 47834326425623) (lf 2023603)) (node (node (lf 3691175955) (lf 125358687682646) (lf 3691175955) (lf 3691175955)) (lf 1153025970829394080) (lf 123709890928797) (lf 69827176415294)) (node (lf 15100813469) (lf 468418346611163144) (lf 1876069) (lf 3227973))) (node (node (node (lf 9463472261) (lf 1335348) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 53331750363153) (lf 1067481769849749676)) (node (node (lf 18143082815497) (lf 15301640246) (lf 18143082815497) (lf 18143082815497)) (lf 4094124083) (lf 9076798001593970114710) (lf 7852433461)) (node (node (lf 1946378259) (lf 15772450916) (lf 1946378259) (lf 1946378259)) (lf 55531042086981) (lf 6510338139) (lf 3252619)) (node (lf 29140078370853) (lf 876635) (lf 9003074083391570215076) (lf 3342673))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 7449468943) (lf 1728595) (lf 140203773255855)) (node (node (lf 1812111379) (lf 15302418532) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 14967070875) (lf 16980599003)) (node (node (lf 51131384602653) (lf 17046683760) (lf 51131384602653) (lf 51131384602653)) (lf 8412670172895966150788) (lf 123710025162959) (lf 3244315)) (node (lf 30239724216359) (lf 5436448781) (lf 62129454243941) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 1597480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11216124826914795126800) (lf 51132995510293) (lf 958515)) (node (node (lf 46731190509587) (lf 126457259802696) (lf 46731190509587) (lf 46731190509587)) (lf 69823216672815) (lf 68725987057693) (lf 563013732344234044)) (node (lf 6375612439) (lf 127008023060679) (lf 53332622835744) (lf 3309867)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 7584161833) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 14966972559) (lf 68727060930637)) (node (node (lf 3154255887) (lf 15435874356) (lf 3154255887) (lf 3154255887)) (lf 4279914870218672078868) (lf 47834259308566) (lf 1859795)) (node (node (lf 5838659591) (lf 14362214486) (lf 5838659591) (lf 5838659591)) (lf 680003) (lf 139103053717709) (lf 9445881521099733975230)) (node (lf 1843361) (lf 128107132035271) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 10000375941) (lf 1597475) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 101553310987325458780586000) (lf 62129856897103)) (node (node (lf 2951623176328392572936) (lf 917558) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8254906427) (lf 8255152219) (lf 17114783975)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 97926681115943859833552900) (lf 69825498701903) (lf 3350935)) (node (lf 55528088969221) (lf 1794253) (lf 56631493189671) (lf 3342685))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 6107619411) (lf 62129856946281)) (node (node (lf 5570224147) (lf 1597547) (lf 5570224147) (lf 5570224147)) (lf 11658900734477227884572) (lf 1810525) (lf 9372081034554964132026)) (node (lf 3394471143134332141580) (lf 43435608825863) (lf 140202699579599) (lf 3178789)) (node (lf 56628540153895) (lf 7315628109) (lf 7584161895) (lf 3187075))) (node (node (node (lf 9731907717) (lf 15033172008) (lf 9731907717) (lf 9731907717)) (lf 3691421747) (lf 522468140014665748) (lf 811091)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 17114325179) (lf 68725718491165) (lf 9445872513900345131196)) (node (lf 4228046863) (lf 118211393151111) (lf 123709890896033) (lf 3244337)) (node (lf 468396903785332744) (lf 7449747535) (lf 15638249700) (lf 125353990062096))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (lf 483375) (lf 6375989263) (lf 909419)) (node (node (lf 1155085) (lf 917544) (lf 1155085) (lf 1155085)) (lf 3959840787) (lf 1098999269653364884) (lf 2056437)) (node (node (lf 14295408787) (lf 126458065109076) (lf 14295408787) (lf 14295408787)) (lf 2105535) (lf 139103322218715) (lf 2089087)) (node (lf 1318945) (lf 1646665) (lf 1153045214564843680) (lf 3244349))) (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 62127843434569) (lf 110016824881924623630630988)) (node (node (lf 113811198713999) (lf 17046683700) (lf 113811198713999) (lf 113811198713999)) (lf 34088551858214) (lf 122609976533143) (lf 958549)) (node (node (lf 117657878806662) (lf 15033262176) (lf 117657878806662) (lf 117657878806662)) (lf 1859779) (lf 8265136760400524181660) (lf 17249067261)) (node (lf 417827) (lf 8560226109437932765320) (lf 125909316706469) (lf 3195211))) (node (node (node (lf 13221798021) (lf 14227767331) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 7674566190327676371080) (lf 14227767363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 4501428942933745877018) (lf 8389615707)) (node (node (lf 119859250946194) (lf 917611) (lf 119859250946194) (lf 119859250946194)) (lf 117111478853765) (lf 8523604059) (lf 3244301)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 495453140528185382) (lf 3309923))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 14295916691) (lf 508967238281003056)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 16980091037) (lf 51133398294557) (lf 68727329366109)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 53332690051153) (lf 3227943)) (node (lf 88859811120685952352403462) (lf 14027432077) (lf 7584161893) (lf 85771570872336)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469310492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 14966989007) (lf 1958123)) (node (node (lf 95117487743109) (lf 548916) (lf 95117487743109) (lf 95117487743109)) (lf 33538661834773) (lf 1761367) (lf 2056439)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 1450145) (lf 139103053766813) (lf 69826438225983)) (node (lf 1297089471455658000) (lf 44535120437257) (lf 106993846205060452603936802) (lf 3244351))) (node (node (node (lf 4630683653) (lf 327715) (lf 4630683653) (lf 4630683653)) (lf 3984766962290204639244) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 26939175854089) (lf 14227767350) (lf 26939175854089) (lf 26939175854089)) (lf 279253416822489110) (lf 1108007568553951382) (lf 8389566517)) (node (node (lf 1319061) (lf 139653010145376) (lf 1319061) (lf 1319061)) (lf 55531042054213) (lf 1826911) (lf 3187075)) (node (lf 1466531) (lf 647245) (lf 9003074085041039229092) (lf 3342667))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 1008921229322191048) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860085) (lf 14832853147) (lf 8255135803)) (node (node (lf 51131384569883) (lf 17046683755) (lf 51131384569883) (lf 51131384569883)) (lf 125908377182341) (lf 8523604047) (lf 3178773)) (node (lf 1026915284114751620) (lf 5436448837) (lf 9076843046387410583718) (lf 3342701))) (node (node (node (lf 40134925950983) (lf 426024) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 1744981) (lf 1007733)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823216705591) (lf 53332555767837) (lf 563017031415988284)) (node (lf 6375612443) (lf 118211393167559) (lf 53332622934096) (lf 3195179)) (node (lf 26940786663461) (lf 15906611405) (lf 7047258153) (lf 9664118800)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 16040714439) (lf 68727060930661)) (node (node (lf 95118293049477) (lf 14362001460) (lf 95118293049477) (lf 95118293049477)) (lf 522450545680990244) (lf 52232641372183) (lf 2056419)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 1597507) (lf 139103322218701) (lf 69826371108926)) (node (lf 10805813393) (lf 468418346611146760) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 10000343173) (lf 442403) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 62127843385361) (lf 1135037413930401964)) (node (node (lf 26940249612297) (lf 15435874358) (lf 26940249612297) (lf 26940249612297)) (lf 4094124059) (lf 1794139) (lf 16980549861)) (node (node (lf 3959660571) (lf 15301738596) (lf 3959660571) (lf 3959660571)) (lf 55531042021381) (lf 53332690001999) (lf 3260675)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 9003074085041038983332) (lf 3277139))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 4058562945784431820814) (lf 5839167571) (lf 1144045712696983758)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 68723570810909) (lf 14698569883) (lf 16980598971)) (node (node (lf 33537050976269) (lf 139654889193596) (lf 33537050976269) (lf 33537050976269)) (lf 1630279) (lf 140202833862871) (lf 3326235)) (node (lf 25841275035655) (lf 6241755205) (lf 7047274597) (lf 3309935))) (node (node (node (lf 9731907719) (lf 13422362664) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 522468140014780484) (lf 1007715)) (node (node (lf 46732801122323) (lf 13422649416) (lf 46732801122323) (lf 46732801122323)) (lf 8523341879) (lf 68725718556749) (lf 139105067180221)) (node (lf 6375858209) (lf 118210990497927) (lf 53332488618016) (lf 3326251)) (node (lf 26940786647049) (lf 1695823) (lf 62129453998121) (lf 116557896908816)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 16040714383) (lf 68727060930605)) (node (node (lf 3154239495) (lf 876596) (lf 3154239495) (lf 3154239495)) (lf 522450545680875540) (lf 51682885550102) (lf 9224480056518695862450)) (node (node (lf 5838921751) (lf 138552827412566) (lf 5838921751) (lf 5838921751)) (lf 811075) (lf 121510330736797) (lf 9445881521099197104318)) (node (lf 15100813457) (lf 114912455614601) (lf 4280131071041755430980) (lf 3227975))) (node (node (node (lf 11074117765) (lf 1335363) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 2951695233922430500872) (lf 16912449590) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8254873627) (lf 6241869851) (lf 17114783959)) (node (node (lf 102265051635858) (lf 15772467302) (lf 102265051635858) (lf 102265051635858)) (lf 117111747322053) (lf 6510338127) (lf 3178761)) (node (lf 55528894341157) (lf 1925325) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 5839151123) (lf 62129856946257)) (node (node (lf 3025491222364862709779) (lf 1925315) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16980091067) (lf 53332555817045) (lf 2072701)) (node (lf 121506572181645) (lf 56630687899719) (lf 1008928926708973774) (lf 3195173)) (node (lf 56627600613383) (lf 6241755149) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 15301640232) (lf 110510650499205) (lf 110510650499205)) (lf 3959857203) (lf 121510330785941) (lf 811059)) (node (node (lf 46732801122309) (lf 139651399532616) (lf 46732801122309) (lf 46732801122309)) (lf 17114325167) (lf 105180088500219139439820828) (lf 9445872513900345000124)) (node (lf 6375858199) (lf 127008023044231) (lf 1153045214564942032) (lf 3326257)) (node (lf 468400752277372936) (lf 6375989319) (lf 15638249672) (lf 126453501706256))))) (node (node (node (node (node (lf 286725) (lf 139647641436176) (lf 286725) (lf 286725)) (lf 876591) (lf 7449731087) (lf 876643)) (node (node (lf 24740957888517) (lf 16912449576) (lf 24740957888517) (lf 24740957888517)) (lf 92484965266054652776169490) (lf 1098995421161226388) (lf 2007267)) (node (node (lf 10537312389) (lf 14227955796) (lf 10537312389) (lf 10537312389)) (lf 17248542881) (lf 123709890977949) (lf 69827243663455)) (node (lf 6509830173) (lf 44535120453701) (lf 1153045214430625952) (lf 3277117))) (node (node (node (lf 2483101701) (lf 10469900316) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 62128917192783) (lf 110016382146554406048989228)) (node (node (lf 113261375774854) (lf 548918) (lf 113261375774854) (lf 113261375774854)) (lf 34088551858198) (lf 135804116066455) (lf 958517)) (node (node (lf 10134659209) (lf 15772418144) (lf 10134659209) (lf 10134659209)) (lf 1613893) (lf 9298167940976811344028) (lf 17249067233)) (node (lf 811043) (lf 1044945627757707400) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 114912724066449) (lf 69826438094895)) (node (node (lf 7674638247921714299016) (lf 14228676692) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845856923) (lf 14967087323) (lf 8389615675)) (node (node (lf 1286173) (lf 1925232) (lf 1286173) (lf 1286173)) (lf 125907571875973) (lf 69825364418639) (lf 3326221)) (node (lf 125905692565637) (lf 1925339) (lf 9076870068535266394310) (lf 3342691))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 14698602707) (lf 4169459615997977296944)) (node (node (lf 12013723795) (lf 17046683715) (lf 12013723795) (lf 12013723795)) (lf 139100905906333) (lf 68725718605853) (lf 68726792364093)) (node (lf 8117414157133615890572) (lf 98530627489893313900199942) (lf 53332690051105) (lf 3309863)) (node (lf 127005338427527) (lf 14832738501) (lf 62129454227529) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 10469408796) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 16040730831) (lf 1925347)) (node (node (lf 112709673787525) (lf 1597492) (lf 112709673787525) (lf 112709673787525)) (lf 29140480991253) (lf 52232641470535) (lf 2023651)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (lf 2105521) (lf 123709890928845) (lf 69827176546398)) (node (lf 10805813393) (lf 468418346611163204) (lf 15504023779) (lf 3350935))) (node (node (node (lf 4630814725) (lf 1335336) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 44531361898505) (lf 14362001462) (lf 44531361898505) (lf 44531361898505)) (lf 1531963) (lf 1108003719927611542) (lf 7852564565)) (node (node (lf 1220745) (lf 126459138850916) (lf 1220745) (lf 1220745)) (lf 46734143692805) (lf 53332690034775) (lf 3195139)) (node (lf 1859747) (lf 745549) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 941365585509941392) (lf 140203773452495)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 14967070931) (lf 114248139091603012690067514)) (node (node (lf 33537319477269) (lf 17047576702) (lf 33537319477269) (lf 33537319477269)) (lf 7822338331541218279556) (lf 123710025195735) (lf 3227925)) (node (lf 125355399856260) (lf 6241787981) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 442408) (lf 40134925950981) (lf 40134925950981)) (lf 62125695639569) (lf 51132995625029) (lf 958563)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 8523341883) (lf 68725987057741) (lf 563017030879117372)) (node (lf 2214780943) (lf 127007486189767) (lf 53332622934048) (lf 3244331)) (node (lf 22542605918217) (lf 14832738445) (lf 57731139051561) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 13893165199) (lf 62129722662989)) (node (node (lf 112710479093893) (lf 15033172020) (lf 112710479093893) (lf 112710479093893)) (lf 522450545680990228) (lf 51682885648454) (lf 2056403)) (node (node (lf 47832446984211) (lf 14362173526) (lf 47832446984211) (lf 47832446984211)) (lf 565315) (lf 123709890863261) (lf 9445881521099734106334)) (node (lf 15100813469) (lf 114912455614661) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 11074084997) (lf 1335350) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 62128917192721) (lf 1957999)) (node (node (lf 44532435656713) (lf 876598) (lf 44532435656713) (lf 44532435656713)) (lf 8254890043) (lf 6376104027) (lf 16980549845)) (node (node (lf 6107389979) (lf 138553766936676) (lf 6107389979) (lf 6107389979)) (lf 97926090784102505085681668) (lf 69825498701911) (lf 3293443)) (node (lf 29139809902597) (lf 1695949) (lf 1892455) (lf 3178845))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 68723570745373) (lf 16846119067) (lf 17114816731)) (node (lf 51131384569877) (lf 47834058006599) (lf 140202833862863) (lf 3244321)) (node (lf 56628003282983) (lf 7315497029) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 110510650499207) (lf 14227767336) (lf 110510650499207) (lf 110510650499207)) (lf 11879686289) (lf 522468140014780436) (lf 1007699)) (node (node (lf 29139004465157) (lf 15772221512) (lf 29139004465157) (lf 29139004465157)) (lf 8523341871) (lf 51132995575837) (lf 141304224653533)) (node (lf 1812127759) (lf 127007083520135) (lf 123710025212113) (lf 3178801)) (node (lf 216195324652584968) (lf 5436465223) (lf 7047028777) (lf 117657408552976)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 8781650092566125265038) (lf 62129722466349)) (node (node (lf 9961593105863934074886) (lf 1925172) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 34638307680295) (lf 423386199232135190) (lf 2007157)) (node (node (lf 47832446984199) (lf 139652339056726) (lf 47832446984199) (lf 47832446984199)) (lf 1614019) (lf 139103053717661) (lf 9445881518900173848766)) (node (lf 1335331) (lf 128106595147913) (lf 4280131071041755430948) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1597603) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 123709085573321) (lf 69826572574799)) (node (node (lf 2951695242168969052172) (lf 17046683702) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4501284810151336230938) (lf 6376087635) (lf 16577781975)) (node (node (lf 119857237680274) (lf 15435956326) (lf 119857237680274) (lf 119857237680274)) (lf 125907840344261) (lf 8523620447) (lf 3211529)) (node (lf 55528894275589) (lf 1695939) (lf 495453140528414790) (lf 3162467))) (node (node (node (lf 10134610055) (lf 1925283) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 102157552558725185994768402) (lf 62129856946225)) (node (node (lf 10134659219) (lf 917571) (lf 10134659219) (lf 10134659219)) (lf 139100906021021) (lf 68725987057755) (lf 68727732019293)) (node (lf 6936696433977169445004) (lf 47833655336967) (lf 1144037465621479630) (lf 3227941)) (node (lf 56628540203047) (lf 14027432133) (lf 62129454243881) (lf 3277179))) (node (node (node (lf 13490004101) (lf 15435874344) (lf 13490004101) (lf 13490004101)) (lf 3557187603) (lf 121510330671253) (lf 679987)) (node (node (lf 10182836931262867980292) (lf 117661971955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139650796044462) (lf 105181121531399715726917660) (lf 9445872513899808129212)) (node (lf 6375858191) (lf 7896134315035445444742) (lf 1013431976714698912) (lf 3309875)) (node (lf 468400752277356552) (lf 7449731143) (lf 15638233288) (lf 9664552976))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 1007723)) (node (node (lf 9887797121271134789636) (lf 17046683688) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 102266595197074) (lf 9003002017000365523092) (lf 2007251)) (node (node (lf 14295474325) (lf 15772319828) (lf 14295474325) (lf 14295474325)) (lf 1548465) (lf 139103053766869) (lf 69827243663423)) (node (lf 6509830161) (lf 40136939708425) (lf 1859683) (lf 3326269))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 53331750412305) (lf 110016824881924623630434348)) (node (node (lf 1187857) (lf 1597494) (lf 1187857) (lf 1187857)) (lf 30239925518358) (lf 1108007568553951430) (lf 8389566565)) (node (node (lf 1237141) (lf 15033303136) (lf 1237141) (lf 1237141)) (lf 46734412161093) (lf 9298167940976811278492) (lf 17249050849)) (node (lf 1351843) (lf 1044949476249747592) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 123709085556881) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 14832853203) (lf 8523833435)) (node (node (lf 18143888236565) (lf 16912449643) (lf 18143888236565) (lf 18143888236565)) (lf 125908377247941) (lf 6376054863) (lf 3244303)) (node (lf 94569074278532) (lf 1053962173398220994) (lf 9076870068535266394278) (lf 3178861))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 14430134419) (lf 508967238012370992)) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (lf 1564735) (lf 53332555767885) (lf 563017031416119388)) (node (lf 2214813719) (lf 98531217785703672605851654) (lf 53332689952801) (lf 3326247)) (node (lf 95668720124038) (lf 15906480325) (lf 62129454227497) (lf 9664004112)))) (node (node (node (node (lf 1204357) (lf 10469425180) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 14027448463) (lf 2056427)) (node (node (lf 95118293082253) (lf 13422362676) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 52232641470487) (lf 2023635)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 2105505) (lf 139103322218709) (lf 69827176546366)) (node (lf 1319069) (lf 468414498119122952) (lf 8634112179769926238370) (lf 3178821))) (node (node (node (lf 2508919334607006007301) (lf 426019) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906250925) (lf 62128917192777) (lf 139104127393965)) (node (node (lf 44533509398543) (lf 15033172022) (lf 44533509398543) (lf 44533509398543)) (lf 4228358203) (lf 1108007568553853078) (lf 7852564533)) (node (node (lf 87970997764232) (lf 15301697636) (lf 87970997764232) (lf 87970997764232)) (lf 55530236715013) (lf 69825498701915) (lf 3227907)) (node (lf 1351717) (lf 745551) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 4764852231) (lf 15301640227) (lf 4764852231) (lf 4764852231)) (lf 7449600047) (lf 1008921229322190992) (lf 140203773452463)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 33538661785629) (lf 16846151899) (lf 17114833147)) (node (node (lf 51129505521685) (lf 16912449648) (lf 51129505521685) (lf 51129505521685)) (lf 8412634141899923931268) (lf 140202833862875) (lf 3277077)) (node (lf 1368103) (lf 7315529805) (lf 1908841) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 548904) (lf 40134926016521) (lf 40134926016521)) (lf 11215841098488869093392) (lf 51132995624981) (lf 958547)) (node (node (lf 29139004465171) (lf 125357748158536) (lf 29139004465171) (lf 29139004465171)) (lf 4228309039) (lf 53332555702301) (lf 4612235521360850026556)) (node (lf 4228128791) (lf 113812943986823) (lf 436900847076114464) (lf 3260715)) (node (lf 57727112241189) (lf 15906480269) (lf 7584161865) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 16040845519) (lf 62129722662957)) (node (node (lf 918828892453707908) (lf 15301640244) (lf 918828892453707908) (lf 918828892453707908)) (lf 522446697188851732) (lf 51682885648406) (lf 2056371)) (node (node (lf 3691175943) (lf 15772336214) (lf 3691175943) (lf 3691175943)) (lf 581699) (lf 139103322218653) (lf 9445881521099734106302)) (node (lf 1319057) (lf 110514274869385) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 13221568645) (lf 548899) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 101553901350691461298487368) (lf 69826572574823)) (node (node (lf 44533509529617) (lf 1925174) (lf 44533509529617) (lf 44533509529617)) (lf 4228341787) (lf 6241869907) (lf 16443547861)) (node (node (lf 10404369013426366930962) (lf 139653278580836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 97926681079912863791333380) (lf 6510338135) (lf 3326211)) (node (lf 55528894308389) (lf 1679555) (lf 61029808365639) (lf 3277149))) (node (node (node (lf 10134560903) (lf 876579) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 3422740499) (lf 1925187) (lf 3422740499) (lf 3422740499)) (lf 11658617006051033448476) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 2213753419977885646860) (lf 56630151028807) (lf 140202699612375) (lf 3326241)) (node (lf 30239321546759) (lf 5167947789) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 13490004103) (lf 14362001448) (lf 13490004103) (lf 13490004103)) (lf 97318457409680) (lf 522464291522641940) (lf 1007667)) (node (node (lf 46731190509573) (lf 13422690376) (lf 46731190509573) (lf 46731190509573)) (lf 11732696719070832541742) (lf 68725718556701) (lf 9445872513900345131228)) (node (lf 4228079639) (lf 127008023109831) (lf 141302345474257) (lf 3211569)) (node (lf 468400752277372964) (lf 6376005711) (lf 128108608659657) (lf 123154966773776)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1712209) (lf 68726792429645)) (node (node (lf 96216999387271) (lf 917556) (lf 96216999387271) (lf 96216999387271)) (lf 34638307680279) (lf 122609976631495) (lf 1024117)) (node (node (lf 14429642899) (lf 125359358771296) (lf 14429642899) (lf 14429642899)) (lf 1630403) (lf 139103053652125) (lf 9408965512754617893054)) (node (lf 303139) (lf 1044949476249747652) (lf 4280113054993776934948) (lf 3342663))) (node (node (node (lf 11074183301) (lf 13422362659) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 114912858284177) (lf 69826572574767)) (node (node (lf 2951695242168969035784) (lf 13422362691) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12819341499) (lf 8255168603) (lf 2056315)) (node (node (lf 119859250954395) (lf 138553901154406) (lf 119859250954395) (lf 119859250954395)) (lf 112713432342661) (lf 69825364451415) (lf 3227913)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 495453140528414758) (lf 3195235))) (node (node (node (lf 13355835527) (lf 917539) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 14430150867) (lf 62129722499121)) (node (node (lf 10403094675) (lf 1597552) (lf 10403094675) (lf 10403094675)) (lf 12684992669) (lf 53332555816989) (lf 68727732019261)) (node (lf 8117288054694580748428) (lf 56629748359175) (lf 1144036915530088654) (lf 3309861)) (node (lf 56628540137479) (lf 14832771277) (lf 7047274569) (lf 3309947))) (node (node (node (lf 13490069641) (lf 876584) (lf 13490069641) (lf 13490069641)) (lf 3959873587) (lf 1098999269653364932) (lf 549502932790951986)) (node (node (lf 10182981046450943836164) (lf 123159530176596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564849) (lf 105181121517887267174711324) (lf 9335178535360133824700)) (node (lf 279240770828025870) (lf 8486430125394151096454) (lf 1153045214564941984) (lf 3326259)) (node (lf 385069) (lf 5302181903) (lf 1925227) (lf 15771762704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252366c6070d99 0x14cc24a495586b6 0x176445c495786c2 0x1b0438849599166) (w 0x125a4aec2f312b7 0x8cc0ae495f88a6 0x19d423949618462 0xbec10d49638dce)) (q (w 0x19d4388496585f2 0x25a6392858492cf 0x1bf638086830df9 0x1c0635d8559094d) (w 0x25ae2e0867b054d 0x25724b6c35b0935 0x1a142d9496f8a7a 0x74415145ad8b5a))) (q (q (w 0x1db40e0820705e2 0x1cbc39587310eb2 0x3122d9c00b0e52 0x2861e380970142) (w 0x25c634786950e29 0x57c0b282c10285 0x25d633b82a492e7 0x19f424b49778e22)) (q (w 0x1224343848092f3 0x1bdc34a84828903 0x9e415244898d6a 0x1bda4bec11b12f7) (w 0x11d24bfc6b50d9e 0x1aec255498188a6 0x261636086ea9307 0x12ba4c3c11b0931)))) (q (q (q (w 0xdac254c4a90d1e 0xd0c24244af8aa2 0x262e34586f69313 0x1bea4c6c5890b79) (w 0x1bea4c7c6cf0e46 0x1c942bf49918d9e 0x26562ec86669327 0x172a4cbc6790b3d)) (q (w 0xdc4256499986e2 0x2676360870c9337 0x1c324cfc279052d 0x268e24a89a18cea) (w 0x11fa23cc6a308f1 0x1b3c37c49a58676 0x26a61b984a8934f 0x1c844c849ab8aa6))) (q (q (w 0x267e352899e9323 0xa8a4d6c0250046 0x1202126c24d0492 0x19c414849af8676) (w 0x1ad444842918536 0x1dc43dd87a88537 0x268a4d8c2070766 0x7a202c3ff080a)) (q (w 0x1ce43b949a386e6 0x41c0974773840e 0x26d622f84829367 0x167a4dbc45308ed) (w 0x1b4c10d49b98cf6 0x203408388909377 0xe941ee83a6937b 0x27062958570937f))))) (q (q (q (q (w 0x270e25686870df5 0x22524e0c9c10955 0xc7c4d149c58332 0x271e0cc88fe9347) (w 0x167a4e4c199121d 0x184437e49cb8b12 0x26de35189b6939b 0x4ba4d4c54d1351)) (q (w 0x1b1c38849cf8322 0x274e33e847693a3 0x16123b8c771040d 0x18dc38949d589b2) (w 0x2766265857e93af 0x11a6234813909ad 0x16244edc6370b79 0x277e4b3849693bb))) (q (q (w 0x27861bb836d11d5 0x278e27882d30dd5 0x26ba4f2c6130de1 0x1fc09749e78a36) (w 0x27ae1a5848493d3 0xa524f6c3410b5d 0xc941c649ef8cfa 0x27ce367871493e3)) (q (w 0x1db44fac7d70e5d 0x8d431949f78016 0x1e924fcc5a90b5e 0x27d61d9800b13ea) (w 0x1e924fdc2790525 0x19cc2ce49fd8fae 0x280629a849493ff 0xa8a501c62b0b51)))) (q (q (q (w 0xb9410d4a0584f2 0x14f42b842dd85ba 0x1cde39c873685cb 0x11cc39cc6790b35) (w 0x282632d870c940f 0x179c505c1b703ed 0x283e36086e6941b 0x11d2508c6d10d35)) (q (w 0x284e35884eb01f2 0x28560db85ed0b3d 0x285e45886131171 0x11ca50cc4350ae1) (w 0x1cbc0054a1b8656 0x1aa4375472f8e62 0xa5c33e84748e63 0x223c1958896943b))) (q (q (w 0x22c419588a8943f 0x288e1ea86e69443 0x289621785f30721 0x15ca4fbc9f7040d) (w 0x19dc14a4a278862 0x28ae35482949453 0x81a516c42f0719 0x19d4373476d8eda)) (q (w 0x19cc2cd4a2f88ea 0x1e963d283b29463 0x11cc519c6750dd5 0xcac2f2838c946b) (w 0x1ac44e98296946f 0x39e07382869473 0x28ee21784350fe1 0x1c4251ec08902c9)))))) (q (q (q (q (q (w 0x139c2394a3f8cee 0x1cac394800a9483 0x1cae27584748e53 0x15b2521c4eb0ad9) (w 0xc942394a458a56 0x29263678716948f 0xa9a525c4eb101d 0x19f41534a4d84f2)) (q (w 0x19f424c4a4f8932 0x294e30986e694a3 0x23c0634a558d4e 0x295e33b86ea811f) (w 0xd2c2404a59852a 0x2976076848694b7 0x297e43b8535110d 0x120a530c0790185))) (q (q (w 0x3e414a4a638a3a 0x299e35582d314cb 0xe42534c0670721 0x6142b64a6b885e) (w 0x29be22f84aa94db 0x29c630d82d10dd1 0x2792530c08914c1 0x18fc38649e58d4e)) (q (w 0x16bc1f385aa94e7 0x29de192848094eb 0x121253cc4090af9 0x19ec2ce4a7b88be) (w 0x224a53fc29714fb 0x18dc3864a81894e 0x2a1627b84749507 0x172a543c5f90749)))) (q (q (q (w 0x193c10d4a898b1a 0x2a362a884a69517 0x2a3e232854d094d 0x11da548c3250b61) (w 0x16242df4a938d5a 0x1b0427b86ea952b 0x2a662098656952f 0x2a6e32086431361)) (q (w 0x16fa54ec6790b81 0x15244ae4a9f8c6e 0x2a8e33985bc9543 0x144c552c4430b09) (w 0x2aa630886f8954f 0x2a5a4eac41f13a9 0x184c3744a9785a6 0x2ab61a985cc9557))) (q (q (w 0x184c2d04aaf8c6a 0x2ace26c84809563 0x170255ac4330725 0x261255bc58906b6) (w 0x2a7424c49858d3e 0x2aee19283a09573 0x125255ec54912b5 0x23c254ec35b153a)) (q (w 0x242a55fc5f50bc2 0x202560c69f0d46 0x79a561c097018e 0x240a12cc25900c2) (w 0x1262562c9090c6e 0x16c2e54ac786b6 0x2b2e3518a849593 0x2672566c52b12b5))))) (q (q (q (q (w 0x15244af4acf8c6e 0x2b4e35c85ca95a3 0x161256ac6bd0b99 0x1cdc0054ad787c2) (w 0x2b662a684a88e6f 0xe4a56dc5530951 0x10cc3344add80de 0x17c42f5893295bf)) (q (w 0x2544136880495c3 0x2b9608d88b895c7 0xe9a573c3530929 0x154c4c14ae986ea) (w 0x3c006812295d7 0x2bb631b86628247 0x1bfa577c5890b81 0x2422578c6110d7e))) (q (q (w 0x1fe2579c7f304da 0x120a57ac93304da 0xb6c10d4af78a1e 0x3e45424af985c2) (w 0x1aac54b4a858d62 0x2bee31a85cc952f 0x1e4257ec0370909 0x27f619b83b313fa)) (q (w 0x23da57fc6130c32 0x16c2580c5f50be2 0x1c72581c6f70d26 0x72a38dc71b0d16) (w 0x9620e5c03b0466 0x69c0e542598352 0x7a60d481e88397 0x1b62143c1ab050d)))) (q (q (q (w 0x182c32946d98c1e 0xe0618f83808ca7 0xdfa32ac60b0ca9 0xc8c2c7437f863e) (w 0xdf618f837c8b1f 0xd321a8c31d06a1 0xc741a7434d863a 0x79e0d481e6869f)) (q (w 0x18c232bc60b0cad 0x182431946318c12 0x71e0d381c68c67 0x7220e6c1a70399) (w 0xb0c07341c9834e 0xb0e3058a9881cf 0x18a2311c6010c45 0x180431346298c02))) (q (q (w 0x189630086248c4f 0x7820f1c1a103c5 0x68c14241e18342 0x117618c845c850b) (w 0xcda19cc3150671 0xc5c1b24337862a 0xda618b836886cb 0x6fa1b3c31706cd)) (q (w 0x180c32441bf833e 0xcd618a83348c93 0x191a325c6030c95 0x18142c546478c06) (w 0x7060cf81c08b17 0x27b20e1c19f0385 0x634530471d8d6e 0x29862ea8ab693db))))))) (q (q (q (q (q (q (w 0x2c0a50ac6af1429 0x15142024a998d66 0x2ade3008afe880b 0x28254dc6031535) (w 0x67c2d940a18032 0x1cd639a800a8b67 0x2a396c72d0015 0x1da4103400b8e66)) (q (w 0x1da63b582068e67 0xa12103c76f040d 0x1dfc142476b8efa 0x1dbe3d083b2850b) (w 0xeca3bec7a30765 0x1ea41d9477f8f4e 0xece3d583b28f43 0x162a22ec7b308b9))) (q (q (w 0x1f142c547a38f82 0x1ea63df858a8f4f 0x162a3d5c7c30b15 0x1f74366458b8f7a) (w 0x1ef63f086cc8f67 0x1cca366c7df0d99 0x1f643b747338fb2 0x162e3ec858a8edf)) (q (w 0x1cb23adc7db0eb5 0x1f6c3b4472d8fb6 0x1df63ed877c8ed3 0x1cfa3d4c7db0f51) (w 0x1f5c3a6473f8fae 0x1d763eb875c8e9b 0x1e423b1c7d70ec5 0x1f5c3cd47918fae)))) (q (q (q (w 0x1e8e3eb87a28f37 0x2a3c9c7d10f25 0x1f44103400b8fa2 0x1dfe3e8877e840f) (w 0x1e723cac7bb0f29 0x1eec39a479d8f76 0x1e863dd87a08e6b 0x1d4a3a4c78d0e91)) (q (w 0x1e343b347538f1a 0x1d063c687408ecf 0x1d123c3c78d0f0d 0x1e343ab47458f1a) (w 0x1dee3c6877a8eaf 0x7a142c78d0509 0xef400f478d91b6 0xc86190801e877b))) (q (q (w 0x7a18ec31d003d 0x236400f47bb9072 0xc4e189801e8f7f 0x7a18fc31f003d) (w 0xedc00f43238646 0xf0e1e1801e876f 0x7a3e0c871003d 0x230400f47c391a2)) (q (w 0x1f46462801e8f8b 0x7a3ebc8e3003d 0x237c00f47d991ce 0x1f76464801e8fb7) (w 0x7a3efc8a7003d 0x233400f47e191aa 0x21c6446801e9073 0x7a3f7c7ef003d))))) (q (q (q (q (w 0x741e3401f9026 0x204e41e83c6803b 0xf1a009c013078d 0x217440940198032) (w 0x1e3642e878c878f 0x39a2c7c1ad0b1d 0x6743dd40e78356 0x1eee42d87be833b)) (q (w 0xc8a189c83b0625 0x6943d34323835a 0x1eae0d287aa8f4f 0x1ea22c5c1a50b15) (w 0x6943d147a9834a 0x1efe41687c08f47 0x1f123e0c8510f85 0x21143e847c39082))) (q (q (w 0x1f4643287d68f8b 0x1f6a3ebc8690fb1 0x21243ee47d990c2 0x1f7641a87de8fb7) (w 0x20e23efc8550fc1 0x20c443847e1909a 0x1f963f287ee9027 0x2ada00fc809003d)) (q (w 0x3405047ef862a 0x20e633d82968143 0x16c241ec1b714fd 0x136434c86f10c22) (w 0x21c635b8481090a 0xa4a446c1b70b41 0xc82453c1b71372 0x120c24084630686)))) (q (q (q (w 0x27da460c6b50a1e 0x6d4462c27d04f6 0x229a464c291052a 0x1aac55548a78d5e) (w 0x234608d82a4919b 0x6246ac6a71555 0x1bea46cc54f0aaa 0x237e31888db8472)) (q (w 0x120c24083e70d2a 0x122628784890d6a 0xa52471c2f312f9 0x3e423b48e784f2) (w 0x40c08487be9373 0x223c1ad889894ff 0x116c1ae872e9557 0x1e8255bc4970936))) (q (q (w 0x226257fc5470a82 0x225a581c89f0c6e 0x23ba582c89f0bc6 0x1bda583c5e30bde) (w 0x1a9444b48df91be 0xf9c46f4b098d42 0x17bc56f4b0b88fe 0x6dc357829295bf)) (q (w 0x2c3e1928486961b 0x233646686771619 0x1b9a588c78f0669 0x2c4e353859d0ce6) (w 0x27d622b845513e9 0x15ca58ac42f0725 0x274c14a4b17885a 0x1bec11789ba93a7)))))) (q (q (q (q (q (w 0x19dc51549bb8dfa 0x76c4fb47318e62 0x1b3c38c4a2b83aa 0x9d4139821a9633) (w 0x2c7617982a49637 0xeca58fc52f13a1 0x1982590c425085a 0x1a542564b238c2a)) (q (w 0x2c9e0ec8a94964b 0x137c594c5310ad9 0x180430186629657 0x2cbe26d83b2965b) (w 0x1fac45b88351635 0x1fac0c9880e9663 0x2cd61b885cc9667 0x2cde3d087c90c51))) (q (q (w 0xa9259cc45508e9 0x164c33f4b3b8502 0x2cfe0768476967b 0x2c84594c4db1651) (w 0x2d0e26d84729683 0x136c5a2c52f0ad9 0x2d260f181f6968f 0x27325a5c6bb1631)) (q (w 0xfac3184b4d89b2 0x19f41524b4f8df2 0x2d4e03381fc96a3 0x2d1258bc4e7162d) (w 0xfa404b4b4589be 0x2d5e0ec85c096ab 0x2d66179853d0e25 0x25da5adc36f0741)))) (q (q (q (w 0x129c256852b021e 0x2d7e1f586fa96bb 0x26925b0c36b0e01 0x2bc43864b638a32) (w 0xa8a5b2c66115e3 0x43c2554b678cee 0x2dae0eb82a696d3 0x253400980190fad)) (q (w 0x22403d80ca96db 0x2dc63918b1896df 0x32a5b9c6110cc1 0x22403d8013087e) (w 0x2dde176871096eb 0x19825bcc6c90a7a 0x213a5bdc6010c06 0x2df60cf81a50b3a))) (q (q (w 0x58a5bfc6370cc1 0x184c2cd41638286 0xc6c46788e11703 0x1ba44a34b83862a) (w 0x23525c2c6010c0e 0x1e0416b4b878d82 0x2e2e15a87331713 0x15c25a0cb410ae5)) (q (w 0x1dbc5c44b8d8a76 0x2e460768482971f 0x1bc437386071715 0x2e4e17383109717) (w 0x2e561f4803d069d 0x19fa5cbc6070dcd 0xbbc1544b9984fe 0x2e7636286ea9737))))) (q (q (q (q (w 0x1aec38f4b9f859a 0x18ec0ea85be9743 0x904122870e9747 0xc6418a8472974b) (w 0x9041228712974f 0x2eae39189a69753 0x18043b787c70c4d 0x8fc5b38ba4975b)) (q (w 0x1ccc3ba4b678482 0xac2d0477584e2 0x1af41b884a6975f 0x2ece11186269763) (w 0xac19a87370f2d 0x18142ce4bb5862a 0x2ee6158867e976f 0x2e5a5ddc2410545))) (q (q (w 0x162433f4b978c02 0x6840cf81f8977b 0x2f0611086f0977f 0x2f0e30f8331140d) (w 0x187c1e58a310dcd 0x2f1e02985c0978b 0x2f26122823f1529 0x1a845e5c5890b39)) (q (w 0x2f3e20085bc979b 0x1445e34bd187f6 0x2f4e1e58334978f 0xa8a5d9c3cf1765) (w 0x16242cd4bd585ce 0x2f6609b818097af 0x16825d7c1b9175d 0x1c325edc3d307b2)))) (q (q (q (w 0x1c325eec6070c06 0x1c8c4a84bdf8ce6 0xf642cd4be1929e 0x2f961b885c497c7) (w 0x1bda5f3c45f090d 0x18842d04be98c22 0x15c41fc870c97d7 0x18045db4bed8a72)) (q (w 0x2fbe11086e8976f 0x165433f4bf18c42 0x28c43744bf38dba 0x2fde210839097eb) (w 0x5fa5ecc24317b1 0x2fc25fcc2410486 0x19fa5f8c62113fe 0xa40fc4bfb88de))) (q (q (w 0x7400c87c097fb 0x88c5e04bff8026 0x300622f899a9783 0x7f2601c53d12b5) (w 0x14ac2544c05835e 0x1b243874c07821e 0x12141f285269813 0x1f8c28e88029817)) (q (w 0x303e00e831e981b 0x30461e583cf12c5 0x304e3d087c90c49 0x1e9260ac7d50c8d) (w 0x30661b48c178f36 0x1f6a60dc6c30dd5 0x245c00e80130032 0x307e349871e983b)))))))) (q (q (q (q (q (q (q (w 0x11ca610c33b0741 0xff42e04c2388aa 0x7642c485d7164e 0x2ec622f8bb0984b) (w 0x15b2613c325071d 0x14bc3d04c2989e2 0x14bc3d24c2b8a72 0x11545a14c2d8a72)) (q (w 0x253400e8b6c9687 0x30be325866296db 0x112a618c6130cd1 0x1c544a64c338812) (w 0x22ea61ac60b0c1e 0x184c5034c3789d2 0x303a61cc6ad09d2 0x1f62607c36b06e6))) (q (q (w 0x30ee4a2801d0032 0xe9261ec6c30dcd 0xf1a61fc9bf06a2 0xc8c18f81ab1422) (w 0x171412d81e69423 0x102c1d34c418b96 0x163e306858e9887 0x31161d38037073d)) (q (w 0x7da623c351073d 0x97432a4c4983b2 0x31365a589f31897 0xe82627c0570741) (w 0x1ee03d833f088a 0xe82628c4670641 0x2440b24c5386a2 0x315e0ec864a98ab)))) (q (q (q (w 0x31660d081a3054d 0x230a5e7c357179d 0x10845c64c5b974e 0x2f465e8857098bb) (w 0x1f2262fc05506c9 0x318631283370f2a 0x258a631c3730641 0x3196353861f0662)) (q (w 0x16f2633c1df054d 0x2f44634c3f907ea 0x31ae2ab84a697a3 0x50a636c41306fd) (w 0x14dc2b64c6f81c6 0x14a41dc852498e3 0x32401880968a4b 0x25c0654529818e))) (q (q (w 0x10f42c14c7380fe 0xfb40ad809698eb 0x30c064822d0072 0x56e20883808073) (w 0x1202116c52b0929 0x1a9c5fa43ed8a1e 0x16602c8ac897eb 0x220a564cafb0e25)) (q (w 0x125a63bc87b0bc6 0x1c8c5244c79821e 0x31f6217857098f7 0x19a263fc10502c9) (w 0x1dc1904c81886a 0x321621a85729907 0x321e31c83570b79 0x257a644c95b1109))))) (q (q (q (q (w 0x46c4af4c8b8a6e 0x21cc2ef887c991b 0x1ca43c78336991f 0x324e2ec8aec9923) (w 0xff431f86c91361 0x325624a87130e22 0x31f264bc6c90e21 0x326e0c28c998a7a)) (q (w 0x220a64ec5370ad5 0x10bc2b54c9f8bde 0x40408287be9943 0x329629b85709947) (w 0x12b250dc6ad1435 0x64c3f34ca788be 0xb8c28e898e9953 0x32b631e870c9957))) (q (q (w 0x18f41aa8405080d 0x2e063538b80880b 0x11fa657c45f08fd 0x143c37e4cb18682) (w 0x32d619584789967 0x32de2c485d10b39 0x11d265cc6c10e1d 0xa8a25ec4b5097a)) (q (w 0x2e0a65dc1a10346 0x23825c1c8cf0bc6 0x1c9439388e50d82 0x19fa65fc57f197b) (w 0x1042414cc18d82 0x1aa45d34cc388fe 0x152424e4cc589d2 0x332606f8312998f)))) (q (q (q (w 0xc64665c2790cfd 0x2e4414a4ccd8636 0x33225c8c6a504f2 0x2e444614cc98212) (w 0xb1c17188111426 0x33242414ccf8632 0x334e0c38a1899a3 0xc4c044853d0fda)) (q (w 0x3b40c7813902ca 0x230c50984771022 0x263c46e88e519a2 0xc5418c86a5199e) (w 0x222c47084cb09a6 0xc5418c8476999f 0x335e31886fc99ab 0x1c8c21a82e511c9))) (q (q (w 0x1fb40c38cd711ba 0x59418980890126 0x20440c7813905c6 0x222c66a80ed01f2) (w 0x1a7435a86b31186 0x132c1dc88e1199e 0xb9636088e48127 0x1a7c36d8b8311b9)) (q (w 0x331446186b71707 0x331466888c2999f 0x134c2658093199e 0x333e29b8a6c8127) (w 0x32fc33f4cd189e2 0x9e4352831b0632 0x132c04988cb0332 0x2372049c8a509a2)))))) (q (q (q (q (q (w 0xc5c1c68cd58bde 0x222a66bc8bf062a 0xb4c47340938126 0xc5c2f78a2c99b3) (w 0x178c2cd4cdb862a 0x337618d83150d42 0x261e18c8317130d 0x239266fc61319b9)) (q (w 0x337c46e4cc19982 0x33864c388c699bf 0x167a671c07f0fd9 0xc5c5004ce58bd6) (w 0x261c4524ce78632 0x33ae15a8b9899d3 0x177c2de863711b9 0x1aec35e88e511a6))) (q (q (w 0x33b645f831b062e 0x25ca53cc55114f1 0x4f40098cef812a 0x4f2678c8d70626) (w 0x10f42be4cf38322 0xc5c6634cf58aa2 0xe3a663c11b0632 0xc5418b806719aa)) (q (w 0x33de2aa871a99ab 0x33cc07480e30955 0x231c2a986bb0b06 0x4c18940e9930e) (w 0x13645d34cf9803a 0x272a67dc8c30d46 0x16b42f088cf036e 0xe5c1ce83eb11a6)))) (q (q (q (w 0x2d84256801d06e2 0x1a9418a88d70d76 0x1f466a88be9397 0x33fe0c7813c99fb) (w 0xc4c67f8cfd025d 0xc5c2fa838e99fb 0x2d841724d01862a 0x146c28e801d11c2)) (q (w 0x12b2172c45f11ae 0x234c6078d038d7a 0x281447081d90a32 0x272c47282f30d82) (w 0x20ec09f820d038e 0x3c22f886f11ae 0xc6c352867f05ca 0x22fc18c888b04f2))) (q (q (w 0xb9643780671a02 0xc6c18a81b719c9 0x1bc68049cb8d4a 0x1adc2428341117e) (w 0x65c3f689cb119e 0x21bc44582e5025e 0x163462042e588be 0x233c3f6c6bd06e2)) (q (w 0x17842f588bf11a6 0x339643785cf0bea 0xd2c18980e305c9 0x117c66486b7090a) (w 0x272c46742e599f6 0x2294049888b05ca 0x8d40e342e590de 0x34061a0887099f7))))) (q (q (q (q (w 0xb9645282e519c1 0x2372682c2e30df9 0x272c4374d0799b6 0x120c35b88cf1a13) (w 0x33244c388c708be 0x13ac62d4cc99116 0x6640c788cb1022 0x19342e64d0b9186)) (q (w 0x33c4179837711ca 0x231a678c0e30d7a 0x234c2c68cf10932 0xa9415381cf03b2) (w 0x33c618c8317021e 0x2d5a4cdc6bd1335 0x32fa686c31b062e 0xb8c37d4cbf8aa6))) (q (q (w 0x344639186b31a1f 0x331450988e11022 0x1afc18c8cbf1196 0x1a6c2338cfc9a27) (w 0x239436088e10d66 0x234c2c686bd1a26 0x261c4638ce51a1a 0x19fc46786bf19e2)) (q (w 0x39c43782791396 0x230c18d83191116 0x24c1728cc91a16 0x33244618b3f114a) (w 0xb9445283150632 0xf742058cf88127 0x6642c2857f0902 0x1a9444540e791ae)))) (q (q (q (w 0x1212049c09305cb 0x147437f4cc98682 0x31146234ce58d6a 0x1b3c17086f8988f) (w 0xa52678c62d0d66 0x1ad457b4cfd85a6 0x594018812e9a27 0x11042c14031820a)) (q (w 0x12ac20884ac9a2b 0xc6418b84989a2f 0x120c1f284849a33 0x302e60584829a37) (w 0x120268ec3770e01 0x18c2554d1f8a1a 0xf9c3184d21894e 0x34961bc84a89a47))) (q (q (w 0x349e00a85170279 0x62694c6df0b35 0x1842564d2b8816 0x107c295857a9a5b) (w 0x1c5462587189a5f 0x9e435582949897 0x34ce07682949a63 0x2d8a664c6b71991)) (q (w 0x34d622f8b638d6a 0x50636984d50281 0x135635a810714c5 0x2cfc0974a6388be) (w 0x34de35183150632 0x1dc25484d119fe 0x5466d88bf06e6 0x134409e4d398242))))))) (q (q (q (q (q (q (w 0x541b984a91a77 0x34f466d88be9a7b 0x237469c88c314c6 0xc3c0974d3f8242) (w 0x1b04666888a861f 0x231c69f88e10d3e 0x135469e4d3f91ca 0xc3a69ec45f0242)) (q (w 0x16c268813d020e 0x5422f84ad1306 0x23726a0c6bb0242 0x350469cc8c31a72) (w 0x24c67488c71a7e 0x16c4e14d3f914a 0x3b4408812f05c6 0x11dc68584d909d6))) (q (q (w 0x331447086cf174e 0x1aec09083150632 0x4f24e1c6a308d6 0x16c2688cff1366) (w 0x230c22f84ad1306 0x48400a86bb1386 0x270e68388be9367 0x333436088e11a7a)) (q (w 0x26cc472888b0d4a 0x34fc45280931a72 0x4ea4d9c8a519c2 0xdd41d2413b8582) (w 0x1c8466388e4974f 0x1c9c09d86fa998f 0x26cc465850f0d6a 0x4ee04980150282)))) (q (q (q (w 0x230c40880f91115 0xc5409d88c3136e 0x1254295857e8277 0x232c0a0c319062e) (w 0x232c09d81910a2e 0x232c4528cc71366 0xf9c695413b9366 0x26de37b85850afe)) (q (w 0x233a663c6950df5 0x1bf266ec62b19ba 0x184466e4ad795ae 0x12b402d8d3699bb) (w 0x337437f86810d0e 0xb1446188dd0242 0x6428b8a630582 0x154469d8cf30286))) (q (q (w 0xb0600a88d709a2 0x1c8446e89db11c9 0xc5c6798d270afe 0x234c2ef80150636) (w 0x12a41b988bf06f6 0x6642bf42c58242 0x33b46904cdd8e4e 0x12a41b982c509a6)) (q (w 0x4ec46381210582 0x4ee4d988cb0126 0x43c0908d19118d 0x41c16988108583) (w 0x230c162c279052a 0x4bc07684771116 0x1a7c16083150632 0x2042269ccd50332))))) (q (q (q (q (w 0x3b4083888b19b2 0x13444ec4cd58d3e 0x15fc22188d893b3 0x4f42888cd992d2) (w 0x2a84472872513b2 0x33540978121118e 0x1dc0cc801511ae 0x336209ec4d3117e)) (q (w 0x10f400c4cd58e4a 0x276466a851501d2 0x33040cc88d70e4a 0xc6c18c888b04f2) (w 0x3a626988bf0d3e 0xb044ecc10d025d 0x22fc03b813d01d2 0x3400a819909a6))) (q (q (w 0x4f6221857c81d3 0xb06221833d0741 0x316a269c6371971 0x238262dc4d90a22) (w 0x26cc465813b01d2 0x1202049c8a50126 0x26a400c40e98682 0x6467c413b895e)) (q (w 0x234c686886e9353 0x26a646b89a89367 0x4ea660c1211a49 0x1dc09083730582) (w 0x173c2fb89b28277 0x26ce2318cc88583 0x1a9418a8319167d 0x231a59fc8c31116)))) (q (q (q (w 0x102c24a89a90a9a 0x15fc2c2852b07c6 0x23943928319062e 0xb8c4708ccd0d82) (w 0x1a94049816102be 0x316c4528b3f1116 0x26e20afc88b0d4a 0x26e635283150632)) (q (w 0x26e4408819502bd 0x32aa0afc88b1186 0x103438d4b3f8d6a 0x32fc4634c5b8816) (w 0x39a0a0c1990282 0x2bdc2308199136e 0xb1c14a80ed0902 0x1b0447086b50df6))) (q (q (w 0x9e446b814111ca 0x1a9466686bf0d4a 0x1a94666815f197a 0x335a073c8a51116) (w 0x160a0a0c41f087a 0x15540cc8141197a 0x23844d486c111ca 0x39c28785010a1a)) (q (w 0x1a94452815f199a 0x1a5437b40e79116 0x1ad41ee83e108fe 0x57e07682c48283) (w 0x160a162c07d0741 0x119469049b78332 0x32f6233899a9957 0x234c35e82f316b9)))))) (q (q (q (q (q (w 0x229418b85e313ba 0x22fc5b088e506d6 0x234e07388cb19b6 0xef403b82c10749) (w 0xd0466481090206 0x22fc1b588d3119e 0x232c452883b19b6 0x26a446e845f01ce)) (q (w 0x231a469c5190a0e 0xe82469c8d319d2 0x12a403b89a98816 0x47c1894b5d8242) (w 0x337c4704cbf8242 0x4244f54cd591a6 0x1aec2558cbf13d7 0x14ac67086b708be))) (q (q (w 0x1a7c66686c111ca 0x338c1d44cbf914a 0x32fc2b5841f086a 0x336c45f82c10682) (w 0x232c66a88cf11ba 0x234c47084d901ce 0x129a160c88b114a 0x117c5b048d386fe)) (q (w 0x230c3518472997f 0xc5418c84d90582 0x230c34f815e8583 0x2384452888b198a) (w 0x2e0a0afc0e71196 0x57c16084810682 0x232c4708cc51186 0x39c46589c301ce)))) (q (q (q (w 0x229608782a682bf 0x222a470c6b51369 0x32ba467c8cf1a12 0xb8c0b049b58682) (w 0x204423b80ed1a16 0x24c18a83191372 0x336c45f89b51186 0x39c46582e511ba)) (q (w 0x231c467815f0d66 0x24e44582c119d2 0x16a2073c4650955 0x1a1c34c85af19f6) (w 0xb0608189b282bf 0xb9618d831713b5 0x204628786b508fd 0x22fe287872112fd))) (q (q (w 0x1c52467c3b90ab9 0x8cc0e349b98aa6 0x276e4bc82a69387 0x64009801d0f89) (w 0xdec6284b83920e 0x314635e84a90956 0x32be08081050f89 0xdf2662c4530931)) (q (w 0x17262e385c90d7a 0x33361ec84b50765 0x26c2600c6bd1801 0x71a66ac2eb05e2) (w 0x176c6434cd78086 0x3cc07d87368bb7 0x28d62748a34990f 0x336621e84430031))))) (q (q (q (q (w 0x86a66dc9790549 0x1bec37b8239057e 0x25140098c3a857f 0xa439b8ccc9877) (w 0xa4c37582950dd2 0x146c2848c3a99bf 0x2316462829499c3 0x31aa4dac6b71369)) (q (w 0x278a635c6bb08ca 0xb4437549e38d82 0x10c40c3857099c7 0x24f41b88a8899d3) (w 0x173c5808ae10bc2 0x269628689a49513 0x1d7408e8b6b0381 0x33b63b8876d0e6a))) (q (q (w 0x1952679c2270de1 0xa4a67cc25f0836 0x1262679c2d119e6 0x33ee08e82a700aa) (w 0x126a67fc3f506cd 0x184c5be4d0786a6 0x20ac2f8885e9a13 0x260635189809a17)) (q (w 0x29b2686c4eb14d9 0x34962758d198a7a 0x214a4d0c9a1092d 0x6841a9837115de) (w 0x214c3f6884e9a4f 0x17d42f085eb107e 0xa9a3f6c5cf1056 0x18c437c4d2b8236)))) (q (q (q (w 0x6400e819c9a6f 0x25da69dc0131a73 0x117c664497785e6 0xaae17982aa9a7b) (w 0x34fe30882c70dfd 0x2f926a0c4670339 0xf541c64be58b1a 0x11763bf845c9a87)) (q (w 0x2a7a6a2c6950961 0x1c3254fc1a50342 0x1ba26a3c6c10a6a 0x17842df4d498c4a) (w 0x353603381f89a97 0x34226a7c4170031 0x342634f884f0bc6 0x11726a8c3850ad5))) (q (q (w 0x115433f445d896e 0xa641698806896f 0x67c0d180ed020e 0xcd214cc82f0d56) (w 0x142cf859d0c3e 0x20bc35581a5033e 0xcd42f5882a866b 0xa5c07f874f0f26)) (q (w 0x2400281a305a6 0x1641786ab033e 0xcd635b8341090d 0x20ca3a7c4d918e1) (w 0x354e0d181a11a56 0x291a6aac3e10b51 0xb1c4e64a4789b2 0xfbc11d86309aaf))))))))) (q (q (q (q (q (q (q (q (w 0x1bf40b286b31ab3 0x35763cc83669ab7 0x20bc0cf81a3052d 0xcdc3c987849abf) (w 0x145c37d4d6185b2 0xa4c07c82c7100e 0x1ac40cf81a3052e 0x3b453b4d63905e)) (q (w 0x143c6638af694ef 0x102c2c24af78d6a 0x640cc8cdd198f 0x1b440ce881107ce) (w 0x1bec08481030d2a 0x21641638af71966 0x19fa659c50f0d6a 0xf3427f4d658d8e))) (q (q (w 0xfd433a8a009acf 0x154c2bf4bed97da 0x15340188d389ad3 0x211c42c85170322) (w 0x1fb45df40319aa6 0x4bc033805b1056 0x1fb66a98847095a 0x31660878c591065)) (q (w 0x3e4403818f0fda 0x67c0d1829701da 0x1a1c340882f0d4a 0x34ea3f6c6b51086) (w 0x174c5774d3990b2 0x2d361638b4c95df 0x34ee1a2807d0749 0x353a65ec11f1979)))) (q (q (q (w 0x266c25489bf08ca 0x32f40ce812100b2 0x16341b885c51a76 0x354c42388590d7a) (w 0x31ac54f8866833b 0xe9c4df840b0032 0x4841b980770952 0x17646a9884710b2)) (q (w 0x2a7a42cc19d10a6 0x35042564a9f8bb2 0x6842e083531a76 0x1aec42c85d9034a) (w 0x6744298a9f10ce 0x20ca0cecd53108e 0x6840ce810f054e 0x2efc415419d8346))) (q (q (w 0x34e44df885980ce 0x18d463589f30ab2 0x178c0d08a951a4e 0x219c35d819d109e) (w 0x349e6a98847153e 0x12a4232840b1a71 0xe9c4df8c591336 0x354c423837110b2)) (q (w 0x213c2f18d2710a6 0x2b5c018419d833a 0x12ac28b81910aa2 0x3e43458695100e) (w 0x211c65988431ac6 0xa4c16382971aa6 0x68c41786a5033e 0xf4c238845c8063))))) (q (q (q (q (w 0x15ac1c6867f0c7a 0x219c29583530e1a 0x1afc36784ab095a 0x240d1868b0d2a) (w 0x211c42b8837034a 0x17bc41786a51aa6 0xd4c5344009885e 0x14ac0c184a9025e)) (q (w 0x1bec26c856b0ae6 0xc4425842f0012 0xa5c14980ed058e 0x211c0cf81a318b2) (w 0x17bc41786a51aa6 0x217c0ce883f0013 0x117c4c440318fda 0x9840c78310833b))) (q (q (w 0x2df222ec2e7058e 0x2aa241bc82f0d4a 0x17dc4cd88370d2a 0x1fb41638009107e) (w 0x211c0cf81a30526 0x173c41786a51aa6 0x2662c885f0062 0xfac2ab85591a71)) (q (w 0x18d437d89a70e2a 0x68414985bf058e 0x1a940d2819f0346 0x1aec01885cf105e) (w 0x219c3678d53108e 0x217c0048853153e 0x144c56b40098fda 0x2600488628063)))) (q (q (q (w 0x7d40d2c45d1975 0x4bc033882b1066 0x6540cf81a118b2 0x20bc00482d3100e) (w 0x120435b8b9483eb 0x213a22ec48302ca 0xa4c14c80051992 0x20bc352819f0346)) (q (w 0x211c421845f107e 0x6940fb40059aa6 0xa4c41588330be2 0x201c352819f0342) (w 0x68c417885f14ce 0x19c1c941a18012 0x12140c78325025e 0x17bc16986b7100e))) (q (q (w 0xa4c14c8d09085e 0x67c0d18c59000a 0x2442f882f0d4a 0x210c6a9884708be) (w 0x3b40fa40058342 0x67c0d18d5f0526 0x14425882f0d4a 0x19c62c830e800b)) (q (w 0x1414b80ed177e 0x20bc0d186a51056 0x1eaa002cd0b033e 0xc6c3d140098636) (w 0x68618d87a6833f 0x1ea20d1c31b0b15 0x197c5d941a58636 0xa663918cf083eb)))))) (q (q (q (q (q (w 0x32c22c5c5d31529 0xf7c0a047a38d6e 0x1e9e3008ccc8283 0x22322e8c5d113b9) (w 0x174c5e647a98d5e 0x1fb62798c648f57 0x278a403c5f11511 0x1ac44e9482b8d56)) (q (w 0x20ce3008b36905f 0x2f0a41bc6ad140d 0x19bc519483f8d52 0x211e35d8c4c9087) (w 0x20f2425c5e31701 0x1a9c5e2483d8d5e 0x214e3548c10909f 0x2fca42bc21f17e1))) (q (q (w 0x151420246e38dc6 0x21662eb8b26880b 0x20fa42fc6a511cd 0xf34427483f89e6) (w 0x214e2798852909f 0x101242bc6a710ad 0x17ac49644058846 0x6dc4cf48638bc2)) (q (w 0x321c597847290cf 0x10a4210806b13ea 0x1407d838d071e 0x136c27383b2911b) (w 0x6dc357859e91cf 0x2afc64749898b12 0x274e2e98988937f 0x229c50d8b4d0f51)))) (q (q (q (w 0x35640b249dd8bd2 0xa52503c6fd13c7 0x2f1c4fb4a338d4a 0xa4c12082af019e) (w 0x281415381f7052e 0x27de00281d904f2 0x27dc0fb82210525 0x7da4fbc1d904f2)) (q (w 0x8c14b4a699792 0x7e4049827913ee 0x7642eb86af13ef 0x216430181b70b12) (w 0x1db430b86489513 0x2a7e00287cf0c06 0x1cdc554c1a10cfd 0xd741ad8115053e))) (q (q (w 0x24c24a849712b6 0x6f414b4abf800a 0x2b5e0028c90837b 0xa9a593c72113e5) (w 0xf9c37e4b2f83b2 0x2df63578296966f 0x2e0615782b10545 0x346c02185a5069d)) (q (w 0x2e561ad85bc8b4b 0x22bc490885910f1 0x2e562c48b9490b3 0x12541c68451161d) (w 0x2efe4988bfe9767 0x20e25e1c7231a09 0x5e415e466d8cda 0x1f5a09ac6cb026a))))) (q (q (q (q (w 0x43241cc121023e 0x15ca086c015001a 0x18542cd4bc589b2 0x2f3633c866f0652) (w 0x2fc635d84650961 0x2fce1d984e108e5 0x2ffe002873715ae 0x304608a8281054d)) (q (w 0x31362798a2308e5 0x3f262cc24b0c95 0x319600287290e96 0x10ea647c21f0385) (w 0x15ca648c26b04d2 0x13c42188cb38312 0x14f429b891c9977 0x24cc2f488f6999b))) (q (q (w 0xbcc4ef4b07960e 0x33c608d854913bf 0x33324ffc9ff11a9 0x1a54347852b0e32) (w 0x6140c387e29a13 0x17343058a8a9a17 0x10c447b4a8b8d72 0x331c2bf4d27886a)) (q (w 0x34e6274856a998f 0x34ee08a811d18c9 0x350611f824b0ccd 0x3072656c6751959) (w 0x6642bf8aa70a9e 0x353e475890f0e46 0x2c4c41e84710f51 0x354e0db85eb0c26)))) (q (q (q (w 0x198433382231065 0x15c02d84a89ab3 0xf5430b89b09abf 0x358e002859f0b3a) (w 0x35ae35e8371151d 0x1d6006807518a5 0x314e363853f0e19 0xd9a6b6c9750e1d)) (q (w 0x15144d84d6f8f3e 0xe326b8c0050a7e 0x11040094d738bd2 0x18b437b4d75888e) (w 0xf342b64d7791be 0x1454d4d798ae2 0x232600288c89537 0x1ca2515c0051455))) (q (q (w 0x140054729800a 0x1cb6002872c8017 0x1cda4fac00513e9 0x143974737800a) (w 0x1cd600287348e5f 0x1dca3b8c0050ee1 0x143b64773800a 0x1cce00287328edb)) (q (w 0x81a3b4c0050ed1 0x1455b4207800a 0x2e2e0028b8a956f 0x1dd24d8c0051361) (w 0x145da4775800a 0x32560028c94976b 0x231266ac00519a9 0x1466f48c5800a))))))) (q (q (q (q (q (q (w 0x321e0028c8699bf 0x156a002c00519d9 0x10844d84ced898a 0x35f63bf87b69af7) (w 0x13142ae4d679ace 0x2f926c0c4111aff 0x1cd43b84be58bee 0x361604e81809b07)) (q (w 0x21da6c3c119092d 0xeca6c4c911036e 0x1ca439d4d8b990e 0x70439a875e9b1b) (w 0x1dc43a88bd89b1f 0x199a5ecc7350e5e 0x14d43894d91885e 0x1f826c9c67f0f66))) (q (q (w 0x249400e80130032 0x365e39b83b29b2b 0x366621083550719 0x13a423c828f1085) (w 0x366e0c983109087 0x764153867b0b7d 0x7741788a049b3b 0x2cde1f28b369b3f)) (q (w 0x16126d0c1b7052d 0x8e40b24da38332 0x357c0974da58476 0x1ed427d4da78242) (w 0xdfc2544da98ede 0xa46c74dab98a2 0x3026c7c293052a 0x36b603c8b1b0116)))) (q (q (q (w 0x36be11c822f0621 0x1b046d8c2951145 0x28126d9c6eb0cee 0x33544d88cb90496) (w 0xb4416584f309c2 0x1c341fb86609b6b 0xa3c2d04db78c7a 0x1a9419585e908ee)) (q (w 0xd7464381a09b73 0x33c6324dbb86b6 0x36fe21089f49b7b 0x3706299852d0f49) (w 0x29626e1c2450c8d 0x365a52cc4f701f2 0x4242404dc5864e 0xcc1d04dc78686))) (q (q (w 0x2ab26e4c3430902 0x1acc37c4aad839e 0x11d26e5c6090c1e 0x1bf44a44dcd89d2) (w 0x373e30484d909d2 0x25126e8c53512b5 0x1be26e9c56b085e 0x3756304860f0d6a)) (q (w 0x1e3a6ebc5f11289 0x11c45e9824b0e66 0x16843348663004e 0x2c4c50681fd107a) (w 0x184c46682d10596 0x7f26ecc1b70d4a 0x1942e24ddb836e 0x18343058ddd8b8e))))) (q (q (q (q (w 0x1e943cd83669bbf 0x378e0ec82a29bc3 0x378a6f2c1d903f5 0x61c2b94de384f2) (w 0x62427585729bcf 0x312662488b69bd3 0x11ca6f5c53d0ad5 0x22da421c4e91086)) (q (w 0x1aec2958917191a 0x182c30787170e36 0x107c29585829bdb 0x18dc36086670e1a) (w 0x25142ee8ded129a 0x22da6f6c9071102 0x186c212852f19aa 0x2bb4333870d0c32))) (q (q (w 0x17fc31b86c109a6 0x2ffa6f7c5dd11ae 0x47421684730056 0x255c4c081d91822) (w 0x257c2b5845312aa 0x1aec2958917116e 0x37bc4a687170e36 0x25246f68d951b9e)) (q (w 0x1a8c18583071b96 0x182c3078261120e 0x17fc1e283c10776 0x24c44a282ff11ae) (w 0x17ea6e7c30d1102 0x18242d585b10682 0x31226f6c6b70c1a 0x373c6f681af0bba)))) (q (q (q (w 0x24c44a285b504c2 0x186c4d84dcf9102 0x37c61a98aee9bdf 0x31226f9c2f30551) (w 0x22042eb8261036e 0x3202624c89d1b9e 0x1ae438b4dcf8c26 0x37de17580049beb)) (q (w 0x16aa6b7c7371add 0x6dc2e389310d02 0x7ec0fe81cf035e 0x37e630686090c16) (w 0x335e2d58cd70b51 0x37ee3068609041e 0x34aa6fec5f11101 0x377c0f34dff84f2))) (q (q (w 0x6bc49885ab0d02 0x8540e781f7141a 0x377e30688810c12 0x184c334838b0f51) (w 0xc3437c89491bb2 0x9e40db8293058e 0x1a046fd88b7177e 0x22046fc8ddf0b8e)) (q (w 0x98435289451bfa 0xf041dd860b0c1e 0x183430485ff078a 0x241a6efcc491276) (w 0x1cf46ea872d01e6 0xe0c6ec80711292 0x219c2fe81fd0046 0x235c2ff8591036e)))))) (q (q (q (q (q (w 0x19fa6eac8810b9e 0x68439a8dd988b6 0xb4416587730ee2 0x37e60f6806d0526) (w 0x2afc15282eb1ae1 0x235c2ff845b019e 0xbac4ad4abf8d82 0xf6455f800519be)) (q (w 0x17fc14789850dd2 0x1b04352827911ae 0x37f60cf867e957f 0xb2c2d9876d08b6) (w 0x6c40da8abf052a 0x10143608df903fa 0x17dc6e588f51292 0x7440eb8dd51262))) (q (q (w 0x173c49d88d70bfe 0x2afe35282791102 0x6c40da82f11bed 0x7dc50682a31822) (w 0x173c46b85ff157e 0x37f255fc2791102 0xbac2d9876d01b2 0x6c40da806b05e2)) (q (w 0x7dc0fd82a70546 0x14ac4ae40d984f2 0x107c49285831bab 0x19fa6fbc391144a) (w 0x1db439a819f01aa 0xa4c16882cb0ee2 0x37dc0f6806d133e 0x1b0406c81d103ae)))) (q (q (q (w 0x17f42c88dcb1292 0x17341a9837111ea 0x29c55f8c1d0d7a 0x182c107826104ee) (w 0xf141e083bb042a 0x24ec46b860d0bfe 0x1a9413c88810b9e 0x37d445b894d128a)) (q (w 0x183c186830b060e 0x312449d82ff0c16 0x43c58e42779bbe 0x252436080d88617) (w 0xc1c6fa8dcb129a 0x24c42fb88f5061a 0x1a9445b81f7036e 0x9844408277039e))) (q (q (w 0x235c2ff860b0c1e 0x173c624893b05fe 0x45424b40d99bbe 0x2afe35c8c7a84ef) (w 0x2272624c06f03f5 0x1840f340d981b2 0x372e08d849a83cf 0x10602080df063d)) (q (w 0x4bc0828101063d 0x14442c04ddf831a 0x183c35a86f68b03 0x28fc1514df78c12) (w 0x37f622f88109bf3 0x143c35a845f1985 0x380e14784789c03 0x38161d981130e6d))))) (q (q (q (q (w 0x381e11282290b39 0x182c30786bb1371 0x382603f83a69373 0x2622705c7370f3d) (w 0x6d40fe4e0d8656 0x36366c680709c1f 0x2ae61b1811d1571 0x1db2708c47d0dfd)) (q (w 0x1b9a0dfc1bf0eba 0x34b2709c6c309c2 0x1dcc3ea406580ca 0x38560d782929a5b) (w 0x32da70bc63b1361 0x38663558613036e 0x16fa70dc6c10dd1 0x14d42b54e1d83d6))) (q (q (w 0x1b0c4d84e1f885e 0x185c30a89b09c43 0x38961928ab29c47 0x16c2713c05f06fd) (w 0x13742b54e29835e 0x38b613d82929c57 0x38be29c86410e19 0x38c619584e11845)) (q (w 0x167a719c7330f8d 0x2bba71ac1b90666 0x32e271bc1db06c6 0x5a42614e39855e) (w 0x1db40eb872e9c77 0x1bfa71fc2a71c7b 0x7644ed4e418d66 0x1b0c25a86e69c87)))) (q (q (q (w 0x38863628e209c8b 0x391e36282cb0dd1 0x1db26fbc50f1bed 0x88c3304e498c7e) (w 0x39365908e4b8cce 0x2532727c27b0579 0x1acc2d84e518a7a 0x1d82729c60d0c12)) (q (w 0xf343304e558ed2 0xe3272bc6190dce 0x78272cc3f707f6 0x114c6264e5b9caa) (w 0x397e01b84809cbb 0x398639385171a09 0xc42731c85f1139 0x3e473182c705fa))) (q (q (w 0x241c45b8e611046 0x86410a87271bee 0x227438180d90c12 0x42c52d42fd8332) (w 0x1dc45b381fc8217 0x3ec097873500ce 0x17fc076828f01e6 0x2a844a44df791ae)) (q (w 0x36aa731c8b705fa 0x4bc1cd844d00f2 0x1364076857d1b4e 0xeec42e86eb10be) (w 0x12a40cc86a50782 0x4bc0eb8d4c9ccb 0x3536076828f1bee 0x24ec6fbc2f31bc5)))))))) (q (q (q (q (q (q (q (w 0xc2c42e810518a2 0xe5c2d64e6784f2 0x1a1c2554397873a 0xdfc01b86bd0b62) (w 0x6dc49883971b56 0x18241e0885d035e 0x29ba1cbc4a90c1a 0x24ec483839d8d7a)) (q (w 0x7e44cf81d91a9a 0x369c0978067072e 0x227413c830b1cce 0xb2c16988231102) (w 0x37541858e6505a2 0x22dc13c8e63122e 0x66417e89490d82 0x25f217ec925113a))) (q (q (w 0x764695439785ce 0xe5c6fa893b0783 0x9e4392860b0c1e 0x249444e8881116e) (w 0x26e2695c2fd129a 0x253469589170e4a 0x22046eb892505fa 0x249619588a685fb)) (q (w 0x2a0c4dcc6730b7d 0x238c45b4d2b8c6e 0x17326a6c89d129a 0x341c5454df58d02) (w 0x217410781cf0542 0x76449d860d0432 0x46c4ed8979054a 0x322a10cc2fd0a6e)))) (q (q (q (w 0x474397485d8236 0x22dc10c88809517 0x77c55c42199a9a 0x91c12785be9917) (w 0x28140f582929a0f 0x27a40c387fe9a9b 0x38fa731c18305fa 0x3cc17482ef02de)) (q (w 0x38fe13c88d70bfe 0x16c41a98067184d 0x117c35b84ad025e 0x18343048e3f120e) (w 0x3b473188f50306 0x37ea613c219122e 0x309c34086bd0bf6 0x3b4731889d1102))) (q (q (w 0x27a2613c219122e 0x10d447a87ff032e 0x309c2b88945085e 0x17323ffc0ed05fa) (w 0x1aec38f893b0946 0xc2c153894d03b2 0x182c307810f03ce 0x22dc440860d042a)) (q (w 0x6c43ff893083cf 0xa4c0d781b5036e 0x1a9413c885f03ce 0x245c17388b7113a) (w 0x251210ac8810432 0x1af42e68353144a 0x182c0e781d91276 0x86448b82fd0c1a))))) (q (q (q (q (w 0x63c52188228fff 0x2512613c2fd0306 0xd4c1b888f514d6 0x24ec0f686bd0b9a) (w 0x28146f18293039e 0xbf4306860b04f2 0x22dc3528219122e 0x85644e8881042a)) (q (w 0x76449d86bd1669 0x29ae306860b039e 0x6dc195866d1429 0x2cd626c8dd28cdb) (w 0xbc43994dfb8dfe 0xb643918781129a 0xe824a6c5ff1292 0x210c2b58325083e))) (q (q (w 0x1e341b9894d09d2 0x86448b81450202 0x364173812d0622 0xbf46138215058e) (w 0x252271fc89d0d4a 0x208c29182d31c82 0x18241e283bb0c1e 0xf1616382fd0ac2)) (q (w 0x29ac5028b811c7d 0x4140d88219122e 0xa5c0db8931078a 0x11ac352827901da) (w 0x36fa71fc215113a 0x210c2b58475064e 0xd34729894909d2 0x17fc1dd8e3f11ea)))) (q (q (q (w 0x11c0da81af11ae 0xf1408281010f1a 0x3b414b81b71262 0x11ac35282fd04f2) (w 0x25321ddc215113a 0x8842b68a4309d2 0xb9c0fd8e630622 0x4bc5028b8100ce)) (q (w 0x86448b80d914d6 0x309c1dd8215058e 0xeee44e82fd116e 0x9ac1e2c2290cd1) (w 0x10bc2b584eb129a 0xb9c18882af128a 0x309c10a82c701b2 0x13a46e940d985fa))) (q (q (w 0x15aa06cc2fd01b2 0xd4c44684710716 0x7b435e85cd133e 0x378c0e787ff1276) (w 0xeec47a80d9140a 0x235c30685ff0c16 0xbf445b8219122e 0x24c206cc89d0d4a)) (q (w 0x42443381c71bda 0x220444e820f01da 0x6dc2c489f68777 0xeec66489310f1b) (w 0x266c49d88b714d6 0x241c22f86a50bfe 0x220410c891701b2 0x38442d843bb913a)))))) (q (q (q (q (q (w 0x24c416986b71292 0x41c43381c71046 0x183c10780ed0212 0x2274163860d0c12) (w 0x1ad46fd420f9102 0x17fe17e86090c1e 0x208c0c78b3508b9 0x83c2ff894905a6)) (q (w 0xbf41dd88f5116e 0x117c44e8215058e 0x245c44080d9120e 0xb9c0f340d98432) (w 0x9e445b810f054a 0x86448b80d9116e 0xcac4cb40d9913a 0x182c3078ba083cf))) (q (q (w 0x3642958219122e 0x83e06c82fd1ca2 0x1af4181853d1869 0x245c1738de31276) (w 0xbf406c852b0432 0x22dc44e8881041e 0x83e1b983a081b3 0x36210ac0fb0e5d)) (q (w 0x199a06cc8811bae 0x1540fd421987fa 0x199a17ec367009a 0x7f21ddc40107ee) (w 0x33fc10c45ff805a 0x14c39b879f05fa 0x866229895f092a 0x19a2304c7211631)))) (q (q (q (w 0x11ca305c8530c32 0x2fca306c33117c6 0x19fa307c797066e 0xff44ce47218972) (w 0x1dfc3db84fc8fff 0xebe1d784fc9047 0x306a421ccff0929 0xd9a440c6a309c2)) (q (w 0x22363cf83b31c62 0x78a44ec33108e5 0x22de0fc81fd047e 0x7e246bc3fb0edd) (w 0x14dc43c48f580aa 0x1bfc35f870c920f 0x24c636286e8922f 0x250a49dc767116d))) (q (q (w 0x98418849458cc2 0x1b36366867e9293 0x7646f28c8f03f1 0x253639a8d6f0ebe) (w 0x7ea4cbc2210cd1 0x2e2a4fbc1f9191e 0x29ae33482651782 0x2cd6013838715ad)) (q (w 0x1e125f1ca831add 0x884103c2d9040e 0x2fce00e88128f0b 0xeca3b5c7350ed5) (w 0x14fc2a286c11cba 0x1d842de88b69837 0x8fc4d887690802 0x2fca613c1f903fa))))) (q (q (q (q (w 0x30ea5f9ccd90026 0x24ec0d04c358886 0x7e249dc1f90b72 0xd6c0ec8ad7005a) (w 0xd546cb4dbf966a 0x9b421c4dd3865a 0x9ac31486608873 0x37b664688889baf)) (q (w 0x2b4e2fb858d15a5 0x37ee1b081d51361 0x17fa708c2b50cfd 0x2b4c49e45ff804e) (w 0x3442569c93311ee 0x13d46cb4d118d9e 0x199a718c0f709c6 0x2ff26ebc3fd1bae))) (q (q (w 0xa40fe4bfd8046 0x181433f4e3f8046 0xff433046078c0e 0xc9c1d94e4187ea) (w 0x394e131876c9ca3 0x39763008a0f128d 0x398e0d882210521 0x1db25bbc6c916ed)) (q (w 0xeca732ce631752 0x1c4c38883fd0d8e 0x19ec7038b349ccf 0x6c414b829103fa) (w 0x399473382f50eda 0x11d423b83d316ee 0x14c39b872f0d46 0x24c4af8453092a)))) (q (q (q (w 0x257c0898bdd1ccb 0x374c17589d09cd3 0x6dc0d88ad70b66 0x14c13c8115133e) (w 0x11dc1e9895f092a 0x39ae22986a308ea 0x1684453822905b1 0xa4c17a8a3e9cdb)) (q (w 0x39be3c182d90eda 0xc9c6e98dbb1ac9 0x359607984530656 0x189a0fac1f503f9) (w 0x6dc41e82910452 0x39ae0da8e6a9ce3 0x44c7324e73933e 0x2a0c0f14e7592be))) (q (q (w 0x8fc3b488b90ec2 0x7e433b827b0442 0x9c14b829103fa 0x14c5ee8e69036a) (w 0x1a8c23b895f092a 0x181c7354e6988a6 0x1a8c7348279133e 0x4ba734c09308a6)) (q (w 0x314c1d94e6b8332 0x22dc0fc83610b76 0x39de1988e6b00ce 0x11cc3d48b4d114d) (w 0x114c35181b71cee 0x2dfc45c4b4d8e4e 0xeac1e583d51ade 0x3ec3518d65066e))))))) (q (q (q (q (q (q (w 0x3596643879701e6 0x1db417a863f0e25 0x1cbc0d888b916ee 0x14c07980fb17ba) (w 0x39de4af8453092a 0x39e61c3835b116d 0xcdc45c83ab17c5 0x1e5c6b286771cf2)) (q (w 0x1cb43b08bdd169a 0x3b464380f301f6 0x43c229849500a6 0xf6427e4b4d92be) (w 0x78c2dd8aed18a6 0x39bc0ff826b03ee 0x2d3423988b916ee 0x1b6c3518bdd1cee))) (q (q (w 0x321c3dc872f01f2 0x14c07d872d0ec2 0x3cc4af8453092a 0x3632576c0931cd2) (w 0xcac4ee4b4d817a 0x2f8e1758c9693bb 0x359613c81b10b65 0x2bb66f68c8d15d9)) (q (w 0xccc14b827d1cc9 0x1a8c2298477036e 0x35960db8d649cd3 0x2bb65768c8d115d) (w 0x39be301899d128d 0x37ec4ce84e305b1 0x1d8c3c088b70b76 0x8fc731876d0e66)))) (q (q (q (w 0xa440fc81fd04f6 0x14c0da8027052e 0x11dc1e9895f092a 0x39de22986a308ea) (w 0x39d673780931cea 0xff43d284e10985 0x256c4ce8c4d02ee 0x3cc39788bb0d82)) (q (w 0x24c3518e7501f6 0x257c229849500a6 0xbc43b64c4d9cde 0x3132737c95b05a2) (w 0x2bb65768ded191a 0x1db46fd8763116d 0x5bc2b84c4d83f2 0x27f273ace6707ea))) (q (q (w 0x1c4273dc95712aa 0xb6273ec6c9055e 0x2f7473fc8e70f0e 0x3582740ce7d09d2) (w 0xa5473e8e8106aa 0x6d40d88e6504fa 0x11dc50984950126 0x11d42748e6909ce)) (q (w 0x35863518bdd08a6 0xa5c13e8e771cc9 0x1a8c5ee80931ac2 0x139c73a88e69ac3) (w 0xf2c7334e6597ba 0x11cc2b6856b02de 0x24c6b08c871cca 0x1a8c24a805317ba))))) (q (q (q (q (w 0x7da6b0c95f08a6 0xa8416c8e658442 0x139c70f8d6e9cd3 0x399c0e883fd0c8e) (w 0x39a46f18a050e26 0x2f8c6b282931cde 0x321c39787d50f06 0x9e408a8e7301f6)) (q (w 0x24c6f68a131ac2 0x1a8c24a805317ba 0x2bb6576895f08a6 0x209416e8991124d) (w 0x24cc359895110c2 0x92c3324d6181b2 0x22ea332c26503f6 0x1db411e86651ac2))) (q (q (w 0x138433f862904f6 0xe1400484b909c6 0x2b5c3e5835b1ba6 0x1cdc3978735166a) (w 0x114c0da81b70362 0x19961e984d90126 0x138c0fb8dfb0431 0x189c3b682d904ca)) (q (w 0x2b5c41e8e070dca 0x1f2c3c187611cf2 0xf4c39b872f0e5a 0x1254029847508ee) (w 0x19ec148895f08a6 0x3586351829704f6 0x1e0427184e105b1 0x398c11f8733189a)))) (q (q (q (w 0x358401381f903fa 0x199414b829104f6 0x11d423b83d30126 0x114c24a80530d46) (w 0xd5419b44e392be 0x1ed43db876f0f26 0x22332c3d309fa 0xd541ad87818f42)) (q (w 0x1e3c1b081a28f27 0x19fc3c9833713fa 0x1ede1e986650dc2 0x198c03884370179) (w 0x1e843664d6183f6 0x19fa366c3550f26 0x44c2714e678012 0x2bb46f688b512be))) (q (q (w 0x39a6171880e89c7 0x39be13582650ed9 0x1e92739c3d90c51 0x394a73ac4f309c2) (w 0x62c6c24e5384d2 0x39ae73588ae9cef 0x394c11f8d8d03f1 0x3a06049872f0eda)) (q (w 0x78a716c2cb1c59 0x2ef610182b5177a 0x1bba741cd8d116d 0xeba742c6c5059a) (w 0x1bc73b43af8756 0x80c15c83cd0726 0x12e43de82bb09fa 0x9240c04e878f72)))))) (q (q (q (q (q (w 0x9040c04e89848e 0x3a2e74481f70486 0x361674582f71b09 0x62c6c284bb026d) (w 0x9ec14688b700de 0x36ec73a8e870cfe 0x114c24a835506b6 0x1d443a3878b190e)) (q (w 0x1cb43b0872f0eaa 0x3e445a809301f6 0x5bc1294e8788e2 0x7ec6c680991ac2) (w 0x3a36049872d0e7a 0x90c120818b0301 0x1db474682439ca6 0x1cbc3a180870eaa))) (q (q (w 0x2e41384e8d8126 0x10e43304e8f886e 0x5bc6b081f31d1e 0x3a341018135057a) (w 0x12ec33f85b90b6e 0x13f431480870972 0x1cf439787790e86 0x14c1d78d6f0e5a)) (q (w 0x5bc05e41358126 0x7ec6c6809904a6 0x16dc12180998126 0x28ac3b681370cfe) (w 0x1cbc3aa87510f7a 0x7ea39ec09300a6 0x5d40b38b4d969a 0x24c33f82bd0b72)))) (q (q (q (w 0x5b405d4d6180a6 0x2fc04e40bb8316 0x16fc0f680bb0302 0x1d1c6b086730576) (w 0x14c6b7872f0eaa 0x7ea05fc2030126 0x2f433f8d8d0b72 0x2fc0b781790572)) (q (w 0x14c6b786690c92 0x39da05fc2030126 0xaec15c864904da 0x1926101867f0b7e) (w 0x59e0b781670579 0x2e40bc81750579 0x16dc330827102ce 0x7ac0f986490ce6))) (q (q (w 0x2e639e8203017e 0xeb41ed83d9079a 0x6c4146828f026a 0x1d1c3ea87cb0f62) (w 0x35bc39787790eaa 0x24c02987b9075e 0x3a040fb40bf819e 0x8aa09ac0931456)) (q (w 0x2c40b3c6670c46 0x2b40b340b1816a 0x16ec05881810152 0x24c0fe81f71b1a) (w 0x394c0c58d848153 0x7fc17b80a9015b 0x1e2c13d828b026a 0x22d439787550e8e))))) (q (q (q (q (w 0x602054c0931ade 0x2cc0558e53055e 0x24ec2dc8d8d03ee 0x12ec05482930cfe) (w 0x22d439784fd0972 0x2a604983af1ade 0x4dc09a80ad0455 0x1d1c3c5827b0516)) (q (w 0x24c39787550ea2 0x16e40fb40ad916a 0xb643de82210cfe 0x2cc05581808163) (w 0x16e46c681f70157 0xabc159867f1276 0xa4c0588167856a 0xeb41ed83d9015a))) (q (q (w 0xebc6b780bf0152 0x1cbc3c187cb0f72 0x22d40498053019e 0x2ee05d8e888153) (w 0x1cbc3aa809903da 0x62c5ec40998126 0x1db404c8e530482 0x21c33f86c5026e)) (q (w 0x1d443a181b1051a 0x24c067872f0eaa 0x8640e78ad28133 0x1cbc1a98e5303ee) (w 0x22dc6c688bd116a 0x1254029872d0ec2 0x38b4049895f08a6 0xff41b080090132)))) (q (q (q (w 0x13cc2708e7507ea 0x1cbc6438e870152 0x24c06780fb0e6a 0x1a8c24a88b500a6) (w 0x26607c895f08a6 0x1db412180bb03f5 0x21c33f84c10d96 0x39e46e981b1051a)) (q (w 0xe1c1c28dbb064e 0x1d543a180f908a6 0x3ec39687610e5e 0x2a604980cf00a6) (w 0xa3414786f10171 0x1d543a387d50362 0x14c6b7872f0ef2 0x2c205cc0cf0126))) (q (q (w 0x1cbc3c1813505a2 0x2b414981670126 0xf541eb8d6f0172 0x2b5c1d583ad0796) (w 0x321c04c84730152 0x24c067805301f6 0x114c3518495116a 0x39da04cc0f912be)) (q (w 0x1bc25d8203055e 0x22dc5ed84fd1cda 0xcac50d89251cea 0x24c229835506b6) (w 0x6dc3c187550e8e 0x2b60338e6a8153 0x3b408781b7116e 0x26407d872d0ec2)))))))))) (q (q (q (w 0x33c24a805315da 0x114c04984e312be 0x88c05681fc8163 0x43c0db87ab026a) (w 0x1d8445a80a901da 0x1cbc64387b90e5a 0x2bb404c80f901f6 0x257c067849500a6)) (q (w 0x1a8c229809309c6 0x2ac6c640ad8162 0xabc1598a0b03f2 0x2b413d8293177a) (w 0x22d404c81b70152 0x1cbc39687b90ec2 0x24c07c80fb190e 0x14c27180cf15da))) (q (w 0x257c22986a3092a 0x2a60498b4c8133 0x227a055c66104e1 0x26444440ad8c26) (w 0x374c00487208133 0x11d423b81b707a6 0x114c13c8607133e 0x58c35b0d46))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,222108194734179),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,9445872500153832145056),(28,66800826099900788803485832),(32,7342691439533838475398),(44,9076843046387410083975),(50,1108003719927357575),(58,564564738657337360201624461447),(61,923348437818286213),(71,62870636653085369849487502),(73,67),(76,31435613508228710209601577),(80,38884340957047103400135936313234882695),(84,1159747652645032722915952963726920701702094852),(85,6166124898963585005217672813969424),(86,68726792429620),(88,4504868962491402608098732950910455291058470918),(108,235),(115,1108007568822427798),(116,1031445275242733716),(133,1031445275242373253),(134,116558702747783),(145,14362534021),(154,144297005627689582487645614026992335765508),(157,8634107674520226177159),(158,8302034753246612496544),(160,1153060607123661005),(173,1035950524204638342),(175,1044961021792911492),(177,544759510679549847462585974924),(206,9002979499001624297605),(207,218259904036963),(208,224307217989731),(209,213861857525859),(210,216060880781411),(222,4280099517803394138117),(223,262460819671553603842240454660),(224,10773348923201055662084),(225,10773348927599370608644),(227,11544076420),(228,15302230181),(229,15302172813),(230,15302172804),(240,10847144907794660253702),(241,10847144912193109417990),(243,35062686146501874832449572),(244,15436406918),(250,901257829322023520593879793672),(259,37480611392548597035008028),(263,7933036810931673301127),(266,119989023840511190087385094),(278,122601385640006),(294,30239925592079),(300,12819161239),(315,423386199232012307),(322,15089697890763104739346),(323,12483715218),(328,32988905898004),(332,140204712960173),(333,139104663273524),(341,571987392601571350),(351,5192923331761572821935160869372066),(352,125908377215123),(353,139654017376430),(354,936859236700815493),(366,9335106447525364908189),(370,572019282063188035),(382,807168341448865030987638505513),(389,83021651173426),(391,141297311711368),(393,80273342496835),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(410,8449599694789079015572),(411,11953940561512800755716),(412,11953940565911115702276),(422,954875284611965060),(423,1026932878649892996),(424,1026937276964839556),(434,12027664488512367419398),(435,12027736546106405347334),(436,12027736550504854511622),(446,963883583378350214),(447,1035941177416278150),(448,1035945575865442438),(459,105009199374389),(462,1040453574143418518),(471,12839492374438441771036),(473,15053020595190753755202),(475,923326993851793540),(477,508963938873499696),(478,932334193106534532),(480,463918594066366505),(481,986377388634980484),(482,4169432579004164341805),(483,119860593524899),(502,1139534415078654100),(514,572019280922140745),(540,6815169430293048153002001983479849),(558,544758000333995134207485255828),(564,9224371956933029240979),(572,50583239688212),(576,120960574849172),(580,9445872501804441968788),(596,122060220711062),(599,1013428127551529110),(603,4501528025424082935858),(606,522469789684899860),(617,572025879736934462),(618,139102516822173),(658,1135030266232471708),(660,515044718053547161499015979150),(704,77379554490085665703985309),(709,60480052568102),(711,15436906723),(722,604185166959516967586600624276),(726,1062977070777794724),(729,1416241616446957777358985134688689933623803908),(740,589329584920792348176835461254),(744,572019281996062790),(749,508963389319012425),(767,468412297619251205),(771,63778855731250),(772,9408979023552627589310),(773,4612194982365590298672),(774,35062686146509021792321613),(775,4549522180959663712017986005454338909389996036),(785,13429788193594314358860),(786,13429734148748914294828),(787,13429788193594314162220),(788,13429788191944442740780),(792,130307430383788),(793,138554371571884),(803,13503521126143398363182),(805,13503584176538181550126),(809,139654017630414),(810,131407076245678),(811,139654017433774),(818,1382790498649770401601173323471359296974061572),(822,3726625148993387438100),(870,94295721558768041412298394205356212832514141149675570),(876,1144052860663316666),(881,37782953708079925550268453),(894,1153060608667254972),(896,1148536116574019782),(909,1153061708313116862),(910,8560320698775009566884),(916,1751936540138848260),(917,4280081520999218257940),(918,1769950938648330244),(919,1787965337157812228),(920,4612100396326377136148),(921,1751958533056086060),(922,1823994134176776196),(923,1842008532686258180),(924,4280131071041755308100),(927,3252489),(928,3350793),(930,3350797),(932,3350799),(934,3252501),(935,121502545141792),(937,3350811),(939,3350817),(941,3219749),(942,3252517),(945,3252519),(947,3350823),(948,1769972931565568044),(949,163425616602537183589726994436),(950,1783483730447679532),(951,14352044320389790793794),(952,1819512527466643500),(953,1842030525603495980),(954,33853833920188962826453008),(957,3350833),(958,14499618272979467206722),(959,14794766178158820032578),(960,262474119626695511910847709250),(962,37480611392548597236351004),(963,3350845),(966,2353021988747794063949504964796454),(968,3252549),(969,2150183035919168982243682177048642),(970,3318085),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,1031445275242807497),(978,14610298737421724516418),(979,15053034108739421585474),(980,3984965149812410720297),(981,59380540940324),(985,14757962780698666025018),(987,711157258714089448729118553979176415327890869159911981060),(989,80273342496875),(990,15053110685878018850874),(991,80273342496808),(992,1026900988382969956),(993,900800198816596040),(994,954843394345042004),(1000,1134987379439861884),(1003,1143994578694602878),(1004,80273342496880),(1005,963850593599782998),(1006,80273342496822),(1007,1035908187637710950),(1008,1008886589873487968),(1010,657604719426961424),(1014,68726255427661),(1015,309519165997544756919897989124),(1023,572025878461669447),(1027,1108003716974059561),(1032,1139534415078768836),(1033,80273342496820),(1041,2515281263158786803703400460992540),(1045,572025878662783005),(1047,382843355748802580),(1049,307042076661112988414421516332),(1051,3984965149814021595204),(1052,1144032512986611838),(1054,3984965149811403989012),(1055,563007134804648013),(1057,807167736690847856388574085126),(1059,77380661434351023514378446),(1061,563012082607079492),(1063,563007134804615245),(1065,68725181653069),(1067,563007134804353069),(1068,1035951066980327520),(1070,53332153114679),(1071,32989040254996),(1073,126459138875433),(1075,454893802491289620),(1080,567040920524460993512635007036),(1088,68725584339004),(1094,4549522180959663716974581976554782967875518470),(1102,4280099539246220197965),(1106,83016819294246),(1107,3837377668281373466665),(1115,727940178934492589958258294790),(1119,1148557009039925461),(1120,76472860084835697019748486),(1122,19275956037725488262696618093675855876),(1124,19275956037725488262696618095085256710),(1126,4612194980714644938793),(1127,1144037465621381325),(1128,47832917008434),(1129,609136020754357694537387278470),(1130,563017031214735420),(1131,117571947095157761389420610),(1132,9408893443614701092999),(1133,77380587633871627382128813),(1135,77380587633871626778149068),(1136,1139531666433941652),(1137,69824827285557),(1139,123314344747336099095494722),(1146,3837242545447534395399),(1155,123151678365736),(1163,626471413061253009550160543838),(1176,563013732343971899),(1186,495455339820154960),(1188,1153025970829262897),(1190,9500875786090858470990399611101419866932400668676),(1194,463922444504809545),(1195,463924093772251215),(1196,15435898934),(1197,69827377741886),(1198,69827377741879),(1199,51682885672982),(1200,6383316631413488566420),(1201,4612208495363965493316),(1202,1148546560659128482),(1203,69825297276990),(1204,1148541614803255456),(1205,3837386676579804168214),(1206,463922444504735766),(1207,69827377766455),(1208,1153061708313116883),(1209,66498963579883003948712076),(1210,67624126308374),(1211,69825297047574),(1212,51682885394454),(1213,34088551882774),(1214,47832917008437),(1215,9445881522748330311893),(1216,50583374045204),(1217,1148539965200285846),(1218,69827377725500),(1219,5839020087),(1220,3837386693623106936873),(1221,9445872512251077689564),(1222,495453140528439366),(1223,1148557009576755388),(1224,9408979022453115945148),(1225,1148541614937571488),(1226,508967237945262128),(1227,4169450606598088532013),(1228,74357498236005668642955430),(1229,1040449725517078678),(1230,69827377872990),(1231,30240126828564),(1232,572017632124526614),(1233,7933005284632488460420),(1234,9003024534998502449353),(1235,9445881522748867313852),(1236,8228180212511533465736),(1237,9408852905719019782279),(1238,30240126607365),(1239,990909029768831124),(1240,262470492037476332793191841836),(1241,1031441426146295955),(1242,1031445275377049801),(1243,140752589668560),(1244,554003234286264358),(1245,5192923329947815094563755007525026),(1246,81919253839900),(1247,15436677225),(1248,74356870952089780981727264),(1249,11074117764),(1250,10805313588),(1251,116559037857876),(1252,117658549485654),(1253,55529833930793),(1254,1153060607593250925),(1255,1013396237888684168),(1256,69825297342526),(1257,463926291520200745),(1258,1153045210403151953),(1259,572019281996005438),(1260,64078972100322948356833412),(1261,423386197419933718),(1262,633901768398830479986183807017),(1263,572008835561480214),(1264,1040445326731427912),(1265,71637267518359673010102420),(1266,563012082607030332),(1267,959379434061930644),(1268,905311496099233937),(1269,1099004217455689861),(1270,936835043887792261),(1271,522463190534496276),(1272,887266306565939270),(1273,9445881522749001547998),(1274,262468981064678267941168398340),(1275,722988418703555085364703068164),(1276,623995532908949338447685451972),(1277,522450545815232548),(1278,2150183033198643116711202311913476),(1279,309520072839564499570345345060),(1280,572010484829143110),(1281,76473561146694288360972484),(1282,34088551882790),(1283,633901773084911518938060529812),(1284,4686022496006487916625),(1285,3837377660034230853670),(1286,4169419053361002782758),(1287,572025879938302044),(1288,42041825443638678169279933591151755396),(1289,436895898602479645),(1290,3726683695789549985833),(1291,125352715067446),(1292,508960090515308561),(1293,454914145604223049),(1294,4280059002999135305748),(1295,1026930671908069428),(1296,1026930671908069430),(1297,4612235521359776161861),(1298,4169401049959085973512),(1299,436899746289025041),(1300,554006529867948052),(1301,2150190453584585897409895756611588),(1302,4169432588350818664516),(1303,4612208495363965493268),(1304,4538421519069932724292),(1305,32988906012692),(1306,4612208489316181639228),(1307,4169419070955336572998),(1308,382843355278901268),(1309,900799097895395409),(1310,66497856775238581375606917),(1311,69825297104947),(1312,4280081520999218651204),(1313,436900846605959197),(1314,122602056810528),(1315,995403827329540178),(1316,9445881522749001547966),(1317,702614874425565238),(1318,30240126844950),(1319,391851654179504150),(1320,47833453846550),(1321,4612235521361185644636),(1322,563017031214735452),(1323,563013731270230067),(1324,4612208482717434028061),(1325,1031445275242299525),(1326,9003002017000365522965),(1327,1144031959606616104),(1328,463926292795432998),(1329,139102651064477),(1330,4280027464057848479773),(1331,562996686222671901),(1332,31435871794148946349441060),(1333,20771540473460427820853842794208632860),(1334,53332622934045),(1335,1108007568553975958),(1336,4612235521361185251373),(1337,572024230469419055),(1338,9003056068993060806820),(1339,120960573808661),(1340,8302025743298712887456),(1341,1098996520874180756),(1342,4280131071041755045924),(1343,117107988676648),(1344,9076797998844384821300),(1345,572024230469492830),(1346,562996688168853533),(1347,8486529205135641968776),(1348,463926290647785513),(1349,119989097627488584571437060),(1350,9076811512392852299974),(1351,1108009218089869510),(1352,9003074083391569952837),(1353,454910297112084500),(1354,495453140528439334),(1355,572025877857476637),(1356,77380587570812985120686244),(1357,314470321470415540720478142508),(1358,3837386689776091471910),(1359,980486596373007170792585642030),(1360,69827377684535),(1361,554003234286264390),(1362,9445746396615486808224),(1363,9445872500153832251552),(1364,123314935128719799530176562),(1365,1035937871297044532),(1366,9076870067985173766183),(1367,9076838540034976899143),(1368,37783212016546201601605668),(1369,117111142907997),(1370,4169432575156343152648),(1371,119989355976491107170304004),(1372,3837386685925653004295),(1373,936859236700323909),(1374,69827377684542),(1375,1148557009174192318),(1376,16913170549),(1377,283148828649031044570163163281741008912516),(1378,1035944471051493460),(1379,463918595878494230),(1380,609136323133309965396133789758),(1381,562996688168656916),(1382,122604070346814),(1383,572025879736934494),(1384,69824827531286),(1386,8781690634858913120422),(1387,247610980104290664207699984388),(1388,1013430327111630998),(1389,1148541614467629206),(1390,3837283095438514528273),(1391,508966136420106257),(1392,15301681193),(1393,1143993478645424169),(1394,7516905495),(1395,109407715909714),(1396,8560329696077853819015),(1397,1148541614467727510),(1398,4685941420766358315049),(1399,56631627399206),(1400,626471412470813050467133530206),(1401,954842291477291049),(1402,1026899886588960809),(1403,9445872500154369015956),(1404,1139539361270186146),(1405,9076838540037124833391),(1406,9002970490149545255045),(1407,14942340133497879494722),(1408,13422633001),(1409,126452360929332),(1410,15301681204),(1411,15302459497),(1412,1867893),(1413,5192923331761572835450359744471250),(1414,454896551270432809),(1415,9003002017000365129797),(1416,14315051745353585434628),(1417,4612172464368527310884),(1418,4169432588350818648072),(1419,508960089911697440),(1420,9445881522749001416894),(1421,1053944579265675409),(1422,69822679760918),(1423,69825498669118),(1424,123314603042287727034376258),(1425,4169459613798752714829),(1426,1130538760830238870),(1427,9408979023553500029150),(1428,53332421550112),(1429,53332421115933),(1430,62129588469808),(1431,463901001544704022),(1432,102266460094480),(1433,88514310144016),(1434,247610980067397176060280905734),(1435,1153060606586691772),(1436,522468140417458196),(1437,34088551628819),(1438,36876517633819180668592178),(1439,140204712829085),(1440,1010193228122421060965390368800),(1441,522470889196527684),(1442,572010485097168925),(1443,572010485097603104),(1444,5963285945831363328468749115490310),(1445,9445881522747390746814),(1447,633901773896676366566664143020),(1448,45633893752854),(1449,617050326775963684),(1450,887303695062114436),(1451,3837386691973973729321),(1452,69826371133495),(1453,7674777890300112208007),(1454,7933032307332180639879),(1455,77380587633871627382005948),(1456,1148536116574019785),(1457,1139527817807634633),(1458,42041784819391696973237511897744130128),(1459,69822679752751),(1460,1108007568553951255),(1461,247725470047715335),(1462,1144034165945630846),(1463,62871559003799854209179781),(1464,1148557009710989502),(1465,1067415241476603984),(1466,4746623650774252489188737853563013),(1467,8523595835),(1468,8523620411),(1469,62129588469840),(1470,454892702778294292),(1471,4685981960860727042128),(1472,33539064520742),(1473,981901280825409620),(1474,138546250604604),(1475,572025879736918076),(1476,14314948152665208881180),(1477,309520072655024972648218460188),(1478,53331683303456),(1479,17614096554156082120650568836170743836),(1480,73752592523266985237602357),(1481,1153024870512328767),(1482,4058752127208975425609),(1483,68727262240860),(1484,4501528025423478743095),(1485,30239724191766),(1486,563013731270230075),(1487,563013731270221853),(1488,9408965508355497582782),(1489,4169432591651031081001),(1490,69827176046639),(1491,8560329692229227577479),(1492,69825296998447),(1493,1148557009576886460),(1494,307042983687519092713074475052),(1495,35062833733974056664997893),(1496,1040453574143418569),(1497,40545916528959928319303275651009159238),(1498,25390246441303524251942918),(1499,522476387627212836),(1500,4501528025423478759483),(1501,247725470584791078),(1502,48851481854698355088701521834906279942),(1503,1026940575633997924),(1504,563013731270139949),(1505,1148557009039884445),(1506,121502545084448),(1507,468430992672219143),(1508,468430992873758767),(1509,4280131071041889673252),(1510,4169432590550513066057),(1511,3837386691975651647561),(1512,3837386691975785865248),(1513,11953868506667541897220),(1514,105007051849766),(1515,4280131071041889673284),(1517,4280113054993441464356),(1518,8523702366),(1519,69826371149918),(1520,141295700902000),(1521,69825297080375),(1522,9076870067985376272585),(1523,9003002018100078477460),(1524,9445872513900345000045),(1525,37783211976012153473048612),(1526,4685909891720273322016),(1527,4612235521360849674285),(1528,9408839397120100843670),(1529,579423948506633073266741813300),(1530,4612172464368527114300),(1531,3837359659931050491912),(1532,220702222412103702),(1533,36876517584275186922176533),(1534,468396903785209861),(1535,11419275129165534473241578837830406115883382521860),(1536,1040449725718405270),(1537,69827377766462),(1538,743151116342337544),(1539,118210788319255),(1540,69826370846779),(1541,623995532539951397781544075412),(1542,8154420226473410658320),(1543,579421832775745762476176982148),(1544,47832447107091),(1545,2271899778577775274351287710793772),(1546,15053047628335000698926),(1547,12064648055249806393410),(1548,2150187984959095415146879673450502),(1549,8275537592843072004576358370549826),(1550,981902380337037398),(1551,9408947493957323702462),(1552,7859249836836194402440),(1553,522468140417458244),(1554,463926292258414633),(1555,649855940319078408425519405348397537324635987579183890438),(1556,563003286043754525),(1557,122408425186410819356295234),(1558,119688342092277903713206338),(1559,7423673909982550660257605573017646),(1560,4612194982366664065072),(1561,1008921229187940551),(1562,8302016732800856170608),(1563,1134960438653132854),(1564,37783101295547713162223684),(1565,119860593524848),(1566,563013732344234075),(1567,70126110207819738898301060),(1568,9076843046387410583686),(1569,8560293666731079549064),(1570,1044949476249747589),(1571,70126110207823587592184006),(1572,3837251556495415623697),(1573,77380661420849021262217422),(1574,649855939588238367722630427534622787267645688717579976710),(1575,7674750867053080666247),(1576,8523395679379461947524),(1577,69826371084375),(1578,66498484090639526938181777),(1579,906210194015744717419274641447),(1580,13503584176538181550119),(1581,1153061706366836926),(1582,53331616145440),(1583,12027664488512367419431),(1584,277331515718200808123054522372),(1585,64987548235618360952504452),(1586,19949194611137382822494212),(1587,463901001544548359),(1588,468430992672694351),(1589,140202431144134),(1590,1076486768202145926),(1591,119859250946199),(1592,53332488675360),(1593,4219246337850592347589356209447044),(1594,9445746397715132653728),(1595,15301681192),(1596,83019436843090),(1597,1148557009711120574),(1598,508960090515644448),(1599,8117414157133615825029),(1600,4169450606599229276177),(1601,7785431311700773118084),(1602,508960090381090833),(1603,15089819494550180372486),(1604,1134976931394469928),(1605,468430991934283783),(1606,51682885673015),(1607,10773348927599706152964),(1608,831924723608170158329017245737),(1609,572019282331623472),(1610,172882219891445379294602827415091591757868),(1611,69825297104955),(1612,572019281593180192),(1613,572019281593180189),(1614,53332488675408),(1615,7047028776),(1616,508960090515800137),(1617,86321663098920),(1618,53332153073696),(1619,1108003720128938134),(1620,88521222455312),(1621,1108007568822427783),(1622,572019281391935567),(1623,954849442665644116),(1624,9003042553245503996105),(1625,436899746758762513),(1626,454914145604149268),(1627,4280153591239049781284),(1628,69827377872958),(1629,563003284634443793),(1630,127008023060627),(1631,1148536116775346377),(1632,122060220784775),(1633,1098999269653364869),(1634,47834460635158),(1635,1153045214430617760),(1636,1031441426750709908),(1637,4501528025423478710325),(1638,139652338819167),(1639,53332488675357),(1640,68725987008541),(1641,62128917299217),(1642,2576128490155799620174094440783916),(1643,9003074085041039229100),(1644,8634089656273023344775),(1645,423386197889835030),(1646,139103322226908),(1647,1393962651979177473847603705964290427169423366),(1648,995412629462950000),(1649,4612235521359775965229),(1650,9335178530960543547549),(1651,69825498636355),(1652,53332622778385),(1653,4280086022948169146423),(1654,1008928926910300366),(1655,544759511306622050728527675525),(1656,8523538487),(1657,4612208486565254938669),(1658,8302025743298712903840),(1659,9445881514501254799550),(1660,16040902799),(1661,391858251249369095),(1662,4612208465124576698388),(1663,12027736547755672788998),(1664,567040920708928434249730523196),(1665,1040449725517054102),(1666,1153060608667254941),(1667,468430992672546863),(1668,9445696852070775922783),(1669,85771571437601),(1670,53332622876701),(1671,9445872513900345000093),(1672,1148557008570122397),(1673,1139534415078768788),(1674,9445746397715132317841),(1675,1108003719927685270),(1676,69825498677277),(1677,1098995421161300116),(1678,1148544913002610895),(1679,1013427027905642644),(1680,1108007568553951367),(1681,130307430326444),(1682,69825498619933),(1683,109957673000977),(1684,309522188570411273565680205885),(1685,4685981958661636603942),(1686,1652879341253935148),(1687,1153045214429700177),(1688,562982942461566996),(1689,671100120179580978),(1690,1139528917520589001),(1691,633901773896676366565523292332),(1692,563003286044188752),(1693,215421516141055859897210675204),(1694,1031442526463664276),(1695,9335178535359059173437),(1696,508963937866604583),(1697,4021858626415561875526),(1698,9261373532570748764310),(1699,572025879535558743),(1700,7383106617615547026714953641328684),(1701,495452590436589606),(1702,287220829678269266493870317609),(1703,631425892711165841502454333512),(1704,3579091739247060246597),(1705,4612194980716322660393),(1706,73753035317191154398240964),(1707,1153060607592603709),(1708,20605326119329653072614739004164243522),(1709,633901773712100817444185284756),(1710,14462706763836066160646),(1711,122060220211335),(1713,1293597046759004971236982133828322460260745252),(1714,172881056005563541084963187352185109266436),(1715,20605184100368234344513846969725632540),(1716,9445881507354093740192),(1717,1040455223679312073),(1718,572017629976780822),(1719,252563344724350999821138575364),(1720,2576128491667288936085707345477676),(1721,454907547729051716),(1722,8634089656273022886021),(1723,77380587633871626241147053),(1724,53332622811168),(1725,17614238560735380151456110419145769004),(1726,12876304794493026664514),(1727,1144037465621504206),(1728,1144037465621504199),(1729,262463237744553761983627837444),(1731,51682885648391),(1732,1026938368556441637),(1733,2150158272886700134584118252052486),(1734,21763099804354644795244548),(1735,19275834343267866352692088810019897350),(1736,4169459613798484222000),(1737,4460317839036154660388270801052775187088883762),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1740,3837359664329499680836),(1741,9445588753034396278929),(1742,4058752127205888040982),(1743,572013781216305199),(1744,4280099517803394310164),(1745,140752589652176),(1746,8744747577974843482260),(1747,999917325514866823),(1748,2150173130585465956269840052797468),(1749,549710364806472495737670254724),(1750,579412159819473169523215024261),(1751,1153051809486839968),(1752,9371513506773202255892),(1753,9371509003175722450964),(1754,21104029996757394931255398484823957557),(1755,4686022496006420889679),(1756,32644723754748930249170997),(1757,2028486098790218399601680219283477),(1758,19949194611138482535448580),(1759,1159778963275878535142117317764359790344159238),(1760,119687567288493311217205314),(1761,13503521126143398363185),(1762,17614096571487847391846150224063021060),(1763,120960574890117),(1764,8117526773515532419205),(1765,51682885550135),(1766,4612208489316181753876),(1767,37783101295547713161920529),(1768,572025878663061566),(1769,144294679154210597108698960016868626284550),(1770,122604070346807),(1771,60482389106810409663770859335569694761),(1772,4501528025423814213651),(1773,3837377660034230853640),(1774,9076870068535266394247),(1775,60150036978055297937506438),(1776,2150187984958800258232302042628102),(1777,463904850171043881),(1778,3837386668332997222408),(1779,53332488618001),(1780,436895898468065297),(1781,69825498677328),(1782,51682885673012),(1783,20771479616327491572077834781940203566),(1784,109408320004134),(1785,69822679662614),(1786,9039976579837755703462),(1787,572013781216305193),(1788,572008833883758630),(1789,144296839210555928168030771995941166981159),(1790,1139534415213011140),(1791,47832447229990),(1792,1139534415213011077),(1793,3394583752918373408805),(1794,2150158273491163044391430826016772),(1795,4280113054993776877613),(1796,1044949476249747601),(1797,1472713363241877508),(1798,31435871794169839217975337),(1799,3837161484502867968005),(1800,4280086022948169146418),(1801,563013732344225877),(1802,743157714217508914),(1803,18777597050402363529304283675741339692),(1804,4612194981816908029993),(1805,572025879938302012),(1806,33249297426094274868748325),(1807,4685981954812607651913),(1808,309522188201359284755134529580),(1809,2292182188181463838263381710028846),(1810,117107921231941),(1811,1035941177416278159),(1812,9003074083391570214949),(1813,563003286044237904),(1814,563013729055580196),(1815,572024229798355023),(1816,2150165700526935801809428260470790),(1817,1643872141999194156),(1818,35062686146509021791985669),(1819,463926292795170823),(1820,572025879535263803),(1821,36875705900513246224834593),(1822,17613609726801645310645872814238875652),(1823,468400752277233669),(1824,508966138500735047),(1825,3800452665381587591190),(1826,563013732344258651),(1827,563013732343963701),(1828,119688342123810798424244268),(1829,508967238012370989),(1830,8275502925988131246486228056948781),(1831,4501284810151336255514),(1832,1010191111911886874112713859138),(1833,14610298719827592028177),(1834,1328620168083259436),(1835,37783433390990833404936269),(1836,468426593351049284),(1837,262474118076930293647676858374),(1838,1134976932871233628),(1839,990909025943101573),(1840,139104060448925),(1841,238717721305751572),(1842,3837197511650619736100),(1843,122106009309105170355470386),(1844,139100904931356),(1847,14610330271413866733609),(1848,7383104138712711135507270292807700),(1849,13429788191944442880044),(1850,119688268305299409180672066),(1853,1182079708474612026951274028812962803644645380),(1854,69825297096763),(1855,168797668231353642107220548741203415629852),(1856,144297004998900219733260746104014727331844),(1857,3278351118597758155380098846740212285612015620),(1858,4612208495363965280285),(1861,31435539509557940829028378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518309,get4 s2518309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281405cc1ed0725 0x7dc0e8876c8177 0x59e1268252817f 0x11d423b83d315ad) (w 0x12e415a87bc82eb 0x3ec0da899e82f3 0xf3415c80ba8433 0x11c425c84fd0f7a)) (q (w 0x7ea05dc0f90f72 0x140e88a050482 0xe1c19383b30d96 0x114c0d880bb08e6) (w 0x7f205dc35504f2 0xb642398221070e 0x2ec14982b502f2 0x2ee07c827908a6))) (q (q (w 0x39d43618e5108e5 0x181c6dd867f0176 0xd543c1845304f2 0x8ae1ea86f08177) (w 0x19fa121c2410ed9 0x562159c2a30572 0x9fc5c082a3056e 0x7646c680b31ca6)) (q (w 0xeac1eb8d6f129a 0x24c397847115ae 0xe1e33b86e682b3 0x323404c43ad8546) (w 0x24bc68889468133 0x11ca1edc94b1042 0x384414a44b99aa2 0x1e4c6e9827d0d9a)))) (q (q (q (w 0x9e445a44bb88a6 0x12ec23b44c18c0e 0x136c27388e7190e 0x130425c835508a6) (w 0x125402980930d46 0x12e2260c45312be 0x125435184c109d2 0x2cd470744b988a6)) (q (w 0x39ec00444c195ae 0xb6415a86070cfe 0x1e5c3ca81b10f0e 0x9f419b8295052e) (w 0x22d462642b58006 0xa5c0fc827b047e 0x13040da82191cc6 0x11c415a8ad7166a))) (q (q (w 0x14c50980930d46 0x12e44af8453092a 0x78a15ac4e709b6 0xa3409b81f71d16) (w 0xae40c042d984f6 0xb6433f87bd0576 0xa341018d9285b3 0x36340fd81fd03c6)) (q (w 0x2c16c816f030e 0x1cb43b0872f0ea2 0x2408d8093019e 0x1cd44ab83fd07fe) (w 0x24c24a8053019e 0xa347298e8285b3 0x1cb43b0872f04f6 0x61c05544c18126))))) (q (q (q (q (w 0x80410181811ce6 0x19fc3de82bb0572 0x1cbc3bc87cb0982 0x24c06787350012) (w 0x5e415c8d4c8157 0x2ac13c867f0f7a 0xff41ff82d90012 0xf6c473895707ea)) (q (w 0x33c07d8c870e6a 0x136426d82b508ee 0x14c50980930d46 0x12e44af8453092a) (w 0x2b5c1e5856a8157 0x11d423980cf01f6 0x14c04986a30156 0x12e44af8453092a))) (q (q (w 0x183a055caed0132 0x3ec64383f50796 0x11d42398b970ad6 0x14c25c80ab09d2) (w 0x114c351895f092a 0x37b404c8aed0126 0x33fc6a08e708157 0x3a043cf87cb1416)) (q (w 0x1cdc39a81350ee2 0xcac114827d04f6 0xa4427384e90666 0x11d423b883d052e) (w 0x1a8c0db8bb70126 0x363408d88b682f3 0x8a4313866704da 0x229c1fa83fd06aa)))) (q (q (q (w 0x11c447387a91312 0x1d8464387cb09ce 0x3ec07980930e5a 0x12544af805302f2) (w 0x6dc3518bb708a6 0xad6572895e8303 0x33fc6c681f50f55 0x286c15a856b086a)) (q (w 0x3cc07d81b70302 0x5e464387cb0f3e 0x14c04980990156 0x6064af8453092a) (w 0x4d41d982cb1101 0x15ac31083f519fe 0x13a43f68b131436 0x321c079879f0302))) (q (q (w 0x1254029817901f6 0x1a8c0db895f176e 0x2ac04c809308a6 0x2ae5e188a28133) (w 0x12ea04cc0991bd9 0xd746e9417986ba 0x4646434181864e 0xc9c0c083b30932)) (q (w 0x151c2a080f308a6 0x126402688f483eb 0xecc64382b58232 0xae622985470a82) (w 0x1240fc42bb8662 0xee01d89c285b3 0x46424c43db8b62 0x9f44fe873702f2)))))) (q (q (q (q (q (w 0x114c1488295036a 0x1acc37d43f58766 0x19fa1ffc6cf1162 0x92c00481f70512) (w 0x20cc13286630c76 0xb2416787730f66 0xfd41d988230efe 0xf4c229854715fe)) (q (w 0x12e6393892a87eb 0x11d423b84bd07e9 0xfd645a809308a6 0x203c1ff8517115d) (w 0x145c2bf43ff9cd2 0xffc49588290332 0x12e639184b887ff 0xfd407c88bb07fe))) (q (q (w 0x26435185370a56 0xb3c14843f59172 0x15241fa43ff8362 0x9f439b43f58132) (w 0x20f414b83330f4e 0x151c0db847508ee 0xaea25dc09308a6 0x24c35184bb176e)) (q (w 0xaee22981b7056a 0x2f6c25a8dc109f9 0x1cbc3dc82bb08e6 0x3e407d80f3190e) (w 0x6dc5db82b50976 0x24c22986a307ea 0x45439442bb8132 0x13f433287b50932)))) (q (q (q (w 0x45406d43f587a6 0x10042e180088983 0x2c41d981d10cfe 0x1cdc6b280050f66) (w 0x1304005873502ea 0x181c10c82c90296 0x9e414a84bd19f6 0x1a8c23a847707a6)) (q (w 0x2e4cf81b108a6 0x1cbc0bc81150931 0x14cc29a8dc113fa 0x12f41e9800b07ea) (w 0x181c10c847508ee 0x114c13c8cfb0d46 0x2c60ec8d6e8017 0x151c0fa8499054e))) (q (q (w 0x3cc13c84530236 0x114c13c860702f3 0x2ec05843f58126 0x114c08d8499054e) (w 0x3cc3978c8704f2 0x7643848aa88163 0x2c205dc2a7054a 0xfd423983af0a92)) (q (w 0x321c3dc80f90d46 0x33ec10c80990016 0x24c15d845304f2 0x13f2005c0990a6e) (w 0x11ca058cbdb096a 0x6dc22980b107ea 0x24c64387b901f2 0x3704473889c8163))))) (q (q (q (q (w 0x321c39780b10a66 0x2c0db899f01e6 0x9e410c860719f6 0x24c22986a30576) (w 0x151c1d9400b8132 0x9f439b88b50163 0x7b41c842bb8126 0x1e5c0d083370b86)) (q (w 0x12642a38e04875f 0xaec30382950f6e 0x11d427984e9150a 0x114c0498477097a) (w 0x98c21d42bb8d46 0x74c1c881fb04ca 0x26c41ae806b0f5e 0x2e120e9c9fd0efa))) (q (q (w 0x39bc6a443f58db6 0xcdc3ca87910f92 0x124028839103f6 0x74c1fd83f70932) (w 0x19dc13d828907ea 0xfd615a81b10126 0x170c19b87950011 0x100402480510722)) (q (w 0x74c33f849907ee 0xa5416586e10f6e 0xad40d883f50c0e 0x13cc2748a850576) (w 0x24c23b84bd08ea 0x309a0e9c6a308a6 0xb4411f88b5189a 0x7e40fe867b04f6)))) (q (q (q (w 0x6d401382970522 0x12f427981d30002 0x24c351847508ee 0xf5415c41d388a6) (w 0x19dc23886ef0c02 0xaee049828d0516 0xfd627980930571 0xa2c15d8473170a)) (q (w 0x114c36d86a3051a 0x24c0fa428d83a6 0x1bc215dc4530c0e 0x5c405e443b851e) (w 0x7dc03884990492 0x4d474088b706ce 0xa4c16582d10ee2 0x1ca439d87350876))) (q (q (w 0xf5c049872d0ec2 0xcdc1d583cb07aa 0x321c3cb879f0576 0x181c07980fb0126) (w 0x11c43518453051a 0x7d44fe42bb83a6 0x189437841f581f6 0x1f2433f86c51cde)) (q (w 0x1e3c3ca87910346 0xe440fd85c3066e 0x100424c804900a2 0x24c0fa83fb07ee) (w 0x6c4238860701f6 0x8ac22982b5051e 0xaec15a828f1102 0x1a8c229828d08e2))))))) (q (q (q (q (q (q (w 0x68e04c800b03a6 0x2c60498c870161 0x7d61ae806b071d 0x98c120818b02fd) (w 0x19fc36289b1026e 0xd8c02781fb033e 0x46424c804d00aa 0x24c1d987570ea6)) (q (w 0x181c0498e750c0e 0x12d427486a308a6 0x6c4058854709e6 0x11cc25a84f307ea) (w 0x3cc14686070346 0x2a1404c86a303a6 0x12ea027c4530016 0x20fc5db82b50572))) (q (q (w 0x114c351804f036e 0x13e00580990126 0xfdc2008737075d 0x19fc24c8e05022a) (w 0x13a427986e10f6e 0x11dc4cf84bd052a 0x181c10c8a8508ea 0x114c13c8cfb0d46)) (q (w 0x4de0ec85c28163 0x181c0d1c5471ce9 0x2c4079872f0d46 0x24c229827919f6) (w 0x5e423941d38432 0x26404980b103a6 0x1a8c30382190016 0x13c229827919f6)))) (q (q (q (w 0x282c1208a048163 0xb4439a877103a2 0x267c14980f30596 0x181c67d80b1036e) (w 0x2c02782790432 0x2e04984530d46 0x44c06d404f9112 0x18dc73340b18262)) (q (w 0x1e543af41318e0a 0x1441c889f7066e 0xfec1fb84990092 0x14424c41798002) (w 0x1d7c1ae806b13ee 0x40bc87a113fa 0x12641b182fc82f3 0xad40fa8119191e))) (q (q (w 0x1e6407880f71c62 0x1e843be88230ebe 0x365a0e9c47108a6 0x7d62a0854702f2) (w 0x2c2115c6930b51 0xd9a131c1f50502 0x1e64001832d1b7e 0x5e4411877d04c6)) (q (w 0x46c2a384991136 0x11d423b83d3097a 0x2cea001c4530d46 0x24c0014179822a) (w 0xac0c08d6e8007 0x160c21e8bf284c7 0x20340788181111e 0x337428985170a06))))) (q (q (q (q (w 0x2032146c0d91136 0x1bec27a82b985c6 0xa3423984d903a6 0x228c4e286b30d9e) (w 0x114c44a889b112e 0x14ac35184b90126 0x15042a385490006 0x2284229811b0932)) (q (w 0xa3602689f683a7 0xa3424c42bb83ae 0x1d6c396811d03ae 0xeae31681c6851b) (w 0x13a1d7c6111c51 0x3644b243f583a6 0x86e06c821a8877 0xb72050c0d90141))) (q (q (w 0x3644fc42dd81b2 0x12f606c8af88977 0x26ea009c0d90025 0x36458d44e381b2) (w 0x6606c801889eb 0x236200ec0d90039 0x3645ba44fd81b2 0x183e06c8c0e8b6f)) (q (w 0xafa09dc0d90275 0x36466c42bf81b2 0x192606c8d748c4b 0x39ba06cc0d91b59) (w 0xaec17e827f0eba 0x98c0c0879919f6 0x6060158453051a 0x3f2131c27f0565)))) (q (q (q (w 0x70a146cc1117fa 0x14dc04c41c3844e 0x5240a6817e8567 0x192c13286688293) (w 0x70c0fb42bb8cc2 0x227c13586668ccb 0x31640e882e90ee2 0x1f4c6088179070a)) (q (w 0x24c57f81f513fa 0x15042a385490056 0x46c24c80990016 0x602366c453009e) (w 0x151c0498a6b01e2 0xf2c08d84990a82 0x74c44d86cd07aa 0x13c23880990566))) (q (q (w 0x227c22986a30016 0x324433141818016 0xba436e87710576 0x1f4c06981790cfe) (w 0x1c163628b988d9b 0x8c71f8c910725 0x3f4366889e8e13 0x378438287710e12)) (q (w 0xa3462c81d703a2 0x1d340cf87d30f5a 0x13cc73a8aff0ede 0x151c0e9849909ee) (w 0x24c005811b0a92 0x60423984b50566 0x2643518453009e 0x206a0c0c00b1136)))))) (q (q (q (q (q (w 0x2a20e9c18f0332 0xf5c0b9817d02b2 0xaa456384990796 0x264229811b03ea) (w 0x2c0498bfd18ca 0x11cc0ec8c111572 0x2ae45fe8c6509ee 0x114c02781d91822)) (q (w 0x604049800b0d46 0xacc1fa800b1136 0x199a0acc00b0132 0x13a44c0417d9cde) (w 0x7d600988128303 0x22544e289931145 0x114c0c0847509b2 0x264295800b0d46))) (q (q (w 0x14dc001418182b2 0x2c04c8181009e 0xe04c854902b2 0x56604981191b79) (w 0x52424c824105f9 0x1cbc04d8e370232 0x26e3d289b10f36 0x164c15a876b0cfd)) (q (w 0x52625f8e450b32 0x6cc2cc809b0de1 0x2e7c3d2872f056a 0x24c00581490a8e) (w 0x20fc07b80f10132 0x114c23980031436 0xb5a04dc6a3173e 0x29a44d841499c0e)))) (q (q (q (w 0x37ec53441819bf6 0xfec0c08de0851b 0x188415a8dbd0932 0x1bac37886c50b32) (w 0x24c00580991102 0x11cc1998a1b107e 0x60600186a308a6 0x162433f86c50291)) (q (w 0x3f400380d31bc2 0x5643a687870932 0xf5e04987a50766 0xad433f80d318c9) (w 0x12fc72285990b26 0x151c1eb43f58126 0x264005818107ea 0xccc50d883f0136))) (q (q (w 0xc351845308e6 0x91c0bf409b9302 0x6065fc81f70492 0x62c0c082711691) (w 0x162445b8de100de 0x34c068867f0dc6 0x1dec24c80fd000e 0x5643a687630eae)) (q (w 0x12d404987a50766 0x151c30986210dba 0x22dc57f876482b3 0x8c0148e350b12) (w 0x114c5fa81590002 0x13cc04c80930d46 0x2c00184e909ee 0x5fa0acc09b08e2))))) (q (q (q (q (w 0x5fa04ec18b013a 0x1bc0fd80af016e 0xabc5de809d15ba 0x1e1c3ab82d70406) (w 0x22346f087490ece 0x33c068849907f6 0x12d40498453000e 0x162433d84f30132)) (q (w 0x1b942d081b30b36 0x26c27484f708e2 0x27600186a30016 0x1dba057c04903f5) (w 0x27407e874b0a8e 0x1a8c0ac86e5175e 0x13cc04c84b50126 0x26c005800309ee))) (q (q (w 0x92c1238cb8813b 0x2de3608ba503ee 0x19fc141828d0ee1 0x16242ce86dd0c42) (w 0x36c0b580bc82b3 0x18ec1288677086e 0x7ec54a86e900e2 0x80c5e481d50292)) (q (w 0x24c205ec589000e 0x2f44d886c51772 0x5640d98599010e 0x1eb424c8de10b12) (w 0x44c39f87870e8a 0x1e941d987a10ede 0x21e00384b50126 0x2e2205ec6dd1679)))) (q (q (q (w 0x151c04340db8e66 0xcac19984f30132 0x13dc229809d08ee 0x1a8c005809b09d2) (w 0x10e415d40878006 0x166424c82fd1172 0x1eb471b82b50232 0x1dbc3cd872f0fa6)) (q (w 0x24c22987a50f42 0x151c001832b0666 0x13cc04c84b5010e 0x13a4229809d08ee) (w 0x562043c6a30136 0x52424c86e90b32 0x162433f828301ae 0x370c71c87708293))) (q (q (w 0x1c40fb826d10ae 0x165c05b88b703c6 0x35c05e867f0dd2 0x1c0a48de10932) (w 0x24c3d087d30d82 0x1ba4158828480e3 0xad42cb85990cfe 0x1d043c380710e6e)) (q (w 0x15143608c1b0ece 0x11dc199832b010e 0x12d427b84f3013a 0x26435184530136) (w 0x22d400180930016 0x21e2a08de080e3 0x24c0038c1103b2 0xc0388a1b107e)))))))) (q (q (q (q (q (q (q (w 0x26e04c83fb08a6 0xaa40d9824303f5 0x75c15a804d04fe 0x3f4632874d19f6) (w 0xccc69d84990136 0x1a8c229847508e6 0xc03880930016 0x27617489b08137)) (q (w 0xcac04e81b317d5 0x7440ec83fb1bc2 0x45460881790932 0x24c3518453000e) (w 0x12d40018071107e 0x1cbc0d140b78132 0x24c22982b5017b 0xccc04d80b70132))) (q (q (w 0x19dc37441498006 0x26404980bc82b3 0xc199809b016e 0xfec177809c817b) (w 0x4740eb84990552 0x114c0a481b3017a 0xc038883f0126 0x2f604c809b096a)) (q (w 0x20fc049809d11a1 0x7442a3800300e2 0x188433d8c6517fa 0x2c2d0859f056a) (w 0x2dc04c84b50126 0x114c05e84770136 0x526351800300e2 0x3f424c88d70e95)))) (q (q (q (w 0x11dc0a480291a76 0x26c25a80b7017a 0x2c04c86a308a6 0xc038883f0126) (w 0x2de74080be8137 0x1cbc2c986210e0a 0x1cbc05b40bd8126 0xb5437740b78126)) (q (w 0x3a142ce80b70ce6 0x1e9205bc2b5017a 0x26441f85991c8a 0x3dc05b80930e5e) (w 0x286c2398acb01e2 0x114c351809b09ee 0x1bc205ec0710006 0xeb205fc6a309ee))) (q (q (w 0x5340a980a90482 0x2f41fb8403017e 0x24c397876d03a2 0x165c38281b30132) (w 0x3c407b80b70b32 0x114c2398a1b1596 0xc038809b09ee 0xe1c67d40a98d46)) (q (w 0x3dc05b85990152 0x2b2c50d847301e2 0x1a8c229809b09ee 0x2c44d800300e2) (w 0x7641fd808680e3 0x1c08a8c110932 0x1e92003c09308a6 0xcc404985470a82))))) (q (q (q (q (w 0x9042a0809c810f 0xaa40d983fb05fa 0x75c15a8e370932 0x21c3cd872f023a) (w 0xcc40498333000e 0x114c3518a1b08e6 0xe04c804f0006 0x2642958cdd1141)) (q (w 0xc26c82b3112a 0x18c2001c00b00e2 0x59437f83ef1b4a 0x4c00e87dc800f) (w 0x1c600e87d0809f 0x4c00e80190fbd 0xc005889a810f 0x2e39289268007))) (q (q (w 0x321c04cc27919f5 0x321c04c886c8137 0x21ac41f84750766 0xc3518453110a) (w 0x2a62a085470126 0x7d205bc6c501b5 0x170a05ec01d0032 0xe1433f800903ba)) (q (w 0x199c3318ad70dbe 0xc4431a82610c16 0xe5c16387350e36 0x1cd46c782cb0ee2) (w 0x21b413c809919e6 0x220c29b88790e4a 0x3e4079880b031e 0x11d4239802b10d6)))) (q (q (q (w 0x1a8c2298887110a 0x24c054852b0006 0x2fe07c81d28153 0x6c00880170fb9) (w 0x4c00e87be81ef 0x140c21e86250293 0x21cc66e8aa70b06 0x114c43c81991436)) (q (w 0x2a439185370006 0x145c4c741538a56 0x21ac07c880b05c6 0x21ec43c86b308ea) (w 0x14dc00186a308a6 0xc44380a902a6 0x26e229809a8153 0xa4a0a9c0890089))) (q (q (w 0x1dcc0d0417f8cee 0x4c00c80708303 0x62e2dc81e080e3 0x21aa0d1c17f0dd5) (w 0x18d438d42038006 0x90e64287e88483 0x217c17782d10139 0x2761d9809b12fa)) (q (w 0x21b2124c003120d 0x151c04e42518006 0x2a42798093096a 0x19fa04ec20304a2) (w 0x1cb43de87610316 0x11dc07d80f30136 0x126417782e907a6 0x46c4be8823054e)))))) (q (q (q (q (q (w 0x12d4001809d0a8e 0x26412485610152 0x944049827908a6 0x70204dc2030d46) (w 0x1ef43ac867f0b2e 0xb3c26087370e52 0x11dc01682c90296 0x3e427b899f052a)) (q (w 0x26413c80930136 0x1a8c229820304a2 0x26605484b50006 0xe0420884130e29) (w 0x292420b855a8137 0x3234128409d9632 0x6400f40998132 0x130a054c013003a))) (q (q (w 0x46c457414b8d86 0x92635989908317 0x13a0a4c0190291 0x4040b1404f8032) (w 0xa0e275882882c7 0x199a142cdb917e9 0x46c568428d8c76 0xad61968dc48567)) (q (w 0xe3a16bc63f0e1d 0xbf61ae84990092 0x1e92199c63f0cc5 0xf341c643ad8ec6) (w 0x80c4718098879b 0xe001887f04a2 0x2c5204cc2790c0d 0x172a101c0230056)))) (q (q (q (w 0x18dc55142518b0e 0x86e316821a87af 0x37021faca3114a5 0x157c2bd44038e5e) (w 0x1bdc1da83b907c2 0x2e94199443791be 0x12fe10f86628873 0x130631d81dd0b7d)) (q (w 0x722adc6191bdd 0x11ca2afc5050a2a 0x19cc6b145938d52 0x182e31a8b728b2f) (w 0x1b3632686b9164d 0x6236ec4c50a45 0x144c05e46e386de 0xb441746ef8a06))) (q (q (w 0x1c8620a83a08e13 0x1cce27984e11361 0x26c239dc8430ad5 0x1b8423a473d8376) (w 0xd8c1b08d968e7f 0x1d060ef8d8286c7 0xa5c0ba802d08ed 0x161c2e341758d62)) (q (w 0x1d1628f8a068e87 0x18ac19e822b0ded 0x894103422b8d66 0x208a3a4c2af0e8f) (w 0x6d46b247518856 0x1d562188adc8ea7 0x1d5e2c481b70b39 0x1c6414cc2990875))))) (q (q (q (q (w 0x1de6171898e8ed7 0x12f421d864f0e2d 0xb84171881f1012 0x1bc512477f8d9e) (w 0x1c5c20b8b188f07 0x314c1b147178d9e 0x2d3c27143639402 0x13d413982750da6)) (q (w 0x6ec72a47878622 0xc5415a478b83c2 0x1e5e1ff88c8856b 0x1e9e1488d571079) (w 0x71a3d5c6b11995 0x18f42cb47ad8462 0x2ddc38987110c7e 0x1ebe212856a8b2f))) (q (q (w 0x1acc2d483ab0b5d 0x18603085ca8757 0x22e23d8cae118ed 0xacc43647b38566) (w 0x21ca159c7b30be2 0xacc00147b39602 0x202c2f888248f6f 0x21f42f8893c8f73)) (q (w 0x221c2f889508f7b 0x20b42f888608fdb 0x4c18e83aa9047 0x1c5c2628019003a) (w 0xfac41182991632 0x1fb435c898f134e 0x173c3d886b30b1a 0x193e3278abe907f)))) (q (q (q (w 0x1fb44118299097a 0x1edc3de883f0f62 0x17c443547b78006 0x13ac667483f913e) (w 0x223642e88bc9087 0xc39182b30fd9 0x176444142b38f6e 0xacc00187b78bc2)) (q (w 0xb8421d864e8567 0x19cc541464f897a 0x4c00c87c2913b 0xcf450148d7803a) (w 0x23d62eb8bca91b3 0x15c2492c6551491 0x1b4c10d4427884e 0x18ac28f86f68437))) (q (q (w 0x25363a982929277 0x1bf24afc3e111bd 0x86e16e86fb0436 0x1bda16ec7171249) (w 0x1ac512492592be 0x259631c8e1692bf 0x28f24c0c1b10525 0x1ac0fd4989820a)) (q (w 0x26ee01e8b549323 0x2fc24e1c107195d 0x1af45f249f98aae 0x28c62f28bcc9407) (w 0x24ea507c69f141d 0xc644fa493b8d66 0x28f63558ce293eb 0x2b5a0dec6af0379))))))) (q (q (q (q (q (q (w 0x17846f24a53862a 0x29ae2f68e0c94d3 0x36f254ac0931b19 0x1aac5384aa38126) (w 0x2c622d80b094e3 0x1dfa554c6a71561 0x14f4669477f8e46 0x86e359821a9563)) (q (w 0x33ca51ac6a91469 0x1ac450e4ab98d56 0x36600880d8943b 0x27f252cc6ab14b1) (w 0xc5c6f04315862a 0xc6e18d879293fb 0x388a2adc6010ab5 0x180c4b247938c02))) (q (q (w 0x2afe34f86ea92cb 0x1832568c6ad0b3d 0x175c3ab460d8d5a 0x2b4e5db8d628eaf) (w 0x337a56bc9f517fd 0x17545ca4aed8d56 0x3660cb80d88bab 0xc6a52cc2d314b1)) (q (w 0x1a9404c431b8c0a 0x1d5e35787568133 0x2a4a56bc6a915ad 0x1b46cb4a938656) (w 0xb9c6f14af98856 0x1b4428184369637 0x2cf61f286f6966b 0x198a5a4c6930dfd)))) (q (q (q (w 0x2be41c74b4d8452 0x269a57cc5f3071a 0x1da46ae4b4f96be 0x2d7e696864a96ab) (w 0x31d25bac54f0c49 0x1b1c4d84b858aaa 0x2e5615a8af89713 0x203a5ccc637026d)) (q (w 0x20725d7c88901f2 0x7d25dcc89701f2 0x7d62a784fd003a 0x218c43d85d310f9) (w 0x21e42f8892690c7 0x221c2f08940977b 0x2c0464f87b29793 0x21b42f888b88f67))) (q (q (w 0x43c1a98cc49797 0x21442e98854979b 0x2f965e683a497b3 0x2fae43085e310a1) (w 0x2fc644f85d91131 0x30ea5f9c3371845 0x6dc3d34bf98a9e 0x2ffe62989b08f4f)) (q (w 0x237a0f1c04b03c5 0x1b4437b4c0f8da2 0xeac01f83ec9837 0x16342fb83410e3a) (w 0x141c28c8148984f 0x316628e8d04989b 0x1202632c64f131d 0x9cc2714c77807e))))) (q (q (q (q (w 0x236c4bf42738622 0x1f1246dc6b50d9e 0x4400b88090a3a 0x20f44994c858036) (w 0x11645904c8d913e 0x245a647c56b0e76 0x20f2648c6110cb6 0x6d445b4c9f8bd6)) (q (w 0x140c2898b82995f 0x16342fb871c998b 0x18ac1a385b09997 0x14640544cd98d6a) (w 0xb3c3b84cdf8a0e 0x28c43d24ce38592 0x33ce24b8ab708b2 0x368267dc27b0529))) (q (q (w 0x15424d4cff8d5e 0xe3a682c11d054e 0x10342e64d1186a6 0x34ee2f786609a5b) (w 0xf1c00c801d0639 0x229a6a4c34b068e 0x6c40024d4d864a 0x160498279036e)) (q (w 0x30a6a8c4690039 0x125a6abc03d006e 0x1d2c07f4d5d88b2 0x392207fc0930e52) (w 0x10ac33486670c3a 0x2ada30ec7a51cde 0xa4a08cc72f0232 0x358607f874b8052)))) (q (q (q (w 0x9da6b1c02301fd 0x744502427788b6 0x26c26b7c2f11acb 0x4243f04d7589de) (w 0x9b46244d838206 0x116455b861c9893 0x25f445e4d85892e 0x1afc53980049b1b)) (q (w 0x14ac37d81b504ee 0x337416382c90f7e 0x7c4cf885f0e4e 0x1f743ec87d70f76) (w 0x27e04f80c09b27 0x12f418389bb089a 0x1bec6bb8811184e 0x643688461166a))) (q (q (w 0x1c9c2c28cc70282 0x4b40958d93002e 0x3b428786b50916 0x4ae08381090206) (w 0x1c9c2448cc71a91 0x344c23083ed0a1e 0x2222095c12b0332 0x4ac45183ed99e2)) (q (w 0xf7420680188257 0x2ec1238772984f 0x454608817904ee 0x1a94433875308b6) (w 0x267c42f822504f2 0x2dae08e8b6a8177 0x4c205dc2790176 0x5e40eb848f0e6a)))))) (q (q (q (q (q (w 0x2e046048e7d054a 0x219c0da80bb05d6 0x4c613c86a5133e 0x24ac0bcc8e3115d) (w 0x2c32095c12b112a 0x29f60db848f94fa 0x229c6c9c0ed161d 0xa426d0c6b50f4e)) (q (w 0x29de0db88a714ee 0x1cd260ac7731829 0x20426d2c0ef01ea 0x36946714dad869e) (w 0x2a463088a909b4b 0x36e6083851d140d 0x6f26ddc2791619 0x141c46f41bd81ea))) (q (q (w 0x141c230847e9b7b 0x40c3ec4dbf8d6a 0x371613c8b2e9b87 0x1e9a6e9c11b1c85) (w 0xd6c4394de181da 0x379608d849b1ba6 0x1a6a6c9cd930f51 0x6ac0d683c708c2)) (q (w 0x37be21a87f89bdb 0x343e35a851d1a1d 0x21e448f87571241 0xc943d44757912a) (w 0x267c5b58da49bf7 0x11fa702c2791ade 0x46c4ef4e0d8d2a 0x6e4197859e93bf)))) (q (q (q (w 0x14646ca4e0f8bda 0x330c6d64e118a0e 0x1d5a6d6c50f0d6a 0x1ad4632897f0c22) (w 0x2be23abc92b109a 0x30440768639161e 0x7645b5885f026e 0x232c457835b04f2)) (q (w 0x213463289211246 0x2c3e35a898f058e 0x23b470bc3411b7d 0x365423084b3161e) (w 0x384444a897f0c56 0x37fa587c8791256 0x248444a8dff83b2 0x22bc43c87170d72))) (q (q (w 0xa644938bbd161e 0x25a2587c92b109a 0x1b3c4928e238332 0x24ca718c50f0d6a) (w 0x204271ac88314fa 0xf1c009801d0642 0x33742a784fd1a92 0x13f645f862b0a1e)) (q (w 0xf1c00c831d08fd 0x1a5408481030282 0x10dc2448585166a 0x10de28786b50332) (w 0x27e1e18073013d 0x12f4226810309ea 0x330c24189bb05b6 0x1bec6878d770f46))))) (q (q (q (q (w 0x30ec36884611b7e 0x16140a086b510c2 0x331a4ddc50f0332 0x343e2878b358332) (w 0x1ad471184fd1249 0x31ea6bbc6cf0a1e 0x2ed434785d50c6a 0x322c07680ef090e)) (q (w 0x166c35a82b310be 0x10f42bd4e398b12 0x392634784869c87 0x39462878b35086d) (w 0x24940a086951b59 0xc82492c50f0d6a 0x15543664dad878e 0x39560768a068d9b))) (q (q (w 0x2a7a3c6c1d90f19 0x29844aa824b179e 0xac5da872f0baa 0xa4433e80d304f6) (w 0x18445d582c7161a 0x38dc4e9859d07aa 0xacc4e58589036e 0x1e32069c6a50e06)) (q (w 0x221a2eac1b7176e 0x1e1471f49cb91c6 0x39f413b878581fe 0x261c29a8d6f1c0a) (w 0x462530c27916d6 0x15ca54fc0ef01ea 0x2f3e2148bb589de 0x120c09784631905)))) (q (q (q (w 0xb1c308848e9c6f 0x6dc35a86fb12fe 0x371c71b448f8d9e 0x398e06989209c6f) (w 0x1a8447a81eb0b15 0x399e26c8a6c8b17 0x2532735c1851051 0x9e45b5827705d6)) (q (w 0x2dac64b8752929b 0x9e413b894d0526 0x8dc294494d97ba 0x38e44364c97818e) (w 0x10ec632880b10fa 0x20b4443886b05c6 0x1ec416386b510f6 0xf9c1e486111612))) (q (q (w 0x392271cc2390c62 0x10ec42f8c7b01da 0x123e35a848f1162 0x2bd4477807f0189) (w 0x95c3308663085e 0x12f4632863519f2 0x29f44288937091e 0x1ec416386b51c6a)) (q (w 0xf9c1f783e10c22 0x11fa062c2390c62 0x10ec63d848f8d1e 0x2bd645186b51062) (w 0x2bd431a858b0cc5 0x20c44518c651132 0x38e4062889f112e 0x184458487b10d6a))))))))) (q (q (q (q (q (q (q (q (w 0x31611c863107ce 0xb8c57ac1851015 0x38e60c2880c9c6b 0x238c4364e4985c6) (w 0x25344584e6d90d6 0x339c29a82c714fa 0x78c0fb4e738f62 0x9ac65b8e7783fa)) (q (w 0x277c5bb87730366 0x1e841d9876517ba 0x12f4406823d168a 0x227c44b883105c6) (w 0x15c45f68e6d1ce6 0x18c41e486111612 0x1ec45ee8ce70472 0x2072062c0c50a6a))) (q (q (w 0xb1c53e82e3030a 0x18440628e351c92 0x228a062cb090f62 0x8e649b88871b42) (w 0x171c2e281e506f9 0x21f40f2cb630bfa 0x220c0a48a83097a 0x24ca73cc48b105a)) (q (w 0xb1c7398da10cb6 0x39ce3d885350ae2 0xb1c4a68da11161 0x2c0c0f284bc9b43) (w 0x39e46d080bd1062 0x14d4673870d0c6a 0x1a5435f86d10472 0x25fc37b868b0d26)))) (q (q (q (w 0x1ad42458b09018a 0x162a062c7b1058e 0x14a20f2cc930c6e 0x39e627a80a3032e) (w 0x28642b887e7083e 0x171273dc82d076a 0x14a4204843f0bfa 0x1f9c740c4f50146)) (q (w 0x202c73d81830312 0x316417084bd10fa 0xed441688831506 0x39e43f44e7b8a6a) (w 0x10d462c82e1097a 0x15c444f8831083e 0x18d473d8b091ce6 0x1a5411c85350e1a))) (q (q (w 0x1b4c36786f3058e 0x237c34586930d7e 0x39ce3d886b5076a 0x20340c48e810fd1) (w 0x2c0c62c82e1097a 0x39cc0c18da11062 0x339c38686351cf6 0xb1c58482390a6a)) (q (w 0x1a54349868b0f62 0x1bcc36786d30d7e 0x31435a83b511be 0x8e62958a6c818b) (w 0x1bce17d86510e36 0x237e27a80a30a51 0x60c0c4841f0fce 0x1bcc52f856d0ad6))))) (q (q (q (q (w 0x202c16d82e1097a 0x1364245882d189a 0x21a379c5190a3a 0x2f45b680d30c9e) (w 0x1c6a069cbbf078e 0xb8425e843b0ca2 0x20c46dd883494db 0x29b61638a6d10a2)) (q (w 0x2cc44288dbb1061 0x342c29480a709ea 0x60c1638a6d0832 0x34c73582e105b6) (w 0x29f433b8a0881a7 0x2efc61d80bd161a 0x28fc0b789788a53 0x237c25e4a09961a))) (q (q (w 0x20c446fc2e105b6 0x107c44f84350fd2 0x24cc46f8dee947f 0x14a451f8a0910a2) (w 0x15ac0c1841f01a6 0xb1c58485370ada 0x147428385190de6 0x1ec435a80c509b2)) (q (w 0x202c26c8cce818b 0x1ad4069cb3f131e 0x28fe0cb82728a53 0x60c0c48db91015) (w 0x1ad451f87e71432 0x1c441738883105a 0x221c35a86fb0d7e 0x29b6245852914be)))) (q (q (q (w 0x136428e8af50ad9 0x122c2948a5f14da 0x1ad46c987a68a53 0x184434a88a314db) (w 0x263c37e86fb126e 0x118c1de4af58d6a 0x4b41a780a5090a 0x31c03c807f00e6)) (q (w 0x8bc11d8d0b0196 0x269c31882090416 0x107c73581830d6a 0x136429b856d0ad6) (w 0x14a457a85190a3a 0x28fc3fc412d8f62 0x14d442889331432 0x286451f87e8845f))) (q (q (w 0x8bc536889f1062 0xb9c34a86fd0c22 0x1afc29a87b10e22 0x11fa117c6b50df6) (w 0x60c6d78631166e 0x14d438882e7045e 0x1bec35f86950dfa 0x33c445c422f8d6a)) (q (w 0x4b411785288ff3 0x36bc318422f818a 0x2cc4530886695eb 0x28240db81fd016a) (w 0x2d6130853517ba 0x20c421a87870fd1 0x1e1c6f74a09913e 0x282405a88511266)))))) (q (q (q (q (q (w 0xc4457a86f90da6 0x2d60c182b30db6 0x6dc1e58c95113d 0x1b4e4b3859d0b36) (w 0x1b4c499842d1929 0x1be43088631043a 0x2c7c4b386bf0ce6 0x14d45ee8ce70e22)) (q (w 0x1b4c17380b48da7 0x14d4584856d0ad6 0x1ad411784d90a32 0x31409685290f62) (w 0x31657383a0816b 0x4b65b1807f08a2 0x21b43478a5d10bd 0xa42117c6b51492))) (q (q (w 0x118410f848701da 0x1944331814904de 0xd043bd822f0c6a 0x137c21a88731642) (w 0x1ad42b6857118fa 0x20b414c887f10de 0x25fc3158611047a 0x3bc25f8d8e845f)) (q (w 0x217c64586350526 0x14ac436871b04f2 0x1bcc4bf8611045e 0x21ac43e86a50f6e) (w 0xb8c14c864f1016 0x20b44418887097a 0x8be163859110de 0x9e40ec8ae5054d)))) (q (q (q (w 0x193c44f893d1172 0x1cda25fc86112a2 0x9e442f8b6b01ea 0x123c524452984ee) (w 0x22a421d8341091f 0x24c5908529106a 0x1ad43318b2d0c6a 0x236c63e8571058e)) (q (w 0x15b426f897f0c22 0x114419a46518be2 0x3b4590809911e6 0x2664c3885f0a52) (w 0x22a40cb8dc718e5 0x18ac46d83358fd6 0x14a60a2826112fe 0xc5e18b83190929))) (q (q (w 0xb1c32880990a51 0x15c421a841f18fa 0x123a294c56d09be 0x65c64b448f8d6a) (w 0x193c27a848f19f2 0x1fa416d83410532 0x514294888f1062 0x15c421a841f18fa)) (q (w 0x3fa247c97f0c56 0x217c1498b6b036a 0xacc352827704f2 0x123c73482b9058e) (w 0x137c04c88bc891f 0x123c17188291146 0xb1c2b6857118fa 0x76460880fe891f))))) (q (q (q (q (w 0x207a294c27916d6 0x1946171877f0d72 0x76442f8bfd0a51 0x12fc29b848e8a53) (w 0x8be3a780b5045e 0x341c3b8448f9c6a 0x323c33986cb1bc6 0x2641d884590986)) (q (w 0x51c0a7856b085e 0x1cdc39a81b110be 0x261c13b872d0f32 0x2dac3528293036a) (w 0x194204cc5f104f2 0x51e16382b30a52 0x9143258b1b0e35 0x1f4c33086690c6a))) (q (q (w 0x1cd429585330ace 0x217c4c380ef0132 0x9e414981b516d6 0x3fa04cc5f10d4a) (w 0x264294c53704ee 0x217c1498b6b036a 0x184416382b304f2 0x125204cc6a512fe)) (q (w 0x19f44bc88c900a6 0xa541ff8603048a 0x15a40a786610cd2 0x2cc419a4569862e) (w 0x15a42b5841f085e 0x25fc30888db0312 0xb6c17182c71cd2 0x17c435280990a6e)))) (q (q (q (w 0x266724897f0c56 0x26604c82e31cd5 0x51e2f88185028d 0x51c19ac1851cd1) (w 0x26428e8e6b1c92 0x123c25f822f016a 0x1ad406988868133 0x24f40878b2e81a7)) (q (w 0x8be0c28824828f 0x374a247c07f0741 0x1ae4334881f0ace 0x203c188871704c2) (w 0x61466f8c850532 0x14744d386110566 0x60c35a86cf0df6 0x34c638822f0be2))) (q (q (w 0x1bec28e84d9016a 0x8be04c86b50d9e 0xd0425fce0d0df5 0x31f42b688fb09b2) (w 0x20122b4c6b50a6e 0x19464a88ae31902 0x36322b4c56912a1 0x1844328827305ce)) (q (w 0x39aa139c8690dfa 0x60c35a82730a3a 0x8bc3f685691146 0x26605a809901a6) (w 0x1cba069c07f0751 0x3d4077867d1b0e 0x26c40d883ff0526 0x12f45a2823d0f4a))))))) (q (q (q (q (q (q (w 0xb8c1638861104a 0x8be29a8d7919ce 0x3d4077804b1529 0x9ac1ff81fd03ee) (w 0x339c5a289b10362 0x15c45f68d7917ba 0x286463e85f116ee 0x237c05442738a6a)) (q (w 0x12cc1a0812d032e 0x9cc3f18d67102a 0xacc36d84bd047a 0x15b45ee8ce705c6) (w 0x15c45f6841f1af2 0x15a629a8a1918fa 0x9cc42a82f513ad 0x69c40488411996))) (q (q (w 0x2ddc1178c7d0ad2 0x2fb45ee86a505c6 0x2222117c5350ae2 0x14d4117856993be) (w 0x253419a422f9cda 0xb1c29a86a519ce 0x194635f8be8866b 0x8bc73683351c91)) (q (w 0x31e2117c0b50132 0x19d44aa433588a2 0x32c469346cb9506 0x1c441738a3f1002) (w 0x136437d86950d7e 0x218435a856d0ae2 0x2d404c822f0a6a 0x4c41478a608da7)))) (q (q (q (w 0x17c45ee8ce7129a 0x1fc2098c6a50a6a 0x1a546588841147e 0x1c4417386b50df6) (w 0x286426c86fb0d7e 0x1ad43698c7d0ada 0x8bc04c8535016a 0x1bce13686688da7)) (q (w 0x39f405d875314c1 0x253413c8d0504ee 0x22e205dc6a50a6a 0x12fa37cc53513be) (w 0x277c43644bf8d6a 0x9845c9474f8a6a 0x1afc33487110eff 0x136437e86fb0c22))) (q (q (w 0x1e1e29a842f1c3e 0x12fc28e8185101d 0x1e1c3f8c8a90682 0x1b6c3a785f10262) (w 0x1d3e0c186b50566 0x1e1c29a89df0fe1 0x1ad43a7886b0be2 0x764695474f8306)) (q (w 0x2d43a786f88f0f 0x266369822f0132 0x1efc1d0836f0291 0x371c03f812d1b7e) (w 0x136420f83410582 0x31f42b6857110e6 0x193c7318894816b 0x1ad448f8879109a))))) (q (q (q (q (w 0x24ac5878099177a 0x1944649422f8132 0x5e444a46519506 0x1cda0bcc099045e) (w 0x7dc07780f503b6 0xecc41981b107fe 0x324c6298667079e 0x4ac490422f8c6e)) (q (w 0x22bc1cb87168da7 0x6dc47a89210d72 0x1a945878611123e 0x1bec70889a710f2) (w 0x5e435a892b0d9e 0x26444a46f98132 0x29b444a46f98df2 0x1bf437d86110d2a))) (q (q (w 0x247c0bc88790d6a 0x1b4a3a7c099177a 0x9ec13e802b1456 0x2c3445382910c2e) (w 0x283449188cb14fa 0x2b4a3f8c1b70d42 0x18dc2c481d518a6 0x28343f882c90da6)) (q (w 0xfcc35087031196 0x9ec5ff46d3836e 0x29f458686150cba 0x22ba3f8c26b04ca) (w 0x6dc36987f11c0a 0xfcc35089231196 0x247c3a78e11112a 0x1be44938bbd10f2)))) (q (q (q (w 0x152454146d38132 0x1bec35f812b1242 0x5e404c89270d6a 0x4aa3a7c6f90e06) (w 0x1fc637c87030132 0x65c1888b1b115d 0x8bc130826d0fee 0x38441f987f11242)) (q (w 0x248c46586db0e9e 0x2644938bbd10f2 0x5e62c886f902f2 0x225237cc6371b39) (w 0x5e604c86d302f2 0x5e440d851d0e9d 0x272c43640998132 0x21ac2b080990e46))) (q (q (w 0x339434a84d482f3 0x1474083818f13c6 0x10b45da46d385c6 0x17ac54f8e708e9f) (w 0x2fb43d087c90f4a 0x2d1429a8d790ae2 0x2adc08981188fe3 0x20d607a8bd28233)) (q (w 0x13fa46fce71114e 0x5bc58f44ff9afa 0x24c3f888de91eb 0x1e4444f8e7102aa) (w 0x2fb43d087a50f92 0x1b6c4a1893317c2 0x1fc626f80930566 0x6dc45388350521)))))) (q (q (q (q (q (w 0x55443388bc906b 0x1e943c888a3106a 0x38da46fc0931296 0x327a19ac483066a) (w 0x20d416381551922 0x2f743d287910ad2 0x1ec435a82b311be 0x55639184d90126)) (q (w 0x24dc2b481311161 0x1fc463e842502aa 0x26415986db0e46 0x137c6bc81790ac2) (w 0x6143d885710ada 0x4c440741558a6e 0x20a415986db0ad3 0x1b4c412880d0e46))) (q (q (w 0x1b41978b148da7 0x158436980988fe3 0x15aa0aac15502f2 0x15c2277c42d09de) (w 0x1d9c0f146d397da 0x2f744a5476783ee 0x237e076883c906b 0x55450c80b50fcd)) (q (w 0x220c245872314be 0xeaa05ac5610132 0x1e5a1d5c3411b8e 0x116c671872f0e96) (w 0x25b40ea80510cfa 0x1d2e3528a9d12aa 0x259c386824f0c8d 0x6d408c46478cea)))) (q (q (q (w 0x12541ae8389116e 0xacc05d874b0c8e 0x250c36d8be10126 0x1dc0624647913e) (w 0xb0423f87d908a2 0x191c47b83411b8e 0x1e943d087610f9a 0x2f844a186d30efa)) (q (w 0x136404986b50db6 0x15c420f856d09be 0x191e37183a0818b 0x1fc0968dbf0fae) (w 0x20141a08dc70582 0x8a40ab412d91f6 0x9ac0428c931c7e 0x44c0bb83630ee2))) (q (q (w 0x26840ea86750d92 0x18dc69589d71506 0x137c2b884250f42 0x29cc13940858ada) (w 0x14c4fe41138cea 0x223a0abc495092e 0x11446588c7d0226 0x20d4096808502ae)) (q (w 0x31f421a84250e46 0x136426f841f018a 0x24c35a856d0ae2 0xe340368338810b) (w 0x20ca062c42f144a 0xd6c15d864b03fe 0x1df43c787cd018a 0x10bc6ac86030ede))))) (q (q (q (q (w 0x21629b8084818b 0x312089c5f70751 0x1c8c09640c58126 0x1b6c5f08c7d086a) (w 0x1fe2096c41f09b2 0x15c42b6812d085e 0x5de2b0809902aa 0x7fe083818f1c6d)) (q (w 0x1ad4412886111ee 0x4c44544273821e 0x4c615986db111e 0xd8e2fb8107103d) (w 0x4c41a0839f0902 0xd4c0bb82731506 0x11643638495092e 0x4b45ee86d31ace))) (q (q (w 0x15b42b884d9083e 0x21415986db062e 0x158404c8155016a 0x41c24040858a6e) (w 0x21429b8d78825b 0x16a437a83aa810b 0x1ecc3de83410b1a 0x17840bbc5cf0d6a)) (q (w 0x158404c80b5010a 0x2d60c2808582aa 0x2f8444f80bb1171 0x20d404982b30db6) (w 0x19bc6d840bb8e46 0x3141aa84950cfa 0x13bc26f8151029e 0x1f3a139c42f0ad6)))) (q (q (q (w 0x2c5415d806d156e 0x121c062832507b2 0xd5422884590922 0x15ac26c8bb306b6) (w 0x46c45e40c5885e 0x20a408380c5092e 0x1ad415986db04e6 0x3352062c0930b22)) (q (w 0xb40fe88b704d6 0x259c39b806d162a 0x1d941d986cb08b6 0x2ddc6c242738f42) (w 0x2c541c6806d0922 0x24c22c84ff07a6 0x16342fd43ab885e 0x18440d785b10b5a))) (q (q (w 0x2b7433481fd064a 0x13be1c1826d00de 0x1b45bb81190c39 0x24c27f83d3162a) (w 0x20d4217856b080a 0x23d436d82b30e46 0x10140c283ab092e 0x2ec217856b018a)) (q (w 0x55415986db106a 0x2643918179010a 0x122c3918ccd0ac2 0x1e3a05dc5610132) (w 0x41c19a40c58e52 0x61441281798a3a 0x60c35a88f710c2 0x26436d8be10a6a)))))))) (q (q (q (q (q (q (w 0xcd605d80850ac2 0xeae222843f0291 0x297c0c281791015 0x122c41688730e46) (w 0x60c2b080990d6a 0xd0428e812c82f3 0x26f227fc8fb1052 0xd0424081070ad2)) (q (w 0x280433a8a828ad3 0xe842fb8353103e 0x337c03f843f0752 0x1b6c2b4851d181a) (w 0x57a2b4c3410566 0x371c658848106c6 0x15ac33384d90c6e 0xd042b4843504da))) (q (q (w 0x5e419a86b50262 0x1c8c05a84ff010a 0x55405d85610132 0x1c8c05a84ff0a6a) (w 0x2ec0aa85610132 0x2643db8176810b 0x2160aa80850ac2 0x2d60a8814f10bd)) (q (w 0x370a05dc2f50e25 0x358442f41318212 0x5461aa8cf2829f 0x2a2a0aac20301fd) (w 0x180c4a24177822a 0x9c19c41798c02 0x217a013c391071a 0x1a4c2e6420381de)))) (q (q (q (w 0x9e4352814e866b 0x22cc4ef8940829f 0x13fe2f788fa86c7 0x15a645c85ef1151) (w 0xc8227fc4ff12a1 0xbcc6fc466f8026 0x12e42a486ca8da7 0x249c04288ed0132)) (q (w 0x3942371c0851242 0x1b8c24586f59c62 0xc9422888108e97 0x107c295838d12aa) (w 0x143c0cc85850afe 0x343c27e476586b6 0x235c3088c1a89fb 0x161420f81410cc2))) (q (q (w 0x23dc31b8199166a 0x1ecc35a876511f6 0xd8a3b2c4fd0a1e 0x143c0cc857f0a56) (w 0x1b8c3a5876509fa 0x57a1b1c6e30e4e 0x378444c46e38212 0x1226496850f0912)) (q (w 0x35dc0a48e17086d 0x1c9c0cc8b35154e 0x21443c848b0a1e 0x18dc42c443786c6) (w 0x21404c89270972 0x31a23a5c085123e 0x8bc3338545113a 0x107c050422f8c6e))))) (q (q (q (q (w 0x1844315862d0cc2 0x1fdc3cb82c70dfe 0x8bc130826d04ca 0x248c46586db0c6e) (w 0x1a94023881b0b22 0x3b434a80770972 0x32c409687e1112a 0x21435a8dc701d2)) (q (w 0x2861a08dbf0582 0x10fc1d084150191 0x9b43fb807f032e 0x12e444a822f04c2) (w 0x21449188cb0db6 0x28428e8e111036 0xd8c3a585910682 0x249c04c84370f6e))) (q (q (w 0x1c9c37a40a1810a 0x8be05080c98916 0x18dc3288d2f0ccd 0x1c9c68789ba8a3b) (w 0x194659a8b6c8c5b 0xa5433d8e1d0a39 0x1bd631b86a50522 0x4d41e883cb005d)) (q (w 0x1b240588c691362 0x7ac0f886770ce6 0x20d46958a8303b6 0x198420f857b0a56) (w 0x9ac31b809318a6 0x1bd415c851d04ca 0x184431584fd0ca2 0x1ad425f86f7058e)))) (q (q (q (w 0xd046df87b70706 0x3a407687a30d2a 0x10dc393862d0a1e 0x28611780a106c6) (w 0x1ef443e87270911 0x2c604280a11242 0x1bdc3158b35010d 0xd046df86b50e4e)) (q (w 0x143c05887a30d2a 0xd8c04280a11242 0x2c65a88ac68143 0x237209ac52b1b95) (w 0x15545fc41db85ca 0x2741cb88ae845f 0x12e43ab86b90a0e 0x2254050848b1256))) (q (q (w 0x1c0c095409d810a 0x27604280a1013a 0x2720a8c1510935 0x33c07f409d8192) (w 0x284391812a8193 0x13f204cc0850132 0x284042812b0e46 0xf243d24085813a)) (q (w 0x2160428098813b 0x30e204cc9d10b2d 0x129a050c5e50656 0x6dc5db412b8aa6) (w 0x10bc0bc42e5925e 0xcac56843639286 0xf462f085bc872f 0x1eea21bc4e9157d)))))) (q (q (q (q (w 0x122600c8013003a 0x352a25fc45f094d 0x129a27ec6050c06 0x144c244451d8d0e) (w 0x27bc23a44898a06 0x165e0e88e3c8af7 0x1e9473a84e501fd 0xaf2302c0930e5e)) (q (w 0x1414941338266 0x1b8c23f462d84f2 0x17cc6c846518902 0x184c2f386628dc7) (w 0x1d2e2818cdc8deb 0x1a6a3abc6810955 0x1bf20d5c1ab035a 0xacc449476585c2))) (q (q (w 0xacc3e247cd9122 0x17c448c47f9810a 0x21661b584a69023 0x2f5a44ec5511c85) (w 0x8cc66b48b78656 0x154442c42338b56 0x23d617a82d690b3 0x24ca497c55118e9)) (q (w 0x17ac61d85130456 0x25162e787270be2 0x253660e82b31705 0x17324c3c6b309dd) (w 0x1af425389a18d32 0x272e35d8b269377 0x2746204801906fd 0x13c13c81d90555)))) (q (q (w 0x1bbc5b68149010e 0xaae08785030a26 0x9e46e28b1d1281 0x18dc1798d6c93bf) (w 0x277c443888310fa 0x18dc136899493bf 0x21b43f588b9132b 0x277e4ef88bd1166)) (q (w 0x21ac44f86f91131 0x26fc4ef88891146 0x2744254810f083e 0x140c0cc87270b06) (w 0x103432a46f98a26 0x1c9c5a589cb05f6 0x66439385830df2 0x5f7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,17614035657403322253988199937570127876),(3,5132068673496403010081378203312276),(4,222108194734179),(5,141304357847136),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,802216581217963559589350285382),(24,9445872500153832145056),(28,66800826099900788803485832),(29,1351821),(32,7342691439533838475398),(39,119860593524790),(44,9076843046387410083975),(48,74357498236005667501695111),(50,1108003719927357575),(56,1135026966690889852),(58,564564738657337360201624461447),(61,923348437818286213),(66,16980287575),(67,1035947774888738918),(71,62870636653085369849487502),(73,67),(76,21103847472406052326210527338858790948),(77,633902378359595182179548192902),(78,14610744602581732540482),(79,4442283510990026350577335271522436),(80,4612194980717128228937),(84,981897982155915292),(85,9335115471765908734004),(86,68726792429620),(87,3837138962656239214599),(88,3800421132488084480022),(90,418865005472260125),(91,309522188201282710365987504156),(92,31435023117832311015792677),(93,69826371108911),(94,119860593524788),(95,725132322269470741),(98,1463706163987136516),(100,3099179117818564100100),(105,1044949476249731217),(108,837764648178663557),(109,32038784983802034472189980),(115,1108007568822427798),(116,1031445275242733716),(123,1335350),(127,3099179116718851145732),(133,1031445275242373253),(134,116558702747783),(137,8523427200731180466312),(140,14647138180724012105732),(145,14362534021),(149,9408947486809692717254),(150,120960574849181),(152,117107988676720),(153,4501284810151336230941),(154,122601385541687),(155,4058752127206894788649),(157,1031448024156020871),(158,8302034753246612496544),(160,1153060607123661005),(163,8486182379026469240873),(164,119860593524776),(165,4612109407376003186714),(167,25389656068923176257732614),(168,2292174759029812583532866251702276),(169,59243416400319521383055493),(170,2292169806060360624440526474723334),(171,2150187986168168849249794175631432),(172,563013732343971891),(173,1035950524204638342),(175,1044961021792911492),(177,544759510679549847462585999500),(179,33247747683392912806502438),(186,16617074155171688346047988177509171206),(187,14647106643980540108804),(188,7181500496),(190,980482667327186425950868291625),(191,554006529867948068),(192,32040297805993102333558828),(197,123151745474583),(206,9002979499001624297605),(207,218259904036963),(208,224307217989731),(209,4612208486565724725284),(210,216060880781411),(213,1126035163149123747),(222,454892702778236933),(223,262460819671553603842240454660),(224,10773348923201055662084),(225,10773389486384832880644),(227,11544076420),(228,15302230181),(229,15302172813),(230,15302172804),(233,10805313564),(237,69825968529475),(240,10847144907794660253702),(241,10847144912193109417993),(242,4685981960860659916841),(243,35062686146501874832449572),(244,15436406918),(250,9408852910117402279988),(255,73752592523262044281217174),(257,270246217769000979),(259,37480611392548597035008028),(263,7933036810931673301127),(266,119989023840511190087385094),(268,382836208453361669),(269,77380587539282836839481501),(277,77380587552798586611278025),(278,122601385640006),(279,1148541615004549232),(281,9003074085041039229069),(284,122602056810525),(288,1153061707239112815),(289,5313171253318732120096),(292,9408979014206778736828),(294,30239925592079),(296,9076843046385531273315),(300,12819161239),(305,4280086022948034895910),(313,778592301082209074878009927591698141515010540053113151494),(315,51682885427219),(321,9371648620262064889941),(322,2535568626940742380267085696106549),(323,12483715218),(326,4169432591649823129647),(328,32988905898004),(332,1148557008569884834),(333,139104663273524),(341,76776124633981873813045399),(345,16979255381),(346,262470492295739760873408970758),(348,139100904914972),(349,7423673909982550660257605707481129),(351,633901773896676362166604251298),(352,125908377215123),(353,139654017376430),(354,936859236700815493),(363,572024230469156911),(364,3837107435809445961735),(366,77380661434359820144066734),(370,8412237773999182356521),(381,626467181415065014073541853328),(382,3837314625584044212231),(389,83021651173426),(391,141297311711368),(393,80273342496835),(394,262473514794756239832910438404),(395,6308945987),(397,30226798351064124178899015),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(409,4685981960860726591535),(410,9261373541367915528358),(411,11953940561512800755716),(412,11953940565911115702276),(422,954875284611965060),(423,1026932878649892996),(424,1026937276964839556),(433,58830852202569),(434,12027664488512367419398),(435,12027736546106405347334),(436,12027736550504854511622),(446,963883583378350214),(447,1035941177416278150),(448,1035945575865442438),(451,563013732344234035),(459,3837377684775725768740),(462,1040453574143418518),(469,981899631221940264),(470,10884056434532395089986),(471,9003042556542897201189),(473,15053020595190753755202),(475,923326993851793540),(477,508963938873499696),(478,932334193106534532),(480,463918594066366505),(481,986377388634980484),(482,4169432579004164341805),(483,119860593524899),(486,3837341644433029382212),(488,495452590436827177),(491,4686026999605779816518),(493,9003074083391570215053),(502,8523538484),(506,309520072839564499570345607236),(511,238715522013962260),(513,2150175607069896720337864199553028),(514,572019280922140745),(531,436900846203306001),(539,563017030140862524),(540,4686022496006420889647),(541,140200551743650),(558,544758000333995134207485255828),(564,9224371956933029240979),(572,50583239688212),(576,120960574849172),(580,1139534415615606891),(583,936859236700815505),(596,122060220711062),(599,1013428127551529110),(603,4501528025424082935858),(604,141304223744096),(605,76171329691790631067287748),(606,139100905914530),(607,1108007568553976006),(608,4169432591651031146543),(617,572025879736934462),(618,139102516822173),(625,633901773675207329297907171490),(631,604183954343871090675994140689),(634,102266460979345),(638,58830784634918),(639,139651399532649),(654,1108020213407473862),(658,1135030266232471708),(660,240186664857241109272262131716),(685,309519165997544756919495245870),(687,1013431426018943123),(692,13422633014),(701,4280059002999605207060),(704,77379554490085665703985309),(709,4058770141607484596265),(711,15436906723),(713,563000536661114948),(715,2150098843603716459575852614696964),(722,604185166959516967586600624276),(726,1062977070777794724),(729,1416241616446957777358985134688689933623803908),(731,539803519761609985081052635269),(740,589329584920792348176835461254),(744,572019281996062790),(746,35062686155517868301000745),(749,508963389319012425),(767,468412297619251205),(770,2535563671855190644012429787316228),(771,63778855731250),(772,9408979023552627589310),(773,1076490610653593680),(774,3837377684775725842509),(775,65894390187793823386845316),(782,539028372989374371601827059867854607695913),(785,13429788193594314358860),(786,1013429776953188487),(787,13429788193594314162220),(788,13429788191944442740780),(790,157908632286977803036185130784590775074820),(792,130307430383788),(793,138554371571884),(803,65894131933376791251583111),(804,1013429776952729733),(805,13503584176538181550126),(807,1148557008704086178),(808,9003056068992658219204),(809,139654017630414),(810,131407076245678),(811,139654017433774),(818,5922733506630612869701197491388420),(822,3726625148993387438100),(823,65894242622850079749456006),(869,4685981958111276752969),(870,1148557008704381135),(873,69825297047590),(876,1144052860663316666),(878,8265145769249046364316),(881,4169459609948582707241),(887,1139534415615606836),(889,4169450606598088368145),(890,4612194985665198686249),(892,5152358506508939352696675368501392),(894,1153060608667254972),(896,1148536116574019782),(898,4612208489865736052791),(900,3136216737647807332357),(907,9445881522749001294014),(909,1153061708313116862),(910,8560320698775009566884),(912,7674777890300112265352),(916,1751936540138848260),(917,4280081520999218257940),(918,1769950938648330244),(919,1787965337157812228),(920,4612100396326377136148),(921,2535563671855448907461402672087084),(922,1823994134176776196),(923,1842008532686258180),(924,4280131071041755308100),(925,6612318099878378303702498200322054),(926,17614319690372888063741565640496234533),(927,37783470284463585781850132),(928,17614360195764928077432756408097587204),(929,9076870068535265902691),(930,633901773084843964943649972372),(931,37480611392548597034950684),(932,37480611401557445557133340),(933,139103322226907),(934,3252501),(935,508960089374457885),(936,168798831488399070400004514319924462108700),(937,21103644531929143198848045331077283846),(938,3837359656632179826705),(939,1103503968926580886),(941,3219749),(942,3252517),(945,3252519),(946,1153060608667254957),(947,8295763050251305427222683013382153),(948,1769972931565568044),(949,633902378470293669817414828194),(950,1783483730447679532),(951,14352044320389790793794),(952,1819512527466643500),(953,1842030525603495980),(954,33853833920188962826453008),(956,1148557009576755357),(957,3350833),(958,14499618272979467206722),(959,1153024869437792305),(960,262474119626695511910847709250),(961,4169401049959085973521),(962,1382790499314140931340552006288776257144504326),(963,38387564205356127059632169),(965,17614340000011127101951973209923690502),(966,287234129485814705071961055273),(968,3252549),(969,279807395833728110513388732462),(970,3318085),(971,19275956037725488262696616445012508678),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,1031445275242807497),(978,14610298737421724516418),(979,633901772789241148365995319316),(980,3984965149812410720297),(981,4501446953483360460853),(982,12684927108),(983,508960090515800143),(984,1867881),(985,1638505),(987,860263),(988,10469842972),(989,80273342496875),(990,15435898982),(991,80273342496808),(992,1026900988382969956),(993,900800198816596040),(994,954843394345042004),(998,139102583947316),(1000,1134987379439861884),(1003,1143994578694602878),(1004,80273342496880),(1005,963850593599782998),(1006,80273342496822),(1007,1035908187637710950),(1008,1008886589873487968),(1010,657604719426961424),(1014,17046683753),(1015,309519165997544756919897989124),(1016,34155991781797499349835781),(1020,1139490979067232343),(1023,572025878461669447),(1027,1108003716974059561),(1032,117654791307305),(1033,80273342496820),(1041,1335401),(1045,572025878662783005),(1047,382843355748802580),(1049,307042076661112988414421516332),(1050,17046528094),(1051,3984965149814021595204),(1052,1144032512986611838),(1054,3984965149811403989012),(1055,860212),(1057,53332153114653),(1059,77380661434351023514378446),(1061,563012082607079492),(1063,563007134804615245),(1065,68725181653069),(1067,563007134804353069),(1068,9076811512392852299977),(1070,53332153114679),(1071,32989040254996),(1073,15436906601),(1075,454893802491289620),(1080,567040920524460993512635007036),(1088,68725584339004),(1094,1143983581094928469),(1102,9445746396616157946057),(1106,83016819294246),(1107,3837377668281373466665),(1115,35062833733975160203681865),(1119,1148557009039925461),(1120,76472860084835697019748486),(1122,19275956037725488262696618093675855876),(1124,19275956037725488262696618095085256710),(1126,4612194980714644938793),(1127,1144037465621381325),(1128,47832917008434),(1129,609136020754357694537387278470),(1130,563017031214735420),(1131,981897982156275784),(1132,76473561146694288360972489),(1133,9445881522747256512685),(1135,5497616179906585468969),(1136,1139531666433941652),(1137,69824827285557),(1139,123314344747336099095494722),(1146,69827176570927),(1155,123151678365736),(1163,626471413061253009550160543838),(1170,77380587534781988608811208),(1175,9445746393866841956512),(1176,563013732343971899),(1181,9445872513899338244253),(1186,76472860107356446552563753),(1188,1153025970829262897),(1190,9335034403677772824780),(1194,463922444504809545),(1195,463924093772251215),(1196,15435898934),(1197,69827377741886),(1198,69827377741879),(1199,4169401049959085973511),(1200,6383316631413488566420),(1201,4612208495363965493316),(1202,279808000370424893023302664236),(1203,69825297276990),(1204,1148541614803255456),(1205,3837386676579804168214),(1206,463922444504735766),(1207,69827377766455),(1208,1153061708313116883),(1209,66498963579883003948712076),(1210,67624126308374),(1211,69825297047574),(1212,51682885394454),(1213,34088551882774),(1214,47832917008437),(1215,9445881522748330311893),(1216,4279914870218672152617),(1217,1148539965200285846),(1218,69827377725500),(1219,626466875051007935624178376721),(1220,8117414157133615865989),(1221,9445872512251077689564),(1222,495453140528439366),(1223,1148557009576755388),(1224,3837251556495415623687),(1225,1148541614937571488),(1226,4685981958110336851985),(1227,4169450606598088532013),(1228,74357498236005668642955430),(1229,1040449725517078678),(1230,69827377872990),(1231,30240126828564),(1232,9076870067984168173734),(1233,7933005284632488460420),(1234,9003024534998502449353),(1235,9445881522748867313852),(1236,8228180212511533465736),(1237,9408852905719019782279),(1238,30240126607365),(1239,990909029768831124),(1240,262470492037476332793191841836),(1241,1031441426146295955),(1242,1031445275377049801),(1243,140752589668560),(1244,554003234286264358),(1245,8781690632659889864870),(1246,81919253839900),(1248,74356870952089780981727264),(1249,86321663098964),(1250,10805313588),(1251,116559037857876),(1252,117658549485654),(1253,9408979019154581078231),(1254,1153060607593250925),(1255,1013396237888684168),(1256,8486484173537817460935),(1257,463926291520200745),(1258,1153045210403151953),(1259,572019281996005438),(1260,64078972100322948356833412),(1261,423386197419933718),(1262,633901768398830479986183807017),(1264,1040445326731427912),(1265,71637267518359673010102420),(1266,563012082607030332),(1267,959379434061930644),(1268,905311496099233937),(1269,1099004217455689861),(1270,936835043887792261),(1272,887266306565939270),(1273,9445881522749001547998),(1274,32039670540121858879045636),(1275,722988418703555085364703068164),(1276,1148538315932745878),(1277,522450545815232548),(1279,309520072839564499570345345060),(1280,572010484829143110),(1281,1071983720276877513),(1282,34088551882790),(1283,633901773084911518938060529812),(1285,3837377660034230853670),(1287,69827377856604),(1288,42041825443638678169279933591151755396),(1289,436895898602479645),(1290,3726683695789549985833),(1291,125352715067446),(1293,454914145604223049),(1294,414377898519330836),(1295,1026930671908069428),(1296,1026930671908069430),(1297,4612235521359776161861),(1298,4169401049959085973512),(1299,436899746289025041),(1300,554006529867948052),(1301,2150190453584585897409895756611588),(1302,4169432588350818664516),(1303,4612208495363965493268),(1304,508962288800735305),(1305,32988906012692),(1306,563003285440069692),(1307,4169419070955336572998),(1308,382843355278901268),(1309,900799097895395409),(1310,563017029805056045),(1312,4280081520999218651204),(1313,436900846605959197),(1314,122602056810528),(1315,995403827329540178),(1316,9445881522749001547966),(1317,702614874425565238),(1318,30240126844950),(1319,391851654179504150),(1320,47833453846550),(1321,30225949719762040749342724),(1322,563017031214735452),(1323,563013731270230067),(1324,68725181423645),(1325,1031445275242299525),(1329,139102651064477),(1330,4280027464057848479773),(1331,562996686222671901),(1332,463901001410486280),(1333,3800484189480675614761),(1335,1108007568553975958),(1336,563017031214342189),(1337,572024230469419055),(1338,9003056068993060806820),(1339,66498778860209895488528425),(1340,8302025743298712887456),(1341,1098996520874180756),(1343,117107988676648),(1344,9076797998844384821300),(1345,572024230469492830),(1346,562996688168853533),(1347,8486529205135641968776),(1348,463926290647785513),(1350,9076811512392852299974),(1351,1108009218089869510),(1352,9003042556540749717573),(1353,454910297112125460),(1354,2656412220204165152772),(1355,572025877857476637),(1356,77380587570812985120686244),(1357,314470321470415540720478142508),(1360,69827377684535),(1361,1918587497101152796676),(1362,9445746396615486808224),(1363,9445872500153832251552),(1364,4612194982366663966756),(1365,1035937871297044532),(1366,9076870067985173766183),(1367,9076838540034976899143),(1368,69826572460049),(1369,117111142907997),(1370,4169432575156343152648),(1371,119989355976491107170304004),(1372,563000534513369133),(1373,936859236700323909),(1374,69827377684542),(1375,68727664771132),(1376,16913170549),(1377,283148828649031044570163163281741008912516),(1378,1035944471051493460),(1379,463918595878494230),(1380,609136323133309965396133789758),(1381,562996688168656916),(1382,122604070346814),(1383,572025879736934494),(1386,8781690634858913120422),(1387,170158797759864815615706548080821821030404),(1388,1013430327111630998),(1389,1148541614467629206),(1390,3837283095438514528273),(1391,508966136420106257),(1392,15301681193),(1394,7516905495),(1396,8560329696077853819015),(1397,1148541614467727510),(1398,170161456337575601869779096912309474443270),(1399,56631627399206),(1400,626471412470813050467133530206),(1401,954842291477291049),(1403,9445872500154369015956),(1404,153825243944818340661019213899207897399302),(1405,9076838540037124833391),(1406,9002970490149545255045),(1407,14942340133497879494722),(1408,13422633001),(1409,126452360929332),(1410,15301681204),(1411,15302459497),(1412,1867893),(1413,5192923331761572835450359744471250),(1414,454896551270432809),(1416,14315051745353585434628),(1417,4612172464368527310884),(1418,4169432588350818648072),(1419,508960089911697440),(1420,9445881522749001416894),(1422,69822679760918),(1423,69825498669118),(1424,123314603042287727034376258),(1425,4169459613798752714829),(1426,1130538760830238870),(1428,53332421550112),(1429,53332421115933),(1431,463901001544704022),(1433,88514310144016),(1434,140752589652175),(1435,1153060606586691772),(1436,522468140417458196),(1437,34088551628819),(1438,77380587633871627314897093),(1439,140204712829085),(1440,1010193228122421060965390368800),(1441,522470889196527684),(1443,572010485097603104),(1444,9335151509363719110844),(1446,4169459613796068098093),(1447,77380661434362020106969276),(1449,617050326775963684),(1450,2150187981331801415933833607741446),(1451,3837386691973973729321),(1452,69826371133495),(1453,7674777890300112208007),(1454,7933032307332180639879),(1455,311994441502579288907440308268),(1456,1148536116574019785),(1458,42041784819391696973237511897744130128),(1459,69822679752751),(1460,1108007568553951255),(1461,391843407506776071),(1462,1144034165945630846),(1463,62871559003799854209179781),(1464,1148557009710989502),(1465,1067415241476603984),(1466,9408852910117603582087),(1467,8523595835),(1468,8523620411),(1469,62129588469840),(1470,454892702778294292),(1471,4685981960860727042128),(1472,33539064520742),(1473,981901280825409620),(1474,9445881507353221210272),(1475,572025879736918076),(1476,2576170584952838601561957374214188),(1477,309520072655024972648218460188),(1478,53331683303456),(1479,17614096554156082120650568836170743836),(1480,73752592523266985237602357),(1481,1153024870512328767),(1482,153825243944835673332837173212984465571846),(1483,68727262240860),(1484,38387564205356125449019433),(1485,30239724191766),(1486,563013731270230075),(1487,563013731270221853),(1488,9408965508355497582782),(1489,4169432591651031081001),(1490,69827176046639),(1491,8560329692229227577479),(1492,69825296998447),(1493,1148557009576886460),(1494,307042983687519092713074475052),(1495,85767611662357),(1496,1040453574143418569),(1497,40545916528959928319303275651009159238),(1499,522476387627212836),(1500,1026906483659022357),(1501,247725470584791078),(1503,1026940575633997924),(1504,563013731270139949),(1505,1148557009039884445),(1506,121502545084448),(1507,468430992672219143),(1508,139653412798569),(1509,860214),(1510,109411541114965),(1511,436891499951816733),(1512,3837386691975785865248),(1514,105007051849766),(1515,4280131071041889673284),(1516,126459139350633),(1517,4280113054993441464356),(1519,69826371149918),(1520,141295700902000),(1521,69825297080375),(1522,70125114011554672592740437),(1523,9003002018100078477460),(1525,15302156393),(1527,4612235521360849674285),(1528,15435898932),(1529,6571787943898795526732278374400004),(1530,4612172464368527114300),(1531,3837359659931050491912),(1533,36876517584275186922176533),(1534,468396903785209861),(1536,1040449725718405270),(1537,69827377766462),(1538,743151116342337544),(1539,118210788319255),(1540,69826370846779),(1541,623995532539951397781544075412),(1543,77380587606841232384024780),(1544,47832447107091),(1545,2271899778577775274351287710793772),(1546,277332120402588641210264829996),(1547,12064648055249806393410),(1548,2150187984959095415146879673450502),(1550,981902380337037398),(1551,9408947493957323702462),(1552,7859249836836194402440),(1553,522468140417458244),(1554,463926292258414633),(1555,1076480171736342663),(1556,563003286043754525),(1557,122408425186410819356295234),(1558,119688342092277903713206338),(1559,7423673909982550660257605573017646),(1560,4612194982366664065072),(1561,1008921229187940551),(1562,8302016732800856170608),(1563,1134960438653132854),(1564,37783101295547713162223684),(1565,119860593524848),(1566,563013732344234075),(1567,70126110207819738898301060),(1568,9076843046387410583686),(1569,8560293666731079549064),(1570,1044949476249747589),(1571,70126110207823587592184006),(1572,4169432575154531385361),(1573,77380661420849021262217422),(1574,1139532216055480360),(1575,7674750867053080666247),(1576,8523395679379461947524),(1578,66498484090639526938181777),(1579,906210194015744717419274641447),(1581,1153061706366836926),(1582,53331616145440),(1583,12027664488512367419431),(1584,277331515718200808123054522372),(1585,64987548235618360952504452),(1586,9408979022453518598306),(1587,463901001544548359),(1589,140202431144134),(1590,1076486768202145926),(1591,119859250946199),(1592,53332488675360),(1594,9445746397715132653728),(1595,990909029164556421),(1597,1148557009711120574),(1598,508960090515644448),(1599,8117414157133615825029),(1600,4169450606599229276177),(1601,7785431311700773118084),(1603,15089819494550180372486),(1604,1134976931394469928),(1606,8412219760150428590100),(1609,572019282331623472),(1612,572019281593180192),(1613,572019281593180189),(1614,53332488675408),(1615,486444288650321940),(1616,508960090515800137),(1617,86321663098920),(1618,53332153073696),(1619,1108003720128938134),(1620,88521222455312),(1621,1108007568822427783),(1622,572019281391935567),(1623,5963285945831363350983996258435077),(1624,9003042553245503996105),(1625,436899746758762513),(1626,454914145604149268),(1627,4280153591239049781284),(1628,69827377872958),(1629,563003284634443793),(1630,127008023060627),(1631,1148536116775346377),(1632,122060220784775),(1633,1098999269653364869),(1634,9335065932723455115348),(1635,1153045214430617760),(1636,1031441426750709908),(1637,1040457422299799716),(1638,139652338819167),(1640,68725987008541),(1641,62128917299217),(1642,2576128490155799620174094440783916),(1644,9335083949870810767524),(1645,423386197889835030),(1646,139103322226908),(1648,995412629462950000),(1649,14905446626656480772125),(1652,53332622778385),(1653,4280086022948169146423),(1654,1008928926910300366),(1655,544759511306622050728527675525),(1656,8523538487),(1658,8302025743298712903840),(1659,9445881514501254799550),(1661,522450546083667988),(1662,4612208465124576698388),(1663,454892702778335252),(1664,567040920708928434249730523196),(1665,1040449725517054102),(1666,423386197420032007),(1667,468430992672546863),(1668,9445696852070775922783),(1669,85771571437601),(1670,53332622876701),(1671,1153060607929000143),(1672,896273505350877192),(1673,1139534415078768788),(1674,9445746397715132317841),(1675,1108003719927685270),(1676,69825498677277),(1677,1098995421161300116),(1678,1148544913002610895),(1679,1013427027905642644),(1680,1108007568553951367),(1681,130307430326444),(1682,69825498619933),(1683,109957673000977),(1684,309522188570411273565680205885),(1685,4685981958661636603942),(1686,74357461319990176701268134),(1688,562982942461566996),(1689,671100120179580978),(1690,1139528917520589001),(1691,633901773896676366565523292332),(1692,563003286044188752),(1693,508967238280806473),(1694,1031442526463664276),(1695,9335178535359059173437),(1696,508963937866604583),(1697,4021858626415561875526),(1698,9261373532570748764310),(1699,572025879535558743),(1700,1031444175731146949),(1702,7268485594932174037033),(1703,631425892711165841502454333512),(1704,75566055071188231870718099),(1705,4612194980716322660393),(1706,73753035317191154398240964),(1707,7674732831760427630725),(1708,20605326119329653072614739004164243522),(1709,633901773712100817444185284756),(1710,51683154124822),(1711,122060220211335),(1713,3099179116718851170310),(1714,279253417023889449),(1716,9445881507354093740192),(1717,1040455223679312073),(1719,571987392802971689),(1720,2576128491667288936085707345477676),(1721,454907547729051716),(1722,17614238568165740544017971682778382365),(1724,53332622811168),(1725,17614238560735380151456110419145769004),(1727,1144037465621504206),(1728,1144037465621504199),(1729,1008923424519667808),(1732,1026938368556441637),(1733,2150158272886700134584118252052486),(1735,19275834343267866352692088810019897350),(1736,4169459613798484222000),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1740,3837359664329499680836),(1741,9445588753034396278929),(1743,572013781216305199),(1745,140752589652176),(1746,262463237855265752723526688774),(1747,999917325514866823),(1748,2150173130585465956269840052797468),(1749,549710364806472495737670254724),(1750,65894242622850078675615876),(1753,9371509003175722450964),(1754,21104029996757394931255398484823957557),(1755,4686022496006420889679),(1757,454896551404675113),(1758,633901773896676366566530130124),(1759,139102919499972),(1760,119687567288493311217205314),(1762,463901001746030614),(1763,120960574890117),(1764,8117526773515532419205),(1765,51682885550135),(1766,4612208489316181753876),(1767,37783101295547713161920529),(1768,572025878663061566),(1770,122604070346807),(1771,60482389106810409663770859335569694761),(1772,4501528025423814213651),(1773,3837377660034230853640),(1774,9076870068535266394247),(1775,60150036978055297937506438),(1776,633901772789443812001715757097),(1777,463904850171043881),(1778,900776556631875639),(1779,53332488618001),(1780,436895898468065297),(1781,69825498677328),(1782,75566940622994009411387555),(1784,109408320004134),(1785,69822679662614),(1786,9039976579837755703462),(1787,572013781216305193),(1788,572008833883758630),(1789,7268503610982702424105),(1790,1139534415213011140),(1791,463918594066391081),(1792,1139534415213011077),(1793,3394583752918373408805),(1795,4280113054993776877613),(1796,1044949476249747601),(1797,1472713363241877508),(1799,4280099542543949438981),(1800,9335061429123894853728),(1801,563013732344225877),(1802,743157714217508914),(1804,4612194981816908029993),(1805,572025879938302012),(1808,309522188201359284755134529580),(1809,140202833838288),(1810,117107921231941),(1811,1035941177416278159),(1812,9003074083391570214949),(1813,563003286044237904),(1814,563013729055580196),(1815,572024229798355023),(1817,1643872141999194156),(1820,85768416952353),(1821,36875705900513246224834593),(1823,468400752277233669),(1824,508966138500735047),(1826,563013732344258651),(1827,563013732343963701),(1829,508967238012370989),(1830,8275502925988131246486228056948781),(1831,4501284810151336255514),(1833,14610298719827592028177),(1834,633901773084911518938060529685),(1835,37783433390990833404936269),(1836,468426593351049284),(1837,262474118076930293647676858374),(1838,1134976932871233628),(1839,990909025943101573),(1840,139104060448925),(1842,3837197511650619736100),(1843,121502545199133),(1844,139100904931356),(1845,1144000075715584033),(1847,14610330271413866733609),(1850,119688268305299409180672066),(1851,727940178934492593807220351012),(1854,69825297096763),(1855,168797668231353642107220548741203415629852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c155808113b1 0x15442a98019003a 0x145c289819905f6 0x2c745b642fb8a06) (w 0x2764253810f0aa6 0x20418f832104f2 0x6400e8013009e 0x145c28981990dde)) (q (w 0x26fe17d86bd0a06 0x21b43f58c491171 0x37cc45149df9152 0x73c2e789df149a) (w 0x43c09089bb1882 0x129c254840d0d32 0x15441bb86cd0b06 0x1c9c17d86bd137e))) (q (q (w 0x301454c42fb8332 0x2bcc2f98ddb1202 0xf841ee806f1212 0x2e0c43a87f31122) (w 0x15346638da311d2 0x26fe39381990afe 0xf841ee8a991771 0x6bc40580a9161a)) (q (w 0x1ac442f829301f2 0x277e16382e304f2 0x331c4ef80310899 0x15fc2a68da30e4e) (w 0x277e4df87270332 0x2ebc3d389871161 0xc42fa82e31172 0x13c454886d0fd6)))) (q (q (q (w 0x368c20f8cc713be 0x1c9c0cc857f0a9a 0x89c5c447a7937e 0x7f45bb87110c7a) (w 0x8f41368adf0e26 0xbcc03784bd113e 0x1fa42fa83c90062 0x228c435888f017a)) (q (w 0x154c3d3889b1112 0x15fc663852b0a9a 0x1c9c0cc809305f6 0x20c405e844705f7) (w 0x15fc2a68cc71b46 0x2b224c3c7270332 0x37e404381cf0d7a 0xc7c19182f31bc6))) (q (q (w 0x5240278b6d078e 0x111c3248019003a 0x15342a989870f4e 0x368c2bf8cc70a56) (w 0x21e23587270332 0x129c35d86bd0555 0xf1c18f83211b56 0x15d43248019003a)) (q (w 0xaae28185130882 0x75c08882c90b65 0x6c450282a510be 0xbcc50e81b5036e) (w 0x2a45b6827901f2 0x154c2448149009e 0x66404985830aa2 0x145c28984d90e4e))))) (q (q (q (q (w 0x26ec37c44898a06 0xf1c204840d1396 0x15d415582fb0352 0x21c281851308d6) (w 0x12242a886ee8557 0x1c9c04382ab0b06 0x345417d40878332 0x143c66288450aa2)) (q (w 0xaae04381990e4e 0x741e3831d1bf9 0x111c3248b830032 0x26fc0a0844c85f7) (w 0x15fc663854d05f6 0x1c9c04382ab1b46 0x1a044c540878332 0xbee2a6874a8557))) (q (q (w 0x25ea244c6810a39 0x1aec095451d85e6 0xc2e18584ac8257 0x7643c38c07054d) (w 0x9e418586bd0fbe 0x30ec0a480bd128a 0x183c0958b6d009e 0x6400e83c70642)) (q (w 0x24bc17d8aa70026 0x21e3938199010e 0x4ae35186a51121 0xe1a185c68b1649) (w 0x19ac37843878ce2 0x13342ae45758dda 0x1c4a266c4a9095a 0x363a2d9c5390c7a)))) (q (q (q (w 0x227a324c61b0c26 0x154c304467198fa 0x1fc44746098d76 0x143423f46ed8fd2) (w 0x1adc46b8d490df3 0x251616889808f4f 0x260618f8321094d 0x2de2ba80b70dcd)) (q (w 0x261e45682b31155 0x18a2277c43309dd 0x2c8a4c5c7730f96 0x1b0c2ad49bf885a) (w 0x21447f49cb8d8a 0x38a414849df8566 0x3a465880ed0d32 0x1bac37484d90c22))) (q (q (w 0x172a4f7c3410d6e 0x1af41b881a9035a 0x155c05e49fd9092 0x2143e64a098ab2) (w 0x14141e347cd9126 0x6b40d48ad4941b 0x117c35a81aa9433 0x283628a8a0c947f)) (q (w 0x36a21e6c3d30799 0x1b3c51f4a5d87b2 0x297e36a8dec947f 0x2192530c3711431) (w 0x15d2536c7f91542 0x59253ec48109b2 0xc4224a8b8a22 0xc942cc8a7c9533)))))) (q (q (q (q (q (w 0x2a7635d8a3e94fb 0x173c2ef871d1081 0x1caa38ec1ad034e 0x3e43cb472b8d46) (w 0xcf431585b08f2f 0x2a7e35981ad034e 0xf1a568c465078d 0x4f2569c5570ab2)) (q (w 0x39c1e3413d8a2a 0x852569cad30d76 0x115c23a421581e6 0x115468389b095ab) (w 0x2b7e42d883b0cf2 0x284c23a84e91cfd 0xa5c157822515be 0x9e442d883b10be))) (q (q (w 0x1c745ec4ae38d62 0x33f400f471d8b6a 0x2bd6169801e95cf 0x6c07689c315cd) (w 0x1efa573c0170022 0x5c008801b165e 0xc2f0882c961f 0x212408d8b0e9637)) (q (w 0x17544164b2384f2 0x6c4208d3d0f82 0x1c7435280170022 0x12b42ac837e8bab) (w 0xe0c587810f1306 0x28fc4328ae70baa 0x1a9413c85b50d76 0x443e28b2308be)))) (q (q (q (w 0x20b238ec0170036 0x21a41798a3f9bc6 0x2b9c2ea471d8e3a 0x15ac0b985728bab) (w 0x14c471d8b2895cf 0x214c5908adf0d86 0x13a455c877315ce 0x176413c885b1076)) (q (w 0x283256fc2ef05d2 0x15fc38d8583081a 0x74c40487250aa6 0x9e456f8a67109a) (w 0x218438e8b1b0fb6 0x28fc17987d705ce 0x299e00880170036 0x299c432872305b9))) (q (q (w 0xb9c17987d70d76 0x1c7458d87db147e 0x84400b80110036 0x17543e242dd8b6a) (w 0x9e400b80110036 0x10241bf45d58d4a 0x143421e83c68e3b 0x28fe2bf85830a02)) (q (w 0xf1c533c50d1549 0x1c9451f85550a9e 0x20c416e80f6947f 0x15ac21287d885bb) (w 0x4400d85d509d2 0x372a2eac2dd002e 0xb742ea884906c2 0x2a9629d856a8bab))))) (q (q (q (q (w 0x2f7a56fc6390fb1 0x76409b85bf07f6 0x17843ee82dd0c82 0x5c00d80110f7e) (w 0x2a7c2ea8864961f 0x1f6c56d8ad3109a 0xfcc1a9836107f6 0x43c4208b0f0fae)) (q (w 0x7644098279054e 0x1f743df8c2510a2 0xb7400d80170022 0x175656f85c286c3) (w 0x17840ec82dd06c2 0x5c00d87dd0f7e 0xd5c2ea43618022 0x1f740ec85e106c2))) (q (q (w 0x4400d82dd0f7e 0x154c2c142dd802e 0x69c53a43618e4a 0x17562d58633035a) (w 0x17341bb8ad11421 0x6a400b80110036 0x2dcc2d84a11835a 0x216c41d815094eb)) (q (w 0x4400d87f882a3 0x212c4324a9f802e 0x54433c832f153e 0x82c2ea4151892e) (w 0xaea2eac1ad034e 0x1b413983931522 0x1e8455b87d30f7e 0xd541ae84ed0f4a)))) (q (q (q (w 0x125c22c849b0ad6 0x20ec0d681a712da 0x1f1435b842f10b6 0x6c00885ef0006) (w 0x5460a88851002e 0x6c0a887f910c9 0x204a0a8c0170022 0x6c3e087bf10ce)) (q (w 0x19fa139c0170022 0xc6c42f82790dc2 0x1adc5d988130922 0x5544e182730b22) (w 0x13c427684dd1012 0x1a7c3e2856b09b2 0x2a7c43285ef0006 0x6c0a8811d022a))) (q (q (w 0x3dc21780170022 0x270c05a801e822b 0x15ac26c84831026 0x117c07b842f18fa) (w 0x4408a87db0f8a 0x1adc08ec0170036 0x5c00d80110f8a 0xd4c4f885b082a3)) (q (w 0x2864139c62b02ab 0x18d442a86bd1422 0x263c4348b650c6e 0x219440486b305c6) (w 0x15ac26c84e909d6 0x10bc0d681a702a2 0x6c00881150fb6 0x21520a8c5ef002e))))))) (q (q (q (q (q (q (w 0x2d9431b86351432 0x28124b6c98f10d2 0x1f7c64385bb15c6 0x18d41fe85cd0766) (w 0x6a400b80110036 0xd4c42d883b035a 0x1ddc50a826e8b77 0x1c345b387690ce6)) (q (w 0x2cc5e1886917c6 0x19846c886110c2e 0x25b434088130b76 0xd4c404804d05c6) (w 0x13ac26d8b1510ca 0xcac0508a3709ce 0x31f408a87db10b6 0x5443e0856b09b2))) (q (q (w 0x17bc00b80110036 0x1722059c42f01ee 0x26c442a83f30bfa 0x91431a8e4712ca) (w 0x184c334866110ae 0x219440984ed09ba 0x20ec0d681a90d6a 0x1f04217838310b6)) (q (w 0x47400b80110036 0x1a842b580b30f8a 0x10bc2f781510f82 0x2ce00b801b0022) (w 0x391c41841158a6e 0xe34194811d9362 0x117c35d84a706a6 0x14f443481150fb6)))) (q (q (q (w 0x198442b8401048a 0x1a9c3098e450cd2 0x4400d87c10bca 0x10bc42d883b002e) (w 0x45643280b30a56 0x20ec37384ed0239 0xd4c253411d90b6 0x18442d88325071a)) (q (w 0x1adc29581ad034e 0x6c00887db08be 0x265c08e4151802e 0x2cc21781510dd2) (w 0x6ac35f85d50b9e 0x6c00887db08be 0x1a7c08a86b7002e 0x352453a411d90ca))) (q (q (w 0x6b40d383f30802 0x14c408e426f8d6e 0x117c0d586d504de 0x6c00887db0d76) (w 0x1adc2ea85cf002e 0x47621780b3022a 0x54433482450cc1 0x173c059842f023a)) (q (w 0x443ed86bb0baa 0x45435b80170036 0x18446a485b0823b 0x297a0a8c6610c9a) (w 0x542137c3bf0772 0x1adc0d681a70c6a 0x2cc29b811c82a3 0xbc42ad8d3a823b))))) (q (q (q (q (w 0x1f7c31b8cb905d6 0x20ec00b80110036 0x17322ddc86910ca 0xee432b863302aa) (w 0x1af40d586d9077e 0x14e43ed845f0b76 0x474434852f0a6a 0x45435b85d50b9e)) (q (w 0x5c008801b0416 0x8440d681a9034e 0x2cc07b842f042e 0x284416184a6822b) (w 0x1ad429582110d7a 0x4540d681a719b2 0x21a429a87db08be 0x5c00d80110166))) (q (q (w 0x55616e87de823b 0x5c008801b023a 0x2a740428848823b 0x85e1758c088423) (w 0x18dc2608d3b0f26 0x10bc41d87df0b12 0x21a429c852f01ee 0x84408e87c10bca)) (q (w 0x4400d80b3022a 0xbc43c942c3802e 0x16ee3878d3b05d6 0x16ec31a85fd0b8d) (w 0x10bc41d81ad0352 0x1f0429c852f01ee 0x1af40d586bf023a 0x14d43ed845f0586)))) (q (q (q (w 0x2cc1c1821110d2 0x1ad400b801b0022 0x8c6cb4115822a 0x286c65a84571462) (w 0x1ab45a1885b1076 0x28dc02680b31cb2 0x1f0419585e50726 0x211400b80110036)) (q (w 0xda208ec42f022a 0x139c3d2879b05ba 0x39641c9804d023a 0xcac0018b43146e) (w 0x6c3e085e50d5a 0x216c41d80170022 0x45442280b3085e 0x17341398a10823b))) (q (q (w 0x18d431b88550d7a 0x21a429c85ef1ab2 0xacc35987db131e 0x13a4404886505c6) (w 0x136425a84e709d6 0x69c00b80110036 0x10bc41d81ad0352 0x164408a88450166)) (q (w 0x25ec4094115823a 0x4400d8ae702e2 0x258a08ec573002e 0x4720d5c3270c32) (w 0x45405980f7085e 0x298420b8bb08167 0x1f6c059884102aa 0x5c00d80110ff2)))))) (q (q (q (q (q (w 0xb1c42f881281ef 0x3b431886ff0fba 0x141c36888e1136a 0x34d435a80f7078e) (w 0x1f6c05988410416 0x5c00d80110ff2 0x45660b836481ef 0x4762df8c5f0b79)) (q (w 0x1c8c6358745078d 0x2d64434420b8c9a 0xb1c404818f0416 0x219c4fd80ed01f2) (w 0x1f043ee8831036e 0x29842fb86350f7e 0xb7442a89fd06e2 0x1f6c07b88450d46))) (q (q (w 0x4405988410ff2 0x4b207bc0170036 0x1f14589832509b2 0x17c46a981b70f52) (w 0x6c00b80110f7e 0x2a644fe420b8c26 0x69e0d385f71996 0x204c169820b1011)) (q (w 0x69c3e080f710ca 0xb7442a87bf0be2 0x4400d80b31082 0x2334418420b802e) (w 0x17c40d387c10416 0x210416e88550f7e 0x5c00d80110166 0x30f2059c0f710ca)))) (q (q (q (w 0x1a7c51740f789ba 0x84628884808417 0x2faa139c55314dd 0x35a2161c5cf0baa) (w 0x1b0426c88690e4a 0x213430988d50de2 0x20b22ddc6a30166 0x5c53645c78be2)) (q (w 0x21a43ee80110036 0x1756008801b002e 0x214435b826f02a1 0xf1a0a8c6610c26) (w 0xb0a137c50d0a02 0x160a161cbeb0d6e 0x1c94711826f0aaa 0x102469643c78332))) (q (q (w 0x542318c1ad0352 0x18c41be85cd0c6a 0x215435c83c7083e 0xb0c0cc8a3f05ba) (w 0x2cc42681ad0352 0x443fc88650916 0x5462ea80170036 0x54442288230005)) (q (w 0x15fc3188a0c82a3 0x1c942a986bb06c2 0x219452c8809032a 0x440a887db1026) (w 0x2cc42680170036 0x5443ed808702aa 0x4400b80b3109a 0x9ba0aac8450036))))) (q (q (q (q (w 0xd8442a857f0c62 0x55439282dd0332 0x2cc42686bb0aa6 0x6c00881510fb6) (w 0x14743ee4155802e 0x6a66ea8a6f021e 0xad42288db508e5 0x45c08884ab15da)) (q (w 0x150c2a5897b021e 0x69c3e1895d05e6 0x9e4360885b1076 0x1a9435e81a9108a) (w 0x5c3ed88691baa 0x36d20d3c01b0022 0x184c2dd8a551b6e 0x6a442281a70f82))) (q (q (w 0x219435e86c10fba 0xb740cc808710aa 0x2cc426885b1076 0x5443ed85c71026) (w 0x6c008815510d2 0x27342cd4011802e 0x5e23c867909b2 0x6aa00dc6190dcd)) (q (w 0xbcc3ee40b389e6 0x55635b848482a3 0x172c2e2825b0cad 0x6a63608a54834f) (w 0x1e6c08e41ad89d2 0x17743c3426f8f4a 0x18dc5ac87dc8587 0x36521bec6bd0fbe)))) (q (q (q (w 0x32e43e8837d010e 0xef435e87df0c6e 0x54400883b70786 0x1c4c57d87de86fb) (w 0x43c258852b13ae 0x9e450282a5039e 0xc7c19188130fba 0xdf40a880110642)) (q (w 0x235c24787e486fb 0xf0c20f842f086a 0xedc1de831f063a 0x237c50343c78022) (w 0x1efc35985f10f82 0x2f0c409898f0c22 0x1f44054872305c6 0x136427484eb0306))) (q (q (w 0xf1c295856b0ae2 0xdf43eb85531b2a 0x441e183b7077a 0x12044e180a8891f) (w 0x15c426c81850b77 0xf1c295831d0ad6 0xdf43eb85531b2a 0x441e183b7077a)) (q (w 0x263a1e3c48f0f8a 0xf1c253448f9ab6 0x1aec0088321063e 0x27ba1bec37d0fae) (w 0x270c00f82d31452 0x1f143558cc901da 0x2c4c0768ab28b8b 0x1f0430981b7193e)))))))) (q (q (q (q (q (q (q (w 0x17c400187c50b8a 0xdf460e8321063a 0x441e183b7077a 0xdf460e87f90fa2) (w 0x441e183b7077a 0xedc1de83c311ae 0x14cc4d845c58022 0x15c412284ed09ba)) (q (w 0x171e33086690ae6 0x29c416881bb02fd 0x17143df417f8d5e 0xcac14241bb9026) (w 0x28cc33b8abe850b 0x395c1238d708b8b 0x26c22eac5c309a6 0x139416682d50872))) (q (q (w 0xeb40f0463189f2 0x13942dd43ad86aa 0x2bd440945bb89b2 0x15aa357c47f0a22) (w 0x1d1621786d98a5a 0x2efc35b86af1b2a 0x1b0c2dd8a550dd6 0x1f1434f8321063a)) (q (w 0x1fe43e885ef0006 0xedc1de837d183a 0x16ee0dd80110786 0x156c1328d4103ed) (w 0xc6c33f82b10f7e 0x1e440d78027091a 0x14cc6e086b70b62 0x15ac5df86110c32)))) (q (q (q (w 0xc8c52a86eb0dce 0x1a7c18e83130f76 0x1f442f780030f8a 0xef41be8c1d0ff2) (w 0x16ec00883c3076e 0x1f72357c1bb085e 0x366424d832f02ee 0x1db44d8856506aa)) (q (w 0x19a472382450b8e 0x1adc3e086130cc2 0x2a453889c3090e 0x136427684f11026) (w 0xc4c3dd842f0d5e 0x1f1434f8321063a 0x1fe43e885ef0006 0xedc1de837d183a))) (q (q (w 0x16ec0dd80110786 0x7c16988d48153 0x120435b81070f82 0x204c3fc87d108fe) (w 0x17bc00187c50642 0xef41be8c1d0376 0x4418e83c3076e 0x144457a86ea8627)) (q (w 0x3654409831309b2 0xc3e2869f0152 0x30743fc87d10bde 0xf0c1db83bd06fa) (w 0x16c2054c1bb0022 0x184c5df86b71c2a 0x7c16985750c22 0x1f1434f831d0646))))) (q (q (q (q (w 0x1fe43e885ef0006 0xedc1de837d183a 0x19dc0dd80110786 0x10bc64e401f8152) (w 0xef41be8c1d0376 0xc4e00883c3076e 0x270c18982111b29 0xc3e2831d003e)) (q (w 0xdf460e81bb0bde 0x441e183b7077a 0x2f0412280b6803f 0xc4e36f86610cd2) (w 0x2acc00fc01f1025 0x6ec2f780030f8a 0xedc1de837d183a 0x34cc008831d0786))) (q (q (w 0x19dc00f86e11026 0x1fe43e8869f0152 0xef41db837d183a 0x348200fc0110786) (w 0x153469040a98aa2 0xcbe0cc89928377 0xdf61cf8d550975 0xf840e380350745)) (q (w 0x8d625d85a9046a 0x1dcc2ad82d50dd1 0xf0e08484848747 0x348408f89eb0645) (w 0x1a64342868d0956 0x36dc31888d48647 0x121e30986c1141e 0x2c54720804d1831)))) (q (q (q (w 0x139c26d842f146e 0x295c58645bb8656 0x18c66668c288b8f 0x18642b582fd0805) (w 0x25443f6842f064a 0x332c2c688fb0b62 0x1adc30888e51296 0xd6c68088fa85fb)) (q (w 0x25045e48a2b0b82 0x221c0db893705fa 0x19d433988e51296 0x89c0d786a50dd6) (w 0x3b407a80ef0aea 0x2e7c48681a31b66 0x1a942788a5905a6 0x1ab40f3847285fb))) (q (q (w 0x100e1aa87a083cf 0x170621484ed0ae5 0x31da2d2c5a50909 0x103c06046858086) (w 0x68a357c1930196 0x1a940d7868509b2 0x1dde4d484a88ed3 0x15346a486f916d9)) (q (w 0x1be635b845f0aa2 0x6bc451899f1179 0x243469e87bb81da 0xc3411980c68f83) (w 0x66409785830102 0x35244e88379082a 0x1be428084a918a2 0x169468d848310d2)))))) (q (q (q (q (q (w 0x20e42d385a30f82 0x1eec22f84850086 0x2542063c90d0d6e 0x19c44385f5162a) (w 0x289c4024233825e 0x8cc0c1819711f6 0x20e424184d9064a 0x1adc22f84850086)) (q (w 0x24343e087bb11f6 0x3522063c0c71256 0x314425684c50822 0x12a2119c6bd08be) (w 0x31021bcc413082e 0x1424009406180c2 0x31bc0ae45a38a36 0xb4c4148509031e))) (q (q (w 0x83411889530346 0x121445181c90d6a 0x1a14021803f09b2 0x1a8422f81af1072) (w 0x2a320e5c1cb126e 0x4a2d2c6bd06ee 0x169e342850d0a02 0x12aa37cc0c70399)) (q (w 0x121434084ad1b02 0xfc021845f0d0a 0x31c0e585610df2 0x15443ab46f9921a) (w 0x117c01f85a7090a 0x10c0e645a7839a 0x72c37c892b0b4e 0x15ca063c0c7121a)))) (q (q (q (w 0x169e41481cb830a 0x1be60b284cb0285 0x15d23abc2cb0b2d 0x15d205bc0b7029a) (w 0x228a3ddc2d50c36 0x1f060d780ed0522 0x61c47d842f0ee9 0x15b42b582c10596)) (q (w 0x13640a1823f0346 0x59426581fd03f2 0x87411889610fda 0x7340e38829041a) (w 0x6bc4a582fd0076 0x2144a988870d3e 0x4bc03388a30287 0x31c48e890d199a))) (q (q (w 0x2dac29441cd9256 0x22f417e899f04f2 0x6bc0e680211146 0x24340428953110e) (w 0x736063891d1256 0x228c08382fd1051 0x31c48e808512a6 0x2dac6b1423f921a)) (q (w 0x267c13c814304ee 0x221c0d788bd199a 0x2144a982fd047e 0x48c48680c7123a) (w 0x8fc0e688a3018e 0x18c441441439256 0x24ac0a18183031e 0x31c48e808512a6))))) (q (q (q (q (w 0x2a2c4144143921a 0x8c445e89fb05a6 0x254c34f81af038e 0x73601d8199010a) (w 0x144441482d30ed1 0x2144a981cd0d0a 0xb4c3e041cd923a 0x228c0e681071052)) (q (w 0x247404289530286 0x4ba063c90d018e 0x50e03381ed114a 0x1d420e6c3cb0671) (w 0x153407342318846 0xbf61a183c2847f 0x34a21e1c5090905 0xd2c0a945298ce6))) (q (q (w 0x846083821082a7 0xa42318c5110af9 0xe02342c221043e 0x44e006807d0226) (w 0x1d4627488530ae5 0x204a3b4cc2b0ee1 0x1f06019810300ee 0x149a3e1c11f0959)) (q (w 0x4a3e2c3b5077e 0x2f2307c60f06d6 0x1f5e262840b07be 0x2f23f2c3471a3d) (w 0x33ba3fcc4470882 0x4ba404c3b90a2a 0x97c0524823820a 0x20ee31e873284bf)))) (q (q (q (w 0x2106090811f1025 0x1f421f872113d9 0x214628c847e8e43 0x1df461686c71505) (w 0x9ba42bc7990f36 0xda2137cb1717a2 0x17cc51b8b1500d6 0x184c0f2485b885e)) (q (w 0x2c0c2a4899c83cb 0x219624587cd1142 0x156c4d88bef1925 0xbd417685430a96) (w 0x1a7c65c8e57159e 0x178444d888b0d82 0x227c581889910d6 0x21a404388a090d3))) (q (q (w 0x2f2432c8651126 0x174444c4869913a 0x165a452c35306e2 0xbc406d48d784fe) (w 0x14d454048e585d6 0x215c08e49618a56 0x17cc135866892c7 0x264e31a899c92db)) (q (w 0x265e44a89c506c1 0x38425584cf0d35 0x39434d40e181ba 0x120c24284c90466) (w 0x1af435b845f01c2 0x17bc44f40e18b1a 0x1f5c1cf4233911e 0x26d45f88bb106e2))))))) (q (q (q (q (q (q (w 0x26a62e782330682 0x2c124e1cdc71081 0x3c07049a99352 0x195c109828681c3) (w 0x133c50485cd0d36 0x117c0328d2106f6 0x204a032c3b90d7a 0x20c4070806513d6)) (q (w 0x1962c686b708be 0xdec070c8410959 0xfc08186bd1026 0x346c23f83eb0b62) (w 0x117c03280bd1a92 0x210201fc58d0d6e 0x117c01f8d1713d6 0x260a01fc6bd0d6e))) (q (q (w 0x32ac1bf40659412 0x32ec3f4421398d6 0x97e20d825e899f 0x273644980031121) (w 0x1f324f5c6b7069d 0x107c6f549ed810e 0x27be4f6889509b2 0x228c35d872313e5)) (q (w 0x1f5c3e6840d13de 0x136420f81ca93df 0xf7c05e850b101a 0x1bbe4f786ef112a) (w 0x27be21e8d6b0179 0x10f44f8cc9d1129 0xf7c26c841f017a 0x27f63eb8bb11126)))) (q (q (q (w 0x224c4fe850113e1 0x1f5c26c841f1762 0x148426384a693fb 0x224c35e89ef06e2) (w 0x1f5c4fe88910006 0x27be41f86ef07be 0x19f422b8597054d 0x165c5cd877093fb)) (q (w 0x27f456580f10e6a 0x1eec1c8886b00d6 0x22241a98021173e 0x39c253810f1082) (w 0x203400188930d7a 0x140428284c71122 0x107c44d888b017a 0x1a7c1ef87d709b2))) (q (q (w 0x1bbc450889f107e 0x13ba078c9ef111e 0x166444b858d1bea 0x7f455a8669039e) (w 0x21ac136806f03f6 0x102422087e9113e 0x20fc20f80f1081a 0x3272078c9ef111e)) (q (w 0x225426c8a11883e 0x1af425f4a1981e2 0x148450c88931437 0x3c42258c33077e) (w 0x27bc37783df0fae 0x21041cc84a881e3 0x1adc19181090976 0xf7c3eb83411a7a))))) (q (q (q (q (w 0x1c7c31a83d08647 0x312c1a9830310d6 0x2dfc45186bb18d6 0xc8c44b86130b12) (w 0x22843eb841f113e 0x3c444c883f0dde 0x32e2181c4c9077e 0x228c191c2f31606)) (q (w 0x28661798cb893df 0x27be4448c6b13dd 0x129462588651145 0x16a40568896944f) (w 0x1a043468a0f0c22 0x2b603280e71146 0x312c514c30902b9 0x60c45181050112))) (q (q (w 0xc0c2b9896f0a4a 0x102420f8895089e 0x129444484cb0992 0xe6426380ad1082) (w 0xf7c418860f072a 0x228426c80f10fae 0x15dc51343038dde 0x132426380ad0606)) (q (w 0x102430783950732 0xf7c3eb84d91062 0x2b607886ef1142 0xf7c21e89ef0179) (w 0x1bbc45080f1015a 0x31ac21f80bc8607 0x25bc0c388a30fd2 0x222418188950ae6)))) (q (q (q (w 0xf7c26c841f015a 0x369a056c6ef1142 0x2e4a086c71d021a 0x228c4c284d3058e) (w 0x199c130810d18d6 0x6ac5cf87bb12ca 0x14042828891101a 0x136420f888b0966)) (q (w 0x227c41f869f0fae 0x3c444c80ad111e 0x15e42bb86ef1142 0x6ae4b88700821b) (w 0x134c163877f0ccd 0x6ac45189851606 0x43405e89d1081a 0x136420f85770af2))) (q (q (w 0x227c41f83df0fae 0x22840788899015a 0x8a4472410d8dde 0x26145bf84d31112) (w 0x51422f87011146 0x30cc1df87c50a42 0x107c44d810d0896 0x227c41f83df09b2)) (q (w 0x22840788899015a 0x1bc43540ad8dde 0x1fa44478aab0722 0x140405e87f9087a) (w 0xc44883df083e 0x3c441f80ad1126 0x224c26c841f13e2 0x10240d540ad815a)))))) (q (q (q (q (q (w 0x162442540f1881a 0x22644eb889e821b 0xe660ec8df88607 0x38ca181c2f30605) (w 0x112e5d686270c8a 0x112c2d9863f0f25 0x112e2cd859f044e 0x15ac4488dfd1129)) (q (w 0x1f341e983cb0662 0x21aa252c3251142 0x166c25289b10366 0x26431f863d0f26) (w 0x1c4c5f1889b1116 0xbcc38886c70ce6 0x319a252c89f12ba 0x21044cd44c7978e))) (q (q (w 0xc5601583148993 0x2254292c4eb0395 0x1bfc37b82b90e4e 0x15de056841f0da2) (w 0x15e66ac8b031145 0x136c275880d1786 0x22540c3857309ce 0x10fc21e8a030fd2)) (q (w 0x222c05e83f3081a 0x107c44f8591107e 0x1f3405689b51122 0x37a415c45b38db6) (w 0x1a4c44a87e90dfe 0x16cc46c8443088a 0x224420f86b30aee 0x15de3e680ad136a)))) (q (q (q (w 0x13ac40687790af1 0x61c2b984e709b6 0x10f450187e9112a 0x2f41f9840d087e) (w 0x1acc2c8883f1116 0x26d4448841f113e 0x15e636d87cd015a 0x16ce31a8a031605)) (q (w 0x1de4451853d16ca 0x1acc41f880d0572 0x2244292889f0f9a 0x2252292c7cd136a) (w 0xf842bc852505f6 0x1f3420f80ad0aee 0xbec11588688a4b 0x1c5a2bbc7cd0e4e))) (q (q (w 0x15aa2bcc6bb0532 0xae434a896109d6 0x2dcc37e86f70556 0xaac21a86ec8557) (w 0x227c2928383074e 0x20fc4488577112a 0x1f342d986b3136a 0x1f3441885791146)) (q (w 0x189e558889e8557 0x189e3138e090fd1 0x183c15587231146 0x22542928831017a) (w 0x1bfa155c7cd0aee 0x236411586930612 0x228a115c6b30c56 0x1a4e39186459a32))))) (q (q (q (q (w 0x14f44518c65108d 0x1a4c0c28a430a56 0x224441882b909d6 0x1a4e35987cd136a) (w 0x228c2d98b591111 0xefc3598693131e 0x225411582ab0f9a 0x1aec3b5422b8aee)) (q (w 0x203432282ab8e46 0x20c4368850b098a 0x15de11584d90f9a 0x161c2c689631131) (w 0x222c235852311b2 0x20fc1c1848b1136 0x1f342d985610d66 0x1a4e44f8425085a))) (q (q (w 0x34d41a0860f073d 0x62406987e88ddf 0x148c349833d0ae6 0x22442b084d9028a) (w 0x34e41887cd0dde 0x203428f860f0c4d 0x34e41887cd01a6 0x147c0c4cd0d1019)) (q (w 0x1b3c155852b1412 0x1bbc44880d31146 0x14943e688310aee 0x21c44a40d38456) (w 0x34e3e680d30457 0x15e2292c7c10741 0x62444845778e46 0x14ac5048d351276)))) (q (q (q (w 0x20c439186cf0556 0x6264f688950f9a 0x14f441f87871111 0x34c2fb889910d6) (w 0x228c44f89ed112a 0xd4c2de40d38312 0x17dc12d85ca8313 0x195c35e83710b1a)) (q (w 0x1dc1d0425b8ca6 0x189e1b884a88b97 0x127c1d083e71679 0x1f4641449f8d0e) (w 0x1de425288a28ca7 0x1cac26c8565101a 0x4bc076888908ea 0x225c41f88310ca6))) (q (q (w 0x114434380d31612 0x1f3422f889108ce 0x291c4c446578306 0x2f440682b90e42) (w 0x1fa4420807b030a 0x60c32b84a1030e 0x119422880d31612 0x195e3e6845f1122)) (q (w 0x16dc13a830d1a6d 0xb8c21f83a106a2 0x2f1400345b7831e 0x1e343869501a6) (w 0x4141a888410eed 0x16dc3f48435000e 0x1a5406980bd0c1e 0x195c22f84650d0e))))))))) (q (q (q (q (q (q (q (q (w 0x20c43e684670ca6 0xe82003c18f05c6 0xf9c1f0810518c6 0x1c28f86ff13c6) (w 0x1a5406982e3031e 0x1f3423386530d0e 0x21044ec40079062 0x1caa1f3c45f08ce)) (q (w 0x138a2dbc12f01da 0x148c0518307061a 0xf46ab80cb017a 0x10d41d087e9067e) (w 0x16dc2508573083e 0x1194228868707ce 0x119c32986570ac2 0x1c40684eb1062))) (q (q (w 0x28e3e6845f1122 0x13ac05181970485 0x117c4488007101a 0xaf2003c6570f9a) (w 0x14f445140a384fe 0x1f34003822a8487 0x8ae5a3826e800f 0x2c2444b883f0949)) (q (w 0x2d84451853d01a6 0x27b444a8007017a 0x1332137c8890f9a 0x262437d88410d02) (w 0x1fa440682b90a16 0x22540c18187030a 0x31ac36883bf13da 0x1a0407042bd8f9a)))) (q (q (q (w 0x63c50386fb020a 0x1f3440682b90a16 0xa6c6de40e18da2 0x90a14dc6d11122) (w 0x211c451424398d6 0x90c1b888a5060f 0x34c44b87cd0a56 0x90e1df89ed112a)) (q (w 0x228c35d8a091895 0x290a1f3c371114a 0x90c1f380e1057a 0xefc00388970f9a) (w 0x34c137829b0da2 0x15b2070c9ed112a 0x136428f82439c72 0x14ac170862f0dfa))) (q (q (w 0x1aec52488470876 0x22944c688a30c6a 0x20c41a983711132 0xed40698897107e) (w 0x9be4f688950f9a 0x1f34295853d060d 0xf842fc839e8537 0xae428f8b370dfa)) (q (w 0xed414d8d0d101a 0x34d444880d304de 0x27b444a87cd01c2 0x9846cd87e88537) (w 0x18d43308663086a 0x1844317843b18f6 0x193c406851f0dfa 0x129c295855d1a1a))))) (q (q (q (q (w 0x20fc418829b0d7a 0x22441dc83b5000e 0x27b444a87cd1a6a 0x2222003c0e104de) (w 0x2c2444b883f094a 0x1c8c451853d01a6 0x1e4f68895000e 0x227a069c3b5119d)) (q (w 0xc9c5204007800e 0x9be1fe838c81c3 0xa6e29c84210e1a 0xe341c9804d06d1) (w 0x14e4210856a857b 0x25e11b809685c3 0x8de4b48b75065d 0xc1e2c180ad0afd))) (q (q (w 0x183a1f3c37b1a05 0x1f0c53780eb09a2 0x120419d88311386 0x117c24186890d02) (w 0x14ac18188a28943 0x48425684a90d76 0x341b988890992 0x149a181c88f08be)) (q (w 0x2b3445044a5831e 0x219444a44c9800e 0x226443583990a7a 0xe6617984c91762) (w 0x2714183830d1585 0x120c288813f041a 0x1584409810301d6 0x13260848afc827f)))) (q (q (q (w 0xed41df8415027e 0x1a4435e837f0e3a 0x117c25484ab0d02 0x225c243889e827f) (w 0x22841088155101a 0x21040928e01006e 0x117c44d888b027e 0x49472f40379352)) (q (w 0x42472f41259082 0x22844ae8888827f 0x4fc40981031a26 0x15442a680bd0a1a) (w 0xde22f80370a56 0xdc09083e710c9 0x1c94183403788be 0x2bac2a9812902ab))) (q (q (w 0xde22f80371146 0x1fa444784311bcd 0x49403c807d09b2 0x146c12141259082) (w 0x228c4c180650a56 0x4a626c845f12de 0x146440680650c89 0x117c09488a114c6)) (q (w 0x4a6444812509b2 0x1f440981030942 0x12b2121c88f0606 0x120434083251a22) (w 0x204c08181290906 0x90c4d4806708be 0x1fa42958ce88253 0xc1e12180731abe)))))) (q (q (q (q (q (w 0x1a0421881871381 0x4a403c84c90fd2 0x4a622f8243060e 0x2bac45183991111) (w 0x117c0948895006e 0x1f401b88948253 0xde0948841024a 0xfc0fe81b3112d)) (q (w 0x7642cb889904d2 0xa94154827f0502 0x4964d4889b1116 0xa740fd826d113d) (w 0x26a4435806f024a 0x222408788410042 0x10cc30986f2824b 0x226401f8897113e))) (q (q (w 0x21ac09282a703b2 0x4964d48889021e 0x4a620f842f132d 0x7ac31a87430b39) (w 0x184c09486690cc2 0xfc44b889f0bfa 0xe0c0e781d91132 0x1aec4d4869f10d6)) (q (w 0x90e44482f31146 0x2b446a810b112d 0x98413580cb01b6 0x42e04481451136) (w 0x6bc3098153112d 0x4a408581f70cd2 0xba409287e910d6 0x19dc17988a305de)))) (q (q (q (w 0x43c0c78243054e 0x222401b88410212 0x1672085c89f1352 0xfc44b81b30c42) (w 0xa040ec85971132 0xa94154867b04fe 0x226c445886b0216 0x26a434f88890042)) (q (w 0x225a085c10f1082 0xb5401f86e90c42 0xa040ec85971132 0xa94154867704fe) (w 0x1a7c444889b1116 0x65c26789c4807f 0x4a62a98154824b 0x10840a9c5311361))) (q (q (w 0x1bac2b9856d05aa 0x22540c284f1179e 0x228c15386770252 0xbcc17482ef0486) (w 0x2034092886b007e 0x8444d888b0216 0x43c420869f1112 0x15cc217889e807f)) (q (w 0x330c44a84d9030a 0x298c35a8e01101a 0x210422f803f1142 0x1b1470381be807f) (w 0x2c4c52a85750982 0x16245ab889f0c26 0xe841a983711132 0x136405688971612))))) (q (q (q (q (w 0x270c69e83431142 0x26a401f888f000e 0x210401081091112 0x295201fc0371136) (w 0x120470384d91c42 0xc0a085c32514fa 0x40c1e3818518fa 0x22542358109137a)) (q (w 0x117c4c1852b15d6 0x42c65b4125807e 0x1ad4450861317ae 0x222c31c81251a36) (w 0x1941e489a91136 0x227c2c4803f08be 0x26a44c68aef0496 0xfc35d84ad06a6))) (q (q (w 0x614338410b88be 0x1fa46ef880d024b 0xdc41bd888f19d2 0xdc418810b1132) (w 0x2bac44a86bb095a 0xfc22f89830a56 0x11fc73389bc806f 0x225c35b8d49090a)) (q (w 0x1aec68b846b006e 0x155c2958aeb112a 0xde01f845f1306 0x2c244508d4910a1) (w 0x155c01b869d0d3e 0x1aec4c180651a2e 0x12a201bc03f08be 0x41c4e740658312)))) (q (q (q (w 0x2c0c35e84aa8217 0xbcc4ae8cb90a56 0x228c01f845f1112 0x326c44a403f806e) (w 0x227c01b88a3010e 0x298c4068007111e 0x2f201bc03f1142 0x10426b403f8a1a)) (q (w 0x1a7c70d404188fe 0x6fe36a8c4a8313 0x1c6415f825d13e5 0x140401f42438d9e) (w 0x3c0828808807f 0x1ce4549425d8322 0x1922134c32b0c26 0x1bac3788673098e))) (q (q (w 0x1a7c2ec885f01de 0x2be214ec2d304f2 0xfc215fc45908b6 0x1a9c07b430387b6) (w 0x11dc33e8b7c81ef 0x460088860860f 0x1bfa00fc01f0fb1 0xacc43b43998a32)) (q (w 0xcac41b43c790ea 0x1154270814a87b7 0x40c08483bc8297 0x1404286814887e3) (w 0x1340258a4e8943 0x227c42588a08983 0x33c448644c9912e 0x13863178764899f))))))) (q (q (q (q (q (q (w 0x9ca271c0110875 0x13746bd42738d76 0x15766bc856d0ae2 0xf3450783cf1a85) (w 0x256c127899c879b 0x18863db87bc8b6f 0x3842317c50f1989 0x153c3a546458a1e)) (q (w 0x36610680d88c93 0x236232bc18d1311 0x6641b046718d66 0x1a263558e4686c3) (w 0x1f0a0ddc4650375 0x1564078469188ce 0xe6635a839881e3 0x22da349c6a91c25))) (q (q (w 0x18044c5469d8d5a 0x1bbe35589448dd3 0x14a2007c00f1011 0x4840a845298cd6) (w 0x6ae2ac81aa82a3 0x1fc2335c6031829 0x178409b46f18bda 0x68e35581a28e3b)) (q (w 0x2ada0f3c32b03cd 0xc5c08c4739862e 0xc5e35b86508233 0x1e322e3c6a70b8d) (w 0x178c24345d78bae 0x127e34a849e890f 0x27f230ec5f30c39 0x2edc04c43198632)))) (q (q (q (w 0xc4e5bd83128133 0x32c06182550149 0x22142f8894e8187 0xe6c116857c84ab) (w 0x4042af8bcd025e 0xd4c1b68375003e 0x2a143dc86210332 0x20fc159825508a6)) (q (w 0x2a843f6422d8006 0x5462086b906db 0x18843d8858d0b9e 0xc15982551796) (w 0x141411b836c8ca3 0x7c03b83a70c4a 0x6642e7822d0ca2 0x114c5e58a850f72))) (q (q (w 0xc41f82b304aa 0xd145f2812e845b 0x1ee4116807d020a 0x1ec441f8255150a) (w 0xc2e784530566 0xb5c3b8422d8332 0x2e5c18a42378f42 0x7a18ac47308ea)) (q (w 0x1ecc001436d8026 0x1e0433f4453845a 0x89c4fd46518c0e 0x1d0e34f82d10312) (w 0x156c1d184fb141d 0x1ed41d986c10d3e 0x12d437543a38ede 0xacc48044b58d86))))) (q (q (q (q (w 0x1d2e5dd81f689f7 0x93c32d83f90cd5 0x256c4ce856b1536 0x1d962958c508cd7) (w 0x1dae08f81210fc1 0x1dde15882af0549 0x1af42c685f71331 0x1e060db89fa8eff)) (q (w 0x1e1e35d85531a41 0x244c15980851205 0x1ed61fd87fe8f1b 0x267200dc3d30035) (w 0x3aa1fbc3f907ee 0xdcc18f8139023e 0x61c65240eb8c1e 0x18645c747b9886a))) (q (q (w 0x1bac37387770452 0x221404288748f7b 0x91c12785c28f83 0xe440e6838e8f87) (w 0x15fc1ef85828faf 0x1f8603e88228fb3 0xf961cf83e5188d 0x17843f6c1d912d5)) (q (w 0x118428087a28fe3 0x202635289fa8fff 0x2a5212ac2550005 0x204e0fc81f704da) (w 0x1302411c1b50e6d 0x36944cf44c18092 0x8d2425c6a513f6 0x1adc2c68ccb0682)))) (q (q (q (w 0x48408f87d0846b 0x115422b82b48fa3 0x2baa428c47908ea 0x2f5a233c11f08ce) (w 0x27d22e9c6a10ba6 0xcac23c8a9307b2 0x2034295812487b3 0x1c8c41887790486)) (q (w 0x20da092c007111e 0x28241558897143e 0x2244418861107d6 0x13643678007006e) (w 0x269c0e582b890c3 0x227c119842f10c2 0x1c8c447812509b2 0x1eba092c6bb000e))) (q (q (w 0x1bac2ba89cb0a76 0x218621a8de68f5f 0x156c15882a51111 0x14ec0b885310dce) (w 0x15cc2b581730626 0x13223d7c88b0f5e 0x4b40748679064a 0x137440689bd02ae)) (q (w 0x228444d84d909e2 0x10bc4478425085a 0x1b0c0ab44c9913e 0x109426486e70cea) (w 0x226c334842f085a 0xc450889f0d3e 0x2f423087a282af 0xe8421f80ad088a)))))) (q (q (q (q (q (w 0x26f205ec34100fe 0x13262b58bb309e2 0x55644a89c502a9 0x1f32432c0371121) (w 0x27b44504869806e 0x203414d80aa914b 0xf6426c84eb0cea 0xcac44d84791526)) (q (w 0x2ae3088007111e 0x22642cf86bd04a1 0x22de0e781d903da 0x19ec2758aa3054d) (w 0x233e195859f03ce 0x1e6c131896510b5 0x1b8c1fe87a513ea 0x2ac46781f30b2a))) (q (q (w 0x222c44d86150c2e 0x1ac3788b430916 0x10bc6b98353116e 0xcac4528895162a) (w 0x1a843e68889111e 0x164445080070bfa 0x1a742dd40ab8bce 0x229444a80ab106e)) (q (w 0x1f34245888b1136 0x1c44785e70656 0x22843e688651142 0x14a43b78b108157) (w 0x29542ba81b90d86 0x98e30985e71626 0x36a05bc0b70415 0xff65c384871cfa)))) (q (q (q (w 0xe4c44784490c61 0x2f6c427801b03e6 0x121c2a2880d1b52 0x222c44d86c1141e) (w 0x14ac44a88910bce 0x2ac30986a71c8a 0x283a00dc26d0fd2 0x15f4451844989b2)) (q (w 0x151644a89c502aa 0x1514217856304c5 0x184c445889b0a56 0x179c055884f083e) (w 0x14a41c284948a8b 0x29542ba82630cea 0x179c42780030c26 0x6cc1928aa884c7))) (q (q (w 0x39f440680db0422 0x228c5c384870666 0x271413184d912d2 0x107c2a28157112a) (w 0x273437a866907f2 0x222c44d848b0006 0x2ac30986db0bce 0xecc3b381fc82af)) (q (w 0x36c6db81b305e6 0x2e1c4ad8a73055e 0x13cc4cb88a30d82 0x222c44d84f709d2) (w 0x224430986930bce 0x2ac0ab8893006e 0x20dc3768aba84c7 0x228c1b88997086a))))) (q (q (q (q (w 0x98c1ed81a9111e 0x2ac44c86130bce 0x55c44980371122 0xdc41d04263883e) (w 0x30e444786ed064a 0xdc44880a1086a 0x6a445140a1883e 0x27144cb857d09b2)) (q (w 0x98c29580a1112a 0x55c4498669083e 0x2ac44c86130bce 0x39f4420876482af) (w 0x136439982c70cae 0x121c4068b8b170e 0x4a445186c11b6e 0x1a9c445889b1062))) (q (q (w 0x99405588990c26 0x9b43f4819704d6 0x179c23589cd02ae 0x28405b857284c7) (w 0x2734131889509d2 0x1a9c2f3889b08d6 0x99405588990c26 0xa9a050c15704d6)) (q (w 0x1b14737888902ee 0x29541c381b903d6 0x179c445889b1626 0xdc44981570c26) (w 0x2de05580a11122 0x1b842cd8a7d0b39 0x224435385e70ce6 0x2dc27889bd0c26)))) (q (q (q (w 0x22220dcc0a10156 0x36c15782b111a2 0x226c27881b911aa 0x224c0ab826b04ca) (w 0x2ac0508891006e 0x153c3fc41b9816e 0x98e0cb8969065e 0x98c451801b07f9)) (q (w 0x2dc26c81b9112a 0x28444880371126 0x99413587e9032e 0x222c44d815704da) (w 0x4b4406401b8156 0x225427484f11122 0x174c19284d904c6 0x6c30981e51146))) (q (q (w 0x162c37a40a18156 0x37c41d240b78c26 0x19a444786ed03d6 0x1b144b2884f0652) (w 0x29c0508a550d86 0x16d42fc85e71116 0x6cc2e983250b22 0x2dc3538613196e)) (q (w 0x56a050c0ab0036 0xea44e2812900b6 0x10cc4478155073e 0x32043348895083e) (w 0x228c05087e904da 0x17e42e981e5064a 0x2ac30985e70b22 0x2c8200dc01b0b6a)))))))) (q (q (q (q (q (w 0x2fda02dc61301ee 0x294415240a186aa 0x2ae1a48480814f 0x227a05bc3e10b59) (w 0x1fc6ef40f78036 0x1482094c4a906e6 0x19920abc3b5077e 0x17343cc81cf0eb6)) (q (w 0x1b4035835306d2 0x10bc2da8b15071a 0x16a41f584ba82b7 0x273435b8341062e) (w 0x5920d9c7cd107e 0xf3c37341b9937a 0x33a20f2c4ed0ad6 0x98e0cb87e90a7a))) (q (q (w 0x2254158c96f1111 0xcce2178dea8653 0x16c401d8c7f038d 0x25b40ad8611064a) (w 0x16344d8821d04d6 0x18d431f863d0d7a 0xb0c5f18b651132 0x136427384db0aca)) (q (w 0x228435982b90666 0x222c44d880d0652 0x224400189cd1112 0x10bc41f801b112e) (w 0x22544358263113e 0x56e44a889f1936 0x1cbc0eb806b13ed 0x98e444888b0eba)))) (q (q (q (w 0x28e36482eb0145 0x225444f815b1931 0xbc472b876882b7 0x1b04507861b133a) (w 0x228465c821709d2 0x56c44780070b66 0x2244444888b1136 0x6c44b89cd0256)) (q (w 0x21ac44a889f107e 0x1dcc0b98b4082b7 0x1b9c11482ef055e 0x2224445889b0dd6) (w 0x223c00388a109d2 0xcdc3c88e6e8573 0x11cc18a802b0776 0x19d436186c508ea))) (q (q (w 0x15cc0c287ae8653 0x13a443582650cbe 0x1fba1a4c0071142 0x199c2b385ff1652) (w 0xca4373853b0692 0x2284274889b0036 0x227c41f888f000e 0x1dfc44c434990d6)) (q (w 0xe1e44481cf03b2 0xd24529865d015d 0xa0423a84730056 0xae415182a90cfa) (w 0x222444d83290dce 0x1c45084e9107e 0x6c44b888f070e 0xc4a057c86b113e))))) (q (q (q (w 0x1b9c2ba820b029a 0x13a43a888530c32 0x1b9c33a8314829b 0x1e545f942b98d26) (w 0x70c3ac875f0ede 0x197c0fd81f7004a 0x2bc2b584250572 0x22842748387029a)) (q (w 0x222c44d888f000e 0x227c41f801b112e 0x14c42b5400790d6 0x1ef2057c42f09d2) (w 0x2b9c0b8818512ea 0x15cc444888b1136 0x15ac057853b0ad6 0x25b2057c42f09d2))) (q (q (w 0x1acc092414d8c36 0x49405788a0824b 0x225c0ad88a3000e 0x227c41f801b139a) (w 0x21ac44a88910256 0x9c1ad864a800f 0x37043d087910fa6 0x2e0200dc5330a5a)) (q (w 0x1e8449887d318ae 0xd5426440af9362 0x15ac26c84dd015e 0x19a433082450036) (w 0x1a7c235888b1136 0x10bc0a688970d6e 0x1b9112 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,17614035657403322253988199937570127876),(3,15034122292),(4,222108194734179),(5,141304357847136),(7,8301958159064376705157),(8,163),(9,119860593524869),(11,42540427780247549262988569820449505300),(12,119860593524871),(13,19457645664075113524511923703455079991020144197673),(14,119860593524883),(15,9798992004),(19,802216581217963559589350285382),(24,9445872500153832145056),(27,14430150708),(28,66800826099900788803485832),(29,1351821),(31,1013431426489106484),(32,340322912878049595222002457726033773895814),(39,119860593524790),(44,9076843046387410083975),(45,1010196855158174859230102298690),(48,9076843046387410583703),(50,67103315764164038528655458),(56,1135026966690889852),(58,564564738657337360201624461447),(61,923348437818286213),(66,16980287575),(67,16980386007),(71,62870636653085369849487502),(73,67),(75,918838238302544004),(76,2576153255908868133860927122948132),(77,633902378359595182179548192902),(78,14610744602581732540482),(79,4442283510990026350577335271522436),(80,3837359664329499680776),(81,571990141984759834),(83,391851654649405462),(84,9076811512392852299911),(85,990909029768396933),(86,14832771124),(88,3800421132488084480022),(89,4612208498112274735177),(90,418865005472260125),(91,8560320689428623818916),(92,31435023117832311015792677),(93,69826371108911),(94,8449568162993811890228),(95,725132322269470741),(97,62871743399174749788635270),(98,1463706163987136516),(99,139649050722388),(100,3099179117818564100100),(105,139653010940109),(108,95117487751301),(109,32038784983802034472189980),(112,4280081520999218651209),(115,1108007568822427798),(116,1031445275242733716),(117,35727262197876672828555502083728638084),(120,1153061706769506511),(123,6778421289),(127,3099179116718851145732),(133,1013427024684040328),(134,563012082741321796),(137,567041223198826935265332330629),(138,2150158273188931589491075288940550),(140,1787980734951661572),(142,807170154911494033511581073480),(145,14362534021),(148,67103315993876210384027793),(149,1736821),(150,120960574849181),(152,117107988676720),(153,4501284810151336230941),(154,122601385541687),(155,4058752127206894788649),(157,1031448024156020871),(158,8302034745000006516893),(159,120960574365829),(160,1153060607123661005),(161,48362493268556455063363593),(163,8486182379026469240873),(164,119860593524776),(165,563001636575420442),(166,4612194969170645196841),(167,25389656068923176257732614),(168,7932780075512048377919),(169,2150175607069564678944540112306220),(170,140202631495732),(171,1135030266232471759),(172,563013732343971891),(175,1044961021792911492),(177,544759510679549847462585999500),(179,33247747683392912806502438),(186,16617074155171688346047988177509171206),(187,14647106643980540108804),(188,7181500496),(190,980482667327186425950868291625),(191,563012082606710829),(192,32040297805993102333558828),(196,69827377856572),(197,123151745474583),(206,9002979499001624297605),(207,218259904036963),(208,224307217989731),(209,563000534983155748),(210,216060880781411),(211,76775866388575340004491462),(212,572025879736918108),(213,9445881514500583710918),(214,4686036006804833181781),(217,8560320698775076675636),(220,544750442702754454226831048732),(221,1108009218089869447),(222,454892702778236933),(223,77380661402825826122817742),(224,10773348923201055662084),(227,11544076420),(228,15302230181),(229,53332488618013),(230,11953940565911451246596),(233,10805313564),(237,69825968529475),(240,10847144907794660253702),(241,10847144912193109417993),(242,4612235521360111845453),(243,3837377681477190885412),(244,15436406918),(250,9408852910117402279988),(255,73752592523262044281217174),(257,270246217769000979),(259,37480611392548597035008028),(261,563009333223923732),(263,7933036810931673301127),(264,123709353918621),(265,631423777459952433327421112520),(266,14647097636781151133702),(267,69826370822199),(268,382836208453361669),(269,77380587539282836839481501),(277,11601929388159614719231963237096852506630597132320),(278,123708547719253),(279,1148541615004549232),(280,20605326109423714648438051064108302364),(281,13422633012),(282,76170886965429261538238662),(283,172883715414947215111132317871840382369836),(284,122602056810525),(287,1108009218089869462),(288,1153061707239112815),(289,633902378470275654318923940002),(292,9408979014206778736828),(294,30239925592079),(296,9076843046385531273315),(298,138546787311701),(300,12819161239),(301,9372022475663905243337),(302,123708816728197),(303,16040190086),(305,982955826953579524733209296900),(308,309520072839546483521494786068),(311,4095645602710534299716),(313,1148541614467752086),(315,51682885427219),(321,9371648620262064889941),(322,309517654655852341341196984373),(323,12483715218),(326,4169432591649823129647),(328,32988905898004),(332,1148557008569884834),(333,38387896246746154290192452),(334,2535581006038571652189612952322077),(341,77078356178959722744570018),(344,69827377766452),(345,16979255381),(346,262470492295739760873408970758),(349,7423673909982550660257605707481129),(350,807168341448901064183173947460),(351,153825243883983492761725020421144304754694),(352,125908377215123),(353,4685981958111276490793),(354,936859236700815493),(363,572024230469156911),(364,3837107435809445961735),(366,1335399),(368,572010485164662857),(370,8412237773999182356521),(381,139103322202327),(382,1098995421161267333),(385,604186074244249557507080036548),(387,35062575393970490674806804),(389,138003139313814),(391,141297311711368),(395,1044961022397030596),(396,2150145892881106406623418683408388),(397,30226798351064124178899015),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,1035897741672636468),(407,140202833854684),(409,572019281593335881),(410,9261373541367915528358),(411,11953940561512800755716),(412,11953940565911115702276),(422,954875284611965060),(423,1026932878649892996),(424,1026937276964839556),(432,140202833797328),(433,58830852202569),(434,12027664488512367419398),(435,12027736546106405347334),(436,12027736550504854511622),(438,981897982155833478),(444,131406069620886),(446,623995532835148849703019921604),(447,1035941177416278150),(448,1035945575865442438),(459,3837377684775725768740),(460,9335178530960543686844),(462,1040453574143418518),(465,1416267480067650652310865052586768851905495086),(469,981899631221940264),(470,1182078345683406479799258878105598260983160838),(471,9003042556542897201189),(473,15053020595190753755202),(475,923326993851793540),(477,508963938873499696),(478,932334193106534532),(480,463918594066366505),(481,9002997513400737833108),(482,4169432579004164341805),(483,139102583947304),(486,4686036001855420047430),(488,495452590436827177),(491,4686026999605779816518),(492,2211045120614873819911350741155844),(493,3984965149814021595209),(498,70126110248358183530209478),(499,1040449725516660871),(502,8523538484),(504,959380530956247174),(506,309520072839564499570345607236),(507,69827377635407),(511,238715522013962260),(513,1002763471676183598563062243394),(514,572019280922140745),(531,436900846203306001),(539,563017030140862524),(540,4686022496006420889647),(541,140200551743650),(548,121504558719084),(549,778600533172947110715081399085234777320967560874336698426),(553,15100207189),(558,544758000333995134207485255828),(563,140202833797267),(564,9224371956933029240979),(572,50583239688212),(576,120960574849172),(579,38388006967747942472499229),(580,134705074331846),(583,633902378470158529938125463700),(591,5192923323600253524790751226568840),(592,1013431426489106472),(594,9298167940976811278497),(596,122060220711062),(599,1013428127551529110),(602,563013731471810620),(603,4501528025424082935858),(604,141304223744096),(605,76171329691790631067287748),(606,139100905914530),(607,1108007568553976006),(608,47832446869511),(611,3837386691972967055367),(614,76775866352537745550262422),(615,1144030859423809591),(617,572025879736934462),(618,139102516822173),(624,1153060607593390253),(625,17114325164),(631,73752924114242076028510225),(634,102266460979345),(637,1139536064278200407),(638,58830784634918),(639,139651399532649),(654,69822679785494),(658,64382974645346056633753652),(685,309519165997544756919495245870),(686,20771337609746077662833545067477958688),(687,1013431426018943123),(692,13422633014),(698,68726725247036),(699,9408979014206107541666),(700,77380661434350473288736930),(701,4280059002999605207060),(704,77379554490085665703985309),(711,15436906723),(713,563000536661114948),(715,2150098843603716459575852614696964),(721,995412629462950021),(722,1040455223410835663),(723,9371648620262064881744),(731,69827377741871),(736,563003284903239712),(738,563000534983155732),(739,4612140932571314167849),(740,589329584920792348176835461254),(741,936859236700815495),(744,572019281996062790),(745,59380540940356),(746,778601282009904299528363736466125555804351327782574702636),(747,35062759942494163139207209),(749,508963389319012425),(767,468412297619251205),(770,2535563671855190644012429787316228),(771,63778855731250),(772,1148557008301646014),(773,1076490610653593680),(774,3837377684775725842509),(775,8043748802220925706402),(782,65799361937179488204363274760380432425),(784,1884265),(785,13429788193594314358860),(786,1013429776953188487),(787,1040453574143320214),(788,13429788191944442740780),(790,157908632286977803036185130784590775074820),(791,1139534415615606868),(793,138554371571884),(802,1139532216055480416),(803,65894131933376791251583111),(804,140204712927451),(805,13503584176538181550126),(807,1148557008704086178),(808,20273079947803985136043448682431397938),(809,950370033166598281),(810,131407076245678),(811,990895282651799685),(821,172884213794293714328713229763336450031660),(822,3726625148993387438100),(823,65894242622850079749456006),(824,9335097462319832735945),(834,29140346839060),(836,68726724976693),(840,135254360244371),(841,68726725238869),(855,7637744766371566289032),(869,4685981958111276752969),(870,1148557008704381135),(873,69825297047590),(876,436899747497435216),(878,8265145769249046364316),(881,4169459609948582707241),(884,37480722248663321169739820),(887,562979093835259945),(889,4169450606598088368145),(890,4612194985665198686249),(892,465521675725580317569332691084),(894,1153060608667254972),(896,1148536116574019782),(898,4612208489865736052791),(900,3136216737647807332357),(907,9445881522749001294014),(909,1153061708313116862),(910,495452588557656105),(912,7637857377803532640389),(916,1751936540138848260),(917,436895898602283028),(918,1769950938648330244),(919,1787965337157812228),(920,4612100396326377136148),(921,2535563671855448907461402672087084),(922,1823994134176776196),(923,1842008532686258180),(924,14647138180724011745284),(925,6612318099878378303702498200322054),(926,17614319690372888063741565640496234533),(927,37783470284463585781850132),(928,17614360195764928077432756408097587204),(929,572025875844210733),(930,4169401060405856100425),(931,37480611392548597034950684),(932,37480611401557445557133340),(933,31434100677034289236590628),(934,3252501),(935,508960089374457885),(937,21103644531929143198848045331077283846),(938,3837359656632179826705),(939,170158797070203461017491916287379673071620),(945,3252519),(949,1008924524165496928),(950,1783483730447679532),(952,1819512527466643500),(953,1842030525603495980),(954,33853833920188962826453008),(955,33539064520726),(956,1148557009576755357),(957,3350833),(958,14499618272979467206722),(959,1040457422434017446),(960,4280099521652020650025),(961,4169401049959085973521),(962,1382790499314140931340552006288776257144504326),(963,1148541614467727495),(965,17614340000011127101951973209923690502),(966,139103657705574),(968,3252549),(969,279807395833728110513388732462),(970,3318085),(971,19275956084769023402556433813851054086),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,1031445275242807497),(978,14610298737421724516418),(979,567044548113797287115417518152),(980,3984965149812410720297),(981,4501446953483360460853),(982,12684927108),(984,1867881),(985,1638505),(986,69827377619015),(987,860263),(988,62128917241873),(989,563012082002665501),(991,80273342496808),(992,68175560081448),(993,468430990793498671),(994,1135030266232430748),(998,16980295732),(1000,1135025313731870844),(1003,802216581217963555740656402436),(1004,1153045214564819104),(1005,963850593599782998),(1006,80273342496822),(1007,1035908187637710950),(1008,905311496569012357),(1010,1031448024021835924),(1014,3837386676579804192790),(1016,463909248217456662),(1023,1031448024424554697),(1027,1108003716974059561),(1028,32989040255012),(1032,117654791307305),(1033,2292169798502987674237165998489604),(1041,123615100264526885496700934),(1045,572025878662783005),(1047,382843355748802580),(1049,307042076661112988414421516332),(1050,17046528094),(1051,3984965149814021595204),(1052,1144032512986611838),(1053,172884213875458018691234231915361341915180),(1054,3984965149811403989012),(1055,860212),(1057,53332153114653),(1059,77380661434351023514378446),(1061,262463237633904823839481896966),(1064,287234129043011769866463117318),(1067,6632662411320140293001569326694466),(1068,9076811512392852299977),(1070,53332153114679),(1071,32989040254996),(1072,62128917282833),(1073,15436906601),(1075,454893802491289620),(1076,16980287540),(1080,567040920524460993512635007036),(1088,68725584339004),(1094,1143983581094928469),(1102,9445746396616157946057),(1106,15100510260),(1107,3837377668281373466665),(1119,1148557009039925461),(1120,76472860084835697019748486),(1122,19275956037725488262696618093675855876),(1124,19275956037725488262696618095085256710),(1126,4612194980714644938793),(1129,609136020754357694537387278470),(1131,2150098842696874520912291057254404),(1133,9445881522747256512685),(1135,5497616179906585468969),(1136,1139531666433941652),(1137,69824827285557),(1139,123314344747336099095494722),(1146,69827176570927),(1155,123151678365736),(1163,626471413061253009550160543838),(1170,77380587534781988608811208),(1175,9445746393866841956512),(1181,9445872513899338244253),(1188,1153025970829262897),(1190,9335034403677772824780),(1194,463922444504809545),(1195,463924093772251215),(1196,15435898934),(1197,69827377741886),(1198,69827377741879),(1199,4169401049959085973511),(1201,11601929388159614719231963237096852502782574919746),(1203,69825297276990),(1204,1148541614803255456),(1205,3837386676579804168214),(1206,4169450593403479105577),(1207,69827377766455),(1209,66498963579883003948712076),(1211,69825297047574),(1212,51682885394454),(1213,34088551882774),(1214,47832917008437),(1215,9445881522748330311893),(1216,74357129229031411410845828),(1217,1148539965200285846),(1218,69827377725500),(1219,139102583947318),(1222,495453140528439366),(1223,1148557009576755388),(1224,3837251556495415623687),(1225,131400163369054),(1226,4685981958110336851985),(1229,1040449725517078678),(1230,69827377872990),(1231,30240126828564),(1232,9076870067984168173734),(1233,7933005284632488460420),(1234,9003024534998502449353),(1237,9408852905719019782279),(1238,30240126607365),(1239,990909029768831124),(1240,262470492037476332793191841836),(1241,1031441426146295955),(1242,1031445275377049801),(1243,140752589668560),(1244,554003234286264358),(1245,8781690632659889864870),(1247,4169459613798752854093),(1251,116559037857876),(1252,117658549485654),(1253,37783470270965980770877486),(1257,463926291520200745),(1258,1153045210403151953),(1259,572019281996005438),(1261,423386197419933718),(1262,633901768398830479986183807017),(1263,139103254085719),(1264,1040445326731427912),(1265,71637267518359673010102420),(1266,563012082607030332),(1267,959379434061930644),(1268,905311496099233937),(1269,9039863975001919627396),(1273,9445881522749001547998),(1274,32039670540121858879045636),(1276,1148538315932745878),(1277,522450545815232548),(1279,309520072839564499570345345060),(1280,572010484829143110),(1281,1071983720276877513),(1282,34088551882790),(1283,633901773084911518938060529812),(1285,3837377660034230853670),(1286,1013431426018992285),(1287,69827377856604),(1288,114905475416151),(1289,436895898602479645),(1290,3726683695789549985833),(1291,125352715067446),(1292,69827377872951),(1293,1040453574143418566),(1294,414377898519330836),(1296,1026930671908069430),(1297,4612235521359776161861),(1298,4169401049959085973512),(1300,9482347116149087568012),(1301,2150190453584585897409895756611588),(1302,4169432588350818664516),(1306,563003285440069692),(1307,4169419070955336572998),(1308,382843355278901268),(1309,900799097895395409),(1310,563017029805056045),(1313,436900846605959197),(1314,122602056810528),(1316,9445881522749001547966),(1317,702614874425565238),(1318,30240126844950),(1321,30225949719762040749342724),(1322,563017031214735452),(1324,68725181423645),(1325,1031445275242299525),(1326,2211045119104011747347490360803356),(1329,139102651064477),(1330,4280027464057848479773),(1331,9445746392767196111008),(1332,463901001410486280),(1333,3800484189480675614761),(1335,1108007568553975958),(1336,563017031214342189),(1339,66498778860209895488528425),(1340,8302025743298712887456),(1341,1098996520874180756),(1342,64380760693730304969900069),(1343,117107988676648),(1345,572024230469492830),(1347,8486529205135641968776),(1348,463926290647785513),(1351,1108009218089869510),(1353,454910297112125460),(1354,2656412220204165152772),(1355,572025877857476637),(1360,69827377684535),(1362,53332488618063),(1363,9445872500153832251552),(1364,4612194982366663966756),(1365,1035937871297044532),(1366,9076870067985173766183),(1367,9076838540034976899143),(1368,69826572460049),(1372,563000534513369133),(1374,69827377684542),(1375,68727664771132),(1376,16913170549),(1378,1035944471051493460),(1379,463918595878494230),(1380,609136323133309965396133789758),(1383,572025879736934494),(1386,522468140014272531),(1387,170158797759864815615706548080821821030404),(1388,1013430327111630998),(1390,3837283095438514528273),(1392,15301681193),(1394,7516905495),(1395,53332488618047),(1396,8560329696077853819015),(1398,170161456337575601869779096912309474443270),(1400,626471412470813050467133530206),(1401,954842291477291049),(1403,9445872500154369015956),(1404,153825243944818340661019213899207897399302),(1407,14942340133497879494722),(1408,13422633001),(1409,126452360929332),(1411,15302459497),(1413,5192923331761572835450359744471250),(1414,454896551270432809),(1417,4612172464368527310884),(1418,4169432588350818648072),(1419,508960089911697440),(1420,9445881522749001416894),(1422,69822679760918),(1423,69825498669118),(1424,123314603042287727034376258),(1428,53332421550112),(1429,53332421115933),(1433,88514310144016),(1434,140752589652175),(1435,1153060606586691772),(1436,522468140417458196),(1437,34088551628819),(1439,140204712829085),(1441,522470889196527684),(1444,9335151509363719110844),(1446,4169459613796068098093),(1447,77380661434362020106969276),(1449,617050326775963684),(1450,2150187981331801415933833607741446),(1451,3837386691973973729321),(1452,69826371133495),(1453,7674777890300112208007),(1454,7933032307332180639879),(1455,311994441502579288907440308268),(1456,1148536116574019785),(1459,69822679752751),(1460,1108007568553951255),(1461,391843407506776071),(1462,1144034165945630846),(1463,62871559003799854209179781),(1464,1148557009710989502),(1467,8523595835),(1468,8523620411),(1469,62129588469840),(1472,33539064520742),(1474,9445881507353221210272),(1478,53331683303456),(1480,73752592523266985237602357),(1482,153825243944835673332837173212984465571846),(1483,68727262240860),(1484,38387564205356125449019433),(1486,563013731270230075),(1487,563013731270221853),(1488,9408965508355497582782),(1489,4169432591651031081001),(1490,69827176046639),(1491,8560329692229227577479),(1492,69825296998447),(1493,1148557009576886460),(1494,307042983687519092713074475052),(1496,1040453574143418569),(1497,40545916528959928319303275651009159238),(1505,1148557009039884445),(1514,105007051849766),(1517,4280113054993441464356),(1520,141295700902000),(1521,69825297080375),(1523,9003002018100078477460),(1528,15435898932),(1530,4612172464368527114300),(1533,36876517584275186922176533),(1534,468396903785209861),(1536,1040449725718405270),(1537,69827377766462),(1540,69826370846779),(1541,623995532539951397781544075412),(1543,77380587606841232384024780),(1544,47832447107091),(1545,2271899778577775274351287710793772),(1550,981902380337037398),(1551,9408947493957323702462),(1552,7859249836836194402440),(1553,522468140417458244),(1555,1076480171736342663),(1556,563003286043754525),(1558,119688342092277903713206338),(1559,7423673909982550660257605573017646),(1560,4612194982366664065072),(1562,8302016732800856170608),(1563,1134960438653132854),(1564,37783101295547713162223684),(1565,119860593524848),(1567,70126110207819738898301060),(1568,9076843046387410583686),(1569,8560293666731079549064),(1570,1044949476249747589),(1571,70126110207823587592184006),(1573,77380661420849021262217422),(1574,1139532216055480360),(1575,7674750867053080666247),(1576,8523395679379461947524),(1578,66498484090639526938181777),(1581,1153061706366836926),(1582,53331616145440),(1584,277331515718200808123054522372),(1586,9408979022453518598306),(1589,140202431144134),(1590,1076486768202145926),(1591,119859250946199),(1592,53332488675360),(1594,9445746397715132653728),(1597,1148557009711120574),(1598,508960090515644448),(1600,4169450606599229276177),(1603,15089819494550180372486),(1604,1134976931394469928),(1606,8412219760150428590100),(1609,572019282331623472),(1613,572019281593180189),(1614,53332488675408),(1616,508960090515800137),(1617,86321663098920),(1619,1108003720128938134),(1620,88521222455312),(1622,572019281391935567),(1623,5963285945831363350983996258435077),(1625,436899746758762513),(1626,454914145604149268),(1628,69827377872958),(1629,563003284634443793),(1630,127008023060627),(1631,1148536116775346377),(1632,122060220784775),(1633,1098999269653364869),(1635,1153045214430617760),(1636,1031441426750709908),(1637,1040457422299799716),(1640,68725987008541),(1641,62128917299217),(1642,2576128490155799620174094440783916),(1645,423386197889835030),(1646,139103322226908),(1648,995412629462950000),(1649,14905446626656480772125),(1652,53332622778385),(1653,4280086022948169146423),(1654,1008928926910300366),(1656,8523538487),(1658,8302025743298712903840),(1659,9445881514501254799550),(1661,522450546083667988),(1662,4612208465124576698388),(1663,454892702778335252),(1664,567040920708928434249730523196),(1666,423386197420032007),(1668,9445696852070775922783),(1669,85771571437601),(1670,53332622876701),(1671,1153060607929000143),(1673,1139534415078768788),(1675,1108003719927685270),(1676,69825498677277),(1677,1098995421161300116),(1678,1148544913002610895),(1680,1108007568553951367),(1681,130307430326444),(1682,69825498619933),(1683,109957673000977),(1685,4685981958661636603942),(1688,562982942461566996),(1690,1139528917520589001),(1692,563003286044188752),(1693,508967238280806473),(1694,1031442526463664276),(1695,9335178535359059173437),(1696,508963937866604583),(1698,9261373532570748764310),(1699,572025879535558743),(1700,1031444175731146949),(1702,7268485594932174037033),(1703,631425892711165841502454333512),(1704,75566055071188231870718099),(1710,51683154124822),(1711,122060220211335),(1714,279253417023889449),(1717,1040455223679312073),(1719,571987392802971689),(1722,17614238568165740544017971682778382365),(1727,1144037465621504206),(1729,1008923424519667808),(1732,1026938368556441637),(1733,2150158272886700134584118252052486),(1736,4169459613798484222000),(1738,1008926177124515936),(1743,572013781216305199),(1746,262463237855265752723526688774),(1747,999917325514866823),(1748,2150173130585465956269840052797468),(1750,65894242622850078675615876),(1755,4686022496006420889679),(1757,454896551404675113),(1759,139102919499972),(1760,119687567288493311217205314),(1762,463901001746030614),(1763,120960574890117),(1764,8117526773515532419205),(1765,51682885550135),(1766,4612208489316181753876),(1767,37783101295547713161920529),(1768,572025878663061566),(1770,122604070346807),(1771,60482389106810409663770859335569694761),(1772,4501528025423814213651),(1774,9076870068535266394247),(1776,633901772789443812001715757097),(1777,463904850171043881),(1778,900776556631875639),(1785,69822679662614),(1787,572013781216305193),(1788,572008833883758630),(1789,7268503610982702424105),(1791,463918594066391081),(1792,1139534415213011077),(1793,3394583752918373408805),(1795,4280113054993776877613),(1797,1472713363241877508),(1799,4280099542543949438981),(1804,4612194981816908029993),(1809,140202833838288),(1810,117107921231941),(1811,1035941177416278159),(1813,563003286044237904),(1814,563013729055580196),(1815,572024229798355023),(1823,468400752277233669),(1824,508966138500735047),(1826,563013732344258651),(1829,508967238012370989),(1830,8275502925988131246486228056948781),(1831,4501284810151336255514),(1833,14610298719827592028177),(1834,633901773084911518938060529685),(1835,37783433390990833404936269),(1837,262474118076930293647676858374),(1838,1134976932871233628),(1840,139104060448925),(1842,3837197511650619736100),(1844,139100904931356),(1845,1144000075715584033),(1850,119688268305299409180672066),(1851,727940178934492593807220351012),(1854,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130403682770189 0xd540508533004e 0xec3d681b88143 0x2c542c683250b62) (w 0x9c010806d1556 0x1e94406879104c6 0x60c26c84dd09e2 0x226c13b8c7d0ad6)) (q (w 0x10bc0508383112e 0x2be445888910d6 0x7446c8824f0551 0x124c382855b04ca) (w 0x1e44013848d0636 0x284057852d1b82 0x222c44d801b0c22 0x21ac444869f08d6))) (q (q (w 0x6e21788970d6e 0x10bc00d84ed1939 0x6e01b8893113e 0x8d2050c11b0fe1) (w 0x16340d940af8bee 0xd4c29240c58bee 0x1e8c6648b57015a 0x21ac44486990b0e)) (q (w 0xebc0fb41258682 0x56e21a826d0cd2 0x1fa405e83530141 0x22640ec812502b6) (w 0x223c1a0889f018a 0x222444b86b70036 0x3dc01b889310d6 0xac44358895000e)))) (q (q (q (w 0x21a4450883f112a 0x14cc2b54007800e 0x2cc11b401b884a 0xb3416a854b0a86) (w 0x226c447898512b6 0x13dc360889f1116 0x7d2050c88905e6 0x1c392832f166a)) (q (w 0xba42cb40ad815a 0x7ec0a68cdb0bfe 0x46c0378add04da 0x554295886b04ee) (w 0x111c44782330fd2 0x222c44d80ad0886 0x1c44985611112 0x107c44f87cd1142))) (q (q (w 0x552056c0071c46 0x1584056803f0aaa 0x1c44984531122 0x15840aa403f9146) (w 0x1c451803f0aa6 0x2b61df81be807f 0x283a05ec8a5000d 0x37ca062c65b08e2)) (q (w 0x26ec25481cf021e 0x375431a803f1112 0x3de05e803f1112 0x3dc44983ed007d) (w 0x2f450c803e81ef 0x2224191888901ee 0x224a05ec03f017a 0x2cea07bc03f157a))))) (q (q (q (q (w 0x8c09780fd021e 0x20340c8888900ce 0xe3a07ec0ed000e 0xd4c07e8391018a) (w 0x31644f803f017a 0x107c32d84490af9 0x884382873281fb 0x624507866908da)) (q (w 0x49631e863f0d3e 0x1c14152804913e9 0xcb4092855b04fe 0x67c07e8391071a) (w 0x1c0c880c504d2 0x14ac34f88890c7e 0x1e943a6880d12b6 0x222c44d889f0c7a))) (q (q (w 0x2f41a9803f079a 0x224444780a10a86 0x256c07b803706e2 0x1a7c01f85b5017a) (w 0x20fc01f888905e6 0x229401f88891432 0xbcc3874007800e 0xd4c44485bd0ce6)) (q (w 0xfc5818899017a 0x389a003c00717e2 0xfe466a4037882a 0x217c4b3870d059e) (w 0x11e433a84550796 0x13ac2b580f91426 0x2860e8874a807f 0x2f63248b851299)))) (q (q (q (w 0x192460e40c5954e 0x22fc2c28cc707c2 0x3f605e80f78a1e 0x3f41da85131a9d) (w 0x217a07ec90f0706 0x55607c812585a6 0x30720adc54f065d 0x288a0d9c5030a26)) (q (w 0x155460e41b987a6 0x2a400c41bf8a9e 0x1b5438c40a98376 0x13ea0e1c6b90377) (w 0xb5c60941f5810a 0x256c38784011362 0x259c6568cd48467 0x8de2178d38846b))) (q (q (w 0x9161c68aaf0ccd 0x7a131c3d71505 0x344c700827f8206 0x184c3d442b188be) (w 0x2ae28680aa8573 0x235a166c12107cd 0x95448542818502 0x31d461d42d59236)) (q (w 0x153461a4313845e 0xc56497857f0b0a 0x335218dc5570159 0x1d0c352895b03ca) (w 0x2d9c12943238d82 0xbc4126864303ba 0x214159890883bb 0x155c23489a2849b)))))) (q (q (q (q (q (w 0x1b1455f42538daa 0x155c61d42f18596 0x654288857e8653 0xe1e67889188693) (w 0x284c1cfc2470e8d 0x114415382a50eee 0x9e425484a7021e 0xa943bb839e875f)) (q (w 0x1e04499439f854e 0xf2e3528d3d1106 0x31821e6c4d90b8d 0x68c2ba859907aa) (w 0x19d407d85931572 0x9e427484370e62 0x24cc5868882879f 0xa540d780ed1a02))) (q (q (w 0x23dc1e7890913f6 0xf3e4a782790d4a 0x13643728dfb0901 0x1e7457f873a87a7) (w 0xcd619a871e87af 0x9e45b5845907ad 0xfb465f891887db 0x237447b83f31362)) (q (w 0xf5a1f6c9430ee2 0x167c48c80470cf2 0x4e41928bb1003e 0x371c240816109a2) (w 0x25441f68ce11876 0xf4c589861f12de 0x2843b885d7127a 0x250c2c887b1036e)))) (q (q (q (w 0xb1c13c86a511ba 0x220c4f382d10596 0xb4c412818f020e 0xf5e47b894f079e) (w 0x12ec09785f7028d 0x33244d986990ca6 0x51e00886b70682 0x220c0a383d71265)) (q (w 0x9e447b810713ce 0xf3c1698825031e 0xb641534147929e 0x3ec3b885970e6a) (w 0x6dc43380a101e6 0xcda16cc2790bd6 0x373423c86750372 0x394c14781b50f22))) (q (q (w 0x24f40ec8a6903f2 0x1dc400801f197a 0x1f8409789e900ce 0xb4c41286a511ee) (w 0xb2c16882d909d2 0xc48c894311ba 0x7643bf893c866f 0xcdc08782a7039e)) (q (w 0x9e447b80031232 0xb2c16882d91266 0x267a16cc94311ba 0x75c0f7876d042a) (w 0x9e44bd82a7048e 0x32f4572891883df 0x1f840978077003e 0xb6431081ef021e))))) (q (q (q (q (w 0xb4c412818f11ee 0xb2c16881471212 0x250c46e894f079e 0x11c52941ef9106) (w 0x115c1ea802d0b32 0x37341058479003e 0x3b40808105133e 0x7bc105c4e90d4a)) (q (w 0xb4c41281471212 0x7a0a3c94f079e 0x7be65e83710b96 0x24cc3598b490605) (w 0x220c0f7893d0bae 0xfa41f783e3012a 0x63c171851f02ca 0x250c07680f9104a))) (q (q (w 0x1d1c29e8e7c85b3 0x1844646433783ba 0x2f0c49d88830f6e 0xcdc4a88be10d9e) (w 0x147c0a286db1286 0x18ac2e78c8c879f 0x1bfc0d388830c22 0xc2c343869918ca)) (q (w 0x24f435e83711336 0x147c1cf810f079e 0x1b6c4a18011028a 0xb1c1da824d1232) (w 0xdc411c83ae879f 0xebe27589430d7a 0x25ec15382470e81 0xfc4a843d784f2)))) (q (q (q (w 0x12b425486bb0a56 0x284c22888dd1286 0x77471789b087c7 0x254411c898287db) (w 0x24f41eb810f07da 0x115c22a802d075e 0x284c23c867508a2 0xf3c41284eb0592)) (q (w 0xb644cf885f044a 0x1a9446e89430792 0x93448c86db04f2 0x1aec391831a85b3) (w 0x1a342e785ae879f 0x39c49984c70d02 0x338c29583310e6a 0x25440ee803f07da))) (q (q (w 0x43c1f1860f079e 0xc94016893d07ae 0x6bc11282c9075e 0x19d433c845708aa) (w 0x284c4cf885f08f2 0x250c00880f909d6 0x246436d827911ba 0x9e419b403f849a)) (q (w 0x35bc3a341dd9286 0x31442958e7d1106 0x43c3f081dd127a 0x9e44a18011073e) (w 0x7a0eec8251232 0xcc63f0812f00ee 0x24f219bc10f0a39 0xcc44418cbd1bee))))))) (q (q (q (q (q (q (w 0x267c0ee885e875f 0x1b6c19b83af01da 0xfc412824d1232 0x15e46358c3a83bb) (w 0x219c00f893306e6 0x93448c80ed0202 0x183a1d7c0111106 0x4465e8691079e)) (q (w 0xebc19843cf8d76 0x24641e7818f0fc2 0x1c5c19443af849a 0x43c4bd82e716e2) (w 0x25445f086bb075e 0xfc412818f03ba 0x93448c86db05b2 0x4c40ce801e807f))) (q (q (w 0x220a0cec121023e 0x29ec499832513a6 0x674600893d1a7a 0x174c69f885e83bb) (w 0xc941a0847d1266 0xb66076893d0d6a 0x36fc1d0840b1875 0xdcc254830b05b2)) (q (w 0x30040ee813100ee 0x242435a8d35033a 0xfe1268919007e 0x77635d855701cd) (w 0xfe47b803f028d 0x2c221831b1875 0x51e49383610d76 0x14544848a971049)))) (q (q (q (w 0x209216cc3150a1a 0x1404282890902aa 0xc5416c8c3b0617 0x7a16cc94f06d6) (w 0x43c18787e10202 0x220c31081d912d6 0x120218ac93d06a6 0x20940aa89090262)) (q (w 0x15f41cd8395062a 0xdc40cc854d0616 0xc2e043894f06e6 0x55448481310795) (w 0x375409e415585a6 0xc2c3078155104a 0x253c0a3895105b2 0x21c1b8836b06e6))) (q (q (w 0x51e49381990022 0x9344a78aa112a1 0xc4c280832e82ab 0x5540058a67045e) (w 0x51c48c822d1212 0x6720a3c9270332 0x246456c81558912 0x254466e894f1542)) (q (w 0x253a0cec50102b6 0x15341c3422f9542 0x14040ad8951033a 0x43c58e8950833b) (w 0x8b448c8ad918d6 0x67613c819d1212 0x254419b8dd50951 0x110c18942d9929e))))) (q (q (q (q (w 0x21c16c800b06c2 0x6740cc822d1232 0xc4a116c927028e 0x2e493800b14ce) (w 0x331c48c850f045d 0x554257422f925e 0x253c55089190aa2 0x5560cc822f0e4e)) (q (w 0xe8424080770261 0x30ec221850d0676 0x2424005895102aa 0x6640a3819d045a) (w 0x2e47b803f124e 0x1a01fc50d135d 0xa005c8b90016 0x9f46ec41318c42))) (q (q (w 0xdac2a8841c828f 0x676169818882ab 0x8b648e84531219 0x8be40c8453102d) (w 0x79433581690295 0x14f44ad8e7d0ada 0x1a8c50782290d82 0x1be40ae42d989d2)) (q (w 0x1a244d842df85be 0xc4e35b8be68617 0xc5617682f51361 0xca627484f1102d) (w 0x243a019c0330779 0x7d4488439593be 0xdc41a2837c83eb 0x153c0e1437d8b1a)))) (q (q (q (w 0x20f407683d28737 0x6aa1d7c1b71626 0x36a20d5c64d06ee 0xf3453b43bd97b6) (w 0x184c35389fe8797 0x14542828012879b 0xf4e2968d5c879f 0xf8e30986a707e9)) (q (w 0xa12185ca710615 0x184c1f1826908de 0x48400f42698bca 0x321c73a8850850b) (w 0x24c3d581a1033e 0xa0415443ed8d52 0x33da140c093054a 0x24942c243ef8c9a))) (q (q (w 0xa1462843f58a1e 0x24c1688756850b 0x314220ac29307fb 0xff2142c285023e) (w 0xf0a20ec0f301f6 0x29f41e643c388c2 0x2ba21e6c61317ea 0xcac43a443380b2)) (q (w 0x157c18f444990e6 0x189433743cf879e 0xe92234c443087a 0x36b202cc37500b2) (w 0x641b643758026 0x14542af850506db 0xdb600e836c891b 0xde2249c4510b49)))))) (q (q (q (q (q (w 0x25321bcc37700c2 0x15644f944c18da2 0x19ec70744c78c9a 0x2002264c2a50502) (w 0x14b471544d19a4e 0xdd600c837489e7 0x13de285851f06d9 0x13ee283851906d9)) (q (w 0x6ae00881ab18ca 0x330c26b80df0639 0x110c1b640df88fe 0x9e420a82a68a43) (w 0x153c1b644158d56 0x16142bf84470a4b 0x11544d845298336 0x110c2a681488a5b))) (q (q (w 0x14ce49785850afe 0x120a056c6bb0159 0x1b4428386b50082 0x14ee6a4847e8083) (w 0x12322a2c3b9181d 0x154c625455f81e2 0x158e343868316c2 0x27ca283c5070a89)) (q (w 0x1aec2ac87010826 0x155c6a48d228a8b 0x25fc12188db08fe 0x1aec22f8545189a) (w 0x1c8c04286b510ee 0xf7c6e34243905a 0x221427882388acb 0xd2c4f2887a8473)))) (q (q (q (w 0x21f453f828514f6 0x21bc00382d3053a 0x90c44284f1105a 0x220c35d845f1a42) (w 0x21ec16989e4853b 0x220c14e86b7000e 0x90c44284f10472 0x334443b4239910e)) (q (w 0x221c12188850472 0xa7652c886a8473 0x11442b3cb6912f5 0x14ac5b88a1305ce) (w 0x1c0c286bb1486 0x210c43b829d110a 0x8e6443823910ea 0x23a2bcc52b1a19))) (q (q (w 0x10343f3818d04ea 0x10ec4f988610836 0x52438b85591106 0x20b426c851f0a16) (w 0x2cfc1e386bb0e46 0x2dc417385668837 0x32a418845678d76 0x198c3308261086a)) (q (w 0x13842718c7b0c6a 0x159c2ac85570292 0x1c1e386bb0bc6 0x1bf43088687167e) (w 0x1acc43d82e30e46 0x106e441841b0ef2 0x279a203c357080d 0x5c44bd44e1820e))))) (q (q (q (q (w 0x15ac2b3c57315ce 0x21cc2c9c42f0b17 0x2dbc04880ea8b5b 0x2d846d384a70186) (w 0xe0c1d5807f0416 0x21843f384f50b5a 0x106c442882d09d2 0x1b5434a818f0d76)) (q (w 0x3ae34b80070dae 0x120c30784d90b59 0x21d408384bf1a36 0x1a5436a800701d6) (w 0x3ae35d882d0d06 0x2d842d1c5a31b8d 0x16b400345af88be 0xe34192848109b2))) (q (q (w 0x16bc43987b3085e 0x260c1a9811f0f7e 0x117c08384bf1b4e 0x97c06045af8d76) (w 0x22438c871f061a 0x47c4bd87bf05ce 0x82c6d389e9021e 0x1aec2d6838300fe)) (q (w 0x13a443087e701d6 0x22140c785af10ea 0xcc2060c86b0836 0x1c00a81210416) (w 0x21cc048807f0186 0x218420f842f0fce 0x3ae0c784e90ad6 0x1adc16383cd10f5)))) (q (q (q (w 0x279c68d845d0f66 0x21d422f81070a36 0x15642ab814901d6 0x220c0c780c10a56) (w 0x8e4405841b110a 0x37941d640c1910e 0x3ae43f886f10e6 0xf347038e411361)) (q (w 0x332443d87b10c26 0x1a7c43f886f020e 0xbbc0f280eb1106 0x19d4228867905d2) (w 0xf4c24d89db054a 0x21d44bc8d05092e 0x1a7c42e85370236 0x30443b841b110a))) (q (q (w 0x30644382391016 0x3ae34186950909 0x160a060c0c110d9 0x21e40ca88870e4a) (w 0x12344b442398182 0x65444382390aaa 0x21d211cc0c110f2 0x21dc1ee84530422)) (q (w 0x153c2aa85530292 0x97e0608879110e 0xd761ae8d411cb5 0x21e444387250691) (w 0xeb611c825f0182 0x114c43b855f0afd 0x8e412f83ad10ea 0x21e40ca88870e4a)))))))) (q (q (q (q (q (q (q (w 0xd8443c41958182 0x128211cc8870182 0x21d42c185850aaa 0x1c9411c887708a6) (w 0x8e644380c110f2 0x524281829d1109 0x202c39283df01e2 0x114c43b8239032a)) (q (w 0x15fc44380c110f2 0x1c9422988770aa6 0x97e44380c110f2 0x110c21e87ff0291) (w 0x56a1d6c7b30f62 0x110c21e81490942 0x56e0608879110e 0x154c07884a10afd))) (q (q (w 0x21ac092886c8837 0x11341ee848101da 0x65440584a10a52 0x221c12188850e4a) (w 0x21d40ad80c110f2 0xaa21eec23904be 0x46c05380b106ba 0xb9c5cf87bb10da)) (q (w 0xf7459a8c5b09b2 0x56c439841b10ee 0x90c442869f075a 0x8e420f825f10ea) (w 0x30443c872510fe 0x6640ca880b110e 0x21d2053c0c110f2 0x29c44140b188a6)))) (q (q (q (w 0x13a416c8984814f 0x32f409087be8183 0x52c4d8415b9802 0x8a417a816907ee) (w 0x2afc2b6856b03ca 0x13a43608a0f12b6 0x52e29e86a316ee 0x656436895d014d)) (q (w 0x21f211cc0a70a7a 0x90e44180a709a6 0x18940a480571841 0x90c6b585a51802) (w 0x21e4053837305e6 0x97e22f886d0472 0x5843df81390291 0xb1c4058dc719ea))) (q (q (w 0x283c0c4819d09b2 0x34f4003887b0c26 0x97c0cc8a7f007e 0x8e443c8883014e) (w 0x58655080a68273 0x4e609c887710da 0x5220cec0ed0249 0x143c393889d05f6)) (q (w 0x11ac3e088771a6a 0x238212fc139110a 0x22143e0887714fe 0x21aa154c13908d6) (w 0x2644eb863f0f16 0x21b41798b591bf2 0x14f45bb82a9008e 0x97c43c887f10de))))) (q (q (q (q (w 0x21dc4da887b0d42 0x220c23581390f82 0x17e462142a9814e 0xdac0ad80771982) (w 0x11ac09c87c110ee 0x56c4eb887c85b3 0x12141a1853d05e6 0x29c4418a7f10da)) (q (w 0x1f0443b845f0d6a 0x221412f887908d6 0xdac5ae415b8272 0x3416c834104bf) (w 0x22141548c4d02b6 0x11ac09c87c110ee 0x1af42c6806082b7 0x1ec43108c0106e2))) (q (q (w 0x1f0443b815b0b9e 0x21b2030c46b0272 0x196c2b584db19aa 0x21bc388870d0c7a) (w 0x185c30a80a710fe 0x1b1c383844a8273 0xbcc436415b8d92 0x16640ad87130553)) (q (w 0x1a8443f886f0526 0x178c09c86770c2a 0x2ea4333415b814e 0x56c10382d98c7e) (w 0x284c364861710fe 0x29c2f181390cea 0x196c05d879282b7 0x1b1c364815b084a)))) (q (q (q (w 0x4e6053886f0272 0x4e40adc08710f1 0x4e6442846b078e 0x202c05ac0b510d9) (w 0x10bc63e856b14c6 0x21dc439808710f2 0x4e443a87c100c2 0x29a09cc613110a)) (q (w 0x2d4003435d8a7a 0x10bc1ae8c7d0ad6 0x298c405806110e6 0x21d40018876816b) (w 0xeb600187c086bb 0x275a18bc341062d 0x344c64443dd8a56 0xf9c2558a7f0a56))) (q (q (w 0x1c13c82a5021e 0xf9e22f86bd05e6 0x221405382f30485 0x202a121c45f1a26) (w 0x41c355827919fa 0x90e12180ed10d6 0x84e1df85570425 0xefe31f8ba50ccd)) (q (w 0xfde4a380851209 0x2522095c0850255 0x14ac63e86e30306 0x292458c89090c6a) (w 0x1ae4422864f0e46 0x240408d84c88837 0xb9c21d8299043a 0xe1450a421d908a)))))) (q (q (q (q (q (w 0x126c33089010cf2 0x18443158007092e 0x18bc1b686fd0236 0x18d429583950736) (w 0x1c5c58c841b1212 0x193c35c821d1492 0x1b6c1fb848b0e46 0x4ac0018085108a)) (q (w 0xeb40018085099e 0x89c649412b8db6 0xe8c217814c843b 0x10ac1c942279362) (w 0x35c24c43858372 0x1cbc3e182bf0ca2 0x395c37a83890716 0x2e9416b83bf0c3a))) (q (q (w 0x1a7c2fa82050c7e 0x1b403584050d82 0x15f449140d78126 0xd8c0cb841f0a56) (w 0x17d45bd87fd106a 0x6840a3420580de 0x25b406d87730f52 0x395c21584f90c6e)) (q (w 0x1874113872f0372 0x62450784d9040a 0x17d438180d70ab6 0x1ac20286c10d3e) (w 0x1db206bc09300da 0x16dc1c4814d0232 0xec422c853f092a 0x3c206bc06d01ae)))) (q (q (q (w 0x300206dc3610e4a 0x9e453240f18242 0x4440da83fc828f 0x25ec502885f133e) (w 0x331c26086fa829b 0x81607c80068373 0x23f4351896708ea 0x14ac28b822f09b2)) (q (w 0x6cc179843d0b06 0x1c9c05e822d130e 0x1b3448942278a26 0xa9c17981df045a) (w 0x11d433e8117054a 0xfcc11388eb10a2 0x24544c384d90366 0x23f410288fd0d46))) (q (q (w 0x26420d9c517045e 0x183439e41df84ca 0x259c35185e30132 0x18fc31e87110ce6) (w 0xb8c11742058e26 0x5d435980f90372 0x44408b82051222 0x12cc17982a512ce)) (q (w 0x2a9c295894d17c6 0x231c48a891919ba 0x6cc66382790706 0x5d6393898711fa) (w 0x15840ba80fd0459 0x246207ec0070e4e 0x7d45f182f3040a 0x6fc35984b3045a))))) (q (q (q (q (w 0x15fc0dc8c1d0a56 0x1c9c4638915198e 0x6cc00388fd130e 0x3e4503822e82eb) (w 0x166c33c8a9301da 0x1a8c0fa85e90656 0x3f400388eb11fa 0x6cc39386fd0c22)) (q (w 0x1c9c37e81750c56 0x51c11740fd8366 0x1c07e82c705c6 0x6644c388fd0d46) (w 0x162431b811c81fb 0x1a4c21c830a823b 0x5d636086131b6e 0x6ce2a585430629))) (q (q (w 0x5320dcc049054d 0x3f416a8007083a 0x2454456887711fa 0x8145028006840b) (w 0x11bc55f4205915a 0x165c0d086c50e0a 0x1bbc6dd81d70e6e 0x378c42f80fb01e6)) (q (w 0x1c3518279140a 0xb544638915040a 0x21dc47e88ad01fa 0x2afc0d08bfa840b) (w 0x75c0ec86c5190e 0x1bbc6dd82a70b2e 0x9e442f80fb01e6 0xb544638915000e)))) (q (q (q (w 0x23f435188ad01fa 0x1cfc3d5422790ee 0x267c0cf81b50632 0xb4420e876d10ce) (w 0x91c00381d90d46 0x22b407e82d5122a 0x89c157887711fa 0x9e40034227840a)) (q (w 0x89e4568227054e 0x1cd417482ef0ee1 0x22b40888226845f 0x91c10c822e848f) (w 0xa7c00386ef022e 0x22b443b8205044e 0xb5447e88c7122a 0x1c2414840fd81fa))) (q (q (w 0x2ab41c8420581f6 0x146c1b6422783f6 0xf742bf42478a12 0x11845c88006853f) (w 0x27241848cc6857f 0x75c0ef43158ac2 0xecc3af87370382 0x1b0c30c89cb0f42)) (q (w 0x2ae4375857501de 0x144448d81c19032 0xfcc18a84d90a1e 0x24542c887e506da) (w 0xa407680fd118e 0x217c13c86a50526 0x1c9c1fa41df915a 0x272448883cd1236))))))) (q (q (q (q (q (q (w 0x22b442f80ed01fa 0x1c9c57b43158ac2 0x136428881c08633 0xa413c88c7122a) (w 0x28c2da81808383 0x16ac6b780d10bf6 0x184430c88770c0a 0x1d0c0c4867f0dd6)) (q (w 0x1f6c48e80470d82 0x114434c84630e4a 0xd2c0e08483198e 0xfcc18c891b10e2) (w 0x1adc3f281df06da 0x6bc01483150b22 0x217c35280ed0526 0x3f44e4891504f2))) (q (q (w 0x1c1c18561115a 0xafc35b83148147 0x3f40518501000e 0xdb2051c383115a) (w 0xc63938031198e 0x2b2068c43d0a41 0x154c2c180d11ad6 0x70635b853a8303)) (q (w 0xb140f741df88be 0x96438f41ef86e2 0x1a54254864d1376 0x9661b886bd094e) (w 0x1a6408487ad0b61 0x296a18ac47f0902 0x2a3c06843198212 0x1c94056438b9b92)))) (q (q (q (w 0x43c4bd82f31282 0x22cc2a680e7000e 0x48425440ad9ad6 0x1a2c24180df06e6) (w 0x153442a80ad0d02 0x24fa056c45f1ad6 0xbcc31a8cb9010e 0x3743ef805d02aa)) (q (w 0x372445986810906 0x169442c836b1282 0x117c65f84af087a 0x43c6ea8a6e81bf) (w 0x34d449f88b30a3a 0x117c4d28681000e 0x250439285628747 0x117c4d286810746))) (q (q (w 0x37c056836c8747 0x7a06fc3a3015b 0xe2c06e83a100ae 0x1a0406f8c0106e2) (w 0x110c19d803f134a 0x329a02bc45f015a 0xeda056c373189e 0x2b46e3810305ba)) (q (w 0xcec01f89a50d02 0xfe02b845f0886 0x18543be87990239 0x152c2a185d30c02) (w 0x3760868952815b 0xdcc2578ad90031 0x117c054801e8033 0x37e0818dc7007e))))) (q (q (q (q (w 0x11fc18e81210031 0x40c16e80df0d02 0xfc02b845f1b8e 0x15c16e831c81bf) (w 0x1a0405484810686 0xfc22f80df0906 0x39c07184d680af 0x216402b801d0a9a)) (q (w 0x37c24186810d06 0x24f201fc45f007e 0x24fc4a0892d0352 0xbcc05689d680af) (w 0x3744a840a9929e 0x43445d40ad926e 0x12ba06ec8b11172 0x1434280801d023e))) (q (q (w 0x357c01940df807e 0xd0466480338742 0x11f401940e388be 0x39e50c89348067) (w 0x2a42e986130015 0x218c06e80ad01ce 0x24c65f83830916 0x1214192801101c6)) (q (w 0x18d402b845f0912 0xd0c00f805d02aa 0x12240718033090a 0x32fc25785510b4a) (w 0x441b680d10c1e 0x140428784d908be 0xce06f803f0a1a 0xfe28185130c1d)))) (q (q (q (w 0x15e151867b16ad 0x7642f088e906b6 0x24242f8887480bb 0x2a9c05e84ce8153) (w 0x2a409588e9138e 0x1c9c481856111fa 0x2b63dc89088153 0x68a05ec379034d)) (q (w 0xacc12a40dd85a6 0x15e0ec805681bf 0x15c1738241026d 0x39e2f681e681c7) (w 0x15ea086c20d05bd 0x45c153411d8d62 0xf7c197415583ae 0x4ba0d1c55306c2))) (q (q (w 0x28a0d3c0770242 0x83616989190bde 0x65c2b984310fe9 0xa6448d42418306) (w 0x245443b8d89029a 0x5364cf82e71092 0x92e125824f1409 0x93e2f882650cce)) (q (w 0x206212ac3391629 0x4960768107024a 0x8ba013ce41004d 0x217c1498bfd0362) (w 0x332216ec2790d4a 0xd945cc42df820e 0x332c3ce83f31226 0x11c0d78ce309f6)))))) (q (q (q (q (q (w 0x1f6c14b885f1236 0xbf440c80ed024a 0x245416f8cc90f46 0x1adc1c186a504f2) (w 0x107c0be431d8582 0x14c1b283a10f36 0x170c526853906a6 0x18dc0ec82c3042e)) (q (w 0x278460e417d8706 0xc5c1d283a907be 0x194c0be89130bee 0x24546b7831d08c2) (w 0xd041c188771092 0x48c187417d8582 0x16c411d8044842f 0x85c04d41c5838a))) (q (q (w 0x764425881e8137 0x9e452680a103ae 0x85e22f821683af 0x1b047168a3d0ba9) (w 0x22cc45d849d0c6e 0x2804490423b915a 0x7640c785811226 0x397411d8a4d03ae)) (q (w 0x117c22880930d4a 0x4bc0cc84a483af 0x6bc06381d7021e 0x118423586330b62) (w 0x1adc34c81c509b2 0x22b40be891c838b 0x7144608085072a 0x173c1c180610016)))) (q (q (q (w 0x117c04d821706a6 0xc7c074868f0d2a 0xe84208836f07e2 0x194c1d485f7076a) (w 0x1c00883410582 0x4dc68488ae8137 0x1c6c063863704c6 0xc3c030830119da)) (q (w 0x11ec097845f08d6 0x207c06e893e82fb 0x13641c1800b02fa 0x71c1048655035e) (w 0x146428683eb0b62 0x44c1a985cf0a36 0x17dc22f838100c6 0x194c1a083a10752))) (q (q (w 0xdd435b80070022 0x1a6416084610136 0xa540ac88ba80c7 0x22ea06ec6a510be) (w 0x12089c80f05a6 0xb240accc110f86 0x24fc41381d900ae 0x15a0bec1b51236)) (q (w 0xb4c40f81d902b2 0x181c0be81250596 0x18413c899f036a 0x1a9407684510226) (w 0x18ac07680dd08be 0x3a4181812d0c22 0x26c1ba800700c6 0xe842e785f706a6))))) (q (q (q (q (w 0x1a641a086b70752 0xb04008865308c2 0x1861ef852680af 0x4a031c3050219) (w 0x48c198409b8812 0x1ee449440dd831e 0x43648d894f1006 0x11a4030847b01b9)) (q (w 0x15c16084610022 0x6bc71640dd88be 0x18ec29885b11362 0x15bc308861b0c32) (w 0x9b40c386690cce 0x24c3dc88771226 0x48e00586a5172e 0x48e0918c9d0fe9))) (q (q (w 0x71c38a80630e3d 0x18dc2d880c70076 0x9b433486670c22 0x21e449089270fee) (w 0x173c06e810d0246 0x102420584bb015e 0xdd41f9840d087e 0x136423d83df00c2)) (q (w 0xd0435b846b0706 0x117c34c86950d1e 0x4402b8469083e 0x2e8a01dc2c108c2) (w 0xffc14a88c90cf6 0x249c40d892305a6 0x18e35288791242 0x6d433d8ba31189)))) (q (q (q (w 0x2be14882950362 0x156a06ec2650519 0xdd2086c6e50db2 0x26c43f183c9087e) (w 0x43433484f304da 0xb4440c895701ba 0x114405782d30596 0x1712091c6a5083e)) (q (w 0x20920acc2d309e2 0x56440f880b0246 0x48e20f806302f2 0x72c0bec4df1ae9) (w 0x255c05780dd0592 0x24fc413892907fe 0x251c48d894f110a 0x173c2fb80470246))) (q (q (w 0xc5c096832101da 0xd0401d8dc701d2 0x107c22f84510126 0x1184008805708d2) (w 0x26a01dc6a50582 0x1a641d2815f0ce2 0xf8418a83988137 0x1a5435b837509f6)) (q (w 0x18dc06340e988c2 0x1fd413686670e46 0x2143c688771232 0x1adc2d8845f08d6) (w 0x26543fa41238d32 0x2143c688771232 0x16c409189f3018e 0x1a6434786b708d6))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc3fa40c788be 0x48e04288771232 0x10fc20580c70c22 0x173c2fb80e9081a) (w 0x117c1a0803b0136 0x4402b841f0ca6 0xee00382c108c2 0x199c5d586371239)) (q (w 0x1844057826d058e 0x48c43b89190fea 0x113c3e280850f1a 0x1a9420f83df02f2) (w 0x20640ac891a80af 0x434334409b921e 0x6c21a826d01ba 0x207c40588250fc6))) (q (q (w 0x6e2e281590596 0x200c41384351965 0x24a200dc01b129e 0x26c00d806380c6) (w 0x15c1d0836f09f6 0x191a00dc04709b2 0xd043ff850d0c4a 0xb0400f80770f46)) (q (w 0x15e35b803b05fa 0x31c2057c43f16b5 0x17c01c40c78306 0x18c0638a110742) (w 0x6c05784fb0136 0x11c26c80ed0126 0x17dc5d3401b80ee 0x13ec262806080bf)))) (q (q (q (w 0xdcc12f84a90742 0x6a031c0770242 0x332400380630c42 0x7c02b807700be) (w 0x1e8c35b82fd0582 0x6e1a0803b05be 0xee231846106e9 0x1f0202bc68d183d)) (q (w 0x21c442405f81be 0x29a04dc24300c7 0x26e436809b07ce 0x2be436816100bd) (w 0x1cda04dc09b10ee 0x8e402f40c7809a 0x29ea02fc09b10f2 0x8e443c40e9864a))) (q (q (w 0x2d4441410d8136 0x17c43b809b10f2 0x346202fc10d110a 0x215c1b2409b89b2) (w 0x1984720842f085a 0x202a05ac5d90c6e 0x1bfc00382e31426 0x21c43c80b50c22)) (q (w 0x98c35f867500aa 0x21fc2ec8d2b1506 0x21dc02f887510de 0x2b3c06f88850d66) (w 0x29c441805f10ea 0x4362288476816b 0x18a091c9490cd1 0x18f432840638d82))))) (q (q (q (q (w 0x4b637f89170d7e 0x26c4110821f13f5 0x1984334863d0496 0x136c171812d0c22) (w 0x384509856b1016 0x21c5f18879085e 0x1a8c437887f014e 0x9e402f887506ba)) (q (w 0x267c112882e825b 0x139c236846f046a 0x21e422a842f0ad6 0x21fc0538087025a) (w 0x1ecc1ae859110de 0x17c43a88731106 0x65444286b3016a 0x21b2096c86d10d6))) (q (q (w 0xf1c3bf81cf0da6 0x280a0afc0a700be 0x57c44280a71326 0x283c32c870c82c3) (w 0xd74229887909d2 0x2214360816110ee 0x21d4053888302be 0x10cc620415f80be)) (q (w 0x17dc2c68d6b01a2 0x31020b0c3710d7a 0x113a0bcc6bd002a 0xeac2068035016e) (w 0xd61a28c45074a 0x1efc02c8c270865 0x17dc2c68179006a 0x5841b88a030d7a)))) (q (q (q (w 0x21f40af812c806b 0x11942534059816a 0xd41b886bd0a56 0x10bc69d403580b2) (w 0x69425b877c816b 0xa9402881e10ec2 0x9e443540b78546 0x32e416b8401016e)) (q (w 0x21bc43f80b30d82 0x1a8c2da80590b22 0x21d401a88731106 0xd643680a700be) (w 0xd4442853d02b5 0x29c17980a700b2 0x10a41c6403590da 0x152c1d940b7864e))) (q (q (w 0xaa4387412d8a86 0x21e4441863700c6 0xd443e80590a7a 0x114c4834035814e) (w 0x21d401a887700b2 0xa74405403580be 0x21da02cc05f10ea 0x17c43a8453010e)) (q (w 0x2c2031c059110a 0x124c1f640b180be 0x8543b68d9f10fa 0x1644437887f10a2) (w 0x21d4354803509b2 0x56e36083f300be 0x146502805112f5 0x21ac165815b05e6)))))) (q (q (q (q (q (w 0x21dc507822910da 0x29c3608453157e 0x145428288850292 0x17c43a80630a2e) (w 0x18e439803509b2 0x382a0adc703014d 0xaf422b804d01f6 0x38405b8479162a)) (q (w 0x2de21786b1064e 0x18c43c84d90665 0xd40ad888710e6 0x1ac410a885080c7) (w 0x18e031888281c3 0x56e31b8b5910d9 0x2f20b0c0a71106 0x16342fb8a0306e2))) (q (q (w 0x2f6053870300c6 0x2f605e816110f9 0x2f435e815b10f9 0x2f643b80a71106) (w 0x2f429a815f0261 0x18c02f8875014e 0x2f40588878817b 0x145428281488163)) (q (w 0x4c605e8879006a 0x47c3df83450589 0x5240adc43d095e 0x20b42898503007e) (w 0x2f443c813b006a 0xfe03180b110ee 0xfe01f80591109 0x1414098860f02b5)))) (q (q (q (w 0x21dc09d803f0a2a 0x18c05e88790162 0x220a01ac82d006a 0x1f41d0832507c6) (w 0xf9408f85cf0f7e 0x10f425785511982 0x141444281490c1e 0x20b426c85170a2a)) (q (w 0xfe01a887b00be 0x14cc01e830902c9 0x18e6b58a8680b3 0xd443d85d1014d) (w 0x220c02c806306a6 0x3c0a48d6b10fa 0xd408f87bf00fa 0x328c0c8803f19ea))) (q (q (w 0xd4c2e88882801f 0x16643e803510f6 0x21b417989d71105 0x221c02c84a90a56) (w 0x1efc65e846710fa 0x3e0c8800f0fc2 0x220c0ba87271109 0x1c44385cf0792)) (q (w 0x1dc4d58c3f0032 0x3c00683730242 0x21fc0c8803f0a66 0x21ec02f887510de) (w 0x10fc03a400f806a 0xa1409080d3099a 0x1f9c1718657003e 0xdc435e882d1562))))) (q (q (q (q (w 0x21e401a8883197a 0xfe381805f001e 0x21ec01f81ad1109 0x3c43c80351106) (w 0xfe053805f10ea 0x14e47208139000d 0x18dc2e889bf12c6 0x122c437887f1106)) (q (w 0x21f443d85890706 0x21e401a803f10c6 0x27a201fc0a7001e 0x1d4651886d066e) (w 0x2ac42b587e7083e 0x13dc28f836b0a7a 0x29c00381a9110a 0xd443d805f1106))) (q (q (w 0xfc26c800f10f2 0x18dc115400f831e 0x1662178230807f 0x2c5447380c70719) (w 0x22140438879085e 0xa4003826901e6 0x19cc33c8db71526 0x21fc2cd83db0b42)) (q (w 0x21d422486ad10de 0x21ec43985e500be 0xf62031c00f006a 0x4e429c8c2d042a) (w 0x21bc43f8595004a 0x21ec30a805f10ea 0xa6c3d24075806a 0xc1c2cf82150ce6)))) (q (q (q (w 0x1854437887f00ea 0x2c5402686ad1686 0x1794224842f071a 0x21d4439803510f6) (w 0x398443c800700be 0x18c3088613110a 0x29c01a887b001e 0x380c0f3400f9106)) (q (w 0x2eb4339829a809b 0xd72031c5a10b3e 0x17c01a800f0f62 0x21c6928878801f) (w 0x2bc43b805f10ea 0xd443d8487110a 0x220c053887f10de 0x2642007c00f1016))) (q (q (w 0xacc07e40358bea 0x664062405f88d6 0x272407b40758e4e 0x1c9c2b08075010a) (w 0x141c5b64075810e 0x143c35a801b166a 0x247455382b3121a 0x1c9c03a80870332)) (q (w 0x2cd4283836c80eb 0x664553850f0036 0xa7c05440a78e4e 0x2c17981990e4e) (w 0x29c02f80750706 0xbcc4eb800a815f 0x18bc21e85830a56 0x1c9c05380a9015e))))))) (q (q (q (q (q (q (w 0x17c0cc80750706 0x1c47188fc814f 0x1d402f80a70d6a 0x1c9c6874075810e) (w 0x8b43858954814f 0x1c745ab80e30cf2 0x177c09a800f00ba 0x3f447480a906b6)) (q (w 0x1d4393808700be 0x1e9c583405d814e 0x214475845f05f6 0xacc04388ea814f) (w 0x17403a80a711d2 0x21c02f80a8814f 0x2462057c0a70bbe 0x17bc0578087010a))) (q (q (w 0x1b4401840a7814e 0x66439386b50df6 0x7d4124890c8063 0x3c09b85d7158a) (w 0x23a4054812b06b6 0x1a9401888fd120a 0x17c31780a700ea 0x3a018c05d010e)) (q (w 0x23f405482790782 0x27a053c08700be 0xec27a8d130206 0x504226809706da) (w 0x29c1fa85850632 0xc416d82e3097a 0x21c0cc805f0c5e 0x1d4393805d0022)))) (q (q (q (w 0x18ac1b64031800e 0x176174897c8077 0x54a02fc0930295 0x31a03ac55d18ba) (w 0x25e1c9838d0046 0x22aa04fcc371155 0xacc48e40a79496 0x114c45640a9921a)) (q (w 0x2432057c8af1156 0x2c648588ab12ba 0x188a05ec0311159 0x1e243e382f71936) (w 0x7f4035872d0e52 0x23f400d88eb0bea 0x3e407780f513f6 0x8041ff82230362))) (q (q (w 0x20642c886a5118e 0x9c402a8034818b 0x1ac3aa8b150fae 0x1ca400d88eb0bea) (w 0x3bc07a88fd0672 0x1dec3ca829501f2 0x1f1c3e587c904f6 0x206406286290dd2)) (q (w 0x1a9446386db05c6 0xd605e890f0b22 0x164436d82ed0dd1 0x184401a8bab123a) (w 0x2a0c0f140c58d66 0x1cb43978761185a 0x7f401181f70096 0x19dc13e89190be2))))) (q (q (q (q (w 0x6c4148829313f6 0x2eac48e80c50446 0x1a944638915006a 0x2f448786b30c22) (w 0x1241c988ea8047 0xb7400d842d07aa 0xa9c07788fd0046 0x217c0a381d91bc6)) (q (w 0x20643c688ad04f2 0x12f4171864f047a 0x24543088bab058e 0x1acc3528849118e) (w 0x2f448c85f1121e 0x3bc0aa82dc8047 0x9e442f81d91bc6 0x17c44638915115a))) (q (q (w 0xb8c40c82c71232 0xd6424864f0f1a 0x23ac21782410245 0x1c8c42482990036) (w 0x184405e890f1232 0x1ad44c784d91756 0x2840aa884a8093 0x231c48a80491b12)) (q (w 0x22b413c8b3f1032 0x12648c85f1006a 0x22b43c685970b7d 0x148c38d81c30c6a) (w 0x2eac4c783eb0dba 0x362416486b30532 0x47433c8457036a 0x13ac39583ff143a)))) (q (q (q (w 0x212446389151032 0x23f401a890f0e46 0x24642f880bd0092 0x7645c082068097) (w 0x19e435c878d1746 0x136427b84750e2e 0x7d40d886b3131e 0x219c42f899f029a)) (q (w 0x1c8c36d86a5122a 0x17c402488fd006a 0x22b402581451232 0x10bc0dc8a948097) (w 0x19a45348c8103b2 0xc4435c82610f1a 0x212414c80230e2e 0x2f401a890f0e46))) (q (q (w 0x3cc07d89190be2 0x20640c788ad04f2 0x12447e804b01f2 0x23c0c387f48047) (w 0x14ac20584190ada 0x1c5c38a84e305fe 0x2a243c686b90c9a 0x136427b80231222)) (q (w 0x2f448787230d9e 0x3e440c818f115a 0x123c02488fd0096 0x3b407c8819031e) (w 0xd402488fd0096 0x24c06040238e46 0x12635d81ba806b 0x23ec4028cbb1051)))))) (q (q (q (q (q (w 0x2bcc6e789008097 0x28ec268408f8fe6 0x23a42758814818b 0x3de636871e818f) (w 0x48e45788610fd5 0xa095c5f10005 0x2b43f941318bb2 0x32c20780a4815b)) (q (w 0x65c104827501b2 0x2c2c37b407980f2 0x22c400d88a8814b 0x4e665e801e826b) (w 0x108c0e6849115f1 0xff4127878f149a 0x6d40db80050e52 0x116422d827916d6))) (q (q (w 0x100c1c7413b8596 0x1dc4036802b070a 0x4ec4cf80a101fe 0x116c22c814f0596) (w 0x17d435280930cea 0x4ee13c86ef16d6 0x10ac33f86c30f41 0xe4c55481a106aa)) (q (w 0x2ff401581d9071e 0x10ac15d414180da 0x1b0436186df0f42 0x295472283bc828f) (w 0x51c33f81a10c26 0x9dc24c8ac707f6 0x1f540a0872f02ee 0x38b43b687710ee6)))) (q (q (q (w 0x1a944cf80a113f6 0x9e43778b6b0bea 0x1b044e58c2e8283 0x67c3ea81eb0cfe) (w 0x143b687731822 0x51e0db81b504f2 0x744132838903f5 0xd6c02e8147049e)) (q (w 0x1bbc2fa86a50126 0x30220a4c13b04f2 0x134453414b855e 0x2774195866d08de) (w 0x34d4020860e809b 0x4a020c37308be 0x1abc06584cb07be 0xc24186816502ba))) (q (q (w 0xa406440138112 0x10470088ec8053 0x117c69084a71302 0x32e3678b4e8193) (w 0x5364568085130d 0x53e2ab855906d9 0x13e28f850b009d 0xdd206fc0df07ed)) (q (w 0x154c0df401d803a 0x2fe05f800682a7 0xc6a0a8c11f02a1 0x1aac716415b8d76) (w 0x57e35c84c682bb 0xf3a0b0c6bb0425 0x156412c4175941a 0x5e636782aa82ef))))) (q (q (q (q (w 0x2d7a0c8c0110509 0x177406e41958c06 0x1e6006807881bb 0x2ca024c43b0091) (w 0x17dc1be40b38d52 0x6a635a81aa834b 0x12052c6b50149 0x1aac1344005836a)) (q (w 0x6b6049822e8357 0xf2a0d7c20b000d 0x180411941b9875e 0x5ec177855c8377) (w 0x2934377816f05d2 0x6fe0ec82791bc6 0x79c51a828f1969 0x2b520e1c32b09d2))) (q (q (w 0xefc4d841c58d46 0x246c10688ea838f 0x18b400741cb8e4e 0x3d407782e905de) (w 0x252c169885f12fa 0x1a940e58cf112a6 0x3d63928727000e 0xfcc0ec86ef028d)) (q (w 0x120c00e800f08a2 0x24dc35b87e5057e 0x254413c83cd13f6 0x1c944a5872712a6) (w 0x1c35281070a22 0x3c0a481408397 0x118400e849907e6 0x59422e83e908a2)))) (q (q (q (w 0xbbc52681cb058e 0x1444083897d05d2 0x20a4001811b0422 0x254c48e88fb1296) (w 0x158427f822d12a2 0x1c9c00381990126 0x67a0e5c0f50e4a 0x11441a7867f0b22)) (q (w 0x11743b683e9007a 0x73616382cb02ca 0x28c31b863f0e86 0x84428881071972) (w 0x206436082f30bde 0x246c47580fd1232 0x3d40e58cf1122a 0x66400386a504f2))) (q (q (w 0x19c08540f58e4e 0xa24041810f005e 0x7340b289790516 0xc940838511058e) (w 0x35c007402f8422 0xbc0c4865b0726 0x114c45a8211064a 0x29c44ce86cb0332)) (q (w 0x1b04454869f0ad2 0x1c9c45d8725117a 0x156a017c0071172 0x44c0c486eb09ca) (w 0x1db408c802f101e 0xbd4176863d14e2 0x1c2a4895b133a 0x2bc45c869f0d82)))))))) (q (q (q (q (q (w 0x22a445d88b5117a 0x158404980f5115a 0x1db2017c7250e4e 0x1b4657406794e2) (w 0x63b181190002 0x430e86c700cd 0x22ec2db886d0a92 0x238c5bb8835029a)) (q (w 0x122c2f784050a92 0x22a2033c7030126 0x23a2033c06719e2 0x267436588f9010a) (w 0x19c2a481310c6e 0x20e30981b880cf 0x43c295867300c9 0xbcc4bd89d70e1e))) (q (q (w 0x311400f40658c6e 0x163412d840d0866 0xdc435e8a030bee 0x43c28e88ae81af) (w 0x31ac284825281eb 0x3652085ccbf0b46 0x42e426810b197e 0x247c4938083001d)) (q (w 0x42c1ca8929000e 0x42e00d810713ce 0x247c08585eb001d 0x17ac041410b8036) (w 0x95c10d8a068227 0x292438b831109ee 0x17c4007411985c6 0x43c3f688ae82cb)))) (q (q (q (w 0x36543808d1706a6 0x23fc22f892102c2 0x23b42f7890f0d76 0x146c1a384808397) (w 0x263c2a2864483af 0xb4c49486b50e46 0x6a20f0c45f058e 0x1dac0ee41e38e46)) (q (w 0x1adc53d8c0b0696 0x78c49488cd123e 0x360c40d81e1124e 0x2e820eec45f059a) (w 0x2d5c31a867b17aa 0xf320f1c1d9026e 0x29ea0f3c85f01da 0x4fc4f541f58696))) (q (q (w 0x34c6bf84830902 0x7de4f58480827f 0x22ba06bccbd01ad 0x6c476420185de) (w 0x22c03c4209923e 0x8046b288ae80f3 0x267a045c879000e 0x502016c02d0056)) (q (w 0xb2c00242018276 0x23b2105c99f1a62 0x2aa448f801b0402 0x232c42584150056) (w 0x122c1ca89291246 0x9e45b585f10116 0x1f5a015c12b11fe 0x186430288ed06aa))))) (q (q (q (w 0x1a245cf801b0f1e 0x7b448f872901fe 0xac0db81b5000a 0x24a434f89231196) (w 0x17c4045848b072a 0x4ac47f827916d6 0x524104402b949a 0xe544948923036e)) (q (w 0x52609588ff0916 0x5240ae814116a9 0x9dc22d849907f6 0x248c465802b01de) (w 0x1bbc5b5812b0116 0x9e424583951252 0x116c1dd81468057 0x82c0f582cb04ee))) (q (w 0x2934015899f1a62 0x3c2f886ef0236 0x1a7c49188cb04f2 0x24a42da80070116) (w 0xae493848b072a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8052374135008961297316442509058089),(1,6980034645),(2,2150150837085366486082543937691666),(3,52),(4,222108194734179),(5,917576),(7,40),(8,163),(9,77679387575490026620911749),(11,42540427780247549262988569820449505300),(12,8302003219252859027591),(13,15369674953),(14,119860929085644),(15,9798992004),(17,9408979005951112028201),(19,53836026009000789738041372813879246921),(20,3099219652964123844614),(21,1040454665668059191),(22,37936842579973),(23,141302345416904),(24,16980385847),(25,123709488275657),(26,69827377766485),(27,126457260597391),(28,66800826099900788803485832),(29,1139541013222342862),(31,1416251145350923403467188999759865823392972832),(32,76472749413385053704609954),(36,77380661294733387281825954),(37,76774168945799151578226785),(38,633901768509583003671746486313),(39,1139532215585316918),(40,34088551882759),(43,1148548762098712766),(44,2515298597341651348065471051612188),(45,1010196855158174859230102298690),(46,47832715681845),(47,572025879267123285),(48,9298167940976811319452),(49,95044010397089631148061912522146812902556398017413156),(50,64984448786244979776741429),(51,900789752046477365),(56,1135026966690889852),(58,20771337609740637496645279236191780896),(60,11611021445),(61,923348437818286213),(65,64379912089461370216947753),(66,16980287575),(67,16980386007),(71,4624914319735179559005547206967337),(73,67),(75,1012666387158558897180176982034),(76,2576153255908868133860927122948132),(77,121504558489629),(78,14610744602581732540482),(79,1135023660840230966),(80,3837170492802037260324),(81,68009973068750377034784828),(82,77380587633862830148198610),(83,954848889419833398),(84,1144053407936053374),(85,1013427027905249413),(86,954842292350017620),(87,117661972037686),(88,1144052858045055060),(89,563012081533165641),(90,508967238280945737),(91,1260133678131243885693762707725487688963866677),(92,31435023117832311015792677),(93,69826371108911),(94,139103322161238),(95,88517129183253),(96,572025878663045186),(97,62871743399174749788635270),(98,109960827248721),(99,7822320292946741272648),(100,5132058763326517072273310118314056),(101,9445881522748867059900),(104,123709689569481),(105,139653010940109),(107,1144041314314805449),(108,95117487751301),(109,140202833797327),(110,508963388110790697),(111,8322375767),(112,8052379083746471807875246555832326),(113,633902377325937933076073472041),(115,3726656680789190975524),(116,1098996520873787461),(117,138003005079700),(120,1040449725718405255),(122,1008889338182500405),(123,5172633493308243056726681073467526),(126,123709421158486),(127,3099179116718851145732),(133,9408848401019880841312),(134,950323298754396180),(137,7858875987482875699241),(138,2150158273188931589491075288940550),(140,5192928284428497916953255663083668),(142,414377898989232148),(145,1008885488952246326),(146,64685390333463130842521653),(148,67103315993876210384027793),(149,62128246136873),(150,15053115179580162408514),(152,62129319895125),(153,4501284810151336230941),(154,117104699834422),(155,4058752127206894788649),(156,1040449724912550020),(157,170159960956060538612809491313313028841500),(158,8302034745000006516893),(159,5152286703870597840405918261608585),(161,48362493268556455063363593),(165,69826370838587),(166,16980295734),(167,140202699579596),(168,968356941871964223),(169,1148541615004549206),(170,30239925542919),(171,1135030266232471759),(172,563003283292266516),(173,1153061707776221399),(174,68723436593188),(175,9445881522747994726607),(176,1148544363515273416),(177,544759510679549847462585999500),(178,925801),(179,33247747683392912806502438),(186,8302030241950000717958),(187,1148544913002586313),(188,9408979014206577369250),(190,2150175606465101724096830399414301),(191,563012082606710829),(192,9445881507353758081184),(196,69827377856572),(197,123151745474583),(200,127008492937348),(202,38085258954455229361668140),(206,671105067646361629),(207,218259904036963),(208,224307217989731),(209,140202833797325),(210,76171329687287030701695109),(211,968384431541878919),(212,9445881522747994726613),(213,37783101282028116576337973),(214,32038858757263130502414340),(215,47455836112611445993701431),(217,38387305910391853193617452),(220,64379912066943372080095273),(221,172884214057994751550442673791004609822764),(222,454892702778236933),(223,2535563674878206155837746299969577),(224,8449599697538059485390),(225,37782769240641387679522869),(226,50583239294995),(227,1416263396679247620856343973083611479396532268),(228,15302230181),(229,42373807874511833528863656180993130537),(230,90513448060167291433170895379497457149212289883763083555901915180),(233,10805313564),(235,1031441426414805140),(237,69825968529475),(238,5172586444937104761516970343833641),(239,8449599697538193727694),(240,631417127814501630628726218781),(241,5172633486054134205238603736866857),(242,4612235521360111845453),(243,527400239836867544817705869365),(244,15436406918),(247,1040449725382860996),(250,9003042550496724418693),(251,74054823978167353392398468),(255,73752592523262044281217174),(257,270246217769000979),(258,46733271146501),(259,37480611392548597035008028),(261,2535563670040953260794049395326994),(263,7933036810931673301127),(264,123709353918621),(266,14647097636781151133702),(268,382836208453361669),(270,4685981958108189401125),(275,40878588655868438485289975538365308936),(278,1144038014773264510),(283,4612194978517903646793),(287,1108009218089869462),(290,40878446666603678975598469288791932976),(291,121510330744989),(293,61026586763311),(294,16979460183),(295,4169324478868675223593),(296,9076843046385531273315),(298,53836025999096060387258249343827771396),(302,123708816728197),(303,968387732828618887),(305,4685981958661636603974),(311,4095645602710534299716),(313,1148541614467752086),(315,51682885427219),(319,117107988676740),(320,32038821863774984626946052),(321,9371648620262064889941),(323,12483715218),(328,32988905898004),(333,38387896246746154290192452),(344,1139534415213011078),(345,16979255381),(346,262470492295739760873408970758),(348,37783101295547711215804457),(349,7423673909982550660257605707481129),(350,807168341448901064183173947460),(353,4685981958111276490793),(358,127008023134343),(362,138552828133500),(364,4685981958661032509487),(368,572010485164662857),(370,8412237773999182356521),(376,68725651234869),(382,1098995421161267333),(389,170161456479584663999728471862468642512942),(393,8449599695888791928980),(401,21104029996758604189170456233704349749),(404,954848891298914397),(408,7416311779893349351570),(410,631423777755140872551546732710),(411,83021651173429),(412,11953940565911115702276),(420,1153045214564884637),(422,954875284611965060),(424,1026937276964839556),(432,140202833797328),(433,58830852202569),(435,12027736546106405347334),(436,12027736550504854511622),(438,14631420108),(447,1035941177416278150),(451,117656267915319),(458,139103255052384),(459,3837377684775725768740),(461,9445881510652964200638),(462,1040453574143418518),(463,307041168527744598310457147414),(473,15053020595190753755202),(481,1098998719897116820),(482,4169432579004164341805),(488,495452590436827177),(489,53332421566486),(491,17614360195764928077464281604348329988),(503,9445881510652964102334),(510,2535563662182935433296210846433284),(511,238715522013962260),(515,33249260492063837212188686),(531,436900846203306001),(539,563017030140862524),(553,15100207189),(558,544758000333995134207485255828),(563,140202833797267),(572,50583239688212),(576,120960574849172),(580,134705074331846),(591,5192923323600253524790751226568840),(596,122060220711062),(599,1013428127551529110),(602,563013731471810620),(604,141304223744096),(607,1108007568553976006),(614,76775866352537745550262422),(617,572025879736934462),(618,139102516822173),(624,117111747322013),(625,17114325164),(631,73752924114242076028510225),(635,139103053660317),(637,139103053717710),(638,58830784634918),(658,1148541615004565708),(662,2150145892881844370974055009206316),(674,9445881522746920943823),(685,309519165997544756919495245870),(690,959381633353982085),(691,3579096242847157248053),(699,9408979014206107541666),(700,122602056753181),(709,436899746758975541),(711,15436906723),(713,4169401060404647878709),(715,2150098843603716459575852614696964),(722,1040455223410835663),(723,9371648620262064881744),(736,563003284903239712),(740,589329584920792348176835461254),(747,35062759942494163139207209),(749,508963389319012425),(772,1148557008301646014),(773,1076490610653593680),(782,65799361937179488204363274760380432425),(787,1040453574143320214),(805,13503584176538181550126),(807,1148557008704086178),(808,20273079947803985136043448682431397938),(811,990895282651799685),(822,3726625148993387438100),(834,29140346839060),(836,68726724976693),(881,4169459609948582707241),(884,37480722248663321169739820),(887,562979093835259945),(898,4612208489865736052791),(909,1153061708313116862),(912,7637857377803532640389),(916,1751936540138848260),(919,1787965337157812228),(921,2535563671855448907461402672087084),(922,1823994134176776196),(923,1842008532686258180),(924,14647138180724011745284),(930,4169401060405856100425),(931,37480611392548597034950684),(932,37480611401557445557133340),(935,508960089374457885),(937,21103644531929143198848045331077283846),(945,3252519),(949,1008924524165496928),(950,1783483730447679532),(952,1819512527466643500),(953,1842030525603495980),(954,33853833920188962826453008),(955,33539064520726),(961,4169401049959085973521),(962,1382790499314140931340552006288776257144504326),(963,1148541614467727495),(966,139103657705574),(968,3252549),(969,279807395833728110513388732462),(971,19275956084769023402556433813851054086),(973,3252551),(976,14942340130748496445506),(978,14610298737421724516418),(981,4501446953483360460853),(986,69827377619015),(1000,1135025313731870844),(1004,1153045214564819104),(1006,80273342496822),(1008,905311496569012357),(1010,1031448024021835924),(1027,1108003716974059561),(1028,32989040255012),(1032,117654791307305),(1033,2292169798502987674237165998489604),(1041,123615100264526885496700934),(1045,572025878662783005),(1049,307042076661112988414421516332),(1050,17046528094),(1051,3984965149814021595204),(1052,1144032512986611838),(1053,172884213875458018691234231915361341915180),(1059,77380661434351023514378446),(1061,262463237633904823839481896966),(1070,53332153114679),(1071,32989040254996),(1072,62128917282833),(1075,454893802491289620),(1088,68725584339004),(1094,1143983581094928469),(1107,3837377668281373466665),(1122,19275956037725488262696618093675855876),(1124,19275956037725488262696618095085256710),(1126,4612194980714644938793),(1129,609136020754357694537387278470),(1135,5497616179906585468969),(1137,69824827285557),(1139,123314344747336099095494722),(1146,69827176570927),(1181,9445872513899338244253),(1196,15435898934),(1197,69827377741886),(1198,69827377741879),(1199,4169401049959085973511),(1207,69827377766455),(1209,66498963579883003948712076),(1211,69825297047574),(1213,34088551882774),(1214,47832917008437),(1215,9445881522748330311893),(1218,69827377725500),(1219,139102583947318),(1222,495453140528439366),(1229,1040449725517078678),(1230,69827377872990),(1231,30240126828564),(1232,9076870067984168173734),(1233,7933005284632488460420),(1238,30240126607365),(1240,262470492037476332793191841836),(1243,140752589668560),(1244,554003234286264358),(1253,37783470270965980770877486),(1257,463926291520200745),(1258,1153045210403151953),(1259,572019281996005438),(1265,71637267518359673010102420),(1268,905311496099233937),(1273,9445881522749001547998),(1274,32039670540121858879045636),(1276,1148538315932745878),(1277,522450545815232548),(1281,1071983720276877513),(1282,34088551882790),(1283,633901773084911518938060529812),(1285,3837377660034230853670),(1287,69827377856604),(1289,436895898602479645),(1290,3726683695789549985833),(1291,125352715067446),(1292,69827377872951),(1293,1040453574143418566),(1294,414377898519330836),(1296,1026930671908069430),(1298,4169401049959085973512),(1300,9482347116149087568012),(1301,2150190453584585897409895756611588),(1302,4169432588350818664516),(1307,4169419070955336572998),(1308,382843355278901268),(1314,122602056810528),(1318,30240126844950),(1321,30225949719762040749342724),(1324,68725181423645),(1326,2211045119104011747347490360803356),(1329,139102651064477),(1331,9445746392767196111008),(1333,3800484189480675614761),(1336,563017031214342189),(1339,66498778860209895488528425),(1340,8302025743298712887456),(1345,572024230469492830),(1348,463926290647785513),(1353,454910297112125460),(1360,69827377684535),(1362,53332488618063),(1364,4612194982366663966756),(1372,563000534513369133),(1376,16913170549),(1380,609136323133309965396133789758),(1383,572025879736934494),(1387,170158797759864815615706548080821821030404),(1392,15301681193),(1395,53332488618047),(1398,170161456337575601869779096912309474443270),(1400,626471412470813050467133530206),(1401,954842291477291049),(1407,14942340133497879494722),(1408,13422633001),(1411,15302459497),(1418,4169432588350818648072),(1419,508960089911697440),(1423,69825498669118),(1424,123314603042287727034376258),(1428,53332421550112),(1429,53332421115933),(1433,88514310144016),(1435,1153060606586691772),(1436,522468140417458196),(1441,522470889196527684),(1446,4169459613796068098093),(1449,617050326775963684),(1452,69826371133495),(1456,1148536116574019785),(1461,391843407506776071),(1464,1148557009710989502),(1467,8523595835),(1468,8523620411),(1469,62129588469840),(1478,53331683303456),(1482,153825243944835673332837173212984465571846),(1483,68727262240860),(1486,563013731270230075),(1496,1040453574143418569),(1497,40545916528959928319303275651009159238),(1505,1148557009039884445),(1517,4280113054993441464356),(1520,141295700902000),(1521,69825297080375),(1534,468396903785209861),(1537,69827377766462),(1540,69826370846779),(1541,623995532539951397781544075412),(1553,522468140417458244),(1556,563003286043754525),(1560,4612194982366664065072),(1564,37783101295547713162223684),(1567,70126110207819738898301060),(1571,70126110207823587592184006),(1576,8523395679379461947524),(1578,66498484090639526938181777),(1582,53331616145440),(1586,9408979022453518598306),(1589,140202431144134),(1591,119859250946199),(1597,1148557009711120574),(1598,508960090515644448),(1603,15089819494550180372486),(1616,508960090515800137),(1619,1108003720128938134),(1630,127008023060627),(1631,1148536116775346377),(1633,1098999269653364869),(1640,68725987008541),(1641,62128917299217),(1652,53332622778385),(1653,4280086022948169146423),(1661,522450546083667988),(1663,454892702778335252),(1669,85771571437601),(1670,53332622876701),(1675,1108003719927685270),(1676,69825498677277),(1677,1098995421161300116),(1678,1148544913002610895),(1680,1108007568553951367),(1682,69825498619933),(1685,4685981958661636603942),(1690,1139528917520589001),(1698,9261373532570748764310),(1699,572025879535558743),(1700,1031444175731146949),(1702,7268485594932174037033),(1704,75566055071188231870718099),(1717,1040455223679312073),(1719,571987392802971689),(1727,1144037465621504206),(1729,1008923424519667808),(1733,2150158272886700134584118252052486),(1738,1008926177124515936),(1746,262463237855265752723526688774),(1757,454896551404675113),(1762,463901001746030614),(1763,120960574890117),(1765,51682885550135),(1768,572025878663061566),(1770,122604070346807),(1771,60482389106810409663770859335569694761),(1774,9076870068535266394247),(1776,633901772789443812001715757097),(1777,463904850171043881),(1787,572013781216305193),(1789,7268503610982702424105),(1791,463918594066391081),(1804,4612194981816908029993),(1809,140202833838288),(1810,117107921231941),(1815,572024229798355023),(1823,468400752277233669),(1824,508966138500735047),(1829,508967238012370989),(1830,8275502925988131246486228056948781),(1831,4501284810151336255514),(1834,633901773084911518938060529685),(1835,37783433390990833404936269),(1842,3837197511650619736100),(1844,139100904931356),(1845,1144000075715584033),(1850,119688268305299409180672066),(1851,727940178934492593807220351012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518309 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca045c2cb19f5 0x156c30c815d1046 0xae01588ae8283 0x1c0c58dc5115d) (w 0xae007802b1242 0x5e406585571b29 0x2134327815f0d66 0x5266358394828f)) (q (w 0x3b405f81191035 0x5540db8cff1096 0xa9417382ef001e 0x1aec42689231196) (w 0x9e41ca8147123e 0x62c087899a8317 0x36540658687000e 0xe540af83710292))) (q (q (w 0x281a0a4c84d0c9e 0x3e405f881b09ee 0x5c54940bf81da 0x5e48f832b017e) (w 0x57c00b81a911fd 0x1a840a3884d0c9e 0x5e1ca8147123e 0x282c0fc80690ee9)) (q (w 0xb2442580ef0b2e 0x6dc67f80a1059e 0x1a613c81bd1b76 0x6b40da8bfd133d) (w 0x7646f186ef017f 0x3be088811704f2 0x6dc07c84eb1439 0x24b46f188b0828f)))) (q (q (q (w 0x6a62eb88ba8317 0x3a034c5eb00d1 0x2c1c4998007009a 0xec4bf41ad8706) (w 0x15dc0bc84fb0aae 0x6f601888a88077 0x234a0fcc0311155 0x80635d85530f0e)) (q (w 0x8260ad81a306d9 0xdb422680790091 0x36c1b081a30322 0x822024c5530022) (w 0x104c10040db81b6 0x154c22f84bf0e36 0xfbc1cd836c8347 0x24fc6fb88ba8403))) (q (q (w 0x1404068420992a6 0x15544db420d8afe 0x83610685828427 0x299c10685550a49) (w 0x85e1b188f2841b 0x22b2015c02b121d 0x25a10dc8ab0006 0x2c5204bc0f308e2)) (q (w 0x87e39b82b5004a 0x267c1cf81170222 0x13ac473809710be 0x24c2b98b2918ba) (w 0xeca111c42f04f2 0x139c04b8e4b0c72 0xba457383d709b6 0x814217809302de))))) (q (q (q (q (w 0x101a102c85f01e6 0x15ac47382258c72 0x1440b68171190e 0x24c42f820512f6) (w 0x8841e24205885e 0xba417782068457 0x136c10f88e6845f 0x87c04b8a38843f)) (q (w 0x136c11288e7056a 0x5b40b881110ad6 0x8ac117897b00a2 0x24c1118185040a) (w 0x159c11b416d885e 0xe4a0b8c4e9085e 0x11dc012845500b2 0x3ec016899f08f2))) (q (q (w 0x2a92012c6a50126 0x11041b640598842 0x1c9406d4205888e 0xb44d68b1481b7) (w 0x87e2128b8c805b 0x211a112c4570f55 0x15b43918b610a56 0x284c0c288bb08a2)) (q (w 0x203c45780a714b2 0x56c49d836c814f 0x4439186cf0aee 0x56c065836c8463) (w 0x4439185770d66 0x8d64ac821a8467 0x4c64908131121d 0x24d211cc45301f9)))) (q (q (q (w 0x1cba11dc93f131a 0x26c43d282c90406 0x61410f874f1656 0x2f840d6894e8407) (w 0x5bc11141ad8e06 0x8f613c82a7140a 0x9060bc85791049 0x32c2ab84f70a45)) (q (w 0x193c359817918ca 0x32e391815f0022 0x249c2f78723002d 0x6ae19581aa802f) (w 0x5fc34482671361 0xaf419c86131862 0x13743d287910f36 0x61c2c5821f0b82))) (q (q (w 0x5fe2f7802d085e 0x43c1a98d450e31 0x378c6e280e305ce 0xb9c5b840e38d76) (w 0x8cc53588b08487 0x14ac6868e691152 0x94e35d82430493 0x62a12bc35f12bd)) (q (w 0x1c8c4548179009a 0x94c2f8800f0022 0x62e0078249001e 0xed41b5840d188d) (w 0x5e442389f30bf2 0x92639186bb0022 0x1fc22285f90751 0x1fac1198253966e)))))) (q (q (q (q (q (w 0x56c1b687231cd2 0x15646868cd30e46 0x22cc0c582490a56 0x87c59481148317) (w 0x4dc029816d02de 0x31ec1b686350792 0x38c27e82e70ab2 0x1b6c0ec8de31b8a)) (q (w 0x56c2f880930d76 0x14e15980230e46 0x6144968231103d 0x17c436d8223009a) (w 0x8c02989390e46 0xb8c12941158566 0xdb440f87fb0462 0x14ac2ac8d0d19a6))) (q (q (w 0x14c08a88f10492 0x8c0c5872302b6 0x902029c00f0566 0x2c53589330462) (w 0xacc0118053127a 0x1e92029c00f0022 0x95c02c853101c2 0x13a404982370166)) (q (w 0x22a400788b51176 0x1114061411580a6 0x1c84044815b06da 0x49c3ee8013068a) (w 0x4a4458811f0242 0x48c70c819300fe 0x4404f88bb014e 0x49e08a800f00a6)))) (q (q (q (w 0x22c4061833d041d 0x386403f8091088a 0x22ec05387eb1666 0x334c1b68d0d001e) (w 0x49c29585590aae 0x22cc11a811500a6 0x321c0d8899e814f 0x2ca42b688e71362)) (q (w 0x5bc0bd821f162e 0x371427e82e905de 0x55404981d91bc6 0x55c4b9411584f2) (w 0x22400980c302b6 0x27a40d3811f003e 0x1fec0c781af00fe 0x218440f88f1083e))) (q (q (w 0x13a452c81710b16 0x3c0298115127e 0xd4c0f14013814e 0x1aec25584a90d2a) (w 0x4a607981c4824f 0x29c00981151225 0x22e4009c00f0256 0x250c005894f037e)) (q (w 0x14c00988dd127a 0xb1c3cb4013801e 0x8cc0aa82ef1036 0x248c46589290462) (w 0x14e4908de304f2 0x24842f0892301dd 0x3714544891f00a6 0x24844938131115e))))) (q (q (q (q (w 0x4e00786a30026 0x43c093405381b6 0x14c11c40a79b8a 0x378450340138026) (w 0x51c407818f009e 0x32c39188b102be 0x17c400980110c9e 0x393a027c8af001e)) (q (w 0x9942ad89cb0596 0x1ac512805503f6 0x1e943e980e10576 0x2b9c298816b0f42) (w 0x8dc059809300b2 0x22a42f8842f0ae6 0x27c45a85b50e06 0x13c45d8013115e))) (q (q (w 0x1ec0914053801e 0x31ac0bb819106da 0x22bc04f805306e2 0x22c2029c013009e) (w 0x7bc192833d1872 0x15ac1b688a9083e 0x14ac2ac8557046e 0x13c45d809f00a6)) (q (w 0x3c2f88013115e 0x14e0c68c54809f 0xe4204fc2151189 0x1ae211806b06b2) (w 0x217c14984710171 0x7a05cc2790d46 0xdb46a889f906f6 0x2440b1805281b7)))) (q (q (q (w 0x182c4f940e18772 0x17c435c87231786 0x1c8c026881c822b 0x45400780130196) (w 0x4c217858b09b2 0x136027800f0be2 0x57c43384f71ca9 0x32c391818f11de)) (q (w 0x3c00888150c9e 0x43c121897a822b 0x1ae402681150c4e 0x294a026c04f0026) (w 0x162c58b81b5085e 0x51c4cf84790252 0x55407c84eb030a 0x1b5406d412384f2))) (q (q (w 0x1e941f980e106da 0xab43e881110e5e 0x8bc103865712f6 0x139c05c82c70456) (w 0x93c40184d909b6 0x10bc11e81870b16 0x55404980250446 0x63c4a382790be2)) (q (w 0x25ca012c123104e 0x41404a81ef07be 0x5dc0c8836d067e 0x23e41b88cbd18d6) (w 0x134413818f004a 0x13c009800f0246 0x10b402d8ad6804b 0x5c42c58737084a))))))) (q (q (q (q (q (q (w 0x86413c809302aa 0x13a409486a3172e 0xb2c3628436809b 0x13c026802480b7) (w 0x5244764025801e 0x5e38184b9002e 0x11bc3b681a10e09 0x1a8c42f809f190e)) (q (w 0x67c112872e812b 0x25416586e10eda 0x9941778166812b 0x27e13c81d10496) (w 0x4a439782f10ed9 0x11c455440db8126 0x36c04a8867036e 0x8640498155013e))) (q (q (w 0x25613c85f10dde 0x5e49180171252 0x3c00985b5004a 0x11b41c64025809e) (w 0x260048dd719d6 0x17f41cb835304a1 0x242c881b7146e 0x1cbc39a87c70f4a)) (q (w 0x81c3bb81110e52 0x73c05c84db0456 0xd8c217823d0b16 0x24c2da86a30706) (w 0x9e42f881550432 0x1f8a004c09f0246 0x11141f083df1786 0x4543918b3703de)))) (q (q (q (w 0x43205cc0110c9e 0x69c166832501da 0x2441b880c30742 0x23e40c7807f088a) (w 0x2405c88271006 0x1ae4351812319a6 0x14ac027800f0026 0x15642ab836d0792)) (q (w 0x3c027804d004a 0x4c2da804f002e 0x32c0d64017801e 0x5c009894f0016) (w 0x165c1778a04804b 0x2ae40aa812901b6 0x22e413c821900b6 0x13a44a188dd001e))) (q (q (w 0x5e00b8927004a 0x1c940cc81810091 0x4e00b8013004b 0x5e007812b0046) (w 0x5c16a804d1159 0x3c0958013121e 0x2a00bc0130472 0x5c48c80030bea)) (q (w 0x1db2001c00f0026 0x4e14082e905de 0x644635833f06d9 0x5e1b8817703de) (w 0x1d2001c003000d 0xc45540498b82 0x3fc01688e8809b 0x43c088884b0c4e))))) (q (q (q (q (w 0x25ec0db8cff03a2 0xb9c4808903140a 0x445b8817901c6 0x23fc35d88c3120a) (w 0x24242f881550e46 0xc0038279001e 0x237c480404f809a 0xb8c49d861113c6)) (q (w 0x61426c88171786 0x1b3c2178c7d0b16 0xc48485f10e46 0x8cc480405b801e) (w 0x217c433899b058e 0x3c00189e901da 0x1d60cb8007009a 0x484251807b003d))) (q (q (w 0x111424f8075023e 0x65c02d88e900fe 0x1c8c47f8cd30fe6 0x1340018909000e) (w 0x13e027814f0a56 0x16e13c80a11095 0x27ec01481ed1499 0x18d4372822710be)) (q (w 0x10bc2f886e30cd2 0x26c47208a2480eb 0x267c04586e503e6 0x17c413c86ef10be) (w 0x95203dc4ed09ba 0x293400981f10f22 0x1d403d80ff0222 0xb410185910b1a)))) (q (q (q (w 0x27c13c86ef02aa 0x17c4217858b09da 0x3346ee801e80eb 0x3fc32b86350b0e) (w 0x33fc16386610b3a 0x17f46dd8613036e 0x136419480751202 0x162c48182030fe6)) (q (w 0x10bc0df802d02fe 0x1bbc461890511d2 0x27c2f8827902aa 0x111404740759212) (w 0x122463581a506da 0x5c1b881770322 0x242c48480a71206 0x1ee0778dc4802f))) (q (q (w 0xc9419e82b91201 0x111403d890303de 0x14ac0a78cd30fe6 0x122c4828075002e) (w 0x2b0448588ff0d76 0x3c48485f1009e 0x5e0018007009a 0x37140ec8111017d)) (q (w 0x13e13c81551bc6 0x154c05380251205 0xc48485f1002e 0x5e003804d001e) (w 0xc47e80ad11fd 0x46440b4075802e 0x1ae44cf884b01da 0xb9c13b8903000a)))))) (q (q (q (q (q (w 0x14dc04f805d1b8a 0x2414008811b12fa 0x2dac47f89091186 0x23f4007804d04f2) (w 0x65c39180170006 0x1d6001890b00ea 0xd9c2c586e51c81 0x4ec3cd8b211012)) (q (w 0x125c3b68773000a 0xf4c6e28dcb04ee 0x14dc04f805d19a2 0x1bbc5b585f10236) (w 0x13403a808f84f2 0x242400b88fd11fe 0xc00789051186 0xc0fc8075800e))) (q (q (w 0x82a048c0031216 0x9dc39a80a19c7e 0x240c10083c915fe 0x46c17387711b8a) (w 0x17c44be809f00ba 0x9e4377872516d6 0x242400b88fd0122 0xc00789051186)) (q (w 0x2022026c04d00ea 0x293418881eb058e 0x9844be811b05ce 0x5c47e88ab0123) (w 0x1343928af30336 0xe03a8003001e 0x15040ca855b0cc5 0xe0018006802f)))) (q (q (q (w 0x2e72026c2790ddd 0x348407b40758596 0x2b622f86bb097e 0x34d40a78041097d) (w 0x1512020c0110d76 0x2e622f88bb0e46 0x1a6c25880e5050d 0x27cc2c782f90826)) (q (w 0x15dc35a872316e2 0x4422f86bb0d9e 0x347427d8cc2817f 0x32e35a845f0322) (w 0x293417381cf0669 0xddc258810f12f6 0xc22f86bb0c9a 0x73c02b85c8819b))) (q (q (w 0x43c1528a4d05ce 0x117c35d82cd0956 0x33413c80031762 0x2e46e2893e80af) (w 0x3c255810f017e 0x1aec69084bf06fe 0x28a205cc00308be 0x302c637803d031e)) (q (w 0x1c6c34186d701d6 0x47c00f8109015a 0xdfc20981610956 0x1aec25f845f1a42) (w 0x22a43c187ea807b 0x138c4bd80d91172 0x43c1a9803d05ce 0x3484255811f003e))))) (q (q (q (q (w 0x12fc01b800f08be 0x2e436d86bb0006 0xf40e58926807b 0x11ac245837f076a) (w 0x1aec69084bf001e 0x24b201ec00308be 0x19840418a1703c6 0x138c38f86350476)) (q (w 0x107c1ef844f00f2 0x17e434183a90016 0x371c17e834300fa 0xe0c65f80410036) (w 0x7a400f8807007a 0x12ac6908353023e 0xc22f86bb097e 0x38942c5403d801e))) (q (q (w 0x22ec4a7842f145a 0x7d2020cb0111f2 0x20c45840ad8d6e 0x2fe58080b99172) (w 0x23bc37181f11449 0x91c22e40cd8226 0x12416388250306 0x24cc1748dbb00d2)) (q (w 0x74431a80cd11ee 0x293402b804d042e 0x24c02080bf12f6 0xd4c68e80cb1602) (w 0x117c255810f097e 0x42405685fd0d76 0xf45d8800f0322 0x44c49440418006)))) (q (q (q (w 0x2b4020891f124e 0xc06581910212 0x24fa01ec03d001e 0x1a020c8bb014e) (w 0xac445d403d807a 0x10202bc45f0f0e 0x25ec1738609004a 0x9cc087800f00ae)) (q (w 0x2e2020c003007a 0x119c00f8109015a 0x68a02bc45f0f0e 0x25ec1738725004a) (w 0xcc35d804100ae 0xc01e8273021e 0x96003800f0bea 0x32447c811311ed))) (q (q (w 0x2b447785610d76 0x1e1c233801f0212 0xc019802508be 0x1c008800f007a) (w 0xce01d80a4804b 0xca01dc10700a5 0x117c36785190e46 0x42400f40338022)) (q (w 0x1066a48312807b 0xc63e8033129d 0x15642ab836d0a56 0x353449a4053804a) (w 0xec0208481058e 0x209c1238057820e 0xcc67481851006 0x15642ab836d0a56)))))))) (q (q (q (q (q (q (q (w 0x17d4012800300a6 0x35344994053801e 0xec0208481058e 0x31426c8825020e) (w 0x31f42b8856d1852 0x155c1b6852b0006 0x17d41c180250ab2 0x24ca01dc053001e)) (q (w 0x29dc13c8143162a 0xb1c05f83251012 0x41c22e80410902 0x155c2ac845f048e) (w 0x3c2fa8383004a 0xc01d818300a6 0x207426c81c08083 0x209421780830ad6))) (q (q (w 0x1564001845f0082 0x14c01d81850aae 0x94295800f0bea 0x15c1b6403b800e) (w 0xe401b84ac8083 0x65c3b581dd00e6 0x4240838d8300c2 0x13bc68d847f0fee)) (q (w 0x20c48f86b71a92 0x1aec0198929124e 0xdb4003838308be 0x17d400185590aae) (w 0x942a9803b001e 0x7bc2b2801e806f 0xcec22f82cd197a 0xe40d4893e8073)))) (q (q (q (w 0x24d44a3800f0d4a 0xcc01b88f90036 0x942ac855706da 0x56440a40398006) (w 0x1adc68d80ed020e 0xdb422f811311de 0xc01285590aae 0x207201dc0370016)) (q (w 0x138429588cd1852 0x942ac855706da 0x2072029c0030036 0x138402982d30226) (w 0xdc005803b0036 0x942ac855706da 0xe600780390006 0x23e2029c5f10015))) (q (q (w 0xdb401980370076 0xc01285590aae 0x4bc046827e8067 0xe841b984a30186) (w 0x1384685807f088a 0xdb400180330676 0x60c01285590aae 0xce0038039001e)) (q (w 0x247c45781e103cd 0x24a4085801b1036 0xc01b88ed1a6a 0x249c2ac855706da) (w 0x59401980250aa6 0x942a98033124e 0x5b44a04025800e 0xa0c4864033921a))))) (q (q (q (q (w 0x25446928824806f 0x20540638d188073 0x267c3a3885e8077 0x2c7c0288d8a80af) (w 0x18606082f300ae 0x25c23b40698852 0x1b44fa83b308e6 0xe341c983c906ae)) (q (w 0x1b6192834d1686 0x1b2039c0251179 0x10e2d585a90086 0xadc29784db0985) (w 0x20cc4fa86c91812 0xe4c193832d0dd2 0x161c2ed85bf03e2 0x2d472586110086))) (q (q (w 0x95c31b80dd0dc6 0x10bc2c880930d4a 0x1acc45a800f1166 0x22a403985fb1172) (w 0x24c03980c11176 0x22c451089d28087 0x52c103406d9166 0x3c021806c80ff)) (q (w 0x1b657880b48087 0x1d8c13581b11ced 0x1b431e861d1362 0xb6426c84db09ce) (w 0x10bc29e8b790ad6 0x22d4007809305c6 0x1acc03980430b6a 0x1b406088ba80db)))) (q (q (q (w 0x22a445c80730126 0x19cc14d88e680db 0x19b450a80e7012e 0x10bc4588a21036e) (w 0x1b404988b500e6 0x8a4031408d801e 0x2f6c2d08b43114e 0x70c0db832b01ce)) (q (w 0x24c352808d1266 0x22a40368073001e 0x1b601b85a680c7 0x115405b82c9038d) (w 0x284c170811d0cea 0x10bc27580f907fe 0x10bc03685b5101e 0x122c45a804300c6))) (q (q (w 0xe4012800f0126 0x23ea01cc063004a 0x18c01c803b8076 0x19cc1e84039804a) (w 0x10e717864106ae 0xe401986bd0011 0x944a8800f042e 0x9ba004c4e709d2)) (q (w 0x15c03084710842 0x139c2748b5916f2 0x85c00480339ade 0x51401c800f0126) (w 0x942c989508013 0x2de4034858a80c7 0x18c6b7806985c2 0x180c5ac406d828a)))))) (q (q (q (q (q (w 0x24c004806300da 0x182004c039001e 0x1865ac8b790c7a 0x23ec6b784e711ee) (w 0x24c0a288f3004a 0x162c216806080c7 0x18c6b7814511ee 0x24c479802511f6)) (q (w 0x2600780390012 0xdc27588210065 0x3c01c8093004a 0x48c4a840338012) (w 0x346403440379052 0xcc01b83631ade 0x3c01c8093004a 0x94004803b0012))) (q (q (w 0xa543a482968013 0x22f443389368067 0x15342a881de806f 0xee31f883a8073) (w 0x18616582d10ed9 0x18e257823f06d9 0x7fa034c01118a1 0x444d1406d8022)) (q (w 0x23608480ac8023 0x25e08b81110e5d 0x154401c850d06d9 0x29611582068073) (w 0x7f40fd81d10009 0x9dc2f9806f04da 0xf6081803c80df 0x388a053c7250419)))) (q (q (q (w 0x812056c50d088e 0x2d62bf85850a9e 0x2de1498da5052d 0x2e647d801b126d) (w 0x243205fc2211699 0x1e3449f40c38012 0x31e26e8744818b 0x32645a8031128d)) (q (w 0x32e342821d0521 0x246a066c1f91215 0x2fc06540bd817a 0xc601888bc8197) (w 0x1fe352807f1191 0x254a065c6370195 0x366245822d010a 0x18f401d8b391361))) (q (q (w 0x22c3b9812d133a 0x9ec32840dd8d4a 0x1a944ad81bb0a96 0xec4ce40e18d82) (w 0x11bc07082ed0366 0x29c44c281891102 0x14b433f403b8d82 0xa2c10a819f00d6)) (q (w 0x37401d82cb00c2 0x1b0453886a511ea 0x22b201dc1ab0166 0x94489406b80e6) (w 0x15341b640739282 0x254c012891a8167 0x386004890281bb 0x22aa071c6a505c9))))) (q (q (q (q (w 0x351c49140e58012 0x297403a40e78c06 0x24aa03ac6a50d12 0x1d2075c90f004a) (w 0xb2c5bb84b50a96 0x53445d40758d4a 0xa94028802881df 0x3de13c82eb02ba)) (q (w 0x243a05dc53d0175 0x33447f40bd817a 0x94018892a81f3 0x2442018c0dd017a) (w 0x254207fc937004a 0x2452081c919004a 0x6f447640df81be 0x42e06489228213))) (q (q (w 0x2f422980850199 0x26e43864085872a 0x1fa066c64303aa 0x206203fc6370196) (w 0x2a0a065c829004a 0x395c53881db0366 0x1a9431b85d909a6 0x5d46a8410d8d82)) (q (w 0x45e04388ba822b 0xa5208cc021012d 0xa635282930052 0x26e01e809b0905) (w 0x476486885d1239 0x22ac45a805f05a9 0x3344015405f930e 0x206c0438826823f)))) (q (q (q (w 0x4a60438926824f 0x371c1d0840b1afd 0x4b61b88bb10686 0x4c608381f70785) (w 0x1d4c36482c90265 0x554152805b0222 0x3c049827905e6 0x1f603e813880b7)) (q (w 0x3ac4908df7115d 0x3b41984133801e 0xfc019880f0306 0x22ac2dc86771a1a) (w 0x3345678a8313ae 0x24c16182631a56 0x14ac41a80150916 0x1a941b981210952))) (q (q (w 0xe0c0058025001e 0x6c410c8812802b 0x37140ec804f0222 0x122c00a806b121a) (w 0x12a42958835008e 0x9400783730242 0x69a00ac3830016 0x207c02b818f01da)) (q (w 0x16c5bc8d6f12de 0x6c00a89411166 0x14ac41a848b0266 0x3c1b981210952) (w 0xb0c4584015804a 0x207a019c00f13a6 0xcc459803f80b6 0x1b424180ed006e))))))) (q (q (q (q (q (q (w 0x117c6538d7f0d02 0xe9461f840b064a 0x5400585f9074e 0xdcc254852b106a) (w 0xe0c006812100ee 0x3a00ac00f004a 0x393451540379bee 0x1fc07d80f3190e)) (q (w 0x3c08680931a1a 0x98c02a86370176 0x14f454186c71a56 0x1ad40748032808f) (w 0x11c455803d0036 0x14f45bc810d0412 0xe0c0058065116a 0x27ea019c00f004a))) (q (q (w 0x13c0ec81b11cca 0x122c019894b00d6 0xce00786a5004a 0x81c097822116a5) (w 0x1d4c00f89fb0202 0x43c088818f0fc2 0x35bc4bb881f00a2 0x2de44b7805b05e6)) (q (w 0x250445989390a7a 0x24c09980150066 0x3c35280250916 0x97c5018350802b) (w 0x1a426680d3082e 0x1af4006812101e2 0x26844cd400d86e2 0x281431a810f039e)))) (q (q (q (w 0x14f41798b5912ee 0x262019c3710d7a 0x6dc17986270a56 0x35c019891f01ea) (w 0x1a941c180930016 0x1e4a019c025001e 0xc94611883707e6 0x11426c84f705ea)) (q (w 0x22432b80990392 0x22c43f581b700f2 0x41400580d719a6 0x343445d880f1cd2) (w 0x22ac29e8b790182 0xe0c0498033115e 0x7c096800f0d4a 0x54006807d197a))) (q (q (w 0xfe43254033804a 0x1ddc00980a5017e 0x8543f087cf021e 0x32c6dd8867031e) (w 0x27c091809501fe 0x9e40aa800b01ae 0x24344a5892b00d6 0x7c010812d0066)) (q (w 0x16d465e800d00fa 0xe0c2458093002a 0x452006c00f004a 0x18c00c80110d16) (w 0x4f425487e1095e 0x207c4bd852b021e 0x24e402d82f312ba 0x824005819900ca))))) (q (q (q (q (w 0x34043800f004a 0x43445940118706 0xe0c0058011116a 0x21c00780250412) (w 0x1ec0354011801a 0x824008894b1282 0x21c00780250916 0x1a645644011801a)) (q (w 0x43c313899b0a56 0x1af4502897b039e 0x5600882f306e2 0x7bc4588a171bf5) (w 0x9400a811701ae 0x446b580d1001e 0xc9415c4015801a 0x2c06b81ef01fe))) (q (q (w 0x35ac06880150062 0x3c00685610022 0x14c1c180250916 0xfa006c383001e) (w 0x117c26a80371272 0x3c6fb80e08023 0x21c0998011001a 0x3c012848b0412)) (q (w 0x240c098836c8023 0x1ccc1e4802114f2 0x1a2418583fd09b2 0x12a40a08aed141e) (w 0x152c2a1810f0222 0x28144bd81330a56 0x25740aa81d3103e 0x24f402d82f312de)))) (q (q (q (w 0x122c04980371272 0x1346b78279001a 0x4600886c1001e 0x5bc0268c7d0061) (w 0x252c245804f02f6 0x378c006802511f6 0x25044a88dc5001e 0x4600780250022)) (q (w 0x5f424180ed07fd 0x1ad44078d1909b2 0x3c049845f14c6 0x5645a8025117a) (w 0x5400cc00d01c9 0x10c29e8b79019a 0x122c08b88bb0266 0x22a401288bd001e))) (q (q (w 0x5600888b3001a 0x22f400a810d1171 0x4445988b5004a 0xe7409f812e8023) (w 0xb3401e86bd1a2e 0x16c413401588be 0x63c41a84830d6a 0xe7400a852b1afe)) (q (w 0x1af4012800d1a2e 0x4422f82cd007a 0xce2b08337003f 0xddc50d8e6b1489) (w 0x1ad424184d909f6 0x122c01980dd14c6 0x117c166803d004a 0x65c02540338022)))))) (q (q (q (q (q (w 0xde0068025031e 0x187c26180591361 0x5a406a86df0dca 0x36ec43381b902e6) (w 0xba42cb80ff0092 0x2934010808d05de 0x54087883912f6 0x25bc4a588fb006e)) (q (w 0x44006848b0126 0x94019804d0ac2 0x1040934021801e 0x2ac286805b0102) (w 0x21c064836d025e 0xe7400f854d0332 0x1af4007800d1a2e 0x4422f82cd007a))) (q (q (w 0xcdc010848b0062 0x7e010848b0062 0x7c0088dd50739 0x44c4a84033866e) (w 0xe7411f803901fe 0x1af4012848b001e 0x3fc0898102806f 0x3ac01b8839011a)) (q (w 0x122c007801f0066 0x7e0108011004a 0x25ec08887850051 0x5544b78b7900ae) (w 0x35bc13c805b05e6 0x244828021801e 0x7c012800d0186 0xce4a781290013)))) (q (q (q (w 0x1c4363863d0139 0x14ac2a887110e26 0xddc00e40378126 0x1a425484ab04ba) (w 0x43c04b823f006e 0x16c179812712f6 0x4435e80931252 0x3e410c848b0062)) (q (w 0xcc007801f0012 0x1b1c31e861c803b 0x24c5f187110e26 0xda45ca4037801e) (w 0x1e7c01b854b0a86 0x25ec08880970e6e 0x7408482f302aa 0x442da800d0126))) (q (q (w 0x864245803104f2 0x3c00f800901f2 0x76004810b0066 0x36c2a580971ce9) (w 0x35bc179895d12f6 0x24c4a8894302aa 0x3c10c804d04f2 0x9400f801d1212)) (q (w 0x64408c861c8063 0x152c2a1807512f6 0x2c402d82f30a56 0x24c486890511d2) (w 0x1b6c008800f001a 0x9400f8009003a 0x16d404a40098062 0x3c00480310022))))) (q (q (q (q (w 0x180c50c401f803a 0x25200fc01d003e 0xc4004801f1296 0x442da8025001e) (w 0x26c4074009803a 0x117c53186b5059a 0x45c45d88af0032 0x2401288bd0022)) (q (w 0x22c408988b8803b 0x2ccc00a8151011a 0x20ac601853d19d2 0x4400785610032) (w 0x344548025117a 0x64200ac009003a 0xf404687e50166 0x20c16685a51162))) (q (q (w 0x74008800f08be 0x22aa00cc0091172 0x22bc45c80190076 0x16d40078093002a) (w 0x22d401288bd0022 0x7400680091152 0x26007800d1602 0x2406f846b0041)) (q (w 0x267c05b8784801b 0x1613b80051012 0x25f402e853705de 0x37c00780930d4a) (w 0x2472008c2790012 0x34008891b0046 0x11ac007800902aa 0x2f8c002400d84f2)))) (q (q (q (w 0x24c3528b6b0a6a 0x35bc13c800901be 0x340774005801e 0x238c05e400d8012) (w 0x14ac03740118012 0x253c05687d91006 0x37fc17380c50402 0x37c007897d00ba)) (q (w 0x23e4392800901de 0x4406c8199014e 0x3401580bd010a 0x9a006c00901de) (w 0x18437289b10f22 0x912008c0930596 0x73c0f587910672 0x27ec0148a4d0026))) (q (q (w 0x162c27684dd0022 0x23ac04f842f005a 0x11ac488801b0b1a 0x1cc35c827902aa) (w 0x247448a804d009e 0x2400786a512de 0x4e089800e8023 0x6c278859311d5)) (q (w 0x246400989110022 0x3dc04540118012 0x20c48840138d4a 0x56004800f0036) (w 0xf4c24d87b50645 0x82c3978bfd0542 0x39c00982770eda 0x35bc4158dd10a6a))))))))) (q (q (q (q (q (w 0x2dac2b0804d0126 0x109a009c00f04f2 0x7943ba89b1030e 0x165c33a820b1c7e) (w 0x29341e9849704ee 0x17429b808f05de 0x134049897d0236 0x11ac008800f0d4a)) (q (w 0x38c00d82168023 0x2462008c00f0022 0x73200ac009002a 0x20641088511009e) (w 0x1b0448c80a305a6 0x66402682791ade 0x49448a80110056 0x54475800f0d4a))) (q (q (w 0x54c1a440198012 0xb4c48880cb03ae 0x246439280a30106 0x544758019123a) (w 0x44015800f024a 0x6647180158012 0x46c13b80a10e71 0x25f4177805d0eda)) (q (w 0x24f200ec00f009a 0x14ac3ec89510402 0xe0c0178091003a 0x64008802b0332) (w 0x46c6e2897d05ce 0x24007800d002a 0x75a005c9430016 0x67440a401f820e)))) (q (q (q (w 0x23c4100801f0fca 0x2e439280a711de 0x151c00b401f8332 0xe0c0178091003a) (w 0xb9c1778dc5003e 0x24c4be811b00ba 0x6400a8199009a 0xac007800b0106)) (q (w 0x5600680090022 0x2e5c5bd872513a9 0x6400580151296 0x24008802b0332) (w 0x22e4005c00d0d4a 0xd5400087a48023 0x13642768bb306b6 0x1adc21780c71942))) (q (q (w 0x3c04988b1026a 0xac29b8011116a 0x3408f880f020e 0x44c0058009115a) (w 0x6008800d001e 0x14041b682050425 0xbc45e80b5015a 0x66400488ad00ce)) (q (w 0x6c35b84ef0fd6 0x404188b1026a 0x3c006800b0022 0x2a41c3821a8003) (w 0x4001800905aa 0x244b7811c8017 0x86c015800b0006 0x3f4005c0090002))))) (q (q (q (q (w 0x8b447180090002 0x410d80030016 0x8ac404400b8012 0x321c3a985971642) (w 0x25ec58f8057019e 0xbcc02d8b79140a 0x2c13c809302aa 0x23f410c89150056)) (q (w 0x86c001891d1ade 0xd400780090002 0xac00188fd123a 0x12006c0090002) (w 0x34095890d0026 0x86c001800f0056 0x1600580090002 0x238c004800101fa))) (q (q (w 0xc002822d0436 0x2472000c0010012 0x2c02002c8fd0182 0x2b8400780010036) (w 0x2005c00f0002 0x93400780091022 0xb5400780010be2 0x12000c0090016)) (q (w 0x2400580030126 0x2c550805e800b 0x3600080050012 0x14006888d1219) (w 0x16000800b0006 0x2bc1168aa101f9 0x2400080050056 0x3800b0006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h59 h60 h64 h76 h92 h96 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3914 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z190 u84 84),(R Z4029 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1251 57),(R Z2165 u108 108),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z486 76),Z4116,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u96 (R u92 Z1638 92) 96),Z2356,Z3210⟩,⟨(R (R u15 Z748 15) u143 143),Z1817,Z2485,Z3598⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u21 Z1078 21),Z2016,Z2771⟩,⟨⟨Z333,(R Z4048 u90 90),Z333,Z333⟩,Z1358,Z2211,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 Z547 76),Z4134,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2376,Z3293⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1866 u108 108),(R Z2567 u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2046,Z2823⟩,⟨⟨Z400,Z4080,Z400,Z400⟩,(R u85 Z1481 85),(R u37 Z2296 37),(R u57 Z3106 57)⟩,⟨⟨(R Z669 u69 69),Z4153,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1752,(R u15 Z2395 15),Z3359⟩,⟨Z906,(R u101 Z1896 101),(R (R Z2618 u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4010 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u121 Z2096 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1541 96),Z2335,Z3168⟩,⟨Z720,Z1782,Z2435,Z3500⟩,⟨Z959,(R u101 Z1934 101),(R u60 Z2656 60),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3942,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,(R (R Z4034 u90 90) u91 91),Z284,Z284⟩,Z1293,(R Z2169 u108 108),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z500 76),(R Z4120 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 (R u92 Z1645 92) 96),Z2362,Z3227⟩,⟨Z792,Z1825,(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2022,Z2778⟩,⟨⟨Z354,(R Z4053 u91 91),Z354,Z354⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2218 u108 108),(R u57 Z2952 57)⟩,⟨⟨(R u76 Z596 76),Z4139,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1724,Z2381,Z3317⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1870 u108 108),Z2588,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3998,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z2055,Z2830⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,Z1506,(R u101 Z2310 101),(R u57 Z3118 57)⟩,⟨⟨Z677,Z4159,Z677,Z677⟩,Z1756,(R u15 Z2401 15),Z3390⟩,⟨(R (R Z931 u84 84) u90 90),Z1905,Z2643,Z3816⟩⟩,⟨⟨⟨Z147,Z4016,Z147,Z147⟩,Z1194,(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u15 Z1565 15),Z2341,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u15 Z727 15),Z1791,Z2450,Z3517⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1938 101),(R u60 Z2661 60),(R Z3901 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u101 Z1995 101),Z2753⟩,⟨⟨Z288,(R Z4039 u90 90),Z288,Z288⟩,(R (R Z1309 u28 28) u154 154),Z2185,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z524 15),Z4125,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u96 Z1656 96),Z2368,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z816 76),(R (R Z1843 u44 44) u164 164),Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2029,(R Z2802 u120 120)⟩,⟨⟨Z364,(R Z4057 u91 91),Z364,Z364⟩,(R u21 Z1452 21),Z2222,(R u57 Z2956 57)⟩,⟨⟨(R u15 Z619 15),Z4143,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1729,(R u15 Z2386 15),Z3322⟩,⟨Z894,(R u37 Z1885 37),Z2592,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1145 21),Z2064,Z2852⟩,⟨⟨(R u1 Z411 1),Z4088,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1518,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨Z687,(R Z4164 u120 120),Z687,Z687⟩,Z1763,Z2413,Z3445⟩,⟨Z941,(R u37 Z1909 37),Z2648,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4021 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1206 u32 32),Z2135,(R u57 Z2918 57)⟩,⟨⟨Z466,Z4107,Z466,Z466⟩,Z1571,Z2345,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z731 15),Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨Z995,Z1957,(R u60 Z2665 60),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1999 101),Z2767⟩,⟨⟨(R u15 Z308 15),(R Z4043 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1313 u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u15 Z530 15),(R Z4129 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u37 (R u1 Z1677 1) 37),Z2372,Z3260⟩,⟨(R u96 (R u76 Z822 76) 96),Z1850,Z2560,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),Z2033,Z2812⟩,⟨⟨(R Z375 u136 136),(R (R Z4061 u91 91) u120 120),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1462 21),(R u37 Z2284 37),(R u121 Z3036 121)⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1737,Z2390,Z3328⟩,⟨Z899,(R u101 Z1891 101),Z2610,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z2860⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1524 u32 32),Z2329,Z3155⟩,⟨(R Z695 u142 142),Z1772,Z2425,Z3488⟩,⟨Z945,(R u37 Z1913 37),(R u60 Z2652 60),Z3866⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4025 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1239 57),(R (R Z2143 u44 44) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,(R u96 Z1583 96),Z2349,Z3206⟩,⟨(R u15 Z741 15),Z1809,Z2476,Z3547⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1961 37),(R (R (R Z2695 u84 84) u120 120) u124 124),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),(R u37 Z1973 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z247,(R (R Z4030 u84 84) u120 120),Z247,Z247⟩,(R u57 Z1254 57),(R Z2166 u108 108),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z489 76),Z4117,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u96 (R u92 Z1639 92) 96),Z2358,Z3211⟩,⟨Z777,Z1818,(R Z2486 u108 108),Z3601⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2017,Z2774⟩,⟨⟨Z336,(R Z4049 u90 90),Z336,Z336⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2214,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4135,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2377,(R u96 Z3294 96)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1867,Z2577,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),Z2048,Z2824⟩,⟨⟨Z401,Z4081,Z401,Z401⟩,(R u85 Z1490 85),(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4154 u120 120),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1753,(R u15 Z2398 15),Z3375⟩,⟨Z908,(R u101 Z1898 101),(R (R Z2619 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u121 Z2100 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1542 96),Z2336,Z3175⟩,⟨Z721,Z1785,Z2437,Z3501⟩,⟨Z962,(R u101 Z1935 101),(R u60 Z2658 60),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3943 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,(R Z4036 u90 90),Z285,Z285⟩,Z1294,Z2170,(R u121 Z2935 121)⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,(R u96 (R u92 Z1649 92) 96),Z2365,Z3231⟩,⟨(R (R Z803 u12 12) u32 32),Z1831,Z2511,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3981 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1102 u150 150),Z2023,Z2796⟩,⟨⟨Z359,(R Z4054 u91 91),Z359,Z359⟩,(R (R Z1367 u59 59) u155 155),(R Z2219 u108 108),(R u57 Z2953 57)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4140,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1726,Z2382,Z3318⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),Z2589,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R Z2058 u120 120),Z2832⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,Z1507,(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨⟨Z681,Z4160,Z681,Z681⟩,Z1758,(R u15 Z2402 15),Z3412⟩,⟨(R Z932 u84 84),(R u37 Z1906 37),Z2644,Z3817⟩⟩,⟨⟨⟨Z151,(R (R Z4017 u84 84) u90 90),Z151,Z151⟩,Z1195,Z2117,(R u57 Z2915 57)⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,Z1566,Z2342,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u15 Z728 15),Z1796,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨Z990,(R u101 Z1939 101),(R u60 Z2662 60),(R Z3902 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z2764⟩,⟨⟨Z290,(R Z4040 u90 90),Z290,Z290⟩,(R (R Z1310 u28 28) u154 154),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u15 Z525 15),Z4126,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1659,Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u96 Z817 96),(R (R Z1844 u44 44) u164 164),Z2547,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3985 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2030,(R Z2803 u120 120)⟩,⟨⟨Z370,(R Z4058 u91 91),Z370,Z370⟩,(R u21 Z1455 21),Z2276,(R u121 Z2977 121)⟩,⟨⟨(R u15 Z621 15),(R Z4144 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1732,Z2387,Z3323⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),Z2593,Z3703⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1154 u151 151),(R u57 Z2067 57),(R Z2853 u120 120)⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1519,(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨⟨Z688,Z4167,Z688,Z688⟩,Z1765,Z2414,Z3449⟩,⟨Z942,(R u37 Z1910 37),(R u60 Z2649 60),Z3824⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4022 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1216 96),(R (R Z2138 u44 44) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R u15 Z1572 15),Z2346,Z3193⟩,⟨(R u15 Z734 15),Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨Z1001,Z1958,Z2666,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z2768⟩,⟨⟨(R u15 Z317 15),(R Z4044 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1314 u28 28) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R u15 Z531 15),Z4131,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u37 (R u1 Z1678 1) 37),Z2373,Z3261⟩,⟨(R u96 Z823 96),Z1851,(R Z2562 u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),Z2035,Z2813⟩,⟨⟨(R Z376 u136 136),(R Z4063 u91 91),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1467 21),(R u37 Z2285 37),(R u121 Z3037 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4149,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1749,(R u15 Z2391 15),Z3351⟩,⟨Z901,(R u101 Z1892 101),Z2613,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z2862⟩,⟨⟨(R Z429 u137 137),Z4094,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u96 Z1530 96),Z2330,Z3158⟩,⟨Z715,Z1773,(R Z2430 u79 79),Z3489⟩,⟨Z946,(R u37 Z1914 37),Z2653,Z3868⟩⟩,⟨⟨⟨Z180,(R Z4026 u84 84),Z180,Z180⟩,(R u57 Z1242 57),Z2150,(R u57 Z2927 57)⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R u96 Z1588 96),Z2351,Z3207⟩,⟨(R u15 Z743 15),Z1811,(R Z2482 u108 108),Z3551⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1969 37),(R (R (R Z2698 u84 84) u120 120) u124 124),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3917,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1052 21),(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z264,(R Z4032 u84 84),Z264,Z264⟩,Z1256,(R Z2167 u108 108),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z496 76),Z4118,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u96 Z1642 96),Z2359,Z3225⟩,⟨(R u15 Z781 15),Z1819,(R Z2487 u108 108),Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3957 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2019,Z2776⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4051 u91 91),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2216,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u76 Z593 76),Z4136,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1712,Z2378,(R u96 Z3300 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1868 u108 108),Z2583,Z3665⟩⟩,⟨⟨⟨Z87,Z3996,Z87,Z87⟩,(R u21 Z1133 21),Z2050,Z2826⟩,⟨⟨Z402,Z4082,Z402,Z402⟩,(R u85 Z1493 85),(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨Z671,(R Z4155 u120 120),Z671,Z671⟩,Z1754,Z2399,Z3380⟩,⟨Z928,(R u101 Z1901 101),Z2641,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R u121 Z2102 121),(R Z2882 u184 184)⟩,⟨⟨(R u65 Z446 65),Z4101,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1546,Z2339,Z3178⟩,⟨Z723,Z1787,Z2439,Z3505⟩,⟨Z981,(R u101 Z1936 101),Z2659,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3944 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z286,(R Z4037 u90 90),Z286,Z286⟩,Z1296,Z2181,(R u121 Z2936 121)⟩,⟨⟨(R Z510 u90 90),Z4123,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u96 (R u92 Z1650 92) 96),Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z814 76),(R (R Z1839 u44 44) u164 164),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2025,Z2797⟩,⟨⟨Z360,(R Z4055 u91 91),Z360,Z360⟩,Z1447,(R Z2220 u108 108),(R u57 Z2954 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4141,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1727,Z2383,Z3319⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1875 37),Z2590,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R Z2060 u120 120),Z2849⟩,⟨⟨Z406,Z4086,Z406,Z406⟩,Z1510,(R u101 Z2313 101),Z3129⟩,⟨⟨Z683,Z4161,Z683,Z683⟩,Z1760,Z2409,Z3415⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1907 37),Z2646,Z3820⟩⟩,⟨⟨⟨Z157,(R (R Z4018 u84 84) u91 91),Z157,Z157⟩,Z1201,Z2122,(R u57 Z2916 57)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,(R u15 Z1569 15),Z2343,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z729 15),Z1797,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨Z992,(R u101 Z1940 101),Z2663,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z2765⟩,⟨⟨Z291,(R Z4041 u90 90),Z291,Z291⟩,(R (R Z1311 u28 28) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,(R u37 (R u1 Z1666 1) 37),Z2370,Z3258⟩,⟨(R u96 Z819 96),Z1845,Z2548,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2031,Z2806⟩,⟨⟨Z371,(R Z4059 u91 91),Z371,Z371⟩,(R u21 Z1456 21),(R u37 Z2278 37),(R u121 Z2978 121)⟩,⟨⟨(R u15 Z634 15),Z4146,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1734,Z2388,Z3325⟩,⟨Z897,(R u101 Z1889 101),Z2594,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z415 1),Z4090,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1520,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨Z690,Z1770,Z2416,Z3471⟩,⟨Z943,(R u37 Z1911 37),Z2650,Z3825⟩⟩,⟨⟨⟨Z174,(R Z4023 u84 84),Z174,Z174⟩,(R u96 Z1222 96),(R (R Z2140 u44 44) u170 170),(R u57 Z2924 57)⟩,⟨⟨Z476,Z4109,Z476,Z476⟩,(R u15 Z1573 15),Z2347,Z3198⟩,⟨(R u15 Z735 15),Z1801,Z2463,Z3545⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1959 37),(R u60 Z2667 60),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2009,Z2769⟩,⟨⟨(R Z323 u5 5),(R Z4045 u90 90),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1352,(R (R Z2196 u59 59) u171 171),Z2946⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,(R u101 (R u65 Z1692 65) 101),Z2374,Z3262⟩,⟨Z830,Z1854,(R Z2563 u178 178),Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2042,Z2814⟩,⟨⟨(R Z377 u136 136),(R Z4064 u91 91),(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1470 u157 157),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R Z4150 u120 120),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1750,(R u15 Z2392 15),Z3352⟩,⟨Z903,(R u101 Z1894 101),(R (R Z2615 u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),Z2086,Z2863⟩,⟨⟨(R u65 Z434 65),(R Z4095 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1536,Z2332,Z3166⟩,⟨Z718,Z1774,(R Z2432 u79 79),Z3491⟩,⟨Z954,(R u101 Z1932 101),Z2654,Z3870⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4027 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1245 57),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R Z480 u12 12),Z4114,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1605 u79 79) u91 91),Z2353,Z3208⟩,⟨(R u15 Z744 15),Z1813,(R Z2483 u108 108),Z3560⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1970 37),(R (R (R Z2699 u84 84) u120 120) u124 124),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z272 u5 5),(R Z4033 u84 84),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1282 u90 90) u91 91),Z2168,(R u121 Z2933 121)⟩,⟨⟨(R u76 Z498 76),Z4119,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u96 (R u92 Z1643 92) 96),Z2361,Z3226⟩,⟨(R u15 Z786 15),Z1822,Z2488,Z3604⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2020,Z2777⟩,⟨⟨Z353,(R Z4052 u91 91),Z353,Z353⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2217 u108 108),(R u57 Z2951 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4137 u120 120),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1723,Z2379,(R u96 Z3306 96)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1869 u108 108),Z2586,Z3666⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u21 Z1140 21),Z2052,Z2829⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,Z1500,(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨Z672,Z4158,Z672,Z672⟩,Z1755,(R u15 Z2400 15),Z3385⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 (R Z1904 u69 69) 101),Z2642,Z3810⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1192,(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1553,Z2340,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z725 15),Z1788,Z2444,Z3506⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1937 101),Z2660,(R Z3900 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3945 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,(R Z4038 u90 90),Z287,Z287⟩,Z1305,Z2183,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u96 (R u92 Z1651 92) 96),Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u96 (R u76 Z815 76) 96),(R (R Z1842 u44 44) u164 164),Z2537,Z3632⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3983 u90 90),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1106 85),Z2028,Z2799⟩,⟨⟨Z363,(R Z4056 u91 91),Z363,Z363⟩,(R u21 Z1449 21),(R Z2221 u108 108),(R u57 Z2955 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4142,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1728,Z2385,Z3321⟩,⟨Z883,(R u37 Z1879 37),Z2591,Z3690⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4001,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1144 21),(R Z2061 u120 120),Z2850⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1517,(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨⟨Z684,(R Z4163 u120 120),Z684,Z684⟩,Z1761,Z2411,Z3417⟩,⟨Z936,(R u37 Z1908 37),Z2647,Z3821⟩⟩,⟨⟨⟨Z160,(R Z4020 u84 84),Z160,Z160⟩,(R Z1203 u32 32),Z2124,(R u57 Z2917 57)⟩,⟨⟨Z465,Z4106,Z465,Z465⟩,(R u15 Z1570 15),Z2344,(R Z3183 u190 190)⟩,⟨(R u15 Z730 15),Z1798,(R (R Z2459 u64 64) u176 176),Z3522⟩,⟨Z993,(R u101 Z1941 101),(R u60 Z2664 60),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z1998 101),Z2766⟩,⟨⟨(R Z298 u69 69),(R Z4042 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1312 u28 28) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u15 Z529 15),Z4128,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u37 (R u1 Z1672 1) 37),Z2371,Z3259⟩,⟨(R u96 (R u76 Z820 76) 96),Z1848,Z2551,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2032,Z2811⟩,⟨⟨Z373,(R Z4060 u91 91),Z373,Z373⟩,(R u21 Z1461 21),(R u37 Z2281 37),(R u121 Z2980 121)⟩,⟨⟨(R Z643 u5 5),Z4147,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1735,(R u15 Z2389 15),Z3327⟩,⟨Z898,(R u101 Z1890 101),Z2606,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z420 1),Z4092,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1521 u32 32),Z2325,(R u121 Z3144 121)⟩,⟨(R Z692 u142 142),Z1771,Z2420,Z3475⟩,⟨Z944,(R u37 Z1912 37),Z2651,Z3854⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4024 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2141 u44 44) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z477,(R Z4110 u120 120),Z477,Z477⟩,(R Z1575 u32 32),Z2348,Z3205⟩,⟨(R u15 Z736 15),Z1808,Z2475,Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1960 37),Z2676,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),Z2011,Z2770⟩,⟨⟨Z332,(R (R Z4046 u90 90) u120 120),Z332,Z332⟩,Z1353,Z2207,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u76 Z542 76),Z4133,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2375,Z3263⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u108 108),(R Z2565 u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2044,Z2815⟩,⟨⟨(R Z379 u136 136),Z4079,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1475 85),(R u37 Z2290 37),Z3105⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4152,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1751,Z2394,Z3353⟩,⟨Z904,(R u101 Z1895 101),(R (R Z2616 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4009 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z2875⟩,⟨⟨(R u65 Z437 65),(R Z4096 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1540 96),Z2333,Z3167⟩,⟨Z719,Z1775,(R Z2434 u79 79),Z3495⟩,⟨Z956,(R u101 Z1933 101),(R u60 Z2655 60),Z3871⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4028 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1248 57),(R Z2164 u108 108),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨(R Z481 u12 12),Z4115,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 (R u92 Z1637 92) 96),Z2354,Z3209⟩,⟨(R (R u15 Z745 15) u143 143),Z1814,(R Z2484 u108 108),Z3561⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2700,Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
