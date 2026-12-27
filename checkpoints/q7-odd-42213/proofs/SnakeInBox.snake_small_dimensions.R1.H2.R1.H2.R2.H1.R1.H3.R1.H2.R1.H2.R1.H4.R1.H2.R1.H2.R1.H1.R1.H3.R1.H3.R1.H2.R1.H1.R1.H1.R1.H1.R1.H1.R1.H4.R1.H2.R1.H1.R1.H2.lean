import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2611708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (lf 1368103) (lf 15906611405) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 1540282755446358038) (lf 68727731888189)) (node (lf 86321931657349) (lf 1116998272785121432) (lf 105181121517887267174711324) (lf 3211529)) (node (lf 88521223397525) (lf 17114341567) (lf 123709890961569) (lf 3408193))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 14027448463) (lf 1007667)) (node (node (lf 44532435656713) (lf 2031736) (lf 44532435656713) (lf 44532435656713)) (lf 106114751783057) (lf 136903762043093) (lf 2089087)) (node (lf 47830433718291) (lf 12550824091) (lf 139103053652125) (lf 3293467)) (node (lf 4228046863) (lf 17248559293) (lf 129757943185604) (lf 3195211))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 123159329751184) (lf 16712130775)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 13745439023113) (lf 33538661785629) (lf 69825364418639) (lf 3309863)) (node (lf 6510092321) (lf 127008023109831) (lf 127008828350631) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 138548935098396) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 51132995510293) (lf 17249018073)) (node (lf 15944596496389) (lf 1564823) (lf 53332555816989) (lf 1157563659344150720)) (node (lf 10404369013426366930962) (lf 139100905906333) (lf 53332689952801) (lf 3309875)) (node (lf 123705863905425) (lf 5436448837) (lf 1941613) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3277179) (lf 1106053) (lf 1106053)) (lf 1324114368627269638) (lf 1695823) (lf 140203773255855)) (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 119311441748167) (lf 14020088513050138345532)) (node (lf 99516339626117) (lf 4094124059) (lf 139103053766869) (lf 3293455)) (node (lf 6936696433977169445004) (lf 1581121) (lf 9445746397716005191888) (lf 3522881))) (node (node (node (lf 10000375941) (lf 1179664) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 114909770817679) (lf 123159530176596) (lf 114909770817679) (lf 114909770817679)) (lf 864788446912512144) (lf 136903762043033) (lf 1720444884026638398)) (node (lf 5838659603) (lf 35738222026805) (lf 53332690034775) (lf 3359007)) (node (lf 10551960966120767406094) (lf 1613893) (lf 1892455) (lf 3342667))) (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 6107603027) (lf 2089207)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 141304359002361)) (node (lf 1261025489527685128) (lf 95509714830349899919622172) (lf 123710025195735) (lf 3457321)) (node (lf 53330676293661) (lf 117661570228358) (lf 9076843046387410583718) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 1376296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154436111) (lf 1531274456545656852) (lf 8389615707)) (node (lf 46730922074117) (lf 1482921) (lf 53332555767885) (lf 3227907)) (node (lf 102265051635858) (lf 1564735) (lf 1585320401457348640) (lf 3506485)) (node (lf 1351717) (lf 6241755205) (lf 16980484301) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 6375989319) (lf 7449976913)) (node (node (lf 918828892453707908) (lf 123158187999296) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 118211661586583) (lf 139105067180253)) (node (lf 6641530511650192507012) (lf 3959840795) (lf 139103322218709) (lf 3277077)) (node (lf 8117414155484147122316) (lf 11806208975238779502624) (lf 9445746397715736690848) (lf 3260741))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 6510223439) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 136904298930329) (lf 141304358887647)) (node (lf 10268893319) (lf 68723570860085) (lf 69825498701911) (lf 3178789)) (node (lf 2214830105) (lf 14295801989) (lf 13208364209916567371846) (lf 3342673))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 14430150867) (lf 2039929)) (node (lf 7748434236364146507923) (lf 12685058213) (lf 16846151899) (lf 141304358969537)) (node (lf 10268876937) (lf 139100906021045) (lf 140202833862863) (lf 3195179)) (node (lf 53330676293649) (lf 745549) (lf 8121032807) (lf 3473761))) (node (node (node (lf 84122371432581) (lf 126455112319016) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 117112149942421) (lf 13946306041455445753914)) (node (lf 46732801187861) (lf 1581209) (lf 53332555702301) (lf 3326211)) (node (lf 1286173) (lf 69823350956079) (lf 141302345490653) (lf 3522875)) (node (lf 1315075283132653572) (lf 6241755149) (lf 138554371571884) (lf 3539313)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 100949364644900102929432590) (lf 1657385142991847472)) (node (node (lf 113261375774854) (lf 1736788) (lf 113261375774854) (lf 113261375774854)) (lf 35737416572945) (lf 9076770979996205891734) (lf 1153060609606910140)) (node (lf 7822230220957683957892) (lf 12685107355) (lf 139103322218653) (lf 3490073)) (node (lf 4228128791) (lf 1441187619047604256) (lf 15906709701) (lf 3227975))) (node (node (node (lf 1006706695) (lf 92369177608216) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 123709085573265) (lf 1728691)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 1532083) (lf 1117015867454570648) (lf 140204578693311)) (node (lf 14429642887) (lf 68723839311925) (lf 8523620447) (lf 3309861)) (node (lf 4362346521) (lf 56630151012359) (lf 131407277777095) (lf 3490133))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14430134419) (lf 25233924200)) (node (lf 46730922074131) (lf 1564851) (lf 9224371956933029675162) (lf 141304224555201)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 1144037465621479630) (lf 3326251)) (node (lf 106113677893777) (lf 1794253) (lf 16712016103) (lf 3162467))) (node (node (node (lf 756688309946753158) (lf 105565196386356) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819226791) (lf 990909030104334484) (lf 17114816731)) (node (lf 117108257235091) (lf 2039961) (lf 68725718556701) (lf 3514795)) (node (lf 51129237020685) (lf 11732696719620923932718) (lf 141302345490641) (lf 3326269)) (node (lf 12148121765) (lf 14027432077) (lf 7449927727) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 14832738445) (lf 140203773452495)) (node (node (lf 95117487743109) (lf 126455917625396) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 1711436586065690716)) (node (lf 117108525703317) (lf 1531963) (lf 123709890978005) (lf 3227913)) (node (lf 88521223397517) (lf 140200686117039) (lf 123709890896033) (lf 3440961))) (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 14966972615) (lf 811091)) (node (node (lf 82209907429028706310520840) (lf 2064508) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751766673) (lf 119311441764505) (lf 1720444884832075870)) (node (lf 1677910023) (lf 16845856923) (lf 8265136760400524181660) (lf 3326235)) (node (lf 6375530511) (lf 17248559281) (lf 129757943185572) (lf 3244363))) (node (node (node (lf 4764852231) (lf 117657945423896) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 123159329734800) (lf 2040055)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 29140480991253) (lf 8255152219) (lf 9445881521099197104318)) (node (lf 18143619751945) (lf 68723570810925) (lf 6376054863) (lf 3326247)) (node (lf 18143888220177) (lf 118211393151111) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 139648446742556) (lf 22541666164743) (lf 22541666164743)) (lf 3288719375) (lf 1531274456545771588) (lf 1153058410315186392)) (node (lf 29139004497941) (lf 1368215) (lf 68725718605909) (lf 3162371)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 53332555735073) (lf 3375413)) (node (lf 123708011454617) (lf 6241787981) (lf 8389501005) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3309947) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 5436465223) (lf 131407076245678)) (node (node (lf 112711552966797) (lf 1572928) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 122610110881991) (lf 1711436585126035516)) (node (lf 117108525670533) (lf 8254890043) (lf 121510733455517) (lf 3522833)) (node (lf 8117288054694580748428) (lf 35738356260913) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 14966972559) (lf 2056439)) (node (node (lf 97317584773257) (lf 126458065109076) (lf 97317584773257) (lf 97317584773257)) (lf 864788446778294416) (lf 136904298930389) (lf 141304358985967)) (node (lf 5838659591) (lf 35738222026781) (lf 69825498701915) (lf 3522847)) (node (lf 10551960982613844508694) (lf 178125984538628) (lf 61029808365639) (lf 3359055))) (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 5704933395) (lf 16577781975)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 14967087323) (lf 141304359002337)) (node (lf 1261025489527668744) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3506473)) (node (lf 35736342700049) (lf 126457663250566) (lf 9076870068535266164902) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 116559507521576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 121510599237843) (lf 8389615675)) (node (lf 46732801155093) (lf 1482905) (lf 68725987057749) (lf 3252619)) (node (lf 119857237680274) (lf 4362592315) (lf 1585320401457250336) (lf 3522869)) (node (lf 29140078370853) (lf 7315497029) (lf 16980484269) (lf 3375473)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 7449731143) (lf 7315726385)) (node (node (lf 3154255887) (lf 136352327729216) (lf 3154255887) (lf 3154255887)) (lf 26941055115281) (lf 9076798002144061571270) (lf 139105067180221)) (node (lf 7822122132367603810436) (lf 8254873627) (lf 123709890928797) (lf 3375385)) (node (lf 8117414157133615890572) (lf 1441187619047702576) (lf 9445746396616225063072) (lf 3293509))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 6510223437) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1378133375302656018) (lf 1117015867454570708) (lf 141304358887615)) (node (lf 118207768879239) (lf 68723570860061) (lf 6510338135) (lf 3195173)) (node (lf 4362346525) (lf 116561924366468) (lf 13208364209916567371814) (lf 3375445))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 14698586323) (lf 25233924200)) (node (lf 1220629) (lf 12685058197) (lf 14967070875) (lf 141304358772929)) (node (lf 14563877013) (lf 139100906021021) (lf 140202699612375) (lf 3244331)) (node (lf 87046201075363972785569808) (lf 745551) (lf 7047274537) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 136350717116456) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 990910679573217476) (lf 17114833147)) (node (lf 46732801122309) (lf 2040001) (lf 68725987057693) (lf 3350935)) (node (lf 33537051025429) (lf 8523358271) (lf 123710025179345) (lf 3178813)) (node (lf 1315079681447600132) (lf 14027432133) (lf 1957999) (lf 3359091)))) (node (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 14027448519) (lf 1657384043480219696)) (node (node (lf 26939175854089) (lf 1753174) (lf 26939175854089) (lf 26939175854089)) (lf 4362477609) (lf 9076798002144061472918) (lf 1153060609606779068)) (node (lf 7822230220957885309060) (lf 16845873339) (lf 139103053717709) (lf 3522841)) (node (lf 6375612439) (lf 1441187618913386528) (lf 15906709669) (lf 3293511))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 123709085556881) (lf 1126035161941164210)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 1466515) (lf 1117015867454554264) (lf 140203773386943)) (node (lf 963853893275631750) (lf 35738221912093) (lf 69825364451415) (lf 3326245)) (node (lf 6509830169) (lf 56630687883271) (lf 131407277777063) (lf 3539285))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 14698569875) (lf 25233924200)) (node (lf 29139004465171) (lf 1466535) (lf 1810525) (lf 1157564759124410560)) (node (lf 1946378259) (lf 103915996946589) (lf 1843297) (lf 3391789)) (node (lf 123705863938193) (lf 1794255) (lf 15638257833) (lf 3228003))) (node (node (node (lf 756688309946753156) (lf 1474612) (lf 756688309946753156) (lf 756688309946753156)) (lf 11745419407) (lf 990910679573102740) (lf 17114816699)) (node (lf 99516339626131) (lf 12953493657) (lf 68725718491165) (lf 3547567)) (node (lf 51131384569877) (lf 12953575611) (lf 141302345490593) (lf 3244351)) (node (lf 11611185285) (lf 14832738501) (lf 8523735119) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 15906480269) (lf 140203773452463)) (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1540282755446259734) (lf 1711436586065690684)) (node (lf 117108257235077) (lf 4228358203) (lf 139103322218715) (lf 3244301)) (node (lf 103914654638235) (lf 17114325179) (lf 141302345441489) (lf 3473729))) (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 16040714439) (lf 811059)) (node (node (lf 82209907429036952849072140) (lf 2080894) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751733905) (lf 136904298930391) (lf 1720444884832075838)) (node (lf 5838675991) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3391773)) (node (lf 6375858199) (lf 17248559265) (lf 127558517031076) (lf 3260747))) (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1728595) (lf 17114783975)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 6241869851) (lf 9445881518900173848766)) (node (lf 1261025489527685140) (lf 68723570810909) (lf 8523604055) (lf 3408169)) (node (lf 35736342732825) (lf 127007486173319) (lf 9076870068535266394310) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 1531274456545771540) (lf 2056315)) (node (lf 46731190542357) (lf 1107989973884518550) (lf 51133398294557) (lf 3187075)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1585320401457348688) (lf 3391797)) (node (lf 123708011454609) (lf 7315529805) (lf 8389500973) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3342715) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 6376005711) (lf 139654017433774)) (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622097) (lf 119311441649815) (lf 141304224768237)) (node (lf 117110136348821) (lf 4228341811) (lf 139103053766813) (lf 3490067)) (node (lf 8117414157133615939732) (lf 35738356260897) (lf 9445746397716005191840) (lf 3178821))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 16040714383) (lf 2023651)) (node (node (lf 6493974569610265067656) (lf 136353669906516) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 123709622493337) (lf 141304358985919)) (node (lf 10268893331) (lf 68723839311931) (lf 6510338139) (lf 3244321)) (node (lf 10551960982613844508686) (lf 14295867589) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 10134560903) (lf 139648178307096) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 6107619411) (lf 2023655)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 16846135515) (lf 141304359002305)) (node (lf 10805780631) (lf 139101174472891) (lf 123710025162959) (lf 3522857)) (node (lf 53328528744465) (lf 126458200121478) (lf 9076870067985174806694) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 117659019165736) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 119311307530437) (lf 8523833435)) (node (lf 29139004465157) (lf 2039989) (lf 53332555767837) (lf 3260675)) (node (lf 119859250954395) (lf 69823350956091) (lf 1585320401323032608) (lf 3359035)) (node (lf 29139809902597) (lf 5167947789) (lf 15906480301) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 15503515783) (lf 5302181903) (lf 1657385143260479568)) (node (node (lf 9961593105863934074886) (lf 138551351017536) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 8191327264458147414166) (lf 139104127525053)) (node (lf 7822230220957885309074) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3408153)) (node (lf 6375612443) (lf 1441187619047702560) (lf 23757373539) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 6510223377) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482931) (lf 1008925627905638552) (lf 140204578824415)) (node (lf 14429659287) (lf 35738221977645) (lf 69825498701903) (lf 3227941)) (node (lf 6509830173) (lf 1630279) (lf 13208337187768711561254) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1277980) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14295916691) (lf 25233924200)) (node (lf 15944596496403) (lf 12148056213) (lf 14698569883) (lf 141304224751841)) (node (lf 14563942553) (lf 139101174472885) (lf 140202699579599) (lf 3260715)) (node (lf 88521223381137) (lf 181425459019852) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 138549740404776) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702671) (lf 990910679573217428) (lf 16980599003)) (node (lf 83417800140907063963435012) (lf 1384601) (lf 68725718556749) (lf 3416479)) (node (lf 51129237069845) (lf 8523341883) (lf 141302345490649) (lf 3244349)) (node (lf 11611218085) (lf 14832771277) (lf 8523735143) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 14966989007) (lf 1007715)) (node (node (lf 44531361898505) (lf 1835104) (lf 44531361898505) (lf 44531361898505)) (lf 3288670225) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (lf 1237015) (lf 12819325083) (lf 121510330736797) (lf 3244315)) (node (lf 6375858209) (lf 12953575601) (lf 15637979301) (lf 3342663))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 123159329751244) (lf 17114800375)) (node (node (lf 82814444134824463330082835) (lf 136354475212896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 1794139) (lf 9445881521099734106334)) (node (lf 1253401) (lf 68723839311917) (lf 6376087639) (lf 3211559)) (node (lf 4362346513) (lf 1468220762757849094) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 981902380739747986) (lf 25233924200)) (node (lf 46731190509587) (lf 1466519) (lf 53332555817045) (lf 1157564759124213952)) (node (lf 3959660571) (lf 139100905971885) (lf 53332690051153) (lf 3522861)) (node (lf 123708011454621) (lf 14631420108) (lf 16712016041) (lf 3309923))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 1761367) (lf 1144052860663316666)) (node (lf 117108525670547) (lf 12953395353) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 85835946946058649289785356) (lf 140200686117051) (lf 123709890961617) (lf 3350935)) (node (lf 12148056197) (lf 15906480325) (lf 8523735087) (lf 3449251))))) (node (node (node (node (node (lf 141838207991812) (lf 3219847) (lf 141838207991812) (lf 141838207991812)) (lf 1324083581899038726) (lf 8707854109071898083468) (lf 131407143362735)) (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 122610110882003) (lf 1711436586065559612)) (node (lf 117110136316053) (lf 4094124083) (lf 123709890977949) (lf 3244303)) (node (lf 103914654638229) (lf 17114325167) (lf 123709622460577) (lf 3506497))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 11342766245) (lf 13893165199) (lf 679987)) (node (node (lf 88520417992841) (lf 117661971955796) (lf 88520417992841) (lf 88520417992841)) (lf 864788446912544936) (lf 123709622509721) (lf 1720444884831944766)) (node (lf 47830433718279) (lf 1548349) (lf 1826911) (lf 3522845)) (node (lf 10551816850932691550222) (lf 9445602264933595480224) (lf 129757540286628) (lf 3293515))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 90673421238059478307602444) (lf 5839167571) (lf 17114783959)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 1261021641035644936) (lf 95507501207548606221221916) (lf 8523604047) (lf 3424553)) (node (lf 53328528777241) (lf 127008023044231) (lf 9076870068535266394278) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 1531270608053633044) (lf 8523849851)) (node (lf 29138736029701) (lf 1581237) (lf 68725718605853) (lf 3195139)) (node (lf 120409073868947) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3424565)) (node (lf 1008911880453062808) (lf 5436448781) (lf 1639378441399271468) (lf 3342701)))) (node (node (node (node (lf 9798992004) (lf 3391869) (lf 9798992004) (lf 9798992004)) (lf 127004935774343) (lf 7449747535) (lf 7449976937)) (node (node (lf 918828892453732493) (lf 117660629778496) (lf 918828892453732493) (lf 918828892453732493)) (lf 4362477615) (lf 122609976631495) (lf 141304224768221)) (node (lf 117110136283269) (lf 8254906427) (lf 123709890928845) (lf 3178773)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 9445746397716005126304) (lf 3227973))) (node (node (node (lf 11074183301) (lf 126453501706256) (lf 11074183301) (lf 11074183301)) (lf 163831125229612) (lf 1712209) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 139652204838996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 136903762026649) (lf 141304358953199)) (node (lf 118207768879251) (lf 33539064504349) (lf 53332690001999) (lf 3326241)) (node (lf 1318945) (lf 13758931077) (lf 61029808136231) (lf 3244369))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 5839151123) (lf 2023639)) (node (lf 14161240211) (lf 1387141674136010772) (lf 14967070931) (lf 141304358969569)) (node (lf 10805780629) (lf 103916399665309) (lf 140202833862871) (lf 3162411)) (node (lf 53330676293657) (lf 647245) (lf 1908841) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 123156577386536) (lf 92918464454791) (lf 92918464454791)) (lf 91277957943850287122137102) (lf 119311307530389) (lf 8523833403)) (node (lf 46731190509573) (lf 1581225) (lf 68725987057741) (lf 3293443)) (node (lf 119859250946194) (lf 4362592303) (lf 123710025212121) (lf 3391803)) (node (lf 29140078338053) (lf 7315628109) (lf 139104127393965) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 7449862223) (lf 1657385143260479536)) (node (node (lf 113261375783055) (lf 139650862661696) (lf 113261375783055) (lf 113261375783055)) (lf 4362477613) (lf 9076798002144061571222) (lf 1153060609606910172)) (node (lf 7822230218758660702340) (lf 12819341499) (lf 123709890863261) (lf 3424537)) (node (lf 2214780943) (lf 11806208975238779502624) (lf 1892579) (lf 3211591))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 12483674284) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 1117012018962530456) (lf 140204578824383)) (node (lf 14429642899) (lf 35738221977629) (lf 6510338127) (lf 3260709)) (node (lf 2214797329) (lf 56630687948871) (lf 13208364209916567142438) (lf 3424597))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14698602707) (lf 3080313)) (node (lf 29138736029715) (lf 846776247694688404) (lf 16846119067) (lf 141304224751809)) (node (lf 14563877001) (lf 139101174472877) (lf 1008928926708973774) (lf 3309867)) (node (lf 123705863938201) (lf 1695949) (lf 8121032745) (lf 3539297))) (node (node (node (lf 756688309476966532) (lf 139649252048936) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040468655) (lf 972894631594852500) (lf 16980598971)) (node (lf 86321931657363) (lf 2039977) (lf 51132995575837) (lf 3449251)) (node (lf 51129505521685) (lf 8523341871) (lf 123710025179297) (lf 3277117)) (node (lf 11342749829) (lf 15906513101) (lf 7449927759) (lf 3375481)))) (node (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 16040730831) (lf 1007699)) (node (node (lf 26940249612297) (lf 1884262) (lf 26940249612297) (lf 26940249612297)) (lf 4362477585) (lf 123709622509781) (lf 1153060608667254972)) (node (lf 1677910035) (lf 16845889723) (lf 139103053717661) (lf 3277083)) (node (lf 4228079639) (lf 12953559201) (lf 15906414757) (lf 3162443))) (node (node (node (lf 4764803079) (lf 1245208) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 114912791199888) (lf 16712130791)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 18143619768341) (lf 68723839311901) (lf 8523604059) (lf 3227943)) (node (lf 6509830161) (lf 1468229558850871302) (lf 131407143526599) (lf 3424599))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1744981) (lf 17249018089)) (node (lf 46732801122323) (lf 1564839) (lf 68725987057755) (lf 1157564758855778496)) (node (lf 6107144219) (lf 139100905971869) (lf 53332690051105) (lf 3522863)) (node (lf 106113677861009) (lf 1679437) (lf 136355080093864) (lf 3342691))) (node (node (node (lf 9887797121271134789636) (lf 117659824472116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040583343) (lf 1540282755446358086) (lf 2072701)) (node (lf 117110136283283) (lf 16711688345) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 85837127663781805736230924) (lf 12953575599) (lf 141302345474265) (lf 3375425)) (node (lf 810742502202318980) (lf 13758931085) (lf 69826438291535) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e1db852f08fd 0x1202468c6670d4d 0x9440c448d3888e 0x187c2314189849e) (w 0xe0c11b48d58d06 0x187c353437d86fa 0x1bf43de84848707 0x235e29981490e26)) (q (w 0x121246cc3ff0119 0x3ac16448db8a66 0x191c2aa849291bb 0x238640d87bc91bf) (w 0x1f34471c811101d 0xffc1fd819091cb 0x18c032800691cf 0x23ae2fa86a491d3))) (q (q (w 0x23b631786330d79 0x6060c080c102d1 0x62c0c9831902dd 0x23c6470871291df) (w 0x189c24048f38902 0x23de07e800e91eb 0x23e623984750062 0x23ee34b863308e9)) (q (w 0x119247ec6730d2d 0x191c24b48ff888e 0x125c32583ca9203 0x206c40c4903892a) (w 0x1254317849a920b 0x126e07182c8892b 0x23f246dc12511b5 0x12bc44c49078d92)))) (q (q (q (w 0x2272484c83f1142 0x20fc450890b8962 0x1c964088724921b 0x243e40c881b0fed) (w 0x1b3434d49118cae 0x41c23a49138ce6 0x1ef440d87b2922b 0x24664088780922f)) (q (w 0x246e36886c91129 0x246c46686d7112d 0x2476339869a9237 0x1f2a48fc3551225) (w 0x248e40c89219036 0x18a637e87f30c51 0x22623f9c6d30b19 0x198a492c89d095a))) (q (q (w 0x1ff43b349278d92 0x24ae2e886189253 0x24b644e84a71135 0x1f34497c8110f69) (w 0xbc417a88669263 0x24d6177883c9267 0x1ef249bc9331072 0x1f543e949219242)) (q (w 0x1d9249dc7871273 0x1ff43db493d9232 0x250630f86a2927f 0x1dfa4a1c6730d31) (w 0x1b2c48e49459036 0x252633b8324928f 0xe443c18929059d 0x2536083887a9297))))) (q (q (q (q (w 0x20024a7c81b0fd5 0x25463e986570df2 0x1e9a3e5c7cb0ad5 0x8bc1ea87570f92) (w 0x255607f800e92a7 0x1d624abc3550d35 0x1fe23acc22f0de6 0x11d24acc7651022)) (q (w 0xd7c34d495b88a2 0x257e33b823692bb 0x11d24b0c3690731 0x24ec1cc49638a3e) (w 0x6860d181a10ad6 0x68e17582f510c9 0x8da4b2c2f5109d 0x20443b249678492))) (q (q (w 0x25ae3ea876892d3 0x119c165896d8f72 0x172e32685ca92df 0x20621c2c385046d) (w 0x25c61cc8945928a 0x1ee24b9c93d0735 0x1ff43fd49758faa 0x19544bcc78312ef)) (q (w 0x1fe24bec39912f7 0x2606233897f925e 0x5624c1c4470cae 0x206c3f0498583ae) (w 0x261e33686a68fc3 0x119a4c4c67509b1 0x1d5c117498b8c4e 0x253e4a788188eaf)))) (q (q (q (w 0x13624aec51912b9 0xb2a4c6c45b02ca 0x2514475498f8c42 0x4c4096800e9323) (w 0x26561e0889a9327 0x3244cbc3b1001d 0xfec1ee84cd0c76 0x1692064c47508ee)) (q (w 0x2fc0078031005e 0x32622889030192 0x204a494c9291025 0x43c4aa49998ffa) (w 0x10041fd85a092ab 0xf724cdc4cb07ba 0x18ec268899d875a 0x11cc018800f0186))) (q (q (w 0x1144064899b08ea 0x16c31f83c91132 0xe6a061c5c10b7a 0xfdc2d040c9835e) (w 0x11ca4cdc43d07e6 0x26861ee899f875a 0x2464407468f8d1e 0x1d124d1c3951233)) (q (w 0x17c23a2c7651022 0x189c16449a587fa 0x26a616d863a934f 0x11fa4d5c29b0735) (w 0x2fc00749ad8a66 0x11d424b8031135f 0x114426684d108e6 0x26ce28d899e9363)))))) (q (q (q (q (q (w 0x168a4dac1c10ad1 0x1ff43df49b783d2 0xdcc1cc49b9903a 0x1b124dec1c11377) (w 0x19cc35e49bf85be 0x270e3fa86e89383 0x17c24e2c0070ea6 0x271e2d085a504a6)) (q (w 0x1d1a4e4c35d046d 0x136c23c47478ffa 0x27261a889c89397 0xf5400389c30f45) (w 0x273618f867c9387 0x271a4e7c8e50d0d 0x203c34249d18762 0x2756298847e93a7))) (q (q (w 0x168a4ebc5390ad5 0xd8411b49d98bd2 0x9ec04c435386a6 0x1bc637986f084f7) (w 0x18ea15bc2b701a1 0x1e341d546f38572 0xf543cf89db8dca 0x277e0f485a493bb)) (q (w 0x11924f0c6750c75 0x198a4f1c4ed01e2 0xea42d249e5896a 0x27a62f483dc93cf) (w 0x15b24f5c6670d0d 0x122c4df48e591ca 0x24ec1ca49ed8cc6 0x268c34349ef8ad2)))) (q (q (q (w 0x27c649e83949347 0x273c2b449f38592 0x236c4908568939f 0x108c4df49f58376) (w 0x1af24dfc05b0792 0x27b44df448b8916 0x27b62508662937f 0x170c2de863f137d)) (q (w 0x27de33d8236937f 0xce41cd89190d09 0x1bf43de88da93f3 0x1a14308856a93f7) (w 0x206440787d30d46 0x1e1c37e86f50df2 0x1f4e333877f0f02 0xe6c4fec29b10d1))) (q (q (w 0x21ec19c87d313ff 0x28062f286848fa7 0x222c29881cf0fa5 0x6ec09288d68fa7) (w 0x274e37a89d291af 0x226c17982ed0fa5 0xb1a3e9c20d114a 0x1bec38d49b7936e)) (q (w 0x1f4c4f688988e37 0x26fc41f85bd0c7e 0x280e21a856a8fa7 0x204a502c0e510a1) (w 0x1a0c2348a07927e 0x168c2d285e10752 0x1a1c30f84649413 0x1bdc37c88130f72))))) (q (q (q (q (w 0x1a37cc7670ed2 0x28223b3c6eb0dd2 0xb24167862103d2 0x1da627583390df2) (w 0x189c37b87b708c9 0x1be434382c91026 0x1da417988968f6f 0x3ac4df85c10b7a)) (q (w 0x27523b4c7d3107e 0x1ee62238465122e 0x245e165862708c9 0x222a504c7650f6a) (w 0x9c41d34a0b85e6 0xce4505427184f2 0x1da427586670f6e 0x9e63e9883f01d6))) (q (q (w 0x9e43b4c2ed10f5 0x3ac19c87b684f3 0x28361f586828fa7 0x8da3a6c6fb0e99) (w 0x1bec3b5420b8416 0x27164e2822e8ed7 0x1a8433f82f30db9 0xeca507c2790ab6)) (q (w 0x3ac5044a1187fa 0x11a40f489e69413 0x279e07587b51412 0x188437cc6f90591) (w 0x1f4c19c80eb1413 0x1b4443d888b0fa7 0x283c17684eb114a 0x8ba368c279107e)))) (q (q (q (w 0x8344344a0f8ea6 0x28563d183d49427 0x285e1ad834f046d 0x203c231861f0d0d) (w 0x1fb250cc6f50f6a 0x1f463e887ed8fde 0x228c339848b0cc5 0x1b24452448b914a)) (q (w 0x1c5250ec8a31437 0x122a50fc7651022 0x170c2de863f143a 0x287612781fe8917) (w 0xecc1fd869f05a2 0x89c22f85a10066 0xf7433a89a8844f 0x198c24482270bd2))) (q (q (w 0xf042e085bd0c7e 0x1ed44c582ca844f 0x240a510c6f50eca 0x16c2ad82e30ab2) (w 0xf04368848b0d42 0x170431f863b0cea 0x288e11382db0cc2 0x1682512c0e510a9)) (q (w 0x288c22c800f0066 0x288e2e085bd00b6 0x1e2430d86fb0fe1 0x18ec22b89e88df7) (w 0x18fc16d8a230d1a 0x89e11383c10b82 0xb2a346c02500ed 0x3ac5024a2381d6))))))) (q (q (q (q (q (q (w 0x289e21a8828940b 0x275a514c5eb0d39 0x17ac2d149d78376 0x16941d484669457) (w 0xe0c176887b01d6 0x1bf437a88190f6a 0x14e41cc877f0f02 0x222c0e7829b06e6)) (q (w 0x17042de886905e6 0x89c41f86d10916 0x18843534227841a 0x1ed649787148917) (w 0x1b9637286e3000d 0x89e36882271145 0x1b8a368c7ef0e91 0x484371c00713b6))) (q (q (w 0x119c03180650e93 0x1c4c3d9814b028a 0x13a40e780eb088e 0x276e08e84848fdf) (w 0x5124fac53313e9 0x27d2516c4650f6a 0x223a517c4eb076a 0x28bc27587d305e6)) (q (w 0x21fa518c83f044e 0x228c5178a3105da 0x522517c83f044e 0x23a446b4a318376) (w 0xf543d186eb0dd2 0x188415886a30bf6 0x119c1d489df1446 0x1374176887901d6)))) (q (q (q (w 0x14c42e085bd09d2 0x1ef437e87b30ec6 0x27543df86f7103a 0x83443383b5088e) (w 0x21e407587b88f7f 0x223c48d87bf05da 0x20fc113867f076a 0x15a23dfca2f0dae)) (q (w 0x1f340a28399034a 0x279c37a87150f02 0x16f4106886d0536 0x1ee407581cf0b82) (w 0x22e23dcc0eb076a 0x1b241da87b913ea 0x21dc4fd87ee8f73 0xed43dc86c9041a))) (q (q (w 0x48409386e28f9b 0x52c00b84e9028a 0x1ecc23381cf0e26 0x1ef437e844701d6) (w 0xed422387cd13aa 0x1dfc4dd47b38f72 0x1ff438b47cd8536 0x1ff60a287830fdf)) (q (w 0x20761b9811f0732 0x1bdc38b81a10289 0x10c420c856b0f9e 0x1e8c1ea85350bf6) (w 0x207447486e90dd6 0x3ac3e686fd0f56 0x6861da829b039e 0x1c5c37b87831375))))) (q (q (q (q (w 0x21b414d81a10296 0x13743d988b9041a 0x1b2407587b909d2 0xa6c4dd41a1839e) (w 0x1bf43e688648833 0x111c4ea87bd041a 0x73c1da887f1112 0x20fc3df81a105da)) (q (w 0x68651782270d92 0x51237bc6730d7d 0x279238bc1af024a 0x18fc22f82270342) (w 0x21a20d0c5bd0ab6 0xb2a113c77f0832 0x39c0f6814b143e 0x1bac374800711d2))) (q (q (w 0x73c43d822f0ea6 0x19dc11b823910d2 0x49c31d836d06e2 0x1114313844f0706) (w 0x1ef440c847f090a 0xed429882270dfa 0x18fc16d82ed0b82 0x1bdc452883f039e)) (q (w 0x18fc2e1821105be 0x226a20cc20d1116 0x68420c88990942 0xbcc2de863f0cc6) (w 0x1ba60d088988833 0x226c1e084511205 0x1062375c05b05c6 0x27ec11346fd8cc2)))) (q (q (q (w 0x89e44581cf076a 0x123c31d86750d1d 0x89c375889b0846 0x106437486d70b82) (w 0x1bf416d820d107e 0xdcc1ca42278c7e 0x1b5e29988b88d1f 0x106436482271149)) (q (w 0x10660fe800e844f 0xd9a375c3b10b49 0x1dfa37ec2570636 0xce414d839b13f6) (w 0x39c0a54753839e 0x1eae02d83c88f47 0x1a1a3d9c5330ad5 0x1d9440782c90c42))) (q (q (w 0x25ac16447b98dea 0x24842b547bd8e32 0x27d44ca47bf890a 0xec423d47cd876a) (w 0x207611388a29033 0xf744e784db133d 0x18ec29386651362 0x114417182db092e)) (q (w 0x16c31f83c10942 0x20fc0e786e90b82 0x235e505881d0672 0x23a602d88f910a9) (w 0x1e040a281a50729 0x273c40786f50e2a 0xce40e784db0d0e 0x1994319866111d2)))))) (q (q (q (q (q (w 0x20fc3748a0b103a 0x11d426d87cc834b 0x1eac0d280d30cc2 0x235c41f86e90c66) (w 0x1b7416f86c6834b 0x11e237ac3890ab6 0x11ca3d5c2c901a6 0x6940b885250cc2)) (q (w 0x170c31f86f50c66 0xf5c37482270ab6 0x27fa292c42307b6 0xce441f81cf0f02) (w 0x17844db46f5903a 0x203c343868b0c42 0x16f437a88110eca 0x1bd640e83390b82))) (q (q (w 0x1d9622a82bb0c75 0x1bd427981a5132e 0x16c31f881d0a4a 0xbb443d86e90b82) (w 0x228a0d2c20d1416 0x69611381a504f2 0x6841e484a10185 0x30e02d86e9034a)) (q (w 0x10f20d0c6210591 0x75405680b5010e 0x89e03880ae834b 0x1be2061c2f90185) (w 0xb1a13cc34501e2 0x114424b443d93e2 0xc8c190863a8a4b 0x17941a186848643)))) (q (q (q (w 0xd9618c83648647 0x185a374c34510a5 0x17f414586a3129e 0x1be64df88a48deb) (w 0x22723e6c1b90291 0x1be445286cf0186 0x203e3fe839a8df3 0xe6a40ec45108ed)) (q (w 0x9e246bc33f038a 0xdcc353427989f2 0x281c34348e98a8a 0xd1407884f911fe) (w 0x188e31185b091f3 0x17d435148ff8906 0x246e27c84649207 0x5760ae815f12a5))) (q (q (w 0x18fc2ec85970b91 0xdec1bf823682bf 0x2c004813a86f7 0xdfe30282368277) (w 0x124a4a7c31706cd 0x116424c496b8a9a 0x3a4cac64f026e 0x153c3604997826e)) (q (w 0x20a24cfc64f0702 0x109430649b180ce 0x26fe1288192936f 0x17fe2ff860112a5) (w 0x16c24efc5970b8d 0x167423b49e58c3a 0x27c626d847a93cf 0x1fee34389990ff5))))) (q (q (q (q (w 0x27d633389998ca6 0x194a4ffc8e10fed 0x27fc240490f921e 0x28ce2238a2f8ca6) (w 0x149251ac90f11a1 0x17cc2e24a37893e 0x267e369899e9473 0x25fe329897f08c9)) (q (w 0x22aa51dc5d5113d 0x9cc4b34a3d8bea 0x259e02885c884e7 0x1a51fc3f70b25) (w 0x9342d346f18de2 0xe161c383849483 0xe5c521c9450d51 0xe5e2a283730bea))) (q (q (w 0x209a522c5f50c2d 0x1e2c3c44a47853a 0x292601581928f13 0x151447489b90901) (w 0x92415349b98cce 0x293628884749497 0x293e1ab834d046d 0x246a51cc3b51471)) (q (w 0x1e2c3954a5181e2 0x294e2cc86968e57 0xe6252ac66711d1 0x215252bc65712f2) (w 0x277252cc8a3067e 0xdcc4b84a5b8bc6 0x18c42d34a5d94aa 0x1b12530c69714bf)))) (q (q (q (w 0x2342361c6c30c56 0xb446c46c58a8a 0x15602a827a91b3 0x1bf213dc64113d9) (w 0x1bbc00346fd8d26 0x1b9e37380068ddf 0x2f2003c6ed000d 0x1d3c11740bd8e1a)) (q (w 0x1c363a8822e8ddb 0x91a117c755045d 0x1d74123474f8eb6 0x9be3af826e848f) (w 0xc52159c7610565 0x1dbc18a47518eda 0xc563b883148eab 0xf523adc79f07a9))) (q (q (w 0x1e941ea475d8f42 0x1d863d383d48ebf 0x13221eac7a907a9 0x1f6c2ca44c98f82) (w 0x1dbe3ef85948edb 0x16523b8c7dd0b29 0x202433845958fb2 0x1e8640686708f3f)) (q (w 0x1ca2338c80b0ce1 0x206c3a847299036 0x1d3e408874e8ea3 0x13223aac8110ea9) (w 0x1f5438c44c99022 0x2f63ea80bc8e33 0x1c2a393c78b0e4d 0x1e2c123470b8f16)))))))) (q (q (q (q (q (q (q (w 0x9be3c5826e848f 0x1bb218ac78b0629 0x20143ad46ed900a 0x165640285948eb7) (w 0x1b9a399c8070e65 0x201c38646e7900e 0x1d76403875c8e1b 0x1cd2381c7f50e05)) (q (w 0x1fd439f47358fea 0x1e2e3fa878e8e7f 0x1db23c7c7f50f31 0x1fa439b476d8fea) (w 0x1e463f487908e6f 0x8ba003c7e9000d 0x1fa43af422f8fd2 0x1c263e487088ebf))) (q (q (w 0x1e4a390c7c90e41 0x1f243cd47938f92 0x1bbe3e486ee8f33 0x1cea3b0c7c90ec1) (w 0x1df4391473b8efa 0x1d0e3be87428e47 0x1cba3bcc77d0ef1 0x1894165472f8efa)) (q (w 0x1e6e4bd839a8efb 0x21823d2c37312f9 0x27123d3c3370672 0x7b43d4c2b1055e) (w 0x1e023e0c2cf0592 0x19342e447b98f72 0x1a6a3eac20d0f93 0x256416447d984ae)))) (q (q (q (w 0x25e41ca47db8caa 0x1f7e1b986570fbb 0x19623f4c3370f35 0x1f7432a47f59302) (w 0x3a402c3730fbb 0x1f7a403c0f9020a 0x14f43b047df866e 0x17d444148098a86)) (q (w 0x203614f897c9017 0x204619c833f10a1 0x270a40dc9790cad 0x11a24bcc44b0892) (w 0x13b4072814b0f6a 0x24bc4c582c88f6b 0x9344af498192d2 0x1eda126c69f0d36))) (q (q (w 0x8144e247b79412 0x19cc360495f8406 0xa8c15082369317 0x261e295898693db) (w 0x2826218843307a9 0x52a531c6330931 0x14b42b440e181c2 0x1d843f285e694cb)) (q (w 0x29a6224846494cf 0x197632e86d10ffd 0x15a2368c4dd08c5 0x29b626e8a6b8a56) (w 0x2992537c6471315 0x47c0a24a7189ba 0x154c1ee4a7381b2 0x29de33b869a94eb))))) (q (q (q (q (w 0xd2c53cc22f0eed 0x29ae2708a6a94f7 0x1a6a53ec5270d4d 0x1b344c54a7f8802) (w 0x2a0e219856c9503 0x522542c3750d4d 0x272a543c0630246 0x19ac34349cb81a6)) (q (w 0x2a2e32386c69513 0x1a924cbc139132d 0x1aa2546c26104ca 0x250a547c26104ca) (w 0xad416b4a918d9a 0x2a5631285b49527 0x2a2254bc23d0d15 0x11c2da4a99865a))) (q (q (w 0x194074814a9537 0x104420b85b0953b 0x2a6e0228a9a953f 0x524550c71b1005) (w 0x5840d64aa38cb2 0x36406a8500954b 0x28543af87670f8a 0x2aa631a869a954f)) (q (w 0x19bc3534aab85ae 0x2a8432d4aad86da 0x2ac62288478955f 0x1a5a559c32b02f9) (w 0x103c3514ab58bc2 0x3a55bc5350ad6 0xdac1ca4ab98066 0x98c5524abb865a)))) (q (q (q (w 0x2af610882e4954b 0x2a5a55fc0d305ad 0x1b843604a97847e 0x114408684789583) (w 0x2b161b486a69587 0x1a92563c36f0731 0xf9446a4ac98cde 0x1e3c50a48d587c2)) (q (w 0xa1c14887569597 0x2b3e31886c6959b 0x2b463278997092d 0xe52569c7890729) (w 0xe6256ac7ef0f06 0x14341ee4a439486 0x19dc34e450d8a42 0x29cc54e876695af))) (q (q (w 0xcfc4d14a87950e 0x14ac3b049a389e6 0x14ac50a4ad98a6a 0x1124368452b8a6a) (w 0x114425084748da3 0x24ee49d856895b7 0x15a256ec6c91285 0x28242b64adf89d6)) (q (w 0x15a4498846495c3 0x2b8e13f860a9263 0x2b72537ca6f1382 0x26441cc4a7f94fe) (w 0x133433e49918cce 0x2b9e22c800e95cb 0x248e2b489230d45 0x64a574c6670d45)))))) (q (q (q (q (q (w 0xdcc5214aeb810e 0x1832577c53915db 0xa345634af1883e 0x2afe1938abe851b) (w 0xef254fca9f0ad5 0x1e4c3f24af38092 0x102c2d847e58756 0x2ca54fca9f081e)) (q (w 0x15aa57ac0b50042 0x154c2494af78a6e 0x266630f899895f3 0x1f3e3e789770ca5) (w 0x1be42e34afb8ad2 0x18f43508afd8b8a 0x2c0619c868495ff 0xf72581c4250795))) (q (q (w 0x5ba281c50f0a06 0x1ab44e64b05818e 0x273649c88008d5b 0x1bda583c44712fd) (w 0x144423d4b098c92 0x2c3602883ca9617 0x2c3e24b84990a9a 0x12024b3c04f12cd)) (q (w 0x24842404b118c3e 0x4d424b49218ad2 0x2bee2798afa9627 0x1bda58ac5eb0d31) (w 0x108c1e54b178d9a 0x17d43544b19892e 0x18643e8856c9637 0x2396472868a963b)))) (q (q (q (w 0x3a58fc59f08f1 0x171a590c0f70202 0x1eca591c5c50186 0x165c2d047b38382) (w 0x114424c4b258bb2 0x2ca610a815e964f 0x2c8a595c2850c2d 0x2cb631f85d90b2e)) (q (w 0x262a597c5fb0d45 0x127c4ad4b318c7a 0x23843f088fe92b7 0x2cce288869e91ff) (w 0x248259ac139164d 0x2cde26f8529089a 0x2ce619e8a970735 0x2cee33389110d49))) (q (q (w 0x131e25f84c708c9 0x18ea4ffc9ff0cad 0xc423a4b3d8b2e 0x165c1e54b3f88e6) (w 0x1ed60e387b49683 0x71c5a1c0e30289 0x2d1e2f98b2c968b 0x120a48ac4ad1229)) (q (w 0x2244774b4993fe 0x2d2e2a886c28113 0x195a5a6c0f10591 0x192c24c4b4f9002) (w 0x2d4e12981fe96a3 0x1a6a5aac3590d3d 0x147c34e4b5786b2 0x19cc1ab869896b3))))) (q (q (q (q (w 0x840ac4b5b8bd6 0x1262010c1010326 0x125a5aec4970846 0x2cc25afc6410942) (w 0x18fc3314b318d92 0x2d8e2558a4c96c3 0x2d9623a83fb08ed 0x15a25b3c55516bd)) (q (w 0xa641cc4b698376 0x2d862ec8b6096d7 0x163a5b6c1b90731 0x16424b4b6f83ba) (w 0xf0c24a4b718926 0x11442508b708787 0x16643314b738c82 0x23ec5858b758c5e))) (q (q (w 0x2b8c3604b6396c6 0x2dde31e86bd8d7a 0x1a6a5bcc10312c5 0xc6434d4b7b8c66) (w 0x18ac3198b7096fb 0x28fe51f869e96ff 0x2d3a59dc5f51675 0x6e41ca4b4f8e32)) (q (w 0x2e0e22a84749703 0xf0a40dc81b0735 0x17c21e1c54d0266 0x165c2d24b8584b2) (w 0x26262a48988970f 0x13625c4c6d912ad 0x1b0a5c5c54b0cf2 0x3a5c6c41d083e)))) (q (q (q (w 0x18cc34b4b8f96e2 0xfcc1fb84731723 0x280619e8a009727 0x2dc25cac2570be1) (w 0x18fc59e4b9788ae 0x2e6614d8618967b 0xe525cdc10315b5 0x14cc2b44b9d8392)) (q (w 0x2e861e58492973f 0x125a5d1c36905c9 0x6d457d4ba588ae 0x2ea6339899e974f) (w 0x18dc2d28b530b41 0x1fdc47089ac9757 0xa6c1c949ad8cae 0x2ebe1728369175b))) (q (q (w 0x11ca5d8c64f05c9 0x1b2c47e4bb38a22 0xf642ac4bb58a22 0x14963278524976f) (w 0x8223efc1b30fbd 0x9440ff4bb98e7e 0x116c0b280d09777 0x116e19c839482cb)) (q (w 0x125424b83c715cd 0x21c0c54ae78c96 0x9dc3064bbd8a2e 0x2d262238b48977f) (w 0x2f061f784bf07a9 0x198a379c64d0de5 0xcc0ff4bc38956 0x16d41358206978b))))))) (q (q (q (q (q (q (w 0x165c3ea4bc78b62 0x8dc1a98ad69793 0x37c07986f095af 0x28662758a189797) (w 0x2f3622a80ff056d 0x262628284571311 0x8da584c3851611 0x1a6c34b8257062e)) (q (w 0x2d0e0d88b42979f 0x2be23d4c7a90591 0x1a1a57cc64708ae 0x27fc2404bd18686) (w 0x12525e9c447024a 0x169a5eac135094e 0x176c5e44bd78bda 0x2f66121868a9793))) (q (q (w 0x2f6e140842d0c15 0x25a41a18bd9058d 0x102c1df4bd991c6 0x1204488838297bb) (w 0x24462a2837313fe 0x5124ffcaaf0289 0x153c5ea4ad595aa 0x195c550814a97bf)) (q (w 0x2d3e5a781449543 0xe52488c1251221 0x8444ef4be18366 0x25064a0848093bf) (w 0x28aa5f1c0670295 0xc9c34e4be583f2 0x186c3cd84db0bc2 0xa7c21a81d10ada)))) (q (q (q (w 0x18ec2df849c97cf 0x17cc29386c28b7f 0x171c21283c897d3 0x6ec5cf47d58faa) (w 0x2fb62eb865497d7 0x1dda5f7c4e91505 0x2fc61a483ab0f22 0x12b42888b7b1499)) (q (w 0x107620e859296f7 0x27525f9c3e30a01 0x2ade55b840b0c3e 0x28fa4efc64d13bd) (w 0x127c5264a3f8a2a 0x10145c24bf588a2 0x2d7e2288b5e970b 0x2c8a5adc6cd16b5))) (q (q (w 0x11445b34b238c7e 0x2e4e1fa8b9296cf 0x2ef259ac64f1669 0x19cc53f4bbd83b6) (w 0xa360de828c94ff 0x29ba4d1c1c91345 0x7045774a6f8c8e 0x16fe32585be95df)) (q (w 0x1ea560c6451581 0xaaa03cc0790012 0x110203dc2a90462 0x46a154c44307ae) (w 0x29fa08ac1150016 0x13d446a411b8d92 0xfec1ff818e8557 0x137427483d48883))))) (q (q (q (q (w 0x2aac3198b1e8887 0x147c46ac69b0d3e 0x20fa53fc10d06be 0x26043fc49b19362) (w 0x1b2c4e04aab8cb2 0x25b64b682ce963f 0x1a7a5fbc51910a5 0x4842414bf987fa)) (q (w 0x23c44694bfb889e 0x281c48d48f1828a 0x246e31086270d0e 0x281e33986490c75) (w 0x12025fec03d040d 0x27342b64bff8242 0x2408c49cd8ca6 0xedc4e14c01801a))) (q (q (w 0xf5427184629807 0x13d45068462980b 0x3d2506c8e3125e 0x7ca603c6e50e1e) (w 0x14e436b4c098476 0x1abc355863a8daf 0x19141bf85cc8d5f 0x107620e858c86ff)) (q (w 0x1272605c5190d39 0x1862606c6470a9e 0x2cba607c25f04d6 0x127c5d94b2f8c3e) (w 0x1fee3fd86569823 0x304e02680510929 0x3056336853b0d45 0x305e09285451281)))) (q (q (q (w 0x3066092853d0901 0x237260dc79d077d 0x10e41ee48dd855e 0x1a5a60fc43b183b) (w 0x4943e64c218bd6 0x15ac1f185688f9b 0x2e061b98b809847 0x14e424581c113e5)) (q (w 0x1d7c3e24c2586e6 0xb1a614cbf3184f 0x1043784c2b927a 0x5d406d81ab035a) (w 0x1040d64c2d81da 0x37c5e581610356 0x1c8c3e18c2d17e6 0x308c20783d50eb6))) (q (q (w 0x1dfc39485690ad6 0x7041ca87871272 0x19bc4c388d10d52 0x30941b985390d4e) (w 0x6ae04a81ac8083 0x165c10685db0b8d 0x104569881e8e53 0x64240fc1c106e6)) (q (w 0x1b9437f419182de 0x1ce25f9c06b15a7 0x2a92612c1f10dde 0x1bbc3b387570e3a) (w 0x283c39f8206954b 0x30b62a086a8840f 0x1e7c617c5310d51 0x231a618c9050c52)))))) (q (q (q (q (q (w 0xf72619c63d0c7e 0x2c5c4c584cb0852 0x2a4448f84010d9a 0xdf2265c64906aa) (w 0x132e2658c3596b6 0x11643278137092d 0x2fe61fd8bf8986f 0x9e261cc0e310ad)) (q (w 0x64a47cc8f90c42 0x56212cc25904ae 0x1492609c1331826 0x1f0c27e4525826a) (w 0x30ee26284fd8eb6 0x30f657383cb0929 0xb1c164801b1849 0x27b404180ac984b))) (q (q (w 0x4944784c3f80e2 0x8d41b148f18372 0x48c3b34c418462 0x311605c8c069887) (w 0x311e29785291429 0x2d32624c3850d8d 0x4942404b4d866e 0x24bc48b4c4b8a8a)) (q (w 0x245e40187f90ed6 0xefa626c64d0e51 0x23aa627ca150f1e 0x6dc0a44c518cce) (w 0x315632e822498a7 0x305a62bc0eb028d 0x196c3fb88e1120a 0x744ee4c598bea)))) (q (q (q (w 0x31762f2895298b7 0x317e4ee801f059d 0x172a630c6450d7d 0x1bc460d4c63876a) (w 0xb941da89da9837 0x16824edc64d0b9a 0x2c5a5e2c5a3178a 0xdcc1c94b178c8a)) (q (w 0x200c3c489bc98cb 0x6e43d249bd8cb6 0x31a6289858e98cf 0x3042635c4a50791) (w 0x114459f4c1188a2 0x9b44a94c6d8a22 0xca419a875898df 0x24f649e839298e3))) (q (q (w 0x1f4a639c5f515dd 0xcf44a94c7589d6 0x31e60f6822498ef 0x31ee1b4811d05c9) (w 0x1e6a569cad300d1 0x73c1cc4c7d8482 0x1264586815898ff 0x32064af821e961b)) (q (w 0xe6a641c5f912a5 0x199c3424c85858a 0x322614b8952990f 0x1d0240fc339103d) (w 0x7a41674c8b8dde 0x24ee49d839a991b 0x323e62889450725 0xb1a648c02f03fd))))) (q (q (q (q (w 0x3ac5554c93855e 0x32561b68ac89557 0x2cbe2058b2f08fd 0x282264bca871429) (w 0xda45b64c998eb2 0x28cc09f8b0696db 0x48409386f09937 0x19ac1988684993b)) (q (w 0x32863338902993f 0x305a651ca090ad5 0x73c22d4ca58bea 0x329e25b858c88b7) (w 0x1852654c3e30c35 0x238c2f1868307c6 0x32ae3ff87ed0ff2 0x32b61b8836d0ead))) (q (q (w 0x2832657c9e511d5 0x104c1ea4cb1888e 0x1b6428c8b549967 0x20660858818996b) (w 0x16ca65bc97b0725 0x17d44818cb98c3a 0x32f620789529977 0x27d265fc2450c35)) (q (w 0xa7c1cc4cc189d6 0x331620986189987 0x331e0318127028d 0xfc664c0490445) (w 0x103430c4ccb877e 0x72c4064ccd882e 0x1e6c19d8cac999f 0x11fc0238c4499a3)))) (q (q (q (w 0x1fdc47084471466 0x4944ff4cd38cb2 0x2f746624cd58372 0x11c378879d1996) (w 0x1d342238a3308fe 0x1fb43fb88e11006 0x262a662c6590ffe 0x9043ab4cd78d96)) (q (w 0x8943778267060a 0x49c52b879b0446 0x7ca66cc13f0282 0x88c10f814318fa) (w 0x2f04371846298fb 0x16bc495861707ca 0x1bbc378873918fa 0x234c2418ccd0776))) (q (q (w 0x200c3a6844719b2 0x1fdc47087f9125e 0x1fb414d80d901d2 0x186a5e0c6590ffe) (w 0x30b266cc2ab0bc6 0xeac4ee8793195a 0xc341838392985b 0xeac602430d8566)) (q (w 0x130c3144c058f2a 0x1d7c3e284fe99b7 0x337e1e984fe99bb 0x1bc424180631991) (w 0x19a43fd4cc9993a 0x137450a4ce189c6 0x11fc61185690816 0x214a671c4470ad6))))))))) (q (q (q (q (q (q (q (q (w 0x97c1044ce585ce 0xf72673c221044a 0x892283c5070a2e 0x1241104ce980ce) (w 0x49c031848319d7 0x1a7433286a299db 0x1d0e3a18ce699df 0x2772678c1251465)) (q (w 0x120c0a3841100ca 0x119c26383e9024a 0x200c38d844708ca 0x1fdc47087f9125e) (w 0x2252679ccf10cb2 0xf844e64cf58a32 0x33b267bc44308c6 0x1cec66486f11812))) (q (q (w 0x225c1af89468e77 0x33264298891112a 0xdac1ca8309034d 0x2561438acd012a) (w 0xc142d686710c51 0x1e6c52b8c7d061a 0x1bbc60d8739012a 0x2a1c03180670e0e)) (q (w 0x13d466481b90f9a 0x1cac38d878907aa 0x36439d848301ca 0x1d343fb88e101d2) (w 0x111c15e86591006 0x12fc299854509b6 0x49467884830822 0x19643fb88e119e6)))) (q (q (q (w 0x30246654671888e 0x1b9439b83bb19da 0x1cec3ce87730eee 0x214c67a8cc88eef) (w 0x8f430d4cc99122 0x2834345866b068e 0xf841f587771992 0x1ffc3f688e307aa)) (q (w 0x200c3a6873b0906 0x1fe44978463057a 0x19643fb88e11832 0x2ce43d04347888e) (w 0xc142d6895f0c52 0x1e6c52b8c7d061a 0x238c3958789012a 0x2a1c38380671832))) (q (q (w 0x1d3439d87f90372 0x18c60d86ef0e72 0x111c3fb88e10906 0x1f3415e80d901d2) (w 0xd1c32c88030e36 0x39433885330a8a 0x104467980d901d2 0x1fdc47081250906)) (q (w 0x25667884470cb2 0xc361108c090445 0x1b8a04ac2e70129 0x5c4ee4347802e) (w 0x19c624181470822 0x19c23bbc0170295 0x119c1f488d3098e 0x49459cc44708ca))))) (q (q (q (q (w 0x3326401871b18fb 0x1fdc47087f9125e 0xa7c30d4ced8cb2 0x1c041f083eb00d6) (w 0x1f3401f86e7068e 0x1ffc3f688030e36 0x120c67680d901d2 0x19643fb88e1024a)) (q (w 0x33ce04a8867088e 0xf54378803f0f99 0x219c47084830822 0x244443b4cf5897e) (w 0x13d443a835f128e 0x33cc23184db19ea 0x24bc401871b10de 0x213c06c80e90ff2))) (q (q (w 0x4944698ced01ca 0x111c32c87f711c2 0xf52679c09510ce 0x52401f86f119ee) (w 0x219c67981cf0a52 0x1fe449788030e36 0x104467680d901d2 0x49446984470906)) (q (w 0x25432c87f711c2 0x334452b409585ce 0xd22668caad159a 0x16bc3544a7994f2) (w 0x2ba4209895299e7 0x23843a4867099eb 0x119c1f484c7198e 0x200c38d844708ca)))) (q (q (q (w 0x19643fb87f9125e 0x2f041df467199e2 0x120c20887cd00c6 0x1cec3ce871b024a) (w 0x200c3a687f711c2 0x3ac22380d90cb2 0x199c65883d48e93 0x21e229dc53b0a82)) (q (w 0x2540758cf10e92 0x146465347498ce2 0xf525e0c1dd0db2 0x19942a18c19141a) (w 0x1b4c1c086490d82 0x2f04443853b1112 0x117c23e8527140a 0x1d343fb88e10e76))) (q (q (w 0x33c422380d91006 0x194409e86590ff2 0x19c407588810e92 0x16c4673453b812a) (w 0x254c38684170e7a 0x19c6110822504be 0x19454e819b028d 0x1c6c678853b01d2)) (q (w 0x33c229dc6591006 0x32ca29dc53b0a66 0x32b435386a90986 0x9c4172473b8dde) (w 0x1a6c1d3862b049a 0x9b467a42718db2 0x33223a4cae9146a 0x219407587f711c2)))))) (q (q (q (q (q (w 0x19643fc892f0a76 0xb9c41d4095812a 0x7c14d82249963 0x4a43714cb3802e) (w 0xf7267ac0471993 0x32cc67a4cf78a96 0x11fc401874d1466 0x119c1f487f711c2)) (q (w 0x19643fc892f08ca 0xb9c41e4cf5888e 0x332267ac83b19ea 0x21e2664c04707d2) (w 0x1d0c3b74cf985d6 0x33e23a1c2210b5a 0x5c00f82250536 0x200c3a68a331992))) (q (q (w 0x19643fb88e108fe 0x24bc2328467088e 0x33d422386590ff2 0xa7421b4cc9812a) (w 0x33d41788cc899f3 0x1bc439d4cc9812a 0xedc10189528e77 0xfa465989dc99eb)) (q (w 0x102c3d94cfb89ba 0x212c265884c99fb 0xbc465844cb9076 0x33fe175883c9963) (w 0x270a680c2150b91 0x270e07784e509ee 0x340e009801b0449 0x33ca682c2eb1095)))) (q (q (q (w 0x283c39f8ce706e6 0x340c11082870522 0x6e02380130036 0x334c679c29b1a05) (w 0x341e32c88030e9a 0x2b3411180a500d1 0x6b41b7836b0412 0x270c2058415076e)) (q (w 0x1b9c37787010e7a 0x3bc0bb817902ea 0x1cac3a680b91a0e 0x11fc02388030e16) (w 0x111c32c87f711c2 0x25467f81759466 0x5de15e82e71992 0x5e620584130c29))) (q (q (w 0x222c668c1b319a1 0x11fc02386ef120a 0x11fc0238c4511c2 0x1fe44978463003a) (w 0x332451980b902ee 0x23842238095057a 0x283a0bbc6590fee 0xb9c0bb4d098512)) (q (w 0x7ac19a82ce82ef 0x8941c5848a9a17 0x5c00f82cb059e 0x87c1358a0e9a1b) (w 0xe4c35482c5066a 0x1d9c3778acd06e6 0x1cea687c0f301be 0x119c68583e91a1a))))) (q (q (q (q (w 0x31143778cd08e77 0x2ab405c80470036 0x5dc04a8cc910f2 0x11fc48288030e9a) (w 0x111c32c87f711c2 0x8f4167401b9466 0x19bc5424cd183d6 0x33445478a0e950b)) (q (w 0x104c33683d49a1b 0x892688c6a90d4e 0xddc50781eb068e 0x1d345428d0d1a22) (w 0xfa448288030ed6 0x1fe4497846508ce 0x11fc02386f10ece 0x111c32c87f711c2))) (q (q (w 0x104c66e4d0d9466 0x344e35386a90cda 0x344c65687930755 0x4a46864d15969a) (w 0x240c6734d179466 0x8f412f8a0f0e7e 0x8941108621055e 0x7b400b82cb059e)) (q (w 0x1dac3a684671a2e 0x11c3fc892f1006 0x28cc22388e108fe 0x346632c87f7120a) (w 0x1e244458aad1a1d 0x11c48288030e9a 0x19643fb88e108fe 0x6c68c8a33088e)))) (q (q (q (w 0x5de0bb887a8037 0x9c2554caa904e1 0x1a6c31a8665158a 0x14641ac81dd0db2) (w 0x25468c80f1106e 0x19643fb8905023a 0x5dc00d82f11466 0x9c4178884484e3)) (q (w 0x225200dc0950036 0xfa4470847f1a2a 0x24bc223846508ce 0x1dac3fb89050ff2) (w 0x1d22138c6591006 0xb2413884e30662 0x7b40f58d0d0562 0x238423f88030ed6))) (q (q (w 0x111c232846707d2 0x1fdc48287f9125e 0xd0c3a442718cb2 0xabc39d889509c6) (w 0x9c416582cf0562 0x2414401876b0e9a 0x1fdc470847f008e 0x119423383e91466)) (q (w 0x19643fc892f088e 0x2ba4272834884e3 0x1dcc67385af19ea 0x334450786ed0e7e) (w 0x88411282af04be 0x7b400b82cb059e 0x2414401876b0e9a 0x1fdc470847f008e))))))) (q (q (q (q (q (q (w 0x119423383e91466 0x19643fc892f088e 0x9c41c48d170e93 0x285427184c884e3) (w 0x2ba4506819f0826 0x1d9c4518667146a 0x1fe413880f301be 0x111c470847f008e)) (q (w 0x19643fb89051466 0x21e200dc01b02ee 0x1cfc673427199fe 0x13261108a0f19ea) (w 0x344420581990ad5 0x2b1646789dc941b 0x33d633783050d4d 0x343e27484dd189d))) (q (q (w 0x343c2098c2d17e1 0xac41648ac519ea 0x1dac0f681eb1a1a 0x238423f80471006) (w 0x137423389e31466 0x111c23284eb09d2 0x1fdc48287f9125e 0x1d246864bf18ca6)) (q (w 0x2fc416582b10e76 0x200c3b5874d08ca 0x11c48287f9125e 0x194c3fb88e108fe) (w 0x110a39dca33088e 0x34423a4c4e9141a 0x15a42b2819907c2 0x1cec5e5874908c6)))) (q (q (q (w 0x200449c87f9125e 0x238423f8047120a 0x28cc22386530fee 0x221a00dc01b02ee) (w 0x7b4371417785ce 0x2836023873b87d2 0x2b341468ad30449 0x11c3b386ef141e)) (q (w 0xf4c26281aa97e3 0xe2c1c784c90e12 0x89412f8acd0532 0xabc5f880170442) (w 0x342c50682cb059e 0x1b8a14cc04707d2 0xe3e232846707d2 0x11fc02387f9125e))) (q (q (w 0x28cc22387f711c2 0x138c1a443d38cb2 0x1bb4264877309ca 0x8841128cd104be) (w 0xb3c15783d3002e 0x1e2414c873b0596 0x200c3b5872b0e9a 0x24bc232846707d2)) (q (w 0x238423f80470ff2 0x28cc22386590fee 0x1f143c883aa87a7 0x1652384c3e909fe) (w 0xeac4ee878d076e 0xfa438486810c52 0x28cc09483d28e13 0xe421e9c0951992))))) (q (q (q (q (w 0x88c1b78ad3037a 0x1bbc3b38acd141e 0x1924172473b92be 0xa541458a0e8ee7) (w 0x30b61f785e6941b 0x343627a84e31429 0x3422687c3850ee5 0x146442a42938526)) (q (w 0x1d3c39d4d09913a 0x1bbc15782c1159a 0x1d3e5fb88908e77 0x8825fbc1d30355) (w 0x283c149825f15a6 0xcc46494d118ece 0x34565698ce69927 0x345e1b5836f141d))) (q (q (w 0x24c1348ad30445 0xcac0b98a0f035a 0x1d9c68b81b30722 0x19ac199868882e7) (w 0xe461e78cde8667 0x6f431482c10f35 0x89410f8ad30b5a 0xca4157875099bf)) (q (w 0x337c1488acd1a2e 0x1bbc3b384c3098a 0xca45668c808ea3 0xfbc39d82c7066a) (w 0x1bbc3a884ff07e2 0x2eb23a8c3911836 0x32060f582c51a2e 0x1fdc3fc84470ea2)))) (q (q (q (w 0x200c3b5874d0f12 0x1f1c3b380f10ca6 0x2e402380f31796 0x102c2098b988ea3) (w 0xce467084f507aa 0x194c3ff87ed0ea2 0x32023a8c0471796 0x2fc2640c0b90ece)) (q (w 0x1cec16383350652 0xfac1f68c1b1902 0x2e407986e3079e 0x111c3a88463008e) (w 0x200c3b5874d0f12 0x1cee32987f9125e 0x99e13382690359 0x87c13182610359))) (q (q (w 0x1d46395874d04ce 0x1cac3a883790355 0x9840e981ac8357 0x1852131c29304c6) (w 0x18a42d5861719f2 0x306c27f85e70986 0x2925f8c0470722 0x2b4c049826f0332)) (q (w 0x24e385874d0446 0x58431485ab04c6 0x1cac3d0895f141e 0x11c3b3872d0e3a) (w 0x74c0cb80a284c7 0xc3c14e8bf68147 0x65e11686290626 0x186c0cb85ab0c29)))))) (q (q (q (q (q (w 0xfbc1f1819784c6 0xb0c5f883d107e2 0x1f9c3d8872b03d6 0x306c3b3872d0e0e) (w 0x2e402387c70722 0x257c688821e84c7 0x16ae050861884df 0x16ac0d6809d0c31)) (q (w 0x89410f8ad30b5e 0xa4c0e981aa813b 0x8a41bc809d0357 0x1cac3a682af04de) (w 0x1d9c39687070ef6 0xc140d6409d9836 0x87c04f809b0526 0x18a43a185ad15a6))) (q (q (w 0x130c262809d058e 0x1dac395874d09fe 0x2761c88c1b0ece 0x58413781ab048d) (w 0x1dec3a682af0582 0x1d9c396871d0e0e 0x18a42d6821e8357 0x91e1a487a1047a)) (q (w 0x87c04f809b0359 0x18a43a185ad15a6 0x26e18583050612 0xfbc0d582c7048e) (w 0x98c04e83d107e2 0x1cac3a683911836 0x1d9c3ba87c70ed6 0x99a04ec0470172)))) (q (q (q (w 0x1cac049821b0146 0x24e3b3872d0e16 0xa4c13081d31549 0x19ac0b08a0f0126) (w 0x7ac161807f0c52 0x1cb438e87050e56 0x331203fc0b90ece 0x339c56987670526)) (q (w 0x200c3a686e70e7a 0x1fdc470847f008e 0x324c51984470ca6 0x104c1db877100fe) (w 0x13d42718d0d0816 0x1fb4401876b013a 0x1bbc3b38bcb0ffe 0x1cec02380b901e6))) (q (q (w 0x194c3fb88e108fe 0x1fe0788a33088e 0xb0c162868b032d 0x1cb4383872b03d6) (w 0x2e40238c1b0ece 0x9bc1a182468127 0xb1c04d87670eea 0xfb460d80930356)) (q (w 0xf3c1e883e107d6 0x1d3403f84630dc6 0x24bc401876b0e56 0x1ffc3f687f911c6) (w 0x2e402380f31796 0x1fdc470847f0e76 0x3c451984470ca6 0x1fe1e9801b012a))))) (q (q (q (q (w 0xe52049c17508c5 0x5cc68b8acd0656 0x26e0d986ef0ece 0x26c148833b0f35) (w 0x1e2405c8cd30366 0x11c401872b0e9a 0x194c3fb88e108fe 0x24a04dca33088e)) (q (w 0xf4c04a809b003a 0x111c32987f9125e 0xbc4265409380fe 0x2761f5861a8137) (w 0x32c4138409f87c2 0x1fc0b9c0950147 0x1a542d3407f8126 0x5d61f5868a8127))) (q (q (w 0xca41c685951861 0xb242b5878d0f22 0x233c20584130756 0xa6467d80030562) (w 0x1dac395874d0f12 0x11fc40089391006 0x111c32c87f711c2 0x118427484dd1466)) (q (w 0x1b8c1a38c78832f 0x18a456287708357 0x7ac3bc83490616 0xb2416587950f26) (w 0x238400182b10756 0xabc12f84c88437 0x7b466882cb0442 0x86c37183470356)))) (q (q (q (w 0x1dac3a68461032e 0x1fe449789e31006 0x1fdc470847f008e 0x137451984470cb2) (w 0x1d44104419789d2 0xabc1618161043e 0xc3c0d641ab8e9a 0x6ac31487a10626)) (q (w 0x8b461841ab8e56 0x88c11282090586 0x6ac0cc81bf15a6 0x1d9c38e80070e9a) (w 0x1dc405c86e70e7a 0x1bbc4678413082a 0x238423f80470172 0xb0c1498d14800f))) (q (q (w 0x1b9c39e8767055e 0x8ac61686148357 0x1f9c0d586290f42 0x1c05c86ef0ee2) (w 0x110c467840b0826 0x65c23380f31796 0x1fb4401874d09ba 0x1fe449789e30ffe)) (q (w 0x1fdc470847f008e 0x1e51984470cb2 0x3cc37183e10ac9 0x1c23284630172) (w 0x1fe449788011272 0x1fdc470847f008e 0x1fc51984470cb2 0x3012003c0950036)))))))) (q (q (q (q (q (q (q (w 0x3cc5e5840b07c2 0x13ac23284630aca 0x24e423f8047000e 0x1fdc400892f11c2) (w 0x111c32c8a330ff2 0x254683400780fe 0x1c664807f09da 0x6c00381728037)) (q (w 0x6d41f085668037 0x11c00e80b90dc6 0x118c23f801d19a6 0x200449788e11272) (w 0x196451987f90fee 0x1fc04a8173888e 0x1e00d80071992 0x298200dcce510a1))) (q (q (w 0xfc675407f991a 0x2f2c0cbc12b0906 0x111c2a1853d07aa 0x1fa40ce83928357) (w 0x186c2ae8cdd066e 0x131c68583e914ce 0xa6c666846508ce 0x333404f89dc835b)) (q (w 0x32a20dfc53d01e6 0x118c10dccdd07de 0x3334223853d037e 0xac5dd41bf81e2) (w 0x86a115c5a70057 0xf5210dcccd097e 0x299a04eca09013a 0x1e6c2b0861b07d6)))) (q (q (q (w 0x2f2c0cb81eb058a 0x1fdc470874d013a 0x1fb40d6829b199a 0x1dac3fc892f0ffe) (w 0x111c32c88030f12 0xb140cb409d8a52 0x110c2af8bcb0f36 0x23843a6809d08c6)) (q (w 0x6b414d8ccd0fee 0x1fe449787ff0fda 0x196440187890ed6 0xa6c0d681bf088e) (w 0x1dac3c48007088e 0x1fb43fc892f1006 0x2a0204ec6590ffe 0x27720d6c6490702))) (q (q (w 0x16ca0dfc2cf03da 0x189415882af12be 0x87c15f8628845b 0x185c2fc826b0ee2) (w 0x1d643cf8a670516 0x33743af832f0682 0x150c40481bf07aa 0x23020dfc3e9088e)) (q (w 0x131c0df42478db2 0x6fe223846508ce 0xe041c2874f1841 0x229433986491316) (w 0x212a131c0f10a4e 0x2242135c89505e2 0x225a149c6cd0d96 0x98c123c293048e))))) (q (q (q (q (w 0x25429981bf04d6 0x1dac3a687f7000e 0x1fb43fc892f1006 0x27604e86590ffe) (w 0x6fe0f58341059d 0x27600385450139 0x1bc4131c54307a9 0x4a4378426b8562)) (q (w 0x1c24241854307aa 0x13ac528826b0592 0x119c263846509ea 0x1fe43fb88e1125e) (w 0x111c32c88030ed6 0xeac3c58a0c84d7 0x120c01d80450446 0xa6615789dd0822))) (q (q (w 0x16dc1d587930ee1 0x18a42418417008a 0xb24340870913ba 0x29443f0826b0532) (w 0x131c23284f509d6 0x1fdc470892f08ce 0x200c3a6876b0ff2 0x19c2135c4470cb2)) (q (w 0xabc1a1825f0992 0xb3c11082250c4a 0x40f680170596 0x119c26384f504d6) (w 0x200c3b5874d08ca 0x1fe449787f70fc2 0x6aa135c4470cb2 0x1884230868907d6)))) (q (q (q (w 0x6aa14cc2c30582 0xa6423181ab89ea 0x238c401874d0586 0x1fe449787f711c2) (w 0xa6613584470cb2 0xafe32483810d81 0x292160c2c50d15 0x1a424182690336)) (q (w 0x344467383bf043e 0xcc41a1875704de 0x1bfc37782c1058e 0xfb4373873d0dca) (w 0xeac1e783e107d6 0x1d345e587950f3a 0x238c401870b0ed6 0x37c07987f911c2))) (q (q (w 0x111c32c87f70532 0x2772034c26b08c2 0x19ac50640a581e6 0x1e343c585950c52) (w 0x11411185b70756 0x104420b84830076 0x238407987e1014a 0x238c6708175088e)) (q (w 0x23840cb82c50ff2 0x118403488030e9a 0x111c32c87f70532 0x254003809d04d6) (w 0x2965e5826280d3 0xa6c1c9819d0f35 0x1964401878902eb 0x9840e981a684c7)))))) (q (q (q (q (q (w 0x19ac4a981610512 0x10c111876d0c52 0x120c01f80490776 0x1cbc39188e10256) (w 0x1cac3a68d0d07aa 0x111c32c87f71006 0x150c27a84bf09d6 0x7ac16280a504c6)) (q (w 0x118c25f84f50356 0x9ac06f829900d2 0x200c3a68007012a 0x27452887f711c2) (w 0x111c32c87f9125e 0x151404d82708093 0x13fc0be81b300d3 0xc1c299875f0f8a))) (q (q (w 0xc00c82b30622 0x1d843ad878d0756 0xfa426388030e4e 0x1fe4497846508ce) (w 0x2542a184470cb2 0x2f2001c049000e 0x2aca04dc15b0252 0x80c1488acd02ba)) (q (w 0x646738221044a 0x26c378801f002e 0xf5466e87410366 0x20042a183e90ec2) (w 0xc40187270e9a 0x11942338007098e 0x111c32c87f9125e 0x6600089dc8007)))) (q (q (q (w 0x26e1d587930e71 0x120c01d8045061a 0x44ee80010822 0x2740018068813b) (w 0x119c263846507d2 0x1fdc47087f9125e 0x12432c88030e9a 0x14cc2238095000e)) (q (w 0xeec6654003800e 0x65c0958c090906 0x1e5c06e80ef1386 0x1d843ae8cdd0e72) (w 0x13dc10d4069888e 0x1d342a1829b00d2 0x1fb425f87f711c2 0x1a632c88030ffe))) (q (q (w 0x316a04ecd05110d 0x27c05ec53d0a86 0x1ffc3f6809f8536 0x1fe4497806908c6) (w 0xafa034c4470cb2 0x56e44488790ce6 0x91c0ad82e719fd 0x1514293809d00d2)) (q (w 0xc0248007012a 0x2c7a001c0070a66 0x7fa034c6450c0a 0xa6c30d409d8bd6) (w 0x11401d830c82b7 0x1d6c39b84110906 0x407a870f0e22 0x65a002c8e1000a))))) (q (q (q (q (w 0x283439a876703e6 0x1242238cd9152e 0x24bc401874d0432 0x1fdc47087f911c6) (w 0xccc32c87ff0fda 0x86400380bd07d6 0x118c07780dd11c6 0x19643fc892f09f2)) (q (w 0x14ec0514045888e 0x2c1a051c2190092 0x7e41c240bd89d6 0x1fb404f800681bb) (w 0x1fe449784630ffe 0x111c10c80a30cb2 0x87c2d68770813f 0x1a0456681f30c52))) (q (q (w 0x1cd40ba832d067a 0x120c2088d0d0ec2 0x111c6038c450176 0x1d343c4853b0092) (w 0x19643fb88e11006 0x86400384bf0146 0x13d40028cf309ea 0x1c223809f097e)) (q (w 0x200c3a6853b0092 0x28c10c86590fee 0x150c4ee4005808a 0x13d400384c708ce) (w 0x24bc223800508ca 0x1e10c86590ff2 0x24bc0028cb308cd 0x1964401874d0ff2)))) (q (q (q (w 0xc00384470146 0xe1436040038432 0x25441c40058c92 0x3ac4bf40078006) (w 0xbc41778006808b 0xce434540499116 0x1bc401f8482812b 0x73c06c8c9d0292)) (q (w 0x1884163409f888e 0xbac17480068147 0x3be2ed8b868177 0xb1c612823b0725) (w 0xca419a875681eb 0x2114075888082bb 0x65e051868682eb 0x7c20d5c0bb10f5))) (q (q (w 0x2f64163809b8136 0xce41f586870c42 0x118c00e81ab012a 0x1fe43b5892f11c6) (w 0x111c3298b071006 0x12645180490006 0x2f3c0e9c51507b9 0x2c7c4c586050c06)) (q (w 0x86e36586730c8a 0x281441b80f11075 0x98e1a9891c8443 0x2082134c6cb0a32) (w 0x9ae0d781db101a 0xe1c684826310a9 0x3c444e86cb1316 0x19242998b070356))))))) (q (q (q (q (q (q (w 0x12645280490a4e 0x27fa04fc0e9013d 0x1b2c131426f8362 0x1b2c33986c1070e) (w 0x2f3a138c64904c7 0x33b2144c6c1070e 0x6ac15e884502ea 0x21bc17e804909d6)) (q (w 0xa6602484eb0006 0xed41dd8bc91175 0x111c5e5812b0906 0xace00184eb10de) (w 0xac400f80190ecd 0x6623382c9059e 0x111c68683d50566 0x1dac19c84f5097e))) (q (q (w 0x23843fc892f1006 0xa6444886530fee 0x150c0d5804909d6 0x12fc2a18cdc8533) (w 0x24bc223846707d2 0x2d0a159c6590ff2 0x1c6c15982c1824a 0x21140ba86591006)) (q (w 0x6ac15e80490a66 0xbd443742998532 0xa6429982b38006 0x8ec1b789528533) (w 0xb3c3cd87dd055e 0x194c401876b169a 0xb160d9833701e2 0x1b94121873103e1)))) (q (q (q (w 0xb3c310801f0d0a 0x49c0908aab0fb6 0x33b217ec00301d6 0x211a183c1ab01d6) (w 0x120c1da83bb1792 0x12fc22380a50256 0x19643fb88e1000e 0x343419c801909ea)) (q (w 0x12425f844709ea 0x24bc401876b0a86 0xc1c49a86590ff2 0x212a00cc1ab000e) (w 0x20dc324801904c6 0x12426d8527060e 0x6b441e40198532 0x49413742639096))) (q (q (w 0x9bc162826284df 0x3c427c84f70a86 0x12425f85270032 0xbbc44540198356) (w 0xc1e001893284c7 0x2e2c1ee40198032 0xeec5e4889e8613 0x2940958483076a)) (q (w 0x238427a8869088e 0xc25f86590fee 0x29462f8466814b 0x111c27a83390a86) (w 0x24bc401876b097e 0x6ac00c86590ff2 0x9c445140a58092 0xa6426d8527014a))))) (q (q (q (q (w 0xb12052c8550092 0x6b4433412b8a86 0x4ac00c427190ea 0x12425f80a509ee) (w 0x2b7a00cc8a50356 0x132c41e40498f9e 0x12464d8172814b 0x33c40524049817a)) (q (w 0x26d2024c049017b 0x12432988011272 0x12427580bc8093 0x32743bb8466817b) (w 0x20ea04fc447013e 0x110a095c00705d2 0x27e04f856b0816 0x24e423f812b039e))) (q (q (w 0x200438d892f11c2 0x28cc40187f90fee 0x111c02480bd0ca6 0x98c00340498032) (w 0x73c04f8044817b 0x238449c847f107e 0x1fdc400871b125e 0x196c51988030ff2)) (q (w 0x642238049017a 0xe3a04fc3070093 0xf8437140bd803e 0x159423180b9003a) (w 0x24e43fc892f160e 0x238423f80471002 0x28cc22386530fee 0x5ce1b08a288257)))) (q (q (q (w 0x1240d1c0030345 0x99c2fc85b28093 0xabc19a895302c2 0x7c165877d059e) (w 0x313c3918bcb08ce 0x338c2058a090ece 0x1cac0e087b30252 0x1fe449788030ed6)) (q (w 0x11c40089390fc2 0x194c3fb88e108fe 0x13a426e8a33088e 0x27c024812b09da) (w 0x49449a40498032 0x4ae092883c813f 0x1a6a131c1251075 0x49442242679392))) (q (q (w 0x42400742999466 0xc1e41b82c581f6 0x6451980bb04c5 0xce417e40bb8346) (w 0x1fe447188030ed6 0x6414c41a38cb2 0x12602482b30092 0xa6661283290ead)) (q (w 0x24da04fc09f1465 0x645198003024a 0x68e0d1883e8567 0xbf62a8854b13d1) (w 0x8e412c8d1704d5 0x9ae28c86cb11fa 0x9ac1c282fd1315 0x192428c86cb11fa)))))) (q (q (q (q (w 0x3cc110884b0ece 0xaf406980eb0172 0x11fc0d180470092 0x111c32c87f711c2) (w 0x2ec15980191466 0x8342d988468173 0x2c2417285f30402 0x18941568649070a)) (q (w 0x251a135c8fd0bd6 0x119426d82c9064e 0x212c365826b1096 0x1dac08e80070092) (w 0x1fdc0d187e11006 0x119426d80191466 0x1fe449784470172 0x33c405d82b30cb2))) (q (q (w 0x78441140078032 0xbd4434401983ae 0x1e00380030093 0x229205cc0bd059d) (w 0x2ee2a28007800e 0x8da05ec125107d 0x17f435241a3864a 0x2f244db872884d7)) (q (w 0x5d43fa42b38c9a 0x2a341c942fd857a 0xc362fe86168617 0x34343c78ca1077d) (w 0x11c4828ae90826 0xc3e22388e108fe 0x33d406f80f31389 0xc3c4fa846517a2)))) (q (q (w 0x11fc574804704da 0x24bc47188e1120a 0x194c51987f90fee 0x1c2238667146a) (w 0xa62187c0bb0356 0x3d41df83350c02 0x23a41b986210d52 0x1e5c3e1883d0722)) (q (w 0x1b9c37286ef05de 0x37c07880f3008e 0x2414233847f01d6 0x1e243b5892f11c2) (w 0x28cc40187f90fee 0x1c00184470ca6 0xbd418780bb0356 0xf58ab6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,1153061709118423212),(3,567520080482197589),(12,1013398437112283152),(13,85766202359836),(16,544758906216522944908151144581),(21,98967322140813),(32,14093884482797450002485),(34,36573843380487764587225113),(36,1253416),(42,13825794191),(52,9408979015306290380975),(60,92369178460297),(61,105564995911824),(63,6247616059698094550004262144221204),(68,544759511306622050728527675525),(73,9335070436322008604836),(74,14020088505352482988085),(77,2804215871770080878596),(78,9335119953376042066052),(79,418469676924184380706386518080),(81,1387176309222187044),(82,5608377720134768689176),(92,56498437013491441516640049734204145670),(93,544992735892529237),(94,10201260055),(97,1121523314164293729),(100,1441240395807162416),(110,140200551817381),(112,10330320812410021150725),(119,127006747730084),(122,557124099258880333119325118532),(138,954862087519273109),(141,1148557009912176828),(149,864774697177841687),(157,117657945956485),(173,13577290084189959888937),(174,1819489987679658030),(175,136904701427878),(178,8080475631340185878675),(185,1139548159443574941),(186,8264952076524132671509),(187,138551418126388),(188,1657384043480211527),(192,102265387180181),(196,6383316631413488566420),(200,544759510679549845812714553484),(203,114859316620739711664037924),(208,1387176309222187028),(209,75564874335436931207626906),(210,554659403773521579766935830664),(213,544992735355641908),(214,140204712902849),(223,11363433064927097757716),(233,1139534415615705294),(259,2140029502325107515398),(261,1040433780048076967),(269,9408979015306290381018),(272,810733705034899477),(275,62870046267194771252543621),(277,8707881124070914588813),(278,7261375016351812373411957227986948),(279,220455974060076),(291,1157564200911634496),(294,9445872497403912134830),(300,8744747577974843482260),(305,810731501649297431),(307,9445872513898734067886),(308,1148557008301310109),(309,1720444884831682607),(311,4464580488029660192788),(312,9408839369076446330920),(313,105015844151461),(316,562996686222671901),(317,1153058409375523029),(324,77380661434362020241326300),(326,175926222905361),(329,1157565308946088000),(340,15034097808),(341,14021056788617746849869),(345,139653480300713),(347,7748447747163028619411),(351,1153061709118423233),(352,1261055727976554521),(354,99516339626118),(382,4543636121563760329069916718661685),(387,6678405983748827086872),(388,77077323026173159754268826),(389,945882908765622169971961856047),(390,13577375654783513657391),(391,563016480854827093),(394,130870721258093759498174490),(400,1108009767241474203),(401,1711436586065240109),(419,342311506039349254),(425,139100905914525),(434,9298023808193998979227),(445,12953575596),(446,140200686117036),(447,77077544414117043620905126),(449,1720444882952806462),(450,17114325164),(455,102761830983042176242466820),(459,38387195193892566200614944),(481,8302007728900203028615),(490,224306412503116),(524,99516876472454),(526,9445746396616225054880),(542,19647332235247982129479712),(544,7564052382712339865754),(557,96718677692073663508422681),(581,1720444882952634419),(586,999917878962077846),(589,11363464594523139842073),(638,29017651170518961356374044),(641,123709890928846),(643,123709890871453),(646,139103053660317),(658,999917878962200729),(661,1783495277937418316),(735,619042261483807790925434208406),(741,1071984270166769830),(767,38387490413869084560539692),(785,13208364209916567248966),(814,19932323944),(838,756695457309204614),(839,1441221704109490208),(854,1157563659545428159),(855,9482775003198496850098),(862,77380661420849021262217422),(865,1153061708313116862),(866,1720444885033214014),(872,1531277205727518788),(875,139652338819167),(881,342311506039324676),(883,216055242866692),(884,7084252354570109820981),(885,1044959372659425413),(886,213858904293420),(887,222652312633348),(888,224851335888900),(889,1126026915603955899),(890,38387896264764402096791593),(891,9445881522749001547966),(892,1121523314164293758),(893,1445714860993806384),(894,1130533811484336284),(897,3252489),(902,216057927548972),(907,1261096412188450836),(908,3514649),(909,3547417),(912,3318043),(914,3416349),(915,3547421),(917,3547423),(921,3219749),(922,3252517),(927,3252519),(930,2531625),(931,3449129),(932,67798376537047479086968325727190573079),(934,3547433),(937,309514329482519480019330605081),(938,126035017979635242799349786),(939,222105241501740),(940,224854020571180),(942,216060075294796),(944,222657145061452),(946,1126035161941188755),(947,218254266122244),(948,2039860),(949,3547445),(951,27381252195),(953,1148522370530853014),(955,10330487447245501399045),(956,3350845),(958,1387163114612752404),(964,3547457),(967,3252551),(972,3318087),(973,4464580475937112850464),(977,10330415389651463372805),(978,4686017987456105054240),(979,1134992872366907445),(980,762589200042650530362150666244),(981,762637562979131893020652642354),(986,3579051193653321211912),(987,4612100396326377136148),(988,11843372695856515293204),(990,1265544484197122068),(991,29319919505397767626555414),(992,762589200042650530363560067078),(996,1044962122311188646),(997,1855536379099480096),(998,1261055728781828104),(1000,3023201),(1001,4612100396326712680473),(1002,609136625549358436971187585158),(1004,9445872513899875238061),(1005,4464580473187864035348),(1006,4464580475937247166496),(1007,572023677492043805),(1008,3383655),(1010,200665972908036),(1012,36573843258872980180303901),(1014,3481969),(1015,3449113),(1017,77077323035185857238147232),(1021,563017031751532604),(1022,1445673074249875476),(1026,4686017987456105152544),(1027,117108257235078),(1029,1035926878865449012),(1031,19647258394216945212899348),(1032,810733703222796349),(1036,990910679572783237),(1037,544971293066657824),(1038,972895731307806868),(1039,572025878662881333),(1128,1720444885033271358),(1129,1540282755446382614),(1130,77380587498746592842129556),(1131,11806479192864883712025),(1132,108313439240333),(1133,1540284404713701401),(1134,11363577188362718978073),(1135,9408812373322977894598),(1136,3383639),(1137,3416445),(1138,37782916796576829731733536),(1139,7564052382712138514580),(1140,1720444884831887425),(1141,1720444884832018494),(1142,1153061708313116883),(1143,66498963579883003948712076),(1144,3468379745758583398420),(1145,1265563178176757782),(1146,1540282755446104086),(1147,959353042293014660),(1148,562997787881807901),(1149,77380587570808037050065044),(1150,1153061709319864540),(1151,124825649627337670324174870),(1152,9408839395470833500310),(1153,1720444884832018526),(1154,3383679),(1155,1148557009912430812),(1156,119305065365528),(1157,136903761535072),(1158,119305065463832),(1159,25703686248),(1160,572023678968537113),(1161,1148557007965921468),(1162,8302025742199402438809),(1163,13909259409475521249300),(1164,3121473),(1165,37782326446705681365180436),(1166,1153061709319733436),(1167,1148557007965921461),(1168,29319919527919614859411478),(1169,38387896273767753061204000),(1170,119307280056404),(1171,9408979025203304399064),(1172,3121461),(1173,13577348634285194215472),(1174,119307280056406),(1175,3416405),(1176,29319919527918515347783700),(1179,4295295000),(1180,3514721),(1181,29319919527907518755242016),(1182,1391648023146627120),(1183,3449173),(1184,115465033918161135642271766),(1185,1153061709319864508),(1186,3137857),(1187,1148557008301686972),(1188,9334908288592877338778),(1189,160950945671151468505186172948),(1190,117108257234996),(1191,9298023809294114586780),(1192,2891897),(1193,3320765255823988736044),(1194,117110136283270),(1195,9445872513898734166197),(1196,3088693),(1197,1013430876867567764),(1198,9445872513899069612189),(1199,31131979875570177766735876),(1200,1441256888481480736),(1201,9335025395928627650708),(1202,85772174950428),(1203,9076843046387410083975),(1204,3416373),(1205,74357239914028594649227462),(1206,1535760461839237140),(1207,25692699239112873404039188),(1208,1724914395571945504),(1209,1391648023012311072),(1210,3514709),(1211,3449209),(1212,3136320334185749331972),(1213,21542936680),(1214,4464580475937247068192),(1216,15384967400829514850324),(1217,544983389372448788),(1218,68010047053911997807755400),(1219,1720444883154198590),(1220,1139534415481462938),(1221,9445881522749001416894),(1222,9224371956933029240979),(1223,1387176308752285716),(1224,38388006922689403593031712),(1225,10268893316),(1226,118761685827731),(1227,14429642884),(1228,4612231011163079073852),(1229,1044959373397991630),(1230,119861063303365),(1231,1148555359034204353),(1232,8117549295912521187534),(1233,4612235510912603635741),(1234,138554371514540),(1235,1387154318989631508),(1236,1126035161941164199),(1237,1441187618913329184),(1238,544988887064920134),(1239,83023128215684),(1240,83572547723273),(1241,1139529467276443853),(1242,1585320401457348673),(1243,139654017376430),(1244,4686035992509906690070),(1245,1441221704109391904),(1246,4686017987458252677168),(1247,66497856833789775383339156),(1248,9445881522749001547998),(1251,1135034664614461636),(1252,139100905971886),(1253,959382182504931349),(1254,4464580493531446640672),(1255,37783433305411993916112928),(1256,9298203972522273767557),(1257,1878069772278399036),(1258,12618144956902162448454),(1259,1585336894332993561),(1260,1139538264241840292),(1261,6937173413731375992848760355668055),(1263,130857454854319),(1264,9335160511064878760114),(1266,13208422760010325221446),(1267,8597155632980245651604),(1268,139104127500494),(1269,1711437685778513980),(1270,106115355779217),(1271,29319919527907518889558048),(1272,972894630654935133),(1273,19647332235247982129446932),(1274,4686036011203080978492),(1275,140204578291884),(1276,37783433354935644281241632),(1277,1860039978257006617),(1278,11274821681),(1279,4464580457792821968916),(1280,1711436586065338413),(1281,1585320401456857105),(1282,810733700538114069),(1283,1148557008368713906),(1284,224306882363473),(1285,2039872),(1287,217707194990636),(1288,130306356584580),(1289,15503515688),(1290,217709342736460),(1291,103915996954781),(1292,15385147560759206117436),(1293,141304224751742),(1294,851279296895164548),(1295,2531609),(1296,15384967400829044949012),(1297,11363577184513824161817),(1298,85767611424789),(1299,9664471121),(1301,1139538264241578148),(1302,27808430166941764950343700),(1303,4464580491881843671062),(1304,1261061223655587848),(1305,4464580491881843695638),(1306,4686036011203080994878),(1307,9076811516241478590614),(1308,9076843046387409870919),(1309,126451958226985),(1310,1035944471051493460),(1311,77380587521266241387331744),(1312,1017921279804940452),(1313,38387453479834795660148768),(1314,13577375654783514107952),(1315,864770297587703849),(1316,66497856797758229383905413),(1317,864788446912512165),(1318,9335065929974743187604),(1319,139101174472878),(1321,9445872513899606802629),(1322,1720444885033214017),(1323,544971293200875552),(1324,138548934615101),(1325,4612176960270029594628),(1326,4686035992508765700128),(1327,138004548583588),(1329,9261373529272213880982),(1330,1585320401323122720),(1331,4575283472122610548780),(1332,1531274456948449300),(1333,12987079838376621506589),(1334,12987079838376621940768),(1335,77380661434351023514378446),(1336,1585320401255964704),(1337,1261054627055607827),(1338,1148540514956067020),(1339,1153060607593251003),(1340,37479061866046405432672284),(1341,37478951172067865758367772),(1342,1720497661725851710),(1343,1153060607123431581),(1345,1585320401323008032),(1346,210015244501051),(1347,14647975849153043628057),(1348,1711436584052031547),(1349,9408965508355497582782),(1350,1720444884831576111),(1351,1720444882952527919),(1352,1148557009039663292),(1353,103366241058964),(1354,13208337187766832357414),(1356,1711436584052072507),(1357,13208337187768711176199),(1358,10330559509787811454981),(1359,886471457437845056170932953120),(1360,544953148775759880),(1361,4464580457792821968904),(1363,2515249074903823188992562502352900),(1364,5192923324204900820964112870932630),(1365,36573843348953219870400537),(1366,1720444882952659003),(1367,18858582120),(1368,990910129817288852),(1370,1153060609606778989),(1371,7748752081750438496603893685411872),(1372,108312969494662),(1373,1441220604597854240),(1374,9076838520244573429910),(1375,815249400095285269),(1376,5172638446277990141194655717916862),(1377,8117535783463230546077),(1379,1441187618108071968),(1380,1720444884026376251),(1381,179776191578188),(1382,1819489987478298665),(1383,9408947493957323702462),(1384,999917878962176132),(1385,885524789128048197636),(1386,19647332235236435579551764),(1387,9335115471767049961629),(1388,1824027674583752780),(1389,1121517267924459668),(1390,1148557009912430780),(1391,12987070831177568526368),(1392,15054128484548317233184),(1393,131407076245695),(1394,1144052860663341242),(1395,8523395679932774531204),(1396,1720444885033402462),(1397,66498484090639526938181777),(1398,4685968442362645839904),(1399,572017632325673008),(1400,139654017458350),(1401,1468220762757849127),(1402,7674638256168252850309),(1403,1585320400517718048),(1404,1148538315999994054),(1405,37783396443450693290033181),(1406,75264709141079201391853694),(1407,9408961004756541432034),(1408,14020088513050138124341),(1409,131407076188294),(1410,119859250946199),(1412,1153061709319880876),(1413,9335065929974743072916),(1414,40878426359450087458638480498427609236),(1415,609136020865042665328319053961),(1416,1540298698834763798),(1417,9076798002144061571225),(1418,1153060609606516909),(1419,9408979019154983493822),(1420,609136020532996765652402487430),(1421,1720444883556876350),(1422,33249297399069380650074144),(1423,9408979023553500029150),(1424,86321931657350),(1425,9187550532977523703905),(1426,136905037242564),(1427,9076770979996407218326),(1428,136904701427847),(1429,1657421977034260584),(1430,136905171460193),(1431,115465033918152339079438415),(1432,1148557009912316094),(1433,9445872506202488479932),(1434,972895731307823239),(1435,4612122917624860639254),(1436,846853755896435892686703214612),(1437,572025880273805374),(1438,1126036811544150194),(1439,990910679573217413),(1440,124808395808902),(1441,1261037034668236822),(1442,10330613559580208341014),(1443,136904700715105),(1444,544983389372465174),(1445,9445881514501254799550),(1446,11363577191111095369757),(1447,544953148775776276),(1448,8523368657784919343254),(1449,1067452079008948356),(1450,9445872506202152771741),(1451,9445872513898734166173),(1452,9335178530960543547549),(1453,140204712665261),(1454,9076770979996205965462),(1455,1121518367436087446),(1456,140754200355032),(1457,633901773859697305627943149716),(1458,972894631594926228),(1459,9408960992110882447510),(1460,1585320401457348633),(1461,11806208975237504303121),(1462,1441256888481480729),(1463,77379554490089513994952861),(1464,9076798002144061571207),(1465,1121518367436087431),(1466,9445854492353130815685),(1467,77380661420850670529659086),(1468,9335025395928627650713),(1469,77380587521264590978752660),(1470,9445872513898734117019),(1471,1130525566757953671),(1472,1441221704109490201),(1473,990910679572709523),(1474,16913375373),(1476,9335178524913699397813),(1477,9408852908469007302810),(1478,1153061706366836926),(1479,74357129233564152391417988),(1480,1153060608667254995),(1481,9445872495206566863053),(1482,138554371571901),(1483,9076798003793396162695),(1484,13577299091389214629929),(1485,9187469458837173674137),(1486,11806353092076257116189),(1487,1585320401323089952),(1488,609136020754362200886062203014),(1489,1107983376009314367),(1490,9076798003793396162710),(1491,4612231011163414708253),(1492,1148557008301646017),(1493,8560239617486827618436),(1494,1441187619047702569),(1495,792355980648338245876162461737),(1496,968378385436033174),(1497,9335065929974743187652),(1498,1148557009039925461),(1499,1144037465621381325),(1500,1787985130246430726),(1502,8301958157414907936913),(1503,139654017433777),(1504,5132063715993626837453504102244504),(1505,9445854497302006997205),(1506,8707908162161353261224),(1507,886453928013460644046087454726),(1508,15503769769),(1510,959366236768223379),(1511,9445872513898734149806),(1513,544987237797503001),(1514,1013431976379072665),(1515,1017926228882333860),(1517,16040902799),(1518,1468229559052197894),(1519,1148541614467629209),(1520,1441187619047702557),(1521,10330361346455935025169),(1522,1139538264241643693),(1523,7464798320405253631381003559247889),(1524,1153061705090981983),(1525,1585320401323089945),(1526,25233924137),(1527,1585320400853245984),(1529,1475820599486753849348),(1530,1139534415213011092),(1532,1153060606586691772),(1533,1540278906014343187),(1534,1324083581899038729),(1535,12617996332616565071891),(1536,954862087519248519),(1537,255042852133805447216663412740),(1541,9335178530961348853917),(1542,9408852905719624155286),(1543,1657381842846081063),(1544,1139534415213011140),(1545,67103352950413652806238343),(1546,1720444884026613847),(1547,14094852773213029195801),(1548,1540281106178916377),(1549,3763487110841554223108),(1550,1013429776953213073),(1551,123709689569425),(1552,1153060609606779053),(1553,1585320401457225760),(1554,762589200042668544762002423814),(1555,191870819483724),(1556,307037240588872628475169177628),(1557,1445688469291941924),(1558,1639378441399410732),(1559,14093884489946423287870),(1561,136905774579814),(1562,140204712665279),(1563,122060287959187),(1564,7822122094977765023765),(1565,29017651143494064922656795),(1566,67103352950438941372235908),(1567,477901076598062975933941399685),(1568,864795044384989340),(1569,1787942797505085444),(1571,1783478785128718412),(1572,9408965512754617893036),(1573,1540300897388216345),(1574,15973802153),(1575,3763541157889266212870),(1576,1720444885033345086),(1577,1261021641035620360),(1578,4464580466589988847624),(1579,10330559516384411435016),(1580,4686017987458655510553),(1582,37782953658532082909397038),(1584,9445881521099197178046),(1585,1071984270166507591),(1586,1441221704109490224),(1587,4686017987456105054233),(1588,77379554490085665703985309),(1589,9187491977934352736390),(1590,9335065929974877429893),(1591,33551012259561783922475052),(1592,1842007985816510510),(1593,572013784034975792),(1594,4612122914324849532953),(1595,309512213530320782689804173358),(1597,1107983376008601623),(1598,103375702624076647056482324),(1599,11806353092076257017881),(1601,33551491928951996283306028),(1602,96716463884617087231197205),(1603,1711437685778645052),(1604,27203708975713964821717038),(1605,162179173105668),(1607,38388006922689403593130032),(1608,810742502202318997),(1610,1720444884026400827),(1611,693273625967052098185692708889),(1612,3579073718800229974060),(1614,1842020078028251140),(1615,1711436585125765173),(1616,1720444885033345118),(1617,15054128484548451450912),(1618,14094852773212559433753),(1619,5192910944804581875748044407046296),(1621,13909408048608015351885),(1622,1819524072808636460),(1623,945894393560854487196821405758),(1626,1139540463197888669),(1627,4464580475937247166512),(1628,13208422760010325221414),(1629,115465624213968196417077286),(1630,33551012273072582468943916),(1631,13577272056596035665965),(1632,38388007003775639711555644),(1633,1441187619047473169),(1635,10330568516986596392967),(1639,4464580475937246879761),(1642,4464580488032076111892),(1643,9408979023552627589310),(1645,15237452008780970213426),(1646,37480242601799905253621788),(1652,89464347790445215033270289),(1655,945862663279975253389777682526),(1659,1148541615004565708),(1662,12986944724889437265985),(1664,9076843046387410583687),(1665,10920940892388331790341),(1668,139103052759068),(1669,11363487112520941248532),(1671,1148515773058433174),(1673,63473212971787544124152450113423786012),(1675,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611708,get4 s2611708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc02386f10e91 0x24e4233847f01be 0x200449788e1120a 0x194c51987f90fee) (w 0x2ec0d58007088e 0xa6407a82fc8533 0x3d60d5844705ea 0xfa43ef83731a25)) (q (w 0x1b6444542998ab6 0x7c1c682ce85fb 0x4841a3838f0296 0x11c1f48461088e) (w 0x6ac14c80068623 0x1fdc470847f120a 0xa6605d84470ca6 0xbbc05d812b1465))) (q (q (w 0x2ec14c809e8257 0x27e17a80f5061e 0xa6665685ff0d51 0x1d8414c83350081) (w 0x1061db83e919ba 0xfa442283111a25 0x10467e8c4e8533 0x2ab43ef829909ba)) (q (w 0x111c23f804707d2 0x1c6c187812b11a6 0x1fe449788030ed6 0x23844008939120a) (w 0xbd40d586530fee 0x1c05d80f5013e 0x1c022883e800f 0x21a417a84470356)))) (q (q (q (w 0x26dc2e340038006 0x1f4430c40078b92 0x11609289b88083 0x247204fc3e919b9) (w 0x7d451540bb8d92 0x4ae365894281eb 0x27920d5c1bb1241 0x1b2c37b42998bea)) (q (w 0x16944d285a2861f 0x168c0188a108623 0xedc3df43138b4a 0x3172199c52f0862) (w 0x14cc0d543478bc6 0x186c20786168357 0xe361ad82d686f3 0xe3e31e86cf0cc5))) (q (q (w 0xd4a1c8c3b3138d 0x191458f43ab84fe 0x14140e943bf8c06 0xc2e1b8830a83a7) (w 0xc321e7c1b90289 0x17cc2e543d1851e 0x232402288ca87a7 0xf8647a82c8808b)) (q (w 0x26d200fc01f1301 0x287c0a243eb8a66 0x13d4271895287db 0x103e15d800e87e3) (w 0x23d220ac7671a2d 0xeec60144438a4e 0xf4e1da83d288c3 0x7c2261c1d11985))))) (q (q (q (q (w 0x131e16482cb066a 0x27e233809f08c9 0x23c2264c3731635 0x2e44c044cb8a8a) (w 0x29e205cc969125e 0xf3a274c3050482 0xd4c34d43cf824a 0x1a42828bce89ff)) (q (w 0x1a6339898b0436 0x20fa10dcc350d81 0x10a44c542ff85fe 0x222a29dc6730d7e) (w 0x305423042ff85fe 0x6fc3e0456193aa 0x159e3b582ce8acb 0x16922caca0b1141))) (q (q (w 0x21a204ec5a1013a 0xbc441f45ab8bae 0x293c3028b168b5b 0x18142e345b7986a) (w 0x17fe2eb88648b97 0x32ea300c35510f5 0x250a314c7e1120a 0x175c00146718bd2)) (q (w 0x1b8c38d87768d03 0x48432b89831006 0x15145e94689824e 0x19fc13888768d2b) (w 0x1a545e985270d02 0x9c617785ad0b2a 0x159234ac6cd1149 0x82c2e546e584ba)))) (q (q (q (w 0x222a105c645046e 0x122c165427184e2 0x1c164a2848a8b97 0x1c1e5e282490b45) (w 0x2c22384c2f90969 0x182c37b470b8c0a 0x2bc13a82a68e1f 0xbe441f4711816e)) (q (w 0xb242218b308e3b 0x1a6c6108327070a 0x28b44b488e109b6 0x4940dc87150e26) (w 0x111c4528673079e 0x110e50d871d04e2 0x14862f485210d2d 0x1632391c0eb0e39))) (q (q (w 0x110a394c41d19ee 0x18c45e244438e46 0x10c4533472d8d2e 0x1c7426582708e5f) (w 0x328a221c7230886 0xf9453344cb8eb2 0x1cde03181488e47 0x164a221c44310f5)) (q (w 0x1c3a258c4b103ae 0xc5c1b1470f8a76 0x1cee29d8cf68e73 0x2e6239ec29b15dd) (w 0x307c57a47418e46 0x1d261b986a88e87 0x277a3a7c28f02b9 0x2ee468b47518c0a)))))) (q (q (q (q (q (w 0x17dc641475b86de 0x1db60f582c68ebf 0x27ca3b8c93d059d 0x134c0b747058e0a) (w 0x33c26a845c8eeb 0x25a424582c8819f 0xe4c3bf8781120a 0x1bcc067832489ab)) (q (w 0x128c29247778572 0x1dee24f8c6c8a4b 0x29123c5c44d1831 0x1924624478d8ba2) (w 0x1e4e27c891a8f23 0x1a2137c0e304dd 0x103459740698c8a 0x1e760ef8c3e8f2b))) (q (q (w 0x6aa034c6cb00d1 0xbb422141ab824a 0x110e092880e85db 0xb923cfc5450991) (w 0x22823d0c62b0c6a 0x91430b42ed85da 0x1ece0e281448f63 0x1e0448289690b95)) (q (w 0x1c141ca45cb8efe 0x1efe51c86a88e0b 0x2bfa3e1c07102b1 0x1f162cb85d90c06) (w 0x290a3e3ca25107d 0x32e447547cf8bfa 0x1f7e31e89268fa3 0x1fd614b828f0eb1)))) (q (q (q (w 0xa404c3f30765 0x11fa406c2ed0b56 0x1efe1b985450f7e 0x8da1f5c4db07d5) (w 0x1a6a410c9c914ee 0xae410548898c62 0xace13f82b2919f 0xed417684471359)) (q (w 0x1a22469c80d1792 0x1c6c4238b39039e 0xfa43fb88e11006 0x195c3fc892f08ca) (w 0x234c2e88983088e 0x1a2617682710006 0x1c6c3448c7d1089 0x23843fc892f1006))) (q (q (w 0x1a2617686570fee 0x234c44180eb108d 0xc34481750ba2 0xbd4406417585da) (w 0x234e2e8889e8d13 0xb920bac68902e9 0xc9c15689470566 0x3bc0f482cf0596)) (q (w 0x260c23283a909b6 0x8343268c4d088e 0x2f241da8b49023a 0x24bc401876b101a) (w 0xace17686570ff2 0x3ac03487bf1099 0x5d400185cf0566 0x149c482864d0b2e))))) (q (q (q (q (w 0x195c3fb88e108fe 0x2f241da82710d12 0x98c1768447101a 0x2f2434483b51692) (w 0xf3a034c80d05da 0x5d632b88030e36 0xbb4001806911a5 0x1a4174880c80d3)) (q (w 0x22645e1889c80d3 0x23cc0a242639142 0xace2e58c7e84e3 0xac409083ed0595) (w 0x5744b98d0a85db 0xacc3778371195a 0x18c29881cf05da 0x1f3c3ab42b380ca))) (q (q (w 0x48413842ed995a 0xca426a4271889e 0x7ac3778cad05da 0xa6c03180650566) (w 0x9c60e7853104e2 0x1d845ee84c108fd 0x147c42a42b38f32 0x1b545e142ed8d36)) (q (w 0x227436a826287db 0x82601e820884c7 0x132a2e5c6750d2d 0x24143eb8d0b182a) (w 0x1c54389871b12d2 0x290c0a5836d06e2 0xa6c0e7853104e2 0xc9c19b82ec84e3)))) (q (q (q (w 0x229433986c90886 0x17cc14d889904e2 0x98c03481cf165a 0x22842ec863f00d2) (w 0x142428d83dc84e3 0x21ec138886885db 0x1042b54271907e 0x3f422a89628083)) (q (w 0x132e1c0853a8887 0x2d52138c2711415 0x16dc48946898a3e 0x9c613888a08f7f) (w 0xec4375802f08f5 0xe9c150824c8f9f 0xa86557814a849b 0x1f6633987d911f9))) (q (q (w 0x275422686f11411 0x14c42b584311836 0x23ae0928b4e901b 0x9c2372c6e5149d) (w 0x2b32478c1bb11d6 0x2adc2b548f38652 0xe0c2098c6e9227 0x12042428941089a)) (q (w 0x246e2988aad1846 0x33ba48ec211046d 0x20da490c5e10c22 0x23c441f4927836a) (w 0xe543a7839891e3 0x64a499ccad0e9f 0x306a49ac0810216 0xac447a84830822))))))) (q (q (q (q (q (q (w 0xf3c44544118c4e 0x9c432b88030e36 0x25ce0348898927b 0x25fe2f483ad0b4d) (w 0x932478c8f11139 0xdea4c1c6d90a22 0x2ccc4d889830bd6 0x19420882c9064e)) (q (w 0x1b642d48125028e 0x932208c87b198e 0x12041ac838306d2 0x6c42a28825109e) (w 0x21dc0928145036e 0x1dac38d84110f7e 0x1fdc48288e11006 0x1c5c36c85110cae))) (q (q (w 0x200c38d897311e2 0x9c649e82710cae 0xe0e47485451621 0x1f52138c271107d) (w 0x1c12208c20d0c9a 0xbdc450470586e6 0x31ec1ca471784e2 0x32b23d9c1c50f66)) (q (w 0x5d438b47d5852e 0x22440dd88ea91d3 0x215a474c71711d2 0x1c2a475c5110a32) (w 0x144436582690fb2 0x17cc631848484d3 0x9a444b8c170a8a 0x241409282c110a6)))) (q (q (q (w 0x200c3fb871b11c2 0x5d444688790cae 0x9c4106871700d2 0x1f541cd417591d2) (w 0xd043ab420d872a 0x176c0ba4341865e 0x5d613882ef04e2 0x24cc106822902b9)) (q (w 0x5d441f420d8dde 0xe1415c82e482eb 0x1c5e15782c884e3 0xcd4167823b0735) (w 0x13fe28f84fe8fab 0x163c0c98c1d0119 0x23a62888b330bd6 0x39c0a180630419))) (q (q (w 0x73c3ee414381ae 0x2284488888a841b 0x104c01f8c1a91e3 0x39c0a084851282) (w 0x17120a0c53101ae 0x166447484230852 0x12e40ee899d0762 0x19d423c896317f2)) (q (w 0x1a2434d88890c66 0x11f442a83590a3e 0x5d407180d30c9a 0x4fc406441391e2) (w 0x238406b80e7024e 0x195c40089390fee 0x10720a0c1411462 0x134c20283dd096e))))) (q (q (q (q (w 0x32d45e0818d0326 0x215c1ac88eb03ba 0x200c38d814089a7 0x195c3fb890511c2) (w 0x11f420984d31152 0x38c06985a900d2 0x932209c8f102ea 0x64c12c88d906f6)) (q (w 0x77425c480d86b2 0x18cc23c8963101a 0xd6428f86890d36 0x11f420988ad10be) (w 0x5d407180d300d2 0x1b6444e441391e2 0x24140a088f10826 0x200c3fb871b11c2))) (q (q (w 0x22840ba85a90cae 0x104e09387368283 0xbdc0a0c14110f5 0x1cde64282248d13) (w 0x194403485d904c5 0x2502406c1410c7e 0x24144708531168e 0x50c43448d9824a)) (q (w 0x1c4c3bf81cf0292 0x5d409288d91116 0xbcc40686890282 0xdb456641418282) (w 0x21ea0a1c39b072a 0x1a2645281418282 0x1c2c27f426984d2 0x13fe339851f0fb2)))) (q (q (q (w 0xa7c146815d1035 0x200c3c486ef17e6 0xcd468b470b8cae 0x2154134889c901b) (w 0x329a134c17501c6 0x1214415852703b6 0x18623e803f00c2 0xa6c40d880d14ad)) (q (w 0x1f3403087670e16 0x200c38d81250372 0x22b432b87f711c2 0x1b2c47584d3111a) (w 0x9a445788571152 0x504069806908fa 0x5d406b80e701c6 0x5062188c1a80c3))) (q (q (w 0x502134c6031339 0x236c0a4856b007e 0x1c6c2d481bb0a66 0x24e43fb88e11006) (w 0x39c09286571002 0x22840ba806101ae 0x1e243a6873680c3 0x38c27f88548283)) (q (w 0xf642ab44d38d92 0x134c34444ff87ae 0x21ec4b9806102ea 0x5d618c836280c3) (w 0x20fa269c44d0901 0x10bc0ad406180c2 0x56e34b85930bc2 0x854172836917c1)))))) (q (q (q (q (q (w 0xab400781310d13 0x200c3c4876b0592 0x228419b864d0cae 0x3e4082810310aa) (w 0x209207cc06101a6 0x1fa4082c29b053e 0xd4a34bc1af03c2 0x302c10a85cd0c0e)) (q (w 0x259c0288599133a 0x75c0ac800f0c9a 0x18dc3198b0b10aa 0x1c2e526845308aa) (w 0x1c2c013898510a9 0xe0c452470b9616 0xe0e48288e1023a 0x249432b87f70e16))) (q (q (w 0x228407c806100d2 0x1934344800e8e17 0x1e2419b84550c72 0x562344c6571006) (w 0x1a2401385ab0d2e 0x195c3fb838305ea 0x9e5268b0b00c2 0x22821c1c42d00b9)) (q (w 0x249407c870b004e 0x9e44e806100d2 0x3e61e283830b99 0x1841c1c2f11115) (w 0xb3a013c87b004e 0x9a344c2250e8a 0x132a013c06105f2 0x114c23946978c92)))) (q (q (q (w 0x1ef40a2470b8a12 0x25a447083e08e6f 0x2d0c1f0c7150e26 0x512389c12501c6) (w 0x1d1607183e187c2 0x27fc07181270ac9 0x1964401876b01c6 0xc960b583248acb)) (q (w 0x1c4a3dec4530c75 0x324423c47138a8a 0x4941f0480d8b4e 0x27a42a581ac904b) (w 0x2de40ba482b976a 0x251c2298b8b122a 0x10720bac4ad0a22 0x1ce246cc4ad03c6))) (q (q (w 0x107c5c688ed122a 0x12b420e858903ae 0xf142e648e98aa2 0x442109c6070426) (w 0x176c10548eb817e 0x23c63198bb28417 0x249614d89b10449 0x2d8a499c62b07d9)) (q (w 0x1c2a49ec4ab0a22 0x23c2385c67514a6 0x1444599869b0b32 0x27a45c88bb28b33) (w 0x24ca478c511133a 0x12ac288869b0b32 0x24ce2e9889e8b33 0x2c221dfc551077d))))) (q (q (q (q (w 0x2fac49349638be6 0x13c42b649278ad2 0xdc4143839889e3 0x260e0da886292cf) (w 0x24da4c5c1b510a5 0x82410f49a58582 0x26b60ef824c8413 0x27524dac4b908e9)) (q (w 0x254c159844d008e 0x8dc11c891b195a 0x17cc43889db0422 0x1a9c351890306d2) (w 0xf4431a86650cee 0x248455b869b1112 0x15a42b58c2309b6 0x1fb4400893911c2))) (q (q (w 0x1fdc4828aad0ffe 0x9b430b43d18cb6 0x1fb44b1861690e3 0x23f42f087d90ffe) (w 0x254a48dc5d70cb6 0x20fa181c3630606 0xc9c18182f10aca 0xa2c14a81710fb2)) (q (w 0x15ac2188c231236 0x200449c856909c2 0xc0e43d85d70cb6 0xd8e32483850a75) (w 0xc0c61484bd07ba 0x308c2b480690cfe 0x200449c856b0862 0x17a43ec85d70cb6)))) (q (q (q (w 0xd54445430391fa 0x21a429988a50606 0x200449c8b9e8607 0x136c2eb865b097b) (w 0x213a181c8690606 0xc0c4338359036a 0x18542b189268a77 0x1f6458482f10be6)) (q (w 0x14cc1ac88fd0bc2 0x1fb440089391116 0x158e2eb865b0ffe 0x158c44b83591305) (w 0xd5c1b182ec8ac7 0x246e12582a68acb 0x260c28f85651315 0x14ec18185630a3e))) (q (q (w 0x12f625e86568607 0x19cc34d869705d9 0x147c26d84bd1316 0x229418186730d36) (w 0xd644d2884e8607 0x219432b88030e36 0x2b4a25ec86706aa 0x87c07680db007a)) (q (w 0x7ac14a81bf044a 0x1d34535871312a6 0x2adc61188030ed6 0x241454288e10ad6) (w 0x24e450185d70fee 0x36e29886571002 0xc9c527825d10aa 0x202c60b40ed86b2)))))))) (q (q (q (q (q (q (q (w 0x241417880611076 0x17fc32d87f711c2 0x3b61aa84bd01da 0x6d40dd82f1106d) (w 0x199455a44bd86b2 0xc0c25e80ec8a77 0x26b441440ed9116 0x227c1738060897b)) (q (w 0x1a9c1b484bd0ac7 0x136c34d86651206 0x241449c85691406 0x175c32d87f71002) (w 0x3b4181853110d2 0x15960dd8838897b 0xda40e6824d105d 0x199448186a7108e))) (q (q (w 0x249a0e6c1af0d36 0x1840e684db0a3e 0xf72126c531120a 0x3fc087800f0426) (w 0x18cc33a8821136a 0x7342f585e90c56 0x11f434f869b1112 0x93448285310ca2)) (q (w 0x196c3fb88011272 0x3b417885650bae 0x249a0e6c4bd0606 0x93453f81cd09b6) (w 0x196c3fb88011272 0x14c417885650bae 0x222c25e80ed0606 0xa6c2eb879a81db)))) (q (q (q (w 0xc9c0768869039b 0x1a6a126c0ed0382 0x24e443b867307d6 0x15a2181c65b1002) (w 0x178426d861717d2 0x229433989430d36 0x200c3c4839906d2 0x1fb414d88011272)) (q (w 0xc0c0e0865b0ffe 0xc0e2d5824d01da 0x16ac0e0853107a1 0xa6c2eb89bc87a3) (w 0x3b4126830307a2 0x14ec3c640ed913a 0x1fb43fb89051206 0x177c396424d8ffe))) (q (q (w 0x19442d4878d0bc2 0xf464bd8c648607 0xfae14d81b30fd1 0x30a225ec43309e1) (w 0x309c28044f18f16 0x14ee0328c9c8a03 0x27fc0a48063154d 0x1940704565993a)) (q (w 0x1e8a2b2c56501c3 0x18c37845ff80ca 0x32744ff814901aa 0x71c25e83d501c2) (w 0x200c38d884d01ab 0x1a9e32d88011272 0x1a9c36680d51079 0x200449c88030e36))))) (q (q (q (q (w 0x238448940d58cb6 0x200449c87f7120a 0xcec148839a8d4f 0x340c122817c8e27) (w 0x1d5c14a807d0f1a 0x19bc094819f0ac2 0x240c4a082030c3e 0x1d342fa86291636)) (q (w 0x241447088030e4e 0x1d843ff87ed0fee 0x15a4270856b0862 0x1f632d88011272) (w 0x187c37a834101b5 0x12040238c4e81b7 0x36c43d417d88fe 0x241430f86a30c22))) (q (q (w 0x200449c856b0fee 0x1f40be82fb0cb6 0x222c36688a50ec2 0x15a42b584e10862) (w 0x200449c87f711c2 0xf5203ec5330cb6 0x1384218883f0aca 0x1c6c33f85690ad6)) (q (w 0x196c40089391006 0x14a406a40db80fa 0x1f406d85310a5e 0x35634a888a80fb) (w 0x19b448182f10ac5 0x1a8435386df1852 0x19fc2b4856b01aa 0x1fdc482865100d2)))) (q (q (q (w 0x1f432d88011272 0x14cc2ad80ed10d2 0x1f42998c2280fb 0x175c32d88011272) (w 0x6ec426407d90d2 0x3562ad80ed0d9a 0x17d458d81991281 0x6ec1738061108e)) (q (w 0x23841c1890501aa 0x1b5c03e865b0fee 0x156c076847d0d9a 0x36e0dd883c81ab) (w 0x16ac03e838301aa 0x14a4270856880fb 0x1d64533887081ab 0x10c41cc833b0656))) (q (q (w 0x1e2414d81cd1412 0x15ac3ff87ed1006 0x196c40089391846 0x200449c80d50cfe) (w 0x1f443485330cb6 0x16bc0f6821e81ab 0x21ec0ae82b30dde 0x9b4023812905d6)) (q (w 0x120423f85e10c2e 0xe64193844d16b2 0x215414d81cd1852 0x15ac611843110d2) (w 0x1e24034867f0ad2 0x1fdc47088030e9a 0xe2436f867301aa 0x24e42ad80ed0ca2)))))) (q (q (q (q (q (w 0x196c3ff87ed1002 0x20fa076c53300fa 0x308c2188c290f16 0x1a433f85690ad6) (w 0x200449c87f711c2 0x14cc06a80ed0cb6 0x1f62d5807d0382 0x15ac2b484e11411)) (q (w 0x3b62fa8c1481ab 0x1f72094c2f500f9 0x35c378417d866e 0x4a441f419f81ce) (w 0x113c0738bf28567 0x1c6c51789ff0292 0x12141dd86591006 0x49432c87f711c2))) (q (q (w 0x200449c856b086a 0xacc03e82190cb2 0x9bc278444d90f6 0x10c432c87f711c2) (w 0x15ac61180690cfe 0x196c40089390ad2 0x18422688830566 0x1f2094c5330252)) (q (w 0xacc0dd812905d2 0x30606081108253 0x182094c8d30251 0x1f409482e905ea) (w 0x20aa094c89d00fb 0x17842e542b38d2e 0x2e4c3f6861507ba 0x19542c987ff085e)))) (q (q (q (w 0x17d40f188d9095a 0x14442d588a5107e 0x3164452444d8566 0x11362d582b3089a) (w 0x5d6474817507b9 0x2ed44a387d90bd2 0x113444544f18a22 0x4a417e8129113e)) (q (w 0x56c19380c885fb 0x32614d8673128e 0x30542a082390e45 0x934181878d1732) (w 0x1fb406488a50bea 0x1fdc3ff8789120a 0xa6c25686551006 0x16ac33f8869107e))) (q (q (w 0x4f418040c98a22 0xe2409486510192 0x6bc1cb40c985fa 0x2674474841d114a) (w 0x2c2c229832706ba 0x41c256891516f6 0x22920adc3890a22 0x2ccc4a385e10f1a)) (q (w 0x1e243f6839b064e 0x196c0e288030ffe 0x215414d815b107e 0x16ac0648a7f10d2) (w 0x32617e81290a22 0x10dc1cd80a10449 0x299c3d682450486 0x2e641f287950eba))))) (q (q (q (q (w 0x24143f68c150f1a 0x1ffc3c4874d11c2 0xa6c32d88030fee 0x1b2c43488a50bea) (w 0x16ac03e867f0192 0x28644f82fd0252 0x20f2064c4270169 0x2f820adc2b309e2)) (q (w 0xbf642d824d866e 0x5f2181c9050f3d 0xeec242417d838a 0x113c5ff444d824e) (w 0x49c1dd88fe889f 0x251c36581748777 0x2ed42f585e90a22 0x192439d86c082eb))) (q (q (w 0x19cc5da86cb0bd2 0x13c65da85eb070a 0x4a427882f51099 0x86449b44f18142) (w 0xc0c3fb45418142 0x234c2a084f10caa 0x2294159888a8607 0x2414652807d048e)) (q (w 0x4a432c87f711c2 0xeea278c8d30606 0x39c14f8bf312c6 0x33543e6881b01ae) (w 0x200c38d87f70372 0xc9c36587d90cb6 0x13c410c8511128e 0x229405083030252)))) (q (q (q (w 0xc0e18184f11222 0xc0c1ddc2e910f5 0x28644f85d10142 0xe4a14ec29d19d1) (w 0x6e44d5430386e2 0x21540e289aa89e3 0x1a742cf82d68a83 0x4f4149815a8ac3)) (q (w 0x28403e8061004e 0xa4e1d885a682b7 0x3c1ee82131041 0x3fc08785e90bd6) (w 0x235434f862b0cea 0x222c36c83551712 0x1444050859702b6 0x5d4013415b8252))) (q (q (w 0x5d6050807d00c2 0x158400782131391 0x115422983b1133a 0x2c2c31786330c72) (w 0x165c2568107122a 0x7f414942138a22 0x16ac4bd85408527 0xd561af8869064e)) (q (w 0xd544a389111149 0xe240ba8213107e 0x4a428880a102b6 0x5d436682b282b7) (w 0x4a4050807d004e 0x10f2013c15b05d2 0x208a03ec3370392 0x182a050c1c903a2))))))) (q (q (q (q (q (q (w 0x127413e85c3084a 0x1b0436186330f42 0x1b2c5e741298c92 0x114424f849282b7) (w 0x205c3c48b8082eb 0x11920e8cb010672 0x3ac0a24213934e 0xba609a82e48567)) (q (w 0x5a21aac6cb14dd 0x6160638319030a 0xf6c21f435f8d36 0x341e5443d87b2) (w 0xc640c28169092a 0x78421f41858d36 0x16342c483d907b6 0xb8c2e341e18a0a))) (q (q (w 0x1586034889a8a83 0x614325835f1749 0x76c2b08989030b 0x19d41ec83db087e) (w 0xd7e282858d0b12 0x163433a83db0309 0x10fa0c2c9890a0a 0xf641ed818503b6)) (q (w 0x61628285890b1a 0x223a2b1c3371009 0x6022b2c88d004e 0x293443f84d906a2) (w 0x141433a802708a6 0x163433a869b1132 0x167e1af81850a0a 0x293459f80c109b1)))) (q (q (q (w 0x167c15e889908a6 0x19d40f0843d03b6 0xd7c282858d0b12 0x136418c81808183) (w 0x141433a8453149a 0x22bc14d83968303 0x17745bb88ab10d6 0x198c1cf888d16c2)) (q (w 0x1a6c193858d035e 0x60445388ad0c86 0xf6c0c280c10d36 0xd7c282858d0cea) (w 0x47c09186f08183 0xac405c418187aa 0x6dc41340b98c4e 0x16c17241858372))) (q (q (w 0x7865be816880b7 0x2af411b435f8cea 0xd5c34d439786f6 0x33424e83cb072e) (w 0xd7c00680c702ce 0x262428283db03ba 0x152422b86750c9e 0xe5c1e5435f8db2)) (q (w 0xf6c0068167019a 0x5a418c8aa8819b 0x1234610837b019a 0x262406086750c9e) (w 0x3362a485050db2 0x33424e813703c1 0x115c32789890cea 0x2d5c36c85490a0a))))) (q (q (q (q (w 0xd7c28286d90cea 0x21f4034887e819b 0x21ac2ea826e82cf 0x59c42088571156) (w 0x59e0308069004e 0x22620b4c54b057d 0xc9c37241e1804e 0x200c031876b0d36)) (q (w 0x21fc07186590542 0x22d42eb81b112ae 0x141417882f31086 0x1b64177886d0cea) (w 0x9be0668859019a 0x59a18cc2f31141 0x9bc18c82ef05e2 0x19d4066850512ae))) (q (q (w 0x19d42828b570db2 0x9c45040cd8db2 0x23c20b3c89905e6 0x127c3bd8ad10a9a) (w 0x1b64066889b08a2 0x22820b3c1671132 0x15840b3426f8cb2 0x168c1288bc486bf)) (q (w 0xdee033814684a3 0x32d42f480cd07b9 0x634014808c872f 0x106c24e8b05031e) (w 0xe5c2a6858f0872 0x17a42f586330cee 0xd6465a81dd0d36 0xd7c32780cd0db2)))) (q (q (q (w 0x6dc5a18822811b 0x1964401871b13fe 0xe5e24e811d107e 0xe7e327869b0c66) (w 0x10f62cb891d0b99 0x7a401a8bab072d 0x1dac4c082cf0752 0x177c32c88030ff2)) (q (w 0xd341ab808f087a 0x106c03c839f064e 0x163c2d58439083e 0xc64179864f0db2) (w 0x234110845f022a 0xf5c0b382ef05ce 0x21a2047c35f0a9a 0xd3615081159362))) (q (q (w 0x6bc0f285ab107e 0x2341108319011e 0x23e0b382ef05ce 0x200c1d4876b00fd) (w 0x1cb42e786591556 0x27a434f832706ae 0x1b640478221107e 0xb9c0468319019a)) (q (w 0xb9c43d816705de 0x236173887a80ff 0x6c40db89ed1045 0x88c10082e50572) (w 0x9aa047c2850542 0x21541a0835786ee 0x23c03186ef114a 0x112c3ed8327074e)))))) (q (q (q (q (q (w 0x7b423286270c3e 0x1fdc48b892f120a 0x23e32e86590ff2 0x4744ff81b110a9) (w 0x10e4064849c8683 0x17c1ce83dd0a9a 0x119422282a1069a 0x23c32c87f9125e)) (q (w 0x21a436c864f0682 0x2ea40668515011a 0x146411084db06be 0xc6417782e700fe) (w 0x6c4684408f82ce 0x23e03f855b011e 0x23c0d781e50699 0x146411085ab107e))) (q (q (w 0xc6417782e700fe 0x19c629407f82ce 0x25cc2b088a680cf 0x1fe178807e811f) (w 0xf72064c647163d 0x152406040cd8836 0x59e3158a628183 0x125424c84cf0ab1)) (q (w 0x168c0fa88ce8363 0x2ba41e9847e8633 0x52400981448683 0xe5e3d3888686bf) (w 0xe76323854f19ad 0x1a7c34e86730dbd 0xf4e1a1876c873f 0x18cc3328a7d092d)))) (q (q (q (w 0x18e45b2448d8c56 0xec00b8978892f 0x5140a5846908ca 0x1266086895a88d3) (w 0x116415d813701a1 0x1594001888e81a3 0x1d643f385e6899f 0x14562ec85a48a0b)) (q (w 0x6cc29984f313dd 0x167e19c83928ac3 0x22a22e5c29b191d 0x29d22efc069004e) (w 0x129c2c846118aaa 0x199c48786a48b23 0x3262a780c88c93 0x17c232ec33f0fb9))) (q (q (w 0x17a42d3466f875a 0x1a9e19c8bac8d2b 0x1962225c44b08c9 0xf2c24e46d78baa) (w 0x11964cc84648db3 0x1642372c90f15d1 0xef22c8c6d30a9e 0x2bcc2d846f59596)) (q (w 0x1b8435f47238b66 0x1cb6289847a8e4f 0x26da39dc54f146d 0x17640af85c7071e) (w 0xfcc05b476d8c7e 0xe6a3cac3b307fe 0x2f8a14fc29f0396 0xa6c63341cb8396))))) (q (q (q (q (w 0x126628984988f3f 0xf2c21283810d85 0x51a3d1c6d30a9e 0x138c343403d807a) (w 0x1eb65388ae08d0f 0x1bba3f4c0eb13fd 0x183206cc0d901d2 0x202e2e485c504fa)) (q (w 0x1c8a23bc4a108ed 0x26fa40bca150f1e 0x9245204821849e 0x1fee31087fa904f) (w 0x20ae1a280e30fb6 0x1fca396c4ad0e59 0x6e452e47f383c6 0x20ee30f8482905f))) (q (q (w 0xf0431d84d707b9 0x2e5454948678b2e 0x21ae2cb81fd0526 0x1bf616886fd0b4d) (w 0x21c65e684550641 0x3a3dec6790f79 0x3ac412488380da 0x222648c89aa904b)) (q (w 0x233e19f81c50d16 0x65e4b488e3032d 0x11d423d8b7511f5 0x2366277856c91ab) (w 0x1144019802f08ed 0x10942148494805f 0x192c1e0896a88ef 0x91411f881a91d3)))) (q (q (q (w 0x23fe2cb87c891f7 0x243e0718345059d 0xd960c583650325 0x1452489c5491749) (w 0x142c23a45158b2e 0x1cb6081872c8a17 0x245622a80ff08e9 0x247611e823b059d)) (q (w 0x24862cb8c3315f9 0x2daa0c4c18903fd 0x345c1cc41bd837a 0xaac4a8856c924f) (w 0x106c24a42ab89d6 0x153420e8589029a 0xf6428b8088829b 0x24de14080988113))) (q (q (w 0x240a1f8c5fb07e1 0x1d7429589438cda 0x205a295c7970f1e 0x4423aecbef153e) (w 0x13e446741118012 0x233e0dc89ba902f 0x1eb24a3c3c71669 0x2e5c1e547ad8eb2)) (q (w 0x10b449b495195f2 0x21fc001887c926f 0x2c4a4abc4a7095a 0x23b446f495b8c9e) (w 0x26aa4b1c41f0836 0x2414657496b8366 0x1d224b9c5f50fc2 0x191c26547498a72))))))))) (q (q (q (q (q (q (q (q (w 0x1b34323821a8997 0x132e36684ca8437 0x1d721aac54f06a9 0xf5c5db475d94da) (w 0x25ee1e38b5092f3 0x26124c1c5131031 0x42c47b49858206 0x2dcc4d78b5e91ef)) (q (w 0x266628783dc9313 0x4424d2c53916d1 0x193c5b84111801a 0x1af633c86bc934f) (w 0x101a4d6c3b11561 0xdbc63b49af8552 0x73c55d8c7f0736 0xa263398288936b))) (q (q (w 0x128459f898915b5 0x60c05a49b988a2 0x9fc30641838162 0x2c08080889377) (w 0x176c07a408983ae 0xffc1d940f58b2e 0x18841e9402d805a 0x238c401876b1402)) (q (w 0x70c1f043d38ff2 0x21ec42480e3068a 0x20c4464885f116a 0x8ae11584068387) (w 0x21621f0c115028d 0x20c643f884301c6 0x20fa4dec0e310f5 0x48c20a49bf895a)))) (q (q (q (w 0x47c6214415823e 0xdbc1b586ec9387 0xe144dd85c6938b 0x2756326877705be) (w 0xb924eec2e3056d 0x8444ef827f84fe 0xc5c4ea49e38c9a 0x19343e482e5084a)) (q (w 0x18cc11982b50b2e 0x32e065845908aa 0x1ddc1a882d10621 0x115431982330b2e) (w 0x32c2e3431788b2 0x165c326831705be 0x18ec4fb80068197 0x19342cb82b50196))) (q (q (w 0xc4218bc233046a 0x19dc18b89dd05aa 0x8cc065863b0642 0x32e15a85970c9a) (w 0x224c424881710e5 0xc4a188c8ad10be 0x168c12b82d701fe 0x165c108823703f2)) (q (w 0x26ea18bc0cb056a 0x314172863b0d6e 0x1f2421282b5017e 0x19342cb83170b8e) (w 0x168c12b82d68eef 0x4dc1e4481783f2 0x1ddc40b823713c6 0xc5c3e485c7084a))))) (q (q (q (q (w 0x165c326800d0196 0x26c43da40cb856a 0x210c45388591162 0x278c306431790da) (w 0x1f242e38059078a 0x165c15a864d042a 0xb5a3bbc0cb001e 0x4ec18989e31392)) (q (w 0xad42cb877703fa 0xd4411b413b85d6 0xebc40b82d70be2 0x7f42d285a30626) (w 0x171c4ef8215001e 0x32c15a85970c9a 0x33c4e481a28eef 0x281c3398605070a))) (q (q (w 0xad42cb8be50276 0x7f41d9413b8eee 0xf642f889c70b46 0x19344fb863b08ba) (w 0x4ec06582b50b2e 0x7e418988168347 0x1f223dac2b50b2e 0x1ddc2cb8215136e)) (q (w 0x1ed40d180cb001e 0x168c1d785f08347 0x165c0d181fd0b4a 0xf2209dc7b50276) (w 0x181c4f187c900b2 0xad42cb813b0422 0x1bac007413b8eee 0x8540d1c00f03fa)))) (q (q (q (w 0x4ec06585970b8e 0x11c42d247778c9a 0xe1431d81f9102e 0x278c17289b70d6e) (w 0x68c10a87c900b2 0x4ec06582b50b2e 0x68a09dc7770c9a 0x34020d1c5970196)) (q (w 0x17c2238c64d078e 0xebc16b85a306a2 0x165c00780311572 0x1ddc20c85a48eef) (w 0x172410887b5046e 0x68c06582b50c9a 0x1dde2cb813b08e2 0x115c31d86930be1))) (q (q (w 0xc4c1d782d707ba 0x3c0fe85a50b46 0x32c15a864d0f6a 0xf042cb84710346) (w 0x19f2065c13b0eee 0xc7c2f685e9070a 0xb54068413b87b2 0xc4e22b89e08347)) (q (w 0x7f41ee83af0d29 0x222c3cf88a48d27 0x281c450883f10d2 0x3c22c82e705d6) (w 0x165c32683130d26 0x176c2ec85cf056a 0x1a561e083c70196 0x72e0e58abf053d)))))) (q (q (q (q (q (w 0x72c3bbc2e71115 0x1c6c3a6829d03d2 0x21a432d88030f12 0x72e45082b5107e) (w 0x20a201ac1090069 0x176c2ec85cf0396 0x7e41c641cb8196 0x18ec0b1867d070a)) (q (w 0x116407d82b71762 0xad42cb864d026e 0x22446608896856f 0x6bc45087dd112a) (w 0xe140b788ef177a 0xe3604383d906d2 0x23bc05380ab0505 0x285c1a78401071a))) (q (q (w 0xb5c2d3832706b6 0x7f41d78109006a 0x72c04382b7001e 0x173c15a859705ce) (w 0x32c2de85b90bb2 0x232201ac3d9078e 0x274c42540a78622 0x6bc32d89ff0ff2)) (q (w 0xcfc18340ab8bc2 0x2ac0a2884b107a 0x20fa055c0d3035e 0x1c6c055871107c2) (w 0x8c053865b1006 0x17b41fb82d701a6 0x169c37e85e1170a 0x18ec0fe83af0cca)))) (q (q (q (w 0x47409b8491001e 0x165c32682e505ce 0x176c2ec85cf056a 0xd41e380cb0b7a) (w 0x6141a640ab8d2a 0x8c38881cb907e 0x253c16b42b781a6 0x123c2c481e7056e)) (q (w 0x1b6c22c8489001e 0x4ec05383850c76 0x2e142f6840107ee 0x165c32685e10b36) (w 0x176c2ec85cf056a 0x1a5401a83c70196 0xebc2d3413b8156 0xe6444542b783fa))) (q (q (w 0x228432d88030f12 0x96c2c78285035e 0x2b9c06884bb05a6 0xe141b482e102da) (w 0x169c016880907f6 0x19f41c286b903f2 0x116431d831f0d5a 0x193409d82b7001e)) (q (w 0x17642e782b50b2e 0xd41ec83c70196 0xd617380ab0d2a 0x222c42a87c70f65) (w 0x200c3c4871b107e 0x26ac44540ab8cb6 0x96e3c4813b90d2 0x22840d7865b1006))))) (q (q (q (q (w 0x2ac45042b78316 0x135c2668327056e 0xb4018863b05ae 0x7f41ee85a708ae) (w 0x173c15a85970c9a 0x32c2de85db0bb2 0xb601a82e70782 0x116443381a30b4d)) (q (w 0x1934016800f0766 0xd41e382b50b2e 0x222c52c8684805b 0x196c3fc88e31146) (w 0x29e31d80a70cca 0x2ae15a845901f6 0xf740848457014d 0x2e5416b80ab001e))) (q (q (w 0xb9c01685e10b36 0xad42cb864d006a 0x32c2ed85d90b9e 0x226434a83c1078e) (w 0xc44d402d85d6 0x29e2ec88a0806b 0xb406585cf006a 0x1b1443b402d9132)) (q (w 0x24141c9829b10ea 0x196c40187f70f12 0xda41c288a1004e 0x6744ed40358462) (w 0x1e2447083930736 0x228432d88030fee 0x16e42ec85cf0b2e 0x2ae15a80cb0b7a)))) (q (q (q (w 0xf242138283050a 0xad401a82e500b2 0x16e42ed85d90b9e 0x32c2de864d005a) (w 0x9540584035864e 0xc6c0558237020a 0x21ac00780770eca 0xf241eb84270836)) (q (w 0x165c17282d300b2 0xb9c48d8327056a 0x16f432682eb005a 0x32c01a89c90bb6) (w 0x67665b88a08157 0x20e442781c50cb9 0x67414d887310ea 0x285c4e480ab06d2))) (q (q (w 0x17642e78327006a 0xd606582eb0bb6 0x2ae06585db13f9 0x16040cec0910e21) (w 0x12e449284790a26 0x7a42ce81f90d1a 0x106c16b89e710d6 0xf244aa844507ae)) (q (w 0xad408e80590906 0x9c17383b50bb2 0x1fdc47088690e9a 0xbac2e7865b1006) (w 0x32c2ed802d006a 0xb5c06e867c8347 0xad41e4895507b6 0x15f405a40dd863e))))))) (q (q (q (q (q (q (w 0x9cc49284790972 0x7a42ce82d513ce 0x43452c42738b9e 0x14402b827305ae) (w 0x111431d831f01ba 0x1d3401385d90b2e 0x32dc016803510d2 0xb941b48399035e)) (q (w 0x1e2405582b50346 0xbac2e7865b1006 0x32c2ed864d0b7a 0x120c0cd847e806b) (w 0xb941b48399006a 0x1fdc3c488e10346 0x173c15a865b1006 0x193406585bd076a))) (q (q (w 0x29c06540358156 0x222c44d80350157 0x10041ee403585ce 0x3764d68293099a) (w 0xeb423c851d02d9 0x21c443384d70347 0x3740078137179a 0xf0422889550c76)) (q (w 0x19340168035078e 0x68a016c2b50b2e 0xe7a01ac4d708a2 0xd842f582e70a3e) (w 0x155421e867d02da 0x127c01a83dd0852 0x21c44ca849d09ae 0x32c2ec8137179a)))) (q (q (q (w 0xad4228863b005a 0x2e5201ac64d0b2e 0xa4c16b86910802 0x26ea06ec9ad03fa) (w 0x17345d884290d6a 0x193409c8215093a 0x37608780dc8347 0x37400780ff0069)) (q (w 0x1934228863b0346 0xd601682b50b2e 0x3760fc835d05ad 0x8dc21e821104fd) (w 0x68e01682b50c9a 0x7e416b835b02d9 0x2f3443884d70346 0x19343b280ff056a))) (q (q (w 0x200c13742738b2e 0x96e41f818504b6 0x20f4426829b07a1 0x2e6213fc8491072) (w 0x12e40ed8c69085e 0x2b9436d84d1122a 0x1fb418d83670cfa 0x25fc1ee42858ffe)) (q (w 0x21da188c675056f 0xa14436887514aa 0x225a142c7f7120a 0x2414142888f182e) (w 0xc4413787f711c2 0x8dc1bf860704fe 0xb417185cd0be6 0x9cc09682e704b6))))) (q (q (q (q (w 0x173c2ec85db006a 0x19343b2831b0196 0xc22137c2d10b2e 0x2bc420f81e70b06) (w 0x1bf405880ad075a 0x8c41ad824b04aa 0x31c3b2845504de 0x173449b800b00ee)) (q (w 0xb42cb864d05c6 0x4b4173825b001a 0x173c2ec85db04e6 0x15f40ce40c78196) (w 0x12e42c0850f0a26 0x16740fc89e708f2 0xad412d80c705ae 0x115401a85d90b9e))) (q (q (w 0x176c139812d00ee 0xb9c00580cb001a 0x4540a440c781fe 0x1c6c388883f030a) (w 0x144c2be88030122 0x12e432d85810a1e 0x7e44f380a708f2 0x31c19382d70b3a)) (q (w 0xd42ec85cf056a 0x4b403b811d08aa 0x32c00685db04e6 0x24607f82e70016) (w 0x1832063c67b06fd 0x9a207fc67d07b6 0x8542e680ff0cf2 0x95c37e8293001e)))) (q (q (q (w 0x8cc0fc82d706b6 0xad42cb864d0462 0x229208ac091005a 0x2414451889b14aa) (w 0xd42e7865b0fee 0xb406380cb1116 0x19342cb82b50c76 0xc6c20c82d6825b)) (q (w 0x4b42dd8215087a 0x24401680cb022a 0x19342cb82b50c76 0xf7428d8478822b) (w 0x10f411b8607133a 0x45433a867701ba 0x165c15a863b005a 0x45606580a70c9a))) (q (q (w 0x12e45828bbd04b5 0xd9c5ca851d08f6 0xb442d382b7064e 0x1a72096c453133a) (w 0x2444425419d8a36 0x79e1b98649116e 0x79c4478c171079 0x196c3fb890511c2)) (q (w 0xf74053819d04ab 0x4b416b859b114a 0x17cc302860705d6 0x193421e81a3046e) (w 0x17642e782b50b2e 0xd401680cb0bb6 0x45608a84530c66 0x200c3c481b90275)))))) (q (q (q (q (q (w 0x25ac41b412d8cb6 0x200c3c4812d1072 0xb5c193834f0cb6 0xcf4451412d83d2) (w 0x226c03180270eb6 0x26ac1cc8225043e 0x1d3443481b90536 0x20fc32d88030f12)) (q (w 0x173c15a85a9025a 0x45401a80cb0bb6 0x4b606580a71116 0x185a09dc1f917ad) (w 0xbac09642578536 0x165c1d6813b05ce 0xe141698324825b 0xad411a860d0cf6))) (q (q (w 0x9a60c289fe84b7 0x9a442681e71079 0x2124022889283cf 0x18ec22281e7116a) (w 0xfdc202867d0162 0xb9c16a85a712fe 0x2efc08e804d00a6 0x17cc12d837f0346)) (q (w 0x43400782150b9a 0x4b4069810f020e 0x17642e782b50c9a 0x24401a802d0196) (w 0xeb409d83d907ae 0xe144dd40458b2e 0x229432488a2820f 0x4b6013889a821b)))) (q (q (q (w 0x1514521410d821a 0xa6c1b981b903cf 0x96e45a88731196 0x96c45283730219) (w 0x6e44ff410d8be6 0x176c2e7810c84b7 0xd401685970b9a 0x193410a80cb0bb2)) (q (w 0x133c12a8896821b 0x17cc2e7810d1126 0xd401685970b9a 0x85417380cb0bb2) (w 0x1ef41ee40358c9a 0xd441f410d8c06 0xb410a85cd021a 0x19342cb82b5008a))) (q (q (w 0xd4408a403585d6 0x21ac17382d70bd6 0x3c08781fd0526 0xad42cb8045006a) (w 0x303433e40358122 0x18ec25d832109ae 0x11622c899501a2 0x3e42e6810705c9)) (q (w 0x87c007805f0402 0x7a40fe81f9044a 0x173c15a85970c9a 0x68a048c02d0196) (w 0x24416b834f06b6 0xc9c4d54091856a 0x7f40dc82d7020f 0x21540488139001e))))) (q (q (q (q (w 0x200c3c4874d11ae 0xad4175883f0cb6 0x173c001889b0536 0xbac02240918196) (w 0x226c4518091026e 0x176415a85970c9a 0x173c0018035005a 0x32c2ed88690196)) (q (w 0x1192022c0351132 0xb92048c4f9067e 0x424007821516da 0x20fc46b885501f6) (w 0x196c40187891146 0x21a414d82b50c9a 0xbac06585db0b9e 0x47412d40fb808a))) (q (q (w 0x4e40488306821f 0x24bc08788431096 0x34c001865b0ff2 0x11417580fb1132) (w 0x1ddc01a80cb0b9e 0x11606585d91142 0x169c2f58949046d 0xb1401882e102d6)) (q (w 0x173430389c905ae 0x3c0fe869305c6 0x165c32683130272 0x23c022802d056a) (w 0x23a018c045006a 0x11401a8031026e 0xd745fc813a8063 0x15d42a681a307ba)))) (q (q (q (w 0x18ec24e84bb0cee 0x23c1898459132a 0xb401a803105d6 0xad402280cb0bb2) (w 0xb92048c64d0b2e 0x3c10a85cd1376 0xc404783130d26 0xad4022802d006a)) (q (w 0x3ee048864d0b2e 0x2232087c257112d 0x1a94336809f04ae 0x15fc34e409f821e) (w 0xa4058410f8d32 0x5c408980230396 0xa9c0698869013e 0x17842cd85eb05ae))) (q (q (w 0xb944e48369021e 0x16ec303842d083e 0x24433f82b50be6 0x1114319855b0812) (w 0x1fe4497864d093a 0x1ffc3f687f7120a 0x3ec2a684950cb6 0x11401882eb011e)) (q (w 0x173c016803505ce 0x8e05580cb0bb6 0x26c4111829b148d 0x68c1628324813f) (w 0x7f42f582d705be 0x8544e4800f021e 0x18cc01185cd0422 0xc4c2a6849d092a)))))))) (q (q (q (q (q (q (w 0xb401a8031011e 0x19342cb82b5008a 0xb5a011c0fb0122 0x3c29181fd058a) (w 0x84410a89c904ce 0x12ec0b384770b9a 0x3ec1eb80230dbe 0xc4175808f0626)) (q (w 0x1764016803505ce 0x165c15a80450196 0xb92011c0910c9a 0x3c10a85cd0d76) (w 0x23c18985550d26 0x11401680350062 0x2443268597056a 0x44c06e40ab8046))) (q (q (w 0x1b2c4ae83850d26 0x125425d839d077e 0x24401186730156 0xc4175808f0626) (w 0x17640168035008a 0x165c32682b50196 0xfec50e80928047 0x1aec35982890d32)) (q (w 0x672016c5e90ce6 0xf1c22e897f143a 0xe1407a802d0b9a 0x165c3268a0705ca) (w 0x17a433982150046 0x43c0ce84b28063 0x12cc1fd815a806b 0xd450e897f0b4e)))) (q (q (q (w 0x3d401685c70bb2 0x165c3268387070a 0xb62f486730046 0x17642dc830f0965) (w 0x17a42cb85a312fe 0x19cc08d8034808b 0x2874127820a811f 0xf1c0168045011e)) (q (w 0x85401185970c9a 0x1ac424e402d8bd2 0xd63398699006a 0x25fc2d38795012d) (w 0x17401a8a1d0496 0x2d6c180815502ae 0x57c2e6837f0c0a 0x18e415c802d1792))) (q (q (w 0x8c2cb864d0062 0xb61ee85e9042a 0x57c25b8bb50971 0xb402c81310272) (w 0xb61ee82150bd2 0x29c13489bd10a9 0x23ac23c8633057e 0x15cc58289bf031e)) (q (w 0x8cc21d85870b0a 0x287401581ff080e 0x12e44ce850f0b4e 0x4740988139096e) (w 0x57c5e483dd0046 0x165c32685c90b9e 0x25c02e4035842a 0x143c203843b00f2))))) (q (q (q (q (w 0x4440ec82a8808b 0x216a03ccab1080e 0xb2c2b4884501c6 0x200c400876b1272) (w 0x1474450887b0cb6 0xe9c0d7807909b6 0x1ac431d82ad0602 0x127429386b50d76)) (q (w 0x57c02284b908a2 0x173430285c90b9e 0xac0f482150c9a 0x2f2401185970b4e) (w 0x1e9c3748894808b 0x20444d54079858e 0x1e4443887910ca 0x196c40187890ed6))) (q (q (w 0x18ec35b82e4811f 0xb642ab8ac08123 0x11ac17880910c6a 0x128c10a864d0b9a) (w 0x1f445e4093895a 0x1f6442889310be 0x1fb403c8b9910c9 0x196c40187ff0ed6)) (q (w 0x25c4c58890812f 0x1b041b4807d011e 0x29e37082ad0c6a 0x22444298533174d) (w 0xe5a055c895111e 0x21ba065cb9d1346 0x2e644b240dd9732 0x25c31080dd0196)))) (q (q (q (w 0x1ffc3c487ed0156 0x158204bc65b1006 0x217c45a88bd0f4e 0x25c44288931192) (w 0xbc405382e506d2 0x5bc27f80a9031e 0x10bc154806d00ba 0x128c2568093080e)) (q (w 0x7fc1198827008a 0x169c0f48a1d0056 0x2f241ee8023133a 0x17cc2e485cf02be) (w 0x8542cb864d0b9a 0x116007802d006a 0x17613c80f10f25 0x24e10a815f1141))) (q (q (w 0xbc425b8c0d0975 0x25e1c082e50c72 0x119400e80df0dc5 0xc49684eb1432) (w 0xf7c01b8339125e 0x228c43d865b0ff2 0x25c18085cf1116 0x57c2cb864d0b92)) (q (w 0x8c00782151792 0xd402280931132 0x76007802d07ba 0x23841f084811061) (w 0x196c40187f70e36 0x23bc05789bf0386 0x11bc00285270aee 0xc0425c845d0da6)))))) (q (q (q (q (w 0x4c409c804d00a6 0x1bcc1728445023a 0x8dc1c280c70572 0x2e142f6840107ee) (w 0x17342e78605003a 0x19342e48bc902be 0xf7410a80230b2e 0x1682002c00f005a)) (q (w 0x12dc2f6801d933a 0xbcc2dc8605046e 0x1e8417286bf0572 0x165c32683810da6) (w 0x1161388236806b 0x176c077875103ea 0x2674180804d8c9a 0x16401a8023096e))) (q (q (w 0xd610a83dd078e 0x21fc45b827910b1 0x25bc43d4053914e 0x24e44c8221088e) (w 0x23bc1d481e900a6 0x15bc2d085a304a2 0x8dc36085ed0aee 0xab431a82b905b2)) (q (w 0x117408b87510122 0x1b3c17b85d915fe 0x165c32680350956 0xb41ee82150046) (w 0x3c0028059078e 0x14545a98b24806b 0xbdc053c99d012f 0x8c01a84b9096a)))) (q (q (q (w 0xd60078005078e 0x2843c482fd1101 0x196c04780ab1006 0x13fc361836900fa) (w 0x196c464407d8dc2 0x1e043c1819712ee 0x934050885a8153 0x2863d380a9072a)) (q (w 0x2142054c0ab1125 0x28444388811346 0x1b0c31083690152 0x101c26d84ff00fa) (w 0xbc405686e10552 0x1f625684af02aa 0x1f428e81a5135d 0x17b42d085cf0b72))) (q (w 0x7a401581ff0492 0xb41ee80230b2e 0x1402b8051078e 0xd4256899d001e) (w 0xfb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,631419243545384495552882950276),(3,76775866388575340004229286),(12,1013398437112283152),(13,85766202359836),(14,8707908162163903733966),(15,126033652911562739270451205),(16,544758906216522944908151144581),(17,1892533),(19,139102516093015),(21,98967322140813),(22,5172640916414564201080998874636420),(23,1121514519010779269),(24,42374274387268109492407586422187417732),(26,631419243545384495549795942532),(30,10330352335408188260359),(32,33249297399070480161701920),(34,9408947458769260167318),(36,1253416),(38,9408879916869276188822),(41,76170222797047273213313074),(42,13825794191),(45,9076694405056497369223),(46,562996686692458525),(48,1139537711398584407),(51,1261030437330010129),(52,16979255381),(60,93096586134116489985671204),(61,105564995911824),(62,42373828142070086198057484643787227268),(63,16980385985),(68,1013422626637553797),(70,1581108),(71,41874576535577945900281177390352465952),(72,631423777792011836102416842902),(73,524940984074952640844150489124),(74,14020088505352482988085),(75,9187518987985499783300),(77,2804215871770080878596),(78,76473118397796776538341508),(79,89467594885833178573250598),(81,1387176309222187044),(82,5608377720134768689176),(83,616563963073941917854376198276),(92,126033652911562740209975302),(93,1148557009912299708),(94,10201260055),(96,9445872500154771898583),(97,1121523314164293729),(100,1148557009174143191),(102,119860794851527),(103,117661972979867),(104,118207835963539),(106,15054128484548450975773),(108,1824004580007124998),(109,864774697848930337),(112,10330361346456203501573),(118,1720444883556851799),(124,609136323133350497794323972231),(127,9372081034555299414190),(130,92368640942129),(131,1441255788969795616),(134,631423777792034362898995839154),(136,810733705035423879),(148,9445881505704490549398),(149,1148557009039925436),(150,139102583955577),(160,8782540869556344792471200375939080),(161,122113314269277611589181472),(166,77379554481080116186833049),(174,1819489987679658030),(175,136904701427878),(178,8080475631340185878675),(179,1130522268155822230),(180,9445881521098324664513),(185,1139548159443574941),(186,9076811516241478590662),(187,138551418126388),(188,1657384043480211527),(190,36573843258877928318148633),(192,3320765255821773955076),(193,62870636581025026227159176),(194,105562780213273),(196,445709195115306919975552450692),(200,544759510679549845812714553484),(203,15385147558008749203492),(207,1842001386330562566),(208,1387176309222187028),(213,436899747228958745),(214,140204712902849),(216,628947897159993720095716720790),(222,1441187619047546897),(223,11363433064927097757716),(230,544971293066600480),(232,38388007008281436214435865),(233,139103322218702),(240,139096341798996),(243,38387453448309598268555296),(259,2140029502325107515398),(260,6004321182859828911059495989575689),(262,36573843402994766265679897),(265,102770058275970783923052564),(269,9408979025751449460929),(272,810733705034899477),(275,62870046267194771252543621),(277,584376010969011970168549965992),(278,7261375016351812373411957227986948),(279,220455974060076),(291,1157564200911634496),(296,8707908162161353228429),(300,8744747577974843482260),(305,76473745677187062392684628),(309,1720444884831682607),(316,562996686222671901),(317,1153058409375523029),(324,9445881522749001416924),(326,175926222905361),(332,13208440781555660283974),(334,10920940888539705581585),(335,1441187618913198097),(336,4464580457792821952520),(340,15034097808),(341,940937193163787259717503000608),(345,10330559516384881221654),(351,1153061709118423233),(352,1261055727976554521),(372,9076766462650535428249),(374,139103053717710),(383,16710631448),(385,11806488200064943915055),(389,115464222261428487545389103),(390,13577375654783513657391),(393,9335160511064878801074),(394,130870721258093759498174490),(395,4543789653634055565951068199895108),(396,77077728908597523106914473),(401,1711436586065240109),(409,3800466176182080241686),(416,63477573957288181621832027826392064082),(419,4612176960270029504558),(425,139100905914525),(426,9408979014756534509774),(427,210015244730415),(431,1261025489527685125),(433,1153061709319626924),(434,5111711971772587458231506138464396),(444,1657384043480211504),(445,10330361342607443001361),(446,140200686117036),(449,1253440),(450,17114325164),(455,1148554809748234456),(456,9298203972522206658692),(462,1148557008301646014),(463,76473708738658527365038268),(469,1139542110183596189),(477,1384500),(481,8302007728900203028615),(487,1261055728781828116),(489,13909408017268108271657),(490,224306412503116),(501,4464580475936643031069),(502,9335174032859749687509),(504,314474553005945612848089907244),(519,12013584516),(520,8560329705974331154566),(521,10330568516987066195975),(522,2398360480549699772420),(526,9445746396616225054880),(544,7564052382712339865754),(545,1139529467276009619),(549,1531274456545263635),(550,12618036868861837647879),(551,1540282755445891091),(557,96718677692073663508422681),(560,31133160660864922755940356),(564,6896712539471997906047565113270292),(568,1044962122311327879),(571,1076479072627450006),(581,1720444882952634419),(582,115461677011617815458734142),(586,999917878962077846),(587,972894631259168916),(588,1013428127954018461),(589,11363464594523139842073),(600,77380439947315850935247001),(606,1585320400316006429),(609,1441205211435089937),(611,762659318182941565120581632004),(612,1720444883556876353),(613,1148557007630491841),(617,1540282755714834454),(618,314465182133603519358027825172),(628,37479061875055253954797596),(632,1441187618913329177),(638,29017651170518961356374044),(639,123160269340877),(640,37480131907821365579317276),(641,123709890928846),(642,4575283464424686731308),(643,123709890871453),(645,8080646798916378140820),(646,139103053660317),(650,136904701411492),(656,1153060609606656157),(658,122060220833945),(661,115464480515835076266278988),(669,15089828488003660734473),(672,9076870068535266394263),(689,38387859353240412939878429),(690,9335016377178527531072),(691,1950091627557322772),(712,77077323003654061233012889),(714,983104),(716,9445872513349314060476),(719,11806479192865823432752),(725,11275280489),(726,1581080),(731,1148557008704118973),(735,619042261483807790925434208406),(741,38388006922689403593130025),(751,1139533859148005463),(767,10330415394599735599109),(768,139101174472756),(776,140202699579596),(785,13208364209916567248966),(788,15237582619218283315238),(823,1135037412521058476),(824,1153061709319610556),(832,66526292647977),(835,14020088513048997437500),(836,257509664014224383754369138696),(839,1441221704109490208),(843,1153061709319626945),(851,11806479192865823432745),(855,9482775003198496850098),(862,77380661402825826122817742),(865,1153061708313116862),(872,1531277205727518788),(875,206716307038249),(876,609136020754357694537386868870),(882,4686036011203483730014),(883,216055242866692),(885,1044959372659425413),(886,213858904293420),(887,222652312633348),(888,224851335888900),(889,1126026915603955899),(890,3320801285721727492102),(891,9445881522749001547966),(892,1121523314164293758),(893,1445714860993806384),(897,3252489),(898,38386863053417298377572372),(899,8707908162161353302184),(900,1121519467081941204),(901,77380587557297238369304789),(902,216057927548972),(903,77380661434359820144066734),(905,11806208965891655467037),(907,1387141674538803220),(908,3514649),(909,3547417),(910,2039832),(912,3318043),(913,886463599641382996314285588558),(914,3416349),(915,5172638446277990208756346844086462),(916,77380661308244735987122336),(917,3547423),(918,1013427027301343385),(919,37480722235160220412772396),(921,3219749),(922,3252517),(923,18135842874288826065534996),(924,7084410015749225414812),(925,9408947486809692741782),(926,572017632325673001),(927,3252519),(928,61147003097276738669403987538239389737),(929,68010120926460533521105029),(930,232759023736076107085114449942),(931,3449129),(932,1720444884026662977),(934,3547433),(935,14906410399176365350944),(936,140203303690415),(937,309514329482519480019330605081),(938,126035017979635242799349786),(939,222105241501740),(940,224854020571180),(942,487342838038736813886236913520361412927520),(943,4095641104608263618604),(944,222657145061452),(946,1126035161941188755),(947,218254266122244),(948,2039860),(949,3547445),(950,75264155684709945279103142),(951,27381252195),(952,19647332235247981995261972),(953,1148522370530853014),(954,122608030015634),(956,3350845),(957,1139534415213011077),(958,1387163114612752404),(964,3547457),(965,188022595969049),(966,13577375661930608123952),(967,3252551),(968,1148555359906676908),(972,3318087),(973,4464580475937112850464),(974,58337533764408135539343493),(975,4686017987456104996889),(976,138001461330070),(977,77077507516134643295854726),(978,4686017987456105054240),(979,1134992872366907445),(980,762589200042650530362150666244),(981,762637562979131893020652642354),(982,871539107502617115706278641696),(984,13577299091387939422253),(987,4612100396326377136148),(988,11843372695856515293204),(991,1148557008704340161),(992,762589200042650530363560067078),(993,65287897906426778783719557),(994,140204444541135),(997,1855536379099480096),(998,1261055728781828104),(999,8560307184677793996933),(1000,945894393560854487196821340198),(1001,4612100396326712680473),(1002,96725429056282854917668884),(1004,1153061709319733421),(1005,4464580473187864035348),(1006,4464580475937247166496),(1007,1148557009912398040),(1008,3383655),(1010,200665972908036),(1012,36573843348944971653914646),(1014,3481969),(1015,3449113),(1017,77077323035185857238147225),(1018,224854490431537),(1021,563016480049299507),(1022,1445673074249875476),(1026,4686017987456105152544),(1027,117108257235078),(1028,116562259910788),(1029,76775866388575340004491462),(1030,4787208281858330549579496553808040),(1031,19647258394216945212899348),(1036,990910679572783237),(1037,544971293066657824),(1038,972895731307806868),(1039,572025878662881333),(1040,8117346605888185802900),(1042,28412966877251568299933721),(1043,124257968726189),(1045,37783396443447941759475737),(1047,4686035992508765700121),(1053,1540298698364862486),(1089,689131017068421252),(1092,1715907196182929440),(1127,1441221704109391897),(1128,1720444885033271358),(1129,15436030057),(1130,77380587629354832205881492),(1131,11806479192864883712025),(1132,12987070831176628936736),(1133,1540284404713701401),(1134,11363577188362718978073),(1135,9408812373322977894598),(1136,3383639),(1137,3416445),(1138,37782916796576829731733536),(1139,7564052382712138514580),(1140,8523409190731657134287),(1141,6641530511650326749316),(1142,1153061708313116883),(1143,66498963579883003948712076),(1144,77380587521267341637361870),(1145,14905261979071758606377),(1146,1540282755446104086),(1147,117108525670534),(1148,562997787881807901),(1149,544995482657988640),(1150,1153061709319864540),(1151,127558852591782),(1152,9408839395470833500310),(1153,1720444884832018526),(1154,3383679),(1155,1148557009912430812),(1156,119305065365528),(1157,136903761535072),(1158,119305065463832),(1159,11363757328497979400217),(1160,572023678968537113),(1161,9076811514592278274198),(1163,13909259409475521249300),(1164,3121473),(1166,1387137825576951828),(1167,1148557007965921461),(1168,9187550532977522884710),(1169,38387896273767753061204000),(1171,14611262493996072927264),(1172,3121461),(1173,13577348634285194215472),(1174,119307280056406),(1175,3416405),(1176,29319919527918515347783700),(1177,15435898921),(1178,66498779238544706290983045),(1180,3514721),(1181,29319919527907518755242016),(1182,9445872513349314060436),(1183,3449173),(1184,115465033918161135642271766),(1185,1720444883556876379),(1186,3137857),(1187,1040450275608535175),(1189,160950945671151468505186172948),(1190,117108257234996),(1192,631423777459952433327488295118),(1193,3320765255823988736044),(1194,117110136283270),(1195,68010084050982934709862452),(1196,3088693),(1197,999917878962176153),(1199,31131979875570177766735876),(1200,1441256888481480736),(1201,77380661294731738014687439),(1203,11806488200064071442464),(1204,3416373),(1206,1535760461839237140),(1208,1724914395571945504),(1209,15237582619218283118654),(1210,3514709),(1212,139653010940109),(1213,8523368657784918950023),(1214,4464580475937247068192),(1216,15384967400829514850324),(1217,1013428677709635717),(1218,68010047306115776165101704),(1219,1720444883154198590),(1220,9187478466036428349572),(1222,9224371956933029240979),(1223,1387176308752285716),(1224,38388006922689403593031712),(1225,10268893316),(1226,118761685827731),(1227,14429642884),(1228,1013431426824708302),(1229,1044959373397991630),(1230,119861063303365),(1231,1148555359034204353),(1232,8117549295912521187534),(1234,1585336894333091865),(1235,999917878962176135),(1236,1126035161941164199),(1237,1441187618913329184),(1240,83572547723273),(1241,1139529467276443853),(1242,6490680587498127771642427137720345),(1243,139654017376430),(1244,1121518367771648213),(1248,9445881522749001547998),(1249,218254736023556),(1250,213859374194732),(1251,1135034664614461636),(1252,139100905971886),(1253,959382182504931349),(1254,4464580493531446640672),(1255,37783433305411993916112928),(1256,9298203972522273767557),(1259,1585336894332993561),(1260,1139538264241840292),(1265,1044962119089774742),(1268,139104127500494),(1269,1711437685778513980),(1270,106115355779217),(1272,972894630654935133),(1273,19647332235247982129446932),(1274,4686036011203080978492),(1275,140204578291884),(1276,37783433354935644281241632),(1277,1860039978257006617),(1279,4464580457792821968916),(1282,810733700538114069),(1283,1148557008368713906),(1284,224306882363473),(1285,2039872),(1287,217707194990636),(1289,15503515688),(1290,217709342736460),(1294,851279296895164548),(1296,15384967400829044949012),(1297,11363577184513824161817),(1299,9664471121),(1301,1139538264241578148),(1306,4686036011203080994878),(1309,126451958226985),(1310,1035944471051493460),(1311,77380587521266241387331744),(1313,38387453479834795660148768),(1314,13577375654783514107952),(1316,66497856797758229383905413),(1317,864788446912512165),(1318,9335065929974743187604),(1322,1720444885033214017),(1323,544971293200875552),(1325,4612176960270029594628),(1326,4686035992508765700128),(1327,138004548583588),(1330,1585320401323122720),(1331,4575283472122610548780),(1332,1531274456948449300),(1333,12987079838376621506589),(1336,1585320401255964704),(1337,1261054627055607827),(1340,37479061866046405432672284),(1341,37478951172067865758367772),(1345,1585320401323008032),(1346,210015244501051),(1347,14647975849153043628057),(1348,1711436584052031547),(1349,9408965508355497582782),(1350,1720444884831576111),(1351,1720444882952527919),(1352,1148557009039663292),(1354,13208337187766832357414),(1356,1711436584052072507),(1357,13208337187768711176199),(1358,10330559509787811454981),(1360,544953148775759880),(1361,4464580457792821968904),(1365,36573843348953219870400537),(1368,990910129817288852),(1372,108312969494662),(1373,1441220604597854240),(1376,5172638446277990141194655717916862),(1377,8117535783463230546077),(1379,1441187618108071968),(1380,1720444884026376251),(1383,9408947493957323702462),(1386,19647332235236435579551764),(1387,9335115471767049961629),(1388,1824027674583752780),(1389,1121517267924459668),(1390,1148557009912430780),(1391,12987070831177568526368),(1393,131407076245695),(1395,8523395679932774531204),(1396,1720444885033402462),(1397,66498484090639526938181777),(1398,4685968442362645839904),(1401,1468220762757849127),(1403,1585320400517718048),(1405,37783396443450693290033181),(1407,9408961004756541432034),(1408,14020088513050138124341),(1409,131407076188294),(1414,40878426359450087458638480498427609236),(1415,609136020865042665328319053961),(1418,1153060609606516909),(1420,609136020532996765652402487430),(1421,1720444883556876350),(1422,33249297399069380650074144),(1423,9408979023553500029150),(1424,86321931657350),(1425,9187550532977523703905),(1426,136905037242564),(1427,9076770979996407218326),(1428,136904701427847),(1429,1657421977034260584),(1434,972895731307823239),(1435,4612122917624860639254),(1437,572025880273805374),(1438,1126036811544150194),(1439,990910679573217413),(1440,124808395808902),(1441,1261037034668236822),(1442,10330613559580208341014),(1445,9445881514501254799550),(1446,11363577191111095369757),(1447,544953148775776276),(1452,9335178530960543547549),(1454,9076770979996205965462),(1456,140754200355032),(1458,972894631594926228),(1459,9408960992110882447510),(1462,1441256888481480729),(1463,77379554490089513994952861),(1464,9076798002144061571207),(1467,77380661420850670529659086),(1471,1130525566757953671),(1472,1441221704109490201),(1473,990910679572709523),(1474,16913375373),(1479,74357129233564152391417988),(1484,13577299091389214629929),(1485,9187469458837173674137),(1488,609136020754362200886062203014),(1489,1107983376009314367),(1490,9076798003793396162710),(1493,8560239617486827618436),(1495,792355980648338245876162461737),(1496,968378385436033174),(1503,139654017433777),(1506,8707908162161353261224),(1507,886453928013460644046087454726),(1508,15503769769),(1514,1013431976379072665),(1517,16040902799),(1519,1148541614467629209),(1523,7464798320405253631381003559247889),(1526,25233924137),(1527,1585320400853245984),(1529,1475820599486753849348),(1530,1139534415213011092),(1533,1540278906014343187),(1534,1324083581899038729),(1536,954862087519248519),(1541,9335178530961348853917),(1543,1657381842846081063),(1544,1139534415213011140),(1545,67103352950413652806238343),(1547,14094852773213029195801),(1549,3763487110841554223108),(1551,123709689569425),(1553,1585320401457225760),(1554,762589200042668544762002423814),(1556,307037240588872628475169177628),(1557,1445688469291941924),(1558,1639378441399410732),(1559,14093884489946423287870),(1563,122060287959187),(1564,7822122094977765023765),(1565,29017651143494064922656795),(1566,67103352950438941372235908),(1568,864795044384989340),(1571,1783478785128718412),(1573,1540300897388216345),(1574,15973802153),(1576,1720444885033345086),(1578,4464580466589988847624),(1579,10330559516384411435016),(1584,9445881521099197178046),(1587,4686017987456105054233),(1589,9187491977934352736390),(1592,1842007985816510510),(1593,572013784034975792),(1594,4612122914324849532953),(1599,11806353092076257017881),(1603,1711437685778645052),(1604,27203708975713964821717038),(1605,162179173105668),(1610,1720444884026400827),(1611,693273625967052098185692708889),(1612,3579073718800229974060),(1614,1842020078028251140),(1615,1711436585125765173),(1616,1720444885033345118),(1621,13909408048608015351885),(1622,1819524072808636460),(1628,13208422760010325221414),(1630,33551012273072582468943916),(1631,13577272056596035665965),(1639,4464580475937246879761),(1645,15237452008780970213426),(1668,139103052759068),(1669,11363487112520941248532),(1671,1148515773058433174),(1675,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe143d082f10e4d 0x169c2d285ed0b72 0x267425784ad00fa 0xf7410a85970c9a) (w 0x3c0028059005a 0x16ac450407d806a 0x232413c885e8143 0x1e2054c8ad110a)) (q (w 0x196c4ab88030ed6 0x7a450e81930152 0x16842d1825107f6 0xab415c82370bda) (w 0x226203cc0230b2e 0x1a9c44740ab8006 0x1e24055886d116e 0x196c4ab80c79006))) (q (q (w 0x141c04588ee8197 0x232445a88f910be 0xe1406588ad110a 0x54c03c82e506d2) (w 0x19343a882f102aa 0xb41ee82150046 0xf1c03e84b300b2 0x1401a82f90142)) (q (w 0x255c4424079801e 0x1b1c2ba86be8117 0x31c32d40cb8f42 0x22c06ec8a1018f) (w 0xe0401184b30142 0x1e42dc80cb06d2 0x854326807d0966 0xbe402c83c7005a)))) (q (q (q (w 0xbd40078005006a 0x75c0c44005806a 0xce43b8885f01a6 0x224c45a829b11f2) (w 0x7a445688731192 0x21fa016c0a1018e 0x1e643e88850006 0x232445a88f910bd)) (q (w 0x6bc0eb808f115a 0x46203ec0a100f2 0xfec03e8159031e 0xda417282ad0b42) (w 0x165c3268079005a 0x16402883c7042a 0x28740f4800f0142 0x4ac0b780230056))) (q (q (w 0xbd450e82f905e2 0xb64360402d8046 0xda406e407d8c6a 0x16427f807d05ca) (w 0x1b840508079001e 0xf1c17c864d042a 0x7401682f50046 0x1411985ed0b2e)) (q (w 0x1a7200ec00f07ba 0x74339809d07f6 0xbd40118597143a 0x168c1ee85ed05e2) (w 0x1142cb83dd0bda 0x16410a864d0ea2 0x203408c401d801e 0x2bc043840507fe))))) (q (q (q (q (w 0x15ec2bc857102b2 0x8dc141807b0aae 0x1b1c35f86390572 0x19341c287a105ca) (w 0x141ee80230b2e 0xbd402b8051078e 0x3c10a805905e2 0x155a016c01d0b72)) (q (w 0x1afc36383c70d96 0x3c02c82150f42 0x11600e85b90c9a 0x110419387db1141) (w 0x8ac1d680790232 0x15c40b7815901a6 0x114370857b0af2 0xb9436386bf055a))) (q (q (w 0x8c2cb864d0f42 0x28402883c7000a 0x16417882f905ea 0x8cc00e85b9042a) (w 0x3c1ee802d0bda 0xb6450380dc803b 0x165c1d6845d00f2 0xbd405083c70046)) (q (w 0xda400782f105f2 0x28406e8078808b 0x34c4f8819680f7 0xce42cf87710f02) (w 0x22e14d88a300fb 0x2b41fa814f08f5 0x41403e408f8162 0x21ec445808b10ea)))) (q (q (q (w 0x209c0f4802b011e 0x165c018807b0b4e 0x15c02883c70046 0x16417882f905ea) (w 0x11416c85ed001e 0xf74016801d06d2 0x25c180401d800a 0x24c18b402b8046)) (q (w 0x2c41d4816f11ce 0x1bcc15681e9143a 0x1aac35785a30e0e 0x2d842ec8aff071e) (w 0x45c22e85970602 0xffc1fe83f30046 0xf1c00283dd0056 0x74007805700a2))) (q (q (w 0x7942ab82be8057 0xfe405a402d874a 0xb64f6802d015a 0x10141ff83f90455) (w 0xe8c14140318806 0x3182022c6050d7e 0xc029407b8b72 0x28740c880a91132)) (q (w 0x165c63085b90b46 0x28415c82ad022e 0x8c3d083c705e6 0x8541c082e50f7e) (w 0x14e00780590c9a 0x64c05480ab062d 0x14c1d286d30742 0xf1c3df822b0752)))))) (q (q (q (q (q (w 0xbcc05082ad022e 0x17b42cb80230062 0x15c3d08045046e 0x8541c082e50572) (w 0xc600780590c9a 0xb2c41f80eb1131 0x1e432d88030ed6 0x169c0f488a10142)) (q (w 0x1ea029c59707f6 0x202415485a10da6 0x8dc2f680530062 0xae4179802d008a) (w 0xe043d082e5055a 0x8c2cb864d0056 0x1441e383dd042a 0x74007805700b2))) (q (q (w 0x11cc28e81108057 0x2c92016c639092e 0xe041c283010bda 0xac4ce802d05ca) (w 0xf7410a80230c9a 0x740078059000a 0x764ce804c800b 0x13404883fd0631)) (q (w 0x31342ed85970c9a 0x164002801d08ba 0x3c1ee8215078e 0x10141ff8b24800b) (w 0xae2ec8920803b 0x1a12016c6470e75 0xc619e8393047e 0x116468826d15d1)))) (q (q (q (w 0x1a5a026c96d08cd 0x16a401540518d9a 0x14e119879c8057 0x166202bc6d51279) (w 0x78c2c840798daa 0x1f633c816880f7 0x258a045c64f05d1 0x12b44c2408f8aaa)) (q (w 0x25e284870a8127 0x17204ec4a70299 0x1944131405d868a 0x2ae2cb876c8153) (w 0x2c32056c3e31851 0x1e8c1e640b596ba 0x2bc13a8098818f 0x9ac3ab40cb816e))) (q (q (w 0x3ac44340dd8ec2 0x9641b240df9096 0xaec0b240ef970a 0x34004800481e3) (w 0xf5c2cb8bc90822 0x1b4c5b740f587b2 0x173c23e80f481f7 0xc46986510142)) (q (w 0x1044004839081eb 0x28446980f50b2e 0x1944034845f08fa 0x104207ac0030b9e) (w 0x173c32880a108fa 0x43e00188d30b2e 0x43c10785450681 0x195c3fb88e1120a))))) (q (q (q (q (w 0x28446988a3114a 0x173c223865100d2 0x3d607a80a18006 0x1b62087c02310f5) (w 0x44e327800d026e 0x1de005800d00ed 0x2dc208ac3450935 0x2e0a08bc6470a9e)) (q (w 0x9c45540fd81fa 0x15342c5411b80d2 0x2dfc5d0412b8872 0x4c6319862b07ae) (w 0x2d6209cc3391035 0x1de41ea413b86a6 0x53e1b981e6829b 0x202a0a9c4011649))) (q (q (w 0x174c52241558792 0x56e62380d482af 0x149c24a83b512e5 0x51429d814a82cb) (w 0x5ae50488d882d3 0x345a0b7ca87124d 0x80c2d94189950e 0x15345ea418f8bf2)) (q (w 0x2db41ce41918782 0x1f6369807c833b 0x68e11b89f70de5 0x283a0d2c6730dc1) (w 0x4043e141c3850e 0x78e09284848397 0x494227835f08c1 0x79e29981bb11b6)))) (q (q (q (w 0x32f2105c3db0d79 0x2a14611856b047a 0x1a3c3a48a8f130e 0x20043c489051272) (w 0x70452b88030fee 0x19e4360420f86e6 0x37211fc6450457 0x92646886a5082e)) (q (w 0x3a040c0810161 0xa64481424b92f6 0x946099897a849b 0x2e9212ac5530415) (w 0x1fea12bc6470aa6 0x96608a834509e6 0x102c01f81e71835 0x2cdc46d856b1846))) (q (q (w 0x24e43fb88e10a66 0x1c6c1af81491002 0x11a20f3c1bb1006 0x13ac56f82ab0a6e) (w 0x200c38d81bb01d6 0x24e43fc88e3125e 0x256412c425b9002 0x281461c42598cae)) (q (w 0x3ac48b426390f6 0x22e407a88ae84cf 0xdd41bb895284d3 0x9b6611850084d7) (w 0x22c208dc11b1165 0x27ec3b1426f8bbe 0x74633381d084e3 0x165c28a866f0b45))))))) (q (q (q (q (q (q (w 0x2372139c1ff0bb2 0x5740a142758652 0xec444c414392ce 0x30dc3b288a682bb) (w 0x165c238889a84f3 0xec40a9427f8bb2 0x17642cb87cf13a2 0x3c141c89902a7)) (q (w 0x1ac431f827904fe 0x17642cb8b230d56 0xe242ad8b610dba 0x9e6011887b18ea) (w 0x8c43d8c750505 0x21ec63a88988507 0x35c61242858046 0xce43a982710592))) (q (q (w 0xed43b982ad04e3 0xdc10a8b2900b2 0x9cc3b28239001e 0x18fc13c8283050a) (w 0x1acc011887b05ee 0x17642cb8b230d56 0xe242ad8b610dba 0x1d940a9800e84f3)) (q (w 0x228a141c5970c7e 0x9e617c883f04f2 0x9e4328845f1211 0xa1613c855b0e12) (w 0x3fc33c87c5014d 0x8c42cb863f0eca 0x29e01182730466 0x43415682711145)))) (q (q (q (w 0xed44db803507b2 0xdc59483c504fe 0x8c411c80a7001e 0xa1409e84b504e6) (w 0x8c43d863f05ee 0x17642cb8b230ab6 0x17c45e2403584f2 0x1ad4061849c814f)) (q (w 0xe441eb860d0122 0xaec22c89e30c76 0x12842388997001e 0x165c591863f006a) (w 0x1b0201ac2790bb2 0x27dc1c284870cc2 0x165c31f87510346 0x199c45740918bb2))) (q (q (w 0x228c0e78c7513f2 0xa04058883f020a 0x1284048860d177e 0x7413c8b230952) (w 0x17642ad83d71336 0x2c942f685e10b2e 0xebc28a81f7004a 0x30e011887b006a)) (q (w 0x27e41cd86211855 0x20fc0e788a30672 0x7dc0f485e1020a 0x12bc011887b0a2a) (w 0x17b440581a308ba 0x172410883af164a 0x18fc00483d70792 0x30c1ec85970bb2))))) (q (q (q (q (w 0x41613c80350016 0x292c08280550161 0x30c1e485c90422 0x266c28a81f7004a) (w 0x18fc1eb801d075e 0xe242ad85d90b2e 0x572012c0350012 0x271c41f88a318ea)) (q (w 0xd42ec8597004a 0x226a02ac02310f6 0x204c49f8463088e 0x228c44c84eb012a) (w 0x168c2f080550952 0x271c4e883a91572 0x165c011887b004a 0x2400582790bb2))) (q (q (w 0x1d440d14025806a 0x21a439e88a4806b 0x17642cb8b230be6 0x93c56e405585ee) (w 0x1f7c0488a2b0bd6 0x17642cb889b00aa 0x96011802500c2 0x9202ac2e308ed)) (q (w 0x18444d402585f2 0xaec22c8b3c812b 0x17642cb84711572 0x96012888a8187) (w 0xe42082c9b11425 0x552086c45d0016 0x94c0ff83d70012 0x18fc5928515138e)))) (q (q (q (w 0x920aac5d90b2e 0x129444e402585e6 0xb3c494868482bb 0x229419c80eb0cce) (w 0x21ec451888b1132 0x94c0ff802f107e 0x2c942f0851503d2 0xbe179802305f2)) (q (w 0x30636a84a50181 0x2c942f483dd113a 0x12445d842398782 0x68c1c286f90c72) (w 0x8e401786a10ea2 0x145412985d90b2e 0xb8c24a402f964a 0x17240488b610d62))) (q (q (w 0x165c2ec863f0b8a 0x202c0ae80548123 0xbc2e485c50122 0x18fc592851504a6) (w 0x29a017c5d90b2e 0x1abc18989b70462 0x57c1e0849107ba 0x18fc5b082dd05c6)) (q (w 0x150401185d90b2e 0x18fc4cb83af02ba 0x15601785d90b2e 0x24618989130db9) (w 0x15620afc3af07b9 0x2f14119867d0daa 0x2b9c22c83fd0c76 0x26740af800f0766)))))) (q (q (q (q (q (w 0x11c45b082db0122 0x154017802305e6 0x17141e08aff0b8e 0x5742cb85d90c7e) (w 0x59c35589b68123 0x168c5e280c30462 0x2d8401185d90b2e 0x57e0dc8aec8187)) (q (w 0x95c5d288c10a4e 0x2244422829b07ba 0x8c44db416790de 0x1b541c780a71016) (w 0x11dc06183fd02ce 0x2442f9815d16c2 0x18fc17c802f00aa 0xbcc01185d90b2e))) (q (q (w 0x43431d402f804a 0xb6c1ed80558506 0x2ac30680ff1652 0x29c1188233136e) (w 0x17642cb863f0daa 0x1b72048cb610046 0x242055c8b100c2 0xce4429409187fa)) (q (w 0x1c544b4890f059e 0x30e43d82630296 0x2ca41eb82830721 0x8cc4db860d01fe) (w 0x168c5e280330462 0x165c05586d50122 0xbcc2ec82f916c2 0x188458040338046)))) (q (q (q (w 0x168c16485e10123 0x25d40f4876b102a 0x111c233804d0f76 0x2272026c33901d6) (w 0xce5b080330d9e 0xf6422e803502a9 0x17642cb89c702a6 0x2c9412981ff0016)) (q (w 0x22c201ac5150046 0x152055c0610daa 0xf6c05382330cfa 0x85416d83c907ae) (w 0xcc2e385c515fe 0xbe45b080ab006a 0x8c2ec85970c7e 0x117433e89a88067))) (q (q (w 0xecc053800b0466 0x31ac0aa83d707b6 0x8542e280230956 0x165c31f85d90b8e) (w 0x211414d882e806b 0xcc01a886f1122 0x31aa015c02b05e6 0xb6c59e4035884a)) (q (w 0x8cc00580ff08ba 0xf5c1ed80a70722 0x18fc2e4880b0422 0x12ac01185d90b2e) (w 0x2f141fe80a680ab 0x55402a89b70462 0x15601185d90b2e 0x2f1405383fd02a9))))) (q (q (q (q (w 0x17642cb89b70462 0x22a4236863a8157 0xea4119804d01fe 0xb6c1eb89c7014e) (w 0x2ac2e4880b0422 0xac02a8891108a 0xcc2ec85970c7e 0x8c43d82f31146)) (q (w 0xe441ec80048057 0x1f1401a800d0012 0x12ac2ec859715fe 0xd62a5823e800b) (w 0x21ec445804d1131 0x17b42d083a9121a 0x12ac32886c113ee 0x23e441b404d8d9e))) (q (q (w 0x41406140559132 0x168c0f48055030a 0x2eac057818b07fa 0x11740058077018a) (w 0x15dc31d8099019e 0x1342b9856f0d6a 0xb7c01a83dd003a 0x142e48b2905b6)) (q (w 0x1d4444e84ab0d9e 0x18fc01587c515fe 0xbc01985d90b2e 0x21ec01282f31146) (w 0x242c017889b0046 0x16012802f0066 0xbc00282f90129 0x31fa002c2f70046)))) (q (q (q (w 0x10ec2c9400b8ffa 0x8e04882c8803b 0x1c12012c9970495 0x254451402b8372) (w 0x5640e58882805f 0xd629484d28067 0x11ca026c5491339 0x3a02ac4510942)) (q (w 0x180c5a540778266 0x1de03b8ae68123 0x1de03b812f15cd 0xa2204ac4530a15) (w 0x76c00e40a78d92 0x180c2aa89c0803b 0x2be19489f28157 0x1ca2061c2ed0f7d))) (q (q (w 0xf8c3af40c5803a 0x3f2067c6170c36 0x251462840fd8a26 0xce407fc3731702) (w 0x43636a8662820b 0x82a00ec5170039 0x4be002863d0a96 0x54e176899d00a9)) (q (w 0x27020aac61f1245 0x191c2aa88df084a 0x59e1d8881c82bb 0x616081851d08e9) (w 0x113c32b812503cd 0x62e32b87f711c2 0x62a0f3c539041d 0x126443d418b8a66)))))))) (q (q (q (q (q (q (q (w 0x14741d6847a8417 0xce43db420f8206 0x10cc2f188e48473 0xf6c2a98950847f) (w 0x19a426f89ce8497 0x17f45468618849f 0x98e17d887a84a7 0x1f52138c2430f19)) (q (w 0x28a139c1c501c6 0x23ec1cd8b010476 0x1b4c04740a3866a 0xd6c43d423b80f6) (w 0x9fe16b887a84f3 0x462084c10910f5 0xbac43d4119857a 0xa0e15a887a8503))) (q (q (w 0x21ea0fcc1f910f5 0xaf40ff41fd83fa 0xa164e4887a83ff 0x21ea149cac310f5) (w 0x255443d4299923e 0xaa615e8c00854f 0x882155c2bd1881 0xaf439c4221857a)) (q (w 0x18615e8060856b 0x37a15bc2bd11d5 0xaf408840df857a 0x3be15e80ee8223) (w 0x288a017c2bd005d 0x5415cc4670c4e 0x144554017802e 0x14fc13542bd915a)))) (q (q (q (w 0x7c167426b8a8e 0x200c3b587f901e6 0x66c0cc8a34803f 0x1b1c0d286c281e7) (w 0x1a445941998c8a 0x1ee44d5419b857a 0x127c22889a0834b 0xb462988628858b)) (q (w 0x1dec52680bf171d 0xb42a7864708a2 0x13bc11f40bf893e 0x25a44718022847f) (w 0x1d9c6118a148047 0x228a09fc0e7027e 0x244c4ce42d380d2 0x114424f8c1116ba))) (q (q (w 0x25a4497821285ab 0x1ec1fa87f28427 0x1de43f342d78a9e 0xb6e0318c5485b3) (w 0x16a16ec1e70cad 0x18b4567405980b2 0xb7e0f3865a80b7 0xb8e47089051281)) (q (w 0x67a173c3390349 0x6aa0b4c1690826 0x67e2f186830c3e 0x23843f0862308fd) (w 0x6ae29785f7076e 0xb8a0cfc4ef033d 0x3222171c5310bea 0x7e413f42e984c2))))) (q (q (q (q (w 0xbae29c8a8483f3 0x24d217ac5551339 0xbee28f835903b2 0x29a0aec15d02a5) (w 0x241426440a78c7a 0xc06194871685fb 0xae2183c4a712b5 0x16842d183a903d2)) (q (w 0x303c65c42b981d6 0x24143f085f504a6 0x94e3ff87ed0fee 0x124c2c481310199) (w 0x151c1ea40cd8c66 0x1e5c39141318a7e 0x2b24352870d0c3a 0x2a3412f8cb88613))) (q (q (w 0x116409b849c84bf 0x24e43ae430f8c9e 0x17d43fb88010fc2 0xe741d5869e8623) (w 0xc5e28c86cb0192 0x19cc38782ab0d35 0x17fc37781428557 0x1f8448287d08287)) (q (w 0xec44cb43198bea 0xc7e62688688637 0x1a1a190c3bb10d1 0x23b448043258cd2) (w 0x1b3c252854f05c2 0xb8423b8ae28683 0xb8600284a50682 0x22e21a0c4910ee5)))) (q (q (q (w 0x148a1a2c8af00d2 0x24c21a6c3d707b6 0x3ac39b415582aa 0x8ae323822a869f) (w 0x180414c84011521 0x3e631b80f88533 0x227a1a8c5e1080d 0xbdc4344353800a)) (q (w 0x2dc210809885ef 0x77c11882a300a6 0x1774434405380e2 0x77e1828ac88133) (w 0x3152118c4a70475 0x9843d442098412 0x1e243b5839504e6 0x2d3c40d88030076))) (q (q (w 0x38c19b86571542 0x6cc0dc88368477 0x7040dc884484e7 0xd6e140883e8547) (w 0x1dec44e435d8372 0xd962288b71001e 0x1b1c4a985f30f61 0x1fb42b485270a5a)) (q (w 0x1ffc21884331272 0xd9e32d89cd1002 0x31c44a98a0915ed 0x254a1bbc1c1066a) (w 0x10cc1b5893914e2 0x27343ee88010862 0xa5c14781c10cb6 0xdfe3278ba2852f)))))) (q (q (q (q (q (w 0xe3606982ed08f1 0x66a097c6cf025d 0x7540e5419b8236 0x95632382548397) (w 0x92a055c6450155 0x129c16b424b8c8e 0xe3e0028b7685af 0x44a10dc6730435)) (q (w 0x174c0c7411388b2 0x260048052831f 0x312029c0051581 0x6cc2b140c583b6) (w 0x97e132825e8367 0x8a0ccc0050331 0xdf411540238672 0x996333830a8457))) (q (q (w 0x2a019c1d50065 0x3a400b400b839e 0x33631580cc802f 0x21a2074c2a510d1) (w 0xbbc43442a58bb6 0x1ce039886885df 0x21a2037c06f10d1 0x7dc43441f583ea)) (q (w 0x85e10c821683ef 0x1d20ffc21903fd 0x137c53240758432 0x65c4e582ce8433) (w 0x136c31087aa832f 0x169c2f0868b0d0a 0x65e471819703d2 0x191c2a780c702e9)))) (q (q (q (w 0x7a60e7879a818f 0x39c0a380150595 0x1b9c15884c68617 0x542b3437d8e66) (w 0x195c11d8aa11006 0x71411dc0e3066e 0x1b1c2e18bd48723 0x1bba029c64d00a6)) (q (w 0x326206cc0d90896 0x17a41cf439786de 0x2dc02580b2873f 0x8dc0b1800e8097) (w 0x214059c211042a 0x20a40c9818d0762 0x6dc06984790b9a 0x7740d481470b2e))) (q (q (w 0x2154021803f0c9a 0x226444f889d1116 0x1a0c3b3832709b6 0xed4185819f190e) (w 0x5842228953068e 0x1e2c0f1844f11ea 0x28409282c11896 0x200c3b5872b0e36)) (q (w 0x17cc6508a5511c2 0x1c7c5078ae90bf6 0x199c1918045045e 0x2a1435087f911c6) (w 0x195c3fb89050a8a 0x9c4204043907e 0x9c0cd40459096 0x186451847d00c2))))) (q (q (q (q (w 0x10c0228c170bea 0x2843fb88e1120a 0xe0a021c6a10cae 0x195c3fb890514aa) (w 0x28444c80271146 0xb2a021c0430d42 0x51a022c0d70562 0x2682023c03f008e)) (q (w 0x2d9c050c3dd0a3a 0x2de22880050496 0x28622885550141 0x2072085c10b1311) (w 0x28408581638636 0x22f405b80050496 0x2de228815c8143 0x1baa085cb19164d))) (q (q (w 0x576152859703ee 0xf5c5b281110795 0x67e59f82b68337 0x59648281651635) (w 0x9441e380f90361 0x25c435240f98c96 0x42e228810a8363 0x1c5a004c0830011)) (q (w 0x2a5416340838662 0x200c3fb876b0fc2 0xa9447f41b78cb2 0x13d417441f79426) (w 0x14f41578ad5101e 0xd3c07582390a86 0x84619c8125104a 0x8be03281ed0d11)))) (q (q (q (w 0xf7211bc5310899 0x8e613782990996 0xbb42a989e911f9 0x30a128c4cb0436) (w 0x74c14440c38156 0x74e2a786470156 0x191c2a781171741 0x95416b83dc84df)) (q (w 0x10fc004822a8513 0x1ec16b807707ba 0x262a78231094e 0x17b40fd83af14bd) (w 0xf744cb86050346 0x24436186310c66 0xe0415f807d0252 0x17ac0fa85a280f7))) (q (q (w 0x704159883e83f7 0x8ae32d88030e36 0x223441e81bb0fd1 0x1c045f3806a857f) (w 0xa8400b803b06fa 0x19cc115883f01d6 0x1fe449788030ed6 0x1ffc3f688011272)) (q (w 0x234c44c81c10cb6 0xa5c1cd422b9116 0x1e24451833909d6 0x234c0e0865b1006) (w 0x2274115888b1132 0x1fd41ea422b8092 0xc82163c9b5052f 0x8f465f422b8456))))))) (q (q (q (q (q (q (w 0x2dfc581849285af 0x191c36086c30c66 0xbb62608cda85d3 0xd54064813508ed) (w 0x107c2c7430b894e 0x1b2c1aa80c90a32 0x20a40ed80c98a9e 0x20fc0be8ccf10aa)) (q (w 0xda444588d30092 0x3d444d88a3073a 0x1d7c1dc85b082fb 0x90c52d86250172) (w 0x8c16482cf09ea 0x3ac13a87d31556 0x1dac00f8049107e 0xc943fb87e11006))) (q (q (w 0x19543fc88e30672 0x222c0be889f11a6 0xbbc44c83210456 0x8ae12d883e82fb) (w 0xe6a18dc43115ed 0xdbc1b58377052e 0x2fbc18d87610e9e 0x24e453888030f12)) (q (w 0x270a192c65b1002 0x2fbc1508a15002e 0xafc0dd8a710636 0x200449c88030ed6) (w 0x3ac32d87f9125e 0xa3450742bf907a 0x29cc09189c317e6 0x3ac3ea8275002e)))) (q (q (q (w 0x1fe43c4871b125e 0x195c5508b4f1006 0x200c3b581b901d6 0x90c04d428d8cae) (w 0x7c167898109ea 0x1fe419c87d30046 0x7e07588030ed6 0x2d3c00a812300d5)) (q (w 0x200c3b582a1059e 0xfc0db40238caa 0x270c55181f117fa 0x8c06b80e70dde) (w 0x1d5c38187350e7e 0x8e130836b1a2e 0xef404dc77d178d 0x105439f878f002a))) (q (q (w 0x1f84401876b1a2e 0x6de09186550fee 0x541de873f0135 0xa3c5f98799141e) (w 0x6dc63f84c30e9e 0xa845a7811f0246 0x1f84401876b0f12 0xc6c19483350fee)) (q (w 0x19544008939039e 0x13140d4409b8ba2 0x30b430d80cf0aba 0x1d9c3f18aa30072) (w 0x345c4e2841506ce 0x1cac1b4838b06de 0x19543ff87ed1006 0x8a067c1cf0ba2))))) (q (q (q (q (w 0x7c32b41a9853e 0x6de0dd884a803f 0xacc18d8a710301 0x24e4401871b0376) (w 0x3d444d41f19002 0x9860e384bc8487 0xd02159c049107d 0x7ec1c281a30c72)) (q (w 0xa9447f87510b2e 0x1b2c0e941fb9426 0xacc00f88a283a7 0x90c445817d03f6) (w 0x1434291401f85de 0x86c3df86710aa6 0x2ae36680ab0b6e 0x226400f810f02f9))) (q (q (w 0x25f447987dc803f 0x7042eb832482fb 0xca6151816e864b 0xd0644e8325003d) (w 0x2a740f8434f8706 0xf7c41f81f18376 0x12ec028824b07ba 0xd04328834f057e)) (q (w 0x175c32d88030e36 0x1c6c0f84051803e 0x14444d41f19006 0xd04445405180d2) (w 0x228c12d85ac80d3 0x7c2eb865b00a2 0x2fbc0f8405180d2 0x200449c81b71096)))) (q (q (q (w 0x146028889c80d3 0x7c6028830b1145 0x1b1c3b9827d042d 0x1a9c445405980b2) (w 0x18cc31c805906d2 0x191c5ef8307026a 0x14440187890a9e 0x16600f86d703e2)) (q (w 0x16411886d30511 0xc5c139405980a2 0xda430b8a570bc2 0x191c58f839d0be6) (w 0x342c0b741f18a9e 0x7c442580df0372 0x1c6c3c485d50536 0x1ffc3f688030ed6))) (q (q (w 0x144445801f0dae 0x6e441f40df80b2 0x1e2419c816f9356 0x1b5c06f888b1006) (w 0x20fa06fc059003e 0x200c38d89b118ae 0x27b43a142178dae 0x265c5ed821703ca)) (q (w 0x19ec09486c3023a 0x9542a7899f0702 0x16406f80510da6 0x13c2028c89f003e) (w 0x14412140598672 0x37e0ea8aea80a3 0xc9403480ab057d 0x7c2eb865b00a2)))))) (q (q (q (q (q (w 0x8ac32d4069869e 0xd3c034801f0bae 0x345c0be4069913a 0x1dac3b386ef0faa) (w 0x47c09180650f12 0x196c4ff82a11006 0x1b4c00440ab8376 0x18e4029808a8013)) (q (w 0x1a9c1b483070c66 0x153c32d88030f12 0x14e00f88a30bae 0xf7402e808910a5) (w 0x14c0c8813504ae 0x1dc00488a3094e 0x153c02881d3094e 0x74c028400980d2))) (q (q (w 0x10541cc405380d2 0x6e43ea89ff153a 0x1dac38d87890536 0x1762eb865b1006) (w 0x5ba029c0531145 0x175c32d88030f12 0x14c004801f0672 0x222c369807a8013)) (q (w 0x24034854f00a2 0x2600f86811136 0xa02028c6811135 0x98c44540538012) (w 0x9141b78a7a80d3 0xc1454585f30c2e 0xa8c4d5839906d2 0x1fb440187890536)))) (q (q (q (w 0x1de2eb865b0ffe 0x9142f382d90695 0x7c029807680f7 0x141203bc6730012) (w 0x1a741a6860b04ba 0x2a2c2f986170bc2 0xe64193832b06d2 0x72425e89ab0e26)) (q (w 0x1e2414d807702e2 0x1fb440089391006 0x7c2eb865b0ffe 0xf9403d408b8ce6) (w 0x2a2c2f9892b0c2e 0x26ac1cc8369060a 0xca203dc29b0bae 0x211403b81c50e26))) (q (q (w 0x1e2414d80530116 0x175c32d88030e36 0x136c1cf4077803e 0xe24328808b8ad2) (w 0x26ac19388011272 0x175c32d88030f12 0xa741bc8436823f 0xb5c12082450f5e)) (q (w 0xa6c4228329150e 0x1ffc3f6874d0e36 0x200c3c482a31356 0xf7c08f85d70cb6) (w 0x1dc29386110546 0x1b4203bc01f00a6 0x91453385e70fca 0x47e49586170862))))) (q (q (q (q (w 0x17dc094ca71192d 0x7a454e8bef023e 0x22fc42588c5039e 0x24bc49c87ed00ee) (w 0x1fe440087ff0e36 0x175c14d865b1006 0x4a203bc053003e 0x1c6c094cbef0636)) (q (w 0x196c40089391006 0x7c0bec5d702df 0x1a840e4c0a50376 0x74e03b800900a6) (w 0x224412382550471 0x6ec09442178d42 0x1dc0e982168457 0x5f445f41d38012))) (q (q (w 0x1a8403b80a503a6 0x6dc004801f00a6 0x1de0e988bf00a6 0xda4182836f06cd) (w 0x196c40187890732 0x178434e84db03a7 0xda40cc85f30c2e 0x191c4d58399064e)) (q (w 0x1e2414d838900ee 0x196c3ff87ed1006 0xa8c339801f0bae 0x2435081c900a6) (w 0x24e4045407780a6 0x196c0e68801064e 0x222c2eb86510546 0x1dc29386110532)))) (q (q (q (w 0x22740298009003e 0x212c0db817c80ef 0x7c0298077117e 0x29c41b7834680ef) (w 0x103436086650d06 0x15a44e683690a4e 0x1e2414d86470732 0x2a6440089391006)) (q (w 0x175c32d87f911c6 0xe2437081c109d6 0x1dc33f801f0ca2 0x22c00480688117) (w 0x4a649c812880d3 0x2342eb816f1079 0x22c034808d01b6 0xca2034c01f0012))) (q (q (w 0x211414d89ab067a 0x36e04688908117 0x200c38d87890116 0x22e14085d70ca6) (w 0x22e045835d01b5 0x36e0848a4904fd 0x1dc00f80090115 0xcf468b406980d2)) (q (w 0x2a1c4d5839900ef 0x20fc045c29b0372 0x200c38d87891146 0x7e20b7c5d70cb6) (w 0x5bc445417d84f2 0x1a4064801f00a6 0x240878009011a 0x212c14d81f08193))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc3f686a1014a 0x29600f85d70cb6 0x1e2414d819d1145 0x222c2eb865b1006) (w 0x1a4004801f014a 0xcfc40d40a580a6 0x20f441b835d0536 0x664045888a8333)) (q (w 0x1c6c3c48009014a 0x175c029865b1006 0x24046808b803e 0xe740b740a58192) (w 0x20f414d839906d2 0x196c4018789035e 0x5f468740c98bae 0x52c069811d0506))) (q (q (w 0x27c4d882010292 0x6bc064874d03b6 0x175c32d88030e36 0x1a402980a50116) (w 0x6a045c01f0012 0x26c441f814b01ca 0x22c1c481dd03ca 0x2432d88030e36)) (q (w 0x14c00f80690bae 0x295a004c0a5035e 0x14200dc79b00ee 0x2644c801f0012) (w 0x17fc05580d7019d 0x31fc182871b039e 0xcd432d88030f12 0x7e2eb829b03d2)))) (q (q (q (w 0x35c0a080630ecd 0x1e2463f80ab1a2e 0x200c38d81cf0bfe 0x1460f483350cb6) (w 0x10540e9817b13fd 0x196c40187890732 0x2852029c0e10e26 0x35c3b386f102d6)) (q (w 0x17fc0a489ff00c6 0x86418d88030e36 0x175c32d88011272 0x1de2778a8280d3) (w 0xc6c10c818100d1 0x1dc401871b0bfe 0x175c32d88011272 0x70409c40698376))) (q (q (w 0xa6c028408b8536 0x5e427e868280a3 0x16bc1a38616814b 0x2fec10f82090a86) (w 0x1cfc3b381f3089e 0x6c1b7835f0e6a 0x1d342eb81250f16 0x1ffc3f687f711c2)) (q (w 0xa6c1cc871b0826 0x1e244d5832d067a 0x6e1ae8bed1006 0xf4c19e835d1355) (w 0x2a22055c8030f12 0xcf440d40c98662 0x26741c640cf8522 0x1bc039800e81cb))))) (q (q (q (q (w 0x2aec10c82c680df 0x24292883e80e7 0x5ae0b987908283 0x14041f786150be6) (w 0x117c2b589cd097e 0x1ffc3f688011272 0x147c339867f0cb6 0x7a20b7c00910aa)) (q (w 0x26c3ea820d0046 0x196c401876b0f12 0x2cac0404023839e 0x4ec03789970bc2) (w 0x1094304830f093a 0x17cc33984510c8e 0x21c13b80b08103 0x44c1ee860b00de))) (q (q (w 0x5aa04dcbdb0102 0x8ec42a851f0ce6 0x60a058c009039e 0x1364305806f04ee) (w 0x2f6c04d8081131a 0x147c0b7842f0162 0xc6c414823b10aa 0x2f9c19081cf08a2)) (q (w 0x1ffc3f686730012 0x234c32d88011272 0x6a44da406f8566 0xce403b845b0146) (w 0x227c451831b0432 0x238c401876b0f12 0x196c40089390ff2 0x234c0378321039e)))) (q (q (q (w 0x394011406f8566 0x155423e8451113e 0x10d419080090aa6 0x200449c85270ad6) (w 0x8e0e788d30cb6 0x308c21880731145 0x8c0e785270ad6 0x24e4401878900de)) (q (w 0xacc469865b1002 0x2152037c88b113a 0x47424f8b431306 0x265c32d88030e36) (w 0x24016814111a6 0x1be177832100de 0x103a039c6cd0185 0x265c24e8773078e))) (q (q (w 0x1ba040ca130c8e 0x20204dc8a303f6 0x116c1b480b182ba 0x200c3c4806f08a2) (w 0x222c00481410cb6 0x2c204dc09b113a 0x1bc228809b0702 0x5744cb409b8012)) (q (w 0x24037809b005a 0x1adc15d85be8137 0x20423885c7001e 0x173c0ae8597132e) (w 0x11443238a130136 0x1be190800900de 0x228c4458673003d 0x1bc3238141113e)))))) (q (q (q (q (q (w 0x7c0d688a2803f 0x504028888a803f 0x228a040c06f0bae 0x2400f808100e6) (w 0x1a441f401f913a 0x1bc0048525003e 0x14c03d401f913a 0x1ffc3c4871b0fda)) (q (w 0x196c0e6829b1006 0x43c1ae85d7113e 0x228c445883f0ce6 0x1bc00486470a4a) (w 0x86c0bb4053803e 0x26d2029c01f00a6 0x86414d80770636 0x200449c88030f12))) (q (q (w 0x43c1ae8a3b0cb6 0x240378525107e 0x1de046888a80e7 0x227400f805300e6) (w 0x14e2eb806e803f 0x2cfa037c2a702cd 0x114447480738a06 0x16c0cb407b893e)) (q (w 0x1fe41b4876b0762 0x109432a87dd1006 0xce40dc807b04de 0x3c029864702ea) (w 0x114408b802d026e 0x228c292883f093e 0x14e004801f017e 0xe04063809100e5)))) (q (q (q (w 0xb409b800f0da6 0x16e24f8451022e 0x16c445805300dd 0x127c08b8137001e) (w 0x24228801f005a 0xb63668250803f 0x68a029c99d1561 0x165c4ce85a503ea)) (q (w 0x16e00485cf0ea2 0x52406b8123027d 0x2d92037c1bb0296 0x1ce22884a3129a) (w 0x2aec05183970fb9 0x200c3b587890672 0x24e410c87f911c6 0x228a03dc65b1002))) (q (q (w 0x26cc4514081805a 0x15542a983dd08a2 0x24600484a3003e 0x24444583390399) (w 0x83c57d88548123 0x15542a983dd0a4e 0x26e00484a3003e 0x2041598091107d)) (q (w 0xacc2eb809b0012 0x61442a4091907e 0xf742518451036a 0x2400f85550aa6) (w 0x20fa048c091107e 0xf74004809100e6 0x1ce00f85550aa6 0x1ec45181fb0045))))) (q (q (q (q (w 0x196c40089390ad6 0x8e00f80730a4e 0x1554228805b11a5 0x8c00f80090aa6) (w 0x175c02840239116 0x8e01180731116 0x21c02f804b0195 0x86442a806f03b2)) (q (w 0x3a401688a304b2 0x154c1ee8a270636 0x200c38d80230aaa 0x200449c856b085e) (w 0x7c293800900e6 0x1a4040402d8cae 0x24039802d0046 0x1cc0dd83210047))) (q (q (w 0x270c2188a14805b 0x21544ff80e109c2 0x136c029829301a6 0x1c6c49c85690ad6) (w 0x149c32d88031002 0xb44ce83dd07be 0x154c03981bb0046 0x175c00f85550012)) (q (w 0x7c2a7889d005a 0xb74011c8a5003f 0x12e177888a805b 0xb7c011402d805a) (w 0xbc4115883e80a3 0x200c38d80511116 0xb432d88011272 0x1460ef8a78805b)))) (q (q (q (w 0x14e156837f0915 0x16e16484e90595 0x184202fc2af015d 0x29c36486730a42) (w 0x1ce17b88a080df 0x24bc3f780170295 0x1e043c189c312d2 0x285414b874f0016)) (q (w 0x3ac0e7805f0ec2 0x2e40f782cc8017 0x1e0409189c312d2 0x254c638839b101e) (w 0x10c45048a15052e 0xad200bc1cf01d6 0x1b2430882ab0bde 0x1448380a70176))) (q (q (w 0x444085407b8c82 0x92c17a4081856e 0x26e445284a1000a 0x228444c881f00aa) (w 0x7fa048c4db09d6 0xd4c450409b86c2 0x2c603788a4815f 0x2c405cc29b18e5)) (q (w 0x2292058c4db1146 0x136c1c4807b0172 0x24403980b11146 0x5a048c0af1142) (w 0x10c4005836f06d6 0x2b6c59f80808017 0x190400284510942 0x54c2118b34802f))))))) (q (q (q (q (q (q (w 0x206250827b012e 0xa6c2fa82a315d9 0x1b5446085270daa 0x2b6c47b806f0102) (w 0x2264002889f1372 0x2065cd889880df 0x24426d82f700de 0xce4015884480df)) (q (w 0x284460402b8a4e 0x1534026402b8056 0x34c02a89b90056 0xae45184a115b6) (w 0x162404780cd071d 0x136367812f0a9e 0x21042528105115e 0x1401582bd1152))) (q (q (w 0x136c03780811146 0x24444e402b8122 0x17d40af883e80df 0x1a6c3c481068103) (w 0x10bc5cc80cd0fe2 0x23e2c68589035e 0x17d404785270101 0x4342e780c1000a)) (q (w 0x1b54252829b0c82 0x2862a788a48103 0x20405080a71149 0x28fc04d8a5e8103) (w 0x2242f4852107e6 0x75c258809d07ba 0x129436a80c10102 0x129408680990103)))) (q (q (q (w 0x1426d889f00de 0xdcc2e540898c82 0x241412440998672 0x74402f877f0bca) (w 0xa6c0dc8373119e 0x1404c884701d6 0x1d7c11640998cce 0x9d468582c90137)) (q (w 0x1dfc3c087e112d2 0x174c14d839b045e 0x13204ec0eb0372 0x2132026c4a5000a) (w 0x27619c804d013a 0x26404e804d118d 0x13d4271800509b6 0x1bc01580891146))) (q (q (w 0xbf2015c2f705f2 0x26ac047877f0a4e 0x22bc0028a3d00df 0x30436a838900f6) (w 0x210442b81c5066e 0x129408685cf002e 0xaf445482f70c82 0x22ba044c8a3002e)) (q (w 0x210419c804d01fe 0x5c04482bd1152 0x23c2938aec802f 0x1b5400284db0bea) (w 0x129408685cf0182 0x372044c29b0c82 0x151c0f58621120a 0x252c02f89f30efe))))) (q (q (q (q (w 0x139427b833709aa 0x22442e8373119e 0x1ba02fc29b000a 0x211c41b85f5066e) (w 0x1b54110800500be 0x129408685cf0182 0x229426d82730c82 0xe2426d88a300f6)) (q (w 0x41442e405f913a 0x20dc43184f9000a 0x2274026805f09f2 0x136c00b82f709b6) (w 0x5e17c802b0122 0x1dec327899705a9 0x5e00b88a08057 0x11d2026c6331815))) (q (q (w 0x5c505405f833e 0x153416240179142 0x17f41f8406f8a92 0x2261e089e880f7) (w 0xce05a84590065 0xf0a047c3350a09 0xc9c0264091894e 0x34c07b84d5004a)) (q (w 0x4d42538ae70a4e 0x27ac48c86a6809b 0x55204cc33906e6 0x3ac2fa85390376) (w 0x128444c883f113e 0x22744508017000a 0x27645288a1094a 0x17cc3c489610ded)))) (q (q (q (w 0x2862b68b1d0fae 0x2c29684491261 0x73c14d80a10866 0x190436482f31116) (w 0x2e07580051266 0x228c050cc751415 0x128441f88990016 0x129404e8073113a)) (q (w 0x2da04ec8a1002e 0x14740cd40b18d92 0x2d9c4ce83dd00aa 0x92c2288641164e) (w 0x2e44454055800a 0x1cc002889f05e6 0x2c44c40b59142 0x2d4452824b0162))) (q (q (w 0x2744508005002e 0x27aa005c073107e 0x282c0e783391112 0x2c6451883f114a) (w 0xce40d280d302c5 0x154179888b039e 0x15605888a3107e 0x228c02a80a11131)) (q (w 0x5c41f80730016 0x1ba005c09d1142 0xd9202ac54d1332 0x264429388a3186e) (w 0xa6c1b981b91486 0x20fc32082f31116 0x1444f88a50bea 0x18940c785048143)))))) (q (q (q (q (q (w 0x342c5cc861707ce 0x1fb464a817f169a 0x1f84482872512d2 0x26ac3bf87810f0a) (w 0x3ac2fa8337038a 0x342404040b18536 0x24cc33f80b110aa 0x222c002889f107e)) (q (w 0x2294050889905e6 0x274039800b113a 0x228a040c0171142 0xbcc44580810132) (w 0x22840398017114a 0x1b3c17082e8802f 0x5c44e80050a9e 0x2e450809d0016))) (q (q (w 0x2a00bc0550a49 0x1d12005c8a105f2 0x1f2a02ac1cf066e 0xe6a040c1ab0862) (w 0x109c11340998df6 0x2f402a409d8196 0x2154179888b0a66 0x2284005889b107e)) (q (w 0x15644e88a105f2 0x48464e876702b5 0x226a050c4bd024e 0x1d040ab40b18016) (w 0x2d614d85f501da 0x2d445287d906c5 0x144404b88f10812 0x227c05488990956)))) (q (q (q (w 0x24144b487ed1a16 0x26ac3bf87810f0a 0xb4c36a82f71266 0xcdc2ad80051146) (w 0x228432181c501c6 0x20c04d40a98162 0x1f844b48d0b022a 0x139c27d877f0f02)) (q (w 0xa6c17389ab045e 0x2a444f80731266 0x38c19b88a1000a 0x1562ca8055038a) (w 0x215402a871d1141 0x26ac047815680ab 0x1fac219837106da 0xb8c0208a430efe))) (q (q (w 0x73c14d85f50a62 0x238401a40418ba6 0x24ec04c877f015a 0xc9c29385e11356) (w 0x229405d80a7120e 0xccc020829b05a6 0x174c28f81cf02e2 0x226c02a80bd06a6)) (q (w 0x4f403988a10016 0xd644e88a30b2a 0x2bc14d8c731139 0x2352020c59500e6) (w 0x20fc45281030d92 0xb4c48480410a3e 0x228444d803500aa 0x15a201ac8a30016))))) (q (q (q (q (w 0xb4c44c404184da 0xd601a800b1136 0x25c0c3841d11e1 0x12ac36a851900f2) (w 0x228c02b864307da 0x22644508055006a 0x2e005889b05a6 0x1e0c1ea87ef02d1)) (q (w 0x26ac040823f049e 0xbcc4458339039e 0x1449980af0a66 0x1cc058800b1142) (w 0xd6450871d113a 0x1d5420485e31875 0x345c33580c9193e 0x11ec3b3895f133a))) (q (q (w 0x7b416180d301ae 0x27c112837b03d6 0x1e0c47187470fde 0x20a44d8829f0f02) (w 0x1b3c09780c5017a 0x3c01b8105114a 0xa6c05880af1032 0x4f42ca83890672)) (q (w 0x156c22f800b02e2 0x15425580fd0a26 0x140398933006a 0x20840ff40059142) (w 0x267420e865f0b46 0x11d431b80951032 0x1cb407784ab0a26 0x20fc289810303ae)))) (q (q (q (w 0x1cc00282ff0712 0xd4450800b0cfe 0x6e4108400580aa 0xd40028898806b) (w 0x1c74058800b0b2a 0x9943e040059142 0xd611e87b08017 0x1562fd85350d45)) (q (w 0xae202bc11b1189 0x165c15281f70112 0x1fe449788030ed6 0xdd40ca831480e7) (w 0x200c19882af150a 0x1e633387f7120a 0x1448e8271059d 0x6841914081806a))) (q (q (w 0x17d404040898686 0x23e1c880048103 0x11443bd84430049 0x3cc0a34025893e) (w 0x29a44a940958296 0x4c437285fb00f6 0x1ee00280830eb2 0x22bc460802d1171)) (q (w 0x22ca04bc0050012 0x22da04cc8c7003e 0x230204dc8cd003e 0x2e0204fc8b1003e) (w 0xc7c44f40a7866a 0xabc19782c88153 0x1d5c56c80d4815f 0x71c13080af0eb2)))))))) (q (q (q (q (q (q (w 0xec15040af81c6 0x196c401871b028a 0x69c01c81488077 0xb7c00240399386) (w 0x2d62f980a88163 0x215444c80251139 0x1a9400a898e804b 0x51415083731386)) (q (w 0x2414401876b0e36 0x6e4002865b0fee 0x1dac1808a0f016a 0x56002865b1006) (w 0x1aa401c853f02c1 0x200c395871b06e6 0x1fdc48285f3192a 0x1bbc0dc80050cb6))) (q (q (w 0x32543ab8a0f0e42 0x39c06b80a90be6 0x1fdc482808f002a 0x226a00ac0050cb6) (w 0x5401cc8a5003e 0x6e45634015800a 0x12c00a828f0153 0x1432d88030f12)) (q (w 0x16e310805a802b 0x1432b81e70095 0x3c00884c6816b 0x283c4c682ad0e6a) (w 0x9742a486750626 0x1c075827500e6 0x165c509802508e2 0x200c3b5801f0b9e)))) (q (q (q (w 0x2154684864b0cae 0x227403f888b011e 0x227c05a88a3000a 0x226c0028023002a) (w 0x460178056800f 0x1e0028061000d 0x200c3c480a70095 0x1400f88a50cae)) (q (w 0x1e0028011000e 0x17f4186872f0c31 0x2bc25e8a6b0516 0x24e4401876b038e) (w 0x195c3ff87ed1002 0x283a00ac0050bae 0x1044e1866d06ae 0x14e418d85ff169e))) (q (q (w 0x1c6c00a81bb05d6 0x24e43fb89051006 0x227400286571002 0xbb2017c45f00fe) (w 0x2cc3ac80530ede 0x6344cb8357010a 0x76417d866d0326 0x14e418d8a270082)) (q (w 0x6ec17589a513ae 0x38c42a83590a3e 0x1c22f802f01a6 0x200449c87f7120a) (w 0x1fc44e889f0cae 0xb444c402f800a 0x1fc44e85d7005e 0x92017c005000e))))) (q (q (q (q (w 0x23c32b81e708be 0x175c0024025800a 0x29cc01d81428083 0x226407580410372) (w 0x1c017888b004a 0x195c401871b0f12 0x532012c89f000a 0xbe26e834900aa)) (q (w 0x229201dc22b115d 0x96002801f004a 0x82416d80651915 0x1414a85d7044a) (w 0x1143a681eb0452 0x1432b88030ed6 0x228c012800703d6 0xabc1f4802e800f))) (q (q (w 0x99c51082cf0c42 0x200c3b587f90596 0x1432b87f7120a 0x17fc050402581d6) (w 0x200c38d8b45038e 0x1432b88011272 0x140038010805f 0x308c2958af2800f)) (q (w 0x14e418d824d0c52 0x7c46988a50376 0x24143f085a91136 0x195c40089390fee) (w 0x2b2008c007000a 0x14e44eb831b1286 0x1592022c1bb134a 0x4423e82d305de)))) (q (q (q (w 0x6fc00a4053800a 0x9c008401581c6 0x24140224011800a 0x5440089390fee) (w 0x195c401876b00a6 0x1f6a022c005000e 0x52c312821d023e 0x200c38d831117de)) (q (w 0x200449c87f9125e 0x175432b87ff0fda 0x7b407585f5000a 0x94c219811e80ab) (w 0x1fe449780510516 0x1ffc3f687f7120a 0x240a028c5f50baa 0x1f6c10986210abe))) (q (q (w 0x940f6805500a2 0x114012c0eb0102 0x2414401876b002a 0x17543ff87ed0fee) (w 0x11f400286570ff2 0x92022c00700a6 0x200c3b588a7002a 0x1ffc3f687f7120a)) (q (w 0x1432b87f90baa 0x240c101805a802b 0x3b4617844f027e 0xbc16882e30356) (w 0x1dac00a8531046e 0x1fdc48288e11006 0x195c2ea88011272 0xea00ac5f5000a)))))) (q (q (q (w 0x24e4401871b008a 0x4432b80091002 0xd12012c00500a6 0x440048025002a) (w 0x46003800500a6 0x4600882dd0009 0x56002801f114a 0xd12012c12d0009)) (q (w 0x5400880250012 0x8c0024011800a 0x222c03f889c802b 0xbe0d98004804b) (w 0x410383730631 0x1fdc401876b0602 0x16d2000c0050caa 0x1bbc0238a9b007a))) (q (w 0x426386250562 0x1c6c3ab86ed0e62 0x1dac18087f70fc2 0x600286551006) (w 0x1dac000891d18cd 0x600286551006 0x3b804a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576123542324171673460835124191252),(1,66527433515093),(2,983093),(3,684615319926775833),(4,17114497145),(5,4259877945526861834510137258275573098933813254),(8,9334737116616624349209),(10,14429438005),(11,1013429777355939993),(12,1013398437112283152),(13,37783396366871904620191769),(14,9445746394416463192209),(15,17114521721),(16,544758906216522944908151144581),(17,14429438073),(18,16979329088),(19,139102516093015),(21,139103322169557),(22,968340447318253653),(23,572014331643207709),(24,114859759342613973703311405),(25,40878426359450085613743392897239253137),(26,1657385142991691821),(28,8456708182),(29,42039411490240289795954491686482288660),(32,7046864937),(33,69827109249077),(36,1253416),(37,524328),(38,189338635818488831517178944188588275212077017885745200),(44,11806479192865219354649),(46,36573142282598178747523092),(47,544758907139085328025174335541),(51,1261030437330010129),(52,4612231007312170786841),(55,1013432526470570197),(58,648593671881523241),(59,524340),(60,13909417057453114564641),(61,462835196866489565680087350364652247023636),(62,140202833830081),(65,1387177408666705940),(68,14020912673427523215380),(69,4612231007312976191529),(70,1581108),(72,1013428127551135879),(73,8301994186211859808392),(74,693284810006816729578388750344),(75,8265096177419094245429),(76,1035897191648772182),(77,1134976383652405334),(78,4219233946057861170901081140543621),(79,1008875593884500054),(81,7708108024104677745792057365340192),(82,4237642504136588173847444676271387170520490012),(84,1441187618108071961),(85,1697925783357857833),(88,572014333790789685),(94,10201260055),(101,62871743399174749788635270),(103,4612230989719447871520),(104,118207835963539),(108,122416283436329223074136068),(109,66497856856305024539598900),(111,66498484090637877402304657),(120,986374640124461203),(122,8120885333),(124,42207674657451950027520992465147461767),(125,77077323035185856701276317),(126,1013428677709635731),(132,86321663090740),(135,1892404),(140,7822122130718134927413),(148,129667624767246152186986521),(149,68010194893611054184792209),(150,139102583955577),(152,224308895670348),(156,4612230989719984799776),(167,4685968438514355142688),(171,13577375654783446548521),(178,1022603762376758858507292041278),(196,693272114071840245364245659673),(197,563016480385064985),(200,1040455223410811033),(216,38387896273750158727315488),(217,4686017987456105095197),(222,1441187619047546897),(225,14610114072242869862441),(229,7969700589106730508421),(230,544971293066600480),(232,4686036004053637832729),(240,139096341798996),(241,1540282755446259737),(243,1697926886628008001),(254,11074052148),(255,774709854475821097),(261,1013428127953821748),(275,62870046267194771252543621),(303,115465624213968196416708655),(308,1144031967324389497),(309,572009384579162156),(319,846774597487591476),(320,1253428),(321,1466420),(322,139100905914420),(326,4464494907543722983449),(334,10920940888539705581585),(335,1441187618913198097),(340,954848892909838389),(352,1261055727976554521),(361,8322211925),(385,11806488200064943915055),(388,520010942184143745065625499635463871643692),(396,15237582619218283053094),(400,426024),(401,1711436586065240109),(419,4612176960270029504558),(424,8117504253867792105581),(427,210015244730415),(429,426008),(430,4362502177),(449,1253440),(450,17114325164),(462,1148557008301646014),(487,1261055728781828116),(501,4464580475936643031069),(582,115461677011617815458734142),(612,1720444883556876353),(642,4575283464424686731308),(643,123709890871453),(890,3320801285721727492102),(905,11806208965891655467037),(908,3514649),(909,3547417),(918,1013427027301343385),(922,3252517),(934,3547433),(939,222105241501740),(940,224854020571180),(948,2039860),(949,3547445),(953,1148522370530853014),(954,122608030015634),(964,3547457),(965,188022595969049),(973,4464580475937112850464),(975,4686017987456104996889),(978,4686017987456105054240),(979,1134992872366907445),(982,871539107502617115706278641696),(998,1261055728781828104),(1008,3383655),(1014,3481969),(1026,4686017987456105152544),(1027,117108257235078),(1036,990910679572783237),(1045,37783396443447941759475737),(1053,1540298698364862486),(1127,1441221704109391897),(1131,11806479192864883712025),(1136,3383639),(1137,3416445),(1140,8523409190731657134287),(1153,1720444884832018526),(1154,3383679),(1160,572023678968537113),(1161,9076811514592278274198),(1174,119307280056406),(1175,3416405),(1187,1040450275608535175),(1203,11806488200064071442464),(1209,15237582619218283118654),(1212,139653010940109),(1225,10268893316),(1226,118761685827731),(1227,14429642884),(1230,119861063303365),(1235,999917878962176135),(1237,1441187618913329184),(1250,213859374194732),(1260,1139538264241840292),(1274,4686036011203080978492),(1306,4686036011203080994878),(1309,126451958226985),(1310,1035944471051493460),(1313,38387453479834795660148768),(1326,4686035992508765700128),(1347,14647975849153043628057),(1373,1441220604597854240),(1387,9335115471767049961629),(1388,1824027674583752780),(1395,8523395679932774531204),(1408,14020088513050138124341),(1415,609136020865042665328319053961),(1418,1153060609606516909),(1424,86321931657350),(1437,572025880273805374),(1439,990910679573217413),(1440,124808395808902),(1472,1441221704109490201),(1484,13577299091389214629929),(1495,792355980648338245876162461737),(1496,968378385436033174),(1514,1013431976379072665),(1530,1139534415213011092),(1545,67103352950413652806238343),(1551,123709689569425),(1563,122060287959187),(1566,67103352950438941372235908),(1576,1720444885033345086),(1587,4686017987456105054233),(1610,1720444884026400827),(1616,1720444885033345118),(1621,13909408048608015351885),(1622,1819524072808636460),(1669,11363487112520941248532),(1675,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611708 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13242a383350611 0x2fd41b98b81147a 0x16a401d80d3113a 0x24143f088030f12) (w 0x11f400286550fee 0xee0038011004a 0x24143f0825f18cd 0xf600286550fee)) (q (w 0xf401d80eb0001 0x60038011004a 0x1401289111135 0x142e880110002) (w 0xac44c4001800e 0x142ea879e8057 0x78444d403b804a 0x4401d8000807b))) (q (q (w 0x8c01e4001800e 0xa340024007800a 0x3ac02e8025000e 0x440128001000e) (w 0x2162000c8a3000a 0x22ba003c863003e 0x1dac04440118012 0x8e3fc88e31006)) (q (w 0x2414191826b1205 0x1fe43fb8cab11c6 0x17d42e88b3b0caa 0x2c02012c667000a) (w 0x121441d8543068e 0x271437f806b007e 0x4e40518395051e 0xf3c092878b0026)))) (q (q (q (w 0x1c6c3e681b91576 0x238c3fb88e10ed6 0x200c3c4829f0ff2 0x12c19c80050cae) (w 0x184c0d840138002 0x7441b988050c1e 0x199c00283390372 0x4c01c80010096)) (q (w 0x17c61e4013800a 0x251c4748b3f00de 0x94415889f09b6 0x127c00281710bae) (w 0x4009889b08a2 0x3f44d3800e804b 0x2154289881900de 0x226c24f8451004a))) (q (q (w 0x18c27a80d8804b 0x2543ab807b00ca 0x241404185d706ae 0x1fdc38d876b125e) (w 0x195c01188030ff2 0x14012889901d6 0x8e00086670026 0x8c44e80690009)) (q (w 0x2a011c0130002 0x10c011400b8672 0x1401c8023800a 0x21c1a880a4804b) (w 0xf744ce861f07be 0x149c2a881e30902 0x144c03e8c1f01f6 0x19c44588551052))))) (q (q (q (q (w 0x2f402c82c10f16 0x3d400885d7114a 0x8c00980010ab6 0x238c401871b0f12) (w 0x1fb43fb88e10ff2 0x1401286570ffe 0x440c5889c8023 0x20fc0028001004a)) (q (w 0x1d62008c0490003 0x201409880790062 0xce4002866706e6 0x1fe447188030f12) (w 0x27d41f78373146a 0x1433383391602 0x216a009c7f911c6 0x8e00288910366))) (q (q (w 0xf72012c0b11115 0x25e44ca80f10782 0xcc0368ae7001e 0x193c002801f02b2) (w 0x40ea81350396 0x19540b287f68063 0x85407c403b800a 0x2c840a8803b1176)) (q (w 0x8c0de882d0062 0x409a801f06e6 0x4432a88030f12 0x8e0128891000a) (w 0x9600882870605 0x2232011c0230029 0x128c04b802d03ce 0x8c32d847d0002)))) (q (q (q (w 0x4011892d000a 0x37c1ee402388fa 0x40eb84a70256 0x8d42028ad6805b) (w 0x304c3ba83dd0466 0xb403a800d0122 0x14640108193031a 0xb40c88506801b)) (q (w 0xdcc0de88330066 0x4d432789130022 0xc9c00081d7094e 0x44193800d0672) (w 0x4d40ac864f1226 0x3600081d7094e 0xdcc1c9829b0021 0x19544018789001a))) (q (q (w 0x3600a8023000a 0x6f441986db0039 0x7c008865106e6 0x193c48983dd000a) (w 0x404884a70266 0x227c2f4804c803b 0xf7414d837302ca 0x129c099864f1226)) (q (w 0x40400787f70122 0x4432a800101ee 0x342c005801d000a 0x1fdc3c4876b120a) (w 0x1400886551006 0x3c011803701a6 0x400680f70202 0x4c430400b802a)))))) (q (q (q (q (q (w 0x1e243d38025005e 0x2c00286551006 0x17042de89d8801b 0xf7411982e503fe) (w 0x1534587816d063a 0x30dc15d845901a2 0x1c4036800f132a 0x193c489801102b2)) (q (w 0x4e00084a7026a 0x193c48980170551 0x5600084a7026a 0x11642a68b410c75) (w 0x193c4ca8c370576 0x2742158bd4802f 0x46401482270196 0x123400a8807002e))) (q (q (w 0x244c60f87f7120a 0x4c25381350c9e 0xdcc0de80191046 0xbc00088030f12) (w 0x5600280110caa 0x4c00a81510001 0xdcc0de80191046 0x19544018789005e)) (q (w 0x2c00680050022 0x1a006c0230002 0x11f4008800d07d6 0x2e445800b000a) (w 0xbc400580410021 0x228a005c89b0002 0x36002800b004e 0x44002808b1139)))) (q (q (q (w 0x13c5d74013801a 0x3c31786390126 0x3f41d884751326 0x1e24081872d0a26) (w 0x1400886551006 0x4c256800d0672 0x2006c8550002 0x441f5800d0706)) (q (w 0x60008383000a 0x40048043115d 0x175c002800b0006 0x228a000c011000a) (w 0x43b44003825a 0xc82005c8a1000b 0xd4282400d8002 0x259c0e681570866))) (q (q (w 0xd7414d8c951732 0x1fdc48288030f12 0x17d432d87ff0fda 0x28ec44f80770002) (w 0xe4015810f113a 0x34451802708be 0x1da445080030002 0x404640038002)) (q (w 0x2274105889a801f 0xd6a008c00110aa 0x414040138002 0x5e14d88d6802b) (w 0x2ac6568cab15b1 0x222c62885f51942 0xc333889f0022 0x24140468171021e))))) (q (q (q (q (w 0x3401c80010fee 0x403b40118cb6 0x19544018789002e 0x4400688550006) (w 0x6c00640118026 0x400180110026 0x175c000808d1116 0x43b488a1001a)) (q (w 0x6ec38c81288007 0x4e000827e8023 0x7ca00bc0010505 0x40fe40198002) (w 0x7600082848037 0x42200fc001021d 0x41ae40218002 0x600080da8047))) (q (q (w 0x22f2012c0031131 0x244264027813e 0x2413440299092 0x230400488bc8057) (w 0x8c2eb87a4805b 0x1bd2017c00d0536 0x8140ab861907ca 0x151c18c89730fda)) (q (w 0x290c3bf87850cda 0xa6c1b988cf0362 0x5442485f50ba6 0x8c00f802f1186) (w 0x32018c00d08fa 0x44cb40338022 0x80441a8bb103b6 0x1c10f829d0a32)))) (q (q (q (w 0x11f400b833b0482 0xda43a6879b064e 0x195440187890732 0xa6c2eb80030012) (w 0x9c0c4800d0046 0xe6400a80290066 0x200c40087890e36 0xc04d85d70caa)) (q (w 0xa6c012847d0046 0x1eb2000c031001a 0x1c6c27687130fae 0x34c010814510be) (w 0x4744cb801b0026 0xe6418280a9002e 0x1e1c4d583270536 0x212401180250022))) (q (q (w 0x1e0068001002a 0x90400c87351a2d 0x804111821f00ca 0x26ac1b480070ee6) (w 0x443c3874b0732 0xa6c0128023002e 0x3400f88c30ba6 0xc446580151092)) (q (w 0xc4001802d0002 0xe1400e8b14800f 0x1c365839d070e 0x446488cb0ce6) (w 0x70c1cc40018062 0x33c0c48a871576 0x1e2438d80150052 0x2642ea86551006))))))) (q (q (w 0x3400f8003005e 0x94000847d0046 0x28f2000c0051142 0xc52e814f05a6) (w 0x444d8023003e 0x2a002c00d0536 0x400180050056 0xf1116)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h58 h59 h64 h91 h92 h100 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2611708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u101 Z1939 101),Z2824⟩,⟨⟨Z284,Z4041,Z284,Z284⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),Z3168⟩,⟨Z496,(R u92 Z1446 92),Z2354,Z3352⟩,⟨Z698,(R u91 Z1586 91),Z2474,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z371,(R (R Z4111 u36 36) u100 100),Z371,Z371⟩,Z1216,Z2252,Z3211⟩,⟨Z516,(R u85 Z1490 85),Z2375,Z3447⟩,⟨(R u15 Z741 15),(R u92 Z1645 92),(R (R u114 Z2588 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R (R Z2062 u100 100) u120 120),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1294,(R u37 Z2281 37),Z3260⟩,⟨Z567,Z1517,Z2399,Z3505⟩,⟨(R u15 Z787 15),Z1808,Z2636,Z3735⟩⟩,⟨⟨⟨Z146,Z3959,Z146,Z146⟩,(R u21 Z1131 21),Z2135,(R u92 Z3097 92)⟩,⟨Z470,(R u92 (R u91 Z1373 91) 92),Z2333,(R Z3316 u120 120)⟩,⟨(R Z643 u5 5),Z1546,Z2444,Z3560⟩,⟨Z821,(R u37 Z1906 37),Z2753,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3870,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z962 u17 17) u27 27),Z1958,Z2852⟩,⟨⟨Z291,Z4049,Z291,Z291⟩,Z1188,Z2198,(R Z3183 u58 58)⟩,⟨Z502,(R u21 Z1455 21),Z2361,Z3388⟩,⟨Z718,Z1606,Z2482,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3906 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z388,Z4115,Z388,Z388⟩,(R Z1233 u120 120),Z2259,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z525 15),Z1501,Z2383,Z3460⟩,⟨(R u15 Z746 15),Z1712,Z2594,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u57 Z2070 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3291⟩,⟨(R (R Z590 u28 28) u44 44),Z1524,Z2409,Z3512⟩,⟨Z793,(R (R Z1813 u97 97) u100 100),Z2644,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4022 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨Z474,(R u92 (R u91 Z1422 91) 92),Z2340,Z3321⟩,⟨(R (R Z665 u69 69) u79 79),Z1553,(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z883,(R u37 Z1910 37),(R u114 Z2796 114),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u91 Z980 91),(R u37 Z1969 37),(R u56 Z2862 56)⟩,⟨⟨(R Z298 u69 69),Z4070,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,Z2211,Z3192⟩,⟨Z506,(R u21 Z1464 21),Z2367,Z3417⟩,⟨Z722,(R Z1627 u28 28),Z2486,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u56 Z2019 56),(R u121 Z2939 121)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R u57 Z1245 57),Z2268,Z3245⟩,⟨(R u91 Z546 91),Z1507,Z2388,Z3488⟩,⟨(R u15 Z778 15),(R u114 Z1758 114),(R Z2615 u59 59),Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3052⟩,⟨Z455,(R u92 Z1325 92),(R u101 Z2316 101),Z3297⟩,⟨(R u92 Z605 92),Z1533,Z2416,Z3519⟩,⟨Z797,(R u37 Z1875 37),(R u56 Z2652 56),Z3761⟩⟩,⟨⟨⟨Z178,Z4027,Z178,Z178⟩,(R u85 Z1156 85),Z2152,(R Z3129 u53 53)⟩,⟨Z478,(R u92 (R u91 Z1426 91) 92),Z2344,Z3327⟩,⟨Z671,Z1562,Z2464,Z3596⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1914 37),(R (R Z2803 u117 117) u120 120),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,Z989,Z1983,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z4103 u36 36) u100 100),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1199,Z2220,(R Z3206 u122 122)⟩,⟨Z510,(R u85 Z1481 85),Z2371,Z3437⟩,⟨(R u15 Z730 15),(R (R Z1631 u28 28) u64 64),(R u114 Z2579 114),Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3922,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z2046,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2274 u100 100),Z3253⟩,⟨(R u91 Z558 91),Z1513,(R u15 Z2392 15),Z3495⟩,⟨(R u15 Z783 15),Z1784,Z2626,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z463,(R u92 (R u91 Z1368 91) 92),Z2325,Z3306⟩,⟨Z613,Z1542,(R Z2432 u79 79),Z3525⟩,⟨Z817,(R u101 Z1891 101),(R u114 Z2675 114),Z3765⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4035,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨Z489,(R u92 (R u91 Z1430 91) 92),Z2348,Z3337⟩,⟨Z689,(R Z1575 u27 27),Z2469,Z3604⟩,⟨(R u114 Z927 114),(R u101 Z1935 101),(R u56 Z2813 56),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u101 Z1940 101),Z2849⟩,⟨⟨Z285,Z4043,Z285,Z285⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨Z498,Z1447,Z2356,Z3353⟩,⟨Z699,Z1588,Z2476,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨Z376,(R (R Z4112 u36 36) u100 100),Z376,Z376⟩,Z1222,Z2253,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u15 Z517 15),(R u85 Z1493 85),Z2377,Z3449⟩,⟨(R u15 Z742 15),(R u92 Z1650 92),(R (R u114 Z2589 114) u122 122),Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R (R Z2063 u100 100) u120 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1296,(R u37 Z2284 37),Z3261⟩,⟨Z576,Z1518,(R u15 Z2400 15),Z3506⟩,⟨Z788,Z1809,Z2639,Z3742⟩⟩,⟨⟨⟨Z149,Z3960,Z149,Z149⟩,(R u21 Z1132 21),(R (R Z2138 u44 44) u58 58),(R Z3099 u122 122)⟩,⟨Z471,(R u92 (R u91 Z1375 91) 92),Z2335,Z3317⟩,⟨Z650,Z1547,Z2450,Z3563⟩,⟨Z822,(R u37 Z1907 37),(R u56 Z2767 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3871,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u37 Z1959 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z293,(R (R Z4067 u36 36) u100 100),Z293,Z293⟩,(R u56 Z1189 56),Z2201,(R (R Z3184 u58 58) u64 64)⟩,⟨Z503,(R u21 Z1456 21),Z2362,Z3399⟩,⟨Z719,Z1608,Z2483,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨Z396,Z4117,Z396,Z396⟩,(R Z1234 u120 120),Z2261,Z3239⟩,⟨(R u15 Z530 15),Z1503,Z2385,Z3467⟩,⟨(R u15 Z747 15),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2606,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3293⟩,⟨(R (R Z591 u28 28) u44 44),Z1525,Z2411,Z3514⟩,⟨Z794,(R (R Z1814 u97 97) u100 100),Z2645,Z3758⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4023,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1142 21),Z2144,(R u57 Z3112 57)⟩,⟨Z475,(R u92 (R u91 Z1423 91) 92),Z2341,Z3322⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1556 15),(R (R Z2460 u44 44) u64 64),Z3570⟩,⟨Z894,(R u37 Z1911 37),(R u114 Z2797 114),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u37 Z1970 37),(R u56 Z2872 56)⟩,⟨⟨(R u15 Z308 15),Z4076,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1194,Z2217,Z3193⟩,⟨Z507,(R u21 Z1467 21),Z2368,Z3432⟩,⟨Z723,(R (R Z1628 u28 28) u64 64),Z2487,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,(R (R Z1256 u17 17) u27 27),(R Z2270 u100 100),Z3246⟩,⟨Z547,Z1510,(R u15 Z2389 15),Z3489⟩,⟨(R u15 Z780 15),(R (R Z1760 u97 97) u100 100),(R Z2616 u59 59),Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z459,(R u92 Z1326 92),(R u101 Z2317 101),Z3300⟩,⟨(R u92 Z607 92),Z1536,Z2420,Z3521⟩,⟨Z803,(R u37 Z1879 37),(R u56 Z2654 56),Z3762⟩⟩,⟨⟨⟨Z179,Z4031,Z179,Z179⟩,(R u85 Z1157 85),(R Z2164 u122 122),(R u121 Z3132 121)⟩,⟨Z479,(R u92 (R u91 Z1427 91) 92),Z2345,Z3328⟩,⟨Z677,(R u15 Z1563 15),Z2466,Z3598⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1932 101),Z2806,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u101 Z1985 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z359,(R (R Z4104 u36 36) u100 100),Z359,Z359⟩,(R u56 Z1200 56),Z2221,(R Z3207 u122 122)⟩,⟨Z511,(R u85 Z1482 85),Z2372,Z3439⟩,⟨(R u15 Z731 15),(R (R Z1632 u28 28) u64 64),(R u114 Z2580 114),Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),Z2052,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2275 u100 100),Z3257⟩,⟨(R Z560 u79 79),Z1514,Z2394,Z3496⟩,⟨(R u15 Z784 15),Z1785,Z2627,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3952,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u121 Z2109 121),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z465,(R u92 (R u91 Z1369 91) 92),Z2329,(R Z3312 u120 120)⟩,⟨(R u15 Z619 15),Z1543,Z2435,Z3528⟩,⟨Z818,(R u101 Z1895 101),(R u114 Z2677 114),Z3769⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z4038 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1167 85),(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨Z491,(R u92 Z1432 92),Z2349,Z3339⟩,⟨Z690,(R u91 Z1580 91),Z2471,Z3609⟩,⟨(R u114 Z928 114),(R u101 Z1936 101),(R u56 Z2814 56),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u101 Z1941 101),Z2850⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨Z500,(R u21 Z1449 21),Z2358,Z3375⟩,⟨Z700,(R u91 Z1592 91),Z2478,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨Z377,(R (R Z4113 u36 36) u100 100),Z377,Z377⟩,Z1225,Z2255,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z519 15),Z1496,Z2379,Z3452⟩,⟨(R u15 Z743 15),(R u92 Z1651 92),(R (R u114 Z2591 114) u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2064,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,(R u37 Z2285 37),Z3262⟩,⟨(R (R Z588 u28 28) u44 44),Z1519,(R u15 Z2401 15),Z3509⟩,⟨Z789,Z1810,Z2641,Z3746⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3105⟩,⟨Z472,(R u91 Z1393 91),Z2336,Z3318⟩,⟨Z651,Z1548,(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨Z823,(R u37 Z1908 37),(R u56 Z2768 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3872,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z971 91),(R u37 Z1960 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1190,Z2205,Z3186⟩,⟨Z504,(R u21 Z1458 21),Z2365,Z3408⟩,⟨Z720,Z1609,Z2484,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨Z400,Z4121,Z400,Z400⟩,Z1235,Z2262,Z3241⟩,⟨(R u91 Z541 91),Z1504,(R u15 Z2386 15),Z3471⟩,⟨(R u15 Z748 15),(R u114 Z1755 114),Z2610,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u57 Z2076 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1313 u58 58),(R u101 Z2310 101),Z3294⟩,⟨(R u92 Z597 92),Z1530,Z2413,Z3515⟩,⟨Z795,(R (R Z1815 u97 97) u100 100),Z2646,Z3759⟩⟩,⟨⟨⟨Z172,Z4024,Z172,Z172⟩,(R u21 Z1144 21),Z2145,(R u57 Z3117 57)⟩,⟨Z476,(R u92 (R u91 Z1424 91) 92),Z2342,Z3323⟩,⟨(R (R Z668 u69 69) u79 79),Z1557,(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z897,(R u37 Z1912 37),(R u114 Z2798 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z982 91),(R u37 Z1971 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4077,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1195 56),Z2218,Z3204⟩,⟨Z508,Z1470,Z2369,Z3433⟩,⟨(R u15 Z728 15),(R (R Z1629 u28 28) u64 64),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3641⟩⟩,⟨⟨⟨Z87,Z3917,Z87,Z87⟩,(R u85 Z1066 85),(R u56 Z2031 56),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u121 (R u91 Z1265 91) 121),(R Z2271 u100 100),Z3251⟩,⟨(R u91 Z548 91),Z1511,Z2390,Z3491⟩,⟨(R u15 Z781 15),Z1765,(R Z2618 u59 59),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3949 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u121 Z2100 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z460,(R u92 Z1328 92),(R u101 Z2320 101),Z3302⟩,⟨(R u92 Z610 92),Z1539,Z2425,Z3522⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2656,Z3763⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4032,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1158 85),(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨Z480,(R u92 (R u91 Z1428 91) 92),Z2346,Z3331⟩,⟨Z678,(R u15 Z1569 15),Z2467,Z3601⟩,⟨(R u114 Z922 114),(R u101 Z1933 101),(R u56 Z2811 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z360,(R (R Z4105 u36 36) u100 100),Z360,Z360⟩,(R u56 Z1201 56),Z2222,(R Z3209 u122 122)⟩,⟨Z512,(R u85 Z1487 85),Z2373,Z3445⟩,⟨(R u15 Z734 15),(R u92 Z1637 92),(R u114 Z2583 114),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R (R Z2058 u100 100) u120 120),(R u121 Z3026 121)⟩,⟨⟨Z429,Z4138,Z429,Z429⟩,Z1288,Z2276,Z3258⟩,⟨Z565,Z1515,(R u15 Z2395 15),Z3500⟩,⟨(R u15 Z785 15),(R (R Z1787 u33 33) u36 36),Z2630,Z3716⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,Z1129,(R Z2112 u97 97),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z466,(R u92 (R u91 Z1370 91) 92),Z2330,(R Z3314 u120 120)⟩,⟨(R u15 Z621 15),Z1544,Z2437,Z3534⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2688 114),Z3773⟩⟩,⟨⟨⟨Z264,Z4039,Z264,Z264⟩,(R u85 Z1168 85),Z2170,(R Z3155 u117 117)⟩,⟨Z492,(R u92 Z1437 92),Z2351,Z3341⟩,⟨Z692,Z1583,Z2472,Z3613⟩,⟨(R u114 Z929 114),(R u101 Z1937 101),(R u56 Z2815 56),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3868,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z957 u17 17) u27 27),Z1957,Z2851⟩,⟨⟨Z288,Z4048,Z288,Z288⟩,Z1187,Z2197,(R (R Z3181 u58 58) u64 64)⟩,⟨Z501,(R u21 Z1452 21),Z2359,Z3385⟩,⟨Z709,(R u91 Z1597 91),Z2479,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1017 92),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨Z384,Z4114,Z384,Z384⟩,(R Z1230 u120 120),Z2256,(R (R Z3234 u59 59) u64 64)⟩,⟨Z521,Z1500,Z2382,Z3458⟩,⟨(R u15 Z745 15),Z1656,(R (R u114 Z2592 114) u122 122),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1102,(R u57 Z2067 57),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3263⟩,⟨(R (R Z589 u28 28) u44 44),Z1521,(R u15 Z2402 15),Z3510⟩,⟨Z790,Z1811,Z2642,Z3749⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨Z473,(R u92 (R u91 Z1421 91) 92),Z2339,Z3319⟩,⟨Z663,Z1550,(R Z2457 u44 44),Z3566⟩,⟨(R Z826 u79 79),(R u37 Z1909 37),(R (R Z2778 u50 50) u53 53),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3874,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z972,(R u37 Z1961 37),(R u56 Z2860 56)⟩,⟨⟨(R Z297 u69 69),Z4069,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u56 Z1191 56),Z2207,Z3187⟩,⟨Z505,(R u21 Z1462 21),Z2366,Z3412⟩,⟨Z721,Z1620,Z2485,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3911,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,(R u121 Z2937 121)⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R u57 Z1242 57),Z2265,Z3242⟩,⟨Z542,Z1506,Z2387,Z3475⟩,⟨Z777,(R u114 Z1757 114),Z2613,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),(R u101 Z2313 101),Z3296⟩,⟨(R u92 Z603 92),Z1532,Z2414,Z3517⟩,⟨Z796,(R u37 Z1873 37),Z2647,Z3760⟩⟩,⟨⟨⟨Z173,Z4025,Z173,Z173⟩,Z1154,Z2147,(R u57 Z3118 57)⟩,⟨Z477,(R u92 (R u91 Z1425 91) 92),Z2343,Z3325⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1561 15),Z2462,Z3591⟩,⟨Z900,(R u37 Z1913 37),Z2799,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),(R u37 Z1972 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4078,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u56 Z1197 56),Z2219,(R Z3205 u122 122)⟩,⟨Z509,(R u85 Z1475 85),Z2370,Z3434⟩,⟨(R u15 Z729 15),(R Z1630 u64 64),(R u121 (R u114 Z2516 114) 121),Z3644⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2033 u36 36),(R u121 Z2942 121)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R u121 Z1271 121),(R Z2273 u100 100),Z3252⟩,⟨(R u91 Z554 91),Z1512,(R u15 Z2391 15),Z3493⟩,⟨(R u15 Z782 15),Z1782,(R Z2619 u59 59),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z462,(R Z1339 u122 122),(R u101 Z2322 101),Z3303⟩,⟨(R u92 Z611 92),Z1541,(R Z2430 u79 79),Z3524⟩,⟨Z816,(R u101 Z1889 101),(R u56 Z2665 56),Z3764⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4033,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨Z486,(R u92 (R u91 Z1429 91) 92),Z2347,Z3333⟩,⟨Z684,(R u15 Z1573 15),Z2468,Z3602⟩,⟨(R u114 Z925 114),(R u101 Z1934 101),(R u56 Z2812 56),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1011 u28 28),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z370,(R (R Z4107 u36 36) u100 100),Z370,Z370⟩,(R u56 Z1202 56),Z2250,(R Z3210 u122 122)⟩,⟨(R u15 Z513 15),(R u85 Z1488 85),Z2374,Z3446⟩,⟨(R u15 Z736 15),(R u92 Z1644 92),(R u114 Z2586 114),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3928 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R (R Z2060 u100 100) u120 120),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1293,(R u37 Z2278 37),Z3259⟩,⟨Z566,Z1516,(R u15 Z2398 15),Z3501⟩,⟨(R u15 Z786 15),(R (R Z1788 u33 33) u36 36),Z2632,Z3719⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u21 Z1130 21),Z2117,(R u92 Z3096 92)⟩,⟨Z469,(R u92 (R u91 Z1372 91) 92),Z2332,(R Z3315 u120 120)⟩,⟨(R u15 Z622 15),Z1545,Z2439,Z3543⟩,⟨Z820,Z1905,(R (R Z2698 u100 100) u120 120),Z3774⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨Z495,(R u92 Z1439 92),Z2353,Z3351⟩,⟨Z697,(R u91 Z1584 91),Z2473,Z3614⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),Z2823,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
